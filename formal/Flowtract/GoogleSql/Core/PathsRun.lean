import Flowtract.GoogleSql.Core.Paths
import Flowtract.GoogleSql.Core.Established

/-!
# Flowtract.GoogleSql.Core.PathsRun — what the runs of a table with a state have in common

Which statements a run may take, that every one of them makes the same columns, and that a table which has
these columns before a run has them after it.
-/

namespace Flowtract.GoogleSql.Core

/-- 題名: ある実行が取りうる処理は、ふつうの実行の処理（テーブルが無ければ作成、あれば更新）と、許されていれば全件更新の処理であり、それだけである

全件更新が求められたかどうかは入力に含めないので、証明目標は、取りうる処理のすべてについて述べる。全件更新の処理は、テーブルが実行の前に在るかどうかで違うことがあり、
在るときの処理を別に持たなければ、どちらでも同じである。

変数:
* `u` — 実行の前の状態に応じて処理が変わるノード。例: `mart.daily_sales`
* `present` — 実行の前にテーブルがあるか
* `s` — 文の並び -/
theorem Update.segment_iff (u : Update) (present : Bool) (s : Segment) :
    (∃ refresh, u.segment ⟨present, refresh⟩ = s) ↔ s = (if present then u.update else u.create) ∨
      ∃ r, u.refresh = some r ∧ s = if present then u.rebuild.getD r else r := by
  constructor
  · rintro ⟨r, rfl⟩
    unfold Update.segment
    cases u.refresh <;> cases r <;> simp
  · rintro (rfl | ⟨r, h, rfl⟩)
    · exact ⟨false, rfl⟩
    · exact ⟨true, by simp [Update.segment, h]⟩

/-- 題名: 全件更新の処理が作成の処理と同じなら、全件更新が求められた場合に実行する文は、テーブルがまだ無い場合に実行する文と同じである

したがって、作成の処理について示したことは、同じ入力テーブルについて、全件更新にもそのまま使える。作成の処理は、自分のテーブルを読まない。

テーブルが在るときの全件更新の処理を別に持つノードでは、テーブルが無いときについてだけ述べる（`hb`）。

変数:
* `u` — 実行の前の状態に応じて処理が変わるノード。例: Dataform の増分テーブル
* `present` — 実行の前にテーブルがあるか -/
theorem Update.refresh_same {u : Update} (h : u.refresh = some u.create) (present : Bool) (hb : present = true → u.rebuild = none) :
    u.segment ⟨present, true⟩ = u.segment ⟨false, false⟩ := by cases present <;> simp_all [Update.segment]

namespace Stages

theorem typed_update : ∀ {es : Stages} {D : Decls} {vs : Views} {n : String} {u : Update}, typed D vs es = true → (n, .kept u) ∈ es →
    ∃ D' vs', u.create.ok D' vs' [(after n, u.cols)] = true ∧ u.update.ok (D'.set n u.cols) vs' [(after n, u.cols)] = true ∧
      (∀ s, u.refresh = some s → s.ok D' vs' [(after n, u.cols)] = true) ∧ ∀ s, u.rebuild = some s → s.ok (D'.set n u.cols) vs' [(after n, u.cols)] = true
  | [], _, _, _, _, _, hm => nomatch hm
  | (m, x) :: rest, D, vs, n, u, h, hm => by
    rcases List.mem_cons.1 hm with e | hr
    · cases e
      simp only [typed, Bool.and_eq_true] at h
      exact ⟨D, vs, h.1.1.1, h.1.1.2.1, fun s hs => by simpa [hs] using h.1.2, fun s hs => by simpa [hs] using h.1.1.2.2⟩
    · cases x <;> simp only [typed, Bool.and_eq_true] at h <;> exact typed_update h.2 hr

/-- 題名: 型の付いたパイプラインでは、作成・更新・全件更新のどの処理も、文の 1 つで、そのテーブルを同じ列の型の並びで作る

変数:
* `es` — パイプラインのノード
* `n` — 実行の前の状態を持つノードの名前。例: `mart.daily_sales`
* `u` — その処理
* `b` — 場合。例: テーブルがあり、全件更新は求められていない -/
theorem same_columns {D : Decls} {es : Stages} (h : WellTyped D es) {n : String} {u : Update} (hm : (n, u) ∈ es.states) (b : Branch) :
    (after n, u.cols) ∈ (u.segment b).map fun x => (x.1, x.2.cols) := by
  obtain ⟨D', vs', h1, h2, h3, h4⟩ := typed_update h.types (mem_states.1 hm)
  have key : ∀ {D₁ : Decls} {s : Segment}, s.ok D₁ vs' [(after n, u.cols)] = true → (after n, u.cols) ∈ s.map fun x => (x.1, x.2.cols) :=
    fun ok => (Segment.ok_iff.1 ok).2 _ List.mem_cons_self
  rcases u.segment_cases b with e | ⟨-, e⟩ | ⟨s, hs, e⟩ | ⟨-, s, hs, e⟩ <;> rw [e]
  · exact key h1
  · exact key h2
  · exact key (h3 s hs)
  · exact key (h4 s hs)

end Stages

namespace Closure

/-- Every table a run stores has rows of its columns, as they are delivered. -/
theorem runNodes_fits {E : RunWorld} : ∀ (nodes : Closure) {D : Decls} {vs : Views} (st : Nat → Step) (db : Database),
    E.Conforms D.contracts → D.Fits db → typed D vs nodes = true → (nodes.map (·.1)).Nodup →
    (runNodes E vs nodes st db).ok = true → ∀ n q cols, (n, Node.result q cols) ∈ nodes →
    ∃ t, (runNodes E vs nodes st db).db n = some t ∧ ∀ r ∈ t, r.Delivered cols
  | [], _, _, _, _, _, _, _, _, _, _, _, _, h => nomatch h
  | (m, .view p cs) :: rest, D, vs, st, db, hE, hf, ht, hn, ok, n, q, cols, h => by
    simp only [typed, Bool.and_eq_true] at ht
    refine runNodes_fits rest _ _ hE hf ht.2 (List.nodup_cons.1 hn).2 ok n q cols ?_
    rcases List.mem_cons.1 h with h | h
    · cases h
    · exact h
  | (m, .result p cs) :: rest, D, vs, st, db, hE, hf, ht, hn, ok, n, q, cols, h => by
    simp only [typed, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    have hst : ∀ r ∈ (st 0).stored.run ((cs.pick db (vs.plan p)).answer cs (E.at m) db (st 0).choice m).rows, r.Delivered cs := fun r hr =>
      Rel.answer_delivered (hE m) hf (Delivery.pick_type ht.1.1 ht.1.2 db) r (((st 0).stored.perm _).mem_iff.1 hr)
    unfold runNodes at ok ⊢
    simp only at ok ⊢
    split at ok
    · rename_i hok
      simp only [hok, ↓reduceIte]
      rcases List.mem_cons.1 h with h | h
      · cases h
        exact ⟨_, (runNodes_other rest _ _ _ h1).trans (by simp [Database.set]), hst⟩
      · exact runNodes_fits rest (D := D.left m cs) _ _ (by rwa [Decls.left_contracts]) (fits_left hf fun hd r hr => (hst r hr).stored hd) ht.2 h2 ok n q cols h
    · cases ok

end Closure

/-- 題名: 入力テーブルと、実行の前にあるテーブルが、宣言どおりの列の型の行だけを持つなら、成功した実行の後のテーブルも、同じ列の型の行だけを持つ

**A successful run keeps the schema of every table with a state**, whichever case it is: creation, update or full refresh, and whatever nodes
stand before it. What is said of the rows after the run is what is asked of the rows before the next one.

変数:
* `D` — 宣言された入力テーブルと契約
* `es` — パイプラインのノード。例: `mart.daily_sales` だけ
* `n` — 実行の前の状態を持つノードの名前。例: `mart.daily_sales`
* `u` — その処理
* `p` — 場合。例: テーブルがあり、全件更新は求められていない
* `E` — 実行の日と、外部の処理の答え
* `db` — 実行の前のデータベース
* `st` — エンジンの選択
* `t` — 実行の後のテーブルの行 -/
theorem Stages.keeps_schema {D : Decls} {es : Stages} (h : WellTyped D es) {n : String} {u : Update} (hm : (n, u) ∈ es.states)
    (p : String → Branch) {E : RunWorld} (hE : E.Conforms D.contracts) {db : Database} (hf : (es.stateDecls p D).Fits db) (st : Nat → Step)
    (ok : (Closure.runNodes E [] (es.closure p) st db).ok = true) :
    ∃ t, (Closure.runNodes E [] (es.closure p) st db).db (after n) = some t ∧ ∀ r ∈ t, r.Stored u.cols := by
  obtain ⟨x, hx, he⟩ := List.mem_map.1 (same_columns h hm (p n))
  simp only [Prod.mk.injEq] at he
  have hc := h.closure p
  rw [← he.1, ← he.2]
  exact Closure.runNodes_fits (D := es.stateDecls p D) _ st db hE hf hc.types hc.names ok x.1 x.2.rel x.2.delivery
    (List.mem_flatMap.2 ⟨_, mem_states.1 hm, List.mem_map_of_mem hx⟩)

end Flowtract.GoogleSql.Core
