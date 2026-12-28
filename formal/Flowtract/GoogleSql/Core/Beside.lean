import Flowtract.GoogleSql.Core.Paths
import Flowtract.GoogleSql.Core.Tables

/-!
# Flowtract.GoogleSql.Core.Beside — a table written beside the pipeline

`Closure.run_aside` speaks about one closure and asks that no statement but those that write a table read it. Here that is read off the names of the stages, for every
case of a run at once: `Stages.aside_run`.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: ノードの処理 `s` の、どの場合のどの文も、`W` の名前を読まないか、`W` の名前のテーブルを作ること。
ビューとクエリ 1 つのノードは、`W` の名前を読まない。例: `W` は、監査の記録のテーブルと、その版の名前。 -/
def Stage.keepsOut (W : List String) : Stage → Bool
  | .result q d => !(d.readsBy Rel.tables q).any W.contains
  | .view q _ | .cached q _ => !q.tables.any W.contains
  | .script s _ => made s
  | .kept u => made u.create && made u.update && u.refresh.all made && u.rebuild.all made
where made (s : Segment) : Bool := s.all fun x => W.contains x.1 || !x.2.reads.any W.contains

variable {target : String}

namespace Closure

/-- What `Aside` asks, without the views written out: no node but those that make a table of `W` reads one, and no view does. -/
def Apart (W : String → Prop) : Closure → Prop
  | [] => True
  | (_, .view q _) :: rest => (∀ m ∈ q.tables, ¬ W m) ∧ Apart W rest
  | (n, .result q d) :: rest => (W n ∨ ∀ m ∈ d.readsBy Rel.tables q, ¬ W m) ∧ Apart W rest

/-- 題名: 問い合わせとその読むビューのどれも `W` のテーブルを読まなければ、ビューを展開した問い合わせも読まない -/
theorem inline_apart {W : String → Prop} {v : String → Option Rel} (h : ∀ n p, v n = some p → ∀ m ∈ p.tables, ¬ W m) :
    ∀ q : Rel, (∀ m ∈ q.tables, ¬ W m) → ∀ m ∈ (q.inline v).tables, ¬ W m := by
  intro q
  induction q generalizing W v with
  | scan n =>
    intro hq
    show ∀ m ∈ ((v n).getD (.scan n)).tables, ¬ W m
    cases hv : v n with
    | none => exact hq
    | some p => exact h n p hv
  | values => exact fun hq => hq
  | filter _ q ih | project _ q ih | unnest _ _ q ih | distinct q ih | limit _ _ q ih | agg _ _ q ih | window _ _ _ _ q ih | call _ _ _ q ih
  | rowwise _ _ _ _ q ih | table _ _ q ih => exact ih h
  | join _ _ _ _ l r il ir | union l r il ir | apply _ _ l r il ir =>
    intro hq m hm
    simp only [Rel.tables, Rel.inline, List.mem_append] at hq hm
    exact hm.elim (il h (fun m hm => hq m (.inl hm)) m) (ir h (fun m hm => hq m (.inr hm)) m)
  | recur _ b st ib is =>
    intro hq m hm
    simp only [Rel.tables, Rel.inline, List.mem_append, List.mem_filter, decide_eq_true_eq] at hq hm
    rcases hm with hm | ⟨hm, hw⟩
    · exact ib h (fun m hm => hq m (.inl hm)) m hm
    · -- the working table is no table of the pipeline; whether it has a name of `W` does not matter here
      have key := is (W := fun m => W m ∧ m ≠ workName) (v := fun n => if n = workName then none else v n) (fun n p hp m hm hc => by
        split at hp
        · cases hp
        · exact h n p hp m hm hc.1) (fun m hm hc => hq m (.inr ⟨hm, hc.2⟩) hc.1) m hm
      exact fun hc => key ⟨hc, hw⟩

/-- 題名: 書かれた名前のうえで離れていれば、ビューを展開しても離れている -/
theorem Apart.aside {W : String → Prop} : ∀ (nodes : Closure) {vs : Views}, Apart W nodes → (∀ n p, vs.lookup n = some p → ∀ m ∈ p.tables, ¬ W m) → Aside W vs nodes
  | [], _, _, _ => trivial
  | (n, .view q _) :: rest, vs, h, hv => by
    have hq : ∀ m ∈ (vs.plan q).tables, ¬ W m := inline_apart hv q h.1
    refine ⟨.inr hq, Apart.aside rest h.2 fun k p hp => ?_⟩
    by_cases hk : k = n
    · simp only [hk, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hp
      exact hp ▸ hq
    · exact hv k p (by simpa [List.lookup_cons, beq_eq_false_iff_ne.2 hk] using hp)
  | (n, .result q d) :: rest, vs, h, hv => by
    refine ⟨h.1.imp id fun hq m hm => ?_, Apart.aside rest h.2 hv⟩
    rcases List.mem_append.1 hm with hm | hm
    · exact inline_apart hv q (fun m hm => hq m (List.mem_append_left _ hm)) m hm
    · exact hq m (List.mem_append_right _ hm)

/-- 意味のうえで離れたビューだけの閉包では、対象の問い合わせは `W` を読まない。 -/
theorem Aside.views {W : String → Prop} {plan : Rel} : ∀ (nodes : Closure) {vs : Views}, nodes.all (·.2.isView) = true → Apart W nodes →
    (∀ n p, vs.lookup n = some p → ∀ m ∈ p.tables, ¬ W m) → (views vs nodes).lookup target = some plan → ∀ m ∈ plan.tables, ¬ W m
  | [], _, _, _, hv, h => hv _ _ h
  | (_, .result ..) :: _, _, ha, _, _, _ => by simp [Node.isView] at ha
  | (n, .view q _) :: rest, vs, ha, hr, hv, h => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    refine Aside.views rest ha.2 hr.2 (fun k p hp => ?_) h
    by_cases hk : k = n
    · simp only [hk, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hp
      exact hp ▸ inline_apart hv q hr.1
    · exact hv k p (by simpa [List.lookup_cons, beq_eq_false_iff_ne.2 hk] using hp)

theorem Apart.append {W : String → Prop} {a b : Closure} (h : Apart W a) (h' : Apart W b) : Apart W (a ++ b) := by
  induction a with
  | nil => exact h'
  | cons x rest ih =>
    obtain ⟨n, x⟩ := x
    cases x <;> exact ⟨h.1, ih h.2⟩

/-- `Closure.run_aside`, for a closure of views as well.

題名: `W` を作らないどの処理も `W` を読まず、どのビューも読まなければ、パイプラインの渡す行は、実行の前に `W` に何があるかによらない -/
theorem Apart.run {E : RunWorld} {W : String → Prop} {nodes : Closure} {st : Nat → Step} {db db' : Database} (hr : Apart W nodes) (ht : ¬ W target)
    (hd : ∀ n, ¬ W n → db n = db' n) (he : (Closure.run E nodes target st db).errs = []) (he' : (Closure.run E nodes target st db').errs = []) :
    (Closure.run E nodes target st db').rows = (Closure.run E nodes target st db).rows := by
  cases hv : nodes.all (·.2.isView) with
  | false => exact run_aside (hr.aside nodes nofun) ht hv hd he he'
  | true =>
    unfold Closure.run
    simp only [hv, ↓reduceIte]
    split
    · rename_i q hq
      have := Aside.views nodes (vs := []) hv hr (fun _ _ h => by cases h) hq
      rw [Rel.answer_congr (Rel.run_tables (E.at target) q (fun m hm => hd m (this m hm)) (st 0).choice target)]
    · rfl

end Closure

theorem Stage.keepsOut.closure {W : List String} {s : Segment} (h : made W s = true) : Closure.Apart (· ∈ W) s.closure := by
  induction s with
  | nil => trivial
  | cons x rest ih =>
    simp only [made, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, Bool.not_eq_true', List.any_eq_false] at h
    exact ⟨h.1, ih (by simpa [made] using h.2)⟩

/-- 題名: 名前のうえで `W` から離れたノードは、どの場合の閉包でも離れている -/
theorem Stage.keepsOut_apart {W : List String} {s : Stage} (h : s.keepsOut W = true) (n : String) (b : Branch) : Closure.Apart (· ∈ W) (s.closure n b) := by
  cases s with
  | result q d =>
    simp only [keepsOut, Bool.not_eq_true', List.any_eq_false, List.contains_iff_mem] at h
    exact ⟨.inr h, trivial⟩
  | view q _ =>
    simp only [keepsOut, Bool.not_eq_true', List.any_eq_false, List.contains_iff_mem] at h
    exact ⟨h, trivial⟩
  | cached q _ =>
    simp only [keepsOut, Bool.not_eq_true', List.any_eq_false, List.contains_iff_mem] at h
    exact ⟨.inr fun m hm => h m (by simpa [Delivery.reads] using hm), h, trivial⟩
  | script s _ => exact keepsOut.closure h
  | kept u =>
    simp only [keepsOut, Bool.and_eq_true, Option.all_eq_true] at h
    obtain ⟨h, hw⟩ := h
    refine keepsOut.closure ?_
    unfold Update.segment
    have hu : keepsOut.made W (if b.present then u.update else u.create) = true := by
      split
      · exact h.1.2
      · exact h.1.1
    dsimp only
    split
    · cases hr : u.refresh with
      | none => exact hu
      | some r =>
        show keepsOut.made W (if b.present then u.rebuild.getD r else r) = true
        split
        · cases hb : u.rebuild with
          | none => exact h.2 r hr
          | some w => exact hw w hb
        · exact h.2 r hr
    · exact hu

/-- **What is written beside the pipeline has no influence on what the pipeline delivers, in any case of a run.**

題名: どのノードも `W` のテーブルを、それを作る文のほかでは読まなければ、どの場合の実行でも、対象の行は、実行の前に `W` のテーブルに何があるかによらない

述べていないこと: エラー（`Closure.run_aside` と同じ）。

変数:
* `W` — パイプラインの外に書くテーブルと、その版の名前。例: `p.log.audit`
* `es` — パイプライン
* `c` — ノードごとの場合（作成、更新、全件更新）
* `target` — 対象の名前。`W` に無い
* `E` — 実行の世界
* `st` — 実行の途中の選択
* `db`、`db'` — `W` のほかでは同じ 2 つの入力 -/
theorem Stages.aside_run {W : List String} : ∀ {es : Stages}, (∀ x ∈ es, x.2.keepsOut W = true) → ∀ (c : String → Branch) {target : String}, target ∉ W →
    ∀ {E : RunWorld} {st : Nat → Step} {db db' : Database}, (∀ n, n ∉ W → db n = db' n) → (Closure.run E (es.closure c) target st db).errs = [] →
      (Closure.run E (es.closure c) target st db').errs = [] → (Closure.run E (es.closure c) target st db').rows = (Closure.run E (es.closure c) target st db).rows := by
  intro es h c target ht E st db db' hd he he'
  have key : ∀ es : Stages, (∀ x ∈ es, x.2.keepsOut W = true) → Closure.Apart (· ∈ W) (es.closure c) := by
    intro es
    induction es with
    | nil => exact fun _ => trivial
    | cons x rest ih =>
      intro h
      show Closure.Apart _ (x.2.closure x.1 (c x.1) ++ Stages.closure rest c)
      exact (Stage.keepsOut_apart (h x List.mem_cons_self) _ _).append (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
  exact (key es h).run ht hd he he'

end Flowtract.GoogleSql.Core
