import Flowtract.GoogleSql.Tree.AnsweredRows

/-!
# Flowtract.GoogleSql.Tree.KeptRun — a run whose materialized views give the stored or the computed rows of their own query

The delivered pipeline has, for a materialized view, a query to which the difference between stored and computed values was added
(`Stmt.answered`). What a reader of the view gets is said here without it: a result of the query as the SQL has it, each value as computed or as
stored (`Stmt.Kept`). `Nodes.kept_sim`: whatever such a run does, the converted pipeline permits it.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World RunWorld Row SqlType Value Rel Views Closure Table Database Choice Each)

/-- 意味: マテリアライズドビューの問い合わせ `s` を、テーブル `S` の上で読んだ結果として許されるもの。`s` に許される結果の行の、保存すると変わりうる値のそれぞれが、計算したままか、保存した後の値である。エラーは、`s` のエラーである。 -/
def Stmt.Kept (M : Meaning) (S : Tables) (s : Stmt) : Except Core.Err (List (List Value)) → Prop
  | .ok t => ∃ t₀, Stmt.Ev M S s (.ok t₀) ∧ Each (EitherRow s.output) t₀ t
  | .error e => Stmt.Ev M S s (.error e)

/-- 意味: 名前ごとの、そのビューを読む者か、その計算をする者が受け取ってよいもの。値があれば、渡された木の問い合わせの代わりに、それで述べる。関数の引数は、読む文の名前、読む文に見えるテーブル、結果。 -/
abbrev Giving := String → Option (String → Tables → Except Core.Err (List (List Value)) → Prop)

/-- 意味: `k` の挙げるマテリアライズドビューのそれぞれが、もとの問い合わせの結果を、値ごとに、計算したままか保存した後の値で与えること（`Stmt.Kept`）。`M` は、読む文の名前ごとの、関数の意味。 -/
def keeping (M : String → Meaning) (k : String → Option Stmt) : Giving := fun n => (k n).map fun s r S => s.Kept (M r) S

/-- 意味: 文 `r` に、名前 `n` で見える行として許されるもの。`T` は外部の入力テーブル。`V` の述べるビューは、`V` の許すものを与える。そのほかは、木のとおり（`seen`）。 -/
def keptSeen (V : Giving) (T : Tables) (M : String → Meaning) (r : String) : List (String × Item) → Tables
  | [], n, res => T n res
  | (m, i) :: its, n, res => if n = m then
      match i with
      | .table rows => res = .ok (rows.map store)
      | .view s => ∃ out, (match V m with | some G => G r (keptSeen V T M r its) out | none => Stmt.Ev (M r) (keptSeen V T M r its) s out) ∧ res = out.map (·.map store)
    else keptSeen V T M r its n res

/-- 意味: 文 `n` が計算して書き込んだ内容か、エラー。`V` の述べるビューなら、`V` の許すものを書き込む。 -/
def KeptRan (V : Giving) (S : Tables) (M : String → Meaning) (n : String) (g : Option Core.Gate) (s : Stmt) (r : Except Core.Err (List (List Value))) : Prop :=
  match V n with
  | none => Ran S (M n) [] g s r
  | some G => ∃ res, G n S res ∧ r = res >>= s.written

/-- 意味: ノードを順に実行する（`Nodes.Ev`）。違いは、`V` の述べるビューが、変換の渡した木の結果でなく、`V` の許すものを与えることだけである。 -/
inductive Nodes.KeptEv (V : Giving) (T : Tables) (M : String → Meaning) : List (String × Item) → List Node → Except Core.Err (List (String × Item)) → Prop
  | nil {its} : Nodes.KeptEv V T M its [] (.ok its)
  | view {its n s rest res} : Nodes.KeptEv V T M ((n, .view s) :: its) rest res → Nodes.KeptEv V T M its (⟨n, true, s, none⟩ :: rest) res
  | table {its n s g rest rows res} : KeptRan V (keptSeen V T M n its) M n g s (.ok rows) → Nodes.KeptEv V T M ((n, .table rows) :: its) rest res →
      Nodes.KeptEv V T M its (⟨n, false, s, g⟩ :: rest) res
  | fail {its n s g rest e} : KeptRan V (keptSeen V T M n its) M n g s (.error e) → Nodes.KeptEv V T M its (⟨n, false, s, g⟩ :: rest) (.error e)

/-- 意味: `G` の許すものが、問い合わせ文 `s` に許されるか、`s` がマテリアライズドビューのもので、もとの問い合わせ `s₀` の結果の値のそれぞれを、計算したままか保存した後の値にしたものであること。後のときは、
`s` が、`s₀` に保存した値と計算した値の違いを書き加えたもの（`Stmt.answered`）で、出力の列の型は、どれもその違いを書ける。 -/
def Covered (M : String → Meaning) (G : String → Tables → Except Core.Err (List (List Value)) → Prop) (s : Stmt) : Prop :=
  (∀ r S res, G r S res → Stmt.Ev (M r) S s res) ∨
    ∃ s₀ : Stmt, s.read = s₀.answered.read ∧ (∀ c ∈ s₀.output, ∀ t, c.2.type.sql? = some t → answerable t = true) ∧ ∀ r S res, G r S res → s₀.Kept (M r) S res

/-- 意味: `V` の述べるビューのどれについても、その名前のノードに実行の条件が無く、`V` の許すものが、そのノードの文に収まること（`Covered`）。 -/
def Originals (V : Giving) (M : String → Meaning) (nodes : List Node) : Prop := ∀ x ∈ nodes, ∀ G, V x.name = some G → x.gate = none ∧ Covered M G x.stmt

variable {D0 D : Decls} {C : Core.Decls} {T : Tables} {its : List (String × Item)} {vs : Views} {db0 db : Database} {E : RunWorld} {V : Giving}

theorem Stmt.conv_read {s : Stmt} : s.read.conv D = s.conv D := rfl

/-- What a reader gets of the original query, the query with the difference added gives. -/
theorem Stmt.Kept.answered {w : World} {node : String} {S : Tables} {O : Core.Source} (hE : ∀ n ∈ answerNames, Extern.leaves D.externs (builtin n) = true) (hT : TablesOk D S O) (hw : w.Conforms D.core.contracts) (hS : O.Given D.core)
    {s s₀ : Stmt} (e : s.read = s₀.answered.read) (ha : ∀ c ∈ s₀.output, ∀ t, c.2.type.sql? = some t → answerable t = true) {cols : List (String × SqlType)} {q : Rel} (h : s.conv D = .ok (cols, q)) {ρo : Row}
    (hq : q.DocClean w O node ρo) {res} (hr : s₀.Kept (meaning D w node) S res) : Stmt.Ev (meaning D w node) S s res := by
  rw [← Stmt.conv_read, e, Stmt.conv_read] at h
  rw [← Stmt.ev_read, e, Stmt.ev_read]
  refine (Stmt.answered_permits hE hT hw hS h ha hq res).2 ?_
  cases res <;> exact hr

theorem Covered.ev {M : String → Meaning} {G : String → Tables → Except Core.Err (List (List Value)) → Prop} {w : World} {node : String} {S : Tables} {O : Core.Source} (hM : M node = meaning D w node)
    (hE : ∀ n ∈ answerNames, Extern.leaves D.externs (builtin n) = true) (hT : TablesOk D S O) (hw : w.Conforms D.core.contracts) (hS : O.Given D.core)
    {s : Stmt} (hG : Covered M G s) {cols : List (String × SqlType)} {q : Rel} (h : s.conv D = .ok (cols, q)) {ρo : Row}
    (hq : q.DocClean w O node ρo) {res} (hr : G node S res) : Stmt.Ev (meaning D w node) S s res := by
  rcases hG with hG | ⟨s₀, e, ha, hG⟩
  · exact hM ▸ hG _ _ _ hr
  · exact Stmt.Kept.answered hE hT hw hS e ha h hq (hM ▸ hG _ _ _ hr)

/-- 意味: 途中までのノードを変換した後の、もとの問い合わせで述べた実行（`Nodes.KeptEv`）と中核の側の対応。`Agree` に加えて、読む文に見える行が中核の側の表と同じで、中核の側の表が宣言の型の行を持つこと。 -/
structure KeptAgree (V : Giving) (E : RunWorld) (D0 D : Decls) (C : Core.Decls) (T : Tables) (its : List (String × Item)) (vs : Views) (db0 db : Database) : Prop where
  agree : Agree D0 D C T its vs db0 db
  contracts : D.contracts = D0.contracts
  same : ∀ node, TablesOk D (keptSeen V T (fun n => meaning D0 (E.at n) n) node its) (.over (E.at node) node vs db)
  given : ∀ node, (Core.Source.over (E.at node) node vs db).Given D.core

theorem KeptAgree.view (h : KeptAgree V E D0 D C T its vs db0 db) (hT : TablesOk D0 T db0) (hE : ∀ n ∈ answerNames, Extern.leaves D0.externs (builtin n) = true) {n : String} {s : Stmt} {cols : List (String × SqlType)} {r : Rel}
    (hs : s.conv D = .ok (cols, r)) (h3 : (vs.plan r).type? C [] = some (cols.map (·.2))) (hn : D.tables n = none) (hp : ∀ m ∈ (vs.plan r).tables, m ≠ Core.workName ∧ (C.tables m).isSome)
    (hw : E.Conforms D0.core.contracts) (hk : ∀ G, V n = some G → Covered (fun n => meaning D0 (E.at n) n) G s) :
    KeptAgree V E D0 (D.add n (cols.map (·.1)) (cols.map (·.2))) C T ((n, .view s) :: its) ((n, vs.plan r) :: vs) db0 db where
  agree := h.agree.view hT hs hn hp
  contracts := h.contracts
  same node m l hl ρo hc res hr := by
    by_cases e : m = n
    · subst e
      simp only [Decls.add, ↓reduceIte, Option.some.injEq] at hl; subst hl
      simp only [Core.Source.over, List.lookup_cons, beq_self_eq_true, Option.getD_some] at hc ⊢
      simp only [keptSeen, ↓reduceIte] at hr
      obtain ⟨r', hr, rfl⟩ := hr
      have hT' := h.same node
      have hd := Core.Rel.doc_inline (w := E.at node) (node := node) (vs := vs) (db := db) h.agree.unread r
      have hc' := (hd.2 ρo).2 hc
      replace hr : Stmt.Ev (meaning D (E.at node) node) (keptSeen V T (fun n => meaning D0 (E.at n) n) node its) s r' := by
        cases ho : V m with
        | none => simpa only [ho, meaning_externs h.agree.externs] using hr
        | some G =>
          rw [ho] at hr
          exact (hk G ho).ev (M := fun n => meaning D0 (E.at n) n) (meaning_externs h.agree.externs _ _).symm (by rw [h.agree.externs.1]; exact hE) hT' (by simpa only [Decls.core, h.contracts] using hw node) (h.given node) hs hc' hr
      obtain ⟨t, rfl, h2, h3⟩ := Stmt.sim hs hT' hc' hr
      exact ⟨_, t, rfl, (hd.1 ρo t).1 h2, whole_rows (ns := cols.map (·.1)) h3⟩
    · simp only [Decls.add, e, ↓reduceIte] at hl
      simp only [keptSeen, e, ↓reduceIte] at hr
      simp only [Core.Source.over, List.lookup_cons, beq_eq_false_iff_ne.2 e] at hc ⊢
      exact h.same node m l hl ρo hc res hr
  given node m ts hm o t ht := by
    by_cases e : m = n
    · subst e
      simp only [Core.Source.over, List.lookup_cons, beq_self_eq_true, Option.getD_some] at ht
      have : ts = cols.map (·.2) := by simpa [Decls.core, Decls.add, whole] using hm.symm
      subst this
      exact (vs.plan r).doc_typed (h.agree.contracts ▸ hw node) (.of_fits h.agree.fits) h3 (.inr rfl) ht
    · simp only [Core.Source.over, List.lookup_cons, beq_eq_false_iff_ne.2 e] at ht
      exact h.given node m ts (by simpa [Decls.core, Decls.add, e] using hm) o t ht

theorem KeptAgree.table (h : KeptAgree V E D0 D C T its vs db0 db) (hT : TablesOk D0 T db0) {n : String} {ns : List String} {d : Core.Delivery} {rows : Table}
    (hn : D.tables n = none) (hr : ∀ r ∈ rows, r.Delivered d) :
    KeptAgree V E D0 (D.add n ns d.types) (leaveTable C n d) T ((n, .table rows) :: its) vs db0 (db.set n rows) where
  agree := h.agree.table hn hr
  contracts := h.contracts
  same node m l hl ρo hc res hr' := by
    by_cases e : m = n
    · subst e
      refine (h.agree.table hn hr).tables_ok hT (E.at node) node m l hl ρo hc res ?_
      simpa only [keptSeen, seen, ↓reduceIte] using hr'
    · have hs := h.agree.same_set hn (rows := rows) (E.at node) node e
      simp only [Decls.add, e, ↓reduceIte] at hl
      simp only [keptSeen, e, ↓reduceIte] at hr'
      obtain ⟨t, u, h1, h2, h3⟩ := h.same node m l hl ρo ((hs.2 ρo).2 hc) res hr'
      exact ⟨t, u, h1, (hs.1 ρo u).1 h2, h3⟩
  given node m ts hm o t ht := by
    by_cases e : m = n
    · subst e
      have : ts = d.types := by simpa [Decls.core, Decls.add, whole] using hm.symm
      subst this
      simp only [Core.Source.over, (h.agree.fresh hn).2.1, Option.getD_none, Rel.Doc] at ht
      obtain ⟨u, h1, h2⟩ := ht
      obtain rfl : rows = u := by simpa [Database.set] using h1
      exact fun r hx => (hr r (h2.mem_iff.2 hx)).typed
    · have hs := h.agree.same_set hn (rows := rows) (E.at node) node e
      exact h.given node m ts (by simpa [Decls.core, Decls.add, e] using hm) o t ((hs.1 o t).2 ht)

/-- **Whatever a run does whose materialized views give stored or computed rows of their own queries, the core knows it.** -/
theorem Nodes.kept_sim (hT : TablesOk D0 T db0) (hE : E.Conforms D0.core.contracts) (hN : ∀ n ∈ answerNames, Extern.leaves D0.externs (builtin n) = true) {inv : Database → Prop} :
    ∀ (nodes : List Node) {D : Decls} {C : Core.Decls} {its : List (String × Item)} {vs : Views} {db : Database} {cl : Closure} {res},
    Originals V (fun n => meaning D0 (E.at n) n) nodes → KeptAgree V E D0 D C T its vs db0 db → nodesConv D C vs nodes = .ok cl → (∀ E', E.Varies E' → Closure.Good E' vs cl db inv) →
    Nodes.KeptEv V T (fun n => meaning D0 (E.at n) n) its nodes res →
    ∃ its' D' C' db', res = .ok its' ∧ KeptAgree V E D0 D' C' T its' (Closure.views vs cl) db0 db' ∧ inv db'
  | [], _, _, _, _, _, _, _, _, hA, h, H, hv => by
    cases h; cases hv
    exact ⟨_, _, _, _, rfl, hA, Closure.good_nil.1 (H E (varies_refl E))⟩
  | ⟨n, v, st, g⟩ :: rest, D, C, its, vs, db, cl, res, hK, hA, h, H, hv => by
    obtain ⟨h1, cols, r, cl', h2, h3, h4, hg, h⟩ := nodesConv_cons h
    have hK' : Originals V (fun n => meaning D0 (E.at n) n) rest := fun x hx => hK x (.tail _ hx)
    have hn := hK _ (.head _)
    dsimp only at hn h1 h2
    rcases h with ⟨hx, h5, rfl⟩ | ⟨hx, h5, rfl⟩
    · cases hv with
      | view hv =>
        have := Nodes.kept_sim hT hE hN rest hK' (hA.view hT hN h2 h3 h1 h4 hE fun G e => (hn G e).2) h5 (fun E' hE' => Closure.good_view.1 (H E' hE')) hv
        exact this
      | table => cases hx
      | fail => cases hx
    · dsimp only at hx; subst hx
      let d : Core.Delivery := ⟨cols.map (·.2), st.asRead, g⟩
      have hS := hA.same n
      have one : ∀ {out}, KeptRan V (keptSeen V T (fun n => meaning D0 (E.at n) n) n its) (fun n => meaning D0 (E.at n) n) n g st out →
          ∃ t' : Table, out = .ok t' ∧ (∀ r ∈ t', r.Delivered d) ∧
            ∃ w' ch, (E.at n).Varies w' ∧ ((d.pick db (vs.plan r)).answer d w' db ch n).rows.Perm t' := by
        intro out h0
        unfold KeptRan at h0
        cases ho : V n with
        | none =>
          rw [ho] at h0
          rcases ran_ok (n := n) (w := fun _ : Unit => E.at n) (node := fun _ => n) (M := fun _ => meaning D0 (E.at n) n) hA.agree.fits (fun _ => hS) h2 h3 hg with
            ⟨s', cols', r', k1, k2, k3, k4, k5, k6⟩ | ⟨k5, k6⟩
          · obtain ⟨res0, h6, rfl⟩ := (k6 () _).1 h0
            rw [show d.pick db (vs.plan r) = vs.plan r' from k5]
            rw [← meaning_externs hA.agree.externs] at h6
            exact (hA.agree.computes (hE n) (d := d) k1 k2 k3 k4 fun E' hv ch => by
              have := (Closure.good_table.1 (H _ hv) ch).1
              rwa [k5] at this).2 (by rw [meaning_externs hA.agree.externs]; exact hS) _ h6
          · refine ⟨[], (k6 () _).1 h0, by simp, E.at n, .plain, ⟨rfl, fun s _ _ => ⟨s, rfl, rfl⟩⟩, ?_⟩
            rw [show d.pick db (vs.plan r) = _ from k5]; exact .refl _
        | some G =>
          rw [ho] at h0
          obtain ⟨res0, h6, rfl⟩ := h0
          obtain ⟨rfl, hc⟩ := hn G ho
          obtain ⟨c1, c2⟩ := hA.agree.computes (hE n) (d := d) h2 rfl rfl h3 fun E' hv ch => (Closure.good_table.1 (H _ hv) ch).1
          exact c2 hS _ (hc.ev (M := fun n => meaning D0 (E.at n) n) (meaning_externs hA.agree.externs _ _).symm (by rw [hA.agree.externs.1]; exact hN) hS (by simpa only [Decls.core, hA.contracts] using hE n) (hA.given n) h2 c1 h6)
      cases hv with
      | fail hw => obtain ⟨t', h6, -⟩ := one hw; cases h6
      | table hw hv =>
        obtain ⟨t', h6, h7, w', ch, h8, h9⟩ := one hw
        cases h6
        have := Nodes.kept_sim (inv := inv) hT hE hN rest hK' (hA.table hT h1 h7) h5 (fun E' hE' => good_after rest h5 (H _ (patch_varies hE' h8)) hE' h8 h9) hv
        exact this

theorem Nodes.KeptEv.items {M : String → Meaning} : ∀ {nodes : List Node} {its its' : List (String × Item)}, Nodes.KeptEv V T M its nodes (.ok its') →
    (∀ n ∉ nodes.map (·.name), its'.lookup n = its.lookup n) ∧ ((nodes.map (·.name)).Nodup → ∀ x ∈ nodes, x.isView = false → ∃ rows, its'.lookup x.name = some (.table rows))
  | [], _, _, h => by cases h; simp
  | x :: rest, its, its', h => by
    have step : ∀ {i}, Nodes.KeptEv V T M ((x.name, i) :: its) rest (.ok its') → (x.isView = false → ∃ rows, i = .table rows) →
        (∀ n ∉ (x :: rest).map (·.name), its'.lookup n = its.lookup n) ∧ (((x :: rest).map (·.name)).Nodup → ∀ y ∈ x :: rest, y.isView = false → ∃ rows, its'.lookup y.name = some (.table rows)) := by
      intro i h hi
      obtain ⟨h1, h2⟩ := Nodes.KeptEv.items h
      refine ⟨fun n hn => ?_, fun hd y hy hv => ?_⟩
      · simp only [List.map_cons, List.mem_cons, not_or] at hn
        rw [h1 n hn.2, List.lookup_cons, beq_eq_false_iff_ne.2 hn.1]
      · simp only [List.map_cons, List.nodup_cons] at hd
        rcases List.mem_cons.1 hy with rfl | hy
        · obtain ⟨rows, rfl⟩ := hi hv
          exact ⟨rows, by simp [h1 _ hd.1]⟩
        · exact h2 hd.2 y hy hv
    cases h with
    | view h => exact step h nofun
    | table _ h => exact step h fun _ => ⟨_, rfl⟩

/-- **What is established for the converted pipeline holds for a run whose views give what is said of them apart from the tree**, where that is covered by the tree.

題名: 変換した形式モデルで成り立つことは、ビューの与えるものを、渡された木とは別に述べた実行でも、それが木に収まるなら成り立つ

形式モデルのどの実行も失敗せず、対象の行が `post` を満たすなら、`V` で述べた実行（`Nodes.KeptEv`）も、失敗せず、対象の行は `post` を満たす。`V` の許すものは、そのノードの文に許されるか、もとの問い合わせの結果の値のそれぞれを、計算したままか保存した後の値にしたものである（`Originals`）。

対象が論理ビューのときは、どのノードもビューで、保存するものは無い。

変数:
* `D` — 変換が使う宣言
* `nodes` — 依存の順に並べた、ノードの解析木
* `target` — 対象のノードの名前
* `cl` — 変換した閉包
* `T`、`db` — 外部の入力テーブルの、木の側と形式モデルの側での内容
* `E` — 日付と、外部の処理の答え
* `V` — 木とは別に述べた、ビューの与えるもの
* `res` — ノードを順に実行した後の、名前の内容か、エラー -/
theorem Pipeline.kept_preserved {nodes : List Node} {target : String} {cl : Closure} {post : Table → Prop}
    (h : Pipeline.conv D nodes target = .ok cl) (hE : E.Conforms D.core.contracts) (hf : D.core.Fits db) (hT : TablesOk D T db) (hN : ∀ n ∈ answerNames, Extern.leaves D.externs (builtin n) = true)
    (hK : Originals V (fun n => meaning D (E.at n) n) nodes) (H : ∀ E', E.Varies E' → Closure.Holds E' cl target db post) {res}
    (hv : Nodes.KeptEv V T (fun n => meaning D (E.at n) n) [] nodes res) :
    (∀ x ∈ nodes, x.isView = true) ∨ ∃ its t, res = .ok its ∧ its.lookup target = some (.table t) ∧ post t := by
  have hA : Agree D D D.core T [] [] db db := {
    externs := ⟨rfl, rfl⟩, contracts := rfl, fits := hf
    known := fun n hn => by simpa [Decls.core] using hn
    views := nofun, old := fun _ _ => ⟨rfl, rfl, rfl⟩, new := fun _ hn => absurd rfl hn, tables := nofun }
  have hA' : KeptAgree V E D D D.core T [] [] db db := {
    agree := hA, contracts := rfl
    same := fun node => hA.tables_ok hT (E.at node) node
    given := fun node n ts hm o t ht => (Rel.scan n).doc_typed (node := node) (os := []) (hE node) (.of_fits hf) (by simpa only [Rel.type?] using hm) (.inr rfl) ht }
  unfold Pipeline.conv at h
  split at h
  · rw [bind_ok] at h; obtain ⟨_, h, -⟩ := h; simp at h
  · rename_i x hx
    simp only [refuse_else] at h
    obtain ⟨hw, h⟩ := h
    obtain ⟨n1, -, n3⟩ := nodesConv_names _ h
    obtain rfl : x.name = target := by simpa using List.find?_some hx
    replace hx := List.mem_of_find?_eq_some hx
    cases hb : x.isView with
    | true => exact .inl (by simpa [hb] using hw)
    | false =>
      have hm : (x.name, false) ∈ cl.map fun x => (x.1, x.2.isView) := by rw [n1, ← hb]; exact List.mem_map_of_mem hx
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have g1 : cl.all (·.2.isView) = false := List.all_eq_false.2 ⟨y, hy, by simp [e2]⟩
      have g2 : Closure.hasTable cl x.name = true := List.any_eq_true.2 ⟨y, hy, by simp [e1, e2]⟩
      obtain ⟨its', D', C', db', rfl, a, t, ht, hp⟩ := Nodes.kept_sim hT hE hN nodes hK hA' h (fun E' hE' => (Closure.holds_table g1 g2).1 (H E' hE')) hv
      obtain ⟨rows, hr⟩ := hv.items.2 n3 x hx hb
      obtain rfl : rows = t := Option.some.inj ((a.agree.tables _ _ hr).symm.trans ht)
      exact .inr ⟨_, _, rfl, hr, hp⟩

end Flowtract.GoogleSql.Tree
