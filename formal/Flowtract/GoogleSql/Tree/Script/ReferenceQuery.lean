import Flowtract.GoogleSql.Tree.Script.ReferenceAssign
import Flowtract.GoogleSql.Tree.Script.Fields
import Flowtract.GoogleSql.Tree.PlainSet

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceQuery — the query the reader makes for an assignment computes what was read

`assignOf` turns the query of the values into the statement that fills the tables of variables: the expressions are computed one after the other, each gets the type of its variable, and a NULL without a type takes
that type. `computes_assignOf` shows that all this computes the expressions `wrapped`: the ones of the query, inside the CAST that is needed.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)

/-- 意味: 列 `c` の式 `e` の値を、型 `t` の変数に入れるときの式。型が違えば CAST を付け、型を書かない NULL は、その型の NULL になる。 -/
def wrappedAs (q : Stmt) (c : Col) (e : Expr) (t : Ty) : Expr := if c.type = t then e else if q.nullAt c then nullOf t else .cast t e false

/-- 意味: 問い合わせ `q` の式を、順に、型 `ts` の変数に入れるときの式。 -/
def wrapped (q : Stmt) (cs : List (Col × Expr)) (ts : List Ty) : List Expr := (cs.zip ts).map fun x => wrappedAs q x.1.1 x.1.2 x.2

/-- **What is asked of the query of the values.** All of it can be computed from the query.

意味: 問い合わせ `q` が、1 行だけの走査から、式 `cs` を並べて、その順に返すもので、列の番号が重ならず、式の型が列の型で、どの型にも値の意味があること。 -/
structure Values? (q : Stmt) (cs : List (Col × Expr)) (g : Head) : Prop where
  scan : ∃ h, q.scan = .project h cs (.singleRow g) ∧ h.all = cs.map (·.1)
  output : q.output.map (·.2) = cs.map (·.1)
  ids : (cs.map (·.1.id)).Nodup
  types : ∀ c ∈ cs, c.1.type.sql?.isSome = true ∧ c.2.type = c.1.type

theorem vals_at {r : Asn} : ∀ {cs : List Col} {vs : List Value} {c : Col} {v : Value}, r.vals (cs.map (·.id)) = some vs → (c, v) ∈ cs.zip vs → r c.id = some v
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | _ :: _, _ :: _, _, _, h, hm => by
    obtain ⟨h1, h2⟩ := vals_iff.1 h
    rcases List.mem_cons.1 hm with e | hm
    · cases e; exact h1
    · exact vals_at (vals_iff.2 h2) hm

theorem null_expr {q : Stmt} {cs : List (Col × Expr)} {g : Head} (hq : Values? q cs g) {c : Col} {e : Expr} (hm : (c, e) ∈ cs) (h : q.nullAt c = true) : ∃ f, e = .lit (.simple "INT64") .null false f := by
  obtain ⟨hd, hs, _⟩ := hq.scan
  unfold Stmt.nullAt at h
  rw [hs] at h
  simp only [Option.any_eq_true] at h
  obtain ⟨x, h1, h2⟩ := h
  have h3 : x = (c, e) := by
    have h4 := List.mem_of_find?_eq_some h1
    have h5 : x.1 = c := by simpa using List.find?_some h1
    have : ∀ {l : List (Col × Expr)}, (l.map (·.1.id)).Nodup → ∀ {x y}, x ∈ l → y ∈ l → x.1.id = y.1.id → x = y := by
      intro l
      induction l with
      | nil => exact fun _ _ _ h => by cases h
      | cons a l ih =>
        intro hn x y hx hy e
        simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
        rcases List.mem_cons.1 hx with h1 | hx <;> rcases List.mem_cons.1 hy with h2 | hy
        · rw [h1, h2]
        · exact absurd (h1 ▸ e.symm) (hn.1 y hy)
        · exact absurd (h2 ▸ e) (hn.1 x hx)
        · exact ih hn.2 hx hy e
    exact this hq.ids h4 hm (by rw [h5])
  subst h3
  dsimp only at h2
  split at h2
  · exact ⟨_, rfl⟩
  · cases h2

/-- 題名: 列を 1 つずつ計算する走査の上で、その列を、変数の型にして入れる代入は、列の式を、変数の型にしたものを計算する

変数:
* `q` — 値の問い合わせ
* `cs` — 列と式
* `g` — 1 行だけの走査の列
* `a` — 代入
* `ts` — 変数の型 -/
theorem computes_given {q : Stmt} {cs : List (Col × Expr)} {g : Head} (hq : Values? q cs g) {a : Assign} {ts : List Ty} (ht : ts.length = cs.length) (hscan : a.scan = layered (.singleRow g) cs)
    (hcl : a.cols.length = cs.length) (hvals : a.values = (cs.zip ts).map fun x => q.given x.1.1 x.2) (hids : (a.cols.map (·.id)).Nodup) (htypes : ∀ c ∈ a.cols, c.type.sql?.isSome = true) :
    Computes a (wrapped q cs ts) := by
  have hsql : ∀ c ∈ cs, c.1.type.sql?.isSome = true := fun c hc => (hq.types c hc).1
  intro N T
  -- one value in the row of the computed columns
  have given : ∀ {r : Asn} {c : Col} {e : Expr} {t : Ty} {w : Value}, (c, e) ∈ cs → r c.id = some w →
      (c.type = t → Expr.Ev N (.mk T []) .empty r (q.given c t) (.ok w)) ∧ (c.type ≠ t → q.nullAt c = true → Expr.Ev N (.mk T []) .empty r (q.given c t) (.ok none)) ∧
        (c.type ≠ t → q.nullAt c = false → ∀ res, N.cast e.type t false w res → Expr.Ev N (.mk T []) .empty r (q.given c t) res) := by
    intro r c e t w hm hr
    unfold Stmt.given
    refine ⟨fun h => by rw [ite_eq_left h]; exact .col hr, fun h h1 => by rw [ite_eq_right h, h1, ite_eq_left rfl]; exact .lit rfl, fun h h1 res h2 => ?_⟩
    rw [ite_eq_right h, h1, ite_eq_right (by simp)]
    exact .cast (.col hr) (by rw [show (Expr.col c false).type = c.type from rfl, ← (hq.types _ hm).2]; exact h2)
  -- the values of the query, and from them those of the statement
  have split : ∀ {cs' : List (Col × Expr)} {ts : List Ty} {vs : List Value}, (∀ c ∈ cs', c ∈ cs) → ts.length = cs'.length → Exprs.Ev N (.mk T []) .empty .empty (wrapped q cs' ts) (.ok vs) →
      ∃ ws, Exprs.Ev N (.mk T []) .empty .empty (cs'.map (·.2)) (.ok ws) ∧ ∀ r : Asn, r.vals (cs'.map (·.1.id)) = some ws → Exprs.Ev N (.mk T []) .empty r ((cs'.zip ts).map fun x => q.given x.1.1 x.2) (.ok vs) := by
    intro cs'
    induction cs' with
    | nil => intro ts vs _ _ h; cases h; exact ⟨[], .nil, fun _ _ => .nil⟩
    | cons c cs' ih =>
      intro ts vs hc hl h
      match ts, hl with
      | t :: ts, hl =>
      obtain ⟨c, e⟩ := c
      cases h with
      | cons h1 h2 =>
        rename_i v vs
        obtain ⟨ws, h3, h4⟩ := ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)) (by simpa using hl) h2
        have hm := hc _ List.mem_cons_self
        obtain ⟨w, h5, h6⟩ : ∃ w, Expr.Ev N (.mk T []) .empty .empty e (.ok w) ∧ ∀ r : Asn, r c.id = some w → Expr.Ev N (.mk T []) .empty r (q.given c t) (.ok v) := by
          simp only [wrappedAs] at h1
          split at h1
          · rename_i h7; exact ⟨v, h1, fun r hr => (given hm hr).1 h7⟩
          · rename_i h7
            split at h1
            · rename_i h8
              obtain ⟨f, rfl⟩ := null_expr hq hm h8
              cases h1 with | lit h1 => cases h1; exact ⟨none, .lit rfl, fun r hr => (given hm hr).2.1 h7 h8⟩
            · rename_i h8
              cases h1 with | cast h1 h9 => exact ⟨_, h1, fun r hr => (given hm hr).2.2 h7 (by simpa using h8) _ h9⟩
        refine ⟨w :: ws, .cons h5 h3, fun r hr => ?_⟩
        obtain ⟨h7, h8⟩ := vals_iff.1 hr
        exact .cons (h6 r h7) (h4 r (vals_iff.2 h8))
  have done : ∀ {ws vs : List Value}, Exprs.Ev N (.mk T []) .empty .empty (cs.map (·.2)) (.ok ws) → (∀ r : Asn, r.vals (cs.map (·.1.id)) = some ws → Exprs.Ev N (.mk T []) .empty r a.values (.ok vs)) →
      Stmt.Ev N T a.query (.ok [vs]) := by
    intro ws vs h1 h2
    obtain ⟨r, h3, h4⟩ := (layered_permits (g := g) hq.ids hsql).1 ws h1
    exact (Assign.query_iff hids (by rw [hvals, hcl]; simp [ht]) htypes).2 ⟨r, by rw [hscan]; exact h3, h2 r h4⟩
  refine ⟨fun vs h => ?_, fun hr x h => ?_⟩
  · obtain ⟨ws, h1, h2⟩ := split (fun _ h => h) ht h
    exact done h1 fun r hr => by rw [hvals]; exact h2 r hr
  · -- every written expression has a result
    have each : ∀ x ∈ cs.zip ts, ∃ r, Expr.Ev N (.mk T []) .empty .empty x.1.2 r := fun x hx => by
      obtain ⟨r, h1⟩ := hr _ (List.mem_map_of_mem hx)
      simp only [wrappedAs] at h1
      split at h1
      · exact ⟨r, h1⟩
      · split at h1
        · rename_i h8
          obtain ⟨f, e⟩ := null_expr hq (c := x.1.1) (e := x.1.2) (List.of_mem_zip hx).1 h8
          rw [e]; exact ⟨_, .lit rfl⟩
        · cases h1 with
          | cast h1 _ => exact ⟨_, h1⟩
          | castErr h1 => exact ⟨_, h1⟩
    have every : ∀ c ∈ cs, ∃ r, Expr.Ev N (.mk T []) .empty .empty c.2 r := fun c hc => by
      have : c ∈ (cs.zip ts).map (·.1) := by rw [List.map_fst_zip (Nat.le_of_eq ht.symm)]; exact hc
      obtain ⟨x, h1, rfl⟩ := List.mem_map.1 this
      exact each x h1
    have low : ∀ {y}, Exprs.Ev N (.mk T []) .empty .empty (cs.map (·.2)) (.error y) → ∃ z, Stmt.Ev N T a.query (.error z) := fun h => by
      obtain ⟨z, h1⟩ := (layered_permits (g := g) hq.ids hsql).2 _ every h
      exact ⟨z, .err (.input (List.mem_singleton.2 rfl) (by rw [hscan]; exact h1))⟩
    have one : ∀ {es : List Expr}, Exprs.Ev N (.mk T []) .empty .empty es (.error x) → ∃ e ∈ es, Expr.Ev N (.mk T []) .empty .empty e (.error x) := fun h => by
      cases h with | err hm h => exact ⟨_, hm, h⟩
    obtain ⟨_, hm, h⟩ := one h
    · obtain ⟨⟨⟨c, e⟩, t⟩, hx, rfl⟩ := List.mem_map.1 hm
      have hc := (List.of_mem_zip hx).1
      have bad : ∀ {y}, Expr.Ev N (.mk T []) .empty .empty e (.error y) → ∃ z, Stmt.Ev N T a.query (.error z) := fun h => low (.err (List.mem_map_of_mem (f := (·.2)) hc) h)
      simp only [wrappedAs] at h
      split at h
      · exact bad h
      · rename_i h7
        split at h
        · cases h
        · rename_i h8
          cases h with
          | castErr h => exact bad h
          | cast h h9 =>
            rcases row_or_error (es := cs.map (·.2)) (cs := cs.map (·.1)) (fun e he => by obtain ⟨c, h1, rfl⟩ := List.mem_map.1 he; exact every c h1) (by simp) (c := c) (e := e)
              (by simpa [List.zip_map, List.zip_eq_zipWith] using hc) h with ⟨ws, h1, h2, h3⟩ | ⟨y, h1⟩
            · obtain ⟨r, h4, h5⟩ := (layered_permits (g := g) hq.ids hsql).1 ws h1
              refine ⟨x, .err (.projectErr (by rw [hscan]; exact h4) (.err List.mem_cons_self ?_))⟩
              rw [List.map_snd_zip (by rw [hvals, hcl]; simp [ht])]
              refine .err (a := q.given c t) (by rw [hvals]; exact List.mem_map_of_mem (f := fun x : (Col × Expr) × Ty => q.given x.1.1 x.2) hx) ((given hc (vals_at (cs := cs.map (·.1)) (by simpa [Function.comp_def] using h5) h3)).2.2 h7 (by simpa using h8) _ h9)
            · exact low h1

/-- 題名: 変数の値の問い合わせから作った代入は、問い合わせの式を、変数の型にしたものを計算する

変数:
* `q` — 値の問い合わせ
* `cs` — 列と式
* `g` — 1 行だけの走査の列
* `tables` — 変数のテーブル
* `names` — 変数の名前
* `ts` — 変数の型 -/
theorem computes_assignOf {q : Stmt} {cs : List (Col × Expr)} {g : Head} (hq : Values? q cs g) {tables names : List String} {ts : List Ty} (hn : names.length = cs.length) (ht : ts.length = cs.length)
    (hts : ∀ t ∈ ts, t.sql?.isSome = true) : Computes (assignOf tables names ts q) (wrapped q cs ts) := by
  obtain ⟨hd, hs, ha⟩ := hq.scan
  have hol : q.output.length = cs.length := by simpa using congrArg List.length hq.output
  let a := assignOf tables names ts q
  have hscan : a.scan = layered (.singleRow g) cs := by simp only [a, assignOf, hs, ha, ite_eq_left]
  have hcl : a.cols.length = cs.length := by simp [a, assignOf, hn, ht]
  have hvals : a.values = (cs.zip ts).map fun x => q.given x.1.1 x.2 := by
    have : a.values = ((q.output.map (·.2)).zip ts).map fun x => q.given x.1 x.2 := by simp [a, assignOf, List.zip_map_left, Function.comp_def]
    rw [this, hq.output]; simp [List.zip_map_left, Function.comp_def]
  have hids : (a.cols.map (·.id)).Nodup := by
    have : a.cols.map (·.id) = ((names.zip ts).zipIdx.map (·.2)).map (((q.scan.head.all ++ q.output.map (·.2)).map (·.id)).foldl max 0 + 1 + ·) := by
      simp only [a, assignOf, List.map_map]
      exact List.map_congr_left fun _ _ => rfl
    rw [this, List.zipIdx_map_snd]
    exact List.Pairwise.map _ (fun a b (hab : a ≠ b) h => hab (Nat.add_left_cancel h)) List.nodup_range'
  have htypes : ∀ c ∈ a.cols, c.type.sql?.isSome = true := by
    intro c hc
    simp only [a, assignOf, List.mem_map] at hc
    obtain ⟨⟨⟨n, t⟩, k⟩, h1, rfl⟩ := hc
    exact hts t (List.of_mem_zip (List.fst_mem_of_mem_zipIdx h1)).2
  exact computes_given hq ht hscan hcl hvals hids htypes

end Flowtract.GoogleSql.Tree.Reference
