import Flowtract.GoogleSql.Tree.Say.Makes
import Flowtract.GoogleSql.Tree.Script.Fields
import Flowtract.GoogleSql.Tree.PlainSet
import Flowtract.GoogleSql.Tree.AgainMean

/-!
# What DECLARE and SET do, from the copy of the answer

For a variable Flowtract asks the analyzer for the query of its value: `SELECT CAST(e AS T), (e)`, `SELECT (e)`, `SELECT (e1), (e2)`. So the copy of the statement is a query. Here it is said what the assignment that is made of it does, by the results
of that query: the variables get its values, converted to their types, and where the query or a conversion can fail, the assignment can fail. What the written DECLARE and SET mean, and that a read assignment with the written values does this, is
stated without the reader in `Script/ReferenceAssign.lean` (`sim_declares`, `sim_sets`, `sim_fields`).

Shared with the reader, so that an error there is not noticed here: `Stmt.nullAt`, which says of which column the value is a NULL without a type.
-/

namespace Flowtract.GoogleSql.Tree.Change
open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core Flowtract.Proto

/-- 意味: 問い合わせ `q` の列 `c` の値 `u` が、型 `t` の変数に、`v` として入ること。型が同じなら同じ値、型を書かない NULL なら NULL、ほかでは、CAST の与える値。 -/
def Enters (M : Meaning) (q : Stmt) (c : Col) (t : Ty) (u v : Value) : Prop :=
  (c.type = t ∧ v = u) ∨ (c.type ≠ t ∧ q.nullAt c = true ∧ v = none) ∨ (c.type ≠ t ∧ q.nullAt c = false ∧ M.cast c.type t false u (.ok v))

/-- 意味: 問い合わせ `q` の列 `c` の値 `u` を、型 `t` の変数に入れるための変換が、`e` で失敗しうること。 -/
def Rejects (M : Meaning) (q : Stmt) (c : Col) (t : Ty) (u : Value) (e : Err) : Prop := c.type ≠ t ∧ q.nullAt c = false ∧ M.cast c.type t false u (.error e)

/-- 意味: 代入 `a` が、問い合わせ `q` の値を、順に、型 `types` の変数のテーブル `tables` に入れること。

* 問い合わせが 1 行の値 `us` を返しうるなら、代入は、それを変数の型にした値を入れうる。
* その変換が失敗しうるなら、代入も失敗しうる。
* 問い合わせが失敗しうるなら、代入も失敗しうる。ただし、並んだ式のどれかに、許される結果が 1 つも無いときは、何も言わない。 -/
def Fills (q : Stmt) (tables : List String) (types : List Ty) (a : Assign) : Prop :=
  a.tables = tables ∧ a.cols.map (·.type) = types ∧ ∀ (M : Meaning) (T : Tables),
    (∀ us vs, Stmt.Ev M T q (.ok [us]) → Each (fun (x : ((String × Col) × Ty) × Value) v => Enters M q x.1.1.2 x.1.2 x.2 v) ((q.output.zip types).zip us) vs → Stmt.Ev M T a.query (.ok [vs])) ∧
    (∀ us x u e, Stmt.Ev M T q (.ok [us]) → (x, u) ∈ (q.output.zip types).zip us → Rejects M q x.1.2 x.2 u e → ∃ e', Stmt.Ev M T a.query (.error e')) ∧
    (∀ e, Stmt.Ev M T q (.error e) → (∀ h cs g, q.scan = .project h cs (.singleRow g) → ∀ c ∈ cs, ∃ r, Expr.Ev M (.mk T []) .empty .empty c.2 r) → ∃ e', Stmt.Ev M T a.query (.error e'))

/-- 意味: 1 行だけの走査から式を並べる問い合わせで、列の番号が重ならず、どの型にも値の意味があること。Flowtract が変数の値のために書く問い合わせの答えは、この形である。 -/
def Laid (q : Stmt) : Prop := ∀ h cs g, q.scan = .project h cs (.singleRow g) → (cs.map (·.1.id)).Nodup ∧ ∀ c ∈ cs, c.1.type.sql?.isSome = true

theorem one_row {M : Meaning} {T : Tables} {q : Stmt} {us : List Value} (h : Stmt.Ev M T q (.ok [us])) : ∃ r, Scan.Ev M (.mk T []) .empty q.scan (.ok [r]) ∧ r.vals (q.output.map (·.2.id)) = some us := by
  generalize hr : (Except.ok [us] : Except Err (List (List Value))) = res at h
  cases h with
  | err => cases hr
  | rows h1 h2 h3 =>
    cases hr
    cases List.perm_singleton.1 h3.symm
    obtain ⟨r, rs, rfl, h4, h5⟩ := each_cons (Each.flip (each_mapM.1 h2))
    cases rs with
    | cons => exact h5.elim
    | nil => exact ⟨r, h1, h4⟩

/-- The scan of the assignment gives the values of the query, whichever of the two forms it has. -/
theorem same_row {M : Meaning} {T : Tables} {q : Stmt} {us : List Value} {tables names : List String} {types : List Ty} (hq : Laid q) (h : Stmt.Ev M T q (.ok [us])) :
    ∃ r, Scan.Ev M (.mk T []) .empty (assignOf tables names types q).scan (.ok [r]) ∧ r.vals (q.output.map (·.2.id)) = some us := by
  obtain ⟨r, h1, h2⟩ := one_row h
  unfold assignOf
  dsimp only
  split
  · rename_i h' cs g hs
    split
    · rename_i ha
      obtain ⟨hn, ht⟩ := hq _ _ _ hs
      rw [hs] at h1
      cases h1 with
      | project h3 h4 h5 =>
        cases h3
        cases h4 with
        | cons h6 h7 =>
          rename_i ws _
          cases h7
          obtain ⟨b, h8, h9⟩ := (layered_permits (g := g) hn ht).1 ws h6
          refine ⟨b, h8, ?_⟩
          have h10 := List.perm_singleton.1 (delivered_perm h5)
          cases h10
          refine vals_iff.2 (Each.mono (fun i u hi => ?_) (vals_iff.1 h2))
          simp only [Asn.only, Asn.with, Asn.empty] at hi
          split at hi
          · rw [Option.or_none] at hi
            exact (of_vals_at h9 _ (Classical.byContradiction fun hm => by rw [of_absent hm] at hi; cases hi)).symm.trans hi
          · cases hi
    · rw [← hs]; exact ⟨r, h1, h2⟩
  · exact ⟨r, h1, h2⟩

theorem given_enters {M : Meaning} {T : Tables} {q : Stmt} {c : Col} {t : Ty} {r : Asn} {u : Value} (hr : r c.id = some u) :
    (∀ v, Enters M q c t u v → Expr.Ev M (.mk T []) .empty r (q.given c t) (.ok v)) ∧ ∀ e, Rejects M q c t u e → Expr.Ev M (.mk T []) .empty r (q.given c t) (.error e) := by
  unfold Stmt.given
  refine ⟨fun v h => ?_, fun e h => ?_⟩
  · rcases h with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, h3⟩
    · rw [ite_eq_left h1]; exact .col hr
    · rw [ite_eq_right h1, ite_eq_left h2]; exact .lit rfl
    · rw [ite_eq_right h1, h2, ite_eq_right (by simp)]; exact .cast (.col hr) h3
  · obtain ⟨h1, h2, h3⟩ := h
    rw [ite_eq_right h1, h2, ite_eq_right (by simp)]; exact .cast (.col hr) h3

theorem assignOf_types {tables names : List String} {types : List Ty} {q : Stmt} (h : names.length = types.length) : (assignOf tables names types q).cols.map (·.type) = types := by
  simp only [assignOf, List.map_map]
  refine Eq.trans (b := ((names.zip types).zipIdx.map (·.1)).map (·.2)) (by rw [List.map_map]; rfl) ?_
  rw [List.zipIdx_map_fst, List.map_snd_zip (Nat.le_of_eq h.symm)]

theorem assignOf_ids {tables names : List String} {types : List Ty} {q : Stmt} : ((assignOf tables names types q).cols.map (·.id)).Nodup := by
  have : (assignOf tables names types q).cols.map (·.id) = ((names.zip types).zipIdx.map (·.2)).map (((q.scan.head.all ++ q.output.map (·.2)).map (·.id)).foldl max 0 + 1 + ·) := by
    simp only [assignOf, List.map_map]
    exact List.map_congr_left fun _ _ => rfl
  rw [this, List.zipIdx_map_snd]
  exact List.Pairwise.map _ (fun a b (hab : a ≠ b) h => hab (Nat.add_left_cancel h)) List.nodup_range'

/-- 題名: 変数の値の問い合わせから作った代入は、問い合わせの値を、変数の型にして入れ、問い合わせか変換が失敗しうるなら、失敗しうる

変数:
* `q` — 値の問い合わせ
* `tables` — 変数のテーブル
* `names` — 変数の名前
* `types` — 変数の型 -/
theorem assignOf_fills {q : Stmt} {tables names : List String} {types : List Ty} (hq : Laid q) (hn : names.length = types.length) (hl : q.output.length = types.length) (ht : ∀ t ∈ types, t.sql?.isSome = true) :
    Fills q tables types (assignOf tables names types q) := by
  have hts : ∀ c ∈ (assignOf tables names types q).cols, c.type.sql?.isSome = true := fun c hc => ht _ (assignOf_types (q := q) (tables := tables) hn ▸ List.mem_map_of_mem hc)
  have hc : (assignOf tables names types q).values.length = (assignOf tables names types q).cols.length := by simp [assignOf, hn, hl]
  have hv : (assignOf tables names types q).values = (q.output.zip types).map fun (o, t) => q.given o.2 t := rfl
  refine ⟨rfl, assignOf_types hn, fun M T => ⟨fun us vs h he => ?_, fun us x u e h hm he => ?_, fun e h hr => ?_⟩⟩
  · obtain ⟨r, h1, h2⟩ := same_row (tables := tables) (names := names) (types := types) hq h
    refine (Assign.query_iff assignOf_ids hc hts).2 ⟨r, h1, ?_⟩
    rw [hv]
    have key : ∀ {os : List (String × Col)} {ts : List Ty} {us vs : List Value}, ts.length = os.length → r.vals (os.map (·.2.id)) = some us →
        Each (fun (x : ((String × Col) × Ty) × Value) v => Enters M q x.1.1.2 x.1.2 x.2 v) ((os.zip ts).zip us) vs → Exprs.Ev M (.mk T []) .empty r ((os.zip ts).map fun (o, t) => q.given o.2 t) (.ok vs) := by
      intro os
      induction os with
      | nil => intro ts us vs _ h2 h3; cases vs with | nil => exact .nil | cons => cases h3
      | cons o os ih =>
        intro ts us vs hl h2 h3
        match ts, hl with
        | t :: ts, hl =>
        obtain ⟨u, us, rfl, h4, h5⟩ := each_cons (vals_iff.1 h2)
        obtain ⟨v, vs, rfl, h6, h7⟩ := each_cons h3
        exact .cons ((given_enters h4).1 v h6) (ih (by simpa using hl) (vals_iff.2 h5) h7)
    exact key hl.symm h2 he
  · obtain ⟨r, h1, h2⟩ := same_row (tables := tables) (names := names) (types := types) hq h
    have at_ : ∀ {os : List (String × Col)} {ts : List Ty} {us : List Value}, r.vals (os.map (·.2.id)) = some us → (x, u) ∈ (os.zip ts).zip us → r x.1.2.id = some u ∧ x ∈ os.zip ts := by
      intro os
      induction os with
      | nil => intro ts us _ h; simp at h
      | cons o os ih =>
        intro ts us h2 h3
        obtain ⟨w, us, rfl, h4, h5⟩ := each_cons (vals_iff.1 h2)
        cases ts with
        | nil => simp at h3
        | cons t ts =>
          rcases List.mem_cons.1 h3 with h3 | h3
          · cases h3; exact ⟨h4, List.mem_cons_self⟩
          · obtain ⟨h6, h7⟩ := ih (vals_iff.2 h5) h3; exact ⟨h6, List.mem_cons_of_mem _ h7⟩
    obtain ⟨h3, h4⟩ := at_ h2 hm
    refine ⟨e, .err (.projectErr h1 (.err List.mem_cons_self ?_))⟩
    rw [List.map_snd_zip (Nat.le_of_eq hc)]
    exact .err (a := q.given x.1.2 x.2) (by rw [hv]; exact List.mem_map_of_mem (f := fun x : (String × Col) × Ty => q.given x.1.2 x.2) h4) ((given_enters h3).2 e he)
  · have up : ∀ {y}, Scan.Ev M (.mk T []) .empty (assignOf tables names types q).scan (.error y) → ∃ e', Stmt.Ev M T (assignOf tables names types q).query (.error e') := fun h => ⟨_, .err (.input (List.mem_singleton.2 rfl) h)⟩
    cases h with
    | err h =>
      have same : (∃ y, Scan.Ev M (.mk T []) .empty (assignOf tables names types q).scan (.error y)) := by
        unfold assignOf
        dsimp only
        split
        · rename_i h' cs g hs
          split
          · obtain ⟨hn', ht'⟩ := hq _ _ _ hs
            rw [hs] at h
            cases h with
            | projectErr h3 h4 =>
              cases h3
              cases h4 with
              | err h5 h6 => cases List.mem_singleton.1 h5; exact (layered_permits (g := g) hn' ht').2 _ (hr _ _ _ hs) h6
            | input h5 h6 => cases List.mem_singleton.1 h5; cases h6 with | input h7 => cases h7
          · rw [← hs]; exact ⟨_, h⟩
        · exact ⟨_, h⟩
      exact same.elim fun _ => up

/-! ## The statements of a script -/

/-- 意味: 問い合わせ `p` が、`q` から、型を確かめるためだけに書いた、最後の列を除いたものであること。`q` に、その列（`n + 1` 番目の列）が無ければ、`q` のまま。 -/
def Shorn (n : Nat) (q p : Stmt) : Prop :=
  (q.output.length ≠ n + 1 ∧ p = q) ∨ (q.output.length = n + 1 ∧ ∃ h cs i, q.scan = .project h cs i ∧ p = ⟨q.output.dropLast, .project ⟨h.all.dropLast, h.ordered, h.notes⟩ cs.dropLast i, q.asRead⟩)

/-- 意味: 問い合わせ `p` が、STRUCT の値を 1 つ返す問い合わせ `q` の代わりに、そのフィールドを 1 つずつの列として返すこと。STRUCT の全体が NULL なら、どの列も NULL になる。`q` に許されるエラーは、`p` にも許される。 -/
def Spreads (q p : Stmt) : Prop := (∀ c ∈ p.output, c.2.type.sql?.isSome = true) → ∀ (M : Meaning) (T : Tables), (∀ vs, vs.length = p.output.length → Stmt.Ev M T q (.ok [[some (.struct vs)]]) → Stmt.Ev M T p (.ok [vs])) ∧
  (Stmt.Ev M T q (.ok [[none]]) → Stmt.Ev M T p (.ok [p.output.map fun _ => none])) ∧ ∀ e, Stmt.Ev M T q (.error e) → Stmt.Ev M T p (.error e)

/-- 意味: 問い合わせ `p` が、`q` の出力の列 `o` だけを計算すること。`q` の射影が計算する列なら、その式だけを計算し、ほかの列の式は計算しない。 -/
def Alone (q : Stmt) (o : String × Col) (p : Stmt) : Prop := p.output = [o] ∧
  ((∃ h cs i, q.scan = .project h cs i ∧ (∃ e, (o.2, e) ∈ cs) ∧ p.scan = .project { h with all := [o.2] } (cs.filter (·.1 == o.2)) i) ∨ p.scan = q.scan)

/-- 意味: 種類 `k` の代入の文で、答えの問い合わせが `q` のとき、変数 `names` に入れる値の問い合わせが `p` であること。`SET x = e` と、変数 1 つへの INTO では `Shorn`、`SET (a, b) = e` では、さらにフィールドを並べたもの。 -/
def ValuesOf (k : ItemKind) (names : List String) (q p : Stmt) : Prop := match k with
  | .set n | .into n _ => names = [n] ∧ Shorn 1 q p
  | .fields ns => names = ns ∧ ∃ p0, Shorn 1 q p0 ∧ Spreads p0 p
  | _ => False

theorem measured_shorn {n : Nat} {q p : Stmt} (h : q.measured n = .ok p) : Shorn n q p := by
  unfold Stmt.measured at h
  split at h
  · rename_i h1; cases h; exact .inl ⟨h1, rfl⟩
  rename_i h1
  refine .inr ⟨Classical.not_not.1 h1, ?_⟩
  split at h
  · rename_i a o hd cs i e hs
    split at h
    · cases h
    split at h
    · cases h; exact ⟨_, _, _, hs, rfl⟩
    · cases h
  · cases h

theorem only_alone {q : Stmt} {o : String × Col} : Alone q o (q.only o) := by
  unfold Stmt.only
  split
  · rename_i h cs i hs
    split
    · rename_i h1
      obtain ⟨⟨c, e⟩, h2, h3⟩ := List.any_eq_true.1 h1
      cases (beq_iff_eq.1 h3 : c = o.2)
      exact ⟨rfl, .inl ⟨h, cs, i, hs, ⟨e, h2⟩, rfl⟩⟩
    · exact ⟨rfl, .inr rfl⟩
  · exact ⟨rfl, .inr rfl⟩

theorem table_of {s : Scope} {n : String} {v : ScopeVar} (h : s.var? n = some v) : s.tableOf n v.type = v.table := by
  unfold Scope.var? at h
  unfold Scope.tableOf
  dsimp only
  rw [List.find?_filter]
  have : (s.vars.find? fun a => decide ((variableKey a.name == variableKey n) = true ∧ decide (a.type = v.type) = true)) = some v := by
    generalize s.vars = l at h
    induction l with
    | nil => cases h
    | cons a l ih =>
      rw [List.find?_cons] at h ⊢
      split at h
      · rename_i h1; cases h; simp [h1]
      · rename_i h1; simp only [h1, Bool.false_eq_true, false_and, decide_false]; exact ih h
  rw [this]

/-- The variables and the types with which an assignment is made. -/
def varsOf (s : Scope) (names : List String) (types : List Ty) : List ScopeVar := (names.zip types).map fun (n, t) => (⟨n, t, s.tableOf n t⟩ : ScopeVar)

theorem setOf_ok {s : Scope} {declared : Bool} {names : List String} {q : Stmt} {r : List Original × Scope} (h : s.setOf declared names q = .ok r) :
    q.output.length = names.length ∧ ∃ types : List Ty, types.length = names.length ∧ (∀ t ∈ types, t.sql?.isSome = true) ∧
      (declared = true → types = q.output.map (·.2.type)) ∧ (declared = false → ∀ n t, (n, t) ∈ names.zip types → ∃ v, s.var? n = some v ∧ t = v.type) ∧
      r = (if declared then ((varsOf s names types).zip q.output).map fun (v, o) => .set (assignOf [v.table] [v.name] [v.type] (q.only o)) else [.set (assignOf ((varsOf s names types).map (·.table)) names types q)],
        if declared then { s with vars := s.declaring (varsOf s names types) } else s) := by
  unfold Scope.setOf at h
  dsimp only at h
  split at h
  · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
  rename_i hl
  have hl : q.output.length = names.length := Classical.not_not.1 hl
  obtain ⟨types, h1, h⟩ := bind_ok.1 h
  split at h
  · cases h
  rename_i ht
  split at h
  · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
  split at h
  · cases h
  refine ⟨hl, types, ?_, fun t hm => by simpa [Option.isSome_iff_ne_none] using List.find?_eq_none.1 ht t hm, ?_, ?_, (Except.ok.inj h).symm⟩
  · cases declared with
    | true => cases h1; simp [hl]
    | false => rw [mapV_length h1, List.length_zip, hl, Nat.min_self]
  · rintro rfl; cases h1; rfl
  · rintro rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    have key : ∀ {ns : List String} {os : List (String × Col)} {ts : List Ty}, Each (fun (x : String × String × Col) t => ∃ v, s.var? x.1 = some v ∧ t = v.type) (ns.zip os) ts → ∀ n t, (n, t) ∈ ns.zip ts → ∃ v, s.var? n = some v ∧ t = v.type := by
      intro ns
      induction ns with
      | nil => intro _ _ _ _ _ h; simp at h
      | cons m ns ih =>
        intro os ts he n t hm
        cases os with
        | nil => cases ts with | nil => simp at hm | cons => exact he.elim
        | cons o os =>
          cases ts with
          | nil => exact he.elim
          | cons u ts =>
            rcases List.mem_cons.1 hm with hm | hm
            · cases hm; exact he.1
            · exact ih he.2 n t hm
    refine key (Each.mono (fun x t h2 => ?_) (mapV_each h1))
    split at h2
    · cases h2
    · rename_i v hv
      split at h2
      · cases h2; exact ⟨v, hv, rfl⟩
      · cases h2

/-- What the assignment of SET is: one statement, for the variables that are seen under the names. -/
theorem setOf_sets {s : Scope} {names : List String} {q : Stmt} {r : List Original × Scope} (h : s.setOf false names q = .ok r) :
    r.2 = s ∧ ∃ a vs, r.1 = [.set a] ∧ Each (fun n (v : ScopeVar) => ∃ w, s.var? n = some w ∧ v.table = w.table ∧ v.type = w.type) names vs ∧ (Laid q → Fills q (vs.map (·.table)) (vs.map (·.type)) a) := by
  obtain ⟨hl, types, ht, hs, -, hv, rfl⟩ := setOf_ok h
  refine ⟨rfl, _, varsOf s names types, rfl, ?_, fun hq => ?_⟩
  · have key : ∀ {ns : List String} {ts : List Ty}, ts.length = ns.length → (∀ n t, (n, t) ∈ ns.zip ts → ∃ v, s.var? n = some v ∧ t = v.type) →
        Each (fun n (v : ScopeVar) => ∃ w, s.var? n = some w ∧ v.table = w.table ∧ v.type = w.type) ns (varsOf s ns ts) := by
      intro ns
      induction ns with
      | nil => intro _ _ _; trivial
      | cons n ns ih =>
        intro ts hl hv
        match ts, hl with
        | t :: ts, hl =>
        obtain ⟨w, h1, h2⟩ := hv n t List.mem_cons_self
        exact ⟨⟨w, h1, by subst h2; exact table_of h1, h2⟩, ih (by simpa using hl) fun m u hm => hv m u (List.mem_cons_of_mem _ hm)⟩
    exact key ht (hv rfl)
  · have e : (varsOf s names types).map (·.type) = types := by
      simp only [varsOf, List.map_map]
      exact List.map_snd_zip (Nat.le_of_eq ht)
    rw [e]
    exact assignOf_fills hq ht.symm (hl.trans ht.symm) hs

theorem only_laid {q : Stmt} {o : String × Col} (h : Laid q) : Laid (q.only o) := by
  unfold Stmt.only
  split
  · rename_i h' cs i hs
    split
    · rintro h2 cs2 g ⟨⟩
      obtain ⟨h3, h4⟩ := h _ _ _ hs
      exact ⟨h3.sublist (List.filter_sublist.map _), fun c hc => h4 c (List.mem_filter.1 hc).1⟩
    · exact h
  · exact h

/-- 意味: DECLARE の変数 `v` に、問い合わせ `q` の列 `o` の値だけを入れる代入が `a` であること。 -/
def Declares (q : Stmt) (v : ScopeVar) (o : String × Col) (a : Assign) : Prop := v.type = o.2.type ∧ ∃ p, Alone q o p ∧ (Laid q → Fills p [v.table] [v.type] a)

/-- 意味: スクリプトの前と後に見える変数 `before`、`after` と、宣言した変数 `vs`。新しい変数が前に加わり、前の変数は、同じ名前と同じテーブルのもののほかは、残る。 -/
def Joined (before after vs : List ScopeVar) : Prop := ∃ rest, after = vs ++ rest ∧ ∀ v, v ∈ rest ↔ v ∈ before ∧ ∀ w ∈ vs, ¬ (w.table = v.table ∧ variableKey w.name = variableKey v.name)

/-- What the assignments of DECLARE are: one for each name, each with its own value. -/
theorem setOf_declares {s : Scope} {names : List String} {q : Stmt} {r : List Original × Scope} (h : s.setOf true names q = .ok r) :
    ∃ as vs, r.1 = as.map .set ∧ vs.map (·.name) = names ∧ Joined s.vars r.2.vars vs ∧ q.output.length = vs.length ∧ Each (fun (x : ScopeVar × (String × Col)) a => Declares q x.1 x.2 a) (vs.zip q.output) as ∧
      ∀ a ∈ as, (a.cols.map (·.id)).Nodup ∧ ∀ c ∈ a.cols, c.type.sql?.isSome = true := by
  obtain ⟨hl, types, ht, hs, he, -, rfl⟩ := setOf_ok h
  refine ⟨((varsOf s names types).zip q.output).map fun (v, o) => assignOf [v.table] [v.name] [v.type] (q.only o), varsOf s names types, by simp [Function.comp_def], ?_, ⟨_, rfl, fun v => ?_⟩, by simp [varsOf, hl, ht], ?_, fun a ha => ?_⟩
  · simp only [varsOf, List.map_map]
    exact List.map_fst_zip (Nat.le_of_eq ht.symm)
  · simp only [List.mem_filter, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, beq_iff_eq]
  · have he := he rfl
    subst he
    clear ht hl h
    generalize q.output = os at hs ⊢
    induction names generalizing os with
    | nil => trivial
    | cons n ns ih =>
      cases os with
      | nil => trivial
      | cons o os =>
        refine ⟨⟨rfl, _, only_alone, fun hq => ?_⟩, ih os fun t ht => hs t (List.mem_cons_of_mem _ ht)⟩
        exact assignOf_fills (only_laid hq) rfl (by rw [only_alone.1]; rfl) fun t ht => by cases List.mem_singleton.1 ht; exact hs _ List.mem_cons_self

  · obtain ⟨⟨v, o⟩, h1, rfl⟩ := List.mem_map.1 ha
    refine ⟨assignOf_ids, fun c hc => ?_⟩
    have h2 := List.mem_map_of_mem (f := (·.type)) hc
    rw [assignOf_types rfl, List.mem_singleton] at h2
    rw [h2]
    obtain ⟨⟨n, t⟩, h3, rfl⟩ := List.mem_map.1 (List.of_mem_zip h1).1
    exact hs t (List.of_mem_zip h3).2

/-- 意味: 条件の変数のテーブル `f`（無ければ「なし」）の下で、宣言の代入 `a` の代わりにする文の並び。

* `plain` — 条件が無ければ、代入のまま。
* `again` — もう宣言してある変数では、条件が TRUE のときだけ代入する。
* `first` — 初めて宣言する変数では、まず NULL を入れ、条件が TRUE のときだけ代入する。 -/
inductive Guarded (s : Scope) (a : Assign) : Option String → List Original → Prop
  | plain : Guarded s a none [.set a]
  | again {f} : (∀ x ∈ a.tables.zip a.cols, ∃ v ∈ s.vars, v.table = x.1 ∧ v.type = x.2.type) → Guarded s a (some f) [.setIf f a]
  | first {f b} : b.tables = a.tables → b.cols = a.cols → (∀ M T, Stmt.Ev M T b.query (.ok [a.cols.map fun _ => none])) → Guarded s a (some f) [.set b, .setIf f a]

theorem null_ev {M : Meaning} {x o r} (t : Ty) : Expr.Ev M x o r (nullOf t) (.ok none) := .lit rfl

theorem blank_nulls {a : Assign} (hi : (a.cols.map (·.id)).Nodup) (ht : ∀ c ∈ a.cols, c.type.sql?.isSome = true) (M : Meaning) (T : Tables) : Stmt.Ev M T a.blank.query (.ok [a.cols.map fun _ => none]) := by
  refine (Assign.query_iff hi (List.length_map _) ht).2 ⟨_, .singleRow, ?_⟩
  show Exprs.Ev M (.mk T []) .empty .empty (a.cols.map (nullOf ·.type)) _
  generalize a.cols = cs
  induction cs with
  | nil => exact .nil
  | cons c cs ih => exact .cons (null_ev _) ih

theorem declares_guarded {s : Scope} {a : Assign} {f : String} (hi : (a.cols.map (·.id)).Nodup) (ht : ∀ c ∈ a.cols, c.type.sql?.isSome = true) : Guarded s a (some f) (s.declaresUnder f true a) := by
  unfold Scope.declaresUnder
  split
  · rename_i h
    refine .again fun x hx => ?_
    obtain ⟨v, h1, h2⟩ := List.any_eq_true.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2 x hx)
    obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 h2
    exact ⟨v, h1, of_decide_eq_true h3, of_decide_eq_true h4⟩
  · exact .first rfl rfl (blank_nulls hi ht)

theorem flat_sets : ∀ as : List Assign, as.map Original.set = (as.map fun a => [Original.set a]).flatten
  | [] => rfl
  | a :: as => by rw [List.map_cons, List.map_cons, List.flatten_cons, ← flat_sets as]; rfl

/-- The condition of an assignment is the variable its item names. -/
theorem behind_sets {s : Scope} {it : Script.Item} {a : Assign} {zs : List Original} (hk : ∀ names valued, it.kind ≠ .declare names valued) (h : it.behind s [.set a] = .ok zs) :
    zs = [Original.when (gates s it).head? (.set a)] := by
  unfold Script.Item.behind at h
  cases hg : it.gate with
  | none => rw [hg] at h; cases h; simp [gates, hg, Original.when]
  | some n =>
    rw [hg] at h
    dsimp only at h
    split at h
    · cases h
    rename_i v hv
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · rename_i e; exact absurd e (hk _ _)
    · cases h; simp [gates, hg, hv, Original.when]

/-- 題名: SET は、解析器の答えの言う問い合わせの値を、名前の指す変数に、変数の型にして入れる

**例えば、`SET x = a + 1` は、`a + 1` の値を、`x` の型にして `x` に入れ、`a + 1` が失敗しうるなら、失敗しうる。**

述べていないこと: 値の問い合わせが `Laid` でないとき（Flowtract の書く文の答えは、この形だが、読み取りは確かめない）。書かれた `SET x = e` から、値を尋ねる文 `SELECT CAST(e AS T), (e)` を作るところ。変数のテーブルでの値の形（`Assign.held_ok`）。

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `y` — 文のコマンドの並びと、次の文の前に見えるもの
* `q` — 答えの写しの問い合わせ
* `vars` — 文が読むスクリプトの変数
* `names` — 値の入る変数 -/
theorem item_sets {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {y : List Command × Scope} {q : Stmt} {vars : List (Col × String)} {names : List String}
    (h : it.read env s m = .ok y) (hk : (∃ n, it.kind = .set n ∧ names = [n]) ∨ (∃ n place, it.kind = .into n place ∧ names = [n]) ∨ it.kind = .fields names) (hraw : it.raw env s m = .ok (.query q, vars)) :
    (∀ D : Kept → Default → Prop, (∀ k d d', D k d → D k d' → d = d') → SaysCopy env s it m D (.query q) → ∀ q', SaysCopy env s it m D q' → q' = .query q) ∧
    SaysCopy env s it m (ownMeaning env s it m) (.query q) ∧
    ∃ p a vs, ValuesOf it.kind names q p ∧ y.1 = [(Original.when (gates s it).head? (.set a)).command] ∧ y.2.vars = s.vars ∧
      Each (fun n (v : ScopeVar) => ∃ w, s.var? n = some w ∧ v.table = w.table ∧ v.type = w.type) names vs ∧ (Laid p → Fills p (vs.map (·.table)) (vs.map (·.type)) a) := by
  refine ⟨fun D hD w q hq => raw_only hraw hD w.2 hq.1 hq.2, ⟨raw_says hraw, raw_as_written hraw⟩, ?_⟩
  obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  have h1 := p.steps
  unfold Script.Item.steps at h1
  have done : ∀ {p'}, ValuesOf it.kind names q p' → (∀ ns valued, it.kind ≠ .declare ns valued) → s.setOf false names p' = .ok (raw, z.2) →
      ∃ p a vs, ValuesOf it.kind names q p ∧ z.1.map Original.command = [(Original.when (gates s it).head? (.set a)).command] ∧ z.2.unzoned.vars = s.vars ∧
        Each (fun n (v : ScopeVar) => ∃ w, s.var? n = some w ∧ v.table = w.table ∧ v.type = w.type) names vs ∧ (Laid p → Fills p (vs.map (·.table)) (vs.map (·.type)) a) := fun hp hd h2 => by
    obtain ⟨h3, a, vs, h4, h5, h6⟩ := setOf_sets h2
    dsimp only at h3 h4
    subst h4
    exact ⟨_, a, vs, hp, by rw [behind_sets hd p.behind]; rfl, by rw [Scope.unzoned_vars, h3], h5, h6⟩
  rcases hk with ⟨n, hk, rfl⟩ | ⟨n, place, hk, rfl⟩ | hk
  all_goals
    rw [hk] at h1
    dsimp only at h1
    rw [hraw] at h1
    obtain ⟨_, h2, h1⟩ := bind_ok.1 h1
    cases h2
    obtain ⟨_, h2, h1⟩ := bind_ok.1 h1
    cases h2
  · obtain ⟨p', h2, h1⟩ := bind_ok.1 h1
    exact done (by rw [hk]; exact ⟨rfl, measured_shorn h2⟩) (by rw [hk]; exact nofun) h1
  · split at h1
    · cases h1
    split at h1
    · exact done (by rw [hk]; exact ⟨rfl, .inl ⟨by rw [(setOf_ok h1).1]; exact nofun, rfl⟩⟩) (by rw [hk]; exact nofun) h1
    · cases h1
  · obtain ⟨p1, h2, h1⟩ := bind_ok.1 h1
    obtain ⟨p2, h3, h1⟩ := bind_ok.1 h1
    exact done (by rw [hk]; exact ⟨rfl, p1, measured_shorn h2, fun ht M T => fields_permits h3 ht⟩) (by rw [hk]; exact nofun) h1

/-- 題名: DECLARE は、変数ごとに、解析器の答えの言う問い合わせの、その変数の列の値だけを計算し、列の型の変数を作って入れる

**例えば、`DECLARE a, b STRING DEFAULT GENERATE_UUID()` では、`a` と `b` の値は別々に計算するので、違いうる。後の文には、STRING の変数 `a` と `b` が見える。**

IF の中の DECLARE では、条件が TRUE でない実行でも、変数はあり、値は NULL である（`Guarded`）。値を書かない DECLARE は、`item_declares_null` が述べる。

述べていないこと: `item_sets` と同じ。

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `y` — 文のコマンドの並びと、次の文の前に見えるもの
* `q` — 答えの写しの問い合わせ
* `vars` — 文が読むスクリプトの変数
* `names` — 宣言する変数の名前 -/
theorem item_declares {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {y : List Command × Scope} {q : Stmt} {vars : List (Col × String)} {names : List String}
    (h : it.read env s m = .ok y) (hk : it.kind = .declare names true) (hraw : it.raw env s m = .ok (.query q, vars)) :
    (∀ D : Kept → Default → Prop, (∀ k d d', D k d → D k d' → d = d') → SaysCopy env s it m D (.query q) → ∀ q', SaysCopy env s it m D q' → q' = .query q) ∧
    SaysCopy env s it m (ownMeaning env s it m) (.query q) ∧
    ∃ p vs as parts, Shorn names.length q p ∧ vs.map (·.name) = names ∧ Joined s.vars y.2.vars vs ∧ p.output.length = vs.length ∧
      Each (fun (x : ScopeVar × (String × Col)) a => Declares p x.1 x.2 a) (vs.zip p.output) as ∧ Each (fun a os => Guarded s a (gates s it).head? os) as parts ∧ y.1 = parts.flatten.map Original.command := by
  refine ⟨fun D hD w q hq => raw_only hraw hD w.2 hq.1 hq.2, ⟨raw_says hraw, raw_as_written hraw⟩, ?_⟩
  obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  have h1 := p.steps
  unfold Script.Item.steps at h1
  rw [hk] at h1
  dsimp only at h1
  rw [hraw] at h1
  obtain ⟨_, h2, h1⟩ := bind_ok.1 h1
  cases h2
  obtain ⟨_, h2, h1⟩ := bind_ok.1 h1
  cases h2
  obtain ⟨p', h2, h1⟩ := bind_ok.1 h1
  obtain ⟨as, vs, h3, h4, h5, h6, h7, fine⟩ := setOf_declares h1
  dsimp only at h3 h5
  subst h3
  have hb := p.behind
  unfold Script.Item.behind at hb
  have all : ∃ parts, Each (fun a os => Guarded s a (gates s it).head? os) as parts ∧ z.1 = parts.flatten := by
    cases hg : it.gate with
    | none =>
      rw [hg] at hb
      refine ⟨as.map fun a => [.set a], Each.map_right.1 (Each.same fun a _ => by simp only [gates, hg]; exact .plain), (Except.ok.inj hb).symm.trans ?_⟩
      exact flat_sets as
    | some n =>
      rw [hg] at hb
      dsimp only at hb
      split at hb
      · cases hb
      rename_i v hv
      split at hb
      · cases hb
      split at hb
      · cases hb
      try rw [hk] at hb
      refine ⟨as.map (s.declaresUnder v.table true), Each.map_right.1 (Each.same fun a ha => ?_), (Except.ok.inj hb).symm.trans ?_⟩
      · simp only [gates, hg, hv, Option.bind_some, Option.map_some, Option.toList_some, List.head?_cons]
        exact declares_guarded (fine a ha).1 (fine a ha).2
      · rw [List.flatMap_map, List.flatMap_def]
  obtain ⟨parts, h8, h9⟩ := all
  exact ⟨p', vs, as, parts, measured_shorn h2, h4, Scope.unzoned_vars z.2 ▸ h5, h6, h7, h8, h9 ▸ rfl⟩

theorem nulls_row {M : Meaning} {T : Tables} {p : Stmt} {n : String} {c : Col} {cs : List (Col × Expr)} {h : Head} {g : Head} (hs : p.scan = .project h cs (.singleRow g)) (ho : p.output = [(n, c)])
    (hn : ∀ x ∈ cs, ∃ t, x.2 = nullOf t) (hm : ∃ e, (c, e) ∈ cs) (hh : c ∈ h.all) (ht : c.type.sql?.isSome = true) : Stmt.Ev M T p (.ok [[none]]) := by
  have h3 : Exprs.Ev M (.mk T []) .empty .empty (cs.map (·.2)) (.ok (cs.map fun _ => none)) := by
    clear hm hs
    induction cs with
    | nil => exact .nil
    | cons c cs ih => exact .cons (by obtain ⟨t, h1⟩ := hn c List.mem_cons_self; dsimp only; rw [h1]; exact null_ev _) (ih fun c hc => hn c (List.mem_cons_of_mem _ hc))
  have h4 : ∀ {cs : List (Col × Expr)}, (∃ e, (c, e) ∈ cs) → Asn.of (cs.map (·.1.id)) (cs.map fun _ => none) c.id = some none := by
    intro cs
    induction cs with
    | nil => rintro ⟨_, h⟩; cases h
    | cons x cs ih =>
      rintro ⟨e, h1⟩
      simp only [List.map_cons, Asn.of]
      split
      · rfl
      · rename_i h2
        rcases List.mem_cons.1 h1 with rfl | h1
        · exact absurd rfl h2
        · exact ih ⟨e, h1⟩
  have h5 : c.id ∈ h.ids := List.mem_map_of_mem (List.mem_filter.2 ⟨hh, ht⟩)
  refine .rows (by rw [hs]; exact .project .singleRow (.cons h3 .nil) (delivered_self _ _)) (vs := [[none]]) ?_ (.refl _)
  simp [ho, Asn.vals, Asn.only, Asn.with, h4 hm, h5]

/-- 意味: 宣言の代入 `a` の文が `os` であること。ただの代入か、IF の中で、もう宣言してある変数なら、条件が TRUE のときだけの代入である。 -/
def Bare (s : Scope) (f : Option String) (a : Assign) (os : List Original) : Prop := os = [.set a] ∨ (∃ g, f = some g ∧ os = [.setIf g a]) ∧ ∀ x ∈ a.tables.zip a.cols, ∃ v ∈ s.vars, v.table = x.1 ∧ v.type = x.2.type

/-- 題名: 値を書かない DECLARE は、答えの言う型の変数を作り、NULL を入れる

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `y` — 文のコマンドの並びと、次の文の前に見えるもの
* `names` — 宣言する変数の名前 -/
theorem item_declares_null {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {y : List Command × Scope} {names : List String} (h : it.read env s m = .ok y) (hk : it.kind = .declare names false) :
    ∃ cols vs as parts, outputColumns? m = some cols ∧ cols.map (·.2) = vs.map (·.type) ∧ vs.map (·.name) = names ∧ Joined s.vars y.2.vars vs ∧
      Each (fun (v : ScopeVar) (a : Assign) => a.tables = [v.table] ∧ a.cols.map (·.type) = [v.type] ∧ ∀ M T, Stmt.Ev M T a.query (.ok [[none]])) vs as ∧
      Each (Bare s (gates s it).head?) as parts ∧ y.1 = parts.flatten.map Original.command := by
  obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  have h1 := p.steps
  unfold Script.Item.steps at h1
  rw [hk] at h1
  dsimp only at h1
  split at h1
  · rename_i cols hc
    generalize hcs : (cols.zipIdx.map fun (c, k) => (⟨k + 1, "$query", c.1, c.2⟩ : Col)) = cs at h1
    have hct : cs.map (·.type) = cols.map (·.2) := by
      rw [← hcs, List.map_map]
      refine Eq.trans (b := (cols.zipIdx.map (·.1)).map (·.2)) (by rw [List.map_map]; rfl) ?_
      rw [List.zipIdx_map_fst]
    have hcn : (cs.map (·.id)).Nodup := by
      have : cs.map (·.id) = (cols.zipIdx.map (·.2)).map (· + 1) := by rw [← hcs, List.map_map, List.map_map]; rfl
      rw [this, List.zipIdx_map_snd]
      exact List.Pairwise.map _ (fun a b (hab : a ≠ b) h => hab (Nat.add_right_cancel h)) List.nodup_range'
    have hty : ∀ c ∈ cs, c.type.sql?.isSome = true := fun c hm => by
      obtain ⟨-, types, -, h2, h3, -⟩ := setOf_ok h1
      exact h2 _ (by rw [h3 rfl]; simpa using ⟨c, hm, rfl⟩)
    obtain ⟨as, vs, h3, h4, h5, h6, h7, fine⟩ := setOf_declares h1
    dsimp only at h3 h5 h6 h7
    subst h3
    have hl : Laid ⟨cs.map fun c => (c.name, c), .project ⟨cs, false, []⟩ (cs.map fun c => (c, nullOf c.type)) (.singleRow ⟨[], false, []⟩), false⟩ := by
      rintro _ _ _ ⟨⟩
      exact ⟨by simpa [Function.comp_def] using hcn, fun c hc => by obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc; exact hty d hd⟩
    generalize hq : (⟨cs.map fun c => (c.name, c), .project ⟨cs, false, []⟩ (cs.map fun c => (c, nullOf c.type)) (.singleRow ⟨[], false, []⟩), false⟩ : Stmt) = q at h7 hl
    have hd : ∀ v c a, c ∈ cs → Declares q v (c.name, c) a → a.tables = [v.table] ∧ a.cols.map (·.type) = [v.type] ∧ ∀ M T, Stmt.Ev M T a.query (.ok [[none]]) := fun v c a hm hd => by
      obtain ⟨h8, p, ⟨h9, h10⟩, h11⟩ := hd
      obtain ⟨h12, h13, h14⟩ := h11 hl
      refine ⟨h12, h13, fun M T => (h14 M T).1 [none] [none] ?_ (by rw [h9]; exact ⟨.inl ⟨h8.symm, rfl⟩, trivial⟩)⟩
      subst hq
      rcases h10 with ⟨h, cs', i, e1, e2, e3⟩ | e1
      · cases e1
        obtain ⟨e, e2⟩ := e2
        exact nulls_row e3 h9 (fun x hx => by obtain ⟨d, -, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hx).1; exact ⟨_, rfl⟩) ⟨e, List.mem_filter.2 ⟨e2, by simp⟩⟩ (List.mem_singleton.2 rfl) (hty c hm)
      · exact nulls_row e1 h9 (fun x hx => by obtain ⟨d, -, rfl⟩ := List.mem_map.1 hx; exact ⟨_, rfl⟩) ⟨_, List.mem_map_of_mem hm⟩ hm (hty c hm)
    clear hq
    have h8 : cs.map (·.type) = vs.map (·.type) ∧ Each (fun (v : ScopeVar) (a : Assign) => a.tables = [v.table] ∧ a.cols.map (·.type) = [v.type] ∧ ∀ M T, Stmt.Ev M T a.query (.ok [[none]])) vs as := by
      clear h5 h4 h1 hcs hct hcn hty fine hl p h
      induction vs generalizing cs as with
      | nil =>
        cases cs with
        | cons => simp at h6
        | nil =>
          cases as with
          | nil => exact ⟨rfl, trivial⟩
          | cons => exact h7.elim
      | cons v vs ih =>
        cases cs with
        | nil => simp at h6
        | cons c cs =>
          cases as with
          | nil => exact h7.elim
          | cons a as =>
            obtain ⟨h8, h9⟩ := ih cs as (by simpa using h6) h7.2 fun v c a hm => hd v c a (List.mem_cons_of_mem _ hm)
            exact ⟨by rw [List.map_cons, List.map_cons, h8, h7.1.1], hd v c a List.mem_cons_self h7.1, h9⟩
    have hb := p.behind
    unfold Script.Item.behind at hb
    have all : ∃ parts, Each (Bare s (gates s it).head?) as parts ∧ z.1 = parts.flatten := by
      cases hg : it.gate with
      | none =>
        rw [hg] at hb
        exact ⟨as.map fun a => [.set a], Each.map_right.1 (Each.same fun a _ => .inl rfl), (Except.ok.inj hb).symm.trans (flat_sets as)⟩
      | some n =>
        rw [hg] at hb
        dsimp only at hb
        split at hb
        · cases hb
        rename_i v hv
        split at hb
        · cases hb
        split at hb
        · cases hb
        rw [hk] at hb
        refine ⟨as.map (s.declaresUnder v.table false), Each.map_right.1 (Each.same fun a ha => ?_), (Except.ok.inj hb).symm.trans ?_⟩
        · unfold Scope.declaresUnder
          split
          · rename_i h
            refine .inr ⟨⟨v.table, by simp [gates, hg, hv], rfl⟩, fun x hx => ?_⟩
            obtain ⟨w, h1, h2⟩ := List.any_eq_true.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2 x hx)
            obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 h2
            exact ⟨w, h1, of_decide_eq_true h3, of_decide_eq_true h4⟩
          · exact .inl rfl
        · rw [List.flatMap_map, List.flatMap_def]
    obtain ⟨parts, h9, h10⟩ := all
    exact ⟨cols, vs, as, parts, hc, hct.symm.trans h8.1, h4, Scope.unzoned_vars z.2 ▸ h5, h8.2, h9, h10 ▸ rfl⟩
  · cases h1

end Flowtract.GoogleSql.Tree.Change
