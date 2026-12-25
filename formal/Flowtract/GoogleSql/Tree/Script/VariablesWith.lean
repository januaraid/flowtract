import Flowtract.GoogleSql.Tree.Script.Variables
import Flowtract.GoogleSql.Tree.WithDirect

/-!
# Flowtract.GoogleSql.Tree.Script.VariablesWith — variables read inside the subquery of a `WITH` expression

`withQuery` writes a `WITH` expression as a subquery and hands it the columns it reads. Where the tables of variables are joined to the
rows, the columns of variables are among them; the statement as it was written has no such columns. `Expr.fetched` reads the tables inside the subquery instead, and
`fetched_into` says that this has no other outcomes, so the two subqueries are compared after it.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)

variable {τ : VarTypes} {V : Values}

theorem Typed.some (h : Typed τ V) {n t} (ht : τ n = .some t) : ∃ v, V n = .some (t, v) := by
  rw [h.1 n] at ht
  cases hv : V n with
  | none => simp [hv] at ht
  | some x => simp only [hv, Option.map_some, Option.some.injEq] at ht; exact ⟨x.2, by rw [← ht]⟩

theorem Typed.none (h : Typed τ V) {n} (ht : τ n = .none) : V n = .none := by
  rw [h.1 n] at ht; simpa using ht

/-- 意味: 列が、型 `t` の変数のテーブルの列であることの検査。 -/
def holdsB (c : Col) (t : Ty) : Bool := c.type = heldIn t && (heldIn t).sql?.isSome

theorem holdsB_ok {c t} (h : holdsB c t = true) : Holds c t := by
  simp only [holdsB, Bool.and_eq_true, decide_eq_true_eq] at h; exact h

/-! ## Reading the table where the column was read -/

mutual
/-- 意味: 式の、変数の列 `N` を読む所を、変数のテーブルを読むサブクエリに置き換えたもの。その列は、副問い合わせに渡さず、中でも同じように置き換える。 -/
def Expr.fetched (N : HeldCols) : Expr → Expr
  | .lit t l e i => .lit t l e i
  | .col c k => match N.lookup c.id with
    | some n => .subquery c.type "SCALAR" [] none (heldScan c n)
    | none => .col c k
  | .call f t as => .call f t (Exprs.fetched N as)
  | .cast t a s => .cast t (a.fetched N) s
  | .makeStruct t as => .makeStruct t (Exprs.fetched N as)
  | .getField t a i => .getField t (a.fetched N) i
  | .withExpr t vs a b => .withExpr t vs a (b.fetched N)
  | .subquery t k ps (some a) s => .subquery t k ps (some (a.fetched N)) s
  | .subquery t k ps none s =>
    if ps.all fun c => (N.lookup c.1.id).isNone then .subquery t k ps none s
    else .subquery t k (ps.filter fun c => (N.lookup c.1.id).isNone) none (s.fetched N)
def Exprs.fetched (N : HeldCols) : List Expr → List Expr
  | [] => []
  | a :: as => a.fetched N :: Exprs.fetched N as
def Columns.fetched (N : HeldCols) : List (Col × Expr) → List (Col × Expr)
  | [] => []
  | (c, a) :: as => (c, a.fetched N) :: Columns.fetched N as
def Scan.fetched (N : HeldCols) : Scan → Scan
  | .project h cs i => .project h (Columns.fetched N cs) (i.fetched N)
  | s => s
end

/-- 意味: 列を読む所で、その列に値があること。`P` は外側の行、`Q` はいまの行にある、変数の列と、外側の行から読んでよい列。 -/
def colThere (τ : VarTypes) (N : HeldCols) (P Q : List ColId) (c : Col × Bool) : Bool := match N.lookup c.1.id with
  | some n => (if c.2 then P else Q).contains c.1.id && match τ n with
    | some t => holdsB c.1 t
    | none => false
  | none => !c.2 || P.contains c.1.id

mutual
/-- 意味: `Expr.fetched` で置き換えてよいことの検査。変数の列を読む所にその列があり、変数の列を中で読む副問い合わせは、`withQuery` の形をしている。 -/
def Expr.there (τ : VarTypes) (N : HeldCols) (P Q : List ColId) : Expr → Bool
  | .lit .. => true
  | .col c k => colThere τ N P Q (c, k)
  | .call _ _ as => Exprs.there τ N P Q as
  | .cast _ a _ => a.there τ N P Q
  | .makeStruct _ as => Exprs.there τ N P Q as
  | .getField _ a _ => a.there τ N P Q
  | .withExpr _ _ _ b => b.there τ N P Q
  | .subquery _ _ ps (some a) _ => (ps.all fun c => (N.lookup c.1.id).isNone && colThere τ N P Q c) && a.there τ N P Q
  | .subquery _ k ps none s => (ps.all (colThere τ N P Q)) &&
      ((ps.all fun c => (N.lookup c.1.id).isNone) || (k = "SCALAR" && decide (ps.map (·.1.id)).Nodup && s.there τ N (ps.map (·.1.id))))
def Exprs.there (τ : VarTypes) (N : HeldCols) (P Q : List ColId) : List Expr → Bool
  | [] => true
  | a :: as => a.there τ N P Q && Exprs.there τ N P Q as
def Columns.there (τ : VarTypes) (N : HeldCols) (P Q : List ColId) : List (Col × Expr) → Bool
  | [] => true
  | (_, a) :: as => a.there τ N P Q && Columns.there τ N P Q as
def Scan.there (τ : VarTypes) (N : HeldCols) (P : List ColId) : Scan → Bool
  | .singleRow _ => true
  | .project _ cs i => Columns.there τ N P [] cs && i.there τ N P
  | _ => false
end

/-- 意味: 2 つ目の場所の行に、1 つ目の場所の行の値があり、変数の列 `P`、`Q` には変数の値があること。 -/
structure Near (V : Values) (N : HeldCols) (P Q : List ColId) (o r o' r' : Asn) : Prop where
  row : ∀ i, N.lookup i = none → r' i = r i
  outer : ∀ i ∈ P, N.lookup i = none → o' i = o i
  rowHeld : ∀ i n x, N.lookup i = some n → V n = some x → i ∈ Q → r' i = some (heldAs x.1 x.2)
  outerHeld : ∀ i n x, N.lookup i = some n → V n = some x → i ∈ P → o' i = some (heldAs x.1 x.2)

variable {M : Meaning} {y : Ctx} {N : HeldCols} {P Q : List ColId} {o r o' r' : Asn}

theorem Near.plain (h : Near V N P Q o r o' r') {c : Col × Bool} (hc : colThere τ N P Q c = true) (hn : N.lookup c.1.id = none) :
    (if c.2 then o' c.1.id else r' c.1.id) = if c.2 then o c.1.id else r c.1.id := by
  simp only [colThere, hn, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hc
  cases hk : c.2 with
  | false => exact h.row _ hn
  | true => exact h.outer _ (hc.resolve_left (by simp [hk])) hn

theorem Near.held (h : Near V N P Q o r o' r') (hV : Typed τ V) {c : Col × Bool} (hc : colThere τ N P Q c = true) {n} (hn : N.lookup c.1.id = some n) :
    ∃ t v, V n = some (t, v) ∧ Holds c.1 t ∧ (if c.2 then o' c.1.id else r' c.1.id) = some (heldAs t v) := by
  simp only [colThere, hn, Bool.and_eq_true, List.contains_iff_mem] at hc
  obtain ⟨h1, h2⟩ := hc
  split at h2
  · rename_i t ht
    obtain ⟨v, hv⟩ := hV.some ht
    refine ⟨t, v, hv, holdsB_ok h2, ?_⟩
    cases hk : c.2 with
    | false => rw [hk] at h1; exact h.rowHeld _ _ _ hn hv h1
    | true => rw [hk] at h1; exact h.outerHeld _ _ _ hn hv h1
  · cases h2

/-- 意味: 変数のテーブルを読むサブクエリの結果は、変数の値だけである。 -/
theorem heldRead_only (hy : ∀ n x, V n = some x → ∀ r, y.tables n r ↔ r = .ok [heldRow x]) {c : Col} {n t v u res} (hv : V n = some (t, v)) (hh : Holds c t)
    (h : Expr.Ev M y o r (.subquery u "SCALAR" [] none (heldScan c n)) res) : res = .ok (heldAs t v) := by
  have hs : c.type.sql?.isSome = true := by rw [hh.1]; exact hh.2
  have only {p l} (h : Scan.Ev M y p (heldScan c n) l) : l = .ok [Asn.of [c.id] [heldAs t v]] := by
    cases h with
    | table h1 h2 h3 =>
      cases (hy _ _ hv _).1 h1
      simp [Head.at, hs, heldRow] at h2
      subst h2
      rw [List.perm_singleton.1 h3]
      simp [Head.ids, Head.cols, kept, hs]
    | tableErr h1 => cases (hy _ _ hv _).1 h1
    | input h1 _ => cases h1
  generalize hk : "SCALAR" = k at h
  cases h with
  | «exists» | array | arrayMany => exact absurd hk (by decide)
  | scalarNone _ h1 => cases only h1
  | scalarOne _ h1 h2 =>
    cases only h1
    rw [heldScan_ids hh] at h2
    simp only [Asn.vals, Asn.of, List.mapM_cons, List.mapM_nil, ite_true] at h2
    cases h2; rfl
  | scalarMany _ h1 => cases only h1
  | subErr _ h1 => cases only h1

/-- 意味: 副問い合わせに渡す列を増やしても、値のある列なら、渡る値がある。元から渡る列の値は変わらない。 -/
theorem params_held {ps qs : List (Col × Bool)} {p : Asn} (hp : Params o r qs p) (h : Near V N P Q o r o' r') (hV : Typed τ V) (hn : (ps.map (·.1.id)).Nodup)
    (hq : (qs.map (·.1.id)).Nodup) (hc : ∀ c ∈ ps, colThere τ N P Q c = true) (hs : ∀ c ∈ ps, N.lookup c.1.id = none → c ∈ qs) :
    ∃ p', Params o' r' ps p' ∧ ∀ q, Near V N (ps.map (·.1.id)) [] p q p' q := by
  obtain ⟨vs, h1, rfl⟩ := hp
  have at' : ∀ {ps : List (Col × Bool)} {f : Col × Bool → Option Value} {vs}, (ps.map (·.1.id)).Nodup → ps.mapM f = some vs → ∀ c ∈ ps, Asn.of (ps.map (·.1.id)) vs c.1.id = f c := by
    intro ps f
    induction ps with
    | nil => intro _ _ _ c hc; cases hc
    | cons d ps ih =>
      intro vs hn h c hc
      rw [List.mapM_cons] at h
      cases h2 : f d with
      | none => rw [h2] at h; cases h
      | some v =>
        cases h3 : ps.mapM f with
        | none => rw [h2, h3] at h; cases h
        | some ws =>
          rw [h2, h3] at h; cases h
          rw [List.map_cons, List.nodup_cons] at hn
          rcases List.mem_cons.1 hc with rfl | hc
          · simp [Asn.of, h2]
          · have : c.1.id ≠ d.1.id := fun e => hn.1 (e ▸ List.mem_map_of_mem hc)
            simp only [List.map_cons, Asn.of, this, ite_false]
            exact ih hn.2 h3 c hc
  have some' : ∀ {ps : List (Col × Bool)} {f : Col × Bool → Option Value}, (∀ c ∈ ps, (f c).isSome = true) → ∃ vs, ps.mapM f = some vs := by
    intro ps f
    induction ps with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons d ps ih =>
      intro h
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h d List.mem_cons_self)
      obtain ⟨vs, hvs⟩ := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
      exact ⟨v :: vs, by rw [List.mapM_cons, hv, hvs]; rfl⟩
  have mem' : ∀ {ps : List (Col × Bool)} {f : Col × Bool → Option Value} {vs}, ps.mapM f = some vs → ∀ c ∈ ps, (f c).isSome = true := by
    intro ps f
    induction ps with
    | nil => intro _ _ c hc; cases hc
    | cons d ps ih =>
      intro vs h c hc
      rw [List.mapM_cons] at h
      cases h2 : f d with
      | none => rw [h2] at h; cases h
      | some v =>
        cases h3 : ps.mapM f with
        | none => rw [h2, h3] at h; cases h
        | some ws =>
          rcases List.mem_cons.1 hc with rfl | hc
          · rw [h2]; rfl
          · exact ih h3 c hc
  obtain ⟨ws, h2⟩ := some' (ps := ps) (f := fun c => if c.2 then o' c.1.id else r' c.1.id) fun c h3 => by
    cases h4 : N.lookup c.1.id with
    | none => rw [h.plain (hc c h3) h4]; exact mem' h1 c (hs c h3 h4)
    | some n => obtain ⟨t, v, _, _, h5⟩ := h.held hV (hc c h3) h4; rw [h5]; rfl
  refine ⟨_, ⟨ws, h2, rfl⟩, fun q => ⟨fun _ _ => rfl, fun i hi hl => ?_, (fun _ _ _ _ _ h => by cases h), fun i n x hi hx hm => ?_⟩⟩
  · obtain ⟨c, h3, rfl⟩ := List.mem_map.1 hi
    rw [at' hn h2 c h3, at' hq h1 c (hs c h3 hl)]
    exact h.plain (hc c h3) hl
  · obtain ⟨c, h3, rfl⟩ := List.mem_map.1 hm
    rw [at' hn h2 c h3]
    obtain ⟨t, v, h5, _, h6⟩ := h.held hV (hc c h3) hi
    rw [hx] at h5; cases h5; exact h6

theorem Each.to_columns {x x' : Ctx} : ∀ {cs ds : List (Col × Expr)}, Each (fun a b => a.1 = b.1 ∧ Expr.To M x o r x' o' r' a.2 b.2) cs ds →
    cs.map (·.1.id) = ds.map (·.1.id) ∧ Each (Expr.To M x o r x' o' r') (cs.map (·.2)) (ds.map (·.2))
  | [], [], _ => ⟨rfl, trivial⟩
  | _ :: _, _ :: _, ⟨⟨h1, h2⟩, h3⟩ => ⟨by simp only [List.map_cons, h1, (Each.to_columns h3).1], h2, (Each.to_columns h3).2⟩

theorem Computed.Ev.to {x x' : Ctx} {cs ds : List (Col × Expr)} (h : ∀ r, Each (fun a b => a.1 = b.1 ∧ Expr.To M x o r x' o' r a.2 b.2) cs ds) :
    ∀ {l res}, Computed.Ev M x o cs l res → Computed.Ev M x' o' ds l res
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 => by
    rw [(Each.to_columns (h .empty)).1]
    exact .cons (h1.to (Each.to_columns (h _)).2) (h2.to h)
  | _, _, .err h1 h2 => .err h1 (h2.to (Each.to_columns (h _)).2)

/-- 意味: スカラーの副問い合わせの中と、渡る値が変わっても、中の走査の結果がすべて許されるなら、式の結果もすべて許される。 -/
theorem narrowed_to {t : Ty} {ps qs : List (Col × Bool)} {s s' : Scan} {R : Asn → Asn → Prop} (hh : s.head = s'.head) (hp : ∀ {p}, Params o r qs p → ∃ p', Params o' r' ps p' ∧ R p p')
    (hs : ∀ {p p'}, R p p' → ∀ {l}, Scan.Ev M y p s l → Scan.Ev M y p' s' l) : Expr.To M y o r y o' r' (.subquery t "SCALAR" qs none s) (.subquery t "SCALAR" ps none s') := by
  have ev : ∀ {res}, Expr.Ev M y o r (.subquery t "SCALAR" qs none s) res → Expr.Ev M y o' r' (.subquery t "SCALAR" ps none s') res := by
    intro res h
    generalize hk : "SCALAR" = k at h
    cases h with
    | «exists» | array | arrayMany => exact absurd hk (by decide)
    | scalarNone h1 h2 => obtain ⟨_, h3, h4⟩ := hp h1; exact .scalarNone h3 (hs h4 h2)
    | scalarOne h1 h2 h5 => obtain ⟨_, h3, h4⟩ := hp h1; exact .scalarOne h3 (hs h4 h2) (hh ▸ h5)
    | scalarMany h1 h2 => obtain ⟨_, h3, h4⟩ := hp h1; exact .scalarMany h3 (hs h4 h2)
    | subErr h1 h2 => obtain ⟨_, h3, h4⟩ := hp h1; exact .subErr h3 (hs h4 h2)
  refine ⟨rfl, rfl, ev, ?_⟩
  rintro e ⟨p, h1, h2⟩
  cases h1 with
  | sub => exact ⟨_, .sub, ev h2⟩

theorem Scan.fetched_head (N : HeldCols) (s : Scan) : (s.fetched N).head = s.head := by cases s <;> simp only [Scan.fetched, Scan.head]

mutual
/-- **Reading the table of a variable inside, or its column handed in, is the same.**

意味: 変数のテーブルを中で読む式に許される結果は、変数の列を受け取って読む式にも許される。 -/
theorem Expr.fetched_to (hV : Typed τ V) (hy : ∀ n x, V n = some x → ∀ r, y.tables n r ↔ r = .ok [heldRow x]) :
    ∀ (e : Expr) {P Q : List ColId} {o r o' r' : Asn}, Near V N P Q o r o' r' → e.there τ N P Q = true → Expr.To M y o r y o' r' (e.fetched N) e
  | .lit t l b i, _, _, _, _, _, _, _, _ => by simp only [Expr.fetched]; exact lit_to t l b i
  | .col c k, _, _, _, _, _, _, h, hc => by
    simp only [Expr.there] at hc; simp only [Expr.fetched]
    cases hn : N.lookup c.id with
    | none => exact col_to (h.plain hc hn).symm
    | some n =>
      obtain ⟨t, v, hv, hh, h1⟩ := h.held hV hc hn
      refine ⟨rfl, rfl, fun h2 => ?_, ?_⟩
      · cases heldRead_only hy hv hh h2
        cases k with
        | false => exact .col h1
        | true => exact .outer h1
      · rintro e ⟨p, h2, h3⟩
        cases h2 with
        | sub => cases heldRead_only hy hv hh h3
  | .call f t as, _, _, _, _, _, _, h, hc => by simp only [Expr.there] at hc; simp only [Expr.fetched]; exact call_to f t (Exprs.fetched_to hV hy as h hc)
  | .cast t a s, _, _, _, _, _, _, h, hc => by simp only [Expr.there] at hc; simp only [Expr.fetched]; exact cast_to t s (Expr.fetched_to hV hy a h hc)
  | .makeStruct t as, _, _, _, _, _, _, h, hc => by simp only [Expr.there] at hc; simp only [Expr.fetched]; exact makeStruct_to t (Exprs.fetched_to hV hy as h hc)
  | .getField t a i, _, _, _, _, _, _, h, hc => by simp only [Expr.there] at hc; simp only [Expr.fetched]; exact getField_to t i (Expr.fetched_to hV hy a h hc)
  | .withExpr t vs a b, _, _, _, _, _, _, h, hc => by simp only [Expr.there] at hc; simp only [Expr.fetched]; exact withExpr_to t vs a (Expr.fetched_to hV hy b h hc)
  | .subquery t k ps (some a) s, _, _, _, _, _, _, h, hc => by
    simp only [Expr.there, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none] at hc
    simp only [Expr.fetched]
    refine subquery_to t k s (fun hp => ?_) (Expr.fetched_to hV hy a h hc.2)
    obtain ⟨vs, h1, h2⟩ := hp
    exact ⟨vs, by rw [← h1]; exact mapM_same fun c hm => h.plain (hc.1 c hm).2 (hc.1 c hm).1, h2⟩
  | .subquery t k ps none s, _, _, _, _, _, _, h, hc => by
    simp only [Expr.there, Bool.and_eq_true, List.all_eq_true] at hc
    simp only [Expr.fetched]
    split
    · rename_i hn
      simp only [List.all_eq_true, Option.isNone_iff_eq_none] at hn
      refine subquery_to t k s (fun hp => ?_) trivial
      obtain ⟨vs, h1, h2⟩ := hp
      exact ⟨vs, by rw [← h1]; exact mapM_same fun c hm => h.plain (hc.1 c hm) (hn c hm), h2⟩
    · rename_i hn
      have h1 := hc.2
      simp only [hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨rfl, hd⟩, hs⟩ := h1
      exact narrowed_to (Scan.fetched_head N s) (fun hp => params_held hp h hV hd (hd.sublist (List.filter_sublist.map _)) hc.1 fun c hm hl => List.mem_filter.2 ⟨hm, by simp [hl]⟩)
        fun q => Scan.fetched_ev hV hy s (q .empty) hs
theorem Exprs.fetched_to (hV : Typed τ V) (hy : ∀ n x, V n = some x → ∀ r, y.tables n r ↔ r = .ok [heldRow x]) :
    ∀ (as : List Expr) {P Q : List ColId} {o r o' r' : Asn}, Near V N P Q o r o' r' → Exprs.there τ N P Q as = true → Each (Expr.To M y o r y o' r') (Exprs.fetched N as) as
  | [], _, _, _, _, _, _, _, _ => by simp only [Exprs.fetched]; trivial
  | a :: as, _, _, _, _, _, _, h, hc => by
    simp only [Exprs.there, Bool.and_eq_true] at hc; simp only [Exprs.fetched]
    exact ⟨Expr.fetched_to hV hy a h hc.1, Exprs.fetched_to hV hy as h hc.2⟩
theorem Columns.fetched_to (hV : Typed τ V) (hy : ∀ n x, V n = some x → ∀ r, y.tables n r ↔ r = .ok [heldRow x]) :
    ∀ (as : List (Col × Expr)) {P Q : List ColId} {o r o' r' : Asn}, Near V N P Q o r o' r' → Columns.there τ N P Q as = true →
      Each (fun a b => a.1 = b.1 ∧ Expr.To M y o r y o' r' a.2 b.2) (Columns.fetched N as) as
  | [], _, _, _, _, _, _, _, _ => by simp only [Columns.fetched]; trivial
  | (c, a) :: as, _, _, _, _, _, _, h, hc => by
    simp only [Columns.there, Bool.and_eq_true] at hc; simp only [Columns.fetched]
    exact ⟨⟨rfl, Expr.fetched_to hV hy a h hc.1⟩, Columns.fetched_to hV hy as h hc.2⟩
theorem Scan.fetched_ev (hV : Typed τ V) (hy : ∀ n x, V n = some x → ∀ r, y.tables n r ↔ r = .ok [heldRow x]) :
    ∀ (s : Scan) {P : List ColId} {p q p' : Asn}, Near V N P [] p q p' q → s.there τ N P = true → ∀ {l}, Scan.Ev M y p (s.fetched N) l → Scan.Ev M y p' s l
  | .singleRow h, _, _, _, _, _, _, _, hv => by
    simp only [Scan.fetched] at hv
    cases hv with
    | singleRow => exact .singleRow
    | input h1 _ => cases h1
  | .project h cs i, _, _, _, _, hn, hc, _, hv => by
    simp only [Scan.there, Bool.and_eq_true] at hc; simp only [Scan.fetched] at hv
    have to {l res} (h : Computed.Ev M y _ (Columns.fetched N cs) l res) := h.to fun r => Columns.fetched_to (r := r) (r' := r) hV hy cs
      ⟨fun _ _ => rfl, hn.outer, (fun _ _ _ _ _ h => by cases h), hn.outerHeld⟩ hc.1
    cases hv with
    | project h1 h2 h3 => exact .project (Scan.fetched_ev hV hy i hn hc.2 h1) (to h2) h3
    | projectErr h1 h2 => exact .projectErr (Scan.fetched_ev hV hy i hn hc.2 h1) (to h2)
    | input h1 h2 => simp only [Scan.inputs, List.mem_singleton] at h1; subst h1; exact .input (by simp [Scan.inputs]) (Scan.fetched_ev hV hy i hn hc.2 h2)
  | .table .., _, _, _, _, _, hc, _, _ | .filter .., _, _, _, _, _, hc, _, _ | .join .., _, _, _, _, _, hc, _, _ | .aggregate .., _, _, _, _, _, hc, _, _
  | .grouping .., _, _, _, _, _, hc, _, _ | .keyed .., _, _, _, _, _, hc, _, _ | .analytic .., _, _, _, _, _, hc, _, _ | .setOp .., _, _, _, _, _, hc, _, _
  | .array .., _, _, _, _, _, hc, _, _ | .withs .., _, _, _, _, _, hc, _, _ | .withRef .., _, _, _, _, _, hc, _, _ | .recursive .., _, _, _, _, _, hc, _, _
  | .recursiveRef .., _, _, _, _, _, hc, _, _ | .tvf .., _, _, _, _, _, hc, _, _ | .orderBy .., _, _, _, _, _, hc, _, _ | .limit .., _, _, _, _, _, hc, _, _
  | .pivot .., _, _, _, _, _, hc, _, _ | .unpivot .., _, _, _, _, _, hc, _, _ | .sample .., _, _, _, _, _, hc, _, _ => by simp [Scan.there] at hc
end

/-- 意味: `WITH` の式の副問い合わせ `b` を、元の文の副問い合わせと比べられる形にしたもの。変数の列は受け取らず、変数のテーブルを中で読む。渡す列は、元の文のもの `ps` にする。 -/
def Expr.unjoined (N : HeldCols) (ps : List (Col × Bool)) : Expr → Expr
  | .subquery t k _ none s => .subquery t k ps none (s.fetched N)
  | b => b

/-- 意味: `Expr.unjoined` で置き換えてよいことの検査。 -/
def Expr.joinedB (τ : VarTypes) (N : HeldCols) (ps : List (Col × Bool)) : Expr → Bool
  | .subquery _ k qs none s => k = "SCALAR" && decide (ps.map (·.1.id)).Nodup && decide (qs.map (·.1.id)).Nodup &&
      (qs.all fun c => colThere τ N ((qs.map (·.1.id)).filter fun i => (N.lookup i).isNone) (qs.map (·.1.id)) c && ((N.lookup c.1.id).isSome || ps.contains c)) && s.there τ N (qs.map (·.1.id))
  | _ => false

/-- 題名: `WITH` の式の副問い合わせが、変数のテーブルを中で読んでも、結合した変数の列を受け取っても、中で読むときの結果は、すべて許される

変数:
* `τ` — 変数の型
* `V` — 変数の値
* `N` — 結合した変数の列
* `ps` — 元の文の副問い合わせに渡る列
* `b` — 書き直した式 -/
theorem unjoined_into (hV : Typed τ V) {ps : List (Col × Bool)} {b : Expr} (h : b.joinedB τ N ps = true) : Into V N (b.unjoined N ps) b := by
  unfold Expr.joinedB at h
  split at h
  · rename_i t k qs s
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩ := h
    intro M y o r hy
    have hn : Near V N ((qs.map (·.1.id)).filter fun i => (N.lookup i).isNone) (qs.map (·.1.id)) o r o r := ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun i n x h5 h6 _ => hy.2 i n x h5 h6,
      fun i n x h5 _ h7 => by have := (List.mem_filter.1 h7).2; simp [h5] at this⟩
    have := narrowed_to (M := M) (t := t) (Scan.fetched_head N s) (fun hp => params_held hp hn hV h2 h1 (fun c hc => (h3 c hc).1) fun c hc hl => by simpa [hl] using (h3 c hc).2) fun q => Scan.fetched_ev hV hy.1 s (q .empty) h4
    exact ⟨fun _ => this.ev, fun p e h5 h6 => this.apart ⟨p, h5, h6⟩⟩
  · cases h

end Flowtract.GoogleSql.Tree
