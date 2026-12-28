import Flowtract.GoogleSql.Tree.PlainPivot
import Flowtract.GoogleSql.Tree.Settled

/-!
# Flowtract.GoogleSql.Tree.PlainUnpivot — UNPIVOT is the expansion of an array

`plainUnpivot_ev`: what `Tree.Sem` permits for `UNPIVOT` is exactly what it permits for the scans `Tree.Plain` writes: an array with one
STRUCT per group of columns, expanded, without the elements whose values are all NULL.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each World)

variable {M : Meaning} {x : Ctx} {o r : Asn}

/-! ## Expressions that cannot fail -/

/-- 意味: 式が失敗せず、`v` があればその値になり、無ければ、許される結果を持たないこと。 -/
def Partly (M : Meaning) (x : Ctx) (o r : Asn) (a : Expr) (v : Option Value) : Prop := ∀ res, Expr.Ev M x o r a res ↔ ∃ u, v = some u ∧ res = .ok u

/-- The value of a column or a constant. -/
def leafVal (r : Asn) : Expr → Option Value
  | .col c false => r c.id
  | .lit _ l _ _ => l.value?
  | _ => none

theorem partly_col {c : Col} : Partly M x o r (.col c false) (r c.id) := fun res =>
  ⟨fun h => (by cases h with | col h => exact ⟨_, h, rfl⟩), fun ⟨_, h, e⟩ => e ▸ .col h⟩

theorem partly_lit {a : Expr} {v : Value} (h : litOf? a = some v) : Partly M x o r a (leafVal r a) ∧ leafVal r a = some v := by
  cases a <;> try cases h
  exact ⟨fun res => ⟨fun h => (by cases h with | lit h => exact ⟨_, h, rfl⟩), fun ⟨_, h, e⟩ => e ▸ .lit h⟩, h⟩

theorem partly_exprs {F : Expr → Option Value} : ∀ {es : List Expr}, (∀ e ∈ es, Partly M x o r e (F e)) → ∀ res,
    Exprs.Ev M x o r es res ↔ ∃ vs, es.mapM F = some vs ∧ res = .ok vs
  | [], _, res => ⟨fun h => (by cases h with | nil => exact ⟨[], rfl, rfl⟩ | err h _ => cases h), fun ⟨_, h, e⟩ => (by cases h; exact e ▸ .nil)⟩
  | e :: es, h, res => by
    have ih := partly_exprs (es := es) fun e he => h e (.tail _ he)
    have hn : ∀ a ∈ e :: es, ∀ er, ¬ Expr.Ev M x o r a (.error er) := fun a ha er hv => by
      obtain ⟨_, _, h⟩ := (h a ha _).1 hv; cases h
    constructor
    · intro hv
      cases hv with
      | cons h1 h2 =>
        obtain ⟨v, h3, h4⟩ := (h e (.head _) _).1 h1
        obtain ⟨vs, h5, h6⟩ := (ih _).1 h2
        cases h4; cases h6
        exact ⟨_, by simp [h3, h5], rfl⟩
      | err h1 h2 => exact absurd h2 (hn _ h1 _)
    · rintro ⟨vs, h1, rfl⟩
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
      obtain ⟨v, h2, vs, h3, h4⟩ := h1
      cases h4
      exact .cons ((h e (.head _) _).2 ⟨v, h2, rfl⟩) ((ih _).2 ⟨vs, h3, rfl⟩)

theorem partly_struct {F : Expr → Option Value} {t : Ty} {es : List Expr} (h : ∀ e ∈ es, Partly M x o r e (F e)) :
    Partly M x o r (.makeStruct t es) ((es.mapM F).map fun vs => some (.struct vs)) := by
  intro res
  constructor
  · intro hv
    cases hv with
    | makeStruct h1 => obtain ⟨vs, h2, h3⟩ := (partly_exprs h _).1 h1; cases h3; exact ⟨_, by rw [h2]; rfl, rfl⟩
    | makeErr h1 => obtain ⟨vs, _, h3⟩ := (partly_exprs h _).1 h1; cases h3
  · rintro ⟨u, h1, rfl⟩
    obtain ⟨vs, h2, rfl⟩ := Option.map_eq_some_iff.1 h1
    exact .makeStruct ((partly_exprs h _).2 ⟨vs, h2, rfl⟩)

/-! ## The array of a row -/

/-- The values of a group of columns, with its label. -/
abbrev Group := List Value × Value

/-- 意味: 組と名前からなる STRUCT。 -/
def Group.row (p : Group) : Value := some (.struct (p.1 ++ [p.2]))

/-- 意味: 行 `r` の、組ごとの値。 -/
def groupsOf (r : Asn) (args : List (List ColId × Value)) : Option (List Group) := args.mapM fun a => do some (← r.vals a.1, a.2)

theorem group_struct {t : Ty} {a : List Col} {l : Expr} {v : Value} (hl : litOf? l = some v) :
    Partly M x o r (.makeStruct t (a.map (.col · false) ++ [l])) ((r.vals (a.map (·.id))).map fun u => Group.row (u, v)) := by
  have h := partly_struct (M := M) (x := x) (o := o) (t := t) (F := leafVal r) (es := a.map (.col · false) ++ [l]) fun e he => by
    rcases List.mem_append.1 he with he | he
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 he; exact partly_col
    · cases List.mem_singleton.1 he; exact (partly_lit hl).1
  have e : (a.map (Expr.col · false) ++ [l]).mapM (leafVal r) = (r.vals (a.map (·.id))).map (· ++ [v]) := by
    rw [List.mapM_append, List.mapM_map]
    have : (List.mapM (leafVal r ∘ fun c => Expr.col c false) a) = r.vals (a.map (·.id)) := by rw [Asn.vals, List.mapM_map]; rfl
    rw [this]
    cases r.vals (a.map (·.id)) <;> simp [(partly_lit (M := M) (x := x) (o := o) (r := r) hl).2]
  rw [e, Option.map_map] at h
  exact h

theorem groups_ev {t : Ty} : ∀ {as : List (List Col)} {ls : List Expr} {l : List Value}, ls.mapM litOf? = some l → ∀ res,
    Exprs.Ev M x o r (plainUnpivot.unpivotRows t as ls) res ↔ ∃ ps, groupsOf r ((as.map fun a => a.map (·.id)).zip l) = some ps ∧ res = .ok (ps.map Group.row)
  | [], ls, l, _, res => ⟨fun h => (by cases h with | nil => exact ⟨[], rfl, rfl⟩ | err h _ => cases h), fun ⟨_, h, e⟩ => (by cases h; exact e ▸ .nil)⟩
  | _ :: _, [], l, h, res => by
    cases h
    exact ⟨fun h => (by cases h with | nil => exact ⟨[], rfl, rfl⟩ | err h _ => cases h), fun ⟨_, h, e⟩ => (by cases h; exact e ▸ .nil)⟩
  | a :: as, e :: ls, l, h, res => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, h1, vs, h2, h3⟩ := h
    cases h3
    have ih := groups_ev (t := t) (as := as) h2
    have hp := group_struct (M := M) (x := x) (o := o) (r := r) (t := t) (a := a) h1
    have hh : plainUnpivot.unpivotRows t (a :: as) (e :: ls) = .makeStruct t (a.map (.col · false) ++ [e]) :: plainUnpivot.unpivotRows t as ls := rfl
    rw [hh]
    constructor
    · intro hv
      cases hv with
      | cons h4 h5 =>
        obtain ⟨u, h6, h7⟩ := (hp _).1 h4
        obtain ⟨ps, h8, h9⟩ := (ih _).1 h5
        cases h7; cases h9
        obtain ⟨u', h10, rfl⟩ := Option.map_eq_some_iff.1 h6
        exact ⟨(u', v) :: ps, by unfold groupsOf at h8 ⊢; rw [List.map_cons, List.zip_cons_cons, List.mapM_cons, h8]; simp only [h10]; rfl, rfl⟩
      | err h4 h5 =>
        rcases List.mem_cons.1 h4 with rfl | h4
        · obtain ⟨_, _, h⟩ := (hp _).1 h5; cases h
        · obtain ⟨_, _, h⟩ := (ih _).1 (.err h4 h5); cases h
    · rintro ⟨ps, h4, rfl⟩
      unfold groupsOf at h4
      simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h4
      obtain ⟨p, ⟨u, h5, h6⟩, qs, h7, h8⟩ := h4
      cases h6; cases h8
      exact .cons ((hp _).2 ⟨_, by rw [h5]; rfl, rfl⟩) ((ih _).2 ⟨qs, h7, rfl⟩)

/-! ## The expansion -/

/-- 意味: 行と、その行の組との対。 -/
def spread (l : List Asn) (pss : List (List Group)) : List (Asn × Group) := (List.zipWith (fun r ps => ps.map (r, ·)) l pss).flatten

/-- The row with the STRUCT of a group in the column `e`. -/
def expanded (e : ColId) (q : Asn × Group) : Asn := q.1.with (.of [e] [q.2.row])

theorem unnest_groups {A : Expr} {args : List (List ColId × Value)} {e : ColId}
    (hA : ∀ r res, Expr.Ev M x o r A res ↔ ∃ ps, groupsOf r args = some ps ∧ res = .ok (some (.arr (ps.map Group.row)))) : ∀ {l : List Asn} {res},
    Unnest.Ev M x o A [e] none false l res ↔ ∃ pss, l.mapM (groupsOf · args) = some pss ∧ res = .ok ((spread l pss).map (expanded e))
  | [], res => ⟨fun h => (by cases h with
      | nil => exact ⟨[], rfl, rfl⟩
      | err h _ => cases h
      | onErr h _ _ => cases h), fun ⟨_, h, h'⟩ => (by cases h; exact h' ▸ .nil)⟩
  | r :: l, res => by
    have ih := fun res => unnest_groups (e := e) hA (l := l) (res := res)
    have he : ∀ ps : List Group, ((elements (some (.arr (ps.map Group.row)))).zipIdx.map fun u => r.with (.of [e] [u.1, Value.int u.2])) = ps.map fun p => expanded e (r, p) := fun ps => by
      have : (fun u : Value × Nat => r.with (.of [e] [u.1, Value.int u.2])) = (fun v => r.with (.of [e] [v])) ∘ Prod.fst := by
        funext u i; simp [Asn.with, Asn.of]
      rw [this, ← List.map_map, List.zipIdx_map_fst]
      simp [elements, expanded, Function.comp_def]
    constructor
    · intro h
      cases h with
      | cons h1 h2 h3 =>
        obtain ⟨ps, h4, h5⟩ := (hA _ _).1 h1
        cases h5
        cases h2
        obtain ⟨pss, h6, h7⟩ := (ih _).1 h3
        cases h7
        refine ⟨ps :: pss, by simp [h4, h6], ?_⟩
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, he, spread, List.zipWith_cons_cons, List.flatten_cons, List.map_append, List.map_map, Function.comp_def]
      | err h1 h2 => obtain ⟨_, _, h⟩ := (hA _ _).1 h2; cases h
      | onErr h1 h2 h3 => cases h3
    · rintro ⟨pss, h1, rfl⟩
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
      obtain ⟨ps, h2, pss, h3, h4⟩ := h1
      cases h4
      have h5 := Unnest.Ev.cons (on := none) (out := false) (cs := [e]) ((hA _ _).2 ⟨ps, h2, rfl⟩) .all ((ih _).2 ⟨pss, h3, rfl⟩)
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, he] at h5
      simpa only [spread, List.zipWith_cons_cons, List.flatten_cons, List.map_append, List.map_map, Function.comp_def] using h5

/-! ## The fields of a group -/

/-- The fields of the STRUCT in the column `e`. -/
def fieldsIn (e : ColId) (r : Asn) : List Value := match r e with
  | some (some (.struct xs)) => xs
  | _ => []

variable {D : Decls} {w : World} {node : String}

theorem if_settled [hM : M.Whole] {f : Fn} (hf : f.name = "GoogleSQL:if") {t : Ty} {c a b : Expr} {u : Bool} {va vb : Value} (hc : Settled M x o r c (bv u)) (ha : Settled M x o r a va)
    (hb : Settled M x o r b vb) : Settled M x o r (.call f t [c, a, b]) (if u then va else vb) := by
  intro res
  constructor
  · intro h
    rcases if_ev hf h with ⟨h1, h2⟩ | ⟨v, h1, h2, h3⟩ | ⟨e, rfl, h1 | ⟨q, h1, s, h2, h3⟩⟩
    · cases u with
      | true => exact (ha _).1 h2
      | false => cases (hc _).1 h1
    · cases (hc _).1 h1
      cases u with
      | true => exact absurd rfl h2
      | false => rcases h3 with h3 | h3; exact (hb _).1 h3; cases h3
    · cases (hc _).1 h1
    · have h4 := apart_error h2 h3
      rcases List.mem_cons.1 h1 with rfl | h1
      · cases (ha _).1 h4
      · cases List.mem_singleton.1 h1; cases (hb _).1 h4
  · rintro rfl
    cases u with
    | true => exact .ifTrue hf ((hc _).2 rfl) ((ha _).2 rfl)
    | false => exact .ifElse hf ((hc _).2 rfl) nofun ((hb _).2 rfl)

theorem field_settled {t : Ty} {e : Col} {xs : List Value} (h : r e.id = some (some (.struct xs))) {i : Nat} {v : Value} (hv : xs[i]? = some v) :
    Settled M x o r (.getField t (.col e false) i) v := by
  have hc := col_settled (M := M) (x := x) (o := o) h
  intro res
  constructor
  · intro h'
    cases h' with
    | getField h1 h2 => cases (hc _).1 h1; rw [hv] at h2; cases h2; rfl
    | getNull h1 => cases (hc _).1 h1
    | getBad h1 h2 => cases (hc _).1 h1; rw [h2 _ rfl] at hv; cases hv
    | getErr h1 => cases (hc _).1 h1
  · rintro rfl; exact .getField ((hc _).2 rfl) hv

theorem isNull_settled (hn : Extern.leaves D.externs (builtin "$is_null") = true) {a : Expr} (hp : partOf a = none) {v : Value} (ha : Settled (meaning D w node) x o r a v) :
    Settled (meaning D w node) x o r (.call (builtin "$is_null") boolTy [a]) (bv v.isNone) := by
  have hv : valueArgs [a] = [a] := by simp [valueArgs, hp]
  have he := exprs_settled (es := [a]) (vs := [v]) ⟨ha, trivial⟩
  intro res
  constructor
  · intro h
    obtain ⟨vs, h1, h2⟩ | ⟨e, rfl, h1⟩ := leaf_ev (Leaf.isNull hn) h
    · rw [hv] at h1; cases (he _).1 h1; exact h2
    · rw [hv] at h1; cases (he _).1 h1
  · rintro rfl
    exact leaf_ok (Leaf.isNull hn) (as := [a]) (by simp [hp]) (by rw [hv]; exact (he _).2 rfl)

theorem anySet_settled (hn : Extern.leaves D.externs (builtin "$is_null") = true) {e : Col} {xs : List Value} (h : r e.id = some (some (.struct xs))) :
    ∀ (cs : List Col) (k : Nat), k + cs.length ≤ xs.length → Settled (meaning D w node) x o r (anySet e cs k) (bv (((xs.drop k).take cs.length).any (·.isSome)))
  | [], k, _ => by rw [List.length_nil, List.take_zero]; exact lit_settled rfl
  | c :: cs, k, hl => by
    simp only [List.length_cons] at hl
    have hk : k < xs.length := by omega
    have ih := anySet_settled hn h cs (k + 1) (by omega)
    have h1 := if_settled (f := builtin "if") rfl (t := boolTy) (isNull_settled hn (a := .getField c.type (.col e false) k) rfl (field_settled h (List.getElem?_eq_getElem hk)))
      ih (lit_settled (t := boolTy) (b := false) (i := 0) (l := .bool true) (v := bv true) rfl)
    rw [List.drop_eq_getElem_cons hk, List.length_cons, List.take_succ_cons, List.any_cons]
    refine cast (congrArg _ ?_) h1
    cases xs[k] <;> simp

theorem fields_settled {e : Col} {xs : List Value} (h : r e.id = some (some (.struct xs))) : ∀ (cs : List Col) (k : Nat), k + cs.length = xs.length →
    Each (Settled M x o r) (((cs.zipIdx k).map fun c => (c.1, Expr.getField c.1.type (.col e false) c.2)).map (·.2)) (xs.drop k)
  | [], k, hl => by
    have : xs.drop k = [] := List.drop_eq_nil_of_le (Nat.le_of_eq hl.symm)
    rw [this]; exact trivial
  | c :: cs, k, hl => by
    simp only [List.length_cons] at hl
    have hk : k < xs.length := by omega
    rw [List.drop_eq_getElem_cons hk]
    exact ⟨field_settled h (List.getElem?_eq_getElem hk), fields_settled h cs (k + 1) (by omega)⟩

/-! ## UNPIVOT -/

/-- Whether UNPIVOT makes a row of a group. -/
def yields (n : Bool) (q : Asn × Group) : Bool := n || q.2.1.any (·.isSome)

/-- The row UNPIVOT makes of a group. -/
def unpivotedRow (ids : List ColId) (q : Asn × Group) : Asn := q.1.with (.of ids (q.2.1 ++ [q.2.2]))

theorem unpivoted_rows {vs : List ColId} {c : ColId} {n : Bool} {args : List (List ColId × Value)} : ∀ {l : List Asn} {rows : List (List Asn)},
    l.mapM (unpivoted vs c n args) = some rows → ∃ pss, l.mapM (groupsOf · args) = some pss ∧ rows.flatten = ((spread l pss).filter (yields n)).map (unpivotedRow (vs ++ [c]))
  | [], _, h => by cases h; exact ⟨[], rfl, rfl⟩
  | r :: l, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, h1, rs, h2, h3⟩ := h
    cases h3
    obtain ⟨pss, h4, h5⟩ := unpivoted_rows h2
    obtain ⟨ps, h6, h7⟩ := Option.bind_eq_some_iff.1 h1
    cases h7
    refine ⟨ps :: pss, by simp only [List.mapM_cons, show groupsOf r args = some ps from h6, h4]; rfl, ?_⟩
    rw [List.flatten_cons, h5]
    simp only [spread, List.zipWith_cons_cons, List.flatten_cons, List.filter_append, List.map_append, List.filter_map, List.map_map]
    rfl

theorem rows_unpivoted {vs : List ColId} {c : ColId} {n : Bool} {args : List (List ColId × Value)} : ∀ {l : List Asn} {pss : List (List Group)},
    l.mapM (groupsOf · args) = some pss → ∃ rows, l.mapM (unpivoted vs c n args) = some rows ∧ rows.flatten = ((spread l pss).filter (yields n)).map (unpivotedRow (vs ++ [c]))
  | [], _, h => by cases h; exact ⟨[], rfl, rfl⟩
  | r :: l, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ps, h1, pss, h2, h3⟩ := h
    cases h3
    obtain ⟨rows, h4, h5⟩ := rows_unpivoted (vs := vs) (c := c) (n := n) h2
    have h6 : unpivoted vs c n args r = some ((ps.filter fun p => n || p.1.any (·.isSome)).map fun p => r.with (.of (vs ++ [c]) (p.1 ++ [p.2]))) := by
      unfold unpivoted; rw [show (List.mapM _ args : Option (List Group)) = some ps from h1]; rfl
    refine ⟨_ :: rows, by simp only [List.mapM_cons, h6, h4]; rfl, ?_⟩
    rw [List.flatten_cons, h5]
    simp only [spread, List.zipWith_cons_cons, List.flatten_cons, List.filter_append, List.map_append, List.filter_map, List.map_map]
    rfl

theorem spread_width {args : List (List ColId × Value)} {m : Nat} (ha : ∀ a ∈ args, a.1.length = m) : ∀ {l : List Asn} {pss : List (List Group)},
    l.mapM (groupsOf · args) = some pss → ∀ q ∈ spread l pss, q.2.1.length = m
  | [], _, h, q, hq => by cases h; cases hq
  | r :: l, _, h, q, hq => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ps, h1, pss, h2, h3⟩ := h
    cases h3
    simp only [spread, List.zipWith_cons_cons, List.flatten_cons] at hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      obtain ⟨a, h4, h5⟩ := Each.of_mem (mapM_some.1 h1) p hp
      obtain ⟨u, h6, h7⟩ := Option.bind_eq_some_iff.1 h5
      cases h7
      exact (vals_len h6).trans (ha a h4)
    · exact spread_width ha h2 q hq

theorem value_at {j : ColId} : ∀ {ids : List ColId} {vs : List Value}, ids.length = vs.length → j ∈ ids → ∃ v, Asn.of ids vs j = some v
  | i :: ids, v :: vs, h, hj => by
    simp only [Asn.of]
    split
    · exact ⟨_, rfl⟩
    · exact value_at (by simpa using h) ((List.mem_cons.1 hj).resolve_left ‹_›)

/-- What the scans above the array deliver: the rows of the groups that are yields, in any order. -/
def Spreads (M : Meaning) (x : Ctx) (o : Asn) (s : Scan) (args : List (List ColId × Value)) (p : Asn × Group → Bool) (g : Asn × Group → Asn) (t : Scan) : Prop :=
  ∀ res, Scan.Ev M x o t res ↔ match res with
    | .ok k => ∃ l pss, Scan.Ev M x o s (.ok l) ∧ l.mapM (groupsOf · args) = some pss ∧ k.Perm (((spread l pss).filter p).map g)
    | .error e => Scan.Ev M x o s (.error e)

theorem array_spreads {s : Scan} {A : Expr} {args : List (List ColId × Value)} {e : Col} {hd : Head} (hh : hd.ordered = false)
    (hA : ∀ r res, Expr.Ev M x o r A res ↔ ∃ ps, groupsOf r args = some ps ∧ res = .ok (some (.arr (ps.map Group.row)))) :
    Spreads M x o s args (fun _ => true) (fun q => Asn.only hd.ids (expanded e.id q)) (.array hd (some s) [A] [e] none none false) := by
  have hd' : ∀ l l', Delivered hd l l' ↔ l'.Perm (l.map (Asn.only hd.ids)) := fun l l' => by simp [Delivered, hh]
  have ht : ∀ l : List (Asn × Group), l.filter (fun _ => true) = l := fun l => by simp
  intro res
  constructor
  · intro h
    cases h with
    | array h1 h2 h3 =>
      cases h1 with
      | some h1 =>
        obtain ⟨pss, h4, h5⟩ := (unnest_groups (e := e.id) hA).1 h2
        cases h5
        rw [hd', List.map_map] at h3
        exact ⟨_, pss, h1, h4, by rw [ht]; exact h3⟩
    | arrayErr h1 h2 => obtain ⟨_, _, h⟩ := (unnest_groups (e := e.id) hA).1 h2; cases h
    | input hm h1 => cases List.mem_singleton.1 hm; exact h1
  · cases res with
    | error _ => exact fun h => .input (.head _) h
    | ok k =>
      rintro ⟨l, pss, h1, h2, h3⟩
      refine .array (.some h1) ((unnest_groups (e := e.id) hA).2 ⟨pss, h2, rfl⟩) ?_
      rw [ht] at h3
      rw [hd', List.map_map]; exact h3

theorem filter_spreads {s t : Scan} {args : List (List ColId × Value)} {g : Asn × Group → Asn} {hd : Head} (hh : hd.ordered = false) {m : Nat} (ha : ∀ a ∈ args, a.1.length = m)
    (ht : Spreads M x o s args (fun _ => true) g t) (hg : ∀ q, Asn.only hd.ids (g q) = g q) {p : Expr} {f : Asn → Value}
    (hp : ∀ q : Asn × Group, q.2.1.length = m → Settled M x o (g q) p (f (g q)) ∧ f (g q) = bv (q.2.1.any (·.isSome))) :
    Spreads M x o s args (yields false) g (.filter hd t p) := by
  have hq : ∀ {l pss k}, l.mapM (groupsOf · args) = some pss → List.Perm k (((spread l pss).filter fun _ => true).map g) → ∀ r ∈ k, ∃ q ∈ spread l pss, q.2.1.length = m ∧ g q = r := by
    intro l pss k h1 h2 r hr
    obtain ⟨q, h3, h4⟩ := List.mem_map.1 (h2.mem_iff.1 hr)
    have h3 := (List.mem_filter.1 h3).1
    exact ⟨q, h3, spread_width ha h1 q h3, h4⟩
  have key : ∀ {l pss k}, l.mapM (groupsOf · args) = some pss → List.Perm k (((spread l pss).filter fun _ => true).map g) →
      ((k.filter fun r => f r = some (.bool true)).map (Asn.only hd.ids)).Perm (((spread l pss).filter (yields false)).map g) := by
    intro l pss k h1 h2
    refine ((h2.filter _).map _).trans (.of_eq ?_)
    rw [show ((spread l pss).filter fun _ => true) = spread l pss by simp, List.filter_map, List.map_map]
    have e1 : (Asn.only hd.ids ∘ g) = g := funext hg
    rw [e1]
    congr 1
    refine List.filter_congr fun q hq' => ?_
    simp only [Function.comp, (hp q (spread_width ha h1 q hq')).2, yields, Bool.false_or]
    cases q.2.1.any (·.isSome) <;> simp [bv]
  intro res
  rw [filter_settled (f := f) fun l h r hr => ?_]
  · cases res with
    | error e => exact ht (.error e)
    | ok k' =>
      simp only [Delivered, hh, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨k, h1, h2⟩
        obtain ⟨l, pss, h3, h4, h5⟩ := (ht _).1 h1
        exact ⟨l, pss, h3, h4, h2.trans (key h4 h5)⟩
      · rintro ⟨l, pss, h3, h4, h5⟩
        exact ⟨_, (ht _).2 ⟨l, pss, h3, h4, .refl _⟩, h5.trans (key h4 (.refl _)).symm⟩
  · obtain ⟨l', pss, _, h4, h5⟩ := (ht _).1 h
    obtain ⟨q, _, h6, rfl⟩ := hq h4 h5 r hr
    exact (hp q h6).1

/-- **UNPIVOT is the expansion of an array written for it.** -/
theorem plainUnpivot_ev (h : Head) (i : Scan) (vs : List Col) (c : Col) (ls : List Expr) (as : List (List Col)) (ps : List (Col × Expr)) (n : Bool)
    (res : Except Err (List Asn)) : Scan.Ev (meaning D w node) x o (.unpivot h i vs c ls as ps n) res ↔
      Scan.Ev (meaning D w node) x o (plainUnpivot D.externs h i vs c ls as ps n) res := by
  unfold plainUnpivot
  extract_lets below row e wide all
  split
  case isFalse => exact .rfl
  rename_i hf
  simp only [unpivotFits, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.all_eq_true, beq_iff_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hf
  obtain ⟨l, h2⟩ := Option.isSome_iff_exists.1 h2
  let args := (as.map fun a => a.map (·.id)).zip l
  have ha : ∀ a ∈ args, a.1.length = vs.length := fun a hm => by
    obtain ⟨b, hb, e⟩ := List.mem_map.1 (List.of_mem_zip hm).1
    rw [← e, List.length_map]; exact h4 b hb
  have hparts : ∀ as' ls', valueArgs (plainUnpivot.unpivotRows row as' ls') = plainUnpivot.unpivotRows row as' ls' ∧ (plainUnpivot.unpivotRows row as' ls').filterMap partOf = [] := fun as' ls' => by
    refine ⟨List.filter_eq_self.2 fun a hm => ?_, List.filterMap_eq_nil_iff.2 fun a hm => ?_⟩ <;>
      (obtain ⟨_, _, rfl⟩ := List.mem_map.1 hm; rfl)
  have hA : ∀ r res, Expr.Ev (meaning D w node) x o r (.call (builtin "$make_array") (.array row) (plainUnpivot.unpivotRows row as ls)) res ↔
      ∃ ps, groupsOf r args = some ps ∧ res = .ok (some (.arr (ps.map Group.row))) := by
    intro r res
    constructor
    · intro hv
      obtain ⟨us, g1, g2⟩ | ⟨er, _, g1⟩ := leaf_ev (Leaf.makeArray h7) hv
      · rw [(hparts _ _).1] at g1
        obtain ⟨ps, g3, g4⟩ := (groups_ev h2 _).1 g1
        cases g4; exact ⟨ps, g3, g2⟩
      · rw [(hparts _ _).1] at g1
        obtain ⟨_, _, g4⟩ := (groups_ev h2 _).1 g1; cases g4
    · rintro ⟨ps, g1, rfl⟩
      exact leaf_ok (Leaf.makeArray h7) (hparts _ _).2 (by rw [(hparts _ _).1]; exact (groups_ev h2 _).2 ⟨ps, g1, rfl⟩)
  let g : Asn × Group → Asn := fun q => Asn.only wide.ids (expanded e.id q)
  have hwide : wide.ids = (kept below).map (·.id) ++ [e.id] := by
    have : kept [e] = [e] := kept_all (by simpa using h5)
    simp only [Head.ids, Head.cols, wide]
    rw [show kept (below ++ [e]) = kept below ++ kept [e] from List.filter_append .., this, List.map_append]; rfl
  have hge : ∀ q, g q e.id = some q.2.row := fun q => by
    simp [g, Asn.only, hwide, expanded, Asn.with, Asn.of]
  have hS1 := array_spreads (M := meaning D w node) (x := x) (o := o) (s := passedOn i ps) (e := e) (hd := wide) rfl hA
  have hfields : ∀ q, fieldsIn e.id (g q) = q.2.1 ++ [q.2.2] := fun q => by simp [fieldsIn, hge, Group.row]
  have hS : Spreads (meaning D w node) x o (passedOn i ps) args (yields n) g (if n then all else .filter wide all (anySet e vs 0)) := by
    cases n with
    | true => exact hS1
    | false =>
      refine filter_spreads rfl ha hS1 (fun q => only_ids (fun _ h => h) _) (f := fun r => bv (((fieldsIn e.id r).take vs.length).any (·.isSome))) fun q hq => ?_
      have h9 : ((fieldsIn e.id (g q)).take vs.length) = q.2.1 := by rw [hfields, ← hq, List.take_left]
      refine ⟨?_, congrArg (fun l : List Value => bv (l.any (·.isSome))) h9⟩
      have := anySet_settled (w := w) (node := node) (x := x) (o := o) h8 (hge q) vs 0 (by simp [hq])
      rwa [List.drop_zero, ← hfields] at this
  have hids : ((vs ++ [c]).zipIdx.map fun c => (c.1, Expr.getField c.1.type (.col e false) c.2)).map (·.1.id) = vs.map (·.id) ++ [c.id] := by
    rw [List.map_map, show ((fun a : Col × Expr => a.1.id) ∘ fun c : Col × Nat => (c.1, Expr.getField c.1.type (.col e false) c.2)) = (·.id) ∘ Prod.fst from rfl,
      ← List.map_map, List.zipIdx_map_fst, List.map_append]; rfl
  have hrow : ∀ q : Asn × Group, q.2.1.length = vs.length →
      Asn.only h.ids ((g q).with (.of (vs.map (·.id) ++ [c.id]) (fieldsIn e.id (g q)))) = Asn.only h.ids (unpivotedRow (vs.map (·.id) ++ [c.id]) q) := fun q hq => by
    rw [hfields]
    funext j
    simp only [Asn.only, unpivotedRow, Asn.with]
    split
    · rename_i hj
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hj
      obtain ⟨k', hk', e1⟩ := List.any_eq_true.1 (h6 k hk)
      have e1 : k'.id = k.id := by simpa using e1
      rw [List.append_assoc] at hk'
      rcases List.mem_append.1 hk' with hk' | hk'
      · have hne : k.id ≠ e.id := by
          rw [← e1]
          exact Nat.ne_of_lt (fresh_above (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.1 hk').1))))
        have : g q k.id = q.1 k.id := by
          have hm : k.id ∈ wide.ids := by rw [hwide, ← e1]; exact List.mem_append_left _ (List.mem_map_of_mem hk')
          simp [g, Asn.only, hm, expanded, Asn.with, Asn.of, hne, Asn.empty]
        rw [this]
      · obtain ⟨v, hv⟩ := value_at (j := k.id) (ids := vs.map (·.id) ++ [c.id]) (vs := q.2.1 ++ [q.2.2]) (by simp [hq])
          (by rw [← e1]; simpa using List.mem_map_of_mem (f := (·.id)) hk')
        rw [hv]; rfl
    · rfl
  have hwidth : ∀ {t pss}, t.mapM (groupsOf · args) = some pss → ∀ q ∈ (spread t pss).filter (yields n), q.2.1.length = vs.length :=
    fun h9 q hq => spread_width ha h9 q (List.mem_filter.1 hq).1
  have hsum : ∀ {t pss k}, t.mapM (groupsOf · args) = some pss → List.Perm k (((spread t pss).filter (yields n)).map g) →
      ((k.map fun r => r.with (.of (vs.map (·.id) ++ [c.id]) (fieldsIn e.id r))).map (Asn.only h.ids)).Perm
        ((((spread t pss).filter (yields n)).map (unpivotedRow (vs.map (·.id) ++ [c.id]))).map (Asn.only h.ids)) := by
    intro t pss k h9 h10
    refine ((h10.map _).map _).trans (.of_eq ?_)
    simp only [List.map_map]
    exact List.map_congr_left fun q hq => hrow q (hwidth h9 q hq)
  rw [project_settled (f := fieldsIn e.id) fun k hk r hr => ?_]
  · rw [hids]
    cases res with
    | error er =>
      refine Iff.trans ⟨fun hv => ?_, fun hv => .unpivotErr hv⟩ (hS (.error er)).symm
      cases hv with
      | unpivotErr hv => exact hv
      | input hm _ => cases hm
    | ok l' =>
      simp only [Delivered, h1, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro hv
        cases hv with
        | unpivot g1 g2 g3 g4 g5 g6 =>
          rw [h2] at g1; cases g1
          obtain ⟨pss, g7, g8⟩ := unpivoted_rows g5
          simp only [Delivered, h1, Bool.false_eq_true, ↓reduceIte] at g6
          rw [g8] at g6
          exact ⟨_, (hS (.ok _)).2 ⟨_, pss, g4, g7, .refl _⟩, g6.trans (hsum g7 (.refl _)).symm⟩
      · rintro ⟨k, g1, g2⟩
        obtain ⟨t, pss, g3, g4, g5⟩ := (hS (.ok _)).1 g1
        obtain ⟨rows, g6, g7⟩ := rows_unpivoted (vs := vs.map (·.id)) (c := c.id) (n := n) g4
        refine .unpivot h2 h3 h4 g3 g6 ?_
        simp only [Delivered, h1, Bool.false_eq_true, ↓reduceIte]
        rw [g7]; exact g2.trans (hsum g4 g5)
  · obtain ⟨t, pss, _, g4, g5⟩ := (hS (.ok _)).1 hk
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (g5.mem_iff.1 hr)
    refine exprs_settled ?_
    rw [hfields]
    exact fields_settled (hge q) (vs ++ [c]) 0 (by simp [hwidth g4 q hq])

theorem plainUnpivot_head (E : List Extern) (h : Head) (i : Scan) (vs : List Col) (c : Col) (ls : List Expr) (as : List (List Col)) (ps : List (Col × Expr)) (n : Bool) :
    (plainUnpivot E h i vs c ls as ps n).head = h := by
  unfold plainUnpivot
  extract_lets
  split <;> rfl

end Flowtract.GoogleSql.Tree
