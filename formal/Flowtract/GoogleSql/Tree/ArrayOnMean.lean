import Flowtract.GoogleSql.Tree.ArrayOn
import Flowtract.GoogleSql.Tree.JoinFilter
import Flowtract.GoogleSql.Tree.Same
import Flowtract.GoogleSql.Tree.PlainSet

/-!
# Flowtract.GoogleSql.Tree.ArrayOnMean — what the UNNEST written for a condition means

The scan the reader writes for an UNNEST joined under a condition (`Tree.arrayOn`) has the outcomes `Unnest.Ev` states for the join as it is
written: every table of it is one of the join (`UnnestOn.arrayOn_ok`), every error is one of the join or that an array has more elements than INT64 can count
(`UnnestOn.arrayOn_error`), and every outcome of the join is one of it (`UnnestOn.arrayOn_all`).
-/

namespace Flowtract.GoogleSql.Tree.UnnestOn

open Core (Value Err Each)

variable {M : Meaning} {x : Ctx}

/-! ## An expression moved into a subquery -/

/-- 意味: 列の出現 `k` の値が、式を副問い合わせの中に移しても同じこと。 -/
def Moved (here : List ColId) (o r o' r' : Asn) (k : Col × Bool) : Prop :=
  (if k.2 then o k.1.id else r k.1.id) = if outside here k then o' k.1.id else r' k.1.id

theorem params_moved {here : List ColId} {o r o' r' : Asn} {ps : List (Col × Bool)} (h : ∀ k ∈ ps, Moved here o r o' r' k) (p : Asn) :
    Params o r ps p ↔ Params o' r' (ps.map fun c => (c.1, outside here c)) p := by
  have e : ps.mapM (fun c => if c.2 then o c.1.id else r c.1.id) =
      (ps.map fun c => (c.1, outside here c)).mapM (fun c => if c.2 then o' c.1.id else r' c.1.id) := by
    induction ps with
    | nil => rfl
    | cons k ps ih =>
      have e1 := h k (List.mem_cons_self ..)
      unfold Moved at e1
      simp only [List.map_cons, List.mapM_cons, e1, ih fun k hk => h k (List.mem_cons_of_mem _ hk)]
  unfold Params
  rw [e, List.map_map]; rfl

theorem subquery_to {o r o' r' : Asn} (t : Ty) (k : String) {ps ps' : List (Col × Bool)} (hp : ∀ p, Params o r ps p → Params o' r' ps' p) {i i' : Option Expr}
    (hi : OptSame (Expr.To M x o r x o' r') i i') (s : Scan) : Expr.To M x o r x o' r' (.subquery t k ps i s) (.subquery t k ps' i' s) := by
  have key : ∀ {res}, Expr.Ev M x o r (.subquery t k ps i s) res → Expr.Ev M x o' r' (.subquery t k ps' i' s) res := by
    intro res hv
    cases hv with
    | «exists» h1 h2 => cases i' with
      | none => exact .exists (hp _ h1) h2
      | some _ => exact hi.elim
    | scalarNone h1 h2 => cases i' with
      | none => exact .scalarNone (hp _ h1) h2
      | some _ => exact hi.elim
    | scalarOne h1 h2 h3 => cases i' with
      | none => exact .scalarOne (hp _ h1) h2 h3
      | some _ => exact hi.elim
    | scalarMany h1 h2 => cases i' with
      | none => exact .scalarMany (hp _ h1) h2
      | some _ => exact hi.elim
    | array h1 h2 h3 => cases i' with
      | none => exact .array (hp _ h1) h2 h3
      | some _ => exact hi.elim
    | arrayMany h1 h2 h3 => cases i' with
      | none => exact .arrayMany (hp _ h1) h2 h3
      | some _ => exact hi.elim
    | «in» hk h0 h1 h2 h3 => cases i' with
      | some _ => exact .in hk (Expr.To.ev hi h0) (hp _ h1) h2 h3
      | none => exact hi.elim
    | inNone hk h0 h1 h2 => cases i' with
      | some _ => exact .inNone hk (Expr.To.ev hi h0) (hp _ h1) h2
      | none => exact hi.elim
    | inErr hk h0 => cases i' with
      | some _ => exact .inErr hk (Expr.To.ev hi h0)
      | none => exact hi.elim
    | subErr h1 h2 => exact .subErr (hp _ h1) h2
  refine ⟨rfl, rfl, key, ?_⟩
  rintro e ⟨p, h1, h2⟩
  cases h1 with
  | sub => exact ⟨_, .sub, key h2⟩
  | operand h0 h1 => cases i' with
    | none => exact hi.elim
    | some _ => obtain ⟨p', h5, h6⟩ := Expr.To.apart hi ⟨p, h1, h2⟩; exact ⟨p', .operand h0 h5, h6⟩

mutual
/-- **An expression moved into a subquery means the same**, where the columns it reads have the same values there. -/
theorem inside_to {here : List ColId} {o r o' r' : Asn} : ∀ (e : Expr), (∀ k ∈ e.around, Moved here o r o' r' k) →
    Expr.To M x o r x o' r' e (e.inside here) ∧ Expr.To M x o' r' x o r (e.inside here) e
  | .lit t l b i, _ => ⟨⟨rfl, rfl, fun h => by cases h with | lit h => exact .lit h, fun ⟨_, h, _⟩ => by cases h⟩,
      ⟨rfl, rfl, fun h => by cases h with | lit h => exact .lit h, fun ⟨_, h, _⟩ => by cases h⟩⟩
  | .col c b, h => by
    have hk := h (c, b) (List.mem_singleton.2 rfl)
    unfold Moved at hk
    refine ⟨⟨rfl, rfl, fun h => ?_, fun ⟨_, h, _⟩ => by cases h⟩, ⟨rfl, rfl, fun h => ?_, fun ⟨_, h, _⟩ => by cases h⟩⟩
    · simp only [Expr.inside]
      generalize outside here (c, b) = w at hk ⊢
      cases b <;> cases w <;> simp only [Bool.false_eq_true, ↓reduceIte] at hk <;> cases h
      · next h => exact .col (hk ▸ h)
      · next h => exact .outer (hk ▸ h)
      · next h => exact .col (hk ▸ h)
      · next h => exact .outer (hk ▸ h)
    · simp only [Expr.inside] at h
      generalize outside here (c, b) = w at hk h
      cases b <;> cases w <;> simp only [Bool.false_eq_true, ↓reduceIte] at hk <;> cases h
      · next h => exact .col (hk.trans h)
      · next h => exact .col (hk.trans h)
      · next h => exact .outer (hk.trans h)
      · next h => exact .outer (hk.trans h)
  | .call f t as, h => have hs := insides_to as h; ⟨call_to f t hs.1, call_to f t hs.2⟩
  | .cast t a s, h => have hs := inside_to a h; ⟨cast_to t s hs.1, cast_to t s hs.2⟩
  | .makeStruct t as, h => have hs := insides_to as h; ⟨makeStruct_to t hs.1, makeStruct_to t hs.2⟩
  | .getField t a i, h => have hs := inside_to a h; ⟨getField_to t i hs.1, getField_to t i hs.2⟩
  | .withExpr t vs a b, h => have hs := inside_to b h; ⟨withExpr_to t vs a hs.1, withExpr_to t vs a hs.2⟩
  | .subquery t k ps none s, h =>
    ⟨subquery_to t k (fun p => (params_moved h p).1) (i := none) (i' := none) trivial s, subquery_to t k (fun p => (params_moved h p).2) (i := none) (i' := none) trivial s⟩
  | .subquery t k ps (some a) s, h =>
    have hs := inside_to a fun k hk => h k (List.mem_append_right _ hk)
    have hp := params_moved fun k hk => h k (List.mem_append_left _ hk)
    ⟨subquery_to t k (fun p => (hp p).1) (i := some a) (i' := some _) hs.1 s, subquery_to t k (fun p => (hp p).2) (i := some _) (i' := some a) hs.2 s⟩

theorem insides_to {here : List ColId} {o r o' r' : Asn} : ∀ (as : List Expr), (∀ k ∈ Exprs.around as, Moved here o r o' r' k) →
    Each (Expr.To M x o r x o' r') as (Exprs.inside here as) ∧ Each (Expr.To M x o' r' x o r) (Exprs.inside here as) as
  | [], _ => ⟨trivial, trivial⟩
  | a :: as, h =>
    have h1 := inside_to a fun k hk => h k (List.mem_append_left _ hk)
    have h2 := insides_to as fun k hk => h k (List.mem_append_right _ hk)
    ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
end

/-! ## Lists -/

theorem perm_map_inv {α β : Type} {f : α → β} {a b : List β} (hp : a.Perm b) : ∀ {l : List α}, b = l.map f → ∃ m : List α, a = m.map f ∧ m.Perm l := by
  induction hp with
  | nil => intro l h; exact ⟨[], rfl, by cases l with | nil => exact .refl _ | cons => cases h⟩
  | cons y _ ih =>
    intro l h
    cases l with
    | nil => cases h
    | cons z l => injection h with h1 h2; obtain ⟨m, h3, h4⟩ := ih h2; exact ⟨z :: m, by rw [h1, h3]; rfl, h4.cons _⟩
  | swap y z t =>
    intro l h
    match l, h with
    | u :: w :: l, h => injection h with h1 h2; injection h2 with h2 h3; exact ⟨w :: u :: l, by rw [h1, h2, h3]; rfl, .swap ..⟩
  | trans _ _ ih ih' => intro l h; obtain ⟨m, h1, h2⟩ := ih' h; obtain ⟨m', h3, h4⟩ := ih h1; exact ⟨m', h3, h4.trans h2⟩

theorem keep_move {ι : Type} {o₁ o₂ : Asn} {p₁ p₂ : Expr} {f g : ι → Asn} (h : ∀ e res, Expr.Ev M x o₁ (f e) p₁ res → Expr.Ev M x o₂ (g e) p₂ res) :
    ∀ {l : List ι} {k}, Keep.Ev M x o₁ (some p₁) (l.map f) (.ok k) → ∃ es : List ι, k = es.map f ∧ Keep.Ev M x o₂ (some p₂) (l.map g) (.ok (es.map g))
  | [], _, h' => by cases h'; exact ⟨[], rfl, .nil⟩
  | e :: l, _, h' => by
    cases h' with
    | yes h1 h2 => obtain ⟨es, rfl, h3⟩ := keep_move h h2; exact ⟨e :: es, rfl, .yes (h _ _ h1) h3⟩
    | no h1 h5 h2 => obtain ⟨es, rfl, h3⟩ := keep_move h h2; exact ⟨es, rfl, .no (h _ _ h1) h5 h3⟩

theorem keep_error {o : Asn} {p : Expr} {l : List Asn} {e : Err} (h : Keep.Ev M x o (some p) l (.error e)) : ∃ r ∈ l, Expr.Ev M x o r p (.error e) := by
  cases h with | err h1 h2 => exact ⟨_, h1, h2⟩

theorem computed_error {o : Asn} {cs : List (Col × Expr)} {l : List Asn} {e : Err} (h : Computed.Ev M x o cs l (.error e)) :
    ∃ r ∈ l, Exprs.Ev M x o r (cs.map (·.2)) (.error e) := by
  cases h with | err h1 h2 => exact ⟨_, h1, h2⟩

/-- Columns with one outcome on every row. -/
theorem computed_only {ι : Type} {o : Asn} {cs : List (Col × Expr)} {f : ι → Asn} {g : ι → List Value}
    (h : ∀ e res, Exprs.Ev M x o (f e) (cs.map (·.2)) res ↔ res = .ok (g e)) : ∀ {l : List ι} {res},
    Computed.Ev M x o cs (l.map f) res ↔ res = .ok (l.map fun e => (f e).with (.of (cs.map (·.1.id)) (g e))) := by
  intro l res
  constructor
  · intro hv
    cases res with
    | error e =>
      obtain ⟨r, hr, h1⟩ := computed_error hv
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hr
      cases (h _ _).1 h1
    | ok k =>
      induction l generalizing k with
      | nil => cases hv; rfl
      | cons y l ih =>
        cases hv with
        | cons h1 h2 => cases (h _ _).1 h1; cases ih _ h2; rfl
  · rintro rfl
    induction l with
    | nil => exact .nil
    | cons y l ih => exact .cons ((h _ _).2 rfl) ih

/-! ## The elements of one row -/

section
variable {a p : Expr} {c v : Col} {off : Option Col}

/-- The ids of the columns of an element. -/
abbrev newIds (c : Col) (off : Option Col) : List ColId := c.id :: (off.map (·.id)).toList

theorem newIds_eq (c : Col) (off : Option Col) : (c :: off.toList).map (·.id) = newIds c off := by cases off <;> rfl

/-- The columns of an element `e` at its position. -/
abbrev elemAsn (c : Col) (off : Option Col) (e : Value × Nat) : Asn := .of (newIds c off) [e.1, Value.int e.2]

/-- An element as a STRUCT. -/
def elemRow (off : Option Col) (e : Value × Nat) : Value := some (.struct (e.1 :: (off.map fun _ => Value.int e.2).toList))

theorem params_at {o r : Asn} : ∀ {ps : List (Col × Bool)} {q : Asn}, Params o r ps q → (ps.map (·.1.id)).Nodup → ∀ k ∈ ps, q k.1.id = if k.2 then o k.1.id else r k.1.id
  | [], _, _, _, _, h => by cases h
  | y :: ps, q, ⟨vs, h, e⟩, hn, k, hk => by
    subst e
    rw [List.mapM_cons] at h
    cases h1 : (if y.2 then o y.1.id else r y.1.id) with
    | none => rw [h1] at h; cases h
    | some w =>
      cases h2 : ps.mapM (fun c => if c.2 then o c.1.id else r c.1.id) with
      | none => rw [h1, h2] at h; cases h
      | some ws =>
        rw [h1, h2] at h; cases h
        rw [List.map_cons, List.nodup_cons] at hn
        simp only [List.map_cons, Asn.of]
        rcases List.mem_cons.1 hk with rfl | hk
        · rw [ite_eq_left rfl, h1]
        · rw [ite_eq_right fun e => hn.1 (List.mem_map.2 ⟨k, hk, e⟩)]
          exact params_at ⟨ws, h2, rfl⟩ hn.2 k hk

theorem reads_array {here : List ColId} {k : Col × Bool} (h : k ∈ a.around) : k ∈ arrayReads here a p := by
  unfold arrayReads; exact List.mem_eraseDups.2 (List.mem_append_left _ h)

theorem reads_cond {here : List ColId} {k : Col × Bool} (h : k ∈ p.around) (ho : outside here k = true) : k ∈ arrayReads here a p := by
  unfold arrayReads; exact List.mem_eraseDups.2 (List.mem_append_right _ (List.mem_filter.2 ⟨h, ho⟩))

/-- What the subquery sees: the columns it is given, of the row `r` and the rows around it. -/
structure Handed (a p : Expr) (c : Col) (off : Option Col) (o r q : Asn) : Prop where
  given : Params o r (arrayReads (newIds c off) a p) q
  nodup : ((arrayReads (newIds c off) a p).map (·.1.id)).Nodup

variable {o r q : Asn}

theorem Handed.array_moved (h : Handed a p c off o r q) : ∀ k ∈ a.around, Moved [] o r q .empty k := fun k hk => by
  unfold Moved
  rw [ite_eq_left (show outside [] k = true by simp [outside]), params_at h.given h.nodup k (reads_array hk)]

theorem elem_other {i : ColId} (h : i ∉ newIds c off) (e : Value × Nat) : elemAsn c off e i = none := by
  cases off <;> simp_all [newIds, Asn.of, Asn.empty]

theorem elem_there {i : ColId} (h : i ∈ newIds c off) (e : Value × Nat) : ∃ v, elemAsn c off e i = some v := by
  cases off with
  | none => simp only [newIds, Option.map_none, Option.toList_none, List.mem_singleton] at h; simp [Asn.of, h]
  | some f =>
    simp only [newIds, Option.map_some, Option.toList_some, List.mem_cons, List.not_mem_nil, or_false] at h
    rw [show elemAsn c (some f) e i = if i = c.id then some e.1 else if i = f.id then some (Value.int e.2) else none from rfl]
    split
    · exact ⟨_, rfl⟩
    · next e1 => rw [ite_eq_left (h.resolve_left e1)]; exact ⟨_, rfl⟩

theorem Handed.cond_moved (h : Handed a p c off o r q) (e : Value × Nat) :
    ∀ k ∈ p.around, Moved (newIds c off) o (r.with (elemAsn c off e)) q (elemAsn c off e) k := fun k hk => by
  unfold Moved
  cases ho : outside (newIds c off) k with
  | true =>
    simp only [↓reduceIte]
    rw [params_at h.given h.nodup k (reads_cond hk ho)]
    cases hb : k.2 with
    | true => rfl
    | false =>
      have hn : k.1.id ∉ newIds c off := by simpa [outside, hb] using ho
      simp only [Bool.false_eq_true, ↓reduceIte, Asn.with, elem_other hn, Option.none_or]
  | false =>
    simp only [outside, Bool.or_eq_false_iff, Bool.not_eq_false', List.contains_iff_mem] at ho
    obtain ⟨w, hw⟩ := elem_there ho.2 e
    simp only [ho.1, Bool.false_eq_true, ↓reduceIte, Asn.with, hw, Option.some_or]

/-- The columns of an element are all there is in a row of the subquery. -/
theorem elem_only (e : Value × Nat) : (Asn.empty.with (elemAsn c off e)).only (newIds c off) = elemAsn c off e := by
  funext i
  unfold Asn.only Asn.with
  by_cases h : i ∈ newIds c off
  · rw [ite_eq_left h]; simp [Asn.empty]
  · rw [ite_eq_right h, elem_other h]

theorem kept_every {cs : List Col} (h : cs.all (·.type.sql?.isSome) = true) : kept cs = cs := List.filter_eq_self.2 (List.all_eq_true.1 h)

theorem elementRow_sql {new : List Col} (h : new.all (·.type.sql?.isSome) = true) : (elementRow new).sql?.isSome = true := by
  have : ∀ {new : List Col}, new.all (·.type.sql?.isSome) = true → (Ty.sql?.fields (new.map fun c => ("", c.type))).isSome = true := by
    intro new
    induction new with
    | nil => intro _; rfl
    | cons c cs ih =>
      intro h
      simp only [List.all_cons, Bool.and_eq_true] at h
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h.1
      obtain ⟨ts, hts⟩ := Option.isSome_iff_exists.1 (ih h.2)
      simp [Ty.sql?.fields, ht, hts]
  simpa [elementRow, Ty.sql?] using this h

/-- The STRUCT of the columns, on a row of an element. -/
theorem elemStruct_only (t : Ty) (e : Value × Nat) (hf : ∀ f ∈ off, f.id ≠ c.id) {res} :
    Exprs.Ev M x q (elemAsn c off e) ([(v, Expr.makeStruct t ((c :: off.toList).map (.col · false)))].map (·.2)) res ↔ res = .ok [elemRow off e] := by
  have hc : ∀ {res}, Expr.Ev M x q (elemAsn c off e) (.col c false) res ↔ res = .ok e.1 := by
    intro res
    have h0 : elemAsn c off e c.id = some e.1 := by simp [Asn.of]
    constructor
    · intro h; cases h with | col h => rw [h0] at h; cases h; rfl
    · rintro rfl; exact .col h0
  have hs : ∀ {res}, Exprs.Ev M x q (elemAsn c off e) ((c :: off.toList).map (.col · false)) res ↔ res = .ok (e.1 :: (off.map fun _ => Value.int e.2).toList) := by
    intro res
    cases off with
    | none =>
      simp only [Option.toList_none, List.map_cons, List.map_nil, Option.map_none]
      constructor
      · intro h; cases h with
        | cons h1 h2 => cases hc.1 h1; cases h2 with | nil => rfl
        | err h1 h2 => cases List.mem_singleton.1 h1; cases hc.1 h2
      · rintro rfl; exact .cons (hc.2 rfl) .nil
    | some f =>
      have h1 : elemAsn c (some f) e f.id = some (Value.int e.2) := by simp [Asn.of, hf f rfl]
      have hd : ∀ {res}, Expr.Ev M x q (elemAsn c (some f) e) (.col f false) res ↔ res = .ok (Value.int e.2) := by
        intro res
        constructor
        · intro h; cases h with | col h => rw [h1] at h; cases h; rfl
        · rintro rfl; exact .col h1
      simp only [Option.toList_some, List.map_cons, List.map_nil, Option.map_some]
      constructor
      · intro h; cases h with
        | cons h1 h2 => cases hc.1 h1; cases h2 with
          | cons h3 h4 => cases hd.1 h3; cases h4 with | nil => rfl
        | err h1 h2 =>
          rcases List.mem_cons.1 h1 with rfl | h1
          · cases hc.1 h2
          · cases List.mem_singleton.1 h1; cases hd.1 h2
      · rintro rfl; exact .cons (hc.2 rfl) (.cons (hd.2 rfl) .nil)
  simp only [List.map_cons, List.map_nil]
  constructor
  · intro h; cases h with
    | cons h1 h2 => cases h2 with | nil => cases h1 with | makeStruct h1 => cases hs.1 h1; rfl
    | err h1 h2 => cases List.mem_singleton.1 h1; cases h2 with | makeErr h2 => cases hs.1 h2
  · rintro rfl; exact .cons (.makeStruct (hs.2 rfl)) .nil

/-- What `arrayFits` checks of the element and its position. -/
structure Fits (c : Col) (off : Option Col) (v : Col) : Prop where
  sql : (c :: off.toList).all (·.type.sql?.isSome) = true
  apart : ∀ f ∈ off, f.id ≠ c.id
  type : v.type = elementRow (c :: off.toList)

theorem inner_ids (hf : Fits c off v) : Head.ids ⟨c :: off.toList, false, []⟩ = newIds c off := by
  unfold Head.ids Head.cols; rw [kept_every hf.sql, newIds_eq]

theorem row_ids (hf : Fits c off v) : Head.ids ⟨[v], false, []⟩ = [v.id] := by
  have h := elementRow_sql hf.sql
  rw [← hf.type] at h
  simp [Head.ids, Head.cols, kept, h]

/-- The query over the elements of one row. -/
abbrev elemScan (a : Expr) (c : Col) (off : Option Col) (p : Expr) (v : Col) : Scan :=
  .project ⟨[v], false, []⟩ [(v, .makeStruct v.type ((c :: off.toList).map (.col · false)))]
    (.filter ⟨c :: off.toList, false, []⟩ (.array ⟨c :: off.toList, false, []⟩ none [a.inside []] [c] off none false) (p.inside (newIds c off)))

theorem elementsOn_eq : elementsOn a c off p v = .subquery (.array v.type) "ARRAY" (arrayReads (newIds c off) a p) none (elemScan a c off p v) := by
  simp only [elementsOn, newIds_eq]

/-- The row with the elements' columns added, as the join has it. -/
abbrev joined (c : Col) (off : Option Col) (r : Asn) (e : Value × Nat) : Asn := r.with (elemAsn c off e)

/-- A row of the query over the elements. -/
abbrev structAsn (off : Option Col) (v : Col) (e : Value × Nat) : Asn := .of [v.id] [elemRow off e]

theorem struct_only (e : Value × Nat) : ((elemAsn c off e).with (structAsn off v e)).only [v.id] = structAsn off v e := by
  funext i
  unfold Asn.only Asn.with structAsn
  by_cases h : i = v.id <;> simp [Asn.of, Asn.empty, h]

theorem elem_self (e : Value × Nat) : (elemAsn c off e).only (newIds c off) = elemAsn c off e := by
  funext i; unfold Asn.only; split
  · rfl
  · next h => exact (elem_other h e).symm

theorem struct_vals : ∀ l : List (Value × Nat), (l.map (structAsn off v)).mapM (Asn.vals · [v.id]) = some ((l.map (elemRow off)).map fun w => [w])
  | [] => rfl
  | e :: l => by simp only [List.map_cons, List.mapM_cons, struct_vals l]; simp [Asn.vals, Asn.of]

theorem single_inj {us vs : List Value} (h : us.map (fun w => [w]) = vs.map fun w => [w]) : us = vs := by
  simpa [Function.comp_def] using congrArg (List.map fun l : List Value => l.headD none) h

/-- **Every table of the query over the elements holds the elements for which the condition holds.** -/
theorem elemScan_ok (hf : Fits c off v) (hh : Handed a p c off o r q) {l : List Asn} (h : Scan.Ev M x q (elemScan a c off p v) (.ok l)) :
    ∃ (u : Value) (es es' : List (Value × Nat)), Expr.Ev M x o r a (.ok u) ∧ Keep.Ev M x o (some p) ((elements u).zipIdx.map (joined c off r)) (.ok (es.map (joined c off r))) ∧
      l = es'.map (structAsn off v) ∧ es'.Perm es := by
  cases h with | project h2 h4 h5 =>
  cases h2 with | filter h2 h6 h7 =>
  cases h2 with | array h2 h8 h9 =>
  cases h2
  cases h8 with | cons h8 h10 h11 =>
  cases h11; cases h10
  simp only [Delivered, Bool.false_eq_true, ↓reduceIte, inner_ids hf, row_ids hf, Bool.and_false, List.append_nil, List.map_map] at h9 h7 h5
  have hu := (inside_to a hh.array_moved).2.ev h8
  obtain ⟨m, rfl, hm⟩ := perm_map_inv (h9.trans (.of_eq (List.map_congr_left fun e _ => elem_only e))) rfl
  obtain ⟨es, rfl, h12⟩ := keep_move (g := joined c off r) (fun e _ => (inside_to p (hh.cond_moved e)).2.ev) h6
  obtain ⟨k', h13, h14⟩ := keep_perm (hm.map _) h12
  obtain ⟨es₀, rfl, h15⟩ := perm_map_inv h14.symm rfl
  rw [List.map_map] at h7
  obtain ⟨es₁, rfl, h16⟩ := perm_map_inv (h7.trans (.of_eq (List.map_congr_left fun e _ => elem_self e))) rfl
  cases (computed_only fun e _ => elemStruct_only v.type e hf.apart).1 h4
  simp only [List.map_map] at h5
  obtain ⟨es₂, rfl, h17⟩ := perm_map_inv (h5.trans (.of_eq (List.map_congr_left fun e _ => struct_only e))) rfl
  exact ⟨_, es₀, es₂, hu, h13, rfl, h17.trans (h16.trans h15.symm)⟩

/-- Its errors are those of the array and of the condition. -/
theorem elemScan_error (hf : Fits c off v) (hh : Handed a p c off o r q) {e : Err} (h : Scan.Ev M x q (elemScan a c off p v) (.error e)) :
    Expr.Ev M x o r a (.error e) ∨ ∃ u, Expr.Ev M x o r a (.ok u) ∧ Keep.Ev M x o (some p) ((elements u).zipIdx.map (joined c off r)) (.error e) := by
  have harr : ∀ {l}, Scan.Ev M x q (.array ⟨c :: off.toList, false, []⟩ none [a.inside []] [c] off none false) (.ok l) →
      ∃ (u : Value) (m : List (Value × Nat)), Expr.Ev M x o r a (.ok u) ∧ l = m.map (elemAsn c off) ∧ m.Perm (elements u).zipIdx := by
    intro l h2
    cases h2 with | array h2 h8 h9 =>
    cases h2
    cases h8 with | cons h8 h10 h11 =>
    cases h11; cases h10
    simp only [Delivered, Bool.false_eq_true, ↓reduceIte, inner_ids hf, Bool.and_false, List.append_nil, List.map_map] at h9
    obtain ⟨m, rfl, hm⟩ := perm_map_inv (h9.trans (.of_eq (List.map_congr_left fun e _ => elem_only e))) rfl
    exact ⟨_, m, (inside_to a hh.array_moved).2.ev h8, rfl, hm⟩
  cases h with
  | projectErr h2 h4 =>
    cases h2 with | filter h2 h6 h7 =>
    obtain ⟨u, m, -, rfl, -⟩ := harr h2
    obtain ⟨es, rfl, -⟩ := keep_move (g := joined c off r) (fun e _ => (inside_to p (hh.cond_moved e)).2.ev) h6
    simp only [Delivered, Bool.false_eq_true, ↓reduceIte, inner_ids hf, List.map_map] at h7
    obtain ⟨es₁, rfl, -⟩ := perm_map_inv (h7.trans (.of_eq (List.map_congr_left fun e _ => elem_self e))) rfl
    cases (computed_only fun e _ => elemStruct_only v.type e hf.apart).1 h4
  | input hi h2 =>
    cases List.mem_singleton.1 hi
    cases h2 with
    | filterErr h2 h6 =>
      obtain ⟨u, m, hu, rfl, hm⟩ := harr h2
      obtain ⟨y, hy, h7⟩ := keep_error h6
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact .inr ⟨u, hu, .err (List.mem_map_of_mem (hm.mem_iff.1 hz)) ((inside_to p (hh.cond_moved z)).2.ev h7)⟩
    | input hi h2 =>
      cases List.mem_singleton.1 hi
      cases h2 with
      | arrayErr h2 h8 =>
        cases h2
        cases h8 with
        | err h1 h2 => cases List.mem_singleton.1 h1; exact .inl ((inside_to a hh.array_moved).2.ev h2)
        | onErr h1 h2 h3 => cases h3
      | input hi _ => cases hi

/-- Every outcome of the condition over the elements is one of the query. -/
theorem elemScan_all (hf : Fits c off v) (hh : Handed a p c off o r q) {u : Value} (hu : Expr.Ev M x o r a (.ok u)) :
    (∀ {k}, Keep.Ev M x o (some p) ((elements u).zipIdx.map (joined c off r)) (.ok k) →
      ∃ es : List (Value × Nat), k = es.map (joined c off r) ∧ Scan.Ev M x q (elemScan a c off p v) (.ok (es.map (structAsn off v)))) ∧
    ∀ {e}, Keep.Ev M x o (some p) ((elements u).zipIdx.map (joined c off r)) (.error e) → Scan.Ev M x q (elemScan a c off p v) (.error e) := by
  have h1 : Scan.Ev M x q (.array ⟨c :: off.toList, false, []⟩ none [a.inside []] [c] off none false) (.ok ((elements u).zipIdx.map (elemAsn c off))) := by
    refine .array .none (.cons ((inside_to a hh.array_moved).1.ev hu) .all .nil) ?_
    simp only [Delivered, Bool.false_eq_true, ↓reduceIte, inner_ids hf, Bool.and_false, List.append_nil, List.map_map]
    exact .of_eq (List.map_congr_left fun e _ => (elem_only e).symm)
  constructor
  · intro k hk
    obtain ⟨es, rfl, h2⟩ := keep_move (g := elemAsn c off) (fun e _ => (inside_to p (hh.cond_moved e)).1.ev) hk
    refine ⟨es, rfl, .project (.filter h1 h2 (l' := es.map (elemAsn c off)) ?_) ((computed_only fun e _ => elemStruct_only v.type e hf.apart).2 rfl) ?_⟩
    · simp only [Delivered, Bool.false_eq_true, ↓reduceIte, inner_ids hf, List.map_map]
      exact .of_eq (List.map_congr_left fun e _ => (elem_self e).symm)
    · simp only [Delivered, Bool.false_eq_true, ↓reduceIte, row_ids hf, List.map_map]
      exact .of_eq (List.map_congr_left fun e _ => (struct_only e).symm)
  · intro e he
    obtain ⟨y, hy, h2⟩ := keep_error he
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    exact .input (List.mem_singleton.2 rfl) (.filterErr h1 (.err (List.mem_map_of_mem hz) ((inside_to p (hh.cond_moved z)).1.ev h2)))

theorem elemScan_array (hh : Handed a p c off o r q) {e : Err} (h : Expr.Ev M x o r a (.error e)) : Scan.Ev M x q (elemScan a c off p v) (.error e) :=
  .input (List.mem_singleton.2 rfl) (.input (List.mem_singleton.2 rfl)
    (.arrayErr .none (.err (List.mem_singleton.2 rfl) ((inside_to a hh.array_moved).1.ev h))))

/-- The outcomes of an ARRAY subquery. -/
theorem array_outcomes {t : Ty} {ps : List (Col × Bool)} {s : Scan} {res} (h : Expr.Ev M x o r (.subquery t "ARRAY" ps none s) res) :
    (∃ p l vs, Params o r ps p ∧ Scan.Ev M x p s (.ok l) ∧ l.mapM (Asn.vals · s.head.ids) = some (vs.map fun v => [v]) ∧ res = .ok (some (.arr vs))) ∨
    (∃ p l, Params o r ps p ∧ Scan.Ev M x p s (.ok l) ∧ ¬ Core.InInt64 l.length ∧ res = .error (.size .length)) ∨
    ∃ p e, Params o r ps p ∧ Scan.Ev M x p s (.error e) ∧ res = .error e := by
  generalize hk : "ARRAY" = k at h
  cases h with
  | array h1 h2 h3 => exact .inl ⟨_, _, _, h1, h2, h3, rfl⟩
  | arrayMany h1 h2 h3 => exact .inr (.inl ⟨_, _, h1, h2, h3, rfl⟩)
  | subErr h1 h2 => exact .inr (.inr ⟨_, _, h1, h2, rfl⟩)
  | «exists» | scalarNone | scalarOne | scalarMany => exact absurd hk (by decide)

/-! ## The rows of the join -/

/-- Too many elements of one row for INT64 to count them. -/
def TooMany (M : Meaning) (x : Ctx) (o : Asn) (a p : Expr) (c : Col) (off : Option Col) (r : Asn) : Prop :=
  ∃ u k, Expr.Ev M x o r a (.ok u) ∧ Keep.Ev M x o (some p) ((elements u).zipIdx.map (joined c off r)) (.ok k) ∧ ¬ Core.InInt64 k.length

/-- A row of the join: an element with its position, or none. -/
abbrev tRow (c : Col) (off : Option Col) (y : Asn × Option (Value × Nat)) : Asn := y.1.with (.of (newIds c off) (y.2.elim [none, none] fun e => [e.1, Value.int e.2]))

/-- The same row with the STRUCT of the element. -/
abbrev bRow (off : Option Col) (v : Col) (y : Asn × Option (Value × Nat)) : Asn := y.1.with (.of [v.id] [y.2.elim none (elemRow off)])

/-- The rows one row gives. -/
def spread (outer : Bool) (r : Asn) (es : List (Value × Nat)) : List (Asn × Option (Value × Nat)) :=
  if es.isEmpty && outer then [(r, none)] else es.map fun e => (r, some e)

theorem spread_t (outer : Bool) (r : Asn) (es : List (Value × Nat)) : (spread outer r es).map (tRow c off) =
    if (es.map (joined c off r)).isEmpty && outer then [r.with (.of (newIds c off) [none, none])] else es.map (joined c off r) := by
  unfold spread; rw [List.isEmpty_map]; split
  · rfl
  · rw [List.map_map]; rfl

theorem of_one (i : ColId) (a b : Value) : Asn.of [i] [a, b] = Asn.of [i] [a] := by funext j; simp [Asn.of]

theorem spread_b (outer : Bool) (r : Asn) (es : List (Value × Nat)) : (spread outer r es).map (bRow off v) =
    let k := (elements (some (.arr (es.map (elemRow off))))).zipIdx.map fun e => r.with (.of [v.id] [e.1, Value.int e.2])
    if k.isEmpty && outer then [r.with (.of [v.id] [none, none])] else k := by
  have e1 : (elements (some (.arr (es.map (elemRow off))))).zipIdx.map (fun e => r.with (.of [v.id] [e.1, Value.int e.2])) = es.map fun e => bRow off v (r, some e) := by
    simp only [of_one, elements]
    rw [show (fun e : Value × Nat => r.with (.of [v.id] [e.1])) = (fun w => r.with (.of [v.id] [w])) ∘ Prod.fst from rfl, ← List.map_map, List.zipIdx_map_fst, List.map_map]
    rfl
  dsimp only
  rw [e1, List.isEmpty_map, of_one]
  unfold spread; split
  · rfl
  · rw [List.map_map]; rfl

theorem spread_perm (outer : Bool) (r : Asn) {es es' : List (Value × Nat)} (h : es'.Perm es) : (spread outer r es').Perm (spread outer r es) := by
  unfold spread
  have : es'.isEmpty = es.isEmpty := by rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff]; exact ⟨fun e => (e ▸ h).nil_eq.symm, fun e => (e ▸ h).eq_nil⟩
  rw [this]; split
  · exact .refl _
  · exact h.map _

variable (hf : Fits c off v) (hn : ((arrayReads (newIds c off) a p).map (·.1.id)).Nodup)
include hf hn

theorem unnest_ok {outer : Bool} : ∀ {rs : List Asn} {K}, Unnest.Ev M x o (elementsOn a c off p v) [v.id] none outer rs (.ok K) →
    ∃ L L' : List (Asn × Option (Value × Nat)), K = L.map (bRow off v) ∧ Unnest.Ev M x o a (newIds c off) (some p) outer rs (.ok (L'.map (tRow c off))) ∧ L.Perm L'
  | [], _, h => by cases h; exact ⟨[], [], rfl, .nil, .refl _⟩
  | r :: rs, _, h => by
    cases h with | cons h1 h2 h3 =>
    obtain ⟨L, L', rfl, h4, h5⟩ := unnest_ok h3
    rw [elementsOn_eq] at h1
    obtain ⟨_, _, _, h6, h7, h8, e⟩ | ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ := array_outcomes h1 <;> cases e
    obtain ⟨u, es, es', h9, h10, rfl, h11⟩ := elemScan_ok hf ⟨h6, hn⟩ h7
    rw [show (elemScan a c off p v).head.ids = [v.id] from row_ids hf, struct_vals] at h8
    cases single_inj (Option.some.inj h8)
    cases h2
    refine ⟨spread outer r es' ++ L, spread outer r es ++ L', ?_, ?_, (spread_perm outer r h11).append h5⟩
    · rw [List.map_append, spread_b]
    · rw [List.map_append, spread_t]; exact .cons h9 h10 h4

theorem unnest_error {outer : Bool} {rs : List Asn} {e : Err} (h : Unnest.Ev M x o (elementsOn a c off p v) [v.id] none outer rs (.error e)) :
    Unnest.Ev M x o a (newIds c off) (some p) outer rs (.error e) ∨ e = .size .length ∧ ∃ r ∈ rs, TooMany M x o a p c off r := by
  cases h with
  | err h1 h2 =>
    rw [elementsOn_eq] at h2
    obtain ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, h3, h4, h5, e⟩ | ⟨_, _, h3, h4, e⟩ := array_outcomes h2 <;> cases e
    · obtain ⟨u, es, es', h6, h7, rfl, h8⟩ := elemScan_ok hf ⟨h3, hn⟩ h4
      refine .inr ⟨rfl, _, h1, u, _, h6, h7, ?_⟩
      rwa [List.length_map, h8.length_eq, ← List.length_map (joined c off _)] at h5
    · rcases elemScan_error hf ⟨h3, hn⟩ h4 with h5 | ⟨u, h5, h6⟩
      · exact .inl (.err h1 h5)
      · exact .inl (.onErr h1 h5 h6)
  | onErr h1 h2 h3 => cases h3

theorem unnest_all_ok {outer : Bool} : ∀ {rs : List Asn} {K}, (∀ r ∈ rs, ∃ q, Params o r (arrayReads (newIds c off) a p) q) →
    Unnest.Ev M x o a (newIds c off) (some p) outer rs (.ok K) →
    ∃ L : List (Asn × Option (Value × Nat)), K = L.map (tRow c off) ∧ Unnest.Ev M x o (elementsOn a c off p v) [v.id] none outer rs (.ok (L.map (bRow off v)))
  | [], _, _, h => by cases h; exact ⟨[], rfl, .nil⟩
  | r :: rs, _, hq, h => by
    cases h with | cons h1 h2 h3 =>
    obtain ⟨L, rfl, h4⟩ := unnest_all_ok (fun r hr => hq r (List.mem_cons_of_mem _ hr)) h3
    obtain ⟨q, h5⟩ := hq r (List.mem_cons_self ..)
    obtain ⟨es, rfl, h6⟩ := (elemScan_all hf ⟨h5, hn⟩ h1).1 h2
    refine ⟨spread outer r es ++ L, by rw [List.map_append, spread_t], ?_⟩
    rw [List.map_append, spread_b]
    refine .cons ?_ .all h4
    rw [elementsOn_eq]
    exact .array h5 h6 (by rw [show (elemScan a c off p v).head.ids = [v.id] from row_ids hf, struct_vals])

theorem unnest_all_error {outer : Bool} {rs : List Asn} {e : Err} (hq : ∀ r ∈ rs, ∃ q, Params o r (arrayReads (newIds c off) a p) q)
    (h : Unnest.Ev M x o a (newIds c off) (some p) outer rs (.error e)) : Unnest.Ev M x o (elementsOn a c off p v) [v.id] none outer rs (.error e) := by
  cases h with
  | err h1 h2 =>
    obtain ⟨q, h5⟩ := hq _ h1
    refine .err h1 ?_
    rw [elementsOn_eq]; exact .subErr h5 (elemScan_array ⟨h5, hn⟩ h2)
  | onErr h1 h2 h3 =>
    obtain ⟨q, h5⟩ := hq _ h1
    refine .err h1 ?_
    rw [elementsOn_eq]; exact .subErr h5 ((elemScan_all hf ⟨h5, hn⟩ h2).2 h3)

end

/-! ## The scan -/

section
variable {h : Head} {i : Option Scan} {a p : Expr} {c : Col} {off : Option Col} {outer : Bool} {o : Asn}

/-- The columns that are read back from the STRUCT. -/
abbrev getsOf (h : Head) (v : Col) (new : List Col) : List (Col × Expr) :=
  (new.zipIdx.filter fun k => h.all.any (·.id = k.1.id)).map fun k => (k.1, .getField k.1.type (.col v false) k.2)

/-- The values of the element and its position, or NULLs. -/
def valuesOf (off : Option Col) (y : Option (Value × Nat)) : List Value := y.elim (none :: (off.map fun _ => none).toList) fun e => e.1 :: (off.map fun _ => Value.int e.2).toList

theorem gets_only {v : Col} {r : Asn} {y : Option (Value × Nat)} (hr : r v.id = some (y.elim none (elemRow off))) {res} :
    Exprs.Ev M x o r ((getsOf h v (c :: off.toList)).map (·.2)) res ↔
      res = .ok ((((c :: off.toList).zip (valuesOf off y)).filter fun k => h.all.any (·.id = k.1.id)).map (·.2)) := by
  have hg : ∀ {t : Ty} {j : Nat} {w : Value}, (valuesOf off y)[j]? = some w → ∀ {res}, Expr.Ev M x o r (.getField t (.col v false) j) res ↔ res = .ok w := by
    intro t j w hw res
    cases y with
    | none =>
      have hw' : w = none := by
        cases off <;> rcases j with _ | _ | j <;> simp_all [valuesOf]
      subst hw'
      constructor
      · intro h; cases h with
        | getField h _ | getBad h _ => cases h with | col h => rw [hr] at h; cases h
        | getErr h => cases h
        | getNull _ => rfl
      · rintro rfl; exact .getNull (.col hr)
    | some e =>
      constructor
      · intro h; cases h with
        | getField h h2 => cases h with | col h => rw [hr] at h; cases h; rw [show (e.1 :: (off.map fun _ => Value.int e.2).toList)[j]? = some w from hw] at h2; cases h2; rfl
        | getNull h => cases h with | col h => rw [hr] at h; cases h
        | getErr h => cases h
        | getBad h h2 => cases h with | col h => rw [hr] at h; cases h; cases (show (e.1 :: (off.map fun _ => Value.int e.2).toList)[j]? = some w from hw).symm.trans (h2 _ rfl)
      · rintro rfl; exact .getField (.col hr) hw
  have hl : ∀ {ks : List ((Col × Nat) × Value)}, (∀ k ∈ ks, (valuesOf off y)[k.1.2]? = some k.2) → ∀ {res},
      Exprs.Ev M x o r (ks.map fun k => Expr.getField k.1.1.type (.col v false) k.1.2) res ↔ res = .ok (ks.map (·.2)) := by
    intro ks
    induction ks with
    | nil =>
      intro _ res
      constructor
      · intro h; cases h with
        | nil => rfl
        | err h _ => cases h
      · rintro rfl; exact .nil
    | cons k ks ih =>
      intro hk res
      have h1 {w} := hg (t := k.1.1.type) (hk k (List.mem_cons_self ..)) (res := w)
      have h2 := @ih fun k h => hk k (List.mem_cons_of_mem _ h)
      constructor
      · intro h; cases h with
        | cons h3 h4 => cases h1.1 h3; cases h2.1 h4; rfl
        | err h3 h4 =>
          rcases List.mem_cons.1 h3 with rfl | h3
          · cases h1.1 h4
          · cases h2.1 (.err h3 h4)
      · rintro rfl; exact .cons (h1.2 rfl) (h2.2 rfl)
  cases off with
  | none =>
    obtain ⟨w, hw⟩ : ∃ w, valuesOf none y = [w] := by cases y <;> exact ⟨_, rfl⟩
    have := @hl ([((c, 0), w)].filter fun k => h.all.any (·.id = k.1.1.id)) (by
      intro k hk; cases List.mem_singleton.1 (List.mem_filter.1 hk).1; rw [hw]; rfl) res
    rw [hw]
    by_cases h1 : h.all.any (·.id = c.id) <;> simpa [getsOf, h1] using this
  | some f =>
    obtain ⟨w, w', hw⟩ : ∃ w w', valuesOf (some f) y = [w, w'] := by cases y <;> exact ⟨_, _, rfl⟩
    have := @hl ([((c, 0), w), ((f, 1), w')].filter fun k => h.all.any (·.id = k.1.1.id)) (by
      intro k hk
      rcases List.mem_cons.1 (List.mem_filter.1 hk).1 with rfl | hk
      · rw [hw]; rfl
      · cases List.mem_singleton.1 hk; rw [hw]; rfl) res
    rw [hw]
    by_cases h1 : h.all.any (·.id = c.id) <;> by_cases h2 : h.all.any (·.id = f.id) <;> simpa [getsOf, h1, h2] using this

theorem struct_there {v : Col} {H : List ColId} (y : Asn × Option (Value × Nat)) :
    (bRow off v y).only (H ++ [v.id]) v.id = some (y.2.elim none (elemRow off)) := by
  simp [Asn.only, bRow, Asn.with, Asn.of]

/-- A row the scan makes: that with the STRUCT, and its fields read back. -/
abbrev bodyRow (h : Head) (c : Col) (off : Option Col) (v : Col) (H : List ColId) (y : Asn × Option (Value × Nat)) : Asn :=
  ((bRow off v y).only (H ++ [v.id])).with (.of ((getsOf h v (c :: off.toList)).map (·.1.id))
    ((((c :: off.toList).zip (valuesOf off y.2)).filter fun k => h.all.any (·.id = k.1.id)).map (·.2)))

theorem gets_rows {v : Col} {o : Asn} {H : List ColId} (L : List (Asn × Option (Value × Nat))) {res} :
    Computed.Ev M x o (getsOf h v (c :: off.toList)) (L.map fun y => (bRow off v y).only (H ++ [v.id])) res ↔ res = .ok (L.map (bodyRow h c off v H)) :=
  computed_only (f := fun y => (bRow off v y).only (H ++ [v.id]))
    (g := fun y => (((c :: off.toList).zip (valuesOf off y.2)).filter fun k => h.all.any (·.id = k.1.id)).map (·.2)) fun y _ => gets_only (y := y.2) (struct_there y)

/-- Reading the fields back gives the row of the join. -/
theorem gets_row {v : Col} {H : List ColId} {r : Asn} {y : Option (Value × Nat)} (hv : v.id ∉ h.ids) (hh : ∀ j ∈ h.ids, j ∈ newIds c off ∨ j ∈ H)
    (ha : ∀ j ∈ h.ids, h.all.any (·.id = j) = true) :
    (bodyRow h c off v H (r, y)).only h.ids = (tRow c off (r, y)).only h.ids := by
  funext j
  unfold Asn.only
  by_cases hj : j ∈ h.ids
  · rw [ite_eq_left hj, ite_eq_left hj]
    have h0 : j ≠ v.id := fun e => hv (e ▸ hj)
    have h1 := ha j hj
    have hb : ∀ hn : j ∉ newIds c off, (if j ∈ H ++ [v.id] then bRow off v (r, y) j else none) = r j := fun hn => by
      rw [ite_eq_left (List.mem_append_left _ ((hh j hj).resolve_left hn))]
      simp [bRow, Asn.with, Asn.of, Asn.empty, h0]
    cases off with
    | none =>
      by_cases e : j = c.id
      · subst e
        cases y <;> simp [getsOf, h1, tRow, Asn.with, Asn.of, valuesOf]
      · have hb := hb (by simpa [newIds] using e)
        have e1 : ∀ vs, Asn.of ((getsOf h v (c :: (none : Option Col).toList)).map (·.1.id)) vs j = none := fun vs => of_none (by
          intro hm; obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hm; obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
          cases List.mem_singleton.1 (List.mem_filter.1 hk').1; exact e rfl)
        show (Asn.of ((getsOf h v (c :: (none : Option Col).toList)).map (·.1.id)) _ j).or (if j ∈ H ++ [v.id] then bRow none v (r, y) j else none) = _
        rw [e1]
        exact hb.trans (by cases y <;> simp [tRow, Asn.with, Asn.of, Asn.empty, e])
    | some f =>
      by_cases e : j = c.id
      · subst e
        cases y <;> simp [getsOf, h1, tRow, Asn.with, Asn.of, valuesOf]
      · by_cases e' : j = f.id
        · subst e'
          by_cases h2 : h.all.any (·.id = c.id) <;> cases y <;> simp [getsOf, h1, h2, tRow, Asn.with, Asn.of, valuesOf, e]
        · have hb := hb (by simp [newIds, e, e'])
          have e1 : ∀ vs, Asn.of ((getsOf h v (c :: (some f).toList)).map (·.1.id)) vs j = none := fun vs => of_none (by
            intro hm; obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hm; obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
            rcases List.mem_cons.1 (List.mem_filter.1 hk').1 with rfl | hk'
            · exact e rfl
            · cases List.mem_singleton.1 hk'; exact e' rfl)
          show (Asn.of ((getsOf h v (c :: (some f).toList)).map (·.1.id)) _ j).or (if j ∈ H ++ [v.id] then bRow (some f) v (r, y) j else none) = _
          rw [e1]
          exact hb.trans (by cases y <;> simp [tRow, Asn.with, Asn.of, Asn.empty, e, e'])
  · rw [ite_eq_right hj, ite_eq_right hj]

theorem rows_only {v : Col} {H : List ColId} (hv : v.id ∉ h.ids) (hh : ∀ j ∈ h.ids, j ∈ newIds c off ∨ j ∈ H)
    (ha : ∀ j ∈ h.ids, h.all.any (·.id = j) = true) (L : List (Asn × Option (Value × Nat))) :
    (L.map (bodyRow h c off v H)).map (Asn.only h.ids) = (L.map (tRow c off)).map (Asn.only h.ids) := by
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun (_, _) _ => gets_row hv hh ha

/-- What `arrayFits` establishes. -/
theorem fits_of (hf : arrayFits h i a c off p outer = true) :
    let v := elementCol h i (c :: off.toList) (arrayReads (newIds c off) a p)
    Fits c off v ∧ ((arrayReads (newIds c off) a p).map (·.1.id)).Nodup ∧ h.ordered = false ∧ v.id ∉ h.ids ∧
      (∀ j ∈ h.ids, h.all.any (·.id = j) = true) ∧ (∀ j ∈ h.ids, j ∈ newIds c off ∨ j ∈ Head.ids ⟨(i.map (·.head.all)).getD [], false, []⟩) := by
  simp only [arrayFits, distinctIds, newIds_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.map_map] at hf
  obtain ⟨⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hf
  have hm : ∀ j ∈ h.ids, ∃ k ∈ h.all, k.id = j := fun j hj => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hj; exact ⟨k, (List.mem_filter.1 hk).1, rfl⟩
  refine ⟨⟨h2, ?_, rfl⟩, h4, h1, ?_, ?_, ?_⟩
  · rintro f hf
    cases Option.mem_def.1 hf
    simp only [newIds, Option.map_some, Option.toList_some, List.nodup_cons, List.mem_singleton] at h3
    exact fun e => h3.1 e.symm
  · intro hj
    obtain ⟨k, hk, e⟩ := hm _ hj
    exact absurd (e ▸ fresh_above (List.mem_append_left _ (List.mem_append_right _ hk))) (Nat.lt_irrefl _)
  · intro j hj; obtain ⟨k, hk, e⟩ := hm j hj; exact List.any_eq_true.2 ⟨k, hk, by simpa using e⟩
  · intro j hj
    rcases Bool.or_eq_true_iff.1 (List.all_eq_true.1 h5 j hj) with h | h
    · obtain ⟨k, hk, e⟩ := List.any_eq_true.1 h
      exact .inl (newIds_eq c off ▸ List.mem_map.2 ⟨k, hk, by simpa using e⟩)
    · exact .inr (List.contains_iff_mem.1 h)

theorem body_ids {v : Col} (hf : Fits c off v) (cs : List Col) : Head.ids ⟨cs ++ [v], false, []⟩ = Head.ids ⟨cs, false, []⟩ ++ [v.id] := by
  have h := elementRow_sql hf.sql
  rw [← hf.type] at h
  simp [Head.ids, Head.cols, kept, h]

theorem arrayOn_eq : arrayOn h i a c off p outer =
    let v := elementCol h i (c :: off.toList) (arrayReads (newIds c off) a p)
    .project h (getsOf h v (c :: off.toList)) (.array ⟨(i.map (·.head.all)).getD [] ++ [v], false, []⟩ i [elementsOn a c off p v] [v] none none outer) := by
  unfold arrayOn; simp only [newIds_eq]

theorem delivered_unordered {l l' : List Asn} (h0 : h.ordered = false) : Delivered h l l' ↔ l'.Perm (l.map (Asn.only h.ids)) := by
  unfold Delivered; rw [h0]; exact .rfl

/-- 題名: 条件の付いた UNNEST の結合を書き直した走査の結果の表は、どれも、元の結合に許される表である

変数:
* `M` — 演算と関数と外部の呼び出しの意味
* `x` — 読むテーブルと、名前の付いた問い合わせの結果
* `o` — 外側の問い合わせの行
* `h` — 走査が渡す列
* `i` — 結合の左の入力
* `a` — 配列の式
* `c` — 要素の列
* `off` — 位置の列
* `p` — 結合の条件
* `outer` — 外部結合か
* `l` — 結果の行 -/
theorem arrayOn_ok (hf : arrayFits h i a c off p outer = true) {l : List Asn} (hv : Scan.Ev M x o (arrayOn h i a c off p outer) (.ok l)) :
    Scan.Ev M x o (.array h i [a] [c] off (some p) outer) (.ok l) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fits_of hf
  rw [arrayOn_eq] at hv
  cases hv with | project hv hc hd =>
  cases hv with | array hi hu hd' =>
  obtain ⟨L, L', rfl, hu', hp⟩ := unnest_ok h1 h2 hu
  simp only [Delivered, Bool.false_eq_true, ↓reduceIte, body_ids h1, List.map_map] at hd'
  obtain ⟨L₁, rfl, hp'⟩ := perm_map_inv hd' rfl
  cases (gets_rows L₁).1 hc
  refine .array hi hu' ?_
  rw [delivered_unordered h3] at hd ⊢
  refine hd.trans (.trans (.of_eq ?_) (((hp'.trans hp).map _).map _))
  exact rows_only h4 h6 h5 L₁

/-- 題名: 条件の付いた UNNEST の結合を書き直した走査のエラーは、元の結合に許されるエラーか、1 行の要素が INT64 で数えられないほど多いことによるエラーである

変数:
* `M` — 演算と関数と外部の呼び出しの意味
* `x` — 読むテーブルと、名前の付いた問い合わせの結果
* `o` — 外側の問い合わせの行
* `h` — 走査が渡す列
* `i` — 結合の左の入力
* `a` — 配列の式
* `c` — 要素の列
* `off` — 位置の列
* `p` — 結合の条件
* `outer` — 外部結合か
* `e` — エラー -/
theorem arrayOn_error (hf : arrayFits h i a c off p outer = true) {e : Err} (hv : Scan.Ev M x o (arrayOn h i a c off p outer) (.error e)) :
    Scan.Ev M x o (.array h i [a] [c] off (some p) outer) (.error e) ∨
      e = .size .length ∧ ∃ l, InputOf.Ev M x o i (.ok l) ∧ ∃ r ∈ l, TooMany M x o a p c off r := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fits_of hf
  rw [arrayOn_eq] at hv
  cases hv with
  | projectErr hv hc =>
    cases hv with | array hi hu hd' =>
    obtain ⟨L, L', rfl, hu', hp⟩ := unnest_ok h1 h2 hu
    simp only [Delivered, Bool.false_eq_true, ↓reduceIte, body_ids h1, List.map_map] at hd'
    obtain ⟨L₁, rfl, hp'⟩ := perm_map_inv hd' rfl
    cases (gets_rows L₁).1 hc
  | input hi hv =>
    cases List.mem_singleton.1 hi
    cases hv with
    | arrayErr hi hu =>
      rcases unnest_error h1 h2 hu with h | ⟨h, r, hr, h'⟩
      · exact .inl (.arrayErr hi h)
      · exact .inr ⟨h, _, hi, r, hr, h'⟩
    | input hi hv => cases i with
      | none => cases hi
      | some i => exact .inl (.input hi hv)

/-- The rows the reader's UNNEST makes from the rows `l` of the input: what the UNNEST that was written makes of them. -/
theorem arrayOn_from (hf : arrayFits h i a c off p outer = true) {l k l' : List Asn} (hi : InputOf.Ev M x o i (.ok l)) (hq : ∀ r ∈ l, ∃ q, Params o r (arrayReads (newIds c off) a p) q)
    (hu : Unnest.Ev M x o a (c.id :: (off.map (·.id)).toList) (some p) outer l (.ok k)) (hd : Delivered h k l') : Scan.Ev M x o (arrayOn h i a c off p outer) (.ok l') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fits_of hf
  rw [arrayOn_eq]
  obtain ⟨L, rfl, hu'⟩ := unnest_all_ok h1 h2 hq hu
  refine .project (.array hi hu' (l' := L.map fun y => (bRow off _ y).only _) ?_)
    ((gets_rows (H := Head.ids ⟨(i.map (·.head.all)).getD [], false, []⟩) L).2 rfl) ?_
  · simp only [Delivered, Bool.false_eq_true, ↓reduceIte, body_ids h1, List.map_map]; exact .refl _
  · rw [delivered_unordered h3] at hd ⊢
    refine hd.trans (.of_eq ?_)
    exact (rows_only h4 h6 h5 L).symm

/-- An error of the UNNEST that was written, on the rows `l` of the input, is one of the reader's. -/
theorem arrayOn_fails (hf : arrayFits h i a c off p outer = true) {l : List Asn} {e : Err} (hi : InputOf.Ev M x o i (.ok l)) (hq : ∀ r ∈ l, ∃ q, Params o r (arrayReads (newIds c off) a p) q)
    (hu : Unnest.Ev M x o a (c.id :: (off.map (·.id)).toList) (some p) outer l (.error e)) : Scan.Ev M x o (arrayOn h i a c off p outer) (.error e) := by
  obtain ⟨h1, h2, -⟩ := fits_of hf
  rw [arrayOn_eq]
  exact .input (List.mem_singleton.2 rfl) (.arrayErr hi (unnest_all_error h1 h2 hq hu))

/-- 題名: 読む列を行が持つなら、条件の付いた UNNEST の結合に許される結果は、どれも、書き直した走査に許される

変数:
* `M` — 演算と関数と外部の呼び出しの意味
* `x` — 読むテーブルと、名前の付いた問い合わせの結果
* `o` — 外側の問い合わせの行
* `h` — 走査が渡す列
* `i` — 結合の左の入力
* `a` — 配列の式
* `c` — 要素の列
* `off` — 位置の列
* `p` — 結合の条件
* `outer` — 外部結合か
* `res` — 結果 -/
theorem arrayOn_all (hf : arrayFits h i a c off p outer = true)
    (hq : ∀ l, InputOf.Ev M x o i (.ok l) → ∀ r ∈ l, ∃ q, Params o r (arrayReads (newIds c off) a p) q) {res}
    (hv : Scan.Ev M x o (.array h i [a] [c] off (some p) outer) res) : Scan.Ev M x o (arrayOn h i a c off p outer) res := by
  cases hv with
  | array hi hu hd => exact arrayOn_from hf hi (hq _ hi) hu hd
  | arrayErr hi hu => exact arrayOn_fails hf hi (hq _ hi) hu
  | input hi hv => cases i with
    | none => cases hi
    | some i => rw [arrayOn_eq]; exact .input (List.mem_singleton.2 rfl) (.input hi hv)

end

end Flowtract.GoogleSql.Tree.UnnestOn
