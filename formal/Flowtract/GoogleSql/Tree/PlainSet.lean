import Flowtract.GoogleSql.Tree.Plain
import Flowtract.GoogleSql.Tree.Settled
import Flowtract.GoogleSql.Tree.SimAgg

/-!
# Flowtract.GoogleSql.Tree.PlainSet — INTERSECT and EXCEPT are the grouping written for them

`plainSet_ev`: what `Tree.Sem` permits for `INTERSECT DISTINCT` and `EXCEPT DISTINCT` is exactly what it permits for the grouping
`Tree.Plain` writes, errors of the inputs included.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each World)

/-- A BOOL as a value. -/
abbrev bv (b : Bool) : Value := some (.bool b)

/-! ## The two aggregate functions over flags -/

/-- 意味: 集約関数 `f` の、真偽値の並びに対する値が `g` であること。順序によらない。 -/
structure FlagAgg (M : Meaning) (f : Fn) (g : List Bool → Bool) : Prop where
  perm : ∀ {bs cs : List Bool}, bs.Perm cs → g bs = g cs
  ev : ∀ bs : List Bool, bs ≠ [] → ∀ res, M.agg f boolTy (bs.map fun b => [bv b]) res ↔ res = .ok (bv (g bs))

theorem head_top {le : Value → Value → Bool} (ht : ∀ a b, le a b = true ∨ le b a = true) (hr : ∀ a b c, le a b = true → le b c = true → le a c = true)
    {vs : List Value} (hs : ∀ v ∈ vs, v.isSome = true) (hn : vs ≠ []) : Core.extreme le vs ∈ vs ∧ ∀ v ∈ vs, le (Core.extreme le vs) v = true := by
  have e : Core.nonNull vs = vs := List.filter_eq_self.2 hs
  have hp := Core.sortBy_perm le vs
  have hw := Core.sortBy_sorted (le := le) (fun _ => True) ht (fun a b c _ _ _ => hr a b c) (l := vs) (fun _ _ => trivial)
  unfold Core.extreme; rw [e]
  cases h : Core.sortBy le vs with
  | nil => rw [h] at hp; exact absurd hp.nil_eq.symm hn
  | cons a l =>
    rw [h] at hp hw
    refine ⟨hp.mem_iff.1 (List.mem_cons_self ..), fun v hv => ?_⟩
    rcases List.mem_cons.1 (hp.mem_iff.2 hv) with rfl | hv
    · exact (ht _ _).elim id id
    · exact (List.pairwise_cons.1 hw).1 v hv

theorem max_flags {bs : List Bool} (h : bs ≠ []) : Core.extreme (fun a b => b.le a) (bs.map bv) = bv (bs.any id) := by
  obtain ⟨h1, h2⟩ := head_top (le := fun a b => Value.le b a) (vs := bs.map bv) (fun a b => (Core.Value.le_total a b).symm)
    (fun a b c h h' => Core.Value.le_trans h' h) (by simp only [List.mem_map]; rintro _ ⟨b, -, rfl⟩; rfl) (by simpa using h)
  obtain ⟨b, h3, h4⟩ := List.mem_map.1 h1
  rw [← h4] at h2 ⊢
  cases b with
  | true => rw [List.any_eq_true.2 ⟨true, h3, rfl⟩]
  | false =>
    rw [List.any_eq_false.2 fun c hc => ?_]
    cases c with
    | false => simp
    | true => exact absurd (h2 _ (List.mem_map.2 ⟨true, hc, rfl⟩)) (by decide)

theorem min_flags {bs : List Bool} (h : bs ≠ []) : Core.extreme (fun a b => a.le b) (bs.map bv) = bv (bs.all id) := by
  obtain ⟨h1, h2⟩ := head_top (le := fun a b => Value.le a b) (vs := bs.map bv) Core.Value.le_total
    (fun a b c h h' => Core.Value.le_trans h h') (by simp only [List.mem_map]; rintro _ ⟨b, -, rfl⟩; rfl) (by simpa using h)
  obtain ⟨b, h3, h4⟩ := List.mem_map.1 h1
  rw [← h4] at h2 ⊢
  cases b with
  | false => rw [List.all_eq_false.2 ⟨false, h3, by simp⟩]
  | true =>
    rw [List.all_eq_true.2 fun c hc => ?_]
    cases c with
    | true => simp
    | false => exact absurd (h2 _ (List.mem_map.2 ⟨false, hc, rfl⟩)) (by decide)

theorem leaves_none {D : Decls} {f : Fn} (h : Extern.leaves D.externs f = true) : D.extern? f.name f.sig = none := by
  unfold Decls.extern?
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro e he h'
  have := List.all_eq_true.1 h e he
  exact of_decide_eq_true this (of_decide_eq_true (Bool.and_eq_true_iff.1 h').1).1

theorem flagAgg_of {D : Decls} {w : World} {node : String} {f : Fn} {a : Core.AggFn} {g : List Bool → Bool} (hf : Extern.leaves D.externs f = true)
    (ha : aggOf f.name .bool = some a) (hp : ∀ {bs cs : List Bool}, bs.Perm cs → g bs = g cs)
    (hr : ∀ (s : Core.Site) (sh : Core.Shuffle Core.Row) (bs : List Bool), bs ≠ [] → a.run w s sh.still (bs.map fun b => [bv b]) = .pure (bv (g bs))) :
    FlagAgg (meaning D w node) f g where
  perm := hp
  ev bs hb res := by
    simp only [meaning, leaves_none hf]
    constructor
    · rintro ⟨s, sh, -, a', h1, h2⟩
      have h1 : a = a' := Option.some.inj (ha.symm.trans h1)
      subst h1
      rw [hr s sh bs hb] at h2
      rcases h2 with ⟨e, h, _⟩ | ⟨_, h⟩
      · cases h
      · exact h
    · rintro rfl
      refine ⟨(.top node), default, rfl, a, ha, ?_⟩
      rw [hr _ _ bs hb]; exact .inr ⟨rfl, rfl⟩

theorem firstCol_flags (bs : List Bool) : Core.firstCol (bs.map fun b => [bv b]) = bs.map bv := by simp [Core.firstCol]

theorem or_flags {D : Decls} {w : World} {node : String} (hf : Extern.leaves D.externs (builtin "logical_or") = true) :
    FlagAgg (meaning D w node) (builtin "logical_or") (·.any id) :=
  flagAgg_of (a := .max) hf rfl (fun h => by rw [Bool.eq_iff_iff]; simp [h.mem_iff]) fun s sh bs hb => by
    simp only [Core.AggFn.run, Core.Shuffle.still_run, firstCol_flags, max_flags hb]

theorem and_flags {D : Decls} {w : World} {node : String} (hf : Extern.leaves D.externs (builtin "logical_and") = true) :
    FlagAgg (meaning D w node) (builtin "logical_and") (·.all id) :=
  flagAgg_of (a := .min) hf rfl (fun h => by rw [Bool.eq_iff_iff]; simp [h.mem_iff]) fun s sh bs hb => by
    simp only [Core.AggFn.run, Core.Shuffle.still_run, firstCol_flags, min_flags hb]

/-! ## Rows -/

variable {M : Meaning} {x : Ctx} {o : Asn}

theorem of_append {i : ColId} : ∀ {as : List ColId} {us : List Value} {bs : List ColId} {vs : List Value}, as.length = us.length →
    Asn.of (as ++ bs) (us ++ vs) i = (Asn.of as us i).or (Asn.of bs vs i)
  | [], [], _, _, _ => by simp [Asn.of, Asn.empty]
  | a :: as, u :: us, bs, vs, h => by
    simp only [List.cons_append, Asn.of]
    split
    · simp
    · exact of_append (by simpa using h)

theorem vals_iff {r : Asn} {ids : List ColId} {vs : List Value} : r.vals ids = some vs ↔ Each (fun i v => r i = some v) ids vs := mapM_some

theorem of_vals : ∀ {ids : List ColId} {vs : List Value}, ids.Nodup → ids.length = vs.length → (Asn.of ids vs).vals ids = some vs
  | [], [], _, _ => rfl
  | i :: ids, v :: vs, hn, hl => by
    have hn := List.nodup_cons.1 hn
    have ih := vals_iff.1 (of_vals (vs := vs) hn.2 (by simpa using hl))
    refine vals_iff.2 ⟨by simp [Asn.of], Each.mono_mem (fun j hj u h => ?_) ih⟩
    simp only [Asn.of]; rw [ite_eq_right fun e : j = i => hn.1 (e ▸ hj)]; exact h

theorem vals_congr {r r' : Asn} {ids : List ColId} (h : ∀ i ∈ ids, r i = r' i) : r.vals ids = r'.vals ids := by
  have : ∀ vs, r.vals ids = some vs ↔ r'.vals ids = some vs := fun vs => by
    simp only [vals_iff]
    exact ⟨Each.mono_mem fun i hi v e => (h i hi) ▸ e, Each.mono_mem fun i hi v e => (h i hi).symm ▸ e⟩
  exact Option.ext this

theorem vals_app {r : Asn} {as bs : List ColId} {us vs : List Value} (h : r.vals as = some us) (h' : r.vals bs = some vs) :
    r.vals (as ++ bs) = some (us ++ vs) := by
  simp only [Asn.vals, List.mapM_append] at *; simp [h, h']

theorem vals_split {r : Asn} {as bs : List ColId} {u : List Value} (h : r.vals (as ++ bs) = some u) :
    ∃ us vs, u = us ++ vs ∧ r.vals as = some us ∧ r.vals bs = some vs := by
  simp only [Asn.vals, List.mapM_append, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨us, h1, vs, h2, rfl⟩ := h
  exact ⟨us, vs, rfl, h1, h2⟩

theorem vals_len {r : Asn} {ids : List ColId} {vs : List Value} (h : r.vals ids = some vs) : vs.length = ids.length := (Each.length (vals_iff.1 h)).symm

theorem inputs_one {i : Scan × List Col} {res : Except Err (List (List Value))} : Inputs.Ev M x o [i] res ↔ match res with
    | .ok vs => ∃ l, Scan.Ev M x o i.1 (.ok l) ∧ l.mapM (Asn.vals · ((kept i.2).map (·.id))) = some vs
    | .error e => Scan.Ev M x o i.1 (.error e) := by
  obtain ⟨s, cs⟩ := i
  constructor
  · intro h
    cases h with
    | cons h1 h2 h3 => cases h3 with
      | nil => exact ⟨_, h1, by simpa using h2⟩
    | err h1 h2 => cases List.mem_singleton.1 h1; exact h2
  · intro h
    cases res with
    | ok vs => obtain ⟨l, h1, h2⟩ := h; simpa using Inputs.Ev.cons h1 h2 .nil
    | error e => exact .err (List.mem_singleton_self _) h

theorem mapM_perm_left {α β : Type} {f : α → Option β} {l l' : List α} (hp : l.Perm l') {vs : List β} (h : l.mapM f = some vs) :
    ∃ vs', vs.Perm vs' ∧ l'.mapM f = some vs' := by
  obtain ⟨vs', h1, h2⟩ := Each.perm hp (mapM_some.1 h)
  exact ⟨vs', h1, mapM_some.2 h2⟩

theorem delivered_perm {h : Head} {l l' : List Asn} (hd : Delivered h l l') : l'.Perm (l.map (Asn.only h.ids)) := by
  unfold Delivered at hd; split at hd
  · subst hd; exact .refl _
  · exact hd

theorem delivered_self (h : Head) (l : List Asn) : Delivered h l (l.map (Asn.only h.ids)) := by
  unfold Delivered; split
  · rfl
  · exact .refl _

/-! ## The rows of an input with its flags -/

theorem kept_all {cs : List Col} (h : cs.all (·.type.sql?.isSome) = true) : kept cs = cs := List.filter_eq_self.2 (List.all_eq_true.1 h)

/-- What the ids of the flags have to satisfy beside the columns `cs`. -/
structure Apart' (cs fcs : List Col) : Prop where
  nodup : (fcs.map (·.id)).Nodup
  apart : ∀ i ∈ cs.map (·.id), i ∉ fcs.map (·.id)
  bool : ∀ c ∈ fcs, c.type = boolTy

theorem Apart'.kept {cs fcs : List Col} (h : Apart' cs fcs) (hc : cs.all (·.type.sql?.isSome) = true) : Tree.kept (cs ++ fcs) = cs ++ fcs := by
  refine kept_all (List.all_eq_true.2 fun c hm => ?_)
  rcases List.mem_append.1 hm with hm | hm
  · exact List.all_eq_true.1 hc c hm
  · rw [h.bool c hm]; rfl

theorem flags_settled (r : Asn) (flags : List Bool) : ∀ fcs : List Col, fcs.length = flags.length →
    Each (Settled M x o r) ((fcs.zip (flags.map boolLit)).map (·.2)) (flags.map bv) := by
  induction flags with
  | nil => intro fcs h; cases fcs <;> first | trivial | cases h
  | cons b bs ih =>
    intro fcs h
    cases fcs with
    | nil => cases h
    | cons c cs => exact ⟨lit_settled rfl, ih cs (by simpa using h)⟩

theorem zip_firsts {α β γ : Type} {f : α → γ} : ∀ {l : List α} {m : List β}, l.length = m.length → (l.zip m).map (fun p => f p.1) = l.map f
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [zip_firsts (f := f) (by simpa using h)]

/-- A row with its flags: the values of the row, then the flags. -/
theorem flagged_vals {cs fcs : List Col} {flags : List Bool} (h : Apart' cs fcs) (hl : fcs.length = flags.length) (r : Asn) {hd : Head} (hh : hd.ids = (cs ++ fcs).map (·.id))
    (u : List Value) : (Asn.only hd.ids (r.with (.of (fcs.map (·.id)) (flags.map bv)))).vals ((cs ++ fcs).map (·.id)) = some u ↔
      ∃ v, r.vals (cs.map (·.id)) = some v ∧ u = v ++ flags.map bv := by
  have e1 : (Asn.only hd.ids (r.with (.of (fcs.map (·.id)) (flags.map bv)))).vals ((cs ++ fcs).map (·.id)) =
      (r.with (.of (fcs.map (·.id)) (flags.map bv))).vals ((cs ++ fcs).map (·.id)) :=
    vals_congr fun i hi => ite_eq_left (hh ▸ hi)
  have e2 : (r.with (.of (fcs.map (·.id)) (flags.map bv))).vals (cs.map (·.id)) = r.vals (cs.map (·.id)) :=
    vals_congr fun i hi => by simp only [Asn.with, of_none (h.apart i hi), Option.none_or]
  have e3 : (r.with (.of (fcs.map (·.id)) (flags.map bv))).vals (fcs.map (·.id)) = some (flags.map bv) := by
    refine vals_iff.2 (Each.mono (fun i v e => ?_) (vals_iff.1 (of_vals (vs := flags.map bv) h.nodup (by simpa using hl))))
    simp only [Asn.with, e, Option.some_or]
  rw [e1, List.map_append]
  constructor
  · intro hu
    obtain ⟨a, b, rfl, h1, h2⟩ := vals_split hu
    rw [e2] at h1; rw [e3] at h2; cases h2
    exact ⟨a, h1, rfl⟩
  · rintro ⟨v, h1, rfl⟩
    exact vals_app (e2.trans h1) e3

theorem flagged_ok {i : Scan × List Col} {fcs : List Col} {flags : List Bool} (hc : i.2.all (·.type.sql?.isSome) = true) (h : Apart' i.2 fcs) (hl : fcs.length = flags.length) :
    (∀ us, Inputs.Ev M x o [flagged fcs i flags] (.ok us) → ∃ vs, Inputs.Ev M x o [i] (.ok vs) ∧ us.Perm (vs.map (· ++ flags.map bv))) ∧
    (∀ vs, Inputs.Ev M x o [i] (.ok vs) → Inputs.Ev M x o [flagged fcs i flags] (.ok (vs.map (· ++ flags.map bv)))) ∧
    ∀ e, Inputs.Ev M x o [flagged fcs i flags] (.error e) ↔ Inputs.Ev M x o [i] (.error e) := by
  obtain ⟨s, cs⟩ := i
  dsimp only at hc h
  have hk := h.kept hc
  have hids : (⟨cs ++ fcs, false, []⟩ : Head).ids = (cs ++ fcs).map (·.id) := by simp only [Head.ids, Head.cols, hk]
  have hz : (fcs.zip (flags.map boolLit)).map (·.1.id) = fcs.map (·.id) := zip_firsts (f := fun c : Col => c.id) (by simpa using hl)
  have hp := fun res => project_settled (M := M) (x := x) (o := o) (h := ⟨cs ++ fcs, false, []⟩) (cs := fcs.zip (flags.map boolLit)) (i := s) (f := fun _ => flags.map bv)
    (fun l _ r _ => exprs_settled (flags_settled r flags fcs hl)) res
  simp only [hz] at hp
  have rows : ∀ (l : List Asn) us, (l.map fun r => Asn.only (⟨cs ++ fcs, false, []⟩ : Head).ids (r.with (.of (fcs.map (·.id)) (flags.map bv)))).mapM
      (Asn.vals · ((cs ++ fcs).map (·.id))) = some us ↔ ∃ vs, l.mapM (Asn.vals · (cs.map (·.id))) = some vs ∧ us = vs.map (· ++ flags.map bv) := by
    intro l
    induction l with
    | nil => intro us; simp [eq_comm]
    | cons r l ih =>
      intro us
      simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, ih, flagged_vals h hl r hids]
      constructor
      · rintro ⟨u, ⟨v, h1, rfl⟩, us', ⟨vs, h2, rfl⟩, rfl⟩; exact ⟨v :: vs, ⟨v, h1, vs, h2, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨v, h1, vs, h2, rfl⟩, rfl⟩; exact ⟨_, ⟨v, h1, rfl⟩, _, ⟨vs, h2, rfl⟩, rfl⟩
  refine ⟨fun us hu => ?_, fun vs hv => ?_, fun e => ?_⟩
  · obtain ⟨l', h1, h2⟩ := inputs_one.1 hu
    obtain ⟨l, h3, h4⟩ := (hp _).1 h1
    simp only [flagged, hk] at h2
    obtain ⟨us', h5, h6⟩ := mapM_perm_left (delivered_perm h4) h2
    rw [List.map_map] at h6
    obtain ⟨vs, h7, rfl⟩ := (rows l us').1 h6
    exact ⟨vs, inputs_one.2 ⟨l, h3, by simpa only [kept_all hc] using h7⟩, h5⟩
  · obtain ⟨l, h1, h2⟩ := inputs_one.1 hv
    refine inputs_one.2 ⟨_, (hp _).2 ⟨l, h1, delivered_self _ _⟩, ?_⟩
    simp only [flagged, hk, List.map_map]
    exact (rows l _).2 ⟨vs, by simpa only [kept_all hc] using h2, rfl⟩
  · have h1 := hp (.error e)
    exact ⟨fun h => (inputs_one (i := (s, cs))).2 (h1.1 (inputs_one.1 h)), fun h => (inputs_one (i := flagged fcs (s, cs) flags)).2 (h1.2 (inputs_one.1 h))⟩

/-! ## All inputs -/

/-- A row of an input with the flags of that input. -/
abbrev Tagged := List Value × List Bool

/-- 意味: 入力ごとの行に、その入力の真偽値を付けたものの全部。 -/
def withFlags : List (List (List Value)) → List (List Bool) → List Tagged
  | vs :: vss, fl :: fls => vs.map (·, fl) ++ withFlags vss fls
  | _, _ => []

theorem mem_tagged {p : Tagged} : ∀ {vss : List (List (List Value))} {fls : List (List Bool)},
    p ∈ withFlags vss fls ↔ ∃ (j : Nat) (vs : List (List Value)), vss[j]? = some vs ∧ fls[j]? = some p.2 ∧ p.1 ∈ vs
  | [], _ => by simp [withFlags]
  | _ :: _, [] => by simp [withFlags]
  | vs :: vss, fl :: fls => by
    obtain ⟨v, b⟩ := p
    simp only [withFlags, List.mem_append, List.mem_map, Prod.mk.injEq, mem_tagged (vss := vss)]
    constructor
    · rintro (⟨u, h, rfl, rfl⟩ | ⟨j, us, h1, h2, h3⟩)
      · exact ⟨0, vs, rfl, rfl, h⟩
      · exact ⟨j + 1, us, h1, h2, h3⟩
    · rintro ⟨j, us, h1, h2, h3⟩
      cases j with
      | zero => cases h1; cases h2; exact .inl ⟨v, h3, rfl, rfl⟩
      | succ j => exact .inr ⟨j, us, h1, h2, h3⟩

/-- The values of a row with its flags. -/
def Tagged.vals (p : Tagged) : List Value := p.1 ++ p.2.map bv

theorem inputs_cons {i : Scan × List Col} {is : List (Scan × List Col)} {us : List (List Value)} :
    Inputs.Ev M x o (i :: is) (.ok us) ↔ ∃ a b, us = a ++ b ∧ Inputs.Ev M x o [i] (.ok a) ∧ Inputs.Ev M x o is (.ok b) := by
  obtain ⟨s, cs⟩ := i
  constructor
  · intro h; cases h with
    | cons h1 h2 h3 => exact ⟨_, _, rfl, inputs_one.2 ⟨_, h1, h2⟩, h3⟩
  · rintro ⟨a, b, rfl, h1, h2⟩
    obtain ⟨l, h3, h4⟩ := inputs_one.1 h1
    exact .cons h3 h4 h2

theorem inputs_error {is : List (Scan × List Col)} {e : Err} : Inputs.Ev M x o is (.error e) ↔ ∃ i ∈ is, Inputs.Ev M x o [i] (.error e) := by
  constructor
  · intro h; cases h with
    | err h1 h2 => exact ⟨_, h1, inputs_one.2 h2⟩
  · rintro ⟨⟨s, cs⟩, h1, h2⟩; exact .err h1 (inputs_one.1 h2)

abbrev Rowsets (M : Meaning) (x : Ctx) (o : Asn) (is : List (Scan × List Col)) (vss : List (List (List Value))) : Prop :=
  Each (fun i vs => Inputs.Ev M x o [i] (.ok vs)) is vss

theorem all_flagged {fcs : List Col} : ∀ {is : List (Scan × List Col)} {fls : List (List Bool)}, is.length = fls.length →
    (∀ i ∈ is, i.2.all (·.type.sql?.isSome) = true ∧ Apart' i.2 fcs) → (∀ fl ∈ fls, fcs.length = fl.length) →
    (∀ us, Inputs.Ev M x o (is.zipWith (flagged fcs) fls) (.ok us) → ∃ vss, Rowsets M x o is vss ∧ us.Perm ((withFlags vss fls).map Tagged.vals)) ∧
    (∀ vss, Rowsets M x o is vss → Inputs.Ev M x o (is.zipWith (flagged fcs) fls) (.ok ((withFlags vss fls).map Tagged.vals))) ∧
    ∀ e, Inputs.Ev M x o (is.zipWith (flagged fcs) fls) (.error e) ↔ Inputs.Ev M x o is (.error e)
  | [], [], _, _, _ => by
    refine ⟨fun us h => ?_, fun vss h => ?_, fun e => .rfl⟩
    · cases h with | nil => exact ⟨[], trivial, .refl _⟩
    · cases vss with
      | nil => exact .nil
      | cons _ _ => exact h.elim
  | i :: is, fl :: fls, hl, hi, hf => by
    obtain ⟨h1, h2, h3⟩ := flagged_ok (M := M) (x := x) (o := o) (hi i (List.mem_cons_self ..)).1 (hi i (List.mem_cons_self ..)).2 (hf fl (List.mem_cons_self ..))
    obtain ⟨k1, k2, k3⟩ := all_flagged (fcs := fcs) (is := is) (fls := fls) (by simpa using hl)
      (fun i h => hi i (List.mem_cons_of_mem _ h)) fun f h => hf f (List.mem_cons_of_mem _ h)
    simp only [List.zipWith_cons_cons]
    have e : ∀ vs : List (List Value), (vs.map (·, fl)).map Tagged.vals = vs.map (· ++ fl.map bv) := fun vs => by rw [List.map_map]; rfl
    refine ⟨fun us h => ?_, fun vss h => ?_, fun e => ?_⟩
    · obtain ⟨a, b, rfl, h4, h5⟩ := inputs_cons.1 h
      obtain ⟨vs, h6, h7⟩ := h1 _ h4
      obtain ⟨vss, h8, h9⟩ := k1 _ h5
      refine ⟨vs :: vss, ⟨h6, h8⟩, ?_⟩
      simp only [withFlags, List.map_append, e]; exact h7.append h9
    · cases vss with
      | nil => exact h.elim
      | cons vs vss =>
        simp only [withFlags, List.map_append, e]
        exact inputs_cons.2 ⟨_, _, rfl, h2 _ h.1, k2 _ h.2⟩
    · rw [inputs_error, inputs_error]
      constructor
      · rintro ⟨j, h, h'⟩
        rcases List.mem_cons.1 h with rfl | h
        · exact ⟨i, List.mem_cons_self .., (h3 e).1 h'⟩
        · obtain ⟨j', h4, h5⟩ := inputs_error.1 ((k3 e).1 (inputs_error.2 ⟨j, h, h'⟩))
          exact ⟨j', List.mem_cons_of_mem _ h4, h5⟩
      · rintro ⟨j, h, h'⟩
        rcases List.mem_cons.1 h with rfl | h
        · exact ⟨_, List.mem_cons_self .., (h3 e).2 h'⟩
        · obtain ⟨j', h4, h5⟩ := inputs_error.1 ((k3 e).2 (inputs_error.2 ⟨j, h, h'⟩))
          exact ⟨j', List.mem_cons_of_mem _ h4, h5⟩

/-! ## The groups -/

theorem Each.of_get {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {m : List β}, l.length = m.length →
    (∀ (i : Nat) a b, l[i]? = some a → m[i]? = some b → R a b) → Each R l m
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, hl, h => ⟨h 0 _ _ rfl rfl, Each.of_get (by simpa using hl) fun i a b h1 h2 => h (i + 1) a b h1 h2⟩

theorem flag_agg {f : Fn} {g : List Bool → Bool} (hf : FlagAgg M f g) {c : Col} {rows : List Asn} {B : Asn → Bool}
    (hn : rows ≠ []) (hb : ∀ r ∈ rows, r c.id = some (bv (B r))) (res : Except Err Value) :
    Agg.Ev M x o (.mk f boolTy [.col c false] false "" none [] none) rows res ↔ res = .ok (bv (g (rows.map B))) := by
  have ha := argRows_settled (M := M) (x := x) (o := o) (es := [.col c false]) (f := fun r => [bv (B r)]) (l := rows)
    (fun r hr => exprs_settled ⟨col_settled (hb r hr), trivial⟩)
  have hnr : nullsRead f "" none = "" := rfl
  have hr : ∀ used, ReadRows f 1 false "" none [] none (rows.map fun r => [bv (B r)]) used ↔ ∃ bs : List Bool, bs.Perm (rows.map B) ∧ used = bs.map fun b => [bv b] := by
    intro used
    have e : (rows.map fun r => [bv (B r)]) = (rows.map B).map fun b => [bv b] := by simp
    have take : ∀ bs : List Bool, (bs.map fun b => [bv b]).map (·.take 1) = bs.map fun b => [bv b] := by simp
    constructor
    · rintro ⟨rows', n, h1, -, -, h2, -, h3⟩
      cases h1
      replace h2 := ReadFrom.bare.1 h2
      rw [e] at h2
      obtain ⟨bs, h4, rfl⟩ := perm_map h2
      exact ⟨bs, h4, by simpa [chosenRows, withoutNulls, hnr, once, take] using h3⟩
    · rintro ⟨bs, h1, rfl⟩
      refine ⟨bs.map fun b => [bv b], none, rfl, by simp, by simp, ReadFrom.bare.2 (e ▸ h1.map _), ?_, ?_⟩
      · exact List.pairwise_of_forall fun _ _ => id
      · simp [chosenRows, withoutNulls, hnr, once]
  constructor
  · intro h
    cases h with
    | mk h1 h2 =>
      obtain ⟨_, h2, h3⟩ := called_plain.1 h2
      cases (ha _).1 h1
      obtain ⟨bs, h4, rfl⟩ := (hr _).1 h2
      have := (hf.ev bs (by rintro rfl; exact hn (by simpa using h4.nil_eq)) _).1 h3
      rw [hf.perm h4] at this; exact this
    | err h1 => cases (ha _).1 h1
  · rintro rfl
    exact .mk ((ha _).2 rfl) (called_plain.2 ⟨_, (hr _).2 ⟨_, .refl _, rfl⟩, (hf.ev _ (by simpa using hn) _).2 rfl⟩)

theorem aggs_settled {rows : List Asn} : ∀ {as : List (Col × Agg)} {vs : List Value}, Each (fun a v => ∀ res, Agg.Ev M x o a.2 rows res ↔ res = .ok v) as vs →
    ∀ res, Aggs.Ev M x o as rows res ↔ res = .ok vs
  | [], [], _, res => ⟨fun h => (by cases h with | nil => rfl | err h _ => exact nomatch h), fun h => h ▸ .nil⟩
  | (c, a) :: as, v :: vs, ⟨h, hs⟩, res => by
    have ih := aggs_settled hs
    constructor
    · intro hv
      cases hv with
      | cons h1 h2 => cases (h _).1 h1; cases (ih _).1 h2; rfl
      | err h1 h2 =>
        rcases List.mem_cons.1 h1 with h1 | h1
        · cases h1; cases (h _).1 h2
        · cases (ih _).1 (.err h1 h2)
    · rintro rfl; exact .cons ((h _).2 rfl) ((ih _).2 rfl)

theorem groups_settled {cs : List ColId} {as : List (Col × Agg)} {rows : List (Asn × List Value)} {G : List Value → List Value} : ∀ {ks : List (List Value)},
    (∀ k ∈ ks, ∀ res, Aggs.Ev M x o as ((rows.filter fun r => r.2 = k).map (·.1)) res ↔ res = .ok (G k)) → ∀ res,
    Groups.Ev M x o cs as rows ks res ↔ res = .ok (ks.map fun k => (Asn.of cs k).with (.of (as.map (·.1.id)) (G k)))
  | [], _, res => ⟨fun h => (by cases h with | nil => rfl | err h _ => exact nomatch h), fun h => h ▸ .nil⟩
  | k :: ks, h, res => by
    have ih := groups_settled (cs := cs) (ks := ks) fun k hk => h k (List.mem_cons_of_mem _ hk)
    constructor
    · intro hv
      cases hv with
      | cons h1 h2 => cases (h k (List.mem_cons_self ..) _).1 h1; cases (ih _).1 h2; rfl
      | err h1 h2 => cases (h _ h1 _).1 h2
    · rintro rfl; exact .cons ((h k (List.mem_cons_self ..) _).2 rfl) ((ih _).2 rfl)

/-! ## The rows whose flags are all TRUE -/

/-- Every column of `cs` is TRUE. -/
def good (cs : List Col) (r : Asn) : Bool := cs.all fun c => decide (r c.id = some (some (.bool true)))

theorem allOf_ev {h : Head} (ho : h.ordered = false) : ∀ {cs : List Col} {s : Scan},
    (∀ l, Scan.Ev M x o s (.ok l) → ∀ r ∈ l, Asn.only h.ids r = r ∧ ∀ c ∈ cs, ∃ v, r c.id = some v) →
    (∀ l', Scan.Ev M x o (allOf h cs s) (.ok l') → ∃ l, Scan.Ev M x o s (.ok l) ∧ l'.Perm (l.filter (good cs))) ∧
    (∀ l, Scan.Ev M x o s (.ok l) → Scan.Ev M x o (allOf h cs s) (.ok (l.filter (good cs)))) ∧
    ∀ e, Scan.Ev M x o (allOf h cs s) (.error e) ↔ Scan.Ev M x o s (.error e)
  | [], s, _ => by
    have e : ∀ l : List Asn, l.filter (good []) = l := fun l => List.filter_eq_self.2 fun _ _ => rfl
    simp only [allOf, e]
    exact ⟨fun l h => ⟨l, h, .refl _⟩, fun l h => h, fun _ => trivial⟩
  | c :: cs, s, hs => by
    let f : Asn → Value := fun r => (r c.id).getD none
    have hp := fun res => filter_settled (M := M) (x := x) (o := o) (h := h) (i := s) (p := .col c false) (f := f)
      (fun l hl r hr => by obtain ⟨v, e⟩ := (hs l hl r hr).2 c (List.mem_cons_self ..); simp only [f, e, Option.getD_some]; exact col_settled e) res
    have same : ∀ l, Scan.Ev M x o s (.ok l) → (l.filter fun r => f r = some (.bool true)).map (Asn.only h.ids) = l.filter fun r => f r = some (.bool true) := by
      intro l hl
      have : ∀ r ∈ l.filter fun r => f r = some (.bool true), Asn.only h.ids r = id r := fun r hr => (hs l hl r (List.mem_filter.1 hr).1).1
      rw [List.map_congr_left this, List.map_id]
    have two : ∀ l, Scan.Ev M x o s (.ok l) → (l.filter fun r => f r = some (.bool true)).filter (good cs) = l.filter (good (c :: cs)) := by
      intro l hl
      rw [List.filter_filter]
      refine List.filter_congr fun r hr => ?_
      obtain ⟨v, e⟩ := (hs l hl r hr).2 c (List.mem_cons_self ..)
      simp only [good, f, List.all_cons, e, Option.getD_some, Option.some.injEq]
      exact Bool.and_comm ..
    obtain ⟨h1, h2, h3⟩ := allOf_ev (h := h) ho (cs := cs) (s := .filter h s (.col c false)) fun l hl r hr => by
      obtain ⟨l0, h4, h5⟩ := (hp _).1 hl
      have h5 := delivered_perm h5
      rw [same l0 h4] at h5
      have h6 := hs l0 h4 r (List.mem_filter.1 (h5.mem_iff.1 hr)).1
      exact ⟨h6.1, fun c hc => h6.2 c (List.mem_cons_of_mem _ hc)⟩
    refine ⟨fun l' hl => ?_, fun l hl => ?_, fun e => (h3 e).trans (hp _)⟩
    · obtain ⟨l1, h4, h5⟩ := h1 l' hl
      obtain ⟨l0, h6, h7⟩ := (hp _).1 h4
      have h7 := delivered_perm h7
      rw [same l0 h6] at h7
      exact ⟨l0, h6, h5.trans (two l0 h6 ▸ h7.filter _)⟩
    · have := h2 _ ((hp (.ok _)).2 ⟨l, hl, delivered_self _ _⟩)
      rwa [same l hl, two l hl] at this

/-! ## The whole grouping -/

theorem only_ids {ids ids' : List ColId} (h : ∀ i ∈ ids, i ∈ ids') (r : Asn) : Asn.only ids (Asn.only ids' r) = Asn.only ids r := by
  funext i; simp only [Asn.only]; split
  · rename_i hi; exact ite_eq_left (h i hi)
  · rfl

/-- 意味: 値の並び `k` の組の真偽値が、どの列でも `g` の下で TRUE であること。 -/
def Kept' (g : List Bool → Bool) (m : Nat) (ps : List Tagged) (k : List Value) : Prop :=
  ∀ t < m, g ((ps.filter fun p => p.1 = k).map fun p => p.2.getD t false) = true

theorem flag_at {p : Tagged} {fcs : List Col} {hids : List ColId} (hd : ∀ i ∈ hids, i ∉ fcs.map (·.id)) (hn : (fcs.map (·.id)).Nodup) (hl : hids.length = p.1.length)
    (hm : fcs.length = p.2.length) {t : Nat} {c : Col} (hc : fcs[t]? = some c) :
    Asn.of (hids ++ fcs.map (·.id)) p.vals c.id = some (bv (p.2.getD t false)) := by
  have hmem : c.id ∈ fcs.map (·.id) := List.mem_map.2 ⟨c, List.mem_of_getElem? hc, rfl⟩
  have ht : t < p.2.length := hm ▸ (List.getElem?_eq_some_iff.1 hc).1
  rw [Tagged.vals, of_append hl, of_none fun h => hd _ h hmem, Option.none_or, of_first (findIdx_self hn hc) (by simpa using hm)]
  simp [List.getElem?_map, List.getElem?_eq_getElem ht]

section
variable {h : Head} {fcs : List Col} {f : Fn} {g : List Bool → Bool}

theorem grouped_ev (hf : FlagAgg M f g) (hne : h.all ≠ []) (ht : h.all.all (·.type.sql?.isSome) = true) (hn : (h.all.map (·.id)).Nodup) (ha : Apart' h.all fcs)
    {U : Scan} {P : List Tagged → Prop} (hP : ∀ ps, P ps → ∀ p ∈ ps, p.1.length = h.all.length ∧ p.2.length = fcs.length)
    (hU : ∀ l, Scan.Ev M x o U (.ok l) → ∃ (ps qs : List Tagged), P ps ∧ qs.Perm ps ∧ l = qs.map fun p => Asn.of ((h.all ++ fcs).map (·.id)) p.vals)
    (hU' : ∀ ps, P ps → Scan.Ev M x o U (.ok (ps.map fun p => Asn.of ((h.all ++ fcs).map (·.id)) p.vals))) :
    let G : Scan := .project h [] (allOf ⟨h.all ++ fcs, false, []⟩ fcs (.aggregate ⟨h.all ++ fcs, false, []⟩ U
      (h.all.map fun c => (c, .col c false)) (fcs.map fun c => (c, .mk f boolTy [.col c false] false "" none [] none))))
    (∀ l', Scan.Ev M x o G (.ok l') → ∃ (ps : List Tagged) (ds : List (List Value)), P ps ∧ ds.Nodup ∧ (∀ k, k ∈ ds ↔ k ∈ ps.map (·.1) ∧ Kept' g fcs.length ps k) ∧ l' = ds.map (Asn.of h.ids)) ∧
    (∀ (ps : List Tagged) (ds : List (List Value)), P ps → ds.Nodup → (∀ k, k ∈ ds ↔ k ∈ ps.map (·.1) ∧ Kept' g fcs.length ps k) → Scan.Ev M x o G (.ok (ds.map (Asn.of h.ids)))) ∧
    ∀ e, Scan.Ev M x o G (.error e) ↔ Scan.Ev M x o U (.error e) := by
  intro G
  have hids : h.ids = h.all.map (·.id) := by simp only [Head.ids, Head.cols, kept_all ht]
  have wids : (⟨h.all ++ fcs, false, []⟩ : Head).ids = h.all.map (·.id) ++ fcs.map (·.id) := by simp only [Head.ids, Head.cols, ha.kept ht, List.map_append]
  let R : Tagged → Asn := fun p => Asn.of ((h.all ++ fcs).map (·.id)) p.vals
  let keys : List (Col × Expr) := h.all.map fun c => (c, .col c false)
  let aggs : List (Col × Agg) := fcs.map fun c => (c, .mk f boolTy [.col c false] false "" none [] none)
  have kids : keys.map (·.1.id) = h.all.map (·.id) := by simp [keys]
  have aids : aggs.map (·.1.id) = fcs.map (·.id) := by simp [aggs]
  have kne : keys ≠ [] := by simpa [keys] using hne
  let V : List Tagged → List Value → List Value := fun ps k => (List.range fcs.length).map fun t => bv (g ((ps.filter fun p => p.1 = k).map fun p => p.2.getD t false))
  let Q : List Tagged → List Value → Asn := fun ps k => (Asn.of (h.all.map (·.id)) k).with (.of (fcs.map (·.id)) (V ps k))
  -- the rows of the groups
  have groups : ∀ ps : List Tagged, (∀ p ∈ ps, p.1.length = h.all.length ∧ p.2.length = fcs.length) →
      (∀ res, ArgRows.Ev M x o (keys.map (·.2)) (ps.map R) res ↔ res = .ok (ps.map (·.1))) ∧
      ∀ ks : List (List Value), (∀ k ∈ ks, k ∈ ps.map (·.1)) → ∀ res,
        Groups.Ev M x o (keys.map (·.1.id)) aggs ((ps.map R).zip (ps.map (·.1))) ks res ↔ res = .ok (ks.map (Q ps)) := by
    intro ps hps
    have rv : ∀ p ∈ ps, (R p).vals (h.all.map (·.id)) = some p.1 := fun p hp => by
      refine (vals_congr fun i hi => ?_).trans (of_vals hn (by simpa using (hps p hp).1.symm))
      simp only [R, Tagged.vals, List.map_append]
      rw [of_append (by simpa using (hps p hp).1.symm), of_none (ids := fcs.map (·.id)) (ha.apart i hi), Option.or_none]
    constructor
    · intro res
      rw [argRows_settled (f := fun r => (r.vals (h.all.map (·.id))).getD []) fun r hr => ?_]
      · rw [List.map_map, List.map_congr_left (g := (·.1)) fun p hp => by simp [rv p hp]]
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
        refine exprs_settled ?_
        rw [rv p hp, Option.getD_some, show keys.map (·.2) = h.all.map fun c => Expr.col c false by simp [keys]]
        exact Each.map_left.1 (Each.mono (fun c v e => col_settled e) (Each.map_left.2 (vals_iff.1 (rv p hp))))
    · intro ks hks res
      rw [groups_settled (G := V ps) fun k hk => ?_, kids, aids]
      have hz : (((ps.map R).zip (ps.map (·.1))).filter fun r => r.2 = k).map (·.1) = (ps.filter fun p => p.1 = k).map R := by
        clear hps rv hks hk
        induction ps with
        | nil => rfl
        | cons p ps ih =>
          simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
          split <;> simp [ih]
      rw [hz]
      refine aggs_settled (Each.of_get (by simp [aggs, V]) fun t a v h1 h2 => ?_)
      simp only [aggs, List.getElem?_map, Option.map_eq_some_iff] at h1
      obtain ⟨c, h1, rfl⟩ := h1
      simp only [V, List.getElem?_map, Option.map_eq_some_iff] at h2
      obtain ⟨t', h2, rfl⟩ := h2
      obtain rfl : t = t' := by
        obtain ⟨ht', h2⟩ := List.getElem?_eq_some_iff.1 h2
        simpa using h2
      intro res
      have hg : ps.filter (fun p => p.1 = k) ≠ [] := by
        obtain ⟨p, h3, h4⟩ := List.mem_map.1 (hks k hk)
        exact List.ne_nil_of_mem (List.mem_filter.2 ⟨h3, by simpa using h4⟩)
      -- the flag of a row, read from the row
      let B : Asn → Bool := fun r => r c.id = some (bv true)
      have hB : ∀ p ∈ ps, R p c.id = some (bv (p.2.getD t false)) ∧ B (R p) = p.2.getD t false := fun p hp => by
        have := flag_at (p := p) ha.apart ha.nodup (by simpa using (hps p hp).1.symm) (hps p hp).2.symm h1
        rw [← List.map_append] at this
        refine ⟨this, ?_⟩
        simp only [B, R, this]; cases p.2.getD t false <;> simp
      rw [flag_agg hf (B := B) (by simpa using hg) fun r hr => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
        have := hB p (List.mem_filter.1 hp).1
        rw [this.2]; exact this.1]
      rw [List.map_map, List.map_congr_left (f := B ∘ R) (g := fun p => p.2.getD t false) fun p hp => (hB p (List.mem_filter.1 hp).1).2]
  -- a group as it is passed on
  have onlyQ : ∀ ps k, Asn.only (⟨h.all ++ fcs, false, []⟩ : Head).ids (Q ps k) = Q ps k := fun ps k => by
    funext i; simp only [Asn.only, wids]; split
    · rfl
    · rename_i hi; simp only [List.mem_append, not_or] at hi
      simp only [Q, Asn.with, of_none hi.1, of_none hi.2, Option.or_none]
  have flagQ : ∀ ps k (t : Nat) c, fcs[t]? = some c → Q ps k c.id = some (bv (g ((ps.filter fun p => p.1 = k).map fun p => p.2.getD t false))) := fun ps k t c hc => by
    have ht : t < fcs.length := (List.getElem?_eq_some_iff.1 hc).1
    simp only [Q, Asn.with, of_first (findIdx_self ha.nodup hc) (vs := V ps k) (by simp [V]), V, List.getElem?_map, List.getElem?_range ht, Option.map_some, Option.some_or]
  have goodQ : ∀ ps k, good fcs (Q ps k) = true ↔ Kept' g fcs.length ps k := fun ps k => by
    simp only [good, List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro hq t ht
      have hc : fcs[t]? = some fcs[t] := List.getElem?_eq_getElem ht
      have := hq _ (List.mem_of_getElem? hc)
      rw [flagQ ps k t _ hc] at this
      simpa using this
    · intro hq c hc
      obtain ⟨t, ht⟩ := List.getElem?_of_mem hc
      rw [flagQ ps k t c ht, hq t (List.getElem?_eq_some_iff.1 ht).1]
  have headQ : ∀ ps k, Asn.only h.ids (Q ps k) = Asn.of h.ids k := fun ps k => by
    funext i; simp only [Asn.only, hids]; split
    · rename_i hi; simp only [Q, Asn.with, of_none (ha.apart i hi), Option.none_or]
    · rename_i hi; exact (of_none hi).symm
  have onlyQ' : ∀ ps, Asn.only (⟨h.all ++ fcs, false, []⟩ : Head).ids ∘ Q ps = Q ps := fun ps => funext (onlyQ ps)
  have headQ' : ∀ ps, Asn.only h.ids ∘ Q ps = Asn.of h.ids := fun ps => funext (headQ ps)
  -- the outcomes of the aggregation
  let A : Scan := .aggregate ⟨h.all ++ fcs, false, []⟩ U keys aggs
  have A1 : ∀ l, Scan.Ev M x o A (.ok l) → ∃ (ps qs : List Tagged) (ks : List (List Value)), P ps ∧ qs.Perm ps ∧ ks.Nodup ∧ (∀ k, k ∈ ks ↔ k ∈ qs.map (·.1)) ∧ l.Perm (ks.map (Q qs)) := by
    intro l hl
    change Scan.Ev M x o (.aggregate _ U keys aggs) _ at hl
    cases hl with
    | aggregate h1 h2 h3 h4 h5 =>
      obtain ⟨ps, qs, h6, h7, rfl⟩ := hU _ h1
      have hq := groups qs fun p hp => hP ps h6 p (h7.mem_iff.1 hp)
      cases (hq.1 _).1 h2
      rw [ite_eq_right kne] at h3
      cases (hq.2 _ (fun k hk => (h3.2 k).1 hk) _).1 h4
      have h5 := delivered_perm h5
      rw [List.map_map, onlyQ' qs] at h5
      exact ⟨ps, qs, _, h6, h7, h3.1, h3.2, h5⟩
  have A2 : ∀ (ps : List Tagged) (ks : List (List Value)), P ps → ks.Nodup → (∀ k, k ∈ ks ↔ k ∈ ps.map (·.1)) → Scan.Ev M x o A (.ok (ks.map (Q ps))) := by
    intro ps ks h1 h2 h3
    have hq := groups ps (hP ps h1)
    have := Scan.Ev.aggregate (h := ⟨h.all ++ fcs, false, []⟩) (hU' ps h1) ((hq.1 _).2 rfl) (by rw [ite_eq_right kne]; exact ⟨h2, h3⟩)
      ((hq.2 ks (fun k hk => (h3 k).1 hk) _).2 rfl) (delivered_self _ _)
    rwa [List.map_map, onlyQ' ps] at this
  have A3 : ∀ e, Scan.Ev M x o A (.error e) ↔ Scan.Ev M x o U (.error e) := by
    intro e
    constructor
    · intro hl
      change Scan.Ev M x o (.aggregate _ U keys aggs) _ at hl
      cases hl with
      | keyErr h1 h2 =>
        obtain ⟨ps, qs, h6, h7, rfl⟩ := hU _ h1
        cases ((groups qs fun p hp => hP ps h6 p (h7.mem_iff.1 hp)).1 _).1 h2
      | aggErr h1 h2 h3 h4 =>
        obtain ⟨ps, qs, h6, h7, rfl⟩ := hU _ h1
        have hq := groups qs fun p hp => hP ps h6 p (h7.mem_iff.1 hp)
        cases (hq.1 _).1 h2
        rw [ite_eq_right kne] at h3
        cases (hq.2 _ (fun k hk => (h3.2 k).1 hk) _).1 h4
      | input hm h1 => cases List.mem_singleton.1 hm; exact h1
    · intro h1; exact .input (List.mem_singleton_self _) h1
  obtain ⟨F1, F2, F3⟩ := allOf_ev (M := M) (x := x) (o := o) (h := ⟨h.all ++ fcs, false, []⟩) rfl (cs := fcs) (s := A) fun l hl r hr => by
    obtain ⟨ps, qs, ks, -, -, -, -, h5⟩ := A1 l hl
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 (h5.mem_iff.1 hr)
    refine ⟨onlyQ qs k, fun c hc => ?_⟩
    obtain ⟨t, ht⟩ := List.getElem?_of_mem hc
    exact ⟨_, flagQ qs k t c ht⟩
  have H := fun res => project_settled (M := M) (x := x) (o := o) (h := h) (cs := []) (i := allOf ⟨h.all ++ fcs, false, []⟩ fcs A) (f := fun _ => [])
    (fun _ _ r _ => exprs_settled (es := []) (vs := []) trivial) res
  have noNew : ∀ l : List Asn, (l.map fun r => r.with (.of (([] : List (Col × Expr)).map (·.1.id)) [])) = l := fun l => by
    refine (List.map_congr_left (g := id) fun r _ => ?_).trans (List.map_id l)
    funext i; simp [Asn.with, Asn.of, Asn.empty]
  simp only [noNew] at H
  refine ⟨fun l' hl => ?_, fun ps ds h1 h2 h3 => ?_, fun e => (show _ ↔ _ from H (.error e)).trans ((F3 e).trans (A3 e))⟩
  · obtain ⟨l1, h1, h2⟩ := (H _).1 hl
    obtain ⟨l2, h3, h4⟩ := F1 _ h1
    obtain ⟨ps, qs, ks, h5, h6, h7, h8, h9⟩ := A1 _ h3
    have h10 := (delivered_perm h2).trans ((h4.trans (h9.filter _)).map _)
    rw [List.filter_map, List.map_map, headQ' qs] at h10
    obtain ⟨ds, h11, rfl⟩ := perm_map h10
    refine ⟨ps, ds, h5, h11.nodup_iff.2 (h7.filter _), fun k => ?_, rfl⟩
    rw [h11.mem_iff, List.mem_filter, h8, Function.comp_apply, goodQ, (h6.map _).mem_iff]
    refine and_congr_right fun _ => ?_
    exact forall_congr' fun t => imp_congr_right fun _ => by rw [hf.perm (((h6.filter _).map _))]
  · let rest := (ps.map (·.1)).eraseDups.filter fun k => decide (k ∉ ds)
    have hks : (ds ++ rest).Nodup := List.nodup_append.2 ⟨h2, (Core.nodup_eraseDups _ _ (Nat.le_refl _)).filter _, fun a ha b hb e => by
      subst e; simpa [ha] using (List.mem_filter.1 hb).2⟩
    have hmem : ∀ k, k ∈ ds ++ rest ↔ k ∈ ps.map (·.1) := fun k => by
      simp only [List.mem_append, rest, List.mem_filter, List.mem_eraseDups, decide_eq_true_eq]
      constructor
      · rintro (h | h)
        · exact ((h3 k).1 h).1
        · exact h.1
      · intro h; by_cases e : k ∈ ds
        · exact .inl e
        · exact .inr ⟨h, e⟩
    have := (H (.ok _)).2 ⟨_, F2 _ (A2 ps _ h1 hks hmem), delivered_self _ _⟩
    have e : ((ds ++ rest).filter (good fcs ∘ Q ps)) = ds := by
      rw [List.filter_append, List.filter_eq_self (p := good fcs ∘ Q ps) |>.2 fun k hk => (goodQ ps k).2 ((h3 k).1 hk).2, List.filter_eq_nil_iff (p := good fcs ∘ Q ps) |>.2 fun k hk hg => ?_, List.append_nil]
      have h4 := List.mem_filter.1 hk
      have h5 := (h3 k).2 ⟨by simpa using h4.1, (goodQ ps k).1 hg⟩
      simp [h5] at h4
    rwa [List.filter_map, List.map_map, e, headQ' ps] at this
end

/-! ## What the groups are -/

theorem fresh_above {cs : List Col} {c : Col} (h : c ∈ cs) : c.id < freshId cs := by
  have : ∀ (l : List Nat) i, i ∈ l → i ≤ l.foldr max 0 := fun l => by
    induction l with
    | nil => nofun
    | cons a l ih =>
      intro i hi
      simp only [List.foldr_cons]
      rcases List.mem_cons.1 hi with rfl | hi
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (ih i hi) (Nat.le_max_right ..)
  exact Nat.lt_succ_of_le (this _ _ (List.mem_map.2 ⟨c, h, rfl⟩))

/-- The columns of the flags. -/
def flagCols (base m : Nat) : List Col := (List.range m).map fun j => ⟨base + j, "$set", s!"in_{j}", boolTy⟩

theorem flagCols_apart {cs all : List Col} {m : Nat} (h : ∀ c ∈ cs, c ∈ all) : Apart' cs (flagCols (freshId all) m) where
  nodup := by
    simp only [flagCols, List.map_map]
    exact List.Pairwise.map _ (fun a b (h : a ≠ b) (e : freshId all + a = freshId all + b) => h (Nat.add_left_cancel e)) List.nodup_range
  apart := by
    intro i hi hf
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hi
    simp only [flagCols, List.map_map, List.mem_map, Function.comp_apply] at hf
    obtain ⟨j, -, e⟩ := hf
    exact absurd (fresh_above (h c hc)) (e ▸ Nat.not_lt.2 (Nat.le_add_right ..))
  bool := by
    intro c hc
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc; rfl

theorem kept_iff {g : List Bool → Bool} {m : Nat} {ps : List Tagged} {k : List Value} :
    Kept' g m ps k ↔ ∀ t < m, g ((ps.filter fun p => p.1 = k).map fun p => p.2.getD t false) = true := .rfl

theorem intersect_rows {vss : List (List (List Value))} (hn : vss ≠ []) (k : List Value) :
    k ∈ (withFlags vss (sourceFlags "INTERSECT_DISTINCT" vss.length)).map (·.1) ∧
      Kept' (·.any id) vss.length (withFlags vss (sourceFlags "INTERSECT_DISTINCT" vss.length)) k ↔ ∀ vs ∈ vss, k ∈ vs := by
  have fl : ∀ j b, (sourceFlags "INTERSECT_DISTINCT" vss.length)[j]? = some b ↔ j < vss.length ∧ b = (List.range vss.length).map (· == j) := fun j b => by
    simp only [sourceFlags, ↓reduceIte, List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff, List.length_range, List.getElem_range]
    constructor
    · rintro ⟨a, ⟨h, rfl⟩, rfl⟩; exact ⟨h, rfl⟩
    · rintro ⟨h, rfl⟩; exact ⟨j, ⟨h, rfl⟩, rfl⟩
  have key : Kept' (·.any id) vss.length (withFlags vss (sourceFlags "INTERSECT_DISTINCT" vss.length)) k ↔ ∀ vs ∈ vss, k ∈ vs := by
    simp only [Kept', List.any_eq_true, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_tagged, fl]
    constructor
    · intro h vs hv
      obtain ⟨t, ht⟩ := List.getElem?_of_mem hv
      obtain ⟨_, ⟨p, ⟨⟨j, vs', h1, ⟨h2, h3⟩, h4⟩, rfl⟩, rfl⟩, h5⟩ := h t (List.getElem?_eq_some_iff.1 ht).1
      have ht' := (List.getElem?_eq_some_iff.1 ht).1
      have : t = j := by
        rw [h3] at h5
        simpa [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht'] using h5
      subst this; rw [ht] at h1; cases h1; exact h4
    · intro h t ht
      have h1 : vss[t]? = some vss[t] := List.getElem?_eq_getElem ht
      refine ⟨true, ⟨(k, (List.range vss.length).map (· == t)), ⟨⟨t, _, h1, ⟨ht, rfl⟩, h _ (List.mem_of_getElem? h1)⟩, rfl⟩, ?_⟩, rfl⟩
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]
  rw [key]
  refine ⟨(·.2), fun h => ⟨?_, h⟩⟩
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hn
  exact List.mem_map.2 ⟨(k, _), mem_tagged.2 ⟨0, a, rfl, (fl 0 _).2 ⟨by simp, rfl⟩, h a (List.mem_cons_self ..)⟩, rfl⟩

theorem except_rows {a : List (List Value)} {rest : List (List (List Value))} (k : List Value) :
    k ∈ (withFlags (a :: rest) (sourceFlags "EXCEPT_DISTINCT" (rest.length + 1))).map (·.1) ∧
      Kept' (·.all id) 1 (withFlags (a :: rest) (sourceFlags "EXCEPT_DISTINCT" (rest.length + 1))) k ↔ k ∈ a ∧ ∀ vs ∈ rest, k ∉ vs := by
  have fl : ∀ j b, (sourceFlags "EXCEPT_DISTINCT" (rest.length + 1))[j]? = some b ↔ j < rest.length + 1 ∧ b = [j == 0] := fun j b => by
    simp only [sourceFlags, show ("EXCEPT_DISTINCT" = "INTERSECT_DISTINCT") = False from by simp, ↓reduceIte, List.getElem?_map, Option.map_eq_some_iff,
      List.getElem?_eq_some_iff, List.length_range, List.getElem_range]
    constructor
    · rintro ⟨a, ⟨h, rfl⟩, rfl⟩; exact ⟨h, rfl⟩
    · rintro ⟨h, rfl⟩; exact ⟨j, ⟨h, rfl⟩, rfl⟩
  have key : Kept' (·.all id) 1 (withFlags (a :: rest) (sourceFlags "EXCEPT_DISTINCT" (rest.length + 1))) k ↔ ∀ vs ∈ rest, k ∉ vs := by
    simp only [Kept', List.all_eq_true, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_tagged, fl]
    constructor
    · intro h vs hv hk
      obtain ⟨t, ht⟩ := List.getElem?_of_mem hv
      have := h 0 Nat.one_pos _ ⟨(k, [t + 1 == 0]), ⟨⟨t + 1, vs, ht, ⟨Nat.succ_lt_succ (List.getElem?_eq_some_iff.1 ht).1, rfl⟩, hk⟩, rfl⟩, rfl⟩
      simp at this
    · rintro h t ht _ ⟨p, ⟨⟨j, vs, h1, ⟨h2, h3⟩, h4⟩, rfl⟩, rfl⟩
      obtain rfl : t = 0 := by omega
      cases j with
      | zero => rw [h3]; rfl
      | succ j => exact absurd h4 (h vs (List.mem_of_getElem? h1))
  rw [key]
  refine and_congr_left fun h => ⟨fun hk => ?_, fun hk => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
    obtain ⟨j, vs, h1, -, h3⟩ := mem_tagged.1 hp
    cases j with
    | zero => cases h1; exact h3
    | succ j => exact absurd h3 (h vs (List.mem_of_getElem? h1))
  · exact List.mem_map.2 ⟨(k, [true]), mem_tagged.2 ⟨0, a, rfl, (fl 0 _).2 ⟨Nat.succ_pos _, rfl⟩, hk⟩, rfl⟩

theorem setRows_ok {h : Head} {kind : String} {is : List (Scan × List Col)} (hk : kind = "INTERSECT_DISTINCT" ∨ kind = "EXCEPT_DISTINCT") (l : List Asn) :
    Scan.Ev M x o (.setOp h kind is) (.ok l) ↔ ∃ vss ds, Rowsets M x o is vss ∧ SetRows kind vss ds ∧ l = ds.map (Asn.of h.ids) := by
  constructor
  · intro hv
    cases hv with
    | unionAll => rcases hk with h | h <;> simp at h
    | unionDistinct => rcases hk with h | h <;> simp at h
    | setRows h1 h2 h3 => exact ⟨_, _, Each.of_get h1.symm h2, h3, rfl⟩
  · rintro ⟨vss, ds, h1, h2, rfl⟩
    refine .setRows (Each.length h1).symm (fun j i vs h3 h4 => ?_) h2
    obtain ⟨vs', h5, h6⟩ := Each.get h1 h3
    rw [h4] at h5; cases h5; exact h6

theorem unionAll_ok {h : Head} {is : List (Scan × List Col)} {l : List Asn} (hv : Scan.Ev M x o (.setOp h "UNION_ALL" is) (.ok l)) :
    ∃ vs, Inputs.Ev M x o is (.ok vs) ∧ l.Perm (vs.map (Asn.of h.ids)) := by
  generalize hk : "UNION_ALL" = k at hv
  cases hv with
  | unionAll h1 h2 => exact ⟨_, h1, h2⟩
  | unionDistinct => simp at hk
  | setRows _ _ h1 => subst hk; exact h1.2.elim

theorem rowsets_width {is : List (Scan × List Col)} {vss : List (List (List Value))} {n : Nat} (hi : ∀ i ∈ is, i.2.all (·.type.sql?.isSome) = true ∧ i.2.length = n)
    (h : Rowsets M x o is vss) : ∀ vs ∈ vss, ∀ v ∈ vs, v.length = n := by
  intro vs hv v hm
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hv
  obtain ⟨i, h1, h2⟩ := Each.get (Each.flip h) hj
  have h3 := hi i (List.mem_of_getElem? h1)
  obtain ⟨l, -, h4⟩ := inputs_one.1 h2
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
  obtain ⟨r, -, h5⟩ := Each.get (Each.flip (mapM_some.1 h4)) hj
  have := vals_len h5
  rw [kept_all h3.1] at this; simpa [h3.2] using this

/-- **INTERSECT DISTINCT and EXCEPT DISTINCT are the grouping written for them**: the same outcomes, errors included. -/
theorem plainSet_ev {D : Decls} {w : World} {node : String} (h : Head) (kind : String) (is : List (Scan × List Col)) (res : Except Err (List Asn)) :
    Scan.Ev (meaning D w node) x o (.setOp h kind is) res ↔ Scan.Ev (meaning D w node) x o (plainSet D.externs h kind is) res := by
  unfold plainSet
  split
  next hc =>
    obtain ⟨hk, hs, hl⟩ := hc
    simp only [setFits, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, beq_iff_eq] at hs
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hs
    let m := if kind = "INTERSECT_DISTINCT" then is.length else 1
    let all := h.all ++ is.flatMap (·.2)
    let fcs := flagCols (freshId all) m
    let fls := sourceFlags kind is.length
    have a1 : Apart' h.all fcs := flagCols_apart fun c hc => List.mem_append_left _ hc
    have a2 : ∀ i ∈ is, i.2.all (·.type.sql?.isSome) = true ∧ Apart' i.2 fcs := fun i hi =>
      ⟨List.all_eq_true.2 (h5 i hi).1, flagCols_apart fun c hc => List.mem_append_right _ (List.mem_flatMap.2 ⟨i, hi, hc⟩)⟩
    have lf : fcs.length = m := by simp [fcs, flagCols]
    have ln : is.length = fls.length := by simp only [fls, sourceFlags]; split <;> simp
    have lm : ∀ fl ∈ fls, fcs.length = fl.length := fun fl hf => by
      rw [lf]; simp only [fls, sourceFlags, m] at hf ⊢
      split at hf <;> rename_i e <;> obtain ⟨_, -, rfl⟩ := List.mem_map.1 hf <;> simp [e]
    obtain ⟨g, hg, hrows⟩ : ∃ g, FlagAgg (meaning D w node) (sourceFn kind) g ∧ ∀ vss : List (List (List Value)), vss.length = is.length → ∀ ds : List (List Value),
        SetRows kind vss ds ↔ ds.Nodup ∧ ∀ k, k ∈ ds ↔ k ∈ (withFlags vss fls).map (·.1) ∧ Kept' g m (withFlags vss fls) k := by
      rcases hk with rfl | rfl
      · refine ⟨_, or_flags hl, fun vss hv ds => ?_⟩
        have hn : vss ≠ [] := by rintro rfl; exact h1 (List.length_eq_zero_iff.1 hv.symm)
        simp only [fls, m, ← hv, ↓reduceIte, intersect_rows hn]
        obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hn
        simp only [SetRows, List.forall_mem_cons]
      · refine ⟨_, and_flags hl, fun vss hv ds => ?_⟩
        have hn : vss ≠ [] := by rintro rfl; exact h1 (List.length_eq_zero_iff.1 hv.symm)
        obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hn
        simp only [fls, m, ← hv, List.length_cons, show ("EXCEPT_DISTINCT" = "INTERSECT_DISTINCT") = False from by simp, ↓reduceIte, except_rows, SetRows]
    obtain ⟨u1, u2, u3⟩ := all_flagged (M := meaning D w node) (x := x) (o := o) ln a2 lm
    have ho : (⟨h.all ++ fcs, false, []⟩ : Head).ids = (h.all ++ fcs).map (·.id) := by
      simp only [Head.ids, Head.cols, a1.kept (List.all_eq_true.2 h4)]
    obtain ⟨G1, G2, G3⟩ := grouped_ev (x := x) (o := o) hg h2 (List.all_eq_true.2 h4) (distinct_nodup.1 h3) a1
      (U := .setOp ⟨h.all ++ fcs, false, []⟩ "UNION_ALL" (is.zipWith (flagged fcs) fls))
      (P := fun ps => ∃ vss, Rowsets (meaning D w node) x o is vss ∧ ps = withFlags vss fls)
      (by
        rintro _ ⟨vss, hv, rfl⟩ p hp
        obtain ⟨j, vs, h6, h7, h8⟩ := mem_tagged.1 hp
        exact ⟨rowsets_width (n := h.all.length) (fun i hi => ⟨(a2 i hi).1, (h5 i hi).2⟩) hv vs (List.mem_of_getElem? h6) _ h8, (lm _ (List.mem_of_getElem? h7)).symm⟩)
      (by
        intro l hv
        obtain ⟨vs, h6, h7⟩ := unionAll_ok hv
        · obtain ⟨vss, h8, h9⟩ := u1 _ h6
          have h10 := h7.trans (h9.map _)
          rw [ho, List.map_map] at h10
          obtain ⟨qs, h11, rfl⟩ := perm_map h10
          exact ⟨_, qs, ⟨vss, h8, rfl⟩, h11, rfl⟩)
      (by
        rintro _ ⟨vss, hv, rfl⟩
        have := Scan.Ev.unionAll (h := ⟨h.all ++ fcs, false, []⟩) (u2 vss hv) (.refl _)
        rwa [ho, List.map_map] at this)
    have goal : Scan.Ev (meaning D w node) x o (.setOp h kind is) res ↔ Scan.Ev (meaning D w node) x o (bySource h (sourceFn kind) fcs is fls) res := by
      cases res with
      | ok l =>
        rw [setRows_ok hk]
        constructor
        · rintro ⟨vss, ds, h6, h7, rfl⟩
          have h8 := (hrows vss (Each.length h6).symm ds).1 h7
          exact G2 _ ds ⟨vss, h6, rfl⟩ h8.1 (by rw [lf]; exact h8.2)
        · intro hv
          obtain ⟨_, ds, ⟨vss, h6, rfl⟩, h7, h8, rfl⟩ := G1 _ hv
          exact ⟨vss, ds, h6, (hrows vss (Each.length h6).symm ds).2 ⟨h7, by rw [← lf]; exact h8⟩, rfl⟩
      | error e =>
        have one : ∀ (h' : Head) k' is', Scan.Ev (meaning D w node) x o (.setOp h' k' is') (.error e) ↔ Inputs.Ev (meaning D w node) x o is' (.error e) :=
          fun h' k' is' => ⟨fun hv => (by
            cases hv with
            | unionErr h => exact h
            | input hm _ => cases hm), .unionErr⟩
        exact (one ..).trans ((u3 e).symm.trans ((one ..).symm.trans (G3 e).symm))
    exact goal
  next => exact .rfl

theorem plainSet_head (E : List Extern) (h : Head) (kind : String) (is : List (Scan × List Col)) : (plainSet E h kind is).head = h := by
  unfold plainSet; split <;> rfl

end Flowtract.GoogleSql.Tree
