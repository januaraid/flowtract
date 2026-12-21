import Flowtract.Verify

/-!
# ExampleJudgement.Core — verdicts about a concrete example, and two computable judgements

Research prototype of E5-A. Not part of the formal specification of Flowtract.

For one concrete input, a specification determines a set of permitted output tables
(`A : Table → Prop`), and a candidate result is a property of an output table
(`C : Table → Prop`). `P` says that the input satisfies the stated premises. A verdict
is one of six classes; each of the first five has a logical ground of its own
(`Verdict.Holds`), the five grounds exclude each other (`Verdict.holds_unique`) and one of
them always holds (`Verdict.holds_exists`, classical). The sixth, `undetermined`, claims
nothing.

Two computable judgements, each proved sound once:

* `judgeBounded` — when every permitted output is, as a bag, inside a known finite bag
  (`upper`) and both the specification and the candidate result do not observe the order
  of rows: all sub-bags of `upper` are enumerated; the verdict is complete (never
  `undetermined`).
* `judgeSearch` — without such a bound: a given finite pool of tables is searched for two
  witnesses; the only verdicts are `optional` (two witnesses found) and `undetermined`.
  Not finding a witness is never reported as anything else.
-/

namespace ExampleJudgement

open Flowtract Flowtract.GoogleSql

/-- The verdict classes. -/
inductive Verdict where
  /-- Some output is permitted, and every permitted output has the candidate result. -/
  | required
  /-- Some output is permitted, and no permitted output has the candidate result. -/
  | forbidden
  /-- A permitted output with the candidate result exists, and one without it. -/
  | optional
  /-- The premises hold and no output at all is permitted (a specification that
  contradicts itself on this input). -/
  | unsatisfiable
  /-- The input does not satisfy the stated premises. -/
  | outOfPremises
  /-- Nothing is claimed. -/
  | undetermined
  deriving DecidableEq, Repr

/-- **The logical ground of every verdict.** -/
def Verdict.Holds (P : Prop) (A C : Table → Prop) : Verdict → Prop
  | .outOfPremises => ¬ P
  | .unsatisfiable => P ∧ ¬ ∃ t, A t
  | .required => P ∧ (∃ t, A t) ∧ ∀ t, A t → C t
  | .forbidden => P ∧ (∃ t, A t) ∧ ∀ t, A t → ¬ C t
  | .optional => P ∧ (∃ t, A t ∧ C t) ∧ ∃ t, A t ∧ ¬ C t
  | .undetermined => True

/-- **At most one verdict other than `undetermined` holds.** In particular `required` and
`forbidden` never hold together: both require that some output is permitted. -/
theorem Verdict.holds_unique {P : Prop} {A C : Table → Prop} {v w : Verdict}
    (hv : v ≠ .undetermined) (hw : w ≠ .undetermined)
    (h1 : v.Holds P A C) (h2 : w.Holds P A C) : v = w := by
  cases v <;> cases w <;> simp only [Verdict.Holds] at h1 h2 <;>
    first
      | rfl
      | exact absurd rfl hv
      | exact absurd rfl hw
      | (exfalso
         first
           | exact h1 h2.1
           | exact h2 h1.1
           | exact h1.2 h2.2.1
           | exact h2.2 h1.2.1
           | (obtain ⟨_, ⟨t, ht⟩, h⟩ := h1; first
               | exact h2.2.2 t ht (h t ht)
               | exact h t ht (h2.2.2 t ht)
               | (obtain ⟨_, _, u, hu, hnc⟩ := h2; exact hnc (h u hu))
               | (obtain ⟨_, ⟨u, hu, hc⟩, _⟩ := h2; exact h u hu hc))
           | (obtain ⟨_, ⟨t, ht⟩, h⟩ := h2; first
               | (obtain ⟨_, _, u, hu, hnc⟩ := h1; exact hnc (h u hu))
               | (obtain ⟨_, ⟨u, hu, hc⟩, _⟩ := h1; exact h u hu hc))
           | (obtain ⟨_, ⟨t, ht, _⟩, _⟩ := h1; exact h2.2 ⟨t, ht⟩)
           | (obtain ⟨_, ⟨t, ht, _⟩, _⟩ := h2; exact h1.2 ⟨t, ht⟩))

/-- **Some verdict other than `undetermined` always holds** (classically; this is not a
decision procedure). -/
theorem Verdict.holds_exists (P : Prop) (A C : Table → Prop) :
    ∃ v : Verdict, v ≠ .undetermined ∧ v.Holds P A C := by
  classical
  by_cases hP : P
  · by_cases hA : ∃ t, A t
    · by_cases hr : ∀ t, A t → C t
      · exact ⟨.required, by decide, hP, hA, hr⟩
      · by_cases hf : ∀ t, A t → ¬ C t
        · exact ⟨.forbidden, by decide, hP, hA, hf⟩
        · refine ⟨.optional, by decide, hP, ?_, ?_⟩
          · exact Classical.byContradiction fun h =>
              hf fun t ht hc => h ⟨t, ht, hc⟩
          · exact Classical.byContradiction fun h =>
              hr fun t ht => Classical.byContradiction fun hc => h ⟨t, ht, hc⟩
    · exact ⟨.unsatisfiable, by decide, hP, hA⟩
  · exact ⟨.outOfPremises, by decide, hP⟩

/-! ## Sub-bags of a finite bag -/

/-- All sublists of a list. -/
def subs {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => subs l ++ (subs l).map (a :: ·)

theorem mem_subs {α : Type} : ∀ {s l : List α}, s.Sublist l → s ∈ subs l
  | _, _, .slnil => by simp [subs]
  | _, _, .cons a h => by
    simp only [subs, List.mem_append]
    exact Or.inl (mem_subs h)
  | _, _, .cons_cons a h => by
    simp only [subs, List.mem_append, List.mem_map]
    exact Or.inr ⟨_, mem_subs h, rfl⟩

/-- A list whose every element occurs at most as often as in `u` is a permutation of a
sublist of `u`. -/
theorem exists_sublist_perm {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (u t : List α), (∀ a, t.count a ≤ u.count a) → ∃ s : List α, s.Sublist u ∧ s.Perm t
  | [], t, h => by
    have ht : t = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by
      have h1 := h a
      have h2 := List.count_pos_iff.2 ha
      simp at h1
      omega
    subst ht
    exact ⟨[], .slnil, .refl _⟩
  | b :: u, t, h => by
    by_cases hb : b ∈ t
    · have h' : ∀ a, (t.erase b).count a ≤ u.count a := fun a => by
        have h1 := h a
        rw [List.count_erase, List.count_cons] at *
        have hpos := List.count_pos_iff.2 hb
        by_cases hab : a = b
        · subst hab; simp at h1 ⊢; omega
        · have : (b == a) = false := by simpa using fun h => hab h.symm
          have : (a == b) = false := by simpa using hab
          simp_all
      obtain ⟨s, hs, hp⟩ := exists_sublist_perm u (t.erase b) h'
      exact ⟨b :: s, hs.cons_cons b, (hp.cons b).trans (List.perm_cons_erase hb).symm⟩
    · have h' : ∀ a, t.count a ≤ u.count a := fun a => by
        have h1 := h a
        by_cases hab : a = b
        · subst hab
          have : t.count a = 0 := List.count_eq_zero.2 hb
          omega
        · rw [List.count_cons_of_ne (fun h => hab h.symm)] at h1
          exact h1
      obtain ⟨s, hs, hp⟩ := exists_sublist_perm u t h'
      exact ⟨s, hs.cons b, hp⟩

/-! ## The complete judgement under a bag bound -/

/-- The verdict computed by enumerating every sub-bag of `upper`. -/
def judgeBounded (prem : Bool) (allowed claim : Table → Bool) (upper : Table) : Verdict :=
  if !prem then .outOfPremises
  else
    let cands := (subs upper).filter allowed
    if cands.isEmpty then .unsatisfiable
    else if cands.all claim then .required
    else if cands.all (fun t => !claim t) then .forbidden
    else .optional

/-- **The verdict of `judgeBounded` holds, and it is never `undetermined`.** Hypotheses:
the three Boolean functions decide the premises, the specification and the candidate
result; neither the specification nor the candidate result observes the order of rows;
and every permitted output is, as a bag, inside `upper`. -/
theorem judgeBounded_sound {P : Prop} {A C : Table → Prop} {prem : Bool}
    {allowed claim : Table → Bool} {upper : Table}
    (hprem : prem = true ↔ P) (hA : ∀ t, allowed t = true ↔ A t)
    (hC : ∀ t, claim t = true ↔ C t)
    (hAperm : ∀ t u, t.Perm u → A t → A u) (hCperm : ∀ t u, t.Perm u → C t → C u)
    (hb : ∀ t, A t → ∀ r : Row, t.count r ≤ upper.count r) :
    (judgeBounded prem allowed claim upper).Holds P A C ∧
      judgeBounded prem allowed claim upper ≠ .undetermined := by
  -- every permitted output has a permutation among the candidates
  have hcand : ∀ t, A t → ∃ s ∈ (subs upper).filter allowed, s.Perm t := fun t ht => by
    obtain ⟨s, hs, hp⟩ := exists_sublist_perm upper t (hb t ht)
    exact ⟨s, List.mem_filter.2 ⟨mem_subs hs, (hA s).2 (hAperm t s hp.symm ht)⟩, hp⟩
  have hmem : ∀ s ∈ (subs upper).filter allowed, A s := fun s hs =>
    (hA s).1 (List.mem_filter.1 hs).2
  unfold judgeBounded
  by_cases hp : prem = true
  · have hP : P := hprem.1 hp
    simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases he : ((subs upper).filter allowed).isEmpty = true
    · simp only [he, ↓reduceIte]
      refine ⟨⟨hP, fun ⟨t, ht⟩ => ?_⟩, by decide⟩
      obtain ⟨s, hs, _⟩ := hcand t ht
      rw [List.isEmpty_iff] at he
      rw [he] at hs
      cases hs
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      have hne : ∃ s, s ∈ (subs upper).filter allowed := by
        cases hl : (subs upper).filter allowed with
        | nil => simp [hl] at he
        | cons a l => exact ⟨a, by simp⟩
      obtain ⟨s0, hs0⟩ := hne
      by_cases hall : ((subs upper).filter allowed).all claim = true
      · simp only [hall, ↓reduceIte]
        refine ⟨⟨hP, ⟨s0, hmem s0 hs0⟩, fun t ht => ?_⟩, by decide⟩
        obtain ⟨s, hs, hsp⟩ := hcand t ht
        exact hCperm s t hsp ((hC s).1 (List.all_eq_true.1 hall s hs))
      · simp only [hall, Bool.false_eq_true, ↓reduceIte]
        by_cases hnone : ((subs upper).filter allowed).all (fun t => !claim t) = true
        · simp only [hnone, ↓reduceIte]
          refine ⟨⟨hP, ⟨s0, hmem s0 hs0⟩, fun t ht hc => ?_⟩, by decide⟩
          obtain ⟨s, hs, hsp⟩ := hcand t ht
          have := List.all_eq_true.1 hnone s hs
          have hcs : claim s = true := (hC s).2 (hCperm t s hsp.symm hc)
          simp [hcs] at this
        · simp only [hnone, Bool.false_eq_true, ↓reduceIte]
          refine ⟨⟨hP, ?_, ?_⟩, by decide⟩
          · have : ∃ s, s ∈ (subs upper).filter allowed ∧ claim s = true := by
              simpa [List.all_eq_true, and_assoc] using hnone
            obtain ⟨s, hs, hc⟩ := this
            exact ⟨s, hmem s hs, (hC s).1 hc⟩
          · have : ∃ s, s ∈ (subs upper).filter allowed ∧ claim s = false := by
              simpa [List.all_eq_true, and_assoc] using hall
            obtain ⟨s, hs, hc⟩ := this
            exact ⟨s, hmem s hs, fun h => by simp [(hC s).2 h] at hc⟩
  · have hp' : prem = false := by simpa using hp
    simp only [hp', Bool.not_false, ↓reduceIte]
    exact ⟨fun hP => hp (hprem.2 hP), by decide⟩

/-! ## The search for two witnesses, without a bound -/

/-- The verdict computed by looking for two witnesses in a given pool of tables. -/
def judgeSearch (prem : Bool) (allowed claim : Table → Bool) (pool : List Table) : Verdict :=
  if !prem then .outOfPremises
  else if pool.any (fun t => allowed t && claim t) && pool.any (fun t => allowed t && !claim t)
  then .optional
  else .undetermined

/-- **The verdict of `judgeSearch` holds.** It is `outOfPremises`, `optional` or
`undetermined` and nothing else. -/
theorem judgeSearch_sound {P : Prop} {A C : Table → Prop} {prem : Bool}
    {allowed claim : Table → Bool} {pool : List Table}
    (hprem : prem = true ↔ P) (hA : ∀ t, allowed t = true ↔ A t)
    (hC : ∀ t, claim t = true ↔ C t) :
    (judgeSearch prem allowed claim pool).Holds P A C := by
  unfold judgeSearch
  by_cases hp : prem = true
  · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i h
      simp only [Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨t, _, hat, hct⟩, ⟨u, _, hau, hcu⟩⟩ := h
      exact ⟨hprem.1 hp, ⟨t, (hA t).1 hat, (hC t).1 hct⟩,
        ⟨u, (hA u).1 hau, fun h => by simp [(hC u).2 h] at hcu⟩⟩
    · trivial
  · have hp' : prem = false := by simpa using hp
    simp only [hp', Bool.not_false, ↓reduceIte]
    exact fun hP => hp (hprem.2 hP)

end ExampleJudgement
