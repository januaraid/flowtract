import ExampleJudgement.Shop

/-!
# ExampleJudgement.Carried — verdicts carried by a proof, and computed verdicts confirmed by the kernel

Research prototype of E5-A.

* `exampleGoal` — the proposition Flowtract would generate for one system, one example,
  one candidate result and one verdict. An author (an external AI) proves it; the Lean
  kernel checks the proof. This works where nothing can be computed: here, for systems
  without a bag bound, where the computed verdict is `undetermined`.
* `carried` — the proved verdicts of this study. An entry cannot exist without its proof.
* At the end: computed verdicts stated as equations and proved by `decide`, that is, by
  evaluation inside the kernel. This shows that a computed verdict need not rest on
  compiled code.
-/

namespace ExampleJudgement.Shop

open Flowtract Flowtract.Sql Flowtract.Verify ExampleJudgement

/-- **The proposition to prove for a verdict.** -/
def exampleGoal (s : Sys) (ex : Example) (c : Claim) (v : Verdict) : Prop :=
  v.Holds (Premises s.kit.decl (s.kit.asms.map (·.a)) ex.db)
    (Allowed (s.kit.stmts.map (·.rd)) ex.db) c.holds

/-- The computed verdict proves the generated proposition (`judge_sound`, restated). -/
theorem exampleGoal_of_judge (s : Sys) (ex : Example) (c : Claim) :
    exampleGoal s ex c (judge s.kit ex.db ex.offered c).1 :=
  judge_sound s.kit ex.db ex.offered c

def sysR01Only : Sys := systems[3]
def sysLowerOnly : Sys := systems[4]
def exPositive : Example := examples[0]
def exZero : Example := examples[1]
def exEmpty : Example := examples[8]

/-- "R-01 only", the order with amount 0: its row in the output is FORBIDDEN. The search
cannot say this (it knows no bound); the proof uses R-01 directly. -/
theorem zeroAmount_forbidden :
    exampleGoal sysR01Only exZero (.contains [i 2, i 10, i 0]) .forbidden := by
  refine ⟨(premB_iff _ _ _).1 (by decide), ⟨[], (allowedB_iff _ _ _).1 (by decide)⟩, ?_⟩
  intro t ht hmem
  obtain ⟨amount, ha, hpos⟩ := (ht Shop.amountsPositive (List.mem_cons_self ..)).2 _ hmem
  have : amount = 0 := by
    simp only [i, Value.int] at ha
    cases ha
    rfl
  omega

/-- "R-01 and R-03" (no upper bound), the order with a positive amount: its row in the
output is REQUIRED. The proof uses R-03 directly. -/
theorem positiveAmount_required :
    exampleGoal sysLowerOnly exPositive (.contains [i 1, i 10, i 500]) .required := by
  refine ⟨(premB_iff _ _ _).1 (by decide),
    ⟨[[i 1, i 10, i 500]], (allowedB_iff _ _ _).1 (by decide)⟩, ?_⟩
  intro t ht
  obtain ⟨input, hin, hle⟩ :=
    (ht Shop.allQualifyingOrders (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
  have hdb : exPositive.db Shop.ordersTable = some [[i 1, i 10, i 500, b false]] := by decide
  rw [hdb] at hin
  cases hin
  have h1 := hle [i 1, i 10, i 500]
  have h2 : (Shop.expectedRows [[i 1, i 10, i 500, b false]]).count [i 1, i 10, i 500] = 1 := by
    decide
  exact List.count_pos_iff.1 (by omega)

/-- "R-01 and R-03", the empty input: an empty output is OPTIONAL — the system permits
rows that come from nowhere. Two witnesses, each checked by evaluation. -/
theorem emptyInput_empty_optional :
    exampleGoal sysLowerOnly exEmpty .empty .optional :=
  ⟨(premB_iff _ _ _).1 (by decide),
    ⟨[], (allowedB_iff _ _ _).1 (by decide), rfl⟩,
    ⟨[[i 1, i 10, i 500]], (allowedB_iff _ _ _).1 (by decide), by decide⟩⟩

/-- A verdict with its proof. -/
structure Carried where
  sys : Sys
  ex : Example
  claimId : String
  claim : Claim
  verdict : Verdict
  theoremName : String
  proof : exampleGoal sys ex claim verdict

def carried : List Carried :=
  [ ⟨sysR01Only, exZero, "in-output", _, _, "ExampleJudgement.Shop.zeroAmount_forbidden",
      zeroAmount_forbidden⟩,
    ⟨sysLowerOnly, exPositive, "in-output", _, _, "ExampleJudgement.Shop.positiveAmount_required",
      positiveAmount_required⟩,
    ⟨sysLowerOnly, exEmpty, "empty", _, _, "ExampleJudgement.Shop.emptyInput_empty_optional",
      emptyInput_empty_optional⟩ ]

/-! ## Computed verdicts, confirmed by evaluation in the kernel -/

def sysFull : Sys := systems[0]
def sysNecessary : Sys := systems[1]
def sysContradictory : Sys := systems[2]
def exSmall : Example := examples[9]
def exMixed : Example := examples[10]

theorem kernel_full_positive_required :
    (judge sysFull.kit exPositive.db [] (.contains [i 1, i 10, i 500])).1 = .required := by decide

theorem kernel_necessary_positive_optional :
    (judge sysNecessary.kit exPositive.db [] (.contains [i 1, i 10, i 500])).1 = .optional := by
  decide

theorem kernel_contradictory_small_unsatisfiable :
    (judge sysContradictory.kit exSmall.db [] (.contains [i 9, i 10, i 50])).1 = .unsatisfiable := by
  decide

theorem kernel_full_mixed_exactly_required :
    (judge sysFull.kit exMixed.db []
      (.exactly [[i 11, i 10, i 500], [i 15, i 12, i 120]])).1 = .required := by decide

theorem kernel_full_mixed_cancelled_forbidden :
    (judge sysFull.kit exMixed.db [] (.contains [i 12, i 10, i 500])).1 = .forbidden := by decide

end ExampleJudgement.Shop
