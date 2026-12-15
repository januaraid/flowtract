import ExampleJudgement.Shop

/-!
# ExampleJudgement.Carried — verdicts carried by a proof, and computed verdicts confirmed by the kernel

Research prototype of E5-A.

* `exampleGoal` — the proposition Flowtract would generate for one system, one example,
  one candidate result and one verdict. An author (an external AI) proves it; the Lean
  kernel checks the proof. This works where nothing can be computed: here, for systems
  without a bag bound, where the computed verdict is `undetermined`.
* `carried` — the proved verdicts of this study. An entry cannot exist without its proof,
  and it is attached to its system, example and candidate result by their positions in the
  lists the output is computed from: the type of the proof names the terms at these
  positions.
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

/-- **A verdict with its proof, attached by position.** The entry names a system, an
example and a candidate result by their positions in `systems`, in `examples` and in the
claims of that example, and the type of `proof` is the generated proposition for exactly
the terms at these positions. A proof of the proposition of another system, example or
candidate result does not have this type, so it cannot be put here; no identifier text
takes part in the attachment. -/
structure Carried where
  si : Nat
  ei : Nat
  ci : Nat
  hs : si < systems.length := by decide
  he : ei < examples.length := by decide
  hc : ci < examples[ei].claims.length := by decide
  verdict : Verdict
  theoremName : String
  proof : exampleGoal systems[si] examples[ei] examples[ei].claims[ci].claim verdict

/-- The candidate result the entry is about. -/
def Carried.claim (k : Carried) : Claim :=
  have := k.he
  have := k.hc
  examples[k.ei].claims[k.ci].claim

def carried : List Carried :=
  [ { si := 3, ei := 1, ci := 0, verdict := .forbidden
      theoremName := "ExampleJudgement.Shop.zeroAmount_forbidden"
      proof := zeroAmount_forbidden },
    { si := 4, ei := 0, ci := 0, verdict := .required
      theoremName := "ExampleJudgement.Shop.positiveAmount_required"
      proof := positiveAmount_required },
    { si := 4, ei := 8, ci := 0, verdict := .optional
      theoremName := "ExampleJudgement.Shop.emptyInput_empty_optional"
      proof := emptyInput_empty_optional } ]

/-- The proved verdict for the system, the example and the candidate result at these
positions, if there is one. -/
def carriedAt (si ei ci : Nat) : Option Carried :=
  carried.find? fun k => k.si == si && k.ei == ei && k.ci == ci

/-! ## A row with more values than the value model is outside the premises -/

/-- An input whose only row of orders has a fifth value. -/
def longRowDb : Database :=
  Example.db { id := "long-row", title := "", inputs := orders [[i 1, i 10, i 500, b false, i 7]],
               claims := [] }

/-- The input is outside the premises of every system of this study without assumptions
(`Premises` asks for exactly the width of the value model). -/
theorem longRow_outOfPremises : ¬ Premises decl [] longRowDb :=
  fun h => absurd ((premB_iff decl [] longRowDb).2 h) (by decide)

/-- The same input satisfies the schema premise of the proof goals, which does not exclude
further values: the two notions differ exactly on such rows (`premises_iff_admissible`). -/
theorem longRow_admissible : Admissible Shop.Goals.model [] longRowDb := by
  refine ⟨(inputsConform_iff _ _).2 ?_, fun a ha => by cases ha⟩
  rw [← decl_eq_model_inputs]
  have hd : decl = [Shop.inputs[0]] := by decide
  rw [hd]
  intro t ht
  cases List.mem_singleton.1 ht
  refine ⟨[[i 1, i 10, i 500, b false, i 7]], by decide, fun r hr => ?_⟩
  cases List.mem_singleton.1 hr
  have h4 : Row.HasSchema [i 1, i 10, i 500, b false] (Shop.inputs[0]).modelSchema :=
    rowHasSchemaB_sound (by decide)
  intro j ty hj
  obtain ⟨v, hv, hty⟩ := h4 j ty hj
  refine ⟨v, ?_, hty⟩
  have hlt : j < [i 1, i 10, i 500, b false].length := (List.getElem?_eq_some_iff.1 hv).1
  have : ([i 1, i 10, i 500, b false] ++ [i 7])[j]? = [i 1, i 10, i 500, b false][j]? :=
    List.getElem?_append_left hlt
  exact this ▸ hv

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
