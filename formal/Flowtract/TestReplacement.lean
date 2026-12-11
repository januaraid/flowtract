import Flowtract.Core.Outcome

/-!
# Flowtract.TestReplacement — when an existing test may be omitted (REQ-27, 信頼境界)

A test checks a property `T` of an actual execution. It may be replaced by a proof only
if (1) the stated postcondition implies `T` on admissible inputs, (2) the proof covers
the relevant guarantee (success too, if the test also fails on run errors), and (3) the
actual input is admissible, i.e. the assumptions were confirmed on the same snapshot.
Replacement is a separate decision from the proof gate.
-/

namespace Flowtract

variable {I S : Type}

/-- The stated contract implies the test property. -/
def ImpliesTest (c : Contract I S) (T : I → S → Prop) : Prop :=
  ∀ i s, c.admissible i → c.post i s → T i s

/-- A test "passes" on an outcome only if the run succeeded and `T` holds.

意味: テストが、ある入力に対する一つの実行結果について「合格する」ということ。実行が成功し、
かつその出力がテストの確かめる性質 `T` を満たすときだけ合格で、実行が失敗した場合や終わらない
場合は合格ではない。

例: sales_daily の計算が成功し、出力の order_id に NULL がなければ、not_null テストは合格。
計算が失敗したなら合格ではない。 -/
def TestPasses (T : I → S → Prop) (i : I) : Outcome S → Prop
  | .success s => T i s
  | _ => False

/-- Soundness of replacement for tests that only inspect successful outputs. -/
theorem replacement_sound_partial {run : Semantics I S} {c : Contract I S}
    {T : I → S → Prop} (hp : PartialCorrect run c) (hi : ImpliesTest c T)
    (i : I) (hadm : c.admissible i) (s : S) (hr : run i (.success s)) : T i s :=
  hi i s hadm (hp i s hadm hr)

/-- Soundness of replacement for tests that also fail when the run fails: needs the
success guarantee as well. -/
theorem replacement_sound_total {run : Semantics I S} {c : Contract I S}
    {T : I → S → Prop} (hp : PartialCorrect run c) (ht : TotalSuccess run c)
    (hi : ImpliesTest c T) (i : I) (hadm : c.admissible i) :
    ∀ o, run i o → TestPasses T i o := by
  intro o ho
  obtain ⟨s, rfl⟩ := (ht i hadm).2 o ho
  exact hi i s hadm (hp i s hadm ho)

/-! ### Negative examples -/

/-- Proof under assumption `i > 0`; actual data violates it; test catches a bug that the
proof does not cover. Hence unconfirmed assumptions forbid replacement. -/
example :
    let c : Contract Nat Nat := ⟨fun i => i > 0, fun i s => s = i, false⟩
    let run : Semantics Nat Nat := fun i o => o = .success (if i = 0 then 7 else i)
    let T : Nat → Nat → Prop := fun i s => s = i
    PartialCorrect run c ∧ ImpliesTest c T ∧ ¬ TestPasses T 0 (.success 7) := by
  refine ⟨?_, fun _ _ _ h => h, fun h => by cases h⟩
  intro i s hi hr
  simp only at hi hr
  cases hr
  simp [Nat.ne_of_gt hi]

/-- A proved postcondition that does not imply the test property does not replace it. -/
example : ¬ ImpliesTest (⟨fun _ => True, fun _ s => s ≥ 0, false⟩ : Contract Nat Nat)
    (fun i s => s = i) := by
  intro h
  have := h 0 1 trivial (Nat.zero_le _)
  cases this

end Flowtract
