import Flowtract.Verify.ProductRun
import Flowtract.AxiomWalk

/-!
# Flowtract.Verify.Axioms — the list of the axioms a theorem rests on has no gap

The verdict asks that the recorded axioms of a theorem are the permitted ones (`TheoremFact.clean`). The record is made by `axiomsFrom` (`Flowtract/AxiomWalk.lean`): it follows what a declaration
refers to until nothing new is found. The verifier runs it as it is and hands it one thing, `look`: whether a constant of the environment is an axiom, and which constants
it refers to. That this answer is the kernel's environment stays trusted; that nothing is lost between it and the verdict is proved.

A name the environment does not know gives no list at all. It is never passed over: what it refers to would be missing.
-/

namespace Flowtract.Verify

/-- 意味: 定理についての事実 `f` の公理の一覧が、環境 `g` の答えから `axiomsFrom` の作ったものであること。検証器は、カーネルが受理した定理の一覧を、このとおりに作る。 -/
def Recorded (g : Lean.Name → Option Constant) (f : TheoremFact) : Prop :=
  ∃ look steps known l known', Within look g ∧ Within (answers known) g ∧ axiomsFrom look steps f.name known = some (l, known') ∧ f.axioms = some l

/-- **Exit code 0 rests on theorems that reach no other axiom.**

題名: 検証が成立したなら、どの命題にも、今回の目標の証明として受理され、参照をどうたどっても、propext・Classical.choice・Quot.sound のほかの公理に届かない定理がある

述べていないこと: 環境の答えが、カーネルの受理した宣言のとおりであることと、検証器が、できた一覧をそのまま事実に書くこと（仮定 `recorded`）。

変数:
* `i` — 検証の入力
* `L` — ライブラリ
* `g` — カーネルが確かめた環境の、定数の全部
* `p` — 検証が判定する命題
* `used` — 証明が使う前提
* `en` — 証拠と事実の組
* `f` — その事実
* `a`、`c` — 定理から届く定数と、環境にあるその内容 -/
theorem established_reaches {i : Input} {L : Project} (h : Cli.exitCode (outcomeWith i L) = 0) {g : Lean.Name → Option Constant}
    (recorded : ∀ en ∈ entries i, ∀ f, en.fact = some f → f.proof.replayed = .yes → Recorded g f.proof) :
    ∀ p ∈ i.spec.propositions, ∃ used, ∃ en ∈ entries i, en.goal = some (genGoal i.spec i.impl.version p used) ∧ en.proofAccepted = true ∧
      ∃ f, en.fact = some f ∧ ∀ a, Reaches g f.proof.name a → ∃ c, g a = some c ∧ (c.1 = true → a ∈ allowedAxioms) := by
  intro p hp
  obtain ⟨used, en, hen, hg, hacc, f, hf, l, hl, hall⟩ := established_axioms i L h p hp
  refine ⟨used, en, hen, hg, hacc, f, hf, fun a ha => ?_⟩
  have hy : f.proof.replayed = .yes := by
    unfold Entry.proofAccepted at hacc
    rw [hf] at hacc
    split at hacc <;> simp_all [TheoremFact.accepted]
  obtain ⟨look, steps, known, l', known', hw, hk, hx, e⟩ := recorded en hen f hf hy
  cases hl.symm.trans e
  obtain ⟨h1, h2, -⟩ := axiomsFrom_exact hx hw hk
  obtain ⟨c, hc⟩ := h2 a ha
  exact ⟨c, hc, fun hc' => hall a ((h1 a).2 ⟨ha, c, hc, hc'⟩)⟩

end Flowtract.Verify
