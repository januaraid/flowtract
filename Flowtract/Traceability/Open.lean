import Flowtract.Traceability

/-!
# Flowtract.Traceability.Open — the conditions without a formal proposition

A condition without a proposition is confirmed by other means. The theorem is about the
requirements as they are written: with such a condition that gives no reason, or no thing to
confirm and no way to confirm it, this file does not compile.
-/

namespace Flowtract.Traceability

/-- 題名: 形式命題の無い条件にはどれも、形式化していない理由と、代わりに何をどう確かめるかが書かれている

Every condition without a proposition says why it has none, and names at least one thing to
confirm with a way to do it. That the reason is right and the way sufficient is judged by people.

変数:
* `r` — 要件
* `c` — その条件
* `k` — その条件の、確かめることと確かめ方の組 -/
theorem open_conditions_explained :
    ∀ r ∈ requirements, ∀ c ∈ r.guarantees, c.statements = [] →
      c.description.notFormal ≠ [] ∧ c.description.confirm ≠ [] ∧
        ∀ k ∈ c.description.confirm, k.what ≠ "" ∧ k.how ≠ "" := by
  decide +kernel

end Flowtract.Traceability
