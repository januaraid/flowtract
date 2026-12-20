import Principles.Index
import Flowtract.Traceability.Open

/-!
# Principles.Structure — what is checked about this list of principles itself

A condition without a proposition is judged by people, so it has to say what to look at. The
first theorem is about the list as it is written: with a condition that has neither a proposition
nor a criterion and a way to check it, this file does not compile. The other two say the same of
the requirements of the product; they use the theorem of the product.
-/

namespace Principles

/-- 題名: 命題の無い判断原則の条件には、判断の基準と確かめ方が、どちらも空でなく書かれている

Every condition without a proposition names at least one thing to look at, and for each of them
neither the criterion nor the way to check it is empty.

変数:
* `r` — 判断原則
* `c` — その条件。例: 「作業を止めるときにも、それに見合う根拠を示す」
* `k` — その条件の、基準と確かめ方の組 -/
theorem open_conditions_say_how_to_check :
    ∀ r ∈ requirements, ∀ c ∈ r.conditions, c.statements = [] →
      c.description.confirm ≠ [] ∧
        ∀ k ∈ c.description.confirm, k.what ≠ "" ∧ k.how ≠ "" := by
  decide +kernel

/-- 題名: 製品の要件の、形式命題の無い条件にはどれも、形式化していない理由が書かれている

変数:
* `r` — 製品の要件
* `c` — その条件 -/
theorem product_open_conditions_give_reason :
    ∀ r ∈ Flowtract.Traceability.requirements, ∀ c ∈ r.guarantees, c.statements = [] →
      c.description.notFormal ≠ [] :=
  fun r hr c hc h => (Flowtract.Traceability.open_conditions_explained r hr c hc h).1

/-- 題名: 製品の要件の、形式命題の無い条件にはどれも、代わりに確かめることと確かめ方が、どちらも空でなく書かれている

変数:
* `r` — 製品の要件
* `c` — その条件
* `k` — その条件の、確かめることと確かめ方の組 -/
theorem product_open_conditions_say_how_to_check :
    ∀ r ∈ Flowtract.Traceability.requirements, ∀ c ∈ r.guarantees, c.statements = [] →
      c.description.confirm ≠ [] ∧
        ∀ k ∈ c.description.confirm, k.what ≠ "" ∧ k.how ≠ "" :=
  fun r hr c hc h => (Flowtract.Traceability.open_conditions_explained r hr c hc h).2

end Principles
