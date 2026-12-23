import Principles.Decision.Rules

/-!
# Principles.Decision.Table — the table of rules covers the principles as they are written

Checked by the kernel on the list itself: adding a condition to a principle without giving it a
row in `Principles.Decision.rows` breaks the build here. That the beginning of the text quoted in a
row is that of its condition is compared by `scripts/Audit.lean`: the kernel is slow on it.
-/

namespace Principles.Decision

open Principles

/-! ## Nothing is forgotten -/

/-- 題名: 判断原則のどの条件にも、判断への当てはめ方が 1 つずつ書かれている -/
theorem every_condition_is_classified :
    (rows.map fun r => (r.principle, r.number)) =
      requirements.flatMap fun p => (List.range p.conditions.length).map fun k => (p.id, k + 1) := by
  decide +kernel

/-- 題名: 規則で当てはめると書いた条件にだけ規則があり、ほかの条件には理由か命題がある -/
theorem rows_have_what_they_say :
    ∀ r ∈ rows, (r.use = .byFacts ↔ r.rules ≠ []) ∧
      (r.use = .judged ∨ r.use = .notWorth → r.why ≠ "") ∧
      (r.use = .fixed → ∃ p ∈ requirements, p.id = r.principle ∧
        ∃ c, p.conditions[r.number - 1]? = some c ∧ c.statements ≠ []) := by
  decide +kernel

/-- 題名: 規則の名前は、どれも違う -/
theorem rule_keys_differ : (rules.map (·.key)).Nodup := by decide +kernel

/-- 題名: どの質問も、いずれかの規則が使う -/
theorem every_question_is_used :
    ∀ q ∈ Question.all, ∃ r ∈ rules, q ∈ r.applies.questions := by decide +kernel

end Principles.Decision
