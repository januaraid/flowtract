import Principles.Index

/-!
# Principles.Structure — what is checked about this list of principles itself

A condition without a proposition is judged by people, so it has to say what to look at. The
theorem is about the list as it is written: with a condition that has neither a proposition
nor a criterion and a way to check it, this file does not compile.
-/

namespace Principles

open Flowtract

/-- 題名: 命題の無い判断原則の条件には、判断の基準と確かめ方が、どちらも空でなく書かれている

Every condition without a proposition names at least one thing to look at, and for each of them
neither the criterion nor the way to check it is empty.

変数:
* `r` — 判断原則
* `c` — その条件。例: 「止めるときにも、進めるときと同じだけの根拠を示す」
* `k` — その条件の、基準と確かめ方の組 -/
theorem open_conditions_say_how_to_check :
    ∀ r ∈ requirements, ∀ c ∈ r.conditions, c.statements = [] →
      c.description.confirm ≠ [] ∧
        ∀ k ∈ c.description.confirm, k.what ≠ "" ∧ k.how ≠ "" := by
  decide +kernel

/-- 題名: 実装者が加えた条件の概要には、オーナーの決定ではないことが必ず書かれている

The summary of every condition the implementer added says that it is not a decision of the
owner, and nothing else.

変数:
* `r` — 判断原則
* `c` — 実装者が加えた条件 -/
theorem added_conditions_say_so :
    ∀ r ∈ requirements, ∀ c ∈ r.added,
      c.description.summary = [.paragraph addedNote] := by
  -- compared as literals: deciding equality of the texts character by character is slow
  have h : requirements.map (fun r => r.added.map (·.description.summary)) =
      requirements.map (fun r => r.added.map fun _ => [.paragraph addedNote]) := rfl
  exact fun r hr => List.map_inj_left.1 (List.map_inj_left.1 h r hr)

end Principles
