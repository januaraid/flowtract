import Flowtract.GoogleSql.Core.Tables
import Flowtract.GoogleSql.Core.Paths

/-!
# What is lost when a view is put in the place of its name

`Views.plan` is the definition the meaning of a pipeline rests on: every view a query reads stands in the place of its
name. As a program it gives up what the views share. Shown for the function of the product: with `n` views, each of
which reads the one below twice, the query that comes out reads `2 ^ n` tables, although the views as written name `2 n`
of them and there is a single input table. So whatever goes through its result takes that long, and no bound in the
size of what is written holds for it. In the memory the result can be smaller than its size, because equal parts are
one object there; a function that goes through it does not see that.
-/

namespace OnFlowtract.Unfolded
open Flowtract.GoogleSql.Core

/-- The query of the view `n`: the input table, or the view below twice. -/
def query (name : Nat → String) : Nat → Rel
  | 0 => .scan "input"
  | n + 1 => .union (.scan (name n)) (.scan (name n))

/-- The views 0, …, n - 1 as the checks after the conversion keep them: the latest first, each with the views it reads in place. -/
def views (name : Nat → String) : Nat → Views
  | 0 => []
  | n + 1 => (name n, (views name n).plan (query name n)) :: views name n

/-- What is written: two names for each view. -/
theorem written (name : Nat → String) (n : Nat) : (query name n).tables.length ≤ 2 := by
  cases n <;> simp [query, Rel.tables]

/-- **The query with its views in place doubles with every view.** -/
theorem doubles (name : Nat → String) : ∀ n, ((views name n).plan (query name n)).tables.length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    have h : (views name (n + 1)).lookup (name n) = some ((views name n).plan (query name n)) := by simp [views]
    have := doubles name n
    generalize (views name n).plan (query name n) = p at this h
    show ((((views name (n + 1)).lookup (name n)).getD _).union (((views name (n + 1)).lookup (name n)).getD _)).tables.length = _
    rw [h, Option.getD_some, Rel.tables, List.length_append, this, Nat.pow_succ, Nat.mul_two]

/-- The only table read in the end. -/
theorem one_table (name : Nat → String) : ∀ n, ∀ t ∈ ((views name n).plan (query name n)).tables, t = "input"
  | 0, t, h => List.mem_singleton.1 h
  | n + 1, t, ht => by
    have h : (views name (n + 1)).lookup (name n) = some ((views name n).plan (query name n)) := by simp [views]
    have ih := one_table name n t
    generalize (views name n).plan (query name n) = p at ih h
    change t ∈ ((((views name (n + 1)).lookup (name n)).getD _).union (((views name (n + 1)).lookup (name n)).getD _)).tables at ht
    rw [h, Option.getD_some, Rel.tables, List.mem_append, or_self] at ht
    exact ih ht

end OnFlowtract.Unfolded
