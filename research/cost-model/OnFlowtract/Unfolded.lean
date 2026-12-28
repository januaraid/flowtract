import Flowtract.GoogleSql.Core.Tables
import Flowtract.GoogleSql.Core.Paths
import Flowtract.GoogleSql.Core.ViewReads

/-!
# What is lost when a view is put in the place of its name

`Views.plan` is the definition the meaning of a pipeline rests on: every view a query reads stands in the place of its
name. As a program it gives up what the views share. Shown for the function of the product: with `n` views, each of
which reads the one below twice, the query that comes out reads `2 ^ n` tables, although the views as written name `2 n`
of them and there is a single input table. So whatever goes through its result takes that long, and no bound in the
size of what is written holds for it. In the memory the result can be smaller than its size, because equal parts are
one object there; a function that goes through it does not see that.

The product asks `Rel.bases` instead, with the names of each view kept once; `kept_small` bounds what is kept.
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

theorem mem_leaves : ∀ (q : Rel) (m : String → Option (List String)) (x : String), x ∈ q.leaves m → x ∈ q.tables ∨ ∃ n ∈ q.tables, ∃ l, m n = some l ∧ x ∈ l
  | .scan n, m, x, h => by
    change x ∈ (m n).getD [n] at h
    cases e : m n with
    | none => rw [e] at h; exact .inl h
    | some l => rw [e] at h; exact .inr ⟨n, by simp [Rel.tables], l, e, h⟩
  | .values .., _, _, h => by simp [Rel.leaves] at h
  | .filter _ q, m, x, h | .project _ q, m, x, h | .agg _ _ q, m, x, h | .window _ _ _ _ q, m, x, h | .unnest _ _ q, m, x, h | .distinct q, m, x, h
  | .limit _ _ q, m, x, h | .call _ _ _ q, m, x, h | .rowwise _ _ _ _ q, m, x, h | .table _ _ q, m, x, h => mem_leaves q m x h
  | .join _ _ _ _ l r, m, x, h | .union l r, m, x, h | .apply _ _ l r, m, x, h => by
    simp only [Rel.leaves, Rel.tables, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases mem_leaves l m x h with h | ⟨n, hn, h⟩
      · exact .inl (.inl h)
      · exact .inr ⟨n, .inl hn, h⟩
    · rcases mem_leaves r m x h with h | ⟨n, hn, h⟩
      · exact .inl (.inr h)
      · exact .inr ⟨n, .inr hn, h⟩
  | .recur _ l r, m, x, h => by
    simp only [Rel.leaves, Rel.tables, List.mem_append, List.mem_filter] at h ⊢
    rcases h with h | ⟨h, hw⟩
    · rcases mem_leaves l m x h with h | ⟨n, hn, h⟩
      · exact .inl (.inl h)
      · exact .inr ⟨n, .inl hn, h⟩
    · rcases mem_leaves r _ x h with h | ⟨n, hn, l', h, hx⟩
      · exact .inl (.inr ⟨h, hw⟩)
      · by_cases e : n = workName
        · simp [e] at h
        · exact .inr ⟨n, .inr ⟨hn, by simpa using e⟩, l', by simpa [e] using h, hx⟩

/-- **What the product keeps for a view instead** (`Rel.bases`, `Views.RestOn`): no more names than there are, `T`, however many views stand
above one another. The list made on the way, before equal names are dropped, can be longer: one such list for every name the query writes. -/
theorem kept_small {ms : ViewBases} {T : List String} (hm : ∀ n l, ms.lookup n = some l → ∀ x ∈ l, x ∈ T) (q : Rel) (hq : ∀ x ∈ q.tables, x ∈ T) :
    (q.bases ms).length ≤ T.length := by
  refine (nodup_eraseDups _ _ (Nat.le_refl _)).length_le_of_subset fun x hx => ?_
  rcases mem_leaves q _ x (List.mem_eraseDups.1 hx) with h | ⟨n, _, l, h, hx⟩
  · exact hq x h
  · exact hm n l h x hx


end OnFlowtract.Unfolded
