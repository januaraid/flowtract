import Flowtract.GoogleSql.Core.Agg.Basic

/-!
# Flowtract.GoogleSql.Core.Agg.Mods — the modifiers of an aggregate call

`f(DISTINCT x IGNORE NULLS HAVING MAX y ORDER BY k DESC LIMIT n)` applies `f` to a list made of the rows of the group:
the rows with the extreme `y`, in the order of the keys, their values each once, without NULL, the first `n`. The columns
of an argument row are the values, then `y`, then the keys. Rows with equal keys come in any order: the group is shuffled
before.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 集約関数の呼び出しに付く指定。`args` は、関数に渡す引数の列の数。`having` は、`HAVING MAX`（真）か `HAVING MIN`（偽）。引数の行の列は、
関数に渡す引数、`HAVING` の値、`ORDER BY` のキーの順に並ぶ。

例: `ARRAY_AGG(DISTINCT x IGNORE NULLS ORDER BY x DESC LIMIT 3)`。 -/
structure AggMods where
  args : Nat
  distinct : Bool := false
  ignoreNulls : Bool := false
  having : Option Bool := none
  order : List Dir := []
  limit : Option Nat := none
  deriving DecidableEq, Repr

/-- 意味: `HAVING MAX` か `HAVING MIN` で残す行。位置 `i` の値が、NULL でなく、最大（最小）のもの。 -/
def extremal (max : Bool) (i : Nat) (rows : List Row) : List Row :=
  rows.filter fun r => ((r[i]?).getD none).isSome && rows.all fun r' =>
    if max then ((r'[i]?).getD none).le ((r[i]?).getD none)
    else ((r'[i]?).getD none).isNone || ((r[i]?).getD none).le ((r'[i]?).getD none)

namespace AggMods

/-- Where the order keys begin. -/
def keysAt (m : AggMods) : Nat := m.args + if m.having.isSome then 1 else 0

def kept (m : AggMods) (rows : List Row) : List Row :=
  match m.having with
  | some max => extremal max m.args rows
  | none => rows

/-- The rows in the order of the keys. -/
def arranged (m : AggMods) (rows : List Row) : List Row :=
  sortBy (fun a b => keysLe m.order (a.drop m.keysAt) (b.drop m.keysAt)) rows

/-- IGNORE NULLS, DISTINCT and LIMIT, on rows of values. -/
def cut (distinct ignoreNulls : Bool) (limit : Option Nat) (rows : List Row) : List Row :=
  let rows := if ignoreNulls then rows.filter fun r => (r.headD none).isSome else rows
  let rows := if distinct then rows.eraseDups else rows
  match limit with
  | some n => rows.take n
  | none => rows

/-- 意味: 関数に渡す引数の行の並び。グループの行を `ORDER BY` の順に並べ、`HAVING` に合う行を選び、関数に渡す列だけを取り出し、NULL を除き
（`IGNORE NULLS`）、重複を除き（`DISTINCT`）、先頭の `LIMIT` 個を取る。 -/
def apply (m : AggMods) (rows : List Row) : List Row :=
  cut m.distinct m.ignoreNulls m.limit ((m.kept (m.arranged rows)).map (·.take m.args))

/-- 意味: 引数の型が、指定に合うこと。`DISTINCT` では等しいかどうかを比べられる型、`HAVING` と `ORDER BY` では大小を比べられる型であること。 -/
def Accepts (m : AggMods) (ts : List SqlType) : Prop :=
  m.args ≤ ts.length ∧ (m.distinct = true → (ts.take m.args).all SqlType.groupable = true) ∧
    (m.having.isSome = true → ((ts[m.args]?).any SqlType.groupable) = true) ∧
    (ts.drop m.keysAt).length = m.order.length ∧ (ts.drop m.keysAt).all SqlType.comparable = true ∧ m.limit ≠ some 0

instance {m : AggMods} {ts : List SqlType} : Decidable (m.Accepts ts) := by unfold Accepts; infer_instance

theorem cut_mem {d i : Bool} {l : Option Nat} {rows : List Row} {r : Row} (h : r ∈ cut d i l rows) : r ∈ rows := by
  have h1 : r ∈ (if i then rows.filter fun r => (r.headD none).isSome else rows) → r ∈ rows := fun h => by
    split at h
    · exact (List.mem_filter.1 h).1
    · exact h
  refine h1 ?_
  unfold cut at h; simp only at h
  generalize (if i then rows.filter fun r => (r.headD none).isSome else rows) = u at h ⊢
  have h2 : r ∈ (if d then u.eraseDups else u) := by
    split at h
    · exact List.mem_of_mem_take h
    · exact h
  split at h2
  · exact List.mem_eraseDups.1 h2
  · exact h2

theorem kept_mem {m : AggMods} {rows : List Row} {r : Row} (h : r ∈ m.kept rows) : r ∈ rows := by
  unfold kept at h; split at h
  · exact (List.mem_filter.1 h).1
  · exact h

theorem apply_mem {m : AggMods} {rows : List Row} {r : Row} (h : r ∈ m.apply rows) : ∃ r' ∈ rows, r = r'.take m.args := by
  obtain ⟨r', hr, rfl⟩ := List.mem_map.1 (cut_mem h)
  exact ⟨r', (sortBy_perm _ _).mem_iff.1 (kept_mem hr), rfl⟩

theorem Row.Typed.take : ∀ {r : Row} {ts : List SqlType} (n : Nat), r.Typed ts → Row.Typed (r.take n) (ts.take n)
  | [], [], _, _ => by simp [Row.Typed, Datum.FieldsHaveType]
  | [], _ :: _, _, h | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, 0, _ => trivial
  | _ :: _, _ :: _, n + 1, h => ⟨h.1, Row.Typed.take n h.2⟩

theorem apply_typed {m : AggMods} {rows : List Row} {ts : List SqlType} (h : ∀ r ∈ rows, r.Typed ts) :
    ∀ r ∈ m.apply rows, r.Typed (ts.take m.args) := fun r hr => by
  obtain ⟨r', hr', rfl⟩ := apply_mem hr
  exact Row.Typed.take _ (h r' hr')

@[simp] theorem apply_nil (m : AggMods) : m.apply [] = [] := by
  rcases m with ⟨args, d, i, h, o, l⟩
  cases h <;> cases d <;> cases i <;> cases l <;> simp [apply, cut, arranged, kept, extremal, sortBy]

end AggMods

/-- `ARRAY_AGG(DISTINCT x IGNORE NULLS ORDER BY x DESC LIMIT 2)` of 3, NULL, 5, 3, 1. -/
example : (AggMods.apply ⟨1, true, true, none, [{ desc := true }], some 2⟩
    [[Value.int 3, Value.int 3], [none, none], [Value.int 5, Value.int 5], [Value.int 3, Value.int 3], [Value.int 1, Value.int 1]]) =
    [[Value.int 5], [Value.int 3]] := by decide

/-- `ANY_VALUE(x HAVING MIN y)`: the rows with the least `y`; a row whose `y` is NULL is none of them. -/
example : (AggMods.apply { args := 1, having := some false }
    [[Value.int 1, none], [Value.int 2, Value.int 7], [Value.int 3, Value.int 4], [Value.int 4, Value.int 4]]) =
    [[Value.int 3], [Value.int 4]] := by decide

end Flowtract.GoogleSql.Core
