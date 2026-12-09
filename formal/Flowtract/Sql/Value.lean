/-!
# Flowtract.Sql.Value

Values of the first formalized fragment: nullable INT64 only.

* `Value := Option Int`; `none` is SQL NULL.
* INT64 type bounds are explicit; addition outside the bounds is a runtime error
  (BigQuery raises an overflow error rather than wrapping).
* `Truth` is SQL three-valued logic (TRUE / FALSE / UNKNOWN) with Kleene connectives.
* `Table := List Row` is a *bag*: duplicates are significant, order is not observable
  (see `BagEq`; semantics permit every permutation).

Not covered (explicit gaps): FLOAT64, NUMERIC/BIGNUMERIC, STRING, BYTES, DATE/TIME,
ARRAY, STRUCT, JSON, GEOGRAPHY, collation, SAFE_ functions, division.
-/

namespace Flowtract.Sql

def int64Min : Int := -9223372036854775808
def int64Max : Int := 9223372036854775807

/-- `none` = NULL. -/
abbrev Value := Option Int

abbrev Row := List Value

/-- A bag of rows. -/
abbrev Table := List Row

/-- Bag equality: same rows with the same multiplicities. -/
def BagEq (a b : Table) : Prop := List.Perm a b

def InInt64 (x : Int) : Prop := int64Min ≤ x ∧ x ≤ int64Max

instance (x : Int) : Decidable (InInt64 x) := by unfold InInt64; infer_instance

/-- Kinds of runtime/static error. The kind is not observable in `Outcome.failure`. -/
inductive SqlError where
  | overflow
  | unknownColumn
  | unknownTable
  | unformalized
  deriving DecidableEq, Repr

/-- NULL-propagating checked INT64 addition. -/
def addValue (a b : Value) : Except SqlError Value :=
  match a, b with
  | some x, some y => if InInt64 (x + y) then .ok (some (x + y)) else .error .overflow
  | _, _ => .ok none

/-- SQL three-valued truth. -/
inductive Truth where
  | T
  | F
  | U
  deriving DecidableEq, Repr

def Truth.and : Truth → Truth → Truth
  | .F, _ => .F
  | _, .F => .F
  | .T, .T => .T
  | _, _ => .U

def Truth.or : Truth → Truth → Truth
  | .T, _ => .T
  | _, .T => .T
  | .F, .F => .F
  | _, _ => .U

def Truth.not : Truth → Truth
  | .T => .F
  | .F => .T
  | .U => .U

/-- Comparison with NULL yields UNKNOWN. -/
def cmpValue (f : Int → Int → Bool) : Value → Value → Truth
  | some a, some b => if f a b then .T else .F
  | _, _ => .U

/-- Every value of a well-typed INT64 column lies in the INT64 range. -/
def RowWellTyped (r : Row) : Prop := ∀ v ∈ r, ∀ x, v = some x → InInt64 x

end Flowtract.Sql
