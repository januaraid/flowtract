/-!
# Values, types and errors of the research model

One inductive type of values with a typing relation (candidate A of the study). NULL is a
value of its own: it belongs to every type. ARRAY and STRUCT nest.
-/

namespace GModel

def int64Min : Int := -9223372036854775808
def int64Max : Int := 9223372036854775807
def InInt64 (x : Int) : Prop := int64Min ≤ x ∧ x ≤ int64Max
instance (x : Int) : Decidable (InInt64 x) := by unfold InInt64; infer_instance

/-- Days since 1970-01-01 of 0001-01-01 and of 9999-12-31: the range of DATE. -/
def dateMin : Int := -719162
def dateMax : Int := 2932896

inductive Ty where
  | bool | int64 | string | date
  | array (elem : Ty)
  | struct (fields : List (String × Ty))

/-- A value. `date` counts days since 1970-01-01. -/
inductive Val where
  | null
  | bool (b : Bool)
  | int (i : Int)
  | str (s : String)
  | date (d : Int)
  | arr (xs : List Val)
  | struct (xs : List Val)
  deriving Inhabited

mutual
def Val.beq : Val → Val → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .int a, .int b => decide (a = b)
  | .str a, .str b => decide (a = b)
  | .date a, .date b => decide (a = b)
  | .arr a, .arr b => Val.beqList a b
  | .struct a, .struct b => Val.beqList a b
  | _, _ => false
def Val.beqList : List Val → List Val → Bool
  | [], [] => true
  | a :: as, b :: bs => a.beq b && Val.beqList as bs
  | _, _ => false
end

mutual
theorem Val.beq_iff : ∀ a b : Val, a.beq b = true ↔ a = b
  | .null, b => by cases b <;> simp [Val.beq]
  | .bool _, b => by cases b <;> simp [Val.beq]
  | .int _, b => by cases b <;> simp [Val.beq]
  | .str _, b => by cases b <;> simp [Val.beq]
  | .date _, b => by cases b <;> simp [Val.beq]
  | .arr as, b => by cases b <;> simp [Val.beq, Val.beqList_iff as]
  | .struct as, b => by cases b <;> simp [Val.beq, Val.beqList_iff as]
theorem Val.beqList_iff : ∀ as bs : List Val, Val.beqList as bs = true ↔ as = bs
  | [], bs => by cases bs <;> simp [Val.beqList]
  | a :: as, bs => by cases bs <;> simp [Val.beqList, Val.beq_iff a, Val.beqList_iff as]
end

instance : DecidableEq Val := fun a b => decidable_of_iff _ (Val.beq_iff a b)

mutual
/-- NULL belongs to every type; a number lies in the range of its type. -/
def Val.hasType : Val → Ty → Bool
  | .null, _ => true
  | .bool _, .bool => true
  | .int i, .int64 => decide (InInt64 i)
  | .str _, .string => true
  | .date d, .date => decide (dateMin ≤ d ∧ d ≤ dateMax)
  | .arr xs, .array t => Val.allType xs t
  | .struct xs, .struct fs => Val.hasTypes xs (fs.map (·.2))
  | _, _ => false
def Val.allType : List Val → Ty → Bool
  | [], _ => true
  | x :: xs, t => x.hasType t && Val.allType xs t
def Val.hasTypes : List Val → List Ty → Bool
  | [], [] => true
  | x :: xs, t :: ts => x.hasType t && Val.hasTypes xs ts
  | _, _ => false
end

abbrev Row := List Val
abbrev Table := List Row

inductive Err where
  | overflow | divByZero | unknownColumn | unknownTable | typeMismatch
  | manyRows          -- a scalar subquery with more than one row
  | mergeConflict     -- MERGE: a target row matches several source rows
  | nullInArray       -- ARRAY_AGG: a NULL element in an array that is output
  | raised            -- ERROR(...), or an error of a user-defined function
  deriving DecidableEq, Repr

def Val.isBoolish : Val → Bool
  | .null | .bool _ => true
  | _ => false

def Val.isTrue : Val → Bool
  | .bool b => b
  | _ => false

end GModel
