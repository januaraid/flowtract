import GModel.Laws

/-!
# Candidate B: values and expressions indexed by their type

`Cell t = Option t.interp`; a row is a tuple typed by its schema; an expression carries its
type, so an ill-typed one cannot be written. The same query and exact-result requirement as
`Cases/ShopOrders.lean`, to compare the proofs, and the function that makes a typed
expression from an untyped one, which every conversion would need (`elab`).
-/

namespace Candidates.TypedRows

open GModel (Err)

inductive Ty where
  | bool | int64 | string | date
  | array (elem : Ty)
  deriving DecidableEq

/-- INT64 is an unbounded number here; the bound would be a subtype or a premise per row. -/
abbrev Ty.interp : Ty → Type
  | .bool => Bool
  | .int64 => Int
  | .string => String
  | .date => Int
  | .array t => List (Option t.interp)

abbrev Cell (t : Ty) := Option t.interp

abbrev Row : List Ty → Type
  | [] => Unit
  | t :: ts => Cell t × Row ts

/-- A column of type `t` in the schema. -/
inductive Mem (t : Ty) : List Ty → Type
  | here {ts} : Mem t (t :: ts)
  | there {u ts} : Mem t ts → Mem t (u :: ts)

def Mem.get {t : Ty} : {ts : List Ty} → Mem t ts → Row ts → Cell t
  | _, .here, r => r.1
  | _, .there m, r => m.get r.2

inductive Expr (ts : List Ty) : Ty → Type
  | col {t} : Mem t ts → Expr ts t
  | lit {t} : Cell t → Expr ts t
  | add : Expr ts .int64 → Expr ts .int64 → Expr ts .int64
  | ltInt : Expr ts .int64 → Expr ts .int64 → Expr ts .bool
  | not : Expr ts .bool → Expr ts .bool
  | and : Expr ts .bool → Expr ts .bool → Expr ts .bool
  | ite {t} : Expr ts .bool → Expr ts t → Expr ts t → Expr ts t

structure Den (t : Ty) where
  val : Cell t
  errs : List Err

def Expr.den {ts : List Ty} (r : Row ts) : {t : Ty} → Expr ts t → Den t
  | _, .col m => ⟨m.get r, []⟩
  | _, .lit v => ⟨v, []⟩
  | _, .add a b =>
    let v : Cell .int64 := do let x ← (a.den r).val; let y ← (b.den r).val; pure (x + y)
    ⟨v, (a.den r).errs ++ (b.den r).errs ++ match v with
      | some x => if GModel.InInt64 x then [] else [.overflow]
      | none => []⟩
  | _, .ltInt a b =>
    ⟨do let x ← (a.den r).val; let y ← (b.den r).val; pure (decide (x < y)), (a.den r).errs ++ (b.den r).errs⟩
  | _, .not a => ⟨(a.den r).val.map (!·), (a.den r).errs⟩
  | _, .and a b =>
    ⟨match (a.den r).val, (b.den r).val with
      | some false, _ | _, some false => some false
      | some true, some true => some true
      | _, _ => none, (a.den r).errs ++ (b.den r).errs⟩
  | _, .ite c a b =>
    if (c.den r).val = some true then ⟨(a.den r).val, (c.den r).errs ++ (a.den r).errs⟩
    else ⟨(b.den r).val, (c.den r).errs ++ (b.den r).errs⟩

abbrev orders : List Ty := [.int64, .int64, .int64, .bool]

def cond : Expr orders .bool :=
  .and (.not (.col (.there (.there (.there .here))))) (.ltInt (.lit (some 0)) (.col (.there (.there .here))))

def run (t : List (Row orders)) : List (Row [.int64, .int64, .int64]) :=
  (t.filter fun r => (cond.den r).val = some true).map fun r => (r.1, r.2.1, r.2.2.1, ())

def qualifies (r : Row orders) : Bool :=
  match r.2.2.1, r.2.2.2.1 with
  | some a, some false => decide (0 < a)
  | _, _ => false

-- begin proof
theorem row_fact (r : Row orders) :
    (cond.den r).errs = [] ∧ decide ((cond.den r).val = some true) = qualifies r := by
  obtain ⟨a, b, c, d, _⟩ := r
  rcases c with _ | i
  · rcases d with _ | _ | _ <;> exact ⟨rfl, rfl⟩
  · rcases d with _ | _ | _
    · exact ⟨rfl, by cases h : decide ((0 : Int) < i) <;> simp [cond, Expr.den, Mem.get, qualifies, h]⟩
    · refine ⟨rfl, ?_⟩
      show decide ((match some true, some (decide ((0 : Int) < i)) with
        | some false, _ | _, some false => some false
        | some true, some true => some true
        | _, _ => none) = some true) = decide ((0 : Int) < i)
      cases decide ((0 : Int) < i) <;> rfl
    · exact ⟨rfl, rfl⟩

theorem exact (t : List (Row orders)) :
    (∀ r ∈ t, (cond.den r).errs = []) ∧
      run t = (t.filter qualifies).map fun r => (r.1, r.2.1, r.2.2.1, ()) :=
  ⟨fun r _ => (row_fact r).1, by unfold run; rw [List.filter_congr fun r _ => (row_fact r).2]⟩
-- end proof

/-! ## From an untyped tree to a typed expression -/

inductive Raw where
  | col (i : Nat)
  | int (i : Int)
  | bool (b : Bool)
  | add (a b : Raw) | lt (a b : Raw) | not (a : Raw) | and (a b : Raw) | ite (c a b : Raw)

def mem? : (ts : List Ty) → Nat → Option ((t : Ty) × Mem t ts)
  | [], _ => none
  | t :: _, 0 => some ⟨t, .here⟩
  | _ :: ts, i + 1 => (mem? ts i).map fun ⟨t, m⟩ => ⟨t, .there m⟩

/-- Every rule needs a cast along an equation of types. -/
def as {ts : List Ty} (t : Ty) : (u : Ty) × Expr ts u → Option (Expr ts t)
  | ⟨u, e⟩ => if h : u = t then some (h ▸ e) else none

def «elab» (ts : List Ty) : Raw → Option ((t : Ty) × Expr ts t)
  | .col i => (mem? ts i).map fun ⟨t, m⟩ => ⟨t, .col m⟩
  | .int i => some ⟨.int64, .lit (some i)⟩
  | .bool b => some ⟨.bool, .lit (some b)⟩
  | .add a b => do pure ⟨_, .add (← as .int64 (← «elab» ts a)) (← as .int64 (← «elab» ts b))⟩
  | .lt a b => do pure ⟨_, .ltInt (← as .int64 (← «elab» ts a)) (← as .int64 (← «elab» ts b))⟩
  | .not a => do pure ⟨_, .not (← as .bool (← «elab» ts a))⟩
  | .and a b => do pure ⟨_, .and (← as .bool (← «elab» ts a)) (← as .bool (← «elab» ts b))⟩
  | .ite c a b => do
    let ⟨t, a⟩ ← «elab» ts a
    pure ⟨t, .ite (← as .bool (← «elab» ts c)) a (← as t (← «elab» ts b))⟩

def rawCond : Raw := .and (.not (.col 3)) (.lt (.int 0) (.col 2))

/-- The kernel evaluates through the casts. -/
example : («elab» orders rawCond).map (fun e => match e with
    | ⟨.bool, e⟩ => (e.den (ts := orders) (some 1, some 2, some 3, some false, ())).val
    | _ => none) = some (some true) := by decide

end Candidates.TypedRows
