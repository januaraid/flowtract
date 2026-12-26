import Lean

/-!
# Reading values written as literals

The pieces the readers of compiled Lean projects share (`Generator.Schemas`,
`Generator.Describe`, `Verifier.Project`): a term is walked as constructor applications,
texts, numbers and lists; nothing is evaluated, and anything else is an error.
-/

open Lean

namespace Generator.Schemas

/-- The arguments of a constructor type (name and type, as text) and, last, its result. -/
def signature : Expr → List (String × String)
  | .forallE n t b _ => (n.toString, toString t) :: signature b
  | e => [("", toString e)]

/-- The term without annotations and with the local definitions substituted. -/
partial def peel : Expr → Expr
  | .mdata _ b => peel b
  | .letE _ _ v b _ => peel (b.instantiate1 v)
  | e => e

/-- A constructor application: the name of the constructor and its arguments. -/
def ctorApp (e : Expr) : Option (Name × Array Expr) :=
  let e := peel e
  match e.getAppFn with
  | .const n _ => some (n, e.getAppArgs)
  | _ => none

/-- The message for a value that is not written out where it is read. -/
def notLiteral {α : Type} (what : String) (e : Expr) : Except String α :=
  .error (s!"{what}: not a literal (found {(toString (peel e)).take 80})" ++ ". What to do: write the value itself in this place (a list `[…]`, a text `\"…\"`, a structure `{ … }`); the name of another constant, `++`, `map` and other computations are not followed here")

def text (what : String) (e : Expr) : Except String String :=
  match peel e with
  | .lit (.strVal s) => .ok s
  | e => notLiteral (what ++ ": a text") e

/-- A number: a numeral as an author writes it (`OfNat.ofNat Nat 3 _`), or the bare literal inside one, which is what a numeral of
another type (`UInt64`, `UInt8`, `Int`) is taken apart into. -/
def number (what : String) (e : Expr) : Except String Nat :=
  match peel e with
  | .lit (.natVal n) => .ok n
  | e =>
    match e.nat? with
    | some n => .ok n
    | none => notLiteral (what ++ ": a number") e

/-- A list literal; the element type argument is not looked at. -/
partial def list (what : String) (e : Expr) : Except String (List Expr) :=
  match ctorApp e with
  | some (``List.nil, _) => .ok []
  | some (``List.cons, #[_, x, rest]) => do return x :: (← list what rest)
  | _ => notLiteral (what ++ ": a list") e

end Generator.Schemas
