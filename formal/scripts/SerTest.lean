import FlowtractTools

/-! F0-RV-04: properties of the canonical serialization `flowtract-ser-1` on targeted cases.
Alpha-equivalent terms (binder names) and metadata serialize equally; every other
difference (binder info, name structure, literal boundaries, universes, projections)
yields a different serialization. Fails on any unexpected result. -/

open Lean FlowtractTools

def nat : Expr := .const ``Nat []

def cases : List (String × Expr × Expr × Bool) := [
  ("alpha-equivalence", .lam `x nat (.bvar 0) .default, .lam `y nat (.bvar 0) .default, true),
  ("metadata dropped", .mdata {} (.const ``Nat.zero []), .const ``Nat.zero [], true),
  ("binder info", .lam `x nat (.bvar 0) .default, .lam `x nat (.bvar 0) .implicit, false),
  ("name structure a.b vs «a.b»", .const (Name.mkStr (Name.mkStr .anonymous "a") "b") [],
    .const (Name.mkStr .anonymous "a.b") [], false),
  ("name a.b vs ab", .const `a.b [], .const `ab [], false),
  ("string literal boundary", .app (.lit (.strVal "ab")) (.lit (.strVal "c")),
    .app (.lit (.strVal "a")) (.lit (.strVal "bc")), false),
  ("nat literal boundary", .app (.lit (.natVal 1)) (.lit (.natVal 23)),
    .app (.lit (.natVal 12)) (.lit (.natVal 3)), false),
  ("universe instance", .const ``List [.param `u], .const ``List [.param `v], false),
  ("lambda vs forall", .lam `x nat (.bvar 0) .default, .forallE `x nat (.bvar 0) .default, false),
  ("projection index", .proj ``Prod 0 (.bvar 0), .proj ``Prod 1 (.bvar 0), false),
  ("bound variable index", .lam `x nat (.lam `y nat (.bvar 0) .default) .default,
    .lam `x nat (.lam `y nat (.bvar 1) .default) .default, false),
  ("application nesting", .app (.app (.const `f []) (.const `a [])) (.const `b []),
    .app (.const `f []) (.app (.const `a []) (.const `b [])), false)]

#eval show IO Unit from do
  let mut bad := 0
  for (name, a, b, same) in cases do
    let eq := serExpr id a == serExpr id b
    if eq != same then
      bad := bad + 1
      IO.println s!"UNEXPECTED {name}: equal={eq}"
  IO.println s!"serialization cases {cases.length}, unexpected {bad}"
  if bad != 0 then throw (IO.userError "SERIALIZATION TEST FAILED")
