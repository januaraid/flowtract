import Generator.Reading.Vocabulary
import Flowtract.Reading.Term

/-!
# The two terms of a comparison, as data of the specification

`Flowtract.Reading.check` compares two values of `Flowtract.Reading.Term`, a first-order copy
of a Lean term. This module makes the copies: of the proposition (`original`) and of the term
rebuilt from the text of a reading (`rebuilt`). It also answers the questions the check puts
to Lean (`answer`), by walking to the place a question names in the two `Expr`s.

Trusted (stated in docs/readback-design.md and in `Flowtract.Obligations.readingDuties`):
that the copy is faithful — bound variables become their de Bruijn index, every constant keeps
its name and normalised universe levels, every argument is marked as written exactly when Lean
marks the parameter explicit (`getFunInfoNArgs`, as the comparison always did), the shape of a
matching function is Lean's (`matcherOf`) — and that the answers are Lean's.
-/

open Lean Meta
open Flowtract.Reading (Args Ask MatchShape)

abbrev FTerm := Flowtract.Reading.Term

namespace Generator.Readings

partial def unannotated : Expr → Expr
  | .mdata _ e => unannotated e
  | e => e

/-- The parts of the rebuilt term that are not written in words. -/
structure Gaps where
  leaves : Std.HashMap MVarId String := {}
  proofs : Std.HashSet MVarId := {}

def levelText (u : Level) : String := toString (format u.normalize)

def shapeOf (c : Name) : MetaM (Option MatchShape) := do
  let some m ← matcherOf c | return none
  return some { params := m.params, discrs := m.discrs, alts := m.alts }

/-- The copy of `e`. `vars`: the variables of the binders above, innermost last. `gaps`: only
for the rebuilt term, whose metavariables are the parts not written in words. -/
partial def toTerm (gaps : Option Gaps) (vars : Array FVarId) (e : Expr) : MetaM FTerm := do
  let e := unannotated e
  if let some g := gaps then
    if let .mvar m := e.getAppFn then
      let r ← getDelayedMVarRoot m
      if let some s := g.leaves[r]? then return .leaf s
      if g.proofs.contains r then return .proof (← toTerm gaps vars (← instantiateMVars (← inferType e)))
      return .unknown "metavariable"
  match e with
  | .bvar _ => return .unknown "loose bound variable"
  | .fvar x =>
    match vars.idxOf? x with
    | some i => return .bvar (vars.size - 1 - i)
    | none => return .unknown "free variable"
  | .mvar _ => return .unknown "metavariable"
  | .sort u => return .sort (levelText u)
  | .const c us => return .const c.toString (us.map levelText) (← shapeOf c)
  | .lit (.natVal n) => return .natLit n
  | .lit (.strVal s) => return .strLit s
  | .proj s i b => return .proj s.toString i (← toTerm gaps vars b)
  | .forallE n t x bi | .lam n t x bi =>
    let ty ← toTerm gaps vars t
    let body ← withLocalDecl n bi t fun fv => toTerm gaps (vars.push fv.fvarId!) (x.instantiate1 fv)
    return if e.isForall then .pi ty body else .lam ty body
  | .letE n t v x _ =>
    let ty ← toTerm gaps vars t
    let val ← toTerm gaps vars v
    let body ← withLetDecl n t v fun fv => toTerm gaps (vars.push fv.fvarId!) (x.instantiate1 fv)
    return .letE ty val body
  | .app .. =>
    let f := unannotated e.getAppFn
    let as := e.getAppArgs
    let head ← toTerm gaps vars f
    let info ← getFunInfoNArgs f as.size
    let mut args : Args := .nil
    for i in (List.range as.size).reverse do
      let w := (info.paramInfo[i]?).all (·.isExplicit)
      args := .cons w (← toTerm gaps vars as[i]!) args
    return .app head args
  | .mdata _ b => toTerm gaps vars b

/-- A place of the specification (innermost step first) as a place of the generator. -/
def posOf (p : List Nat) : Array Nat := p.reverse.toArray

/-- Walks to the place `path` in the original `a` and the rebuilt `b`, opening binders with the
types of the original, as the comparison does. -/
partial def atPlace {α : Type} (a b : Expr) (path : List Nat) (k : Expr → Expr → MetaM α)
    (none_ : MetaM α) : MetaM α := do
  let a := unannotated a
  let b := unannotated b
  match path with
  | [] => k a b
  | i :: rest =>
    match a, b with
    | .forallE n t x _, .forallE _ t' x' _ | .lam n t x _, .lam _ t' x' _ =>
      if i == 0 then atPlace t t' rest k none_
      else withLocalDeclD n t fun fv => atPlace (x.instantiate1 fv) (x'.instantiate1 fv) rest k none_
    | .letE n t v x _, .letE _ t' v' x' _ =>
      if i == 0 then atPlace t t' rest k none_
      else if i == 1 then atPlace v v' rest k none_
      else withLetDecl n t v fun fv => atPlace (x.instantiate1 fv) (x'.instantiate1 fv) rest k none_
    | .app .., .app .. =>
      let f := unannotated a.getAppFn
      let f' := unannotated b.getAppFn
      if i == 0 then return ← atPlace f f' rest k none_
      -- two different matching functions: the branches are counted after their own fixed arguments
      let j ← match f, f' with
        | .const c _, .const c' _ =>
          if c != c' then
            match ← matcherOf c, ← matcherOf c' with
            | some m, some m' => pure (i + m'.params - m.params)
            | _, _ => pure i
          else pure i
        | _, _ => pure i
      match a.getAppArgs[i - 1]?, b.getAppArgs[j - 1]? with
      | some x, some y => atPlace x y rest k none_
      | _, _ => none_
    | _, _ => none_

/-- Nothing that is open in either term is filled in by the comparison. -/
def hiddenSame (a b : Expr) : MetaM Bool := do
  if stripM a == stripM b then return true
  withNewMCtxDepth do withReducibleAndInstances (isDefEq a b)

/-- Whether the matching functions `f` and `g`, with their hidden arguments, are the same
function of the values looked at and the branches: Lean finds them equal by unfolding. -/
def sameMatcher (f g : Expr) : MetaM Bool :=
  withNewMCtxDepth do withDefault (isDefEq f g)

/-- **Lean's answer to a question of the check.** `printed`: what the front end wrote, in Lean's
notation, for the parts of the proposition at their places. -/
def answer (a b : Expr) (printed : Std.HashMap (Array Nat) (String × String)) : Ask → MetaM Bool
  | .printed p _ s => return (printed[posOf p]?).any (·.1 == s)
  | .same p _ _ => atPlace a b (posOf p).toList (fun x y => hiddenSame x y) (pure false)
  | .proves p _ _ => atPlace a b (posOf p).toList (none_ := pure false) fun x y => do
      if !(← isProof x) then return false
      withNewMCtxDepth do isDefEq (← inferType x) (← inferType y)
  | .sameMatch p _ _ => atPlace a b (posOf p).toList (none_ := pure false) fun x y => do
      let f := unannotated x.getAppFn
      let f' := unannotated y.getAppFn
      let .const c _ := f | return false
      let .const c' _ := f' | return false
      let some m ← matcherOf c | return false
      let some m' ← matcherOf c' | return false
      sameMatcher (mkAppN f (x.getAppArgs.extract 0 (m.params + 1)))
        (mkAppN f' (y.getAppArgs.extract 0 (m'.params + 1)))

/-- The kind and place of a question: what its answer is kept under. -/
def askKey : Ask → Nat × List Nat
  | .same p _ _ => (0, p)
  | .sameMatch p _ _ => (1, p)
  | .proves p _ _ => (2, p)
  | .printed p _ _ => (3, p)

/-- **The comparison of the proposition `a` with the term `b` rebuilt from a text**, by the
check of the specification (`Flowtract.Reading.check`): the first place that differs, or none.
The questions the check puts are answered by Lean and the check is run again until every
question it puts has its answer; the last run decides. -/
def compare (a b : Expr) (gaps : Gaps) (printed : Std.HashMap (Array Nat) (String × String)) :
    MetaM (Option (Array Nat)) := do
  let ta ← toTerm none #[] a
  let tb ← toTerm (some gaps) #[] b
  let mut known : Std.HashMap (Nat × List Nat) Bool := {}
  for _ in [0:64] do
    let ans (q : Ask) : Bool := known.getD (askKey q) true
    let (d, asked) := Flowtract.Reading.check ans [] ta tb
    let fresh := asked.filter fun q => !known.contains (askKey q)
    if fresh.isEmpty then return d.map posOf
    for q in fresh do
      if !known.contains (askKey q) then known := known.insert (askKey q) (← answer a b printed q)
  return some #[]

end Generator.Readings
