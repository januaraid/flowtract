import Lean

/-!
# A cost function made from the definition

`derive_cost f` defines `f.cost` in the present namespace, with the arguments of `f`, from the unfolding equation of `f`: one for the call, one
for every constructor that is built, the cost of every function called, and of a case distinction the branch taken.
The definition of `f` is read every time the file is compiled, so a changed `f` has a changed `f.cost`, and a bound that
does not hold any more does not compile.

A function that is called needs a cost of its own: made by `derive_cost`, or stated by hand with `cost_of g := …`. **One without is an error**, so
that an expensive operation cannot count as nothing by oversight. What `derive_cost` does not understand (a function as a value,
a result that is a function, mutual recursion) is an error as well.

**Trusted**: that this file counts as said above; the lines `cost_of`; that the time of the compiled program is at most
proportional to the number (evaluated strictly, constructors and calls in constant time apart from memory management). No
theorem links `f.cost` with the program: Lean has no notion of the steps of a function. If the program runs another function
in the place of `f` (`@[csimp]`, `@[implemented_by]`, `@[extern]`), `derive_cost f` is an error: the other one is to be taken.
-/

namespace Cost
open Lean Meta Elab Command Term

initialize costs : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (f, c) => m.insert f c
    addImportedFn := fun ess => ess.foldl (fun m es => es.foldl (fun m (f, c) => m.insert f c) m) {} }

/-- What the program runs in the place of `f`. -/
def replacedBy? (f : Name) : CoreM (Option Name) := do
  let env ← getEnv
  if let some g := Compiler.getImplementedBy? env f then return some g
  let us := (← getConstInfo f).levelParams.map mkLevelParam
  return (← Compiler.CSimp.replaceConstant? env (.const f us)).bind (·.constName?)

def add (a b : Expr) : Expr :=
  if a == mkNatLit 0 then b else if b == mkNatLit 0 then a else mkNatAdd a b

def total (es : Array Expr) : Expr := es.foldl add (mkNatLit 0)

/-- The cost of evaluating `e`, in a body of `f` whose cost is to be `f.cost`. -/
partial def costOf (f fCost : Name) (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  let free := mkNatLit 0
  if e.isFVar || e.isLit || e.isSort || e.isForall then return free
  let ty ← inferType e
  if ← isProp ty then return free
  if (← whnf ty).isSort then return free
  match e with
  | .letE n t v b _ =>
    let cv ← costOf f fCost v
    withLetDecl n t v fun x => do
      let cb ← costOf f fCost (b.instantiate1 x)
      return add cv (← mkLetFVars #[x] cb (usedLetOnly := true))
  | .proj _ _ s => costOf f fCost s
  | .lam .. => throwError "derive_cost {f}: a function as a value is not counted:{indentExpr e}"
  | _ =>
  if let some m ← matchMatcherApp? e then
    unless m.remaining.isEmpty do throwError "derive_cost {f}: a case distinction whose result is a function:{indentExpr e}"
    if m.discrInfos.any (·.hName?.isSome) then throwError "derive_cost {f}: a case distinction with a named equation:{indentExpr e}"
    let some u := m.uElimPos? | throwError "derive_cost {f}: a case distinction into propositions:{indentExpr e}"
    let motive ← lambdaTelescope m.motive fun xs _ => mkLambdaFVars xs (mkConst ``Nat)
    let alts ← (m.alts.zip m.altNumParams).mapM fun (alt, n) => lambdaBoundedTelescope alt n fun xs b => do
      unless xs.size = n do throwError "derive_cost {f}: a branch that is no function of its parts:{indentExpr alt}"
      mkLambdaFVars xs (← costOf f fCost b)
    let c := mkAppN (.const m.matcherName (m.matcherLevels.set! u Level.one).toList) (m.params ++ #[motive] ++ m.discrs ++ alts)
    return add (total (← m.discrs.mapM (costOf f fCost))) c
  let args := e.getAppArgs
  let .const g us := e.getAppFn | throwError "derive_cost {f}: a call of a function that is a value:{indentExpr e}"
  let argCosts := do return total (← args.mapM (costOf f fCost))
  if g == f then return add (← argCosts) (mkAppN (.const fCost us) args)
  if g == ``ite && args.size = 5 then
    return add (← costOf f fCost args[2]!) (mkAppN (.const ``ite [Level.one]) #[mkConst ``Nat, args[1]!, args[2]!, ← costOf f fCost args[3]!, ← costOf f fCost args[4]!])
  if (g == ``and || g == ``or) && args.size = 2 then
    let c ← costOf f fCost args[1]!
    let (a, b) := if g == ``and then (c, free) else (free, c)
    return add (← costOf f fCost args[0]!) (if c == free then free else mkAppN (.const ``cond [Level.one]) #[mkConst ``Nat, args[0]!, a, b])
  if let some (.ctorInfo c) := (← getEnv).find? g then
    unless args.size = c.numParams + c.numFields do throwError "derive_cost {f}: a constructor as a function:{indentExpr e}"
    if c.numFields = 0 then return free
    return add (mkNatLit 1) (← argCosts)
  if let some c := (costs.getState (← getEnv)).find? g then
    return add (← argCosts) (mkAppN (.const c us) args).headBeta
  if args.isEmpty then return free
  let e' ← withReducibleAndInstances (whnf e)
  if e' != e then return ← costOf f fCost e'
  throwError "derive_cost {f}: the cost of {g} is not known (derive_cost {g}, or cost_of {g} := …):{indentExpr e}"

/-- `f.cost` in the present namespace, with `f` as it is written. -/
def nameFor (f : Syntax) : CommandElabM Name := return (← getCurrNamespace) ++ f.getId.eraseMacroScopes ++ `cost

/-- States the cost of a function by hand. This is trusted: `cost_of f := c`, where `c` has the arguments of `f`. -/
elab "cost_of " f:ident " := " c:term : command => do
  let n ← nameFor f
  let f ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  elabCommand (← `(def $(mkIdent (`_root_ ++ n)) := $c))
  modifyEnv (costs.addEntry · (f, n))

elab "derive_cost " id:ident : command => do
  let f ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  if let some g ← liftCoreM (replacedBy? f) then throwError "derive_cost {f}: the program runs {g} instead"
  if isExtern (← getEnv) f then throwError "derive_cost {f}: the program runs code of another language instead"
  let n ← nameFor id
  liftTermElabM do
    let info ← getConstInfoDefn f
    let some eq ← getUnfoldEqnFor? f (nonRec := true) | throwError "derive_cost {f}: no equation"
    let (type, value) ← forallTelescope (← getConstInfo eq).type fun xs t => do
      let some (_, _, rhs) := t.eq? | throwError "derive_cost {f}: the equation is no equation"
      return (← mkForallFVars xs (mkConst ``Nat), ← mkLambdaFVars xs (add (mkNatLit 1) (← costOf f n rhs)))
    addPreDefinitions ({}, {}) #[{
      ref := id, kind := .def, levelParams := info.levelParams, modifiers := {}, declName := n, binders := .missing, type, value, termination := .none }]
  modifyEnv (costs.addEntry · (f, n))

end Cost
