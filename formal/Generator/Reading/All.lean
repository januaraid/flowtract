import Generator.Reading.Check

/-!
# The readings of a catalog

One vocabulary and one grammar for all declarations, then one reading for each proposition
and one for each definition whose body can be read.
-/

open Lean Meta

namespace Generator.Readings

/-- Work a single reading may take in all (in the unit of Lean's `maxHeartbeats`, which counts
allocations and not time, so that the limit does not depend on the machine): every attempt has
its own budget (`attemptBudget`), and this bounds the rest. -/
def readingLimit : Nat := (attemptLimit + 1) * attemptBudget

def runCore {α : Type} (env : Environment) (limit : Nat) (act : MetaM α) : IO α := do
  let (r, _) ← act.run'.toIO
    { fileName := "<catalog>", fileMap := default, maxHeartbeats := limit, maxRecDepth := 4096 } { env }
  return r

/-- **How deep a term is nested**, as far as a person would have to follow it: every step into an
argument, a function, a binder or a value counts one; the further elements of a list and the
further parts of one conjunction or disjunction count nothing, because they stand beside each
other. Found with a list of work and not by recursion, and no further than `limit`: the term can
be deeper than the stack of the program. A shared part is looked at again only where it stands
deeper. -/
def nesting (limit : Nat) (e : Expr) : Nat := Id.run do
  let mut best := 0
  let mut seen : Std.HashMap USize Nat := {}
  let mut work : Array (Expr × Nat) := #[(e, 0)]
  while !work.isEmpty do
    let some (e, d) := work.back? | break
    work := work.pop
    if d > best then best := d
    if best > limit then return best
    let key := unsafe (ptrAddrUnsafe e)
    if (seen[key]?).any (d ≤ ·) then continue
    seen := seen.insert key d
    match e with
    | .app f a =>
      let beside := match f with
        | .app (.app (.const c _) _) _ => c == ``List.cons
        | .app (.const c _) _ => c == ``And || c == ``Or
        | _ => false
      -- the arguments of one function stand beside each other
      work := (work.push (a, if beside then d else d + 1)).push (f, d)
    | .lam _ t b _ | .forallE _ t b _ => work := (work.push (t, d + 1)).push (b, d + 1)
    | .letE _ t v b _ => work := ((work.push (t, d + 1)).push (v, d + 1)).push (b, d + 1)
    | .mdata _ b => work := work.push (b, d)
    | .proj _ _ b => work := work.push (b, d + 1)
    | _ => pure ()
  return best

/-- The deepest nesting a reading is made for. The programs here follow a term by recursion, so
that a term nested without bound would end the whole run with an overflow of the stack. Measured
(Windows x86_64): the deepest declaration of this repository has 101 steps, the deepest one
written by hand 70; 600 nested branches were still worked through, 900 overflowed the stack. -/
def nestingLimit : Nat := 300

/-- Why a declaration is not read in words before it is looked at: it is nested too deep. Its
original is shown; the rest of the catalog is made as if it were not there. -/
def tooDeep? (ci : ConstantInfo) : Option String :=
  let e := match ci with
    | .defnInfo d => d.value
    | _ => ci.type
  if nesting nestingLimit e > nestingLimit then
    some s!"式の入れ子が {nestingLimit} 段より深いので、日本語の読み下しを示さない。Lean の原文を見る"
  else none

/-- What a definition says, as a proposition about it: `∀ parameters, (c parameters ↔ body)`,
or `=` for a value. Nothing for a definition by recursion (its compiled body is not what was
written). There is no limit on its size. What bounds the work is how deep the term is nested
(`nestingLimit`) and the budget of an attempt (`attemptBudget`, `Flowtract.Reading.workLimit`); a
declaration beyond them is shown as the original, with that reason. -/
def definitionOf (d : DefinitionVal) : MetaM (Option Expr) := do
  let env ← getEnv
  -- what Lean makes for a notation or a macro: there is nothing in it for a person to read
  if [``Lean.ParserDescr, ``Lean.TrailingParserDescr, ``Lean.Macro, ``Lean.PrettyPrinter.Unexpander].any d.type.isConstOf then
    return none
  -- a field of a structure, and an instance
  if (env.getProjectionFnInfo? d.name).isSome || isInstanceCore env d.name then return none
  let v := stripM d.value
  let used := v.getUsedConstants
  if used.any (fun c => c == d.name || isRecCore env c || isAuxRecursor env c || isNoConfusion env c ||
      c == ``WellFounded.fix || c == ``sorryAx || c == ``Acc.rec) then return none
  lambdaTelescope v fun xs body => do
    if body.isLambda then return none
    let l := mkAppN (.const d.name (d.levelParams.map .param)) xs
    let t ← inferType body
    if t.isForall || (← isClass? t).isSome then return none
    if ← isProof body then return none
    let e ← if ← isProp body then pure (mkApp2 (.const ``Iff []) l body) else mkEq l body
    return some (← mkForallFVars xs e)

/-- What a definition says whose value is a structure written out (the statement of a
requirement, an assumption): one proposition for every field, `c.f = v`, and for a field
that is a function or a condition `∀ xs, (c.f xs ↔ body)` or `∀ xs, c.f xs = body`. -/
def fieldsOf (d : DefinitionVal) : MetaM (Option Expr) := do
  let env ← getEnv
  if isInstanceCore env d.name then return none
  let v := stripM d.value
  lambdaTelescope v fun xs body => do
    let some c := body.getAppFn.constName? | return none
    let some (.ctorInfo ci) := env.find? c | return none
    let some info := getStructureInfo? env ci.induct | return none
    if isClass env ci.induct || body.getAppNumArgs != ci.numParams + ci.numFields || ci.numFields == 0 then return none
    let self := mkAppN (.const d.name (d.levelParams.map .param)) xs
    let params := body.getAppArgs.extract 0 ci.numParams
    let mut parts := #[]
    let mut says := false
    for i in [0:ci.numFields] do
      let f := body.getArg! (ci.numParams + i)
      if ← isProof f then continue
      let some pn := info.getProjFn? i | return none
      let l := mkApp (mkAppN (.const pn body.getAppFn.constLevels!) params) self
      let (p, isProp) ← lambdaTelescope f fun ys b => do
        if b.isLambda then return (none, false)
        let l := mkAppN l ys
        if ← isProp b then return (some (← mkForallFVars ys (mkApp2 (.const ``Iff []) l b)), true)
        if !ys.isEmpty && (← inferType b).isForall then return (none, false)
        return (some (← mkForallFVars ys (← mkEq l b)), false)
      let some p := p | return none
      says := says || isProp
      parts := parts.push p
    if !says || parts.isEmpty then return none
    let some last := parts.back? | return none
    return some (← mkForallFVars xs (parts.pop.foldr (fun a b => mkApp2 (.const ``And []) a b) last))

/-- The proposition a definition is read as, and how it was made: `fields` (`fieldsOf`) or
`definition` (`definitionOf`). -/
def saidBy (d : DefinitionVal) : MetaM (Option (String × Expr)) := do
  if let some e ← fieldsOf d then return some ("fields", e)
  return (← definitionOf d).map (("definition", ·))

/-- Definitions the readings may name: what the written declarations use, in a fixed order. -/
def usedIn (env : Environment) (written : List Name) : Array Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut out : Array Name := #[]
  for n in written do
    let some ci := env.find? n | continue
    let vs := match ci with
      | .defnInfo d => d.value.getUsedConstants
      | _ => #[]
    for c in #[n] ++ ci.type.getUsedConstants ++ vs do
      if !seen.contains c then
        seen := seen.insert c
        out := out.push c
        -- the forms of the values a case distinction names
        if isMatcherName c then
          for d in ((env.find? c).map (·.type.getUsedConstants)).getD #[] do
            if !seen.contains d then
              seen := seen.insert d
              out := out.push d
    if let some info := getStructureInfo? env n then
      let some (.inductInfo i) := env.find? n | continue
      for c in i.ctors ++ (List.range info.fieldNames.size).filterMap (info.getProjFn? ·) do
        if !seen.contains c then
          seen := seen.insert c
          out := out.push c
  return out.qsort fun a b => a.toString < b.toString

/-- The words for Lean's own library (equality, order, lists, …), read from the compiled
module `Flowtract.Reading.Ja` on the search path, so that every project has them, also one
that imports no module of Flowtract. Empty if the module is not found: definitions are then
shown by their names, and nothing else changes. -/
def basics : IO (Array Entry) := do
  try
    let env ← importModules #[{ module := jaModule }] {}
    let v ← runCore env 0 (collect #[])
    -- with the words that name a field of a structure
    return (v.entries ++ (v.fieldWords.toArray.map (·.2))).qsort fun a b => a.name.toString < b.name.toString
  catch _ => return #[]

def catalogOf (basics : Array Entry) (env : Environment) (written : List Name)
    (targets : List Flowtract.Schema.Table := []) : IO (Except String Catalog) := do
  let v ← runCore env 0 do (← collect basics targets).withNames env (usedIn env written)
  match v.grammar with
  | none => return .error "the words of the vocabulary do not make a grammar"
  | some g => return .ok { vocabulary := v, grammar := g, index := Flowtract.Reading.Index.build g }

/-- The reading of one declaration: of its type if it is a theorem, of its body if it is a
definition. -/
def readDeclaration (cat : Catalog) (env : Environment) (n : Name) : IO (Option Reading) := do
  let some ci := env.find? n | return none
  if let some why := tooDeep? ci then return some { reasons := #[why], limited := true }
  let guarded (act : MetaM (Option Reading)) : IO (Option Reading) := do
    try runCore env readingLimit act
    catch e => return some { reasons := #[toString e] }
  match ci with
  | .thmInfo t => guarded do return some (← readOne cat n (withoutDefaults t.type))
  | .defnInfo d => guarded do
    let some (_, e) ← saidBy d | return none
    return some (← readOne cat n e true)
  | _ => return none

end Generator.Readings
