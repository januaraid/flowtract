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

/-- The size (`sizeUpTo`) above which the value of a definition is not read: a longer value would
not be read in a line. Such a definition is reported as not read (`notReadWhy`), never left out
silently. -/
def readSizeLimit : Nat := 400

/-- Why a definition that the readings would otherwise state is not read, if it is not: its value
is over `readSizeLimit` (`definitionOf`, `fieldsOf`). A field of a structure and an instance are
never stated by a reading and are not reported. A definition over the limit is reported whatever
else would keep it from being read (recursion, for one): the size alone already does. -/
def notReadWhy (env : Environment) (n : Name) : Option String :=
  match env.find? n with
  | some (.defnInfo d) =>
    if (env.getProjectionFnInfo? d.name).isSome || isInstanceCore env d.name then none
    else if sizeUpTo readSizeLimit (stripM d.value) > readSizeLimit then
      some s!"値が大きすぎるため読み下しを作らなかった（項の大きさが上限 {readSizeLimit} を超える）"
    else none
  | _ => none

def runCore {α : Type} (env : Environment) (limit : Nat) (act : MetaM α) : IO α := do
  let (r, _) ← act.run'.toIO
    { fileName := "<catalog>", fileMap := default, maxHeartbeats := limit, maxRecDepth := 4096 } { env }
  return r

/-- What a definition says, as a proposition about it: `∀ parameters, (c parameters ↔ body)`,
or `=` for a value. Nothing for a definition by recursion (its compiled body is not what was
written) and for one that is too long to read in a line. -/
def definitionOf (d : DefinitionVal) : MetaM (Option Expr) := do
  let env ← getEnv
  -- a field of a structure, and an instance
  if (env.getProjectionFnInfo? d.name).isSome || isInstanceCore env d.name then return none
  let v := stripM d.value
  if sizeUpTo readSizeLimit v > readSizeLimit then return none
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
  if sizeUpTo readSizeLimit v > readSizeLimit then return none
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

def catalogOf (basics : Array Entry) (env : Environment) (written : List Name) : IO (Except String Catalog) := do
  let v ← runCore env 0 do (← collect basics).withNames env (usedIn env written)
  match v.grammar with
  | none => return .error "the words of the vocabulary do not make a grammar"
  | some g => return .ok { vocabulary := v, grammar := g, index := Flowtract.Reading.Index.build g }

/-- The reading of one declaration: of its type if it is a theorem, of its body if it is a
definition. -/
def readDeclaration (cat : Catalog) (env : Environment) (n : Name) : IO (Option Reading) := do
  let some ci := env.find? n | return none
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
