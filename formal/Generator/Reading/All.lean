import Generator.Reading.Check

/-!
# The readings of a catalog

One vocabulary and one grammar for all declarations, then one reading for each proposition
and one for each definition whose body can be read.
-/

open Lean Meta

namespace Generator.Readings

/-- Work a single reading may take (in the unit of Lean's `maxHeartbeats`, which counts
allocations and not time, so that the limit does not depend on the machine). -/
def readingLimit : Nat := 50000000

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
  if sizeUpTo 400 v > 400 then return none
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

def catalogOf (env : Environment) (written : List Name) : IO (Except String Catalog) := do
  let v ← runCore env 0 do (← collect).withNames env (usedIn env written)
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
  | .thmInfo t => guarded do return some (← readOne cat n t.type)
  | .defnInfo d => guarded do
    let some e ← definitionOf d | return none
    return some (← readOne cat n e true)
  | _ => return none

end Generator.Readings
