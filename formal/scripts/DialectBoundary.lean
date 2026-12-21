import Lean
import Flowtract

/-!
Check of the boundary of the GoogleSQL area (`lake env lean scripts/DialectBoundary.lean`,
non-zero exit on a violation; a stage of `verify.sh commit`).

The semantics of GoogleSQL (values and types, NULL and three-valued logic, functions,
expressions and queries, run-time errors, DML) and the conversion from the answer of the
GoogleSQL analyzer are the modules below `Flowtract.GoogleSql` (docs/dialect-separation.md).
They are meant to be changed, checked and maintained on their own: they must not depend on
the parts of the specification that do not belong to the dialect (requirements, proof goals,
verification, reports, catalog, readings, reading of compiled artifacts, the translation step).

Checked here, on the compiled environment (the imports Lean actually recorded):

* every module of the area, with the two exceptions below, imports — directly or
  transitively — only modules of the area, `Flowtract.Core.Outcome` (outcomes of a run),
  `Flowtract.Proto.*` (the protobuf wire format), `Flowtract.Schema*` (the declared shapes of
  BigQuery tables; see the document for why it is not in the area) and
  `Flowtract.Adapter.Json` (the JSON value the schema declarations are read from), and
  modules of Lean itself;
* `Flowtract.GoogleSql.DmlEquiv` (the bridge that proves the GoogleSQL statements equal to the
  update model of `Flowtract.Pipeline`) imports, besides these, only `Flowtract.Pipeline`;
* `Flowtract.GoogleSql.Resolved.Examples` (examples on the fixture; not used by any definition)
  imports, besides these, only `Flowtract.Translate.Sound`.

This is a check of module structure, not a proof: it says nothing about what a definition
means, and Lean propositions cannot state which modules a module imports.
-/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let header := env.header
  let names := header.moduleNames
  let area : Name := `Flowtract.GoogleSql
  let leanItself (m : Name) : Bool :=
    (`Init).isPrefixOf m || (`Std).isPrefixOf m || (`Lean).isPrefixOf m || (`Lake).isPrefixOf m
  let base (m : Name) : Bool :=
    area.isPrefixOf m || m == `Flowtract.Core.Outcome || (`Flowtract.Proto).isPrefixOf m ||
      m == `Flowtract.Schema || (`Flowtract.Schema).isPrefixOf m || m == `Flowtract.Adapter.Json ||
      leanItself m
  let exceptions : List (Name × Name) :=
    [(`Flowtract.GoogleSql.DmlEquiv, `Flowtract.Pipeline),
     (`Flowtract.GoogleSql.Resolved.Examples, `Flowtract.Translate.Sound)]
  let importsOf (m : Name) : Array Name :=
    match names.idxOf? m with
    | some i => (header.moduleData[i]!).imports.map (·.module)
    | none => #[]
  let mut bad : Array String := #[]
  let mut checked := 0
  for m in names do
    unless area.isPrefixOf m do continue
    checked := checked + 1
    let extra := (exceptions.filter (·.1 == m)).map (·.2)
    -- direct imports
    for i in importsOf m do
      unless base i || extra.contains i do
        bad := bad.push s!"{m} imports {i}"
    -- transitive imports, through the modules that are not a stated exception
    let mut seen : Std.HashSet Name := {}
    let mut todo : Array Name := (importsOf m).filter (fun i => !extra.contains i)
    while h : todo.size > 0 do
      let i := todo.back
      todo := todo.pop
      if seen.contains i then continue
      seen := seen.insert i
      unless base i do
        bad := bad.push s!"{m} depends on {i}"
        continue
      for j in importsOf i do
        unless seen.contains j do todo := todo.push j
  if checked == 0 then
    logError "no module of the GoogleSQL area was found"
  else if bad.isEmpty then
    logInfo s!"GoogleSQL area: {checked} modules; imports within the boundary"
  else
    logError (String.intercalate "\n" (bad.toList.map ("boundary: " ++ ·)))
