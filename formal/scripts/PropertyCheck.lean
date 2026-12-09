import Flowtract
import FlowtractTools

/-!
# Property preservation check (F0; CP-01, F0-RV-01..04)

Inputs (all under `baselines/`, overridable with `FLOWTRACT_BASELINES=<dir>` for the
negative controls): `registry.tsv`, `approvals.tsv`, `changes.tsv` and the baseline files.

1. **Ledger** (`FlowtractTools.Ledger`): approvals are structurally valid; the registry is one
   chain; every registry entry's file matches its registered SHA-256, entry count (> 0),
   header, order and format. Every non-genesis entry must be approved (subject digest of the
   entry). The genesis entry may be *pending* only while the ledger has never approved any
   baseline (bootstrap); this is reported as `approval PENDING`, never as approved. The active
   entry's toolchain and manifest must equal the current ones (§2.3).
2. **Preservation** against the active baseline: for each id either all three fingerprints
   are unchanged, or there is exactly one change record for it that is approved and valid:
   * `recordId bridged baselineId propertyId newPropertyId frozenTheorem bridge maps description reason`
     — checked by `FlowtractTools.Bridge` (typed bridge, agreements, embeddings);
   * `recordId retired baselineId propertyId - - - - description reason`.
   The approval subject of a record binds the record fields, the baseline fingerprints of the
   property (old version), the current fingerprints or absence of the property (new version),
   and for bridges everything the bridge check established.
3. Orphan approvals (approving no subject in the ledger) are rejected.
New catalog theorems are reported; they enter the next approved baseline.
The source-commit reproduction of the active baseline is `scripts/BaselineReproduce.sh`.
-/

open Lean Elab Command FlowtractTools FlowtractTools.Ledger

def readText (p : System.FilePath) : IO String := do
  if ← p.pathExists then IO.FS.readFile p else return ""

#eval show CommandElabM Unit from do
  let dir : System.FilePath := (← IO.getEnv "FLOWTRACT_BASELINES").getD "baselines"
  let mut errors : Array String := #[]
  let approvals ← match parseApprovals (← readText (dir / "approvals.tsv")) with
    | .ok a => pure a
    | .error e => throwError s!"PROPERTY CHECK FAILED: {e}"
  errors := errors ++ (validateApprovals approvals).toArray
  let registry ← match parseRegistry (← readText (dir / "registry.tsv")) with
    | .ok r => pure r
    | .error e => throwError s!"PROPERTY CHECK FAILED: {e}"
  let active ← match activeEntry registry with
    | .ok a => pure a
    | .error e => throwError s!"PROPERTY CHECK FAILED: {e}"
  let mut usedDigests : Array String := #[]
  -- 1. registry entries: integrity and approval
  let everApprovedBaseline := approvals.any (·.kind == "baseline")
  let mut activeBase : Option Baseline := none
  let mut approvalNote := ""
  for e in registry do
    let path := dir / e.file
    unless ← path.pathExists do errors := errors.push s!"baseline {e.id}: file {e.file} missing"; continue
    let fileSha ← textDigest path
    match parseBaseline (← IO.FS.readFile path) with
    | .error m => errors := errors.push s!"baseline {e.id}: {m}"
    | .ok b =>
      errors := errors ++ (checkBaseline e fileSha b).toArray
      if e.id == active.id then activeBase := some b
    let dg := e.subjectDigest
    usedDigests := usedDigests.push dg
    match approvalFor approvals "baseline" dg with
    | some a => if e.id == active.id then approvalNote := s!"approved {a.id}"
    | none =>
      if e.supersedes == "-" && registry.length == 1 && !everApprovedBaseline then
        approvalNote := s!"PENDING (bootstrap; subject sha256 {dg})"
        logInfo s!"baseline {e.id} subject (canonical): {subject "baseline" e.fields}"
      else
        errors := errors.push s!"baseline {e.id}: not approved (subject sha256 {dg})"
  let manifest ← fileDigest "lake-manifest.json"
  if active.toolchain != toolchainId then
    errors := errors.push s!"active baseline {active.id}: toolchain '{active.toolchain}' != current '{toolchainId}' (regenerate, §2.3)"
  if active.manifest != manifest then
    errors := errors.push s!"active baseline {active.id}: manifest digest differs from current lake-manifest.json"
  let some base := activeBase | throwError s!"PROPERTY CHECK FAILED:\n{"\n".intercalate errors.toList}"
  -- 2. change records
  let changeRows := rows (← readText (dir / "changes.tsv"))
  let env ← getEnv
  let mut ok := 0
  let mut bridged := 0
  let mut retired := 0
  let mut seen : NameSet := {}
  let mut recIds : List String := []
  let mut fpCache : FpState := {}
  for row in changeRows do
    let rid := row.headD "?"
    if recIds.contains rid then errors := errors.push s!"change {rid}: duplicate record id"
    recIds := rid :: recIds
    match row with
    | [_, _, bid, _, _, _, _, _, _, _] =>
      unless registry.any (·.id == bid) do errors := errors.push s!"change {rid}: unknown baseline {bid}"
    | _ => errors := errors.push s!"change {rid}: malformed record ({row.length} columns, 10 required)"
  for (idS, st, dep, ax) in base.lines do
    let id := idS.toName
    seen := seen.insert id
    let (current, s') ← liftCoreM ((do
      if env.contains id then return some (← fingerprint id) else return none) |>.run fpCache)
    fpCache := s'
    let axNow := current.map (fun f => ",".intercalate (f.axioms.map toString))
    let same := match current with
      | some f => f.statement == st && f.deps == dep && axNow == some ax
      | none => false
    let recs := changeRows.filter (fun r => r.length == 10 && r[2]! == active.id && r[3]! == idS)
    if same then
      ok := ok + 1
      unless recs.isEmpty do errors := errors.push s!"{idS}: change record for an unchanged property"
      continue
    match recs with
    | [] =>
      let why := match current with
        | none => "missing"
        | some f =>
          (if f.statement != st then "statement " else "") ++
          (if f.deps != dep then "dependencies " else "") ++
          (if axNow != some ax then s!"axioms({ax} -> {axNow.getD ""}) " else "")
      errors := errors.push s!"{idS}: changed without record: {why}"
    | [r] =>
      let rid := r[0]!
      let kind := r[1]!
      let desc := r[8]!
      let reason := r[9]!
      if trimS desc == "" || desc == "-" || trimS reason == "" || reason == "-" then
        errors := errors.push s!"change {rid}: description and reason are required"
      let newState := match current with
        | some f => s!"{f.statement} {f.deps} {axNow.getD ""}"
        | none => "absent"
      let mut facts : List String := []
      let mut recErr : Array String := #[]
      if kind == "bridged" then
        let newId := r[4]!.toName
        match Bridge.parseMaps r[7]! with
        | .error m => recErr := recErr.push s!"change {rid}: {m}"
        | .ok maps =>
          let out ← liftTermElabM (Bridge.check {
            ns := active.frozenNs.toName, propertyId := id, baseStatement := st, baseDeps := dep,
            frozenThm := r[5]!.toName, newThm := newId, bridge := r[6]!.toName, maps })
          recErr := recErr ++ out.errors.map (s!"change {rid}: " ++ ·)
          facts := out.facts.toList
      else if kind == "retired" then
        unless r[4]! == "-" && r[5]! == "-" && r[6]! == "-" && r[7]! == "-" do
          recErr := recErr.push s!"change {rid}: retired records carry no bridge fields"
      else recErr := recErr.push s!"change {rid}: unknown kind {kind}"
      let subj := subject "change" (r ++ [s!"old {st} {dep} {ax}", s!"current {newState}"] ++ facts)
      let dg := sha subj
      usedDigests := usedDigests.push dg
      if approvalFor approvals "change" dg |>.isNone then
        recErr := recErr.push s!"change {rid}: not approved (subject sha256 {dg})"
        logInfo s!"change {rid} subject (canonical): {subj}"
      if recErr.isEmpty then
        if kind == "bridged" then bridged := bridged + 1 else retired := retired + 1
        logInfo s!"accepted {kind} {idS} ({rid})"
      errors := errors ++ recErr
    | _ => errors := errors.push s!"{idS}: more than one change record"
  for r in changeRows do
    if r.length == 10 && r[2]! == active.id && !seen.contains r[3]!.toName then
      errors := errors.push s!"change {r[0]!}: property {r[3]!} is not in baseline {active.id}"
  -- 3. orphan approvals
  for a in approvals do
    unless usedDigests.contains a.digest do
      errors := errors.push s!"approval {a.id}: approves no subject in the ledger"
  let names ← liftCoreM catalog
  let added := names.filter (fun n => !seen.contains n)
  logInfo s!"baseline {active.id} ({base.lines.length} entries, approval {approvalNote}): unchanged {ok}, bridged {bridged}, retired {retired}, new {added.length}, violations {errors.size}"
  for n in added do logInfo s!"new: {n}"
  unless errors.isEmpty do
    throwError s!"PROPERTY CHECK FAILED:\n{"\n".intercalate errors.toList}"
