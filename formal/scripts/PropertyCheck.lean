import Flowtract
import FlowtractRegression
import FlowtractTools

/-!
# Property preservation check (F0; CP-01, F0-RV-01..04, RV-08, RV-12)

Inputs under `baselines/` (override `FLOWTRACT_BASELINES=<dir>` for the controls):
`registry.tsv`, `approvals.tsv`, `changes.tsv` and the baseline files.

**Technical result** (exit 1 on failure) and **approval state** are reported separately
(F0-RV-12): the last lines are `TECHNICAL: PASS` and `APPROVAL: COMPLETE` or
`APPROVAL: PENDING <n>` followed by the pending items. `scripts/gate.sh` turns this into
exit codes for CI and phase transitions.

1. **Ledger.** Approvals are structurally valid and none is orphaned. The registry is one
   chain genesis → … → head. Every entry's file matches its registered digest, count (> 0),
   header, order and format. Every entry except the head must be approved; the head may be
   pending (genesis bootstrap, or a *proposed* successor), which is an approval item, never
   reported as approved.
2. **Live target.** `L` = the last approved entry (the genesis while it is pending). Its
   toolchain and manifest must equal the current ones. Every property of `L` is unchanged in
   the current tree or has exactly one valid record against `L` (bridged: checked live by
   `FlowtractTools.Bridge`, and the record's facts digest and new version must equal what the
   check computes now; retired: the recorded new version must equal the current state).
   A record that is valid but not yet approved is an approval item.
3. **Generations (F0-RV-08).** For every pair of consecutive entries `A → B` (approved or a
   proposed head): every property of `A` is either present in `B` with the same three
   fingerprints, or has an approved record against `A` (for the proposed head: a valid
   record, whose approval is an approval item) whose recorded new version is what `B`
   contains (bridged: `newPropertyId` with the recorded fingerprints; retired: the recorded
   state or absence). Approving `B` alone never justifies a lost property. Records of earlier
   transitions stay in the ledger and are re-verified from the ledgers alone (their subjects
   are recomputable). A proposed head must describe the current tree exactly.
4. Within one transition every frozen type has one embedding (F0-RV-09).
-/

open Lean Elab Command FlowtractTools FlowtractTools.Ledger

def readText (p : System.FilePath) : IO String := do
  if ← p.pathExists then IO.FS.readFile p else return ""

def fpState (f : Fingerprint) : String × String × String :=
  (f.statement, f.deps, ",".intercalate (f.axioms.map toString))

#eval show CommandElabM Unit from do
  let dir : System.FilePath := (← IO.getEnv "FLOWTRACT_BASELINES").getD "baselines"
  let mut errors : Array String := #[]
  let mut pending : Array String := #[]
  let approvals ← match parseApprovals (← readText (dir / "approvals.tsv")) with
    | .ok a => pure a
    | .error e => throwError s!"PROPERTY CHECK FAILED: {e}"
  errors := errors ++ (validateApprovals approvals).toArray
  let registry ← match parseRegistry (← readText (dir / "registry.tsv")) with
    | .ok r => pure r
    | .error e => throwError s!"PROPERTY CHECK FAILED: {e}"
  let chain ← match chainOf registry with
    | .ok c => pure c
    | .error e => throwError s!"PROPERTY CHECK FAILED: {e}"
  let mut usedDigests : Array String := #[]
  -- 1. registry entries: integrity and approval
  let mut bases : Std.HashMap String Baseline := {}
  let mut approved : Std.HashMap String Bool := {}
  for e in chain do
    let path := dir / e.file
    unless ← path.pathExists do errors := errors.push s!"baseline {e.id}: file {e.file} missing"; continue
    let fileSha ← textDigest path
    match parseBaseline (← IO.FS.readFile path) with
    | .error m => errors := errors.push s!"baseline {e.id}: {m}"
    | .ok b =>
      errors := errors ++ (checkBaseline e fileSha b).toArray
      bases := bases.insert e.id b
    let dg := e.subjectDigest
    usedDigests := usedDigests.push dg
    approved := approved.insert e.id (approvalFor approvals "baseline" dg).isSome
  let head := chain.getLast!
  for e in chain do
    if !(approved.getD e.id false) then
      if e.id == head.id then
        pending := pending.push s!"baseline {e.id} (subject sha256 {e.subjectDigest})"
        logInfo s!"baseline {e.id} subject (canonical): {subject "baseline" e.fields}"
      else
        errors := errors.push s!"baseline {e.id}: not approved but superseded (a chain may only build on approved baselines)"
  let approvedEntries := chain.filter (approved.getD ·.id false)
  let live := (approvedEntries.getLast?).getD chain.head!
  let proposed : Option RegEntry := if head.id != live.id then some head else none
  let manifest ← fileDigest "lake-manifest.json"
  if live.toolchain != toolchainId then
    errors := errors.push s!"baseline {live.id}: toolchain '{live.toolchain}' != current '{toolchainId}' (regenerate, §2.3)"
  if live.manifest != manifest then
    errors := errors.push s!"baseline {live.id}: manifest digest differs from current lake-manifest.json"
  let some base := bases.get? live.id | throwError s!"PROPERTY CHECK FAILED:\n{"\n".intercalate errors.toList}"
  -- change records
  let recs : List ChangeRecord := (rows (← readText (dir / "changes.tsv"))).map (⟨·⟩)
  let mut recIds : List String := []
  for r in recs do
    if recIds.contains r.id then errors := errors.push s!"change {r.id}: duplicate record id"
    recIds := r.id :: recIds
    if r.row.length != 14 then errors := errors.push s!"change {r.id}: malformed record ({r.row.length} columns, 14 required)"
    unless chain.any (·.id == r.baseline) do errors := errors.push s!"change {r.id}: unknown baseline {r.baseline}"
    if trimS (r.get 8) == "" || r.get 8 == "-" || trimS (r.get 9) == "" || r.get 9 == "-" then
      errors := errors.push s!"change {r.id}: description and reason are required"
  let wellFormed := recs.filter (·.row.length == 14)
  -- 2. live comparison against `live`
  let env ← getEnv
  let mut ok := 0
  let mut bridged := 0
  let mut retired := 0
  let mut seen : NameSet := {}
  let mut fpCache : FpState := {}
  let mut liveEmb : List (Name × Name × String) := []
  for (idS, st, dep, ax) in base.lines do
    let id := idS.toName
    seen := seen.insert id
    let (current, s') ← liftCoreM ((do
      if env.contains id then return some (← fingerprint id) else return none) |>.run fpCache)
    fpCache := s'
    let same := match current with
      | some f => fpState f == (st, dep, ax)
      | none => false
    let mine := wellFormed.filter (fun r => r.baseline == live.id && r.property == idS)
    if same then
      ok := ok + 1
      unless mine.isEmpty do errors := errors.push s!"{idS}: change record for an unchanged property"
      continue
    match mine with
    | [] =>
      let why := match current with
        | none => "missing"
        | some f =>
          let (a, b, c) := fpState f
          (if a != st then "statement " else "") ++ (if b != dep then "dependencies " else "") ++
          (if c != ax then s!"axioms({ax} -> {c}) " else "")
      errors := errors.push s!"{idS}: changed without record: {why}"
    | [r] =>
      let mut recErr : Array String := #[]
      let mut factsNow := "-"
      let mut stateNow : String × String × String := ("absent", "-", "-")
      if r.kind == "bridged" then
        let newId := r.newProperty.toName
        if env.contains newId then
          let (f, s2) ← liftCoreM ((fingerprint newId).run fpCache)
          fpCache := s2
          stateNow := fpState f
        match Bridge.parseMaps (r.get 7) with
        | .error m => recErr := recErr.push s!"change {r.id}: {m}"
        | .ok maps =>
          for (t, e) in maps.embed do liveEmb := liveEmb ++ [(t, e, r.id)]
          let out ← liftTermElabM (Bridge.check {
            ns := live.frozenNs.toName, propertyId := id, baseStatement := st, baseDeps := dep,
            frozenThm := (r.get 5).toName, newThm := newId, bridge := (r.get 6).toName, maps })
          recErr := recErr ++ out.errors.map (s!"change {r.id}: " ++ ·)
          factsNow := sha (String.join (out.facts.toList.map serStr))
      else if r.kind == "retired" then
        unless r.get 4 == "-" && r.get 5 == "-" && r.get 6 == "-" && r.get 7 == "-" && r.factsSha == "-" do
          recErr := recErr.push s!"change {r.id}: retired records carry no bridge fields"
        if let some f := current then stateNow := fpState f
      else recErr := recErr.push s!"change {r.id}: unknown kind {r.kind}"
      logInfo s!"record-current\t{r.id}\t{stateNow.1}\t{stateNow.2.1}\t{stateNow.2.2}\t{factsNow}"
      if r.newState != stateNow then
        recErr := recErr.push s!"change {r.id}: recorded new version differs from the current one"
      if r.kind == "bridged" && r.factsSha != factsNow then
        recErr := recErr.push s!"change {r.id}: recorded facts digest differs from the bridge check"
      let dg := r.subjectDigest st dep ax
      usedDigests := usedDigests.push dg
      if recErr.isEmpty then
        if approvalFor approvals "change" dg |>.isNone then
          pending := pending.push s!"change {r.id} (subject sha256 {dg})"
          logInfo s!"change {r.id} subject (canonical): {subject "change" (r.row ++ [s!"old {st} {dep} {ax}"])}"
        if r.kind == "bridged" then bridged := bridged + 1 else retired := retired + 1
        logInfo s!"valid {r.kind} {idS} ({r.id})"
      errors := errors ++ recErr
    | _ => errors := errors.push s!"{idS}: more than one change record"
  for r in wellFormed do
    if r.baseline == live.id && !seen.contains r.property.toName then
      errors := errors.push s!"change {r.id}: property {r.property} is not in baseline {live.id}"
  -- 4. one embedding per frozen type in the live transition
  for (t, e, rid) in liveEmb do
    for (t2, e2, rid2) in liveEmb do
      if t == t2 && e != e2 then
        errors := errors.push s!"change {rid}/{rid2}: inconsistent embeddings {e} and {e2} for {t}"
  -- 3. generations
  let pairs := chain.zip chain.tail
  for (a, b) in pairs do
    let some ba := bases.get? a.id | continue
    let some bb := bases.get? b.id | continue
    let isProposed := proposed.any (·.id == b.id)
    let mut embs : List (Name × Name) := []
    let mut kept := 0
    let mut viaRec := 0
    for (idS, st, dep, ax) in ba.lines do
      if bb.lines.any (· == (idS, st, dep, ax)) then kept := kept + 1; continue
      match wellFormed.filter (fun r => r.baseline == a.id && r.property == idS) with
      | [r] =>
        let dg := r.subjectDigest st dep ax
        usedDigests := usedDigests.push dg
        let ok? := (approvalFor approvals "change" dg).isSome
        if !ok? && !isProposed then
          errors := errors.push s!"transition {a.id}->{b.id}: {idS} lost: record {r.id} not approved"
          continue
        let (ns, nd, nx) := r.newState
        let present := bb.lines.find? (·.1 == (if r.kind == "bridged" then r.newProperty else idS))
        let fits := match present with
          | some (_, s2, d2, x2) => ns == s2 && nd == d2 && nx == x2
          | none => r.kind == "retired" && ns == "absent"
        if !fits then
          errors := errors.push s!"transition {a.id}->{b.id}: {idS}: {b.id} does not contain the version recorded by {r.id}"
        else viaRec := viaRec + 1
        if r.kind == "bridged" then
          if let .ok maps := Bridge.parseMaps (r.get 7) then
            for (t, e) in maps.embed do
              if embs.any (fun p => p.1 == t && p.2 != e) then
                errors := errors.push s!"transition {a.id}->{b.id}: inconsistent embeddings for {t}"
              embs := (t, e) :: embs
      | [] => errors := errors.push s!"transition {a.id}->{b.id}: property {idS} lost without an approved record (approving {b.id} does not justify removal)"
      | _ => errors := errors.push s!"transition {a.id}->{b.id}: {idS}: more than one record"
    logInfo s!"transition {a.id}->{b.id}{if isProposed then " (proposed)" else ""}: kept {kept}, via records {viaRec}, of {ba.lines.length}"
  -- a proposed head must describe the current tree
  if let some p := proposed then
    if let some bp := bases.get? p.id then
      let names ← liftCoreM catalog
      let (fps, _) ← liftCoreM ((names.mapM fingerprint).run fpCache)
      let cur := fps.map (fun f => let (a, b, c) := fpState f; (toString f.id, a, b, c))
      if cur != bp.lines then
        errors := errors.push s!"proposed baseline {p.id} does not describe the current tree"
  -- orphan approvals
  for a in approvals do
    if a.kind != "exemption" && !usedDigests.contains a.digest then
      errors := errors.push s!"approval {a.id}: approves no subject in the ledger"
  let names ← liftCoreM catalog
  let added := names.filter (fun n => !seen.contains n)
  let liveNote := if approved.getD live.id false then "approved" else "PENDING"
  logInfo s!"baseline {live.id} ({base.lines.length} entries, {liveNote}): unchanged {ok}, bridged {bridged}, retired {retired}, new {added.length}, violations {errors.size}"
  for n in added do logInfo s!"new: {n}"
  unless errors.isEmpty do
    throwError s!"PROPERTY CHECK FAILED:\n{"\n".intercalate errors.toList}"
  logInfo "TECHNICAL: PASS"
  if pending.isEmpty then logInfo "APPROVAL: COMPLETE"
  else
    logInfo s!"APPROVAL: PENDING {pending.size}"
    for p in pending do logInfo s!"pending: {p}"
