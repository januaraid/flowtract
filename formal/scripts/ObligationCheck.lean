import Flowtract
import FlowtractRegression
import FlowtractTools

/-!
# Rust obligation check (F0; CP-04, CP-05, F0-RV-05..07, RV-10..12)

Technical result (exit 1 on failure) and approval state are reported separately
(`TECHNICAL: PASS`, `APPROVAL: COMPLETE | PENDING n`), see `scripts/gate.sh`.

1. **Catalog**: every obligation's statement is a named constant of
   `Flowtract.Obligations.Stmt` mentioning the reference; no orphan statements.
2. **Mechanical identification (RV-05, RV-10)**: every definition of a specification module
   is classified. A computable definition is acceptable only if it is
   * registered (it is the reference of an obligation), or
   * *internal*: in the dependency closure of a registered reference **and not used by the
     statement of any proven property** (dependency alone never removes an obligation from a
     definition that properties talk about), or
   * exempted in `obligations/exemptions.tsv` (`kind name reason coveredBy rationale fingerprint`)
     with a valid reason, a rationale, the definition's **current** transitive fingerprint
     (a changed definition invalidates the exemption) and, for `coveredBy`, an obligation whose
     reference closure contains it. Each exemption needs an owner approval (kind `exemption`);
     a missing approval is an approval item. Stale and redundant exemptions fail.
     Supersession (F0.1): the ledger is append-only, so a changed exemption is a NEW line for
     the same name; the last line for a name is the effective one and needs its own approval
     (its subject digest differs unless the line is identical). Earlier lines are only checked
     for shape; their approvals stay valid records (not orphans) but authorize nothing.
3. **Evidence (RV-06, RV-07, RV-11)** from `obligations/evidence.tsv`
   (`obligationId level artifact implConstant rustSources translation tools leanRefFp statementFp artifactFp`).
   Scope (`obligations/scope.tsv`): `rustRoot` — the Rust sources of every piece of evidence
   must be exactly all files under it; `translationRoot` — the translation files of a formal
   proof must be exactly the modules under it reached from the implementation constant.
   Tools (`obligations/tools.tsv`): exactly the required set `lean rustc charon aeneas`, each
   once, non-empty and well-formed (`-` = unpinned: formal proofs rejected). Every referenced
   file must exist, whatever the recorded value. Pair lists must be well-formed, without
   duplicates or empty values. A formal proof is verified only if the theorem has exactly the
   type `Stmt.X impl`, allowed axioms, `impl` is declared in a recorded translation module and
   does not depend on the reference.
4. External obligations are listed as **UNVERIFIED**; the product line states that the
   correctness of the Rust product is **not established** by local obligation proofs.

Overrides for the controls: `FLOWTRACT_REPO`, `FLOWTRACT_EVIDENCE`, `FLOWTRACT_TOOLS`,
`FLOWTRACT_SCOPE`, `FLOWTRACT_EXEMPTIONS`, `FLOWTRACT_BASELINES` (approvals).
-/

open Lean Meta Elab Command FlowtractTools Flowtract.Obligations

def readText (p : System.FilePath) : IO String := do
  if ← p.pathExists then IO.FS.readFile p else return ""

def stmtNs : Name := `Flowtract.Obligations.Stmt

def isDerivedInstance (n : Name) : Bool :=
  n.components.any fun c => match c with
    | .str _ s => s.startsWith "instDecidableEq" || s.startsWith "instRepr"
    | _ => false

/-- generated | type | predicate | computable -/
def classifyDef (env : Environment) (n : Name) (ci : ConstantInfo) : MetaM String := do
  let prefixes := n.components.length
  let mut aux := false
  let mut p := n
  for _ in [0:prefixes] do
    if isAuxRecursor env p || isNoConfusion env p then aux := true
    p := p.getPrefix
  let ofNatEnum := match n with
    | .str q "ofNat" => (env.find? q).any (· matches .inductInfo _)
    | _ => false
  let last := match n with | .str _ l => l | _ => ""
  let auxName := last.startsWith "match_" || last.startsWith "proof_" || last.startsWith "eq_" ||
    ["ctorIdx", "toCtorIdx", "_unary", "_binary", "_mutual"].contains last
  if n.isInternal || aux || auxName || (env.getProjectionFnInfo? n).isSome || isDerivedInstance n || ofNatEnum then
    return "generated"
  forallTelescope ci.type fun _ b => do
    if b.isProp then return "predicate"
    if b.isSort then return "type"
    return "computable"

def parsePairs (s : String) : List (String × String) :=
  if s == "-" || s == "" then [] else
  (s.splitOn ",").filterMap fun kv => match kv.splitOn "=" with
    | [k, v] => some (k, v)
    | _ => none

def renderPairs (l : List (String × String)) : String :=
  if l.isEmpty then "-" else ",".intercalate (l.map fun (k, v) => s!"{k}={v}")


def requiredTools : List String := ["lean", "rustc", "charon", "aeneas"]
def exemptReasons : List String := ["referenceSemantics", "example", "regression", "specificationOnly", "coveredBy"]

def wellFormedToken (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => c.isAlphanum || "._+-/".toList.contains c)

/-- Strict pair list `k=v,k=v`; `-` is the empty list. -/
def strictPairs (s : String) : Except String (List (String × String)) := do
  if s == "-" then return []
  if s == "" then throw "empty list"
  let mut out : List (String × String) := []
  for kv in s.splitOn "," do
    match kv.splitOn "=" with
    | [k, v] =>
      unless wellFormedToken k && wellFormedToken v do throw s!"malformed pair '{kv}'"
      if out.any (·.1 == k) then throw s!"duplicate key '{k}'"
      out := out ++ [(k, v)]
    | _ => throw s!"malformed pair '{kv}'"
  return out

partial def listFiles (root : System.FilePath) (rel : String) : IO (List String) := do
  let mut out : List String := []
  for e in ← (root / rel).readDir do
    let r := if rel == "" then e.fileName else rel ++ "/" ++ e.fileName
    if ← e.path.isDir then out := out ++ (← listFiles root r)
    else out := out ++ [r]
  return out

def moduleFile (m : Name) : String := "formal/" ++ (m.toString.replace "." "/") ++ ".lean"

/-- Closure through constants declared in modules under `pfx` (translation scope). -/
partial def transClosure (env : Environment) (pfx : Name) (start : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := [start]
  while !todo.isEmpty do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      if (moduleOf env n).any pfx.isPrefixOf then
        if let some ci := env.find? n then
          for e in contentOf ci do todo := e.getUsedConstants.toList ++ todo
  return seen

#eval show CommandElabM Unit from do
  let env ← getEnv
  let repo : System.FilePath := (← IO.getEnv "FLOWTRACT_REPO").getD ".."
  let evPath : System.FilePath := (← IO.getEnv "FLOWTRACT_EVIDENCE").getD "obligations/evidence.tsv"
  let toolsPath : System.FilePath := (← IO.getEnv "FLOWTRACT_TOOLS").getD "obligations/tools.tsv"
  let scopePath : System.FilePath := (← IO.getEnv "FLOWTRACT_SCOPE").getD "obligations/scope.tsv"
  let exPath : System.FilePath := (← IO.getEnv "FLOWTRACT_EXEMPTIONS").getD "obligations/exemptions.tsv"
  let blDir : System.FilePath := (← IO.getEnv "FLOWTRACT_BASELINES").getD "baselines"
  let mut errors : Array String := #[]
  let mut pending : Array String := #[]
  let approvals ← match FlowtractTools.Ledger.parseApprovals (← readText (blDir / "approvals.tsv")) with
    | .ok a => pure a
    | .error e => throwError s!"OBLIGATION CHECK FAILED: {e}"
  let cat := Flowtract.Obligations.catalog
  -- 1. catalog statements
  let some (.defnInfo catInfo) := env.find? ``Flowtract.Obligations.catalog | throwError "catalog missing"
  let some (_, elems) := catInfo.value.listLit? | throwError "catalog is not a list literal"
  if elems.length != cat.length then errors := errors.push "catalog literal/value length mismatch"
  let mut stmtOf : Std.HashMap String Name := {}
  for (o, e) in cat.zip elems do
    let args : Array Lean.Expr := Lean.Expr.getAppArgs e
    match (args[5]? : Option Lean.Expr) with
    | some (Lean.Expr.const s []) =>
      if !stmtNs.isPrefixOf s then errors := errors.push s!"{o.id}: statement {s} not in {stmtNs}"
      match env.find? s with
      | some (.defnInfo d) =>
        unless d.value.getUsedConstants.contains o.leanRef do
          errors := errors.push s!"{o.id}: statement {s} does not mention {o.leanRef}"
      | _ => errors := errors.push s!"{o.id}: statement {s} is not a definition"
      stmtOf := stmtOf.insert o.id s
    | _ => errors := errors.push s!"{o.id}: statement is not a named constant"
    unless env.contains o.leanRef do errors := errors.push s!"{o.id}: missing reference {o.leanRef}"
  for (n, ci) in env.constants.toList do
    if stmtNs.isPrefixOf n && (ci matches .defnInfo _) && !n.isInternal then
      unless stmtOf.toList.any (·.2 == n) do errors := errors.push s!"orphan statement {n}"
  -- 2. mechanical identification
  let registered := cat.map (·.leanRef)
  let mut closureOf : Std.HashMap String NameSet := {}
  let mut covered : Std.HashMap Name String := {}
  for o in cat do
    if let some ci := env.find? o.leanRef then
      let cl := (depClosure env (contentOf ci)).insert o.leanRef
      closureOf := closureOf.insert o.id cl
      for d in cl.toList do
        unless covered.contains d do covered := covered.insert d o.id
  let props ← liftCoreM catalog
  let mut stmtUsed : NameSet := {}
  for p in props do
    if let some ci := env.find? p then
      for c in ci.type.getUsedConstants do stmtUsed := stmtUsed.insert c
  let exRows := FlowtractTools.Ledger.rows (← readText exPath)
  -- supersession: the last line for a name is effective (F0.1)
  let mut lastIdx : Std.HashMap String Nat := {}
  for (row, i) in exRows.zipIdx do
    lastIdx := lastIdx.insert (row.getD 1 "") i
  let effective := fun (i : Nat) (row : List String) => lastIdx.get? (row.getD 1 "") == some i
  let exMods := (exRows.zipIdx.filter (fun (row, i) => effective i row && row.headD "" == "module")).map
    (fun (row, _) => (row.getD 1 "").toName)
  let exemptMod := fun (m : Name) => exMods.any (·.isPrefixOf m)
  let mut fpc : FpState := {}
  let mut modDefs : Std.HashMap Name (Array Name) := {}
  let mut computable : NameSet := {}
  let mut cls : Std.HashMap Name String := {}
  let mut counts : Std.HashMap String Nat := {}
  for (n, ci) in env.constants.toList do
    let some m := moduleOf env n | continue
    unless (`Flowtract).isPrefixOf m do continue
    let .defnInfo _ := ci | continue
    for em in exMods do
      if em.isPrefixOf m then modDefs := modDefs.insert em ((modDefs.getD em #[]).push n)
    if exemptMod m then continue
    let k ← liftTermElabM (classifyDef env n ci)
    if k == "computable" then
      computable := computable.insert n
      let c := if registered.contains n then "registered"
        else match covered.get? n with
          | some o => if stmtUsed.contains n then s!"statement-used:{o}" else s!"internal:{o}"
          | none => "uncovered"
      cls := cls.insert n c
    else counts := counts.insert k (counts.getD k 0 + 1)
  -- exemption ledger
  let mut exempted : NameSet := {}
  let mut exDigests : Array String := #[]
  let mut supersededDigests : Array String := #[]
  for (row, idx) in exRows.zipIdx do
    if !effective idx row then
      if row.length == 6 then
        supersededDigests := supersededDigests.push (sha (FlowtractTools.Ledger.subject "exemption" row))
        IO.println s!"exemption-superseded	{row.getD 0 ""}	{row.getD 1 ""}"
      else errors := errors.push s!"malformed exemption line: {row}"
      continue
    match row with
    | [kind, nm, reason, cov, rationale, fp] =>
      let n := nm.toName
      unless exemptReasons.contains reason do errors := errors.push s!"exemption {nm}: unknown reason {reason}"
      if FlowtractTools.Ledger.trimS rationale == "" || rationale == "-" then
        errors := errors.push s!"exemption {nm}: rationale required"
      let mut fpNow := "absent"
      if kind == "module" then
        let defs := modDefs.getD n #[]
        if defs.isEmpty then errors := errors.push s!"exemption module {nm}: no definitions (stale)"
        let mut lines : Array String := #[]
        for d in defs do
          let (f, s2) ← liftCoreM ((refFingerprint d).run fpc)
          fpc := s2
          lines := lines.push s!"{d} {f}"
        fpNow := sha (String.join ((lines.qsort (· < ·)).toList.map serStr))
        unless ["example", "regression", "specificationOnly"].contains reason do
          errors := errors.push s!"exemption module {nm}: reason {reason} not allowed for modules"
      else if kind == "definition" then
        if !computable.contains n then
          errors := errors.push s!"exemption {nm}: not a computable specification definition (stale)"
        else
          let (f, s2) ← liftCoreM ((refFingerprint n).run fpc)
          fpc := s2
          fpNow := f
          match cls.getD n "" with
          | "registered" => errors := errors.push s!"exemption {nm}: definition is registered (stale)"
          | c =>
            if c.startsWith "internal:" then errors := errors.push s!"exemption {nm}: not needed (internal helper) (stale)"
          if reason == "coveredBy" then
            match closureOf.get? cov with
            | some cl => unless cl.contains n do errors := errors.push s!"exemption {nm}: {cov} does not contain it"
            | none => errors := errors.push s!"exemption {nm}: unknown obligation {cov}"
          else if cov != "-" then errors := errors.push s!"exemption {nm}: coveredBy only with reason coveredBy"
          exempted := exempted.insert n
      else errors := errors.push s!"exemption {nm}: unknown kind {kind}"
      IO.println s!"exemption-current\t{kind}\t{nm}\t{fpNow}"
      if fp != fpNow then
        errors := errors.push s!"exemption {nm}: fingerprint differs from the current definition (exemption invalid; re-approve)"
      else
        let dg := sha (FlowtractTools.Ledger.subject "exemption" row)
        exDigests := exDigests.push dg
        if (FlowtractTools.Ledger.approvalFor approvals "exemption" dg).isNone then
          pending := pending.push s!"exemption {nm} (subject sha256 {dg})"
    | _ => errors := errors.push s!"malformed exemption line: {row}"
  for a in approvals do
    if a.kind == "exemption" && !exDigests.contains a.digest && !supersededDigests.contains a.digest then
      errors := errors.push s!"approval {a.id}: approves no exemption in the ledger"
  let mut rows : Array String := #[]
  let mut unregistered : Nat := 0
  for (n, c) in cls.toList do
    let final := if c == "registered" || c.startsWith "internal:" then c
      else if exempted.contains n then s!"exempt"
      else
        if c.startsWith "statement-used:" then
          s!"UNREGISTERED (proven properties mention it; dependency of {c.drop 15} alone is not enough)"
        else "UNREGISTERED"
    if final.startsWith "UNREGISTERED" then
      unregistered := unregistered + 1
      errors := errors.push s!"unregistered computable definition {n}: {final}"
    let key := (final.splitOn ":").headD final |>.splitOn " " |>.headD final
    counts := counts.insert key (counts.getD key 0 + 1)
    rows := rows.push s!"def\t{n}\t{final}"
  for r in rows.qsort (· < ·) do IO.println r
  -- 3. evidence
  let mut scope : List (String × String) := []
  for row in FlowtractTools.Ledger.rows (← readText scopePath) do
    match row with
    | [k, v] =>
      unless ["rustRoot", "translationRoot"].contains k && wellFormedToken v do errors := errors.push s!"scope: malformed {row}"
      if scope.any (·.1 == k) then errors := errors.push s!"scope: duplicate {k}"
      scope := scope ++ [(k, v)]
    | _ => errors := errors.push s!"scope: malformed {row}"
  for k in ["rustRoot", "translationRoot"] do
    unless scope.any (·.1 == k) do errors := errors.push s!"scope: {k} missing"
  let rustRoot := (scope.lookup "rustRoot").getD "rust"
  let transRoot := (scope.lookup "translationRoot").getD "formal/Translated"
  let transPfx : Name := ((transRoot.dropPrefix "formal/").toString.replace "/" ".").toName
  let mut pins : List (String × String) := []
  for row in FlowtractTools.Ledger.rows (← readText toolsPath) do
    match row with
    | [k, v] =>
      unless requiredTools.contains k do errors := errors.push s!"tools: unknown tool {k}"
      unless wellFormedToken v do errors := errors.push s!"tools: empty or malformed value for {k}"
      if pins.any (·.1 == k) then errors := errors.push s!"tools: duplicate {k}"
      pins := pins ++ [(k, v)]
    | _ => errors := errors.push s!"tools: malformed line {row}"
  for k in requiredTools do
    unless pins.any (·.1 == k) do errors := errors.push s!"tools: required tool {k} missing"
  if pins.lookup "lean" != some Lean.versionString then errors := errors.push s!"tools: lean pin differs from {Lean.versionString}"
  let toolsNow := renderPairs (requiredTools.map fun k => (k, (pins.lookup k).getD "?"))
  let rustFiles ← do
    let p := repo / rustRoot
    if ← p.isDir then pure ((← listFiles repo rustRoot).toArray.qsort (· < ·)).toList else pure []
  let mut checked : Std.HashMap String (List Checked) := {}
  let evRows := FlowtractTools.Ledger.rows (← readText evPath)
  for row in evRows do
    match row with
    | [oid, lvl, art, impl, srcs, trans, tools, refFp, stFp, artFp] =>
      let some o := cat.find? (·.id == oid) | errors := errors.push s!"evidence for unknown obligation {oid}"; continue
      let some stmt := stmtOf.get? oid | continue
      let level? : Option AssuranceLevel := match lvl with
        | "formalProof" => some .formalProof | "differentialTest" => some .differentialTest
        | "manualReview" => some .manualReview | _ => none
      let some level := level? | errors := errors.push s!"evidence {oid}: unknown level {lvl}"; continue
      let mut verified := true
      let rej := fun (m : String) (errs : Array String) => errs.push s!"evidence {oid}: {m}"
      let digestNow := fun (pairs : List (String × String)) => do
        let mut out : List (String × String) := []
        let mut missing : List String := []
        for (p, _) in pairs do
          let f := repo / p
          if ← f.pathExists then out := out ++ [(p, ← textDigest f)] else missing := missing ++ [p]
        return (renderPairs out, missing)
      -- tools
      match strictPairs tools with
      | .error m => errors := rej s!"tools: {m}" errors; verified := false
      | .ok tp =>
        unless tp.length == requiredTools.length && requiredTools.all (fun k => tp.any (·.1 == k)) do
          errors := rej "tools must name exactly lean, rustc, charon, aeneas" errors; verified := false
      -- Rust sources
      let mut srcNow := "missing"
      match strictPairs srcs with
      | .error m => errors := rej s!"rust sources: {m}" errors; verified := false
      | .ok sp =>
        let names := (sp.map (·.1)).toArray.qsort (· < ·) |>.toList
        let want := rustFiles
        let wantS := want.toArray.qsort (· < ·) |>.toList
        if wantS.isEmpty then errors := rej s!"rust sources: no files under {rustRoot}" errors; verified := false
        else if names != wantS then
          errors := rej s!"rust sources must be exactly all files under {rustRoot}: {wantS}" errors; verified := false
        let (d, miss) ← digestNow sp
        unless miss.isEmpty do errors := rej s!"missing files {miss} (never valid evidence)" errors; verified := false
        srcNow := d
      -- artifact and translation
      let mut artNow := "missing"
      let mut transNow := "-"
      if level == .formalProof then
        if pins.any (·.2 == "-") then errors := rej "formal proof with unpinned tools" errors; verified := false
        let thm := art.toName
        let implN := impl.toName
        match env.find? thm with
        | some (.thmInfo t) =>
          let (f, s3) ← liftCoreM ((fingerprint thm).run fpc)
          fpc := s3
          artNow := sha (f.statement ++ f.deps)
          unless t.type == .app (.const stmt []) (.const implN []) do
            errors := rej s!"theorem {thm} does not have type {stmt} {implN}" errors; verified := false
          for a in f.axioms do
            unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
              errors := rej s!"{thm} uses axiom {a}" errors; verified := false
        | _ => errors := rej s!"proof theorem {thm} not found" errors; verified := false
        match env.find? implN with
        | some ici =>
          let im := moduleOf env implN
          unless im.any transPfx.isPrefixOf do
            errors := rej s!"{implN} is not declared in a translation module under {transPfx}" errors; verified := false
          if ((depClosure env (contentOf ici)).insert implN).contains o.leanRef then
            errors := rej s!"{implN} depends on the reference {o.leanRef}" errors; verified := false
          let mods := (transClosure env transPfx implN).toList.filterMap (moduleOf env ·)
            |>.filter transPfx.isPrefixOf |>.eraseDups
          let wantT := (mods.map moduleFile).toArray.qsort (· < ·) |>.toList
          match strictPairs trans with
          | .error m => errors := rej s!"translation: {m}" errors; verified := false
          | .ok tp =>
            let names := (tp.map (·.1)).toArray.qsort (· < ·) |>.toList
            if names != wantT then
              errors := rej s!"translation files must be exactly {wantT}" errors; verified := false
            let (d, miss) ← digestNow tp
            unless miss.isEmpty do errors := rej s!"missing files {miss} (never valid evidence)" errors; verified := false
            transNow := d
        | none => errors := rej s!"implementation {implN} not found" errors; verified := false
      else
        unless trans == "-" && impl == "-" do errors := rej "tests and reviews carry no translation or implementation" errors; verified := false
        match strictPairs art with
        | .ok [(p, _)] =>
          let (d, miss) ← digestNow [(p, "")]
          if miss.isEmpty then artNow := d
          else errors := rej s!"report {p} missing (never valid evidence)" errors; verified := false
        | _ => errors := rej "report must be one path=sha256" errors; verified := false
      let refNow ← liftCoreM ((refFingerprint o.leanRef).run' {})
      let stNow ← liftCoreM ((refFingerprint stmt).run' {})
      let recArt := if level == .formalProof then artFp else art
      let recorded : Binding := ⟨oid, refFp, stFp, recArt, srcs, trans, tools⟩
      let current : Binding := ⟨oid, refNow, stNow, artNow, srcNow, transNow, toolsNow⟩
      let c : Checked := ⟨⟨level, recorded⟩, current, verified⟩
      checked := checked.insert oid ((checked.getD oid []) ++ [c])
      let diffs := [("leanRef", refFp != refNow), ("statement", stFp != stNow), ("artifact", recArt != artNow),
        ("rustSources", srcs != srcNow), ("translation", trans != transNow), ("tools", tools != toolsNow)]
        |>.filter (·.2) |>.map (·.1)
      IO.println s!"evidence\t{oid}\t{lvl}\tverified={verified}\tstale={diffs}"
      IO.println s!"current-binding\t{oid}\t{refNow}\t{stNow}\t{artNow}\t{srcNow}\t{transNow}\t{toolsNow}"
    | _ => errors := errors.push s!"malformed evidence line: {row}"
  let mut stCounts : Std.HashMap String Nat := {}
  let mut statuses : List Status := []
  for o in cat do
    let st := status (checked.getD o.id [])
    statuses := statuses ++ [st]
    let fpNow ← liftCoreM ((refFingerprint o.leanRef).run' {})
    let shown := if st == .proved then "Status.proved (local obligation proof; conditional on EXT-*)" else reprStr st
    IO.println s!"obligation\t{o.id}\t{o.leanRef}\t{reprStr o.form}\t{o.phase}\t{fpNow}\t{shown}"
    stCounts := stCounts.insert (reprStr st) (stCounts.getD (reprStr st) 0 + 1)
  for (i, d) in externalObligations do IO.println s!"external\t{i}\tUNVERIFIED\t{d}"
  let established := productCorrectnessEstablished statuses false
  IO.println s!"PRODUCT CORRECTNESS: {if established then "ESTABLISHED" else "NOT ESTABLISHED"} (local obligation proofs only; external obligations unverified; final integration F6 not done)"
  logInfo s!"obligations {cat.length}, classes {counts.toList}, unregistered {unregistered}, exemptions {exRows.length}, evidence {evRows.length}, status {stCounts.toList}, external obligations {externalObligations.length} (unverified), violations {errors.size}"
  unless errors.isEmpty do
    throwError s!"OBLIGATION CHECK FAILED:\n{"\n".intercalate errors.toList}"
  logInfo "TECHNICAL: PASS"
  if pending.isEmpty then logInfo "APPROVAL: COMPLETE"
  else
    logInfo s!"APPROVAL: PENDING {pending.size}"
    for p in pending do logInfo s!"pending: {p}"
