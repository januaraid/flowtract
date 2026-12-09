import Flowtract
import FlowtractTools

/-!
# Rust obligation check (F0; CP-04, CP-05, F0-RV-05..07)

1. **Catalog**: every obligation's statement is a named constant of
   `Flowtract.Obligations.Stmt` that mentions the reference definition; no orphan statements.
2. **Mechanical identification (RV-05)**: every definition of a specification module is
   classified as generated, type, predicate or computable. Every computable definition must
   be registered, covered (in the dependency closure of a registered reference) or exempted
   (`Obligations.exemptions`/`exemptModules`); stale or redundant exemptions fail.
3. **Evidence (RV-06, RV-07)** from `obligations/evidence.tsv` (override `FLOWTRACT_EVIDENCE`;
   tool pins `obligations/tools.tsv`, override `FLOWTRACT_TOOLS`; paths are relative to the
   repository root, override `FLOWTRACT_REPO`). Columns:
   `obligationId level artifact implConstant rustSources translation tools leanRefFp statementFp artifactFp`
   with `level ∈ formalProof|differentialTest|manualReview`; `artifact` is the proof theorem
   (formal proofs) or `path=sha256` of the report. The binding is recomputed from the
   artifacts; a formal proof is *verified* only if the theorem exists, uses allowed axioms
   and has exactly the type `Stmt.X impl`, `impl` is declared in the module of the recorded
   translation file and does not depend on the reference definition. Unverified formal
   evidence and malformed evidence fail the check; evidence with a changed binding is
   reported stale. Status is computed by `Flowtract.Obligations.status`.
4. External obligations are listed as **unverified**.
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

#eval show CommandElabM Unit from do
  let env ← getEnv
  let repo : System.FilePath := (← IO.getEnv "FLOWTRACT_REPO").getD ".."
  let evPath : System.FilePath := (← IO.getEnv "FLOWTRACT_EVIDENCE").getD "obligations/evidence.tsv"
  let toolsPath : System.FilePath := (← IO.getEnv "FLOWTRACT_TOOLS").getD "obligations/tools.tsv"
  let mut errors : Array String := #[]
  -- 1. Flowtract.Obligations.catalog statements
  let some (.defnInfo cat) := env.find? ``Flowtract.Obligations.catalog | throwError "Flowtract.Obligations.catalog missing"
  let some (_, elems) := cat.value.listLit? | throwError "Flowtract.Obligations.catalog is not a list literal"
  if elems.length != Flowtract.Obligations.catalog.length then errors := errors.push "Flowtract.Obligations.catalog literal/value length mismatch"
  let mut stmtOf : Std.HashMap String Name := {}
  for (o, e) in Flowtract.Obligations.catalog.zip elems do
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
  let registered := Flowtract.Obligations.catalog.map (·.leanRef)
  let mut covered : Std.HashMap Name String := {}
  for o in Flowtract.Obligations.catalog do
    if let some ci := env.find? o.leanRef then
      for d in ((depClosure env (contentOf ci)).insert o.leanRef).toList do
        unless covered.contains d do covered := covered.insert d o.id
  let exemptMod := fun (m : Name) => exemptModules.any (·.1.isPrefixOf m)
  let mut rows : Array String := #[]
  let mut counts : Std.HashMap String Nat := {}
  let mut computable : NameSet := {}
  let mut unregistered : Array Name := #[]
  for (n, ci) in env.constants.toList do
    let some m := moduleOf env n | continue
    unless (`Flowtract).isPrefixOf m do continue
    let .defnInfo _ := ci | continue
    if exemptMod m then continue
    let k ← liftTermElabM (classifyDef env n ci)
    let cls ← if k != "computable" then pure k else do
      computable := computable.insert n
      if registered.contains n then pure "registered"
      else if let some by_ := covered.get? n then pure s!"covered:{by_}"
      else if let some (_, r) := exemptions.find? (·.1 == n) then pure s!"exempt:{reprStr r}"
      else
        unregistered := unregistered.push n
        pure "UNREGISTERED"
    let key := (cls.splitOn ":").headD cls
    counts := counts.insert key (counts.getD key 0 + 1)
    if k == "computable" then rows := rows.push s!"{n}\t{m}\t{cls}"
  for (n, _) in exemptions do
    if !computable.contains n then errors := errors.push s!"stale exemption {n}: not a computable specification definition"
    else if registered.contains n || covered.contains n then
      errors := errors.push s!"stale exemption {n}: registered or covered"
  let exNames := exemptions.map (·.1)
  if exNames.eraseDups.length != exNames.length then errors := errors.push "duplicate exemption"
  for n in unregistered do errors := errors.push s!"unregistered computable definition {n} (register an obligation or exempt it)"
  for r in rows.qsort (· < ·) do IO.println s!"def\t{r}"
  -- 3. evidence
  let toolRows := (← readText toolsPath).replace "\r" "" |>.splitOn "\n" |>.filter (fun l => !l.startsWith "#" && FlowtractTools.Ledger.trimS l != "")
  let pins := toolRows.filterMap fun l => match l.splitOn "\t" with | [k, v] => some (k, v) | _ => none
  if pins.lookup "lean" != some Lean.versionString then errors := errors.push s!"tools: lean pin differs from {Lean.versionString}"
  let toolsNow := renderPairs pins
  let mut checked : Std.HashMap String (List Checked) := {}
  let evRows := ((← readText evPath).replace "\r" "").splitOn "\n" |>.filter (fun l => !l.startsWith "#" && FlowtractTools.Ledger.trimS l != "")
  let mut fpc : FpState := {}
  for l in evRows do
    match l.splitOn "\t" with
    | [oid, lvl, art, impl, srcs, trans, tools, refFp, stFp, artFp] =>
      let some o := Flowtract.Obligations.catalog.find? (·.id == oid) | errors := errors.push s!"evidence for unknown obligation {oid}"; continue
      let some stmt := stmtOf.get? oid | continue
      let level? : Option AssuranceLevel := match lvl with
        | "formalProof" => some .formalProof | "differentialTest" => some .differentialTest
        | "manualReview" => some .manualReview | _ => none
      let some level := level? | errors := errors.push s!"evidence {oid}: unknown level {lvl}"; continue
      let digestNow := fun (pairs : List (String × String)) => do
        let mut out : List (String × String) := []
        for (p, _) in pairs do
          let f := repo / p
          out := out ++ [(p, ← if ← f.pathExists then textDigest f else pure "missing")]
        return renderPairs out
      let (refNow, s1) ← liftCoreM ((refFingerprint o.leanRef).run fpc)
      let (stNow, s2) ← liftCoreM ((refFingerprint stmt).run s1)
      fpc := s2
      let srcNow ← digestNow (parsePairs srcs)
      let transNow ← digestNow (parsePairs trans)
      let mut verified := true
      let mut artNow := "missing"
      if parsePairs srcs |>.isEmpty then
        errors := errors.push s!"evidence {oid}: no Rust sources recorded"; verified := false
      if level == .formalProof then
        if pins.any (·.2 == "-") then errors := errors.push s!"evidence {oid}: formal proof with unpinned tools"; verified := false
        let some (tpath, _) := (parsePairs trans).head? | errors := errors.push s!"evidence {oid}: formal proof without translation artifact"; continue
        let thm := art.toName
        match env.find? thm with
        | some (.thmInfo t) =>
          let (f, s3) ← liftCoreM ((fingerprint thm).run fpc)
          fpc := s3
          artNow := sha (f.statement ++ f.deps)
          let implN := impl.toName
          unless t.type == .app (.const stmt []) (.const implN []) do
            errors := errors.push s!"evidence {oid}: theorem {thm} does not have type {stmt} {implN}"; verified := false
          for a in f.axioms do
            unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
              errors := errors.push s!"evidence {oid}: {thm} uses axiom {a}"; verified := false
          let modWant : Name := ((tpath.dropSuffix ".lean").toString.dropPrefix "formal/").toString.replace "/" "." |>.toName
          match env.find? implN with
          | some ici =>
            if moduleOf env implN != some modWant then
              errors := errors.push s!"evidence {oid}: {implN} is not declared in translation module {modWant}"; verified := false
            if (`Flowtract).isPrefixOf modWant then
              errors := errors.push s!"evidence {oid}: translation module {modWant} is a specification module"; verified := false
            if ((depClosure env (contentOf ici)).insert implN).contains o.leanRef then
              errors := errors.push s!"evidence {oid}: {implN} depends on the reference {o.leanRef}"; verified := false
          | none => errors := errors.push s!"evidence {oid}: implementation {implN} not found"; verified := false
        | _ => errors := errors.push s!"evidence {oid}: proof theorem {thm} not found"; verified := false
      else
        match parsePairs art with
        | [(p, _)] =>
          let f := repo / p
          if ← f.pathExists then artNow := renderPairs [(p, ← textDigest f)]
          else errors := errors.push s!"evidence {oid}: report {p} missing"; verified := false
        | _ => errors := errors.push s!"evidence {oid}: report must be path=sha256"; verified := false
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
    | _ => errors := errors.push s!"malformed evidence line: {l}"
  let mut stCounts : Std.HashMap String Nat := {}
  for o in Flowtract.Obligations.catalog do
    let st := status (checked.getD o.id [])
    let fpNow ← liftCoreM ((refFingerprint o.leanRef).run' {})
    IO.println s!"obligation\t{o.id}\t{o.leanRef}\t{reprStr o.form}\t{o.phase}\t{fpNow}\t{reprStr st}"
    stCounts := stCounts.insert (reprStr st) (stCounts.getD (reprStr st) 0 + 1)
  for (i, d) in externalObligations do IO.println s!"external\t{i}\tUNVERIFIED\t{d}"
  logInfo s!"obligations {Flowtract.Obligations.catalog.length}, definitions {counts.toList}, unregistered {unregistered.size}, exemptions {exemptions.length}, evidence {evRows.length}, status {stCounts.toList}, external obligations {externalObligations.length} (unverified), violations {errors.size}"
  unless errors.isEmpty do
    throwError s!"OBLIGATION CHECK FAILED:\n{"\n".intercalate errors.toList}"
