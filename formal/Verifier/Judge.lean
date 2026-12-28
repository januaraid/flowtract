import Verifier.Facts
import Generator.Contracts
import Generator.Schemas
import Flowtract.Verify.Saved
import Flowtract.Verify.ProductRun

/-!
# Verifier.Judge — from the compiled project to the input of the verification

What `flowtract-verify` decides before `Flowtract.Verify.outcome` is applied: which modules and constants are taken as those of the
project and of its specification, and how the facts about the theorems are obtained (`Verifier.Facts`, `Verifier.Kernel`). The rules,
with their exit classes, are described at the head of `Verifier.Main`. They stand in a module of their own, without the command line,
the reports and the texts of the work packages, because the content of what is reached from `inputOf` is what a saved result is
compared by (`Verifier.Acceptance`).
-/

open Lean
open Flowtract

namespace Verifier

open Lean Elab Term in
/-- The modules of the formal package that hold the roots of the semantics digest. -/
elab "semantics_modules%" : term => do
  let env ← getEnv
  let ms := (SemanticsDigest.roots.filterMap (Kernel.moduleOf env)).eraseDups
  return toExpr (ms.map (·.toString))

def semanticsModules : List String := semantics_modules%

/-- The configuration of the project, as the shell read it from `flowtract.toml`. -/
structure ProjectIn where
  systems : String
  evidence : String
  specification : List String
  proofs : List String
  goals : String
  /-- The constant of the contracts (`[catalog] contracts`); the empty text if the project names none. -/
  contracts : String
  /-- The constant of the declared schemas (`[catalog] schemas`); the empty text if the project names none. -/
  schemas : String
  /-- The source directory of the project (for the texts of a work package only). -/
  src : String
  /-- The build directory of the copy of the project in the directory of the run, into
  which the shell had `lake` compile the project's own modules (resolved). -/
  build : String
  /-- The directory of the run in the build area of Flowtract in the project
  (`.flowtract/build/<run>`, resolved): the copy of the sources of the project and of the
  packages it names by a local path, and what `lake` compiled of them. -/
  run : String
  /-- The directories of the packages whose compiled modules are used as `lake` finds them
  (resolved): the packages directory of the project and the formal package of Flowtract. -/
  asFound : List String
  /-- What each directory of `asFound` is called in a message, in the same order. -/
  asFoundNames : List String
  /-- Those of the directories `asFound` that are a package the project names by a local
  path under the name of the formal package of Flowtract (resolved). A module read from
  one of them must be a compiled module this program was built with
  (`Generator.Formal.check`). -/
  formal : List String
  /-- The source files the shell copied into the directory of the run, with the SHA-256 of
  each (`Verify.Saved.SourceFile`): what a saved result records of the sources. -/
  sources : List Verify.Saved.SourceFile

def ProjectIn.contractsConst (p : ProjectIn) : Option Name :=
  if p.contracts.isEmpty then none else some p.contracts.toName

def ProjectIn.schemasConst (p : ProjectIn) : Option Name :=
  if p.schemas.isEmpty then none else some p.schemas.toName

/-- The refusal of something the run would take as the project's own although it does not
come from a module this run compiled. -/
def notOfThisRun (what : String) : String :=
  what ++ " is not in a module of the project itself, which this run had lake compile from the copy of the sources in the build area of Flowtract (.flowtract/build in the project): it comes from a package the project requires or from the Lean distribution. The requirement systems, the statements, the assumptions and the evidence have to be in modules of the project itself; nothing was verified"

/-- **What the judgement is given from outside itself**: how a run that cannot be judged ends (`unusable`: the text, the word of its
cause and a path; `failed`: the text), and the two questions whether the Lean distribution and the formal package a project
loads are those this program was built with. The ends are wording, no rule by which a result is accepted, and so the identification of
these rules (`Verifier.Acceptance`) does not reach them. The two questions are rules and are identified as roots of their own, without the
tables they compare with, which are made when the program is built and differ from system to system. -/
structure Host (E : Type) where
  bad : String → String → String → E
  failed : String → E
  distribution : Kernel.Loaded → IO (Option String)
  formal : Environment → List System.FilePath → List (System.FilePath × String) → IO (Option (String × String))

def Host.unusable {E : Type} (h : Host E) (detail : String) (cause : String := "") (path : String := "") : E := h.bad detail cause path

/-- What a run knows of the compiled project after loading it. -/
structure Project where
  loaded : Kernel.Loaded
  /-- The modules read from inside the build directory of the build area. -/
  built : List Name
  /-- The modules read as the specification (`Kernel.importClosure` of the specification
  modules and of the modules of the semantics digest). -/
  spec : NameSet
  /-- Those of them that are not of the Lean distribution, with their compiled files. -/
  specificationFiles : List (String × List String)

/-- What is said when compiled modules cannot be loaded. The cause is not identified. -/
def loadingAdvice : String :=
  " (the cause was not identified; if the files are there, the system may have had too little free memory, also where physical memory is left: end other programs and run the command again)"

/-- What Lean said when a module could not be loaded: the first line, with the directory of the Lean
toolchain named as the shell names it, so that no place of the machine stands in a report. -/
def loadingSaid (e : String) : IO String := do
  let sysroot ← try pure (← findSysroot).toString catch _ => pure ""
  let line := (e.splitOn "\n").headD ""
  return if sysroot.isEmpty then line
    else (line.replace sysroot "<lean toolchain>").replace (sysroot.replace "\\" "/") "<lean toolchain>"

/-- **Loads the compiled project and applies the rules about where its modules come
from** (the head of this file). `proofs`: whether the modules of the proofs are loaded too
(the second phase of the build was run). `own`: whether the modules are loaded into memory
of this process alone (`Kernel.loadOwn`; the step that judges), or as the runtime maps
them (`Kernel.load`; the step after the first phase of the build, before any code of a
proof file has run in this run). -/
def loadProject {E : Type} (host : Host E) (cfg : ProjectIn) (proofs : Bool) (own : Bool) : IO (Except E Project) := do
  let specRoots := (cfg.specification ++ semanticsModules).eraseDups
  let modules := (specRoots ++ (if proofs then cfg.proofs else [])).eraseDups
  let loaded ← try
      let sysroot ← findSysroot
      if own then Kernel.loadOwn sysroot (modules.map String.toName)
      else pure (Except.ok (← Kernel.load sysroot (modules.map String.toName)))
    catch e => pure (Except.error (toString e))
  let l ← match loaded with
    | .ok l => pure l
    | .error e =>
      return .error (host.failed ("the compiled modules of the project could not be loaded: " ++
        (← loadingSaid e) ++ loadingAdvice))
  -- the Lean distribution the project selects must be the one this program was built with
  let dist ← try host.distribution l catch e => pure (some ("the compiled modules of the Lean distribution could not be read: " ++ ((toString e).splitOn "\n").headD ""))
  if let some fault := dist then
    return .error (host.failed ("the Lean toolchain of the project is not the one this version of Flowtract works with: " ++ fault ++
      ". The project has to select that toolchain (the file lean-toolchain), and it has to be the one on the PATH of the caller; nothing was verified"))
  -- which modules were read from the build area (`Kernel.builtModules`)
  let built ← try Kernel.builtModules l cfg.build cfg.run (cfg.asFound.map System.FilePath.mk) catch e => pure (.error ("moduleNotFound", "where the compiled modules of the project were read from could not be determined (" ++ ((toString e).splitOn "\n").headD "" ++ "); nothing was verified"))
  let built ← match built with
    | .ok b => pure b
    | .error (cause, e) => return .error (host.unusable e cause)
  -- a package used as found under the name of the formal package is the one of this tool
  let formal ← try host.formal l.env (cfg.formal.map System.FilePath.mk) ((cfg.asFound.map System.FilePath.mk).zip cfg.asFoundNames) catch e => pure (some ("whether the compiled modules of the formal package are the ones this program was built with could not be determined (" ++ ((toString e).splitOn "\n").headD "" ++ "); nothing was verified", ""))
  if let some (fault, file) := formal then
    return .error (host.unusable fault "formalPackageNotOfThisTool" file)
  if let some m := (modules.filter fun m => !semanticsModules.contains m).find? fun m => !built.contains m.toName then
    return .error (host.unusable (notOfThisRun ("the module " ++ m ++ ", which flowtract.toml names under [verify],")) "moduleNotOfThisRun")
  -- what is read as the specification does not contain a module of the proofs or of the goals
  let spec := Kernel.importClosure l.env (specRoots.map String.toName) {}
  if let some m := (cfg.proofs ++ [cfg.goals]).find? fun m => spec.contains m.toName then
    return .error (host.unusable ("the module " ++ m ++ ", which flowtract.toml names under [verify] as a module of the proofs or as the module of the generated goals, is imported by the specification (a module of [verify] specification, directly or through other modules). The specification is built first and without the proofs, so that a proof file cannot take part in what is read as the requirement; a specification that imports the proofs cannot be verified; nothing was verified") "specificationImportsProofs")
  let files ← try pure (Except.ok (← Kernel.specificationFiles l (specRoots.map String.toName))) catch e => pure (Except.error (toString e))
  match files with
  | .ok specificationFiles => return .ok { loaded := l, built, spec, specificationFiles }
  | .error e =>
    return .error (host.failed ("the compiled files of the specification could not be listed: " ++ ((e.splitOn "\n").headD "")))

/-- **The statements and assumptions that are roots of the identification of the
specification**: those that the requirement systems name (all systems of the constant, not
only the one of the target), that the loaded environment has, and that are defined in a
module read as the specification. The same rule in both steps: after the first phase every
loaded module is one read as the specification; in the step that judges, a constant that a
module of the proofs defines is not a root (for the system of the target it is refused by
its own rule, `constantNotOfSpecification`). -/
def identityRoots (project : Project) (systems : List Spec.System) : List Name :=
  ((systems.flatMap fun s => s.statements ++ s.assumptions).eraseDups).filter fun c =>
    match Kernel.moduleOf project.loaded.env c with
    | some m => project.spec.contains m
    | none => false

/-- The identification of what is read as the specification, in the loaded project
(`Facts.identity` with `identityRoots`). A constant of the schemas that the project does not have is
left out: an operation about a requirement alone does not need it, and one about a pipeline refuses
it before. -/
def identityOf (project : Project) (systemsConst : Name) (contracts schemas : Option Name) (systems : List Spec.System) :
    IO (Option Facts.Identity) := do
  try Facts.identity project.loaded systemsConst contracts (schemas.filter project.loaded.env.contains) (identityRoots project systems)
  catch _ => pure none

/-- The refusal of a constant of the requirement system that is defined in a module of the
proofs. -/
def notOfSpecification (what : String) : String :=
  what ++ " is not defined in a module that is read as the specification (a module flowtract.toml names under [verify] specification, or a module that one of them imports): it is defined in a module that is built with the proofs, or in none that was loaded. The requirement systems, the statements and the assumptions are read only from modules that were built before the proofs and without them; nothing was verified"

/-- The project as the step that judges has it, after the rules about where its requirement systems come from. -/
structure Prepared (E : Type) where
  project : Project
  systems : List Spec.System
  /-- Whether a constant is defined in a module this run compiled (or in none). -/
  ownConstant : Name → Bool
  /-- Whether it is, and the module was compiled without the proofs. -/
  specConstant : Name → Bool
  /-- The identification of the specification, if it is the recorded one. -/
  identified : IO (Except E Facts.Identity)

/-- The project loaded for the judgement. `recordedFiles`, `recordedIdentity`: what the first phase of the build gave. -/
def prepare {E : Type} (host : Host E) (cfg : ProjectIn) (proofs : Bool) (recordedFiles : Option (List (String × List String)))
    (recordedIdentity : Option String) : IO (Except E (Prepared E)) := do
  let project ← match ← loadProject host cfg proofs true with
    | .ok x => pure x
    | .error e => return .error e
  let l := project.loaded
  let built := project.built
  -- the compiled files read as the specification are those of the first phase of the build
  let some recorded := recordedFiles
    | return .error (host.failed "the run was started without the list of the compiled files of the specification")
  if project.specificationFiles != recorded then
    return .error (host.unusable "the compiled files that are read as the specification are not the ones recorded after the first phase of the build (the specification alone, before the proofs were built): since then a module was added to or taken from what the specification imports, or a compiled file of it is found at another place. The build of the proofs must not change the specification; nothing was verified" "specificationChanged")
  let ownConstant (c : Name) : Bool :=
    match Kernel.moduleOf l.env c with
    | some m => built.contains m
    | none => !l.env.contains c
  -- of the project and read as the specification: compiled in the first phase, without the proofs
  let specConstant (c : Name) : Bool :=
    match Kernel.moduleOf l.env c with
    | some m => built.contains m && project.spec.contains m
    | none => !l.env.contains c
  let systemsConst := cfg.systems.toName
  if !ownConstant systemsConst then
    return .error (host.unusable (notOfThisRun ("the constant " ++ cfg.systems ++ " of the requirement systems")) "constantNotOfThisRun")
  if !specConstant systemsConst then
    return .error (host.unusable (notOfSpecification ("the constant " ++ cfg.systems ++ " of the requirement systems")) "constantNotOfSpecification")
  if let some c := cfg.contractsConst then
    if !ownConstant c then
      return .error (host.unusable (notOfThisRun ("the constant " ++ cfg.contracts ++ " of the contracts")) "constantNotOfThisRun")
    if !specConstant c then
      return .error (host.unusable (notOfSpecification ("the constant " ++ cfg.contracts ++ " of the contracts")) "constantNotOfSpecification")
  let systems ← match Project.readSystems l.env systemsConst with
    | .ok s => pure s
    | .error e => return .error (host.unusable e)
  -- what this process has loaded as the specification is what the first phase of the build gave
  let identified : IO (Except E Facts.Identity) := do
    let some recorded := recordedIdentity
      | return .error (host.failed "the run was started without the identification of the specification")
    match ← identityOf project systemsConst cfg.contractsConst cfg.schemasConst systems with
    | none =>
      return .error (host.failed "the identification of what is read as the specification could not be computed from the loaded project (a declaration that the requirement systems, a statement, an assumption or the semantics reach could not be read); nothing was verified")
    | some i =>
      if i.value == recorded then return .ok i
      else return .error (host.unusable "the specification that this run loaded for its judgement — the requirement systems, the statements, the assumptions and every declaration of the project and of the formal package that they and the definitions of the proof goals refer to, as this program has them in memory — is not the one that the first phase of the build gave (the specification alone, identified before any module of the proofs was built). A compiled file of the specification was changed in between: by the build of the proofs (code that a proof file runs while it is built, or a program it started) or by another program. Nothing was verified" "specificationChanged")
  return .ok { project, systems, ownConstant, specConstant, identified }

/-- The input of the verification, with what the reports and the work package need besides. -/
structure Judged where
  input : Verify.Input
  read : Facts.Read
  /-- The number of the theorems of the constant of the evidence, for whatever target. -/
  named : Nat
  schemasConst : Name

/-- **Everything the outcome is computed from** (`Verify.outcome`): the requirement system, the evidence, the identifications and the
answers of the kernel, for the translation `t` of this run. -/
def inputOf {E : Type} (host : Host E) (cfg : ProjectIn) (x : Prepared E) (proofs : Bool) (target dialect engine : String)
    (toolVersions : List (String × String)) (t : Translate.Delivered) : IO (Except E Judged) := do
  let l := x.project.loaded
  let project := x.project
  let systems := x.systems
  let systemsConst := cfg.systems.toName
  let ownConstant := x.ownConstant
  let specConstant := x.specConstant
  let identified := x.identified
  let s ← match Verify.systemFor target systems cfg.systems with
    | .ok s => pure s
    | .error e => return .error (host.unusable e)
  let stated ← if proofs then
      match Project.readEvidence l.env cfg.evidence.toName with
      | .ok es => pure es
      | .error e => return .error (host.unusable e)
    else pure []
  let evidence ← match Verify.evidenceFor s systems stated with
    | .ok es => pure es
    | .error e => return .error (host.unusable e)
  if proofs && !ownConstant cfg.evidence.toName then
    return .error (host.unusable (notOfThisRun ("the constant " ++ cfg.evidence ++ " of the evidence")) "constantNotOfThisRun")
  if let some c := (Facts.namedConstants s evidence).find? fun c => !ownConstant c then
    return .error (host.unusable (notOfThisRun ("the constant " ++ c.toString ++ ", which the requirement system or the evidence names,")) "constantNotOfThisRun")
  -- the statements and the assumptions of the requirement system (not what only the evidence names)
  if let some c := (Facts.namedConstants s []).find? fun c => !specConstant c then
    return .error (host.unusable (notOfSpecification ("the constant " ++ c.toString ++ ", which the requirement system names,")) "constantNotOfSpecification")
  let identity ← match ← identified with
    | .ok i => pure i
    | .error e => return .error e
  -- the contracts the translation was made with are those of the loaded specification
  if t.constants.contracts != (if cfg.contracts.isEmpty then none else some cfg.contracts) then
    return .error (host.failed "the translation of this run was made with another constant of contracts than the one the project names")
  if let some c := cfg.contractsConst then
    let here ← try Generator.Contracts.read l.env l.own c catch e => pure (.error (toString e))
    match here with
    | .error e => return .error (host.unusable ("the contracts: " ++ e))
    | .ok cs =>
      if !(t.contracts ++ t.unusedContracts).all (fun c => c.made || cs.contains c) then
        return .error (host.unusable ("the contracts that this run loaded for its judgement (the constant " ++ cfg.contracts ++ ") are not the ones the SQL was converted with: they were changed in between. Nothing was verified") "specificationChanged")
  -- and so are the schemas of the input tables; that what is read here is what the constant says is asked of the kernel
  if t.constants.schemas != cfg.schemas then
    return .error (host.failed "the translation of this run was made with another constant of schemas than the one the project names")
  let schemasConst := cfg.schemas.toName
  if !l.env.contains schemasConst then
    return .error (host.unusable ("the constant " ++ cfg.schemas ++ " of the declared schemas is in no module that was loaded as the specification"))
  -- it may be one of a package the specification imports, such as declarations shared by several projects: its content is
  -- what the kernel compares, and it is a root of the identification, wherever its module is
  if !(match Kernel.moduleOf l.env schemasConst with | some m => project.spec.contains m | none => false) then
    return .error (host.unusable (notOfSpecification ("the constant " ++ cfg.schemas ++ " of the declared schemas")) "constantNotOfSpecification")
  let declared ← match Generator.Schemas.read l.env schemasConst with
    | .ok ts => pure ts
    | .error e => return .error (host.unusable ("the declared schemas: " ++ e))
  if Generator.Sha256.hex ((Schema.toJson declared).render ++ "\n").toUTF8 != t.constants.schemasSha256 then
    return .error (host.unusable ("the declared schemas that this run loaded for its judgement (the constant " ++ cfg.schemas ++ ") are not the ones the SQL was converted with: they were changed in between. Nothing was verified") "specificationChanged")
  -- every constant of the goal terms of this run is inside that identification
  let r ← Facts.read l systemsConst s evidence identity.read
  let unread := Verify.unreadOf t declared (Verify.lookedNames s r.consts)
  let terms := Facts.termsOf (Verify.modelOf t unread) cfg.contractsConst
  if let some c := Facts.uncovered l identity terms then
    return .error (host.failed ("the constant " ++ c.toString ++ ", which the proof goals of this run refer to, is not inside the identification of the specification; nothing was verified"))
  let allNamed := (s.statements ++ s.assumptions).all l.env.contains
  let specDigest ← match r.specDigest with
    | some d => pure d
    | none =>
      if allNamed then
        return .error (host.failed "the identification of the requirement system could not be computed")
      else pure "unavailable"
  let some base := l.base
    | return .error (host.failed "the modules of the Lean distribution were not loaded for the re-check")
  -- the certificates of the model term and of the reading, then the facts about the theorems
  let checked ← try
      pure (Except.ok (← Facts.facts l base r.tables terms (schemasConst, declared) systemsConst systems s
        (if proofs then some (cfg.evidence.toName, stated) else none) evidence))
    catch e => pure (Except.error (toString e))
  let (certificates, facts) ← match checked with
    | .ok c => pure c
    | .error e =>
      return .error (host.failed ("the questions to the Lean kernel could not be put: " ++ ((e.splitOn "\n").headD "")))
  let i : Verify.Input :=
    { translation := t
      dialect := dialect
      engine := engine
      declared
      unread
      system := s
      evidence
      consts := r.consts
      specDigest
      facts
      certificates
      projectSemantics := r.projectSemantics.getD "unavailable"
      toolSemantics := Digest.toolSemantics
      toolVersions }
  return .ok { input := i, read := r, named := stated.length, schemasConst }

end Verifier
