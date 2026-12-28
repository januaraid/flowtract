import Translator.Transport
import Flowtract.Verify.Saved
import Flowtract.Verify.Status
import Generator.Read
import Verifier.Facts
import Generator.Schemas
import Generator.Contracts

/-!
# Verifier.SavedResults — the identifications of a saved result, computed twice

`Flowtract.Verify.Saved` defines the document of a saved verification result, its reading
and the judgement what it has to do with the present object. This file computes the
identifications that judgement compares, by **one** code for both sides:

* when `verify --save-result` writes a result (`objectOf`, from the loaded project and
  the reading of the run that was judged);
* when `docs --results` shows saved results (`savedStep`, from the compiled modules of the
  project the catalog is generated from and, if they are named, from compiled artifacts).

Both describe what they are about as a `Saved.Object`; its identifications are computed by the
specification (`Saved.Object.current`). `savedStep` asks the Lean kernel nothing, translates no SQL
and runs no analyzer; nothing it answers is a verification.

**The present project** of `docs` has two parts: its files, which the shell lists when `docs` runs
(`sources`: the files of the project and of its packages named by a local path, by the rule
`verify` copies them by, each with the SHA-256 of its bytes), and the project as the user had it
compiled (`.lake/build`), from which the specification, the schemas, the proofs and the semantics
are computed. What is computed from the compiled project is used only if that is known to be the
compilation of the present files (`Saved.compiledIsPresent`, `Saved.Object.gate`): `lake` confirmed
that the modules are up to date, and the sources are the recorded ones byte for byte or no source
can read a file while it is compiled. The question to `lake` is asked by the shell, which hands over
the answer. The files that
are no Lean sources are compared by their bytes. What can still be missed is stated in
`Flowtract.Verify.Saved` ("The limit").

Trust boundary: loading compiled modules, reading the declarations, the serialization
below, SHA-256, parsing JSON. `proofsDigest` covers the bodies of theorems, which the
identification of the specification does not: a proof replaced by another one, or by a
`sorry`, under the same name and statement changes it.
-/

open Lean
open Flowtract Flowtract.Verify

namespace Verifier.SavedResults

def hash (b : ByteArray) : String := Generator.Sha256.hex b

def sha (s : String) : String := hash s.toUTF8

/-! ## The identification of the proofs -/

/-- The state of the serialization: the nodes written so far, each once. -/
structure Ser where
  out : String := ""
  next : Nat := 0
  nodes : Std.HashMap String Nat := {}
  exprs : Std.HashMap Expr Nat := {}

abbrev SerM := StateM Ser

/-- The number of the node with this text; a new text is written as a new line. -/
def node (text : String) : SerM Nat := do
  let s ← get
  match s.nodes[text]? with
  | some i => return i
  | none =>
    set { s with out := s.out ++ text ++ "\n", next := s.next + 1, nodes := s.nodes.insert text s.next }
    return s.next

/-- A name as a text in which its parts cannot run together. -/
def nameText : Name → String
  | .anonymous => "_"
  | .str p s => nameText p ++ ".s" ++ toString s.utf8ByteSize ++ ":" ++ Translate.quote s
  | .num p n => nameText p ++ ".n" ++ toString n

def levelText : Level → String
  | .zero => "0"
  | .succ u => "(s " ++ levelText u ++ ")"
  | .max u v => "(m " ++ levelText u ++ " " ++ levelText v ++ ")"
  | .imax u v => "(i " ++ levelText u ++ " " ++ levelText v ++ ")"
  | .param n => "(p " ++ nameText n ++ ")"
  | .mvar m => "(? " ++ nameText m.name ++ ")"

def binderText : BinderInfo → String
  | .default => "d"
  | .implicit => "i"
  | .strictImplicit => "s"
  | .instImplicit => "c"

/-- Writes a term: one line per different subterm, its parts by their numbers. Left out:
the names of bound variables and annotations (`mdata`), which do not change a term. -/
partial def expr (e : Expr) : SerM Nat := do
  if let some i := (← get).exprs[e]? then return i
  let i ← match e with
    | .bvar n => node s!"b {n}"
    | .fvar x => node ("f " ++ nameText x.name)
    | .mvar x => node ("v " ++ nameText x.name)
    | .sort u => node ("s " ++ levelText u)
    | .const n us => node ("c " ++ nameText n ++ " " ++ " ".intercalate (us.map levelText))
    | .app f a => do node s!"a {← expr f} {← expr a}"
    | .lam _ t b i => do node s!"l {binderText i} {← expr t} {← expr b}"
    | .forallE _ t b i => do node s!"p {binderText i} {← expr t} {← expr b}"
    | .letE _ t v b _ => do node s!"e {← expr t} {← expr v} {← expr b}"
    | .lit (.natVal n) => node s!"n {n}"
    | .lit (.strVal t) => node ("t " ++ Translate.quote t)
    | .mdata _ e => expr e
    | .proj s i e => do node s!"j {nameText s} {i} {← expr e}"
  modify fun s => { s with exprs := s.exprs.insert e i }
  return i

def kindText : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def declaration (n : Name) (ci : ConstantInfo) : SerM Unit := do
  let t ← expr ci.type
  let v ← match ci.value? (allowOpaque := true) with
    | some v => do pure (toString (← expr v))
    | none => pure "-"
  let ctors := match ci with
    | .inductInfo v => v.ctors
    | _ => []
  let _ ← node ("D " ++ kindText ci ++ " " ++ nameText n ++ " [" ++
    " ".intercalate (ci.levelParams.map nameText) ++ "] " ++ toString t ++ " " ++ v ++ " [" ++
    " ".intercalate (ctors.map nameText) ++ "]" ++ (if ci.isUnsafe then " unsafe" else ""))

/-- **The identification of the proofs**: the hash of every declaration outside the Lean
distribution that the constant of the evidence and the theorems it names reach through
types and bodies — the bodies of theorems included (`Kernel.closure`, the declarations the
kernel checks again in a verification) —, and of the version of Lean. `none`: the constant
or a theorem is missing. -/
def proofsDigest (l : Kernel.Loaded) (evidenceConst : Name) (es : List Spec.Evidence) :
    Option String :=
  let roots := evidenceConst :: Facts.theoremNames es
  if roots.any fun n => !l.env.contains n then none
  else
    let decls := (Kernel.closure l (fun _ => false) roots {}).toArray.map (fun x => (nameText x.1, x.1, x.2))
    let sorted := decls.qsort fun a b => a.1 < b.1
    let (_, s) := (do for (_, n, ci) in sorted do declaration n ci : SerM Unit).run {}
    some ("sha256:" ++ sha ("Lean " ++ Lean.versionString ++ "\n" ++
      "\n".intercalate (roots.map nameText) ++ "\n" ++ s.out))

/-! ## Saving -/

/-- A text is an identification unless it is empty or says that there is none. -/
def given (s : String) : Option String := if s.isEmpty || s == "unavailable" then none else some s

def named (why : String) (s : Option String) : Except String String :=
  (s.bind given).elim (.error why) .ok

/-- The object of the run that was judged. -/
def objectOf (l : Kernel.Loaded) (i : Verify.Input) (evidenceConst : Name)
    (x : Saved.Implementation) (src : List Saved.SourceFile) : Saved.Object :=
  { configuration := .ok (Saved.configurationIdentity i.translation.framework i.dialect i.engine)
    files := .ok src
    specification := .ok (i.consts, i.system)
    schemas := named "no identification of the declared schemas" i.translation.constants.schemasSha256
    contracts := .ok (Saved.contractsIdentity i.translation.constants.contractsSha256)
    implementation := .ok x
    proofs := named "no identification of the proofs" (proofsDigest l evidenceConst i.evidence)
    projectSemantics := named "no semantics digest of the project" i.projectSemantics
    toolSemantics := named "no semantics digest of the tool" i.toolSemantics
    analyzer := .ok Saved.analyzerIdentity }

/-- The file of a saved result: its name and its content. `error`: why there is none. -/
def savedFile (l : Kernel.Loaded) (i : Verify.Input) (g : Verify.Origin) (evidenceConst : Name)
    (r : Report) (reading : Adapter.ReadInput) (src : List Saved.SourceFile) :
    Except String (String × String) := do
  let x ← Saved.implementationOf sha reading
  match Saved.document i g r x src ((objectOf l i evidenceConst x src).current hash).identities with
  | some fs => pure (Saved.fileName sha i.translation.target, Saved.fileText sha fs)
  | none => throw "the implementation read for the saved result is not the one this run verified"

/-! ## Showing saved results -/

/-- What the shell hands over for `docs --results`. -/
structure Doc where
  options : List (String × String)
  systems : String
  evidence : String
  specification : List String
  proofs : List String
  schemas : Option String
  /-- The constant of the contracts (`[catalog] contracts`), if the project names one. -/
  contracts : Option String
  /-- The constant of the purposes and goals (`[catalog] goals`), if the project names one. -/
  goals : Option String
  /-- The root modules of the catalog (`[catalog] roots`): the modules the catalog draws the
  purpose tree from, loaded to read the goals when the modules of the specification and of the
  proofs do not declare them. -/
  roots : List String
  files : List (String × String)
  read : Option Adapter.ReadInput
  /-- The source files of the project as the shell found them when `docs` ran, or why they
  could not be read. -/
  sources : Except String (List Saved.SourceFile)
  /-- The texts of the Lean sources among them; a text whose SHA-256 is not the one listed is left
  out, and so is a file that is not UTF-8. -/
  texts : List (Saved.SourceFile × String)
  /-- What the shell found out about the compiled modules that are read. -/
  compiled : Saved.Compiled
  /-- What to do where the compiled modules cannot be loaded, in the words of the shell, which looked at
  the packages of the project before. No text of this program sends the user to `lake` itself. -/
  advice : String

def filesIn {α : Type} (read : Json → Except String α) (j : Json) : Except String (List α) := do
  match j with
  | .arr xs => xs.toList.mapM read
  | _ => throw "input document: the source files are not a list"

def sourceFileIn (f : Json) : Except String Saved.SourceFile := do
  pure { place := ← Reader.strField f "place", path := ← Reader.strField f "path"
         sha256 := ← Reader.strField f "sha256" }

/-- A list of source files as the shell hands it over: objects with `place`, `path` and
`sha256`. -/
def sourceFilesIn : Json → Except String (List Saved.SourceFile) := filesIn fun f => do
  Reader.onlyKeys "a source file" ["place", "path", "sha256"] f
  sourceFileIn f

/-- The same with the member `text`: the content of a Lean source, otherwise null. -/
def sourceTextsIn : Json → Except String (List (Saved.SourceFile × Option String)) := filesIn fun f => do
  Reader.onlyKeys "a source file" ["place", "path", "sha256", "text"] f
  let file ← sourceFileIn f
  match ← Reader.field f "text" with
  | .null => pure (file, none)
  | .str t => pure (file, if sha t == file.sha256 then some t else none)
  | _ => throw "input document: the text of a source file is neither null nor a string"

def docIn (j : Json) : Except String Doc := do
  Reader.onlyKeys "the document" ["schema", "options", "project", "files", "read"] j
  let schema ← Reader.strField j "schema"
  if schema != "flowtract-saved-input/10" then throw ("input document: unknown schema " ++ schema)
  let p ← Reader.field j "project"
  Reader.onlyKeys "project" ["systems", "evidence", "specification", "proofs", "schemas", "contracts", "goals", "roots", "sources", "compiled", "advice"] p
  let strings (k : String) : Except String (List String) := do
    (← Reader.arrField p k).mapM fun
      | .str s => pure s
      | _ => throw ("input document: key " ++ k ++ " is not an array of strings")
  let (sources, texts) ← match ← Reader.field p "sources" with
    | .str why => pure (Except.error why, [])
    | v => do
      let fs ← sourceTextsIn v
      pure (Except.ok (fs.map (·.1)), fs.filterMap fun (f, t) => t.map (f, ·))
  pure { options := ← (← Reader.arrField j "options").mapM Reader.optionIn
         systems := ← Reader.strField p "systems", evidence := ← Reader.strField p "evidence"
         specification := ← strings "specification", proofs := ← strings "proofs"
         schemas := ← match ← Reader.field p "schemas" with
           | .null => pure none
           | .str s => pure (some s)
           | _ => throw "input document: key schemas is neither null nor a string"
         contracts := ← match ← Reader.field p "contracts" with
           | .null => pure none
           | .str s => pure (some s)
           | _ => throw "input document: key contracts is neither null nor a string"
         goals := ← match ← Reader.field p "goals" with
           | .null => pure none
           | .str s => pure (some s)
           | _ => throw "input document: key goals is neither null nor a string"
         roots := ← strings "roots"
         files := ← (← Reader.arrField j "files").mapM fun f => do
           Reader.onlyKeys "a file" ["name", "content"] f
           pure (← Reader.strField f "name", ← Reader.strField f "content")
         read := ← match ← Reader.field j "read" with
           | .null => pure none
           | r => do pure (some (← Reader.readInput r))
         sources, texts
         compiled := ← do
           let c ← Reader.field p "compiled"
           Reader.onlyKeys "compiled" ["upToDate", "directories", "unchanged"] c
           let fact (k : String) : Except String (Except String Unit) := do
             match ← Reader.field c k with
             | .bool true => pure (.ok ())
             | .str why => pure (.error why)
             | _ => throw ("input document: key " ++ k ++ " is neither true nor a string")
           pure { upToDate := ← fact "upToDate", directories := ← fact "directories", unchanged := ← fact "unchanged" }
         advice := ← Reader.strField p "advice" }

/-- The compiled project, with the modules of the proofs if they can be loaded. `proofs`:
why they could not. -/
structure Present where
  loaded : Kernel.Loaded
  systems : List Spec.System
  evidence : Except String (List Spec.Evidence)
  schemas : Except String String
  /-- The declared contents of earlier runs (`Translate.pastsOf`), which the reading of the artifacts takes into account. -/
  pasts : List Schema.Table
  contracts : Except String String

def firstLine (e : IO.Error) : String := ((toString e).splitOn "\n").headD ""

def present (doc : Doc) (semanticsModules : List String) : IO (Except String Present) := do
  let sysroot ← findSysroot
  let spec := (doc.specification ++ semanticsModules).eraseDups
  let load (ms : List String) : IO (Except String Kernel.Loaded) := do
    try return .ok (← Kernel.load sysroot (ms.eraseDups.map String.toName))
    catch e => return .error (firstLine e)
  let (l, proofs) ← match ← load (spec ++ doc.proofs) with
    | .ok l => pure (l, none)
    | .error _ =>
      match ← load spec with
      | .ok l => pure (l, some ("the compiled modules of the proofs could not be loaded. What to do: " ++ doc.advice))
      | .error e => return .error ("the compiled modules of the specification of the project could not be loaded (" ++ e ++ "). What to do: " ++ doc.advice)
  let systems ← match Project.readSystems l.env doc.systems.toName with
    | .ok s => pure s
    | .error e => return .error e
  let evidence := match proofs with
    | some e => Except.error e
    | none => Project.readEvidence l.env doc.evidence.toName
  let tables := match doc.schemas with
    | none => Except.error "flowtract.toml names no constant with the declared schemas (the key schemas of [catalog])"
    | some c => Generator.Schemas.read l.env c.toName
  let schemas := tables.map fun ts => sha ((Schema.toJson ts).render ++ "\n")
  let contracts ← match doc.contracts with
    | none => pure (.ok (Saved.contractsIdentity none))
    | some c => do
      try pure ((← Generator.Contracts.read l.env l.own c.toName).map fun cs =>
          Saved.contractsIdentity (some (sha ((Translate.contractsJson cs).render ++ "\n"))))
      catch e => pure (.error (firstLine e))
  return .ok { loaded := l, systems, evidence, schemas, pasts := Translate.pastsOf (tables.toOption.getD []), contracts }

/-- The present object for the target of a saved result, which recorded the files `was`. -/
def current (doc : Doc) (x : Present) (proofs : Except String String) (target : String)
    (was : List Saved.SourceFile) : IO Saved.Object := do
  let read ← match x.systems.filter (·.target == target) with
    | [s] => do pure (Except.ok (s, ← Facts.read x.loaded doc.systems.toName s []))
    | [] => pure (.error "the project declares no requirement system for this target")
    | _ => pure (.error "the project declares more than one requirement system for this target")
  let semantics : Except String String := read.bind fun r =>
    named "the semantics digest could not be computed from the compiled project" r.2.projectSemantics
  let opt (o : Cli.Opt) : String := (doc.options.lookup o.name).getD ""
  let noArtifacts := "no compiled artifacts were named (--framework, --dialect, --engine, --compiled)"
  let (configuration, implementation) : Except String String × Except String Saved.Implementation :=
    match doc.read with
    | none => (.error noArtifacts, .error noArtifacts)
    | some r =>
      let options := (Translate.readOptions doc.options).filter (·.1 != Cli.Opt.target.name)
      (.ok (Saved.configurationIdentity (opt .framework) (opt .dialect) (opt .engine)),
       Saved.implementationOf sha
          { r with operation := Cli.Operation.read.name, declared := x.pasts
                   options := options ++ [(Cli.Opt.target.name, target)] })
  let object : Saved.Object :=
    { configuration, files := doc.sources, specification := read.map fun r => (r.2.consts, r.1)
      schemas := x.schemas, contracts := x.contracts, implementation, proofs, projectSemantics := semantics
      toolSemantics := .ok Digest.toolSemantics, analyzer := .ok Saved.analyzerIdentity }
  return object.gate (Saved.compiledIsPresent was doc.sources doc.texts doc.compiled)

/-- **The purposes and goals the states are counted over**: the constant `[catalog] goals`, read
as the catalog reads it (`Generator.readGoals`), from the modules of the specification and of the
proofs if they declare it, otherwise from the root modules of the catalog (`[catalog] roots`) and
the modules of the specification — the modules the catalog draws the purpose tree from, so that
the tree and its counts come from one constant wherever its module is named. Why it could not be
read is kept (`Status.goalsSection` shows it); it is never turned into an empty tree silently. -/
def goalsOf (doc : Doc) (x : Present) : IO (Except String (List Catalog.Purpose)) := do
  let some g := doc.goals | return .ok []
  let c := g.toName
  let env ← if x.loaded.env.contains c then pure (Except.ok x.loaded.env) else
    try
      let sysroot ← findSysroot
      pure (.ok (← Kernel.load sysroot ((doc.roots ++ doc.specification).eraseDups.map String.toName)).env)
    catch e => pure (.error ("the root modules of the catalog could not be loaded: " ++ firstLine e))
  return env.bind fun env => (Generator.readGoals env c).map (·.1)

/-- What the mode `--saved-results` answers. -/
inductive Answer where
  /-- The command line is wrong use of `docs`. -/
  | usage (message : String)
  /-- A saved result, or the project, cannot be used. -/
  | refused (message : String)
  /-- The saved results as the catalog carries them, as JSON text, and the states of proof
  they give (`Flowtract.Verify.Status`), as JSON text. -/
  | results (text : String) (status : String)

/-- **The saved results named with `docs --results`**: the command line is judged
(`Cli.parse`), every file is read (`Saved.read`; one refusal ends the run, except of a file of
another version of the format, which is listed as unusable: `Status.Unusable`), the present
identifications are computed, and every result is given with its comparison
(`Saved.shownJson`). Two files about one target are refused: which of them is meant is not
guessed. -/
def savedStep (j : Json) (semanticsModules : List String) : IO (Except String Answer) := do
  let doc ← match docIn j with
    | .ok d => pure d
    | .error e => return .error e
  match Cli.parse ⟨Cli.Operation.docs.name, doc.options⟩ with
  | .error e =>
    return .ok (.usage (match e with
      | .incompleteSelection => "docs takes compiled artifacts only to compare saved verification results with them: --results, --framework, --dialect, --engine and --compiled are given together, or of these --results alone"
      | e => Reader.usageMessage e))
  | .ok _ => pure ()
  let mut documents : List (String × Saved.Document) := []
  let mut unusable : List Status.Unusable := []
  for (name, content) in doc.files do
    let v := (Translator.parseStrict "it" content.toUTF8).map Translator.plain
    if let .ok v := v then
      if Saved.otherVersion v then
        if let .error why := Saved.read hash content v then
          unusable := unusable ++ [⟨name, v.getStr? "target", why⟩]
          continue
    match v.bind (Saved.read hash content) with
    | .error e => return .ok (.refused ("the saved verification result " ++ name ++ " cannot be used: " ++ e))
    | .ok d =>
      if let some other := documents.find? (·.2.target == d.target) then
        return .ok (.refused ("the saved verification results " ++ other.1 ++ " and " ++ name ++
          " are about the same target " ++ d.target ++ "; which one is meant is not guessed"))
      documents := documents ++ [(name, d)]
  let x ← match ← present doc semanticsModules with
    | .ok x => pure x
    | .error e => return .ok (.refused e)
  let proofs : Except String String := x.evidence.bind fun es =>
    (proofsDigest x.loaded doc.evidence.toName es).elim
      (.error "the constant of the evidence or a theorem it names is not in the compiled project") .ok
  let mut shown : List Adapter.Json := []
  let mut targets : List Adapter.Json := []
  let mut computed : List Status.TargetStates := []
  for (name, d) in documents do
    let cur := (← current doc x proofs d.target d.sources).current hash
    let c := cur.identities
    shown := shown ++ [Saved.shownJson name d cur]
    -- the states of proof, by the rules of the specification, over the present requirement
    -- system of the target (none: the project declares none or several for it); a recorded
    -- result is attached to a present proposition only when its identifications are the
    -- present ones, which are computed from the constants read as `verify` reads them
    -- with the states, the class the saved run gave each premise of a proposition (by name and
    -- identification, in the order of the present premises)
    let mut changes : List Status.Change := []
    let (st, uses) ← match x.systems.filter (·.target == d.target) with
      | [s] => do
        match ← (try pure (Except.ok (← Facts.read x.loaded doc.systems.toName s []))
                 catch e => pure (Except.error (firstLine e))) with
        | .ok r =>
          let rec' := Status.recordedIn d.content
          changes := Status.changesIn rec' s
          pure (Status.statesOf (Status.runKindIn d.content) rec' (Spec.refOf r.consts) s,
            Status.premisesUseJson rec' (Spec.refOf r.consts) s)
        | .error e => pure (.incomplete ("the identifications of the present propositions could not be computed (" ++ e ++ "): no state of proof is shown"), fun _ => .arr [])
      | _ => pure (.incomplete "the project declares no requirement system, or more than one, for this target: no state of proof is shown", fun _ => .arr [])
    let t : Status.TargetStates :=
      { target := d.target, correspondence := Saved.correspondence d.identities c, states := st }
    computed := computed ++ [t]
    targets := targets ++ [Status.targetJson name t d.identities c uses changes d.content]
  -- a target only an unusable file names: not confirmed, with the reason
  for u in unusable do
    if let some t := u.target then
      if !computed.any (·.target == t) then
        let st := u.states t
        computed := computed ++ [st]
        targets := targets ++ [Status.targetJson u.file st (fun _ => none) (fun _ => none)]
  let goals ← goalsOf doc x
  let (goalCounts, goalsUnread) := Status.goalsSection doc.goals goals x.systems computed
  let status := Adapter.Json.obj [("note", .str Status.note), ("targets", .arr targets),
    ("goals", goalCounts), ("goalsUnread", goalsUnread), ("unusable", .arr (unusable.map (·.toJson)))]
  return .ok (.results (Translate.renderJson (.arr shown)) (Translate.renderJson status))

end Verifier.SavedResults
