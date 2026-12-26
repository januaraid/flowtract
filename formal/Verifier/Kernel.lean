import Lean
import Lean.Replay
import Flowtract.Verify.Run
import Verifier.Quote
import Verifier.Closure

/-!
# Verifier.Kernel — the questions asked of the Lean kernel

For every theorem an item of evidence names, the verifier establishes the facts of
`Flowtract.Verify.TheoremFact`. This file is where the kernel is asked. It is program code
and a trust boundary: that the questions below are the ones the facts record is not proved.

**Two environments.**

* The *project environment*: the compiled modules of the project and everything they
  import, loaded as data (`Verifier.Project`). Its content is what the files say; nothing
  in it is believed.
* The *base environment*: only the modules of the Lean distribution (`Init`, `Std`,
  `Lean`, … — a module is one of them exactly if the search path finds the root of its name
  in the library directory of the toolchain), loaded from that directory alone, before the project
  environment, which reads the rest and shares these modules with it (`loadOwn`). This
  is the part that is trusted without a re-check, together with the kernel itself.

**Replay.** For the theorems to check, the declarations they refer to — through types and
bodies, proofs included, transitively — that are not in the base environment are collected
from the project environment, together with the declarations the goal terms refer to.
`Lean.Kernel.Environment.replay` adds them to the base environment one by one through the
kernel (`addDeclCore`): every definition and every proof is type-checked again, inductive
types are generated again and their constructors and recursors compared. A compiled file
that was altered after the build, or produced by anything but Lean, cannot make a
declaration pass that the kernel rejects. Declarations of the formal package are replayed
like those of the project; nothing of them is trusted.

**Whether a theorem proves the goal of the run** is asked in the replayed environment, in
the certified form of `Flowtract.Verify.Certificate`. `all` below is the project's constant of contracts
(the empty list if it names none). Once per run the tree `T` of the
model is written as a literal (`Verifier.quoteTree`) and a theorem
`Program.toTree M = T := Eq.refl T` for the model term `M` is added through the kernel
(`certificate`; a rejection ends the run as a failure of the tool). For a theorem `t` and
a goal, the term `certPost_intro all M T s [as…] ‹that theorem› t` (`bridgeExpr`; likewise for
the other kinds) is type-checked by the kernel (`Lean.Kernel.check`), which checks in
particular that the type of `t` is definitionally equal to `M.postGoal all s [as…]`. Where every node of the pipeline is
made by one query, the goals are stated for the model `m` without cases (`postGoal m all s [as…]`), `M` is `m.program`, and `t`
is passed through a theorem that the two goals are one (`Model.program_post`, …) first. The type
the kernel gives the term is compared with the certified goal `certPost all T s [as…]`
(`certGoalExpr`), after the kernel has checked that this goal is a well-typed proposition.
Only then the answer is yes (`proves`). Definitional equality is what makes
`theorem t : Shop.Goals.«R-01».post` a theorem of the goal exactly when the definitions it
unfolds to are the model, the statement and the assumptions of this run.

**Axioms** are collected from the replayed environment: every axiom reachable from the
theorem through types and bodies (the same walk as `#print axioms`).

**Answers.** `yes` and `no` are answers of the kernel. `failed` is used when no answer was
obtained: the kernel stopped for a resource reason (timeout, memory, recursion depth,
interruption) or the question could not be put. For the questions this file puts itself
(`proves`, `sameValue`) the resource reasons are the constructors of `Lean.Kernel.Exception`. The
re-check (`Lean.Kernel.Environment.replay`) reports a rejection as text only; whether the
text is one of the four resource reasons is decided by comparing it with the texts Lean
itself gives for those four constructors at run time (`noAnswerTexts`), not with texts
typed here, so a rewording in another Lean version cannot turn "no answer" into "no".
Every other exception of the kernel is the answer no — also one that a defect of this
program caused (an ill-formed goal term): such a defect ends as "not proved" (exit code
1), never as proved.

**The Lean distribution** that is trusted is found through the toolchain selection of the
project (`lake env`). `distributionFault?` refuses a distribution other than the one this
program was compiled with: the Lean library this program runs with must have the source
revision this program was compiled with, and every compiled module of the distribution
that was loaded must begin with the header (format, Lean version, source revision) of the
distribution this program was compiled with. The header is what the file says of itself:
the content of the distribution is not hashed or compared.
-/

open Lean

namespace Verifier.Kernel

open Flowtract

/-- The project environment and what is known about where its modules come from. -/
structure Loaded where
  env : Environment
  /-- The library directory of the toolchain. -/
  libDir : System.FilePath
  /-- The roots of the module names that the search path finds in `libDir`. -/
  distRoots : List Name
  /-- The base environment (`none` after `load`): the modules of the distribution among those of `env`, read from `libDir` alone. -/
  base : Option Environment := none

/-- Whether a module belongs to the Lean distribution. -/
def Loaded.distModule (l : Loaded) (m : Name) : Bool := l.distRoots.contains m.getRoot

/-- Whether a constant is outside the Lean distribution (a constant without a module is
treated as outside: it is re-checked). -/
def Loaded.own (l : Loaded) (n : Name) : Bool :=
  match moduleOf l.env n with
  | some m => !l.distModule m
  | none => true

/-- Loads the modules named, with the search path of the caller (`LEAN_PATH`, which the
shell takes from the build tool of the project) followed by the library directory of the
toolchain `sysroot`. No extension state is built and no initializer is run.
The modules come in the order `loadOwn` gives them (`importDistFirst`), so that both count the same declarations as the distribution's. -/
def load (sysroot : System.FilePath) (modules : List Name) : IO Loaded := do
  let libDir ← getLibDir sysroot
  initSearchPath sysroot []
  let env ← importDistFirst modules.toArray libDir
  return { env, libDir, distRoots := ← distRootsOf env libDir }

/-- **Loads the modules into memory of this process alone.** The Lean runtime maps a compiled
file into memory where it can (`load`): the declarations are then read from pages that stay
shared with the file, and on Linux and macOS a program that rewrites the bytes of the file
in place changes what this process reads afterwards. The runtime maps a file at the address
the file names and, when that address is taken, reads the file into memory of the process
instead. So the modules are loaded twice: the first loading takes the addresses — a mapping
stays until the end of the process, also when nothing refers to it any more, because nobody calls
`Environment.freeRegions` —, the second one is answered — and only if the runtime says of every part of it
that it is **not** mapped from a file (`CompactedRegion.isMemoryMapped`; this is checked,
not assumed). `error`: a part of the second loading is mapped from a file.

What the second loading holds is what the files said at the one moment each was read; no
later change of a file changes it. Every identification this program computes and every
question it puts to the kernel about the project reads this one loading.

**The second loading has two steps.** First the modules of the distribution, with the library directory of the toolchain as the
only search path: this is the base environment. Then the other modules, with the search path of the caller, on top
of the state of the first step. So the distribution is in memory once for both environments. The base environment is
finished before anything else is read, contains none of it, and neither environment can change what is loaded. A module of the
distribution that a directory of the search path hides is read from the library directory in both. -/
def loadOwn (sysroot : System.FilePath) (modules : List Name) : IO (Except String Loaded) := do
  let first ← load sysroot modules
  let libDir := first.libDir
  let whole ← searchPathRef.get
  let imports (ms : Array Name) : Array Import := ms.map fun m => { module := m }
  -- the first environment is not referred to from here on: its map of declarations is not needed
  let dist := imports (first.env.header.moduleNames.filter first.distModule)
  let own := imports modules.toArray
  -- as `importModules` does it, but with the state kept
  let read (is : Array Import) (s : ImportState) : IO (Environment × ImportState) := withImporting do
    let (_, s) ← ImportStateM.run (importModulesCore is) s
    return (← finalizeImport s is {} (leakEnv := false) (loadExts := false), s)
  searchPathRef.set [libDir]
  let (base, s) ← try read dist default finally searchPathRef.set whole
  let (env, _) ← read own s
  if env.header.regions.isEmpty then
    return .error "the loaded modules name no part"
  if (base.header.regions ++ env.header.regions).any (·.isMemoryMapped) then
    return .error "a compiled module was mapped from its file again instead of being read into memory of the process"
  return .ok { env, libDir, distRoots := ← distRootsOf env libDir, base := some base }

/-- Whether `file` lies inside the directory `dir` (both resolved; compared by components). -/
def inside (dir file : System.FilePath) : Bool :=
  let d := dir.components
  let f := file.components
  d.length < f.length && f.take d.length == d

/-- **Where the loaded modules were read from.** A module of the project environment that
is not of the Lean distribution (`distModule`) must be one of three, by the place of its
compiled file — the one the search path finds, which is the one that was loaded —, after
resolving links: a module of the project itself, inside the directory `build` (the build
directory of the copy of the project in the directory of the run, into which the shell had
`lake` compile the copy of the sources); a module of a package the project names by a local
path, inside the directory `run` (the directory of the run in the build area of Flowtract:
the shell copied the sources of such a package there, and `lake` compiled the copy); or a
module of a package that is used as found — the packages at a fixed revision and the formal
package of Flowtract —, inside one of the directories `asFound`. `ok`: the modules read
from inside `build` (none if there is no such directory). `error`: a word for the cause
and the text — `moduleNotFound`: a loaded module whose compiled file the search path does
not find again; `moduleNotOfThisRun`: a loaded module that was read from none of the three
places (a package named by a local path whose lakefile makes `lake` build it outside its
copy, where a compiled file of an earlier run could be used again). Must be called while
the search path is the one `load` set. The fault names no path. -/
def builtModules (l : Loaded) (build run : System.FilePath) (asFound : List System.FilePath) :
    IO (Except (String × String) (List Name)) := do
  if !(← build.isDir) then return .ok []
  let buildReal ← IO.FS.realPath build
  let runReal ← IO.FS.realPath run
  let mut found := []
  for d in asFound do
    if ← d.isDir then found := (← IO.FS.realPath d) :: found
  let mut built := []
  for m in l.env.header.moduleNames do
    if l.distModule m then continue
    let file ← try
        pure (some (← IO.FS.realPath (← findOLean m)))
      catch _ => pure none
    match file with
    | none =>
      return .error ("moduleNotFound", "the compiled file of the module " ++ m.toString ++ ", which the Lean project loads, was not found again after it was loaded: a compiled file was removed or moved while the run read the project; nothing was verified")
    | some f =>
      if inside buildReal f then built := m :: built
      else if !(inside runReal f || found.any (inside · f)) then
        return .error ("moduleNotOfThisRun", "the compiled file of the module " ++ m.toString ++ ", which the Lean project loads, was read from a place that is neither the copy of the sources this run compiled in the build area of Flowtract (the project itself and the packages it names by a local path) nor a package that is used as lake finds it (a package at a fixed revision in the packages directory of the project, the formal package of Flowtract): a package named by a local path must be built inside its copy, so that no compiled file of an earlier run is used again (a lakefile of such a package that names an output directory elsewhere cannot be verified); nothing was verified")
  return .ok built.reverse

/-- The modules of `env` that the modules `work` import, directly or through other modules,
together with those modules themselves (added to `seen`). -/
partial def importClosure (env : Environment) (work : List Name) (seen : NameSet) : NameSet :=
  match work with
  | [] => seen
  | m :: rest =>
    if seen.contains m then importClosure env rest seen
    else
      let imports := match (env.getModuleIdx? m).bind fun i => env.header.moduleData[i.toNat]? with
        | some d => (d.imports.map (·.module)).toList
        | none => []
      importClosure env (imports ++ rest) (seen.insert m)

/-- The compiled files of one module that loading it reads: the file the search path finds
(resolved) and, where they exist beside it, its parts `.server` and `.private`. -/
def compiledFiles (m : Name) : IO (List String) := do
  let f ← IO.FS.realPath (← findOLean m)
  let mut out := [f.toString]
  for part in ["server", "private"] do
    let g := f.addExtension part
    if ← g.pathExists then out := out ++ [g.toString]
  return out

/-- **The compiled files that are read as the specification**: for every module that the
modules `roots` (the modules `flowtract.toml` names as the specification, and the modules
of the formal package that hold the roots of the semantics digest) import, directly or
through other modules, and that is not of the Lean distribution — the module and its
compiled files (`compiledFiles`), sorted by the name of the module. These are modules of
the project and modules of the packages the project requires (the formal package among
them). Must be called while the search path is the
one `load` set. -/
def specificationFiles (l : Loaded) (roots : List Name) : IO (List (String × List String)) := do
  let spec := importClosure l.env roots {}
  let mut out := []
  for m in l.env.header.moduleNames do
    if spec.contains m && !l.distModule m then
      out := (m.toString, ← compiledFiles m) :: out
  return (out.toArray.qsort fun a b => a.1 < b.1).toList

/-- What a declaration refers to: the constants of its type and body, and what belongs to
it (an inductive type with the types defined with it and its constructors, a constructor
with its type, a recursor with its types). -/
def refsOf (ci : ConstantInfo) : List Name :=
  ci.getUsedConstantsAsSet.toList ++
    match ci with
    | .inductInfo v => v.all ++ v.ctors
    | .ctorInfo v => [v.induct]
    | .recInfo v => v.all
    | _ => []

/-- The declarations outside the distribution that the constants `work` reach and that are not `known`: in the
re-checked environment. What a declaration in it refers to is in it too, because the kernel accepted the declaration there; so
the walk stops at it. A declaration that were missed would be a rejection of the kernel. -/
partial def closure (l : Loaded) (known : Name → Bool) (work : List Name) (acc : Std.HashMap Name ConstantInfo) :
    Std.HashMap Name ConstantInfo :=
  match work with
  | [] => acc
  | n :: rest =>
    if acc.contains n || !l.own n || known n then closure l known rest acc
    else
      match l.env.find? n with
      | none => closure l known rest acc
      | some ci => closure l known (refsOf ci ++ rest) (acc.insert n ci)

/-- The texts Lean gives for the four ways the kernel stops without an answer, rendered by
the Lean this program runs with. -/
def noAnswerTexts : IO (List String) :=
  ([.deterministicTimeout, .excessiveMemory, .deepRecursion, .interrupted] :
    List Lean.Kernel.Exception).mapM fun e => (e.toMessageData {}).toString

/-- Whether the text of a failure of the re-check says that the kernel stopped for a
resource reason: no answer was obtained. -/
def noAnswer (message : String) : IO Bool := do
  return (← noAnswerTexts).any fun s => !s.isEmpty && (message.splitOn s).length > 1

/-- The length of the part of a compiled module's header that names what wrote it: the
word `olean`, the format version, the flags, the Lean version (33 bytes) and the source
revision (40 bytes). -/
def headerLength : Nat := 80

/-- The first `headerLength` bytes of a compiled module. -/
def headerOf (file : System.FilePath) : IO ByteArray := do
  let h ← IO.FS.Handle.mk file .read
  h.read headerLength.toUSize

/-- The Lean version and the source revision a header names (text up to the first zero
byte of each field). -/
def headerText (b : ByteArray) : String × String :=
  let field (a z : Nat) : String :=
    String.ofList (((b.extract a z).toList.takeWhile (· != 0)).map fun c => Char.ofNat c.toNat)
  (field 7 40, field 40 80)

open Lean Elab Term in
/-- The header of the module `Init` of the distribution this file is compiled with, and
the source revision of the Lean that compiles it. -/
elab "compiled_distribution%" : term => do
  let libDir ← getLibDir (← getBuildDir)
  let b ← headerOf (libDir / "Init.olean")
  if b.size != headerLength then throwError "the header of Init.olean cannot be read"
  return toExpr (b.toList.map (·.toNat), Lean.githash)

/-- The header bytes of the compiled modules of the Lean distribution this program was
compiled with, and its source revision. -/
def compiledDistribution : List Nat × String := compiled_distribution%

/-- The Lean version and source revision this program was compiled with, as text. -/
def compiledLean : String :=
  let t := headerText (ByteArray.mk (compiledDistribution.1.map (·.toUInt8)).toArray)
  t.1 ++ " (" ++ t.2 ++ ")"

/-- **Is the Lean distribution of the project the one this program was compiled with?**
`none`: yes, as far as the headers say. Otherwise what differs, without a path. -/
def distributionFault? (l : Loaded) : IO (Option String) := do
  if Lean.githash != compiledDistribution.2 then
    return some ("the Lean library this program runs with has the source revision " ++ Lean.githash ++
      ", and the program was built with Lean " ++ compiledLean)
  let expected := ByteArray.mk (compiledDistribution.1.map (·.toUInt8)).toArray
  for m in l.env.header.moduleNames do
    if l.distModule m then
      let b ← headerOf (modToFilePath l.libDir m "olean")
      if b != expected then
        let t := headerText b
        return some ("the module " ++ m.toString ++ " of the Lean distribution the project selects was written by Lean " ++
          t.1 ++ " (" ++ t.2 ++ "), and this program was built with Lean " ++ compiledLean)
  return none

/-- Adds the declarations to the base environment through the kernel. `error`: the text of
the first rejection. -/
def replay (baseEnv : Environment) (consts : Std.HashMap Name ConstantInfo) :
    IO (Except String Environment) := do
  try
    let k ← baseEnv.toKernelEnv.replay consts
    return .ok (.ofKernelEnv k)
  catch e => return .error (toString e)

/-- Of the constants looked at in an environment: whether it is an axiom, and what it refers to. A declaration of an environment
never changes when others are added, so this stays right while the environment grows. -/
abbrev Refs := Std.HashMap Name (Bool × List Name)

/-- The axioms the constant reaches in `env`, sorted. `refs`: what is known of `env` from earlier walks; every walk is a whole
one, only the terms of a declaration are not searched again. -/
partial def axiomsOf (env : Environment) (n : Name) (refs : Refs := {}) : List Name × Refs :=
  let rec go (work : List Name) (seen : Std.HashSet Name) (refs : Refs) (acc : Array Name) : Array Name × Refs :=
    match work with
    | [] => (acc, refs)
    | n :: rest =>
      if seen.contains n then go rest seen refs acc
      else
        let seen := seen.insert n
        match refs[n]? with
        | some (isAxiom, rs) => go (rs ++ rest) seen refs (if isAxiom then acc.push n else acc)
        | none =>
          match env.find? n with
          | none => go rest seen refs acc
          | some ci =>
            let rs := refsOf ci
            let isAxiom := ci matches .axiomInfo _
            go (rs ++ rest) seen (refs.insert n (isAxiom, rs)) (if isAxiom then acc.push n else acc)
  let (found, refs) := go [n] {} refs #[]
  ((found.qsort Name.lt).toList, refs)

/-- The list of the assumption constants named, as a term. -/
def assumptionsExpr (as : List Name) : Expr :=
  listExpr (.const ``AssumptionDef []) (as.map fun a => .const a [])

/-- **The project's constant of contracts, as a term** (`all` of the goals): the constant
`flowtract.toml` names, or the empty list if it names none. -/
def contractsExpr : Option Name → Expr
  | some c => .const c []
  | none => .app (.const ``List.nil [.zero]) (.const ``GoogleSql.Core.Contract [])

/-- **The terms of a run that the questions are put with.** -/
structure Terms where
  /-- The project's constant of contracts (`contractsExpr`). -/
  contracts : Expr
  /-- The model without cases, where every node is made by one query (`toExpr`; not trusted): the goals of the project are stated for it. -/
  plain : Option Expr
  /-- The model term (`toExpr` of the pipeline with its cases, or `Model.program` of `plain`; not trusted). -/
  model : Expr
  /-- The tree literal of the model of the run (`quoteTree`; trusted). -/
  tree : Expr

/-- **The certified goal**: `Flowtract.Verify.certPost all tree s [a₁, …]`, `certSuccess`,
`certRun` or `certSat`, with the project's constant of contracts, the tree literal of the model of the
run and the constants named. This is the proposition the kernel is asked about. For the theorem of a
counterexample: `certPostRefutes all tree s [a₁, …] data` or `certRunRefutes all tree [a₁, …] data`,
with `data` the tree literal of what was read from the data constant. -/
def certGoalExpr (t : Terms) (g : Verify.GoalTerm) (data : Expr := t.tree) : Expr :=
  match g with
  | .postRefutes s as _ =>
    mkApp5 (.const ``Verify.certPostRefutes []) t.contracts t.tree (.const s []) (assumptionsExpr as) data
  | .runRefutes as _ => mkApp4 (.const ``Verify.certRunRefutes []) t.contracts t.tree (assumptionsExpr as) data
  | .post s as => mkApp4 (.const ``Verify.certPost []) t.contracts t.tree (.const s []) (assumptionsExpr as)
  | .success s as => mkApp4 (.const ``Verify.certSuccess []) t.contracts t.tree (.const s []) (assumptionsExpr as)
  | .run as => mkApp3 (.const ``Verify.certRun []) t.contracts t.tree (assumptionsExpr as)
  | .sat as => mkApp3 (.const ``Verify.certSat []) t.contracts t.tree (assumptionsExpr as)

/-- **The theorem as one about the pipeline with its cases.** Where the goals of the project are stated for the model without cases,
the theorem is passed through the one that says that the two goals are the same. The kernel checks the result like any other term. -/
def liftExpr (t : Terms) (g : Verify.GoalTerm) (thm : Expr) (rows : Option Verify.WitnessRows := none) : Expr :=
  match t.plain with
  | none => thm
  | some m =>
    let strings := .app (.const ``List [.zero]) (.const ``String [])
    let nil := mkApp2 (.const ``Eq.refl [.succ .zero]) strings (.app (.const ``List.nil [.zero]) (.const ``String []))
    -- the model stands for the whole pipeline (`Model.Alone`): no table is absent, and its moments and their order are the computed ones
    let names := mkApp2 (.const ``Prod [.zero, .zero]) (.const ``String []) (.const ``String [])
    let same (ty e : Expr) : Expr := mkApp2 (.const ``Eq.refl [.succ .zero]) ty e
    let alone := mkApp4 (.const ``Verify.Model.Alone.mk []) m nil (same strings (.app (.const ``Verify.Model.clocks []) m))
      (same (.app (.const ``List [.zero]) names) (.app (.const ``Verify.Model.order []) m))
    let all := t.contracts
    match g with
    | .post s as => mkAppN (.const ``Verify.Model.program_post []) #[m, all, .const s [], assumptionsExpr as, alone, thm]
    | .success s as => mkAppN (.const ``Verify.Model.program_success []) #[m, all, .const s [], assumptionsExpr as, alone, thm]
    | .run as => mkAppN (.const ``Verify.Model.program_run []) #[m, all, assumptionsExpr as, alone, thm]
    | .sat as => match rows with
      | none => mkAppN (.const ``Verify.Model.program_sat []) #[m, all, assumptionsExpr as, alone, thm]
      | some k => mkAppN (.const ``Verify.Model.program_shown []) #[m, all, assumptionsExpr as, alone, toExpr k, thm]
    | .postRefutes s as c =>
      mkAppN (.const ``Verify.Model.program_postRefutes []) #[all, .const s [], assumptionsExpr as, .const c [], m, alone, nil, thm]
    | .runRefutes as c =>
      mkAppN (.const ``Verify.Model.program_runRefutes []) #[all, assumptionsExpr as, .const c [], m, alone, nil, thm]

/-- **The bridging term** for the theorem `thm`: `certPost_intro all model tree s [a₁, …] cert thm`
(and its siblings), where `cert` is the theorem `Program.toTree model = tree` the kernel
accepted. It is well typed exactly if `thm` is a proof of the goal of `model`
(`postGoal model all s [a₁, …]`, …; `liftExpr`), and its type is then the certified goal. For the theorem
of a counterexample: `certPostRefutes_intro all model tree s [a₁, …] c data cert (Eq.refl data) thm`
(and `certRunRefutes_intro`), with `c` the data constant of the project: it is well typed
exactly if the tree of `c` reduces to the tree literal `data` and `thm` is a proof of
`postRefutes model all s [a₁, …] c`. For a satisfiability theorem that states more (`rows`), `thm` is
passed through `Verify.Program.satGoal_of_shown` first. -/
def bridgeExpr (t : Terms) (cert thm : Name) (g : Verify.GoalTerm) (data : Expr := t.tree)
    (rows : Option Verify.WitnessRows := none) : Expr :=
  let refl := mkApp2 (.const ``Eq.refl [.succ .zero]) (.const ``Verify.Tree []) data
  let all := t.contracts
  let proof := liftExpr t g (.const thm []) rows
  match g with
  | .postRefutes s as c =>
    mkAppN (.const ``Verify.certPostRefutes_intro [])
      #[all, t.model, t.tree, .const s [], assumptionsExpr as, .const c [], data, .const cert [], refl,
        proof]
  | .runRefutes as c =>
    mkAppN (.const ``Verify.certRunRefutes_intro [])
      #[all, t.model, t.tree, assumptionsExpr as, .const c [], data, .const cert [], refl, proof]
  | .post s as =>
    mkAppN (.const ``Verify.certPost_intro [])
      #[all, t.model, t.tree, .const s [], assumptionsExpr as, .const cert [], proof]
  | .success s as =>
    mkAppN (.const ``Verify.certSuccess_intro [])
      #[all, t.model, t.tree, .const s [], assumptionsExpr as, .const cert [], proof]
  | .run as =>
    mkAppN (.const ``Verify.certRun_intro [])
      #[all, t.model, t.tree, assumptionsExpr as, .const cert [], proof]
  | .sat as =>
    let proof := match rows with
      | none => proof
      | some k => mkAppN (.const ``Verify.Program.satGoal_of_shown []) #[t.model, all, assumptionsExpr as, toExpr k, proof]
    mkAppN (.const ``Verify.certSat_intro [])
      #[all, t.model, t.tree, assumptionsExpr as, .const cert [], proof]

/-- The certified form of what a satisfiability theorem states about the rows of the input tables
(`Verify.certShown`), and the bridging term for the theorem `thm`. For the report only. -/
def shownExprs (t : Terms) (cert thm : Name) (as : List Name) (k : Verify.WitnessRows) : Expr × Expr :=
  (mkApp4 (.const ``Verify.certShown []) t.contracts t.tree (assumptionsExpr as) (toExpr k),
   mkAppN (.const ``Verify.certShown_intro [])
     #[t.contracts, t.model, t.tree, assumptionsExpr as, toExpr k, .const cert [], liftExpr t (.sat as) (.const thm []) (some k)])

/-- **The question whether the declared contracts fit the run**: the certified goal
`certDeclared all tree` and the bridging term, whose last argument is the computation of
`Verify.declaredB model all` by the kernel. -/
def declaredExprs (t : Terms) (cert : Name) : Expr × Expr :=
  (mkApp2 (.const ``Verify.certDeclared []) t.contracts t.tree,
   mkAppN (.const ``Verify.certDeclared_intro [])
     #[t.contracts, t.model, t.tree, .const cert [],
       mkApp2 (.const ``Eq.refl [.succ .zero]) (.const ``Bool []) (.const ``Bool.true [])])

/-- The name of the theorem `Program.toTree model = tree` that is added to the re-checked
environment. No module declares a name below `_flowtract_run`; the run ends as a failure if
the project has it. -/
def certificateName : Name := `_flowtract_run.modelCertificate

/-- **The certificate of the model term**, as a declaration for the kernel:
`theorem _flowtract_run.modelCertificate : Program.toTree model = tree := Eq.refl tree`.
The kernel accepts it exactly if the tree of the model term reduces to the tree literal. -/
def certificate (model tree : Expr) : ConstantInfo :=
  let treeType : Expr := .const ``Verify.Tree []
  .thmInfo
    { name := certificateName, levelParams := []
      type := mkApp3 (.const ``Eq [.succ .zero]) treeType
        (.app (.const ``Verify.Program.toTree []) model) tree
      value := mkApp2 (.const ``Eq.refl [.succ .zero]) treeType tree
      all := [certificateName] }

def checkOf (r : Except Kernel.Exception Bool) : Verify.Check :=
  match r with
  | .ok true => .yes
  | .ok false => .no
  | .error .deterministicTimeout => .failed "the kernel stopped at its time limit"
  | .error .excessiveMemory => .failed "the kernel stopped at its memory limit"
  | .error .deepRecursion => .failed "the kernel stopped at its recursion limit"
  | .error .interrupted => .failed "the kernel was interrupted"
  | .error _ => .no

/-- **Does the theorem prove the certified goal?** In `env`: the certified goal `goal` is a
well-typed proposition, the bridging term `bridge` is accepted by the kernel's type
checker, and the type the kernel gives it is definitionally equal to `goal`. A goal that
is not well typed (a named constant that does not exist or is of another type) and a
bridging term that is not well typed (a theorem of another proposition) are the answer no. -/
def proves (env : Environment) (bridge goal : Expr) : Verify.Check :=
  let wellTyped : Except Kernel.Exception Bool := do
    let t ← Lean.Kernel.check env {} goal
    Lean.Kernel.isDefEq env {} t (.sort .zero)
  match checkOf wellTyped with
  | .yes =>
    checkOf (do
      let type ← Lean.Kernel.check env {} bridge
      Lean.Kernel.isDefEq env {} type goal)
  | other => other

/-- **Is the term `a`, which must be well typed, definitionally equal to `b`?** In `env`,
by the kernel. Used for the certified reading: `Spec.systemsTree ‹constant›` against the
tree literal of what was read. -/
def sameValue (env : Environment) (a b : Expr) : Verify.Check :=
  checkOf (do
    let ta ← Lean.Kernel.check env {} a
    let tb ← Lean.Kernel.check env {} b
    if !(← Lean.Kernel.isDefEq env {} ta tb) then return false
    Lean.Kernel.isDefEq env {} a b)

end Verifier.Kernel
