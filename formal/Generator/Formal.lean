import Lean
import Flowtract

/-!
# Generator.Formal — the compiled formal package this tool was built with

A project names the formal package of Flowtract as a package it requires, and the compiled
modules of that package are not built again in a run: they are used as `lake` finds them.
A name is no identification — any package can be called like the formal package — so a
package that is used in this way is compared with **the compiled modules this program was
built with**:

* `toolModules` is the table of every module of the library `Flowtract` in the environment
  this file is compiled in (the file imports the root module `Flowtract`): its name, the
  size of its compiled file and a 64-bit hash of the bytes of that file. The table is
  computed when this file is compiled (`formal_modules%`) and is a constant of the
  executables; the file is compiled again whenever a module of `Flowtract` changes.
* `check` looks at the compiled files of every module of a loaded environment. A module
  whose name is in the table must be the module of the table **wherever it was loaded
  from**: the file the search path finds for it, and the file of that name below every
  entry of the search path and of `LEAN_PATH`, must have the size and the hash of the
  table (so a formal package whose compiled files lie elsewhere than in its own
  directory — a build directory its lakefile names — is compared all the same). A module
  whose name is not in the table must not have a compiled file inside the directories
  that were handed over as "the formal package of the project". Anything else — a module
  of the tool with other bytes, a module the tool does not have in that package — is a
  fault.
* `strayModule` is the rule of origin of the mode `--schemas` of the generator: every
  module of a loaded environment was read from inside one of the directories given (the
  directory of the run, the packages used as found, the directories given with `--path`, the Lean
  distribution).

So a package that only carries the name, and a formal package that was edited and compiled
again, are not used as found: the run that finds one ends before anything is judged.

**What this does not show.** The hash is `ByteArray.hash` of the Lean runtime (64 bits, not
a cryptographic hash): it finds a file that differs by an ordinary change, and it is no
obstacle to a file that was constructed to have the same size and hash, which is deliberate
tampering and a stated trust boundary. The file is read again for the comparison, after the
environment was loaded from it; a file exchanged in between is not seen. That the compiled
modules this program was built with are the compilation of the sources of the formal
package is the trust in the build of the tool, as for the executable itself. The parts
`.server` and `.private` that a compiled module may have beside it do not exist for the
formal package; a module of the directory that has one is a fault.
-/

open Lean

namespace Generator.Formal

/-- Size and 64-bit hash of the bytes of a compiled file. -/
def content (bytes : ByteArray) : Nat × Nat := (bytes.size, (hash bytes).toNat)

open Lean Elab Term in
/-- The modules of the library `Flowtract` of the environment this file is compiled in, each
with the content of its compiled file, as a literal. -/
elab "formal_modules%" : term => do
  let env ← getEnv
  let mut out : Array (String × Nat × Nat) := #[]
  for m in env.header.moduleNames do
    if m.getRoot == `Flowtract then
      let bytes ← IO.FS.readBinFile (← findOLean m)
      out := out.push (m.toString, content bytes)
  if out.isEmpty then throwError "no module of the library Flowtract is in the environment"
  return toExpr out.toList

set_option maxRecDepth 16384 in -- one step per module of the list
/-- **The compiled modules of the formal package this program was built with**: name, size
and hash of the compiled file. -/
def toolModules : List (String × Nat × Nat) := formal_modules%

/-- Whether `file` lies inside the directory `dir` (both resolved; compared by components). -/
def inside (dir file : System.FilePath) : Bool :=
  let d := dir.components
  let f := file.components
  d.length < f.length && f.take d.length == d

/-- **Whether the modules of the formal package that the project was compiled against are
the ones of this tool.** Looked at is, for every module of `env`, the compiled file the
search path finds for it and the file of that module's name below every entry of the
search path and of `LEAN_PATH` (links resolved) — the build tool names the library
directories of the packages there, and the compiler of the project read the module from
one of them, also when this program finds the module of that name in a directory of its
own first. `none`: every such file of a module whose name is in `toolModules` has the size
and the hash of the table and no part `.server` or `.private` beside it, wherever it lies;
and no such file of a module whose name is not in the table lies inside one of the
directories `dirs` (the packages the project offers as the formal package). `some text`:
the first module for which this is not so. Must be called while the search path is the one
the environment was loaded with. The second text is the compiled file the fault is about,
below the directory of `named` it lies in (a directory and what it is called in a message;
the packages used as found), with `/`; it is empty for a file that lies in none of them,
and the first text then names the module only. -/
def check (env : Environment) (dirs : List System.FilePath) (named : List (System.FilePath × String)) :
    IO (Option (String × String)) := do
  let mut places := []
  for (d, name) in named do
    if ← d.isDir then places := (← IO.FS.realPath d, name) :: places
  let placed := places
  let at_ (f : System.FilePath) : String :=
    match placed.find? fun p => inside p.1 f with
    | some (d, name) => "/".intercalate (name :: f.components.drop d.components.length)
    | none => ""
  let which (f : System.FilePath) : String :=
    if (at_ f).isEmpty then "" else " (the file " ++ at_ f ++ ")"
  let mut real := []
  for d in dirs do
    if ← d.isDir then real := (← IO.FS.realPath d) :: real
  let fromEnv := match ← IO.getEnv "LEAN_PATH" with
    | some v => System.SearchPath.parse v
    | none => []
  let mut entries := []
  for e in (← searchPathRef.get) ++ fromEnv do
    if ← e.isDir then
      let r ← IO.FS.realPath e
      if !entries.contains r then entries := r :: entries
  let advice := ". Why it is refused: the formal package is used without being built again in the run, and so only when its compiled modules are exactly the ones this version of Flowtract was built with. What to do: require the formal package that belongs to this version of Flowtract, unchanged (the [[require]] for a release is printed by `flowtract --version`). If the project requires it at the tag of this release already, a compiled file of it is damaged: remove the directory .lake/packages/flowtract-formal/.lake/build of the project (`lake` does not repair what is in it) and run this command again, which compiles the package from its source; `flowtract upgrade --apply yes`, run after the removal, places the compiled modules of the release instead. Otherwise change the requirement. " ++ Flowtract.Verify.renewPackages ++ ". If you changed the formal package yourself, build the executables of Flowtract again from it; a package of your own must not be named like the formal package and must not have modules named like its modules; nothing was verified"
  for m in env.header.moduleNames do
    let found ← try pure (some (← IO.FS.realPath (← findOLean m))) catch _ => pure none
    let mut files := found.toList
    for e in entries do
      let f := modToFilePath e m "olean"
      if ← f.pathExists then
        let r ← IO.FS.realPath f
        if !files.contains r then files := r :: files
    match toolModules.lookup m.toString with
    | none =>
      if let some f := files.find? fun f => real.any (inside · f) then
        return some ("the module " ++ m.toString ++ which f ++ ", which the Lean project loads from the package it names as the formal package of Flowtract (a package required by a local path under the name of the formal package), is not a module of the formal package this program was built with" ++ advice, at_ f)
    | some expected =>
      for f in files do
        for part in ["server", "private"] do
          if ← (f.addExtension part).pathExists then
            return some ("the compiled module " ++ m.toString ++ which f ++ " of the formal package of Flowtract, which the Lean project loads, has a part ." ++ part ++ " beside it, which the formal package this program was built with does not have" ++ advice, at_ f)
        let bytes ← IO.FS.readBinFile f
        if content bytes != expected then
          return some ("a compiled file of the module " ++ m.toString ++ which f ++ " of the formal package of Flowtract, which the Lean project loads or can load, is not the file this program was built with (its size or its content differs: the package was changed, compiled by another build, or belongs to another version of Flowtract)" ++ advice, at_ f)
  return none

/-- The compiled files below the library directory `dir` that are not the ones of `toolModules`: modules the table does not
have, and modules whose file has another size or hash. For the packaging of a release, which carries these files. -/
def notOfTool (dir : System.FilePath) (modules : List String) : IO (List String) :=
  modules.filterM fun m => do
    let file := modToFilePath dir m.toName "olean"
    return toolModules.lookup m != some (content (← IO.FS.readBinFile file))

/-- **A module that was read from none of the places given**: the first module of `env`
whose compiled file — the one the search path finds, links resolved — does not lie inside
one of the directories `places` (those that exist, resolved); `none`: there is none. A
module whose file is not found again counts as such a module. Must be called while the
search path is the one the environment was loaded with. -/
def strayModule (env : Environment) (places : List System.FilePath) : IO (Option Name) := do
  let mut real := []
  for d in places do
    if ← d.isDir then real := (← IO.FS.realPath d) :: real
  for m in env.header.moduleNames do
    let found ← try pure (some (← IO.FS.realPath (← findOLean m))) catch _ => pure none
    match found with
    | some f => if !real.any (inside · f) then return some m
    | none => return some m
  return none

end Generator.Formal
