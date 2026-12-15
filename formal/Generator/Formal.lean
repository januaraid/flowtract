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
* `check` looks at the compiled files, inside the directories that were handed over as "the
  formal package of the project", of every module of a loaded environment: the module must
  be in the table, and the file must have the size and the hash of the table. Anything
  else — a module the tool does not have, a module with other bytes — is a fault.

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

/-- **The compiled modules of the formal package this program was built with**: name, size
and hash of the compiled file. -/
def toolModules : List (String × Nat × Nat) := formal_modules%

/-- Whether `file` lies inside the directory `dir` (both resolved; compared by components). -/
def inside (dir file : System.FilePath) : Bool :=
  let d := dir.components
  let f := file.components
  d.length < f.length && f.take d.length == d

/-- **Whether the modules the project was compiled against, in the directories `dirs`, are
the ones of this tool.** Looked at is every compiled file of a module of `env` that lies
inside one of the directories (links resolved): the file the search path finds for the
module, and the file of that module's name below every entry of the search path and of
`LEAN_PATH` that lies inside one of the directories — the build tool names the library
directory of the package there, and the compiler of the project read the module from it,
also when this program finds the module of that name in a directory of its own first.
`none`: every such file is the file of a module of `toolModules` with the same size and
hash, and has no part `.server` or `.private` beside it. `some text`: the first module for
which this is not so. Must be called while the search path is the one the environment was
loaded with. The text names no path. -/
def check (env : Environment) (dirs : List System.FilePath) : IO (Option String) := do
  let mut real := []
  for d in dirs do
    if ← d.isDir then real := (← IO.FS.realPath d) :: real
  if real.isEmpty then return none
  let fromEnv := match ← IO.getEnv "LEAN_PATH" with
    | some v => System.SearchPath.parse v
    | none => []
  let mut entries := []
  for e in (← searchPathRef.get) ++ fromEnv do
    if ← e.isDir then
      let r ← IO.FS.realPath e
      if real.any (fun d => d == r || inside d r) && !entries.contains r then entries := r :: entries
  for m in env.header.moduleNames do
    let found ← try pure (some (← IO.FS.realPath (← findOLean m))) catch _ => pure none
    let mut files := match found with
      | some f => if real.any (inside · f) then [f] else []
      | none => []
    for e in entries do
      let f := modToFilePath e m "olean"
      if (← f.pathExists) && !files.contains f then files := f :: files
    for f in files do
      let tail := ", which the Lean project loads from the package it names as the formal package of Flowtract (a package required by a local path under the name of the formal package), "
      let advice := ". A package is used without being built again in the run only when its compiled modules are exactly the ones this version of Flowtract was built with: require the formal package that belongs to this version of Flowtract, unchanged and compiled, or give the package another name, so that it is copied and built in the run like every package named by a local path; nothing was verified"
      match toolModules.lookup m.toString with
      | none =>
        return some ("the module " ++ m.toString ++ tail ++ "is not a module of the formal package this program was built with" ++ advice)
      | some expected =>
        for part in ["server", "private"] do
          if ← (f.addExtension part).pathExists then
            return some ("the compiled module " ++ m.toString ++ tail ++ "has a part ." ++ part ++ " beside it, which the formal package this program was built with does not have" ++ advice)
        let bytes ← IO.FS.readBinFile f
        if content bytes != expected then
          return some ("the compiled file of the module " ++ m.toString ++ tail ++ "is not the file this program was built with (its size or its content differs: the package was changed, compiled by another build, or belongs to another version of Flowtract)" ++ advice)
  return none

end Generator.Formal
