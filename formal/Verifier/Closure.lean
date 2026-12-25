import Lean
import Generator.Read
import Flowtract.SemanticsDigest

/-!
# Verifier.Closure — reading what a declaration depends on, and its digest

The part of `Verifier.Digest` that the model generator uses too: the identification of a contract
(`Generator.Contracts`) is the digest of its closure, computed as every other identification. What is
read and what is trusted: `Verifier.Digest`. Also here: which modules belong to the Lean distribution.
-/

open Lean Meta
open Flowtract Flowtract.Catalog

namespace Verifier.Kernel

/-- The module a constant comes from. -/
def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

/-- The roots of the module names of `env` that the current search path finds in the
library directory `libDir` of the toolchain. -/
def distRootsOf (env : Environment) (libDir : System.FilePath) : IO (List Name) := do
  let sp ← searchPathRef.get
  let lib ← IO.FS.realPath libDir
  let roots := (env.header.moduleNames.map (·.getRoot)).toList.eraseDups
  let mut dist := []
  for r in roots do
    if let some d ← sp.findRootWithExt "olean" r then
      if (← IO.FS.realPath d) == lib then dist := r :: dist
  return dist

end Verifier.Kernel

namespace Verifier.Digest

/-- The bound of the traversals (`Reach.reach`); far above the number of declarations. -/
def limit : Nat := 10000000

/-- SHA-256 of the serialized closure. -/
def hash (c : SemanticsDigest.Closure) : Digest :=
  "sha256:" ++ Generator.Sha256.hex c.serialize

/-- The declarations the roots reach, each read once. A root or a referred name that is
not in the environment is left out (the closure then has no digest). -/
partial def gather (t : Generator.Target) (own : Name → Bool) (work : List Name)
    (seen : NameSet) (acc : Array Decl) : Generator.ConvM (NameSet × Array Decl) := do
  match work with
  | [] => return (seen, acc)
  | n :: rest =>
    if seen.contains n then gather t own rest seen acc
    else
      let seen := seen.insert n
      let some ci := t.env.find? n | gather t own rest seen acc
      let external := !own n
      let some d ← Generator.readDecl t ci external | gather t own rest seen acc
      if external then gather t own rest seen (acc.push d)
      else
        let names := (← get).names
        let next := d.entry.refs.filterMap fun r => names[r]?
        gather t own (next ++ rest) seen (acc.push d)

/-- What was read from an environment: the names looked at, with everything they reach, and the declarations. -/
structure Gathered where
  seen : NameSet := {}
  decls : Array Decl := #[]

def Gathered.extraction (g : Gathered) : Extraction := { modules := [], decls := g.decls.toList, index := [], problems := [] }

/-- The declarations the roots reach, added to those of `before`, which were read from **the same environment**: `before` holds
everything its names reach, so nothing of it is read a second time. -/
def extended (env : Environment) (own : Name → Bool) (source : Generator.Source) (before : Gathered) (roots : List Name) : IO Gathered := do
  let t : Generator.Target :=
    { env, modules := {}, source, origin := s!"Lean {Lean.versionString}" }
  let act : MetaM (NameSet × Array Decl) := (gather t own roots before.seen before.decls).run' {}
  let ((seen, decls), _) ← act.run'.toIO
    { fileName := "<verify>", fileMap := default, maxHeartbeats := 0 } { env }
  return { seen, decls }

/-- The partial extraction for the roots. -/
def extraction (env : Environment) (own : Name → Bool) (source : Generator.Source) (roots : List Name) : IO Extraction :=
  (·.extraction) <$> extended env own source {} roots

/-- The digest of the closure of the named declarations. -/
def closureDigest (x : Extraction) (names : List Name) : Option Digest :=
  SemanticsDigest.closureDigest hash limit x (names.map (·.toString))

end Verifier.Digest
