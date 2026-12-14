import Lean
import Generator.Read
import Flowtract.SemanticsDigest
import Verifier.Kernel

/-!
# Verifier.Digest — computing the identifications of `Flowtract.SemanticsDigest`

`Flowtract.SemanticsDigest` defines what is hashed: the closure of a list of root
declarations in an extracted environment (`closure`), serialized (`Closure.serialize`).
This file reads the environment into the extraction and applies those definitions as they
are, with SHA-256 as the hash. Reading the environment and SHA-256 are program code and a
trust boundary.

**What is read.** Only the declarations the roots reach are read (`gather`): a root, then
every declaration its type and body name, and so on. A declaration of the Lean
distribution (`Verifier.Kernel.Loaded.distModule`) is read as an *external* one — name,
kind, type and the identity `Lean <version>` of the library, not followed further; every
other declaration (the formal package, the project) is read with its body and followed.
The reading of one declaration is the one of the requirement catalog
(`Generator.readDecl`: the term is converted, rebuilt and compared with the original).
`closure` then runs on this partial extraction. It gives what it would give on the whole
environment, because it looks declarations up by name and only those it reaches; a
declaration that was not read, or could not be read, makes it answer "no digest" — never a
digest of less.

**The digest of the tool** is computed by the same code from the environment this program
is compiled in (`tool_semantics%`, elaborated when this file is compiled) and is a constant
of the executable. It is not typed by hand, and it changes with every change of a
declaration the roots reach, because this file is compiled again when the formal package
changes. What remains trusted: that the executable was built from that environment by the
unmodified build.
-/

open Lean Meta
open Flowtract Flowtract.Catalog

namespace Verifier.Digest

/-- The bound of the traversals (`Reach.reach`); far above the number of declarations. -/
def limit : Nat := 10000000

/-- SHA-256 of the serialized closure. -/
def hash (c : SemanticsDigest.Closure) : Digest :=
  "sha256:" ++ Generator.Sha256.hex c.serialize

/-- The declarations the roots reach, each read once. A root or a referred name that is
not in the environment is left out (the closure then has no digest). -/
partial def gather (t : Generator.Target) (own : Name → Bool) (work : List Name)
    (seen : NameSet) (acc : Array Decl) : Generator.ConvM (Array Decl) := do
  match work with
  | [] => return acc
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

/-- The partial extraction for the roots. -/
def extraction (env : Environment) (own : Name → Bool) (source : Generator.Source)
    (roots : List Name) : IO Extraction := do
  let t : Generator.Target :=
    { env, modules := {}, source, origin := s!"Lean {Lean.versionString}" }
  let act : MetaM (Array Decl) := (gather t own roots {} #[]).run' {}
  let (decls, _) ← act.run'.toIO
    { fileName := "<verify>", fileMap := default, maxHeartbeats := 0 } { env }
  return { modules := [], decls := decls.toList, index := [], problems := [] }

/-- The digest of the closure of the named declarations. -/
def closureDigest (x : Extraction) (names : List Name) : Option Digest :=
  SemanticsDigest.closureDigest hash limit x (names.map (·.toString))

open Lean Elab Term in
/-- The semantics digest of the environment this file is compiled in, as a literal. -/
elab "tool_semantics%" : term => do
  let env ← getEnv
  let libDir ← getLibDir (← getBuildDir)
  let dist ← Verifier.Kernel.distRootsOf env libDir
  let own : Name → Bool := fun n =>
    match Verifier.Kernel.moduleOf env n with
    | some m => !dist.contains m.getRoot
    | none => true
  let x ← extraction env own {} SemanticsDigest.roots
  match SemanticsDigest.digest hash limit x with
  | some d => return toExpr d
  | none => throwError "the semantics digest of the tool cannot be computed: a root is missing or a reachable declaration could not be read"

/-- **The semantics digest of the tool**: `Flowtract.SemanticsDigest.digest` of the formal
specification this program was compiled with. -/
def toolSemantics : Digest := tool_semantics%

end Verifier.Digest
