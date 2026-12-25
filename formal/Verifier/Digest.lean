import Verifier.Closure
import Verifier.Kernel

/-!
# Verifier.Digest — computing the identifications of `Flowtract.SemanticsDigest`

`Flowtract.SemanticsDigest` defines what is hashed: the closure of a list of root
declarations in an extracted environment (`closure`), serialized (`Closure.serialize`).
`Verifier.Closure` reads the environment into the extraction and computes the digest with functions
that are proved equal to those definitions (`Tables.digest_eq`, `serialize_eq`; together
`Tables.digest_same`), with SHA-256 as the hash. Reading the environment and SHA-256 are program code
and a trust boundary.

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
unmodified build. When Lake compiles this file, SHA-256 runs as native code (the library `Sha256` of
`lakefile.toml`, made from the same source as the code in the executable); everything else is interpreted.
Where Lake does not load that library (`lake env lean`), SHA-256 is interpreted too: slower, the same value.
-/

open Lean Meta
open Flowtract Flowtract.Catalog

namespace Verifier.Digest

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

-- every declaration the roots reach is read here, in one elaboration
set_option maxHeartbeats 2000000 in
/-- **The semantics digest of the tool**: `Flowtract.SemanticsDigest.digest` of the formal
specification this program was compiled with. -/
def toolSemantics : Digest := tool_semantics%

end Verifier.Digest
