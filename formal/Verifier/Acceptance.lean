import Verifier.Judge
import Verifier.Terms
import Generator.Formal

/-!
# Verifier.Acceptance — the identification of the rules by which the verifier accepts

The semantics digest (`Flowtract.SemanticsDigest`) covers what a proof goal **means**. By which rules a proof counts as one of a goal
— which facts are asked of the kernel, the comparison of theorem and goal, the axioms that are permitted, the conditions of an established
verification — is outside it on purpose: no run needs it, because every run applies its own rules. A **saved** result was made by the
rules of the version that wrote it. If a later version corrects one of them, the earlier result may be one this version would refuse;
so it is compared by these rules, too (`Verify.Saved.Kind.acceptance`).

**What is identified.** Every declaration outside the Lean distribution that the roots below reach through types and bodies: those of the
specification (`Verify.outcome` and what it consists of) and those of this program (`inputOf`: loading the project, the questions to
the kernel, the walk over the axioms), and the two questions whether the Lean distribution and the formal package a project loads are those
of this program (`Kernel.distributionFault?`, `Generator.Formal.check`). A declaration is written as it is in the compiled environment (`Terms.declaration`), so a
change of a comment or of the layout changes nothing. For code the kernel does not unfold (`partial`, `implemented_by`) the code that
runs is followed as well. A theorem is written by its name only: it computes nothing. The value is computed when this file is
compiled, like that of the semantics (`Verifier.Digest.toolSemantics`); no number is kept by hand, and nothing has to be remembered when
a rule changes. A change that alters no rule — of the text of a refusal, for example, which stands in
the same code as the rule — changes the value too. That errs on the safe side: no text can be left out by its look, because names a rule compares are texts as well.

**What is not identified**, and stays trusted: the content of the two tables those two questions compare with (`tables`: they differ from
system to system, and the identification has to be the same on every system); the reports and the command line (`Verifier.Main` beyond `inputOf`), the shell in Rust
(copying and building the project, the comparison of bytes), code of the Lean distribution beyond its version, and that the
executable was built from this environment.
-/

open Lean Meta
open Flowtract

namespace Verifier.Acceptance

/-- What is run in place of the body of `n`, where that is other code: what `implemented_by` names, and the recursive code Lean keeps for
a `partial` definition. -/
def codeOf (env : Environment) (n : Name) : List Name :=
  (Compiler.getImplementedBy? env n).toList ++ [Compiler.mkUnsafeRecName n].filter env.contains

/-- The declarations `own` that the names of `work` reach. -/
partial def reached (env : Environment) (own : Name → Bool) (work : List Name) (acc : NameMap ConstantInfo) : NameMap ConstantInfo :=
  match work with
  | [] => acc
  | n :: rest =>
    if acc.contains n || !own n then reached env own rest acc
    else
      match env.find? n with
      | none => reached env own rest acc
      | some ci =>
        let next := match ci with
          | .thmInfo _ => []
          | _ => Kernel.refsOf ci ++ codeOf env n
        reached env own (next ++ rest) (acc.insert n ci)

def write (n : Name) (ci : ConstantInfo) : Terms.SerM Unit :=
  match ci with
  | .thmInfo _ => do let _ ← Terms.node ("T " ++ Terms.nameText n)
  | _ => Terms.declaration n ci

/-- Where the rules begin: how the input of a verification is made, what follows from it, and what a report calls established. -/
def roots : List Name :=
  [``Verifier.prepare, ``Verifier.inputOf, ``Verify.outcome, ``Cli.exitCode, ``Report.established, ``Kernel.distributionFault?, ``Generator.Formal.check]

/-- The tables made when the program is built, of the compiled files of Lean and of the formal package. Only their names are part of the
identification. The scripts of a release compare the value over the archives of the three systems. -/
def tables : List Name := [``Kernel.compiledDistribution, ``Generator.Formal.toolModules]

open Lean Elab Term in
/-- The identification of the rules in the environment this file is compiled in, as a literal. -/
elab "acceptance_rules%" : term => do
  let env ← getEnv
  let dist ← Kernel.distRootsOf env (← getLibDir (← getBuildDir))
  let own : Name → Bool := fun n => !tables.contains n && (Kernel.moduleOf env n).any fun m => !dist.contains m.getRoot
  let found := reached env own roots {}
  if let some n := roots.find? fun n => !found.contains n then
    throwError "the acceptance rules cannot be identified: {n} is not in the environment"
  return toExpr (Terms.digest (roots.map Terms.nameText) found.toArray write)

set_option maxHeartbeats 2000000 in
/-- **The identification of the rules by which this version accepts a proof and calls a verification established.** -/
def rules : Digest := acceptance_rules%

end Verifier.Acceptance
