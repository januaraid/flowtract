import Flowtract
import FlowtractTools

/-! Prints the property baseline (one line per catalog theorem) to stdout.
Usage (in formal/): `lake env lean scripts/PropertyBaseline.lean > baselines/vX.Y.tsv`.
A baseline is created only for a reviewed version; changing it requires review. -/

open Lean Elab Command FlowtractTools

#eval show CommandElabM Unit from do
  let names ← liftCoreM catalog
  IO.println s!"# flowtract property baseline; lean {Lean.versionString}; columns: id statementFp dependencyFp axioms"
  for n in names do
    let f ← liftCoreM (fingerprint n)
    IO.println (render f)
