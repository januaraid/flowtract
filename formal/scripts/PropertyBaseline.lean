import Flowtract
import FlowtractRegression
import FlowtractTools

/-! Prints a property baseline (format 2, SHA-256, `flowtract-ser-1`) to stdout.
Usage (in formal/): `lake env lean scripts/PropertyBaseline.lean > baselines/<id>.tsv`.
A baseline becomes active only through an approved entry of `baselines/registry.tsv`
(F0-RV-01); `scripts/BaselineReproduce.sh` regenerates it from the recorded source commit. -/

open Lean Elab Command FlowtractTools

#eval show CommandElabM Unit from do
  let manifest ← fileDigest "lake-manifest.json"
  let names ← liftCoreM catalog
  IO.println (headerLine manifest)
  let fps ← liftCoreM ((names.mapM fingerprint).run' {})
  for f in fps do
    IO.println (render f)
