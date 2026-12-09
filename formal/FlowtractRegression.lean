import Flowtract.Regression.V03
import Flowtract.Regression.RV
import Flowtract.Regression.V04
import Flowtract.Regression.RV2
import Flowtract.Regression.Fixtures
import Flowtract.Regression.V05
import Flowtract.Regression.RV3

/-!
Root of the regression library (F0.1 / OPT-01, OPT-02).

The modules `Flowtract.Regression.*` hold the regression theorems (defects of earlier
specification versions and their fixes) and the minimal frozen definitions of V03-V05 that
those theorems need. They are NOT part of the current specification: the `Flowtract` root
does not depend on them (checked by `scripts/verify.sh`), and the complete earlier
specifications are reproduced from their Git commits (see `regression/frozen.tsv`).
-/
