
/-! Higher-order use of a changed type (control for unsupported shapes, F0-RV-09). -/
namespace Flowtract.V06.CF
open Flowtract.CF (Res)

def applyAll (f : Obs → Res) (o : Obs) : Res := f o

theorem applyAll_judge (o : Obs) : applyAll judge o = judge o := rfl

end Flowtract.V06.CF
