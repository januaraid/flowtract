import Flowtract.GoogleSql.Core.Check

namespace Flowtract.GoogleSql.Core

/-! ### What a plan calls -/

def AggFn.callees : AggFn → List Callee
  | .ext f _ => [f]
  | .of _ a => a.callees
  | _ => []

def WinFn.callees : WinFn → List Callee
  | .ext f _ => [f]
  | .whole a | .frame a .. => a.callees
  | _ => []

/-- 意味: 実行計画が呼ぶ、外部の処理の並び。 -/
def Rel.callees : Rel → List Callee
  | .scan _ | .values .. => []
  | .filter _ q | .project _ q | .unnest _ _ q | .distinct q | .limit _ _ q => q.callees
  | .join _ _ _ _ l r | .union l r => l.callees ++ r.callees
  | .agg _ as q => as.flatMap (·.fn.callees) ++ q.callees
  | .window _ _ f _ q => f.callees ++ q.callees
  | .apply _ _ s q => s.callees ++ q.callees
  | .call f _ _ q | .rowwise f _ _ _ q | .table f _ q => f :: q.callees
  | .recur _ b st => b.callees ++ st.callees

end Flowtract.GoogleSql.Core
