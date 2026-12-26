import ShopKeys.DataformUngrouped.Goals
import Flowtract.Verify.Toolbox

/-!
# ShopKeys.DataformUngrouped.Proofs — a counterexample: the rows break the declared primary key

The SQL forgot the GROUP BY. A customer with two orders gets two rows. No statement fails, but the declared key does not hold, and BigQuery may rely on it.
The requirement itself has no evidence here: it speaks of runs in which the declared key holds, and what has to be repaired is the SQL.
-/

namespace ShopKeys.DataformUngrouped

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify

/-- 意味: 顧客 10 に注文が 2 つある入力。表には顧客 10 の行が 2 つでき、宣言した主キーを破る。 -/
def twoOrders : Counterexample :=
  { inputs := [("flowtract-fixture.raw.orders", [[some (.int 1), some (.int 10), some (.int 500)], [some (.int 2), some (.int 10), some (.int 700)]])]
    shown := .failure .argument
    cause := some ⟨"flowtract-fixture.mart.customers_ungrouped@1#keyed", ⟨[0], some 1, [2], [some (.bool false)], .argument⟩⟩
    note := "GROUP BY が無いので、注文が 2 つある顧客の行が 2 つできる。" }

theorem keyBroken_run : Goals.program.runRefutes [] [] twoOrders :=
  ⟨by decide, runRefutes_of plainWorld (fun _ => {}) rfl (by decide +kernel) (conforms_nil rfl) nofun (by same_run)⟩

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "flowtract:normal-execution", kind := .success
      proof := ``ShopKeys.DataformUngrouped.keyBroken_run, counterexample := some ``ShopKeys.DataformUngrouped.twoOrders } ]

end ShopKeys.DataformUngrouped
