import ShopKeys.LastUngroupedDbt.Goals
import Flowtract.Verify.Toolbox

/-!
# ShopKeys.LastUngroupedDbt.Proofs — a counterexample: an update breaks the declared primary key

The SQL forgot the GROUP BY. Two new orders of a customer who is not in the table yet are two rows with the same key. dbt writes both to its temporary table, which has the key of the contract.
The requirement itself has no evidence here: it speaks of runs in which the declared key holds, and what has to be repaired is the SQL.
-/

namespace ShopKeys.LastUngroupedDbt

open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify

/-- 意味: 顧客 20 の行だけが在る表を更新する。新しい注文 2 と 3 は、どちらも顧客 10 のもの。顧客 10 の行が 2 つでき、宣言した主キーを破る。 -/
def twoNewOrders : Counterexample :=
  { inputs := [("flowtract-fixture.raw.orders", [[some (.int 2), some (.int 10), some (.int 500)], [some (.int 3), some (.int 10), some (.int 700)]]),
      ("flowtract-fixture.mart.last_orders_ungrouped", [[some (.int 20), some (.int 1)]])]
    shown := .failure .argument
    cause := some ⟨"flowtract-fixture.mart.last_orders_ungrouped@after@2#keyed", ⟨[0], some 1, [2], [some (.bool false)], .argument⟩⟩
    note := "GROUP BY が無いので、新しい注文が 2 つある顧客の行が 2 つできる。" }

theorem keyBroken_run : Goals.program.runRefutes [] [earlierKeyedUngrouped] twoNewOrders :=
  ⟨by decide, runRefutes_of plainWorld (fun _ => {}) rfl (by decide +kernel) (conforms_nil rfl) (fun a ha => by
    obtain rfl := List.mem_singleton.1 ha
    intro _ t h; obtain rfl := Option.some.inj h; unfold OneEach; decide) (by same_run)⟩

def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "flowtract:normal-execution", kind := .success, used := [``ShopKeys.earlierKeyedUngrouped]
      proof := ``ShopKeys.LastUngroupedDbt.keyBroken_run, counterexample := some ``ShopKeys.LastUngroupedDbt.twoNewOrders } ]

end ShopKeys.LastUngroupedDbt
