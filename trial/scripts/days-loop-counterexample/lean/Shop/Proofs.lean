import Shop.Goals
import Flowtract.Verify.Toolbox

namespace Shop.Proofs
open Flowtract Flowtract.Verify Flowtract.GoogleSql.Core

/-- One order of 2026-12-03, already in the table from the run before. -/
def twice : Counterexample where
  inputs := [("flowtract-fixture.raw.orders", [[Value.int 1, Value.str "paid", Value.int 100, some (.date 20790)]]),
             ("flowtract-fixture.raw.orders@flowtract-fixture.mart.daily_sales/flowtract-fixture.mart.daily_sales(1/3)", [[Value.int 1, Value.str "paid", Value.int 100, some (.date 20790)]]),
             ("flowtract-fixture.raw.orders@flowtract-fixture.mart.daily_sales/flowtract-fixture.mart.daily_sales(2/3)", [[Value.int 1, Value.str "paid", Value.int 100, some (.date 20790)]]),
             ("flowtract-fixture.raw.orders@flowtract-fixture.mart.daily_sales/flowtract-fixture.mart.daily_sales(3/3)", [[Value.int 1, Value.str "paid", Value.int 100, some (.date 20790)]]),
             ("flowtract-fixture.mart.daily_sales", [[some (.date 20790), Value.int 1, Value.int 100]])]
  shown := .success [[some (.date 20790), Value.int 1, Value.int 100], [some (.date 20790), Value.int 1, Value.int 100]]
  note := "DELETE の条件が = でなく < なので、その日の行が残ったまま、もう一度追加される。"

theorem twice_refutes : Program.postRefutes Shop.Goals.program [] Shop.daysMatch [Shop.ordersKept] twice :=
  ⟨by decide +kernel, postRefutes_of plainWorld (fun _ => {}) rfl (by decide +kernel) (conforms_nil rfl)
    (by
      intro a ha
      obtain rfl := List.mem_singleton.1 ha
      refine (unchanged_holds (by decide +kernel)).2 fun r hr a b ha hb => ?_
      obtain rfl := Option.some.inj ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> (obtain rfl := Option.some.inj hb; exact .refl _))
    (by same_run)
    (by intro h; exact absurd (h _ rfl (some (.date 20790)) (.inr (.inr rfl))).length_eq (by decide +kernel))⟩

end Shop.Proofs

def Shop.evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "S-01.days-match", counterexample := some ``Shop.Proofs.twice, proof := ``Shop.Proofs.twice_refutes } ]
