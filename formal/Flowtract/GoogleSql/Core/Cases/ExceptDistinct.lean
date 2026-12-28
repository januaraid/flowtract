import Flowtract.GoogleSql.Core.Inputs
import Flowtract.GoogleSql.Core.Established

/-!
# Flowtract.GoogleSql.Core.Cases.ExceptDistinct — an operator taken in by a contract

    SELECT order_id FROM raw.orders EXCEPT DISTINCT SELECT order_id FROM raw.cancelled

The core has no operator for EXCEPT. It reads two tables, gives one, and nothing else passes
between it and its surroundings; so it can stand in a plan as an external table function whose
meaning the project declares (`docs/external-contracts.md`, chapter on operators). The example
shows the mechanism; no conversion produces this plan.

It is the whole query of a table node, and that matters. An engine knows its own operators: it may
evaluate a condition written above EXCEPT below it, on rows EXCEPT drops. `Rel.table` does not
permit that, since nothing can look into an external function. Above an operator taken in by a
contract only expressions that cannot fail would be sound; at the top of a table node there are none.

Proved: the result has exactly the orders that are not cancelled, each once. What the contract
says about EXCEPT stays a premise to be confirmed outside.
-/

namespace Flowtract.GoogleSql.Core.Cases.ExceptDistinct

def except : Callee := { fn := "EXCEPT DISTINCT" }

/-- 意味: `EXCEPT DISTINCT` の契約。結果には、1 つ目の入力にあって 2 つ目の入力に無い行が、1 回ずつ現れる。
失敗しない。NULL どうしは同じ値とみなす。 -/
def contract : Contract where
  callee := except
  form := .table2 [.int64] [.int64] [("order_id", .int64)]
  allows := fun a t => t.Nodup ∧ ∀ r, r ∈ t ↔ r ∈ a.first 1 ∧ r ∉ a.second 1
  fails := Clause.never

def decls : Decls where
  tables := fun n => if n = "orders" then some [.int64] else if n = "cancelled" then some [.int64] else none
  contracts := [contract]

def query : Rel := .table except [] (.both [.int64] [.int64] (.scan "orders") (.scan "cancelled"))
def nodes : Closure := [("open_orders", .table query [.int64])]

/-- **The contract asks for nothing impossible**: the filtered first input satisfies it. -/
theorem realizable : contract.Realizable := fun a ha => by
  refine ⟨.ok ((a.first 1).filter fun r => decide (r ∉ a.second 1)).eraseDups, ⟨fun r hr => ?_, by simp [contract, Form.table2, RowCount.has]⟩,
    nodup_eraseDups _ _ (Nat.le_refl _), fun r => ?_⟩
  · simp only [List.mem_eraseDups, List.mem_filter, Args.first, List.mem_map] at hr
    obtain ⟨⟨x, ⟨hx, -⟩, rfl⟩, -⟩ := hr
    match x, ha.2.1 x hx with
    | [_, _, _], h => exact ⟨h.2.1, trivial⟩
  · simp [List.mem_eraseDups, List.mem_filter]

/-- 題名: 結果には、取り消されていない注文だけが、1 回ずつ現れる -/
def OpenOrders (_ : RunWorld) (db : Database) (out : Table) : Prop :=
  ∃ orders cancelled, db "orders" = some orders ∧ db "cancelled" = some cancelled ∧
    out.Nodup ∧ ∀ r, r ∈ out ↔ r ∈ orders ∧ r ∉ cancelled

theorem open_orders : Closure.Goal decls (fun _ => []) nodes "open_orders" (fun _ _ => True) OpenOrders := by
  refine Closure.Goal.single (ts := [.int64]) (plan := query) (by decide) rfl fun E db hE hf _ _ ch => ?_
  obtain ⟨orders, ho, -⟩ := hf.typed "orders" _ rfl
  obtain ⟨cancelled, hc, -⟩ := hf.typed "cancelled" _ rfl
  constructor
  · -- the function never fails
    refine ⟨⟨⟨trivial, exprsSafe_static (by decide)⟩, ⟨trivial, exprsSafe_static (by decide)⟩⟩, fun c hcon => ?_⟩
    cases hcon
    exact ⟨fun _ _ _ h => h, fun _ _ _ _ h => h⟩
  · intro he t hp
    obtain ⟨he, hrun⟩ := Rel.table_rows (o := []) he
    let a : Args := ⟨[], (ch.here.order 0).run ((Rel.both [.int64] [.int64] (.scan "orders") (.scan "cancelled")).den
      (E.at "open_orders") db (ch.kid 0) (Site.at (.top "open_orders") 0) (Row.full [])).rows⟩
    have typed : contract.TypedArgs a := ⟨trivial, fun r hr => Den.Typed.rows (Rel.den_typed (D := decls) (hE _) hf
      (.both [.int64] [.int64] (.scan "orders") (.scan "cancelled")) (os := []) (by decide) _ _ (show CellsTyped (Row.full []) [] from trivial)) r
      (((ch.here.order 0).perm _).mem_iff.1 hr), nofun⟩
    have hans := (hE "open_orders" contract List.mem_cons_self).permits ((Site.at (.top "open_orders") 1).at 0) a typed
    obtain ⟨h1, h2⟩ := Rel.both_rows (D := decls) (os := []) (o := []) (hE _) hf rfl rfl (show Row.Typed [] [] from trivial) he (a := a) ((ch.here.order 0).perm _)
    have h1 := h1.trans (Rel.scan_rows ho)
    have h2 := h2.trans (Rel.scan_rows hc)
    rw [show (E.at "open_orders").ext ((Site.at (.top "open_orders") 1).at 0) contract.callee a = _ from hrun] at hans
    obtain ⟨-, hn, hm⟩ := hans
    refine ⟨orders, cancelled, ho, hc, hp.nodup_iff.1 hn, fun r => ?_⟩
    exact hp.mem_iff.symm.trans ((hm r).trans (and_congr h1.mem_iff (not_congr h2.mem_iff)))

/-- **An established verification**: the types, the contract, a run that meets every premise, and
the proof. -/
theorem established : Closure.Established decls (fun _ => []) nodes "open_orders" (fun _ _ => True) OpenOrders :=
  have sound : decls.Sound := ⟨by simp [decls], fun c hc => by cases List.mem_singleton.1 hc; exact realizable, by decide⟩
  ⟨by decide, sound.distinct, .of_empty sound (by decide) fun _ _ => trivial, open_orders⟩

/-- The premises, the contract included, hold together. -/
theorem together : ∃ E : RunWorld, E.Conforms decls.contracts ∧ Closure.Holds E nodes "open_orders"
    (Closure.emptyInputs decls) (OpenOrders E (Closure.emptyInputs decls)) :=
  open_orders.bites ⟨.ofDay 0 (by decide), .plain⟩ (by simp [decls]) (fun c hc => by cases List.mem_singleton.1 hc; exact realizable)
    (by decide) (by decide) fun _ => trivial

end Flowtract.GoogleSql.Core.Cases.ExceptDistinct
