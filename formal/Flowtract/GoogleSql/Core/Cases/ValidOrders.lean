import Flowtract.GoogleSql.Core.Lemmas

/-!
# Flowtract.GoogleSql.Core.Cases.ValidOrders — the three requirements of the shop's sample

    SELECT order_id, customer_id, amount_cents
    FROM raw.orders
    WHERE NOT is_cancelled AND 0 < amount_cents

The statements are those of the sample project (`testdata/shop`), over the values of the core.
The case shows how long such a proof is.
-/

namespace Flowtract.GoogleSql.Core.Cases.ValidOrders

/-- `order_id`, `customer_id`, `amount_cents`, `is_cancelled`. -/
def decls : Decls := { tables := fun n => if n = "orders" then some [.int64, .int64, .int64, .bool] else none }

def notCancelled : Expr := .call .not [.col 3]
def positive : Expr := .call .lt [.lit .int64 (Value.int 0), .col 2]
def query : Rel := .project [.col 0, .col 1, .col 2] (.filter (.conn false [notCancelled, positive]) (.scan "orders"))
/-- The query with its condition in place. -/
abbrev plan : Rel := .project [.col 0, .col 1, .col 2] (.filter (.conn false [notCancelled, positive]) (.scan "orders"))
def nodes : Closure := [("valid_orders", .table query [.int64, .int64, .int64])]

/-- 意味: 注文の行が有効かどうか。取消でなく（FALSE。NULL は有効としない）、金額が NULL でない正の数である。 -/
def qualifies (order : Row) : Bool :=
  match order[2]?, order[3]? with
  | some (some (Datum.int amount)), some (some (Datum.bool false)) => decide (0 < amount)
  | _, _ => false

/-- 意味: 注文のテーブルに対して、最終テーブルが持つべき行の全体。 -/
def expected (orders : Table) : Table := (orders.filter qualifies).map (·.take 3)

/-- 題名: どの行の金額も、NULL でない正の数である -/
def AmountsPositive (_ : RunWorld) (_ : Database) (out : Table) : Prop :=
  ∀ row ∈ out, ∃ amount : Int, row[2]? = some (Value.int amount) ∧ 0 < amount

/-- 題名: どの行も、有効な注文から作る行として現れる回数より多くは現れない -/
def OnlyQualifying (_ : RunWorld) (db : Database) (out : Table) : Prop :=
  ∃ orders, db "orders" = some orders ∧ ∀ row : Row, out.count row ≤ (expected orders).count row

/-- 題名: 有効な注文から作る行は、その回数以上、最終テーブルに現れる -/
def AllQualifying (_ : RunWorld) (db : Database) (out : Table) : Prop :=
  ∃ orders, db "orders" = some orders ∧ ∀ row : Row, (expected orders).count row ≤ out.count row

/-- The condition of the query is the condition of the requirement. -/
theorem condition {env : Env} {r : Row} (h : r.Typed [.int64, .int64, .int64, .bool]) :
    ((Expr.conn false [notCancelled, positive]).eval env (Row.full []) r.full).val.isTrue = qualifies r := by
  match r, h with
  | [a, b, c, d], h =>
    simp only [Row.Typed, Datum.FieldsHaveType, Datum.optHasType_iff] at h
    rcases Value.int_cases h.2.2.1 with rfl | ⟨i, rfl, -⟩ <;>
      rcases Value.bool_cases h.2.2.2.1 with rfl | ⟨_ | _, rfl⟩ <;>
      simp [Expr.eval, Expr.evalList, notCancelled, positive, cellAt, Row.full, EDen.call, EDen.ofRes, EDen.pure, Fn.app,
        strict1, cmp, strict2, ltD, EDen.conn, EDen.is, Value.isBoolish, Value.isTrue, qualifies, Value.int]
    all_goals
      by_cases hi : i ≤ 0
      · simp [hi, Int.not_lt.2 hi]
      · simp [hi, Int.not_le.1 hi]

/-- The final table is the expected rows in some order. -/
theorem rows : Closure.Goal decls (fun _ => []) nodes "valid_orders" (fun _ _ => True)
    fun _ db out => ∃ orders, db "orders" = some orders ∧ out.Perm (expected orders) := by
  refine Closure.Goal.single (ts := [.int64, .int64, .int64]) (plan := plan) (by decide) rfl fun E db _ hf _ _ ch => ?_
  obtain ⟨orders, ho, ht⟩ := hf.typed "orders" _ rfl
  refine ⟨⟨⟨trivial, exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩, fun he t hp => ⟨orders, ho, ?_⟩⟩
  obtain ⟨he, h1⟩ := Rel.project_rows he
  rw [h1, (Rel.filter_rows he).2] at hp
  refine hp.symm.trans ((((Rel.scan_rows ho).filter _).map _).trans (.of_eq ?_))
  rw [expected, List.filter_congr fun r hr => condition (ht r hr)]
  refine List.map_congr_left fun r hr => ?_
  match r, ht r (List.mem_filter.1 hr).1 with
  | [a, b, c, d], _ => rfl

theorem amounts_positive : Closure.Goal decls (fun _ => []) nodes "valid_orders" (fun _ _ => True) AmountsPositive :=
  rows.imp fun _ _ out ⟨orders, _, hp⟩ row hr => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 (hp.mem_iff.1 hr)
    have := (List.mem_filter.1 ho).2
    unfold qualifies at this
    split at this
    · rename_i amount h2 _
      exact ⟨amount, by rw [List.getElem?_take_of_lt (by decide), h2]; rfl, by simpa using this⟩
    · cases this

theorem only_qualifying : Closure.Goal decls (fun _ => []) nodes "valid_orders" (fun _ _ => True) OnlyQualifying :=
  rows.imp fun _ _ _ ⟨orders, ho, hp⟩ => ⟨orders, ho, fun row => Nat.le_of_eq (hp.count_eq row)⟩

theorem all_qualifying : Closure.Goal decls (fun _ => []) nodes "valid_orders" (fun _ _ => True) AllQualifying :=
  rows.imp fun _ _ _ ⟨orders, ho, hp⟩ => ⟨orders, ho, fun row => Nat.le_of_eq (hp.count_eq row).symm⟩

end Flowtract.GoogleSql.Core.Cases.ValidOrders
