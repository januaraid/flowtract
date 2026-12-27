import Flowtract.GoogleSql.Core.Several

/-!
# Flowtract.GoogleSql.Core.Cases.MissingPartner — a check that every order has a rate

    SELECT IF(r.rate IS NULL, ERROR('no rate'), o.amount * r.rate)
    FROM raw.orders AS o LEFT JOIN raw.rates AS r ON o.currency = r.currency

The usual way to stop a run if a master record is missing. With the premise that every order has its rate the check does not fail: nothing above the
join and nothing in `rates` can drop the rate of an order before the join is made, so no plan has a reason to meet an order without it
(`Rel.left_join_paired`). The same holds with an inner join before the LEFT JOIN (`after_join_runs`). With a condition on `rates` above, the error is
possible (`filtered_refuted`): an engine may apply the condition to `rates` first.
-/

namespace Flowtract.GoogleSql.Core.Cases.MissingPartner

/-- `orders`: `currency`, `amount`, `customer_id`. `customers`: `customer_id`. `rates`: `currency`, `rate`. -/
def decls : Decls := { tables := fun n => if n = "orders" then some [.int64, .int64, .int64] else
  if n = "customers" then some [.int64] else if n = "rates" then some [.int64, .int64] else none }

/-- `IF(rate IS NULL, ERROR('no rate'), amount * rate)`, with the columns of the amount and of the rate. -/
abbrev checked (amount rate : Nat) : Expr := .ite (.call .isNull [.col rate])
  (.call (.builtin (.other .raise)) [.lit .string (some (.str "no rate"))]) (.call .mul [.col amount, .col rate])

abbrev bare : Rel := .project [checked 1 4] (.join .left 3 2 (.conn false [.call .eq [.col 0, .col 3]]) (.scan "orders") (.scan "rates"))
abbrev joined : Rel := .join .inner 3 1 (.conn false [.call .eq [.col 2, .col 3]]) (.scan "orders") (.scan "customers")
abbrev afterJoin : Rel := .project [checked 1 5] (.join .left 4 2 (.conn false [.call .eq [.col 0, .col 4]])
  joined (.scan "rates"))

/-- 意味: 前提。どの注文にも、同じ通貨のレートがあり、レートは NULL でない。金額とレートは、積が INT64 に収まる大きさである。 -/
def Premises (_ : RunWorld) (db : Database) : Prop := ∀ orders rates, db "orders" = some orders → db "rates" = some rates →
  (∀ o ∈ orders, (∃ k, o[0]? = some (Value.int k) ∧ ∃ r ∈ rates, r[0]? = some (Value.int k)) ∧
    ∃ a : Int, o[1]? = some (Value.int a) ∧ 0 ≤ a ∧ a ≤ 1000000000) ∧
  ∀ r ∈ rates, ∃ x : Int, r[1]? = some (Value.int x) ∧ 0 ≤ x ∧ x ≤ 1000000

/-- On an amount and a rate that are there or not there yet, the check meets no error. -/
theorem checked_safe {env : Env} {out c : Cells} {i j : Nat} (ha : cellAt c i = .absent ∨ ∃ a : Int, cellAt c i = .pure (Value.int a) ∧ 0 ≤ a ∧ a ≤ 1000000000)
    (hr : cellAt c j = .absent ∨ ∃ x : Int, cellAt c j = .pure (Value.int x) ∧ 0 ≤ x ∧ x ≤ 1000000) :
    ((checked i j).eval env out c).errs = [] := by
  have hb : ∀ a x : Int, 0 ≤ a → a ≤ 1000000000 → 0 ≤ x → x ≤ 1000000 → InInt64 (a * x) := fun a x h0 h1 h2 h3 => by
    have h4 := Int.mul_le_mul h1 h3 h2 (by decide)
    have h5 := Int.mul_nonneg h0 h2
    unfold InInt64 int64Min int64Max; omega
  simp only [Expr.eval, Expr.evalList]
  rcases hr with hr | ⟨x, hr, h2, h3⟩ <;> rcases ha with ha | ⟨a, ha, h0, h1⟩ <;> rw [ha, hr] <;>
    simp [EDen.call, EDen.ofRes, EDen.pure, EDen.absent, EDen.ite, Fn.app, arith, strict2, Value.isBoolish, Value.isTrue, Value.int, int64?, *]

theorem matches_iff {env : Env} {i j : Nat} {c : Cells} {a b : Int} (ha : cellAt c i = .pure (Value.int a)) (hb : cellAt c j = .pure (Value.int b)) :
    ((Expr.conn false [.call .eq [.col i, .col j]]).eval env (Row.full []) c).val = some (.bool (a == b)) := by
  simp [Expr.eval, Expr.evalList, ha, hb, EDen.call, EDen.ofRes, EDen.pure, Fn.app, cmp, strict2, eqD, EDen.conn, EDen.is, Value.isBoolish, Value.int]
  by_cases h : a = b <;> simp [h]

/-- What the premises say of the rows of both tables. -/
theorem facts {db : Database} (hf : decls.Fits db) {E : RunWorld} (hp : Premises E db) : ∃ orders rates, db "orders" = some orders ∧ db "rates" = some rates ∧
    (∀ o ∈ orders, ∃ (i n : Int) (c : Value), o = [Value.int i, Value.int n, c] ∧ (∃ r ∈ rates, r[0]? = some (Value.int i)) ∧ 0 ≤ n ∧ n ≤ 1000000000) ∧
    ∀ r ∈ rates, ∃ (k : Value) (n : Int), r = [k, Value.int n] ∧ 0 ≤ n ∧ n ≤ 1000000 := by
  obtain ⟨orders, ho, hto⟩ := hf.typed "orders" _ rfl
  obtain ⟨rates, hr, htr⟩ := hf.typed "rates" _ rfl
  obtain ⟨ho', hr'⟩ := hp orders rates ho hr
  refine ⟨orders, rates, ho, hr, fun o hm => ?_, fun r hm => ?_⟩
  · obtain ⟨⟨k, hk, hex⟩, a, ha, h0, h1⟩ := ho' o hm
    match o, hto o hm with
    | [x, y, z], _ => cases hk; cases ha; exact ⟨k, a, z, rfl, hex, h0, h1⟩
  · obtain ⟨x, hx, h0, h1⟩ := hr' r hm
    match r, htr r hm with
    | [k, y], _ => cases hx; exact ⟨k, x, rfl, h0, h1⟩

/-- 題名: 結合の相手が無ければ失敗させる式は、どの行にも相手があるという前提のもとで、失敗しない

**The check for a missing master record is provable** from the premise that none is missing. -/
theorem bare_runs : Closure.Goal decls (fun _ => []) [("priced", .table bare [.int64])] "priced" Premises fun _ _ _ => True := by
  refine Closure.Goal.single (ts := [.int64]) (plan := bare) (by decide) rfl fun E db _ hf _ hp ch => ⟨?_, fun _ _ _ => trivial⟩
  obtain ⟨orders, rates, ho, hr, order, rate⟩ := facts hf hp
  refine ⟨⟨trivial, trivial, exprsSafe_static (by decide)⟩, fun e he _ c hc => ?_⟩
  cases List.mem_singleton.1 he
  have paired := Rel.left_join_paired rfl rfl (fun a hm _ => by
    obtain ⟨o, hx, rfl⟩ := Rel.scan_reach ho hm
    obtain ⟨i, n, z, rfl, ⟨r, hrm, e⟩, -⟩ := order o hx
    obtain ⟨_, _, rfl, -⟩ := rate r hrm
    cases e
    exact ⟨_, (Rel.scan_rows hr).mem_iff.2 hrm, by rw [matches_iff rfl rfl]; simp⟩) hc
  have safe : ((checked 1 4).eval (E.at "priced").env (Row.full []) c).errs = [] := by
    rcases paired with ⟨a, hm, h⟩ | ⟨b, hm, rfl⟩
    · obtain ⟨o, hx, rfl⟩ := Rel.scan_reach ho hm
      obtain ⟨i, n, z, rfl, -, h0, h1⟩ := order o hx
      rcases h with ⟨b, hb, rfl⟩ | rfl
      · obtain ⟨r, hy, rfl⟩ := Rel.scan_reach hr hb
        obtain ⟨k, x, rfl, h2, h3⟩ := rate r hy
        exact checked_safe (.inr ⟨n, rfl, h0, h1⟩) (.inr ⟨x, rfl, h2, h3⟩)
      · exact checked_safe (.inr ⟨n, rfl, h0, h1⟩) (.inl rfl)
    · obtain ⟨r, hy, rfl⟩ := Rel.scan_reach hr hm
      obtain ⟨k, x, rfl, h2, h3⟩ := rate r hy
      exact checked_safe (.inl rfl) (.inr ⟨x, rfl, h2, h3⟩)
  rw [safe]; exact nofun

/-- A row before the LEFT JOIN: an order, with a customer or none yet, or a customer alone. -/
theorem orders_joined {db : Database} {E : RunWorld} {orders customers : Table} (ho : db "orders" = some orders) (hc : db "customers" = some customers)
    (htc : ∀ r ∈ customers, r.Typed [.int64]) {ch : Choice} {s : Site} {a : Cells} (h : a ∈ (joined.den (E.at "priced") db ch s (Row.full [])).reach) :
    ∃ y : Cell, (∃ o ∈ orders, a = o.full ++ [y]) ∨ a = absent 3 ++ [y] := by
  have one : ∀ {ch : Choice} {s : Site} {b : Cells}, b ∈ ((Rel.scan "customers").den (E.at "priced") db ch s (Row.full [])).reach → ∃ y, b = [y] := by
    intro ch s b hb
    obtain ⟨r, hx, rfl⟩ := Rel.scan_reach hc hb
    match r, htc r hx with
    | [y], _ => exact ⟨some y, rfl⟩
  rcases Rel.join_reach h with ⟨a, hm, ⟨b, hb, rfl⟩ | rfl | ⟨h, -⟩⟩ | ⟨b, hb, rfl | ⟨h, -⟩⟩
  · obtain ⟨o, hx, rfl⟩ := Rel.scan_reach ho hm
    obtain ⟨y, rfl⟩ := one hb
    exact ⟨y, .inl ⟨o, hx, rfl⟩⟩
  · obtain ⟨o, hx, rfl⟩ := Rel.scan_reach ho hm
    exact ⟨none, .inl ⟨o, hx, rfl⟩⟩
  · cases h
  · obtain ⟨y, rfl⟩ := one hb
    exact ⟨y, .inr rfl⟩
  · cases h

/-- 題名: 内部結合のあとに LEFT JOIN した行についても、相手が無ければ失敗させる式は、どの行にも相手があるという前提のもとで、失敗しない

**An inner join before the LEFT JOIN changes nothing**: it may drop an order, but not the rate of an order. A row of `customers` alone, without an order yet,
is not filled with NULL either, because the condition of the LEFT JOIN reads a column of the order. -/
theorem after_join_runs : Closure.Goal decls (fun _ => []) [("priced", .table afterJoin [.int64])] "priced" Premises fun _ _ _ => True := by
  refine Closure.Goal.single (ts := [.int64]) (plan := afterJoin) (by decide) rfl fun E db _ hf _ hp ch => ⟨?_, fun _ _ _ => trivial⟩
  obtain ⟨orders, rates, ho, hr, order, rate⟩ := facts hf hp
  obtain ⟨customers, hc', htc⟩ := hf.typed "customers" _ rfl
  refine ⟨⟨⟨trivial, trivial, exprsSafe_static (by decide)⟩, trivial, exprsSafe_static (by decide)⟩, fun e he _ c hc => ?_⟩
  cases List.mem_singleton.1 he
  have before := fun {ch s a} => orders_joined (E := E) (ch := ch) (s := s) (a := a) ho hc' htc
  have paired := Rel.left_join_paired rfl rfl (fun a hm hk => by
    obtain ⟨y, ⟨o, hx, rfl⟩ | rfl⟩ := before hm
    · obtain ⟨i, n, z, rfl, ⟨r, hrm, e⟩, -⟩ := order o hx
      obtain ⟨_, _, rfl, -⟩ := rate r hrm
      cases e
      exact ⟨_, (Rel.scan_rows hr).mem_iff.2 hrm, by rw [matches_iff rfl rfl]; simp⟩
    · rcases hk with hk | hk | hk
      · obtain ⟨r, -, e⟩ := List.mem_map.1 hk
        cases r <;> simp [Row.full, absent, List.replicate] at e
      · exact absurd (show false = true from hk) (by decide)
      · exact absurd rfl hk) hc
  have safe : ((checked 1 5).eval (E.at "priced").env (Row.full []) c).errs = [] := by
    rcases paired with ⟨a, hm, h⟩ | ⟨b, hm, rfl⟩
    · obtain ⟨y, ⟨o, hx, rfl⟩ | rfl⟩ := before hm
      · obtain ⟨i, n, z, rfl, -, h0, h1⟩ := order o hx
        rcases h with ⟨b, hb, rfl⟩ | rfl
        · obtain ⟨r, hy, rfl⟩ := Rel.scan_reach hr hb
          obtain ⟨k, x, rfl, h2, h3⟩ := rate r hy
          exact checked_safe (.inr ⟨n, rfl, h0, h1⟩) (.inr ⟨x, rfl, h2, h3⟩)
        · exact checked_safe (.inr ⟨n, rfl, h0, h1⟩) (.inl rfl)
      · rcases h with ⟨b, hb, rfl⟩ | rfl
        · obtain ⟨r, hy, rfl⟩ := Rel.scan_reach hr hb
          obtain ⟨k, x, rfl, h2, h3⟩ := rate r hy
          exact checked_safe (.inl rfl) (.inr ⟨x, rfl, h2, h3⟩)
        · exact checked_safe (.inl rfl) (.inl rfl)
    · obtain ⟨r, hy, rfl⟩ := Rel.scan_reach hr hm
      obtain ⟨k, x, rfl, h2, h3⟩ := rate r hy
      exact checked_safe (.inl rfl) (.inr ⟨x, rfl, h2, h3⟩)
  rw [safe]; exact nofun

/-- The same query below `WHERE r.rate > 0`. -/
abbrev filtered : Rel := .project [checked 1 4] (.filter (.call .lt [.lit .int64 (Value.int 0), .col 4])
  (.join .left 3 2 (.conn false [.call .eq [.col 0, .col 3]]) (.scan "orders") (.scan "rates")))
def world : World := ⟨⟨.ofDay 0 (by decide), .plain⟩, fun _ _ _ => .error .external⟩
/-- One order, with its rate. -/
def paid : Database := fun n => if n = "orders" then some [[Value.int 1, Value.int 10, Value.int 7]] else
  if n = "customers" then some [[Value.int 7]] else if n = "rates" then some [[Value.int 1, Value.int 3]] else none

/-- 題名: 結合の上に右側の列の条件があると、相手があっても、相手が無ければ失敗させる式は失敗しうる

**With a condition above the join the premise is not enough**: the condition may be applied to `rates` first, and the order is then met without its rate. -/
theorem filtered_refuted (post : Table → Prop) : ¬ Holds world filtered paid post := Rel.fails .plain (by decide)

end Flowtract.GoogleSql.Core.Cases.MissingPartner
