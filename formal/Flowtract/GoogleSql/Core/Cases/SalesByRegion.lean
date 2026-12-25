import Flowtract.GoogleSql.Core.Lemmas

/-!
# Flowtract.GoogleSql.Core.Cases.SalesByRegion — a join with a dimension, then a sum

    SELECT c.region, SUM(o.amount) AS total
    FROM raw.orders AS o JOIN raw.customers AS c ON o.customer_id = c.customer_id
    GROUP BY c.region

Premises: the customer number is unique and every order has its customer; the amounts of the
whole table `orders` can be summed as INT64. Proved: one row per region, and the totals add up
to the amounts of the orders. The premise about the sum speaks about the input table alone: a
join that finds at most one partner multiplies nothing, also not for a sum computed early.
-/

namespace Flowtract.GoogleSql.Core.Cases.SalesByRegion

/-- `orders`: `customer_id`, `amount`. `customers`: `customer_id`, `region`. -/
def decls : Decls := { tables := fun n =>
  if n = "orders" then some [.int64, .int64] else if n = "customers" then some [.int64, .string] else none }

def query : Rel := .agg [.col 3] [⟨.sum, [.col 1]⟩]
  (.join .inner 2 2 (.call .eq [.col 0, .col 2]) (.scan "orders") (.scan "customers"))
abbrev plan : Rel := .agg [.col 3] [⟨.sum, [.col 1]⟩]
  (.join .inner 2 2 (.conn false [.call .eq [.col 0, .col 2]]) (.scan "orders") (.scan "customers"))
def nodes : Closure := [("sales", .table query [.string, .int64])]

/-- 意味: 行の 2 番目の列の金額。NULL は 0 と数える。 -/
def amount (r : Row) : Int := intOf (r.getD 1 none)

/-- 意味: 前提。顧客番号は一意で、どの注文にもその顧客があり、注文の金額の合計は、どの順に足しても INT64 に収まる。 -/
def Premises (_ : RunWorld) (db : Database) : Prop :=
  ∀ orders customers, db "orders" = some orders → db "customers" = some customers →
    (customers.map (·[0]?)).Nodup ∧ (∀ o ∈ orders, o[0]? ≠ some none ∧ ∃ c ∈ customers, c[0]? = o[0]?) ∧
      SumFits (orders.map (·.getD 1 none))

/-- 題名: 地域ごとに 1 行だけがあり、金額を足し合わせると、注文の金額の合計になる -/
def TotalsAddUp (_ : RunWorld) (db : Database) (out : Table) : Prop :=
  ∃ orders, db "orders" = some orders ∧ (out.map (·[0]?)).Nodup ∧ (out.map amount).sum = (orders.map amount).sum

theorem on_iff {env : Env} {a b c d : Value} (ha : a.HasType .int64) (hc : c.HasType .int64) :
    ((Expr.conn false [.call .eq [.col 0, .col 2]]).eval env (Row.full []) (Row.full ([a, b] ++ [c, d]))).val.isTrue = true ↔
      a ≠ none ∧ c = a := by
  rcases Value.int_cases ha with rfl | ⟨i, rfl, -⟩ <;> rcases Value.int_cases hc with rfl | ⟨j, rfl, -⟩ <;>
    simp [Expr.eval, Expr.evalList, cellAt, Row.full, EDen.call, EDen.ofRes, EDen.pure, Fn.app, cmp, strict2, eqD, EDen.conn,
      EDen.is, Value.isBoolish, Value.isTrue]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem totals_add_up : Closure.Goal decls (fun _ => []) nodes "sales" Premises TotalsAddUp := by
  refine Closure.Goal.single (ts := [.string, .int64]) (plan := plan) (by decide) rfl fun E db _ hf _ hp ch => ?_
  obtain ⟨orders, ho, hto⟩ := hf.typed "orders" _ rfl
  obtain ⟨customers, hc, htc⟩ := hf.typed "customers" _ rfl
  obtain ⟨hu, hall, hfit⟩ := hp orders customers ho hc
  let l := (Rel.scan "orders").den (E.at "sales") db ((ch.kid 0).kid 0) ((Site.at (.top "sales") 0).left .inner) (Row.full [])
  let r := (Rel.scan "customers").den (E.at "sales") db ((ch.kid 0).kid 1) ((Site.at (.top "sales") 0).right .inner) (Row.full [])
  let on : CellFn := (Expr.conn false [.call .eq [.col 0, .col 2]]).eval (E.at "sales").env (Row.full [])
  have hl : l.rows.Perm orders := Rel.scan_rows ho
  have hr : r.rows.Perm customers := Rel.scan_rows hc
  have hon : ∀ o ∈ orders, ∀ c ∈ customers, (on (Row.full (o ++ c))).val.isTrue = true ↔ o[0]? ≠ some none ∧ c[0]? = o[0]? := by
    intro o hm c hm'
    match o, hto o hm, c, htc c hm' with
    | [a, b], h, [c, d], h' =>
      simp only [Row.Typed, Datum.FieldsHaveType, Datum.optHasType_iff] at h h'
      refine (on_iff (b := b) (d := d) h.1 h'.1).trans ?_
      simp
  -- every order finds exactly one customer
  have hone : ∀ o ∈ orders, (Den.matched on o r.rows).length ≤ 1 := fun o hm =>
    Den.matched_unique (key := (·[0]?)) (k := o[0]?) ((hr.map _).nodup_iff.2 hu) fun c hc h =>
      ((hon o hm c (hr.mem_iff.1 hc)).1 h).2
  have hex : ∀ o ∈ orders, ∃ c, Den.matched on o r.rows = [c] := fun o hm => by
    obtain ⟨hn, c, hc, e⟩ := hall o hm
    have hmem : c ∈ Den.matched on o r.rows := List.mem_filter.2 ⟨hr.mem_iff.2 hc, (hon o hm c hc).2 ⟨hn, e⟩⟩
    match hq : Den.matched on o r.rows, hone o hm with
    | [], _ => rw [hq] at hmem; cases hmem
    | [x], _ => exact ⟨x, rfl⟩
    | _ :: _ :: _, h => simp at h
  constructor
  · -- the sum is the only risk
    refine ⟨⟨trivial, trivial, exprsSafe_static (by decide)⟩, exprsSafe_static (by decide), fun a ha => ?_⟩
    rw [List.mem_singleton.1 ha]
    refine SumFits.risks (f := (Expr.col 1).eval (E.at "sales").env (Row.full [])) ?_ hfit _ _ (by simp [exprsOf])
    have hw : ∀ o ∈ orders, ((Expr.col 1).eval (E.at "sales").env (Row.full []) o.full).val = o.getD 1 none := fun o hm =>
      match o, hto o hm with | [_, _], _ => rfl
    refine Rel.join_adds rfl ?_ ?_ (fun _ => rfl) fun c hm => ?_
    · rw [← List.map_congr_left hw]; exact Rel.scan_adds ho
    · intro c hm b
      obtain ⟨t', -, he⟩ := Rel.scan_den (w := E.at "sales") (ch := (ch.kid 0).kid 0) (s := (Site.at (.top "sales") 0).left .inner)
        (out := Row.full []) ho
      have hm : c ∈ l.rows.map Row.full := by
        rcases List.mem_append.1 hm with h | h
        · exact h
        · rw [he] at h; cases h
      obtain ⟨o, hm', rfl⟩ := List.mem_map.1 hm
      match o, hto o (hl.mem_iff.1 hm') with
      | [_, _], _ => rfl
    · rw [Rel.scan_late, List.append_nil] at hm
      obtain ⟨o, hx, rfl⟩ := List.mem_map.1 hm
      rw [Den.others_rows Rel.scan_late, Den.partners_rows, List.length_map]
      exact hone o (hl.mem_iff.1 hx)
  · intro he t hp
    obtain ⟨he, h1, h2⟩ := Rel.agg_rows he
    obtain ⟨-, -, h3⟩ := Rel.join_rows he
    generalize hd : (Rel.den (E.at "sales") db (.join .inner 2 2 (.conn false [.call .eq [.col 0, .col 2]]) (.scan "orders")
      (.scan "customers")) (ch.kid 0) (Site.at (.top "sales") 0) (Row.full [])).rows = rows at h1 h2 h3
    let key := rowOf (exprsOf (E.at "sales").env (Row.full []) [.col 3])
    let total := fun g : List Row => sumDen (firstCol (g.map (rowOf (exprsOf (E.at "sales").env (Row.full []) [.col 1]))))
    have h2 : t.Perm ((Den.keysOf key rows).map fun k => k ++ [(total (Den.groupOf key rows k)).val]) :=
      hp.symm.trans (.of_eq (h2.trans (keptGroups_rows (by simp [exprsOf]) (vals := fun g => [(total g).val]) (fun _ _ => rfl) rows)))
    have hkey : ∀ k ∈ Den.keysOf key rows, ∃ v, k = [v] := fun k hk => by
      obtain ⟨x, -, rfl⟩ := Den.mem_keysOf.1 hk; exact ⟨_, rfl⟩
    refine ⟨orders, ho, (h2.map _).nodup_iff.2 ?_, ?_⟩
    · rw [List.map_map]
      refine List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ (Den.keysOf_nodup (key := key) (rows := rows)))
      intro k k' hk hk' hne e
      obtain ⟨v, rfl⟩ := hkey k hk
      obtain ⟨v', rfl⟩ := hkey k' hk'
      exact hne (by simpa using e)
    · -- group by group, then order by order
      rw [sum_perm (h2.map _), List.map_map]
      have hg : ∀ k ∈ Den.keysOf key rows, (amount ∘ fun k => k ++ [(total (Den.groupOf key rows k)).val]) k =
          ((Den.groupOf key rows k).map amount).sum := by
        intro k hk
        obtain ⟨v, rfl⟩ := hkey k hk
        have hsum : (total (Den.groupOf key rows [v])).errs = [] := by
          have hm : ([v], Den.groupOf key rows [v]) ∈ Den.groups key rows := List.mem_map_of_mem hk
          obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
          exact h1 (([v], Den.groupOf key rows [v]), i) (List.mk_mem_zipIdx_iff_getElem?.2 hi) _ List.mem_cons_self
        refine (sumDen_val hsum).trans ?_
        simp only [sumInt, firstCol, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
        have hx := (Den.mem_groupOf.1 hx).1
        rw [h3] at hx
        obtain ⟨o, hm, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
        match o, hto o (hl.mem_iff.1 hm) with
        | [_, _], _ => rfl
      rw [List.map_congr_left hg, sum_groups amount key _ _ Den.keysOf_nodup fun x hx => Den.mem_keysOf.2 ⟨x, hx, rfl⟩, h3,
        ← sum_perm (hl.map amount)]
      have : ∀ xs : List Row, (∀ o ∈ xs, o ∈ orders) →
          ((xs.flatMap fun a => (Den.matched on a r.rows).map (a ++ ·)).map amount).sum = (xs.map amount).sum := by
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons o xs ih =>
          obtain ⟨c, hc⟩ := hex o (hxs o List.mem_cons_self)
          have ho : amount (o ++ c) = amount o := match o, hto o (hxs o List.mem_cons_self) with | [_, _], _ => rfl
          simp only [List.flatMap_cons, hc, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.sum_cons, ho,
            ih fun o h => hxs o (List.mem_cons_of_mem _ h)]
      exact this l.rows fun o h => hl.mem_iff.1 h

end Flowtract.GoogleSql.Core.Cases.SalesByRegion
