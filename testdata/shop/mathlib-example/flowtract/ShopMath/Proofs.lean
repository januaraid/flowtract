import ShopMath.Goals
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# ShopMath.Proofs — proofs that use Mathlib, and the evidence

The goals are the definitions of the generated module `ShopMath.Goals`
(`flowtract instruct --task prove`).

Where Mathlib is used: the statement `ShopMath.amountsAtLeastOne` is written with
`Set.Ici`, and its proof uses `Set.mem_Ici`; the proof of `ShopMath.totalAtLeastCount`
uses the theorem `List.length_nsmul_le_sum` of Mathlib (a list all of whose elements are
at least `n` has a sum of at least its length times `n`) and `nsmul_one`.

The first part (the definitions `qualifies`, `outputOf`, `expectedRows` and the namespace
`ProofAux`) is that of the proofs of the fixture project (`Shop.Proofs` and
`Shop.Requirements` of testdata/shop/dataform/flowtract), repeated here so that the
example stands alone: every table the query may return is a permutation of
`expectedRows orders`. Here these definitions are part of the proofs, not of the
requirement system.
-/

namespace ShopMath

open Flowtract Flowtract.GoogleSql Flowtract.Verify

/-- The name of the external input table of orders.

意味: 注文の外部入力テーブルの名前。 -/
def ordersTable : String := "flowtract-fixture.raw.orders"

/-- Whether an order row qualifies: it is not cancelled (`is_cancelled` is FALSE, not
NULL) and its amount is a number greater than zero (not NULL).

意味: 注文の行が「有効」かどうか。取消でなく（`is_cancelled` が FALSE。NULL は有効としない）、
金額（`amount_cents`）が NULL でない正の数である。

例: `[1, 10, 500, FALSE]` は有効。`[2, 10, 500, TRUE]`、`[3, 10, 0, FALSE]`、
`[4, 10, NULL, FALSE]`、`[5, 10, 500, NULL]` は有効でない。 -/
def qualifies (order : Row) : Bool :=
  match order[2]?, order[3]? with
  | some (some (Datum.int amount)), some (some (Datum.bool false)) => decide (0 < amount)
  | _, _ => false

/-- The row of the final table for an order row: its first three values (`order_id`,
`customer_id`, `amount_cents`).

意味: 注文の行から作られる、最終テーブルの行。先頭の 3 つの値（注文番号、顧客番号、金額）。

例: `[1, 10, 500, FALSE]` からは `[1, 10, 500]`。 -/
def outputOf (order : Row) : Row := order.take 3

/-- The rows the final table is required to hold, for a table of orders: the output row of
every qualifying order, once per order row.

意味: 注文のテーブルに対して、最終テーブルが持つべき行の全体。有効な注文の行それぞれについて、
その出力の行を 1 つずつ。

例: 注文が `[1, 10, 500, FALSE]`、`[2, 10, 500, TRUE]` なら、`[1, 10, 500]` の 1 行。 -/
def expectedRows (orders : Table) : Table := (orders.filter qualifies).map outputOf

namespace ProofAux

/-- `NOT is_cancelled`. -/
abbrev notE : Expr := .call ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [.col 3]

/-- `0 < amount_cents`. -/
abbrev lessE : Expr :=
  .call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [.lit .int64 (Value.int 0), .col 2]

/-- The WHERE condition of the model. -/
abbrev filterE : Expr := .call ⟨"$and", false⟩ ⟨[.bool, .bool], .bool⟩ [notE, lessE]

/-- The query of the model. -/
abbrev query : Query :=
  { source := "flowtract-fixture.raw.orders"
    select := [.col 0, .col 1, .col 2]
    filter := filterE }

theorem apply_not (c : Ctx) (rs : List Res) (res : Res) :
    Registry.core.Apply c ⟨"$not", false⟩ ⟨[.bool], .bool⟩ rs res ↔
      eagerLift (fun vs res => res = strict1 notD vs) rs res :=
  Registry.apply_eager (s := notBool) (sem := fun _ => .fn (strict1 notD)) rfl rfl rfl c rs res

theorem apply_less (c : Ctx) (rs : List Res) (res : Res) :
    Registry.core.Apply c ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ rs res ↔
      eagerLift (fun vs res => res = strict2 lessD vs) rs res :=
  Registry.apply_eager (s := cmpInt lessD) (sem := fun _ => .fn (strict2 lessD)) rfl rfl rfl
    c rs res

theorem apply_and (c : Ctx) (rs : List Res) (res : Res) :
    Registry.core.Apply c ⟨"$and", false⟩ ⟨[.bool, .bool], .bool⟩ rs res ↔
      connRule .and ⟨[.bool, .bool], .bool⟩ c rs res :=
  Registry.apply_form (s := connSig' .and) (rule := connRule .and) (fv := connValues .and)
    rfl rfl rfl c rs res

/-- The result of a column reference. -/
def colRes (r : Row) (i : Nat) : Res :=
  match r[i]? with
  | some v => .ok v
  | none => .error .unknownColumn

theorem sem_not (ctx : Ctx) (r : Row) (res : Res) :
    notE.Sem (coreEnv ctx) r res ↔
      eagerLift (fun vs res => res = strict1 notD vs) [colRes r 3] res := by
  simp only [Expr.Sem, Expr.SemAll, coreEnv, apply_not, colRes]
  constructor
  · rintro ⟨rs, ⟨x, rest, rfl, rfl, rfl⟩, h⟩; exact h
  · intro h; exact ⟨_, ⟨_, _, rfl, rfl, rfl⟩, h⟩

theorem sem_less (ctx : Ctx) (r : Row) (res : Res) :
    lessE.Sem (coreEnv ctx) r res ↔
      eagerLift (fun vs res => res = strict2 lessD vs) [.ok (Value.int 0), colRes r 2] res := by
  simp only [Expr.Sem, Expr.SemAll, coreEnv, apply_less, colRes]
  constructor
  · rintro ⟨rs, ⟨x, rest, rfl, ⟨y, rest', rfl, rfl, rfl⟩, rfl⟩, h⟩; exact h
  · intro h; exact ⟨_, ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, rfl⟩, h⟩

theorem sem_filter (ctx : Ctx) (r : Row) (res : Res) :
    filterE.Sem (coreEnv ctx) r res ↔
      ∃ ra rb, notE.Sem (coreEnv ctx) r ra ∧ lessE.Sem (coreEnv ctx) r rb ∧
        Conn.Out .and ra rb res := by
  constructor
  · intro h
    simp only [Expr.Sem, Expr.SemAll, coreEnv, apply_and] at h
    obtain ⟨rs, ⟨x, rest, hx, ⟨y, rest', hy, rfl, rfl⟩, rfl⟩, h⟩ := h
    refine ⟨x, y, ?_, ?_, h⟩
    · simpa only [Expr.Sem, Expr.SemAll, coreEnv] using hx
    · simpa only [Expr.Sem, Expr.SemAll, coreEnv] using hy
  · rintro ⟨ra, rb, ha, hb, h⟩
    simp only [Expr.Sem, Expr.SemAll, coreEnv, apply_and]
    refine ⟨_, ⟨ra, _, ?_, ⟨rb, _, ?_, rfl, rfl⟩, rfl⟩, h⟩
    · simpa only [Expr.Sem, Expr.SemAll, coreEnv] using ha
    · simpa only [Expr.Sem, Expr.SemAll, coreEnv] using hb

/-- AND is TRUE only if both operands are TRUE. -/
theorem and_true {ra rb : Res} {v : Value} (h : Conn.Out .and ra rb (.ok v))
    (hv : v.asBool = .ok (some true)) :
    ra = .ok (Value.bool true) ∧ rb = .ok (Value.bool true) := by
  rcases h with ⟨e, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨x, y, rfl, rfl, h⟩
  · cases h
  · cases h; simp [Value.asBool, Value.bool, Conn.absorbing] at hv
  · cases h; simp [Value.asBool] at hv
  · rcases x with _ | ⟨_ | _⟩ | _ <;> rcases y with _ | ⟨_ | _⟩ | _ <;>
      simp_all [Conn.strict, Value.asBool, Value.ofBool, Conn.op, and3, Value.bool, bind,
        Except.bind, pure, Except.pure]

/-- The shape of a qualifying order row. -/
theorem qualifies_shape {r : Row} (h : qualifies r = true) :
    ∃ a b amount rest, r = a :: b :: Value.int amount :: Value.bool false :: rest ∧
      0 < amount := by
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> try (simp [qualifies] at h)
  rcases c with _ | _ | amount <;> try (simp at h)
  rcases d with _ | ⟨_ | _⟩ | _ <;> try (simp at h)
  exact ⟨a, b, amount, rest, rfl, by simpa [qualifies] using h⟩

theorem colRes_ok {r : Row} {i : Nat} {v : Value} (h : colRes r i = .ok v) : r[i]? = some v := by
  unfold colRes at h
  split at h
  · rename_i w hw; cases h; exact hw
  · cases h

/-- A row the filter keeps qualifies. -/
theorem qualifies_of_true (ctx : Ctx) (r : Row) (v : Value)
    (h : filterE.Sem (coreEnv ctx) r (.ok v)) (hv : v.asBool = .ok (some true)) :
    qualifies r = true := by
  obtain ⟨ra, rb, ha, hb, hc⟩ := (sem_filter ctx r _).1 h
  obtain ⟨rfl, rfl⟩ := and_true hc hv
  rw [sem_not] at ha
  rw [sem_less] at hb
  rcases ha with ⟨vs, hvs, ha⟩ | ⟨e, _, ha⟩
  · rcases hb with ⟨ws, hws, hb⟩ | ⟨e, _, hb⟩
    · rcases vs with _ | ⟨v3, _ | _⟩ <;> simp [okAll] at hvs
      rcases ws with _ | ⟨w0, _ | ⟨v2, _ | _⟩⟩ <;> simp [okAll] at hws
      obtain ⟨rfl, hws⟩ := hws
      have h3 := colRes_ok hvs
      have h2 := colRes_ok hws
      rcases v3 with _ | ⟨_ | _⟩ | _ <;> simp [strict1, notD, Value.bool] at ha
      rcases v2 with _ | _ | amount <;> simp [strict2, lessD, Value.bool, Value.int] at hb
      simp [qualifies, h2, h3, hb]
    · cases hb
  · cases ha

/-- On a qualifying row the filter has exactly the result TRUE. -/
theorem filter_of_qualifies (ctx : Ctx) (r : Row) (res : Res) (hq : qualifies r = true)
    (h : filterE.Sem (coreEnv ctx) r res) : res = .ok (Value.bool true) := by
  obtain ⟨a, b, amount, rest, rfl, hpos⟩ := qualifies_shape hq
  obtain ⟨ra, rb, ha, hb, hc⟩ := (sem_filter ctx _ _).1 h
  rw [sem_not] at ha
  rw [sem_less] at hb
  have ha' : ra = .ok (Value.bool true) :=
    (eagerLift_okAll _ [Value.bool false] ra).1 ha
  have hb' : rb = .ok (Value.bool true) := by
    have := (eagerLift_okAll _ [Value.int 0, Value.int amount] rb).1 hb
    simpa [strict2, lessD, Value.int, hpos] using this
  subst ha' hb'
  rcases hc with ⟨e, h | h, _⟩ | ⟨h | h, _⟩ | ⟨⟨e, ⟨h, _⟩ | ⟨h, _⟩⟩, _⟩ | ⟨x, y, hx, hy, h⟩
  · cases h
  · cases h
  · simp [Value.bool, Conn.absorbing] at h
  · simp [Value.bool, Conn.absorbing] at h
  · cases h
  · cases h
  · cases hx; cases hy; exact h

/-- **What the query makes of one row**: a qualifying row is kept as its output row, every
other row is dropped (or makes the query fail, which `RowSem` does not describe). -/
theorem rowSem_eq (ctx : Ctx) (r : Row) (x : Option Row)
    (h : query.RowSem (coreEnv ctx) r x) :
    x = if qualifies r then some (outputOf r) else none := by
  obtain ⟨v, hf, ⟨hv, out, hsel, rfl⟩ | ⟨b, hb, hne, rfl⟩⟩ := h
  · have hq := qualifies_of_true ctx r v hf hv
    obtain ⟨a, b, amount, rest, rfl, hpos⟩ := qualifies_shape hq
    simp only [hq, ↓reduceIte]
    simp only [Expr.SemAll, Expr.Sem] at hsel
    obtain ⟨x, rest1, rfl, ⟨y, rest2, rfl, ⟨z, rest3, rfl, rfl, rfl⟩, rfl⟩, h⟩ := hsel
    rcases out with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | _⟩⟩⟩ <;> simp [okAll] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [outputOf]
  · cases hq : qualifies r
    · simp
    · have := filter_of_qualifies ctx r _ hq hf
      cases this
      simp [Value.asBool, Value.bool] at hb
      exact absurd hb.symm hne

theorem filterMap_eq (ctx : Ctx) {rows : Table} {xs : List (Option Row)}
    (h : Pointwise (query.RowSem (coreEnv ctx)) rows xs) :
    xs.filterMap id = expectedRows rows := by
  induction h with
  | nil => rfl
  | @cons a b as bs hab _ ih =>
    have := rowSem_eq ctx a b hab
    subst this
    cases hq : qualifies a <;> simp [expectedRows, List.filter, hq] at ih ⊢ <;> exact ih

/-- **Every table the query may return is, up to the order of rows, the expected table.** -/
theorem result_perm (ctx : Ctx) (db : Database) (t : Table)
    (h : srcSem (coreEnv ctx) query db (.success t)) :
    ∃ orders, db ordersTable = some orders ∧ List.Perm (expectedRows orders) t := by
  have hof : query.OrderFree := ⟨rfl, rfl⟩
  simp only [srcSem, hof, ↓reduceIte] at h
  rcases h with ⟨rows, xs, t', hdb, hpw, ht, hperm⟩ | ⟨h, _⟩
  · cases ht
    exact ⟨rows, hdb, filterMap_eq ctx hpw ▸ hperm⟩
  · cases h

end ProofAux

/-- Every row of a table the query may return has a positive number as its amount. -/
theorem amount_pos (ctx : Ctx) (db : Database) (t : Table)
    (h : srcSem (coreEnv ctx) ProofAux.query db (.success t)) :
    ∀ row ∈ t, 1 ≤ amountOf row := by
  obtain ⟨orders, _, hperm⟩ := ProofAux.result_perm ctx db t h
  intro row hrow
  have hmem : row ∈ expectedRows orders := hperm.mem_iff.2 hrow
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hmem
  obtain ⟨a, b, amount, rest, rfl, hpos⟩ := ProofAux.qualifies_shape (List.mem_filter.1 hr).2
  simp only [outputOf, amountOf, Value.int, List.take, List.getElem?_cons_succ,
    List.getElem?_cons_zero]
  omega

/-- Proof of M-01.at-least-one. -/
theorem atLeastOne_post : ShopMath.Goals.«M-01.at-least-one».post := by
  refine (postGoal_single _ ProofAux.query rfl _ _).2 ?_
  intro ctx db t _ hsem
  show ∀ row ∈ t, amountOf row ∈ Set.Ici (1 : Int)
  intro row hrow
  exact Set.mem_Ici.2 (amount_pos ctx db t hsem row hrow)

theorem atLeastOne_sat : ShopMath.Goals.«M-01.at-least-one».post.sat := satGoal_nil _

/-- Proof of M-02.total, with `List.length_nsmul_le_sum` of Mathlib. -/
theorem total_post : ShopMath.Goals.«M-02.total».post := by
  refine (postGoal_single _ ProofAux.query rfl _ _).2 ?_
  intro ctx db t _ hsem
  show (t.length : Int) ≤ (t.map amountOf).sum
  have h := List.length_nsmul_le_sum (t.map amountOf) 1 (by
    intro x hx
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hx
    exact amount_pos ctx db t hsem row hrow)
  simpa using h

theorem total_sat : ShopMath.Goals.«M-02.total».post.sat := satGoal_nil _

/-- Proof of normal execution: on every admissible input the query of the model has a
successful result and no failing or diverging one. The filter `NOT is_cancelled AND
0 < amount_cents` and the three column references cannot fail on a row that conforms to
the declared schema of `raw.orders` (no `+`, no `ABS`, nothing that can overflow). -/
theorem normalExecution_run : ShopMath.Goals.normalExecution := by
  refine (runGoal_single _ ProofAux.query rfl _).2 ?_
  intro ctx db hadm
  obtain ⟨rows, hdb, hrows⟩ :=
    (inputsConform_iff _ db).1 hadm.1 _ (List.mem_singleton.2 rfl)
  refine srcSem_total (q := ProofAux.query) ⟨rfl, rfl⟩ hdb fun r hr => ?_
  have hs := (hrows r hr).typed
  refine Query.row_total ?_ ?_
  · exact Expr.safe_and
      (Expr.safe_not (Expr.safe_col_of_schema hs rfl))
      (Expr.safe_less_int (Expr.safe_lit (v := Value.int 0) (by decide))
        (Expr.safe_col_of_schema hs rfl))
  · exact Expr.safeAll_cons (t := .int64) (Expr.safe_col_of_schema hs rfl)
      (Expr.safeAll_cons (t := .int64) (Expr.safe_col_of_schema hs rfl)
        (Expr.safeAll_cons (t := .int64) (Expr.safe_col_of_schema hs rfl)
          (Expr.safeAll_nil _ _)))

theorem normalExecution_sat : ShopMath.Goals.normalExecution.sat := satGoal_nil _

/-- 意味: 要件体系 `ShopMath.systems` の証拠の一覧。 -/
def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "M-01.at-least-one", proof := `ShopMath.atLeastOne_post,
      witness := `ShopMath.atLeastOne_sat },
    { proposition := "M-02.total", proof := `ShopMath.total_post,
      witness := `ShopMath.total_sat },
    { proposition := "flowtract:normal-execution", kind := .success,
      proof := `ShopMath.normalExecution_run, witness := `ShopMath.normalExecution_sat } ]

end ShopMath
