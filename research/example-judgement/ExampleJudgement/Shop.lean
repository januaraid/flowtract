import ExampleJudgement.Kit
import Shop.Requirements
import Shop.Goals
import Shop.CounterexampleTest.Requirements

/-!
# ExampleJudgement.Shop — the shop fixture prepared for judgement, and the examples

Research prototype of E5-A. The statements are the real ones of the fixture
(`Shop.Requirements`, `Shop.CounterexampleTest.Requirements`); nothing of the fixture is
changed. What is written here is what an author would add to a project:

* per statement, that it is an instance of a combinator (checked by Lean: the kit is
  accepted only if the statement is definitionally the combinator);
* the examples (`examples`): input rows and candidate results, as data.

Seven systems are judged. Only the first is the requirement system of the fixture; the
others are made for this study from the same statements.
-/

namespace ExampleJudgement.Shop

open Flowtract Flowtract.GoogleSql Flowtract.Verify ExampleJudgement

/-! ## The statements of the fixture as instances of the combinators -/

/-- The amount (third value) of a row is a number greater than zero. -/
def positiveAmount (row : Row) : Prop :=
  ∃ amount : Int, row[2]? = some (Value.int amount) ∧ 0 < amount

def positiveAmountB (row : Row) : Bool :=
  match row[2]? with
  | some (some (Datum.int amount)) => decide (0 < amount)
  | _ => false

instance : DecidablePred positiveAmount := fun row =>
  decidable_of_iff (positiveAmountB row = true) (by
    unfold positiveAmountB positiveAmount
    split <;> simp_all [Value.int])

/-- The amount (third value) of a row is a number of at least 100. -/
def atLeastHundred (row : Row) : Prop :=
  ∃ amount : Int, row[2]? = some (Value.int amount) ∧ 100 ≤ amount

def atLeastHundredB (row : Row) : Bool :=
  match row[2]? with
  | some (some (Datum.int amount)) => decide (100 ≤ amount)
  | _ => false

instance : DecidablePred atLeastHundred := fun row =>
  decidable_of_iff (atLeastHundredB row = true) (by
    unfold atLeastHundredB atLeastHundred
    split <;> simp_all [Value.int])

/-- Lean finds the combinator and its arguments by unification: the statement of the
fixture is definitionally `Stmt.atMost` of the orders table and `Shop.expectedRows`. -/
example : ∃ src f, Shop.onlyQualifyingOrders.post = Stmt.atMost src f := ⟨_, _, rfl⟩
example : ∃ src f, Shop.allQualifyingOrders.post = Stmt.atLeast src f := ⟨_, _, rfl⟩
example : Shop.amountsPositive.post = Stmt.everyRow positiveAmount := rfl

def r01 : JStmt :=
  { id := "R-01.amounts-positive", rd := Shop.amountsPositive, j := Stmt.everyRowJ positiveAmount }

def r02 : JStmt :=
  { id := "R-02.only-qualifying", rd := Shop.onlyQualifyingOrders
    j := Stmt.atMostJ Shop.ordersTable Shop.expectedRows
    bound := some (Stmt.atMostB Shop.ordersTable Shop.expectedRows) }

def r03 : JStmt :=
  { id := "R-03.all-qualifying", rd := Shop.allQualifyingOrders
    j := Stmt.atLeastJ Shop.ordersTable Shop.expectedRows }

def x01 : JStmt :=
  { id := "X-01.at-least-100", rd := Shop.CounterexampleTest.amountsAtLeastHundred
    j := Stmt.everyRowJ atLeastHundred }

/-- **No two rows of the final table have the same order number.** Not a statement of the
fixture: its requirement R-03 has this condition in words only, without a proposition.
Written here for the study. -/
def uniqueOrderIds : ReqDef :=
  { target := "flowtract-fixture.mart.valid_orders"
    columns := [⟨"order_id", .int64⟩, ⟨"customer_id", .int64⟩, ⟨"amount_cents", .int64⟩]
    post := fun _ output => (output.map fun row => row[0]?).Nodup }

def u01 : JStmt :=
  { id := "U-01.unique-order-ids", rd := uniqueOrderIds
    j :=
      { check := fun _ output => decide (output.map fun row => row[0]?).Nodup
        check_iff := fun _ _ => by simp [uniqueOrderIds]
        perm := fun _ _ _ h ht => (h.map _).nodup_iff.1 ht } }

/-- **No two orders of the input have the same order number.** An assumption about the
input table of orders, written here for the study. -/
def inputIdsUnique : AssumptionDef :=
  { tables := ["flowtract-fixture.raw.orders"]
    pred := fun db => ∃ orders, db Shop.ordersTable = some orders ∧
      (orders.map fun order => order[0]?).Nodup }

def uniqueInput : JAsm :=
  { id := "inputIdsUnique"
    a := inputIdsUnique
    check := fun db =>
      match db Shop.ordersTable with
      | some orders => decide (orders.map fun order => order[0]?).Nodup
      | none => false
    check_iff := fun db => by
      simp only [AssumptionDef.holds, inputIdsUnique, restrictTo,
        Shop.ordersTable, List.mem_singleton, ↓reduceIte, List.not_mem_nil, false_imp_iff,
        implies_true, true_and]
      cases db "flowtract-fixture.raw.orders" with
      | none => simp
      | some orders => simp }

/-- The declared input table of orders (`Shop.inputs`). -/
def decl : List Schema.Table := Shop.inputs.filter fun t => t.table == Shop.ordersTable

/-- The declarations the premises of this study are relative to are exactly the external
input tables of the model the product generated for `mart.valid_orders`
(`Shop.Goals.model`, written by `flowtract instruct`). Checked by the kernel. -/
theorem decl_eq_model_inputs : decl = Shop.Goals.model.inputs := by decide

/-- A system of the study: identifier, a title, and the kit. -/
structure Sys where
  id : String
  title : String
  about : String
  kit : SystemKit

def systems : List Sys :=
  [ { id := "full"
      title := "フィクスチャの要件体系（R-01・R-02・R-03）"
      about := "testdata/shop の要件体系そのもの。命題は 3 つ、前提なし。"
      kit := { decl := decl, stmts := [r01, r02, r03] } },
    { id := "necessary-only"
      title := "必要条件だけの要件体系（R-01・R-02）"
      about := "調査のために R-03 を外したもの。出力に入ってよい行だけを述べ、入るべき行を述べない。"
      kit := { decl := decl, stmts := [r01, r02] } },
    { id := "contradictory"
      title := "矛盾しうる要件体系（R-01・R-02・R-03・X-01）"
      about := "調査のために「金額はすべて 100 以上」（X-01）を加えたもの。金額が 1〜99 の有効な注文があると、R-03 と X-01 を同時に満たす出力が無い。"
      kit := { decl := decl, stmts := [r01, r02, r03, x01] } },
    { id := "r01-only"
      title := "上限の無い要件体系（R-01 だけ）"
      about := "調査のために R-01 だけを残したもの。出力に入ってよい行を入力から限る条件が無いので、列挙による判定ができない。"
      kit := { decl := decl, stmts := [r01] } },
    { id := "lower-only"
      title := "下限だけの要件体系（R-01・R-03）"
      about := "調査のために R-02 を外したもの。入るべき行は述べるが、余分な行を禁じない。"
      kit := { decl := decl, stmts := [r01, r03] } },
    { id := "with-unique"
      title := "注文番号の一意性を加えた要件体系（R-01・R-02・R-03・U-01）"
      about := "調査のために、フィクスチャでは言葉だけの条件「同じ注文番号の行は 2 つ以上現れない」を命題 U-01 として加えたもの。前提は無い。"
      kit := { decl := decl, stmts := [r01, r02, r03, u01] } },
    { id := "with-unique-assumed"
      title := "注文番号の一意性と、その前提を加えた要件体系（R-01・R-02・R-03・U-01、前提「入力の注文番号は重複しない」）"
      about := "with-unique に、入力についての前提 inputIdsUnique を共通の前提として加えたもの。"
      kit := { decl := decl, stmts := [r01, r02, r03, u01], asms := [uniqueInput] } } ]

/-! ## The examples -/

/-- One candidate result of an example. -/
structure NamedClaim where
  id : String
  title : String
  claim : Claim

/-- An example: input rows and candidate results, written as data. `offered` are output
tables the author offers as possible witnesses for the search without a bound. -/
structure Example where
  id : String
  title : String
  inputs : List (String × Table)
  claims : List NamedClaim
  offered : List Table := []
  note : String := ""

/-- The input database of an example: the named tables, nothing else (as
`Flowtract.Verify.Counterexample.db`). -/
def Example.db (ex : Example) : Database :=
  fun n => (ex.inputs.find? (·.1 == n)).map (·.2)

abbrev i (n : Int) : Value := Value.int n
abbrev b (x : Bool) : Value := Value.bool x
abbrev null : Value := none

abbrev orders (rows : Table) : List (String × Table) := [(Shop.ordersTable, rows)]

def examples : List Example :=
  [ { id := "positive-amount"
      title := "金額が正の注文"
      inputs := orders [[i 1, i 10, i 500, b false]]
      claims :=
        [ ⟨"in-output", "この注文（1, 10, 500）が出力に在る", .contains [i 1, i 10, i 500]⟩,
          ⟨"empty", "出力は 0 行である", .empty⟩,
          ⟨"exactly-one", "出力はこの注文の 1 行だけである", .exactly [[i 1, i 10, i 500]]⟩,
          ⟨"twice", "この注文の行が出力にちょうど 2 回現れる", .count [i 1, i 10, i 500] 2⟩ ] },
    { id := "zero-amount"
      title := "金額が 0 の注文"
      inputs := orders [[i 2, i 10, i 0, b false]]
      offered := [[[i 99, i 99, i 1]]]
      note := "作成者が、上限の無い要件体系での証人の候補として、入力と無関係な 1 行のテーブルを 1 つ挙げている。"
      claims :=
        [ ⟨"in-output", "この注文（2, 10, 0）が出力に在る", .contains [i 2, i 10, i 0]⟩,
          ⟨"empty", "出力は 0 行である", .empty⟩ ] },
    { id := "negative-amount"
      title := "金額が負の注文"
      inputs := orders [[i 3, i 10, i (-500), b false]]
      claims :=
        [ ⟨"in-output", "この注文（3, 10, -500）が出力に在る", .contains [i 3, i 10, i (-500)]⟩,
          ⟨"empty", "出力は 0 行である", .empty⟩ ] },
    { id := "null-amount"
      title := "金額が NULL の注文"
      inputs := orders [[i 4, i 10, null, b false]]
      claims :=
        [ ⟨"in-output", "この注文（4, 10, NULL）が出力に在る", .contains [i 4, i 10, null]⟩,
          ⟨"empty", "出力は 0 行である", .empty⟩ ] },
    { id := "cancelled"
      title := "キャンセル済みの注文"
      inputs := orders [[i 5, i 10, i 500, b true]]
      claims :=
        [ ⟨"in-output", "この注文（5, 10, 500）が出力に在る", .contains [i 5, i 10, i 500]⟩,
          ⟨"empty", "出力は 0 行である", .empty⟩ ] },
    { id := "null-cancel-flag"
      title := "キャンセルフラグが NULL の注文"
      inputs := orders [[i 6, i 10, i 500, null]]
      claims :=
        [ ⟨"in-output", "この注文（6, 10, 500）が出力に在る", .contains [i 6, i 10, i 500]⟩,
          ⟨"empty", "出力は 0 行である", .empty⟩ ] },
    { id := "same-order-twice"
      title := "同一の注文番号を持つ、内容も同じ 2 行"
      inputs := orders [[i 7, i 10, i 500, b false], [i 7, i 10, i 500, b false]]
      claims :=
        [ ⟨"in-output", "この注文（7, 10, 500）が出力に在る", .contains [i 7, i 10, i 500]⟩,
          ⟨"once", "この注文の行が出力にちょうど 1 回現れる", .count [i 7, i 10, i 500] 1⟩,
          ⟨"twice", "この注文の行が出力にちょうど 2 回現れる", .count [i 7, i 10, i 500] 2⟩ ] },
    { id := "same-order-different-rows"
      title := "同一の注文番号を持つ、内容の違う 2 行"
      inputs := orders [[i 8, i 10, i 500, b false], [i 8, i 11, i 300, b false]]
      claims :=
        [ ⟨"first-in-output", "1 行目（8, 10, 500）が出力に在る", .contains [i 8, i 10, i 500]⟩,
          ⟨"second-in-output", "2 行目（8, 11, 300）が出力に在る", .contains [i 8, i 11, i 300]⟩,
          ⟨"exactly-both", "出力はこの 2 行だけである",
            .exactly [[i 8, i 10, i 500], [i 8, i 11, i 300]]⟩,
          ⟨"exactly-first", "出力は 1 行目だけである", .exactly [[i 8, i 10, i 500]]⟩ ] },
    { id := "empty-input"
      title := "空の入力テーブル"
      inputs := orders []
      claims :=
        [ ⟨"empty", "出力は 0 行である", .empty⟩,
          ⟨"unrelated-row", "入力に無い行（1, 10, 500）が出力に在る", .contains [i 1, i 10, i 500]⟩ ] },
    { id := "small-amount"
      title := "金額が 50 の注文（取消でない）"
      inputs := orders [[i 9, i 10, i 50, b false]]
      claims :=
        [ ⟨"in-output", "この注文（9, 10, 50）が出力に在る", .contains [i 9, i 10, i 50]⟩,
          ⟨"empty", "出力は 0 行である", .empty⟩ ] },
    { id := "mixed"
      title := "有効な注文 2 件と、取消・金額 0・金額 NULL の注文"
      inputs := orders
        [ [i 11, i 10, i 500, b false], [i 12, i 10, i 500, b true], [i 13, i 11, i 0, b false],
          [i 14, i 11, null, b false], [i 15, i 12, i 120, b false] ]
      claims :=
        [ ⟨"exactly-valid", "出力は有効な 2 件（11 と 15）だけである",
            .exactly [[i 11, i 10, i 500], [i 15, i 12, i 120]]⟩,
          ⟨"cancelled-in-output", "取消の注文（12, 10, 500）が出力に在る", .contains [i 12, i 10, i 500]⟩,
          ⟨"valid-in-output", "有効な注文（15, 12, 120）が出力に在る", .contains [i 15, i 12, i 120]⟩ ] },
    { id := "wrong-type"
      title := "宣言されたスキーマに合わない入力（金額の列に真偽値）"
      inputs := orders [[i 16, i 10, b true, b false]]
      claims :=
        [ ⟨"empty", "出力は 0 行である", .empty⟩ ] } ]

/-! ## The implementation, shown apart -/

/-- The result the formal model of the SQL of the fixture computes for the input of an
example (`Flowtract.Verify.Model.run` on the generated `Shop.Goals.model`). It is the
result of the implementation, not what the specification asks for. -/
def Example.implementation (ex : Example) : Option (Outcome Table) :=
  Shop.Goals.model.run cxCtx ex.db

end ExampleJudgement.Shop
