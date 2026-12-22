import Flowtract.GoogleSql.CoreFns
import Flowtract.GoogleSql.Resolved.Preserve
import Flowtract.GoogleSql.Analyzer.Request
import Flowtract.GoogleSql.Resolved.Builtins
import Flowtract.Translate.Sound

/-!
# Flowtract.GoogleSql.Resolved.Examples — the conversion on the fixture table `mart.valid_orders`

The fictional shop of `testdata/shop` (invented names, no real data):

    SELECT order_id, customer_id, amount_cents
    FROM `flowtract-fixture.raw.orders`
    WHERE NOT is_cancelled AND 0 < amount_cents

`raw.orders` has six columns; the two TIMESTAMP columns are never read.

* `validOrders` is the statement as a term of the Resolved AST model, written by hand in
  the form the analyzer gives such a statement (the table scan lists all six columns).
  **It is not the output of an analyzer run**: nothing in this file was read from one.
* `convert_validOrders`: its conversion is the expected positional query, by computation.
* `derived_validOrders`: its derived output schema.
* `ordersDb_conforms`, `validOrders_preserved`, `validOrders_unread`: the hypotheses of
  `convert_preserves` and of `unread_irrelevant` hold for a concrete database, so the
  theorems are not vacuous; two databases that differ only in the TIMESTAMP columns give
  the statement the same permitted outcomes.
* Refusals: a statement that reads or outputs a TIMESTAMP column, a tree whose column
  list disagrees with the declaration, an anonymous output column, a statement without
  an output column.
* `owner_example_*`: a statement that selects an INT64 column under a BOOL condition on a
  table that also has TIMESTAMP, JSON, GEOGRAPHY, NUMERIC, STRING and DATE columns: the
  request to the analyzer can be built, the statement is converted, and the unused columns
  are not in the value model. The same table with one column of a type unknown to the
  analyzer cannot be given to the analyzer at all (`unknown_type_refused`).

Examples are explanations; they are neither a proof of the general theorems nor a test of
an analyzer.
-/

namespace Flowtract.GoogleSql.Resolved.Examples

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Resolved

/-- Equality of conversion results is decidable (used by the examples only). -/
instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => decidable_of_iff (a = b) (by simp)
  | .error a, .error b => decidable_of_iff (a = b) (by simp)
  | .ok _, .error _ => isFalse (by simp)
  | .error _, .ok _ => isFalse (by simp)

/-- The declared schema of the external input `raw.orders`. -/
def orders : Schema.Table :=
  { table := "flowtract-fixture.raw.orders",
    columns := [
      { name := "order_id", type := .int64 },
      { name := "customer_id", type := .int64 },
      { name := "amount_cents", type := .int64 },
      { name := "is_cancelled", type := .bool },
      { name := "ordered_at", type := .timestamp },
      { name := "updated_at", type := .timestamp } ] }

def inputs : List Schema.Table := [orders]

theorem inputs_wellFormed : Schema.wellFormed inputs = true := by decide

/-- The value model keeps the four columns with value semantics, in table order. -/
theorem orders_kept : orders.kept = [0, 1, 2, 3] ∧
    orders.modelSchema = [.int64, .int64, .int64, .bool] := by decide

/-- The table scan of `raw.orders`: all six columns, ids 1 to 6. -/
def ordersScan : Scan :=
  .table "flowtract-fixture.raw.orders" [
    ⟨1, 0, "order_id", .known .int64⟩,
    ⟨2, 1, "customer_id", .known .int64⟩,
    ⟨3, 2, "amount_cents", .known .int64⟩,
    ⟨4, 3, "is_cancelled", .known .bool⟩,
    ⟨5, 4, "ordered_at", .noValue "TIMESTAMP"⟩,
    ⟨6, 5, "updated_at", .noValue "TIMESTAMP"⟩ ]

/-- `NOT is_cancelled AND 0 < amount_cents` on the column ids. -/
def validPred : GoogleSql.Resolved.Expr :=
  .call ⟨"$and", false⟩ connSig [
    .call ⟨"$not", false⟩ notSig [.colRef 4 .bool],
    .call ⟨"$less", false⟩ (intInt .bool) [.lit .int64 (Value.int 0), .colRef 3 .int64] ]

/-- `mart.valid_orders` as a statement of the Resolved AST model. -/
def validOrders : QueryStmt :=
  { output := [("order_id", 1), ("customer_id", 2), ("amount_cents", 3)],
    scan := .project (.filter ordersScan validPred) [1, 2, 3] [] }

/-- The expected positional query over the value model (four columns). -/
def validOrdersQuery : GoogleSql.Query :=
  { source := "flowtract-fixture.raw.orders",
    select := [.col 0, .col 1, .col 2],
    filter :=
      .call ⟨"$and", false⟩ connSig [
        .call ⟨"$not", false⟩ notSig [.col 3],
        .call ⟨"$less", false⟩ (intInt .bool) [.lit .int64 (Value.int 0), .col 2] ] }

/-- 題名: 例: mart.valid_orders の文は、期待どおり値のモデルの列の位置を指すクエリに変換される -/
theorem convert_validOrders : convert inputs validOrders = .ok validOrdersQuery := by decide

/-- The converted query is in the fragment the value semantics covers exactly. -/
theorem validOrdersQuery_exact :
    validOrdersQuery.exactB Registry.core orders.modelSchema = true := by decide

theorem derived_validOrders :
    derivedColumns validOrders =
      .ok [⟨"order_id", .int64⟩, ⟨"customer_id", .int64⟩, ⟨"amount_cents", .int64⟩] := by
  decide

/-! ### A concrete database: the hypotheses of the theorems hold -/

/-- Opaque contents are strings here; any type would do. -/
def ordersRows (stamp : String) : List (FullRow String) := [
  [.v (Value.int 1), .v (Value.int 10), .v (Value.int 500), .v (Value.bool false), .o stamp, .o stamp],
  [.v (Value.int 2), .v (Value.int 10), .v (Value.int 0), .v (Value.bool false), .o stamp, .o stamp],
  [.v (Value.int 3), .v (Value.int 11), .v (Value.int 700), .v (Value.bool true), .o stamp, .o stamp],
  [.v (Value.int 4), .v (Value.int 12), .v none, .v none, .o stamp, .o stamp] ]

def ordersDb (stamp : String) : FullDb String := fun name =>
  if name = "flowtract-fixture.raw.orders" then some (ordersRows stamp) else none

theorem ordersDb_conforms (stamp : String) : FullConforms inputs (ordersDb stamp) := by
  intro t ht rows hrows r hr
  simp only [inputs, List.mem_singleton] at ht
  subst ht
  simp only [ordersDb, orders, ↓reduceIte, Option.some.injEq] at hrows
  subst hrows
  refine ⟨?_, ?_⟩
  · simp only [ordersRows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> rfl
  · intro i c s hc hs
    simp only [ordersRows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases i with _ | _ | _ | _ | _ | _ | i
    all_goals simp only [orders, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hc
    all_goals subst hc
    all_goals simp only [Schema.Column.sem?, Option.some.injEq, reduceCtorEq] at hs
    all_goals subst hs
    all_goals rcases hr with rfl | rfl | rfl | rfl
    all_goals exact ⟨_, rfl, by decide⟩

/-- The erased table: the same four rows, without the TIMESTAMP columns. -/
theorem ordersDb_erased (stamp : String) :
    erase (layoutOf inputs) (ordersDb stamp) "flowtract-fixture.raw.orders" =
      some [
        [Value.int 1, Value.int 10, Value.int 500, Value.bool false],
        [Value.int 2, Value.int 10, Value.int 0, Value.bool false],
        [Value.int 3, Value.int 11, Value.int 700, Value.bool true],
        [Value.int 4, Value.int 12, none, none] ] := by
  simp [erase, layoutOf, Layout.find, inputs, ordersDb, ordersRows, eraseRows, eraseRow,
    show orders.kept = [0, 1, 2, 3] by decide, show orders.table = "flowtract-fixture.raw.orders" from rfl]

/-- `convert_preserves` on the fixture: the statement of the tree and the positional
query have the same permitted outcomes on this database. -/
theorem validOrders_preserved (env : Env) (stamp : String) (o : Outcome Table) :
    validOrders.sem env (ordersDb stamp) o ↔
      GoogleSql.srcSem env validOrdersQuery (erase (layoutOf inputs) (ordersDb stamp)) o :=
  convert_preserves env (ordersDb stamp) convert_validOrders (ordersDb_conforms stamp) o

theorem ordersDb_erase_eq (a b : String) :
    erase (layoutOf inputs) (ordersDb a) = erase (layoutOf inputs) (ordersDb b) := by
  funext name
  by_cases h : name = "flowtract-fixture.raw.orders"
  · subst h
    rw [ordersDb_erased, ordersDb_erased]
  · simp [erase, ordersDb, h]

/-- `unread_irrelevant` on the fixture: whatever the TIMESTAMP columns hold, the permitted
outcomes are the same. -/
theorem validOrders_unread (env : Env) (a b : String) (o : Outcome Table) :
    validOrders.sem env (ordersDb a) o ↔ validOrders.sem env (ordersDb b) o :=
  unread_irrelevant env (ordersDb a) (ordersDb b) convert_validOrders (ordersDb_conforms a)
    (ordersDb_conforms b) (ordersDb_erase_eq a b) o

/-! ### Refusals -/

/-- 題名: 例: TIMESTAMP の列を条件が読む文は変換されない

`SELECT order_id FROM raw.orders WHERE ordered_at IS NULL`-like: an expression reads a
TIMESTAMP column. (The reference is written with type BOOL only to have a term; the
refusal comes before any type is compared.) -/
theorem read_timestamp_refused :
    convert inputs
      { output := [("order_id", 1)],
        scan := .project (.filter ordersScan (.colRef 5 .bool)) [1] [] } =
      .error (.noValueRead "flowtract-fixture.raw.orders" "ordered_at" "TIMESTAMP") := by decide

/-- 題名: 例: TIMESTAMP の列を出力する文は変換されない

`SELECT order_id, ordered_at FROM raw.orders`: a TIMESTAMP column in the output. -/
theorem output_timestamp_refused :
    convert inputs
      { output := [("order_id", 1), ("ordered_at", 5)],
        scan := .project ordersScan [1, 5] [] } =
      .error (.noValueOutput "flowtract-fixture.raw.orders" "ordered_at" "TIMESTAMP") := by
  decide

/-- 題名: 例: 宣言で TIMESTAMP の列を INT64 とする解析結果は変換されず、その拒否はツールの失敗に分類される

A tree that calls the TIMESTAMP column INT64 disagrees with the declaration: a fault
of the tree, not an unsupported feature. -/
theorem disagreeing_tree_refused :
    (convert inputs
      { output := [("order_id", 1)],
        scan := .project (.table "flowtract-fixture.raw.orders"
          [⟨1, 0, "order_id", .known .int64⟩, ⟨5, 4, "ordered_at", .known .int64⟩]) [1] [] }).toOption
        = none ∧
    (Refusal.illScoped (.columnDisagrees "flowtract-fixture.raw.orders" 4)).kind = .toolFailure := by
  decide

/-- 題名: 例: 宣言で TIMESTAMP の列を STRING とする解析結果は、その列を使わなくても変換されない

A tree that calls the TIMESTAMP column a STRING: neither type has value semantics, and
the scan still disagrees with the declaration — a fault of the tree, also when the column
is not used. -/
theorem misstated_kind_refused :
    convert inputs
      { output := [("order_id", 1)],
        scan := .project (.table "flowtract-fixture.raw.orders"
          [⟨1, 0, "order_id", .known .int64⟩, ⟨5, 4, "ordered_at", .noValue "STRING"⟩]) [1] [] } =
      .error (.illScoped (.columnDisagrees "flowtract-fixture.raw.orders" 4)) := by
  decide

/-- 題名: 例: 名前の無い計算列を出力する文からは、出力の列が導かれない

`SELECT amount_cents + 1 FROM raw.orders` has an anonymous output column: there is no
derived schema for a table made from it. -/
theorem anonymous_output_refused :
    derivedColumns
      { output := [("$col1", 7)],
        scan := .project ordersScan [7]
          [(7, .call ⟨"$add", false⟩ (intInt .int64) [.colRef 3 .int64, .lit .int64 (Value.int 1)])] } =
      .error (.outputNameInternal "$col1") := by decide

/-- A projection without a filter and with a computed column:
`SELECT order_id, amount_cents + 1 AS next FROM raw.orders`. -/
theorem computed_converted :
    convert inputs
      { output := [("order_id", 1), ("next", 7)],
        scan := .project ordersScan [1, 7]
          [(7, .call ⟨"$add", false⟩ (intInt .int64) [.colRef 3 .int64, .lit .int64 (Value.int 1)])] } =
      .ok { source := "flowtract-fixture.raw.orders",
            select := [.col 0,
              .call ⟨"$add", false⟩ (intInt .int64) [.col 2, .lit .int64 (Value.int 1)]],
            filter := .lit .bool (Value.bool true) } := by decide

/-- 題名: 例: 出力の列の無い文は変換されず列も導かれず、その拒否はツールの失敗に分類される

A statement without any output column is a fault of the tree. -/
theorem no_output_refused :
    convert inputs { output := [], scan := .project ordersScan [] [] } = .error .noOutputColumn ∧
    derivedColumns { output := [], scan := .project ordersScan [] [] } = .error .noOutputColumn ∧
    Refusal.noOutputColumn.kind = .toolFailure := by decide

/-! ### Unused columns of types without value semantics do not refuse a statement -/

/-- A fictional table with an INT64 column, a BOOL column and six columns of types whose
values have no formal semantics. -/
def events : Schema.Table :=
  { table := "flowtract-fixture.raw.events",
    columns := [
      { name := "n", type := .int64 },
      { name := "happened_at", type := .timestamp },
      { name := "payload", type := .json },
      { name := "place", type := .geography },
      { name := "flag", type := .bool },
      { name := "price", type := .numeric, params := [10, 2] },
      { name := "note", type := .string },
      { name := "day", type := .date } ] }

/-- `SELECT n FROM raw.events WHERE flag` as the analyzer gives it: the table scan lists
all eight columns (written by hand; not the output of an analyzer run). -/
def eventsStmt : QueryStmt :=
  { output := [("n", 1)],
    scan := .project (.filter (.table "flowtract-fixture.raw.events" [
      ⟨1, 0, "n", .known .int64⟩,
      ⟨2, 1, "happened_at", .noValue "TIMESTAMP"⟩,
      ⟨3, 2, "payload", .noValue "JSON"⟩,
      ⟨4, 3, "place", .noValue "GEOGRAPHY"⟩,
      ⟨5, 4, "flag", .known .bool⟩,
      ⟨6, 5, "price", .noValue "NUMERIC"⟩,
      ⟨7, 6, "note", .noValue "STRING"⟩,
      ⟨8, 7, "day", .noValue "DATE"⟩ ]) (.colRef 5 .bool)) [1] [] }

/-- 題名: 例: 値の意味の無い型の列を含むテーブルでも、宣言は正しく、すべての列のまま解析器に渡す表を作れる

The declaration is well formed and the table, with every column, can be put into the
catalog the analyzer is given (`GoogleSql.Analyzer.tableProto`, the one place where a request is
refused for a column): nothing is refused for the unused columns. (The splitting of the
table name into three parts, the other step of `GoogleSql.Analyzer.catalog`, is not part of this
example.) -/
theorem owner_example_request :
    Schema.wellFormed [events] = true ∧
      (GoogleSql.Analyzer.tableProto events events.table).toOption.isSome = true := by
  decide +kernel

/-- 題名: 例: 値の意味の無い型の列を使わない文は変換され、値のモデルは INT64 と BOOL の2列だけを持つ

The statement is converted; the value model of the table has the two columns with
value semantics, and the query reads positions of that model only. -/
theorem owner_example_convert :
    convert [events] eventsStmt =
        .ok { source := "flowtract-fixture.raw.events", select := [.col 0], filter := .col 1 } ∧
      derivedColumns eventsStmt = .ok [⟨"n", .int64⟩] ∧
      events.modelSchema = [.int64, .bool] := by decide

/-- 題名: 例: 解析器の知らない型の列が1つあるテーブルは、その列を使わない文のためでも解析器に渡せない

With one more column of a type the analyzer does not know, no request can be built for
a statement that reads the table — also for this statement, which does not use the column.
This is the stated limitation (`Flowtract.GoogleSql.Analyzer.Request`). -/
theorem unknown_type_refused :
    (GoogleSql.Analyzer.tableProto
        { events with columns := events.columns ++ [{ name := "x", type := .other "FUTURETYPE" }] }
        events.table).toOption = none := by
  decide +kernel

/-! ### A chain of two nodes: the premises of `translate_dag_sound` can hold together -/

/-- `staging.stg_open`: `SELECT order_id, amount_cents, is_cancelled FROM raw.orders`,
with its conversion against the declared inputs and its derived columns. -/
def stgItem : Translate.Item :=
  { name := "flowtract-fixture.staging.stg_open"
    stmt := { output := [("order_id", 1), ("amount_cents", 3), ("is_cancelled", 4)],
              scan := .project ordersScan [1, 3, 4] [] }
    tables := inputs
    query := { source := "flowtract-fixture.raw.orders", select := [.col 0, .col 2, .col 3],
               filter := .lit .bool (Value.bool true) }
    columns := [⟨"order_id", .int64⟩, ⟨"amount_cents", .int64⟩, ⟨"is_cancelled", .bool⟩] }

/-- `mart.open_orders`: `SELECT order_id FROM staging.stg_open WHERE NOT is_cancelled`,
converted against the table derived for `staging.stg_open`. -/
def martItem : Translate.Item :=
  { name := "flowtract-fixture.mart.open_orders"
    stmt := { output := [("order_id", 1)],
              scan := .project (.filter (.table "flowtract-fixture.staging.stg_open"
                [⟨1, 0, "order_id", .known .int64⟩, ⟨2, 1, "amount_cents", .known .int64⟩,
                 ⟨3, 2, "is_cancelled", .known .bool⟩])
                (.call ⟨"$not", false⟩ notSig [.colRef 3 .bool])) [1] [] }
    tables := [stgItem.table]
    query := { source := "flowtract-fixture.staging.stg_open", select := [.col 0],
               filter := .call ⟨"$not", false⟩ notSig [.col 2] }
    columns := [⟨"order_id", .int64⟩] }

/-- 題名: 例: 2段のノードの連なりで、閉包の変換の健全性定理の前提のうち、名前が重複しないこと、変換に通ること、型が付くことが同時に成り立つ

The premises of `Translate.translate_dag_sound` hold together for the chain
`raw.orders` → `staging.stg_open` → `mart.open_orders`: distinct names, every node
converted against the declared input and the derived table of the node before it, the
model typed as a whole under the core registry, and (`ordersDb_conforms`) a database that
conforms to the declared input. **An illustration that the premises are satisfiable (the
theorem is not vacuous); it is not a test of the theorem**, and the statements were
written by hand, not produced by an analyzer run. -/
theorem chain_premises :
    (inputs.map (·.table) ++ [stgItem, martItem].map (·.name)).Nodup ∧
      Translate.Translated inputs [stgItem, martItem] ∧
      (Old.Pipeline.typeDag Registry.core (Translate.catalogOf inputs)
        (Translate.model [stgItem, martItem])).isSome = true := by
  refine ⟨by decide, ⟨by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩,
    by decide⟩

/-- 題名: 例: 2段のノードの連なりで、中核の登録簿のもとで、解析した文の実行と変換したモデルは同じ結果を許す

`translate_dag_sound` applied to the chain, for every environment whose registry is the
core registry and every content of the unread TIMESTAMP columns. -/
theorem chain_sound (env : Env) (hreg : env.reg = Registry.core) (stamp : String)
    (o : Outcome Table) :
    Translate.stmtsSem env (layoutOf (Translate.schemasAfter inputs [stgItem, martItem]))
        (Translate.stmts [stgItem, martItem]) "flowtract-fixture.mart.open_orders"
        (ordersDb stamp) o ↔
      Old.Pipeline.dagSem (Translate.nodeMeaning env) (Translate.model [stgItem, martItem])
        "flowtract-fixture.mart.open_orders"
        (erase (layoutOf (Translate.schemasAfter inputs [stgItem, martItem])) (ordersDb stamp)) o :=
  Translate.translate_dag_sound (hreg ▸ core_consistent) inputs [stgItem, martItem] _
    chain_premises.1 chain_premises.2.1 (hreg ▸ chain_premises.2.2) (ordersDb stamp)
    (ordersDb_conforms stamp) o

/-- 題名: 解析器の関数の対応表は、異なる（名前、番号）の組を同じ登録簿の関数に写さない

**表は、解析器の異なる（名前、番号）の組を、同じレジストリの関数に写さない。** 表の関数の
並びに重複が無い。`builtins_registered` の「同じ組を 2 度持たない」と合わせて、表は（名前、番号）
の組とレジストリの関数の 1 対 1 の対応である。 -/
theorem builtins_injective : (builtins.map (·.fn)).Nodup := by decide

/-- The chain with `staging.stg_open` as a **logical view**: the same statements and
queries, the node of the view marked as one. -/
def stgView : Translate.Item := { stgItem with view := true }

/-- `translate_closure_sound` applied to the chain `raw.orders` → view `staging.stg_open`
→ table `mart.open_orders`: creating the view evaluates nothing, and the statement of the
table evaluates the view when it runs. The statements were written by hand. **An
illustration that the premises are satisfiable; not a test of the theorem.** -/
theorem viewChain_sound (env : Env) (hreg : env.reg = Registry.core) (stamp : String)
    (o : Outcome Table) :
    Translate.closureStmtsSem env (layoutOf (Translate.schemasAfter inputs [stgView, martItem]))
        (Translate.closureStmts [stgView, martItem]) "flowtract-fixture.mart.open_orders"
        (ordersDb stamp) o ↔
      Old.Pipeline.closureSem (GoogleSql.srcSem env) Old.Pipeline.queryReads Old.Pipeline.queryUnfiltered
        (Translate.closureModel [stgView, martItem]) "flowtract-fixture.mart.open_orders"
        (erase (layoutOf (Translate.schemasAfter inputs [stgView, martItem])) (ordersDb stamp)) o :=
  Translate.translate_closure_sound (hreg ▸ core_consistent) inputs [stgView, martItem] _
    (by decide) ⟨by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩
    (by decide) (hreg ▸ (by decide)) (ordersDb stamp) (ordersDb_conforms stamp) o

/-- The view of the chain is in the fragment that cannot fail (`Old.Pipeline.exactOut`,
`Old.Pipeline.inexactView?`). -/
example :
    (Old.Pipeline.exactOut Registry.core (Translate.catalogOf inputs) [] stgView.query).isSome = true ∧
      Old.Pipeline.inexactView? Registry.core (fun _ => none) (Translate.catalogOf inputs) []
        (Translate.closureModel [stgView]) = none := by decide

end Flowtract.GoogleSql.Resolved.Examples
