import Flowtract.GoogleSql.Resolved.Preserve
import Flowtract.Old.Pipeline
import Flowtract.GoogleSql.Typing

/-!
# Flowtract.Translate.Sound — the translated closure in the pipeline model

`Flowtract.GoogleSql.Resolved.convert_preserves` relates the meaning of one resolved statement with
the meaning of the converted query. This file lifts it to a dependency closure of
**create-only nodes** (tables and views; no incremental node).

## The two sides

* **The statements, over the database with every declared column** (`RunStmts`,
  `stmtsSem`). The resolved statements are run in the given order. The result of a
  statement becomes the table of its node, which later statements scan: a table with
  exactly the output columns of the statement, every cell a value (`setFull`). This is a
  definition of this file, written on the meaning of one statement
  (`GoogleSql.Resolved.QueryStmt.sem`); it mentions neither the converted queries nor the pipeline
  model. In `RunStmts` every node is a table. Tables and logical views are told apart by
  the second half of this file (`Stmt`, `RunClosureStmts`, `closureStmtsSem`): a statement
  that creates a view evaluates nothing, and a statement that scans a view evaluates the
  statement of the view at that moment (`stmtWithViews`). **`stmtWithViews`,
  `RunClosureStmts` and `closureStmtsSem` are the definitions of `Old.Pipeline.withViews`,
  `Old.Pipeline.RunClosure` and `Old.Pipeline.closureSem` written again on resolved statements,
  by construction** (the same case split, the same treatment of a reader of a view,
  every outcome permitted on both sides for a view target over a table).
* **The pipeline model** (`Old.Pipeline.dagSem` with `Old.Pipeline.nodeSem`) of the converted
  queries, each as a node created by replacement (`NodeProgram.table`), over the value
  model of the database (`GoogleSql.Resolved.erase`).

## The theorems

* `srcSem_success_typed` — every row of a successful result of a well-typed query on
  typed input has exactly as many values as the output schema has columns, each of its
  type (for every consistent registry; `GoogleSql.Expr.types_sound`).
* `translate_node_sound` — one node (the theorem that existed before).
* `run_translated` — a run of the statements and a run of the model correspond step by
  step: every outcome of one is the outcome of the other, erased through the layout.
* `translate_dag_sound` — the permitted outcomes for the target are the same on both
  sides (every node a table).
* `translate_closure_sound` — the same for a closure of tables and logical views: the
  statements with `CREATE VIEW` evaluating nothing (`closureStmtsSem`) against
  `Old.Pipeline.closureSem` of the converted queries. Additional premise: every statement
  scans every table it was converted against. For a view target whose closure contains a
  table both sides permit every outcome (no meaning is claimed; `Translate.step` refuses
  that shape). **What this theorem checks and what it does not**: it checks the
  conversion of every statement (also of the statement of a view without its filter,
  `convert_unfiltered`), the layouts, the derived columns and the typed intermediate
  tables. It does **not** check the orchestration of views independently: the two sides
  orchestrate views by the same definition, so a mistake in how a reader of a view is
  treated would sit on both sides and the theorem could not see it (the independent
  review of E3 found one: failures of the reader's expressions on rows a view's filter
  drops were forbidden on both sides; `Old.Pipeline.withViews` now permits them). That the
  engine treats a reader of a view this way is a trust boundary
  (`Flowtract.TrustBoundary`).

## Premises of the lifting (hypotheses of the theorems)

1. `Translated sources items` — for every node, in order: its statement was converted
   (`GoogleSql.Resolved.convert`) against tables that are the declared sources and the tables of
   the nodes before it, the latter with the derived columns of their own translation
   (`internalTable`, `GoogleSql.Resolved.derivedColumns`).
2. The names of the sources and of the nodes are pairwise different.
3. The model is well typed as a whole (`Old.Pipeline.typeDag`, under the model schemas of the
   sources) and the registry is consistent.
4. The input database conforms to the declared schemas of the sources
   (`GoogleSql.Resolved.FullConforms`): the outside premise in the form of the model.

## What is not established here

* That `Translate.step` returns a translation with these premises is not established
  here; it is a theorem of `Flowtract.Translate` (`step_translated`, `step_sound`).
* Incremental nodes: the lifting covers `NodeProgram.table` and logical views only.
* That `RunClosureStmts` is what the framework and BigQuery do with the statements of a
  closure (one statement per node, in this order, a table replaced by the result of its
  statement, a view evaluated by its readers), and that a created table has exactly the
  derived columns in the derived order: trust boundaries, as for a single statement.
* Views whose query can fail: `stmtWithViews` makes a failure of the view's statement a
  failure of its reader, which is narrower than what BigQuery was observed to do (it may
  not evaluate a failing expression the reader does not need). The theorem holds for them
  as a statement about the two definitions; the product refuses them
  (`Old.Pipeline.inexactView?`), so nothing is claimed about BigQuery for such a view.
* That the treatment of a reader of a view (`stmtWithViews`: the view first, then the
  reader; in addition a failure when the reader fails on the rows of the view without
  the filters of the views) is what BigQuery does: the same definition stands on both
  sides of `translate_closure_sound`, which therefore does not test it.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql (Env Table Row Query SqlType Value Database)
open Flowtract.GoogleSql.Resolved (FullDb FullRow Cell Layout DerivedColumn QueryStmt erase layoutOf
  FullConforms RowConforms)

variable {U : Type}

/-- 題名: 変換に通った文と、変換後のクエリで作るテーブルのノードは、宣言に合う入力で同じ結果を許す

**A translated create-only node means what its resolved statement means.** For a
statement `convert` accepts, the meaning the pipeline model gives to the node defined by
the converted query, on the value model of a conforming database, allows exactly the
results the resolved statement allows on that database. A supporting theorem: it is
`GoogleSql.Resolved.convert_preserves` read through the definition of `Old.Pipeline.nodeSem` for a node
without an incremental declaration.

変数:
* `env` — 実行環境。例: 中核の関数のレジストリ
* `schemas` — ノードが読むテーブルのスキーマ。例: `raw.orders` の 6 列の宣言
* `r` — 解析器の木としての問い合わせ文。例: `mart.valid_orders` の SELECT 文の木
* `q` — 変換後のクエリ。例: 位置 0、1、2 の列を選ぶクエリ
* `n` — ノードの名前。例: `flowtract-fixture.mart.valid_orders`
* `db` — 宣言されたすべての列を持つ入力データベース。例: `raw.orders` に 6 列の行が 3 つ
* `o` — 実行結果。例: 2 行のテーブルを返して成功した -/
theorem translate_node_sound (env : Env) {schemas : List Schema.Table} {r : GoogleSql.Resolved.QueryStmt}
    {q : GoogleSql.Query} (n : String) (db : GoogleSql.Resolved.FullDb U) (hc : GoogleSql.Resolved.convert schemas r = .ok q)
    (hdb : GoogleSql.Resolved.FullConforms schemas db) (o : Outcome Table) :
    r.sem env db o ↔
      Old.Pipeline.nodeSem (GoogleSql.srcSem env) n (Old.Pipeline.NodeProgram.table q)
        (GoogleSql.Resolved.erase (GoogleSql.Resolved.layoutOf schemas) db) o := by
  simpa [Old.Pipeline.nodeSem, Old.Pipeline.NodeProgram.table] using
    GoogleSql.Resolved.convert_preserves env db hc hdb o

/-! ## The rows of a successful result -/

theorem argsTyped_length : ∀ {vs : List Value} {ts : List SqlType}, GoogleSql.ArgsTyped vs ts →
    vs.length = ts.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [argsTyped_length h.2]

/-- 題名: 登録簿が整合し読むテーブルの行が型に合うとき、ORDER BY も LIMIT も無い型の付いたクエリが成功して返すどの行も出力の列の型を持つ

**ORDER BY も LIMIT も無い型の付いたクエリが成功して返す行は、出力の列の数の値を持ち、それぞれが出力の列の型を
持つ。** 関数レジストリが整合していて、クエリに順序に依存する句（ORDER BY、LIMIT）が無く、クエリの SELECT の式が、読むテーブルの列の型 `k` のもとで
型 `os` を持ち、読むテーブルの行がどれも `k` に合っているとき、成功した結果のどの行も、`os` と
同じ数の値からなり、位置ごとにその型の値である（NULL はどの型の値でもある）。

変数:
* `env` — 実行環境（関数レジストリと実行時の文脈）。例: 中核の関数のレジストリ
* `q` — 順序に依存する句の無いクエリ。例: `SELECT amount + 1 FROM orders WHERE amount > 0`
* `k` — クエリが読むテーブルの列の型。例: （INT64、BOOL）
* `os` — SELECT の式の型の並び。例: （INT64）
* `db` — 入力のデータベース。例: `orders` に 3 行あるデータベース
* `rows` — クエリが読むテーブルの内容。例: その 3 行
* `t` — 成功した結果のテーブル。例: 2 行
* `r` — その任意の行。例: （`121`） -/
theorem srcSem_success_typed {env : Env} (hg : env.reg.Consistent) (q : Query)
    (hq : q.OrderFree) (k os : GoogleSql.Schema) (hos : GoogleSql.Expr.typesOf env.reg k q.select = some os)
    (db : Database) (hk : ∀ rows, db q.source = some rows → ∀ r ∈ rows, GoogleSql.Row.HasSchema r k)
    (t : Table) (h : GoogleSql.srcSem env q db (.success t)) : ∀ r ∈ t, GoogleSql.ArgsTyped r os := by
  simp only [GoogleSql.srcSem, hq, ite_true, GoogleSql.srcCore] at h
  rcases h with ⟨rows, xs, t', hrows, hpw, ht, hperm⟩ | ⟨hf, -⟩
  · cases ht
    intro r hr
    have hmem : some r ∈ xs := by
      have := hperm.mem_iff.2 hr
      simpa using this
    obtain ⟨r₀, hr₀, hsem⟩ := hpw.right _ hmem
    obtain ⟨v, -, h1 | ⟨b, -, -, hnone⟩⟩ := hsem
    · obtain ⟨-, out, hout, heq⟩ := h1
      cases heq
      exact GoogleSql.resTyped_okAll.1 (GoogleSql.Expr.types_sound hg (hk rows hrows r₀ hr₀) q.select os hos _ hout)
    · cases hnone
  · cases hf

/-- The meaning of a query depends on the database only through its source table. -/
theorem srcSem_congr (env : Env) (q : Query) {db db' : Database}
    (h : db q.source = db' q.source) : GoogleSql.srcSem env q db = GoogleSql.srcSem env q db' := by
  funext o
  simp only [GoogleSql.srcSem, GoogleSql.srcCore, GoogleSql.Query.Fails, h]

/-! ## The table of a translated node -/

/-- The table of the value model that stands for a translated node: its output columns,
all of a type the value semantics covers, all NULLABLE.

意味: 変換したノードのテーブルの宣言。列は、そのノードの文の出力の列（導出した名前と型）で、
どれも値の意味論が扱える型、NULL を許す列である。後のノードの文は、このテーブルをこの列で読む。

例: `mart.valid_orders` は、INT64 の `order_id`、`customer_id`、`amount_cents` の 3 列。 -/
def internalTable (name : String) (cols : List DerivedColumn) : Schema.Table :=
  { table := name
    columns := cols.map fun c =>
      { name := c.name
        type := match c.type with
          | .bool => .bool
          | .int64 => .int64 } }

/-- The declared column of a derived column. -/
def internalColumn (c : DerivedColumn) : Schema.Column :=
  { name := c.name
    type := match c.type with
      | .bool => .bool
      | .int64 => .int64 }

theorem internalColumn_sem (c : DerivedColumn) : (internalColumn c).sem? = some c.type := by
  obtain ⟨n, t⟩ := c
  cases t <;> rfl

theorem internalTable_columns (name : String) (cols : List DerivedColumn) :
    (internalTable name cols).columns = cols.map internalColumn := rfl

theorem keptFrom_internal : ∀ (cols : List DerivedColumn) (n : Nat),
    Schema.keptFrom n (cols.map internalColumn) =
      (List.range' n cols.length).zip (cols.map (·.type))
  | [], _ => rfl
  | c :: cs, n => by
    simp only [List.map_cons, Schema.keptFrom, internalColumn_sem, List.length_cons,
      List.range'_succ, List.zip_cons_cons, keptFrom_internal cs (n + 1)]

/-- Every column of the table of a translated node is kept by the value model. -/
theorem internalTable_kept (name : String) (cols : List DerivedColumn) :
    (internalTable name cols).kept = List.range' 0 cols.length := by
  simp only [Schema.Table.kept, Schema.Table.keptTyped, internalTable_columns, keptFrom_internal]
  rw [List.map_fst_zip]
  simp

/-- The model schema of the table of a translated node is the list of the derived types. -/
theorem internalTable_modelSchema (name : String) (cols : List DerivedColumn) :
    (internalTable name cols).modelSchema = cols.map (·.type) := by
  simp only [Schema.Table.modelSchema, Schema.Table.keptTyped, internalTable_columns,
    keptFrom_internal]
  rw [List.map_snd_zip]
  simp

/-- 意味: 値の行の並び（文の結果）を、宣言されたすべての列を持つ形のテーブルにしたもの。どのマスも
値である。

例: 行（`7`、`3`、`120`）は、値のマス 3 つの行になる。 -/
def fullRows (t : Table) : List (FullRow U) := t.map fun r => r.map Cell.v

/-- 意味: 宣言されたすべての列を持つデータベース `db` のうち、名前 `n` のテーブルを、文の結果 `t`
（どのマスも値）に置き換えたもの。ほかのテーブルは変えない。

例: `mart.valid_orders` を、2 行の結果に置き換える。 -/
def setFull (db : FullDb U) (n : String) (t : Table) : FullDb U :=
  fun x => if x = n then some (fullRows t) else db x

theorem eraseRow_values : ∀ (vs pre : List Value),
    GoogleSql.Resolved.eraseRow (List.range' pre.length vs.length) (((pre ++ vs).map Cell.v) : FullRow U) =
      some vs
  | [], _ => rfl
  | v :: vs, pre => by
    have ih := eraseRow_values vs (pre ++ [v])
    simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
      List.cons_append, List.nil_append] at ih
    simp only [List.length_cons, List.range'_succ, GoogleSql.Resolved.eraseRow, ih]
    simp

theorem eraseRows_fullRows (w : Nat) : ∀ (t : Table), (∀ r ∈ t, r.length = w) →
    GoogleSql.Resolved.eraseRows (List.range' 0 w) (fullRows (U := U) t) = some t
  | [], _ => rfl
  | r :: t, h => by
    have hr := h r List.mem_cons_self
    have h1 : GoogleSql.Resolved.eraseRow (List.range' 0 w) ((r.map Cell.v : FullRow U)) = some r := by
      have := eraseRow_values (U := U) r []
      simpa [hr] using this
    have h2 := eraseRows_fullRows w t fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [fullRows, List.map_cons] at h2 ⊢
    simp only [GoogleSql.Resolved.eraseRows, h1, h2]

/-- A row of values of the derived types conforms to the table of the translated node. -/
theorem rowConforms_internal (name : String) (cols : List DerivedColumn) (r : Row)
    (h : GoogleSql.ArgsTyped r (cols.map (·.type))) :
    RowConforms (internalTable name cols) ((r.map Cell.v : FullRow U)) := by
  have hlen : r.length = cols.length := by simpa using argsTyped_length h
  refine ⟨by simp [internalTable_columns, hlen], ?_⟩
  intro i c s hc hs
  simp only [internalTable_columns, List.getElem?_map] at hc
  cases hci : cols[i]? with
  | none => simp [hci] at hc
  | some d =>
    simp only [hci, Option.map_some, Option.some.injEq] at hc
    subst hc
    rw [internalColumn_sem] at hs
    cases hs
    obtain ⟨x, hx, hty⟩ := GoogleSql.argsTyped_hasSchema h i d.type (by simp [hci])
    exact ⟨x, by simp [hx], hty⟩

/-! ## A run of the statements -/

/-- 意味: 解決済みの文を、与えられた順に、宣言されたすべての列を持つデータベースの上で実行した
結果。各文は、その時点のデータベースを読み、成功すれば、自分のノードの名前のテーブルを、文の結果
（出力の列だけを持ち、どのマスも値であるテーブル）に置き換える。どれかの文が失敗すれば、全体が
失敗する。文の意味（`GoogleSql.Resolved.QueryStmt.sem`）は「終わらない」を許さないので、その場合は無い。
view も table と同じく、その時点の文の結果を内容とするテーブルとして扱う。

例: `stg.orders`、`mart.valid_orders` の順の 2 つの文。2 つ目の文は、1 つ目の文の結果を
`stg.orders` として読む。 -/
inductive RunStmts (env : Env) :
    List (String × QueryStmt) → FullDb U → Outcome (FullDb U) → Prop
  | nil (db : FullDb U) : RunStmts env [] db (.success db)
  | step {n : String} {r : QueryStmt} {rest : List (String × QueryStmt)} {db : FullDb U}
      {t : Table} {o : Outcome (FullDb U)} :
      r.sem env db (.success t) → RunStmts env rest (setFull db n t) o →
      RunStmts env ((n, r) :: rest) db o
  | fail {n : String} {r : QueryStmt} {rest : List (String × QueryStmt)} {db : FullDb U} :
      r.sem env db .failure → RunStmts env ((n, r) :: rest) db .failure

/-- 意味: 宣言されたすべての列を持つデータベースについての結果を、値のモデルのデータベースに
ついての結果にしたもの（成功したときのデータベースを `GoogleSql.Resolved.erase` で直す）。 -/
def eraseOutcome (L : Layout) : Outcome (FullDb U) → Outcome Database
  | .success db => .success (erase L db)
  | .failure => .failure
  | .divergence => .divergence

/-- 意味: 解決済みの文の並びを実行し、対象のテーブルを値のモデルで取り出したときに、入力の
データベース（宣言されたすべての列を持つ形）に対して許される結果。

例: `stg.orders`、`mart.valid_orders` の順の文で、対象 `mart.valid_orders` について、入力
`raw.orders` から得られる `mart.valid_orders` の内容。 -/
def stmtsSem (env : Env) (L : Layout) (stmts : List (String × QueryStmt)) (target : String) :
    Semantics (FullDb U) Table :=
  fun db o => ∃ o', RunStmts env stmts db o' ∧ Old.Pipeline.output target (eraseOutcome L o') = o

theorem runStmts_cons_iff (env : Env) (n : String) (r : QueryStmt)
    (rest : List (String × QueryStmt)) (db : FullDb U) (o : Outcome (FullDb U)) :
    RunStmts env ((n, r) :: rest) db o ↔
      (∃ t, r.sem env db (.success t) ∧ RunStmts env rest (setFull db n t) o) ∨
        (o = .failure ∧ r.sem env db .failure) := by
  constructor
  · intro h
    cases h with
    | step hs hr => exact Or.inl ⟨_, hs, hr⟩
    | fail hf => exact Or.inr ⟨rfl, hf⟩
  · rintro (⟨t, hs, hr⟩ | ⟨rfl, hf⟩)
    · exact .step hs hr
    · exact .fail hf

theorem runDag_cons_iff {α : Type} (sem : String → α → Semantics Database Table) (n : String)
    (a : α) (rest : List (String × α)) (db : Database) (o : Outcome Database) :
    Old.Pipeline.RunDag sem ((n, a) :: rest) db o ↔
      (∃ t, sem n a db (.success t) ∧ Old.Pipeline.RunDag sem rest (Old.Pipeline.setTable db n t) o) ∨
        (o = .failure ∧ sem n a db .failure) ∨ (o = .divergence ∧ sem n a db .divergence) := by
  constructor
  · intro h
    cases h with
    | step hs hr => exact Or.inl ⟨_, hs, hr⟩
    | fail hf => exact Or.inr (Or.inl ⟨rfl, hf⟩)
    | diverge hd => exact Or.inr (Or.inr ⟨rfl, hd⟩)
  · rintro (⟨t, hs, hr⟩ | ⟨rfl, hf⟩ | ⟨rfl, hd⟩)
    · exact .step hs hr
    · exact .fail hf
    · exact .diverge hd

/-- A resolved statement never has the outcome "does not end". -/
theorem stmt_not_divergence (env : Env) (r : QueryStmt) (db : FullDb U) :
    ¬ r.sem env db .divergence := by
  rintro (⟨_, _, _, _, _, h, _⟩ | ⟨h, _⟩) <;> cases h

/-! ## A translated closure -/

/-- 意味: 変換したノード 1 つ。名前、解決済みの文、その文を変換したときに解析器に渡した
テーブルの宣言、変換後のクエリ、導出した出力の列。

例: `mart.valid_orders`、その SELECT 文の木、`raw.orders` の宣言、位置 0・1・2 を選ぶクエリ、
INT64 の 3 列。 -/
structure Item where
  name : String
  stmt : QueryStmt
  /-- The tables the statement was converted against. -/
  tables : List Schema.Table
  query : Query
  columns : List DerivedColumn
  /-- Whether the node is a logical view (its statement is `CREATE VIEW`: nothing is
  evaluated when the node is run). Used by the closure of tables and views
  (`closureStmts`, `closureModel`); `stmts` and `model` treat every node as a table. -/
  view : Bool := false

/-- The table of the node of an item. -/
def Item.table (it : Item) : Schema.Table := internalTable it.name it.columns

/-- 意味: 変換した閉包の、解決済みの文の並び（名前と文）。 -/
def stmts (items : List Item) : List (String × QueryStmt) := items.map fun it => (it.name, it.stmt)

/-- 意味: 変換した閉包の、パイプラインの形式モデル。どのノードも、変換後のクエリによる全件置換の
ノードである。 -/
def model (items : List Item) : List (String × Old.Pipeline.NodeProgram Query) :=
  items.map fun it => (it.name, Old.Pipeline.NodeProgram.table it.query)

/-- 意味: 入力のテーブルの宣言と、変換したノードのテーブルの宣言（導出した列）を並べたもの。 -/
def schemasAfter (sources : List Schema.Table) (items : List Item) : List Schema.Table :=
  sources ++ items.map Item.table

/-- 意味: 宣言の一覧が与える、値のモデルのカタログ（テーブル名から、値のモデルの列の型）。 -/
def catalogOf (schemas : List Schema.Table) : Old.Pipeline.Catalog :=
  fun name => (schemas.find? (·.table == name)).map (·.modelSchema)

/-- 意味: ノードの並びが、宣言 `S`（入力のテーブルと、それより前のノードのテーブル）のもとで
順に変換されたものであること。各ノードについて: 文を変換したときのテーブルの宣言は、どれも `S` の
中の、その名前の宣言である。変換（`GoogleSql.Resolved.convert`）がその文を受け付けてそのクエリを返した。
出力の列は、その文から導出したもの（`GoogleSql.Resolved.derivedColumns`）である。次のノードからは、この
ノードのテーブル（導出した列）が `S` に加わる。

例: `stg.orders` を `raw.orders` の宣言のもとで変換し、`mart.valid_orders` を、`stg.orders` の
導出した列のもとで変換した並び。 -/
def Translated (S : List Schema.Table) : List Item → Prop
  | [] => True
  | it :: rest =>
    (∀ t ∈ it.tables, S.find? (·.table == t.table) = some t) ∧
      GoogleSql.Resolved.convert it.tables it.stmt = .ok it.query ∧
      GoogleSql.Resolved.derivedColumns it.stmt = .ok it.columns ∧
      Translated (S ++ [it.table]) rest

theorem schemasAfter_cons (S : List Schema.Table) (it : Item) (rest : List Item) :
    schemasAfter S (it :: rest) = schemasAfter (S ++ [it.table]) rest := by
  simp [schemasAfter]

/-- A converted query reads a table of the list it was converted against, and has no
order-dependent clause. -/
theorem convert_source {schemas : List Schema.Table} {r : QueryStmt} {q : Query}
    (h : GoogleSql.Resolved.convert schemas r = .ok q) :
    q.OrderFree ∧ ∃ t, schemas.find? (·.table == q.source) = some t := by
  obtain ⟨output, scan⟩ := r
  simp only [GoogleSql.Resolved.convert] at h
  split at h
  · cases h
  · split at h
    · obtain ⟨t, _, _, _, ht, _, _, _, _, rfl⟩ := GoogleSql.Resolved.convertCore_ok h
      exact ⟨⟨rfl, rfl⟩, t, ht⟩
    · obtain ⟨t, _, _, _, ht, _, _, _, _, rfl⟩ := GoogleSql.Resolved.convertCore_ok h
      exact ⟨⟨rfl, rfl⟩, t, ht⟩
    · cases h

theorem find_append_left {S T : List Schema.Table} {name : String} {t : Schema.Table}
    (h : S.find? (·.table == name) = some t) : (S ++ T).find? (·.table == name) = some t := by
  simp [List.find?_append, h]

theorem find_append_right {S T : List Schema.Table} {name : String}
    (h : name ∉ S.map (·.table)) :
    (S ++ T).find? (·.table == name) = T.find? (·.table == name) := by
  have : S.find? (·.table == name) = none := by
    rw [List.find?_eq_none]
    intro x hx hname
    exact h (List.mem_map.2 ⟨x, hx, by simpa using hname⟩)
  simp [List.find?_append, this]

/-- Erasing after writing the result of a node is writing the result into the erased
database: the table of a translated node keeps every column. -/
theorem erase_setFull (L : Layout) (db : FullDb U) (n : String) (w : Nat) (t : Table)
    (hL : L.find n = some (List.range' 0 w)) (ht : ∀ r ∈ t, r.length = w) :
    erase L (setFull db n t) = Old.Pipeline.setTable (erase L db) n t := by
  funext x
  by_cases hx : x = n
  · subst hx
    simp [erase, setFull, Old.Pipeline.setTable, hL, eraseRows_fullRows w t ht]
  · simp [erase, setFull, Old.Pipeline.setTable, hx]

section Lifting

variable {env : Env}

/-- What one node of a translated closure gives: the statement and the query of the model
allow the same outcomes on the two databases, and a successful result has rows of the
derived columns, so that the next step is in the same situation. -/
theorem node_step (hg : env.reg.Consistent) (S : List Schema.Table) (it : Item)
    (rest : List Item) (db : FullDb U)
    (hnd : (S.map (·.table) ++ (it :: rest).map (·.name)).Nodup)
    (htab : ∀ t ∈ it.tables, S.find? (·.table == t.table) = some t)
    (hconv : GoogleSql.Resolved.convert it.tables it.stmt = .ok it.query)
    (hder : GoogleSql.Resolved.derivedColumns it.stmt = .ok it.columns)
    (os : GoogleSql.Schema) (hty : Old.Pipeline.typeQ env.reg (catalogOf S) it.query = some os)
    (hdb : FullConforms S db) :
    let L := layoutOf (schemasAfter S (it :: rest))
    os = it.columns.map (·.type) ∧
    (∀ o, it.stmt.sem env db o ↔ GoogleSql.srcSem env it.query (erase L db) o) ∧
    ∀ t, it.stmt.sem env db (.success t) →
      erase L (setFull db it.name t) = Old.Pipeline.setTable (erase L db) it.name t ∧
        FullConforms (S ++ [it.table]) (setFull db it.name t) := by
  intro L
  obtain ⟨hof, t₀, ht₀⟩ := convert_source hconv
  have hS : S.find? (·.table == it.query.source) = some t₀ := by
    have hname : t₀.table = it.query.source := by simpa using List.find?_some ht₀
    have := htab t₀ (List.mem_of_find?_eq_some ht₀)
    rwa [hname] at this
  have hconfT : FullConforms it.tables db := fun t ht rows hrows r hr =>
    hdb t (List.mem_of_find?_eq_some (htab t ht)) rows hrows r hr
  -- the two erasures agree on the source table
  have hagree : erase L db it.query.source = erase (layoutOf it.tables) db it.query.source := by
    rw [GoogleSql.Resolved.erase_eq (schemas := schemasAfter S (it :: rest)) (find_append_left hS),
      GoogleSql.Resolved.erase_eq ht₀]
  have hiff : ∀ o, it.stmt.sem env db o ↔ GoogleSql.srcSem env it.query (erase L db) o := by
    intro o
    rw [srcSem_congr env it.query hagree]
    exact GoogleSql.Resolved.convert_preserves env db hconv hconfT o
  -- typing
  have hcat : catalogOf S it.query.source = some t₀.modelSchema := by
    simp [catalogOf, hS]
  have hout : it.query.outSchema env.reg t₀.modelSchema = some os := by
    unfold Old.Pipeline.typeQ at hty
    simp only [hcat] at hty
    by_cases hf : it.query.filter.typeOf env.reg t₀.modelSchema = some .bool
    · simpa [hf] using hty
    · simp [hf] at hty
  have hos : os = it.columns.map (·.type) :=
    (GoogleSql.Resolved.derived_types_eq hconv hder ht₀ hout).symm
  refine ⟨hos, hiff, ?_⟩
  intro t hsem
  have hsrc : GoogleSql.srcSem env it.query (erase (layoutOf it.tables) db) (.success t) :=
    (GoogleSql.Resolved.convert_preserves env db hconv hconfT _).1 hsem
  have htyped : ∀ r ∈ t, GoogleSql.ArgsTyped r (it.columns.map (·.type)) := by
    rw [← hos]
    exact srcSem_success_typed hg it.query hof t₀.modelSchema os hout _
      (fun rows hrows => GoogleSql.Resolved.erase_hasSchema ht₀ hconfT hrows) t hsrc
  have hname : it.name ∉ S.map (·.table) := by
    intro hmem
    have := List.nodup_append.1 hnd
    exact this.2.2 _ hmem _ (by simp) rfl
  constructor
  · apply erase_setFull L db it.name it.columns.length t
    · have hfind : ((it :: rest).map Item.table).find? (·.table == it.name) = some it.table := by
        simp [Item.table, internalTable]
      rw [GoogleSql.Resolved.layoutOf_find, schemasAfter, find_append_right hname, hfind]
      simp only [Option.map_some, Item.table, internalTable_kept]
    · intro r hr
      simpa using argsTyped_length (htyped r hr)
  · intro t' ht' rows hrows r hr
    rcases List.mem_append.1 ht' with hS' | hnew
    · have hne : t'.table ≠ it.name := fun h => hname (h ▸ List.mem_map_of_mem hS')
      simp only [setFull, hne, ite_false] at hrows
      exact hdb t' hS' rows hrows r hr
    · simp only [List.mem_singleton] at hnew
      subst hnew
      have htbl : it.table.table = it.name := rfl
      simp only [setFull, htbl, ite_true, Option.some.injEq] at hrows
      subst hrows
      simp only [fullRows, List.mem_map] at hr
      obtain ⟨r₀, hr₀, rfl⟩ := hr
      exact rowConforms_internal it.name it.columns r₀ (htyped r₀ hr₀)

theorem catalogOf_append (S : List Schema.Table) (it : Item) (hname : it.name ∉ S.map (·.table)) :
    catalogOf (S ++ [it.table]) =
      (catalogOf S).set it.name (it.columns.map (·.type)) := by
  funext x
  by_cases hx : x = it.name
  · subst hx
    simp [catalogOf, Old.Pipeline.Catalog.set, find_append_right hname, Item.table, internalTable,
      ← internalTable_modelSchema it.name it.columns]
  · have hno : ([it.table].find? (·.table == x)) = none := by
      simp [Item.table, internalTable, Ne.symm hx]
    simp [catalogOf, Old.Pipeline.Catalog.set, hx, List.find?_append, hno]

/-- The node meaning used for the translated model: `Old.Pipeline.nodeSem` over the meaning of
queries. -/
abbrev nodeMeaning (env : Env) : String → Old.Pipeline.NodeProgram Query → Semantics Database Table :=
  fun n P => Old.Pipeline.nodeSem (GoogleSql.srcSem env) n P

/-- 題名: 登録簿が整合しているとき、名前が重複せず、変換に通り、型の付く全件置換のノードの並びでは、宣言に合う入力で、文の並びの実行の結果とモデルでの実行の結果が、値のモデルに直して互いに対応する

**変換した閉包の、文の実行とモデルの実行は、1 段ずつ対応する。** 関数の登録簿が整合し、入力のテーブルの名前とノードの名前が
互いに異なり、ノードが順に変換されたもの（`Translated`）で、モデルの全体が型付けでき、入力のデータベースが宣言に合うとき:
文の並びの実行（宣言されたすべての列を持つデータベースの上）の結果を値のモデルに直したものは、
変換後のクエリの並びの、パイプラインのモデルでの実行（値のモデルに直したデータベースの上）の
結果であり、逆に、モデルでの実行の結果はどれも、文の並びの実行のある結果を値のモデルに直した
ものである。

変数:
* `env` — 実行環境（関数レジストリは整合している）。例: 中核の関数のレジストリ
* `items` — 変換したノードの並び（依存の順）。例: `stg.orders` と `mart.valid_orders`
* `S` — その時点の宣言（入力のテーブルと、前のノードのテーブル）。例: `raw.orders` の宣言
* `db` — 宣言されたすべての列を持つ入力データベース。例: `raw.orders` に 6 列の行が 3 つ
* `o'` — 文の並びの実行の結果。例: 2 つのテーブルが置き換わったデータベースでの成功
* `O` — モデルでの実行の結果。例: 値のモデルのデータベースでの成功 -/
theorem run_translated (hg : env.reg.Consistent) : ∀ (items : List Item) (S : List Schema.Table)
    (db : FullDb U), (S.map (·.table) ++ items.map (·.name)).Nodup → Translated S items →
    (Old.Pipeline.typeDag env.reg (catalogOf S) (model items)).isSome → FullConforms S db →
    (∀ o', RunStmts env (stmts items) db o' →
      Old.Pipeline.RunDag (nodeMeaning env) (model items)
        (erase (layoutOf (schemasAfter S items)) db)
        (eraseOutcome (layoutOf (schemasAfter S items)) o')) ∧
    (∀ O, Old.Pipeline.RunDag (nodeMeaning env) (model items)
        (erase (layoutOf (schemasAfter S items)) db) O →
      ∃ o', RunStmts env (stmts items) db o' ∧
        eraseOutcome (layoutOf (schemasAfter S items)) o' = O)
  | [], S, db, _, _, _, _ => by
    constructor
    · intro o' h
      cases h
      exact .nil _
    · intro O h
      cases h
      exact ⟨.success db, .nil db, rfl⟩
  | it :: rest, S, db, hnd, htr, hty, hdb => by
    obtain ⟨htab, hconv, hder, hrest⟩ := htr
    -- typing of the first node and of the rest
    have hname : it.name ∉ S.map (·.table) := by
      intro hmem
      exact (List.nodup_append.1 hnd).2.2 _ hmem _ (by simp) rfl
    obtain ⟨os, hq, htyRest⟩ : ∃ os, Old.Pipeline.typeQ env.reg (catalogOf S) it.query = some os ∧
        (Old.Pipeline.typeDag env.reg ((catalogOf S).set it.name os) (model rest)).isSome := by
      simp only [model, List.map_cons, Old.Pipeline.typeDag, Old.Pipeline.NodeProgram.table] at hty
      cases hq : Old.Pipeline.typeQ env.reg (catalogOf S) it.query with
      | none => simp [hq] at hty
      | some os => exact ⟨os, rfl, by simpa [hq, model, Old.Pipeline.NodeProgram.table] using hty⟩
    obtain ⟨hos, hiff, hsucc⟩ := node_step hg S it rest db hnd htab hconv hder os hq hdb
    have hnd' : ((S ++ [it.table]).map (·.table) ++ rest.map (·.name)).Nodup := by
      simpa [Item.table, internalTable, List.append_assoc] using hnd
    have htyRest' : (Old.Pipeline.typeDag env.reg (catalogOf (S ++ [it.table])) (model rest)).isSome := by
      rw [catalogOf_append S it hname, ← hos]
      exact htyRest
    have ih := fun t (hsem : it.stmt.sem env db (.success t)) =>
      run_translated hg rest (S ++ [it.table]) (setFull db it.name t) hnd' hrest htyRest'
        (hsucc t hsem).2
    simp only [← schemasAfter_cons] at ih
    have hmodel : model (it :: rest) =
        (it.name, Old.Pipeline.NodeProgram.table it.query) :: model rest := rfl
    have hstmts : stmts (it :: rest) = (it.name, it.stmt) :: stmts rest := rfl
    constructor
    · intro o' h
      rw [hstmts, runStmts_cons_iff] at h
      rw [hmodel, runDag_cons_iff]
      rcases h with ⟨t, hsem, hrun⟩ | ⟨rfl, hf⟩
      · refine Or.inl ⟨t, (hiff _).1 hsem, ?_⟩
        rw [← (hsucc t hsem).1]
        exact (ih t hsem).1 o' hrun
      · exact Or.inr (Or.inl ⟨rfl, (hiff _).1 hf⟩)
    · intro O h
      rw [hmodel, runDag_cons_iff] at h
      rcases h with ⟨t, hsem, hrun⟩ | ⟨rfl, hf⟩ | ⟨rfl, hd⟩
      · have hsem' : it.stmt.sem env db (.success t) := (hiff _).2 hsem
        rw [← (hsucc t hsem').1] at hrun
        obtain ⟨o', hrun', ho'⟩ := (ih t hsem').2 O hrun
        exact ⟨o', by rw [hstmts]; exact .step hsem' hrun', ho'⟩
      · exact ⟨.failure, by rw [hstmts]; exact .fail ((hiff _).2 hf), rfl⟩
      · exact absurd ((hiff _).2 hd) (stmt_not_divergence env it.stmt db)

/-- 題名: 登録簿が整合し、名前が重複せず、変換に通り、型の付く全件置換のノードだけの閉包では、宣言に合う入力で、解決済みの文の実行と形式モデルは対象に同じ結果を許す

**変換した依存閉包の全体の意味は、解決済みの文を依存の順に実行したときの意味と同じである
（全件置換のノードだけの閉包について、下の前提のもとで）。** 対象のテーブルについて、解決済みの
文の並びを、宣言されたすべての列を持つデータベースの上で実行して得られる結果（`stmtsSem`。値の
モデルで取り出したもの）と、変換後のクエリの並びの、パイプラインの形式モデルでの意味
（`Old.Pipeline.dagSem`。値のモデルに直したデータベースの上）が許す結果は、成功・失敗・終わらないの
どれについても同じである。

前提（この定理は確かめない。仮定として受け取る）:

* `hg` — 関数レジストリが整合している。
* `hnd` — 入力のテーブルの名前とノードの名前が、どれも互いに異なる。
* `htr` — ノードが、入力のテーブルの宣言と、それより前のノードの導出した列のもとで、順に変換された
  ものである（`Translated`）。
* `hty` — モデルの全体が、入力のテーブルの値のモデルのスキーマのもとで型付けできる。
* `hdb` — 入力のデータベースが、入力のテーブルの宣言に合っている（外部の前提の、モデルの中での形）。

述べていないこと: 操作 `translate` の答えがこれらの前提を満たすこと。増分更新のノード。文の並びの
実行（`RunStmts`）が、枠組みと BigQuery の実際の実行であること（信頼境界）。

変数:
* `env` — 実行環境。例: 中核の関数のレジストリと、ある実行時の文脈
* `sources` — 入力のテーブルの宣言。例: `raw.orders` の 6 列の宣言
* `items` — 変換したノードの並び（依存の順）。例: `stg.orders` と `mart.valid_orders`
* `target` — 対象のテーブルの名前。例: `mart.valid_orders`
* `db` — 宣言されたすべての列を持つ入力データベース。例: `raw.orders` に 6 列の行が 3 つ
* `o` — 対象のテーブルについての結果。例: 2 行のテーブルを返して成功した -/
theorem translate_dag_sound (hg : env.reg.Consistent) (sources : List Schema.Table)
    (items : List Item) (target : String)
    (hnd : (sources.map (·.table) ++ items.map (·.name)).Nodup)
    (htr : Translated sources items)
    (hty : (Old.Pipeline.typeDag env.reg (catalogOf sources) (model items)).isSome)
    (db : FullDb U) (hdb : FullConforms sources db) (o : Outcome Table) :
    stmtsSem env (layoutOf (schemasAfter sources items)) (stmts items) target db o ↔
      Old.Pipeline.dagSem (nodeMeaning env) (model items) target
        (erase (layoutOf (schemasAfter sources items)) db) o := by
  obtain ⟨h1, h2⟩ := run_translated hg items sources db hnd htr hty hdb
  constructor
  · rintro ⟨o', hrun, rfl⟩
    exact ⟨_, h1 o' hrun, rfl⟩
  · rintro ⟨O, hrun, rfl⟩
    obtain ⟨o', hrun', rfl⟩ := h2 O hrun
    exact ⟨o', hrun', rfl⟩

end Lifting

/-! ## Tables and logical views: the statements

The statements of a closure in which tables and logical views are told apart. This is the
statement side of `Old.Pipeline.closureSem`; it is written on the meaning of one resolved
statement (`GoogleSql.Resolved.QueryStmt.sem`) and mentions neither the converted queries nor the
pipeline model.

* A statement that creates a **table** (`Stmt.createTable`, in the statement model
  `CREATE OR REPLACE TABLE … AS`) is evaluated when its node is run; its result becomes
  the table of the node.
* A statement that creates a **logical view** (`Stmt.createView`, `CREATE OR REPLACE
  VIEW … AS`) evaluates nothing when its node is run. A statement that scans the view
  evaluates the statement of the view at that moment, on the database of that moment
  (`stmtWithViews`); a failure of the view's statement is a failure of the reader, and
  the reader may also fail when one of its expressions fails on a row the view has
  without its filter (the engine inlines the view and may evaluate in any order).

The result of a view stands, while its reader is evaluated, as a table with exactly the
output columns of the view's statement, every cell a value (`setFull`) — the table the
reader's statement was analysed against (`internalTable`). -/

/-- The tables of a scan tree.

意味: 走査の木が読むテーブルの名前。 -/
def scanTables : GoogleSql.Resolved.Scan → List String
  | .table name _ => [name]
  | .filter input _ => scanTables input
  | .project input _ _ => scanTables input

/-- 意味: 閉包の文 1 つ。テーブルを作る文（`createTable`。ノードの実行のときに評価し、結果を
そのノードのテーブルにする）か、論理ビューを作る文（`createView`。ノードの実行のときには何も
評価せず、ビューを読む文が、その時点で評価する）。 -/
inductive Stmt where
  | createTable (r : QueryStmt)
  | createView (r : QueryStmt)

/-- 意味: 文が、論理ビューを作る文かどうか。 -/
def Stmt.isView : Stmt → Bool
  | .createView _ => true
  | .createTable _ => false

/-- 意味: 走査の木から、絞り込みの走査をすべて取り除いたもの。

例: 「列の選択 ← 絞り込み ← テーブルの走査」は「列の選択 ← テーブルの走査」になる。 -/
def unfilteredScan : GoogleSql.Resolved.Scan → GoogleSql.Resolved.Scan
  | .table name cols => .table name cols
  | .filter input _ => unfilteredScan input
  | .project input out computed => .project (unfilteredScan input) out computed

/-- 意味: 解決済みの文から、WHERE の絞り込みを外したもの（出力の列は同じ）。ビューの文について、
「ビューの絞り込みで落ちる行も含めた、ビューの行」を表すのに使う（`stmtWithViews`）。モデルの側の
`Old.Pipeline.queryUnfiltered` に当たる（`convert_unfiltered`）。

例: `SELECT order_id FROM raw.orders WHERE NOT is_cancelled` の文は、`SELECT order_id FROM
raw.orders` の文になる。 -/
def unfilteredStmt (r : QueryStmt) : QueryStmt := { r with scan := unfilteredScan r.scan }

/-- 意味: ビューの文の一覧の、どの文からも絞り込みを外したもの。 -/
def unfilteredStmtViews (views : List (String × QueryStmt)) : List (String × QueryStmt) :=
  views.map fun x => (x.1, unfilteredStmt x.2)

/-- **A resolved statement evaluated after the views it scans, each view evaluated as
written.** The statement side of `Old.Pipeline.readViews`: one part of the meaning of a
reader of views (`stmtWithViews`), not the whole of it.

意味: ビューの文を、書かれたとおりに先に評価してから、解決済みの文を評価したときの結果。`views` は、
その時点で定義されているビュー（名前と文）を、新しいものから順に並べたもの。文が走査するビューは、
その時点のデータベースで先に評価し（そのビューより前に定義されたビューを使ってよい）、その結果を、
ビューの名前のテーブル（出力の列だけを持ち、どのマスも値）として置いた上で、文を評価する。ビューの
評価が失敗すれば、文も失敗する。文が走査しないビューは評価しない。ビューを読む文の意味
（`stmtWithViews`）の一部であって、全部ではない。

例: ビュー `stg.open` があるとき、`SELECT … FROM stg.open` の文は、その時点の `raw.orders` から
`stg.open` の文の結果を求め、それを読む。 -/
def stmtReadViews (env : Env) :
    List (String × QueryStmt) → QueryStmt → Semantics (FullDb U) Table
  | [], r => r.sem env
  | (v, rv) :: earlier, r => fun db o =>
    if v ∈ scanTables r.scan then
      ∃ ov, stmtReadViews env earlier rv db ov ∧
        match ov with
        | .success t => stmtReadViews env earlier r (setFull db v t) o
        | .failure => o = .failure
        | .divergence => o = .divergence
    else stmtReadViews env earlier r db o

/-- **The meaning of a resolved statement read in the presence of views.** `views` lists
the statements of the views that exist at that moment, latest first. For a statement that
scans the latest view, the permitted outcomes are (A) the view is evaluated first (with
the views defined before it, with this same meaning), on the database of that moment, and
the statement is evaluated with the result under the name of the view — a failure of the
view is a failure of the statement —, and (B) in addition **failure**, whenever the
statement fails on the rows the view has when no filter is applied (the statement of the
view without its filter, read through the views before it without their filters). A view
the statement does not scan is not evaluated.

**This definition is the definition of `Old.Pipeline.withViews`, written again on resolved
statements, by construction**: the theorems that compare the two sides
(`translate_closure_sound`, `Translate.step_sound`) therefore check the conversion of
each statement and the bookkeeping of tables and columns, and do **not** check
independently that this is how the engine treats a reader of a view. That is a stated
trust boundary (`Flowtract.TrustBoundary`, "Tables and logical views").

意味: ビューがあるときの、解決済みの文の意味。`views` は、その時点で定義されているビュー（名前と
文）を、新しいものから順に並べたもの。文がいちばん新しいビューを走査するとき、許される結果は、
(A) そのビューを、その時点のデータベースで先に評価し（ビュー自身も、それより前のビューを、この同じ
意味で読む）、その結果を、ビューの名前のテーブル（出力の列だけを持ち、どのマスも値）として置いた上で、
文を評価した結果（ビューの評価が失敗すれば、文も失敗する）と、(B) それに加えて、絞り込みを適用
しないときにビューが持つ行（ビューの文から絞り込みを外し、それより前のビューも絞り込みを外して読んだ
結果）の上で文が失敗するなら、**失敗**。実行エンジンは、ビューの文を読む側に展開して 1 つの文として
実行し、式をどの順で評価してもよいので、読む側の式が、ビューの絞り込みで落ちる行の上で評価されて
失敗することがありうる。文が走査しないビューは評価しない。

この定義は、モデルの側の `Old.Pipeline.withViews` と同じ定義を、解決済みの文の上に書き直したものである
（作り方からして同じ）。したがって、2 つの側を比べる定理（`translate_closure_sound`、
`Translate.step_sound`）が確かめるのは、文 1 つずつの変換と、テーブル・列の受け渡しであり、
「実行エンジンが、ビューを読む文をこのように扱う」ことを独立に確かめてはいない（信頼境界）。

例: ビュー `stg.open`（`… WHERE keep`）があるとき、`SELECT ABS(amount) FROM stg.open` の文は、
その時点の `raw.orders` から `stg.open` の文の結果を求め、それを読む。`keep` が FALSE の行の
`amount` で `ABS` があふれるなら、失敗してもよい。 -/
def stmtWithViews (env : Env) :
    List (String × QueryStmt) → QueryStmt → Semantics (FullDb U) Table
  | [], r => r.sem env
  | (v, rv) :: earlier, r => fun db o =>
    if v ∈ scanTables r.scan then
      (∃ ov, stmtWithViews env earlier rv db ov ∧
        match ov with
        | .success t => stmtWithViews env earlier r (setFull db v t) o
        | .failure => o = .failure
        | .divergence => o = .divergence) ∨
      (o = .failure ∧ ∃ tu,
        stmtReadViews env (unfilteredStmtViews earlier) (unfilteredStmt rv) db (.success tu) ∧
          stmtWithViews env earlier r (setFull db v tu) .failure)
    else stmtWithViews env earlier r db o

/-- 意味: テーブルを作る文と論理ビューを作る文からなる閉包を、与えられた順に、宣言されたすべての
列を持つデータベースの上で実行した結果。テーブルを作る文は、その時点のデータベースで評価し
（それまでに定義されたビューは `stmtWithViews` で読む）、成功すれば、自分のノードの名前のテーブルを
結果に置き換える。失敗すれば全体が失敗する。論理ビューを作る文は何も評価せず、その文がビューの
一覧（`views`。新しいものから順）に加わるだけである。

例: ビュー `stg.open`、テーブル `mart.open_orders` の順の 2 つの文。1 つ目では何も評価されず、
2 つ目の文が `stg.open` を読むときに、`stg.open` の文が評価される。 -/
inductive RunClosureStmts (env : Env) :
    List (String × QueryStmt) → List (String × Stmt) → FullDb U → Outcome (FullDb U) → Prop
  | nil (views : List (String × QueryStmt)) (db : FullDb U) :
      RunClosureStmts env views [] db (.success db)
  | table {views : List (String × QueryStmt)} {n : String} {r : QueryStmt}
      {rest : List (String × Stmt)} {db : FullDb U} {t : Table} {o : Outcome (FullDb U)} :
      stmtWithViews env views r db (.success t) →
      RunClosureStmts env views rest (setFull db n t) o →
      RunClosureStmts env views ((n, .createTable r) :: rest) db o
  | tableFail {views : List (String × QueryStmt)} {n : String} {r : QueryStmt}
      {rest : List (String × Stmt)} {db : FullDb U} :
      stmtWithViews env views r db .failure →
      RunClosureStmts env views ((n, .createTable r) :: rest) db .failure
  | view {views : List (String × QueryStmt)} {n : String} {r : QueryStmt}
      {rest : List (String × Stmt)} {db : FullDb U} {o : Outcome (FullDb U)} :
      RunClosureStmts env ((n, r) :: views) rest db o →
      RunClosureStmts env views ((n, .createView r) :: rest) db o

/-- 意味: 対象 `target` が閉包の中の論理ビューであるとき、その文と、それより前に定義された
ビューの一覧（新しいものから順）。対象がテーブルであるか、閉包に無ければ「なし」。 -/
def viewStmt? : List (String × QueryStmt) → List (String × Stmt) → String →
    Option (List (String × QueryStmt) × QueryStmt)
  | _, [], _ => none
  | views, (n, .createTable _) :: rest, target =>
    if n = target then none else viewStmt? views rest target
  | views, (n, .createView r) :: rest, target =>
    if n = target then some (views, r) else viewStmt? ((n, r) :: views) rest target

/-- **The meaning of the statements of a closure of tables and views for a target.**
The target is a table (or no node): the statements are run in order (`RunClosureStmts`)
and the table of the target is taken from the database after the run, in the value
model. The target is a view and every statement creates a view: the evaluation of the
view's statement on the input database. The target is a view and a statement creates a
table: every outcome is permitted (no meaning is given; it would need the inputs at the
time of the run and the inputs at the time of the reference, `Old.Pipeline.closureSem`).

意味: テーブルと論理ビューを作る文の並びの、対象についての意味。対象がテーブルなら、文を順に
実行した後の、対象のテーブルの内容（値のモデルで取り出したもの）。対象が論理ビューで、どの文も
ビューを作る文なら、入力のデータベースでそのビューの文を評価した結果。対象が論理ビューで、
テーブルを作る文があるときは、意味を定めない（どの結果も許す）。

例: ビュー `stg.open`、テーブル `mart.open_orders` の順の文で、対象 `mart.open_orders` について、
入力 `raw.orders` から得られる `mart.open_orders` の内容。 -/
def closureStmtsSem (env : Env) (L : Layout) (stmts : List (String × Stmt)) (target : String) :
    Semantics (FullDb U) Table :=
  match viewStmt? [] stmts target with
  | none => fun db o =>
    ∃ o', RunClosureStmts env [] stmts db o' ∧ Old.Pipeline.output target (eraseOutcome L o') = o
  | some (views, r) =>
    if stmts.all (·.2.isView) then stmtWithViews env views r else fun _ _ => True

theorem stmtReadViews_cons (env : Env) (v : String) (rv : QueryStmt)
    (earlier : List (String × QueryStmt)) (r : QueryStmt) (db : FullDb U) (o : Outcome Table) :
    stmtReadViews env ((v, rv) :: earlier) r db o ↔
      if v ∈ scanTables r.scan then
        ∃ ov, stmtReadViews env earlier rv db ov ∧
          match ov with
          | .success t => stmtReadViews env earlier r (setFull db v t) o
          | .failure => o = .failure
          | .divergence => o = .divergence
      else stmtReadViews env earlier r db o := Iff.rfl

theorem stmtWithViews_cons (env : Env) (v : String) (rv : QueryStmt)
    (earlier : List (String × QueryStmt)) (r : QueryStmt) (db : FullDb U) (o : Outcome Table) :
    stmtWithViews env ((v, rv) :: earlier) r db o ↔
      if v ∈ scanTables r.scan then
        (∃ ov, stmtWithViews env earlier rv db ov ∧
          match ov with
          | .success t => stmtWithViews env earlier r (setFull db v t) o
          | .failure => o = .failure
          | .divergence => o = .divergence) ∨
        (o = .failure ∧ ∃ tu,
          stmtReadViews env (unfilteredStmtViews earlier) (unfilteredStmt rv) db (.success tu) ∧
            stmtWithViews env earlier r (setFull db v tu) .failure)
      else stmtWithViews env earlier r db o := Iff.rfl

/-- A resolved statement read through views never has the outcome "does not end". -/
theorem stmtWithViews_not_divergence (env : Env) : ∀ (views : List (String × QueryStmt))
    (r : QueryStmt) (db : FullDb U), ¬ stmtWithViews env views r db .divergence
  | [], r, db => stmt_not_divergence env r db
  | (v, rv) :: earlier, r, db => by
    rw [stmtWithViews_cons]
    split
    · rintro (⟨ov, h1, h2⟩ | ⟨hne, -⟩)
      · cases ov with
        | success t => exact stmtWithViews_not_divergence env earlier r _ h2
        | failure => cases h2
        | divergence => exact stmtWithViews_not_divergence env earlier rv db h1
      · cases hne
    · exact stmtWithViews_not_divergence env earlier r db

theorem runClosureStmts_table_iff (env : Env) (views : List (String × QueryStmt)) (n : String)
    (r : QueryStmt) (rest : List (String × Stmt)) (db : FullDb U) (o : Outcome (FullDb U)) :
    RunClosureStmts env views ((n, .createTable r) :: rest) db o ↔
      (∃ t, stmtWithViews env views r db (.success t) ∧
        RunClosureStmts env views rest (setFull db n t) o) ∨
      (o = .failure ∧ stmtWithViews env views r db .failure) := by
  constructor
  · intro h
    cases h with
    | table hs hr => exact Or.inl ⟨_, hs, hr⟩
    | tableFail hf => exact Or.inr ⟨rfl, hf⟩
  · rintro (⟨t, hs, hr⟩ | ⟨rfl, hf⟩)
    · exact .table hs hr
    · exact .tableFail hf

theorem runClosureStmts_view_iff (env : Env) (views : List (String × QueryStmt)) (n : String)
    (r : QueryStmt) (rest : List (String × Stmt)) (db : FullDb U) (o : Outcome (FullDb U)) :
    RunClosureStmts env views ((n, .createView r) :: rest) db o ↔
      RunClosureStmts env ((n, r) :: views) rest db o := by
  constructor
  · intro h
    cases h with
    | view hr => exact hr
  · exact fun h => .view h

/-! ### A translated closure of tables and views -/

/-- 意味: 変換した閉包の文の並び。論理ビューのノード（`Item.view`）は、ビューを作る文、それ以外は
テーブルを作る文。 -/
def closureStmts (items : List Item) : List (String × Stmt) :=
  items.map fun it => (it.name, if it.view then .createView it.stmt else .createTable it.stmt)

/-- 意味: 変換した閉包の、テーブルと論理ビューを区別したパイプラインの形式モデル。論理ビューの
ノードは、変換後のクエリを定義とするビュー、それ以外は、変換後のクエリによる全件置換のテーブル。 -/
def closureModel (items : List Item) : List (String × Old.Pipeline.ClosureNode Query) :=
  items.map fun it =>
    (it.name, if it.view then .view it.query else .table (Old.Pipeline.NodeProgram.table it.query))

/-- The view definitions of a list of items, on the two sides. -/
def viewStmts (vs : List Item) : List (String × QueryStmt) := vs.map fun v => (v.name, v.stmt)

def viewQueries (vs : List Item) : List (String × Query) := vs.map fun v => (v.name, v.query)

theorem viewStmts_cons (v : Item) (vs : List Item) :
    viewStmts (v :: vs) = (v.name, v.stmt) :: viewStmts vs := rfl

theorem viewQueries_cons (v : Item) (vs : List Item) :
    viewQueries (v :: vs) = (v.name, v.query) :: viewQueries vs := rfl

/-- A converted query reads exactly the table its statement scans. -/
theorem convert_scanTables {schemas : List Schema.Table} {r : QueryStmt} {q : Query}
    (h : GoogleSql.Resolved.convert schemas r = .ok q) : scanTables r.scan = [q.source] := by
  obtain ⟨output, scan⟩ := r
  simp only [GoogleSql.Resolved.convert] at h
  split at h
  · cases h
  · split at h
    · obtain ⟨t, _, _, _, ht, _, _, _, _, rfl⟩ := GoogleSql.Resolved.convertCore_ok h
      simp_all [scanTables]
    · obtain ⟨t, _, _, _, ht, _, _, _, _, rfl⟩ := GoogleSql.Resolved.convertCore_ok h
      simp_all [scanTables]
    · cases h

theorem find_of_mem {G : List Schema.Table} (hG : (G.map (·.table)).Nodup) {t : Schema.Table}
    (ht : t ∈ G) : G.find? (·.table == t.table) = some t := by
  induction G with
  | nil => cases ht
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hG
    rcases List.mem_cons.1 ht with rfl | hmem
    · simp
    · have hne : x.table ≠ t.table := fun h => hG.1 (h ▸ List.mem_map_of_mem hmem)
      simp [hne, ih hG.2 hmem]

/-! ### Statements and queries without their filter -/

theorem scanTables_unfiltered : ∀ s : GoogleSql.Resolved.Scan, scanTables (unfilteredScan s) = scanTables s
  | .table _ _ => rfl
  | .filter input _ => scanTables_unfiltered input
  | .project input _ _ => scanTables_unfiltered input

theorem convertCore_unfiltered {schemas : List Schema.Table}
    {output : List (String × GoogleSql.Resolved.ColId)} {name : String} {cols : List GoogleSql.Resolved.ScanCol}
    {pred : GoogleSql.Resolved.Expr} {out : List GoogleSql.Resolved.ColId}
    {comp : List (GoogleSql.Resolved.ColId × GoogleSql.Resolved.Expr)} {q : Query}
    (h : GoogleSql.Resolved.convertCore schemas output name cols pred out comp = .ok q) :
    GoogleSql.Resolved.convertCore schemas output name cols GoogleSql.Resolved.litTrue out comp =
      .ok (Old.Pipeline.queryUnfiltered q) := by
  simp only [GoogleSql.Resolved.convertCore] at h ⊢
  split at h
  · cases h
  · rename_i t ht
    split at h
    · cases h
    · rename_i sc hsc
      split at h
      · cases h
      · rename_i hfault
        split at h
        · rename_i f sel hf hsel
          cases h
          simp only [GoogleSql.Resolved.litTrue, GoogleSql.Resolved.Expr.toSql]
          rw [hsel]
          rfl
        · cases h
        · cases h

/-- **絞り込みを外した文を変換すると、変換後のクエリから絞り込みを外したものになる。**

変数:
* `schemas` — 変換のときに渡すテーブルの宣言
* `r` — 解決済みの文。例: `SELECT order_id FROM raw.orders WHERE NOT is_cancelled`
* `q` — `r` を変換したクエリ -/
theorem convert_unfiltered {schemas : List Schema.Table} {r : QueryStmt} {q : Query}
    (h : GoogleSql.Resolved.convert schemas r = .ok q) :
    GoogleSql.Resolved.convert schemas (unfilteredStmt r) = .ok (Old.Pipeline.queryUnfiltered q) := by
  obtain ⟨output, scan⟩ := r
  simp only [GoogleSql.Resolved.convert] at h
  split at h
  · cases h
  · rename_i hne
    split at h
    · have h' := convertCore_unfiltered h
      simpa [GoogleSql.Resolved.convert, unfilteredStmt, unfilteredScan, hne] using h'
    · have h' := convertCore_unfiltered h
      simpa [GoogleSql.Resolved.convert, unfilteredStmt, unfilteredScan, hne] using h'
    · cases h

theorem derivedColumns_unfiltered {r : QueryStmt} {cols : List DerivedColumn}
    (h : GoogleSql.Resolved.derivedColumns r = .ok cols) :
    GoogleSql.Resolved.derivedColumns (unfilteredStmt r) = .ok cols := by
  obtain ⟨output, scan⟩ := r
  simp only [GoogleSql.Resolved.derivedColumns] at h
  split at h
  · cases h
  · rename_i hne
    split at h
    · simpa [GoogleSql.Resolved.derivedColumns, unfilteredStmt, unfilteredScan, hne] using h
    · simpa [GoogleSql.Resolved.derivedColumns, unfilteredStmt, unfilteredScan, hne] using h
    · cases h

theorem typeQ_unfiltered {g : GoogleSql.Registry} {cat : Old.Pipeline.Catalog} {q : Query}
    (h : (Old.Pipeline.typeQ g cat q).isSome) :
    (Old.Pipeline.typeQ g cat (Old.Pipeline.queryUnfiltered q)).isSome := by
  have ht : Value.HasType (Value.bool true) .bool := Value.ofBool_hasType (some true)
  have hsrc : (Old.Pipeline.queryUnfiltered q).source = q.source := rfl
  unfold Old.Pipeline.typeQ at h ⊢
  rw [hsrc]
  cases hk : cat q.source with
  | none => simp [hk] at h
  | some k =>
    simp only [hk] at h ⊢
    by_cases hf : q.filter.typeOf g k = some .bool
    · simp only [hf, ↓reduceIte] at h
      simpa [Old.Pipeline.queryUnfiltered, GoogleSql.Expr.typeOf, ht, GoogleSql.Query.outSchema] using h
    · simp [hf] at h

/-- 意味: 変換したノードの、文とクエリの両方から絞り込みを外したもの（名前、渡したテーブル、導出した
列は同じ）。 -/
def Item.unfiltered (it : Item) : Item :=
  { it with stmt := unfilteredStmt it.stmt, query := Old.Pipeline.queryUnfiltered it.query }

theorem viewStmts_unfiltered (vs : List Item) :
    viewStmts (vs.map Item.unfiltered) = unfilteredStmtViews (viewStmts vs) := by
  simp [viewStmts, unfilteredStmtViews, Item.unfiltered]

theorem viewQueries_unfiltered (vs : List Item) :
    viewQueries (vs.map Item.unfiltered) =
      Old.Pipeline.unfilteredViews Old.Pipeline.queryUnfiltered (viewQueries vs) := by
  simp [viewQueries, Old.Pipeline.unfilteredViews, Item.unfiltered]

theorem names_unfiltered (vs : List Item) :
    (vs.map Item.unfiltered).map (·.name) = vs.map (·.name) := by
  simp [Item.unfiltered]

theorem tables_unfiltered (vs : List Item) :
    (vs.map Item.unfiltered).map Item.table = vs.map Item.table := by
  simp [Item.unfiltered, Item.table]

section Closure

variable {env : Env}

/-- What is known of one translated node with respect to the tables `G` of the whole
closure (the declared sources and the table of every node): it was converted against
tables of `G`, and its query is well typed in the catalog of `G`. -/
structure ItemOK (reg : GoogleSql.Registry) (G : List Schema.Table) (it : Item) : Prop where
  tables : ∀ t ∈ it.tables, t ∈ G
  conv : GoogleSql.Resolved.convert it.tables it.stmt = .ok it.query
  der : GoogleSql.Resolved.derivedColumns it.stmt = .ok it.columns
  typed : (Old.Pipeline.typeQ reg (catalogOf G) it.query).isSome
  own : it.table ∈ G

theorem ItemOK.unfiltered {reg : GoogleSql.Registry} {G : List Schema.Table} {it : Item}
    (h : ItemOK reg G it) : ItemOK reg G it.unfiltered :=
  ⟨h.tables, convert_unfiltered h.conv, derivedColumns_unfiltered h.der,
    typeQ_unfiltered h.typed, h.own⟩

/-- One node on a database in which every table it was converted against conforms: the
statement and the converted query allow the same outcomes, and a successful result has
rows of the derived columns. -/
theorem item_fact (hg : env.reg.Consistent) {G : List Schema.Table}
    (hG : (G.map (·.table)).Nodup) {it : Item} (h : ItemOK env.reg G it) (db : FullDb U)
    (hdb : FullConforms it.tables db) :
    (∀ o, it.stmt.sem env db o ↔ GoogleSql.srcSem env it.query (erase (layoutOf G) db) o) ∧
    ∀ t, it.stmt.sem env db (.success t) → ∀ r ∈ t, GoogleSql.ArgsTyped r (it.columns.map (·.type)) := by
  obtain ⟨hof, t₀, ht₀⟩ := convert_source h.conv
  have hname : t₀.table = it.query.source := by simpa using List.find?_some ht₀
  have hS : G.find? (·.table == it.query.source) = some t₀ := by
    have := find_of_mem hG (h.tables t₀ (List.mem_of_find?_eq_some ht₀))
    rwa [hname] at this
  have hagree : erase (layoutOf G) db it.query.source =
      erase (layoutOf it.tables) db it.query.source := by
    rw [GoogleSql.Resolved.erase_eq hS, GoogleSql.Resolved.erase_eq ht₀]
  have hiff : ∀ o, it.stmt.sem env db o ↔ GoogleSql.srcSem env it.query (erase (layoutOf G) db) o := by
    intro o
    rw [srcSem_congr env it.query hagree]
    exact GoogleSql.Resolved.convert_preserves env db h.conv hdb o
  have hcat : catalogOf G it.query.source = some t₀.modelSchema := by
    simp [catalogOf, hS]
  obtain ⟨os, hty⟩ := Option.isSome_iff_exists.1 h.typed
  have hout : it.query.outSchema env.reg t₀.modelSchema = some os := by
    unfold Old.Pipeline.typeQ at hty
    simp only [hcat] at hty
    by_cases hf : it.query.filter.typeOf env.reg t₀.modelSchema = some .bool
    · simpa [hf] using hty
    · simp [hf] at hty
  have hos : os = it.columns.map (·.type) :=
    (GoogleSql.Resolved.derived_types_eq h.conv h.der ht₀ hout).symm
  refine ⟨hiff, fun t hsem => ?_⟩
  have hsrc : GoogleSql.srcSem env it.query (erase (layoutOf it.tables) db) (.success t) :=
    (GoogleSql.Resolved.convert_preserves env db h.conv hdb _).1 hsem
  rw [← hos]
  exact srcSem_success_typed hg it.query hof t₀.modelSchema os hout _
    (fun rows hrows => GoogleSql.Resolved.erase_hasSchema ht₀ hdb hrows) t hsrc

/-- Writing the result of a node under its name: erasing commutes with it, and the
database conforms to the tables known so far together with the table of the node. -/
theorem set_fact {G : List Schema.Table} (hG : (G.map (·.table)).Nodup) {it : Item}
    (hown : it.table ∈ G) (db : FullDb U) (t : Table)
    (ht : ∀ r ∈ t, GoogleSql.ArgsTyped r (it.columns.map (·.type))) :
    erase (layoutOf G) (setFull db it.name t) =
        Old.Pipeline.setTable (erase (layoutOf G) db) it.name t ∧
      ∀ K : List Schema.Table, FullConforms K db → it.name ∉ K.map (·.table) →
        FullConforms (K ++ [it.table]) (setFull db it.name t) := by
  constructor
  · apply erase_setFull (layoutOf G) db it.name it.columns.length t
    · have hfind : G.find? (·.table == it.name) = some it.table := find_of_mem hG hown
      rw [GoogleSql.Resolved.layoutOf_find, hfind]
      simp only [Option.map_some, Item.table, internalTable_kept]
    · intro r hr
      simpa using argsTyped_length (ht r hr)
  · intro K hdb hname t' ht' rows hrows r hr
    rcases List.mem_append.1 ht' with hS' | hnew
    · have hne : t'.table ≠ it.name := fun h => hname (h ▸ List.mem_map_of_mem hS')
      simp only [setFull, hne, ite_false] at hrows
      exact hdb t' hS' rows hrows r hr
    · simp only [List.mem_singleton] at hnew
      subst hnew
      have htbl : it.table.table = it.name := rfl
      simp only [setFull, htbl, ite_true, Option.some.injEq] at hrows
      subst hrows
      simp only [fullRows, List.mem_map] at hr
      obtain ⟨r₀, hr₀, rfl⟩ := hr
      exact rowConforms_internal it.name it.columns r₀ (ht r₀ hr₀)

/-- Every table a node was converted against is a table that holds data at that moment
(`K`: a declared source or the table of a table node run before), or the table of a view
defined before (`vs`) that the statement of the node scans. -/
def ReadsOK (K : List Schema.Table) (vs : List Item) (it : Item) : Prop :=
  ∀ t ∈ it.tables, t ∈ K ∨ (t ∈ vs.map Item.table ∧ t.table ∈ scanTables it.stmt.scan)

/-- The views defined so far (latest first) are translated nodes, each reading tables of
`K` and views defined before it. -/
def ViewsOK (reg : GoogleSql.Registry) (G K : List Schema.Table) : List Item → Prop
  | [] => True
  | v :: earlier => ItemOK reg G v ∧ ReadsOK K earlier v ∧ ViewsOK reg G K earlier

theorem ViewsOK.mono {reg : GoogleSql.Registry} {G K K' : List Schema.Table} (h : ∀ t ∈ K, t ∈ K') :
    ∀ {vs : List Item}, ViewsOK reg G K vs → ViewsOK reg G K' vs
  | [], _ => trivial
  | _ :: _, ⟨h1, h2, h3⟩ =>
    ⟨h1, fun t ht => (h2 t ht).imp_left (h t), ViewsOK.mono h h3⟩

theorem ReadsOK.unfiltered {K : List Schema.Table} {vs : List Item} {it : Item}
    (h : ReadsOK K vs it) : ReadsOK K (vs.map Item.unfiltered) it.unfiltered := by
  intro t ht
  rw [tables_unfiltered]
  refine (h t ht).imp_right fun h' => ⟨h'.1, ?_⟩
  show t.table ∈ scanTables (unfilteredScan it.stmt.scan)
  rw [scanTables_unfiltered]
  exact h'.2

theorem ViewsOK.unfiltered {reg : GoogleSql.Registry} {G K : List Schema.Table} :
    ∀ {vs : List Item}, ViewsOK reg G K vs → ViewsOK reg G K (vs.map Item.unfiltered)
  | [], _ => trivial
  | _ :: _, ⟨h1, h2, h3⟩ => ⟨h1.unfiltered, h2.unfiltered, ViewsOK.unfiltered h3⟩

/-- **ビューを書かれたとおりに先に評価してから読む文と、同じように読むクエリは、同じ結果を許す**（`stmtWithViews` の (A) の部分だけの形）。** 変換したノード `a` を、それまでに
定義されたビュー `vs` のもとで評価するとき、解決済みの文の側（`stmtReadViews`）と、形式モデルの側
（`Old.Pipeline.readViews`）が許す結果は同じであり、成功した結果の行は、導出した列の型の値からなる。

変数:
* `vs` — それまでに定義されたビュー（新しいものから順）。例: `stg.open`
* `a` — 評価するノード。例: `mart.open_orders`
* `K` — その時点でデータを持つテーブルの宣言。例: `raw.orders` の宣言
* `db` — 宣言されたすべての列を持つ、その時点のデータベース -/
theorem read_fact (hg : env.reg.Consistent) {G : List Schema.Table}
    (hG : (G.map (·.table)).Nodup) : ∀ (vs : List Item) (a : Item) (K : List Schema.Table)
    (db : FullDb U), ItemOK env.reg G a → ReadsOK K vs a → ViewsOK env.reg G K vs →
    FullConforms K db → (∀ v ∈ vs, v.name ∉ K.map (·.table)) → (vs.map (·.name)).Nodup →
    (∀ o, stmtReadViews env (viewStmts vs) a.stmt db o ↔
      Old.Pipeline.readViews (GoogleSql.srcSem env) Old.Pipeline.queryReads (viewQueries vs) a.query
        (erase (layoutOf G) db) o) ∧
    ∀ t, stmtReadViews env (viewStmts vs) a.stmt db (.success t) →
      ∀ r ∈ t, GoogleSql.ArgsTyped r (a.columns.map (·.type))
  | [], a, K, db, ha, hr, _, hdb, _, _ => by
    have hconf : FullConforms a.tables db := fun t ht rows hrows r hr' =>
      hdb t ((hr t ht).resolve_right (by simp)) rows hrows r hr'
    exact item_fact hg hG ha db hconf
  | v :: earlier, a, K, db, ha, hr, hvs, hdb, hK, hnd => by
    obtain ⟨hv, hrv, hearlier⟩ := hvs
    have hnd' := List.nodup_cons.1 hnd
    have hK' : ∀ u ∈ earlier, u.name ∉ K.map (·.table) :=
      fun u hu => hK u (List.mem_cons_of_mem _ hu)
    have ihv := read_fact hg hG earlier v K db hv hrv hearlier hdb hK' hnd'.2
    have hscan : scanTables a.stmt.scan = [a.query.source] := convert_scanTables ha.conv
    by_cases hread : v.name ∈ scanTables a.stmt.scan
    · have hread' : v.name ∈ Old.Pipeline.queryReads a.query := by
        simpa [Old.Pipeline.queryReads, hscan] using hread
      have hvK : v.name ∉ K.map (·.table) := hK v List.mem_cons_self
      have hra : ReadsOK (K ++ [v.table]) earlier a := by
        intro t ht
        rcases hr t ht with hk | ⟨hmem, hsc⟩
        · exact Or.inl (List.mem_append_left _ hk)
        · rcases List.mem_cons.1 hmem with rfl | hmem'
          · exact Or.inl (by simp)
          · exact Or.inr ⟨hmem', hsc⟩
      have hnames : ∀ u ∈ earlier, u.name ∉ (K ++ [v.table]).map (·.table) := by
        intro u hu hmem
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
          List.mem_singleton] at hmem
        rcases hmem with hmem | hmem
        · exact hK' u hu hmem
        · exact hnd'.1 (List.mem_map.2 ⟨u, hu, hmem⟩)
      have iha := fun t (ht : stmtReadViews env (viewStmts earlier) v.stmt db (.success t)) =>
        read_fact hg hG earlier a (K ++ [v.table]) (setFull db v.name t) ha hra
          (hearlier.mono fun t ht => List.mem_append_left _ ht)
          ((set_fact hG hv.own db t (ihv.2 t ht)).2 K hdb hvK) hnames hnd'.2
      refine ⟨fun o => ?_, fun t ht => ?_⟩
      · rw [viewStmts_cons, viewQueries_cons, stmtReadViews_cons, Old.Pipeline.readViews_cons]
        simp only [hread, hread', ↓reduceIte]
        constructor
        · rintro ⟨ov, h1, h2⟩
          cases ov with
          | success t =>
            have hs := set_fact hG hv.own db t (ihv.2 t h1)
            refine ⟨.success t, (ihv.1 _).1 h1, ?_⟩
            show Old.Pipeline.readViews _ _ _ a.query
              (Old.Pipeline.setTable (erase (layoutOf G) db) v.name t) o
            rw [← hs.1]
            exact ((iha t h1).1 o).1 h2
          | failure => exact ⟨.failure, (ihv.1 _).1 h1, h2⟩
          | divergence => exact ⟨.divergence, (ihv.1 _).1 h1, h2⟩
        · rintro ⟨ov, h1, h2⟩
          cases ov with
          | success t =>
            have h1' := (ihv.1 _).2 h1
            have hs := set_fact hG hv.own db t (ihv.2 t h1')
            refine ⟨.success t, h1', ?_⟩
            have h2' : Old.Pipeline.readViews (GoogleSql.srcSem env) Old.Pipeline.queryReads
                (viewQueries earlier) a.query
                (Old.Pipeline.setTable (erase (layoutOf G) db) v.name t) o := h2
            rw [← hs.1] at h2'
            exact ((iha t h1').1 o).2 h2'
          | failure => exact ⟨.failure, (ihv.1 _).2 h1, h2⟩
          | divergence => exact ⟨.divergence, (ihv.1 _).2 h1, h2⟩
      · rw [viewStmts_cons, stmtReadViews_cons] at ht
        simp only [hread, ↓reduceIte] at ht
        obtain ⟨ov, h1, h2⟩ := ht
        cases ov with
        | success t' => exact (iha t' h1).2 t h2
        | failure => cases h2
        | divergence => cases h2
    · have hread' : v.name ∉ Old.Pipeline.queryReads a.query := by
        simpa [Old.Pipeline.queryReads, hscan] using hread
      have hra : ReadsOK K earlier a := by
        intro t ht
        rcases hr t ht with hk | ⟨hmem, hsc⟩
        · exact Or.inl hk
        · rcases List.mem_cons.1 hmem with rfl | hmem'
          · exact absurd hsc hread
          · exact Or.inr ⟨hmem', hsc⟩
      have iha := read_fact hg hG earlier a K db ha hra hearlier hdb hK' hnd'.2
      refine ⟨fun o => ?_, fun t ht => ?_⟩
      · rw [viewStmts_cons, viewQueries_cons, stmtReadViews_cons, Old.Pipeline.readViews_cons]
        simp only [hread, hread', ↓reduceIte]
        exact iha.1 o
      · rw [viewStmts_cons, stmtReadViews_cons] at ht
        simp only [hread, ↓reduceIte] at ht
        exact iha.2 t ht

/-- **ビューを読む文と、ビューを読むクエリは、同じ結果を許す。** 変換したノード `a` を、それまでに
定義されたビュー `vs` のもとで評価するとき、解決済みの文の側（`stmtWithViews`）と、形式モデルの側
（`Old.Pipeline.withViews`）が許す結果は同じであり、成功した結果の行は、導出した列の型の値からなる。
2 つの側は同じ形の定義なので（`stmtWithViews` の説明）、ここで確かめているのは、文 1 つずつの変換
（絞り込みを外した文の変換 `convert_unfiltered` を含む）と、テーブル・列の受け渡しである。

変数:
* `vs` — それまでに定義されたビュー（新しいものから順）。例: `stg.open`
* `a` — 評価するノード。例: `mart.open_orders`
* `K` — その時点でデータを持つテーブルの宣言。例: `raw.orders` の宣言
* `db` — 宣言されたすべての列を持つ、その時点のデータベース -/
theorem views_fact (hg : env.reg.Consistent) {G : List Schema.Table}
    (hG : (G.map (·.table)).Nodup) : ∀ (vs : List Item) (a : Item) (K : List Schema.Table)
    (db : FullDb U), ItemOK env.reg G a → ReadsOK K vs a → ViewsOK env.reg G K vs →
    FullConforms K db → (∀ v ∈ vs, v.name ∉ K.map (·.table)) → (vs.map (·.name)).Nodup →
    (∀ o, stmtWithViews env (viewStmts vs) a.stmt db o ↔
      Old.Pipeline.withViews (GoogleSql.srcSem env) Old.Pipeline.queryReads Old.Pipeline.queryUnfiltered
        (viewQueries vs) a.query (erase (layoutOf G) db) o) ∧
    ∀ t, stmtWithViews env (viewStmts vs) a.stmt db (.success t) →
      ∀ r ∈ t, GoogleSql.ArgsTyped r (a.columns.map (·.type))
  | [], a, K, db, ha, hr, _, hdb, _, _ => by
    have hconf : FullConforms a.tables db := fun t ht rows hrows r hr' =>
      hdb t ((hr t ht).resolve_right (by simp)) rows hrows r hr'
    exact item_fact hg hG ha db hconf
  | v :: earlier, a, K, db, ha, hr, hvs, hdb, hK, hnd => by
    obtain ⟨hv, hrv, hearlier⟩ := hvs
    have hnd' := List.nodup_cons.1 hnd
    have hK' : ∀ u ∈ earlier, u.name ∉ K.map (·.table) :=
      fun u hu => hK u (List.mem_cons_of_mem _ hu)
    have ihv := views_fact hg hG earlier v K db hv hrv hearlier hdb hK' hnd'.2
    have hscan : scanTables a.stmt.scan = [a.query.source] := convert_scanTables ha.conv
    by_cases hread : v.name ∈ scanTables a.stmt.scan
    · have hread' : v.name ∈ Old.Pipeline.queryReads a.query := by
        simpa [Old.Pipeline.queryReads, hscan] using hread
      have hvK : v.name ∉ K.map (·.table) := hK v List.mem_cons_self
      have hra : ReadsOK (K ++ [v.table]) earlier a := by
        intro t ht
        rcases hr t ht with hk | ⟨hmem, hsc⟩
        · exact Or.inl (List.mem_append_left _ hk)
        · rcases List.mem_cons.1 hmem with rfl | hmem'
          · exact Or.inl (by simp)
          · exact Or.inr ⟨hmem', hsc⟩
      have hnames : ∀ u ∈ earlier, u.name ∉ (K ++ [v.table]).map (·.table) := by
        intro u hu hmem
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
          List.mem_singleton] at hmem
        rcases hmem with hmem | hmem
        · exact hK' u hu hmem
        · exact hnd'.1 (List.mem_map.2 ⟨u, hu, hmem⟩)
      have iha := fun t (ht : ∀ r ∈ t, GoogleSql.ArgsTyped r (v.columns.map (·.type))) =>
        views_fact hg hG earlier a (K ++ [v.table]) (setFull db v.name t) ha hra
          (hearlier.mono fun t ht => List.mem_append_left _ ht)
          ((set_fact hG hv.own db t ht).2 K hdb hvK) hnames hnd'.2
      -- the view without its filter, read through the earlier views without their filters
      have hKu : ∀ u ∈ earlier.map Item.unfiltered, u.name ∉ K.map (·.table) := by
        intro u hu
        obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.1 hu
        exact hK' u₀ hu₀
      have hu := read_fact hg hG (earlier.map Item.unfiltered) v.unfiltered K db hv.unfiltered
        hrv.unfiltered hearlier.unfiltered hdb hKu (by rw [names_unfiltered]; exact hnd'.2)
      rw [viewStmts_unfiltered, viewQueries_unfiltered] at hu
      have hu1 : ∀ o, stmtReadViews env (unfilteredStmtViews (viewStmts earlier))
          (unfilteredStmt v.stmt) db o ↔
          Old.Pipeline.readViews (GoogleSql.srcSem env) Old.Pipeline.queryReads
            (Old.Pipeline.unfilteredViews Old.Pipeline.queryUnfiltered (viewQueries earlier))
            (Old.Pipeline.queryUnfiltered v.query) (erase (layoutOf G) db) o := hu.1
      have hu2 : ∀ t, stmtReadViews env (unfilteredStmtViews (viewStmts earlier))
          (unfilteredStmt v.stmt) db (.success t) →
          ∀ r ∈ t, GoogleSql.ArgsTyped r (v.columns.map (·.type)) := hu.2
      refine ⟨fun o => ?_, fun t ht => ?_⟩
      · rw [viewStmts_cons, viewQueries_cons, stmtWithViews_cons, Old.Pipeline.withViews_cons]
        simp only [hread, hread', ↓reduceIte]
        constructor
        · rintro (⟨ov, h1, h2⟩ | ⟨rfl, tu, h1, h2⟩)
          · left
            cases ov with
            | success t =>
              have hs := set_fact hG hv.own db t (ihv.2 t h1)
              refine ⟨.success t, (ihv.1 _).1 h1, ?_⟩
              show Old.Pipeline.withViews _ _ _ _ a.query
                (Old.Pipeline.setTable (erase (layoutOf G) db) v.name t) o
              rw [← hs.1]
              exact ((iha t (ihv.2 t h1)).1 o).1 h2
            | failure => exact ⟨.failure, (ihv.1 _).1 h1, h2⟩
            | divergence => exact ⟨.divergence, (ihv.1 _).1 h1, h2⟩
          · right
            have hs := set_fact hG hv.own db tu (hu2 tu h1)
            refine ⟨rfl, tu, (hu1 _).1 h1, ?_⟩
            rw [← hs.1]
            exact ((iha tu (hu2 tu h1)).1 _).1 h2
        · rintro (⟨ov, h1, h2⟩ | ⟨rfl, tu, h1, h2⟩)
          · left
            cases ov with
            | success t =>
              have h1' := (ihv.1 _).2 h1
              have hs := set_fact hG hv.own db t (ihv.2 t h1')
              refine ⟨.success t, h1', ?_⟩
              have h2' : Old.Pipeline.withViews (GoogleSql.srcSem env) Old.Pipeline.queryReads
                  Old.Pipeline.queryUnfiltered (viewQueries earlier) a.query
                  (Old.Pipeline.setTable (erase (layoutOf G) db) v.name t) o := h2
              rw [← hs.1] at h2'
              exact ((iha t (ihv.2 t h1')).1 o).2 h2'
            | failure => exact ⟨.failure, (ihv.1 _).2 h1, h2⟩
            | divergence => exact ⟨.divergence, (ihv.1 _).2 h1, h2⟩
          · right
            have h1' := (hu1 _).2 h1
            have hs := set_fact hG hv.own db tu (hu2 tu h1')
            refine ⟨rfl, tu, h1', ?_⟩
            rw [← hs.1] at h2
            exact ((iha tu (hu2 tu h1')).1 _).2 h2
      · rw [viewStmts_cons, stmtWithViews_cons] at ht
        simp only [hread, ↓reduceIte] at ht
        rcases ht with ⟨ov, h1, h2⟩ | ⟨hne, -⟩
        · cases ov with
          | success t' => exact (iha t' (ihv.2 t' h1)).2 t h2
          | failure => cases h2
          | divergence => cases h2
        · cases hne
    · have hread' : v.name ∉ Old.Pipeline.queryReads a.query := by
        simpa [Old.Pipeline.queryReads, hscan] using hread
      have hra : ReadsOK K earlier a := by
        intro t ht
        rcases hr t ht with hk | ⟨hmem, hsc⟩
        · exact Or.inl hk
        · rcases List.mem_cons.1 hmem with rfl | hmem'
          · exact absurd hsc hread
          · exact Or.inr ⟨hmem', hsc⟩
      have iha := views_fact hg hG earlier a K db ha hra hearlier hdb hK' hnd'.2
      refine ⟨fun o => ?_, fun t ht => ?_⟩
      · rw [viewStmts_cons, viewQueries_cons, stmtWithViews_cons, Old.Pipeline.withViews_cons]
        simp only [hread, hread', ↓reduceIte]
        exact iha.1 o
      · rw [viewStmts_cons, stmtWithViews_cons] at ht
        simp only [hread, ↓reduceIte] at ht
        exact iha.2 t ht

/-- The nodes still to run are translated nodes; each reads tables that hold data at its
moment and views defined before it. `K` grows by the table of a table node, `vs` by a
view node. -/
def RestOK (reg : GoogleSql.Registry) (G : List Schema.Table) :
    List Schema.Table → List Item → List Item → Prop
  | _, _, [] => True
  | K, vs, it :: rest =>
    ItemOK reg G it ∧ ReadsOK K vs it ∧
      (it.view = true → RestOK reg G K (it :: vs) rest) ∧
      (it.view = false → RestOK reg G (K ++ [it.table]) vs rest)

theorem closureStmts_cons_view {it : Item} (rest : List Item) (h : it.view = true) :
    closureStmts (it :: rest) = (it.name, .createView it.stmt) :: closureStmts rest := by
  simp [closureStmts, h]

theorem closureStmts_cons_table {it : Item} (rest : List Item) (h : it.view = false) :
    closureStmts (it :: rest) = (it.name, .createTable it.stmt) :: closureStmts rest := by
  simp [closureStmts, h]

theorem closureModel_cons_view {it : Item} (rest : List Item) (h : it.view = true) :
    closureModel (it :: rest) = (it.name, .view it.query) :: closureModel rest := by
  simp [closureModel, h]

theorem closureModel_cons_table {it : Item} (rest : List Item) (h : it.view = false) :
    closureModel (it :: rest) =
      (it.name, .table (Old.Pipeline.NodeProgram.table it.query)) :: closureModel rest := by
  simp [closureModel, h]

/-- **テーブルと論理ビューからなる変換した閉包の、文の実行とモデルの実行は、1 段ずつ対応する。**
文の並びの実行（`RunClosureStmts`）の結果を値のモデルに直したものは、モデルでの実行
（`Old.Pipeline.RunClosure`）の結果であり、逆に、モデルでの実行の結果はどれも、文の並びの実行のある
結果を値のモデルに直したものである。

変数:
* `rest` — これから実行するノード（依存の順）。例: ビュー `stg.open` とテーブル `mart.open_orders`
* `vs` — それまでに定義されたビュー（新しいものから順）
* `K` — その時点でデータを持つテーブルの宣言。例: `raw.orders` の宣言
* `db` — 宣言されたすべての列を持つ、その時点のデータベース -/
theorem run_closure (hg : env.reg.Consistent) {G : List Schema.Table}
    (hG : (G.map (·.table)).Nodup) : ∀ (rest vs : List Item) (K : List Schema.Table)
    (db : FullDb U), RestOK env.reg G K vs rest → ViewsOK env.reg G K vs → FullConforms K db →
    (∀ v ∈ vs, v.name ∉ K.map (·.table)) → (∀ x ∈ rest, x.name ∉ K.map (·.table)) →
    (vs.map (·.name) ++ rest.map (·.name)).Nodup →
    (∀ o', RunClosureStmts env (viewStmts vs) (closureStmts rest) db o' →
      Old.Pipeline.RunClosure (GoogleSql.srcSem env) Old.Pipeline.queryReads Old.Pipeline.queryUnfiltered (viewQueries vs)
        (closureModel rest) (erase (layoutOf G) db) (eraseOutcome (layoutOf G) o')) ∧
    (∀ O, Old.Pipeline.RunClosure (GoogleSql.srcSem env) Old.Pipeline.queryReads Old.Pipeline.queryUnfiltered (viewQueries vs)
        (closureModel rest) (erase (layoutOf G) db) O →
      ∃ o', RunClosureStmts env (viewStmts vs) (closureStmts rest) db o' ∧
        eraseOutcome (layoutOf G) o' = O)
  | [], vs, K, db, _, _, _, _, _, _ => by
    constructor
    · intro o' h
      cases h
      exact .nil _ _
    · intro O h
      cases h
      exact ⟨.success db, .nil _ db, rfl⟩
  | it :: rest, vs, K, db, hrest, hvs, hdb, hA, hC, hB => by
    obtain ⟨hit, hreads, hv, ht⟩ := hrest
    have hB' : it.name ∉ vs.map (·.name) ++ rest.map (·.name) ∧
        (vs.map (·.name) ++ rest.map (·.name)).Nodup :=
      List.nodup_cons.1 (List.perm_middle.nodup_iff.1 hB)
    have hitK : it.name ∉ K.map (·.table) := hC it List.mem_cons_self
    have hC' : ∀ x ∈ rest, x.name ∉ K.map (·.table) :=
      fun x hx => hC x (List.mem_cons_of_mem _ hx)
    cases hview : it.view with
    | true =>
      have hA' : ∀ v ∈ it :: vs, v.name ∉ K.map (·.table) := by
        intro v hv'
        rcases List.mem_cons.1 hv' with rfl | hv'
        · exact hitK
        · exact hA v hv'
      have ih := run_closure hg hG rest (it :: vs) K db (hv hview) ⟨hit, hreads, hvs⟩ hdb hA' hC'
        (List.perm_middle.nodup_iff.1 hB)
      rw [viewStmts_cons, viewQueries_cons] at ih
      constructor
      · intro o' h
        rw [closureStmts_cons_view rest hview, runClosureStmts_view_iff] at h
        rw [closureModel_cons_view rest hview, Old.Pipeline.runClosure_view_iff]
        exact ih.1 o' h
      · intro O h
        rw [closureModel_cons_view rest hview, Old.Pipeline.runClosure_view_iff] at h
        obtain ⟨o', h', ho'⟩ := ih.2 O h
        exact ⟨o', by rw [closureStmts_cons_view rest hview, runClosureStmts_view_iff]; exact h',
          ho'⟩
    | false =>
      have hvsnd : (vs.map (·.name)).Nodup := (List.nodup_append.1 hB'.2).1
      have fact := views_fact hg hG vs it K db hit hreads hvs hdb hA hvsnd
      have hmemK : ∀ x : String, x ∈ (K ++ [it.table]).map (·.table) →
          x ∈ K.map (·.table) ∨ x = it.name := by
        intro x hx
        simpa [Item.table, internalTable] using hx
      have hA' : ∀ v ∈ vs, v.name ∉ (K ++ [it.table]).map (·.table) := by
        intro v hv' hmem
        rcases hmemK _ hmem with hmem | hmem
        · exact hA v hv' hmem
        · exact hB'.1 (List.mem_append_left _ (List.mem_map.2 ⟨v, hv', hmem⟩))
      have hC'' : ∀ x ∈ rest, x.name ∉ (K ++ [it.table]).map (·.table) := by
        intro x hx hmem
        rcases hmemK _ hmem with hmem | hmem
        · exact hC' x hx hmem
        · exact hB'.1 (List.mem_append_right _ (List.mem_map.2 ⟨x, hx, hmem⟩))
      have hset := fun t (hsem : stmtWithViews env (viewStmts vs) it.stmt db (.success t)) =>
        set_fact hG hit.own db t (fact.2 t hsem)
      have ih := fun t (hsem : stmtWithViews env (viewStmts vs) it.stmt db (.success t)) =>
        run_closure hg hG rest vs (K ++ [it.table]) (setFull db it.name t) (ht hview)
          (hvs.mono fun t ht => List.mem_append_left _ ht) ((hset t hsem).2 K hdb hitK) hA' hC''
          hB'.2
      constructor
      · intro o' h
        rw [closureStmts_cons_table rest hview, runClosureStmts_table_iff] at h
        rw [closureModel_cons_table rest hview, Old.Pipeline.runClosure_table_iff]
        rcases h with ⟨t, hsem, hrun⟩ | ⟨rfl, hf⟩
        · refine Or.inl ⟨t, (fact.1 _).1 hsem, ?_⟩
          rw [← (hset t hsem).1]
          exact (ih t hsem).1 o' hrun
        · exact Or.inr (Or.inl ⟨rfl, (fact.1 _).1 hf⟩)
      · intro O h
        rw [closureModel_cons_table rest hview, Old.Pipeline.runClosure_table_iff] at h
        rcases h with ⟨t, hsem, hrun⟩ | ⟨rfl, hf⟩ | ⟨rfl, hd⟩
        · have hsem' : stmtWithViews env (viewStmts vs) it.stmt db (.success t) :=
            (fact.1 _).2 hsem
          rw [← (hset t hsem').1] at hrun
          obtain ⟨o', hrun', ho'⟩ := (ih t hsem').2 O hrun
          exact ⟨o', by rw [closureStmts_cons_table rest hview]; exact .table hsem' hrun', ho'⟩
        · exact ⟨.failure,
            by rw [closureStmts_cons_table rest hview]; exact .tableFail ((fact.1 _).2 hf), rfl⟩
        · exact absurd ((fact.1 _).2 hd) (stmtWithViews_not_divergence env _ _ db)

/-- The premises of the closure theorem give `RestOK`: a list translated in order
(`Translated`), whose nodes scan every table they were converted against, typed as a
whole. `S` is the list of declarations in the order of the nodes; each of its tables
holds data (`K`) or is the table of a view (`vs`). -/
theorem restOK_of_translated {G : List Schema.Table} (hG : (G.map (·.table)).Nodup) :
    ∀ (rest : List Item) (S K : List Schema.Table) (vs : List Item), Translated S rest →
    (∀ it ∈ rest, ∀ t ∈ it.tables, t.table ∈ scanTables it.stmt.scan) →
    (Old.Pipeline.typeDag env.reg (catalogOf S) (model rest)).isSome →
    (∀ t ∈ S ++ rest.map Item.table, t ∈ G) → (∀ t ∈ S, t ∈ K ∨ t ∈ vs.map Item.table) →
    (S.map (·.table) ++ rest.map (·.name)).Nodup → RestOK env.reg G K vs rest
  | [], _, _, _, _, _, _, _, _, _ => trivial
  | it :: rest, S, K, vs, htr, hreads, hty, hsub, hS, hnd => by
    obtain ⟨htab, hconv, hder, hrest⟩ := htr
    have hname : it.name ∉ S.map (·.table) := by
      intro hmem
      exact (List.nodup_append.1 hnd).2.2 _ hmem _ (by simp) rfl
    obtain ⟨os, hq, htyRest⟩ : ∃ os, Old.Pipeline.typeQ env.reg (catalogOf S) it.query = some os ∧
        (Old.Pipeline.typeDag env.reg ((catalogOf S).set it.name os) (model rest)).isSome := by
      simp only [model, List.map_cons, Old.Pipeline.typeDag, Old.Pipeline.NodeProgram.table] at hty
      cases hq : Old.Pipeline.typeQ env.reg (catalogOf S) it.query with
      | none => simp [hq] at hty
      | some os => exact ⟨os, rfl, by simpa [hq, model, Old.Pipeline.NodeProgram.table] using hty⟩
    obtain ⟨-, t₀, ht₀⟩ := convert_source hconv
    have hnm : t₀.table = it.query.source := by simpa using List.find?_some ht₀
    have hS₀ : S.find? (·.table == it.query.source) = some t₀ := by
      have := htab t₀ (List.mem_of_find?_eq_some ht₀)
      rwa [hnm] at this
    have hG₀ : G.find? (·.table == it.query.source) = some t₀ := by
      have := find_of_mem hG
        (hsub t₀ (List.mem_append_left _ (List.mem_of_find?_eq_some hS₀)))
      rwa [hnm] at this
    have hcatS : catalogOf S it.query.source = some t₀.modelSchema := by simp [catalogOf, hS₀]
    have hcatG : catalogOf G it.query.source = some t₀.modelSchema := by simp [catalogOf, hG₀]
    have hqG : Old.Pipeline.typeQ env.reg (catalogOf G) it.query = some os := by
      unfold Old.Pipeline.typeQ at hq ⊢
      rw [hcatG]
      rw [hcatS] at hq
      exact hq
    have hout : it.query.outSchema env.reg t₀.modelSchema = some os := by
      unfold Old.Pipeline.typeQ at hq
      simp only [hcatS] at hq
      by_cases hf : it.query.filter.typeOf env.reg t₀.modelSchema = some .bool
      · simpa [hf] using hq
      · simp [hf] at hq
    have hos : os = it.columns.map (·.type) :=
      (GoogleSql.Resolved.derived_types_eq hconv hder ht₀ hout).symm
    have hok : ItemOK env.reg G it :=
      ⟨fun t ht => hsub t (List.mem_append_left _ (List.mem_of_find?_eq_some (htab t ht))),
        hconv, hder, by simp [hqG], hsub _ (by simp)⟩
    have hrd : ReadsOK K vs it := fun t ht =>
      (hS t (List.mem_of_find?_eq_some (htab t ht))).imp_right
        fun h => ⟨h, hreads it List.mem_cons_self t ht⟩
    have hreads' : ∀ x ∈ rest, ∀ t ∈ x.tables, t.table ∈ scanTables x.stmt.scan :=
      fun x hx => hreads x (List.mem_cons_of_mem _ hx)
    have htyRest' : (Old.Pipeline.typeDag env.reg (catalogOf (S ++ [it.table])) (model rest)).isSome := by
      rw [catalogOf_append S it hname, ← hos]
      exact htyRest
    have hsub' : ∀ t ∈ (S ++ [it.table]) ++ rest.map Item.table, t ∈ G := by
      intro t ht
      apply hsub
      simpa [List.append_assoc] using ht
    have hnd' : ((S ++ [it.table]).map (·.table) ++ rest.map (·.name)).Nodup := by
      simpa [Item.table, internalTable, List.append_assoc] using hnd
    refine ⟨hok, hrd, fun _ => ?_, fun _ => ?_⟩
    · refine restOK_of_translated hG rest (S ++ [it.table]) K (it :: vs) hrest hreads' htyRest'
        hsub' (fun t ht => ?_) hnd'
      rcases List.mem_append.1 ht with ht | ht
      · exact (hS t ht).imp_right fun h => List.mem_cons_of_mem _ h
      · exact Or.inr (by simp at ht; simp [ht])
    · refine restOK_of_translated hG rest (S ++ [it.table]) (K ++ [it.table]) vs hrest hreads'
        htyRest' hsub' (fun t ht => ?_) hnd'
      rcases List.mem_append.1 ht with ht | ht
      · exact (hS t ht).imp_left fun h => List.mem_append_left _ h
      · exact Or.inl (List.mem_append_right _ ht)

/-- The target as a view among the items: the views defined before it (latest first) and
the item, if the target is a view of the list. -/
def viewItem? : List Item → List Item → String → Option (List Item × Item)
  | _, [], _ => none
  | vs, it :: rest, target =>
    if it.view then
      if it.name = target then some (vs, it) else viewItem? (it :: vs) rest target
    else
      if it.name = target then none else viewItem? vs rest target

theorem viewStmt?_items (target : String) : ∀ (items vs : List Item),
    viewStmt? (viewStmts vs) (closureStmts items) target =
      (viewItem? vs items target).map fun p => (viewStmts p.1, p.2.stmt)
  | [], _ => rfl
  | it :: rest, vs => by
    cases hview : it.view with
    | true =>
      rw [closureStmts_cons_view rest hview]
      simp only [viewStmt?, viewItem?, hview, ↓reduceIte]
      split
      · rfl
      · exact viewStmt?_items target rest (it :: vs)
    | false =>
      rw [closureStmts_cons_table rest hview]
      simp only [viewStmt?, viewItem?, hview, Bool.false_eq_true, ↓reduceIte]
      split
      · rfl
      · exact viewStmt?_items target rest vs

theorem viewTarget?_items (target : String) : ∀ (items vs : List Item),
    Old.Pipeline.viewTarget? (viewQueries vs) (closureModel items) target =
      (viewItem? vs items target).map fun p => (viewQueries p.1, p.2.query)
  | [], _ => rfl
  | it :: rest, vs => by
    cases hview : it.view with
    | true =>
      rw [closureModel_cons_view rest hview]
      simp only [Old.Pipeline.viewTarget?, viewItem?, hview, ↓reduceIte]
      split
      · rfl
      · exact viewTarget?_items target rest (it :: vs)
    | false =>
      rw [closureModel_cons_table rest hview]
      simp only [Old.Pipeline.viewTarget?, viewItem?, hview, Bool.false_eq_true, ↓reduceIte]
      split
      · rfl
      · exact viewTarget?_items target rest vs

theorem closureStmts_allViews : ∀ items : List Item,
    (closureStmts items).all (·.2.isView) = items.all (·.view)
  | [] => rfl
  | it :: rest => by
    cases hview : it.view with
    | true =>
      rw [closureStmts_cons_view rest hview, List.all_cons, closureStmts_allViews rest,
        List.all_cons, hview]
      rfl
    | false =>
      rw [closureStmts_cons_table rest hview]
      simp [Stmt.isView, hview]

theorem closureModel_allViews : ∀ items : List Item,
    (closureModel items).all (·.2.isView) = items.all (·.view)
  | [] => rfl
  | it :: rest => by
    cases hview : it.view with
    | true =>
      rw [closureModel_cons_view rest hview, List.all_cons, closureModel_allViews rest,
        List.all_cons, hview]
      rfl
    | false =>
      rw [closureModel_cons_table rest hview]
      simp [Old.Pipeline.ClosureNode.isView, hview]

/-- A view target in a list of views only: it is a translated node that reads tables of
`K` and the views before it. -/
theorem viewItem_fact {G K : List Schema.Table} (target : String) (vs' : List Item) (it' : Item) :
    ∀ (rest vs : List Item), viewItem? vs rest target = some (vs', it') →
    RestOK env.reg G K vs rest → ViewsOK env.reg G K vs → (∀ x ∈ rest, x.view = true) →
    (∀ v ∈ vs, v.name ∉ K.map (·.table)) → (∀ x ∈ rest, x.name ∉ K.map (·.table)) →
    (vs.map (·.name) ++ rest.map (·.name)).Nodup →
    ItemOK env.reg G it' ∧ ReadsOK K vs' it' ∧ ViewsOK env.reg G K vs' ∧
      (∀ v ∈ vs', v.name ∉ K.map (·.table)) ∧ (vs'.map (·.name)).Nodup
  | [], _, h, _, _, _, _, _, _ => by cases h
  | it :: rest, vs, h, hrest, hvs, hall, hA, hC, hB => by
    obtain ⟨hit, hreads, hv, -⟩ := hrest
    have hview : it.view = true := hall it List.mem_cons_self
    simp only [viewItem?, hview, ↓reduceIte] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hit, hreads, hvs, hA, (List.nodup_append.1 hB).1⟩
    · refine viewItem_fact target vs' it' rest (it :: vs) h (hv hview) ⟨hit, hreads, hvs⟩
        (fun x hx => hall x (List.mem_cons_of_mem _ hx)) ?_
        (fun x hx => hC x (List.mem_cons_of_mem _ hx)) (List.perm_middle.nodup_iff.1 hB)
      intro v hv'
      rcases List.mem_cons.1 hv' with rfl | hv'
      · exact hC _ List.mem_cons_self
      · exact hA v hv'

theorem closureModel_program (items : List Item) :
    (closureModel items).map (fun x => (x.1, x.2.program)) = model items := by
  induction items with
  | nil => rfl
  | cons it rest ih =>
    cases hview : it.view with
    | true =>
      rw [closureModel_cons_view rest hview, List.map_cons, ih]
      rfl
    | false =>
      rw [closureModel_cons_table rest hview, List.map_cons, ih]
      rfl

/-- 題名: 登録簿が整合し、名前が重複せず、変換に通り、各ノードが読むとしたテーブルを文が走査し、型の付くテーブルと論理ビューの閉包では、宣言に合う入力で、解決済みの文の意味と形式モデルは対象に同じ結果を許す

**テーブルと論理ビューを区別した、変換した依存閉包の全体の意味は、解決済みの文（テーブルを作る
文と、論理ビューを作る文）の意味と同じである（下の前提のもとで）。** 対象のテーブルまたはビューに
ついて、文の側の意味（`closureStmtsSem`: テーブルを作る文は実行のときに評価し、論理ビューを作る文は
何も評価せず、ビューを読む文がその時点で評価する）と、形式モデルの側の意味
（`Old.Pipeline.closureSem`。値のモデルに直したデータベースの上）が許す結果は、成功・失敗・終わらないの
どれについても同じである。対象がテーブルのときは、実行後の対象のテーブルの内容について、対象が
論理ビューで閉包がビューだけのときは、入力のデータベースでのそのビューの評価について述べる。対象が
論理ビューで閉包にテーブルがあるときは、どちらの側も意味を定めておらず（どの結果も許す）、この
定理は何も述べない（`Old.Pipeline.targetSupported` が false の場合）。

前提（この定理は確かめない。仮定として受け取る）:

* `hg` — 関数レジストリが整合している。
* `hnd` — 入力のテーブルの名前とノードの名前が、どれも互いに異なる。
* `htr` — ノードが、入力のテーブルの宣言と、それより前のノード（テーブルもビューも）の導出した列の
  もとで、順に変換されたものである（`Translated`）。
* `hreads` — どのノードの文も、変換のときに渡されたテーブルを、すべて走査している（走査しない
  ビューが渡されていない）。
* `hty` — モデルの全体が、入力のテーブルの値のモデルのスキーマのもとで型付けできる。
* `hdb` — 入力のデータベースが、入力のテーブルの宣言に合っている（外部の前提の、モデルの中での形）。

述べていないこと: 増分更新のノード。文の実行（`RunClosureStmts`、`stmtWithViews`）が、枠組みと
BigQuery の実際の実行であること（信頼境界）。文の側でのビューの扱い（`stmtWithViews`）は、モデルの
側（`Old.Pipeline.withViews`）と同じ定義を文の上に書き直したものなので、この定理は、ビューを読む文の
扱いそのものを独立には確かめていない（確かめているのは、文 1 つずつの変換と、テーブル・列の
受け渡しである）。

変数:
* `env` — 実行環境。例: 中核の関数のレジストリと、ある実行時の文脈
* `sources` — 入力のテーブルの宣言。例: `raw.orders` の 6 列の宣言
* `items` — 変換したノードの並び（依存の順）。例: ビュー `stg.open` とテーブル `mart.open_orders`
* `target` — 対象のテーブルまたはビューの名前。例: `mart.open_orders`
* `db` — 宣言されたすべての列を持つ入力データベース。例: `raw.orders` に 6 列の行が 3 つ
* `o` — 対象についての結果。例: 2 行のテーブルを返して成功した -/
theorem translate_closure_sound (hg : env.reg.Consistent) (sources : List Schema.Table)
    (items : List Item) (target : String)
    (hnd : (sources.map (·.table) ++ items.map (·.name)).Nodup)
    (htr : Translated sources items)
    (hreads : ∀ it ∈ items, ∀ t ∈ it.tables, t.table ∈ scanTables it.stmt.scan)
    (hty : (Old.Pipeline.typeClosure env.reg (catalogOf sources) (closureModel items)).isSome)
    (db : FullDb U) (hdb : FullConforms sources db) (o : Outcome Table) :
    closureStmtsSem env (layoutOf (schemasAfter sources items)) (closureStmts items) target db o ↔
      Old.Pipeline.closureSem (GoogleSql.srcSem env) Old.Pipeline.queryReads Old.Pipeline.queryUnfiltered (closureModel items) target
        (erase (layoutOf (schemasAfter sources items)) db) o := by
  have hG : ((schemasAfter sources items).map (·.table)).Nodup := by
    have : (items.map Item.table).map (·.table) = items.map (·.name) := by
      simp [Item.table, internalTable]
    simpa [schemasAfter, this] using hnd
  have hty' : (Old.Pipeline.typeDag env.reg (catalogOf sources) (model items)).isSome := by
    simpa [Old.Pipeline.typeClosure, closureModel_program] using hty
  have hrest : RestOK env.reg (schemasAfter sources items) sources [] items :=
    restOK_of_translated hG items sources sources [] htr hreads hty' (fun t ht => ht)
      (fun t ht => Or.inl ht) hnd
  have hC : ∀ x ∈ items, x.name ∉ sources.map (·.table) := by
    intro x hx hmem
    exact (List.nodup_append.1 hnd).2.2 _ hmem _ (List.mem_map.2 ⟨x, hx, rfl⟩) rfl
  have hB : (([] : List Item).map (·.name) ++ items.map (·.name)).Nodup :=
    (List.nodup_append.1 hnd).2.1
  have hst := viewStmt?_items target items []
  have hmo := viewTarget?_items target items []
  simp only [closureStmtsSem, Old.Pipeline.closureSem]
  change viewStmt? [] (closureStmts items) target = _ at hst
  change Old.Pipeline.viewTarget? [] (closureModel items) target = _ at hmo
  rw [hst, hmo]
  cases hvi : viewItem? [] items target with
  | none =>
    obtain ⟨h1, h2⟩ := run_closure hg hG items [] sources db hrest trivial hdb
      (fun v hv => by cases hv) hC hB
    simp only [Option.map_none]
    constructor
    · rintro ⟨o', hrun, rfl⟩
      exact ⟨_, h1 o' hrun, rfl⟩
    · rintro ⟨O, hrun, rfl⟩
      obtain ⟨o', hrun', rfl⟩ := h2 O hrun
      exact ⟨o', hrun', rfl⟩
  | some p =>
    obtain ⟨vs, it⟩ := p
    simp only [Option.map_some, closureStmts_allViews, closureModel_allViews]
    cases hall : items.all (·.view) with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      have hall' : ∀ x ∈ items, x.view = true := by simpa using hall
      obtain ⟨hit, hrd, hvs, hA, hvnd⟩ := viewItem_fact target vs it items [] hvi hrest trivial
        hall' (fun v hv => by cases hv) hC hB
      exact (views_fact hg hG vs it sources db hit hrd hvs hdb hA hvnd).1 o

end Closure

end Flowtract.Translate
