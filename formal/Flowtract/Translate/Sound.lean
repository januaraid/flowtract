import Flowtract.Resolved.Preserve
import Flowtract.Pipeline
import Flowtract.Sql.Typing

/-!
# Flowtract.Translate.Sound — the translated closure in the pipeline model

`Flowtract.Resolved.convert_preserves` relates the meaning of one resolved statement with
the meaning of the converted query. This file lifts it to a dependency closure of
**create-only nodes** (tables and views; no incremental node).

## The two sides

* **The statements, over the database with every declared column** (`RunStmts`,
  `stmtsSem`). The resolved statements are run in the given order. The result of a
  statement becomes the table of its node, which later statements scan: a table with
  exactly the output columns of the statement, every cell a value (`setFull`). This is a
  definition of this file, written on the meaning of one statement
  (`Resolved.QueryStmt.sem`); it mentions neither the converted queries nor the pipeline
  model. A view is treated like a table: its content is the result of its statement on
  the database of that moment (modelling decision; the same one `Pipeline.nodeSem` makes).
* **The pipeline model** (`Pipeline.dagSem` with `Pipeline.nodeSem`) of the converted
  queries, each as a node created by replacement (`NodeProgram.table`), over the value
  model of the database (`Resolved.erase`).

## The theorems

* `srcSem_success_typed` — every row of a successful result of a well-typed query on
  typed input has exactly as many values as the output schema has columns, each of its
  type (for every consistent registry; `Sql.Expr.types_sound`).
* `translate_node_sound` — one node (the theorem that existed before).
* `run_translated` — a run of the statements and a run of the model correspond step by
  step: every outcome of one is the outcome of the other, erased through the layout.
* `translate_dag_sound` — the permitted outcomes for the target are the same on both
  sides.

## Premises of the lifting (hypotheses of the theorems)

1. `Translated sources items` — for every node, in order: its statement was converted
   (`Resolved.convert`) against tables that are the declared sources and the tables of
   the nodes before it, the latter with the derived columns of their own translation
   (`internalTable`, `Resolved.derivedColumns`).
2. The names of the sources and of the nodes are pairwise different.
3. The model is well typed as a whole (`Pipeline.typeDag`, under the model schemas of the
   sources) and the registry is consistent.
4. The input database conforms to the declared schemas of the sources
   (`Resolved.FullConforms`): the outside premise in the form of the model.

## What is not established here

* **That `Translate.step` returns a translation with these premises.** `step` computes
  every node by `convert` and `derivedColumns` against exactly such tables and checks
  `typeDag`; that its answer satisfies `Translated` and that the names are different
  (which the reading and `Dependency.checkClosure` are meant to ensure) is not a theorem.
* Incremental nodes: the lifting covers `NodeProgram.table` only.
* That `RunStmts` is what the framework and BigQuery do with the statements of a closure
  (one statement per node, in this order, each replacing the table of its node, a view
  like a table), and that a created table has exactly the derived columns in the derived
  order: trust boundaries, as for a single statement.
-/

namespace Flowtract.Translate

open Flowtract.Sql (Env Table Row Query SqlType Value Database)
open Flowtract.Resolved (FullDb FullRow Cell Layout DerivedColumn QueryStmt erase layoutOf
  FullConforms RowConforms)

variable {U : Type}

/-- **A translated create-only node means what its resolved statement means.** For a
statement `convert` accepts, the meaning the pipeline model gives to the node defined by
the converted query, on the value model of a conforming database, allows exactly the
results the resolved statement allows on that database. A supporting theorem: it is
`Resolved.convert_preserves` read through the definition of `Pipeline.nodeSem` for a node
without an incremental declaration.

変数:
* `env` — 実行環境。例: 中核の関数のレジストリ
* `schemas` — ノードが読むテーブルのスキーマ。例: `raw.orders` の 6 列の宣言
* `r` — 解析器の木としての問い合わせ文。例: `mart.valid_orders` の SELECT 文の木
* `q` — 変換後のクエリ。例: 位置 0、1、2 の列を選ぶクエリ
* `n` — ノードの名前。例: `flowtract-fixture.mart.valid_orders`
* `db` — 宣言されたすべての列を持つ入力データベース。例: `raw.orders` に 6 列の行が 3 つ
* `o` — 実行結果。例: 2 行のテーブルを返して成功した -/
theorem translate_node_sound (env : Env) {schemas : List Schema.Table} {r : Resolved.QueryStmt}
    {q : Sql.Query} (n : String) (db : Resolved.FullDb U) (hc : Resolved.convert schemas r = .ok q)
    (hdb : Resolved.FullConforms schemas db) (o : Outcome Table) :
    r.sem env db o ↔
      Pipeline.nodeSem (Sql.srcSem env) n (Pipeline.NodeProgram.table q)
        (Resolved.erase (Resolved.layoutOf schemas) db) o := by
  simpa [Pipeline.nodeSem, Pipeline.NodeProgram.table] using
    Resolved.convert_preserves env db hc hdb o

/-! ## The rows of a successful result -/

theorem argsTyped_length : ∀ {vs : List Value} {ts : List SqlType}, Sql.ArgsTyped vs ts →
    vs.length = ts.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [argsTyped_length h.2]

/-- **型の付いたクエリが成功して返す行は、出力の列の数の値を持ち、それぞれが出力の列の型を
持つ。** 関数レジストリが整合していて、クエリの SELECT の式が、読むテーブルの列の型 `k` のもとで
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
    (hq : q.OrderFree) (k os : Sql.Schema) (hos : Sql.Expr.typesOf env.reg k q.select = some os)
    (db : Database) (hk : ∀ rows, db q.source = some rows → ∀ r ∈ rows, Sql.Row.HasSchema r k)
    (t : Table) (h : Sql.srcSem env q db (.success t)) : ∀ r ∈ t, Sql.ArgsTyped r os := by
  simp only [Sql.srcSem, hq, ite_true, Sql.srcCore] at h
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
      exact Sql.resTyped_okAll.1 (Sql.Expr.types_sound hg (hk rows hrows r₀ hr₀) q.select os hos _ hout)
    · cases hnone
  · cases hf

/-- The meaning of a query depends on the database only through its source table. -/
theorem srcSem_congr (env : Env) (q : Query) {db db' : Database}
    (h : db q.source = db' q.source) : Sql.srcSem env q db = Sql.srcSem env q db' := by
  funext o
  simp only [Sql.srcSem, Sql.srcCore, Sql.Query.Fails, h]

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
    Resolved.eraseRow (List.range' pre.length vs.length) (((pre ++ vs).map Cell.v) : FullRow U) =
      some vs
  | [], _ => rfl
  | v :: vs, pre => by
    have ih := eraseRow_values vs (pre ++ [v])
    simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
      List.cons_append, List.nil_append] at ih
    simp only [List.length_cons, List.range'_succ, Resolved.eraseRow, ih]
    simp

theorem eraseRows_fullRows (w : Nat) : ∀ (t : Table), (∀ r ∈ t, r.length = w) →
    Resolved.eraseRows (List.range' 0 w) (fullRows (U := U) t) = some t
  | [], _ => rfl
  | r :: t, h => by
    have hr := h r List.mem_cons_self
    have h1 : Resolved.eraseRow (List.range' 0 w) ((r.map Cell.v : FullRow U)) = some r := by
      have := eraseRow_values (U := U) r []
      simpa [hr] using this
    have h2 := eraseRows_fullRows w t fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [fullRows, List.map_cons] at h2 ⊢
    simp only [Resolved.eraseRows, h1, h2]

/-- A row of values of the derived types conforms to the table of the translated node. -/
theorem rowConforms_internal (name : String) (cols : List DerivedColumn) (r : Row)
    (h : Sql.ArgsTyped r (cols.map (·.type))) :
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
    obtain ⟨x, hx, hty⟩ := Sql.argsTyped_hasSchema h i d.type (by simp [hci])
    exact ⟨x, by simp [hx], hty⟩

/-! ## A run of the statements -/

/-- 意味: 解決済みの文を、与えられた順に、宣言されたすべての列を持つデータベースの上で実行した
結果。各文は、その時点のデータベースを読み、成功すれば、自分のノードの名前のテーブルを、文の結果
（出力の列だけを持ち、どのマスも値であるテーブル）に置き換える。どれかの文が失敗すれば、全体が
失敗する。文の意味（`Resolved.QueryStmt.sem`）は「終わらない」を許さないので、その場合は無い。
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
ついての結果にしたもの（成功したときのデータベースを `Resolved.erase` で直す）。 -/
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
  fun db o => ∃ o', RunStmts env stmts db o' ∧ Pipeline.output target (eraseOutcome L o') = o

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
    Pipeline.RunDag sem ((n, a) :: rest) db o ↔
      (∃ t, sem n a db (.success t) ∧ Pipeline.RunDag sem rest (Pipeline.setTable db n t) o) ∨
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

/-- The table of the node of an item. -/
def Item.table (it : Item) : Schema.Table := internalTable it.name it.columns

/-- 意味: 変換した閉包の、解決済みの文の並び（名前と文）。 -/
def stmts (items : List Item) : List (String × QueryStmt) := items.map fun it => (it.name, it.stmt)

/-- 意味: 変換した閉包の、パイプラインの形式モデル。どのノードも、変換後のクエリによる全件置換の
ノードである。 -/
def model (items : List Item) : List (String × Pipeline.NodeProgram Query) :=
  items.map fun it => (it.name, Pipeline.NodeProgram.table it.query)

/-- 意味: 入力のテーブルの宣言と、変換したノードのテーブルの宣言（導出した列）を並べたもの。 -/
def schemasAfter (sources : List Schema.Table) (items : List Item) : List Schema.Table :=
  sources ++ items.map Item.table

/-- 意味: 宣言の一覧が与える、値のモデルのカタログ（テーブル名から、値のモデルの列の型）。 -/
def catalogOf (schemas : List Schema.Table) : Pipeline.Catalog :=
  fun name => (schemas.find? (·.table == name)).map (·.modelSchema)

/-- 意味: ノードの並びが、宣言 `S`（入力のテーブルと、それより前のノードのテーブル）のもとで
順に変換されたものであること。各ノードについて: 文を変換したときのテーブルの宣言は、どれも `S` の
中の、その名前の宣言である。変換（`Resolved.convert`）がその文を受け付けてそのクエリを返した。
出力の列は、その文から導出したもの（`Resolved.derivedColumns`）である。次のノードからは、この
ノードのテーブル（導出した列）が `S` に加わる。

例: `stg.orders` を `raw.orders` の宣言のもとで変換し、`mart.valid_orders` を、`stg.orders` の
導出した列のもとで変換した並び。 -/
def Translated (S : List Schema.Table) : List Item → Prop
  | [] => True
  | it :: rest =>
    (∀ t ∈ it.tables, S.find? (·.table == t.table) = some t) ∧
      Resolved.convert it.tables it.stmt = .ok it.query ∧
      Resolved.derivedColumns it.stmt = .ok it.columns ∧
      Translated (S ++ [it.table]) rest

theorem schemasAfter_cons (S : List Schema.Table) (it : Item) (rest : List Item) :
    schemasAfter S (it :: rest) = schemasAfter (S ++ [it.table]) rest := by
  simp [schemasAfter]

/-- A converted query reads a table of the list it was converted against, and has no
order-dependent clause. -/
theorem convert_source {schemas : List Schema.Table} {r : QueryStmt} {q : Query}
    (h : Resolved.convert schemas r = .ok q) :
    q.OrderFree ∧ ∃ t, schemas.find? (·.table == q.source) = some t := by
  obtain ⟨output, scan⟩ := r
  simp only [Resolved.convert] at h
  split at h
  · cases h
  · split at h
    · obtain ⟨t, _, _, _, ht, _, _, _, _, rfl⟩ := Resolved.convertCore_ok h
      exact ⟨⟨rfl, rfl⟩, t, ht⟩
    · obtain ⟨t, _, _, _, ht, _, _, _, _, rfl⟩ := Resolved.convertCore_ok h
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
    erase L (setFull db n t) = Pipeline.setTable (erase L db) n t := by
  funext x
  by_cases hx : x = n
  · subst hx
    simp [erase, setFull, Pipeline.setTable, hL, eraseRows_fullRows w t ht]
  · simp [erase, setFull, Pipeline.setTable, hx]

section Lifting

variable {env : Env}

/-- What one node of a translated closure gives: the statement and the query of the model
allow the same outcomes on the two databases, and a successful result has rows of the
derived columns, so that the next step is in the same situation. -/
theorem node_step (hg : env.reg.Consistent) (S : List Schema.Table) (it : Item)
    (rest : List Item) (db : FullDb U)
    (hnd : (S.map (·.table) ++ (it :: rest).map (·.name)).Nodup)
    (htab : ∀ t ∈ it.tables, S.find? (·.table == t.table) = some t)
    (hconv : Resolved.convert it.tables it.stmt = .ok it.query)
    (hder : Resolved.derivedColumns it.stmt = .ok it.columns)
    (os : Sql.Schema) (hty : Pipeline.typeQ env.reg (catalogOf S) it.query = some os)
    (hdb : FullConforms S db) :
    let L := layoutOf (schemasAfter S (it :: rest))
    os = it.columns.map (·.type) ∧
    (∀ o, it.stmt.sem env db o ↔ Sql.srcSem env it.query (erase L db) o) ∧
    ∀ t, it.stmt.sem env db (.success t) →
      erase L (setFull db it.name t) = Pipeline.setTable (erase L db) it.name t ∧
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
    rw [Resolved.erase_eq (schemas := schemasAfter S (it :: rest)) (find_append_left hS),
      Resolved.erase_eq ht₀]
  have hiff : ∀ o, it.stmt.sem env db o ↔ Sql.srcSem env it.query (erase L db) o := by
    intro o
    rw [srcSem_congr env it.query hagree]
    exact Resolved.convert_preserves env db hconv hconfT o
  -- typing
  have hcat : catalogOf S it.query.source = some t₀.modelSchema := by
    simp [catalogOf, hS]
  have hout : it.query.outSchema env.reg t₀.modelSchema = some os := by
    unfold Pipeline.typeQ at hty
    simp only [hcat] at hty
    by_cases hf : it.query.filter.typeOf env.reg t₀.modelSchema = some .bool
    · simpa [hf] using hty
    · simp [hf] at hty
  have hos : os = it.columns.map (·.type) :=
    (Resolved.derived_types_eq hconv hder ht₀ hout).symm
  refine ⟨hos, hiff, ?_⟩
  intro t hsem
  have hsrc : Sql.srcSem env it.query (erase (layoutOf it.tables) db) (.success t) :=
    (Resolved.convert_preserves env db hconv hconfT _).1 hsem
  have htyped : ∀ r ∈ t, Sql.ArgsTyped r (it.columns.map (·.type)) := by
    rw [← hos]
    exact srcSem_success_typed hg it.query hof t₀.modelSchema os hout _
      (fun rows hrows => Resolved.erase_hasSchema ht₀ hconfT hrows) t hsrc
  have hname : it.name ∉ S.map (·.table) := by
    intro hmem
    have := List.nodup_append.1 hnd
    exact this.2.2 _ hmem _ (by simp) rfl
  constructor
  · apply erase_setFull L db it.name it.columns.length t
    · have hfind : ((it :: rest).map Item.table).find? (·.table == it.name) = some it.table := by
        simp [Item.table, internalTable]
      rw [Resolved.layoutOf_find, schemasAfter, find_append_right hname, hfind]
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
    simp [catalogOf, Pipeline.Catalog.set, find_append_right hname, Item.table, internalTable,
      ← internalTable_modelSchema it.name it.columns]
  · have hno : ([it.table].find? (·.table == x)) = none := by
      simp [Item.table, internalTable, Ne.symm hx]
    simp [catalogOf, Pipeline.Catalog.set, hx, List.find?_append, hno]

/-- The node meaning used for the translated model: `Pipeline.nodeSem` over the meaning of
queries. -/
abbrev nodeMeaning (env : Env) : String → Pipeline.NodeProgram Query → Semantics Database Table :=
  fun n P => Pipeline.nodeSem (Sql.srcSem env) n P

/-- **変換した閉包の、文の実行とモデルの実行は、1 段ずつ対応する。** 前提（冒頭の 1〜4）のもとで:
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
    (Pipeline.typeDag env.reg (catalogOf S) (model items)).isSome → FullConforms S db →
    (∀ o', RunStmts env (stmts items) db o' →
      Pipeline.RunDag (nodeMeaning env) (model items)
        (erase (layoutOf (schemasAfter S items)) db)
        (eraseOutcome (layoutOf (schemasAfter S items)) o')) ∧
    (∀ O, Pipeline.RunDag (nodeMeaning env) (model items)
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
    obtain ⟨os, hq, htyRest⟩ : ∃ os, Pipeline.typeQ env.reg (catalogOf S) it.query = some os ∧
        (Pipeline.typeDag env.reg ((catalogOf S).set it.name os) (model rest)).isSome := by
      simp only [model, List.map_cons, Pipeline.typeDag, Pipeline.NodeProgram.table] at hty
      cases hq : Pipeline.typeQ env.reg (catalogOf S) it.query with
      | none => simp [hq] at hty
      | some os => exact ⟨os, rfl, by simpa [hq, model, Pipeline.NodeProgram.table] using hty⟩
    obtain ⟨hos, hiff, hsucc⟩ := node_step hg S it rest db hnd htab hconv hder os hq hdb
    have hnd' : ((S ++ [it.table]).map (·.table) ++ rest.map (·.name)).Nodup := by
      simpa [Item.table, internalTable, List.append_assoc] using hnd
    have htyRest' : (Pipeline.typeDag env.reg (catalogOf (S ++ [it.table])) (model rest)).isSome := by
      rw [catalogOf_append S it hname, ← hos]
      exact htyRest
    have ih := fun t (hsem : it.stmt.sem env db (.success t)) =>
      run_translated hg rest (S ++ [it.table]) (setFull db it.name t) hnd' hrest htyRest'
        (hsucc t hsem).2
    simp only [← schemasAfter_cons] at ih
    have hmodel : model (it :: rest) =
        (it.name, Pipeline.NodeProgram.table it.query) :: model rest := rfl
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

/-- **変換した依存閉包の全体の意味は、解決済みの文を依存の順に実行したときの意味と同じである
（全件置換のノードだけの閉包について、下の前提のもとで）。** 対象のテーブルについて、解決済みの
文の並びを、宣言されたすべての列を持つデータベースの上で実行して得られる結果（`stmtsSem`。値の
モデルで取り出したもの）と、変換後のクエリの並びの、パイプラインの形式モデルでの意味
（`Pipeline.dagSem`。値のモデルに直したデータベースの上）が許す結果は、成功・失敗・終わらないの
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
    (hty : (Pipeline.typeDag env.reg (catalogOf sources) (model items)).isSome)
    (db : FullDb U) (hdb : FullConforms sources db) (o : Outcome Table) :
    stmtsSem env (layoutOf (schemasAfter sources items)) (stmts items) target db o ↔
      Pipeline.dagSem (nodeMeaning env) (model items) target
        (erase (layoutOf (schemasAfter sources items)) db) o := by
  obtain ⟨h1, h2⟩ := run_translated hg items sources db hnd htr hty hdb
  constructor
  · rintro ⟨o', hrun, rfl⟩
    exact ⟨_, h1 o' hrun, rfl⟩
  · rintro ⟨O, hrun, rfl⟩
    obtain ⟨o', hrun', rfl⟩ := h2 O hrun
    exact ⟨o', hrun', rfl⟩

end Lifting

end Flowtract.Translate
