import Flowtract.Adapter.Json

/-!
# Flowtract.Whole.SentDbt — what dbt sends for one node

What the official tool does with one node of a project, read in its source and stated without anything Flowtract computes. This module imports the JSON values and nothing else of Flowtract, so it cannot use a function by which Flowtract
plans, writes or prints a statement. The comparison with those is `Whole.SentDbtWritten`.

* `Settings` — what the program of dbt holds of one node when it runs it. `Whole.SentDbtEntry` reads them from an entry of the manifest
* `World` — what dbt finds in the warehouse, and what BigQuery answers to its questions
* `Step` — one thing dbt does: a job with its texts, a question whose answer only dbt reads, or a call that is no SQL
* `sends` — for every node and every state of the warehouse, the steps in their order and whether dbt stops, or the name of a case that is not covered

**Sources.** dbt-core 1.12.8, dbt-bigquery 1.12.5, dbt-adapters 1.25.0. A citation names the file and its lines: `BQ` is `dbt/include/bigquery/macros` of dbt-bigquery, `MAT` is `BQ/materializations`, `IMPL` is `dbt/adapters/bigquery/impl.py`, `PART` is `relation_configs/_partition.py` beside it,
`GL` is `dbt/include/global_project/macros` of dbt-adapters, `CORE` is `dbt` of dbt-core. The reading is recorded in `docs/sent-dbt.md`.

**What the texts say.** White space, line breaks and comments are not those of the macros; two texts are compared with `Whole.SameScript`. The comment dbt puts before every text is left out. A macro that a project or a package puts in the place of one of these is an outside premise.

**What is not said here.** Whether a job succeeds, and what it does. If one fails, dbt sends nothing after it: the steps that were carried out are then a beginning of the list.
-/

namespace Flowtract.Whole.Dbt

open Adapter (Json)

/-! ## The settings of a node -/

/-- 意味: ノードの実体化の方法。 -/
inductive Kind where
  | table | view | incremental | ephemeral | seed | snapshot | materializedView
  deriving DecidableEq, Repr

/-- The declared partitioning, with every text in small letters (PART:105-116).

意味: 分割の宣言。`range` は、整数の範囲の始まり、終わり、幅。`copies` は、`copy_partitions`。

例: 列 `day`、型 `date`、細かさ `day`。 -/
structure Partition where
  field : String
  dataType : String := "date"
  granularity : String := "day"
  range : Option (String × String × String) := none
  copies : Bool := false
  deriving DecidableEq, Repr

/-- 意味: 列の値を、分割の細かさに切り捨てること（PART:35-39）。整数の列と、日ごとに分ける `date` の列では、切り捨てない。 -/
def Partition.truncated (p : Partition) : Bool := !(p.dataType == "int64" || (p.dataType == "date" && p.granularity == "day"))

/-- 意味: 分割の列を表す式（PART:56-66）。`at_` は、列の前に付ける `別名.` か、空。 -/
def Partition.render (p : Partition) (at_ : String) : String :=
  if p.truncated then p.dataType ++ "_trunc(" ++ at_ ++ p.field ++ ", " ++ p.granularity ++ ")" else at_ ++ p.field

/-- 意味: 分割の値を表す式（PART:68-103）。整数の範囲では、範囲の始まりにそろえる。幅が 1 なら、列のまま。日付と時刻では、切り捨てていなければ、型の名前の関数で包む。

例: `date(day)`、`(n - MOD(n - 0, 10))`。 -/
def Partition.value (p : Partition) (at_ : String) : String :=
  let column := p.render at_
  match p.range with
  | some (start, _, interval) =>
    if p.dataType == "int64" then if interval == "1" then column else "(" ++ column ++ " - MOD(" ++ column ++ " - " ++ start ++ ", " ++ interval ++ "))"
    else timed column
  | none => timed column
where
  timed (column : String) : String := if ["date", "timestamp", "datetime"].contains p.dataType && !p.truncated then p.dataType ++ "(" ++ column ++ ")" else column

/-- 意味: `partition by` の句（BQ/relations/partition.sql:1-15）。型が、日付、時刻、整数のどれでもなければ、何も書かれない。 -/
def Partition.clause (p : Partition) : String :=
  if ["date", "timestamp", "datetime"].contains p.dataType then "partition by " ++ p.render ""
  else match p.dataType == "int64", p.range with
    | true, some (start, stop, interval) => "partition by range_bucket(" ++ p.field ++ ", generate_array(" ++ start ++ ", " ++ stop ++ ", " ++ interval ++ "))"
    | _, _ => ""

/-- 意味: 増分更新のモデルのキー（`unique_key`）。無いか空なら `none`。一覧と文字列とで、dbt の書く条件が違う（GL/materializations/models/incremental/merge.sql:23-39）。 -/
inductive Key where
  | none
  | listed (names : List String)
  | text (written : String)
  deriving DecidableEq, Repr

/-- 意味: 列が変わったときの扱い（`on_schema_change`）。知らない値は `ignore` になる（BQ の on_schema_change.sql が使う GL の `incremental_validate_on_schema_change`）。 -/
inductive OnChange where
  | ignore | append | sync | fail
  deriving DecidableEq, Repr

/-- 意味: 増分更新の方法（MAT/incremental.sql:1-18）。 -/
inductive Strategy where
  | merge | insertOverwrite | microbatch
  deriving DecidableEq, Repr

/-- 意味: フック。`text` は、Jinja を評価して前後の空白を除いたもの。`inside` は、`transaction: false` でないこと。 -/
structure Hook where
  text : String
  inside : Bool := true
  deriving DecidableEq, Repr

/-- 意味: 強制される契約。`columns` は、列の名前と型の組。`declared` は、テーブルを作る文の括弧の中に、制約も含めて書かれるもの。`bare` は、そのうち、ほかのテーブルを参照する制約（外部キー）を除いたもの。`selected` は、クエリから選ぶ列の書き方。 -/
structure Contract where
  columns : List (String × String)
  declared : List String
  bare : List String
  selected : List String
  deriving DecidableEq, Repr

/-- 意味: `snapshot` が、行の変わったことを見分ける方法と、消えたキーの扱いなど。 -/
structure SnapshotSettings where
  /-- 意味: 記録の、書かれたとおりのキー。`isList` は、一覧で書かれたこと。 -/
  keys : List String
  isList : Bool := false
  /-- 意味: 更新の時刻の式。方法が `check` で、書かれていなければ、いまの時刻。 -/
  updatedAt : String
  /-- 意味: 方法が `check` のとき、比べる列。`some none` は、すべての列。`timestamp` では「なし」。 -/
  check : Option (Option (List String)) := none
  invalidates : Bool := false
  recordsDeletes : Bool := false
  currentEnd : Option String := none
  validFrom : String := "dbt_valid_from"
  validTo : String := "dbt_valid_to"
  scdId : String := "dbt_scd_id"
  updatedColumn : String := "dbt_updated_at"
  isDeleted : String := "dbt_is_deleted"
  deriving DecidableEq, Repr

/-- **What dbt holds of one node when it runs it.**

意味: 実行するときに、dbt が、ノードについて持っている設定。

* `this` — SQL に書かれる名前（引用符を含む）。`temp` は、途中のテーブルの名前で、同じ形
* `header` — `sql_header`。書かれたまま、文の前に置かれる。`;` は足されない
* `partition` — 読めた分割の宣言。取り込み時刻での分割は `ingestion`
* `options` — テーブルかビューを作る文の `OPTIONS` の、名前と値の組。書かれる順。`tempOptions` は、途中のテーブルのもの
* `foreign` — ここで書いていない形のもの。Iceberg のテーブル、Python のモデル、版の無い名前のビューなどの名前 -/
structure Settings where
  kind : Kind
  this : String
  temp : String
  header : Option String := none
  fullRefresh : Option Bool := none
  partition : Option Partition := none
  ingestion : Bool := false
  cluster : List String := []
  options : List (String × String) := []
  tempOptions : List (String × String) := []
  contract : Option Contract := none
  requireFilter : Bool := false
  pre : List Hook := []
  post : List Hook := []
  grants : List (String × List String) := []
  docs : Bool := false
  strategy : Strategy := .merge
  key : Key := .none
  predicates : List String := []
  updateColumns : List String := []
  excludeColumns : List String := []
  onChange : OnChange := .ignore
  partitions : List String := []
  snapshot : Option SnapshotSettings := none
  onConfiguration : String := "apply"
  seedRows : Bool := true
  seedCreation : String := ""
  foreign : Option String := none
  deriving Repr

/-! ## The warehouse -/

/-- 意味: 名前の下にあるものの種類。`other` は、外部テーブルなど。 -/
inductive Stands where
  | absent | table | view | materialized | other
  deriving DecidableEq, Repr

/-- 意味: 対象のマテリアライズドビューの設定が、倉庫にあるものと違うこと。`options` は、変わった設定。`rebuild` は、作り直しの要る違い（分割かクラスタ化）。 -/
inductive Changed where
  | none
  | options (new : List (String × String))
  | rebuild
  deriving DecidableEq, Repr

/-- **What dbt finds.**

意味: dbt が倉庫について知ること。

* `stands` — 名前の下にあるもの。**実行の初めに一度だけ、on-run-start の前に**調べて覚えた答えである（CORE/task/run.py:1308-1319）。フックが後で作ったり消したりしても、変わらない
* `flag` — `--full-refresh`
* `replaceable` — 分割とクラスタ化が宣言と同じであること（IMPL:757-774）。`pre` のフックの後に、倉庫に尋ねる
* `columns` — テーブルの列。`pre` のフックの後に尋ねる。無ければ空（IMPL:364-373）
* `made` — 途中のテーブルの列。`differs` は、その名前か型が、テーブルの列と違うこと
* `nulls` — 等しさのマクロが、NULL どうしを等しいとみなすこと（`enable_truthy_nulls_equals_macro`）
* `found` — `copy_partitions` で、複製する分割の名前。dbt の問い合わせの答えから作る
* `granted` — いまある権限
* `changed` — マテリアライズドビューの設定の違い -/
structure World where
  stands : Stands
  flag : Bool := false
  replaceable : Bool := true
  columns : List String := []
  made : List String := []
  differs : Bool := false
  nulls : Bool := false
  found : List String := []
  granted : List (String × List String) := []
  changed : Changed := .none
  deriving Repr

/-! ## The steps -/

/-- 意味: ジョブの文字列の部分。`raw` は、書かれたまま置かれるもの（`sql_header` とフック）。`statement` は、後に `;` の付く文。 -/
inductive Part where
  | raw (s : String)
  | statement (s : String)
  deriving DecidableEq, Repr

/-- 意味: ジョブの 1 つの文字列にしたもの。 -/
def script (parts : List Part) : String :=
  String.join (parts.map fun | .raw s => s ++ "\n" | .statement s => s ++ ";\n")

/-- **One thing dbt does.**

意味: dbt のすること 1 つ。

* `job` — 1 つのジョブとして送る文字列（GL/etc/statement.sql:4-27）
* `ask` — dbt だけが答えを読む問い合わせのジョブ。列、権限、分割の値を調べる。行も列も変えない
* `drop` — 名前の下にあるものを消す API の呼び出し。無くても誤りにならない（IMPL:274-284）
* `copy` — 分割 `partition` を、`source` から `target` へ、置き換えて複製するジョブ。SQL ではない（MAT/incremental_strategy/insert_overwrite.sql:33-35）
* `load` — 種のファイルの行を、テーブルとして読み込むジョブ。テーブルが無ければ作られる
* `columns` — 列の違いに合わせて、テーブルの列を変えること。加える列は API、消す列と型の違いはジョブ。文字列は書いていない
* `describe` — 記述を書く API の呼び出し。行も列も変えない -/
inductive Step where
  | job (parts : List Part)
  | ask (sql : String)
  | drop (name : String)
  | copy (source target partition : String)
  | load (name : String)
  | columns (name : String)
  | describe (name : String)
  deriving DecidableEq, Repr

/-- 意味: dbt のすることの並び。`stops` は、dbt が、その後で自分から止まることと、その理由。止まれば、ノードは失敗で終わる。 -/
structure Plan where
  steps : List Step
  stops : Option String := none
  deriving DecidableEq, Repr

/-- 意味: 前の並びが止まれば、後の並びは行わない。 -/
def Plan.andThen (a b : Plan) : Plan := if a.stops.isSome then a else ⟨a.steps ++ b.steps, b.stops⟩

instance : Append Plan := ⟨Plan.andThen⟩

/-- 意味: `ss` だけをすること。 -/
def only (ss : List Step) : Plan := ⟨ss, none⟩

/-- 意味: `why` のために止まること。 -/
def stopping (why : String) : Plan := ⟨[], some why⟩

/-- 意味: `c` のときだけ `ss` をすること。 -/
def when_ (c : Bool) (ss : List Step) : Plan := only (if c then ss else [])

theorem Plan.steps_append (a b : Plan) : (a ++ b).steps = a.steps ++ if a.stops.isSome then [] else b.steps := by
  show (Plan.andThen a b).steps = _
  unfold Plan.andThen; split <;> simp

theorem Plan.stops_append (a b : Plan) : (a ++ b).stops = a.stops.or b.stops := by
  show (Plan.andThen a b).stops = _
  unfold Plan.andThen; cases h : a.stops <;> simp [h]

/-! ## Around the statement -/

/-- 意味: `transaction: false` でないフックを、1 つずつジョブとして送ること。空のものは送らない（GL/materializations/hooks.sql:1-15）。 -/
def hooksInside (hs : List Hook) : Plan := only (((hs.filter (·.inside)).filter (!·.text.isEmpty)).map fun h => .job [.raw h.text])

/-- **Hooks outside a transaction.** The job `commit;` comes before the first hook of the list, and lines 3-7 stand before the question whether that hook is empty.

意味: `transaction: false` のフックを送ること。1 つでもあれば、空のものでも、先に `commit` のジョブを送る（GL/materializations/hooks.sql:1-15）。 -/
def hooksOutside (hs : List Hook) : Plan :=
  match hs.filter (!·.inside) with
  | [] => only []
  | h :: rest => only (.job [.statement "commit"] :: (((h :: rest).filter (!·.text.isEmpty)).map fun h => .job [.raw h.text]))

/-- 意味: 名前と相手の一覧の組 `a` から、`b` にもあるものを除いたもの。大文字と小文字を区別しない（CORE/context/base.py:755-780）。 -/
def without (a b : List (String × List String)) : List (String × List String) :=
  a.filterMap fun x => match b.find? fun y => y.1.toLower == x.1.toLower with
    | none => some x
    | some y => let left := x.2.filter fun v => !(y.2.map String.toLower).contains v.toLower
      if left.isEmpty then none else some (x.1, left)

/-- 意味: 権限を与えるか取り上げる文（BQ/adapters/apply_grants.sql:14-20）。`object` は、`table`、`view`、`materialized view` のどれか。 -/
def dcl (verb preposition object name : String) (x : String × List String) : Part :=
  .statement (verb ++ " `" ++ x.1 ++ "` on " ++ object ++ " " ++ name ++ " " ++ preposition ++ " \"" ++ "\", \"".intercalate x.2 ++ "\"")

/-- 意味: 権限を設定に合わせること（GL/adapters/apply_grants.sql:139-171）。設定が無ければ、何もしない。`there` は、対象が前からあったこと。そのときは、いまの権限を尋ねてから、違いだけを 1 つのジョブで送る。取り上げる文が先である。 -/
def grants (s : Settings) (w : World) (object : String) (there : Bool) : Plan :=
  if s.grants.isEmpty then only [] else
    let revoked := if there then without w.granted s.grants else []
    let given := if there then without s.grants w.granted else s.grants
    let parts := ((revoked.filter (!·.2.isEmpty)).map (dcl "revoke" "from" object s.this)) ++ ((given.filter (!·.2.isEmpty)).map (dcl "grant" "to" object s.this))
    only ((if there then [.ask ("grants of " ++ s.this)] else []) ++ if parts.isEmpty then [] else [.job parts])

/-- 意味: 記述を書くこと（BQ/adapters.sql:108-145）。 -/
def docs (s : Settings) : Plan := when_ s.docs [.describe s.this]

/-! ## The creating statement -/

/-- 意味: 契約の外部キーのほかは、同じ設定。外部キーが無ければ、変わらない。 -/
def Settings.withoutReferences (s : Settings) : Settings := { s with contract := s.contract.map fun c => { c with declared := c.bare } }

/-- 意味: `sql_header`。無ければ、何も置かない。 -/
def headed (s : Settings) : List Part := s.header.toList.map .raw

/-- 意味: `OPTIONS` の句（BQ/relations/options.sql:1-8）。設定が無くても、空の括弧が書かれる。 -/
def optionsClause (o : List (String × String)) : String := " OPTIONS(" ++ ", ".intercalate (o.map fun x => x.1 ++ "=" ++ x.2) ++ ")"

/-- 意味: 契約を強制するとき、作る前に、クエリの列と、宣言された列を尋ねること（GL/relations/column/columns_spec_ddl.sql:35-74、GL/adapters/columns.sql の `get_empty_subquery_sql`、`get_empty_schema_sql`）。違えば、dbt は止まる。止まることは、ここでは述べない。 -/
def compared (s : Settings) (q : String) : List Step :=
  match s.contract with
  | none => []
  | some c =>
    let empty (h x : String) := h ++ "select * from (" ++ x ++ "\n) as __dbt_sbq where false limit 0"
    [.ask (empty ((s.header.map (· ++ "\n")).getD "") q), .ask (empty "" ("select " ++ ", ".intercalate (c.columns.map fun x => "cast(null as " ++ x.2 ++ ") as " ++ x.1)))]

/-- 意味: 契約を強制するときに、クエリを包んだもの（BQ/utils/get_columns_spec_ddl.sql:22-27）。 -/
def wrapped (c : Option Contract) (q : String) : String :=
  match c with
  | none => q
  | some c => "select " ++ ", ".intercalate c.selected ++ "\nfrom (\n" ++ q ++ "\n) as model_subq"

/-- 意味: テーブルを作る文（BQ/adapters.sql:1-41）。`options` は、`OPTIONS` の句の文字列。 -/
def creation (s : Settings) (options name q : String) : String :=
  "create or replace table " ++ name ++ ((s.contract.map fun c => " (" ++ ", ".intercalate c.declared ++ ")").getD "") ++
    ((s.partition.map fun p => "\n" ++ p.clause).getD "") ++ (if s.cluster.isEmpty then "" else "\ncluster by " ++ ", ".intercalate s.cluster) ++
    options ++ "\nas (\n" ++ wrapped s.contract q ++ "\n)"

/-- 意味: 増分更新のモデルのクエリに `_dbt_max_partition` という文字列があるとき、文の前に置かれる宣言（MAT/incremental_strategy/common.sql:1-13、MAT/incremental.sql:30-43）。 -/
def maxPartition (s : Settings) (q : String) : List Part :=
  if (q.splitOn "_dbt_max_partition").length ≤ 1 then [] else
    s.partition.toList.map fun p => .statement ("declare _dbt_max_partition " ++ p.dataType ++ " default (\n  select max(" ++ p.field ++ ") from " ++ s.this ++ "\n  where " ++ p.field ++ " is not null\n)")

/-- 意味: 対象のテーブルを作るジョブ。契約があれば、先に列を尋ねる。`declares` は、増分更新のモデルであること。 -/
def create (s : Settings) (declares : Bool) (q : String) : Plan :=
  only (compared s q ++ [.job ((if declares then maxPartition s q else []) ++ headed s ++ [.statement (creation s (optionsClause s.options) s.this q)])])

/-- 意味: 途中のテーブルを作るジョブの部分（MAT/incremental.sql:30-43、136-142）。`options` は、`OPTIONS` の句の文字列。 -/
def staging (s : Settings) (options q : String) : List Part := maxPartition s q ++ headed s ++ [.statement (creation s options s.temp q)]

/-! ## Tables and views -/

/-- **A model of the kind `table`** (MAT/table.sql:12-42). What stands there and is no table is dropped without being asked, and so is a table with another partitioning or clustering.

意味: 実体化の方法が `table` のモデルについて、dbt のすること。`q` は、コンパイルされたクエリ。 -/
def table (s : Settings) (w : World) (q : String) : Plan :=
  hooksInside s.pre ++ when_ (w.stands != .absent && w.stands != .table) [.drop s.this] ++ when_ (w.stands == .table && !w.replaceable) [.drop s.this] ++
    create s false q ++ hooksInside s.post ++ grants s w "table" (w.stands != .absent) ++ docs s

/-- 意味: ビューを作る文（BQ/adapters.sql:69-82）。クエリは、括弧で囲まない。 -/
def viewCreation (s : Settings) (q : String) : String := "create or replace view " ++ s.this ++ optionsClause s.options ++ "\nas " ++ q

/-- 意味: 全件更新を求められたとみなすこと（GL/materializations/configs.sql:6-12）。設定に書かれていれば、設定が優先する。 -/
def refreshes (s : Settings) (w : World) : Bool := s.fullRefresh.getD w.flag

/-- **A model of the kind `view`** (BQ/relations/view/replace.sql:12-44, MAT/view.sql:1-29). Over anything that is no view dbt **stops after the pre-hooks**, unless a full refresh is asked. The grants come before the post-hooks.

意味: 実体化の方法が `view` のモデルについて、dbt のすること。 -/
def view (s : Settings) (w : World) (q : String) : Plan :=
  let foreign := w.stands != .absent && w.stands != .view
  hooksInside s.pre ++ (if foreign && !refreshes s w then stopping "something that is no view stands under the name of the view, and no full refresh is asked" else when_ foreign [.drop s.this]) ++
    only (compared s q ++ [.job (headed s ++ [.statement (viewCreation s q)])]) ++ grants s w "view" (w.stands == .view) ++ hooksInside s.post ++ docs s

/-! ## Incremental models -/

/-- 意味: 列の名前を、逆引用符で囲んだもの。 -/
def quoted (c : String) : String := "`" ++ c ++ "`"

/-- 意味: 文に書かれる、列の名前の一覧。 -/
def listed (cs : List String) : String := ", ".intercalate (cs.map quoted)

/-- 意味: 絞り込みが必須のテーブルのために足す条件（MAT/incremental_strategy/common.sql:15-33）。 -/
def filtered (s : Settings) : List String :=
  match s.requireFilter, s.partition with
  | true, some p => let column := "`DBT_INTERNAL_DEST`.`" ++ p.field ++ "`"
    ["(" ++ column ++ " is null or " ++ column ++ " is not null)"]
  | _, _ => []

/-- 意味: キーの条件（GL/materializations/models/incremental/merge.sql:23-39、MAT/incremental_strategy/merge.sql:13-19）。キーが無ければ `FALSE`。 -/
def Key.conditions (nulls : Bool) : Key → List String
  | .none => ["FALSE"]
  | .listed ks => ks.map fun k => "DBT_INTERNAL_SOURCE." ++ k ++ " = DBT_INTERNAL_DEST." ++ k
  | .text k =>
    let a := "DBT_INTERNAL_SOURCE." ++ k
    let b := "DBT_INTERNAL_DEST." ++ k
    if nulls then ["((" ++ a ++ " is null and " ++ b ++ " is null) or (" ++ a ++ " = " ++ b ++ "))"] else ["(" ++ a ++ " = " ++ b ++ ")"]

/-- Python writes the Kelvin sign as `k`. Other letters outside ASCII are left as they are here, unlike in Python.

意味: 文字を小文字にしたもの。 -/
def small (s : String) : List Char := s.toList.map fun c => if c = '\u212a' then 'k' else c.toLower

/-- 意味: 更新する列（GL/materializations/models/incremental/column_helpers.sql:61-83）。`merge_update_columns` は、書かれたまま使う。 -/
def updated (s : Settings) (dest : List String) : List String :=
  if !s.updateColumns.isEmpty then s.updateColumns
  else (dest.filter fun c => !(s.excludeColumns.map small).contains (small c)).map quoted

/-- 意味: 行を加える部分。 -/
def inserting (dest : List String) : String := "\nwhen not matched then insert\n  (" ++ listed dest ++ ")\nvalues\n  (" ++ listed dest ++ ")"

/-- 意味: キーで更新する `MERGE`（GL/materializations/models/incremental/merge.sql:43-58）。`source` は、括弧で囲んだクエリ。 -/
def merging (s : Settings) (w : World) (source : String) (dest : List String) : String :=
  "merge into " ++ s.this ++ " as DBT_INTERNAL_DEST\nusing " ++ source ++ " as DBT_INTERNAL_SOURCE\non " ++
    ("(" ++ ") and (".intercalate (s.predicates ++ filtered s ++ s.key.conditions w.nulls) ++ ")") ++
    (if s.key = .none then "" else "\nwhen matched then update set\n  " ++ ", ".intercalate ((updated s dest).map fun c => c ++ " = DBT_INTERNAL_SOURCE." ++ c)) ++ inserting dest

/-- 意味: 分割を置き換える `MERGE`（GL/materializations/models/incremental/merge.sql:104-128）。 -/
def overwriting (s : Settings) (source predicate : String) (dest : List String) : String :=
  "merge into " ++ s.this ++ " as DBT_INTERNAL_DEST\nusing " ++ source ++ " as DBT_INTERNAL_SOURCE\non " ++ "FALSE" ++ "\nwhen not matched by source\n and " ++ predicate ++ "\n then delete" ++ inserting dest

/-- 意味: 途中のテーブルを消す文。 -/
def cleaning (s : Settings) : Part := .statement ("drop table if exists " ++ s.temp)

/-- **The statements that update a table that is there** (MAT/incremental.sql:155-161). `made` says that the intermediate table is there already.

意味: 既にあるテーブルを更新するために、dbt のすること。`microbatch` は、バッチごとに `insert_overwrite` と同じことをする（MAT/incremental_strategy/microbatch.sql:20-28）。`dest` は、書き込む列。`made` は、途中のテーブルを、もう作ったこと。`options` は、途中のテーブルの `OPTIONS` の句の文字列。 -/
def updating (s : Settings) (w : World) (options q : String) (made : Bool) (dest : List String) : Plan :=
  let kept := "(\nselect * from " ++ s.temp ++ "\n)"
  let source := if made then kept else "(\n" ++ q ++ "\n)"
  match s.strategy with
  | .merge => only [.job (headed s ++ [.statement (merging s w source dest)])]
  | .insertOverwrite | .microbatch => match s.partition with
    | none => stopping "insert_overwrite without partition_by"
    | some p =>
      if p.copies then
        let asked := if s.partitions.isEmpty then "select distinct " ++ p.value "" ++ " from " ++ s.temp
          else "select cast(partition_literal as timestamp) as partition_ts from unnest([" ++ ", ".intercalate s.partitions ++ "]) as partition_literal"
        only ((if made then [] else compared s q ++ [.job (staging s options q)]) ++ [.ask asked] ++ w.found.map (.copy s.temp s.this) ++ [.job [cleaning s]])
      else if s.partitions.isEmpty then
        only ((if made then [] else compared s q) ++
          [.job ([.statement ("declare dbt_partitions_for_replacement array<" ++ p.dataType ++ ">")] ++ (if made then [] else staging s options q) ++
            [.statement ("set (dbt_partitions_for_replacement) = (\n  select as struct\n    array_agg(distinct " ++ p.value "" ++ " IGNORE NULLS)\n  from " ++ s.temp ++ "\n)"),
              .statement (overwriting s kept (p.value "DBT_INTERNAL_DEST." ++ " in unnest(dbt_partitions_for_replacement)") dest), cleaning s])])
      else
        only [.job ((if made then [] else headed s) ++ [.statement (overwriting s source (p.value "dbt_internal_dest." ++ " in (\n" ++ ", ".intercalate s.partitions ++ "\n)") dest)] ++ if made then [cleaning s] else [])]

/-- 意味: 列の違いを確かめ、`on_schema_change` に従うこと（MAT/models/incremental/on_schema_change.sql:38-136）。`fail` で違いがあれば止まる。 -/
def reconciled (s : Settings) (w : World) : Plan :=
  if !w.differs then only [] else match s.onChange with
  | .ignore => only []
  | .fail => stopping "on_schema_change is fail, and the columns differ"
  | .append | .sync => only [.columns s.this]

/-- 意味: 既にあるテーブルの更新で、`pre` のフックの後、`post` のフックの前にすること。`options` は、途中のテーブルの `OPTIONS` の句の文字列。`on_schema_change` が `ignore` でなければ、先に途中のテーブルを作って、列を比べる。書き込む列は、比べたときは途中のテーブルの列である（on_schema_change.sql:76）。 -/
def update (s : Settings) (w : World) (options q : String) : Plan :=
  let compares := s.onChange != .ignore
  (if compares then only (compared s q ++ [.job (staging s options q)]) ++ reconciled s w else only []) ++
    updating s w options q compares (if compares && !w.made.isEmpty then w.made else w.columns)

/-- **A model of the kind `incremental`** (MAT/incremental.sql:72-180). A view is dropped and the table is made, whatever the flag says. `copy_partitions` with `merge` stops after the pre-hooks.

意味: 増分更新のモデルについて、dbt のすること。`q` は、その実行でコンパイルされたクエリ。`dest` は、書き込む列で、途中のテーブルと比べたときは、途中のテーブルの列（on_schema_change.sql:76）。 -/
def incremental (s : Settings) (w : World) (q : String) : Plan :=
  let updates := w.stands != .absent && w.stands != .view && !refreshes s w
  hooksInside s.pre ++
    (if s.partition.any (·.copies) && s.strategy == .merge then stopping "copy_partitions needs insert_overwrite or microbatch" else only []) ++
    (if !updates then when_ (w.stands == .view || (w.stands != .absent && !w.replaceable)) [.drop s.this] ++ create s true q
     else update s w (optionsClause s.tempOptions) q) ++
    hooksInside s.post ++ grants s w "table" (w.stands != .absent) ++ docs s ++ when_ (updates && s.onChange != .ignore) [.drop s.temp]

/-! ## Batches -/

/-- **One batch of a `microbatch` model is a run of the incremental materialization** (CORE/task/run.py:651-703) with other settings: the pre-hooks belong to the first batch only, the post-hooks to the last (run.py:1077-1083), and once a batch has made the
table, no later one is a full refresh (run.py:904-993, dbt/materializations/incremental/microbatch.py:104-122). The code is compiled again for each batch (run.py:597-620).

意味: `microbatch` のモデルの、バッチ 1 つの設定。`first` は最初のバッチであること、`last` は最後のバッチであること。バッチ 1 つについて dbt のすることは、この設定での `incremental` である。 -/
def Settings.batch (s : Settings) (first last : Bool) : Settings :=
  { s with pre := if first then s.pre else [], post := if last then s.post else [], fullRefresh := if first then s.fullRefresh else some false }

/-- 意味: `event_time` の宣言されたテーブル `table` の代わりに、バッチの本文に書かれるもの（BQ の adapters/bigquery/relation.py:145-153、dbt/adapters/base/relation.py:294-303）。`start` と `stop` は、期間の始まりと終わりの書き方。dbt は、引用符で囲んだ時刻を書く。

例: `start` は `'2024-05-01 00:00:00+00:00'`。 -/
def windowed (table field start stop : String) : String :=
  "(select * from " ++ table ++ " where cast(" ++ field ++ " as timestamp) >= " ++ start ++ " and cast(" ++ field ++ " as timestamp) < " ++ stop ++ ")"

/-! ## Seeds -/

/-- **A seed** (GL/materializations/seeds/seed.sql:1-63, MAT/seed.sql:1-40). The table that is there is dropped first, whether or not a full refresh is asked. For a file without rows the table is made by a statement of its own.

意味: 種のファイルについて、dbt のすること。`seedCreation` は、行の無いファイルのときに、テーブルを作る文。 -/
def seed (s : Settings) (w : World) : Plan :=
  let options := [Step.job [.statement ("alter table " ++ s.this ++ " set" ++ optionsClause s.options)]]
  hooksOutside s.pre ++ hooksInside s.pre ++ (if w.stands == .view then stopping "a view stands under the name of the seed" else when_ (w.stands == .table) [.drop s.this]) ++
    only ((if s.seedRows then .load s.this else .job [.statement s.seedCreation]) :: options) ++ grants s w "table" (w.stands != .absent) ++ docs s ++ hooksInside s.post ++ hooksOutside s.post

/-! ## Materialized views -/

/-- 意味: マテリアライズドビューを作る文（BQ/relations/materialized_view/create.sql:1-11）。 -/
def materializing (s : Settings) (q : String) : Part :=
  .statement ("create materialized view if not exists " ++ s.this ++ ((s.partition.map fun p => "\n" ++ p.clause).getD "") ++ (if s.cluster.isEmpty then "" else "\ncluster by " ++ ", ".intercalate s.cluster) ++ optionsClause s.options ++ "\nas " ++ q)

/-- 意味: いまあるものを、マテリアライズドビューに置き換える文の並び（GL/relations/replace.sql:7-50）。1 つのジョブで送る。「なし」は、書いていない場合。テーブルは、名前を変えて残してから、消す。`backup` は、変えた名前。 -/
def replacing (s : Settings) (q : String) : Stands → Option (List Part)
  | .materialized => some [.statement ("drop materialized view if exists " ++ s.this), materializing s q]
  | .view => some [.statement ("drop view if exists " ++ s.this), materializing s q]
  | _ => none

/-- **A materialized view** (GL/materializations/models/materialized_view.sql:1-121). With one there and no change of the settings dbt refreshes it, and does **not** look whether the query changed. With `on_configuration_change: continue` and a change it sends no hook inside a transaction.

意味: マテリアライズドビューについて、dbt のすること。「なし」は、書いていない場合（テーブルか外部テーブルの上に作る）。 -/
def materializedView (s : Settings) (w : World) (q : String) : Option Plan :=
  let around (main : List Part) : Plan :=
    hooksOutside s.pre ++ hooksInside s.pre ++ only [.job main] ++ grants s w "materialized view" (w.stands != .absent) ++ docs s ++ hooksInside s.post ++ hooksOutside s.post
  if w.stands == .absent then some (around [materializing s q])
  else if refreshes s w || w.stands != .materialized then (replacing s q w.stands).map around
  else match w.changed with
    | .none => some (around [.statement ("call bq.refresh_materialized_view(" ++ "'" ++ s.this.replace "`" "" ++ "')")])
    | .options new => some (byPolicy around [.statement ("alter materialized view " ++ s.this ++ " set" ++ optionsClause new)])
    | .rebuild => (replacing s q .materialized).map (byPolicy around)
where
  byPolicy (around : List Part → Plan) (main : List Part) : Plan :=
    if s.onConfiguration == "apply" then around main
    else if s.onConfiguration == "continue" then hooksOutside s.pre ++ hooksOutside s.post
    else hooksOutside s.pre ++ stopping "the settings of the materialized view changed, and on_configuration_change does not say apply or continue"

/-! ## Snapshots -/

/-- 意味: いまの時刻の式。 -/
def clock : String := "current_timestamp()"

/-- 意味: 2 つの式が等しいこと（BQ/utils/equals.sql:1-7）。 -/
def equals (nulls : Bool) (a b : String) : String := if nulls then "(" ++ a ++ " is not distinct from " ++ b ++ ")" else "(" ++ a ++ " = " ++ b ++ ")"

/-- 意味: 記録の識別子の式（MAT/snapshot.sql:1-6）。 -/
def hashed (args : List String) : String := "to_hex(md5(concat(" ++ ", '|',".intercalate (args.map fun a => "coalesce(cast(" ++ a ++ " as string), '')") ++ ")))"

namespace SnapshotSettings

/-- 意味: キーの式と、それに付ける名前（GL/materializations/snapshots/helpers.sql:303-312）。 -/
def fields (u : SnapshotSettings) : List (String × String) :=
  if u.isList then u.keys.zipIdx.map fun x => (x.1, "dbt_unique_key_" ++ toString (x.2 + 1)) else u.keys.map (·, "dbt_unique_key")

def fieldText (u : SnapshotSettings) : String := ", ".intercalate (u.fields.map fun x => x.1 ++ " as " ++ x.2)

/-- 意味: 記録とクエリの行を結び付ける条件（helpers.sql:315-326）。 -/
def joined (u : SnapshotSettings) (nulls : Bool) : String :=
  if u.isList then " and ".intercalate (u.fields.map fun x => equals nulls ("snapshotted_data." ++ x.2) ("source_data." ++ x.2)) else "snapshotted_data.dbt_unique_key = source_data.dbt_unique_key"

/-- 意味: 結び付く行の有無を調べる列（helpers.sql:329-344）。 -/
def first (u : SnapshotSettings) : String := if u.isList then "dbt_unique_key_1" else "dbt_unique_key"

/-- 意味: 開いている記録の終わりの式（helpers.sql:296-300）。 -/
def openEnd (u : SnapshotSettings) : String := "coalesce(nullif(" ++ u.updatedAt ++ ", " ++ u.updatedAt ++ "), " ++ u.currentEnd.getD "null" ++ ")"

/-- 意味: 識別子の式（GL/materializations/snapshots/strategies.sql:74-75、178-179）。 -/
def scd (u : SnapshotSettings) : String := hashed (u.keys ++ [u.updatedAt])

/-- 意味: 行が変わったという条件（strategies.sql:70-72、159-176）。`source` は、クエリの列。`columns` は、いまのテーブルの列。`check` で、比べる列のどれかがテーブルに無ければ、いつも真になる。 -/
def changed (u : SnapshotSettings) (source columns : List String) : String :=
  match u.check with
  | none => "(snapshotted_data." ++ u.validFrom ++ " < source_data." ++ u.updatedAt ++ ")"
  | some which =>
    let cs := which.getD source
    if cs.any (!columns.contains ·) then "(TRUE)" else
    "(" ++ " or ".intercalate (cs.map fun c =>
      let old := "snapshotted_data." ++ quoted c
      let new := "source_data." ++ quoted c
      old ++ " != " ++ new ++ " or (((" ++ old ++ " is null) and not (" ++ new ++ " is null)) or ((not " ++ old ++ " is null) and (" ++ new ++ " is null)))") ++ ")"

/-- 意味: テーブルを作る文のクエリ（helpers.sql:237-252）。 -/
def built (u : SnapshotSettings) (q : String) : String :=
  "select *,\n  " ++ u.scd ++ " as " ++ u.scdId ++ ",\n  " ++ u.updatedAt ++ " as " ++ u.updatedColumn ++ ",\n  " ++ u.updatedAt ++ " as " ++ u.validFrom ++ ",\n  " ++ u.openEnd ++ " as " ++ u.validTo ++
    (if u.recordsDeletes then ",\n  'False' as " ++ u.isDeleted else "") ++ "\nfrom (\n" ++ q ++ "\n) sbq"

/-- 意味: 途中のテーブルのクエリ（helpers.sql:41-230）。`source` はクエリの列、`columns` はいまのテーブルの列。 -/
def staged (u : SnapshotSettings) (this : String) (nulls : Bool) (source columns : List String) (q : String) : String :=
  let deletes := u.invalidates || u.recordsDeletes
  let changed := u.changed source columns ++ (if u.recordsDeletes then " or snapshotted_data." ++ u.isDeleted ++ " = 'True'" else "")
  let isOpen := match u.currentEnd with
    | some v => "(" ++ equals nulls u.validTo v ++ " or " ++ u.validTo ++ " is null)"
    | none => u.validTo ++ " is null"
  let gone := "\n  from snapshotted_data left join deletes_source_data as source_data on " ++ u.joined nulls ++ "\n  where source_data." ++ u.first ++ " is null" ++
    (if u.recordsDeletes then "\n  and not (snapshotted_data." ++ u.isDeleted ++ " = 'True' and snapshotted_data." ++ u.validTo ++ (match u.currentEnd with | some v => " = " ++ v | none => " is null") ++ ")" else "")
  "with snapshot_query as (\n" ++ q ++ "\n),\nsnapshotted_data as (\n  select *, " ++ u.fieldText ++ "\n  from " ++ this ++ "\n  where " ++ isOpen ++
    "\n),\ninsertions_source_data as (\n  select *, " ++ u.fieldText ++ ", " ++ u.updatedAt ++ " as " ++ u.updatedColumn ++ ", " ++ u.updatedAt ++ " as " ++ u.validFrom ++ ", " ++ u.openEnd ++ " as " ++ u.validTo ++ ", " ++ u.scd ++ " as " ++ u.scdId ++
    "\n  from snapshot_query\n),\nupdates_source_data as (\n  select *, " ++ u.fieldText ++ ", " ++ u.updatedAt ++ " as " ++ u.updatedColumn ++ ", " ++ u.updatedAt ++ " as " ++ u.validFrom ++ ", " ++ u.updatedAt ++ " as " ++ u.validTo ++ "\n  from snapshot_query\n),\n" ++
    (if deletes then "deletes_source_data as (\n  select *, " ++ u.fieldText ++ "\n  from snapshot_query\n),\n" else "") ++
    "insertions as (\n  select 'insert' as dbt_change_type, source_data.*" ++ (if u.recordsDeletes then ", 'False' as " ++ u.isDeleted else "") ++
    "\n  from insertions_source_data as source_data left outer join snapshotted_data on " ++ u.joined nulls ++ "\n  where snapshotted_data." ++ u.first ++ " is null or (snapshotted_data." ++ u.first ++ " is not null and (" ++ changed ++
    "))\n),\nupdates as (\n  select 'update' as dbt_change_type, source_data.*, snapshotted_data." ++ u.scdId ++ (if u.recordsDeletes then ", snapshotted_data." ++ u.isDeleted else "") ++
    "\n  from updates_source_data as source_data join snapshotted_data on " ++ u.joined nulls ++ "\n  where (" ++ changed ++ ")\n)" ++
    (if deletes then ",\ndeletes as (\n  select 'delete' as dbt_change_type, source_data.*, " ++ clock ++ " as " ++ u.validFrom ++ ", " ++ clock ++ " as " ++ u.updatedColumn ++ ", " ++ clock ++ " as " ++ u.validTo ++
      ", snapshotted_data." ++ u.scdId ++ (if u.recordsDeletes then ", snapshotted_data." ++ u.isDeleted else "") ++ gone ++ "\n)" else "") ++
    (if u.recordsDeletes then ",\ndeletion_records as (\n  select 'insert' as dbt_change_type, " ++ String.join (source.map fun c => (if columns.contains c then "snapshotted_data." else "source_data.") ++ quoted c ++ ", ") ++
      (if u.isList then String.join (u.fields.map fun x => "snapshotted_data." ++ x.1 ++ " as " ++ x.2 ++ ", ") else "snapshotted_data.dbt_unique_key as dbt_unique_key, ") ++
      clock ++ " as " ++ u.validFrom ++ ", " ++ clock ++ " as " ++ u.updatedColumn ++ ", snapshotted_data." ++ u.validTo ++ " as " ++ u.validTo ++ ", " ++ hashed [u.scdId, clock] ++ " as " ++ u.scdId ++ ", 'True' as " ++ u.isDeleted ++ gone ++ "\n)" else "") ++
    "\nselect * from insertions\nunion all\nselect * from updates" ++ (if deletes then "\nunion all\nselect * from deletes" else "") ++ (if u.recordsDeletes then "\nunion all\nselect * from deletion_records" else "")

/-- 意味: 記録を閉じ、加える `MERGE`（GL/materializations/snapshots/snapshot_merge.sql:7-34）。`dest` は、書き込む列。途中のテーブルの列から、dbt が途中で使うものを除いた、その順である（snapshot.sql:49-70）。 -/
def merged (u : SnapshotSettings) (this temp : String) (nulls : Bool) (dest : List String) : String :=
  let end_ := "DBT_INTERNAL_DEST." ++ u.validTo
  "merge into " ++ this ++ " as DBT_INTERNAL_DEST\nusing " ++ temp ++ " as DBT_INTERNAL_SOURCE\non DBT_INTERNAL_SOURCE." ++ u.scdId ++ " = DBT_INTERNAL_DEST." ++ u.scdId ++ "\nwhen matched and " ++
    (match u.currentEnd with | some v => "(" ++ equals nulls end_ v ++ " or " ++ end_ ++ " is null)" | none => end_ ++ " is null") ++
    " and DBT_INTERNAL_SOURCE.dbt_change_type in ('update', 'delete')\n  then update set " ++ u.validTo ++ " = DBT_INTERNAL_SOURCE." ++ u.validTo ++
    "\nwhen not matched and DBT_INTERNAL_SOURCE.dbt_change_type = 'insert'\n  then insert (" ++ listed dest ++ ")\n  values (" ++ listed dest ++ ")"

end SnapshotSettings

/-- **A snapshot** (GL/materializations/snapshots/snapshot.sql:1-109). Over anything that is no table dbt stops before the hooks. It asks for the columns of what it is about to run before it runs it (line 82), and with the strategy `check` for those of the query.

意味: `snapshot` について、dbt のすること。`source` は、クエリの列。`w.made` は、途中のテーブルの列から、dbt が途中で使うものを除いたもの。`w.differs` は、テーブルに無い列があること。 -/
def snapshot (s : Settings) (u : SnapshotSettings) (w : World) (source : List String) (q : String) : Plan :=
  let empty (x : String) := Step.ask ("select * from (" ++ x ++ "\n) as __dbt_sbq where false limit 0")
  let bare := { s with contract := none }
  (if w.stands != .absent && w.stands != .table then stopping "something that is no table stands under the name of the snapshot" else only []) ++ hooksOutside s.pre ++ hooksInside s.pre ++
    (if w.stands == .absent then only [empty (u.built q), .job (headed s ++ [.statement (creation bare (optionsClause s.options) s.this (u.built q))])]
     else
      let text := u.staged s.this w.nulls source w.columns q
      only ((if u.check.isSome || u.recordsDeletes then [empty q] else []) ++ [.job (headed s ++ [.statement (creation bare (optionsClause s.tempOptions) s.temp text)])] ++
        (if w.differs then [.columns s.this] else []) ++ [empty text, .job [.statement (u.merged s.this s.temp w.nulls w.made)]])) ++
    grants s w "table" (w.stands != .absent) ++ docs s ++ hooksInside s.post ++ when_ (w.stands == .table) [.drop s.temp] ++ hooksOutside s.post

/-! ## Every node -/

/-- 意味: dbt のすること、または、ここに書いていない場合の名前。 -/
inductive Answer where
  | plan (p : Plan)
  | uncovered (which : String)
  deriving DecidableEq, Repr

/-- **What dbt sends for a node.** Every node and every state of the warehouse has an answer.

意味: 設定 `s` のノードについて、倉庫が `w` のときに、dbt のすること。`q` は、その実行でコンパイルされたクエリ。`source` は、その列（`snapshot` だけが使う）。 -/
def sends (s : Settings) (w : World) (source : List String) (q : String) : Answer :=
  match s.foreign with
  | some why => .uncovered why
  | none =>
    if s.ingestion then .uncovered "a table partitioned by the time of ingestion"
    else match s.kind with
    | .ephemeral => .plan (only [])
    | .table => .plan (table s w q)
    | .view => .plan (view s w q)
    | .incremental => if s.strategy == .microbatch then .uncovered "a microbatch model: which batches a run has is in no artifact (`Settings.batch` says what each of them sends)" else .plan (incremental s w q)
    | .seed => .plan (seed s w)
    | .snapshot => match s.snapshot with
      | none => .uncovered "a snapshot with a strategy of the project"
      | some u => if s.contract.isSome then .uncovered "a snapshot with an enforced contract" else .plan (snapshot s u w source q)
    | .materializedView => match materializedView s w q with
      | some p => .plan p
      | none => .uncovered "a materialized view over a table or an external table of the same name"

/-- 意味: `on-run-start` か `on-run-end` のフックを、1 つずつジョブとして送ること（CORE/task/run.py:1157-1256）。空のものは送らない。1 つ失敗すれば、残りは送らない。 -/
def projectHooks (texts : List String) : Plan := only ((texts.filter (!·.isEmpty)).map fun t => .job [.raw t])

/-! ## Which of the three compile results a run sends -/

/-- **Which compile result holds the query of a run.** dbt compiles the project again in every run; the query is that of the result compiled in the same state: with the flag, without it and with the table there, or without both (`is_incremental`, GL/materializations/models/incremental/is_incremental.sql:1-13).

意味: 実行で使われるクエリ。`creation`、`update`、`refresh` は、3 つのコンパイル結果のもの。 -/
def queryOf (s : Settings) (w : World) (creation update refresh : String) : String :=
  if w.flag then refresh else if s.kind == .incremental && w.stands == .table && !refreshes s w then update else creation

/-! ## What holds of the steps -/

/-- 題名: 同じ名前に、ビューでないものがあり、全件更新を求めていなければ、dbt は、ビューを作る文を送らずに止まる

変数:
* `s` — ビューのモデルの設定
* `w` — 倉庫。例: 同じ名前のテーブルがある
* `q` — クエリ -/
theorem view_stops {s : Settings} {w : World} (q : String) (h1 : w.stands ≠ .absent) (h2 : w.stands ≠ .view) (hf : refreshes s w = false) :
    (view s w q).steps = (hooksInside s.pre).steps ∧ (view s w q).stops.isSome = true := by
  have e : (w.stands != Stands.absent && w.stands != Stands.view) = true := by simp [h1, h2]
  unfold view
  simp [e, hf, Plan.steps_append, Plan.stops_append, hooksInside, only, stopping]

/-- 題名: 同じ名前に何も無いか、ビューがあれば、ビューのモデルで、dbt は自分から止まらない

変数:
* `s` — ビューのモデルの設定
* `w` — 倉庫
* `q` — クエリ -/
theorem view_goes_on {s : Settings} {w : World} (q : String) (h : w.stands = .absent ∨ w.stands = .view) : (view s w q).stops = none := by
  have hg : ∀ b, (grants s w "view" b).stops = none := fun b => by unfold grants; split <;> rfl
  have e : (w.stands != Stands.absent && w.stands != Stands.view) = false := by rcases h with h | h <;> simp [h]
  unfold view
  simp [e, Plan.stops_append, hooksInside, only, when_, hg, docs]

/-- **A model of the kind `table` needs no premise about what stands under its name** (MAT/table.sql:20-22): whatever is no table is dropped, a materialized view, an external table or a snapshot of BigQuery too, and dbt goes on.

題名: 種類が `table` のモデルでは、同じ名前にテーブルでないものがあれば、dbt は、それを消してから進む

変数:
* `s` — モデルの設定
* `w` — 倉庫。例: 同じ名前の外部テーブルがある
* `q` — クエリ -/
theorem table_drops {s : Settings} {w : World} (q : String) (h1 : w.stands ≠ .absent) (h2 : w.stands ≠ .table) : .drop s.this ∈ (table s w q).steps ∧ (table s w q).stops = none := by
  have hg : ∀ b, (grants s w "table" b).stops = none := fun b => by unfold grants; split <;> rfl
  have e : (w.stands != Stands.absent && w.stands != Stands.table) = true := by simp [h1, h2]
  unfold table create
  constructor
  · simp [e, Plan.steps_append, Plan.stops_append, hooksInside, only, when_]
  · simp [Plan.stops_append, hooksInside, only, when_, hg, docs]

/-- **A snapshot stops before it sends anything** over whatever is no table (GL/materializations/snapshots/snapshot.sql:16-18). So the report asks that nothing of the kind stands there (`Adapter.snapshotOverPremise`).

題名: `snapshot` では、同じ名前にテーブルでないものがあれば、dbt は、何も送らずに止まる

変数:
* `s`、`u` — `snapshot` の設定
* `w` — 倉庫。例: 同じ名前のビューがある
* `source`、`q` — クエリの列とクエリ -/
theorem snapshot_stops {s : Settings} {u : SnapshotSettings} {w : World} (source : List String) (q : String) (h1 : w.stands ≠ .absent) (h2 : w.stands ≠ .table) :
    (snapshot s u w source q).steps = [] ∧ (snapshot s u w source q).stops.isSome = true := by
  have e : (w.stands != Stands.absent && w.stands != Stands.table) = true := by simp [h1, h2]
  unfold snapshot
  simp [e, Plan.steps_append, Plan.stops_append, stopping]

/-- **What a run of a view model needs to find.** A statement about what earlier runs left, so one to confirm outside. It speaks of the start of the run, before every hook: dbt looks once, before
`on-run-start` (dbt/task/run.py:1308-1319). So a pre-hook of the model that drops a table of its name does not help: dbt still stops, and the run fails.

意味: ビューのモデルについて、同じ名前の下に何かがあれば、それがビューであるか、全件更新を求めていること。`w` は、どのフックよりも前の、実行の初めの倉庫。 -/
def ViewStands (s : Settings) (w : World) : Prop := w.stands = .absent ∨ w.stands = .view ∨ refreshes s w = true

/-- **The premise says exactly when dbt does not stop by itself.** Nothing less is enough, and nothing more is asked.

題名: ビューのモデルで、dbt が自分から止まらないのは、同じ名前の下に何も無いか、ビューがあるか、全件更新を求めているとき、かつそのときだけである

述べていないこと: 送る文が成功すること。

変数:
* `s` — ビューのモデルの設定
* `w` — どのフックよりも前の倉庫
* `q` — クエリ -/
theorem view_ends_iff {s : Settings} {w : World} (q : String) : (view s w q).stops = none ↔ ViewStands s w := by
  have hg : ∀ b, (grants s w "view" b).stops = none := fun b => by unfold grants; split <;> rfl
  constructor
  · intro h
    by_cases h1 : w.stands = .absent
    · exact .inl h1
    by_cases h2 : w.stands = .view
    · exact .inr (.inl h2)
    cases h3 : refreshes s w with
    | true => exact .inr (.inr h3)
    | false => have := (view_stops q h1 h2 h3).2; rw [h] at this; cases this
  · rintro (h | h | h)
    · exact view_goes_on q (.inl h)
    · exact view_goes_on q (.inr h)
    · unfold view
      cases e : (w.stands != Stands.absent && w.stands != Stands.view) <;> simp [h, Plan.stops_append, hooksInside, only, when_, hg, docs]

/-- 題名: ビューの上に作る増分更新のモデルは、全件更新を求めていなくても、テーブルを作る

変数:
* `s` — 増分更新のモデルの設定
* `w` — 倉庫。例: 同じ名前のビューがある
* `q` — クエリ -/
theorem incremental_over_view {s : Settings} {w : World} (q : String) (h : w.stands = .view) (hc : (s.partition.any (·.copies) && s.strategy == .merge) = false) :
    Step.drop s.this ∈ (incremental s w q).steps ∧ Step.job (maxPartition s q ++ headed s ++ [.statement (creation s (optionsClause s.options) s.this q)]) ∈ (incremental s w q).steps := by
  unfold incremental
  simp [h, hc, Plan.steps_append, Plan.stops_append, hooksInside, only, when_, create]

end Flowtract.Whole.Dbt
