import Flowtract.Cli
import Flowtract.Rejections
import Flowtract.Schema
import Flowtract.Assess.Lookup
import Flowtract.Adapter.Update
import Flowtract.GoogleSql.Settings

/-!
# Flowtract.Adapter — from the compiled artifact of a framework to the common graph

Flowtract does not read Dataform or dbt project sources and does not run their compilers.
Its input is the **official compiled artifact** the framework's own CLI wrote. The reading
rules — one set per framework, `Flowtract.Adapter.Dataform` and `Flowtract.Adapter.Dbt` —
are definitions of this specification over the JSON value of the artifact
(`Flowtract.Adapter.Json`) and are run as they are. They produce an `Extraction`: the nodes
with their names, kinds, aliases, declared dependencies and compiled SQL, plus the declared
sources. For an incremental node they also deliver the declaration of the update
(`RawIncremental`: the compiled incremental query, the strategy and the unique key as
written, the update these mean by the mapping rule of `Flowtract.Adapter.Update`, and
whether the project declares that the table is never rebuilt), and for every node the
declared features that have no formal meaning (`RawNode.declaredUnsupported`).

This module is what is common to the frameworks:

* **Phase E1 reads; it does not analyse SQL.** An extraction carries the compiled SQL as
  text and no list of references found in it. The references are found when the SQL is
  analysed (phase E2); `toGraph` therefore takes that analysis as a parameter (`refs`, from
  an SQL text to the references in it) and the checks of this module that can be made at
  reading time are defined on the extraction alone.
* `problems` lists the defects of an extraction, and `normalize` turns a consistent one
  into the framework-neutral `Dependency.Graph`. Rejected — never repaired — are: a table,
  view or incremental node without compiled SQL, a node name used twice, a declared
  dependency that is neither a node nor a source, a name that is both a node and a source,
  an incremental node whose declaration of the update is missing or has no compiled
  incremental query (nothing is filled in; the creation query is never used as the
  incremental one), a declaration of an update on a node that is not incremental, and
  declared dependencies that cannot be ordered — a dependency cycle (`normalize_ok_iff`,
  `incomplete_incremental_rejected`, `dependencyOrder_sound`, `normalize_acyclic`). A node
  of another kind (a snapshot, a test, …) needs no SQL: it is carried so that
  nothing a table depends on is dropped, and is never supported. The SQL of an operation is a list of statements and no query.
* The digest of a node covers its whole definition: its kind, the creation query, the
  declaration of the update with both the declaration as written and the mapped update,
  and the declared features without formal meaning (`Definition`, `normalize_nodes`).
* A declared feature without formal meaning, a node kind that is not table, view,
  incremental or operation, and an update that the mapping rule gives no formal meaning make the node
  unsupported in the graph: the verification is never established
  (`unsupported_node_rejected`, `declared_unsupported_rejected`, `mapped_other_rejected`)
  and the report names the node and the feature (`Flowtract.declared_unsupported_located`).
  It is unsupported (exit code 4), not unusable input: the artifact was read, and says
  something the semantics does not cover.
* The target is identified at reading time by the rule of the verification
  (`resolveTarget`, `resolveTarget_toGraph`), and its closure over the declared
  dependencies is computed and checked (`targetClosure`, `targetClosure_sound`). That
  closure follows the declared dependencies of the tables' own definitions. It is **not**
  everything that determines a table: an action that is not a dependency of the table —
  an operation, a hook, a statement run before or after another node's query — can write
  it, and E1 does not analyse such SQL. The nodes outside the closure that are not
  supported nodes are listed for the caller (`outsideUnanalysed`,
  `outsideUnanalysed_complete`); whether one of them writes a table of the closure is not
  known (`Flowtract.TrustBoundary`).
* The framework the invocation names is compared with the framework of the extraction
  before anything is processed (`declared_framework_checked`); a mismatch is unusable
  input, never processed on a guess.
* Nothing after that check reads the framework: `normalize` does not
  (`normalize_neutral`), and the verifications see only the graph, so two extractions
  with the same content give the same result whatever framework they came from
  (`verification_framework_independent`).
* A request whose artifact is missing or rejected is never accepted
  (`rejected_artifact_blocks_verification`).

**Limits of what E1 establishes about dependencies.** The declared dependencies are what
the artifact lists. For Dataform that list is the union over both queries and the
operations around them. For dbt it is computed with the creation branch: it is complete
for `ref()` but can miss a `source()` used only in the incremental branch, and it never
contains the node's reference to its own table. E1 does not repair this and does not claim
that the closure over declared dependencies is the closure of what the SQL reads: that
every reference in the SQL is a declared dependency is checked when the SQL is analysed
(`Dependency.checkClosure`, `nodeOk`), and a node whose incremental query reads an
undeclared table is rejected there.

**Trust boundary.** That the artifact says what the framework would run, that the reading
rules know every field that changes what a node does for the tool versions that were
examined, and the transport of the artifact into the JSON value (file reading and parsing
in the Rust shell, conversion in the executable) are not established by any theorem here
(`Flowtract.TrustBoundary`).
-/

namespace Flowtract.Adapter

open Flowtract Flowtract.Dependency

/-- What the artifact declares about the update of an incremental node: the declaration as
written, and the update it means by the mapping rule of the framework.

意味: 増分更新のノードについて、成果物が宣言している内容。コンパイル済みの増分クエリ、宣言された
方式の名前とキー（書かれたまま）、その宣言が対応づけの規則（`Flowtract.Adapter.Update`）で表す更新、
全件更新を許すかどうかの宣言からなる。実行時の指定（今回の実行が全件更新かどうか）は含まない。

例: Dataform の増分テーブルで `uniqueKey: ["order_id"]`、方式の宣言なし、`protected` なし。更新は
列 `order_id` をキーとする「キーによる更新と追加」、全件更新は「許される」。 -/
structure RawIncremental where
  /-- The compiled incremental query; `none` if the artifacts given do not have it. Dataform
  writes both queries into its compiled result. A dbt compile result holds one of the two —
  which one depends on whether the table existed when the project was compiled — so for dbt
  the incremental query comes from a second compile result that the caller names. Without
  a second compile result the dbt reading does not produce an incremental node at all: the
  model is carried as a node of kind `other` (not read as an incremental node; a target
  whose closure contains it is unusable input), without this declaration
  (`Flowtract.Adapter.Dbt.nodeKind`). `none` here therefore means that a second compile
  result was given but has no compiled code for this node; such a node is rejected
  (`incomplete_incremental_rejected`), never guessed.

  意味: コンパイル済みの増分クエリ。与えられた成果物に無ければ「なし」。Dataform のコンパイル結果は
  作成のクエリと増分クエリの両方を持つ。dbt のコンパイル結果はどちらか一方だけなので、増分クエリは、
  呼び出し側が指定した 2 つ目のコンパイル結果から読む。2 つ目のコンパイル結果が与えられていない
  ときは、dbt の読み取りは増分更新のノードを作らない（そのモデルは、種別「その他」の、対応範囲の
  外にあるノードになり、この宣言を持たない。`Flowtract.Adapter.Dbt.nodeKind`）。したがって、ここが
  「なし」になるのは、2 つ目が与えられたのに、そのノードのコードがそこに無いときである。その
  ノードを含む読み取り結果は受け付けられず（`incomplete_incremental_rejected`）、推測で補わない。 -/
  query : Option String
  /-- The declared update strategy, by the name the artifact gives it; `none` if none is
  declared. dbt: `incremental_strategy`. Dataform: `incrementalStrategy`.

  意味: 宣言された更新の方式の名前（成果物に書かれたまま）。宣言が無ければ「なし」。
  例: dbt の `merge`、`insert_overwrite`。Dataform の `INCREMENTAL_STRATEGY_UNSPECIFIED`。 -/
  strategy : Option String
  /-- The declared unique key, as written. dbt: `unique_key`. Dataform: `uniqueKey`.

  意味: 宣言されたキー（成果物に書かれたままの形）。例: 一覧 `order_id`。 -/
  uniqueKey : DeclaredKey
  /-- The update the declaration means by the mapping rule of the framework
  (`dataformUpdate`, `dbtUpdate`); the key columns are names, as written.

  意味: 宣言が、フレームワークの対応づけの規則で表す更新。キーの列は名前のまま持つ。 -/
  update : DeclaredUpdate
  /-- Whether the project declares that the table is never rebuilt (Dataform `protected`,
  dbt `full_refresh: false`). A declaration of the project, never a setting of a run.

  意味: プロジェクトが、このテーブルを全件更新で作り直さないと宣言しているかどうか。実行の指定
  ではない。 -/
  fullRefresh : Pipeline.FullRefresh
  /-- The compiled query of the explicit full refresh, as written, where the artifacts
  hold one of its own; `none`: the full refresh runs the creation query. Dataform rebuilds
  with the creation query of its one artifact (`none`). dbt renders the model again under
  the full-refresh flag, so for a dbt model whose full refresh is allowed this is the
  compiled code of the same node in the compile result made with `--full-refresh` — kept
  as written also when it equals the creation query (that an equal query needs no proof of
  its own is `Verify.Program.goals_without_refresh`). A dbt model that is never rebuilt
  (`full_refresh: false`) has `none`. Without that compile result a dbt model whose full
  refresh is allowed is not read as an incremental node at all
  (`Flowtract.Adapter.Dbt.nodeKind`).

  意味: 明示的な全件更新のコンパイル済みクエリ（書かれたまま）。成果物が、作成のクエリとは別に
  持つときだけ「あり」。「なし」は、全件更新が作成のクエリを評価することを表す。Dataform は「なし」
  （一つの成果物の作成のクエリで作り直す）。dbt は、全件更新の指定のもとでモデルをもう一度展開する
  ので、全件更新が許されているモデルでは、`--full-refresh` を付けたコンパイル結果の同じノードの
  コンパイル済みコードを、作成のクエリと同じであってもそのまま持つ。作り直さないと宣言された
  （`full_refresh: false`）モデルは「なし」。全件更新のコンパイル結果が与えられていないとき、全件
  更新が許されている dbt のモデルは、増分更新のノードとして読み取られない。
  例: 全件更新のときだけ全期間を読み直すモデルの、全期間を読むクエリ。 -/
  refresh : Option String := none
  /-- The declaration from which the statement of the update is written
  (`UpdateStatement.jobs`).

  意味: 更新の文を書くもとになる宣言（方法、条件、分割の宣言など）。ツールが既存のテーブルに送る文を、
  ここから書く。例: `MERGE` のキーと、更新先を絞る条件。 -/
  statement : UpdateStatement := .unknown "not declared"
  deriving DecidableEq, Repr

/-- Which rows a materialized view may show, by its declaration.

意味: マテリアライズドビューが、どの時点の行を返してよいと宣言されているか。
* `current` — 読んだ時点の行だけ（古さの許容が無い）。
* `older` — もとのテーブルの、いまより前の内容からの行を返してよい（`max_staleness` など）。もとのテーブルごとに、時点が違ってもよい。
* `olderByPartition` — そのうえ、ビューが分割されていて、パーティションごとに、時点が違ってもよい。 -/
inductive Freshness where
  | current | older | olderByPartition
  deriving DecidableEq, Repr

/-- The compiled definition of a node: what its digest covers.

意味: ノードのコンパイル済みの定義。識別値（ダイジェスト）を計算する対象で、ノードの種別、作成の
クエリのコンパイル済み SQL、増分更新のノードならその宣言（増分クエリ、書かれたままの方式とキー、
対応づけた更新、全件更新を許すかどうか）、意味を定めていない宣言された機能の一覧、クエリのまわりで
送る SQL、NULL を許さないと宣言された列、古い分割の行が消える期限を設定するか。

例: 種別は増分更新、作成の SQL `SELECT … FROM stg.orders`、増分クエリ、キー `order_id` の宣言。 -/
structure Definition where
  /-- 意味: ノードの種別。 -/
  kind : NodeKind
  /-- 意味: テーブルを作るクエリのコンパイル済み SQL。無ければ「なし」。 -/
  createSql : Option String
  /-- 意味: 増分更新の宣言。増分更新でないノードでは「なし」。 -/
  incremental : Option RawIncremental
  /-- 意味: 意味を定めていない宣言された機能の一覧（名前と、書かれた内容）。 -/
  declaredUnsupported : List (String × String)
  /-- 意味: 実行の種類ごとに送るジョブ。 -/
  runs : Runs
  /-- 意味: テーブルを作る文に列の一覧が書かれるとき、その列（名前、型、NULL を許さないか）。書かれなければ空。 -/
  contract : List ContractColumn
  /-- 意味: このノードのテーブルに設定する期限で、どの行が消えうるか。 -/
  expires : Schema.Expiry
  /-- 意味: マテリアライズドビューが、どの時点の行を返してよいか。 -/
  serves : Freshness
  /-- 意味: テーブルを作るのが SQL でなくプログラムであるとき、そのプログラムを表す文字列。無ければ「なし」。 -/
  external : Option String := none
  deriving DecidableEq, Repr

/-- A column named by the `PARTITION BY` or `CLUSTER BY` of a statement that creates a table.

意味: 分割かクラスタ化の句が挙げる列。`types` は、その句が受け付ける型の名前。`RANGE` は、要素の型によらない。`splits` は、分割の句の列であるときの、日付か時刻で分けること。

例: 句 `DATE(created_at)` の列は、名前が `created_at`、型が `DATETIME` と `TIMESTAMP`。 -/
structure LayoutColumn where
  /-- 意味: 句に書かれた、列の名前。例: `created_at`。 -/
  name : String
  /-- 意味: 句が受け付ける型の名前。例: `TIMESTAMP`。 -/
  types : List String
  /-- 意味: 分割の句の列なら、日付か時刻で分ける分割かどうか（整数の範囲で分けるなら「いいえ」）。クラスタ化の句の列なら「なし」。 -/
  splits : Option Bool := none
  deriving DecidableEq, Repr

/-- **Which other entries of the project write a table that a node writes beside its own**, by their turn in a run. It only explains readings; no rule rests on it.

意味: ノードが自分のもののほかに書くテーブル `table` を、同じ実行で書くプロジェクトのほかの要素の名前。`names` は、ノードがそのテーブルをほかの要素と分け合うとき（`RawNode.shared`）の、そのすべて。`before` は、どのモデルよりも先に
書くもの。`perhaps` は、そのノードより先に書くかどうかが分からないもの。`unseen` は、実行するもののすべては成果物から分からず（`Writer.unclear`）、このテーブルを先に書くかもしれないもの。宣言された依存でそのノードを待つものと、文が変換される閉包のノードは、含まない。 -/
structure BesideWriters where
  table : String
  names : List String
  before : List String
  perhaps : List String
  unseen : List String := []
  deriving DecidableEq, Repr

/-- 意味: プロジェクトの要素の文 1 つのうち、キーか行の期限について、読み切れないか、ここで読まないもの。

* `entry` — 要素の名前
* `always` — どのモデルよりも先か後に動く要素で、いつも名前を挙げること
* `kind` — 種類
* `statement` — 1 行に書いた文の全体。`kind` が `hidden` なら、成果物に無い理由（`Writer.unseen`）
* `tables` — 関わるテーブル。分からなければ、空 -/
structure UnreadStatement where
  entry : String
  always : Bool := false
  kind : GoogleSql.Unread
  statement : String := ""
  tables : List String := []
  deriving DecidableEq, Repr

/-- What the reading extracts about one node.

意味: フレームワーク（Dataform または dbt）の公式のコンパイル結果から、ノード一つについて
読み取った内容。名前、種別、別名、宣言された依存先、コンパイル済み SQL、増分更新の宣言、意味を
定めていない宣言された機能。SQL の中の参照は含まない（SQL の解析は E2 で行う）。

例: 名前 `p.mart.sales`、種別はテーブル、依存先 `p.stg.orders`、コンパイル済み SQL
`SELECT ... FROM p.stg.orders` のノード。 -/
structure RawNode where
  name : String
  /-- 意味: ノードの種別。読み取りの規則が知らない種別は、当てはめずに「その他」（成果物に書かれた
  種別の名前つき）とする。例: テーブル。宣言をすべて読めた dbt の `snapshot` は増分更新、読めないものは「その他」。 -/
  kind : NodeKind
  aliases : List String
  /-- 意味: このノードが依存すると宣言されている相手の名前の一覧。例: `p.stg.orders`。 -/
  declaredDeps : List String
  /-- The compiled SQL of the query that creates the node's table, as written in the
  artifact; `none` if the artifact has none for this node. For an incremental node this is
  the creation query (first run and full refresh); the incremental query and the rest of
  the declaration are in `incremental`.

  意味: コンパイル結果に書かれている、このノードのテーブルを作るクエリのコンパイル済み SQL。
  コンパイル結果にこのノードの SQL がなければ「なし」。増分更新のノードでは作成のクエリ（初回の
  作成と全件更新に使う）で、増分クエリとそのほかの宣言は `incremental` に持つ。 -/
  compiledSql : Option String
  /-- The declaration of the update of an incremental node; `none` for every other node.
  A node of kind incremental without it, or without its incremental query, is rejected
  (`incrementalProblem`).

  意味: 増分更新のノードの、更新についての宣言。増分更新でないノードでは「なし」。種別が増分更新
  なのにこれが無い、または増分クエリが欠けているノードは、受け付けられない。 -/
  incremental : Option RawIncremental := none
  /-- Features the artifact declares for this node that have no formal meaning, each with
  its name and what is declared, as written. The reading rules list here every key of the
  node that is classified as such a feature and has a value other than its default, and
  every key they do not know (`Flowtract.Adapter.Policy`).

  意味: 成果物がこのノードについて宣言している機能のうち、形式的な意味を定めていないものの一覧
  （名前と、宣言されている内容。書かれたまま）。分割の複製、実行時にしか決まらないフック
  などと、読み取りの規則が知らないキーが当たる。一つでもあれば、そのノードは「対応範囲外」になる。
  例: （`max_staleness`、`INTERVAL 1 HOUR`）。 -/
  declaredUnsupported : List (String × String) := []
  /-- 意味: 宣言された依存のうち、実行の順序だけを決めるもの（Dataform の、無効にされていないアサーション）。このノードの SQL は、その結果を
  読まない。依存閉包には入らず、前提にも結論にも使わない。例: `p.checks.orders_unique`。 -/
  ordering : List String := []
  /-- The rest of `declaredDeps` is what the artifact declares.

  意味: `declaredDeps` のうち、成果物に宣言は無いが、SQL に名前があり、それを作るノードが、宣言された依存をたどって必ず先に終わるものと、宣言されたソース（`Adapter.impliedNodes`）。 -/
  implied : List String := []
  /-- 意味: `declaredDeps` のうち、ノードがテーブルとして作って残すもの。このノードが始まるときには、必ず在る。ビューは入らない。 -/
  standing : List String := []
  /-- 意味: ノードの SQL が名前を挙げるテーブルのうち、それを作るノードが必ず後に動き、前までの実行が残した内容として読むもの（`Adapter.pastNodes`）。その内容は、名前に ` (before)` を付けたノードとして `declaredDeps` にある。 -/
  past : List String := []
  /-- 意味: 前までの実行が残した内容を表すノード（`Adapter.pastNode`）で、テーブルが無い実行では、読むノードが先に、行の無いテーブルとして作るとしたこと。ほかのノードでは、偽。 -/
  begun : Bool := false
  /-- 意味: 前までの実行が残した内容を表すノードで、実行するもののすべては成果物から分からず（`Writer.unclear`）、もとのテーブルに、読むノードより先に書かないとは言えない要素。ほかのノードでは、空。 -/
  mayWrite : List String := []
  /-- 意味: 前までの実行が残した内容を表すノードで、もとのテーブルに書くものが読むノードの後に動く順序の、間に入る要素。順序は、これらも同じ実行で動くときにだけ決まる。ほかのノードでは、空。 -/
  between : List String := []
  /-- 意味: ノードの SQL が名前を挙げるテーブルのうち、作るノードとの順序が決まっていないもの（`Adapter.drawnNodes`）。ノードが見る内容は、`Adapter.seenName` の名前のノードが表す。例: `p.mart.orders`。 -/
  drawn : List String := []
  /-- 意味: 前までの実行が残した内容を表すノードで、それを読むノードと、テーブルを作るノードとの順序が決まっていないこと。ほかのノードでは、偽。 -/
  unsure : Bool := false
  /-- 意味: ツールが SQL に書く、このノードのテーブルの名前（引用符を含む）。例: `` `p.mart.t` ``。 -/
  relation : String := ""
  /-- What the tool sends for the node, per path.

  意味: 実行の種類ごとに送るジョブ。クエリの前後に実行する SQL は、書かれたまま、送る順にここにある。
  何も宣言されていなければ、本体の文だけである。 -/
  runs : Runs := {}
  /-- 意味: このノードのテーブルを作る文に書かれる列の一覧（強制される dbt の契約）。書かれなければ空。NULL を許さない
  列に NULL を書き込む実行は失敗する。例: `order_id int64 not null`。 -/
  contract : List ContractColumn := []
  /-- 意味: 契約の主キーを、このノードのテーブルを作る文に書く形にしたもの（`contractColumns`）。無ければ空。 -/
  keys : List String := []
  /-- 意味: 契約の外部キー。解析する文には書かれない。すべてのノードを読んだ後に、文が加えるキーと同じ規則で確かめる（`Translate.keyFault?`）。 -/
  foreign : List ForeignKey := []
  /-- 意味: ツールが、テーブルかビューを作る前にクエリの列と比べる列の一覧（強制される dbt の契約）。比べなければ空。ビューでは、`contract` と違い、作る文には書かれない。 -/
  compared : List ContractColumn := []
  /-- The partition expiration the node gives its table: the rows of a partition that is old enough can disappear at any time.

  意味: このノードのテーブルに設定する期限（パーティションの有効期限）で、どの行が消えうるか。消えうる行は、いつ消えてもよいものとして
  扱う（`Translate.losing`、`Translate.Script.commands`）。分割か日数が分からなければ、どの行も消えうる。 -/
  expires : Schema.Expiry := .never
  /-- The program that makes the table, where the artifact has a program and no SQL. Flowtract gives the program no meaning:
  the text only identifies it, and the rows of the table are those an external contract permits.

  意味: テーブルを作るのが SQL でなくプログラム（dbt の Python のモデル、独自の方法で実体化するモデル、Dataform の実行時にコンパイルされるテーブル）で
  あるとき、そのコードと、成果物にある入力の設定を書いた文字列。Flowtract は、その中身に意味を与えない。識別にだけ使う。
  SQL から作るノードでは「なし」。例: Python のコード `def model(dbt, session): …`。 -/
  external : Option String := none
  /-- 意味: テーブルを作る文の、分割とクラスタ化の句が挙げる列。Dataform のテーブルと、dbt のテーブル、増分更新のモデル、マテリアライズドビューが持つ。クエリが
  その列を、書ける型で出力しなければ、作成は毎回失敗する。例: `created_at`、`DATE`。 -/
  layout : List LayoutColumn := []
  /-- **What the settings say of the table, as the text of the creating statement says it.** The analyzer reads it there (`creationText`, `RawNode.wholeText`), so that a setting that
  is no valid SQL is refused, and what is known of the partitioning, the clustering and the rounding after the creation is what the settings declare, in the same form as what any other
  statement declares. What the other options mean is not read from the text: the demand for a partition filter is `filterOn`, the expiration is `expires`, and the rest are premises.

  意味: テーブルを作る文の、列の一覧の後に書く、分割とクラスタ化の句。無ければ空。断られる値は書かない。
  例: ` partition by day cluster by customer_id`。 -/
  clauses : String := ""
  /-- 意味: テーブルかビューを作る文の `OPTIONS` に書く設定の、名前と、SQL の式としての値の文字列。断られる値は書かない。例: `description` と `'orders'`。 -/
  options : List (String × String) := []
  /-- 意味: 前後の文が無いテーブルを作る文が、クエリを括弧で囲むこと。dbt のテーブルがそうである。例: 末尾に `;` のあるクエリは、囲むと文にならない。 -/
  wrapped : Bool := false
  /-- 意味: このノードのテーブルが、読む問い合わせに絞り込みを要求するとき、その分割の列。要求しないとき、列が分からないときは「なし」。
  例: `created_at`。 -/
  filterOn : Option String := none
  /-- 意味: このノードのテーブルに、設定（Dataform の `additionalOptions` の `default_rounding_mode`）が既定の丸め方を付けること。作成の文には `clauses` として載る。
  文を読まないノード（1 つの問い合わせだけのもの）のテーブルを、LIKE や COPY の元にするときに使う。 -/
  rounds : Bool := false
  /-- 意味: マテリアライズドビューが、どの時点の行を返してよいか。ほかの種別では、いつも `current`。 -/
  serves : Freshness := .current
  /-- 意味: ツールが、増分更新の方法で作るノードであること。種別が増分更新のモデルのほか、常に作り直すので表として読む dbt のモデルでも真である。
  前から名前に在るものの扱いが、種別が表のモデルと違う（`incrementalOverPremise`）。 -/
  updates : Bool := false
  /-- 意味: このノードが作る、ジョブの後にも残る関数のうち、成果物が名前を述べているもの（dbt の節 `functions`）。操作の SQL が定義する関数は、
  ここではなく、その SQL から見つける（`RawNode.defines`）。例: `p.mart.js_len`。 -/
  defined : List String := []
  /-- 意味: 前後の文が書く、このノードのものでないテーブルのうち、プロジェクトのどのノードも作らず、名前の紛らわしくないもの。変換は、対象のほかに、
  このテーブルへの書き込みを、ノードの文として読む（`besideNodes`）。例: 監査の記録を書くフックの `p.log.audit`。 -/
  beside : List String := []
  /-- 意味: `beside` のうち、プロジェクトのほかの要素の SQL の文字列にも、読まれるだけとは分からない所に名前のあるもの（`Writer.writes`）。変換は、読むたびに、宣言された列を持つ任意の行が在るとする。 -/
  shared : List String := []
  /-- 意味: `beside` のうち、このノードの CREATE OR REPLACE TABLE と、プロジェクトのほかの要素のものとで、書かれた分割とクラスタ化の句が違うもの。 -/
  unlike : List String := []
  /-- 意味: `beside` があるとき、プロジェクトのほかの要素のうち、実行するものが成果物からすべては分からないものの名前。例: Python のモデル。 -/
  unseen : List String := []
  /-- 意味: `beside` のテーブルごとの、それを書くか、無ければ作る要素の名前。このノードも含む。文に名前を挙げるのに使う。 -/
  sharedBy : List (String × List String) := []
  /-- 意味: このノードが、ビューの前後に送る文だけを持つもの（`besideNodes`）なら、そのビューの名前。ほかのノードでは「なし」。例: `p.mart.v`。 -/
  sentFor : Option String := none
  /-- 意味: プロジェクトのどれかの要素の文か、強制される契約が、テーブルに宣言するキー（`declaredKeys`）。そのテーブルとの組。実行の前から在るかもしれないものとして、変換が、文の後に行を確かめる。 -/
  known : List (String × GoogleSql.TableKey) := []
  /-- 意味: このノードのテーブルの外部キーのうち、このノードの始まりには、もう無いと扱うもの（`GoogleSql.endedText`）。指すテーブルが、この実行で先に作り直され、それからこのノードの最初の文までの間に、ほかのどの要素も、同じキーを宣言し直さないと、順序から分かるもの（`Adapter.renews`）。 -/
  gone : List GoogleSql.TableKey := []
  /-- 意味: `keyedBy` のうち、このノードの前に動くとも、後に動くとも、成果物の述べる順序から分からないほかの要素が、宣言するキー。そのテーブルとの組。このノードの文のどの間にも、現れうる（`Adapter.anytime_entries`）。 -/
  anytime : List (String × GoogleSql.TableKey) := []
  /-- 意味: 宣言されたキー（`known`）のある、このノードが書くテーブルのうち、プロジェクトのほかの要素の SQL の文字列にも、読まれるだけとは分からない所に名前のあるもの（`Writer.writes`）。主キーも、最初の文の前に確かめる（`GoogleSql.Tree.Scope.firstChecks`）。 -/
  rewritten : List String := []
  /-- 意味: `known` の外部キーのうち、このノードが読むだけのテーブルのもので、プロジェクトのノードが作るか書くテーブルを指すもの。どちらのテーブルも、このノードの依存先である。どのノードも、キーのあるテーブルを書かないので、読むこのノードが、最初の文の前に確かめる。 -/
  readKeys : List (String × GoogleSql.TableKey) := []
  /-- 意味: プロジェクトの要素の文か契約が、テーブルに宣言するか引き継がせるキー（`declaredKeys`）。要素の名前、テーブル、キーの組。 -/
  keyedBy : List (String × String × GoogleSql.TableKey) := []
  /-- 意味: プロジェクトの要素の文のうち、キーか行の期限について、読み切れないか、ここで読まないもの（`Writer.keysUnread`）。 -/
  keysUnread : List UnreadStatement := []
  deriving DecidableEq, Repr

/-- 意味: `known` のうち、最初の文の前にもう無いと扱うもの（`gone`）を除いたもの。 -/
def RawNode.knownFirst (n : RawNode) : List (String × GoogleSql.TableKey) := n.known.filter fun x => !(x.1 == n.name && n.gone.contains x.2)

/-- 意味: プロジェクトのほかの要素が、このノードの文が書くテーブルに宣言するキーと、そのテーブル。ノードの文が作り直しても、その要素が、後でまた加えうる。`others` は、自分のテーブルのほかに、文が書くもの。ビューと、プログラムが作るテーブルでは、空とする。 -/
def RawNode.lateOn (n : RawNode) (others : List String) : List (String × GoogleSql.TableKey) :=
  if n.kind.computed || n.external.isSome then [] else
    ((n.keyedBy.filter fun x => x.1 != n.sentFor.getD n.name && (x.2.1 == n.name || others.contains x.2.1)).map (·.2)).eraseDups

/-- 意味: `RawNode.lateOn` を、前後の文が書くほかのテーブルについて求めたもの。操作では、書くテーブルが、文を読んで分かる（`Translate.operationStep`）。 -/
def RawNode.late (n : RawNode) : List (String × GoogleSql.TableKey) := n.lateOn n.beside

/-- What an entry of the artifact makes a run send, as text. Every entry has one, also those of which no node is read.

意味: 成果物の要素 1 つが、実行で送ると書いている SQL の文字列。ノードとして読まない要素、対応範囲の外にある要素、プログラムが作るテーブルでも、前後に送るものを持つ。`hidden` は、要素が
実行するもののすべては、ここから分からないこと。

例: Python のモデル `m2` では、その `pre-hook` の文字列と、`hidden` が真。 -/
structure Writer where
  name : String
  texts : List String
  hidden : Bool := false
  /-- 意味: どのモデルよりも先に動く要素（dbt の `on-run-start` のフック）であること。 -/
  first : Bool := false
  /-- 意味: どのモデルよりも後に動く要素（dbt の `on-run-end` のフック）であること。 -/
  last : Bool := false
  /-- 意味: `hidden` の理由のうち、実行するものが `texts` に無いもの。`GoogleSql.unreadListText` の「what those run that」の後に続く英語。書き出されていない文が `texts` に在るだけなら、空。 -/
  unseen : List String := []
  /-- 意味: ツールの作る文が、`texts` に無いまま定義する、残る関数の名前（dbt の `functions` の要素）。例: `p.mart.js_len`。 -/
  defines : List String := []
  /-- 意味: `defines` の関数の本体の SQL。それが使うものを知るためにだけ読む。 -/
  bodies : List String := []
  deriving DecidableEq, Repr

/-- 意味: ノードを読み取った要素の名前。ビューの前後の文だけを持つノードでは、そのビューの名前。ほかでは、ノードの名前。 -/
def RawNode.origin (n : RawNode) : String := n.sentFor.getD n.name

/-- 意味: 依存のうち `names` にあるもの（テーブルを作らないアクション）を、読む依存から除く。そのうち `stops` に
あるもの（失敗すると、このノードが実行されないもの）を、順序だけの依存として挙げる。 -/
def RawNode.orderedBy (names stops : List String) (n : RawNode) : RawNode :=
  { n with declaredDeps := n.declaredDeps.filter (¬ names.contains ·), ordering := n.declaredDeps.filter stops.contains }

/-- 意味: ノードの、宣言された依存先の一覧を `deps` にしたもの。ほかは変えない。 -/
def RawNode.dependingOn (deps : List String) (n : RawNode) : RawNode := { n with declaredDeps := deps }

/-- 意味: ノードに、対応範囲の外にある理由を加えたもの（読む相手の宣言についての理由など）。 -/
def RawNode.withReasons (reasons : List (String × String)) (n : RawNode) : RawNode :=
  { n with declaredUnsupported := n.declaredUnsupported ++ reasons }

/-- 意味: 読み取ったノードの、コンパイル済みの定義（識別値を計算する対象）。 -/
def RawNode.definition (n : RawNode) : Definition :=
  ⟨n.kind, n.compiledSql, n.incremental, n.declaredUnsupported, n.runs, n.contract, n.expires, n.serves, n.external⟩

/-- A table made by a program has no SQL, and that is no defect. For a view or an incremental node the program is no substitute.

意味: 要るはずのコンパイル済み SQL が無いこと。プログラムが作るテーブルには、SQL が無くてよい。 -/
def RawNode.sqlMissing (n : RawNode) : Bool :=
  n.compiledSql.isNone && !(decide (n.kind = .table) && n.external.isSome)

theorem RawNode.sqlMissing_iff (n : RawNode) :
    n.sqlMissing = false ↔ n.compiledSql.isSome = true ∨ (n.kind = .table ∧ n.external.isSome = true) := by
  unfold RawNode.sqlMissing
  cases n.compiledSql <;> simp

/-- 意味: ノードの種別が、対応している種類（テーブル、ビュー、マテリアライズドビュー、増分更新、操作）かどうか。これらの種別の
ノードは、コンパイル済みの SQL を必ず持つ。操作の SQL は、テーブルを作る 1 つのクエリではなく、文の並びである。文が対応範囲に
あるか、操作がどのテーブルを書くかは、ここでは分からない。変換が、文を 1 つずつ読んで決める。

例: 操作（operation）は真。「その他」は偽。 -/
def supportedNodeKind (k : NodeKind) : Bool := k == .table || k == .view || k == .materializedView || k == .incremental || k == .operation

/-- 意味: ノードの種別を、報告のために文字にしたもの。「その他」は成果物に書かれた種別の名前。 -/
def kindName : NodeKind → String
  | .table => "table"
  | .view => "view"
  | .incremental => "incremental"
  | .materializedView => "materialized view"
  | .operation => "operation"
  | .other name => name

/-- 意味: ノードの更新の宣言が、対応づけの規則で「意味を定めていない」になったとき、そのことを
表す項目（`update method` と理由）。それ以外では空。 -/
def RawNode.updateUnsupported (n : RawNode) : List (String × String) :=
  (n.incremental.map (·.update.unsupported)).getD []

/-- Everything that puts a node outside the supported range, as far as the reading can
tell: its kind, the declared features without formal meaning, an update without formal
meaning.

意味: 読み取りの時点で分かる、このノードが対応範囲の外にある理由の一覧。種別が対応していない
（`node kind` と種別の名前）、意味を定めていない宣言された機能、意味を定めていない更新。空なら、
読み取りの時点では対応範囲の外にある理由が見つかっていない（SQL が対応範囲にあるかどうかは、
ここでは分からない）。

例: dbt の seed のノードでは（`node kind`、`seed`）。 -/
def RawNode.unsupported (n : RawNode) : List (String × String) :=
  (if supportedNodeKind n.kind then [] else [("node kind", kindName n.kind)]) ++
    n.declaredUnsupported ++ n.updateUnsupported

/-- A snapshot that could not be read has the kind `snapshot`, which alone would say that no snapshot is supported.

意味: 対応範囲の外にある理由（`unsupported`）を、示す順に並べたもの。種別は、ほかの理由の後に置く。

例: `hard_deletes` を読めない `snapshot` では、その設定が先で、（`node kind`、`snapshot`）が後。 -/
def RawNode.reasons (n : RawNode) : List (String × String) :=
  n.unsupported.filter (·.1 != "node kind") ++ n.unsupported.filter (·.1 == "node kind")

/-- 補助定理: 並べ替えても、理由は増えも減りもしない。 -/
theorem RawNode.mem_reasons (n : RawNode) (x : String × String) : x ∈ n.reasons ↔ x ∈ n.unsupported := by
  unfold RawNode.reasons
  rw [List.mem_append, List.mem_filter, List.mem_filter, ← and_or_left]
  cases h : x.1 == "node kind" <;> simp [bne, h]

/-- 意味: 順序だけの依存を分けても、対応範囲の外にある理由は変わらない。 -/
theorem RawNode.orderedBy_unsupported (names stops : List String) (n : RawNode) :
    (n.orderedBy names stops).unsupported = n.unsupported := rfl

/-- 題名: 理由を加えても、もとの理由は残り、加えた理由も挙がる

変数:
* `reasons` — 加える理由。例: 読む相手の宣言の知らないキー
* `n` — ノード。例: `p.mart.sales`
* `x` — 理由一つ。例: （`unknown key: region`、`"eu"`） -/
theorem RawNode.withReasons_unsupported (reasons : List (String × String)) (n : RawNode) (x : String × String) :
    x ∈ (n.withReasons reasons).unsupported ↔ x ∈ n.unsupported ∨ x ∈ reasons := by
  simp only [RawNode.unsupported, RawNode.withReasons, RawNode.updateUnsupported, List.mem_append]
  constructor
  · rintro ((h | h | h) | h)
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr h))
    · exact .inr h
    · exact .inl (.inr h)
  · rintro (((h | h) | h) | h)
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inr h
    · exact .inl (.inr (.inr h))

/-- The content of an extraction: what the verification is about.

意味: 読み取った内容のうち、検証の対象になる部分。ノードの一覧と、宣言されたソースの名前の
一覧。どのフレームワークから来たかは含まない。

例: ノード `p.mart.sales`、`p.stg.orders` とソース `p.raw.orders`。 -/
structure Content where
  /-- 意味: 読み取ったノードの一覧。 -/
  nodes : List RawNode
  /-- 意味: 宣言されたソース（パイプラインの外から与えられる入力テーブル）の名前の一覧。
  例: `p.raw.orders`。 -/
  sources : List String
  deriving DecidableEq, Repr

/-- What is extracted from the official compiled artifacts of one project.

意味: 一つのプロジェクトの公式のコンパイル結果から読み取ったもの全体。どのフレームワークか、
コンパイル結果を書いたツールの名前と版、そして検証の対象になる内容。

例: dbt（版 1.12.8）が書いたコンパイル結果から読み取った、ノード 2 個とソース 1 個。 -/
structure Extraction where
  framework : Cli.Framework
  /-- Name and version of the tool that wrote the artifact, as recorded in it. -/
  producer : String × String
  /-- 意味: 読み取ったもののうち、検証の対象になる内容（ノードとソース）。 -/
  content : Content
  deriving DecidableEq, Repr

/-- 意味: 読み取った内容を受け付けない理由の種類。コンパイル済み SQL のない（テーブル・ビュー・
増分更新の）ノード、同じ名前のノードの重複、ノードでもソースでもない依存先、ノードでもあり
ソースでもある名前、増分更新の宣言の欠落（宣言そのもの、増分クエリ）、増分更新でないノードに
付いた増分更新の宣言、宣言された依存を順に並べられないこと（循環）、のいずれか。

例: ノード `mart.sales` が、どこにもない `stg.customers` に依存すると宣言している。増分更新の
ノード `mart.sales` に、コンパイル済みの増分クエリが無い。 -/
inductive AdapterError where
  | missingCompiledSql (node : String)
  | duplicateNode (name : String)
  | danglingDependency (node dependency : String)
  | sourceIsNode (name : String)
  /-- 意味: 種別が増分更新なのに、増分更新の宣言が無い。 -/
  | missingIncrementalDeclaration (node : String)
  /-- 意味: 増分更新の宣言に、コンパイル済みの増分クエリが無い。 -/
  | missingIncrementalQuery (node : String)
  /-- 意味: 種別が増分更新でないノードに、増分更新の宣言が付いている。 -/
  | incrementalOnOtherKind (node : String)
  /-- 意味: 宣言された依存を、依存先が先に来る順に並べられない。`stuck` は並べられなかった
  ノード（循環の上にあるノードと、それらに依存するノード）。 -/
  | noDependencyOrder (stuck : List String)
  deriving DecidableEq, Repr

/-- 意味: ノード一つの、増分更新の宣言についての欠陥。欠陥が無ければ「なし」。種別が増分更新なら、
宣言があり、コンパイル済みの増分クエリがあること。種別が増分更新でなければ、宣言が無いこと。
欠けているものを補うことはしない。

例: 種別が増分更新で、宣言の増分クエリが「なし」なら「増分クエリが無い」。 -/
def incrementalProblem (n : RawNode) : Option AdapterError :=
  match n.incremental with
  | none =>
    if n.kind = .incremental then some (.missingIncrementalDeclaration n.name) else none
  | some inc =>
    if n.kind ≠ .incremental then some (.incrementalOnOtherKind n.name)
    else if inc.query.isNone then some (.missingIncrementalQuery n.name)
    else none

/-- 題名: ノードの増分更新の宣言に欠陥が無いのは、増分更新のノードには宣言があってほかのノードには無く、宣言に増分クエリがあるとき、かつそのときに限る

**増分更新の宣言に欠陥が無いのは、次のとき、ちょうどそのときである。** 種別が増分更新で
あることと宣言があることが一致し、宣言があるなら、コンパイル済みの増分クエリがある。

変数:
* `n` — 読み取ったノード。例: 増分更新のノード `mart.sales`
* `inc` — そのノードの増分更新の宣言。例: 増分クエリ、キー `order_id` の宣言
* `q` — コンパイル済みの増分クエリ。例: `SELECT … WHERE day > (SELECT MAX(day) FROM mart.sales)` -/
theorem incrementalProblem_none_iff (n : RawNode) :
    incrementalProblem n = none ↔
      (n.kind = .incremental ↔ n.incremental.isSome = true) ∧
        ∀ inc, n.incremental = some inc → ∃ q, inc.query = some q := by
  unfold incrementalProblem
  cases hi : n.incremental with
  | none => by_cases hk : n.kind = .incremental <;> simp [hk]
  | some inc =>
    by_cases hk : n.kind = .incremental
    · cases hq : inc.query <;> simp [hk, hq]
    · simp [hk]

/-- 意味: 読み取った内容に含まれるノードの名前の一覧。

例: `mart.sales`、`stg.orders`。 -/
def Content.names (e : Content) : List String := e.nodes.map (·.name)

/-! ## A dependency order of the declared dependencies -/

/-- 意味: 名前 `d` が、宣言されたソースであり、ノードの名前ではないこと（パイプラインの外から
与えられる入力）。 -/
def Content.external (e : Content) (d : String) : Bool :=
  e.sources.contains d && !e.names.contains d

/-- 意味: 名前の並び `S` が、読み取った内容の依存の順になっているかの検査。すべてのノードの名前が
`S` にあり、どのノードの宣言された依存先も、`S` の中でそのノードより前にあるか、ノードでない
ソースであること。

例: `stg.orders`、`mart.sales` の順は合格。逆の順は不合格。 -/
def orderOk (e : Content) (S : List String) : Bool :=
  e.names.all S.contains &&
    e.nodes.all fun n => n.declaredDeps.all fun d =>
      (S.contains d && decide (S.idxOf d < S.idxOf n.name)) || e.external d

/-- 意味: 並びを作る 1 回の走査。まだ並べていないノードのうち、宣言された依存先がすべて並べ
終わっているか外部の入力であるものを、成果物の順に、並びの後ろに足す。 -/
def orderPass (e : Content) (placed : List String) : List String :=
  e.nodes.foldl (fun acc n =>
    if !acc.contains n.name && n.declaredDeps.all (fun d => acc.contains d || e.external d)
    then acc ++ [n.name] else acc) placed

/-- 意味: 走査を、並びが伸びなくなるまで（多くとも `fuel` 回）繰り返す。 -/
def orderLoop (e : Content) : Nat → List String → List String
  | 0, placed => placed
  | fuel + 1, placed =>
    let next := orderPass e placed
    if next.length = placed.length then placed else orderLoop e fuel next

/-- 意味: 走査で並べられたノードの名前の並び（検査の前）。 -/
def orderCandidate (e : Content) : List String := orderLoop e e.nodes.length []

/-- A dependency order of all nodes over the declared dependencies, or `none`. The order is
found by repeated passes and is delivered only if it passes `orderOk`: what is guaranteed
about it rests on that check alone, not on how it was found.

意味: 宣言された依存について、すべてのノードを依存先が先に来る順に並べたもの。並べられなければ
「なし」。並びは走査で作り、検査 `orderOk` に通ったときだけ返す（保証は、作り方ではなく検査による）。

例: ノード `mart.sales`（依存先 `stg.orders`）と `stg.orders` なら、`stg.orders`、`mart.sales`。
互いに依存する 2 つのノードがあれば「なし」。 -/
def dependencyOrder (e : Content) : Option (List String) :=
  if orderOk e (orderCandidate e) then some (orderCandidate e) else none

/-! ### The same order, by tables

The definitions above search lists, which is what a reader checks. What runs keeps the names already placed in a set and the places in a table, and is proved equal (`dependencyOrder_run`). -/

/-- 意味: 名前が、集合 `sources` にあって、集合 `names` に無いこと。 -/
def outsideOf (sources names : Std.HashSet String) (x : String) : Bool := sources.contains x && !names.contains x

theorem outsideOf_eq (e : Content) : outsideOf (Assess.Lookup.setOf e.sources) (Assess.Lookup.setOf e.names) = e.external := funext fun x => by
  show ((Assess.Lookup.setOf e.sources).contains x && !(Assess.Lookup.setOf e.names).contains x) = _
  rw [Assess.Lookup.setOf_contains, Assess.Lookup.setOf_contains]; rfl

/-- 意味: `orderPass` と同じ走査。並べたものを、後ろが先の並びと、集合で持つ。 -/
def orderPassBy (outside : String → Bool) (nodes : List RawNode) (s : List String × Std.HashSet String) : List String × Std.HashSet String :=
  nodes.foldl (fun s n => if !s.2.contains n.name && n.declaredDeps.all (fun d => s.2.contains d || outside d) then (n.name :: s.1, s.2.insert n.name) else s) s

/-- 意味: `orderLoop` と同じ繰り返し。 -/
def orderLoopBy (outside : String → Bool) (nodes : List RawNode) : Nat → List String × Std.HashSet String → List String
  | 0, s => s.1.reverse
  | fuel + 1, s =>
    let next := orderPassBy outside nodes s
    if next.1.length = s.1.length then s.1.reverse else orderLoopBy outside nodes fuel next

/-- 意味: `dependencyOrder` と同じもの（`dependencyOrder_run`）。 -/
def dependencyOrderBy (e : Content) : Option (List String) :=
  let outside := outsideOf (Assess.Lookup.setOf e.sources) (Assess.Lookup.setOf e.names)
  let S := orderLoopBy outside e.nodes e.nodes.length ([], ∅)
  let at_ := Assess.Lookup.places S
  if e.nodes.all fun n => at_.contains n.name && n.declaredDeps.all fun d =>
      (match at_[d]?, at_[n.name]? with | some i, some j => decide (i < j) | _, _ => false) || outside d then some S else none

/-- 意味: 並びと集合の組 `s` が、並び `acc` を表すこと。 -/
private def Placed (s : List String × Std.HashSet String) (acc : List String) : Prop := s.1.reverse = acc ∧ ∀ x, s.2.contains x = acc.contains x

private theorem orderPassBy_eq (e : Content) : ∀ (nodes : List RawNode) {s : List String × Std.HashSet String} {acc : List String}, Placed s acc →
    Placed (orderPassBy e.external nodes s) (nodes.foldl (fun acc n => if !acc.contains n.name && n.declaredDeps.all (fun d => acc.contains d || e.external d) then acc ++ [n.name] else acc) acc)
  | [], _, _, h => h
  | n :: nodes, s, acc, h => by
    unfold orderPassBy
    simp only [List.foldl_cons, h.2]
    refine orderPassBy_eq e nodes ?_
    split
    · refine ⟨by simp [h.1], fun x => ?_⟩
      rw [Std.HashSet.contains_insert, h.2, List.contains_append, Bool.or_comm]
      congr 1
      rw [List.contains_cons, List.contains_nil, Bool.or_false]; exact Bool.beq_comm
    · exact h

private theorem orderLoopBy_eq (e : Content) : ∀ (fuel : Nat) {s : List String × Std.HashSet String} {acc : List String}, Placed s acc → orderLoopBy e.external e.nodes fuel s = orderLoop e fuel acc
  | 0, _, _, h => h.1
  | fuel + 1, s, acc, h => by
    have hp : Placed (orderPassBy e.external e.nodes s) (orderPass e acc) := orderPassBy_eq e e.nodes h
    have hl : (orderPassBy e.external e.nodes s).1.length = (orderPass e acc).length := by rw [← hp.1, List.length_reverse]
    have hl' : s.1.length = acc.length := by rw [← h.1, List.length_reverse]
    simp only [orderLoopBy, orderLoop, hl, hl', orderLoopBy_eq e fuel hp, h.1]

/-- 題名: 表で求めた依存の順は、定義どおりの依存の順と同じである -/
@[csimp] theorem dependencyOrder_run : @dependencyOrder = @dependencyOrderBy := by
  funext e
  unfold dependencyOrderBy dependencyOrder
  dsimp only
  rw [outsideOf_eq, orderLoopBy_eq e e.nodes.length (acc := []) ⟨rfl, fun _ => by simp⟩]
  change (if orderOk e (orderCandidate e) then _ else _) = _
  congr 1
  refine congrArg (· = true) ?_
  rw [orderCandidate]
  generalize orderLoop e e.nodes.length [] = S
  have hc : ∀ x, (Assess.Lookup.places S).contains x = S.contains x := fun x => by
    rw [Std.HashMap.contains_eq_isSome_getElem?, Assess.Lookup.places_get]; split <;> simp_all
  rw [Bool.eq_iff_iff]
  simp only [orderOk, Content.names, List.all_map, Bool.and_eq_true, List.all_eq_true, hc, Function.comp_def]
  have key : ∀ (n d : String), S.contains n = true → ((match (Assess.Lookup.places S)[d]?, (Assess.Lookup.places S)[n]? with | some i, some j => decide (i < j) | _, _ => false) =
      (S.contains d && decide (S.idxOf d < S.idxOf n))) := fun n d h => by
    rw [Assess.Lookup.places_get, Assess.Lookup.places_get, ite_eq_left h]
    cases S.contains d <;> simp
  constructor
  · rintro ⟨h1, h2⟩ n hn
    exact ⟨h1 n hn, fun d hd => by rw [key _ _ (h1 n hn)]; exact h2 n hn d hd⟩
  · intro h
    exact ⟨fun n hn => (h n hn).1, fun n hn d hd => by rw [← key _ _ (h n hn).1]; exact (h n hn).2 d hd⟩

/-- 題名: 依存の順が得られたなら、どのノードもその並びにあり、宣言された依存先はどれも並びの中でより前にあるか、ノードでないソースである

**依存の順が得られたなら、すべてのノードがその並びにあり、どのノードの宣言された依存先も、
並びの中でそのノードより前にあるか、ノードでないソースである。**

変数:
* `e` — 読み取った内容。例: ノード `mart.sales`、`stg.orders` とソース `raw.orders`
* `S` — 得られた依存の順。例: `stg.orders`、`mart.sales`
* `n` — 読み取ったノードの一つ。例: `mart.sales`
* `d` — そのノードの宣言された依存先。例: `stg.orders` -/
theorem dependencyOrder_sound (e : Content) (S : List String) (h : dependencyOrder e = some S) :
    (∀ n ∈ e.nodes, n.name ∈ S) ∧
      ∀ n ∈ e.nodes, ∀ d ∈ n.declaredDeps,
        (d ∈ S ∧ S.idxOf d < S.idxOf n.name) ∨ (d ∈ e.sources ∧ d ∉ e.names) := by
  unfold dependencyOrder at h
  split at h
  · rename_i hok
    cases h
    simp only [orderOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      List.contains_iff_mem, decide_eq_true_eq, Content.external, Bool.not_eq_true'] at hok
    refine ⟨fun n hn => hok.1 _ (List.mem_map.2 ⟨n, hn, rfl⟩), fun n hn d hd => ?_⟩
    rcases hok.2 n hn d hd with h1 | h2
    · exact Or.inl h1
    · refine Or.inr ⟨h2.1, fun hm => ?_⟩
      have h3 := h2.2
      rw [List.contains_iff_mem.2 hm] at h3
      cases h3
  · cases h

/-- 意味: 依存の順に並べられなかったノードの名前の一覧。 -/
def stuckNodes (e : Content) : List String :=
  e.names.filter fun n => !(orderCandidate e).contains n

/-- 題名: ノードの定義が同じなら、テーブルを作るプログラムも同じである

The program is part of what is identified: a changed program changes the definition and, through its rendering, the digest.

変数:
* `a`、`b` — 2 つのノード。例: コードを直す前と後の `py_order_counts` -/
theorem definition_external (a b : RawNode) (h : a.definition = b.definition) : a.external = b.external :=
  congrArg Definition.external h

/-- The defects of an extraction, in a fixed order.

意味: 読み取った内容の欠陥の一覧（決まった順）。コンパイル済み SQL の無い、対応している種別の
ノード、重複した名前、ノードでもソースでもない依存先、ノードでもあるソース、更新の宣言の欠落・
増分クエリの欠落・増分更新でないノードの宣言、依存の循環。空なら、内容は整合している
（`problems_eq_nil_iff`）。 -/
def problems (e : Content) : List AdapterError :=
  (e.nodes.filter fun n => supportedNodeKind n.kind && n.sqlMissing).map
      (fun n => .missingCompiledSql n.name) ++
  (e.names.filter fun n => decide (1 < e.names.count n)).map .duplicateNode ++
  (e.nodes.flatMap fun n =>
    (n.declaredDeps.filter fun d => !(e.names.contains d || e.sources.contains d)).map
      (.danglingDependency n.name)) ++
  (e.sources.filter e.names.contains).map .sourceIsNode ++
  e.nodes.filterMap incrementalProblem ++
  (if (dependencyOrder e).isSome then [] else [.noDependencyOrder (stuckNodes e)])

/-- A consistent extraction.

意味: 読み取った内容が整合していること。テーブル・ビュー・増分更新のどのノードにもコンパイル済み
SQL があり（テーブルでは、それを作るプログラムでもよい）、ノード名に重複がなく、宣言された依存先がすべてノードかソースであり、ノードでも
ソースでもある名前がなく、増分更新の宣言に欠落が無く（増分更新のノードには、増分クエリを含む
宣言があり、ほかのノードには宣言が無い）、宣言された依存を依存先が先に来る順に並べられること
（循環が無い）。

例: ノード `mart.sales`（依存先 `stg.orders`）、`stg.orders`（依存先 `raw.orders`）とソース
`raw.orders` からなり、両方のノードに SQL がある内容。 -/
structure Consistent (e : Content) : Prop where
  /-- Every table, view and incremental node has its compiled SQL; a table may have the program that makes it instead. -/
  compiled : ∀ n ∈ e.nodes, supportedNodeKind n.kind = true →
    n.compiledSql.isSome = true ∨ (n.kind = .table ∧ n.external.isSome = true)
  /-- No node name twice. -/
  unique : e.names.Nodup
  /-- Every declared dependency is a node or a declared source. -/
  resolved : ∀ n ∈ e.nodes, ∀ d ∈ n.declaredDeps, d ∈ e.names ∨ d ∈ e.sources
  /-- No name is both a node and a source. -/
  disjoint : ∀ s ∈ e.sources, s ∉ e.names
  /-- The declaration of the update is there, with its query, exactly for the incremental nodes. -/
  incremental : ∀ n ∈ e.nodes, incrementalProblem n = none
  /-- The declared dependencies can be ordered: there is no cycle. -/
  ordered : (dependencyOrder e).isSome = true

/-- 題名: 読み取った内容に欠陥が 1 つも挙がらないのは、内容が整合しているとき、かつそのときに限る

補助定理: 読み取った内容に欠陥が一つも挙がらないことは、その内容が整合していること
（`Consistent`）と同じである（`normalize_ok_iff` などの証明に使う）。

変数:
* `e` — 読み取った内容。例: ノード `mart.sales`、`stg.orders` とソース `raw.orders` -/
theorem problems_eq_nil_iff (e : Content) : problems e = [] ↔ Consistent e := by
  simp only [problems, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff,
    List.flatMap_eq_nil_iff, decide_eq_true_eq, Nat.not_lt, Bool.not_eq_true',
    Bool.not_eq_false, Bool.or_eq_true, List.contains_iff_mem,
    List.filterMap_eq_nil_iff, Bool.and_eq_true, not_and]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    refine ⟨fun n hn hk => ?_, ?_, h3, fun s hs hm => ?_, h5, ?_⟩
    · exact n.sqlMissing_iff.1 (Bool.eq_false_iff.2 (h1 n hn hk))
    · rw [List.nodup_iff_count]
      intro a
      by_cases ha : a ∈ e.names
      · exact h2 a ha
      · rw [List.count_eq_zero.2 ha]
        exact Nat.zero_le _
    · have := h4 s hs
      simp [hm] at this
    · cases ho : (dependencyOrder e).isSome with
      | true => rfl
      | false => simp [ho] at h6
  · intro hc
    refine ⟨⟨⟨⟨⟨fun n hn hk hs => ?_, fun a _ => ?_⟩, hc.resolved⟩, fun s hs => ?_⟩,
      hc.incremental⟩, by simp [hc.ordered]⟩
    · rw [n.sqlMissing_iff.2 (hc.compiled n hn hk)] at hs
      cases hs
    · exact List.nodup_iff_count.1 hc.unique a
    · simpa using hc.disjoint s hs

/-! ## The common graph -/

/-- The node of the common graph for an extracted node. `refs` is the analysis of SQL that
finds the references in a compiled SQL text (phase E2); `h` computes the digest of a
compiled definition.

意味: 読み取ったノードを、共通の依存グラフのノードに写したもの。名前・種別・別名・宣言された
依存先はそのまま。SQL の中の参照は、SQL の解析 `refs`（E2 の部品）が、作成のクエリと増分クエリの
コンパイル済み SQL から見つけたもの。全件更新のクエリを別に持つノードでは、その中の参照を、作成の
クエリの中の参照に加える（どちらも、自分のテーブルを見せない入力で評価するクエリであり、宣言
された依存先だけを読まなければならない。全件更新のときだけ読むテーブルを落とさない）。識別値は、コンパイル済みの定義から `h` で計算する。意味を
定めていない宣言された機能の一覧には、更新の宣言が「意味を定めていない」に対応づけられた場合の
項目を加える。SQL の無いノード（対応していない種別）の参照は空とする。 -/
def RawNode.toNode (refs : String → List String) (h : Definition → Digest) (n : RawNode) : Node :=
  { name := n.name, kind := n.kind, aliases := n.aliases, declaredDeps := n.declaredDeps
    sqlRefs := (n.compiledSql.map refs).getD [] ++
      (((n.incremental.bind (·.refresh)).map refs).getD [])
    sqlDigest := h n.definition
    incrementalRefs := (n.incremental.bind (·.query)).map refs
    declaredUnsupported := n.declaredUnsupported ++ n.updateUnsupported }

/-- The common graph of an extraction.

意味: 読み取った内容を、フレームワークによらない共通の依存グラフに写したもの。ノードとソースは
そのまま移す（`RawNode.toNode`）。

例: ノード `mart.sales`、`stg.orders` とソース `raw.orders` の内容から作った、同じノードと
ソースを持つ依存グラフ。 -/
def toGraph (refs : String → List String) (h : Definition → Digest) (e : Content) : Graph :=
  { nodes := e.nodes.map (RawNode.toNode refs h), sources := e.sources }

/-- 意味: 読み取った内容を、共通の依存グラフにする。欠陥が一つでもあれば、最初の欠陥を理由として
受け付けない（補修しない）。 -/
def normalizeContent (refs : String → List String) (h : Definition → Digest) (e : Content) :
    Except AdapterError Graph :=
  match problems e with
  | [] => .ok (toGraph refs h e)
  | p :: _ => .error p

/-- From an extraction to the common graph, or the first defect.

意味: 読み取ったものを確かめて共通の依存グラフにする。内容に欠陥があれば、直さずに最初の
欠陥を理由として返す。フレームワークの種類は見ない。

例: 整合した内容なら依存グラフが得られ、SQL のないテーブルのノードがあれば「コンパイル済み SQL が
ない」という理由が返る。 -/
def normalize (refs : String → List String) (h : Definition → Digest) (e : Extraction) :
    Except AdapterError Graph :=
  normalizeContent refs h e.content

/-- 題名: 読み取り結果が依存グラフとして受け付けられるのは内容が整合しているとき、かつそのときに限り、得られるグラフは内容をそのまま写したものである

**An extraction is accepted exactly if it is consistent**, and then the graph is the
graph of its content: nothing is added, dropped or repaired.

変数:
* `refs` — コンパイル済み SQL の中の参照を見つける解析（E2 の部品）。例: `SELECT … FROM stg.orders` から `stg.orders`
* `h` — ノードのコンパイル済みの定義から識別値を計算する関数。例: 正準な直列化の SHA-256
* `e` — 公式のコンパイル結果から読み取ったもの。例: dbt のコンパイル結果から読み取ったノード 2 個とソース 1 個
* `g` — 受け付けた結果として得られる共通の依存グラフ。例: ノード `mart.sales`、`stg.orders` とソース `raw.orders` のグラフ -/
theorem normalize_ok_iff (refs : String → List String) (h : Definition → Digest) (e : Extraction)
    (g : Graph) :
    normalize refs h e = .ok g ↔ Consistent e.content ∧ g = toGraph refs h e.content := by
  unfold normalize normalizeContent
  cases hp : problems e.content with
  | nil =>
    simp only [Except.ok.injEq]
    exact ⟨fun hg => ⟨(problems_eq_nil_iff _).1 hp, hg.symm⟩, fun hg => hg.2.symm⟩
  | cons p ps =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨hc, _⟩
    rw [(problems_eq_nil_iff _).2 hc] at hp
    cases hp

/-- 題名: コンパイル済み SQL の無いテーブル・ビュー・増分更新・操作のノードを含む読み取り結果は、プログラムが作るテーブルを除いて、受け付けられない

A table, view, incremental or operation node without compiled SQL is rejected. The one exception is a table for which the artifact has the program
that makes it (`RawNode.external`); a view or an incremental node with a program and no SQL is rejected as well.

変数:
* `refs` — コンパイル済み SQL の中の参照を見つける解析（E2 の部品）。例: `SELECT … FROM stg.orders` から `stg.orders`
* `h` — ノードのコンパイル済みの定義から識別値を計算する関数。例: 正準な直列化の SHA-256
* `e` — 公式のコンパイル結果から読み取ったもの。例: Dataform のコンパイル結果から読み取ったノード 2 個とソース 1 個
* `n` — 読み取ったノードのうち、種別がテーブル・ビュー・増分更新・操作で、コンパイル済み SQL のないもの。テーブルなら、それを作るプログラムも無い。例: SQL が書かれていないノード `stg.orders`
* `g` — 任意の依存グラフ（読み取ったものがこれとして受け付けられることはない）。例: ノード `mart.sales`、`stg.orders` のグラフ -/
theorem missing_sql_rejected (refs : String → List String) (h : Definition → Digest)
    (e : Extraction) (n : RawNode) (hn : n ∈ e.content.nodes)
    (hk : supportedNodeKind n.kind = true) (hs : n.compiledSql = none) (hp : n.kind = .table → n.external = none) (g : Graph) :
    normalize refs h e ≠ .ok g := fun hg => by
  rcases ((normalize_ok_iff refs h e g).1 hg).1.compiled n hn hk with h1 | ⟨h1, h2⟩
  · simp [hs] at h1
  · simp [hp h1] at h2

/-- 題名: ノードでもソースでもない依存先を宣言したノードを含む読み取り結果は、受け付けられない

A declared dependency that is neither a node nor a source is rejected.

変数:
* `refs` — コンパイル済み SQL の中の参照を見つける解析（E2 の部品）。例: `SELECT … FROM stg.orders` から `stg.orders`
* `h` — ノードのコンパイル済みの定義から識別値を計算する関数。例: 正準な直列化の SHA-256
* `e` — 公式のコンパイル結果から読み取ったもの。例: dbt のコンパイル結果から読み取ったノード 2 個とソース 1 個
* `n` — 読み取ったノードの一つ。例: ノード `mart.sales`
* `d` — そのノードが宣言している依存先で、ノードでもソースでもない名前。例: `stg.customers`
* `g` — 任意の依存グラフ（読み取ったものがこれとして受け付けられることはない）。例: ノード `mart.sales`、`stg.orders` のグラフ -/
theorem dangling_dependency_rejected (refs : String → List String) (h : Definition → Digest)
    (e : Extraction) (n : RawNode)
    (hn : n ∈ e.content.nodes) (d : String) (hd : d ∈ n.declaredDeps)
    (h1 : d ∉ e.content.names) (h2 : d ∉ e.content.sources) (g : Graph) :
    normalize refs h e ≠ .ok g := fun hg => by
  rcases ((normalize_ok_iff refs h e g).1 hg).1.resolved n hn d hd with h' | h'
  · exact h1 h'
  · exact h2 h'

/-- 題名: 受け付けたグラフの各ノードは、読み取ったノードの名前・種別・依存先をそのまま持ち、SQL の中の参照・識別値・意味を定めていない機能はそのノードの定義から得たものである

In an accepted graph every node is a node of the extraction, with its kind and its
declared dependencies unchanged, with the references the analysis finds in its compiled
SQL, with its declared features without formal meaning (to which an update without formal
meaning is added), and with the digest of its compiled definition.

**受け付けたグラフのどのノードも、読み取ったノードの一つであり、種別と宣言された依存先はその
ままで、SQL の中の参照は、解析がそのノードのコンパイル済み SQL から見つけたもの、識別値は、
コンパイル済みの定義（種別、作成の SQL、増分更新の宣言、意味を定めていない宣言された機能）から
計算した値である。** 意味を定めていない宣言された機能は落とさず、更新の宣言が「意味を定めて
いない」に対応づけられたときの項目を加える。

変数:
* `refs` — コンパイル済み SQL の中の参照を見つける解析（E2 の部品）。例: `SELECT … FROM stg.orders` から `stg.orders`
* `h` — ノードのコンパイル済みの定義から識別値を計算する関数。例: 正準な直列化の SHA-256
* `e` — 公式のコンパイル結果から読み取ったもの。例: Dataform のコンパイル結果から読み取ったノード 2 個とソース 1 個
* `g` — 受け付けた結果として得られる共通の依存グラフ。例: ノード `mart.sales`、`stg.orders` のグラフ
* `nd` — そのグラフのノードの一つ。例: `mart.sales`
* `n` — 対応する、読み取ったノード。例: 読み取った `mart.sales` -/
theorem normalize_nodes (refs : String → List String) (h : Definition → Digest) (e : Extraction)
    (g : Graph) (hg : normalize refs h e = .ok g) (nd : Node) (hnd : nd ∈ g.nodes) :
    ∃ n ∈ e.content.nodes, nd.name = n.name ∧ nd.kind = n.kind ∧
      nd.declaredDeps = n.declaredDeps ∧
      nd.sqlRefs = (n.compiledSql.map refs).getD [] ++
        (((n.incremental.bind (·.refresh)).map refs).getD []) ∧
      nd.sqlDigest = h n.definition ∧
      nd.incrementalRefs = (n.incremental.bind (·.query)).map refs ∧
      nd.declaredUnsupported = n.declaredUnsupported ++ n.updateUnsupported := by
  obtain ⟨_, rfl⟩ := (normalize_ok_iff refs h e g).1 hg
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hnd
  exact ⟨n, hn, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 題名: 受け付けたグラフの増分更新のノードには作成のクエリ・増分クエリ・更新の宣言がそろい識別値はそれらから計算され、ほかのノードには更新の宣言が無い

**For every incremental node of an accepted graph, the extraction delivered both
compiled queries and the declaration of the update, and the node's digest covers them.**
A node that is not incremental has no such declaration.

**受け付けたグラフの増分更新のノードには、必ず、作成のクエリと増分クエリの両方のコンパイル済み
SQL と、更新の宣言（書かれたままの方式とキー、対応づけた更新、全件更新を許すかどうか）がそろって
おり、ノードの識別値はそのすべてから計算されている。** グラフが記録する増分クエリの中の参照は、
解析がその増分クエリから見つけたものである。欠けたまま、または補われて受け付けられることは
ない。増分更新でないノードには、増分更新の宣言が無い。

変数:
* `refs` — コンパイル済み SQL の中の参照を見つける解析（E2 の部品）。例: `SELECT … FROM stg.orders` から `stg.orders`
* `h` — ノードのコンパイル済みの定義から識別値を計算する関数。例: 正準な直列化の SHA-256
* `e` — 公式のコンパイル結果から読み取ったもの。例: Dataform のコンパイル結果から読み取ったもの
* `g` — 受け付けた結果として得られる共通の依存グラフ。例: ノード `mart.sales`、`stg.orders` のグラフ
* `nd` — そのグラフのノードの一つ。例: 増分更新のノード `mart.sales`
* `n` — 対応する、読み取ったノード。例: 読み取った `mart.sales`
* `sql` — 作成のクエリのコンパイル済み SQL。例: `SELECT … FROM stg.orders`
* `inc` — 増分更新の宣言。例: 増分クエリ、キー `order_id` の宣言
* `q` — コンパイル済みの増分クエリ。例: `SELECT … WHERE day > (SELECT MAX(day) FROM mart.sales)` -/
theorem normalize_incremental_delivered (refs : String → List String) (h : Definition → Digest)
    (e : Extraction) (g : Graph)
    (hg : normalize refs h e = .ok g) (nd : Node) (hnd : nd ∈ g.nodes) :
    ∃ n ∈ e.content.nodes, nd.name = n.name ∧
      (nd.kind = .incremental →
        ∃ sql inc q, n.compiledSql = some sql ∧ n.incremental = some inc ∧
          inc.query = some q ∧
          nd.sqlDigest = h ⟨.incremental, some sql, some inc, n.declaredUnsupported, n.runs, n.contract, n.expires, n.serves, n.external⟩ ∧
          nd.incrementalRefs = some (refs q)) ∧
      (nd.kind ≠ .incremental → n.incremental = none) := by
  obtain ⟨hc, rfl⟩ := (normalize_ok_iff refs h e g).1 hg
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hnd
  have hinc := (incrementalProblem_none_iff n).1 (hc.incremental n hn)
  refine ⟨n, hn, rfl, fun hk => ?_, fun hk => ?_⟩
  · have hk' : n.kind = .incremental := hk
    have hsome := hinc.1.1 hk'
    have hsql : n.compiledSql.isSome = true :=
      (hc.compiled n hn (by simp [supportedNodeKind, hk'])).resolve_right fun hx => by
        have hx := hx.1
        rw [hk'] at hx
        cases hx
    cases hi : n.incremental with
    | none => simp [hi] at hsome
    | some inc =>
      obtain ⟨q, hq⟩ := hinc.2 inc hi
      cases hs : n.compiledSql with
      | none => simp [hs] at hsql
      | some sql =>
        refine ⟨sql, inc, q, rfl, rfl, hq, ?_, ?_⟩
        · show h n.definition = _
          simp [RawNode.definition, hk', hs, hi]
        · show (n.incremental.bind (·.query)).map refs = _
          simp [hi, hq]
  · have hk' : n.kind ≠ .incremental := hk
    cases hi : n.incremental with
    | none => rfl
    | some inc => exact absurd (hinc.1.2 (by simp [hi])) hk'

/-- 題名: 増分更新の宣言か増分クエリが欠けたノード、または増分更新でないのに宣言を持つノードを含む読み取り結果は、受け付けられない

**An incremental node whose declaration of the update is missing or has no compiled
incremental query is rejected**, and so is a declaration of an update on a node that is
not incremental. The query and the declaration are not filled in: no reuse of the creation
query as the incremental one. (One thing does have a default, in the reading rules and not
here: a project that does not declare whether a full refresh is possible is read as
`allowed` — the side on which more has to be verified. An absent full-refresh declaration
is therefore not a defect; an earlier form of this rule rejected it.)

**増分更新の宣言が欠けている、または増分クエリの無いノードを含む読み取り結果は、受け付けられ
ない。** 種別が増分更新なのに宣言が無い、コンパイル済みの増分クエリが無い、のいずれか、または
増分更新でないノードに宣言が付いている場合である。欠けている増分クエリや宣言を補うことはない
（作成のクエリを増分クエリとして使うこともない）。既定があるのは 1 点だけで、それは読み取りの
規則の側にある: 全件更新を許すかどうかをプロジェクトが宣言していなければ、「許される」と読む
（証明すべき範囲が広い側）。したがって、全件更新の宣言が無いことは欠陥ではない（以前の形の規則は
これを拒否していたが、宣言の意味を「実行時の指定」から「プロジェクトの宣言」に改めたときに
やめた）。

変数:
* `refs` — コンパイル済み SQL の中の参照を見つける解析（E2 の部品）。例: `SELECT … FROM stg.orders` から `stg.orders`
* `h` — ノードのコンパイル済みの定義から識別値を計算する関数。例: 正準な直列化の SHA-256
* `e` — 公式のコンパイル結果から読み取ったもの。例: dbt のコンパイル結果から読み取ったもの
* `n` — 読み取ったノードのうち、増分更新の宣言に欠陥のあるもの。例: 増分クエリを得られなかった `mart.sales`
* `inc` — そのノードの増分更新の宣言（あれば）。例: 増分クエリが「なし」の宣言
* `g` — 任意の依存グラフ（読み取ったものがこれとして受け付けられることはない）。例: ノード `mart.sales`、`stg.orders` のグラフ -/
theorem incomplete_incremental_rejected (refs : String → List String) (h : Definition → Digest)
    (e : Extraction) (n : RawNode)
    (hn : n ∈ e.content.nodes)
    (hbad : (n.kind = .incremental ∧ n.incremental = none) ∨
      ∃ inc, n.incremental = some inc ∧ (inc.query = none ∨ n.kind ≠ .incremental)) (g : Graph) :
    normalize refs h e ≠ .ok g := fun hg => by
  obtain ⟨hiff, hall⟩ := (incrementalProblem_none_iff n).1
    (((normalize_ok_iff refs h e g).1 hg).1.incremental n hn)
  rcases hbad with ⟨hk, hnone⟩ | ⟨inc, hi, hq | hk⟩
  · have := hiff.1 hk
    simp [hnone] at this
  · obtain ⟨q, hq'⟩ := hall inc hi
    rw [hq] at hq'
    cases hq'
  · exact hk (hiff.2 (by simp [hi]))

/-- 題名: 内容が同じ 2 つの読み取り結果は、枠組みが違っても、同じものに正規化される

**`normalize` does not read the framework**: only the content of the extraction.

変数:
* `refs` — コンパイル済み SQL の中の参照を見つける解析（E2 の部品）。例: `SELECT … FROM stg.orders` から `stg.orders`
* `h` — ノードのコンパイル済みの定義から識別値を計算する関数。例: 正準な直列化の SHA-256
* `e` — 一方の、コンパイル結果から読み取ったもの。例: Dataform のコンパイル結果から読み取ったもの
* `e'` — もう一方の、内容が `e` と同じ読み取り結果。例: 同じノードとソースを持つ、dbt のコンパイル結果から読み取ったもの -/
theorem normalize_neutral (refs : String → List String) (h : Definition → Digest)
    (e e' : Extraction)
    (hc : e.content = e'.content) : normalize refs h e = normalize refs h e' := by
  unfold normalize
  rw [hc]

/-! ## No cycle among the declared dependencies -/

/-- 題名: 依存グラフの辺はどれも、読み取ったノードの宣言された依存先から来る

補助定理: 共通の依存グラフの辺は、読み取ったノードの宣言された依存先から来る（`ordered_acyclic`
の証明に使う）。

変数:
* `refs` — コンパイル済み SQL の中の参照を見つける解析（E2 の部品）。例: `SELECT … FROM stg.orders` から `stg.orders`
* `h` — ノードのコンパイル済みの定義から識別値を計算する関数。例: 正準な直列化の SHA-256
* `e` — 読み取った内容。例: ノード `mart.sales`、`stg.orders`
* `a` — 辺の元のノードの名前。例: `mart.sales`
* `b` — 辺の先の名前。例: `stg.orders`
* `n` — 名前が `a` の、読み取ったノード。例: `mart.sales` -/
theorem toGraph_edge {refs : String → List String} {h : Definition → Digest} {e : Content}
    {a b : String} (he : Edge (toGraph refs h e) a b) :
    ∃ n ∈ e.nodes, n.name = a ∧ b ∈ n.declaredDeps := by
  obtain ⟨node, hf, hb⟩ := he
  obtain ⟨hname, hmem⟩ := find?_name hf
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hmem
  exact ⟨n, hn, hname, hb⟩

/-- 題名: 依存の順が得られた読み取り内容の依存グラフでは、どの名前も宣言された依存をたどって自分に戻らない

**依存の順が得られた読み取り結果の依存グラフには、宣言された依存をたどって自分に戻るノードが
無い（循環が無い）。** SQL の解析や識別値の計算のしかたに依らない。

変数:
* `refs` — コンパイル済み SQL の中の参照を見つける解析（E2 の部品）。例: `SELECT … FROM stg.orders` から `stg.orders`
* `h` — ノードのコンパイル済みの定義から識別値を計算する関数。例: 正準な直列化の SHA-256
* `e` — 読み取った内容。例: ノード `mart.sales`、`stg.orders` とソース `raw.orders`
* `S` — 得られた依存の順。例: `stg.orders`、`mart.sales`
* `n` — 任意の名前（宣言された依存をたどって自分に戻ることはない）。例: `mart.sales` -/
theorem ordered_acyclic (refs : String → List String) (h : Definition → Digest) (e : Content)
    (S : List String) (hS : dependencyOrder e = some S) (n : String) :
    ¬ Path (toGraph refs h e) n n := by
  obtain ⟨-, hdeps⟩ := dependencyOrder_sound e S hS
  have edge : ∀ a b, Edge (toGraph refs h e) a b →
      a ∈ e.names ∧ ((b ∈ S ∧ S.idxOf b < S.idxOf a) ∨ b ∉ e.names) := by
    intro a b he
    obtain ⟨m, hm, rfl, hb⟩ := toGraph_edge he
    refine ⟨List.mem_map.2 ⟨m, hm, rfl⟩, ?_⟩
    rcases hdeps m hm b hb with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2.2
  have path : ∀ a b, Path (toGraph refs h e) a b →
      a ∈ e.names ∧ ((b ∈ S ∧ S.idxOf b < S.idxOf a) ∨ b ∉ e.names) := by
    intro a b hp
    induction hp with
    | single he => exact edge _ _ he
    | tail _ he ih =>
      obtain ⟨hb, hc⟩ := edge _ _ he
      refine ⟨ih.1, ?_⟩
      rcases ih.2 with ⟨_, hlt⟩ | hnot
      · rcases hc with ⟨hcS, hlt'⟩ | hc'
        · exact Or.inl ⟨hcS, Nat.lt_trans hlt' hlt⟩
        · exact Or.inr hc'
      · exact absurd hb hnot
  intro hp
  obtain ⟨hn, hlt | hnot⟩ := path n n hp
  · exact Nat.lt_irrefl _ hlt.2
  · exact hnot hn

/-- 題名: 受け付けた依存グラフには、宣言された依存の循環が無い

**受け付けたグラフには、宣言された依存の循環が無い。** 循環のある読み取り結果は、どの対象に
ついての検証よりも前に、読み取りの時点で受け付けられない。

変数:
* `refs` — コンパイル済み SQL の中の参照を見つける解析（E2 の部品）。例: `SELECT … FROM stg.orders` から `stg.orders`
* `h` — ノードのコンパイル済みの定義から識別値を計算する関数。例: 正準な直列化の SHA-256
* `e` — 公式のコンパイル結果から読み取ったもの。例: Dataform のコンパイル結果から読み取ったもの
* `g` — 受け付けた結果として得られる共通の依存グラフ。例: ノード `mart.sales`、`stg.orders` のグラフ
* `n` — 任意の名前。例: `mart.sales` -/
theorem normalize_acyclic (refs : String → List String) (h : Definition → Digest) (e : Extraction)
    (g : Graph) (hg : normalize refs h e = .ok g) (n : String) : ¬ Path g n n := by
  obtain ⟨hc, rfl⟩ := (normalize_ok_iff refs h e g).1 hg
  cases hS : dependencyOrder e.content with
  | none => exact absurd hc.ordered (by simp [hS])
  | some S => exact ordered_acyclic refs h e.content S hS n

/-! ## The target and its closure, at reading time -/

/-- 意味: 一つの名前が指しうるものすべて（読み取った内容の上で）。名前または別名が一致するノードと、
名前が一致するソース。依存グラフの `Graph.candidates` と同じ規則である。 -/
def Content.candidates (e : Content) (ref : String) : List String :=
  (e.nodes.filter fun n => n.name == ref || n.aliases.contains ref).map (·.name) ++
    e.sources.filter (· == ref)

/-- 意味: 指定された対象の名前が、読み取った内容のどれを指すかを決める。候補がちょうど一つの
ときだけその名前を返し、候補がなければ「不明」、複数あれば「あいまい」の誤りを返す。検証のときの
規則（`Cli.resolveTarget`）と同じである。 -/
def resolveTarget (e : Content) (name : String) : Except Cli.TargetError String :=
  match e.candidates name with
  | [] => .error (.unknown name)
  | [x] => .ok x
  | xs => .error (.ambiguous name xs)

/-- 題名: 名前が指しうる候補は、読み取った内容の上でも、それから作った依存グラフの上でも同じである

補助定理: 一つの名前が指しうるものは、読み取った内容の上でも、それから作った依存グラフの上でも
同じである（`resolveTarget_toGraph` の証明に使う）。

変数:
* `refs` — コンパイル済み SQL の中の参照を見つける解析（E2 の部品）。例: `SELECT … FROM stg.orders` から `stg.orders`
* `h` — ノードのコンパイル済みの定義から識別値を計算する関数。例: 正準な直列化の SHA-256
* `e` — 読み取った内容。例: ノード `mart.sales`、`stg.orders` とソース `raw.orders`
* `ref` — 名前。例: `mart.sales` -/
theorem candidates_toGraph (refs : String → List String) (h : Definition → Digest) (e : Content)
    (ref : String) : (toGraph refs h e).candidates ref = e.candidates ref := by
  simp only [Graph.candidates, toGraph, Content.candidates, List.filter_map, List.map_map]
  rfl

/-- 題名: 読み取りの時点での対象の名前の解決は、依存グラフの上での検証のときの解決と同じ結果を与える

**読み取りの時点での対象の名前の解決は、検証のときの解決（依存グラフの上での解決）と同じ結果を
与える。** SQL の解析や識別値の計算のしかたに依らない。

変数:
* `refs` — コンパイル済み SQL の中の参照を見つける解析（E2 の部品）。例: `SELECT … FROM stg.orders` から `stg.orders`
* `h` — ノードのコンパイル済みの定義から識別値を計算する関数。例: 正準な直列化の SHA-256
* `e` — 読み取った内容。例: ノード `mart.sales`、`stg.orders` とソース `raw.orders`
* `name` — コマンドで指定された対象の名前。例: `mart.sales` -/
theorem resolveTarget_toGraph (refs : String → List String) (h : Definition → Digest)
    (e : Content) (name : String) :
    Cli.resolveTarget (toGraph refs h e) name = resolveTarget e name := by
  unfold Cli.resolveTarget resolveTarget
  rw [candidates_toGraph]
  rfl

/-- 意味: 名前 `name` のノードの、宣言された依存先。その名前のノードが無ければ空。 -/
def Content.depsOf (e : Content) (name : String) : List String :=
  ((e.nodes.find? (·.name == name)).map (·.declaredDeps)).getD []

/-- 意味: 対象 `target` の依存閉包として出された並び `C`（依存先が先に来る順）を、宣言された依存に
照らして確かめる検査。重複が無く、対象を含み、どの要素もノードの名前で、その宣言された依存先が
`C` の中でより前にあるか、ノードでないソースであり、どの要素も、対象自身か `C` の中のノードの
依存先であること。`Dependency.checkClosure` の条件のうち、SQL の中の参照に関わらない部分である。 -/
def closureOk (e : Content) (target : String) (C : List String) : Bool :=
  decide C.Nodup && C.contains target &&
    C.all (fun n => e.names.contains n && (e.depsOf n).all fun d =>
      (C.contains d && decide (C.idxOf d < C.idxOf n)) || e.external d) &&
    C.all (fun n => n == target || C.any fun m => (e.depsOf m).contains n)

/-- 意味: 依存の順 `S` の中から、対象 `target` が直接・間接に依存するノード（対象自身を含む）を、
`S` の順のまま取り出した並び（検査の前）。`S` を後ろからたどり、対象自身か、既に選んだノードの
依存先であるものを選ぶ。 -/
def closureCandidate (e : Content) (target : String) (S : List String) : List String :=
  let needed := S.reverse.foldl (fun acc n =>
    if n == target || acc.any (fun m => (e.depsOf m).contains n) then acc ++ [n] else acc) []
  S.filter needed.contains

/-- The closure of a target over the declared dependencies, dependencies first; `none` if
the dependencies cannot be ordered or the target is not a node. Delivered only if it passes
`closureOk`.

意味: 対象 `target` の、宣言された依存についての依存閉包（依存先が先に来る順）。依存を並べられ
ない、または対象がノードでないときは「なし」。検査 `closureOk` に通ったときだけ返す。SQL の中の
参照は見ていないので、これは「宣言された依存の上での閉包」であり、SQL が読むテーブルがすべて
宣言されていることは、SQL を解析するときに確かめる。

例: 対象 `mart.sales`（依存先 `stg.orders`）なら、`stg.orders`、`mart.sales`。 -/
def targetClosure (e : Content) (target : String) : Option (List String) :=
  (dependencyOrder e).bind fun S =>
    if closureOk e target (closureCandidate e target S) then
      some (closureCandidate e target S)
    else none

/-- 意味: `targetClosure` と同じもの。依存先と位置を、表で引く（`targetClosure_run`）。 -/
def targetClosureBy (e : Content) (target : String) : Option (List String) :=
  let map := Assess.Lookup.byName (·.name) e.nodes
  let deps (x : String) : List String := (map[x]?.map (·.declaredDeps)).getD []
  let names := Assess.Lookup.setOf e.names
  let outside := outsideOf (Assess.Lookup.setOf e.sources) names
  (dependencyOrder e).bind fun S =>
    let C := Assess.Lookup.closure deps target S
    if Assess.Lookup.closureOk deps names.contains outside target C then some C else none

/-- 題名: 表で求めた依存閉包は、定義どおりの依存閉包と同じである -/
@[csimp] theorem targetClosure_run : @targetClosure = @targetClosureBy := by
  funext e target
  have hd : (fun x => (((Assess.Lookup.byName (·.name) e.nodes)[x]?).map fun n : RawNode => n.declaredDeps).getD []) = e.depsOf := by
    funext x; rw [Assess.Lookup.byName_get]; rfl
  have hn : (Assess.Lookup.setOf e.names).contains = e.names.contains := funext fun x => Assess.Lookup.setOf_contains _ x
  unfold targetClosureBy targetClosure
  dsimp only
  rw [hd, hn, outsideOf_eq]
  congr 1
  funext S
  rw [Assess.Lookup.closureOk_eq, Assess.Lookup.closure_eq]
  rfl

/-- 題名: 読み取りの時点で得た対象の依存閉包は、対象を含み重複が無く、依存先が先に並び（ノードでないソースを除く）、どの要素も対象自身か閉包内のノードの依存先である

**対象の依存閉包が得られたなら、その並びは重複が無く、対象を含み、どの要素もノードで、その
宣言された依存先は並びの中でより前にあるかノードでないソースであり、どの要素も対象自身か並びの
中のノードの依存先である。** 並びは、対象が宣言された依存をたどって届くノードをすべて含み、
届かないノードを含まない、ということの、宣言された依存の上での条件である。

変数:
* `e` — 読み取った内容。例: ノード `mart.sales`、`stg.orders`、`tmp.other` とソース `raw.orders`
* `target` — 対象のノードの名前。例: `mart.sales`
* `C` — 得られた依存閉包。例: `stg.orders`、`mart.sales`
* `n` — `C` の要素。例: `mart.sales`
* `d` — そのノードの宣言された依存先。例: `stg.orders`
* `m` — `C` の中の、`n` に依存するノード。例: `mart.sales` -/
theorem targetClosure_sound (e : Content) (target : String) (C : List String)
    (h : targetClosure e target = some C) :
    C.Nodup ∧ target ∈ C ∧
      (∀ n ∈ C, n ∈ e.names ∧ ∀ d ∈ e.depsOf n,
        (d ∈ C ∧ C.idxOf d < C.idxOf n) ∨ (d ∈ e.sources ∧ d ∉ e.names)) ∧
      ∀ n ∈ C, n = target ∨ ∃ m ∈ C, n ∈ e.depsOf m := by
  unfold targetClosure at h
  cases hS : dependencyOrder e with
  | none => simp [hS] at h
  | some S =>
    simp only [hS, Option.bind_some] at h
    split at h
    · rename_i hok
      cases h
      simp only [closureOk, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
        List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hok
      obtain ⟨⟨⟨hnd, ht⟩, hdeps⟩, hneed⟩ := hok
      refine ⟨hnd, ht, fun n hn => ⟨(hdeps n hn).1, fun d hd => ?_⟩, hneed⟩
      rcases (hdeps n hn).2 d hd with h1 | h2
      · exact Or.inl h1
      · simp only [Content.external, Bool.and_eq_true, List.contains_iff_mem,
          Bool.not_eq_true'] at h2
        refine Or.inr ⟨h2.1, fun hm => ?_⟩
        have h3 := h2.2
        rw [List.contains_iff_mem.2 hm] at h3
        cases h3
    · cases h

/-- 意味: 依存閉包 `C` のノードが宣言された依存先とするもののうち、外部の入力（ノードでない
ソース）の一覧。重複は除く。 -/
def closureSources (e : Content) (C : List String) : List String :=
  ((C.flatMap e.depsOf).filter e.external).eraseDups

/-- 意味: 依存閉包 `C` の中で、読み取りの時点で対応範囲の外にあると分かる項目の一覧（ノードの
名前、理由の名前、内容）。 -/
def closureUnsupported (e : Content) (C : List String) : List (String × String × String) :=
  C.flatMap fun name =>
    match e.nodes.find? (·.name == name) with
    | some n => n.reasons.map fun f => (name, f.1, f.2)
    | none => []

/-- What a node outside a closure may do besides writing its own table from its query.

意味: 閉包の外のノードについて、読み取りが中身を確かめていないもの（理由の名前、内容）。対応範囲の外にある
理由と、クエリの前後に実行する SQL、操作の SQL、テーブルを作るプログラム（SQL でないもの）。

例: `pre_hook` を持つ dbt のモデルでは、（`SQL run beside the query (before)`、その SQL）。 -/
def RawNode.unanalysed (n : RawNode) : List (String × String) :=
  n.unsupported ++ (n.runs.sqls.map fun p =>
    (if p.1 = .operation then "SQL of an operation" else "SQL run beside the query (" ++ p.1.name ++ ")", p.2)).eraseDups ++
    n.external.toList.map (("program that makes the table", ·))

/-- The nodes of the extraction outside a closure that may do more than write their own table, each with
the reasons: its kind (a hook, a test, …), a declared feature without
formal meaning, SQL run before or after its query, the SQL of an operation, or the program that makes its table. That is not analysed by
the reading, so whether one of them writes a table of the closure is **not known**.

意味: 依存閉包 `C` の外にあるノードのうち、対応しているノードでないもの（種別が対応していない、
または意味を定めていない機能を宣言している）と、クエリの前後に SQL を実行するもの、操作、テーブルをプログラムが作るものの一覧（ノードの名前、理由の名前、内容）。こうした
ノード（操作、フック、テスト、前後に文を実行するテーブルなど）の SQL は、読み取りでは解析しない
ので、閉包の中のテーブルに書き込むかどうかは分からない。「書き込まない」とは言えないものの一覧で
あり、「書き込む」ものの一覧ではない。

例: 対象 `staging.order_events_log` の閉包の外にある操作 `op_purge_old_events` は、
（その名前、`SQL of an operation`、その `DELETE` 文）。 -/
def outsideUnanalysed (e : Content) (C : List String) : List (String × String × String) :=
  (e.nodes.filter fun n => !C.contains n.name).flatMap fun n =>
    n.unanalysed.map fun f => (n.name, f.1, f.2)

/-- 題名: 依存閉包の外にあるノードの、対応範囲外の理由と、クエリのほかに実行する SQL（操作の SQL を含む）と、テーブルを作るプログラムは、どれも、解析していないものの一覧に挙がる

**閉包の外にあって対応しているノードでないもの、クエリの前後に SQL を実行するもの、操作、プログラムがテーブルを作るものは、
理由とともに、すべて一覧に挙がる。**

変数:
* `e` — 読み取った内容。例: テーブル `staging.order_events_log` と操作 `op_purge_old_events`
* `C` — 対象の依存閉包。例: `staging.order_events_log`
* `n` — 閉包の外にあるノード。例: 操作 `op_purge_old_events`
* `f` — そのノードが対応範囲の外にある理由の一つ。例: （`node kind`、`seed`）
* `p` — そのノードがクエリのほかに実行する SQL の、役割と文字列。例: 操作の `DELETE` 文、`pre_hook` の `delete` 文
* `x` — そのノードのテーブルを作るプログラムを表す文字列。例: dbt の Python のモデルの本文 -/
theorem outsideUnanalysed_complete (e : Content) (C : List String) (n : RawNode)
    (hn : n ∈ e.nodes) (hC : n.name ∉ C) :
    (∀ f ∈ n.unsupported, (n.name, f.1, f.2) ∈ outsideUnanalysed e C) ∧
    (∀ p ∈ n.runs.sqls, ∃ why, (n.name, why, p.2) ∈ outsideUnanalysed e C) ∧
    ∀ x ∈ n.external, ∃ why, (n.name, why, x) ∈ outsideUnanalysed e C := by
  have hin : ∀ f ∈ n.unanalysed, (n.name, f.1, f.2) ∈ outsideUnanalysed e C := fun f hf =>
    List.mem_flatMap.2 ⟨n, List.mem_filter.2 ⟨hn, by simpa using hC⟩, List.mem_map.2 ⟨f, hf, rfl⟩⟩
  exact ⟨fun f hf => hin f (List.mem_append_left _ (List.mem_append_left _ hf)), fun p hp => ⟨_, hin (_, p.2) (List.mem_append_left _
    (List.mem_append_right _ (List.mem_eraseDups.2 (List.mem_map.2 ⟨p, hp, rfl⟩))))⟩, fun x hx => ⟨_, hin (_, x) (List.mem_append_right _
    (List.mem_map.2 ⟨x, by simpa using hx, rfl⟩))⟩⟩

/-! ## The verifications see the common graph only -/

/-- The graph reader of the checkers, backed by the reading: the artifact with the given
digest, extracted and normalized. A missing or rejected artifact gives no graph.

意味: 検査が使う「依存グラフの読み出し」を、読み取りで作ったもの。識別値が指す成果物を読み取り、
共通の依存グラフに直す。成果物が無い、または読み取った内容が受け付けられないときは、グラフは
「なし」。

変数:
* `refs` — コンパイル済み SQL の中の参照を見つける解析（E2 の部品）。例: `SELECT … FROM stg.orders` から `stg.orders`
* `h` — ノードのコンパイル済みの定義から識別値を計算する関数。例: 正準な直列化の SHA-256
* `store` — 識別値から、読み取ったものを引く対応。例: 与えられた成果物の読み取り -/
def graphReader (refs : String → List String) (h : Definition → Digest)
    (store : Digest → Option Extraction) : Digest → Option Graph :=
  fun d => (store d).bind fun e => (normalize refs h e).toOption

/-- 意味: 検査の一式 `c` の「依存グラフの読み取り」を、コンパイル結果の置き場 `store` から
読み取って共通の依存グラフにする方式に差し替えたもの。コンパイル結果がないか、受け付け
られない場合は、依存グラフは得られない。

例: 識別値からコンパイル結果の読み取り結果を引ける置き場を、製品の検査の一式に組み込む。 -/
def withArtifacts (c : Checkers) (refs : String → List String) (h : Definition → Digest)
    (store : Digest → Option Extraction) : Checkers :=
  { c with graph := graphReader refs h store }

/-- 題名: 読み取り結果の内容が同じ 2 つの成果物の集まりは、枠組みやツールの版が違っても、どの要件検証にも同じ結果を与える

**Verification after the conversion is independent of the framework**: two artifact
stores whose extractions have the same content — whatever framework and tool version they
came from — give the same result for every requirement verification.

変数:
* `c` — 判定に使う検査の一式。例: 製品が実装する検査の一式
* `refs` — コンパイル済み SQL の中の参照を見つける解析（E2 の部品）。例: `SELECT … FROM stg.orders` から `stg.orders`
* `h` — ノードのコンパイル済みの定義から識別値を計算する関数。例: 正準な直列化の SHA-256
* `store` — 一方の、コンパイル結果の置き場（識別値から読み取り結果を引く）。例: Dataform のコンパイル結果から読み取ったものを収めた置き場
* `store'` — もう一方の、どの識別値についても内容が `store` と同じ置き場。例: 同じ内容を、dbt のコンパイル結果から読み取ったものとして収めた置き場
* `d` — コンパイル結果の任意の識別値。例: ある版のコンパイル結果の要約値 -/
theorem verification_framework_independent (c : Checkers) (refs : String → List String)
    (h : Definition → Digest)
    (store store' : Digest → Option Extraction)
    (hs : ∀ d, (store d).map (·.content) = (store' d).map (·.content)) :
    verify (withArtifacts c refs h store) = verify (withArtifacts c refs h store') := by
  have : graphReader refs h store = graphReader refs h store' := by
    funext d
    have hd := hs d
    unfold graphReader
    cases h1 : store d <;> cases h2 : store' d <;> simp only [h1, h2, Option.map_none,
      Option.map_some, reduceCtorEq, Option.some.injEq] at hd
    · rfl
    · simp only [Option.bind_some]
      rw [normalize_neutral refs h _ _ hd]
  unfold withArtifacts
  rw [this]

/-- 題名: 依頼が指すコンパイル結果が無いか、その読み取り内容が整合していないなら、検証は成立しない

**A missing or rejected artifact cannot pass**: if the artifact the request names is
absent, or its extraction is not consistent, the verification does not accept the request.

変数:
* `c` — 判定に使う検査の一式。例: 製品が実装する検査の一式
* `refs` — コンパイル済み SQL の中の参照を見つける解析（E2 の部品）。例: `SELECT … FROM stg.orders` から `stg.orders`
* `h` — ノードのコンパイル済みの定義から識別値を計算する関数。例: 正準な直列化の SHA-256
* `store` — コンパイル結果の置き場（識別値から読み取り結果を引く）。例: プロジェクトのコンパイル結果から読み取ったものを収めた置き場
* `r` — 検証の依頼（その実装のコンパイル結果が置き場にないか、整合していない）。例: 対象テーブル `sales_daily`、実装の版 v12 の検証の依頼
* `e` — 置き場にある、依頼が指すコンパイル結果の読み取り結果（あれば、整合していない）。例: SQL のないノードを含む読み取り結果 -/
theorem rejected_artifact_blocks_verification (c : Checkers) (refs : String → List String)
    (h : Definition → Digest)
    (store : Digest → Option Extraction) (r : Request)
    (hbad : ∀ e, store r.impl.compiledArtifact = some e → ¬ Consistent e.content) :
    verify (withArtifacts c refs h store) r ≠ true := by
  refine missing_graph_rejected (withArtifacts c refs h store) _
    (fun r hr => verify_sound _ r hr) r ?_
  show graphReader refs h store r.impl.compiledArtifact = none
  unfold graphReader
  cases hst : store r.impl.compiledArtifact with
  | none => rfl
  | some e =>
    simp only [Option.bind_some]
    cases hn : normalize refs h e with
    | error _ => rfl
    | ok g => exact absurd ((normalize_ok_iff refs h e g).1 hn).1 (hbad e hst)

/-- 題名: 名前に重複の無いノードの一覧では、要素を名前で引くとその要素自身が見つかる

In a list without repeated names, looking a member up by its name finds that member.

補助定理: 名前に重複の無い一覧では、要素を名前で引くと、その要素そのものが見つかる。

変数:
* `l` — ノードの一覧。例: 読み取ったノード
* `n` — その一覧の要素。例: `mart.sales` -/
theorem find_by_name (l : List RawNode) (hu : (l.map (·.name)).Nodup) (n : RawNode)
    (hn : n ∈ l) : l.find? (fun m => m.name == n.name) = some n := by
  induction l with
  | nil => cases hn
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hu
    rcases List.mem_cons.1 hn with rfl | hn'
    · simp
    · have hne : a.name ≠ n.name := fun he => hu.1 (he ▸ List.mem_map.2 ⟨n, hn', rfl⟩)
      have hb : (a.name == n.name) = false := by simpa using hne
      rw [List.find?_cons, hb]
      exact ih hu.2 hn'

/-- 題名: 依存閉包のノードが対応範囲の外にある理由は、1 つ残らず、ノードの名前とともに一覧に挙がる

**名前に重複の無い読み取り結果では、依存閉包にあるノードの「対応範囲の外にある理由」は、どれも、その
ノードの名前とともに、依存閉包についての一覧に挙がる。** `read`・`translate`・`verify` が対応範囲外で
終わるときに挙げるのは、この一覧である。

変数:
* `e` — 読み取った内容。例: `pre_operations` を持つ `mart.sales` を含む内容
* `C` — 対象の依存閉包。例: `stg.orders`、`mart.sales`
* `n` — 依存閉包にあるノード。例: `mart.sales`
* `f` — そのノードが対応範囲の外にある理由の一つ。例: （`declared feature`、`preOps`） -/
theorem closureUnsupported_complete (e : Content) (hu : e.names.Nodup) (C : List String)
    (n : RawNode) (hn : n ∈ e.nodes) (hC : n.name ∈ C) (f : String × String)
    (hf : f ∈ n.unsupported) : (n.name, f.1, f.2) ∈ closureUnsupported e C := by
  unfold closureUnsupported
  refine List.mem_flatMap.2 ⟨n.name, hC, ?_⟩
  rw [find_by_name e.nodes hu n hn]
  exact List.mem_map.2 ⟨f, (n.mem_reasons f).2 hf, rfl⟩

/-- 題名: 整合した読み取り結果では、ノードが対応している種類であるのは、そのノードに対応範囲外の理由が無いとき、かつそのときに限る

**整合した読み取り結果のノードが、依存グラフで対応しているノードになるのは、読み取りの時点で
対応範囲の外にある理由（`RawNode.unsupported`）が一つも無いとき、ちょうどそのときである。**
読み取りが報告する「対応範囲の外にある理由」と、検証のときのノードの対応の判定（`supportedKind`）
は、同じものを見ている。

変数:
* `refs` — コンパイル済み SQL の中の参照を見つける解析（E2 の部品）。例: `SELECT … FROM stg.orders` から `stg.orders`
* `h` — ノードのコンパイル済みの定義から識別値を計算する関数。例: 正準な直列化の SHA-256
* `e` — 整合した読み取り結果の内容。例: ノード `mart.sales`、`stg.orders` とソース `raw.orders`
* `n` — 読み取ったノードの一つ。例: `mart.sales` -/
theorem supportedKind_iff_unsupported_nil (refs : String → List String) (h : Definition → Digest)
    (e : Content) (hc : Consistent e) (n : RawNode) (hn : n ∈ e.nodes) :
    supportedKind (toGraph refs h e) n.name = true ↔ n.unsupported = [] := by
  have hfind : (toGraph refs h e).find? n.name = some (n.toNode refs h) := by
    unfold Graph.find? toGraph
    rw [List.find?_map]
    have := find_by_name e.nodes hc.unique n hn
    simp only [Function.comp_def]
    show Option.map _ (e.nodes.find? (fun m => m.name == n.name)) = _
    rw [this]
    rfl
  have hkind : (if supportedNodeKind n.kind = true then ([] : List (String × String))
      else [("node kind", kindName n.kind)]) = [] ↔ supportedNodeKind n.kind = true := by
    cases supportedNodeKind n.kind <;> simp
  simp only [supportedKind, hfind, RawNode.toNode, RawNode.unsupported, Bool.and_eq_true,
    List.isEmpty_iff, List.append_eq_nil_iff, hkind]
  show (supportedNodeKind n.kind = true ∧ _) ↔ _
  constructor
  · rintro ⟨hk, h1, h2⟩
    exact ⟨⟨hk, h1⟩, h2⟩
  · rintro ⟨⟨hk, h1⟩, h2⟩
    exact ⟨hk, h1, h2⟩

/-- 題名: コンパイル成果物で、依存閉包のノードに対応範囲外の理由が 1 つでもあれば、検証は成立しない

**A node that the reading finds outside the supported range never passes**: if the
artifact the request names has, in the closure, a node of a kind that is not table, view,
incremental or operation, a node with a declared feature without formal meaning, or an incremental
node whose declared update has no formal meaning, the verification is not established —
whatever the specification states and whatever evidence is presented.

**読み取りが対応範囲の外にあると見つけたノードが依存閉包にあれば、検証は成立しない。** 種別が
テーブル・ビュー・増分更新・操作でないノード、意味を定めていない機能を宣言したノード、宣言された更新が
意味を定めていないものに対応づけられた増分更新のノードのどれについても、仕様と証拠が何で
あっても成立しない。

変数:
* `c` — 判定に使う検査の一式。例: 製品が実装する検査の一式
* `refs` — コンパイル済み SQL の中の参照を見つける解析（E2 の部品）。例: `SELECT … FROM stg.orders` から `stg.orders`
* `h` — ノードのコンパイル済みの定義から識別値を計算する関数。例: 正準な直列化の SHA-256
* `store` — コンパイル結果の置き場（識別値から読み取り結果を引く）。例: プロジェクトのコンパイル結果から読み取ったものを収めた置き場
* `r` — 検証の依頼。例: 対象テーブル `sales_daily`、実装の版 v12 の検証の依頼
* `e` — 置き場にある、依頼が指すコンパイル結果の読み取り結果。例: dbt のコンパイル結果から読み取ったもの
* `n` — 読み取ったノードのうち、対応範囲の外にある理由を持つもの。例: `insert_overwrite` を宣言した `mart.sales` -/
theorem unsupported_node_rejected (c : Checkers) (refs : String → List String)
    (h : Definition → Digest)
    (store : Digest → Option Extraction) (r : Request) (e : Extraction)
    (he : store r.impl.compiledArtifact = some e) (n : RawNode) (hn : n ∈ e.content.nodes)
    (hf : n.unsupported ≠ []) (hclo : n.name ∈ r.closureOrder) :
    verify (withArtifacts c refs h store) r ≠ true := by
  by_cases hc : Consistent e.content
  · have hgr : (withArtifacts c refs h store).graph r.impl.compiledArtifact =
        some (toGraph refs h e.content) := by
      show graphReader refs h store r.impl.compiledArtifact = _
      unfold graphReader
      rw [he, Option.bind_some, (normalize_ok_iff refs h e _).2 ⟨hc, rfl⟩]
      rfl
    refine unsupported_kind_rejected (withArtifacts c refs h store) _
      (fun r hr => verify_sound _ r hr) r _ hgr n.name hclo ?_
    cases hk : supportedKind (toGraph refs h e.content) n.name with
    | false => rfl
    | true => exact absurd ((supportedKind_iff_unsupported_nil refs h e.content hc n hn).1 hk) hf
  · exact rejected_artifact_blocks_verification c refs h store r fun e' he' hc' => by
      rw [he] at he'
      cases he'
      exact hc hc'

/-- 題名: コンパイル成果物で、依存閉包のノードが形式的な意味の無い機能を宣言していれば、検証は成立しない

**A declared feature without formal meaning never passes**: if the artifact the
request names declares, for a node of the closure, a feature that has no formal meaning,
the verification is not established — whatever the specification states and whatever
evidence is presented. The declaration is neither dropped nor read as something close to
it. (If the extraction is otherwise usable the run ends as unsupported, exit code 4, and
the report names the node and the feature: `Flowtract.declared_unsupported_located`.)

**成果物が、依存閉包のノードについて、形式的な意味を定めていない機能を宣言していれば、検証は
成立しない。** 仕様と証拠が何であっても成立しない。宣言を読み飛ばして受け付けることも、近い
機能に読み替えて受け付けることもない。

変数:
* `c` — 判定に使う検査の一式。例: 製品が実装する検査の一式
* `refs` — コンパイル済み SQL の中の参照を見つける解析（E2 の部品）。例: `SELECT … FROM stg.orders` から `stg.orders`
* `h` — ノードのコンパイル済みの定義から識別値を計算する関数。例: 正準な直列化の SHA-256
* `store` — コンパイル結果の置き場（識別値から読み取り結果を引く）。例: プロジェクトのコンパイル結果から読み取ったものを収めた置き場
* `r` — 検証の依頼。例: 対象テーブル `sales_daily`、実装の版 v12 の検証の依頼
* `e` — 置き場にある、依頼が指すコンパイル結果の読み取り結果。例: dbt のコンパイル結果から読み取ったもの
* `n` — 読み取ったノードのうち、意味を定めていない機能が宣言されているもの。例: `max_staleness` を宣言した `mart.sales`
* `f` — その機能の名前と内容。例: （`max_staleness`、`INTERVAL 4 HOUR`） -/
theorem declared_unsupported_rejected (c : Checkers) (refs : String → List String)
    (h : Definition → Digest)
    (store : Digest → Option Extraction) (r : Request) (e : Extraction)
    (he : store r.impl.compiledArtifact = some e) (n : RawNode) (hn : n ∈ e.content.nodes)
    (f : String × String) (hf : f ∈ n.declaredUnsupported) (hclo : n.name ∈ r.closureOrder) :
    verify (withArtifacts c refs h store) r ≠ true := by
  refine unsupported_node_rejected c refs h store r e he n hn (fun hnil => ?_) hclo
  simp only [RawNode.unsupported, List.append_eq_nil_iff] at hnil
  rw [hnil.1.2] at hf
  cases hf

/-- 題名: コンパイル成果物から読み取った依存閉包のノードの増分更新が、形式モデルに対応づけられない更新方式なら、検証は成立しない

**An update that the mapping rule gives no formal meaning never passes**: if the
declared update of an incremental node of the closure is mapped to "no formal meaning"
(an unknown or unsupported strategy, a key that cannot be determined exactly), the
verification is not established. This does not depend on how the node's definition is
resolved later: the node is unsupported in the graph itself.

**宣言された更新が、対応づけの規則で「意味を定めていない」になった増分更新のノードが依存閉包に
あれば、検証は成立しない。** 方式の名前が知らないもの・対応していないものである場合と、キーを
正確に決められない場合である。ノードの定義をあとでどう解決するかに依らず、依存グラフの上で、
そのノードは対応しているノードにならない。

変数:
* `c` — 判定に使う検査の一式。例: 製品が実装する検査の一式
* `refs` — コンパイル済み SQL の中の参照を見つける解析（E2 の部品）。例: `SELECT … FROM stg.orders` から `stg.orders`
* `h` — ノードのコンパイル済みの定義から識別値を計算する関数。例: 正準な直列化の SHA-256
* `store` — コンパイル結果の置き場（識別値から読み取り結果を引く）。例: プロジェクトのコンパイル結果から読み取ったものを収めた置き場
* `r` — 検証の依頼。例: 対象テーブル `sales_daily`、実装の版 v12 の検証の依頼
* `e` — 置き場にある、依頼が指すコンパイル結果の読み取り結果。例: dbt のコンパイル結果から読み取ったもの
* `n` — 読み取った増分更新のノード。例: `mart.sales`
* `inc` — そのノードの増分更新の宣言。例: 方式 `insert_overwrite` の宣言
* `reason` — 意味を定めていない理由（成果物に書かれた方式の名前など）。例: `insert_overwrite` -/
theorem mapped_other_rejected (c : Checkers) (refs : String → List String)
    (h : Definition → Digest)
    (store : Digest → Option Extraction) (r : Request) (e : Extraction)
    (he : store r.impl.compiledArtifact = some e) (n : RawNode) (hn : n ∈ e.content.nodes)
    (inc : RawIncremental) (hi : n.incremental = some inc) (reason : String)
    (hu : inc.update = .other reason) (hclo : n.name ∈ r.closureOrder) :
    verify (withArtifacts c refs h store) r ≠ true := by
  refine unsupported_node_rejected c refs h store r e he n hn (fun hnil => ?_) hclo
  simp [RawNode.unsupported, RawNode.updateUnsupported, hi, hu,
    DeclaredUpdate.unsupported] at hnil

/-- 題名: 組合せの検査を通った実行では、指定された枠組みは、読み取った成果物の枠組みと一致する

**The framework the invocation names is compared with the framework of the artifact
that was read.** The run proceeds past the check of the combination only if the
extraction comes from the named framework; `--framework dbt` on a Dataform artifact ends
the run as unusable input (`Cli.framework_mismatch_rejected`). After this check nothing
reads the framework any more (`verification_framework_independent`).

変数:
* `inv` — コマンドの呼び出し。例: `--framework dbt --dialect googlesql --engine bigquery` を指定した「要件検証」の呼び出し
* `x` — コンパイル結果の読み取り結果。例: dbt のコンパイル結果から読み取ったもの
* `cfg` — コンパイル済み成果物から読み取った実行設定。例: 方言 `googlesql`、エンジン `bigquery` の設定
* `k` — 呼び出しが明示した組合せ。例: （`dbt`、`googlesql`、`bigquery`） -/
theorem declared_framework_checked (inv : Cli.Invocation) (x : Extraction) (cfg : ExecConfig)
    (h : Cli.combinationOutcome inv x.framework cfg = none) (k : Cli.Combination)
    (hk : inv.combination = some k) :
    Cli.parseFramework k.framework = some x.framework :=
  (Cli.combination_checked inv _ cfg h k hk).2.1

end Flowtract.Adapter
