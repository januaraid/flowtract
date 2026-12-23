import Flowtract.Adapter.Policy

/-!
# Flowtract.Adapter.Dataform — reading the compile result of Dataform

The artifact is the JSON document that `dataform compile --json` writes (examined:
Dataform core 3.2.1). It is one document: every table has its creation query (`query`)
and, if it is incremental, its incremental query (`incrementalQuery`); `dependencyTargets`
is the union of the dependencies of both queries and of the operations around them. The
document has no format version; the only identification of its form is
`dataformCoreVersion`.

`read` is the reading rule. It is a total function from the JSON value to a `Reading`:

* **Names.** A table is named `database.schema.name` from its `target` — the object the
  warehouse holds and the compiled SQL refers to (not `canonicalTarget`). A node has no
  aliases: the artifact does not say what a shorter name would mean.
* **Kinds.** `type` and `enumType` must agree. `table`, `view` and `incremental` are the
  supported kinds; a table of another type is carried as kind `other` with the type as
  written. Operations are carried as kind `operation`, assertions as `other "assertion"`,
  with their names and dependencies, so that nothing a table depends on is dropped; they
  are never supported. Declarations are the declared sources.
* **Keys.** Every key of a table of a supported kind is classified by `commonFields` /
  `incrementalFields`, every key of the document by `topFields`, of `projectConfig` by
  `projectFields`, of a declaration by `declarationFields`, and the keys of the objects
  inside a table or declaration by `targetFields` (`target`, `canonicalTarget`, the entries
  of `dependencyTargets`), `descriptorFields` (`actionDescriptor`) and `columnFields` (the
  entries of its `columns`) (`Flowtract.Adapter.Policy`). An unknown key or a feature that
  is used makes the table — or, outside tables, the artifact — unsupported. A key that
  only an incremental table can have (`incrementalQuery`, `uniqueKey`, `protected`, …) on
  a table that is not incremental is an unknown key there.
* **Compilation at run time (JiT).** A table whose SQL is produced only when it runs
  (`jitCode`, or `actionDescriptor.compilationMode` = `ACTION_COMPILATION_MODE_JIT`) has
  no `query` in the compile result: there is no SQL to verify. It is carried as a node of
  kind `other` with the name `jitKind` ("compiled at run time") — outside the supported
  range for a target whose closure contains it, listed otherwise; the rest of the document
  is read (`kindOf`, `jit_unsupported`). Its SQL is never guessed from `jitCode`. A
  non-empty `jitData` of the document makes the artifact unsupported as before.
* **Versions.** No version is refused for its number alone. The document has no format
  version, so what guards the reading is the classification of every key: a document of
  another core version is read when every key is known and well-formed, with the warning
  "compatibility assumed, not confirmed" (`warnings`); anything the rules do not know is
  unsupported or unusable as for the examined version. Confirmed with a real artifact is
  3.2.1 only. (That the number alone decides nothing is the owner's decision; that a
  document of another major version is treated like one of another patch version is the
  implementer's judgement, not approved.)
* **Update.** The declaration of the update of an incremental table is mapped by
  `dataformUpdate` and `dataformFullRefresh` (`Flowtract.Adapter.Update`).
* **Full refresh.** `dataform compile` has no full-refresh setting: the compile result is
  the same whether the next run is a full refresh or not, and it holds both queries. A
  run with `--full-refresh` rebuilds an incremental table from `query` (the creation
  query); this is what the model takes as the full refresh. Statements run around the
  query (`preOps`, `postOps`, …) make the table unsupported, so no SQL that only a full
  refresh runs is left unread for a supported table.
* **Unusable (exit code 3)**: the document is not an object, `graphErrors` is not empty
  (the compiler reported errors: the document does not describe a pipeline that compiles),
  a key that is read has an unexpected type or a required one is missing, `type` and `enumType` disagree, a name is missing, a `query` or
  `incrementalQuery` that is empty or only white space (treated as missing SQL).
  **Unsupported (exit code 4)**: everything the document says well-formedly that the
  formal semantics does not cover.

Columns are not in the artifact: they are reported as not delivered.

**What the closure of a target does not see.** The dependencies read here are the declared
dependencies of each action's own definition. An operation, or a pre/post operation of
another table, can write a table it is not a declared dependency of; the SQL of such
actions is not analysed in E1, so which tables they write is not known. For a named
target the report lists every action outside the target's closure that is not a
supported table (`Flowtract.Adapter.outsideUnanalysed`) as information; the target is not
refused for it. That nothing outside the closure writes the tables of the closure is an
outside premise of every verification result (`Flowtract.TrustBoundary`). Statements that
are part of the processing of a table of the closure itself (`preOps`, `postOps`,
`incrementalPreOps`, `incrementalPostOps`) make that table — and so the target —
unsupported (`table_unknown_or_feature_unsupported`,
`Flowtract.Adapter.declared_unsupported_rejected`).
-/

namespace Flowtract.Adapter.Dataform

open Flowtract Flowtract.Adapter Flowtract.Dependency

/-- The core versions whose artifacts were examined when the rules were written.

意味: 読み取りの規則を作るときに、実際の成果物を調べた Dataform Core の版の一覧。これ以外の版の
文書は、構造を解釈できる限り読み取り、「互換性を仮定しているが、確認していない」と警告する。 -/
def confirmedVersions : List String := ["3.2.1"]

/-- 意味: `target` の形のオブジェクト（`database`、`schema`、`name`）から作る名前。3 つとも文字列で
あるときだけ決まる。 -/
def targetName (t : Json) : Option String :=
  match t.getStr? "database", t.getStr? "schema", t.getStr? "name" with
  | some d, some s, some n => some (qualified d s n)
  | _, _, _ => none

/-- 意味: `target` の形のオブジェクトの 3 つの部分のうち、そのままつなげない文字列（空、`.` や
逆引用符を含む）の一覧。 -/
def badParts (t : Json) : List String :=
  (["database", "schema", "name"].filterMap t.getStr?).filter (!partOk ·)

/-- 意味: `target` の形のオブジェクトであること（型の検査）。 -/
def isTarget (t : Json) : Bool := (targetName t).isSome

/-- 意味: `target` の形のオブジェクトの配列であること（型の検査）。 -/
def isTargets (j : Json) : Bool :=
  match j.items? with
  | some xs => xs.all isTarget
  | none => false

/-- 意味: アクションの名前（`target` から）。決まらなければ空（そのとき成果物は「使えない」）。 -/
def nameOf (a : Json) : String := ((a.get? "target").bind targetName).getD ""

/-- 意味: アクションの宣言された依存先の名前の一覧（`dependencyTargets` から、書かれた順）。 -/
def depsOf (a : Json) : List String :=
  (((a.get? "dependencyTargets").bind Json.items?).getD []).filterMap targetName

/-! ## The tables of keys -/

/-- Keys of a `target` object (also `canonicalTarget` and the entries of
`dependencyTargets`). Any other key would be a part of a name that the rules do not know.

意味: 名前を表すオブジェクト（`target`、`canonicalTarget`、`dependencyTargets` の要素）のキーの表。
これ以外のキーは、規則が知らない、名前の一部でありうる。 -/
def targetFields : List Field :=
  [ { key := "database", cls := .read, shape := isStr },
    { key := "schema", cls := .read, shape := isStr },
    { key := "name", cls := .read, shape := isStr } ]

/-- Keys of an entry of `actionDescriptor.columns`. Not in the examined artifacts; `path`
and `description` are the two keys of the published form of the compile result that only
say which column is described and how. Everything else (policy tags, …) is unknown.

意味: 列の記述（`actionDescriptor.columns` の要素）のキーの表。どの列かと、その説明だけが、効果の
無いキーである。 -/
def columnFields : List Field :=
  [ { key := "path", cls := .noEffect }, { key := "description", cls := .noEffect } ]

/-- Keys of `actionDescriptor`. Only the description of the table and the descriptions of
its columns are without effect; any other key (labels, a compilation mode such as JIT) is
unknown, so the table is not read as supported.

意味: `actionDescriptor` のキーの表。テーブルの説明と列の説明だけが、効果の無いキーである。 -/
def descriptorFields : List Field :=
  [ { key := "description", cls := .noEffect },
    { key := "columns", cls := .read, shape := isArr } ]

/-- What the objects inside an action declare that has no formal meaning: unknown keys of
`target`, `canonicalTarget`, the entries of `dependencyTargets`, `actionDescriptor` and
the entries of its `columns`.

意味: アクション（テーブルや宣言）の中のオブジェクト（`target`、`canonicalTarget`、
`dependencyTargets` の要素、`actionDescriptor` と、その `columns` の要素）について、キーの表に
照らして、対応範囲の外にある理由を挙げる。

例: `actionDescriptor` に `compilationMode` があれば、
（`unknown key: actionDescriptor.compilationMode`、その値）。 -/
def nestedUnsupported (a : Json) : List (String × String) :=
  classifyAt targetFields "" a "target" ++ classifyAt targetFields "" a "canonicalTarget" ++
  classifyItems targetFields "" a "dependencyTargets" ++
  classifyAt descriptorFields "" a "actionDescriptor" ++
  classifyItems columnFields "actionDescriptor." ((a.get? "actionDescriptor").getD (.obj []))
    "columns"

/-- Keys of every table of a supported kind.

意味: 対応している種別のテーブル（`tables` の要素）に共通のキーの表。どのキーを読むか、どのキーは
効果が無いか、どのキーは機能（既定値以外なら対応範囲外）かを定める。表に無いキーは、知らない
キーである。 -/
def commonFields : List Field :=
  [ { key := "type", cls := .read, shape := isStr, required := true },
    { key := "enumType", cls := .read, shape := isStr, required := true },
    { key := "target", cls := .read, shape := isTarget, required := true },
    -- The name before a schema suffix or table prefix is applied; the object that is
    -- written and that the compiled SQL refers to is `target`. Its keys are still checked
    -- (`nestedUnsupported`): an unknown one would be a form of name the rules do not know.
    { key := "canonicalTarget", cls := .noEffect, shape := Json.isObj },
    { key := "query", cls := .read, shape := isStr, required := true },
    { key := "dependencyTargets", cls := .read, shape := isTargets },
    -- A disabled table is not executed: the table the SQL of others reads is not built.
    { key := "disabled", cls := .feature [.bool false] },
    -- Partitioning, clustering, partition filters, additional MERGE predicates, labels.
    { key := "bigquery", cls := .feature [.obj []] },
    -- Statements run before and after the query.
    { key := "preOps", cls := .feature [.arr []] },
    { key := "postOps", cls := .feature [.arr []] },
    -- A materialized view.
    { key := "materialized", cls := .feature [.bool false] },
    -- Not established that it never changes what is run: only the value written when
    -- nothing is declared is accepted.
    { key := "hermeticity", cls := .feature [.str "NON_HERMETIC"] },
    -- The path of the source file.
    { key := "fileName", cls := .noEffect },
    -- Tags select which actions a run executes (`dataform run --tags`). They change
    -- neither the SQL of the table nor how it is updated; which actions a run includes is
    -- outside the model for every table alike. Not in the examined artifacts: classified
    -- from the documented meaning of the key (judgement of the implementer).
    { key := "tags", cls := .noEffect },
    -- Descriptions of the table and of its columns; its keys are classified by
    -- `descriptorFields` (`nestedUnsupported`).
    { key := "actionDescriptor", cls := .read, shape := Json.isObj } ]

/-- Keys of an incremental table: the common ones and the declaration of the update.

意味: 増分テーブルのキーの表。共通のキーに、更新の宣言（増分クエリ、キー、方式、全件更新の禁止）と、
増分更新に固有の機能を加えたもの。 -/
def incrementalFields : List Field :=
  commonFields ++
  [ { key := "incrementalQuery", cls := .read, shape := isStr },
    { key := "incrementalStrategy", cls := .read, shape := isStr },
    { key := "uniqueKey", cls := .read },
    { key := "protected", cls := .read, shape := isBool },
    -- What happens when the columns of the query change.
    { key := "onSchemaChange", cls := .feature [.str "IGNORE"] },
    -- Statements run before and after the incremental query.
    { key := "incrementalPreOps", cls := .feature [.arr []] },
    { key := "incrementalPostOps", cls := .feature [.arr []] } ]

/-- Keys of the document.

意味: コンパイル結果の文書の最上位のキーの表。 -/
def topFields : List Field :=
  [ { key := "tables", cls := .read, shape := isArr },
    { key := "operations", cls := .read, shape := isArr },
    { key := "assertions", cls := .read, shape := isArr },
    { key := "declarations", cls := .read, shape := isArr },
    { key := "projectConfig", cls := .read, shape := Json.isObj, required := true },
    { key := "graphErrors", cls := .read, shape := Json.isObj },
    { key := "dataformCoreVersion", cls := .read, shape := isStr, required := true },
    -- The list of the targets of the actions above; the actions themselves are read.
    { key := "targets", cls := .noEffect },
    -- Data for compilation at run time.
    { key := "jitData", cls := .feature [.obj []] } ]

/-- Keys of `projectConfig`.

意味: `projectConfig` のキーの表。 -/
def projectFields : List Field :=
  [ { key := "warehouse", cls := .read, shape := isStr, required := true },
    -- Defaults used by the compiler; every target in the document is already complete.
    { key := "defaultSchema", cls := .noEffect },
    { key := "assertionSchema", cls := .noEffect },
    { key := "defaultDatabase", cls := .noEffect },
    -- Where the jobs run; not part of what a query computes.
    { key := "defaultLocation", cls := .noEffect },
    -- Compilation variables: inputs of the compiler, already rendered into every compiled
    -- query that uses them; nothing reads them after compilation. Not in the examined
    -- artifacts: classified from the documented meaning of the key (judgement of the
    -- implementer). The other compiler settings that were not examined (`schemaSuffix`,
    -- `tablePrefix`, `databaseSuffix`, …) stay unknown.
    { key := "vars", cls := .noEffect } ]

/-- Keys of a declaration (a declared source).

意味: 宣言（外から受け取る入力として宣言されたソース）のキーの表。 -/
def declarationFields : List Field :=
  [ { key := "target", cls := .read, shape := isTarget, required := true },
    { key := "canonicalTarget", cls := .noEffect, shape := Json.isObj },
    { key := "fileName", cls := .noEffect },
    -- As for tables: selection of actions for a run only.
    { key := "tags", cls := .noEffect },
    { key := "actionDescriptor", cls := .read, shape := Json.isObj } ]

/-! ## Tables -/

/-- 意味: `type` と `enumType` の対応。 -/
def typePairs : List (String × String × NodeKind) :=
  [("table", "TABLE", .table), ("view", "VIEW", .view), ("incremental", "INCREMENTAL", .incremental)]

/-- 意味: 実行時にコンパイルされるテーブルを運ぶ種別（「その他」）の名前。 -/
def jitKind : String :=
  "table compiled at run time (JiT): the compile result has no SQL for it"

/-- Whether a table is compiled at run time: it carries `jitCode`, or its
`actionDescriptor.compilationMode` says so.

意味: テーブルが、実行時にコンパイルされるもの（JiT）であること。`jitCode` を持つ、または
`actionDescriptor.compilationMode` が `ACTION_COMPILATION_MODE_JIT` である。こうしたテーブルの SQL は、
実行のときに初めて作られ、コンパイル結果には無い（`query` が無い）。 -/
def isJit (t : Json) : Bool :=
  (t.get? "jitCode").isSome ||
    ((t.get? "actionDescriptor").bind (·.getStr? "compilationMode")) ==
      some "ACTION_COMPILATION_MODE_JIT"

/-- 意味: マテリアライズドビューの種別の名前。利用者に見せる拒否の理由に、そのまま出る。 -/
def materializedViewKind : String := "materialized view"

/-- Whether a table is declared as a materialized view (`materialized: true`).

意味: テーブルが、マテリアライズドビューとして宣言されていること（`materialized` が true）。 -/
def isMaterializedView (t : Json) : Bool :=
  match t.get? "materialized" with
  | some (.bool true) => true
  | _ => false

/-- The kind of a table: a supported kind only if `type` and `enumType` both name it, the
table is not compiled at run time and it is not a materialized view; any other type is
carried as written.

A **materialized view** is carried as the kind `materialized view` and is therefore
outside the supported range, with that name as the reason a user sees. It is neither a
table nor a logical view: it is a third way of execution (its content is refreshed and
recomputed by the engine, and how fresh it is affects what a requirement can say). Its
support is planned after phase E7 (owner decision of the ninth directive); until then it
is refused and never read as a view.

意味: テーブルの種別。実行時にコンパイルされるテーブル（`isJit`）は、`type` が何であっても
「その他」（名前は `jitKind`）。マテリアライズドビュー（`materialized` が true）は「その他」（名前は
`materialized view`）で、対応範囲の外であり、利用者にはその名前が理由として示される。通常の
テーブルとも論理ビューとも違う実行方式（内容の更新・再計算とデータの鮮度が要件の成立に関わる）で
あり、対応は E7 より後に計画している（所有者の決定）。それまでは理由つきで断り、ビューとして読む
ことはしない。それ以外は、`type` と `enumType` の両方が同じ対応している種別を指すときだけ、その種別。
それ以外は、当てはめずに「その他」（`type` に書かれた名前。無ければ `enumType`、どちらも無ければ
`unknown`）。 -/
def kindOf (t : Json) : NodeKind :=
  if isJit t then .other jitKind else
  if isMaterializedView t then .other materializedViewKind else
  match t.getStr? "type", t.getStr? "enumType" with
  | some ty, some en =>
    match typePairs.find? (fun p => p.1 == ty && p.2.1 == en) with
    | some p => p.2.2
    | none => .other ty
  | some ty, none => .other ty
  | none, some en => .other en
  | none, none => .other "unknown"

/-- 意味: `type` と `enumType` が、対応している別々の種別を指していること（食い違い）。 -/
def typeConflict (t : Json) : Bool :=
  match t.getStr? "type", t.getStr? "enumType" with
  | some ty, some en =>
    typePairs.any (·.1 == ty) && typePairs.any (·.2.1 == en) &&
      !typePairs.any (fun p => p.1 == ty && p.2.1 == en)
  | _, _ => false

/-- 意味: テーブルの種別に応じたキーの表。 -/
def fieldsFor (k : NodeKind) : List Field :=
  if k = .incremental then incrementalFields else commonFields

/-- 意味: 増分テーブルの更新の宣言（成果物から読んだもの）。 -/
def incrementalOf (t : Json) : RawIncremental :=
  let strategy := t.getStr? "incrementalStrategy"
  let key := DeclaredKey.ofJson (t.get? "uniqueKey")
  { query := t.getStr? "incrementalQuery", strategy := strategy, uniqueKey := key
    update := dataformUpdate strategy key
    fullRefresh := dataformFullRefresh ((t.get? "protected").bind Json.bool?) }

/-- The node read from one entry of `tables`.

意味: `tables` の要素一つから読み取ったノード。名前は `target` から、種別は `type` と `enumType`
から、依存先は `dependencyTargets` から、作成のクエリは `query` そのもの。増分テーブルなら更新の
宣言を持つ。対応している種別のテーブルでは、テーブルのキーと、その中のオブジェクトのキーを表に
照らして、対応範囲の外にある理由を挙げる（それ以外の種別は、種別そのものが理由になる）。 -/
def tableNode (t : Json) : RawNode :=
  let kind := kindOf t
  { name := nameOf t, kind := kind, aliases := [], declaredDeps := depsOf t
    compiledSql := t.getStr? "query"
    incremental := if kind = .incremental then some (incrementalOf t) else none
    declaredUnsupported :=
      if supportedNodeKind kind then classify (fieldsFor kind) "" t ++ nestedUnsupported t
      else [] }

/-- 意味: 操作（`operations` の要素）から読み取ったノード。名前と依存先だけを持ち、種別は「操作」。 -/
def operationNode (a : Json) : RawNode :=
  { name := nameOf a, kind := .operation, aliases := [], declaredDeps := depsOf a
    compiledSql := none }

/-- 意味: アサーション（`assertions` の要素）から読み取ったノード。名前と依存先だけを持ち、種別は
「その他（assertion）」。 -/
def assertionNode (a : Json) : RawNode :=
  { name := nameOf a, kind := .other "assertion", aliases := [], declaredDeps := depsOf a
    compiledSql := none }

/-- 意味: 文書の、名前 `k` の配列の要素（無ければ空）。 -/
def entries (j : Json) (k : String) : List Json := ((j.get? k).bind Json.items?).getD []

/-- 意味: 文書のアサーションの名前の一覧。 -/
def assertionNames (j : Json) : List String := (entries j "assertions").map nameOf

/-- 意味: 文書から読み取ったノードの一覧。テーブル、操作、アサーションの順。テーブルのアサーションへの依存は、実行の順序だけの
依存である。 -/
def nodes (j : Json) : List RawNode :=
  (entries j "tables").map (fun t => (tableNode t).orderedBy (assertionNames j)) ++ (entries j "operations").map operationNode ++
    (entries j "assertions").map assertionNode

/-- 意味: 文書から読み取った、宣言されたソースの名前の一覧（`declarations` から）。 -/
def sources (j : Json) : List String := (entries j "declarations").map nameOf

/-- 意味: 文書に書かれたツールの版。 -/
def version (j : Json) : String := (j.getStr? "dataformCoreVersion").getD ""

/-- 意味: アクション一つの、名前と依存先についての形の欠陥。 -/
def actionProblems (label : String) (a : Json) : List String :=
  shapeProblems
    [ { key := "target", cls := .read, shape := isTarget, required := true },
      { key := "dependencyTargets", cls := .read, shape := isTargets } ]
    (label ++ " " ++ nameOf a) a

/-- 意味: `graphErrors` の中の誤りの一覧（どの種類の誤りも合わせて）。 -/
def graphErrorItems (g : Json) : List Json := g.fields.flatMap fun kv => (kv.2.items?).getD []

/-- 意味: 誤り 1 つについて書く文。誤りのあるファイル（プロジェクトの中の相対パスのときだけ）、アクションの名前、
誤りの文の最初の行。スタックトレースと絶対パスは書かない（実行した環境のパスを含みうる）。

例: `definitions/a.sqlx: Could not resolve "x"`。 -/
def graphErrorText (e : Json) : Option String :=
  let file := (e.getStr? "fileName").filter fun f => !(f.startsWith "/" || f.startsWith "\\" || f.contains ':')
  let action := match e.get? "actionTarget" with
    | some t => (t.getStr? "name").map fun n =>
        ".".intercalate ((t.getStr? "database").toList ++ (t.getStr? "schema").toList ++ [n])
    | none => e.getStr? "actionName"
  match file.toList ++ (action.map ("action " ++ ·)).toList ++ ((e.getStr? "message").map firstLine).toList with
  | [] => none
  | parts => some (": ".intercalate parts)

/-- 意味: コンパイラが誤りを報告していることを伝える文。誤りの件数、それぞれの誤り（`graphErrorText`）、次にすること。
`graphErrors` に中身があるのに誤りが 1 つも書かれていないときは、そう述べる。

例: `the compiler reported 1 error(s) (graphErrors is not empty): definitions/a.sqlx: Could not resolve "x"; …`。 -/
def graphErrorsMessage (g : Json) : String :=
  if (graphErrorItems g).isEmpty then
    "graphErrors of the compile result is not empty, although it lists no error; a compile result without errors has an empty object there. Give the unmodified output of `dataform compile --json`"
  else
    "the compiler reported " ++ toString (graphErrorItems g).length ++ " error(s) (graphErrors is not empty)" ++
      (match (graphErrorItems g).filterMap graphErrorText with
        | [] => ""
        | ms => ": " ++ "; ".intercalate ms) ++
      "; repair the project until `dataform compile` reports no error, and give the new result"

/-- 意味: SQL として読むキー `key` の値が、空か空白だけであることの報告。 -/
def blankSql (t : Json) (key : String) : List String :=
  match t.getStr? key with
  | some s => if blank s then ["table " ++ nameOf t ++ ": " ++ key ++ " is empty"] else []
  | none => []

/-- The reasons for which the document is unusable.

意味: 文書が「使えない」理由の一覧。文書がオブジェクトでない、`graphErrors` が空でない
（コンパイラが誤りを報告している）、読み取るキーの型が違う・必須の
キーが無い、`type` と `enumType` が食い違う、対応している種別のテーブルのクエリ（`query`、
`incrementalQuery`）が空か空白だけである（SQL が無いものとして扱う）。 -/
def malformed (j : Json) : List String :=
  if !j.isObj then ["the compile result is not a JSON object"] else
  shapeProblems topFields "compile result" j ++
  (if !namesVersion (version j) then
    ["the compile result names no tool version (dataformCoreVersion is missing or has no digit): the tool version is the provenance of the artifact"]
   else []) ++
  (match j.get? "graphErrors" with
    | some g => if g.fields.isEmpty then [] else [graphErrorsMessage g]
    | none => []) ++
  shapeProblems projectFields "projectConfig" ((j.get? "projectConfig").getD (.obj [])) ++
  (entries j "tables").flatMap (fun t =>
    actionProblems "table" t ++
    (if supportedNodeKind (kindOf t) then
      shapeProblems (fieldsFor (kindOf t)) ("table " ++ nameOf t) t ++
      blankSql t "query" ++ blankSql t "incrementalQuery" else []) ++
    (if typeConflict t then
      ["table " ++ nameOf t ++ ": type and enumType name different kinds"] else [])) ++
  (entries j "operations").flatMap (actionProblems "operation") ++
  (entries j "assertions").flatMap (actionProblems "assertion") ++
  (entries j "declarations").flatMap fun d =>
    shapeProblems declarationFields ("declaration " ++ nameOf d) d

/-- 意味: 名前の部分に、そのままつなげない文字列を持つアクションについての報告。 -/
def namePartProblems (a : Json) : List (String × String × String) :=
  let own := (a.get? "target").map badParts |>.getD []
  let deps := (((a.get? "dependencyTargets").bind Json.items?).getD []).flatMap badParts
  (own ++ deps).map fun p => (nameOf a, "name part that cannot be joined with dots", Json.quote p)

/-- What the document declares, outside the tables, that has no formal meaning.

意味: 文書が、テーブルの外で宣言している、形式的な意味を定めていないものの一覧。文書と
`projectConfig` と宣言（ソース）の、知らないキーや使われている機能、そのままつなげない名前の部分。
これらは、どのノードにも帰せられないので、成果物全体が対応範囲の外になる。 -/
def unsupported (j : Json) : List (String × String × String) :=
  (classify topFields "" j).map (fun f => ("", f.1, f.2)) ++
  (classify projectFields "projectConfig." ((j.get? "projectConfig").getD (.obj []))).map
    (fun f => ("", f.1, f.2)) ++
  (entries j "declarations").flatMap (fun d =>
    (classify declarationFields "" d ++ nestedUnsupported d).map fun f => (nameOf d, f.1, f.2)) ++
  (["tables", "operations", "assertions", "declarations"].flatMap (entries j)).flatMap
    namePartProblems

/-- 意味: この読み取りに当てはまる注記。 -/
def notes (j : Json) : List String :=
  [ "The compile result is read as the caller supplied it; that it is the unmodified output of `dataform compile --json` for the project that is run is not checked.",
    "Declared dependencies are `dependencyTargets` as written. That every table the SQL reads is among them is checked when the SQL is analysed, not here.",
    "Columns are not part of the compile result: not delivered.",
    "A table declared `protected` is taken as never rebuilt (a run with --full-refresh still runs its incremental statement); a run with --override-protected rebuilds it and is outside the model.",
    "A full refresh is modelled as running the creation query (`query`). The compile result does not depend on the run flag --full-refresh.",
    "Dependencies are those of each action's own definition. Statements of other actions (operations, pre/post operations of other tables) that write a table are not analysed here and are not part of that table's closure. That nothing outside the closure of a verified table (such an action, another project, a manual change) writes the tables of the closure is an outside premise, not checked.",
    "A table compiled at run time (JiT: jitCode, compilationMode JIT) has no SQL in the compile result; it is carried as an unsupported node and its SQL is never derived from jitCode." ] ++
  (if confirmedVersions.contains (version j) then [] else
    [ "VERSION NOT CONFIRMED: tool version " ++ version j ++ " is not the examined version (3.2.1). The compile result was read on the assumption that it has the same form and meaning; this was not checked." ])

/-- 意味: この読み取りの警告。ツールの版が調べた版でないこと。 -/
def warnings (j : Json) : List Warning :=
  if confirmedVersions.contains (version j) then [] else
    [ { code := "version_not_confirmed", subject := "dataform " ++ version j
        confirm := "The document has the structure the reading rules know (every key classified), but this Dataform core version is not the examined one (3.2.1). To be confirmed outside Flowtract: this version writes the compile result with the same meaning and runs the same statements as the examined version." } ]

/-- The reading of a Dataform compile result.

意味: Dataform のコンパイル結果（JSON の値）の読み取り。ノード、ソース、実行先
（`projectConfig.warehouse`）、ツールの版（`dataformCoreVersion`）、使えない理由、成果物全体に
ついて対応範囲の外にある理由を作る。

例: テーブル 19 個、操作 2 個、アサーション 3 個、宣言 3 個の文書から、ノード 24 個とソース 3 個。 -/
def read (j : Json) : Reading :=
  { extraction := ⟨.dataform, ("dataform", version j), ⟨nodes j, sources j⟩⟩
    warehouse := (((j.get? "projectConfig").bind (·.getStr? "warehouse"))).getD ""
    formatVersion := ""
    versionConfirmed := confirmedVersions.contains (version j)
    malformed := malformed j
    unsupported := unsupported j
    info := (nodes j).map fun n => ⟨n.name, n.name, none⟩
    sameBranches := []
    notes := notes j
    warnings := warnings j }

/-! ## What the rule guarantees -/

/-- 題名: Dataform の文書のどのテーブルも、作成のクエリ・依存先・増分クエリ・更新の宣言を書かれたとおりに持つノードとして読み取られる

**Every table of the document is read, and what is read is what is written.** For each
entry of `tables` the reading has a node whose creation query is the entry's `query`,
whose declared dependencies are its `dependencyTargets` (the assertions among them apart: they fix
the order of the run only), and — if it is incremental —
whose incremental query is its `incrementalQuery` and whose update is what the mapping
rule gives for its `incrementalStrategy` and `uniqueKey`. No query is taken from another
key, and the creation query is never used as the incremental one.

**文書の `tables` のどの要素についても、読み取り結果にノードがあり、その作成のクエリは要素の
`query` そのもの、宣言された依存先は `dependencyTargets` そのものである（そのうちアサーションは、順序だけの依存として別に持つ）。** 増分テーブルなら、
増分クエリは `incrementalQuery` そのもの、更新は、書かれた `incrementalStrategy` と `uniqueKey` に
対応づけの規則を当てたもの、全件更新を許すかどうかは `protected` から決めたものである。全件更新の
クエリは別に持たない（Dataform の全件更新は、作成のクエリを使う）。ほかの
キーからクエリを取ることも、作成のクエリを増分クエリとして使うこともない。

変数:
* `j` — コンパイル結果の文書。例: `dataform compile --json` の出力
* `t` — その `tables` の要素。例: テーブル `mart.orders_current`
* `n` — 対応する、読み取ったノード。例: 読み取った `flowtract-fixture.mart.orders_current`
* `inc` — そのノードの増分更新の宣言。例: キー `order_id` の宣言 -/
theorem table_read (j : Json) (t : Json) (ht : t ∈ entries j "tables") :
    ∃ n ∈ (read j).extraction.content.nodes,
      n.name = nameOf t ∧ n.kind = kindOf t ∧ n.compiledSql = t.getStr? "query" ∧
      n.declaredDeps = (depsOf t).filter (¬ (assertionNames j).contains ·) ∧
      n.ordering = (depsOf t).filter (assertionNames j).contains ∧
      (n.kind ≠ .incremental → n.incremental = none) ∧
      (n.kind = .incremental → ∃ inc, n.incremental = some inc ∧
        inc.query = t.getStr? "incrementalQuery" ∧
        inc.strategy = t.getStr? "incrementalStrategy" ∧
        inc.uniqueKey = DeclaredKey.ofJson (t.get? "uniqueKey") ∧
        inc.update = dataformUpdate inc.strategy inc.uniqueKey ∧
        inc.fullRefresh = dataformFullRefresh ((t.get? "protected").bind Json.bool?) ∧
        inc.refresh = none) := by
  refine ⟨(tableNode t).orderedBy (assertionNames j), ?_, rfl, rfl, rfl, rfl, rfl, fun hk => ?_, fun hk => ?_⟩
  · show _ ∈ nodes j
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨t, ht, rfl⟩))
  · have hk' : kindOf t ≠ .incremental := hk
    simp [RawNode.orderedBy, tableNode, hk']
  · have hk' : kindOf t = .incremental := hk
    exact ⟨incrementalOf t, by simp [RawNode.orderedBy, tableNode, hk'], rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 題名: Dataform のノードに、規則に無いキーか、既定値以外の値を持つ意味の無い機能のキーがあれば、そのノードは対応範囲外の理由を持つ

**A table with a key the rules do not know, or with a feature that is used, is never
read as supported.** Its node is outside the supported range — by its kind, or because the
key is reported — so no verification that has it in the closure is established
(`unsupported_node_rejected`).

**規則が知らないキーを持つテーブル、または意味を定めていない機能が使われているテーブルは、
対応しているノードとして読み取られることはない。** そのノードには、対応範囲の外にある理由が
必ず付く（種別が対応していないか、そのキーが報告される）。したがって、それを依存閉包に含む検証は
成立しない。

変数:
* `t` — `tables` の要素。例: `preOps` を持つテーブル
* `k` — そのキー。例: `preOps`
* `v` — その値。例: `["DECLARE …"]`
* `f` — キーの表にある、そのキーの定義（あれば）。例: 既定値 `[]` の機能
* `defaults` — 機能が使われていないことを表す値の一覧。例: `[]` -/
theorem table_unknown_or_feature_unsupported (t : Json) (k : String) (v : Json)
    (hkv : (k, v) ∈ t.fields)
    (h : findField (fieldsFor (kindOf t)) k = none ∨
      ∃ f defaults, findField (fieldsFor (kindOf t)) k = some f ∧ f.cls = .feature defaults ∧
        defaults.any v.same = false) :
    (tableNode t).unsupported ≠ [] := by
  intro hnil
  simp only [RawNode.unsupported, List.append_eq_nil_iff] at hnil
  obtain ⟨⟨hkind, hdecl⟩, -⟩ := hnil
  have hs : supportedNodeKind (kindOf t) = true := by
    cases hsk : supportedNodeKind (kindOf t) with
    | true => rfl
    | false => simp [tableNode, hsk] at hkind
  have hc : classify (fieldsFor (kindOf t)) "" t = [] := by
    simp only [tableNode, hs, ↓reduceIte, List.append_eq_nil_iff] at hdecl
    exact hdecl.1
  obtain ⟨f, hf, hdef⟩ := classify_nil _ _ _ hc k v hkv
  rcases h with hnone | ⟨f', defaults, hf', hcls, hany⟩
  · rw [hnone] at hf
    cases hf
  · rw [hf'] at hf
    cases hf
    rw [hdef defaults hcls] at hany
    cases hany

/-- 題名: Dataform のノードの入れ子の部分に対応範囲外のものがあれば、そのノードは対応範囲外の理由を持つ

**A table with anything reported about the objects inside it is never read as
supported.**

**テーブルの中のオブジェクト（`target`、`canonicalTarget`、`dependencyTargets` の要素、
`actionDescriptor` とその `columns` の要素）について、対応範囲の外にある理由が一つでも挙がる
テーブルは、対応しているノードとして読み取られることはない。** 規則が知らないキー（実行時に
コンパイルする設定 `actionDescriptor.compilationMode` など）は、入れ子の中にあっても読み飛ばされ
ない（`classifyAt_unknown`）。

変数:
* `t` — `tables` の要素。例: `actionDescriptor` に `compilationMode: "JIT"` を持つテーブル -/
theorem table_nested_unsupported (t : Json) (h : nestedUnsupported t ≠ []) :
    (tableNode t).unsupported ≠ [] := by
  intro hnil
  simp only [RawNode.unsupported, List.append_eq_nil_iff] at hnil
  obtain ⟨⟨hkind, hdecl⟩, -⟩ := hnil
  have hs : supportedNodeKind (kindOf t) = true := by
    cases hsk : supportedNodeKind (kindOf t) with
    | true => rfl
    | false => simp [tableNode, hsk] at hkind
  simp only [tableNode, hs, ↓reduceIte, List.append_eq_nil_iff] at hdecl
  exact h hdecl.2

/-- 意味: テーブルの中の、規則がキーを調べるオブジェクトの一覧（キーの表と値の組）。`target`、
`canonicalTarget`、`dependencyTargets` の要素、`actionDescriptor`、その `columns` の要素。

例: `target` と、`dependencyTargets` に 2 つの依存先を持つテーブルでは、3 つ。 -/
def nestedObjects (t : Json) : List (List Field × Json) :=
  ((t.get? "target").toList ++ (t.get? "canonicalTarget").toList).map (targetFields, ·) ++
  (((t.get? "dependencyTargets").bind Json.items?).getD []).map (targetFields, ·) ++
  (t.get? "actionDescriptor").toList.map (descriptorFields, ·) ++
  ((((t.get? "actionDescriptor").bind (·.get? "columns")).bind Json.items?).getD []).map
    (columnFields, ·)

/-- 題名: Dataform のテーブルの中のどのオブジェクトに、知らないキーか使われている機能のキーがあっても、そのノードは対応範囲外の理由を持つ

**テーブルの `target`、`canonicalTarget`、`dependencyTargets` の要素、`actionDescriptor`、その
`columns` の要素のどれかに、規則が知らないキーか、既定値以外の値を持つ機能のキーがあれば、その
テーブルは、対応しているノードとして読み取られない。** オブジェクトでない値も同じである。

変数:
* `t` — `tables` の要素。例: `dependencyTargets` の要素にキー `region` を持つテーブル
* `table` — その中のオブジェクトのキーの表。例: `target` のキーの表
* `v` — その中のオブジェクト。例: `{"database": …, "region": "eu"}` -/
theorem table_nested_key_unsupported (t : Json) (table : List Field) (v : Json)
    (hv : (table, v) ∈ nestedObjects t) (h : Unaccepted table v) :
    (tableNode t).unsupported ≠ [] := by
  apply table_nested_unsupported
  intro hnil
  simp only [nestedUnsupported, List.append_eq_nil_iff] at hnil
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hnil
  have at_ : ∀ (tb : List Field) (key : String), classifyAt tb "" t key = [] →
      v ∈ (t.get? key).toList → Unaccepted tb v → False := by
    intro tb key hc hm hu
    cases hg : t.get? key with
    | none => simp [hg] at hm
    | some w =>
      have : v = w := by simpa [hg] using hm
      subst this
      exact classifyObject_unaccepted tb _ v hu (by simpa [classifyAt, hg] using hc)
  have items_ : ∀ (tb : List Field) (pre : String) (p : Json) (key : String),
      classifyItems tb pre p key = [] →
      v ∈ ((p.get? key).bind Json.items?).getD [] → Unaccepted tb v → False := by
    intro tb pre p key hc hm hu
    cases hg : p.get? key with
    | none => simp [hg] at hm
    | some w =>
      cases w with
      | arr xs =>
        have hm' : v ∈ xs := by simpa [hg, Json.items?] using hm
        simp only [classifyItems, hg, List.flatMap_eq_nil_iff] at hc
        exact classifyObject_unaccepted tb _ v hu (hc v hm')
      | _ => simp [hg, Json.items?] at hm
  simp only [nestedObjects, List.mem_append, List.mem_map, Prod.mk.injEq] at hv
  rcases hv with ((⟨w, hw, rfl, rfl⟩ | ⟨w, hw, rfl, rfl⟩) | ⟨w, hw, rfl, rfl⟩) | ⟨w, hw, rfl, rfl⟩
  · rcases hw with hw | hw
    · exact at_ _ _ h1 hw h
    · exact at_ _ _ h2 hw h
  · exact items_ _ _ _ _ h3 hw h
  · exact at_ _ _ h4 hw h
  · refine items_ _ _ _ _ h5 ?_ h
    cases hd : t.get? "actionDescriptor" with
    | none => simp [hd] at hw
    | some d => simpa [hd] using hw

/-- 題名: Dataform の文書の操作とアサーションは名前と依存先を保った対応範囲外のノードとして、宣言はソースとして、どれも読み取られる

**Every operation, assertion and declaration of the document is read.** Together with
`table_read`: no entry of the four sections of actions is dropped.

**文書の `operations`・`assertions` のどの要素についても、読み取り結果に、その名前と宣言された
依存先を持つノードがあり（種別は「操作」「その他（assertion）」で、対応しているノードになることは
ない）、`declarations` のどの要素の名前も、宣言されたソースにある。** `table_read` と合わせて、
アクションの 4 つの節のどの要素も落とさない。これら以外の節（規則が知らない最上位のキー）がある
文書は、成果物の全体が対応範囲の外になる。

変数:
* `j` — コンパイル結果の文書。例: `dataform compile --json` の出力
* `a` — `operations`・`assertions`・`declarations` の要素。例: 操作 `op_purge_old_events`
* `n` — 対応する、読み取ったノード。例: 種別「操作」のノード -/
theorem actions_read (j : Json) :
    (∀ a ∈ entries j "operations", ∃ n ∈ (read j).extraction.content.nodes,
      n.name = nameOf a ∧ n.kind = .operation ∧ n.declaredDeps = depsOf a) ∧
    (∀ a ∈ entries j "assertions", ∃ n ∈ (read j).extraction.content.nodes,
      n.name = nameOf a ∧ n.kind = .other "assertion" ∧ n.declaredDeps = depsOf a) ∧
    ∀ a ∈ entries j "declarations", nameOf a ∈ (read j).extraction.content.sources := by
  refine ⟨fun a ha => ⟨operationNode a, ?_, rfl, rfl, rfl⟩,
    fun a ha => ⟨assertionNode a, ?_, rfl, rfl, rfl⟩, fun a ha => ?_⟩
  · show operationNode a ∈ nodes j
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨a, ha, rfl⟩))
  · show assertionNode a ∈ nodes j
    exact List.mem_append_right _ (List.mem_map.2 ⟨a, ha, rfl⟩)
  · show nameOf a ∈ sources j
    exact List.mem_map.2 ⟨a, ha, rfl⟩

/-- 題名: コンパイラが誤りを報告している Dataform の文書は、使えないとされる

**A document in which the compiler reported errors is unusable.**

**コンパイラが誤りを報告している文書（`graphErrors` が空でない）は、「使えない」とされる。**

変数:
* `j` — コンパイル結果の文書（オブジェクト）。例: 参照先の無いテーブルを含むプロジェクトの出力
* `g` — その `graphErrors` の値。例: `compilationErrors` の一覧を持つオブジェクト -/
theorem graph_errors_unusable (j : Json) (g : Json) (hg : j.get? "graphErrors" = some g)
    (hne : g.fields.isEmpty = false) : (read j).malformed ≠ [] := by
  show malformed j ≠ []
  unfold malformed
  split
  · simp
  · simp [hg, hne]

/-- 題名: 調べた版でない Dataform の文書の読み取りは、版を確認したとは報告されず、版が未確認であることの警告が必ず付く

**A document of a core version that was not examined is always read with the warning
"compatibility assumed, not confirmed".** No version is refused for its number alone, and
none but the examined one is read without the warning.

**ツールの版が、調べた版（3.2.1）でない文書の読み取りには、版が確認されていないことの警告
（`version_not_confirmed`）が必ずあり、「版を確認した」とは報告されない。** 版の番号だけを理由に
文書を拒否することはしない（知らないキー・形の違いは、キーの表が別に拒否する）。確認していない版を
確認した版として報告することもない。

変数:
* `j` — コンパイル結果の文書。例: `dataformCoreVersion` が `3.3.0` の文書
* `w` — その警告。例: 対象が `dataform 3.3.0` の警告 -/
theorem unconfirmed_version_warned (j : Json) (h : confirmedVersions.contains (version j) = false) :
    (read j).versionConfirmed = false ∧
      ∃ w ∈ (read j).warnings, w.code = "version_not_confirmed" := by
  refine ⟨h, ?_⟩
  show ∃ w ∈ warnings j, _
  unfold warnings
  rw [h]
  exact ⟨_, List.mem_singleton.2 rfl, rfl⟩

/-- 題名: Dataform の実行時にコンパイルされるテーブルは、更新の宣言を持たない対応範囲外のノードとして読み取られ、SQL を jitCode から作らない

**A table compiled at run time is never read as supported, and no SQL is read for it
from `jitCode`.**

**実行時にコンパイルされるテーブル（`isJit`）は、対応しているノードとして読み取られることはない。**
種別は「その他」（実行時にコンパイルされる、という名前）で、対応範囲の外にある理由が必ず付き、
更新の宣言を持たず、作成のクエリは `query` に書かれたもの（無ければ「なし」）のままである:
`jitCode` から SQL を作ることはしない。

変数:
* `t` — `tables` の要素。例: `jitCode` を持ち `query` を持たないテーブル -/
theorem jit_unsupported (t : Json) (h : isJit t = true) :
    (tableNode t).kind = .other jitKind ∧ (tableNode t).unsupported ≠ [] ∧
      (tableNode t).incremental = none ∧ (tableNode t).compiledSql = t.getStr? "query" := by
  have hk : kindOf t = .other jitKind := by simp [kindOf, h]
  refine ⟨hk, ?_, by simp [tableNode, hk], rfl⟩
  simp [RawNode.unsupported, tableNode, hk, supportedNodeKind]

/-- 意味: 文書のツールの版（`dataformCoreVersion`）の値だけを `v` に置き換えたもの。そのキーが無ければ、
何も変えない。

例: 版が `3.2.1` の文書から、版だけが `3.3.0` の文書。 -/
def withVersion (j : Json) (v : String) : Json :=
  match j with
  | .obj fs => .obj (fs.map fun kv =>
      if kv.1 = "dataformCoreVersion" then (kv.1, .str v) else kv)
  | j => j

theorem withVersion_get (j : Json) (v k : String) : (withVersion j v).get? k =
    if k = "dataformCoreVersion" then (j.get? k).map fun _ => .str v else j.get? k := by
  cases j with
  | obj fs =>
    simp only [withVersion, Json.get?, Json.fields]
    induction fs with
    | nil => simp
    | cons kv fs ih =>
      obtain ⟨a, x⟩ := kv
      simp only [List.map_cons, List.lookup_cons]
      by_cases ha : a = "dataformCoreVersion"
      · subst ha
        by_cases hk : k = "dataformCoreVersion"
        · simp [hk]
        · have hb : (k == "dataformCoreVersion") = false := by simpa using hk
          simp only [↓reduceIte, List.lookup_cons, hb, hk] at ih ⊢
          exact ih
      · simp only [ha, ↓reduceIte, List.lookup_cons]
        cases hb : k == a with
        | false => exact ih
        | true =>
          have hka : k = a := by simpa using hb
          have hk : k ≠ "dataformCoreVersion" := fun h => ha (hka ▸ h)
          simp [hk]
  | _ => simp [withVersion, Json.get?, Json.fields]

theorem withVersion_entries (j : Json) (v k : String) (hk : k ≠ "dataformCoreVersion") :
    entries (withVersion j v) k = entries j k := by
  simp [entries, withVersion_get, hk]

theorem withVersion_classify (j : Json) (v : String) :
    classify topFields "" (withVersion j v) = classify topFields "" j := by
  cases j with
  | obj fs =>
    simp only [withVersion, classify, Json.fields, List.flatMap_map]
    congr 1
    funext kv
    by_cases hk : kv.1 = "dataformCoreVersion"
    · simp [hk, classifyKey, findField, topFields]
    · simp [hk]
  | _ => rfl

/-- 題名: 受け付けられる Dataform の文書は、ツールの版の値だけを、数字を含むほかの値に変えても、同じ内容として受け付けられる

**使えない理由の無い文書のツールの版の値を、数字を含むほかのどの値に変えても、使えない理由は無いまま
で、成果物の全体について対応範囲外のものも、読み取ったノードとソースも変わらない。** 版の番号の値
だけを理由に文書を拒否することは無い。版が確かめたものでなければ、警告が付く
（`unconfirmed_version_warned`）。

変数:
* `j` — コンパイル結果の文書。例: 版が `3.2.1` の文書
* `v` — 別の版の値。例: `3.3.0` -/
theorem version_alone_accepted (j : Json) (v : String) (hv : namesVersion v = true)
    (h : (read j).malformed = []) :
    (read (withVersion j v)).malformed = [] ∧
      (read (withVersion j v)).unsupported = (read j).unsupported ∧
      (read (withVersion j v)).extraction.content = (read j).extraction.content := by
  have e1 := withVersion_entries j v "tables" (by decide)
  have e2 := withVersion_entries j v "operations" (by decide)
  have e3 := withVersion_entries j v "assertions" (by decide)
  have e4 := withVersion_entries j v "declarations" (by decide)
  have g1 : (withVersion j v).get? "projectConfig" = j.get? "projectConfig" := by
    simp [withVersion_get]
  have g2 : (withVersion j v).get? "graphErrors" = j.get? "graphErrors" := by
    simp [withVersion_get]
  refine ⟨?_, ?_, ?_⟩
  · show malformed (withVersion j v) = []
    have h : malformed j = [] := h
    have ho : j.isObj = true := by
      cases hj : j.isObj with
      | true => rfl
      | false => simp [malformed, hj] at h
    have ho' : (withVersion j v).isObj = true := by
      cases j <;> simp_all [Json.isObj, withVersion]
    unfold malformed at h ⊢
    simp only [ho, ho', Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_eq_nil_iff,
      e1, e2, e3, e4, g1, g2] at h ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
    · simp only [shapeProblems, List.flatMap_eq_nil_iff] at h1 ⊢
      intro f hf
      have := h1 f hf
      rw [withVersion_get]
      by_cases hk : f.key = "dataformCoreVersion"
      · have hs : f.shape (.str v) = true := by
          simp only [topFields, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | (exact absurd hk (by decide)) | rfl
        simp only [hk, ↓reduceIte] at this ⊢
        cases hg : j.get? "dataformCoreVersion" with
        | none => simpa [hg] using this
        | some x => simp [hs]
      · simpa [hk] using this
    · have hver : version (withVersion j v) = v := by
        have hn : namesVersion (version j) = true := by
          cases hn : namesVersion (version j) with
          | true => rfl
          | false => simp [hn] at h2
        cases hg : j.get? "dataformCoreVersion" with
        | none => simp [version, Json.getStr?, hg, namesVersion] at hn
        | some x => simp [version, Json.getStr?, withVersion_get, hg, Json.str?]
      simp [hver, hv]
  · show unsupported (withVersion j v) = unsupported j
    simp only [unsupported, withVersion_classify, e1, e2, e3, e4, g1, List.flatMap_cons,
      List.flatMap_nil]
  · show (⟨nodes (withVersion j v), sources (withVersion j v)⟩ : Content) = ⟨nodes j, sources j⟩
    simp only [nodes, sources, assertionNames, e1, e2, e3, e4]

end Flowtract.Adapter.Dataform
