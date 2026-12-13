import Flowtract.Adapter.Policy

/-!
# Flowtract.Adapter.Dbt — reading the compile results of dbt

The artifact is the directory `dbt compile` writes (`target`): `manifest.json` (schema
version v12), `run_results.json` (schema version v6) and the compiled texts under
`compiled/`. Examined: dbt-core 1.12.8 with dbt-bigquery 1.12.5.

**One compile result holds one of the two queries of an incremental model.** Which one
depends on whether the model's table existed when the project was compiled, and nothing
in the artifact says which state that was. The reading therefore takes the compile result
of the creation state (`--compiled`) and, optionally, a second one of the incremental
state (`--compiled-incremental`). Which directory is which is the **caller's statement**
— a trust boundary, said in the report. The two must be different invocations of dbt: the
same `metadata.invocation_id` in both makes the input unusable (`invocationProblems`); a
pair given the wrong way round cannot be told from the artifacts.

**Without the second compile result** the incremental query of an incremental model is
not known. Such a model is then carried as a node that is outside the supported range —
kind `other` with the name `noIncrementalResult`, without a declaration of an update —
never as an incremental node with an invented or reused query, and never as a table
(`nodeKind`, `incremental_without_result_unsupported`). The extraction as a whole is still
read: a target whose closure has no incremental model is read with exit code 0, a target
whose closure contains one is outside the supported range (4), with that reason. (That
this is 4 and not 3 is the judgement of the implementer.) An extraction that does carry a
node of kind incremental without its query is rejected as before
(`Flowtract.Adapter.incomplete_incremental_rejected`).

**Full refresh.** The model takes the full refresh of an incremental model to be its
creation query — the code compiled, without the full-refresh flag, in the state in which
the table does not exist. A compile result made with the flag is unusable. SQL that a
project renders only under the flag (`flags.FULL_REFRESH`, `should_full_refresh()` in
Jinja) is therefore **not read**: for such a project the real `dbt run --full-refresh`
runs a third query that is in none of the artifacts given, and nothing here detects it.
This is a limit and a trust boundary (`Flowtract.TrustBoundary`), said in the report.

**What the closure of a target does not see.** Dependencies are those of each node's own
definition. A hook (`on-run-start`, `on-run-end`, a `pre-hook` or `post-hook` of another
model) or an operation can write a table it is not a declared dependency of; such SQL is
not analysed in E1. For a named target the report lists every node outside the target's
closure that is not a supported node (`Flowtract.Adapter.outsideUnanalysed`); nothing more
is claimed. Two limits of that list: **no real artifact with `on-run-start` / `on-run-end`
hooks was examined** — that such hooks appear in `nodes` as entries of resource type
`operation` is taken from the manifest schema and is not confirmed for the examined
version; if they did not appear, they would be missing from the list. And statements that
a macro executes while a model is rendered or run (`run_query`, `{% call statement %}`),
and `dbt run-operation`, are **in no list of nodes** at all (trust boundary).

`read` is the reading rule, a total function from the handed-over content to a `Reading`:

* **Names.** A model, seed or snapshot is named `database.schema.alias`, a source
  `database.schema.identifier` — the relation in the warehouse. `relation_name` must be
  exactly that relation written with backticks; otherwise the node is unsupported. A node
  without a relation (a test, an ephemeral model, an entry of `exposures`, `unit_tests`, …)
  is named by its `unique_id`. A node has no aliases.
* **Kinds.** A model written in SQL and materialized as `table`, `view` or `incremental`
  has that kind. Everything else is carried as kind `other` with its resource type (and
  for a model its materialization and language) as written, with its name and
  dependencies, so that nothing a table depends on is dropped; it is never supported.
* **Dependencies** are `depends_on.nodes`, mapped from `unique_id` to the names above. dbt
  computes this list once, with the creation branch: it is complete for `ref()`, can miss
  a `source()` used only in the incremental branch, and never contains the model's own
  table. This is not repaired here and is said in the report; the references of the SQL
  are checked against the declared dependencies when the SQL is analysed.
* **Keys.** Every key of a model of a supported kind, of its `config`, of its `depends_on`
  and of the entries of its `columns` is classified (`nodeFields`, `configFields`,
  `dependsOnFields`, `columnFields`), and so are the keys of the manifest, of its
  `metadata` and of every source (`topFields`, `metadataFields`, `sourceFields`).
* **Update.** `incremental_strategy`, `unique_key` and `full_refresh` are mapped by
  `dbtUpdate` and `dbtFullRefresh` (`Flowtract.Adapter.Update`).
* **Unusable (exit code 3)**: a missing or unparsable `manifest.json` or
  `run_results.json`; a schema version other than manifest v12 / run-results v6;
  `run_results.json` of another invocation than the manifest, of a command other than
  `compile`, with `--empty`, with a full-refresh flag, with `defer`, `favor_state`,
  without `introspect`, with `sample` or a selection (the table below), or with a node
  that did not succeed; a compiled text that is missing or differs from `compiled_code` (compared after
  removing a carriage return before a line feed); two compile results of the same
  invocation, or that differ in anything but the times, the invocation and the compiled
  code of incremental models (`invocationProblems`, `pairProblems`); a key that is read
  with an unexpected type; compiled code of a supported model that is empty or only white
  space (treated as missing SQL).
  **Unsupported (exit code 4)**: everything the artifacts say well-formedly that the
  formal semantics does not cover.

What the artifacts cannot show — that the second compile result was really compiled in
the incremental state, environment variables, the profile, results of introspective
macros — is not checked and is said in the report.

**Macros that replace the built-in ones.** `compiled_code` is the SELECT statement only.
Which statements create and update the table (CREATE, MERGE, INSERT) is decided by the
materialization and strategy macros, and the mapping of the declared update
(`Flowtract.Adapter.Update`) describes those of the packages `dbt` and `dbt_bigquery`
(`builtinPackages`). A macro of any other package (the project itself, an installed
package) makes the artifact as a whole unsupported (exit code 4, with the macro's
`unique_id`) when it can take the place of a built-in one (`macroOverrides`): its name
without a leading `default__` / `bigquery__` (the prefixes adapter dispatch looks for;
`dispatchBase`) is the name, without such a prefix, of a macro of the built-in packages,
or its name starts with `materialization_`. Excepted, with the reason:
`generate_schema_name`, `generate_alias_name`, `generate_database_name` (also with a
prefix) — their effect is the name of the relation, which is read from `relation_name`
and checked. A macro of a package whose base name is not that of any built-in macro
(`dbt_utils.default__star`) is not refused: a macro reached only through the dispatch of
a non-built-in name is not one of the built-in statements that update a table. Nothing else of a macro entry is read. Limits, stated:

* The rule is the **judgement of the implementer** from the rules by which dbt resolves
  macros. No overriding macro was run against a real dbt; a project that changes the DML
  in a way the rule does not catch is possible.
* A `dispatch` configuration of the project (a search order of packages for dispatched
  macros) is **not recorded in the manifest** (the examined manifest has no such key), so
  it cannot be read. A macro it would select in place of a built-in one has the base name
  of that built-in macro and is caught by the rule above wherever it is in a package
  other than the built-in ones; a search order for a base name that no built-in macro has
  does not touch the built-in update statements. That this covers every use of `dispatch`
  is not established. Differences between versions of dbt-bigquery (whose version the manifest
  does not record) stay a trust boundary.
* The built-in macros themselves are taken on trust: an entry whose `package_name` is
  `dbt` or `dbt_bigquery` is not compared with the released package. Checked is that the
  key of every macro entry is `macro.<package_name>.<name>` (`macroKeyOk`; otherwise the
  input is unusable), and that the built-in macros the mapping rests on are present as
  built-ins (`requiredBuiltins`; otherwise unusable): the list of built-in names is taken
  from the manifest itself, so a manifest without them could refuse nothing.
* **Over-refusal.** A package that defines a macro with the base name of a built-in one
  makes the whole artifact unsupported, although without a `dispatch` configuration dbt
  does not let a package macro replace a built-in one. The review named macros of
  `dbt_utils` with such names (`date_spine`, `generate_series`, …; not checked against
  the package). `dispatch` is not in the manifest, so refusal is the safe side.
  Restricting the rule to the macros of the root project, or to the macros the update
  uses, would weaken it and is the owner's decision.
* A macro that is in only one of the two manifests is caught by the comparison of the two
  compile results (`pairProblems`: unusable); there is no proposition for it.
* Consequence: a project copy in which `is_incremental` is overridden in order to obtain
  the incremental branch without a warehouse is **refused** (unsupported). The two compile
  results are to be made from the unmodified project. Whether the base-name rule is
  acceptable is an open item for the owner.

**The arguments of the invocation** (`run_results.json`, `args`). Examined, with the value
that is accepted (`runProblems`, `argTable`); any other value makes the input unusable:

| key | accepted | why |
|---|---|---|
| `which` | `compile` | the artifact of another command is not a compile result |
| `empty` | `false` (must be present) | `--empty` replaces every reference by an empty query |
| `full_refresh` | absent, `null`, `false` | the flag changes what `is_incremental()` renders |
| `defer` | absent, `null`, `false` | resolves `ref()` to another environment |
| `favor_state` | absent, `null`, `false` | the same, also for nodes that exist |
| `introspect` | absent, `true` | without it, macros that query the warehouse render differently from a run |
| `sample` | absent, `null` | replaces references by samples |
| `select`, `exclude` | absent, `null`, `[]` | a selection leaves nodes uncompiled |
| `selector` | absent, `null` | the same |
| `vars` | equal in the two compile results | variables change the rendered SQL |
| `target`, `profile` | equal in the two compile results (both absent counts as equal) | another target or profile can render other SQL and names |

`target` and `profile` are in `args` only when they were given on the command line (they
are absent in the examined artifacts, which used the default); the target and profile
that were actually used are otherwise not visible. **Absent keys** (other than `empty`)
are accepted: the examined version always writes `defer`, `favor_state`, `introspect`,
`select` and `exclude`; accepting their absence is for other versions that write
manifest v12, and is the implementer's judgement.

Every other key of `args` (about seventy in the examined artifact: logging, paths,
behaviour flags such as `require_explicit_package_overrides_for_builtin_materializations`,
`event_time_start`, …) is **not examined**; that none of them changes the compiled SQL
relative to what a run executes is not established (trust boundary). The values were not
tried against a real dbt: the table is the implementer's judgement from the documented
meaning of the flags.
-/

namespace Flowtract.Adapter.Dbt

open Flowtract Flowtract.Adapter Flowtract.Dependency

/-- The schema version of `manifest.json` that is read.

意味: 読み取る `manifest.json` の形式の版（`metadata.dbt_schema_version` の値）。これ以外の版の
マニフェストは「使えない」。 -/
def manifestSchema : String := "https://schemas.getdbt.com/dbt/manifest/v12.json"

/-- The schema version of `run_results.json` that is read.

意味: 読み取る `run_results.json` の形式の版。これ以外の版は「使えない」。 -/
def runResultsSchema : String := "https://schemas.getdbt.com/dbt/run-results/v6.json"

/-- The dbt-core versions whose artifacts were examined when the rules were written.

意味: 読み取りの規則を作るときに、実際の成果物を調べた dbt-core の版の一覧。これ以外の版は
「互換性を仮定しているが、確認していない」と報告する。 -/
def confirmedVersions : List String := ["1.12.8"]

/-- One compile result of dbt, as handed over by the shell.

意味: シェルから渡された、dbt のコンパイル結果一つ分。`manifest.json` と `run_results.json` の
JSON の値（無い・解釈できないときは「なし」）、`compiled/` の下のテキスト（パスと内容。UTF-8 で
ない内容は「なし」）、受け渡しの時点で分かった欠陥。 -/
structure Compiled where
  /-- 意味: 報告に書く呼び名。例: `--compiled`。 -/
  label : String
  manifest : Option Json
  runResults : Option Json
  /-- 意味: `compiled/` の下のファイル（ディレクトリからの相対パス、内容）。 -/
  texts : List (String × Option String)
  /-- 意味: 受け渡しの時点で分かった欠陥（ファイルが無い、JSON として解釈できない）。 -/
  problems : List String

/-- 意味: マニフェストの、名前 `sec` の節の要素（識別名と値）。無ければ空。 -/
def entries (m : Json) (sec : String) : List (String × Json) := ((m.get? sec).getD .null).fields

/-- 意味: 要素の識別名（`unique_id`）。無ければ空。 -/
def idOf (e : Json) : String := (e.getStr? "unique_id").getD ""

/-- 意味: 関係（テーブルやビュー）を持つ要素の、データベース・スキーマ・テーブル名。テーブル名は、
ソースでは `identifier`、それ以外では `alias`。3 つとも文字列のときだけ決まる。 -/
def relationParts (leaf : String) (e : Json) : Option (String × String × String) :=
  match e.getStr? "database", e.getStr? "schema", e.getStr? leaf with
  | some d, some s, some a => some (d, s, a)
  | _, _, _ => none

/-- 意味: 3 つの部分を逆引用符で囲んで `.` でつないだ、関係の書き方。dbt（BigQuery）が
`relation_name` に書く形。例: `` `p`.`mart`.`sales` ``。 -/
def quotedRelation (p : String × String × String) : String :=
  "`" ++ p.1 ++ "`.`" ++ p.2.1 ++ "`.`" ++ p.2.2 ++ "`"

/-- 意味: 要素の `relation_name` が、3 つの部分から作った書き方とちょうど一致し、どの部分も
そのままつなげる文字列であること。 -/
def relationOk (leaf : String) (e : Json) : Bool :=
  match relationParts leaf e with
  | some p => e.getStr? "relation_name" == some (quotedRelation p) &&
      partOk p.1 && partOk p.2.1 && partOk p.2.2
  | none => false

/-- The name of an entry: its relation if it has one, else its `unique_id`.

意味: 要素の名前。関係を持つ（`relation_name` が文字列で、3 つの部分が決まる）なら
`データベース.スキーマ.テーブル名`、持たなければ `unique_id`。 -/
def nameOf (leaf : String) (e : Json) : String :=
  match e.getStr? "relation_name", relationParts leaf e with
  | some _, some p => qualified p.1 p.2.1 p.2.2
  | _, _ => idOf e

/-- 意味: 要素の設定（`config`）。無ければ空のオブジェクト。 -/
def configOf (e : Json) : Json := (e.get? "config").getD (.obj [])

/-- The kind of an entry of `nodes`.

意味: `nodes` の要素の種別。SQL で書かれたモデルで、`materialized` が `table`・`view`・
`incremental` のものだけが、その種別になる。それ以外は「その他」とし、書かれたままの
リソースの種類（モデルでは `model/materialized/言語`）を名前にする。 -/
def kindOf (e : Json) : NodeKind :=
  let rt := (e.getStr? "resource_type").getD "unknown"
  if rt = "model" then
    let mat := ((configOf e).getStr? "materialized").getD "unknown"
    let lang := (e.getStr? "language").getD "unknown"
    if lang = "sql" then
      if mat = "table" then .table
      else if mat = "view" then .view
      else if mat = "incremental" then .incremental
      else .other ("model/" ++ mat ++ "/" ++ lang)
    else .other ("model/" ++ mat ++ "/" ++ lang)
  else .other rt

/-- The sections of the manifest whose entries are carried as nodes of kind `other`.

意味: マニフェストの節のうち、その要素を種別「その他」のノードとして運ぶものの名前の一覧。 -/
def auxSections : List String :=
  ["exposures", "metrics", "semantic_models", "saved_queries", "unit_tests", "functions"]

/-- 意味: 識別名（`unique_id`）から名前への対応表。ノード、ソース、補助の節の要素について作る。 -/
def idMap (m : Json) : List (String × String) :=
  (entries m "nodes").map (fun kv => (idOf kv.2, nameOf "alias" kv.2)) ++
  (entries m "sources").map (fun kv => (idOf kv.2, nameOf "identifier" kv.2)) ++
  auxSections.flatMap fun sec => (entries m sec).map fun kv => (idOf kv.2, idOf kv.2)

/-- 意味: 要素の宣言された依存先の名前の一覧。`depends_on.nodes` の識別名を、対応表で名前に
直したもの。対応表に無い識別名は、そのまま残す（どこにも無い依存先として、受け付けられない）。 -/
def depsOf (map : List (String × String)) (e : Json) : List String :=
  ((((e.get? "depends_on").bind (·.get? "nodes")).bind Json.strs?).getD []).map
    fun id => (map.lookup id).getD id

/-! ## The tables of keys -/

/-- 意味: `depends_on` の形の検査（`nodes` が文字列の配列）。 -/
def isDependsOn (j : Json) : Bool :=
  match j.get? "nodes" with
  | some ns => isStrs ns
  | none => false

/-- Keys of a model of a supported kind.

意味: 対応している種別のモデル（`nodes` の要素）のキーの表。どのキーを読むか、どのキーは効果が
無いか、どのキーは機能（既定値以外なら対応範囲外）かを定める。表に無いキーは、知らないキーである。 -/
def nodeFields : List Field :=
  [ { key := "unique_id", cls := .read, shape := isStr, required := true },
    { key := "resource_type", cls := .read, shape := isStr, required := true },
    { key := "database", cls := .read, shape := isStr, required := true },
    { key := "schema", cls := .read, shape := isStr, required := true },
    { key := "alias", cls := .read, shape := isStr, required := true },
    { key := "relation_name", cls := .read, shape := isStrOrNull, required := true },
    { key := "language", cls := .read, shape := isStr, required := true },
    { key := "config", cls := .read, shape := Json.isObj, required := true },
    { key := "depends_on", cls := .read, shape := isDependsOn, required := true },
    { key := "compiled_code", cls := .read, shape := isStr },
    { key := "compiled_path", cls := .read, shape := isStrOrNull },
    { key := "columns", cls := .read, shape := Json.isObj },
    -- Whether the node was compiled; a node without compiled code is rejected anyway.
    { key := "compiled", cls := .noEffect },
    -- Names, paths, check sum and text of the source file, descriptions, time stamp: the
    -- compiled code is what is run.
    { key := "name", cls := .noEffect }, { key := "package_name", cls := .noEffect },
    { key := "path", cls := .noEffect }, { key := "original_file_path", cls := .noEffect },
    { key := "fqn", cls := .noEffect }, { key := "checksum", cls := .noEffect },
    { key := "raw_code", cls := .noEffect }, { key := "description", cls := .noEffect },
    { key := "patch_path", cls := .noEffect }, { key := "build_path", cls := .noEffect },
    { key := "unrendered_config", cls := .noEffect }, { key := "created_at", cls := .noEffect },
    { key := "doc_blocks", cls := .noEffect },
    -- The references found when the project was parsed; `depends_on` is what is read.
    { key := "refs", cls := .noEffect }, { key := "sources", cls := .noEffect },
    -- Whether CTEs of ephemeral models were injected; the injected ones are in `extra_ctes`.
    { key := "extra_ctes_injected", cls := .noEffect },
    -- Derived by dbt from the tests and constraints of the model, for documentation and
    -- the semantic layer; nothing that is run reads it.
    { key := "primary_key", cls := .noEffect },
    -- Not established that they never change what is run: only the values written when
    -- nothing is declared are accepted.
    { key := "extra_ctes", cls := .feature [.arr []] },
    { key := "metrics", cls := .feature [.arr []] },
    { key := "functions", cls := .feature [.arr []] },
    { key := "tags", cls := .feature [.arr []] },
    { key := "meta", cls := .feature [.obj []] },
    { key := "group", cls := .feature [.null] },
    { key := "docs", cls := .feature [.obj [("node_color", .null), ("show", .bool true)]] },
    { key := "contract", cls := .feature
        [.obj [("alias_types", .bool true), ("checksum", .null), ("enforced", .bool false)]] },
    { key := "access", cls := .feature [.str "protected"] },
    { key := "constraints", cls := .feature [.arr []] },
    { key := "version", cls := .feature [.null] },
    { key := "latest_version", cls := .feature [.null] },
    { key := "deprecation_date", cls := .feature [.null] },
    { key := "time_spine", cls := .feature [.null] } ]

/-- Keys of the `config` of a model of a supported kind. For an incremental model the
declaration of the update is read; on any other model it must be absent (`null`).

意味: 対応している種別のモデルの設定（`config`）のキーの表。増分更新のモデルでは更新の宣言
（方式、キー、全件更新）を読み、それ以外のモデルでは、それらが書かれていない（`null`）ことを
求める。

変数:
* `k` — モデルの種別。例: 増分更新 -/
def configFields (k : NodeKind) : List Field :=
  [ { key := "materialized", cls := .read, shape := isStr, required := true },
    -- Already applied: the relation of the node is in `database`, `schema`, `alias`.
    { key := "alias", cls := .noEffect }, { key := "schema", cls := .noEffect },
    { key := "database", cls := .noEffect },
    { key := "enabled", cls := .feature [.bool true] },
    { key := "tags", cls := .feature [.arr []] },
    { key := "meta", cls := .feature [.obj []] },
    { key := "group", cls := .feature [.null] },
    { key := "static_analysis", cls := .feature [.null] },
    { key := "batch_size", cls := .feature [.null] },
    { key := "lookback", cls := .feature [.num "1"] },
    { key := "begin", cls := .feature [.null] },
    { key := "persist_docs", cls := .feature [.obj []] },
    { key := "pre-hook", cls := .feature [.arr []] },
    { key := "post-hook", cls := .feature [.arr []] },
    { key := "quoting", cls := .feature [.obj []] },
    { key := "column_types", cls := .feature [.obj []] },
    { key := "on_schema_change", cls := .feature [.str "ignore"] },
    { key := "on_configuration_change", cls := .feature [.str "apply"] },
    { key := "grants", cls := .feature [.obj []] },
    { key := "packages", cls := .feature [.arr []] },
    { key := "docs", cls := .feature [.obj [("node_color", .null), ("show", .bool true)]] },
    { key := "contract", cls := .feature
        [.obj [("alias_types", .bool true), ("enforced", .bool false)]] },
    { key := "event_time", cls := .feature [.null] },
    { key := "concurrent_batches", cls := .feature [.null] },
    { key := "access", cls := .feature [.str "protected"] },
    { key := "freshness", cls := .feature [.null] },
    { key := "on_error", cls := .feature [.null] },
    { key := "latest_version_pointer", cls := .feature
        [.obj [("alias", .null), ("enabled", .null)]] },
    -- Settings of dbt-bigquery without formal meaning: unsupported whenever present.
    { key := "partition_by", cls := .feature [] }, { key := "cluster_by", cls := .feature [] },
    { key := "require_partition_filter", cls := .feature [] },
    { key := "incremental_predicates", cls := .feature [] },
    { key := "merge_update_columns", cls := .feature [] },
    { key := "merge_exclude_columns", cls := .feature [] },
    { key := "submission_method", cls := .feature [] },
    -- SQL put before the statement that builds the model: unsupported whenever set.
    { key := "sql_header", cls := .feature [.null] } ] ++
  (if k = .incremental then
    [ { key := "incremental_strategy", cls := .read, shape := isStrOrNull },
      { key := "unique_key", cls := .read },
      -- `false`: the table is never rebuilt (read). `true`: it is always rebuilt and the
      -- incremental query never runs, which the model does not have.
      { key := "full_refresh", cls := .feature [.null, .bool false], shape := isBoolOrNull } ]
  else
    [ { key := "incremental_strategy", cls := .feature [.null] },
      { key := "unique_key", cls := .feature [.null] },
      { key := "full_refresh", cls := .feature [.null] } ])

/-- Keys of the manifest.

意味: マニフェストの最上位のキーの表。 -/
def topFields : List Field :=
  [ { key := "metadata", cls := .read, shape := Json.isObj, required := true },
    { key := "nodes", cls := .read, shape := Json.isObj, required := true },
    { key := "sources", cls := .read, shape := Json.isObj, required := true },
    -- Carried as nodes of kind `other`.
    { key := "exposures", cls := .read, shape := Json.isObj },
    { key := "metrics", cls := .read, shape := Json.isObj },
    { key := "semantic_models", cls := .read, shape := Json.isObj },
    { key := "saved_queries", cls := .read, shape := Json.isObj },
    { key := "unit_tests", cls := .read, shape := Json.isObj },
    { key := "functions", cls := .read, shape := Json.isObj },
    -- Read for one thing only: whether a macro of another package than the built-in ones
    -- can replace a built-in macro (`macroOverrides`).
    { key := "macros", cls := .read, shape := Json.isObj, required := true },
    -- Documentation blocks.
    { key := "docs", cls := .noEffect },
    -- Derived from `depends_on` of the entries, which is read.
    { key := "parent_map", cls := .noEffect }, { key := "child_map", cls := .noEffect },
    -- Not established that they never change what is run: only the empty value is accepted.
    { key := "groups", cls := .feature [.obj []] },
    { key := "selectors", cls := .feature [.obj []] },
    -- The nodes the project disabled. A disabled node is not part of the graph: it is not
    -- in `nodes`, nothing is run for it, and a `ref()` to it is a compile error, so the
    -- compiled code of the nodes that are read does not depend on it. No effect on the
    -- nodes read (judgement of the implementer; a non-empty value was not in the examined
    -- artifacts).
    { key := "disabled", cls := .noEffect },
    { key := "group_map", cls := .feature [.obj []] } ]

/-- Keys of `metadata` of the manifest.

意味: マニフェストの `metadata` のキーの表。 -/
def metadataFields : List Field :=
  [ { key := "dbt_schema_version", cls := .read, shape := isStr, required := true },
    { key := "dbt_version", cls := .read, shape := isStr, required := true },
    { key := "adapter_type", cls := .read, shape := isStr, required := true },
    { key := "invocation_id", cls := .read, shape := isStr, required := true },
    -- Times, identifiers of the project and of the user, custom environment metadata.
    { key := "generated_at", cls := .noEffect },
    { key := "invocation_started_at", cls := .noEffect },
    { key := "run_started_at", cls := .noEffect }, { key := "env", cls := .noEffect },
    { key := "project_name", cls := .noEffect }, { key := "project_id", cls := .noEffect },
    { key := "user_id", cls := .noEffect },
    { key := "send_anonymous_usage_stats", cls := .noEffect },
    -- Its effect is the spelling of `relation_name`, which is checked for every relation.
    { key := "quoting", cls := .noEffect } ]

/-- Keys of a source. A source is an input from outside: nothing about it is run.

意味: ソース（`sources` の要素）のキーの表。ソースは外から受け取る入力で、それについて実行される
ものは無い。 -/
def sourceFields : List Field :=
  [ { key := "unique_id", cls := .read, shape := isStr, required := true },
    { key := "database", cls := .read, shape := isStr, required := true },
    { key := "schema", cls := .read, shape := isStr, required := true },
    { key := "identifier", cls := .read, shape := isStr, required := true },
    { key := "relation_name", cls := .read, shape := isStr, required := true },
    { key := "resource_type", cls := .noEffect }, { key := "name", cls := .noEffect },
    { key := "package_name", cls := .noEffect }, { key := "path", cls := .noEffect },
    { key := "original_file_path", cls := .noEffect }, { key := "fqn", cls := .noEffect },
    { key := "source_name", cls := .noEffect }, { key := "source_description", cls := .noEffect },
    { key := "loader", cls := .noEffect }, { key := "quoting", cls := .noEffect },
    { key := "loaded_at_field", cls := .noEffect }, { key := "loaded_at_query", cls := .noEffect },
    { key := "freshness", cls := .noEffect }, { key := "description", cls := .noEffect },
    { key := "columns", cls := .noEffect }, { key := "meta", cls := .noEffect },
    { key := "source_meta", cls := .noEffect }, { key := "tags", cls := .noEffect },
    { key := "config", cls := .noEffect }, { key := "patch_path", cls := .noEffect },
    { key := "unrendered_config", cls := .noEffect }, { key := "created_at", cls := .noEffect },
    { key := "unrendered_database", cls := .noEffect },
    { key := "unrendered_schema", cls := .noEffect }, { key := "doc_blocks", cls := .noEffect },
    { key := "external", cls := .feature [.null] } ]

/-- Keys of `depends_on` of a model of a supported kind.

意味: 対応している種別のモデルの `depends_on` のキーの表。 -/
def dependsOnFields : List Field :=
  [ { key := "nodes", cls := .read, shape := isStrs },
    -- The macros the compiler used; their result is the compiled code that is read.
    { key := "macros", cls := .noEffect } ]

/-- Keys of an entry of `columns` of a model of a supported kind. The name and the type
are delivered as the description the project gives. Not established that the other
settings never change what is run: only the values written when nothing is declared are
accepted.

意味: 対応している種別のモデルの、列の記述（`columns` の要素）のキーの表。 -/
def columnFields : List Field :=
  [ { key := "name", cls := .read }, { key := "data_type", cls := .read },
    { key := "description", cls := .noEffect }, { key := "doc_blocks", cls := .noEffect },
    { key := "meta", cls := .feature [.obj []] },
    { key := "tags", cls := .feature [.arr []] },
    { key := "config", cls := .feature [.obj [("meta", .obj []), ("tags", .arr [])]] },
    { key := "constraints", cls := .feature [.arr []] },
    { key := "quote", cls := .feature [.null] },
    { key := "granularity", cls := .feature [.null] },
    { key := "dimension", cls := .feature [.null] },
    { key := "entity", cls := .feature [.null] } ]

/-- 意味: モデルの中のオブジェクト（`depends_on` と、`columns` の各列の記述）について、キーの表に
照らして、対応範囲の外にある理由を挙げる。

例: 列 `order_id` の記述に `constraints: [{"type": "not_null"}]` があれば、
（`columns.order_id.constraints`、その値）。 -/
def nestedUnsupported (e : Json) : List (String × String) :=
  classifyAt dependsOnFields "" e "depends_on" ++ classifyValues columnFields "" e "columns"

/-- 意味: `depends_on` の形の検査（`nodes` があれば、文字列の配列）。対応していない種別の要素
（シードなど）には `nodes` が無いことがある。 -/
def isDependsOnOpt (j : Json) : Bool :=
  match j.get? "nodes" with
  | some ns => isStrs ns
  | none => true

/-! ## Macros that can replace the built-in ones -/

/-- 意味: dbt と BigQuery 用アダプタに組み込みのマクロを持つパッケージの名前。更新方式の対応づけ
（`Flowtract.Adapter.Update`）は、これらのパッケージのマクロが実行する文を前提にしている。 -/
def builtinPackages : List String := ["dbt", "dbt_bigquery"]

/-- 意味: 組み込みと同じ名前でも、プロジェクトが定義してよいマクロの名前。どれも、効果が関係の
名前（データベース、スキーマ、別名）に現れるだけで、その名前は `relation_name` から読み取って
確かめている。 -/
def allowedOverrides : List String :=
  ["generate_schema_name", "generate_alias_name", "generate_database_name"]

/-- 意味: マクロの要素が、組み込みのパッケージのものであること（`package_name` が
`builtinPackages` にある）。`package_name` が書かれていない要素は、組み込みとは見なさない。 -/
def isBuiltinMacro (e : Json) : Bool :=
  match e.getStr? "package_name" with
  | some p => builtinPackages.contains p
  | none => false

/-- The built-in macros that must be in the manifest, as built-ins, for the manifest to be
read: the ones the mapping of the update rests on.

意味: マニフェストに、組み込みのパッケージのマクロとして載っていなければならないマクロの識別名の
一覧。更新方式の対応づけが前提にしているものの最小の組である: 対応している 3 つの種別（テーブル、
ビュー、増分更新）のマテリアライゼーション（テーブルを作る・更新する文を決める）、キーによる更新の
文を作る `get_merge_sql`、増分の分岐と全件更新を決める `is_incremental` と `should_full_refresh`。
一つでも無いマニフェストは「使えない」とする: 組み込みの名前の一覧をマニフェスト自身から取るので、
組み込みが載っていないマニフェストでは、差し替えの規則（`macroOverrides`）が何も拒否できないため
である。識別名は、調べた版（dbt-core 1.12.8、dbt-bigquery 1.12.5）のマニフェストにあるもの。 -/
def requiredBuiltins : List String :=
  [ "macro.dbt_bigquery.materialization_table_bigquery",
    "macro.dbt_bigquery.materialization_view_bigquery",
    "macro.dbt_bigquery.materialization_incremental_bigquery",
    "macro.dbt.get_merge_sql", "macro.dbt.is_incremental", "macro.dbt.should_full_refresh" ]

/-- 意味: マクロの要素のキーが、その `package_name` と `name` から作った識別名
（`macro.<package_name>.<name>`）と一致すること。どちらかが文字列として書かれていない要素は、
一致しない。 -/
def macroKeyOk (kv : String × Json) : Bool :=
  match kv.2.getStr? "package_name", kv.2.getStr? "name" with
  | some p, some n => kv.1 == "macro." ++ p ++ "." ++ n
  | _, _ => false

/-- What makes the `macros` section unusable: an entry whose key is not
`macro.<package_name>.<name>`, or a required built-in macro that is missing.

意味: マニフェストの `macros` の欠陥の一覧。キーが `package_name` と `name` に合わない要素（どの
パッケージのマクロかを、キーと中身の両方で確かめる。合わなければ、組み込みかどうかを信用しない）と、
`requiredBuiltins` のうち、組み込みのパッケージのマクロとして載っていないもの。 -/
def macroProblems (label : String) (m : Json) : List String :=
  ((entries m "macros").filter fun kv => !macroKeyOk kv).map (fun kv =>
    label ++ ": macro " ++ kv.1 ++ " is not named macro.<package_name>.<name> by its own package_name and name") ++
  (requiredBuiltins.filter fun id =>
    !(entries m "macros").any fun kv => kv.1 == id && isBuiltinMacro kv.2).map fun id =>
    label ++ ": the built-in macro " ++ id ++ " is not in the manifest: the manifest is not the output of the examined dbt with dbt-bigquery, and replaced macros could not be recognised"

/-- 意味: マニフェストにある、組み込みのパッケージのマクロの名前の一覧。 -/
def builtinMacroNames (m : Json) : List String :=
  ((entries m "macros").filter fun kv => isBuiltinMacro kv.2).filterMap fun kv =>
    kv.2.getStr? "name"

/-- The name under which adapter dispatch looks for a macro: the name without a leading
`default__` or `bigquery__`.

意味: マクロの名前から、先頭の `default__`・`bigquery__`（アダプタごとの実装を探すときに付く接頭辞）を
1 つ取り除いた名前。接頭辞が無ければ、名前そのもの。

例: `bigquery__get_merge_sql` と `default__get_merge_sql` と `get_merge_sql` は、どれも
`get_merge_sql`。`default__star` は `star`。 -/
def dispatchBase (n : String) : String :=
  if n.startsWith "default__" then (n.drop 9).toString
  else if n.startsWith "bigquery__" then (n.drop 10).toString
  else n

/-- 意味: マニフェストにある、組み込みのパッケージのマクロの名前から接頭辞を除いたもの
（`dispatchBase`）の一覧。 -/
def builtinBases (m : Json) : List String := (builtinMacroNames m).map dispatchBase

/-- Whether a macro of another package, by its name, can take the place of a built-in
macro.

意味: 組み込み以外のパッケージのマクロが、その名前から見て、組み込みのマクロに取って代わりうる
こと。名前から接頭辞を除いたもの（`dispatchBase`）が、組み込みのマクロのどれかの、接頭辞を除いた
名前と同じとき、または名前が `materialization_`（マテリアライゼーション）で始まるとき。ただし、
接頭辞を除いた名前が `allowedOverrides` にあるものは除く。名前が書かれていない（`name` が
「なし」の）マクロは、取って代わりうるものとして扱う。組み込みのどのマクロとも、接頭辞を除いた
名前が重ならないマクロ（導入したパッケージ自身のマクロと、そのアダプタごとの実装）は、当たらない。

例: 組み込みに `get_merge_sql` と `bigquery__get_merge_sql` があるとき、名前 `get_merge_sql`、
`bigquery__get_merge_sql`、`default__get_merge_sql`、`materialization_incremental_bigquery` は
どれも真。`generate_schema_name` は偽。組み込みに `star` が無ければ、`default__star` は偽。
プロジェクト独自の名前 `cents_to_yen` は偽。

変数:
* `bases` — 組み込みのマクロの、接頭辞を除いた名前の一覧。例: `get_merge_sql`、`is_incremental`
* `name` — 調べるマクロの名前（書かれていなければ「なし」）。例: `bigquery__get_merge_sql` -/
def replacesBuiltin (bases : List String) (name : Option String) : Bool :=
  match name with
  | none => true
  | some n =>
    !allowedOverrides.contains (dispatchBase n) &&
      (bases.contains (dispatchBase n) || n.startsWith "materialization_")

/-- The macros of the manifest that make the artifact unsupported: macros of a package
other than the built-in ones that can replace a built-in macro. Reported with the key of
the entry (its `unique_id`).

意味: マニフェストのマクロのうち、成果物の全体を対応範囲の外にするもの。組み込み以外のパッケージ
（プロジェクト自身、導入したパッケージ）のマクロで、組み込みのマクロに取って代わりうるもの
（`replacesBuiltin`）。理由として、その要素のキー（`unique_id`）を挙げる。マクロの本文は読まない
ので、実際に取って代わるかどうか、取って代わったときに何を実行するかは判定しない。 -/
def macroOverrides (m : Json) : List (String × String × String) :=
  ((entries m "macros").filter fun kv =>
    !isBuiltinMacro kv.2 && replacesBuiltin (builtinBases m) (kv.2.getStr? "name")).map
    fun kv =>
      ("", "macro of another package than dbt / dbt_bigquery that can replace a built-in macro (the statements that update a table would not be the ones the mapping of the update assumes)",
        kv.1)

/-! ## Nodes -/

/-- 意味: 2 つ目のコンパイル結果（増分の状態）のマニフェストにある、識別名 `id` のノードの
コンパイル済みコード。2 つ目が与えられていない、そのノードが無い、コードが無いときは「なし」。 -/
def incrementalCode (inc : Option Json) (id : String) : Option String :=
  inc.bind fun m => (((m.get? "nodes").bind (·.get? id)).bind (·.getStr? "compiled_code"))

/-- 意味: 増分更新のモデルの、更新の宣言（成果物から読んだもの）。増分クエリは、2 つ目の
コンパイル結果の同じノードのコンパイル済みコード。 -/
def incrementalOf (inc : Option Json) (e : Json) : RawIncremental :=
  let cfg := configOf e
  let strategy := cfg.getStr? "incremental_strategy"
  let key := DeclaredKey.ofJson (cfg.get? "unique_key")
  { query := incrementalCode inc (idOf e), strategy := strategy, uniqueKey := key
    update := dbtUpdate strategy key
    fullRefresh := dbtFullRefresh ((cfg.get? "full_refresh").bind Json.bool?) }

/-- The name of the kind under which an incremental model is carried when the compile
result of the incremental state was not given.

意味: 増分の状態のコンパイル結果が与えられていないときに、増分更新のモデルを運ぶ種別
（「その他」）の名前。 -/
def noIncrementalResult : String :=
  "incremental model: the compile result of the incremental state was not given (--compiled-incremental)"

/-- The kind under which an entry of `nodes` is carried. It is the kind the entry declares
(`kindOf`), except that an incremental model is carried as kind `other` when the compile
result of the incremental state was not given: its incremental query is not known, so it
is not a node the model can describe.

意味: `nodes` の要素を、読み取り結果に入れるときの種別。要素が宣言する種別（`kindOf`）そのもの。
ただし、増分の状態のコンパイル結果が与えられていないときの増分更新のモデルは、増分クエリが
分からないので、「その他」（名前は `noIncrementalResult`）とする。増分クエリを作ったり、作成の
クエリで代えたりして増分更新のノードにすることも、テーブルとして扱うこともしない。 -/
def nodeKind (inc : Option Json) (e : Json) : NodeKind :=
  if kindOf e == .incremental && inc.isNone then .other noIncrementalResult else kindOf e

/-- The node read from one entry of `nodes`.

意味: `nodes` の要素一つから読み取ったノード。作成のクエリは、1 つ目のコンパイル結果の
`compiled_code` そのもの。増分更新のモデルなら、更新の宣言を持つ（増分の状態のコンパイル結果が
与えられていないときは、種別が「その他」になり、宣言を持たない）。対応している種別のモデルでは、
ノードのキー、設定のキー、中のオブジェクトのキーを表に照らし、関係の書き方も確かめて、対応範囲の
外にある理由を挙げる。 -/
def modelNode (map : List (String × String)) (inc : Option Json) (e : Json) : RawNode :=
  let kind := nodeKind inc e
  { name := nameOf "alias" e, kind := kind, aliases := [], declaredDeps := depsOf map e
    compiledSql := e.getStr? "compiled_code"
    incremental := if kind = .incremental then some (incrementalOf inc e) else none
    declaredUnsupported :=
      if supportedNodeKind kind then
        classify nodeFields "" e ++ classify (configFields kind) "config." (configOf e) ++
        (if relationOk "alias" e then [] else
          [("relation_name is not `database`.`schema`.`alias`",
            ((e.get? "relation_name").getD .null).render)]) ++
        nestedUnsupported e
      else [] }

/-- 意味: 補助の節（`exposures`、`unit_tests` など）の要素から読み取ったノード。名前（識別名）と
依存先だけを持ち、種別は「その他（節の名前）」。 -/
def auxNode (map : List (String × String)) (sec : String) (e : Json) : RawNode :=
  { name := idOf e, kind := .other sec, aliases := [], declaredDeps := depsOf map e
    compiledSql := none }

/-- 意味: マニフェストから読み取ったノードの一覧。`nodes` の要素、補助の節の要素の順。 -/
def nodes (m : Json) (inc : Option Json) : List RawNode :=
  (entries m "nodes").map (fun kv => modelNode (idMap m) inc kv.2) ++
    auxSections.flatMap fun sec => (entries m sec).map fun kv => auxNode (idMap m) sec kv.2

/-- 意味: マニフェストから読み取った、宣言されたソースの名前の一覧。 -/
def sources (m : Json) : List String := (entries m "sources").map fun kv => nameOf "identifier" kv.2

/-- 意味: ノードの列の一覧（名前と、書かれていれば型）。 -/
def columnsOf (e : Json) : List (String × String) :=
  ((e.get? "columns").getD .null).fields.map fun kv =>
    (kv.1, (kv.2.getStr? "data_type").getD "")

/-! ## What makes the artifacts unusable -/

/-- 意味: マニフェストの `metadata`。無ければ空のオブジェクト。 -/
def metadata (m : Json) : Json := (m.get? "metadata").getD (.obj [])

/-- 意味: マニフェスト一つの、形の欠陥。 -/
def manifestProblems (label : String) (m : Json) : List String :=
  if !m.isObj then [label ++ ": manifest.json is not a JSON object"] else
  shapeProblems topFields (label ++ " manifest") m ++
  shapeProblems metadataFields (label ++ " manifest metadata") (metadata m) ++
  macroProblems label m ++
  (if (metadata m).getStr? "dbt_schema_version" = some manifestSchema then [] else
    [label ++ ": the manifest schema version is not " ++ manifestSchema]) ++
  (entries m "nodes").flatMap (fun kv =>
    (if idOf kv.2 = kv.1 then [] else
      [label ++ ": node " ++ kv.1 ++ " has another unique_id"]) ++
    (if supportedNodeKind (kindOf kv.2) then
      shapeProblems nodeFields (label ++ " node " ++ kv.1) kv.2 ++
      shapeProblems (configFields (kindOf kv.2)) (label ++ " node " ++ kv.1 ++ " config")
        (configOf kv.2) ++
      (match kv.2.getStr? "compiled_code" with
        | some s =>
          if blank s then [label ++ ": node " ++ kv.1 ++ " has empty compiled code"] else []
        | none => [])
    else
      shapeProblems
        [ { key := "unique_id", cls := .read, shape := isStr, required := true },
          { key := "depends_on", cls := .read, shape := isDependsOnOpt } ]
        (label ++ " node " ++ kv.1) kv.2)) ++
  (entries m "sources").flatMap (fun kv =>
    (if idOf kv.2 = kv.1 then [] else
      [label ++ ": source " ++ kv.1 ++ " has another unique_id"]) ++
    shapeProblems sourceFields (label ++ " source " ++ kv.1) kv.2) ++
  auxSections.flatMap fun sec => (entries m sec).flatMap fun kv =>
    (if idOf kv.2 = kv.1 then [] else
      [label ++ ": entry " ++ kv.1 ++ " of " ++ sec ++ " has another unique_id"]) ++
    shapeProblems [ { key := "depends_on", cls := .read, shape := isDependsOnOpt } ]
      (label ++ " " ++ sec ++ " " ++ kv.1) kv.2

/-- 意味: `run_results.json` の `args`。無ければ空のオブジェクト。 -/
def runArgs (rr : Json) : Json := (rr.get? "args").getD (.obj [])

/-- The arguments of the invocation that are examined besides `which`, `empty` and
`full_refresh`, each with the values that are accepted when the key is present.

意味: `run_results.json` の `args` のうち、`which`・`empty`・`full_refresh` のほかに確かめる引数と、
キーがあるときに受け付ける値の一覧。`defer`・`favor_state`（`ref()` の解決先を別の環境に変える）は
無効、`introspect`（倉庫に問い合わせるマクロを評価する）は有効、`sample`・`selector` は指定なし、
`select`・`exclude` は空であること。ここに無い引数は確かめない（信頼境界）。 -/
def argTable : List (String × List Json) :=
  [ ("defer", [.null, .bool false]), ("favor_state", [.null, .bool false]),
    ("introspect", [.bool true]), ("sample", [.null]),
    ("select", [.null, .arr []]), ("exclude", [.null, .arr []]), ("selector", [.null]) ]

/-- 意味: `argTable` の引数のうち、書かれていて、受け付ける値でないものを、欠陥として挙げる。
キーが無い引数は挙げない。 -/
def argProblems (label : String) (rr : Json) : List String :=
  argTable.filterMap fun kv =>
    match ((rr.get? "args").getD (.obj [])).get? kv.1 with
    | none => none
    | some v =>
      if kv.2.any v.same then none
      else some (label ++ ": compiled with " ++ kv.1 ++ " = " ++ v.render ++
        ": the compiled SQL may not be the SQL that a run of the whole project executes")

/-- The checks of `run_results.json` against its manifest: the same invocation, the
command `compile`, no `--empty`, no full-refresh flag, every node succeeded, and the
arguments of `argTable`.

意味: `run_results.json` を、同じコンパイル結果のマニフェストに照らして確かめる検査。形式の版、
同じ実行（`invocation_id`）のものであること、コマンドが `compile` であること、`--empty` が付いて
いないこと（付いていると、参照がすべて空の問い合わせに置き換わった SQL になる）、全件更新の指定が
無いこと、すべてのノードが成功していること、`argTable` の引数が受け付ける値であること。 -/
def runProblems (label : String) (m rr : Json) : List String :=
  (if ((rr.get? "metadata").bind (·.getStr? "dbt_schema_version")) = some runResultsSchema then []
    else [label ++ ": the run-results schema version is not " ++ runResultsSchema]) ++
  (if ((rr.get? "metadata").bind (·.getStr? "invocation_id")).isSome &&
      ((rr.get? "metadata").bind (·.getStr? "invocation_id")) ==
        (metadata m).getStr? "invocation_id" then []
    else [label ++ ": run_results.json and manifest.json are not of the same invocation"]) ++
  (if (runArgs rr).getStr? "which" = some "compile" then []
    else [label ++ ": run_results.json is not the result of the command compile"]) ++
  (match (runArgs rr).get? "empty" with
    | some (.bool false) => []
    | _ => [label ++ ": compiled with --empty (or the setting is not recorded): the SQL is not the SQL that is run"]) ++
  (match (runArgs rr).get? "full_refresh" with
    | none => []
    | some (.bool false) => []
    | some .null => []
    | some _ => [label ++ ": compiled with a full-refresh flag"]) ++
  (match (rr.get? "results").bind Json.items? with
    | none => [label ++ ": run_results.json has no results"]
    | some rs =>
      (rs.filter fun r => r.getStr? "status" != some "success").map fun r =>
        label ++ ": node " ++ (r.getStr? "unique_id").getD "" ++ " did not compile successfully") ++
  argProblems label rr

/-- 意味: 改行の前の復帰文字（CR）を取り除いた文字列。コンパイル済みのファイルとマニフェストの
`compiled_code` を比べるときに使う（Windows では、ファイルに書くときに改行が CR LF になる）。 -/
def dropCr (s : String) : String := s.replace "\r\n" "\n"

/-- 意味: マニフェストの `compiled_path` を、`/` 区切りに直したもの。 -/
def slashed (s : String) : String := s.replace "\\" "/"

/-- **Every compiled code of the manifest must be the content of its compiled file.** For
each node with `compiled_code`, the file whose path is the end of the node's
`compiled_path` must be there and equal after `dropCr`.

意味: マニフェストの `compiled_code` と、`compiled/` の下のファイルの内容を照らし合わせる検査。
`compiled_code` を持つどのノードについても、`compiled_path` の末尾がそのパスであるファイルがあり、
内容が（改行の前の CR を除いて）一致すること。ファイルが無い、UTF-8 でない、内容が食い違う
ときは、成果物が「使えない」。`compiled_path` を持たないノードは、対応している種別のモデルなら
「使えない」とし、対応していない種別（フック、操作など。そのコードはどこにも使わない）なら
照らし合わせない。 -/
def textProblems (label : String) (m : Json) (texts : List (String × Option String)) :
    List String :=
  (entries m "nodes").flatMap fun kv =>
    match kv.2.getStr? "compiled_code" with
    | none => []
    | some code =>
      match kv.2.getStr? "compiled_path" with
      | none =>
        -- A node of a kind that is never supported (a hook, an operation) may carry
        -- compiled code without a file; its code is not used for anything.
        if supportedNodeKind (kindOf kv.2) then
          [label ++ ": node " ++ kv.1 ++ " has compiled code but no compiled_path"]
        else []
      | some path =>
        match texts.find? fun t => slashed path == t.1 || (slashed path).endsWith ("/" ++ t.1) with
        | none => [label ++ ": the compiled file of node " ++ kv.1 ++ " is missing"]
        | some (_, none) =>
          [label ++ ": the compiled file of node " ++ kv.1 ++ " is not valid UTF-8"]
        | some (_, some text) =>
          if dropCr text == dropCr code then []
          else [label ++ ": the compiled file of node " ++ kv.1 ++
            " differs from compiled_code in the manifest"]

/-- 意味: ノードが増分更新のモデルであること（言語を問わない）。 -/
def isIncrementalModel (e : Json) : Bool :=
  e.getStr? "resource_type" == some "model" &&
    (configOf e).getStr? "materialized" == some "incremental"

/-- 意味: 2 つのコンパイル結果を比べる前に、節の値から、比べない部分を取り除いたもの。どの要素
からも作成時刻（`created_at`）を除き、`nodes` の増分更新のモデルからは `compiled_code` も除く。 -/
def comparable (sec : String) (v : Json) : Json :=
  match v with
  | .obj es => .obj (es.map fun kv =>
      (kv.1, kv.2.without
        (if sec == "nodes" && isIncrementalModel kv.2 then ["created_at", "compiled_code"]
         else ["created_at"])))
  | j => j

/-- The keys of `metadata` that two compile results of one project state must share.

意味: 2 つのコンパイル結果の `metadata` のうち、一致していなければならないキーの一覧。 -/
def sharedMetadata : List String :=
  ["dbt_schema_version", "dbt_version", "adapter_type", "project_name", "project_id",
   "quoting", "env"]

/-- 意味: 2 つの値が、どちらも無いか、どちらもあって同じであること。 -/
def sameOpt (a b : Option Json) : Bool :=
  match a, b with
  | none, none => true
  | some x, some y => x.same y
  | _, _ => false

/-- **Two compile results must be of the same project in the same state.** They may differ
only in the times, the invocation, and the compiled code of incremental models.

意味: 2 つのコンパイル結果（作成の状態と増分の状態）が、同じプロジェクトの同じ状態から作られた
ものであることを確かめる検査。`metadata` 以外のすべての節が、作成時刻と、増分更新のモデルの
`compiled_code` を除いて一致し、`metadata` のうち版・アダプタ・プロジェクト・引用の設定・環境が
一致し、`run_results.json` の変数（`args.vars`）と、書かれていればターゲットとプロファイルの名前
（`args.target`、`args.profile`。どちらにも無ければ一致とする）が一致すること。マクロの本文、ノードの設定・
元のコード・依存、ソースも、この比較に含まれる。 -/
def pairProblems (c i : Json) (crr irr : Json) : List String :=
  (((c.keys ++ i.keys).eraseDups.filter (· != "metadata")).filter fun k =>
      !sameOpt ((c.get? k).map (comparable k)) ((i.get? k).map (comparable k))).map
    (fun k => "the two compile results differ in " ++ k ++
      " (apart from times and the compiled code of incremental models)") ++
  (sharedMetadata.filter fun k => !sameOpt ((metadata c).get? k) ((metadata i).get? k)).map
    (fun k => "the two compile results differ in metadata." ++ k) ++
  (["vars", "target", "profile"].filter fun k =>
      !sameOpt ((runArgs crr).get? k) ((runArgs irr).get? k)).map
    (fun k => "the two compile results were compiled with different args." ++ k)

/-- **The two compile results must be two different invocations of dbt.** The same
`invocation_id` in both means that one compile result was given twice: the "incremental"
code would then be the creation code.

意味: 2 つのコンパイル結果が、dbt の別々の実行のものであることを確かめる検査。2 つのマニフェストの
`metadata.invocation_id` が同じなら、同じコンパイル結果を 2 回渡している（増分クエリとして読む
ものが、作成のクエリと同じものになる）ので、成果物は「使えない」。 -/
def invocationProblems (c i : Json) : List String :=
  match (metadata c).getStr? "invocation_id", (metadata i).getStr? "invocation_id" with
  | some a, some b =>
    if a = b then
      ["--compiled and --compiled-incremental are the same compile result (the same metadata.invocation_id): the incremental state must be compiled in a separate invocation of dbt, with the tables existing"]
    else []
  | _, _ => []

/-- 意味: コンパイル結果一つの、使えない理由の一覧。 -/
def compiledProblems (c : Compiled) : List String :=
  c.problems ++
  match c.manifest with
  | none => []
  | some m =>
    manifestProblems c.label m ++
    (match c.runResults with
      | none => []
      | some rr => runProblems c.label m rr) ++
    textProblems c.label m c.texts

/-- The reasons for which the artifacts are unusable.

意味: 与えられた成果物が「使えない」理由の一覧。それぞれのコンパイル結果の欠陥と、2 つ与えられた
ときは、その 2 つが同じ実行のものであること、および 2 つが食い違う点。 -/
def malformed (c : Compiled) (i : Option Compiled) : List String :=
  compiledProblems c ++
  match i with
  | none => []
  | some ic =>
    (match c.manifest, ic.manifest with
      | some cm, some im => invocationProblems cm im
      | _, _ => []) ++
    compiledProblems ic ++
    match c.manifest, ic.manifest, c.runResults, ic.runResults with
    | some cm, some im, some crr, some irr => pairProblems cm im crr irr
    | _, _, _, _ => []

/-- What the manifest declares, outside the nodes, that has no formal meaning.

意味: マニフェストが、ノードの外で宣言している、形式的な意味を定めていないものの一覧。
組み込みのマクロに取って代わりうる、ほかのパッケージのマクロ（`macroOverrides`）、マニフェストと
`metadata` とソースの、知らないキーや使われている機能、書き方が期待と違うソースの関係。 -/
def unsupported (m : Json) : List (String × String × String) :=
  macroOverrides m ++
  ((classify topFields "" m).map (fun f => ("", f.1, f.2)) ++
  (classify metadataFields "metadata." (metadata m)).map (fun f => ("", f.1, f.2)) ++
  (entries m "sources").flatMap fun kv =>
    ((classify sourceFields "" kv.2) ++
      (if relationOk "identifier" kv.2 then [] else
        [("relation_name is not `database`.`schema`.`identifier`",
          ((kv.2.get? "relation_name").getD .null).render)])).map
      fun f => (nameOf "identifier" kv.2, f.1, f.2))

/-- 意味: マニフェストに書かれた dbt の版。 -/
def version (m : Json) : String := ((metadata m).getStr? "dbt_version").getD ""

/-- 意味: 増分更新のモデルのうち、2 つのコンパイル結果のコンパイル済みコードが同じものの名前。
`is_incremental()` の分岐を持たないモデルでは正当にそうなる。分岐を持つモデルでそうなるのは、
2 つ目のコンパイル結果が増分の状態でコンパイルされていないときである。どちらであるかは、成果物
からは分からない。 -/
def sameBranches (m : Json) (inc : Option Json) : List String :=
  ((entries m "nodes").filter fun kv =>
    isIncrementalModel kv.2 && inc.isSome &&
      kv.2.getStr? "compiled_code" == incrementalCode inc kv.1).map fun kv =>
    nameOf "alias" kv.2

/-- 意味: この読み取りに当てはまる注記。 -/
def notes (m : Json) (inc : Option Json) : List String :=
  [ "Which compile result is of the creation state and which of the incremental state is the caller's statement (--compiled, --compiled-incremental); the artifacts do not record the state of the warehouse and it is not checked.",
    "Declared dependencies are `depends_on.nodes` as written. dbt computes them with the creation branch: they can miss a source used only in the incremental branch and never contain the model's own table. That every table the SQL reads is among them is checked when the SQL is analysed, not here.",
    "Columns are the ones the project describes; that the SQL produces them is not checked.",
    "Not visible in the artifacts and not checked: environment variables, the profile and target unless given on the command line (then args.target / args.profile are compared between the two compile results), results of macros that query the warehouse during compilation, the version of dbt-bigquery and its behaviour flags, a dispatch configuration of the project. Of the arguments of the invocation only which, empty, full_refresh, defer, favor_state, introspect, sample, select, exclude, selector, vars, target and profile are examined.",
    "Macros: a macro of a package other than dbt / dbt_bigquery whose name, without a leading default__ / bigquery__, is the name (without such a prefix) of a built-in macro, or whose name starts with materialization_, makes the artifact unsupported (except generate_schema_name, generate_alias_name, generate_database_name). This rule is a judgement from dbt's macro resolution rules, not tried against a real dbt; the built-in macros themselves are not compared with the released packages.",
    "A full refresh is modelled as running the creation query, compiled without the full-refresh flag. SQL that the project renders only under that flag (flags.FULL_REFRESH, should_full_refresh()) is not read and not detected.",
    "Dependencies are those of each node's own definition. SQL of hooks and operations (on-run-start, on-run-end, pre-hook and post-hook of other models) that writes a table is not analysed here and is not part of that table's closure. That on-run-start / on-run-end hooks appear in the manifest as operation nodes is taken from the manifest schema; no real artifact with such hooks was examined. Statements a macro executes while a model is rendered or run (run_query, statement) and dbt run-operation are in no list of nodes." ] ++
  (if inc.isNone then
    [ "NO INCREMENTAL COMPILE RESULT: --compiled-incremental was not given. " ++
      toString ((entries m "nodes").filter fun kv => kindOf kv.2 == .incremental).length ++
      " incremental model(s) are carried as unsupported nodes (their incremental query was not read); a target whose closure contains one is outside the supported range." ]
   else []) ++
  (sameBranches m inc).map (fun n =>
    "Incremental model " ++ n ++ ": both compile results have the same compiled code. Either the model has no branch, or the second compile result was not compiled in the incremental state; the artifacts cannot tell.") ++
  (if confirmedVersions.contains (version m) then [] else
    [ "VERSION NOT CONFIRMED: tool version " ++ version m ++ " is not the examined version (1.12.8). The compile results were read on the assumption that they have the same form and meaning; this was not checked." ])

/-- The reading of the compile results of dbt.

意味: dbt のコンパイル結果（作成の状態のものと、あれば増分の状態のもの）の読み取り。ノード、
ソース、実行先（`metadata.adapter_type`）、形式の版、dbt の版、使えない理由、成果物全体に
ついて対応範囲の外にある理由を作る。ノードとソースと設定は、作成の状態のマニフェストから読む。
増分の状態のものから読むのは、増分更新のモデルのコンパイル済みコードだけである。 -/
def read (c : Compiled) (i : Option Compiled) : Reading :=
  let m := c.manifest.getD (.obj [])
  let inc := i.bind (·.manifest)
  { extraction := ⟨.dbt, ("dbt", version m), ⟨nodes m inc, sources m⟩⟩
    warehouse := ((metadata m).getStr? "adapter_type").getD ""
    formatVersion := ((metadata m).getStr? "dbt_schema_version").getD ""
    versionConfirmed := confirmedVersions.contains (version m)
    malformed := malformed c i
    unsupported := unsupported m
    info := (entries m "nodes").map (fun kv =>
        ⟨nameOf "alias" kv.2, kv.1, some (columnsOf kv.2)⟩) ++
      auxSections.flatMap fun sec => (entries m sec).map fun kv => ⟨idOf kv.2, kv.1, none⟩
    sameBranches := sameBranches m inc
    notes := notes m inc }

/-! ## What the rule guarantees -/

/-- 補助定理: 読み取り結果での種別が対応している種別なら、それは要素が宣言する種別そのもので
ある（増分の状態のコンパイル結果が無いときの増分更新のモデルは「その他」なので、当たらない）。

変数:
* `inc` — 増分の状態のマニフェスト（あれば）。例: 2 つ目の `manifest.json` の値
* `e` — `nodes` の要素。例: モデル `orders_current` -/
theorem nodeKind_supported (inc : Option Json) (e : Json)
    (h : supportedNodeKind (nodeKind inc e) = true) : nodeKind inc e = kindOf e := by
  unfold nodeKind at h ⊢
  by_cases hc : (kindOf e == .incremental && inc.isNone) = true
  · simp [hc, supportedNodeKind] at h
  · simp [hc]

/-- **Without the compile result of the incremental state, an incremental model is never
read as a supported node.** It is carried as kind `other`, without a declaration of an
update, and is outside the supported range.

**増分の状態のコンパイル結果が与えられていないとき、増分更新のモデルは、対応しているノードとして
読み取られることはない。** 種別は「その他」（増分の状態のコンパイル結果が与えられていない、という
名前）で、更新の宣言を持たず、対応範囲の外にある理由が必ず付く。増分更新のノードにも、テーブルにも
ならない。作成のクエリを増分クエリとして使うこともない。

変数:
* `map` — 識別名から名前への対応表。例: マニフェストから作った表
* `e` — `nodes` の要素で、増分更新のモデルであるもの。例: モデル `orders_current` -/
theorem incremental_without_result_unsupported (map : List (String × String)) (e : Json)
    (h : kindOf e = .incremental) :
    (modelNode map none e).kind = .other noIncrementalResult ∧
      (modelNode map none e).incremental = none ∧ (modelNode map none e).unsupported ≠ [] := by
  have hk : nodeKind none e = .other noIncrementalResult := by simp [nodeKind, h]
  refine ⟨hk, by simp [modelNode, hk], ?_⟩
  simp [RawNode.unsupported, modelNode, hk, supportedNodeKind]

/-- **Every node of the manifest is read, and what is read is what is written.** For each
entry of `nodes` of the creation compile result the reading has a node whose creation
query is the entry's `compiled_code`, whose declared dependencies are its
`depends_on.nodes`, and — if it is carried as an incremental node — whose incremental
query is the `compiled_code` of the same node in the second compile result (the creation
query is never used in its place), and whose update is what the mapping rule gives for
`incremental_strategy` and `unique_key`. The kind is the one the entry declares whenever
a second compile result was given or the entry is not an incremental model.

**作成の状態のマニフェストの `nodes` のどの要素についても、読み取り結果にノードがあり、その作成の
クエリは要素の `compiled_code` そのもの、宣言された依存先は `depends_on.nodes` を名前に直した
ものである。** 種別は、2 つ目のコンパイル結果が与えられているか、要素が増分更新のモデルでなければ、
要素が宣言する種別そのものである（2 つ目が無いときの増分更新のモデルは
`incremental_without_result_unsupported`）。増分更新のノードとして読み取られたなら、増分クエリは、
2 つ目のコンパイル結果の同じノードの `compiled_code` そのもの（作成のクエリで代えることはない）、
更新は、書かれた `incremental_strategy` と `unique_key` に対応づけの規則を当てたもの、全件更新を
許すかどうかは `full_refresh` から決めたものである。

変数:
* `c` — 作成の状態のコンパイル結果。例: `--compiled` で指定したディレクトリの内容
* `i` — 増分の状態のコンパイル結果（あれば）。例: `--compiled-incremental` で指定したディレクトリの内容
* `m` — 作成の状態のマニフェスト。例: `manifest.json` の値
* `id` — ノードの識別名。例: `model.shop.orders_current`
* `e` — その要素。例: モデル `orders_current`
* `n` — 対応する、読み取ったノード。例: 読み取った `flowtract-fixture.mart.orders_current`
* `inc` — そのノードの増分更新の宣言。例: キー `order_id` の宣言 -/
theorem node_read (c : Compiled) (i : Option Compiled) (m : Json) (hm : c.manifest = some m)
    (id : String) (e : Json) (he : (id, e) ∈ entries m "nodes") :
    ∃ n ∈ (read c i).extraction.content.nodes,
      n.name = nameOf "alias" e ∧ n.kind = nodeKind (i.bind (·.manifest)) e ∧
      ((i.bind (·.manifest)).isSome = true ∨ kindOf e ≠ .incremental → n.kind = kindOf e) ∧
      n.compiledSql = e.getStr? "compiled_code" ∧ n.declaredDeps = depsOf (idMap m) e ∧
      (n.kind ≠ .incremental → n.incremental = none) ∧
      (n.kind = .incremental → ∃ inc, n.incremental = some inc ∧
        inc.query = incrementalCode (i.bind (·.manifest)) (idOf e) ∧
        inc.strategy = (configOf e).getStr? "incremental_strategy" ∧
        inc.uniqueKey = DeclaredKey.ofJson ((configOf e).get? "unique_key") ∧
        inc.update = dbtUpdate inc.strategy inc.uniqueKey ∧
        inc.fullRefresh = dbtFullRefresh (((configOf e).get? "full_refresh").bind Json.bool?)) := by
  refine ⟨modelNode (idMap m) (i.bind (·.manifest)) e, ?_, rfl, rfl, fun hor => ?_, rfl, rfl,
    fun hk => ?_, fun hk => ?_⟩
  · show _ ∈ nodes (c.manifest.getD (.obj [])) (i.bind (·.manifest))
    rw [hm]
    exact List.mem_append_left _ (List.mem_map.2 ⟨(id, e), he, rfl⟩)
  · show nodeKind (i.bind (·.manifest)) e = kindOf e
    unfold nodeKind
    rcases hor with hs | hne
    · cases hi : i.bind (·.manifest) with
      | none => simp [hi] at hs
      | some _ => simp
    · simp [hne]
  · have hk' : nodeKind (i.bind (·.manifest)) e ≠ .incremental := hk
    simp [modelNode, hk']
  · have hk' : nodeKind (i.bind (·.manifest)) e = .incremental := hk
    exact ⟨incrementalOf (i.bind (·.manifest)) e, by simp [modelNode, hk'], rfl, rfl, rfl, rfl,
      rfl⟩

/-- **A model with a key the rules do not know, or with a feature that is used, in the
node or in its `config`, is never read as supported.**

**規則が知らないキーを持つモデル、または意味を定めていない機能が使われているモデルは、対応して
いるノードとして読み取られることはない。** ノードのキーについても、設定（`config`）のキーに
ついても同じである。

変数:
* `map` — 識別名から名前への対応表。例: マニフェストから作った表
* `inc` — 増分の状態のマニフェスト（あれば）。例: 2 つ目の `manifest.json` の値
* `e` — `nodes` の要素。例: `pre-hook` を持つモデル
* `table` — 照らし合わせるキーの表（ノードのキーの表か、設定のキーの表）。例: 設定のキーの表
* `obj` — そのキーを持つオブジェクト（ノード自身か、その設定）。例: モデルの `config`
* `pre` — 報告でキーに付ける接頭辞（設定のキーなら `config.`）。例: `config.`
* `k` — そのキー。例: `pre-hook`
* `v` — その値。例: `["GRANT …"]`
* `f` — キーの表にある、そのキーの定義（あれば）。例: 既定値 `[]` の機能
* `defaults` — 機能が使われていないことを表す値の一覧。例: `[]` -/
theorem model_unknown_or_feature_unsupported (map : List (String × String)) (inc : Option Json)
    (e : Json) (table : List Field) (obj : Json) (pre : String)
    (hobj : (table = nodeFields ∧ obj = e ∧ pre = "") ∨
      (table = configFields (kindOf e) ∧ obj = configOf e ∧ pre = "config."))
    (k : String) (v : Json) (hkv : (k, v) ∈ obj.fields)
    (h : findField table k = none ∨
      ∃ f defaults, findField table k = some f ∧ f.cls = .feature defaults ∧
        defaults.any v.same = false) :
    (modelNode map inc e).unsupported ≠ [] := by
  intro hnil
  simp only [RawNode.unsupported, List.append_eq_nil_iff] at hnil
  obtain ⟨⟨hkind, hdecl⟩, -⟩ := hnil
  have hs : supportedNodeKind (nodeKind inc e) = true := by
    cases hsk : supportedNodeKind (nodeKind inc e) with
    | true => rfl
    | false => simp [modelNode, hsk] at hkind
  have hk := nodeKind_supported inc e hs
  have hc : classify table pre obj = [] := by
    simp only [modelNode, hs, ↓reduceIte, List.append_eq_nil_iff] at hdecl
    rw [hk] at hdecl
    rcases hobj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hdecl.1.1.1
    · exact hdecl.1.1.2
  obtain ⟨f, hf, hdef⟩ := classify_nil _ _ _ hc k v hkv
  rcases h with hnone | ⟨f', defaults, hf', hcls, hany⟩
  · rw [hnone] at hf
    cases hf
  · rw [hf'] at hf
    cases hf
    rw [hdef defaults hcls] at hany
    cases hany

/-- **A model with anything reported about the objects inside it is never read as
supported.**

**モデルの中のオブジェクト（`depends_on`、`columns` の各列の記述）について、対応範囲の外にある
理由が一つでも挙がるモデルは、対応しているノードとして読み取られることはない。**

変数:
* `map` — 識別名から名前への対応表。例: マニフェストから作った表
* `inc` — 増分の状態のマニフェスト（あれば）。例: 2 つ目の `manifest.json` の値
* `e` — `nodes` の要素。例: 列の記述に制約（`constraints`）を持つモデル -/
theorem model_nested_unsupported (map : List (String × String)) (inc : Option Json) (e : Json)
    (h : nestedUnsupported e ≠ []) : (modelNode map inc e).unsupported ≠ [] := by
  intro hnil
  simp only [RawNode.unsupported, List.append_eq_nil_iff] at hnil
  obtain ⟨⟨hkind, hdecl⟩, -⟩ := hnil
  have hs : supportedNodeKind (nodeKind inc e) = true := by
    cases hsk : supportedNodeKind (nodeKind inc e) with
    | true => rfl
    | false => simp [modelNode, hsk] at hkind
  simp only [modelNode, hs, ↓reduceIte, List.append_eq_nil_iff] at hdecl
  exact h hdecl.2

/-- **A manifest with a macro of another package that can replace a built-in macro is
never read as inside the supported range.** The artifact as a whole is unsupported, so the
operation `read` cannot end with exit code 0 (`Flowtract.Adapter.judge_delivered`).

**組み込み以外のパッケージのマクロで、組み込みのマクロに取って代わりうるもの（`replacesBuiltin`）を
持つマニフェストの読み取りには、成果物の全体について、対応範囲の外にある理由が必ず付く。** した
がって、操作 `read` が終了コード 0 で終わることはない（`Flowtract.Adapter.judge_delivered`）。
この定理が述べるのは「規則に当たるマクロがあれば拒否する」ことだけである。規則に当たらない
マクロが、更新の文を変えないことは述べていない（規則は実装者の判断であり、信頼境界）。

変数:
* `c` — 作成の状態のコンパイル結果。例: `--compiled` で指定したディレクトリの内容
* `i` — 増分の状態のコンパイル結果（あれば）。例: `--compiled-incremental` で指定したディレクトリの内容
* `m` — 作成の状態のマニフェスト。例: `manifest.json` の値
* `kv` — `macros` の要素（識別名と値）。例: `macro.shop.bigquery__get_merge_sql` -/
theorem macro_override_unsupported (c : Compiled) (i : Option Compiled) (m : Json)
    (hm : c.manifest = some m) (kv : String × Json) (hkv : kv ∈ entries m "macros")
    (hb : isBuiltinMacro kv.2 = false)
    (hr : replacesBuiltin (builtinBases m) (kv.2.getStr? "name") = true) :
    (read c i).unsupported ≠ [] := by
  show unsupported (c.manifest.getD (.obj [])) ≠ []
  rw [hm]
  intro hnil
  have hmem : ("", "macro of another package than dbt / dbt_bigquery that can replace a built-in macro (the statements that update a table would not be the ones the mapping of the update assumes)",
      kv.1) ∈ unsupported m :=
    List.mem_append_left _ (List.mem_map.2 ⟨kv, List.mem_filter.2 ⟨hkv, by simp [hb, hr]⟩, rfl⟩)
  have hnil' : unsupported m = [] := hnil
  rw [hnil'] at hmem
  cases hmem

/-- **Every entry of the other sections and every source of the manifest is read.**
Together with `node_read`: no entry of the sections the rules read is dropped.

**作成の状態のマニフェストの補助の節（`exposures`、`unit_tests` など）のどの要素についても、
読み取り結果に、その識別名と宣言された依存先を持つノードがあり（種別は「その他」で、対応している
ノードになることはない）、`sources` のどの要素の名前も、宣言されたソースにある。** `node_read` と
合わせて、規則が読む節のどの要素も落とさない。これら以外の節（規則が知らない最上位のキー）がある
マニフェストは、成果物の全体が対応範囲の外になる。

変数:
* `c` — 作成の状態のコンパイル結果。例: `--compiled` で指定したディレクトリの内容
* `i` — 増分の状態のコンパイル結果（あれば）。例: `--compiled-incremental` で指定したディレクトリの内容
* `m` — 作成の状態のマニフェスト。例: `manifest.json` の値
* `sec` — 補助の節の名前。例: `unit_tests`
* `kv` — 節の要素（識別名と値）。例: 単体テスト一つ
* `n` — 対応する、読み取ったノード。例: 種別「その他（unit_tests）」のノード -/
theorem entries_read (c : Compiled) (i : Option Compiled) (m : Json) (hm : c.manifest = some m) :
    (∀ sec ∈ auxSections, ∀ kv ∈ entries m sec, ∃ n ∈ (read c i).extraction.content.nodes,
      n.name = idOf kv.2 ∧ n.kind = .other sec ∧ n.declaredDeps = depsOf (idMap m) kv.2) ∧
    ∀ kv ∈ entries m "sources",
      nameOf "identifier" kv.2 ∈ (read c i).extraction.content.sources := by
  refine ⟨fun sec hsec kv hkv => ⟨auxNode (idMap m) sec kv.2, ?_, rfl, rfl, rfl⟩,
    fun kv hkv => ?_⟩
  · show _ ∈ nodes (c.manifest.getD (.obj [])) (i.bind (·.manifest))
    rw [hm]
    exact List.mem_append_right _
      (List.mem_flatMap.2 ⟨sec, hsec, List.mem_map.2 ⟨kv, hkv, rfl⟩⟩)
  · show _ ∈ sources (c.manifest.getD (.obj []))
    rw [hm]
    exact List.mem_map.2 ⟨kv, hkv, rfl⟩

/-- 補助定理: `--empty` を付けた・`compile` 以外のコマンドの・マニフェストと別の実行の・`argTable` の
引数が受け付ける値でない `run_results.json` では、`run_results.json` の検査が必ず欠陥を挙げる
（`run_unusable` の証明に使う）。

変数:
* `label` — 報告に書く呼び名。例: `--compiled`
* `m` — マニフェスト。例: `manifest.json` の値
* `rr` — `run_results.json` の値。例: `args.empty` が `true` のもの
* `k` — `argTable` にある引数の名前。例: `defer`
* `ok` — その引数の、受け付ける値の一覧。例: `null`、`false`
* `v` — 書かれている値。例: `true` -/
theorem runProblems_ne_nil (label : String) (m rr : Json)
    (h : (runArgs rr).get? "empty" ≠ some (.bool false) ∨
      (runArgs rr).getStr? "which" ≠ some "compile" ∨
      ((rr.get? "metadata").bind (·.getStr? "invocation_id")) ≠
        (metadata m).getStr? "invocation_id" ∨
      ∃ k ok v, (k, ok) ∈ argTable ∧ (runArgs rr).get? k = some v ∧ ok.any v.same = false) :
    runProblems label m rr ≠ [] := by
  intro hnil
  simp only [runProblems, List.append_eq_nil_iff] at hnil
  obtain ⟨⟨⟨⟨⟨⟨-, hinv⟩, hwhich⟩, hempty⟩, -⟩, -⟩, hargs⟩ := hnil
  rcases h with h | h | h | ⟨k, ok, v, hmem, hv, hany⟩
  rotate_left 3
  · have : (argProblems label rr).length ≠ 0 := by
      unfold argProblems
      refine List.length_pos_iff.2 ?_ |> Nat.pos_iff_ne_zero.1
      intro hn
      have hall := List.filterMap_eq_nil_iff.1 hn (k, ok) hmem
      have hv' : ((rr.get? "args").getD (.obj [])).get? k = some v := hv
      simp [hv', hany] at hall
    exact this (by rw [hargs]; rfl)
  · split at hempty
    · rename_i heq
      exact h heq
    · cases hempty
  · split at hwhich
    · rename_i heq
      exact h heq
    · cases hwhich
  · split at hinv
    · rename_i heq
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      exact h heq.2
    · cases hinv

/-- **A compile result made with `--empty`, by another command than `compile`, whose
`run_results.json` belongs to another invocation, or with an argument of `argTable` that
has a value that is not accepted (`defer`, `favor_state`, no `introspect`, `sample`, a
selection) makes the reading unusable.**

**`--empty` を付けてコンパイルした結果、`compile` 以外のコマンドの結果、`run_results.json` が別の
実行のものである結果、`argTable` の引数（`defer`、`favor_state`、`introspect`、`sample`、`select`、
`exclude`、`selector`）が受け付ける値でない結果を含む読み取りは、「使えない」とされる。** 使えない
読み取りが、操作 `read` で「入力が使えない」（終了コード 3）になることは
`Flowtract.Adapter.malformed_unusable` が述べる。`args` のそのほかの引数は確かめていない。

変数:
* `c` — 作成の状態のコンパイル結果。例: `--compiled` で指定したディレクトリの内容
* `i` — 増分の状態のコンパイル結果（あれば）。例: `--compiled-incremental` で指定したディレクトリの内容
* `m` — `c` のマニフェスト。例: `manifest.json` の値
* `rr` — `c` の `run_results.json` の値。例: `args.empty` が `true` のもの
* `k` — `argTable` にある引数の名前。例: `defer`
* `ok` — その引数の、受け付ける値の一覧。例: `null`、`false`
* `v` — 書かれている値。例: `true` -/
theorem run_unusable (c : Compiled) (i : Option Compiled) (m rr : Json)
    (hm : c.manifest = some m) (hr : c.runResults = some rr)
    (h : (runArgs rr).get? "empty" ≠ some (.bool false) ∨
      (runArgs rr).getStr? "which" ≠ some "compile" ∨
      ((rr.get? "metadata").bind (·.getStr? "invocation_id")) ≠
        (metadata m).getStr? "invocation_id" ∨
      ∃ k ok v, (k, ok) ∈ argTable ∧ (runArgs rr).get? k = some v ∧ ok.any v.same = false) :
    (read c i).malformed ≠ [] := by
  show malformed c i ≠ []
  intro hnil
  simp only [malformed, compiledProblems, hm, hr, List.append_eq_nil_iff] at hnil
  exact runProblems_ne_nil c.label m rr h hnil.1.2.1.2

/-- **The same compile result given as both the creation state and the incremental state
makes the reading unusable.**

**2 つのコンパイル結果のマニフェストの `metadata.invocation_id` が同じ（同じコンパイル結果を
`--compiled` と `--compiled-incremental` の両方に渡した）読み取りは、「使えない」とされる。** 作成の
クエリが、増分クエリとして読まれることはない。2 つを取り違えて渡した場合（どちらも別々の実行の
もの）は、成果物からは見分けられず、ここでは扱えない（信頼境界）。

変数:
* `c` — 作成の状態として渡したコンパイル結果。例: `--compiled` で指定したディレクトリの内容
* `ic` — 増分の状態として渡したコンパイル結果。例: 同じディレクトリの内容
* `cm` — `c` のマニフェスト。例: `manifest.json` の値
* `im` — `ic` のマニフェスト。例: 同じ `manifest.json` の値
* `id` — 2 つに共通の実行の識別子。例: `10f0f7e4-…` -/
theorem same_invocation_unusable (c ic : Compiled) (cm im : Json) (hc : c.manifest = some cm)
    (hi : ic.manifest = some im) (id : String)
    (h1 : (metadata cm).getStr? "invocation_id" = some id)
    (h2 : (metadata im).getStr? "invocation_id" = some id) :
    (read c (some ic)).malformed ≠ [] := by
  show malformed c (some ic) ≠ []
  intro hnil
  simp only [malformed, hc, hi, invocationProblems, h1, h2, ↓reduceIte,
    List.append_eq_nil_iff] at hnil
  exact absurd hnil.2.1.1 (by simp)

end Flowtract.Adapter.Dbt
