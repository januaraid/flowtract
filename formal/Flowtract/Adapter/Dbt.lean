import Flowtract.Adapter.Policy

/-!
# Flowtract.Adapter.Dbt — reading the compile results of dbt

The artifact is the directory `dbt compile` writes (`target`): `manifest.json` (schema
version v12), `run_results.json` (schema version v6) and the compiled texts under
`compiled/`. Examined: dbt-core 1.12.8 with dbt-bigquery 1.12.5.

**One compile result holds one rendering of an incremental model.** dbt renders a model
again for every state: when the table does not exist (first creation), when it exists
(incremental run), and under the full-refresh flag (explicit full refresh; owner decision
2026-12-13, seventh directive). Nothing in the artifact says in which state of the
warehouse it was compiled. The reading therefore takes up to three compile results: the
one of the creation state (`--compiled`), optionally one of the incremental state
(`--compiled-incremental`) and optionally one made with `--full-refresh`
(`--compiled-full-refresh`). Which directory is of which state is the **caller's
statement** — a trust boundary, said in the report. Checked is what the artifacts
record: the results are different invocations of dbt (`invocationProblems`), the third
records `args.full_refresh: true` in its `run_results.json` and the other two do not
(`runProblems`, `wrong_role_unusable`; the examined version writes the key only when the
flag was given), and they agree in everything but times, invocation and what a rendering
determines — the compiled code and `depends_on.macros`, the list of the macros that
rendering called (`pairProblems`, `withoutRendering`). A creation and an incremental result given the wrong way round cannot
be told from the artifacts.

**Without the second compile result** the incremental query of an incremental model is
not known. Such a model is then carried as a node that is not read as an incremental
node — kind `other` with the name `noIncrementalResult`, without a declaration of an
update — never as an incremental node with an invented or reused query, and never as a
table (`nodeKind`, `incremental_without_result_missing`). The extraction as a whole is
still read: a target whose closure has no incremental model is read with exit code 0, a
target whose closure contains one is unusable input (3), with that reason — a required
compile result that was not given is missing input, not an unsupported feature (owner
decision, eighth directive; `Flowtract.Adapter.missing_result_unusable`). An
extraction that does carry a node of kind incremental without its query is rejected as
before (`Flowtract.Adapter.incomplete_incremental_rejected`).

**Full refresh.** The query of the explicit full refresh of an incremental model is the
code of the third compile result, as written, also when it equals the creation code
(`incrementalOf`; whether they are equal is reported, never assumed).

* A model whose full refresh is **allowed** (no `full_refresh` setting) needs the third
  result: without it the model is not read as an incremental node (kind `other`,
  `noFullRefreshResult`; `incremental_without_refresh_missing`), never a node whose
  full refresh is taken to be the creation query; a target whose closure contains it is
  unusable input (3). With a third result that has no code
  for it the input is unusable.
* A model declared **never rebuilt** (`full_refresh: false`) needs none and has no
  full-refresh query. But dbt renders the body of such a model with the flag set when a
  run is given the flag (observed with the examined versions: the statement stays the
  incremental one, the SELECT is the flag rendering). So when a third result is given
  and its code for the model is neither the creation code nor the incremental code, the
  model depends on the flag in a way the model cannot express and is outside the
  supported range (`flagDependence`, `flag_dependent_unsupported`). Without a third
  result this cannot be seen: the warning `flag_dependence_not_checked` names the model.
  With a third result the model keeps a warning (`flag_dependence_one_rendering`): one
  rendering under the flag was compared, the state of the warehouse of that compile is
  not recorded, and the rendering under the flag of such a model depends on that state.
  Implementer's judgement, not approved.
* A table or view whose code differs between the creation result and the third result
  depends on the flag as well and is outside the supported range (the same definition).
  Without a third result nothing is compared and every table and view gets the warning
  `flag_dependence_not_checked` (`flagWarnings`, `flag_dependence_warned`); a third
  result is not required for a target whose closure has only tables and views
  (implementer's judgement, not approved).
* `full_refresh: true` (rebuilt at every run, the incremental query never runs) stays
  outside the supported range (`Flowtract.Adapter.Update`): the model has no method that
  says "the incremental query is never used". Implementer's judgement, not approved.

Not checked, because no artifact records it: the state of the warehouse of each compile;
a full-refresh request that a project reads through a macro of its own,
`invocation_args_dict` or a `full_refresh` setting in `dbt_project.yml` (not examined).
Three compile results do **not** cover arbitrary Jinja branches (variables, target, time,
results of queries while rendering). `Flowtract.TrustBoundary` says the same.

**What the closure of a target does not see.** Dependencies are those of each node's own
definition. A hook (`on-run-start`, `on-run-end`, a `pre-hook` or `post-hook` of another
model) or an operation can write a table it is not a declared dependency of; such SQL is
not analysed in E1. A target is not refused for that (owner decision 2026-12-13, seventh
directive): that nothing outside the closure interferes is an outside premise
(`Flowtract.Adapter.outsidePremises`), and for a named target the report lists, as
information, every node outside the target's closure that is not a supported node
(`Flowtract.Adapter.outsideUnanalysed`). The `on-run-start` / `on-run-end` hooks of a
project are treated as processing outside the closure, and that they do not interfere is
an outside confirmation (owner decision 2026-12-13, eighth directive). A real artifact with `on-run-start` /
`on-run-end` hooks was examined (dbt-core 1.12.8, Windows): the hooks are entries of
`nodes` of resource type `operation`, with compiled files under
`compiled/<project>/dbt_project.yml/hooks/`, and their `compiled_path` contains a `.`
segment. The comparison of a compiled file with `compiled_code` therefore normalises the
path (`normalPath`: both separators, `.` segments dropped; `..` is never resolved — a
path with `..` simply does not match and the input is unusable). The form of the path on
other operating systems was not examined. Statements that a macro executes while a model
is rendered or run (`run_query`, `{% call statement %}`), and `dbt run-operation`, are
**in no list of nodes** at all (trust boundary).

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
  `compile`, with `--empty`, with a full-refresh flag that does not fit its role, with `defer`, `favor_state`,
  without `introspect`, with `sample` or a selection (the table below), or with a node
  that did not succeed; a compiled text that is missing or differs from `compiled_code` (compared after
  removing a carriage return before a line feed); two compile results of the same
  invocation, or that differ in anything but the times, the invocation and the compiled
  code (of incremental models between the creation and the incremental result; of any
  node against the full-refresh result, where a difference is then judged per node)
  (`invocationProblems`, `pairProblems`); a key that is read
  with an unexpected type; compiled code of a supported model that is empty or only white
  space (treated as missing SQL).
  **Unsupported (exit code 4)**: everything the artifacts say well-formedly that the
  formal semantics does not cover.

What the artifacts cannot show — that the second compile result was really compiled in
the incremental state, environment variables, the profile, results of introspective
macros — is not checked and is said in the report.

**Macros that replace the built-in ones** (owner decision 2026-12-13, seventh
directive). `compiled_code` is the SELECT statement only. Which statements create and
update the table (CREATE, MERGE, INSERT) is decided by the materialization and strategy
macros, and the mapping of the declared update (`Flowtract.Adapter.Update`) describes
those of the packages `dbt` and `dbt_bigquery` (`builtinPackages`). A macro of any other
package (the project itself, an installed package) that can take the place of a built-in
one does **not** make the artifact unsupported. It is reported as a **warning**
(`macroWarnings`, code `macro_may_replace_builtin`, with the macro's `unique_id`;
`macro_replacement_warned`), and "the update follows the standard processing" is an
outside confirmation (`Flowtract.Adapter.outsidePremises`). The rule of the warning: the
name without a leading `default__` / `bigquery__` (the prefixes adapter dispatch looks
for; `dispatchBase`) is the name, without such a prefix, of a macro of the built-in
packages, or the name starts with `materialization_`. Excepted, with the reason:
`generate_schema_name`, `generate_alias_name`, `generate_database_name` (also with a
prefix) — their effect is the name of the relation, which is read from `relation_name`
and checked. Nothing else of a macro entry is read. Still refused: a strategy, a
materialization or an update setting that is declared and not supported (a custom
materialization is a node of kind `other`), and what the reading determines to disagree
with the standard update. Limits, stated:

* Macro bodies are not read. A warning does not say that the statements are changed; no
  warning does not say that they are not.
* A `dispatch` configuration of the project is **not recorded in the manifest**, and the
  built-in macros of the manifest are not compared with the released packages.
* Kept as unusable input: a macro entry whose key is not `macro.<package_name>.<name>`
  and a manifest without the built-in macros the mapping rests on (`macroProblems`).

**The arguments of the invocation** (`run_results.json`, `args`). Examined, with the value
that is accepted (`runProblems`, `argTable`); any other value makes the input unusable:

| key | accepted | why |
|---|---|---|
| `which` | `compile` | the artifact of another command is not a compile result |
| `empty` | `false` (must be present) | `--empty` replaces every reference by an empty query |
| `full_refresh` | absent, `null`, `false` in the creation and the incremental result; `true` in the full-refresh result | the flag changes what `is_incremental()` and `should_full_refresh()` render |
| `defer` | absent, `null`, `false` | resolves `ref()` to another environment |
| `favor_state` | absent, `null`, `false` | the same, also for nodes that exist |
| `introspect` | absent, `true` | without it, macros that query the warehouse render differently from a run |
| `sample` | absent, `null` | replaces references by samples |
| `select`, `exclude` | absent, `null`, `[]` | a selection leaves nodes uncompiled |
| `selector` | absent, `null` | the same |
| `vars` | equal in all compile results | variables change the rendered SQL |
| `target`, `profile` | equal in all compile results (both absent counts as equal) | another target or profile can render other SQL and names |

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

/-- 意味: マテリアライズドビューの種別の名前。利用者に見せる拒否の理由に、そのまま出る。 -/
def materializedViewKind : String := "materialized view"

/-- The kind of an entry of `nodes`.

A model materialized as `materialized_view` is carried as the kind `materialized view`
and is therefore outside the supported range, with that name as the reason a user sees.
It is neither a table nor a logical view but a third way of execution (refresh,
recomputation and freshness affect what a requirement can say); its support is planned
after phase E7 (owner decision of the ninth directive), and until then it is refused.

意味: `nodes` の要素の種別。SQL で書かれたモデルで、`materialized` が `table`・`view`・
`incremental` のものだけが、その種別になる。`materialized` が `materialized_view` の SQL のモデルは
「その他」（名前は `materialized view`）で、対応範囲の外であり、利用者にはその名前が理由として
示される（通常のテーブルとも論理ビューとも違う実行方式で、対応は E7 より後に計画している。それまでは
理由つきで断る）。それ以外は「その他」とし、書かれたままのリソースの種類（モデルでは
`model/materialized/言語`）を名前にする。 -/
def kindOf (e : Json) : NodeKind :=
  let rt := (e.getStr? "resource_type").getD "unknown"
  if rt = "model" then
    let mat := ((configOf e).getStr? "materialized").getD "unknown"
    let lang := (e.getStr? "language").getD "unknown"
    if lang = "sql" then
      if mat = "table" then .table
      else if mat = "view" then .view
      else if mat = "incremental" then .incremental
      else if mat = "materialized_view" then .other materializedViewKind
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
    -- can replace a built-in macro (`macroWarnings`).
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
組み込みが載っていないマニフェストでは、差し替えの規則（`macroWarnings`）が何も警告できないため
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

/-- The macros of the manifest that are reported as warnings: macros of a package other
than the built-in ones that can replace a built-in macro. Reported with the key of the
entry (its `unique_id`) and with what has to be confirmed outside.

意味: マニフェストのマクロのうち、警告として報告するもの。組み込み以外のパッケージ（プロジェクト
自身、導入したパッケージ）のマクロで、組み込みのマクロに取って代わりうるもの（`replacesBuiltin`）。
その要素のキー（`unique_id`）と、外で確認すべきこと（更新の処理が標準のものであること）を挙げる。
マクロの本文は読まないので、実際に取って代わるかどうか、取って代わったときに何を実行するかは
判定しない。警告は、対応範囲の外にする理由ではない: 成果物から、更新の処理が標準のモデルと
食い違うと分かったとき（宣言された方式・マテリアライゼーションが対応していない、など）だけ、
対応範囲の外にする。 -/
def macroWarnings (m : Json) : List Warning :=
  ((entries m "macros").filter fun kv =>
    !isBuiltinMacro kv.2 && replacesBuiltin (builtinBases m) (kv.2.getStr? "name")).map
    fun kv =>
      { code := "macro_may_replace_builtin", subject := kv.1
        confirm := "A macro of a package other than dbt / dbt_bigquery that, by its name, can replace a built-in macro. The macro body is not read. To be confirmed outside Flowtract: the statements that create and update the tables of the verified closure are the standard ones of dbt-bigquery (CREATE OR REPLACE TABLE ... AS for creation and full refresh, MERGE on the unique key / INSERT for the incremental run), i.e. this macro does not change them." }

/-! ## Nodes -/

/-- 意味: ほかのコンパイル結果（増分の状態のもの、全件更新のもの）のマニフェストにある、識別名
`id` のノードのコンパイル済みコード。そのコンパイル結果が与えられていない、そのノードが無い、
コードが無いときは「なし」。 -/
def incrementalCode (inc : Option Json) (id : String) : Option String :=
  inc.bind fun m => (((m.get? "nodes").bind (·.get? id)).bind (·.getStr? "compiled_code"))

/-- 意味: モデルが、作り直さないと宣言されていること（設定 `full_refresh` が `false`）。 -/
def neverRebuilt (e : Json) : Bool :=
  ((configOf e).get? "full_refresh").bind Json.bool? == some false

/-- 意味: 増分更新のモデルの、更新の宣言（成果物から読んだもの）。増分クエリは、増分の状態の
コンパイル結果の同じノードのコンパイル済みコード。全件更新のクエリは、全件更新のコンパイル結果の
同じノードのコンパイル済みコード（作成のクエリと同じでも、そのまま持つ）。ただし、作り直さないと
宣言されたモデルは、全件更新のクエリを持たない。 -/
def incrementalOf (inc fr : Option Json) (e : Json) : RawIncremental :=
  let cfg := configOf e
  let strategy := cfg.getStr? "incremental_strategy"
  let key := DeclaredKey.ofJson (cfg.get? "unique_key")
  { query := incrementalCode inc (idOf e), strategy := strategy, uniqueKey := key
    update := dbtUpdate strategy key
    fullRefresh := dbtFullRefresh ((cfg.get? "full_refresh").bind Json.bool?)
    refresh := if neverRebuilt e then none else incrementalCode fr (idOf e) }

/-- The name of the kind under which an incremental model is carried when the compile
result of the incremental state was not given.

意味: 増分の状態のコンパイル結果が与えられていないときに、増分更新のモデルを運ぶ種別
（「その他」）の名前。 -/
def noIncrementalResult : String :=
  "incremental model: the compile result of the incremental state was not given (--compiled-incremental)"

/-- The name of the kind under which an incremental model whose full refresh is allowed is
carried when the compile result of the explicit full refresh was not given.

意味: 全件更新のコンパイル結果が与えられていないときに、全件更新が許されている増分更新のモデルを
運ぶ種別（「その他」）の名前。 -/
def noFullRefreshResult : String :=
  "incremental model whose full refresh is allowed: the compile result of the explicit full refresh was not given (--compiled-full-refresh)"

/-- The kind under which an entry of `nodes` is carried. It is the kind the entry declares
(`kindOf`), except that an incremental model is carried as kind `other` when a compile
result it needs was not given: without the one of the incremental state its incremental
query is not known; without the one of the explicit full refresh, the query of a full
refresh is not known unless the model is declared never to be rebuilt.

意味: `nodes` の要素を、読み取り結果に入れるときの種別。要素が宣言する種別（`kindOf`）そのもの。
ただし、増分更新のモデルは、必要なコンパイル結果が与えられていないとき、「その他」とする: 増分の
状態のコンパイル結果が無ければ、増分クエリが分からない（名前は `noIncrementalResult`）。全件更新の
コンパイル結果が無ければ、作り直さないと宣言されたモデル（`full_refresh: false`）を除いて、全件
更新のクエリが分からない（名前は `noFullRefreshResult`）。クエリを作ったり、作成のクエリで代えたり
して増分更新のノードにすることも、テーブルとして扱うこともしない。 -/
def nodeKind (inc fr : Option Json) (e : Json) : NodeKind :=
  if kindOf e == .incremental && inc.isNone then .other noIncrementalResult
  else if kindOf e == .incremental && fr.isNone && !neverRebuilt e then .other noFullRefreshResult
  else kindOf e

/-- What the compile result of the explicit full refresh shows that the model cannot
express: SQL that depends on the full-refresh flag of a run where the model has no
full-refresh run.

意味: 全件更新のコンパイル結果から分かる、形式モデルが表せないこと。(1) テーブル・ビューのモデルの
コンパイル済みコードが、全件更新の指定の有無で変わる（モデルには、テーブル・ビューのクエリは一つ
しか無い）。(2) 作り直さないと宣言された（`full_refresh: false`）増分更新のモデルのコンパイル済み
コードが、全件更新の指定のもとで、作成のクエリとも増分クエリとも違う（dbt は、この宣言があっても、
指定が付いた実行では本文を指定つきで展開する。そのクエリは、指定なしのどのコンパイル結果にも
無い）。どちらも、そのノードを対応範囲の外にする。全件更新のコンパイル結果が与えられていなければ、
何も挙げない（見分けられない。そのときは、テーブル・ビュー・作り直さないと宣言された増分更新の
モデルのすべてに、警告 `flag_dependence_not_checked` を出す。`flagWarnings`）。全件更新が許されている
増分更新のモデルでは挙げない（そのコードは、全件更新のクエリとして読む）。

**この比較の限界。** 全件更新のコンパイル結果は、指定つきの展開の一つだけである。それがどの倉庫の
状態で作られたかは、成果物に記録されない。作り直さないと宣言されたモデルでは、指定が付いた実行の
本文の展開は、テーブルがあるかどうかにも依る（テーブルがあれば `is_incremental()` は真のまま、
無ければ偽）。したがって、与えられた一つの展開が作成のクエリか増分クエリと同じであっても、もう
一方の状態での指定つきの展開がモデルのクエリと同じであることは分からない。そのため、そうしたモデル
には、全件更新のコンパイル結果が与えられていても、警告 `flag_dependence_one_rendering` を出す。 -/
def flagDependence (inc fr : Option Json) (e : Json) : List (String × String) :=
  if fr.isNone then []
  else if kindOf e == .incremental then
    if neverRebuilt e &&
        !(incrementalCode fr (idOf e) == e.getStr? "compiled_code" ||
          incrementalCode fr (idOf e) == incrementalCode inc (idOf e)) then
      [("compiled code under the full-refresh flag",
        "differs from both the creation and the incremental compiled code although full_refresh is false: the SQL depends on the flag of a run")]
    else []
  else if incrementalCode fr (idOf e) == e.getStr? "compiled_code" then []
  else
    [("compiled code under the full-refresh flag",
      "differs from the compiled code without the flag: the SQL of a table or view depends on the flag of a run")]

/-- The node read from one entry of `nodes`.

意味: `nodes` の要素一つから読み取ったノード。作成のクエリは、1 つ目のコンパイル結果の
`compiled_code` そのもの。増分更新のモデルなら、更新の宣言を持つ（必要なコンパイル結果が
与えられていないときは、種別が「その他」になり、宣言を持たない）。全件更新のコンパイル結果が
与えられていれば、全件更新の指定に依存するコード（`flagDependence`）も、対応範囲の外にある理由に
加える。対応している種別のモデルでは、
ノードのキー、設定のキー、中のオブジェクトのキーを表に照らし、関係の書き方も確かめて、対応範囲の
外にある理由を挙げる。 -/
def modelNode (map : List (String × String)) (inc fr : Option Json) (e : Json) : RawNode :=
  let kind := nodeKind inc fr e
  { name := nameOf "alias" e, kind := kind, aliases := [], declaredDeps := depsOf map e
    compiledSql := e.getStr? "compiled_code"
    incremental := if kind = .incremental then some (incrementalOf inc fr e) else none
    declaredUnsupported :=
      if supportedNodeKind kind then
        classify nodeFields "" e ++ classify (configFields kind) "config." (configOf e) ++
        (if relationOk "alias" e then [] else
          [("relation_name is not `database`.`schema`.`alias`",
            ((e.get? "relation_name").getD .null).render)]) ++
        nestedUnsupported e ++ flagDependence inc fr e
      else [] }

/-- 意味: 補助の節（`exposures`、`unit_tests` など）の要素から読み取ったノード。名前（識別名）と
依存先だけを持ち、種別は「その他（節の名前）」。 -/
def auxNode (map : List (String × String)) (sec : String) (e : Json) : RawNode :=
  { name := idOf e, kind := .other sec, aliases := [], declaredDeps := depsOf map e
    compiledSql := none }

/-- 意味: マニフェストから読み取ったノードの一覧。`nodes` の要素、補助の節の要素の順。 -/
def nodes (m : Json) (inc fr : Option Json) : List RawNode :=
  (entries m "nodes").map (fun kv => modelNode (idMap m) inc fr kv.2) ++
    auxSections.flatMap fun sec => (entries m sec).map fun kv => auxNode (idMap m) sec kv.2

/-- 意味: マニフェストから読み取った、宣言されたソースの名前の一覧。 -/
def sources (m : Json) : List String := (entries m "sources").map fun kv => nameOf "identifier" kv.2

/-- The declared columns of a node, in the order in which the manifest lists them.

意味: ノードの列の一覧（名前と、書かれていれば型）。マニフェストの `columns`（列の名前をキーとする
オブジェクト）の組を、**書かれた順**に読む。その順は、プロジェクトの YAML に列を書いた順である。
これは、プロジェクトが書いた**文書**であり、倉庫のテーブルの実際の列やその順とも、SQL の出力の列とも
照合していない（YAML に書かれていない列は現れず、書かれた順が実際の列の順と同じである保証も無い）。
読み取りは、書かれたとおりに渡すだけである。

例: YAML に `order_id`、`customer_id`、`amount_cents` の順で書かれていれば、その順の 3 つの組。 -/
def columnsOf (e : Json) : List (String × String) :=
  ((e.get? "columns").getD .null).fields.map fun kv =>
    (kv.1, (kv.2.getStr? "data_type").getD "")

/-! ## What makes the artifacts unusable -/

/-- 意味: マニフェストの `metadata`。無ければ空のオブジェクト。 -/
def metadata (m : Json) : Json := (m.get? "metadata").getD (.obj [])

/-- 意味: ノードの、コンパイルされたコードが空か空白だけであることの報告。`label` はコンパイル結果の呼び名。 -/
def blankCode (label : String) (kv : String × Json) : List String :=
  match kv.2.getStr? "compiled_code" with
  | some s => if blank s then [label ++ ": node " ++ kv.1 ++ " has empty compiled code"] else []
  | none => []

/-- 意味: マニフェスト一つの、形の欠陥。 -/
def manifestProblems (label : String) (m : Json) : List String :=
  if !m.isObj then [label ++ ": manifest.json is not a JSON object"] else
  (if !namesVersion (((metadata m).getStr? "dbt_version").getD "") then
    [label ++ ": the manifest names no dbt version (metadata.dbt_version is missing or has no digit): the tool version is the provenance of the artifact"]
   else []) ++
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
      blankCode label kv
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
        ": the compiled SQL may not be the SQL that a run of the whole project executes; compile again with dbt compile without the option or setting that caused it" ++
        (if kv.1 == "introspect" then " (--no-introspect)" else ""))

/-- The checks of `run_results.json` against its manifest: the same invocation, the
command `compile`, no `--empty`, the full-refresh flag as the role of the compile result
requires (`wantFlag`: recorded as `true` for the compile result of the explicit full
refresh, not recorded or `false` for the other two), every node succeeded, and the
arguments of `argTable`.

意味: `run_results.json` を、同じコンパイル結果のマニフェストに照らして確かめる検査。形式の版、
同じ実行（`invocation_id`）のものであること、コマンドが `compile` であること、`--empty` が付いて
いないこと（付いていると、参照がすべて空の問い合わせに置き換わった SQL になる）、全件更新の指定が
そのコンパイル結果の役割に合っていること（`wantFlag` が真の、全件更新のコンパイル結果では
`args.full_refresh` が `true`。作成の状態・増分の状態のコンパイル結果では、キーが無いか、`null` か、
`false`。調べた版は、指定が無いときキーを書かない）、すべてのノードが成功していること、`argTable` の
引数が受け付ける値であること。 -/
def runProblems (label : String) (wantFlag : Bool) (m rr : Json) : List String :=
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
  (if wantFlag then
    (match (runArgs rr).get? "full_refresh" with
      | some (.bool true) => []
      | _ => [label ++ ": not compiled with the full-refresh flag (args.full_refresh is not true): the compile result of the explicit full refresh is made with dbt compile --full-refresh"])
  else
    (match (runArgs rr).get? "full_refresh" with
      | none => []
      | some (.bool false) => []
      | some .null => []
      | some _ => [label ++ ": compiled with a full-refresh flag"])) ++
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

/-- The `compiled_path` of the manifest in a normal form: both separators become `/`, and
segments that are exactly `.` (the current directory) are dropped. Nothing else is
changed: a `..` segment is kept as written, so such a path matches no file.

意味: マニフェストの `compiled_path` を、比べるための形に直したもの。区切りを `/` にそろえ、`.`
だけの区切り（その場所自身を表す）を取り除く。ほかは変えない: `..` は解決せず、書かれたまま残す
ので、そうしたパスは、どのファイルにも一致しない（成果物は「使えない」になる）。調べた版の dbt は、
`on-run-start`・`on-run-end` のフックの `compiled_path` を、`.` の区切りを含む形で書く。

例: `C:\p\target\compiled\shop\.\dbt_project.yml\hooks\shop-on-run-start-0.sql` は
`C:/p/target/compiled/shop/dbt_project.yml/hooks/shop-on-run-start-0.sql`。 -/
def normalPath (s : String) : String :=
  "/".intercalate (((slashed s).splitOn "/").filter (· != "."))

/-- **Every compiled code of the manifest must be the content of its compiled file.** For
each node with `compiled_code`, the file whose path is the end of the node's
`compiled_path` must be there and equal after `dropCr`.

意味: マニフェストの `compiled_code` と、`compiled/` の下のファイルの内容を照らし合わせる検査。
`compiled_code` を持つどのノードについても、`compiled_path`（`normalPath` で直したもの）の末尾が
そのパスであるファイルがあり、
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
        match texts.find? fun t =>
            normalPath path == t.1 || (normalPath path).endsWith ("/" ++ t.1) with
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

/-- 意味: ノードの値から、コンパイルのたびに展開の結果として決まる部分を取り除いたもの:
`compiled_code` と、`depends_on` の `macros`。`depends_on.macros` は、そのコンパイルで本文を展開
したときに実際に呼ばれたマクロの一覧で、展開された分岐によって変わる（調べた版の実際の成果物で、
全件更新の指定のもとで `is_incremental()` に達しない本文のモデルは、この一覧に `is_incremental`
を持たなかった）。読み取りの規則は、この一覧を使わない（`dependsOnFields` で「効果が無い」）。 -/
def withoutRendering (e : Json) : Json :=
  match e.without ["created_at", "compiled_code"] with
  | .obj fs => .obj (fs.map fun kv =>
      if kv.1 == "depends_on" then (kv.1, kv.2.without ["macros"]) else kv)
  | j => j

/-- 意味: 2 つのコンパイル結果を比べる前に、節の値から、比べない部分を取り除いたもの。どの要素
からも作成時刻（`created_at`）を除く。`nodes` からは、増分更新のモデルの、展開の結果として決まる
部分（`withoutRendering`: `compiled_code` と `depends_on.macros`）を除き、`allCode` が真のとき
（全件更新のコンパイル結果と比べるとき）は、どのノードについても除く（全件更新の指定でコードが
変わるノードは、「使えない」ではなく、ノードごとに判定する。`flagDependence`）。 -/
def comparable (allCode : Bool) (sec : String) (v : Json) : Json :=
  match v with
  | .obj es => .obj (es.map fun kv =>
      (kv.1,
        if sec == "nodes" && (allCode || isIncrementalModel kv.2) then withoutRendering kv.2
        else kv.2.without ["created_at"]))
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

/-- The order of the members of the objects from which the reading takes an order.

意味: 2 つのコンパイル結果の間で、読み取りが順序を読むオブジェクトの組の順序が同じであることを
確かめる検査。値どうしの比較（`Json.same`）はオブジェクトの組の順序に依らないので、順序は別に
比べる。比べるのは、(1) `metadata` 以外の最上位の節それぞれの、要素のキーの並び（ノード、ソース、
補助の節、マクロの順。読み取りは、ノードとソースをこの順に並べ、警告をこの順に出す）、(2) `nodes` の
要素それぞれの、宣言された列（`columns`）のキーの並び。違えば、成果物は「使えない」。(1) は、キーの並びそのものを比べるので、一方にしか無い要素があるときも違いになる（理由の文は、順序が違うとは言わず、「同じ要素を同じ順に挙げていない」と言う）。列は作成の
状態のマニフェストから読むので、ほかのコンパイル結果で列の順が違うと、どちらが正しいか分からない。
同じプロジェクトの同じ状態から作った dbt のコンパイル結果で、これらの順が違うことは、調べた版の
実際の成果物では無かった（有限の確認）。

例: 増分の状態のマニフェストで、あるモデルの列が `customer_id`、`order_id` の順、作成の状態では
`order_id`、`customer_id` の順なら、欠陥として挙げる。 -/
def orderProblems (what : String) (c i : Json) : List String :=
  ((c.keys.filter (· != "metadata")).filter fun k =>
      (c.get? k).map Json.keys != (i.get? k).map Json.keys).map
    (fun k => "--compiled and " ++ what ++ ": the two compile results do not list the same entries of " ++ k ++ " in the same order (an entry is in only one of them, or the order differs)") ++
  ((entries c "nodes").filter fun kv =>
      ((entries i "nodes").lookup kv.1).map (fun e => ((e.get? "columns").getD .null).keys) !=
        some ((kv.2.get? "columns").getD .null).keys &&
      ((entries i "nodes").lookup kv.1).isSome).map
    (fun kv => "--compiled and " ++ what ++ ": the two compile results do not list the same declared columns of node " ++ kv.1 ++ " in the same order (a column is in only one of them, or the order differs)")

/-- **Two compile results must be of the same project in the same state.** They may differ
only in the times, the invocation, and the compiled code of incremental models (when the
second is the compile result of the explicit full refresh: the compiled code of any node).

意味: 2 つのコンパイル結果（作成の状態のものと、増分の状態のもの、または全件更新のもの）が、同じ
プロジェクトの同じ状態から作られたものであることを確かめる検査。`metadata` 以外のすべての節が、
作成時刻と、増分更新のモデルの `compiled_code`（`allCode` が真の、全件更新のコンパイル結果との
比較では、どのノードの `compiled_code` も）を除いて一致し、`metadata` のうち版・アダプタ・
プロジェクト・引用の設定・環境が一致し、`run_results.json` の変数（`args.vars`）と、書かれていれば
ターゲットとプロファイルの名前（`args.target`、`args.profile`。どちらにも無ければ一致とする）が
一致すること。マクロの本文、ノードの設定・元のコード・依存、ソースも、この比較に含まれる。値の
比較はオブジェクトの組の順序に依らないので、読み取りが順序を読むところ（節の要素の並び、
宣言された列の並び）は、`orderProblems` で別に比べる。`what` は、
報告に書く、2 つ目のコンパイル結果の呼び名。 -/
def pairProblems (allCode : Bool) (what : String) (c i : Json) (crr irr : Json) : List String :=
  orderProblems what c i ++
  (((c.keys ++ i.keys).eraseDups.filter (· != "metadata")).filter fun k =>
      !sameOpt ((c.get? k).map (comparable allCode k)) ((i.get? k).map (comparable allCode k))).map
    (fun k => "--compiled and " ++ what ++ ": the two compile results differ in " ++ k ++
      (if allCode then " (apart from times and compiled code)"
       else " (apart from times and the compiled code of incremental models)")) ++
  (sharedMetadata.filter fun k => !sameOpt ((metadata c).get? k) ((metadata i).get? k)).map
    (fun k => "--compiled and " ++ what ++ ": the two compile results differ in metadata." ++ k) ++
  (["vars", "target", "profile"].filter fun k =>
      !sameOpt ((runArgs crr).get? k) ((runArgs irr).get? k)).map
    (fun k => "--compiled and " ++ what ++
      ": the two compile results were compiled with different args." ++ k)

/-- **Two compile results given in two roles must be two different invocations of dbt.**
The same `invocation_id` in both means that one compile result was given twice: the code
read in the one role would then be the code of the other.

意味: 別々の役割で渡された 2 つのコンパイル結果が、dbt の別々の実行のものであることを確かめる検査。
2 つのマニフェストの `metadata.invocation_id` が同じなら、同じコンパイル結果を 2 回渡している
（一方の役割のクエリとして読むものが、他方のクエリと同じものになる）ので、成果物は「使えない」。
`la`・`lb` は、報告に書く 2 つの呼び名。 -/
def invocationProblems (la lb : String) (a b : Json) : List String :=
  match (metadata a).getStr? "invocation_id", (metadata b).getStr? "invocation_id" with
  | some x, some y =>
    if x = y then
      [la ++ " and " ++ lb ++ " are the same compile result (the same metadata.invocation_id): each state must be compiled in a separate invocation of dbt"]
    else []
  | _, _ => []

/-- 意味: 全件更新が許されている増分更新のモデルのうち、作成の状態のコンパイル結果には
コンパイル済みコードがあるのに、全件更新のコンパイル結果には無いものを、欠陥として挙げる。 -/
def refreshMissing (c f : Json) : List String :=
  ((entries c "nodes").filter fun kv =>
    isIncrementalModel kv.2 && !neverRebuilt kv.2 && (kv.2.getStr? "compiled_code").isSome &&
      (incrementalCode (some f) kv.1).isNone).map fun kv =>
    "--compiled-full-refresh: node " ++ kv.1 ++ " has no compiled code in the compile result of the explicit full refresh"

/-- 意味: コンパイル結果一つの、使えない理由の一覧。 -/
def compiledProblems (wantFlag : Bool) (c : Compiled) : List String :=
  c.problems ++
  match c.manifest with
  | none => []
  | some m =>
    manifestProblems c.label m ++
    (match c.runResults with
      | none => []
      | some rr => runProblems c.label wantFlag m rr) ++
    textProblems c.label m c.texts

/-- 意味: 作成の状態のコンパイル結果 `c` と、もう一つのコンパイル結果 `x`（増分の状態のもの、
または全件更新のもの）の組についての、使えない理由。同じ実行のものであること、`x` 自身の欠陥、
2 つが食い違う点。`wantFlag`・`allCode` は、`x` が全件更新のコンパイル結果のとき真。 -/
def secondProblems (wantFlag : Bool) (c x : Compiled) : List String :=
  (match c.manifest, x.manifest with
    | some cm, some xm => invocationProblems c.label x.label cm xm
    | _, _ => []) ++
  compiledProblems wantFlag x ++
  match c.manifest, x.manifest, c.runResults, x.runResults with
  | some cm, some xm, some crr, some xrr => pairProblems wantFlag x.label cm xm crr xrr
  | _, _, _, _ => []

/-- The reasons for which the artifacts are unusable.

意味: 与えられた成果物が「使えない」理由の一覧。それぞれのコンパイル結果の欠陥と、増分の状態の
もの・全件更新のものが与えられたときは、それぞれが作成の状態のものと別の実行のものであること、
作成の状態のものと食い違う点、増分の状態のものと全件更新のものが別の実行のものであること、全件
更新が許されている増分更新のモデルのコードが全件更新のコンパイル結果にあること。 -/
def malformed (c : Compiled) (i f : Option Compiled) : List String :=
  compiledProblems false c ++
  (match i with
    | none => []
    | some ic => secondProblems false c ic) ++
  (match f with
    | none => []
    | some fc =>
      secondProblems true c fc ++
      (match i.bind (·.manifest), fc.manifest with
        | some im, some fm => invocationProblems ((i.map (·.label)).getD "") fc.label im fm
        | _, _ => []) ++
      (match c.manifest, fc.manifest with
        | some cm, some fm => refreshMissing cm fm
        | _, _ => []))

/-- What the manifest declares, outside the nodes, that has no formal meaning.

意味: マニフェストが、ノードの外で宣言している、形式的な意味を定めていないものの一覧。
マニフェストと `metadata` とソースの、知らないキーや使われている機能、書き方が期待と違うソースの
関係。組み込みのマクロに取って代わりうる、ほかのパッケージのマクロは、ここには入らない（警告に
する。`macroWarnings`）。 -/
def unsupported (m : Json) : List (String × String × String) :=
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

/-- 意味: 全件更新が許されている増分更新のモデルのうち、全件更新のコンパイル結果のコンパイル済み
コードが、作成の状態のものと同じものの名前。全件更新の指定で分岐しないモデルではそうなる。こうした
ノードでは、全件更新のための証明を別に書く必要が無い（`Pipeline.nodeSem_refresh_same`）。 -/
def sameRefresh (m : Json) (fr : Option Json) : List String :=
  ((entries m "nodes").filter fun kv =>
    isIncrementalModel kv.2 && !neverRebuilt kv.2 && fr.isSome &&
      kv.2.getStr? "compiled_code" == incrementalCode fr kv.1).map fun kv =>
    nameOf "alias" kv.2

/-- 意味: 要素が、テーブルまたはビューのモデルであること。 -/
def isTableOrView (e : Json) : Bool := kindOf e == .table || kindOf e == .view

/-- The warnings about SQL that may depend on the full-refresh request of a run.

意味: 本文が実行時の全件更新の指定に依存しうることについての警告。全件更新の指定は、増分更新の
モデルだけでなく、どのモデルの本文の展開にも渡る（`flags.FULL_REFRESH`）。形式モデルは、テーブル・
ビューにはクエリを一つ、作り直さないと宣言された増分更新のモデルには作成のクエリと増分クエリ
だけを持つので、これらの本文が指定に依存しないことが、検証結果の前提になる。

* 全件更新のコンパイル結果が与えられていないとき: テーブル・ビューのモデルと、作り直さないと宣言
  された増分更新のモデルの**すべて**に、`flag_dependence_not_checked`（何も比べていない）。
* 与えられているとき: テーブル・ビューは比べてあり（違えば対応範囲外。`flagDependence`）、警告は
  出さない。作り直さないと宣言された増分更新のモデルには `flag_dependence_one_rendering`（指定つきの
  展開の一つとだけ比べた。そのコンパイルのときの倉庫の状態は記録されていない）。

警告の対象は、成果物のすべてのモデルであり、対象の依存閉包に限らない。

対象の指定がテーブル・ビューだけを閉包に持つときにも全件更新のコンパイル結果を要求する、という
規則にはしていない（実装者の判断、未承認。オーナーの未決事項）。 -/
def flagWarnings (m : Json) (fr : Option Json) : List Warning :=
  (entries m "nodes").filterMap fun kv =>
    if fr.isNone then
      if isTableOrView kv.2 then
        some { code := "flag_dependence_not_checked", subject := nameOf "alias" kv.2
               confirm := "No compile result of the explicit full refresh was given, so the compiled code of this table or view was not compared with its rendering under the full-refresh flag. dbt passes the flag (flags.FULL_REFRESH) to the body of every model. To be confirmed outside Flowtract: the SQL of this model does not depend on the full-refresh request of a run." }
      else if isIncrementalModel kv.2 && neverRebuilt kv.2 then
        some { code := "flag_dependence_not_checked", subject := nameOf "alias" kv.2
               confirm := "The model is declared never to be rebuilt (full_refresh: false) and no compile result of the explicit full refresh was given. dbt renders the model body with flags.FULL_REFRESH set when a run is given the flag, also for such a model. To be confirmed outside Flowtract: the SQL of this model does not depend on the full-refresh request of a run. (Giving --compiled-full-refresh lets the reading compare one rendering under the flag; it does not settle this.)" }
      else none
    else if isIncrementalModel kv.2 && neverRebuilt kv.2 then
      some { code := "flag_dependence_one_rendering", subject := nameOf "alias" kv.2
             confirm := "The model is declared never to be rebuilt (full_refresh: false). Its compiled code was compared with ONE rendering under the full-refresh flag only; the state of the warehouse in which that compile result was made is not recorded, and for such a model the rendering under the flag also depends on whether its table exists. To be confirmed outside Flowtract: the SQL of this model does not depend on the full-refresh request of a run, in either state." }
    else none

/-- 意味: この読み取りの警告。ツールの版が調べた版でないこと、組み込みのマクロに取って代わりうる
マクロ（`macroWarnings`）、本文が全件更新の指定に依存しうること（`flagWarnings`）。 -/
def warnings (m : Json) (fr : Option Json) : List Warning :=
  (if confirmedVersions.contains (version m) then [] else
    [ { code := "version_not_confirmed", subject := "dbt " ++ version m
        confirm := "The artifacts have the structure the reading rules know (manifest v12, run-results v6, every key classified), but this dbt-core version is not the examined one (1.12.8). To be confirmed outside Flowtract: this version writes the artifacts with the same meaning and runs the same statements as the examined one." } ]) ++
  macroWarnings m ++
  flagWarnings m fr

/-- 意味: この読み取りに当てはまる注記。 -/
def notes (m : Json) (inc fr : Option Json) : List String :=
  [ "Which compile result is of which state is the caller's statement (--compiled: creation state, without the full-refresh flag; --compiled-incremental: the tables exist, without the flag; --compiled-full-refresh: with the flag). The artifacts record the flag (run_results.json, args.full_refresh), which is checked; they do not record the state of the warehouse, which is not checked.",
    "Three compile results cover three renderings of each model: first creation, incremental run, explicit full refresh. They do not cover every branch a project can write in Jinja (a branch on a variable, on the target, on the time, on the result of a query against the warehouse, ...): only the SQL that was compiled is read.",
    "Declared dependencies are `depends_on.nodes` as written. dbt computes them with the creation branch: they can miss a source used only in the incremental branch and never contain the model's own table. That every table the SQL reads is among them is checked when the SQL is analysed, not here.",
    "Columns are the ones the project describes; that the SQL produces them is not checked.",
    "Not visible in the artifacts and not checked: environment variables, the profile and target unless given on the command line (then args.target / args.profile are compared between the compile results), results of macros that query the warehouse during compilation, the version of dbt-bigquery and its behaviour flags, a dispatch configuration of the project. Of the arguments of the invocation only which, empty, full_refresh, defer, favor_state, introspect, sample, select, exclude, selector, vars, target and profile are examined.",
    "Macros: a macro of a package other than dbt / dbt_bigquery whose name, without a leading default__ / bigquery__, is the name (without such a prefix) of a built-in macro, or whose name starts with materialization_, is reported as a warning (except generate_schema_name, generate_alias_name, generate_database_name). Macro bodies are not read. That the statements which create and update the tables are the standard ones of dbt-bigquery is an outside premise of every later verification result, with or without such a warning; the built-in macros themselves are not compared with the released packages.",
    "Full refresh: for an incremental model whose full refresh is allowed, the query of an explicit full refresh is the compiled code of the compile result made with --full-refresh. A model declared never to be rebuilt (full_refresh: false) needs none; dbt still renders its body with the flag set when a run is given the flag; with --compiled-full-refresh one such rendering is compared (the state of the warehouse of that compile is not recorded), without it nothing is compared, and in both cases a warning names the model. Without --compiled-full-refresh the same holds for every table and view (flags.FULL_REFRESH reaches the body of every model): each gets the warning flag_dependence_not_checked. A model with full_refresh: true is outside the supported range. A full-refresh request read through a project macro, invocation_args_dict or a setting of dbt_project.yml was not examined.",
    "Hooks and operations (on-run-start, on-run-end, pre-hook and post-hook of other models) appear as nodes that are not supported nodes; their SQL is not analysed. They are not part of a table's closure unless declared as its dependency. That nothing outside the closure of a verified table (such a hook, another project, a manual change) writes the tables of the closure is an outside premise, not checked. Statements a macro executes while a model is rendered or run (run_query, statement) and dbt run-operation are in no list of nodes." ] ++
  (if inc.isNone then
    [ "NO INCREMENTAL COMPILE RESULT: --compiled-incremental was not given. " ++
      toString ((entries m "nodes").filter fun kv => kindOf kv.2 == .incremental).length ++
      " incremental model(s) are not read as incremental nodes (their incremental query was not read); a target whose closure contains one is unusable input: a required compile result is missing." ]
   else if fr.isNone then
    [ "NO FULL-REFRESH COMPILE RESULT: --compiled-full-refresh was not given. " ++
      toString ((entries m "nodes").filter fun kv =>
        kindOf kv.2 == .incremental && !neverRebuilt kv.2).length ++
      " incremental model(s) whose full refresh is allowed are not read as incremental nodes (the query of their explicit full refresh was not read); a target whose closure contains one is unusable input: a required compile result is missing." ]
   else []) ++
  (sameBranches m inc).map (fun n =>
    "Incremental model " ++ n ++ ": the creation and the incremental compile result have the same compiled code. Either the model has no branch, or the second compile result was not compiled in the incremental state; the artifacts cannot tell.") ++
  (sameRefresh m fr).map (fun n =>
    "Incremental model " ++ n ++ ": the compile result of the explicit full refresh has the same compiled code as the creation compile result (no branch on the full-refresh flag in what was compiled).") ++
  (if confirmedVersions.contains (version m) then [] else
    [ "VERSION NOT CONFIRMED: tool version " ++ version m ++ " is not the examined version (1.12.8). The compile results were read on the assumption that they have the same form and meaning; this was not checked." ])

/-- The reading of the compile results of dbt.

意味: dbt のコンパイル結果（作成の状態のものと、あれば増分の状態のもの、全件更新のもの）の
読み取り。ノード、ソース、実行先（`metadata.adapter_type`）、形式の版、dbt の版、使えない理由、
成果物全体について対応範囲の外にある理由、警告を作る。ノードとソースと設定は、作成の状態の
マニフェストから読む。増分の状態のものから読むのは、増分更新のモデルのコンパイル済みコードだけ、
全件更新のものから読むのは、ノードのコンパイル済みコードだけである。 -/
def read (c : Compiled) (i f : Option Compiled) : Reading :=
  let m := c.manifest.getD (.obj [])
  let inc := i.bind (·.manifest)
  let fr := f.bind (·.manifest)
  { extraction := ⟨.dbt, ("dbt", version m), ⟨nodes m inc fr, sources m⟩⟩
    warehouse := ((metadata m).getStr? "adapter_type").getD ""
    formatVersion := ((metadata m).getStr? "dbt_schema_version").getD ""
    versionConfirmed := confirmedVersions.contains (version m)
    malformed := malformed c i f
    unsupported := unsupported m
    info := (entries m "nodes").map (fun kv =>
        ⟨nameOf "alias" kv.2, kv.1, some (columnsOf kv.2)⟩) ++
      auxSections.flatMap fun sec => (entries m sec).map fun kv => ⟨idOf kv.2, kv.1, none⟩
    sameBranches := sameBranches m inc
    notes := notes m inc fr
    warnings := warnings m fr }

/-! ## What the rule guarantees -/

/-- 題名: dbt のモデルの読み取り時の種別が対応している種別なら、それはモデルが宣言する種別そのものである

補助定理: 読み取り結果での種別が対応している種別なら、それは要素が宣言する種別そのもので
ある（必要なコンパイル結果が無いときの増分更新のモデルは「その他」なので、当たらない）。

変数:
* `inc` — 増分の状態のマニフェスト（あれば）。例: 2 つ目の `manifest.json` の値
* `fr` — 全件更新のマニフェスト（あれば）。例: `--compiled-full-refresh` の `manifest.json` の値
* `e` — `nodes` の要素。例: モデル `orders_current` -/
theorem nodeKind_supported (inc fr : Option Json) (e : Json)
    (h : supportedNodeKind (nodeKind inc fr e) = true) : nodeKind inc fr e = kindOf e := by
  unfold nodeKind at h ⊢
  by_cases hc : (kindOf e == .incremental && inc.isNone) = true
  · simp [hc, supportedNodeKind] at h
  · by_cases hd : (kindOf e == .incremental && fr.isNone && !neverRebuilt e) = true
    · simp [hc, hd, supportedNodeKind] at h
    · simp [hc, hd]

/-- 題名: 増分の状態のコンパイル結果が無いとき、dbt の増分更新のモデルは、更新の宣言を持たない対応範囲外のノードとして読み取られる

**Without the compile result of the incremental state, an incremental model is never
read as a supported node.** It is carried as kind `other`, without a declaration of an
update, and is not a supported node. A target whose closure contains it is unusable input
(exit code 3: `Flowtract.Adapter.missing_result_unusable`), not unsupported.

**増分の状態のコンパイル結果が与えられていないとき、増分更新のモデルは、対応しているノードとして
読み取られることはない。** 種別は「その他」（増分の状態のコンパイル結果が与えられていない、という
名前）で、更新の宣言を持たず、対応しているノードでない理由が必ず付く。増分更新のノードにも、テーブルにも
ならない。作成のクエリを増分クエリとして使うこともない。こうしたノードを依存閉包に含む対象に
ついての判定は「入力が使えない」（終了コード 3）である（`Flowtract.Adapter.missing_result_unusable`。
必要なコンパイル結果の不足は入力の不備であり、対応していない機能ではない）。

変数:
* `map` — 識別名から名前への対応表。例: マニフェストから作った表
* `fr` — 全件更新のマニフェスト（あれば）。例: `--compiled-full-refresh` の `manifest.json` の値
* `e` — `nodes` の要素で、増分更新のモデルであるもの。例: モデル `orders_current` -/
theorem incremental_without_result_missing (map : List (String × String))
    (fr : Option Json) (e : Json) (h : kindOf e = .incremental) :
    (modelNode map none fr e).kind = .other noIncrementalResult ∧
      (modelNode map none fr e).incremental = none ∧
      (modelNode map none fr e).unsupported ≠ [] := by
  have hk : nodeKind none fr e = .other noIncrementalResult := by simp [nodeKind, h]
  refine ⟨hk, by simp [modelNode, hk], ?_⟩
  simp [RawNode.unsupported, modelNode, hk, supportedNodeKind]

/-- 題名: 全件更新のコンパイル結果が無いとき、作り直さないと宣言されていない dbt の増分更新のモデルは、増分の状態のものがあっても、更新の宣言を持たない対応範囲外のノードとして読み取られる

**Without the compile result of the explicit full refresh, an incremental model whose
full refresh is allowed is never read as a supported node.** The creation query is never
used in place of the query of the full refresh.

**全件更新のコンパイル結果が与えられていないとき、作り直さないと宣言されていない増分更新の
モデルは、対応しているノードとして読み取られることはない。** 増分の状態のコンパイル結果が与えられて
いても、種別は「その他」（全件更新のコンパイル結果が与えられていない、という名前）で、更新の宣言を
持たず、対応しているノードでない理由が必ず付く。作成のクエリを全件更新のクエリとして使うことはない。
こうしたノードを依存閉包に含む対象についての判定は「入力が使えない」（終了コード 3）である
（`Flowtract.Adapter.missing_result_unusable`）。

変数:
* `map` — 識別名から名前への対応表。例: マニフェストから作った表
* `inc` — 増分の状態のマニフェスト。例: 2 つ目の `manifest.json` の値
* `e` — `nodes` の要素で、増分更新のモデルであるもの。例: モデル `orders_current` -/
theorem incremental_without_refresh_missing (map : List (String × String)) (inc : Json)
    (e : Json) (h : kindOf e = .incremental) (hn : neverRebuilt e = false) :
    (modelNode map (some inc) none e).kind = .other noFullRefreshResult ∧
      (modelNode map (some inc) none e).incremental = none ∧
      (modelNode map (some inc) none e).unsupported ≠ [] := by
  have hk : nodeKind (some inc) none e = .other noFullRefreshResult := by
    simp [nodeKind, h, hn]
  refine ⟨hk, by simp [modelNode, hk], ?_⟩
  simp [RawNode.unsupported, modelNode, hk, supportedNodeKind]

/-- 題名: 全件更新のコンパイル結果との比較で本文が全件更新の指定に依存すると分かった dbt のモデルは、対応しているノードとして読み取られない

**A table or view whose compiled code changes under the full-refresh flag, and a model
declared never to be rebuilt whose compiled code under the flag is neither its creation
nor its incremental code, are never read as supported.**

**全件更新のコンパイル結果が与えられていて、全件更新の指定に依存するコード（`flagDependence`:
指定の有無でコードが変わるテーブル・ビュー、作り直さないと宣言されているのに指定のもとでの
コードが作成のクエリとも増分クエリとも違う増分更新のモデル）が見つかったモデルは、対応している
ノードとして読み取られることはない。** 全件更新のコンパイル結果が与えられていないときは、この
依存は見分けられない（信頼境界）。

変数:
* `map` — 識別名から名前への対応表。例: マニフェストから作った表
* `inc` — 増分の状態のマニフェスト（あれば）。例: 2 つ目の `manifest.json` の値
* `fr` — 全件更新のマニフェスト（あれば）。例: `--compiled-full-refresh` の `manifest.json` の値
* `e` — `nodes` の要素。例: 本文が `flags.FULL_REFRESH` を読むテーブルのモデル -/
theorem flag_dependent_unsupported (map : List (String × String)) (inc fr : Option Json)
    (e : Json) (h : flagDependence inc fr e ≠ []) : (modelNode map inc fr e).unsupported ≠ [] := by
  intro hnil
  simp only [RawNode.unsupported, List.append_eq_nil_iff] at hnil
  obtain ⟨⟨hkind, hdecl⟩, -⟩ := hnil
  have hs : supportedNodeKind (nodeKind inc fr e) = true := by
    cases hsk : supportedNodeKind (nodeKind inc fr e) with
    | true => rfl
    | false => simp [modelNode, hsk] at hkind
  simp only [modelNode, hs, ↓reduceIte, List.append_eq_nil_iff] at hdecl
  exact h hdecl.2

/-- 題名: dbt のマニフェストのどのモデルも、作成のクエリ・依存先・増分クエリ・全件更新のクエリ・更新の宣言を、それぞれのコンパイル結果に書かれたとおりに持つノードとして読み取られる

**Every node of the manifest is read, and what is read is what is written.** For each
entry of `nodes` of the creation compile result the reading has a node whose creation
query is the entry's `compiled_code`, whose declared dependencies are its
`depends_on.nodes`, and — if it is carried as an incremental node — whose incremental
query is the `compiled_code` of the same node in the compile result of the incremental
state, whose full-refresh query is the `compiled_code` of the same node in the compile
result of the explicit full refresh unless the model is declared never to be rebuilt (the
creation query is never used in the place of either), and whose update is what the mapping
rule gives for `incremental_strategy` and `unique_key`.

**作成の状態のマニフェストの `nodes` のどの要素についても、読み取り結果にノードがあり、その作成の
クエリは要素の `compiled_code` そのもの、宣言された依存先は `depends_on.nodes` を名前に直した
ものである。** 種別は、要素が増分更新のモデルでなければ、要素が宣言する種別そのものである。増分
更新のノードとして読み取られたなら、増分クエリは、増分の状態のコンパイル結果の同じノードの
`compiled_code` そのもの、全件更新のクエリは、作り直さないと宣言されたモデルでは「なし」、それ
以外では全件更新のコンパイル結果の同じノードの `compiled_code` そのもの（どちらも、作成のクエリで
代えることはない）、更新は、書かれた `incremental_strategy` と `unique_key` に対応づけの規則を
当てたもの、全件更新を許すかどうかは `full_refresh` から決めたものである。

変数:
* `c` — 作成の状態のコンパイル結果。例: `--compiled` で指定したディレクトリの内容
* `i` — 増分の状態のコンパイル結果（あれば）。例: `--compiled-incremental` で指定したディレクトリの内容
* `f` — 全件更新のコンパイル結果（あれば）。例: `--compiled-full-refresh` で指定したディレクトリの内容
* `m` — 作成の状態のマニフェスト。例: `manifest.json` の値
* `id` — ノードの識別名。例: `model.shop.orders_current`
* `e` — その要素。例: モデル `orders_current`
* `n` — 対応する、読み取ったノード。例: 読み取った `flowtract-fixture.mart.orders_current`
* `inc` — そのノードの増分更新の宣言。例: キー `order_id` の宣言 -/
theorem node_read (c : Compiled) (i f : Option Compiled) (m : Json) (hm : c.manifest = some m)
    (id : String) (e : Json) (he : (id, e) ∈ entries m "nodes") :
    ∃ n ∈ (read c i f).extraction.content.nodes,
      n.name = nameOf "alias" e ∧
      n.kind = nodeKind (i.bind (·.manifest)) (f.bind (·.manifest)) e ∧
      (kindOf e ≠ .incremental → n.kind = kindOf e) ∧
      n.compiledSql = e.getStr? "compiled_code" ∧ n.declaredDeps = depsOf (idMap m) e ∧
      (n.kind ≠ .incremental → n.incremental = none) ∧
      (n.kind = .incremental → ∃ inc, n.incremental = some inc ∧
        inc.query = incrementalCode (i.bind (·.manifest)) (idOf e) ∧
        inc.refresh = (if neverRebuilt e then none
          else incrementalCode (f.bind (·.manifest)) (idOf e)) ∧
        inc.strategy = (configOf e).getStr? "incremental_strategy" ∧
        inc.uniqueKey = DeclaredKey.ofJson ((configOf e).get? "unique_key") ∧
        inc.update = dbtUpdate inc.strategy inc.uniqueKey ∧
        inc.fullRefresh = dbtFullRefresh (((configOf e).get? "full_refresh").bind Json.bool?)) := by
  refine ⟨modelNode (idMap m) (i.bind (·.manifest)) (f.bind (·.manifest)) e, ?_, rfl, rfl,
    fun hne => ?_, rfl, rfl, fun hk => ?_, fun hk => ?_⟩
  · show _ ∈ nodes (c.manifest.getD (.obj [])) (i.bind (·.manifest)) (f.bind (·.manifest))
    rw [hm]
    exact List.mem_append_left _ (List.mem_map.2 ⟨(id, e), he, rfl⟩)
  · show nodeKind (i.bind (·.manifest)) (f.bind (·.manifest)) e = kindOf e
    simp [nodeKind, hne]
  · have hk' : nodeKind (i.bind (·.manifest)) (f.bind (·.manifest)) e ≠ .incremental := hk
    simp [modelNode, hk']
  · have hk' : nodeKind (i.bind (·.manifest)) (f.bind (·.manifest)) e = .incremental := hk
    exact ⟨incrementalOf (i.bind (·.manifest)) (f.bind (·.manifest)) e, by simp [modelNode, hk'],
      rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 題名: dbt のモデルの項目かその設定に、規則に無いキーか、既定値以外の値を持つ意味の無い機能のキーがあれば、そのモデルは対応範囲外の理由を持つ

**A model with a key the rules do not know, or with a feature that is used, in the
node or in its `config`, is never read as supported.**

**規則が知らないキーを持つモデル、または意味を定めていない機能が使われているモデルは、対応して
いるノードとして読み取られることはない。** ノードのキーについても、設定（`config`）のキーに
ついても同じである。

変数:
* `map` — 識別名から名前への対応表。例: マニフェストから作った表
* `inc` — 増分の状態のマニフェスト（あれば）。例: 2 つ目の `manifest.json` の値
* `fr` — 全件更新のマニフェスト（あれば）。例: `--compiled-full-refresh` の `manifest.json` の値
* `e` — `nodes` の要素。例: `pre-hook` を持つモデル
* `table` — 照らし合わせるキーの表（ノードのキーの表か、設定のキーの表）。例: 設定のキーの表
* `obj` — そのキーを持つオブジェクト（ノード自身か、その設定）。例: モデルの `config`
* `pre` — 報告でキーに付ける接頭辞（設定のキーなら `config.`）。例: `config.`
* `k` — そのキー。例: `pre-hook`
* `v` — その値。例: `["GRANT …"]`
* `f` — キーの表にある、そのキーの定義（あれば）。例: 既定値 `[]` の機能
* `defaults` — 機能が使われていないことを表す値の一覧。例: `[]` -/
theorem model_unknown_or_feature_unsupported (map : List (String × String))
    (inc fr : Option Json) (e : Json) (table : List Field) (obj : Json) (pre : String)
    (hobj : (table = nodeFields ∧ obj = e ∧ pre = "") ∨
      (table = configFields (kindOf e) ∧ obj = configOf e ∧ pre = "config."))
    (k : String) (v : Json) (hkv : (k, v) ∈ obj.fields)
    (h : findField table k = none ∨
      ∃ f defaults, findField table k = some f ∧ f.cls = .feature defaults ∧
        defaults.any v.same = false) :
    (modelNode map inc fr e).unsupported ≠ [] := by
  intro hnil
  simp only [RawNode.unsupported, List.append_eq_nil_iff] at hnil
  obtain ⟨⟨hkind, hdecl⟩, -⟩ := hnil
  have hs : supportedNodeKind (nodeKind inc fr e) = true := by
    cases hsk : supportedNodeKind (nodeKind inc fr e) with
    | true => rfl
    | false => simp [modelNode, hsk] at hkind
  have hk := nodeKind_supported inc fr e hs
  have hc : classify table pre obj = [] := by
    simp only [modelNode, hs, ↓reduceIte, List.append_eq_nil_iff] at hdecl
    rw [hk] at hdecl
    rcases hobj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hdecl.1.1.1.1
    · exact hdecl.1.1.1.2
  obtain ⟨f, hf, hdef⟩ := classify_nil _ _ _ hc k v hkv
  rcases h with hnone | ⟨f', defaults, hf', hcls, hany⟩
  · rw [hnone] at hf
    cases hf
  · rw [hf'] at hf
    cases hf
    rw [hdef defaults hcls] at hany
    cases hany

/-- 題名: dbt のモデルの入れ子の部分に対応範囲外のものがあれば、そのモデルは対応範囲外の理由を持つ

**A model with anything reported about the objects inside it is never read as
supported.**

**モデルの中のオブジェクト（`depends_on`、`columns` の各列の記述）について、対応範囲の外にある
理由が一つでも挙がるモデルは、対応しているノードとして読み取られることはない。**

変数:
* `map` — 識別名から名前への対応表。例: マニフェストから作った表
* `inc` — 増分の状態のマニフェスト（あれば）。例: 2 つ目の `manifest.json` の値
* `fr` — 全件更新のマニフェスト（あれば）。例: `--compiled-full-refresh` の `manifest.json` の値
* `e` — `nodes` の要素。例: 列の記述に制約（`constraints`）を持つモデル -/
theorem model_nested_unsupported (map : List (String × String)) (inc fr : Option Json)
    (e : Json) (h : nestedUnsupported e ≠ []) : (modelNode map inc fr e).unsupported ≠ [] := by
  intro hnil
  simp only [RawNode.unsupported, List.append_eq_nil_iff] at hnil
  obtain ⟨⟨hkind, hdecl⟩, -⟩ := hnil
  have hs : supportedNodeKind (nodeKind inc fr e) = true := by
    cases hsk : supportedNodeKind (nodeKind inc fr e) with
    | true => rfl
    | false => simp [modelNode, hsk] at hkind
  simp only [modelNode, hs, ↓reduceIte, List.append_eq_nil_iff] at hdecl
  exact h hdecl.1.2

/-- 題名: 組み込み以外のマクロで、名前から見て組み込みのマクロに取って代わりうるものがあれば、読み取りの警告にそのマクロが挙がる

**A macro of another package that can replace a built-in macro is always reported as a
warning, with its identifier.** It does not put the artifact outside the supported range.

**組み込み以外のパッケージのマクロで、組み込みのマクロに取って代わりうるもの（`replacesBuiltin`）が
マニフェストにあれば、読み取りの警告に、そのマクロの識別名を対象とする警告
（`macro_may_replace_builtin`）が必ずある。** 警告は、成果物を対応範囲の外にしない。この定理が
述べるのは「規則に当たるマクロは必ず警告として報告される」ことだけである。規則に当たらない
マクロが更新の文を変えないこと、警告の無い成果物で更新の処理が標準のものであることは述べて
いない（更新の処理が標準のものであることは、外部で確認する前提）。

変数:
* `c` — 作成の状態のコンパイル結果。例: `--compiled` で指定したディレクトリの内容
* `i` — 増分の状態のコンパイル結果（あれば）。例: `--compiled-incremental` で指定したディレクトリの内容
* `f` — 全件更新のコンパイル結果（あれば）。例: `--compiled-full-refresh` で指定したディレクトリの内容
* `m` — 作成の状態のマニフェスト。例: `manifest.json` の値
* `kv` — `macros` の要素（識別名と値）。例: `macro.shop.bigquery__get_merge_sql`
* `w` — その警告。例: 対象が `macro.shop.bigquery__get_merge_sql` の警告 -/
theorem macro_replacement_warned (c : Compiled) (i f : Option Compiled) (m : Json)
    (hm : c.manifest = some m) (kv : String × Json) (hkv : kv ∈ entries m "macros")
    (hb : isBuiltinMacro kv.2 = false)
    (hr : replacesBuiltin (builtinBases m) (kv.2.getStr? "name") = true) :
    ∃ w ∈ (read c i f).warnings, w.code = "macro_may_replace_builtin" ∧ w.subject = kv.1 := by
  have hw : ∃ w ∈ macroWarnings m, w.code = "macro_may_replace_builtin" ∧ w.subject = kv.1 :=
    ⟨_, List.mem_map.2 ⟨kv, List.mem_filter.2 ⟨hkv, by simp [hb, hr]⟩, rfl⟩, rfl, rfl⟩
  obtain ⟨w, hw, hcode, hsubject⟩ := hw
  refine ⟨w, ?_, hcode, hsubject⟩
  show _ ∈ warnings (c.manifest.getD (.obj [])) (f.bind (·.manifest))
  rw [hm]
  exact List.mem_append_left _ (List.mem_append_right _ hw)

/-- 題名: 全件更新のコンパイル結果が無いときのテーブル・ビューのモデルと、作り直さないと宣言された増分更新のモデルには、本文が全件更新の指定に依存しうることの警告が必ず付く

**Every model whose SQL may depend on the full-refresh request of a run, without the
model having a place for it, is named in a warning.**

**本文が実行時の全件更新の指定に依存しても形式モデルがそれを表せないモデルは、必ず警告に挙がる。**
全件更新のコンパイル結果が与えられていなければ、テーブル・ビューのモデルと、作り直さないと宣言
された増分更新のモデルのどれにも、警告がある（何も比べていない）。与えられていても、作り直さないと
宣言された増分更新のモデルには、警告がある（指定つきの展開の一つとだけ比べた）。警告は、その依存が
無いことを確かめたという意味ではなく、外部で確認する事項として挙げるものである。

変数:
* `c` — 作成の状態のコンパイル結果。例: `target` ディレクトリを読んだもの
* `i` — 増分の状態のコンパイル結果（あれば）。例: 2 つ目の `target` ディレクトリ
* `f` — 全件更新のコンパイル結果（あれば）。例: 与えられていない
* `m` — 作成の状態のマニフェスト。例: `manifest.json` の値
* `kv` — `nodes` の要素（識別名と値）。例: テーブルのモデル `model.shop.customer_revenue`
* `w` — その警告。例: 対象が `flowtract-fixture.mart.customer_revenue` の警告 -/
theorem flag_dependence_warned (c : Compiled) (i f : Option Compiled) (m : Json)
    (hm : c.manifest = some m) (kv : String × Json) (hkv : kv ∈ entries m "nodes")
    (h : (isTableOrView kv.2 = true ∧ f.bind (·.manifest) = none) ∨
      (isIncrementalModel kv.2 && neverRebuilt kv.2) = true) :
    ∃ w ∈ (read c i f).warnings, w.subject = nameOf "alias" kv.2 ∧
      (w.code = "flag_dependence_not_checked" ∨ w.code = "flag_dependence_one_rendering") := by
  have hw : ∃ w ∈ flagWarnings m (f.bind (·.manifest)), w.subject = nameOf "alias" kv.2 ∧
      (w.code = "flag_dependence_not_checked" ∨ w.code = "flag_dependence_one_rendering") := by
    unfold flagWarnings
    cases hf : f.bind (·.manifest) with
    | none =>
      by_cases ht : isTableOrView kv.2 = true
      · exact ⟨_, List.mem_filterMap.2 ⟨kv, hkv, by simp only [Option.isNone_none, ↓reduceIte, ht]; rfl⟩,
          rfl, Or.inl rfl⟩
      · have hn : (isIncrementalModel kv.2 && neverRebuilt kv.2) = true := by
          rcases h with ⟨h1, -⟩ | h2
          · exact absurd h1 ht
          · exact h2
        exact ⟨_, List.mem_filterMap.2 ⟨kv, hkv, by simp only [Option.isNone_none, ↓reduceIte, ht, hn]; rfl⟩,
          rfl, Or.inl rfl⟩
    | some fm =>
      have hn : (isIncrementalModel kv.2 && neverRebuilt kv.2) = true := by
        rcases h with ⟨-, h1⟩ | h2
        · rw [hf] at h1; cases h1
        · exact h2
      exact ⟨_, List.mem_filterMap.2 ⟨kv, hkv, by simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hn]; rfl⟩,
        rfl, Or.inr rfl⟩
  obtain ⟨w, hw, hsubject, hcode⟩ := hw
  refine ⟨w, ?_, hsubject, hcode⟩
  show _ ∈ warnings (c.manifest.getD (.obj [])) (f.bind (·.manifest))
  rw [hm]
  exact List.mem_append_right _ hw

/-- 題名: dbt のマニフェストの補助の節の要素は名前と依存先を保った対応範囲外のノードとして、ソースは宣言されたソースとして、どれも読み取られる

**Every entry of the other sections and every source of the manifest is read.**
Together with `node_read`: no entry of the sections the rules read is dropped.

**作成の状態のマニフェストの補助の節（`exposures`、`unit_tests` など）のどの要素についても、
読み取り結果に、その識別名と宣言された依存先を持つノードがあり（種別は「その他」で、対応している
ノードになることはない）、`sources` のどの要素の名前も、宣言されたソースにある。** `node_read` と
合わせて、規則が読む節のどの要素も落とさない。これら以外の節（規則が知らない最上位のキー）がある
マニフェストは、成果物の全体が対応範囲の外になる。

変数:
* `c` — 作成の状態のコンパイル結果。例: `--compiled` で指定したディレクトリの内容
* `i` — 増分の状態のコンパイル結果（あれば）。例: `--compiled-incremental` で指定したディレクトリの内容
* `f` — 全件更新のコンパイル結果（あれば）。例: `--compiled-full-refresh` で指定したディレクトリの内容
* `m` — 作成の状態のマニフェスト。例: `manifest.json` の値
* `sec` — 補助の節の名前。例: `unit_tests`
* `kv` — 節の要素（識別名と値）。例: 単体テスト一つ
* `n` — 対応する、読み取ったノード。例: 種別「その他（unit_tests）」のノード -/
theorem entries_read (c : Compiled) (i f : Option Compiled) (m : Json)
    (hm : c.manifest = some m) :
    (∀ sec ∈ auxSections, ∀ kv ∈ entries m sec, ∃ n ∈ (read c i f).extraction.content.nodes,
      n.name = idOf kv.2 ∧ n.kind = .other sec ∧ n.declaredDeps = depsOf (idMap m) kv.2) ∧
    ∀ kv ∈ entries m "sources",
      nameOf "identifier" kv.2 ∈ (read c i f).extraction.content.sources := by
  refine ⟨fun sec hsec kv hkv => ⟨auxNode (idMap m) sec kv.2, ?_, rfl, rfl, rfl⟩,
    fun kv hkv => ?_⟩
  · show _ ∈ nodes (c.manifest.getD (.obj [])) (i.bind (·.manifest)) (f.bind (·.manifest))
    rw [hm]
    exact List.mem_append_right _
      (List.mem_flatMap.2 ⟨sec, hsec, List.mem_map.2 ⟨kv, hkv, rfl⟩⟩)
  · show _ ∈ sources (c.manifest.getD (.obj []))
    rw [hm]
    exact List.mem_map.2 ⟨kv, hkv, rfl⟩

/-- 題名: dbt の実行記録が --empty を偽と記録していない・compile の実行でない・マニフェストと別の実行のもの・確かめる引数に受け付けない値を持つ、のいずれかなら、その検査は欠陥を挙げる

補助定理: `--empty` を付けた・`compile` 以外のコマンドの・マニフェストと別の実行の・`argTable` の
引数が受け付ける値でない `run_results.json` では、`run_results.json` の検査が必ず欠陥を挙げる
（`run_unusable` の証明に使う）。

変数:
* `label` — 報告に書く呼び名。例: `--compiled`
* `wantFlag` — 全件更新のコンパイル結果として確かめるかどうか。例: 偽
* `m` — マニフェスト。例: `manifest.json` の値
* `rr` — `run_results.json` の値。例: `args.empty` が `true` のもの
* `k` — `argTable` にある引数の名前。例: `defer`
* `ok` — その引数の、受け付ける値の一覧。例: `null`、`false`
* `v` — 書かれている値。例: `true` -/
theorem runProblems_ne_nil (label : String) (wantFlag : Bool) (m rr : Json)
    (h : (runArgs rr).get? "empty" ≠ some (.bool false) ∨
      (runArgs rr).getStr? "which" ≠ some "compile" ∨
      ((rr.get? "metadata").bind (·.getStr? "invocation_id")) ≠
        (metadata m).getStr? "invocation_id" ∨
      ∃ k ok v, (k, ok) ∈ argTable ∧ (runArgs rr).get? k = some v ∧ ok.any v.same = false) :
    runProblems label wantFlag m rr ≠ [] := by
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

/-- 題名: 与えられた dbt コンパイル結果のどれかが、--empty を偽と記録していない・compile の実行でない・別の実行の記録を持つ・SQL を変えうる引数を持つ、のいずれかなら、読み取りは使えないとされる

**A compile result made with `--empty`, by another command than `compile`, whose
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
* `f` — 全件更新のコンパイル結果（あれば）。例: `--compiled-full-refresh` で指定したディレクトリの内容
* `x` — そのうちのどれか。例: 増分の状態のコンパイル結果
* `m` — `x` のマニフェスト。例: `manifest.json` の値
* `rr` — `x` の `run_results.json` の値。例: `args.empty` が `true` のもの
* `k` — `argTable` にある引数の名前。例: `defer`
* `ok` — その引数の、受け付ける値の一覧。例: `null`、`false`
* `v` — 書かれている値。例: `true` -/
theorem run_unusable (c : Compiled) (i f : Option Compiled) (x : Compiled) (m rr : Json)
    (hx : x = c ∨ i = some x ∨ f = some x)
    (hm : x.manifest = some m) (hr : x.runResults = some rr)
    (h : (runArgs rr).get? "empty" ≠ some (.bool false) ∨
      (runArgs rr).getStr? "which" ≠ some "compile" ∨
      ((rr.get? "metadata").bind (·.getStr? "invocation_id")) ≠
        (metadata m).getStr? "invocation_id" ∨
      ∃ k ok v, (k, ok) ∈ argTable ∧ (runArgs rr).get? k = some v ∧ ok.any v.same = false) :
    (read c i f).malformed ≠ [] := by
  show malformed c i f ≠ []
  intro hnil
  rcases hx with rfl | rfl | rfl
  · simp only [malformed, compiledProblems, hm, hr, List.append_eq_nil_iff] at hnil
    exact runProblems_ne_nil x.label false m rr h hnil.1.1.2.1.2
  · simp only [malformed, List.append_eq_nil_iff] at hnil
    have hs := hnil.1.2
    simp only [secondProblems, compiledProblems, hm, hr, List.append_eq_nil_iff] at hs
    exact runProblems_ne_nil x.label false m rr h hs.1.2.2.1.2
  · simp only [malformed, List.append_eq_nil_iff] at hnil
    have hs := hnil.2.1.1
    simp only [secondProblems, compiledProblems, hm, hr, List.append_eq_nil_iff] at hs
    exact runProblems_ne_nil x.label true m rr h hs.1.2.2.1.2

/-- 題名: 全件更新のコンパイル結果として確かめる実行記録に、全件更新の指定が真と記録されていなければ、検査は欠陥を挙げる

補助定理: 全件更新のコンパイル結果として確かめるとき、`args.full_refresh` が `true` でない
`run_results.json` では、検査が必ず欠陥を挙げる（`wrong_role_unusable` の証明に使う）。

変数:
* `label` — 報告に書く呼び名。例: `--compiled-full-refresh`
* `m` — マニフェスト。例: `manifest.json` の値
* `rr` — `run_results.json` の値。例: `args.full_refresh` を持たないもの -/
theorem runProblems_flag (label : String) (m rr : Json)
    (h : (runArgs rr).get? "full_refresh" ≠ some (.bool true)) :
    runProblems label true m rr ≠ [] := by
  intro hnil
  simp only [runProblems, List.append_eq_nil_iff, ↓reduceIte] at hnil
  obtain ⟨⟨⟨-, hfl⟩, -⟩, -⟩ := hnil
  cases hfl

/-- 題名: 全件更新のもの以外として確かめる実行記録に、全件更新の指定が真と記録されていれば、検査は欠陥を挙げる

補助定理: 作成の状態・増分の状態のコンパイル結果として確かめるとき、`args.full_refresh` が
`true` の `run_results.json` では、検査が必ず欠陥を挙げる（`wrong_role_unusable` の証明に使う）。

変数:
* `label` — 報告に書く呼び名。例: `--compiled`
* `m` — マニフェスト。例: `manifest.json` の値
* `rr` — `run_results.json` の値。例: `args.full_refresh` が `true` のもの -/
theorem runProblems_noflag (label : String) (m rr : Json)
    (h : (runArgs rr).get? "full_refresh" = some (.bool true)) :
    runProblems label false m rr ≠ [] := by
  intro hnil
  simp only [runProblems, List.append_eq_nil_iff, Bool.false_eq_true, ↓reduceIte] at hnil
  obtain ⟨⟨⟨-, hfl⟩, -⟩, -⟩ := hnil
  rw [h] at hfl
  cases hfl

/-- 題名: 同じ dbt コンパイル結果を 2 つの役割で渡した読み取りと、全件更新の指定の記録が役割に合わないコンパイル結果を含む読み取りは、使えないとされる

**The same compile result given in two roles makes the reading unusable**, and so does
a compile result whose recorded full-refresh flag does not fit its role.

**同じコンパイル結果を 2 つの役割で渡した読み取り、全件更新の指定の記録が役割に合わない
コンパイル結果を含む読み取りは、「使えない」とされる。** すなわち、(1) 作成の状態のものと増分の
状態のもの、作成の状態のものと全件更新のもの、または増分の状態のものと全件更新のものの
マニフェストの `metadata.invocation_id` が同じとき。(2) 全件更新のものとして渡したコンパイル結果の `run_results.json` の `args.full_refresh` が
`true` でないとき。(3) 作成の状態のもの、または増分の状態のものとして渡したコンパイル結果の
`args.full_refresh` が `true` のとき。作成のクエリが増分クエリや全件更新のクエリとして読まれること、全件更新の指定なしの
コンパイル結果が全件更新のクエリとして読まれることはない。作成の状態と増分の状態を取り違えて
渡した場合（どちらも指定なしの別々の実行）は、成果物からは見分けられない（信頼境界）。

変数:
* `c` — 作成の状態として渡したコンパイル結果。例: `--compiled` で指定したディレクトリの内容
* `i` — 増分の状態として渡したコンパイル結果（あれば）。例: `--compiled-incremental` のもの
* `f` — 全件更新のものとして渡したコンパイル結果（あれば）。例: `--compiled-full-refresh` のもの
* `ic` — 増分の状態として渡したコンパイル結果。例: `c` と同じディレクトリの内容
* `fc` — 全件更新のものとして渡したコンパイル結果。例: 指定なしでコンパイルしたもの
* `cm` — `c` のマニフェスト。例: `manifest.json` の値
* `xm`、`ym` — ほかの役割のマニフェスト。例: 同じ `manifest.json` の値
* `id` — 2 つに共通の実行の識別子。例: `10f0f7e4-…`
* `rr` — `run_results.json` の値。例: `args.full_refresh` を持たないもの -/
theorem wrong_role_unusable (c : Compiled) (i f : Option Compiled) (cm : Json)
    (hc : c.manifest = some cm) :
    (∀ ic xm id, i = some ic → ic.manifest = some xm →
      (metadata cm).getStr? "invocation_id" = some id →
      (metadata xm).getStr? "invocation_id" = some id → (read c i f).malformed ≠ []) ∧
    (∀ fc xm id, f = some fc → fc.manifest = some xm →
      (metadata cm).getStr? "invocation_id" = some id →
      (metadata xm).getStr? "invocation_id" = some id → (read c i f).malformed ≠ []) ∧
    (∀ fc xm rr, f = some fc → fc.manifest = some xm → fc.runResults = some rr →
      (runArgs rr).get? "full_refresh" ≠ some (.bool true) → (read c i f).malformed ≠ []) ∧
    (∀ rr, c.runResults = some rr → (runArgs rr).get? "full_refresh" = some (.bool true) →
      (read c i f).malformed ≠ []) ∧
    (∀ ic xm rr, i = some ic → ic.manifest = some xm → ic.runResults = some rr →
      (runArgs rr).get? "full_refresh" = some (.bool true) → (read c i f).malformed ≠ []) ∧
    (∀ ic fc xm ym id, i = some ic → f = some fc → ic.manifest = some xm →
      fc.manifest = some ym → (metadata xm).getStr? "invocation_id" = some id →
      (metadata ym).getStr? "invocation_id" = some id → (read c i f).malformed ≠ []) := by
  refine ⟨fun ic xm id hi hx h1 h2 => ?_, fun fc xm id hf hx h1 h2 => ?_,
    fun fc xm rr hf hx hr hflag => ?_, fun rr hr hflag => ?_,
    fun ic xm rr hi hx hr hflag => ?_, fun ic fc xm ym id hi hf hx hy h1 h2 => ?_⟩
  · subst hi
    show malformed c (some ic) f ≠ []
    intro hnil
    simp only [malformed, secondProblems, hc, hx, invocationProblems, h1, h2, ↓reduceIte,
      List.append_eq_nil_iff] at hnil
    exact absurd hnil.1.2.1.1 (by simp)
  · subst hf
    show malformed c i (some fc) ≠ []
    intro hnil
    simp only [malformed, secondProblems, hc, hx, invocationProblems, h1, h2, ↓reduceIte,
      List.append_eq_nil_iff] at hnil
    exact absurd hnil.2.1.1.1 (by simp)
  · subst hf
    show malformed c i (some fc) ≠ []
    intro hnil
    simp only [malformed, List.append_eq_nil_iff] at hnil
    have hsec := hnil.2.1.1
    simp only [secondProblems, compiledProblems, hx, hr, List.append_eq_nil_iff] at hsec
    exact runProblems_flag fc.label xm rr hflag hsec.1.2.2.1.2
  · show malformed c i f ≠ []
    intro hnil
    simp only [malformed, compiledProblems, hc, hr, List.append_eq_nil_iff] at hnil
    exact runProblems_noflag c.label cm rr hflag hnil.1.1.2.1.2
  · subst hi
    show malformed c (some ic) f ≠ []
    intro hnil
    simp only [malformed, List.append_eq_nil_iff] at hnil
    have hs := hnil.1.2
    simp only [secondProblems, compiledProblems, hx, hr, List.append_eq_nil_iff] at hs
    exact runProblems_noflag ic.label xm rr hflag hs.1.2.2.1.2
  · subst hi
    subst hf
    show malformed c (some ic) (some fc) ≠ []
    intro hnil
    simp only [malformed, List.append_eq_nil_iff] at hnil
    have hs := hnil.2.1.2
    simp [hx, hy, invocationProblems, h1, h2] at hs

/-- 題名: 調べた版でない dbt の成果物の読み取りは、版を確認したとは報告されず、版が未確認であることの警告が必ず付き、版を来歴として残す

**作成の状態のマニフェストの `dbt_version` が、調べた版でないとき、読み取りには、版が確認されていない
ことの警告（`version_not_confirmed`）が必ずあり、「版を確認した」とは報告されない。** 版は、書かれた
まま、成果物を書いたツールの版として読み取り結果に残る。

変数:
* `c` — 作成の状態のコンパイル結果。例: `--compiled` で指定したディレクトリの内容
* `i`、`f` — 増分の状態のもの、全件更新のもの（あれば）。例: 無し
* `m` — `c` のマニフェスト。例: `metadata.dbt_version` が `1.13.0` のもの
* `w` — その警告。例: 対象が `dbt 1.13.0` の警告 -/
theorem unconfirmed_version_warned (c : Compiled) (i f : Option Compiled) (m : Json)
    (hm : c.manifest = some m) (h : confirmedVersions.contains (version m) = false) :
    (read c i f).versionConfirmed = false ∧
      (read c i f).extraction.producer = ("dbt", version m) ∧
      ∃ w ∈ (read c i f).warnings, w.code = "version_not_confirmed" := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [read, hm, Option.getD_some, h]
  · simp only [read, hm, Option.getD_some]
  · simp only [read, hm, Option.getD_some, warnings, h]
    exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton.2 rfl)), rfl⟩

/-- 意味: モデルの中の、規則がキーを調べるオブジェクトの一覧（キーの表と値の組）。`depends_on` と、
`columns` の各列の記述。

例: 2 つの列の記述を持つモデルでは、`depends_on` と合わせて 3 つ。 -/
def nestedObjects (e : Json) : List (List Field × Json) :=
  (e.get? "depends_on").toList.map (dependsOnFields, ·) ++
  ((e.get? "columns").map Json.fields |>.getD []).map fun kv => (columnFields, kv.2)

/-- 題名: dbt のモデルの中のどのオブジェクトに、知らないキーか使われている機能のキーがあっても、そのノードは対応範囲外の理由を持つ

**モデルの `depends_on` か、`columns` のどれかの列の記述に、規則が知らないキーか、既定値以外の値を
持つ機能のキーがあれば、そのモデルは、対応しているノードとして読み取られない。** オブジェクトでない
値も同じである。

変数:
* `map` — 識別名から名前への対応表。例: マニフェストから作った表
* `inc` — 増分の状態のマニフェスト（あれば）。例: 2 つ目の `manifest.json` の値
* `fr` — 全件更新のマニフェスト（あれば）。例: `--compiled-full-refresh` の `manifest.json` の値
* `e` — `nodes` の要素。例: 列 `order_id` に `constraints` を書いたモデル
* `table` — その中のオブジェクトのキーの表。例: 列の記述のキーの表
* `v` — その中のオブジェクト。例: `{"name": "order_id", "constraints": […]}` -/
theorem model_nested_key_unsupported (map : List (String × String)) (inc fr : Option Json)
    (e : Json) (table : List Field) (v : Json) (hv : (table, v) ∈ nestedObjects e)
    (h : Unaccepted table v) : (modelNode map inc fr e).unsupported ≠ [] := by
  apply model_nested_unsupported
  intro hnil
  simp only [nestedUnsupported, List.append_eq_nil_iff] at hnil
  obtain ⟨h1, h2⟩ := hnil
  simp only [nestedObjects, List.mem_append, List.mem_map, Prod.mk.injEq] at hv
  rcases hv with ⟨w, hw, rfl, rfl⟩ | ⟨kv, hkv, rfl, rfl⟩
  · cases hg : e.get? "depends_on" with
    | none => simp [hg] at hw
    | some d =>
      have : w = d := by simpa [hg] using hw
      subst this
      exact classifyObject_unaccepted _ _ w h (by simpa [classifyAt, hg] using h1)
  · cases hg : e.get? "columns" with
    | none => simp [hg] at hkv
    | some d =>
      cases d with
      | obj fs =>
        have hkv' : kv ∈ fs := by simpa [hg, Json.fields] using hkv
        simp only [classifyValues, hg, List.flatMap_eq_nil_iff] at h2
        exact classifyObject_unaccepted _ _ kv.2 h (h2 kv hkv')
      | _ => simp [hg, Json.fields] at hkv

end Flowtract.Adapter.Dbt
