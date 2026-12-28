import Std.Data.HashMap
import Std.Data.HashSet
import Flowtract.Adapter.Option
import Flowtract.Adapter.Once
import Flowtract.Adapter.Makers
import Flowtract.GoogleSql.Roles
import Flowtract.LetterCase
import Flowtract.Adapter.Refused
import Flowtract.Studied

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
determines — the compiled code and its path, the CTEs of ephemeral models in it, `sql_header`
and `depends_on.macros`, the list of the macros that rendering called (`pairProblems`,
`withoutRendering`). A creation and an incremental result given the wrong way round cannot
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
  depends on the flag as well and is outside the supported range (the same definition), and
  so is one whose code differs between the creation and the incremental result: its text
  changes from compile to compile (`changed_rendering_unsupported`). The same holds of a table, a
  view or an incremental model whose settings differ between the results (`changed_config_unsupported`).
  Without a third result nothing is compared and every table (also one that a program makes) and view gets the warning
  `flag_dependence_not_checked` (`flagWarnings`, `flag_dependence_warned`); a third
  result is not required for a target whose closure has only tables and views
  (implementer's judgement, not approved).
* `full_refresh: true` (rebuilt at every run, the incremental query never runs) is read as
  a table (`kindOf`) if the strategy is none, `merge` or `insert_overwrite` (`alwaysRebuilt`):
  `microbatch` runs one job per time span whatever this setting says. The code in the
  incremental state must be the one of the creation state (`flagDependence`). Implementer's
  judgement, not approved.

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
information, every node outside the target's closure that is not a supported node, and the SQL
the supported ones run beside their query (`Flowtract.Adapter.outsideUnanalysed`). The `on-run-start` / `on-run-end` hooks of a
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
* **Kinds.** A model written in SQL and materialized as `table`, `view`, `materialized_view` or `incremental`
  has that kind. Everything else is carried as kind `other` with its resource type (and
  for a model its materialization and language) as written, with its name and
  dependencies, so that nothing a table depends on is dropped; it is never supported.
  A snapshot whose settings are all read (`snapshotOf`) is carried as an incremental node that is
  never rebuilt: its creation wraps the query, its update is two jobs (`SnapshotUpdate`). It
  needs one compile result only; the others, if given, must have the same code. One that
  cannot be read keeps the kind `other` and names the reason.
* **Seeds.** A seed has no SQL: dbt loads its rows from a CSV file. It is no node but an external input
  (`sources`, `isSeed`), with a fact to confirm about the load that is always listed (`seedPremise`). Its
  settings are classified like those of a model; one that is not supported, hooks among them, is a reason
  of every model that reads the seed (`problemsOfSeed`).
* **Dependencies** are `depends_on.nodes`, mapped from `unique_id` to the names above. dbt
  computes this list once, with the creation branch: it is complete for `ref()`, can miss
  a `source()` used only in the incremental branch, and never contains the model's own
  table. The sources that the code of an incremental model names are therefore added
  (`namedSources`). The references of the SQL are checked against the dependencies when the
  SQL is analysed.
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
  invocation, or that differ in anything but the times, the invocation and what a rendering
  determines (a difference of the compiled code is judged per node, `flagDependence`)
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
materialization is read as a table a program makes, `isProgramTable`, and needs an external contract), and what the reading determines to disagree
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

/-- 意味: dbt が、版の付かない名前のビューをもう一つ書くときに、外で確認する事実。 -/
def pointerPremise : String :=
  "The additional view that dbt writes under the name without the version is none of the tables of the verified closure. If the model sets grant_access_to, the account may change the access list of that dataset for this view."

/-- What dbt sends for `grants` besides GRANT, and what a failure leaves. GRANT itself: `grantPremises`.

意味: 権限の設定のために dbt が送る REVOKE と、失敗したときに残るものについて、外で確認する事実。 -/
def revokePremise : String :=
  "The account that runs the pipeline may change the rights on the table or view. dbt can also take away every right on it that the setting does not name, also one that a hook gave: no hook after that, no later model and no reader needs one of these. A failure happens after the table is written; what dbt sends after it, hooks among them, and the models that read the table are then skipped."

/-- 意味: 関数の説明を書き込む設定について、外で確認する事実。 -/
def functionDocsPremise : String :=
  "dbt can write the descriptions to the function after it made it. That BigQuery accepts this for a function was not confirmed."

/-- The dbt-core versions whose artifacts were examined when the rules were written.

意味: 読み取りの規則を作るときに、実際の成果物を調べた dbt-core の版の一覧。これ以外の版は
「互換性を仮定しているが、確認していない」と報告する。 -/
def confirmedVersions : List String := [Studied.Product.dbtCore.version]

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

/-- 意味: 名前の部分が、そのままつなげる文字列で（`partOk`）、`'` の間にも `"` の間にも 1 つの文字列として書けること。 -/
def leafOk (s : String) : Bool := partOk s && quotedOnce '\'' s && quotedOnce '"' s

/-- 意味: 要素の `relation_name` が、3 つの部分から作った書き方とちょうど一致し、どの部分も
そのままつなげる文字列であること。dbt は、マテリアライズドビューを更新する文では `'` の間に、権限を調べる問い合わせでは `"` の間にも名前を書くので、
どちらの引用符も終わらせないこと。ソースのテーブル名（`identifier`）は、ワイルドカード（`events_*`）でもよい。 -/
def relationOk (leaf : String) (e : Json) : Bool :=
  match relationParts leaf e with
  | some p => e.getStr? "relation_name" == some (quotedRelation p) &&
      leafOk p.1 && leafOk p.2.1 && (leafOk p.2.2 || (leaf == "identifier" && readPartOk p.2.2 && quotedOnce '\'' p.2.2 && quotedOnce '"' p.2.2))
  | none => false

/-- A source that names a metadata view. dbt has three fields for a name of four parts, so one of them holds a dot
(`schema: raw.INFORMATION_SCHEMA`), and the project can switch the quotes of each part off.

意味: ソースの要素が、BigQuery のメタデータのビュー（`Schema.metadataNameOk`）を指し、`relation_name` が、逆引用符を除けば、3 つの部分をつないだ
名前と同じであること。部分の中の `.` は、このときだけ受け付ける。つないだ名前が、ほかのテーブルの名前と同じになることは無いからである。

例: `schema` が `raw.INFORMATION_SCHEMA`、`identifier` が `TABLES` のソース。 -/
def metadataSourceOk (e : Json) : Bool :=
  match relationParts "identifier" e, e.getStr? "relation_name" with
  | some p, some r =>
    let name := qualified p.1 p.2.1 p.2.2
    Flowtract.Schema.metadataNameOk name && r.toList.filter (· != '`') == name.toList
  | _, _ => false

/-- The name of an entry: its relation if it has one, else its `unique_id`.

意味: 要素の名前。関係を持つ（`relation_name` が文字列で、3 つの部分が決まる）なら
`データベース.スキーマ.テーブル名`、持たなければ `unique_id`。 -/
def nameOf (leaf : String) (e : Json) : String :=
  match e.getStr? "relation_name", relationParts leaf e with
  | some _, some p => qualified p.1 p.2.1 p.2.2
  | _, _ => idOf e

/-- 題名: 受け付ける `relation_name` は、点でつないだ、データベース、スキーマ、テーブルの 3 つの名前だけからなり、そのどれもが、読み取った名前の部分そのものを表す

変数:
* `leaf` — テーブルの名前を持つキー。`alias` か、ソースでは `identifier`
* `e` — モデル、シード、スナップショット、関数、ソースの要素 -/
theorem relation_denotes {leaf : String} {e : Json} (h : relationOk leaf e = true) :
    ∃ d s n r, relationParts leaf e = some (d, s, n) ∧ e.getStr? "relation_name" = some r ∧ r = quotedRelation (d, s, n) ∧ nameOf leaf e = qualified d s n ∧
      (partOk d = true ∧ partOk s = true ∧ readPartOk n = true) ∧ (GoogleSql.Lex.lex r.toList).map (·.denotes?) = [some d, none, some s, none, some n] := by
  unfold relationOk at h
  split at h
  · rename_i p hp
    obtain ⟨d, s, n⟩ := p
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, leafOk] at h
    obtain ⟨⟨⟨hr, hd⟩, hs⟩, hn⟩ := h
    have pn : readPartOk n = true := by
      rcases hn with hn | hn
      · simp [readPartOk, hn.1.1]
      · exact hn.1.1.2
    refine ⟨d, s, n, _, hp, hr, rfl, by simp [nameOf, hr, hp], ⟨hd.1.1, hs.1.1, pn⟩, ?_⟩
    have cd := fun c hc => (partOk_chars hd.1.1 c hc).1
    have cs := fun c hc => (partOk_chars hs.1.1 c hc).1
    have cn := fun c hc => (readPartOk_chars pn c hc).1
    have e1 : (quotedRelation (d, s, n)).toList =
        '`' :: (d.toList ++ '`' :: '.' :: '`' :: (s.toList ++ '`' :: '.' :: '`' :: (n.toList ++ '`' :: []))) := by
      simp [quotedRelation]
    have dot : GoogleSql.Lex.Piece.denotes? ⟨.sign, ['.']⟩ = none := rfl
    have nil : GoogleSql.Lex.lex [] = [] := rfl
    rw [e1, lex_name cd, lex_dot, lex_name cs, lex_dot, lex_name cn, nil]
    simp [name_denotes cd, name_denotes cs, name_denotes cn, dot]
  · cases h

/-- 意味: 要素の設定（`config`）。無ければ空のオブジェクト。 -/
def configOf (e : Json) : Json := (e.get? "config").getD (.obj [])

/-- dbt-bigquery 1.12.5 reads the setting as `config.get("incremental_strategy") or 'merge'`, so an empty text is no strategy.

意味: 増分更新のモデルに書かれた、更新の方式の名前。書かれていないか、空の文字列なら「なし」で、dbt は `merge` を使う。 -/
def strategyOf (e : Json) : Option String := ((configOf e).getStr? "incremental_strategy").filter (· ≠ "")


/-- An incremental model that dbt replaces at every run from one query. `full_refresh: true` alone does
not say so: the strategy `microbatch` runs one job per time span whatever this setting says, and for a strategy
it does not know dbt stops before it writes.

意味: 増分更新のモデルが、どの実行でも、作成のクエリの結果で作り直されること。設定 `full_refresh` が `true` で、更新の方式が、
書かれていないか、`merge` か `insert_overwrite` のとき。`microbatch` は、この設定があっても、期間ごとに分けて実行する。

例: `full_refresh: true` で方式が `merge` のモデルは真、`microbatch` のモデルは偽。 -/
def alwaysRebuilt (e : Json) : Bool :=
  ((configOf e).get? "full_refresh").bind Json.bool? == some true && strategyOf e != some "microbatch" &&
    match dbtUpdate (strategyOf e) .absent with
    | .other _ => false
    | _ => true

/-- The kind of an entry of `nodes`.

意味: `nodes` の要素の種別。SQL で書かれたモデルで、`materialized` が `table`・`view`・
`materialized_view`・`incremental` のものだけが、その種別になる。それ以外は「その他」とし、書かれたままのリソースの種類（モデルでは
`model/materialized/言語`）を名前にする。 

`full_refresh: true` を宣言した増分更新のモデルは、方式が書かれていないか `merge` か `insert_overwrite` なら、どの実行でも、作成のクエリの
結果で作り直される（dbt の `should_full_refresh` は常に真で、`is_incremental()` は常に偽）。だから、テーブルである。ほかの方式（`microbatch` など）では、
増分更新のままとし、対応範囲外になる（`alwaysRebuilt`）。 -/
def kindOf (e : Json) : NodeKind :=
  let rt := (e.getStr? "resource_type").getD "unknown"
  if rt = "model" then
    let mat := ((configOf e).getStr? "materialized").getD "unknown"
    let lang := (e.getStr? "language").getD "unknown"
    if lang = "sql" then
      if mat = "table" then .table
      else if mat = "view" then .view
      else if mat = "incremental" then
        if alwaysRebuilt e then .table else .incremental
      else if mat = "materialized_view" then .materializedView
      else .other ("model/" ++ mat ++ "/" ++ lang)
    else .other ("model/" ++ mat ++ "/" ++ lang)
  else .other rt

/-- 題名: merge でも insert_overwrite でもない方式を書いた dbt の増分更新のモデルは、full_refresh が true でも、テーブルとして読み取られない

**`microbatch` のモデルは、作り直すと宣言されていても、期間ごとに分けて実行されるので、一つのクエリで作るテーブルとは読まない。**
方式の名前が分からないモデルも同じである。

変数:
* `e` — `nodes` の要素。例: 方式が `microbatch` で `full_refresh: true` のモデル
* `name` — その方式の名前。例: `microbatch` -/
theorem other_strategy_not_table (e : Json) (name : String) (hi : (configOf e).getStr? "materialized" = some "incremental")
    (hs : strategyOf e = some name) (hm : name ≠ "merge") (ho : name ≠ "insert_overwrite") :
    kindOf e ≠ .table := by
  have hr : alwaysRebuilt e = false := by
    by_cases hb : name = "microbatch"
    · subst hb; simp [alwaysRebuilt, hs]
    · simp [alwaysRebuilt, hs, dbtUpdate_unknown name .absent hm ho hb]
  unfold kindOf
  simp only [hi, hr, Option.getD_some]
  repeat' split
  all_goals simp_all

/-- The sections of the manifest whose entries are carried as nodes of kind `other`.

意味: マニフェストの節のうち、その要素を種別「その他」のノードとして運ぶものの名前の一覧。`functions` の要素のうち、それを作る文が
決まるもの（`functionText?`）は、「操作」として運ぶ。 -/
def auxSections : List String :=
  ["exposures", "metrics", "semantic_models", "saved_queries", "unit_tests", "functions"]

/-- 意味: `nodes` の要素がシードであること。シードは、dbt が CSV のファイルから行を読み込むテーブルで、SQL を持たない。 -/
def isSeed (e : Json) : Bool := e.getStr? "resource_type" == some "seed"

/-- 意味: マニフェストの `nodes` の要素の名前の一覧。 -/
def nodeNames (m : Json) : List String := (entries m "nodes").map fun kv => nameOf "alias" kv.2

/-- The name under which a source is carried: its relation, but its `unique_id` if a node of the project has that name. dbt accepts
such a project and does not order the run by it, so the source is not the node.

意味: ソースの要素 `e` を運ぶ名前。データベース・スキーマ・テーブル名をつないだ名前。ただし、`names`（ノードの名前の一覧）に同じ名前があれば、
識別名（`unique_id`）とする。dbt は、そうしたプロジェクトも受け付けるが、そのノードを先に実行するとは限らないので、ノードと同じものとは扱わない。

例: モデルが作る `p.mart.customers` をソース `source.shop.mart.customers` としても宣言していれば、後者の名前は識別名のまま。 -/
def sourceName (names : List String) (e : Json) : String :=
  if names.contains (nameOf "identifier" e) then idOf e else nameOf "identifier" e

/-- 意味: 識別名（`unique_id`）から名前への対応表。ノード、ソース、補助の節の要素について作る。 -/
def idMap (m : Json) : List (String × String) :=
  let names := nodeNames m
  (entries m "nodes").map (fun kv => (idOf kv.2, nameOf "alias" kv.2)) ++
  (entries m "sources").map (fun kv => (idOf kv.2, sourceName names kv.2)) ++
  auxSections.flatMap fun sec => (entries m sec).map fun kv => (idOf kv.2, idOf kv.2)

/-- 意味: Python の関数の `OPTIONS` に書く値。文字列か数。ほかの値は「なし」。 -/
def optionText? : Option Json → Option String
  | some (.str s) => some s
  | some (.num n) => some n
  | _ => none

/-- 意味: Python の関数の `OPTIONS`。値が文字列か数でなければ「なし」。 -/
def pythonOptions? (config : Json) : Option String := do
  let version ← optionText? (config.get? "runtime_version")
  let entry ← optionText? (config.get? "entry_point")
  let packages ← match config.get? "packages" with
    | none | some .null | some (.arr []) => some ""
    | some v => v.strs?.map fun ps => ",\n  packages = [" ++ ", ".intercalate (ps.map fun p => "'" ++ p ++ "'") ++ "]"
  pure ("OPTIONS(\n  runtime_version = \"python-" ++ version ++ "\",\n  entry_point = \"" ++ entry ++ "\"" ++ packages ++ "\n)\n")

/-- The statement dbt sends for a function of the project (`<type>_function_<language>` of dbt-bigquery 1.12.5; there is one for five pairs). White space apart, it is the text of these
templates. `volatility` says something for JavaScript only; for the others dbt warns that BigQuery has no such setting and writes nothing.

意味: 節 `functions` の要素の関数を作るために、dbt が送る文。種類（`scalar`、`aggregate`）と言語の組に、dbt の文のひな形が無いか、書き入れる値が足りなければ「なし」。多重定義とフックは
ここでは見ない（`functionProblems` が断る）。

例: `` CREATE OR REPLACE FUNCTION `p`.`d`.`f` (x INT64) RETURNS INT64 AS (x + 1); `` -/
def functionText? (e : Json) : Option String := do
  let config := (e.get? "config").getD (.obj [])
  let relation ← e.getStr? "relation_name"
  let returns ← (← e.get? "returns").getStr? "data_type"
  let arguments ← (← (← e.get? "arguments").items?).mapM fun a => do pure ((← a.getStr? "name") ++ " " ++ (← a.getStr? "data_type"))
  let code ← e.getStr? "compiled_code"
  let make (kind says body : String) : String :=
    "CREATE OR REPLACE " ++ kind ++ " " ++ relation ++ " (" ++ ", ".intercalate arguments ++ ")\nRETURNS " ++ returns ++ "\n" ++ says ++ "AS\n" ++ body ++ ";"
  let sql := "(\n" ++ code ++ "\n)"
  let literal := "r'''\n" ++ code ++ "\n    '''"
  match e.getStr? "language", config.getStr? "type" with
  | some "sql", some "scalar" => pure (make "FUNCTION" "" sql)
  | some "sql", some "aggregate" => pure (make "AGGREGATE FUNCTION" "" sql)
  | some "javascript", some "scalar" =>
    let volatility := match config.getStr? "volatility" with
      | some "deterministic" => "DETERMINISTIC\n"
      | some "non-deterministic" => "NOT DETERMINISTIC\n"
      | _ => ""
    pure (make "FUNCTION" (volatility ++ "LANGUAGE js\n") literal)
  | some "javascript", some "aggregate" => pure (make "AGGREGATE FUNCTION" "LANGUAGE js\n" literal)
  | some "python", some "scalar" => do pure (make "FUNCTION" ("LANGUAGE python\n" ++ (← pythonOptions? config)) literal)
  | _, _ => none

/-- 意味: 要素の `depends_on.nodes` に書かれた識別名の一覧。 -/
def dependsOn (e : Json) : List String :=
  (((e.get? "depends_on").bind (·.get? "nodes")).bind Json.strs?).getD []

/-- What the reading of one node takes from the rest of the manifest.

意味: ノード一つを読むのに要る、マニフェストのほかの部分。

例: ソース `source.shop.raw.orders` の名前が `p.raw.orders` であること。 -/
structure Context where
  /-- 意味: 識別名から名前への対応表。 -/
  names : List (String × String)
  /-- 意味: 一時的なモデル（`ephemeral`）の識別名と、その依存先の識別名。 -/
  ephemeral : List (String × List String)
  /-- 意味: 一時的なモデルの識別名と、一時的なモデルをたどった先の依存先の識別名（`behindAll`）。 -/
  behind : List (String × List String)
  /-- 意味: 規則に合わない一時的なモデルの識別名と、その理由。 -/
  badEphemerals : List (String × List (String × String))
  /-- 意味: 規則に合わないソースの名前と、その理由。 -/
  badSources : List (String × List (String × String))
  /-- 意味: 規則に合わないシードの名前と、その理由。 -/
  badSeeds : List (String × List (String × String))
  /-- 意味: 規則が知らない設定を、確認する事実を付けて受け入れてよいか（`customAllowed`）。 -/
  custom : Bool
  /-- 意味: ノードの識別名と、フックの `ref` が指せるテーブルとしての記述。 -/
  hookRefs : List (String × HookTable)
  /-- 意味: ソースの識別名と、フックの `source` が指せるテーブルとしての記述。 -/
  hookSources : List (String × HookTable)
  /-- 意味: フックと本文の中で、プロジェクトのマクロかパッケージが取って代わる語（`this`、`ref`、`source`、`config` のうち）。 -/
  hookShadows : List String
  /-- 意味: 実行先の設定（`target`）の項目のうち、成果物から決まるものと、その値。 -/
  target : List (String × String) := []
  /-- 意味: ソースの、SQL の中での書き方（`relation_name`）と名前。同じプロジェクトのノードが作るテーブルを指すソースは
  入れない（`ref()` で読む SQL と、書き方が同じだから）。 -/
  sourceTexts : List (String × String)
  /-- 意味: 論理ビューのモデルの識別名と、その依存先の識別名。 -/
  views : List (String × List String)
  /-- 意味: テーブルを作るモデルと `snapshot` の、識別名と要素。 -/
  tables : List (String × Json)

/-- The dependencies of an entry behind its ephemeral models.

意味: 識別名を、一時的なモデルならその依存先に置き換えたもの。一時的なモデルはテーブルを作らず、dbt はその
SQL を、使う側のモデルの SQL に埋め込む。`n` は置き換えを重ねる回数の上限で、循環していれば識別名の
まま残る（対応していない種別のノードなので、受け付けられない）。

例: モデルが `eph` に依存し、`eph` が `source.shop.raw.ev` だけに依存すれば、`source.shop.raw.ev`。 -/
def throughEphemeral (ephemeral : List (String × List String)) : Nat → String → List String
  | 0, id => [id]
  | n + 1, id =>
    match ephemeral.lookup id with
    | none => [id]
    | some ds => (ds.flatMap (throughEphemeral ephemeral n)).eraseDups

/-- 意味: 一時的なモデルの識別名と、一時的なモデルを通った先の依存先の表。依存に循環が無ければ、どのモデルも 1 回だけ置き換える（`Once.table`）。 -/
def behindTable (ephemeral : List (String × List String)) : List (String × List String) :=
  Once.table ephemeral (fun ds => (ds.flatMap fun d => d.2.getD [d.1]).eraseDups) (ephemeral.length + 1)

/-- 意味: 一時的なモデルのそれぞれについて、`throughEphemeral` で置き換えたもの（`behindAll_eq`）。

例: `eph` が `source.shop.raw.ev` だけに依存すれば、`eph` と `source.shop.raw.ev` の組。 -/
def behindAll (ephemeral : List (String × List String)) : List (String × List String) :=
  let found := behindTable ephemeral
  ephemeral.map fun x => (x.1, (found.lookup x.1).getD [x.1])

private theorem level_through (ephemeral : List (String × List String)) : ∀ (n : Nat) (id : String),
    (Once.level ephemeral (fun ds => (ds.flatMap fun d => d.2.getD [d.1]).eraseDups) n id).getD [id] = throughEphemeral ephemeral n id
  | 0, _ => rfl
  | n + 1, id => by
    unfold Once.level throughEphemeral
    cases ephemeral.lookup id with
    | none => rfl
    | some ds => simp only [Option.map_some, Option.getD_some, List.flatMap_map, level_through ephemeral n]

/-- 題名: 一時的なモデルの置き換えの結果は、モデルごとに依存先を 1 段ずつたどった結果と、順序も含めて同じである

No premise: a list with a cycle or with a model twice is included.

変数:
* `ephemeral` — 一時的なモデルの識別名と、その依存先の識別名 -/
theorem behindAll_eq (ephemeral : List (String × List String)) :
    behindAll ephemeral = ephemeral.map fun x => (x.1, throughEphemeral ephemeral (ephemeral.length + 1) x.1) := by
  refine List.map_congr_left fun x _ => congrArg (x.1, ·) ?_
  rw [behindTable, Once.table_level _ _ (Nat.le_succ _), level_through]

/-- 題名: 一時的なモデルの表を引くことは、識別名を、一時的なモデルならその依存先に置き換えることと同じである

変数:
* `ephemeral` — 一時的なモデルの識別名と、その依存先の識別名
* `id` — 識別名。例: `model.shop.eph` -/
theorem behindAll_through (ephemeral : List (String × List String)) (id : String) :
    ((behindAll ephemeral).lookup id).getD [id] = throughEphemeral ephemeral (ephemeral.length + 1) id := by
  have h : ∀ l : List (String × List String), ((l.map fun x => (x.1, throughEphemeral ephemeral (ephemeral.length + 1) x.1)).lookup id) =
      (l.lookup id).map fun _ => throughEphemeral ephemeral (ephemeral.length + 1) id := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      obtain ⟨a, ds⟩ := x
      simp only [List.map_cons, List.lookup_cons]
      cases hx : id == a
      · exact ih
      · rw [← eq_of_beq hx]; rfl
  rw [behindAll_eq, h]
  cases hl : ephemeral.lookup id with
  | none => simp only [throughEphemeral, hl]; rfl
  | some ds => rfl

/-- 意味: 要素の宣言された依存先の名前の一覧。`depends_on.nodes` の識別名を、一時的なモデルはその依存先に
置き換えてから、対応表で名前に直したもの。対応表に無い識別名は、そのまま残す（どこにも無い依存先として、
受け付けられない）。プロジェクトが定義する関数も、読めるかどうかによらず、ここに残る。 -/
def depsOf (ctx : Context) (e : Json) : List String :=
  ((dependsOn e).flatMap fun id => (ctx.behind.lookup id).getD [id]).eraseDups.map
    fun id => (ctx.names.lookup id).getD id

/-- 意味: 識別名 `x` が、`id` から、一時的なモデルだけを通ってたどり着く、一時的なモデルでないものであること。 -/
inductive BehindEphemeral (ephemeral : List (String × List String)) : String → String → Prop where
  | here {id : String} (h : ephemeral.lookup id = none) : BehindEphemeral ephemeral id id
  | step {id d x : String} {ds : List String} (h : ephemeral.lookup id = some ds) (hd : d ∈ ds) (hx : BehindEphemeral ephemeral d x) :
      BehindEphemeral ephemeral id x

/-- 意味: 一時的なモデル `x` が、`id` から、一時的なモデルだけを通ってたどり着くものであること（`id` そのものを含む）。 -/
inductive ThroughEphemeral (ephemeral : List (String × List String)) : String → String → Prop where
  | here {id : String} (h : (ephemeral.lookup id).isSome = true) : ThroughEphemeral ephemeral id id
  | step {id d x : String} {ds : List String} (h : ephemeral.lookup id = some ds) (hd : d ∈ ds) (hx : ThroughEphemeral ephemeral d x) :
      ThroughEphemeral ephemeral id x

theorem throughEphemeral_covers {eph : List (String × List String)} {id x : String} (h : BehindEphemeral eph id x) :
    ∀ n, x ∈ throughEphemeral eph n id ∨ ∃ y ∈ throughEphemeral eph n id, ThroughEphemeral eph id y ∧ BehindEphemeral eph y x := by
  induction h with
  | @here id h =>
    intro n
    cases n with
    | zero => exact .inl (List.mem_singleton.2 rfl)
    | succ n => left; unfold throughEphemeral; rw [h]; exact List.mem_singleton.2 rfl
  | @step id d x ds h hd hx ih =>
    intro n
    cases n with
    | zero => exact .inr ⟨id, List.mem_singleton.2 rfl, .here (by rw [h]; rfl), .step h hd hx⟩
    | succ n =>
      unfold throughEphemeral
      rw [h]
      rcases ih n with h1 | ⟨y, hy, h2, h3⟩
      · exact .inl (List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨d, hd, h1⟩))
      · exact .inr ⟨y, List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨d, hd, hy⟩), .step h hd h2, h3⟩

/-- 補助定理: 要素が `depends_on` に挙げる依存先は、どれも `depsOf` にある。 -/
theorem depsOf_keeps (ctx : Context) (hb : ctx.behind = behindAll ctx.ephemeral) (e : Json) {id x : String} (hid : id ∈ dependsOn e)
    (hx : BehindEphemeral ctx.ephemeral id x) :
    (ctx.names.lookup x).getD x ∈ depsOf ctx e ∨
      ∃ y, ThroughEphemeral ctx.ephemeral id y ∧ BehindEphemeral ctx.ephemeral y x ∧ (ctx.names.lookup y).getD y ∈ depsOf ctx e := by
  have mem : ∀ y ∈ throughEphemeral ctx.ephemeral (ctx.ephemeral.length + 1) id, (ctx.names.lookup y).getD y ∈ depsOf ctx e := fun y hy =>
    List.mem_map.2 ⟨y, List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨id, hid, by rw [hb, behindAll_through]; exact hy⟩), rfl⟩
  rcases throughEphemeral_covers hx (ctx.ephemeral.length + 1) with h | ⟨y, hy, h, h'⟩
  · exact .inl (mem x h)
  · exact .inr ⟨y, h, h', mem y hy⟩

/-- 意味: 識別名の一覧に、その中の一時的なモデルの依存先を加えることを、増えなくなるまで、多くとも `n` 回くり返したもの。`n` 回で終わらなければ、
一時的なモデルのすべて。 -/
def withEphemerals (ephemeral : List (String × List String)) : Nat → List String → List String
  | 0, _ => ephemeral.map (·.1)
  | n + 1, ids =>
    let more := ids.flatMap fun id => (ephemeral.lookup id).getD []
    if more.all ids.contains then ids else withEphemerals ephemeral n (ids ++ more).eraseDups

/-- The reasons of the ephemeral models whose SQL is inside the SQL of an entry. An ephemeral model builds nothing, so that no node of the closure
has its reasons.

意味: 要素の SQL に埋め込まれる一時的なモデルのうち、規則に合わないものの理由。一時的なモデルを通して埋め込まれるものも含む。 -/
def ephemeralProblems (ctx : Context) (e : Json) : List (String × String) :=
  if ctx.badEphemerals.isEmpty then [] else
  (withEphemerals ctx.ephemeral (ctx.ephemeral.length + 1) (dependsOn e)).flatMap fun id => (ctx.badEphemerals.lookup id).getD []

theorem ThroughEphemeral.isSome {eph : List (String × List String)} {id x : String} (h : ThroughEphemeral eph id x) : (eph.lookup x).isSome = true := by
  induction h with
  | here h => exact h
  | step _ _ _ ih => exact ih

theorem mem_of_lookup {β : Type} {a : String} : ∀ {l : List (String × β)}, (l.lookup a).isSome = true → a ∈ l.map (·.1)
  | [], h => by cases h
  | (k, v) :: l, h => by
    rw [List.lookup_cons] at h
    cases hk : a == k with
    | true => exact List.mem_cons.2 (.inl (beq_iff_eq.1 hk))
    | false => rw [hk] at h; exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem withEphemerals_covers {eph : List (String × List String)} {id x : String} (hx : ThroughEphemeral eph id x) :
    ∀ (n : Nat) (ids : List String), id ∈ ids → x ∈ withEphemerals eph n ids
  | 0, _, _ => mem_of_lookup hx.isSome
  | n + 1, ids, h => by
    unfold withEphemerals
    dsimp only
    split
    · next hall =>
      have closed : ∀ y, ThroughEphemeral eph y x → y ∈ ids → x ∈ ids := by
        intro y hy
        induction hy with
        | here _ => exact fun h => h
        | @step a d _ ds hl hd _ ih =>
          intro ha
          exact ih ‹_› (List.contains_iff_mem.1 (List.all_eq_true.1 hall d (List.mem_flatMap.2 ⟨a, ha, by rw [hl]; exact hd⟩)))
      exact closed id hx h
    · exact withEphemerals_covers hx n _ (List.mem_eraseDups.2 (List.mem_append_left _ h))

theorem ephemeralProblems_covers {ctx : Context} {e : Json} {id x : String} {rs : List (String × String)} {r : String × String}
    (hid : id ∈ dependsOn e) (hx : ThroughEphemeral ctx.ephemeral id x) (hb : ctx.badEphemerals.lookup x = some rs) (hr : r ∈ rs) :
    r ∈ ephemeralProblems ctx e := by
  unfold ephemeralProblems
  split
  · next h => rw [List.isEmpty_iff.1 h] at hb; cases hb
  · exact List.mem_flatMap.2 ⟨x, withEphemerals_covers hx _ _ hid, by rw [hb]; exact hr⟩

/-! ## The tables of keys -/

/-- 意味: `depends_on` の形の検査（`nodes` が文字列の配列）。 -/
def isDependsOn (j : Json) : Bool :=
  match j.get? "nodes" with
  | some ns => isStrs ns
  | none => false

/-- 意味: `depends_on` の形の検査（`nodes` があれば、文字列の配列）。対応していない種別の要素と
シードには `nodes` が無いことがある。 -/
def isDependsOnOpt (j : Json) : Bool :=
  match j.get? "nodes" with
  | some ns => isStrs ns
  | none => isObjOrNull j

/-- Keys of a model of a supported kind.

意味: 対応している種別のモデル（`nodes` の要素）のキーの表。どのキーを読むか、どのキーは効果が
無いか、どのキーは断るか（既定値以外のとき）を定める。表に無いキーは、知らないキーである。タグや
文書など、設定（`config`）にも書かれているものは、設定のほうで報告する。 -/
def nodeFields : List Field :=
  [ { key := "unique_id", cls := .read, shape := isStr, required := true, record := true },
    { key := "resource_type", cls := .read, shape := isStr, required := true, record := true },
    { key := "database", cls := .read, shape := isStr, required := true, record := true },
    { key := "schema", cls := .read, shape := isStr, required := true, record := true },
    { key := "alias", cls := .read, shape := isStr, required := true, record := true },
    { key := "relation_name", cls := .read, shape := isStrOrNull, required := true, record := true },
    { key := "language", cls := .read, shape := isStr, required := true, record := true },
    { key := "config", cls := .read, shape := Json.isObj, required := true, record := true },
    { key := "depends_on", cls := .read, shape := isDependsOn, required := true, record := true },
    { key := "compiled_code", cls := .read, shape := isStr, record := true },
    { key := "compiled_path", cls := .read, shape := isStrOrNull, record := true },
    { key := "columns", cls := .read, shape := Json.isObj, record := true },
    -- Used with an enforced contract only (`contractProblems`).
    { key := "constraints", cls := .read, shape := isArr, record := true },
    -- Whether the node was compiled; a node without compiled code is rejected anyway.
    { key := "compiled", cls := .noEffect, record := true },
    -- Names, paths, check sum and text of the source file, descriptions, time stamp: the
    -- compiled code is what is run.
    { key := "name", cls := .noEffect, record := true }, { key := "package_name", cls := .noEffect, record := true },
    { key := "path", cls := .noEffect, record := true }, { key := "original_file_path", cls := .noEffect, record := true },
    { key := "fqn", cls := .noEffect, record := true }, { key := "checksum", cls := .noEffect, record := true },
    { key := "raw_code", cls := .noEffect, record := true }, { key := "description", cls := .noEffect, record := true },
    { key := "patch_path", cls := .noEffect, record := true }, { key := "build_path", cls := .noEffect, record := true },
    { key := "unrendered_config", cls := .noEffect, record := true }, { key := "created_at", cls := .noEffect, record := true },
    { key := "doc_blocks", cls := .noEffect, record := true },
    -- The references found when the project was parsed; `depends_on` is what is read.
    { key := "refs", cls := .noEffect, record := true }, { key := "sources", cls := .noEffect, record := true },
    -- The ephemeral models already inserted into the compiled code; without the insertion
    -- the compiled code is not what is run.
    { key := "extra_ctes", cls := .noEffect, record := true },
    { key := "extra_ctes_injected", cls := .feature [.bool true]
      why := "the compiled code does not contain the ephemeral models it uses" },
    -- Derived by dbt from the tests and constraints; never a premise of a verification.
    { key := "primary_key", cls := .noEffect, record := true },
    -- For the semantic layer, documentation and checks of references while parsing.
    { key := "metrics", cls := .noEffect, record := true }, { key := "time_spine", cls := .noEffect, record := true },
    { key := "version", cls := .noEffect, record := true }, { key := "latest_version", cls := .noEffect, record := true },
    { key := "deprecation_date", cls := .noEffect, record := true },
    { key := "functions", cls := .premise [.arr []]
        "the SQL calls functions that the project defines; confirm that they were built from this state of the project before the model runs (`dbt build` builds them, `dbt run` does not), and, where a contract is declared for one, that it is what the contract says"
      why := "the SQL calls functions that the project defines; a call is converted by the definition, where it is written in SQL, and otherwise under an external contract only" },
    -- The same as in `config`.
    { key := "tags", cls := .noEffect, record := true }, { key := "meta", cls := .noEffect, record := true },
    { key := "group", cls := .noEffect, record := true }, { key := "docs", cls := .noEffect, record := true },
    { key := "access", cls := .noEffect, record := true }, { key := "contract", cls := .noEffect, record := true } ]

/-- The settings of a model that the configuration of dbt 2 defines (`ProjectModelConfig` and `WarehouseSpecificNodeConfig` in the source of dbt-core, branch main, read on
2026-12-28), and the keys of a column (`DbtColumn`). dbt-core 1.12.8, dbt-adapters 1.25.0 and
dbt-bigquery 1.12.5 read none of them for a model on BigQuery (their Python code and macros were searched for each name; the only one a macro asks a model for is
`indexes`, and for BigQuery no statement comes of it). dbt-core 1.13 (release candidate) adds no key. Many are ordinary words, so that a project may well have
a key of the same name (`category`, `schedule`).

意味: dbt 2 がモデルの設定か列のキーとして定めている名前のうち、調べた版が BigQuery のモデルについて読まないもの。扱いは `withCustom` が決める。 -/
def laterKeys : List String :=
  [ "adapter_properties", "automatic_clustering", "auto_refresh", "auto_liquid_cluster", "backup", "iceberg_version", "change_tracking",
    "bind", "buckets", "adapter", "propagate", "clustered_by", "compute", "compression", "copy_grants", "copy_tags", "databricks_compute",
    "databricks_tags", "job_cluster_config", "python_job_config", "cluster_id", "http_path", "create_notebook", "index_url", "additional_libs",
    "user_folder_for_python", "environment_key", "environment_dependencies", "instance_type", "incremental_apply_config_changes",
    "persist_constraints", "use_materialization_v2", "use_safer_relation_operations", "view_update_via_alter", "unique_tmp_table_suffix", "dist",
    "external_volume", "loaded_at_query", "loaded_at_field", "include_full_name_in_path", "constraints", "initialize", "scheduler",
    "data_retention_time_in_days", "liquid_clustered_by", "zorder", "location", "location_root", "use_uniform", "matched_condition",
    "max_data_extension_time_in_days", "snowflake", "merge_with_schema_evolution", "not_matched_by_source_action", "not_matched_by_source_condition",
    "merge_actions_explicit", "not_matched_condition", "source_alias", "target_alias", "python_version", "imports", "secrets",
    "external_access_integrations", "use_anonymous_sproc", "metricflow", "partition_by_config", "distribute_by_config", "primary_key_config",
    "query_tag", "query_tags", "table_tag", "row_access_policy", "storage_serialization_policy", "refresh_mode", "skip_matched_step",
    "skip_not_matched_step", "skip_optimize", "secure", "sort", "sort_type", "snowflake_initialization_warehouse", "snowflake_warehouse",
    "refresh_warehouse", "immutable_where", "static_analysis_config", "classifiers", "target_lag", "target_file_size", "tblproperties",
    "tmp_relation_type", "transient", "as_columnstore", "table_type", "indexes", "unlogged", "schedule", "row_filter", "primary_key", "category",
    "sync", "engine", "order_by", "ttl", "settings", "query_settings", "projections", "sharding_key", "disable_on_cluster", "inserts_only",
    "connection_overrides", "fields", "source_type", "url", "format", "layout", "lifetime", "range", "table", "update_field", "update_lag", "definer",
    "sql_security", "refreshable", "catchup", "mv_on_schema_change", "repopulate_from_mvs_on_full_refresh", "column_mask", "codec" ]

/-- 意味: `laterKeys` のキーと `state` の、ほかの系列（dbt 2 など）の成果物での定義。値が空でなければ、対応範囲の外にある理由になる。`state` は、空のオブジェクトでも断る。 -/
def laterFields : List Field :=
  { key := "state", cls := .feature [.null]
    why := "dbt 2 can leave a table as it is, or copy it, instead of building it (https://docs.getdbt.com/reference/resource-configs/dbt-state-configs)" } ::
  laterKeys.map fun k =>
    { key := k, cls := .feature [.null, .arr [], .obj []]
      why := "a name that dbt 2 defines; what it does to the table was not studied (github.com/dbt-labs/dbt-core, crates/dbt-schemas, model_config.rs, warehouse_config.rs and dbt_column.rs)" }

/-- 意味: キーの表に、`laterFields` のうち、表に無いキーのものを加えた表。 -/
def withLater (table : List Field) : List Field := table ++ laterFields.filter fun f => !table.any (·.key == f.key)

/-- Keys of the `config` of a model of a supported kind. For an incremental model the
declaration of the update is read; on any other model dbt does not use it.

意味: 対応している種別のモデルの設定（`config`）のキーの表。増分更新のモデルでは更新の宣言
（方式、キー、更新先を絞る条件、全件更新など）を読む。それ以外のモデルでは、dbt はそれらを使わない。
ビューでは、テーブルの配置についての設定も使わない。

変数:
* `k` — モデルの種別。例: 増分更新 -/
def configFields (k : NodeKind) : List Field :=
  [ { key := "materialized", cls := .read, shape := isStr, required := true, record := true },
    { key := "enabled", cls := .feature [.bool true], why := "a disabled model is not run" },
    { key := "alias", cls := .noEffect
      why := "already in the name of the relation" },
    { key := "schema", cls := .noEffect
      why := "already in the name of the relation" },
    { key := "database", cls := .noEffect
      why := "already in the name of the relation" },
    { key := "quoting", cls := .noEffect
      why := "already in the name of the relation" },
    { key := "tags", cls := .noEffect
      why := "only selects which models a run includes" },
    { key := "meta", cls := .noEffect
      why := "a text for documentation" },
    { key := "docs", cls := .noEffect, initial := [.obj [("node_color", .null), ("show", .bool true)]]
      why := "documentation only" },
    { key := "group", cls := .noEffect
      why := "checked while parsing only" },
    { key := "access", cls := .noEffect, initial := [.str "protected"]
      why := "checked while parsing only" },
    { key := "static_analysis", cls := .noEffect
      why := "not used when the model is run" },
    { key := "packages", cls := .noEffect
      why := "read by a model in Python only, where the external contract of the table speaks about the program with this value" },
    { key := "persist_docs", cls := .noEffect
      why := "writes descriptions with the table (`docProblems`) and after the run, and policy tags where columns are described, which is a fact to confirm; the rows are unchanged" },
    { key := "column_types", cls := .noEffect
      why := "used only by seeds" },
    { key := "event_time", cls := .noEffect
      why := "no effect on this table; a microbatch model that reads it gets a filter on it, which is read there. --sample, the other use, is refused" },
    { key := "lookback", cls := .noEffect, initial := [.num "1"]
      why := "selects which batches of a microbatch model run; the verification is about every batch" },
    { key := "begin", cls := .noEffect
      why := "selects which batches of a microbatch model run; the verification is about every batch" },
    { key := "on_configuration_change", initial := [.str "apply"]
      cls := if k = .materializedView then .premise [.str "apply"]
          "The options, the partitioning and the clustering of the existing materialized view are those declared here; otherwise dbt leaves it as it is (continue) or fails (fail). With max_staleness or hours_to_expiration dbt finds a difference in every run after the creation, so that fail then always fails."
        else .noEffect
      why := if k = .materializedView then "what dbt does when the existing view has other options than declared"
        else "used only by materialized views" },
    { key := "freshness", cls := .noEffect
      why := "not used when the model is run; that the model is run is an outside premise" },
    { key := "labels", cls := .noEffect
      why := "labels attached to the table and the job; one that BigQuery does not allow is refused (`labelProblems`)" },
    { key := "labels_from_meta", cls := .noEffect
      why := "labels attached to the table; one that BigQuery does not allow is refused (`labelProblems`)" },
    { key := "resource_tags", cls := .premise [.null, .obj []]
        "Where rights depend on these tags, the account that runs the pipeline can still read and write the table; a query over a wildcard table needs the same tags on all its tables."
      why := "tags attached to the table" },
    { key := "reservation", cls := .noEffect
      why := "the slots the job uses; that the job can start is an outside premise of every run" },
    { key := "enable_refresh", cls := if k = .materializedView then .read else .noEffect
      why := if k = .materializedView then
          "decides whether BigQuery refreshes by itself; with false dbt does not send max_staleness, and a read shows the present rows"
        else "used only by materialized views" },
    { key := "refresh_interval_minutes", cls := .noEffect
      why := "used only by materialized views: how often BigQuery refreshes; a read without max_staleness shows the present rows either way" },
    { key := "max_staleness", cls := if k = .materializedView then .read else .noEffect
      why := if k = .materializedView then "a reader may see rows older than the base tables" else "used only by materialized views" },
    { key := "copy_materialization", cls := .noEffect
      why := "used only by the copy materialization, which is not supported" },
    { key := "submission_method", cls := .noEffect
      why := "read by a model in Python only, where the external contract of the table speaks about the program with this value" },
    { key := "enable_list_inference", cls := .noEffect
      why := "read by a model in Python only, where the external contract of the table speaks about the program with this value" },
    { key := "intermediate_format", cls := .noEffect
      why := "read by a model in Python only, where the external contract of the table speaks about the program with this value" },
    { key := "notebook_template_id", cls := .noEffect
      why := "read by a model in Python only, where the external contract of the table speaks about the program with this value" },
    { key := "pre-hook", cls := .read, shape := isArr
      why := "SQL sent before the statement that writes the table, one job per hook" },
    { key := "post-hook", cls := .read, shape := isArr
      why := "SQL sent after the statement that writes the table, one job per hook" },
    { key := "sql_header", cls := if k = .materializedView then .noEffect else .read
      why := if k = .materializedView then "not sent: the model is a materialized view"
        else "SQL sent in the same job, before the statement that writes the table" },
    { key := "contract", shape := Json.isObj
      cls := if k = .materializedView then .noEffect else .premise [.obj [("alias_types", .bool true), ("enforced", .bool false)],
          .obj [("alias_types", .bool false), ("enforced", .bool false)]]
        "Before it creates anything, dbt sends the query once more on its own (WHERE FALSE), to compare its columns with the contract, and this query ends without an error, also for a view, whose creation itself evaluates nothing."
      why := if k = .materializedView then "not used: the model is a materialized view"
        else "the table gets the columns in the order of the contract, and a NULL in a column declared not_null makes the run fail" },
    { key := "grants", cls := .premise [.obj []] revokePremise
      why := "changes who may read the table; the rows are unchanged" },
    { key := "grant_access_to", cls := if k = .view ∨ k = .materializedView then .premise [.arr []]
          "The account that runs the pipeline may change the access list of the other dataset." else .noEffect
      why := if k = .view ∨ k = .materializedView then "changes the access list of another dataset; the rows are unchanged"
        else "not used: the model is no view" },
    { key := "kms_key_name", cls := if k = .view then .noEffect else .premise [.null]
        "The account that runs the pipeline may use the encryption key."
      why := if k = .view then "not sent: the model is a view" else "the rows are unchanged; without access to the key the job fails" },
    { key := "job_execution_timeout_seconds", cls := .premise [.null]
        "The jobs of the model end within the configured time."
      why := "a job that takes longer fails" },
    { key := "hours_to_expiration", cls := .premise [.null] tableExpiryPremise
      why := "the rows written by a run are unchanged until the table is deleted as a whole" },
    { key := "expiration_timestamp", cls := if k = .materializedView then .premise [.null] tableExpiryPremise else .noEffect
      why := if k = .materializedView then "the rows are unchanged until the view is deleted as a whole" else "used only by materialized views" },
    { key := "description", cls := .noEffect
      why := "used only by materialized views: a text for people, which dbt writes with escapes" },
    { key := "on_error", cls := .premise [.null]
        "Every model this one reads, directly or through others, was built successfully in the same run; with on_error a model can be run although one it depends on failed, and then reads an old table."
      why := "decides whether models are run after a failure" },
    { key := "latest_version_pointer"
      cls := .premise [.obj [("alias", .null), ("enabled", .null)], .obj [("alias", .null), ("enabled", .bool false)]]
        pointerPremise
      why := "writes one more view that selects everything from this table" },
    { key := "catalog_name", cls := .feature [.null]
      why := "an Iceberg or BigLake table: it depends on catalogs that are not in the compile result" },
    { key := "catalog", cls := .feature [.null]
      why := "an Iceberg or BigLake table: it depends on catalogs that are not in the compile result" },
    { key := "storage_uri", cls := .feature [.null]
      why := "an Iceberg or BigLake table: it depends on catalogs that are not in the compile result" },
    { key := "base_location_root", cls := .feature [.null]
      why := "an Iceberg or BigLake table: it depends on catalogs that are not in the compile result" },
    { key := "base_location_subpath", cls := .feature [.null]
      why := "an Iceberg or BigLake table: it depends on catalogs that are not in the compile result" },
    { key := "file_format", cls := .feature [.null]
      why := "an Iceberg or BigLake table: it depends on catalogs that are not in the compile result" },
    { key := "table_format", cls := .feature [.null]
      why := "an Iceberg or BigLake table: it depends on catalogs that are not in the compile result" } ] ++
  (if k = .view then
    [
      { key := "partition_by", cls := .noEffect
        why := "not sent: the model is a view" },
      { key := "cluster_by", cls := .noEffect
        why := "not sent: the model is a view" },
      { key := "require_partition_filter", cls := .noEffect
        why := "not sent: the model is a view" },
      { key := "partition_expiration_days", cls := .noEffect
        why := "not sent: the model is a view" },
      { key := "enable_change_history", cls := .feature [.null, .bool false]
        why := "dbt stops: it does not support the setting for a view" } ]
  else if k = .materializedView then
    [ { key := "partition_by", cls := .premise [.null]
          "BigQuery accepts the partitioning: a materialized view is partitioned like its base table. When the existing view has another partitioning, dbt creates it anew, and no reader uses it meanwhile."
        why := "how the kept rows are laid out; what a reader sees is unchanged" },
      { key := "cluster_by", cls := .premise [.null]
          "When the existing view has another clustering, dbt creates it anew, and no reader uses it meanwhile."
        why := "how the kept rows are laid out; what a reader sees is unchanged" },
      { key := "require_partition_filter", cls := .noEffect
        why := "not sent: the model is a materialized view" },
      { key := "partition_expiration_days", cls := .noEffect
        why := "not sent: the model is a materialized view" },
      { key := "enable_change_history", cls := .noEffect
        why := "not sent: the model is a materialized view" } ]
  else
    [ { key := "partition_by", cls := .premise [.null]
          "No reader uses the table while the run replaces it: when an existing table has another partitioning than declared here, dbt deletes it before it creates the new one. The number of partitions is within the limits of BigQuery."
        why := "how the rows are laid out; with insert_overwrite it also decides which rows are replaced (part of the update statement)" },
      { key := "cluster_by", cls := .premise [.null]
          "No reader uses the table while the run replaces it: when an existing table has another clustering than declared here, dbt deletes it before it creates the new one."
        why := "how the rows are laid out; the rows are unchanged" },
      { key := "require_partition_filter", cls := .premise [.null, .bool false]
          filterPremise
        why := "the rows are unchanged; a reader without a filter on the partitioning column fails" },
      { key := "partition_expiration_days", cls := .premise [.null] partitionExpiryPremise
        why := "rows of partitions older than the limit can disappear at any time, also those the run itself writes: the formal model allows that they are gone" },
      { key := "enable_change_history", cls := if k = .incremental then .premise [.null, .bool false] historyPremise else .noEffect
        why := "keeps a history of changes beside the table; its rows are unchanged, but UPDATE, DELETE and MERGE over rows that were streamed recently fail" } ]) ++
  (if k = .incremental then
    [ { key := "incremental_strategy", cls := .read, shape := isStrOrNull, why := "the method of the update statement" },
      { key := "unique_key", cls := .read, why := "the key of the update statement" },
      { key := "predicates", cls := .read
        why := "part of the update statement: a row of the table outside the conditions is not matched" },
      { key := "incremental_predicates", cls := .read
        why := "part of the update statement: a row of the table outside the conditions is not matched" },
      { key := "partitions", cls := .read, why := "the partitions that insert_overwrite replaces" },
      { key := "batch_size", cls := .read, shape := isStrOrNull, why := "the length of the time span of a batch of microbatch" },
      { key := "concurrent_batches", cls := .read, shape := isBoolOrNull, why := "whether batches of microbatch may run at the same time" },
      { key := "merge_update_columns", cls := .read, why := "the columns the update statement changes" },
      { key := "merge_exclude_columns", cls := .read, why := "the columns the update statement leaves" },
      { key := "on_schema_change", cls := .premise [.str "ignore"]
          "The columns of the existing table are those of the query. Otherwise dbt fails (fail) or changes the columns of the table (append_new_columns, sync_all_columns), and the state after the run is another one."
        why := "without a difference of the columns the update is the same as with ignore" },
      -- `false`: the table is never rebuilt (read). A model with `true` is read as a table
      -- (`kindOf`) and is not looked up in this table, unless its strategy is another one (`alwaysRebuilt`).
      { key := "full_refresh", cls := .feature [.null, .bool false], shape := isBoolOrNull
        why := "with true dbt rebuilds the table at every run only for the strategies merge and insert_overwrite" } ]
  else
    [
      { key := "incremental_strategy", cls := .noEffect
        why := "not used: the model is not incremental" },
      { key := "unique_key", cls := .noEffect
        why := "not used: the model is not incremental" },
      { key := "predicates", cls := .noEffect
        why := "not used: the model is not incremental" },
      { key := "incremental_predicates", cls := .noEffect
        why := "not used: the model is not incremental" },
      { key := "partitions", cls := .noEffect
        why := "not used: the model is not incremental" },
      { key := "batch_size", cls := .noEffect
        why := "not used: the model is not incremental" },
      { key := "concurrent_batches", cls := .noEffect
        why := "not used: the model is not incremental" },
      { key := "merge_update_columns", cls := .noEffect
        why := "not used: the model is not incremental" },
      { key := "merge_exclude_columns", cls := .noEffect
        why := "not used: the model is not incremental" },
      { key := "on_schema_change", cls := .noEffect, initial := [.str "ignore"]
        why := "not used: the model is not incremental" },
      { key := "full_refresh", cls := if k = .materializedView then .read else .noEffect, shape := if k = .materializedView then isBoolOrNull else fun _ => true
        why := if k = .materializedView then "with true every run creates the view anew; otherwise dbt keeps the existing one"
          else "a table or view is replaced at every run" } ]) ++
  -- A table made by a model in Python (`isProgramTable`).
  (if k = .other "model/table/python" then
    [ { key := "timeout", cls := .noEffect
        why := "read by a model in Python only, where the external contract of the table speaks about the program with this value" },
      { key := "batch_id", cls := .noEffect
        why := "read by a model in Python only, where the external contract of the table speaks about the program with this value" },
      { key := "dataproc_cluster_name", cls := .noEffect
        why := "read by a model in Python only, where the external contract of the table speaks about the program with this value" },
      { key := "jar_file_uri", cls := .noEffect
        why := "read by a model in Python only, where the external contract of the table speaks about the program with this value" },
      { key := "config_keys_used", cls := .noEffect
        why := "written by the parser of dbt: which settings the code asks for; the settings themselves are here" },
      { key := "config_keys_defaults", cls := .noEffect
        why := "written by the parser of dbt: which settings the code asks for; the settings themselves are here" },
      { key := "meta_keys_used", cls := .noEffect
        why := "written by the parser of dbt: which settings the code asks for; the settings themselves are here" },
      { key := "meta_keys_defaults", cls := .noEffect
        why := "written by the parser of dbt: which settings the code asks for; the settings themselves are here" } ]
  else [])

/-- Keys of `config.contract`.

意味: 設定の `contract` のキーの表。 -/
def contractFields : List Field :=
  [ { key := "enforced", cls := .read, shape := isBool, record := true },
    { key := "alias_types", cls := .noEffect, record := true },
    { key := "checksum", cls := .noEffect, record := true } ]

/-- Keys of a hook.

意味: `pre-hook`・`post-hook` の要素のキーの表。 -/
def hookFields : List Field :=
  [ { key := "sql", cls := .read, shape := isStr, required := true, record := true },
    { key := "transaction", cls := .read, shape := isBool, record := true },
    -- The order is the order of the list.
    { key := "index", cls := .noEffect, record := true } ]

/-- Keys of `partition_by`.

意味: 設定の `partition_by` のキーの表。 -/
def partitionFields : List Field :=
  [ { key := "field", cls := .read, shape := isStr, record := true }, { key := "data_type", cls := .read, shape := isStr, record := true },
    { key := "granularity", cls := .read, shape := isStr, record := true }, { key := "range", cls := .read, shape := isObjOrNull, record := true },
    { key := "time_ingestion_partitioning", cls := .feature [.null, .bool false]
      why := "the column is taken out of the table and becomes the ingestion time of its rows" },
    { key := "copy_partitions", cls := .premise [.null, .bool false]
        "dbt replaces the partitions by one copy job each. The formal model has all copy jobs of a run as one replacement of these partitions. To be confirmed: the existing table has the partitioning declared here and the columns of the query, in the same order, and every copy job of a run succeeds. No copy job of an earlier run, such as one that stopped, is still running when a run starts. While the copy jobs run, and after a run that stopped among them, some partitions are the new ones and the others the old ones. There a requirement about every partition by itself holds if it holds before and after the copy jobs; one about several partitions together, such as a total, keys that are unique in the whole table, or two days that agree, can be broken. The nodes of this pipeline that read the table wait for all copy jobs. Readers outside it can meet such a state, and what they see is not covered by the verification. The next run after such a stop is covered if the assumptions about the rows of the table before the run hold of such a state too; that is to be confirmed."
      why := "partitions are replaced by one copy job each instead of one statement; how that is written as statements: DbtUpdate.jobs" } ]

/-- Keys of the manifest.

意味: マニフェストの最上位のキーの表。 -/
def topFields : List Field :=
  [ { key := "metadata", cls := .read, shape := Json.isObj, required := true, record := true },
    { key := "nodes", cls := .read, shape := Json.isObj, required := true, record := true },
    { key := "sources", cls := .read, shape := Json.isObj, required := true, record := true },
    -- Carried as nodes of kind `other`.
    { key := "exposures", cls := .read, shape := Json.isObj, record := true },
    { key := "metrics", cls := .read, shape := Json.isObj, record := true },
    { key := "semantic_models", cls := .read, shape := Json.isObj, record := true },
    { key := "saved_queries", cls := .read, shape := Json.isObj, record := true },
    { key := "unit_tests", cls := .read, shape := Json.isObj, record := true },
    { key := "functions", cls := .read, shape := Json.isObj, record := true },
    -- Read for one thing only: whether a macro of another package than the built-in ones
    -- can replace a built-in macro (`macroWarnings`).
    { key := "macros", cls := .read, shape := Json.isObj, required := true, record := true },
    -- Documentation blocks.
    { key := "docs", cls := .noEffect, record := true },
    -- Derived from `depends_on` of the entries, which is read.
    { key := "parent_map", cls := .noEffect, record := true }, { key := "child_map", cls := .noEffect, record := true },
    -- Groups are checked while parsing; selectors choose what a run includes.
    { key := "groups", cls := .noEffect, record := true }, { key := "group_map", cls := .noEffect, record := true },
    { key := "selectors", cls := .noEffect, record := true },
    -- The nodes the project disabled. A disabled node is not part of the graph: it is not
    -- in `nodes`, nothing is run for it, and a `ref()` to it is a compile error.
    { key := "disabled", cls := .noEffect, record := true } ]

/-- Keys of `metadata` of the manifest.

意味: マニフェストの `metadata` のキーの表。 -/
def metadataFields : List Field :=
  [ { key := "dbt_schema_version", cls := .read, shape := isStr, required := true, record := true },
    { key := "dbt_version", cls := .read, shape := isStr, required := true, record := true },
    { key := "adapter_type", cls := .read, shape := isStr, required := true, record := true },
    { key := "invocation_id", cls := .read, shape := isStr, required := true, record := true },
    -- Times, identifiers of the project and of the user, custom environment metadata.
    { key := "generated_at", cls := .noEffect, record := true }, { key := "invocation_started_at", cls := .noEffect, record := true },
    { key := "run_started_at", cls := .noEffect, record := true }, { key := "env", cls := .noEffect, record := true },
    { key := "project_name", cls := .noEffect, record := true }, { key := "project_id", cls := .noEffect, record := true },
    { key := "user_id", cls := .noEffect, record := true }, { key := "send_anonymous_usage_stats", cls := .noEffect, record := true },
    -- Its effect is the spelling of `relation_name`, which is checked for every relation.
    { key := "quoting", cls := .noEffect, record := true } ]

/-- Keys of a source. A source is an input from outside: nothing about it is run.

意味: ソース（`sources` の要素）のキーの表。ソースは外から受け取る入力で、それについて実行される
ものは無い。 -/
def sourceFields : List Field :=
  [ { key := "unique_id", cls := .read, shape := isStr, required := true, record := true },
    { key := "database", cls := .read, shape := isStr, required := true, record := true },
    { key := "schema", cls := .read, shape := isStr, required := true, record := true },
    { key := "identifier", cls := .read, shape := isStr, required := true, record := true },
    { key := "relation_name", cls := .read, shape := isStr, required := true, record := true },
    { key := "resource_type", cls := .noEffect, record := true }, { key := "name", cls := .noEffect, record := true },
    { key := "package_name", cls := .noEffect, record := true }, { key := "path", cls := .noEffect, record := true },
    { key := "original_file_path", cls := .noEffect, record := true }, { key := "fqn", cls := .noEffect, record := true },
    { key := "source_name", cls := .noEffect, record := true }, { key := "source_description", cls := .noEffect, record := true },
    { key := "loader", cls := .noEffect, record := true }, { key := "quoting", cls := .noEffect, record := true },
    { key := "loaded_at_field", cls := .noEffect, record := true }, { key := "loaded_at_query", cls := .noEffect, record := true },
    { key := "freshness", cls := .noEffect, record := true }, { key := "description", cls := .noEffect, record := true },
    { key := "columns", cls := .noEffect, record := true }, { key := "meta", cls := .noEffect, record := true },
    { key := "source_meta", cls := .noEffect, record := true }, { key := "tags", cls := .noEffect, record := true },
    { key := "config", cls := .noEffect, record := true }, { key := "patch_path", cls := .noEffect, record := true },
    { key := "unrendered_config", cls := .noEffect, record := true }, { key := "created_at", cls := .noEffect, record := true },
    { key := "unrendered_database", cls := .noEffect, record := true }, { key := "unrendered_schema", cls := .noEffect, record := true },
    { key := "doc_blocks", cls := .noEffect, record := true },
    { key := "external", cls := .premise [.null]
        "The source is an external table: its rows are read from files or another system at the moment of the query. Whenever a statement reads it, they can be read, fit the declared columns, and stay the same while the statement runs."
      why := "the contents are kept outside BigQuery" } ]

/-- Keys of `depends_on` of a model of a supported kind.

意味: 対応している種別のモデルの `depends_on` のキーの表。 -/
def dependsOnFields : List Field :=
  [ { key := "nodes", cls := .read, shape := isStrs, record := true },
    -- The macros the compiler used; their result is the compiled code that is read.
    { key := "macros", cls := .noEffect, record := true } ]

/-- Keys of an entry of `columns` of a model of a supported kind. Name, type, quotation and
constraints change what is run only with an enforced contract (`contractOf`).

意味: 対応している種別のモデルの、列の記述（`columns` の要素）のキーの表。名前・型・引用・制約は、契約を
強制するときだけ、実行に影響する。 -/
def columnFields : List Field :=
  [ { key := "name", cls := .read, shape := isStr, record := true }, { key := "data_type", cls := .read, shape := isStrOrNull, record := true },
    { key := "quote", cls := .read, shape := isBoolOrNull, record := true },
    { key := "constraints", cls := .read, shape := isArr, carried := .execution
      why := "sent only with an enforced contract: not_null makes a run fail on a NULL; the other kinds are not enforced by BigQuery and are never a premise" },
    { key := "description", cls := .noEffect, record := true }, { key := "doc_blocks", cls := .noEffect, record := true },
    { key := "meta", cls := .noEffect, record := true }, { key := "tags", cls := .noEffect, record := true },
    { key := "config", cls := .noEffect, record := true }, { key := "granularity", cls := .noEffect, record := true },
    { key := "dimension", cls := .noEffect, record := true }, { key := "entity", cls := .noEffect, record := true },
    { key := "policy_tags", cls := .premise [.null, .arr []]
        "The account that runs the pipeline may read the column unmasked: the policy tags of a column change what other queries are allowed to see, not the rows that are stored."
      why := "column access control: the stored rows are unchanged, a reader can be refused or see masked values" } ]

/-- Keys of a constraint, beside a column or of the model: `ColumnLevelConstraint` and `ModelLevelConstraint` of dbt-common 1.39.0.

意味: 強制される契約の、制約 1 つのキーの表。`constraintOk` が、この表に照らす。 -/
def constraintFields : List Field :=
  [ { key := "type", cls := .read, shape := isStr, required := true, record := true }, { key := "name", cls := .read, shape := isStrOrNull, record := true },
    { key := "expression", cls := .read, shape := isStrOrNull, record := true }, { key := "to", cls := .read, shape := isStrOrNull, record := true },
    { key := "to_columns", cls := .read, shape := isStrs, record := true }, { key := "columns", cls := .read, shape := isStrs, record := true },
    { key := "warn_unenforced", cls := .noEffect, record := true }, { key := "warn_unsupported", cls := .noEffect, record := true } ]

/-- Keys of a seed.

意味: シード（`nodes` の要素のうち、種類が `seed` のもの）のキーの表。`root_path` は利用者の計算機のパスなので、値を
どこにも出さない。 -/
def seedFields : List Field :=
  [ { key := "unique_id", cls := .read, shape := isStr, required := true, record := true },
    { key := "resource_type", cls := .read, shape := isStr, required := true, record := true },
    { key := "database", cls := .read, shape := isStr, required := true, record := true },
    { key := "schema", cls := .read, shape := isStr, required := true, record := true },
    { key := "alias", cls := .read, shape := isStr, required := true, record := true },
    { key := "relation_name", cls := .read, shape := isStr, required := true, record := true },
    { key := "config", cls := .read, shape := Json.isObj, required := true, record := true },
    { key := "depends_on", cls := .read, shape := isDependsOnOpt, record := true },
    -- Descriptions, and the policy tags of the columns (`seedPremises`). dbt uses nothing else of a column when it loads a seed:
    -- `data_type`, constraints and keys the project invented change neither the types nor the rows, so they are not classified.
    { key := "columns", cls := .read, shape := Json.isObj, record := true },
    -- The identification of the text of the file; part of the fact to confirm (`seedPremise`).
    { key := "checksum", cls := .read, shape := Json.isObj, record := true },
    { key := "name", cls := .noEffect, record := true }, { key := "package_name", cls := .noEffect, record := true },
    { key := "path", cls := .noEffect, record := true }, { key := "original_file_path", cls := .noEffect, record := true },
    { key := "root_path", cls := .noEffect, record := true }, { key := "fqn", cls := .noEffect, record := true },
    { key := "raw_code", cls := .noEffect, record := true }, { key := "description", cls := .noEffect, record := true },
    { key := "patch_path", cls := .noEffect, record := true }, { key := "build_path", cls := .noEffect, record := true },
    { key := "unrendered_config", cls := .noEffect, record := true }, { key := "created_at", cls := .noEffect, record := true },
    { key := "doc_blocks", cls := .noEffect, record := true }, { key := "tags", cls := .noEffect, record := true },
    { key := "meta", cls := .noEffect, record := true }, { key := "group", cls := .noEffect, record := true },
    { key := "docs", cls := .noEffect, record := true } ]

/-- Keys of a function of the project. dbt writes a function like a model, with three keys of its own.

意味: 関数（節 `functions` の要素）のキーの表。モデルのキーに、結果の型、引数、多重定義を加えたもの。 -/
def functionFields : List Field :=
  nodeFields ++
    [ { key := "returns", cls := .read, shape := Json.isObj, required := true, record := true },
      { key := "arguments", cls := .read, shape := isArr, record := true },
      -- With an overload the function is refused (`functionProblems`).
      { key := "overloads", cls := .read, shape := isArr, record := true } ]

/-- 意味: シードを読み込むときに dbt が使わない設定の定義。`initial` は、何も設定していないときに dbt が書く値。 -/
def seedUnused (key : String) (initial : List Json := []) : Field :=
  { key, cls := .noEffect, initial, why := "not used when a seed is loaded" }

/-- 意味: シードの、Iceberg・BigLake のテーブルにする設定の定義。 -/
def seedCatalog (key : String) : Field :=
  { key, cls := .feature [.null], why := "an Iceberg or BigLake table: it depends on catalogs that are not in the compile result" }

/-- Keys of the `config` of a seed. dbt loads a seed with a load job of BigQuery (every column NULLABLE, the
table replaced as a whole) and then sets the options of the table; for a file without rows it creates the table with a
statement instead, and the table is empty. Read from dbt-core 1.12.8 and dbt-bigquery 1.12.5.

意味: シードの設定（`config`）のキーの表。表に無いキーは、どの版でも、知らないキーとして断る。 -/
def seedConfigFields : List Field :=
  [ { key := "materialized", cls := .feature [.str "seed"], shape := isStr, required := true
      why := "another materialization runs other statements than the load of the file" },
    { key := "enabled", cls := .feature [.bool true], why := "a disabled seed is not loaded" },
    { key := "column_types", cls := .read, shape := fun j => j.isObj || j.isNull
      why := "the types of the columns; compared with the declared schema" },
    { key := "delimiter", cls := .noEffect, initial := [.str ","]
      why := "how the file is cut into columns: part of the load, which is a fact to confirm" },
    { key := "quote_columns", cls := .noEffect
      why := "not used by the load job of BigQuery" },
    { key := "pre-hook", cls := .feature [.arr []]
      why := "SQL sent before the load: the rows are not only those of the file" },
    { key := "post-hook", cls := .feature [.arr []]
      why := "SQL sent after the load: the rows are not only those of the file" },
    { key := "grants", cls := .premise [.obj []] revokePremise
      why := "changes who may read the table; the rows are unchanged" },
    { key := "kms_key_name", cls := .premise [.null]
        "The account that runs the pipeline may use the encryption key."
      why := "the rows are unchanged; without access to the key the job fails" },
    { key := "hours_to_expiration", cls := .premise [.null]
        "The table is read before the configured number of hours after its load has passed; then BigQuery deletes it."
      why := "the rows are unchanged until the table is deleted as a whole" },
    { key := "require_partition_filter", cls := .premise [.null, .bool false]
        "The seed is loaded without an error although this option is set: a seed is loaded into a table without partitions."
      why := "the rows are unchanged; the statement that sets the option can fail" },
    { key := "partition_expiration_days", cls := .feature [.null]
      why := "rows of partitions older than the limit disappear" },
    { key := "on_error", cls := .premise [.null]
        "The seed was loaded successfully before the models that read it; with on_error a model can be run although one it depends on failed, and then reads an old table."
      why := "decides whether models are run after a failure" },
    seedCatalog "catalog_name", seedCatalog "catalog", seedCatalog "storage_uri", seedCatalog "base_location_root",
    seedCatalog "base_location_subpath", seedCatalog "file_format", seedCatalog "table_format",
    { key := "alias", cls := .noEffect, why := "already in the name of the relation" },
    { key := "schema", cls := .noEffect, why := "already in the name of the relation" },
    { key := "database", cls := .noEffect, why := "already in the name of the relation" },
    { key := "quoting", cls := .noEffect, why := "already in the name of the relation" },
    { key := "tags", cls := .noEffect, why := "only selects what a run includes" },
    { key := "meta", cls := .noEffect, why := "a text for documentation" },
    { key := "docs", cls := .noEffect, initial := [.obj [("node_color", .null), ("show", .bool true)]]
      why := "documentation only" },
    { key := "group", cls := .noEffect, why := "checked while parsing only" },
    { key := "access", cls := .noEffect, why := "checked while parsing only" },
    { key := "static_analysis", cls := .noEffect, why := "not used when the seed is loaded" },
    { key := "persist_docs", cls := .noEffect, why := "writes descriptions to the table after the load, and policy tags where columns are described, which is a fact to confirm; the rows are unchanged" },
    { key := "labels", cls := .noEffect, why := "labels attached to the table; one that BigQuery does not allow is refused (`labelProblems`)" },
    { key := "labels_from_meta", cls := .noEffect, why := "labels attached to the table; one that BigQuery does not allow is refused (`labelProblems`)" },
    { key := "resource_tags", cls := .premise [.null, .obj []]
        "Where rights depend on these tags, the account that runs the pipeline can still read and write the table; a query over a wildcard table needs the same tags on all its tables."
      why := "tags attached to the table" },
    { key := "reservation", cls := .noEffect, why := "the slots the job uses" },
    { key := "job_execution_timeout_seconds", cls := .noEffect
      why := "a load that takes longer fails; the fact to confirm is about the last load that succeeded" },
    { key := "enable_change_history", cls := .noEffect
      why := "keeps a history of changes beside the table; its rows are unchanged" },
    { key := "full_refresh", cls := .noEffect, why := "the table is replaced as a whole at every load" },
    seedUnused "partition_by", seedUnused "cluster_by", seedUnused "sql_header",
    seedUnused "contract" [.obj [("alias_types", .bool true), ("enforced", .bool false)]],
    seedUnused "packages", seedUnused "event_time", seedUnused "batch_size", seedUnused "lookback" [.num "1"], seedUnused "begin",
    seedUnused "concurrent_batches", seedUnused "on_configuration_change" [.str "apply"], seedUnused "on_schema_change" [.str "ignore"],
    seedUnused "freshness", seedUnused "grant_access_to", seedUnused "latest_version_pointer",
    seedUnused "incremental_strategy", seedUnused "unique_key", seedUnused "predicates", seedUnused "incremental_predicates",
    seedUnused "partitions", seedUnused "merge_update_columns", seedUnused "merge_exclude_columns",
    seedUnused "enable_refresh", seedUnused "refresh_interval_minutes", seedUnused "max_staleness",
    seedUnused "copy_materialization", seedUnused "submission_method", seedUnused "enable_list_inference",
    seedUnused "intermediate_format", seedUnused "notebook_template_id" ]

/-- Keys of `config` of a snapshot that mean something else there than for a model.

意味: `snapshot` の設定のキーのうち、モデルの設定と扱いが違うものの表。 -/
def snapshotOwnFields : List Field :=
  [ { key := "enable_change_history", cls := .premise [.null, .bool false] historyPremise
      why := "keeps a history of changes beside the table; its rows are unchanged, but the MERGE of the snapshot over rows that were streamed recently fails" },
    { key := "strategy", cls := .read, why := "how a changed row is recognised (part of the update statements)" },
    { key := "unique_key", cls := .read, why := "the key by which records and rows of the query are joined" },
    { key := "updated_at", cls := .read, why := "the time written into a record, and with the strategy timestamp the sign of a change" },
    { key := "check_cols", cls := .read, why := "the columns the strategy check compares" },
    { key := "hard_deletes", cls := .read, why := "what happens to the record of a key the query no longer returns" },
    { key := "invalidate_hard_deletes", cls := .read, why := "the older form of hard_deletes: invalidate" },
    { key := "dbt_valid_to_current", cls := .read, why := "the end that is written into an open record instead of NULL" },
    { key := "snapshot_meta_column_names", cls := .read, why := "the names of the columns dbt adds" },
    { key := "snapshot_table_column_names", cls := .feature [.null]
      why := "an internal setting that replaces the names of the added columns" },
    { key := "target_schema", cls := .noEffect, why := "already in the name of the relation" },
    { key := "target_database", cls := .noEffect, why := "already in the name of the relation" },
    { key := "full_refresh", cls := .noEffect, why := "a snapshot is never rebuilt: its materialization does not read the setting" },
    { key := "sql_header", cls := .feature [.null, .str ""]
      why := "before it writes the table dbt runs the same query once more without the header, to look at the types of its columns: a query that needs the header fails in every run" },
    { key := "require_partition_filter", cls := .feature [.null, .bool false]
      why := "the statements dbt sends for a snapshot do not filter on the partitioning column: the update fails" },
    { key := "partition_by", cls := .premise [.null]
        "The table has a column with the name in field and exactly the declared data_type (date when none is written), among the columns of the query or those dbt adds; otherwise the creation of the table and of the intermediate table of every update fails. Flowtract gives the statement that creates the table to the analyzer with this clause, but does not compare the types itself."
      why := "how the rows are laid out; the rows are unchanged" },
    { key := "cluster_by", cls := .premise [.null]
        "The table has the columns named here, among the columns of the query or those dbt adds, with types BigQuery can cluster by; otherwise the creation of the table and of the intermediate table of every update fails. Flowtract gives the statement that creates the table to the analyzer with this clause, but does not compare the types itself."
      why := "how the rows are laid out; the rows are unchanged" } ]

/-- Keys of `config` of a snapshot. A key that is in no table is never accepted for a snapshot, with no version: the list of the keys that the
adapter reads was examined for models. The names that dbt 2 defines are therefore in the table (`withLater`).

意味: `snapshot` の設定のキーの表。モデル（テーブル）の設定の表に、`snapshot` だけの扱いを重ねたもの。 -/
def snapshotFields : List Field :=
  ((withLater (configFields .table)).filter fun f => !snapshotOwnFields.any (·.key == f.key)) ++ snapshotOwnFields

/-- 意味: 関数の設定のうち、モデルとは扱いの違うものの表。 -/
def functionOwnFields : List Field :=
  [ { key := "materialized", cls := .read, shape := isStr, required := true, record := true },
    { key := "enabled", cls := .feature [.bool true], why := "a disabled function is not made" },
    { key := "pre-hook", cls := .read, shape := isArr
      why := "SQL that dbt sends before it makes the function: a function with a hook is refused" },
    { key := "post-hook", cls := .read, shape := isArr
      why := "SQL that dbt sends after it made the function: a function with a hook is refused" },
    { key := "type", cls := .read, shape := isStr
      why := "the statement is written for a scalar function only; another kind needs an external contract" },
    { key := "volatility", cls := .noEffect
      why := "a function in JavaScript gets DETERMINISTIC or NOT DETERMINISTIC for it; for any other dbt sends nothing" },
    { key := "runtime_version", cls := .read
      why := "written between quotation marks into the options of a function in Python: refused if it can end them" },
    { key := "entry_point", cls := .read
      why := "written between quotation marks into the options of a function in Python: refused if it can end them" },
    { key := "packages", cls := .read
      why := "written between quotation marks into the options of a function in Python: refused if it can end them" },
    { key := "snowflake", cls := .noEffect
      why := "read by the adapter of Snowflake only" },
    { key := "grants", cls := .read
      why := "changes who may call the function: a function with rights is refused, because the documentation of GRANT names no such type of resource" },
    { key := "persist_docs", cls := .premise [.null, .obj [], .obj [("relation", .bool false)], .obj [("columns", .bool false), ("relation", .bool false)]]
        functionDocsPremise
      why := "dbt writes descriptions after the function is made; a failure makes it skip the models that call it" } ]

/-- Keys of `config` of a function. A key that is in no table is never accepted for a function, as for a seed and a snapshot: the list of the keys
that the adapter reads was examined for models. The settings of a table have no effect: the materialization of a function reads none of them (dbt-adapters 1.25.0,
dbt-bigquery 1.12.5).

意味: 関数の設定のキーの表。モデル（テーブル）の設定は、どれも効果が無い。それに、関数だけの扱いを重ねたもの。 -/
def functionConfigFields : List Field :=
  (((configFields .table).filter fun f => !functionOwnFields.any (·.key == f.key)).map fun f =>
    { key := f.key, cls := .noEffect, why := "not used when a function is made" }) ++ functionOwnFields

/-- 意味: dbt の読み取りが使う、すべてのキーの表。 -/
def allFields : List (List Field) :=
  [nodeFields, withLater (configFields .table), withLater (configFields .view), withLater (configFields .materializedView), withLater (configFields .incremental), withLater (configFields (.other "model/table/python")),
    contractFields,
    hookFields, partitionFields, topFields, metadataFields, sourceFields, dependsOnFields, withLater columnFields, constraintFields,
    seedFields, seedConfigFields, snapshotFields, functionFields, functionConfigFields]

private theorem overlay_nodup {l o : List Field} (hl : (l.map (·.key)).Nodup) (ho : (o.map (·.key)).Nodup) :
    ((l ++ o.filter fun f => !l.any (·.key == f.key)).map (·.key)).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨hl, List.Sublist.nodup (List.filter_sublist.map _) ho, fun a ha b hb he => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
  have := (List.mem_filter.1 hy).2
  rw [Bool.not_eq_true', List.any_eq_false] at this
  exact this x hx (by simpa using he)

private theorem overlay_nodup' {l o : List Field} (hl : (l.map (·.key)).Nodup) (ho : (o.map (·.key)).Nodup) :
    (((l.filter fun f => !o.any (·.key == f.key)) ++ o).map (·.key)).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨List.Sublist.nodup (List.filter_sublist.map _) hl, ho, fun a ha b hb he => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
  have := (List.mem_filter.1 hx).2
  rw [Bool.not_eq_true', List.any_eq_false] at this
  exact this y hy (by simpa using he.symm)

/-- 題名: dbt のどのキーの表でも、同じキーは一度だけ現れ、受け入れる・断る設定には必ず理由がある

したがって、どの設定も分類は一つに決まる（`one_class`）。

変数:
* `table` — キーの表。例: テーブルのモデルの設定のキーの表
* `f` — その中の、キー一つの定義。例: `tags` の定義 -/
theorem settings_classified : ∀ table ∈ allFields,
    (table.map (·.key)).Nodup ∧ ∀ f ∈ table, f.record = true ∨ f.why ≠ "" := by
  have base : ∀ table ∈ [laterFields, configFields .table, configFields .view, configFields .materializedView, configFields .incremental,
      configFields (.other "model/table/python"), columnFields, snapshotOwnFields], (table.map (·.key)).Nodup ∧ ∀ f ∈ table, f.record = true ∨ f.why ≠ "" := by decide +kernel
  have more : ∀ table ∈ [configFields .table, configFields .view, configFields .materializedView, configFields .incremental,
      configFields (.other "model/table/python"), columnFields],
      ((withLater table).map (·.key)).Nodup ∧ ∀ f ∈ withLater table, f.record = true ∨ f.why ≠ "" := by
    intro t ht
    have h := base t (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    have l := base laterFields (by simp)
    exact ⟨overlay_nodup h.1 l.1, fun f hf => (List.mem_append.1 hf).elim (h.2 f) fun hf => l.2 f (List.mem_filter.1 hf).1⟩
  have snap : (snapshotFields.map (·.key)).Nodup ∧ ∀ f ∈ snapshotFields, f.record = true ∨ f.why ≠ "" := by
    have h := more (configFields .table) (by simp)
    have o := base snapshotOwnFields (by simp)
    exact ⟨overlay_nodup' h.1 o.1, fun f hf => (List.mem_append.1 hf).elim (fun hf => h.2 f (List.mem_filter.1 hf).1) (o.2 f)⟩
  have rest : ∀ table ∈ [nodeFields, contractFields, hookFields, partitionFields, topFields, metadataFields, sourceFields, dependsOnFields, constraintFields,
      seedFields, seedConfigFields, functionFields, functionConfigFields], (table.map (·.key)).Nodup ∧ ∀ f ∈ table, f.record = true ∨ f.why ≠ "" := by decide +kernel
  intro t ht
  by_cases hc : t ∈ [configFields .table, configFields .view, configFields .materializedView, configFields .incremental,
      configFields (.other "model/table/python"), columnFields].map withLater
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
    exact more k hk
  by_cases hs : t = snapshotFields
  · exact hs ▸ snap
  refine rest t ?_
  simp only [allFields, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at ht hc ⊢
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hc
  rcases ht with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> first
    | exact absurd h hs | exact absurd h n1 | exact absurd h n2 | exact absurd h n3 | exact absurd h n4 | exact absurd h n5 | exact absurd h n6 | simp [h]

/-- The read members whose tables name no type, because a function of their own refuses a value of the wrong type with a reason that names the forms: `headerProblems`;
`DeclaredKey.ofJson` (`dbtStatement`); `listProblems`; `optionProblems`; for a snapshot `snapshotOf`; for a function `functionText?`, `functionTextProblems` and `grantProblems`.

意味: 規則が読み、型を、キーの表でなく、そのための関数が確かめるキー。 -/
def judgedApart : List String :=
  ["sql_header", "unique_key", "predicates", "incremental_predicates", "partitions", "merge_update_columns", "merge_exclude_columns", "enable_refresh", "max_staleness",
    "strategy", "updated_at", "check_cols", "hard_deletes", "invalidate_hard_deletes", "dbt_valid_to_current", "snapshot_meta_column_names",
    "runtime_version", "entry_point", "packages", "grants"]

/-- **No read member without a type.**

題名: dbt のどのキーの表でも、規則が値を読むキーは、違う型の値を断る。例外は、型を確かめる関数の名前とともに挙げたキーだけである

述べていないこと: 効果が無いと分類したキー（`description` など）の値を、説明のために読む所。例外のキーを、挙げた関数が本当に断ること。

変数:
* `table` — キーの表。例: 契約の制約のキーの表
* `f` — その中の、キー一つの定義。例: `columns` の定義 -/
theorem read_typed : ∀ table ∈ allFields, ∀ f ∈ table, f.typed = true ∨ f.key ∈ judgedApart := by
  decide +kernel

/-- What has to be confirmed about a key that no rule knows.

意味: 規則の知らないキーを受け入れるときに、外で確認する事実の文。成果物は dbt-bigquery の版を記録しない。 -/
def customKeyPremise : String :=
  "Nothing of the installed dbt reads this key: neither dbt itself, nor its adapter, nor a macro that runs when the table is written. It decides neither whether, nor when, nor from what the table is built, nor what is built. The examined versions (dbt-core " ++ Studied.Product.dbtCore.version ++ ", dbt-bigquery " ++ Studied.Product.dbtBigquery.version ++ ") do not read it for a table, a view, a materialized view or an incremental model, but dbt may be another version 1, and the version of its adapter is not in the artifacts. What the compiled SQL took from the key is already in it."

/-- 意味: 調べた版の dbt が、表、ビュー、マテリアライズドビュー、増分のモデルのほかの、どれかの種類のノード（シード、スナップショット、関数、Python のモデル、テスト）で読む設定のキー。 -/
def keysReadElsewhere : List String :=
  (seedConfigFields ++ snapshotOwnFields ++ functionOwnFields ++ configFields (.other "model/table/python")).map (·.key) ++
    ["limit", "where", "fail_calc", "warn_if", "error_if", "severity", "store_failures", "store_failures_as"]

/-- 意味: ほかの種類のノードで dbt が読むキーを、モデルに見つけたときに、外で確認する事実の文。 -/
def elsewhereKeyPremise : String :=
  "Nothing of the installed dbt reads this key for this model: neither dbt itself, nor its adapter, nor a macro that runs when the table is written. It decides neither whether, nor when, nor from what the table is built, nor what is built. The examined versions (dbt-core " ++ Studied.Product.dbtCore.version ++ ", dbt-bigquery " ++ Studied.Product.dbtBigquery.version ++ ") read it only for another kind of node (a seed, a snapshot, a function, a Python model or a test), but dbt may be another version 1, and the version of its adapter is not in the artifacts."

/-- 意味: dbt 2 が定めている名前のキーを、1.x の系列の成果物に見つけたときに、外で確認する事実の文。 -/
def laterKeyPremise : String :=
  "Nothing of the installed dbt reads this key: neither dbt itself, nor its adapter, nor a macro that runs when the table is written. It decides neither whether, nor when, nor from what the table is built, nor what is built. The examined versions (dbt-core 1.12.8, dbt-bigquery 1.12.5) do not read it for a table, a view, a materialized view or an incremental model, but dbt may be another version 1, and the version of its adapter is not in the artifacts. dbt 2 defines this name, so that an upgrade to it changes what the key means; with dbt 2 Flowtract refuses the key unless its value is empty."

/-- 意味: 表に無いキー `k` を受け入れるときに、外で確認する事実の文。dbt 2 が定めている名前なら、そのことを、dbt がほかの種類のノードで読むキーなら、
そのことを言う。 -/
def unknownKeyPremise (k : String) : String :=
  if laterFields.any (·.key == k) then laterKeyPremise else if keysReadElsewhere.contains k then elsewhereKeyPremise else customKeyPremise

/-- 意味: 規則の知らないキー `k` を、確認する事実を付けて受け入れる定義。例: 設定 `my_key` のもの。 -/
def customField (k : String) : Field :=
  { key := k, cls := .premise [] (unknownKeyPremise k)
    why := "a key the reading rules do not know for this model: the examined versions of dbt and dbt-bigquery do not read it for it" }

/-- **No key is called unread that dbt reads for some kind of node.**

題名: dbt のモデルの設定のキーについて、「dbt はこのキーを読まない」という前提を付けて受け入れるなら、そのキーは、どの種類のノードの設定の表にも無い

変数:
* `k` — モデルの種別。例: ビュー
* `key` — 設定のキー。例: `my_key` -/
theorem unread_nowhere {k : NodeKind} (hk : k ∈ [NodeKind.table, .view, .materializedView, .incremental]) {key : String}
    (hn : findField (configFields k) key = none) (hp : unknownKeyPremise key = customKeyPremise) :
    ∀ t ∈ [configFields .table, configFields .view, configFields .materializedView, configFields .incremental, configFields (.other "model/table/python"),
      seedConfigFields, snapshotFields, functionConfigFields], findField t key = none := by
  have he : elsewhereKeyPremise ≠ customKeyPremise := by decide +kernel
  have hl : laterKeyPremise ≠ customKeyPremise := by decide +kernel
  have hr : keysReadElsewhere.contains key = false := by
    unfold unknownKeyPremise at hp
    split at hp
    · exact absurd hp hl
    · split at hp
      · exact absurd hp he
      · rename_i h; simpa using h
  have hq : laterFields.any (·.key == key) = false := by
    unfold unknownKeyPremise at hp
    split at hp
    · exact absurd hp hl
    · rename_i h; simpa using h
  have all : ∀ k ∈ [NodeKind.table, .view, .materializedView, .incremental], ∀ t ∈ [configFields .table, configFields .view, configFields .materializedView,
      configFields .incremental, configFields (.other "model/table/python"), seedConfigFields, functionConfigFields],
      ∀ f ∈ t, f.key ∈ (configFields k).map (·.key) ∨ keysReadElsewhere.contains f.key = true := by decide +kernel
  have own : ∀ f ∈ snapshotOwnFields, keysReadElsewhere.contains f.key = true := fun f hf => List.contains_iff_mem.2
    (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hf)))))
  have one : ∀ f : Field, f.key = key → f ∉ laterFields ∧ ∀ t ∈ [configFields .table, configFields .view, configFields .materializedView,
      configFields .incremental, configFields (.other "model/table/python"), seedConfigFields, functionConfigFields], f ∉ t := by
    intro f hfk
    refine ⟨fun h => List.any_eq_false.1 hq f h (by simp [hfk]), fun t ht hf => ?_⟩
    rcases all k hk t ht f hf with h | h
    · obtain ⟨g, hg, e⟩ := List.mem_map.1 h
      exact List.find?_eq_none.1 hn g hg (by simp [e, hfk])
    · rw [hfk, hr] at h; cases h
  have conf : ∀ k' ∈ [NodeKind.table, .view, .materializedView, .incremental, .other "model/table/python"], ∀ f : Field, f.key = key → f ∉ configFields k' := by
    intro k' hk' f hfk hf
    refine (one f hfk).2 _ ?_ hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk' ⊢
    rcases hk' with rfl | rfl | rfl | rfl | rfl <;> simp
  intro t ht
  refine List.find?_eq_none.2 fun f hf he => ?_
  have hfk : f.key = key := by simpa using he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact conf .table (by simp) f hfk hf
  · exact conf .view (by simp) f hfk hf
  · exact conf .materializedView (by simp) f hfk hf
  · exact conf .incremental (by simp) f hfk hf
  · exact conf (.other "model/table/python") (by simp) f hfk hf
  · exact (one f hfk).2 seedConfigFields (by simp) hf
  · rcases List.mem_append.1 hf with h | h
    · rcases List.mem_append.1 (List.mem_filter.1 h).1 with h | h
      · exact conf .table (by simp) f hfk h
      · exact (one f hfk).1 (List.mem_filter.1 h).1
    · have := own f h; rw [hfk, hr] at this; cases this
  · exact (one f hfk).2 functionConfigFields (by simp) hf

/-- **The one rule for a key that no table of the examined versions has**, in the configuration or in a column of a model. Where such keys are accepted
(`customAllowed`), each is a key the project may have invented, and it is accepted with a fact to confirm, which says so if dbt 2 defines the name. Where they are
not accepted, a name that dbt 2 defines is refused as a setting that is in use, and without a value it says nothing (`laterFields`); every other key is unknown.

意味: 調べた版の表に無いキーの扱い。`custom` が真のとき、オブジェクトに書かれた、表に無いキーを、確認する事実を伴うもの（`customField`）として
加えた表。偽のときは、dbt 2 が定めている名前だけを、対応しない設定として加えた表（`withLater`）。dbt は、設定と列の記述に、利用者が決めた名前のキーを書くことを許す。 -/
def withCustom (custom : Bool) (table : List Field) (obj : Json) : List Field :=
  if custom then table ++ (obj.keys.filter fun k => (findField table k).isNone).map customField
  else withLater table

/-- 意味: 表に無いキーを、`withLater` の表で探すことは、`laterFields` で探すことと同じである。 -/
theorem withLater_none {table : List Field} {k : String} (h : findField table k = none) :
    findField (withLater table) k = findField laterFields k := by
  have ht : table.find? (·.key == k) = none := h
  show (table ++ laterFields.filter fun f => !table.any (·.key == f.key)).find? (·.key == k) = laterFields.find? (·.key == k)
  rw [List.find?_append, ht, Option.none_or, List.find?_filter]
  congr 1
  funext f
  by_cases hf : (f.key == k) = true
  · have e : f.key = k := by simpa using hf
    have : table.any (·.key == f.key) = false := by
      rw [List.any_eq_false]; intro g hg; rw [e]; exact List.find?_eq_none.1 ht g hg
    simp [this, hf]
  · simp [hf]

/-- 意味: 表にあるキーは、`withLater` の表でも、同じ定義になる。 -/
theorem withLater_some {table : List Field} {k : String} {f : Field} (h : findField table k = some f) :
    findField (withLater table) k = some f := by
  have ht : table.find? (·.key == k) = some f := h
  show (table ++ laterFields.filter fun f => !table.any (·.key == f.key)).find? (·.key == k) = some f
  rw [List.find?_append, ht, Option.some_or]

/-- What a definition found in the widened table is: the one of the table, or the premise. -/
theorem withCustom_field {custom : Bool} {table : List Field} {obj : Json} {k : String} {g : Field}
    (hg : findField (withCustom custom table obj) k = some g) :
    findField table k = some g ∨ (findField table k = none ∧
      ((custom = true ∧ g.cls = .premise [] (unknownKeyPremise k)) ∨ (custom = false ∧ findField laterFields k = some g))) := by
  cases custom with
  | false =>
    have hg' : findField (withLater table) k = some g := hg
    cases ht : findField table k with
    | some f => rw [withLater_some ht] at hg'; exact .inl hg'
    | none => rw [withLater_none ht] at hg'; exact .inr ⟨rfl, .inr ⟨rfl, hg'⟩⟩
  | true =>
    have hg' : (table ++ (obj.keys.filter fun k => (findField table k).isNone).map customField).find?
        (·.key == k) = some g := hg
    rw [List.find?_append] at hg'
    cases ht : findField table k with
    | some f =>
      have ht' : table.find? (·.key == k) = some f := ht
      rw [ht', Option.some_or] at hg'
      exact .inl hg'
    | none =>
      have ht' : table.find? (·.key == k) = none := ht
      rw [ht', Option.none_or] at hg'
      have hm : g ∈ (obj.keys.filter fun k => (findField table k).isNone).map customField :=
        List.mem_of_find?_eq_some (p := (·.key == k)) hg'
      obtain ⟨k', -, rfl⟩ := List.mem_map.1 hm
      have hk : k' = k := by simpa [customField] using List.find?_some hg'
      subst hk
      exact .inr ⟨rfl, .inl ⟨rfl, rfl⟩⟩

/-- A definition of the table is found in the widened table. -/
theorem withCustom_some {table : List Field} {k : String} {f : Field} (custom : Bool) (obj : Json)
    (h : findField table k = some f) : findField (withCustom custom table obj) k = some f := by
  cases custom with
  | false => exact withLater_some h
  | true =>
    have ht : table.find? (·.key == k) = some f := h
    show (table ++ (obj.keys.filter fun k => (findField table k).isNone).map customField).find?
        (·.key == k) = some f
    rw [List.find?_append, ht, Option.some_or]

/-- Every key of the object is in the widened table. -/
theorem withCustom_key {table : List Field} {obj : Json} {k : String} (hk : k ∈ obj.keys) :
    findField (withCustom true table obj) k ≠ none := by
  intro hn
  cases ht : findField table k with
  | some f => rw [withCustom_some true obj ht] at hn; cases hn
  | none =>
    have hn' : (table ++ (obj.keys.filter fun k => (findField table k).isNone).map customField).find?
        (·.key == k) = none := hn
    refine List.find?_eq_none.1 hn' (customField k) (List.mem_append_right _ (List.mem_map.2
      ⟨k, List.mem_filter.2 ⟨hk, by simp [ht]⟩, rfl⟩)) ?_
    simp [customField]

/-- 意味: モデルの設定のキーの表。 -/
def configTable (custom : Bool) (e : Json) : List Field :=
  withCustom custom (configFields (kindOf e)) (configOf e)

/-! ## What the settings mean -/

/-- 意味: 一時的なモデルの、規則の知らない設定のキーについて、外で確認する事実の文。 -/
def ephemeralKeyPremise : String :=
  "An ephemeral model sends no statement of its own (examined for dbt 1; for dbt 2 not examined, only concluded from what an ephemeral model is): dbt puts its SQL into the compiled code of the models that use it, and that code is what Flowtract reads. To be confirmed outside Flowtract: this key acts only through that code, or through something else the artifacts state."

/-- Keys of `config` of an ephemeral model. dbt only compiles it and puts its SQL into the SQL of the models that use it: it sends no
statement for it, runs none of its hooks and reads none of the settings of a table. What is verified is the compiled code of the models that use
it, and that code already has its SQL. That dbt sends nothing for the model was examined for dbt 1 only; for dbt 2 it is an argument, also for the hooks, the
header and the settings that the examined versions know, and the texts of the warnings say so. A key that the project or a later dbt added can therefore act only through that code, or through something
the artifacts state elsewhere. That is the ground for accepting it as a fact to confirm in every version, not only in the line 1.x. The
settings that the examined versions know are without effect here, also those that make a statement for a table (`grants`, `labels`, ...); hooks and
`sql_header`, which are SQL that is not sent, are told (`ephemeralWarnings`).

意味: 一時的なモデルの設定のキーの表。調べた版の知るキーは、どれも効果が無い。ほかのキーは、dbt 2 の定めるものも、確認する事実を伴う。 -/
def ephemeralTable (e : Json) : List Field :=
  let known := (configFields .table).map fun f => if f.key = "materialized" then f else
    { key := f.key, cls := .noEffect, record := true }
  known ++ ((configOf e).keys.filter fun k => (findField known k).isNone).map fun k => { key := k, cls := .premise [] ephemeralKeyPremise }

/-- 意味: `nodes` の要素が、一時的なモデルであること。 -/
def isEphemeral (e : Json) : Bool := e.getStr? "resource_type" == some "model" && (configOf e).getStr? "materialized" == some "ephemeral"

/-- 意味: 一時的なモデル一つについての、対応範囲の外にある理由。規則の知らないキー（最上位と `depends_on` の中）と、
使っている一時的なモデルが埋め込まれていないこと。その SQL を埋め込むノードの理由になる。 -/
def problemsOfEphemeral (e : Json) : List (String × String) :=
  (classify nodeFields "" e ++ classifyAt dependsOnFields "" e "depends_on").map
    fun f => ("ephemeral model " ++ nameOf "alias" e ++ ": " ++ f.1, f.2)

/-- 意味: モデルの、名前 `key` のフックの一覧（書かれた順）。 -/
def hooksOf (key : String) (e : Json) : List Json := (((configOf e).get? key).bind Json.items?).getD []

/-- 意味: フックが実行されるか。`transaction: false` のフックは、BigQuery のテーブル・ビュー・増分更新の
モデルでは実行されない。マテリアライズドビューでは実行されるので、そこに書いてあれば断る（`outsideHookProblems`）。 -/
def hookRuns (h : Json) : Bool := (h.get? "transaction").bind Json.bool? != some false

/-- 意味: モデルのテーブルの名前（SQL に書く形）。 -/
def relationOf (e : Json) : String := (e.getStr? "relation_name").getD ""

/-- 意味: フックの中の `model` の項目のうち、値を読むもの。dbt は、実行のとき、成果物に書かれた要素と同じ値を渡す。 -/
def modelKeys : List String := ["name", "alias", "schema", "database", "package_name", "unique_id", "resource_type"]

/-- The names a hook of the model can use. dbt collects every `ref` and `source` of a hook when it
parses the project, so that what they stand for is in `depends_on.nodes`, and refuses at run time a
reference that is not there. `this` has the parts of the relation as plain texts.

意味: モデル `e` のフックの中で使える名前。`ref` と `source` が指せるのは、`depends_on.nodes` に書かれたものだけである。 -/
def hookNames (ctx : Context) (e : Json) : HookNames :=
  { own := relationOf e
    parts := match relationParts "alias" e with
      | some p => [("database", p.1), ("schema", p.2.1), ("identifier", p.2.2), ("table", p.2.2), ("name", p.2.2), ("project", p.1), ("dataset", p.2.1)]
      | none => []
    refs := (ctx.hookRefs.filter fun x => (dependsOn e).contains x.1).map (·.2)
    sources := (ctx.hookSources.filter fun x => (dependsOn e).contains x.1).map (·.2)
    target := ctx.target
    model := modelKeys.filterMap fun k => (e.getStr? k).map (k, ·)
    shadowed := ctx.hookShadows }

/-- **The text of a hook that dbt sends**: the one of the artifact with its names replaced, and trimmed (`dbt/include/global_project/macros/materializations/hooks.sql`, line 8).

意味: 成果物に書かれたフック `raw` の、送られる文字列。名前を置き換え（`hookText`）、両端の空白を除いたもの。決められなければ「なし」。 -/
def hookSent (ctx : Context) (e : Json) (raw : String) : Option String := (hookText (hookNames ctx e) raw).map trimmed

/-- 意味: 名前 `key` のフックのうち実行されるものの SQL を、書かれた順に並べたもの。空白だけのものは、
dbt が送らないので除く。 -/
def hookSql (ctx : Context) (key : String) (e : Json) : List String :=
  (((hooksOf key e).filter hookRuns).filterMap fun h => (h.getStr? "sql").bind (hookSent ctx e)).filter
    (!blankText ·)

/-- 意味: 実行されるフックのうち、送られる SQL を成果物から決められないもの。 -/
def hookProblems (ctx : Context) (key : String) (e : Json) : List (String × String) :=
  ((hooksOf key e).filter hookRuns).filterMap fun h =>
    match h.getStr? "sql" with
    | none => some ("hook without SQL: config." ++ key, h.render)
    | some raw =>
      match hookSent ctx e raw with
      | none => some ("hook with Jinja whose value is not in the artifact: config." ++ key ++
          " (what is missing is the compiled text of the hook: dbt writes the hook as it stands in the project. Read are {{ this }}, {{ this.schema }} and the like, {{ ref('model') }}, {{ source('source', 'table') }}, for tables the model depends on, "
          ++ "{{ model.name }} and the like, '{{ invocation_id }}' as a whole string, {{ target.project }}, {{ target.schema }}, {{ target.name }}, if no macro or package of the project is named this, ref, source, target, model or invocation_id. Of target only what the artifact shows is read: "
          ++ "the project and the schema where the project writes a model or a seed without its own, or a model with schema: s is in <target schema>_s; the name if the compile was made with --target; "
          ++ "call a macro inside config() of the model file, where its text is written into the manifest (post_hook=my_macro(), without quotation marks), or move the statement into the model)", Json.quote raw)
      | some s => if wholeText s then
          if noStatement s then some ("hook without a statement: config." ++ key ++ " (dbt sends every hook as a job of its own, and BigQuery refuses a job that holds only comments or semicolons; remove the hook or write a statement into it)", Json.quote raw) else none
        else some ("SQL with an unterminated comment or quotation: config." ++ key, Json.quote raw)

/-- 意味: 契約を強制すると宣言されていること。 -/
def enforced (e : Json) : Bool := (((configOf e).get? "contract").bind (·.get? "enforced")).bind Json.bool? == some true

/-- 意味: SQL の文字列から、注釈と文字列リテラルを除いたもの。除いた所には空白を置く。逆引用符で囲んだ名前は残す。閉じていない引用符か注釈から後ろも、
見落とさないように、残す。

例: ``select 'a' from `p.d.t` -- from `p.d.old` `` では、最後の名前が消える。 -/
def uncommented (cs : List Char) : List Char :=
  (GoogleSql.Lex.lex cs).flatMap fun p => if p.kind == .comment || p.kind == .text then [' '] else p.chars

/-- 意味: SQL の、注釈と文字列の外にある語（大文字）。 -/
def statementWords (sql : String) : List String :=
  ((String.ofList ((uncommented sql.toList).map fun c => if c.isAlphanum || c == '_' then c.toUpper else ' ')).splitOn " ").filter (· ≠ "")

/-- 意味: モデルの `sql_header`。空白だけなら「なし」。 -/
def headerOf (e : Json) : Option String := ((configOf e).getStr? "sql_header").filter (!blankText ·)

/-- 意味: `sql_header` の語の並び（注釈と文字列の外、大文字）に、テーブルを変えうる文の語があること。一時的なテーブルと関数を作る文は、別のジョブで繰り返しても何も変えないので、当たらない。 -/
def headerWrites : List String → Bool
  | [] => false
  | "CREATE" :: "OR" :: "REPLACE" :: t :: rest => !["TEMP", "TEMPORARY"].contains t || headerWrites rest
  | "CREATE" :: t :: rest => !["TEMP", "TEMPORARY"].contains t || headerWrites rest
  | w :: rest => ["CREATE", "INSERT", "UPDATE", "DELETE", "MERGE", "TRUNCATE", "DROP", "ALTER", "RENAME", "UNDROP", "EXECUTE", "CALL", "EXPORT", "LOAD", "GRANT", "REVOKE"].contains w || headerWrites rest

#guard headerWrites (statementWords "create table t (a int64);") && !headerWrites (statementWords "create temp function f() as (1); declare x int64; -- insert")

/-- What dbt asks before it writes the view (`_should_create_latest_version_pointer`, dbt-core 1.12.8): a model with a version, the latest one,
and the setting, or the flag of the run where the setting says nothing. It writes none for an ephemeral model, which it does not run. A
value of another form counts as switched on.

意味: dbt が、モデル `e` のほかに、版の付かない名前のビューを書くこと。`byDefault` は、設定に書かれていないときの、実行の指定。 -/
def writesPointer (byDefault : Bool) (e : Json) : Bool :=
  e.getStr? "resource_type" == some "model" && !isEphemeral e &&
  match e.get? "version", e.get? "latest_version" with
  | some v, some l => !v.isNull && v.same l &&
    match (configOf e).get? "latest_version_pointer" with
    | none | some .null => byDefault
    | some (.bool b) => b
    | some p => match p.get? "enabled" with
      | none | some .null => byDefault
      | some (.bool b) => b
      | some _ => true
  | _, _ => false

/-- A header that dbt sends again after the table was written: what it reads may have changed, so its first run says nothing about the second.

意味: `sql_header` に、テーブルを読む句（`FROM`）があること。テーブルを読んで失敗しうるので、モデルのテーブルを書いた後にもう一度送ると、1 度目と違う終わり方をしうる。 -/
def headerReads (words : List String) : Bool := words.contains "FROM"

/-- BigQuery refuses a job that creates a view after a temporary function, also where the view does not use it ("Creating views with temporary
user-defined functions is not supported", observed 2026-12-26). A view of the model itself with such a header is refused by the translation (`viewStep`).

意味: `sql_header` の語の並びに、一時的な関数を作る文があること。 -/
def headerDefines : List String → Bool
  | [] => false
  | "TEMP" :: "FUNCTION" :: _ | "TEMPORARY" :: "FUNCTION" :: _ => true
  | _ :: rest => headerDefines rest

#guard headerReads (statementWords "assert not exists (select 1 from t);") && !headerReads (statementWords "declare x int64 default 1; -- from")
#guard headerDefines (statementWords "create or replace temp function f() as (1);") && !headerDefines (statementWords "create temp table t as select 1;")

/-- 意味: dbt が、クエリと同じジョブの中で宣言する変数の名前（大文字）。`_dbt_max_partition` と、パーティションを置き換えるときのもの。 -/
def toolVariables : List String := ["_DBT_MAX_PARTITION", "DBT_PARTITIONS_FOR_REPLACEMENT"]

/-- **What is sent once more, apart from the job that writes the table.** dbt sends two things besides the script the model of a run has:

* With an enforced contract, before every statement that creates a table or view: `<sql_header> select * from (<query>) as __dbt_sbq where false and … limit 0`,
  a job of its own, to learn the columns (`assert_columns_equivalent`). The query and the header are the ones of the script that follows and meet the same tables,
  so it can fail only as that script can, except for two things: the header must not change a table, and the variables that dbt declares in that script do not exist here.
  For a view this does not hold: the statement that creates it does not run the query, and the model charges a failure to those who read the view. That this query
  ends without an error is therefore part of the premise on the setting `contract`.
* For the latest version of a model, after its hooks: a view under the name without the version, made with every setting of the model but its hooks and
  `persist_docs`, so again with the `sql_header`. The tables may differ now, and no view can be created after a temporary function. A view cannot have
  `enable_change_history`; there dbt stops. The header of a materialized view is sent with this view only, so no other statement shows whether it runs.

Whether the flag of the run asks for the view is not in every artifact; a model for which only the setting is missing counts as one with the view.

意味: dbt が、テーブルを書くジョブとは別にもう一度送るもののために、対応範囲の外になる理由。`what` は、どのコンパイル結果のものか。契約を強制するモデルでは、
列を確かめる問い合わせ（`sql_header` とクエリからなる、別のジョブ）が、最新の版のモデルでは、版の付かない名前のビューを作る文（`sql_header` が付く）が送られる。 -/
def repeatProblems (what : String) (e : Json) : List (String × String) :=
  let header := (headerOf e).getD ""
  (if !enforced e then [] else
    (if headerWrites (statementWords header) then
      [("config.sql_header with a statement that can change a table, on a model with an enforced contract: dbt sends the header once more, before the query that compares the columns" ++ what, Json.quote header)] else []) ++
    ((toolVariables.filter fun v => (statementWords header ++ statementWords ((e.getStr? "compiled_code").getD "")).contains v).map fun v =>
      ("a variable that dbt declares, on a model with an enforced contract: dbt sends the query once more, on its own, to compare the columns, and there the variable is not declared" ++ what, v.toLower))) ++
  (if !writesPointer true e then [] else
    (if headerWrites (statementWords header) || headerReads (statementWords header) then
      [("config.sql_header with a statement that reads or changes a table, on the latest version of a model: dbt sends the header once more, with the view under the name without the version (latest_version_pointer.enabled: false writes no such view)" ++ what, Json.quote header)]
    else if headerDefines (statementWords header) then
      [("config.sql_header with a temporary function, on the latest version of a model: dbt sends the header once more, with the view under the name without the version, and BigQuery creates no view in a job that has a temporary function (latest_version_pointer.enabled: false writes no such view)" ++ what, Json.quote header)]
    else if kindOf e == .materializedView && header != "" then
      [("config.sql_header on the latest version of a materialized view: dbt sends the header only with the view under the name without the version (latest_version_pointer.enabled: false writes no such view)" ++ what, Json.quote header)] else []) ++
    (if ((configOf e).get? "enable_change_history").bind Json.bool? == some true then
      [("config.enable_change_history on the latest version of a model: dbt gives the setting to the view under the name without the version as well, and stops (latest_version_pointer.enabled: false writes no such view)" ++ what, "true")] else []))

/-- The text goes on behind the query, so that an open comment or quotation mark would take in what follows. BigQuery and the analyzer refuse such a statement.

意味: コンパイルされたクエリの、`/*` か引用符が閉じないもの。`what` は、どのコンパイル結果のものか。 -/
def openQuery (what : String) (e : Json) : List (String × String) :=
  ((e.getStr? "compiled_code").toList.filter (!wholeText ·)).map fun q => ("the query of the model with an unterminated comment or quotation" ++ what, Json.quote q)

/-- 意味: `sql_header` のうち、後ろに続く文と分けられないものと、もう一度送られるもののための理由（`repeatProblems`）。`what` は、どのコンパイル結果のものか。 -/
def headerProblems (what : String) (e : Json) : List (String × String) :=
  repeatProblems what e ++ openQuery what e ++
  match (configOf e).get? "sql_header" with
  | none | some .null => []
  | some (.str s) =>
    if blankText s || endsStatement s then
      if emptyStatement s then [("config.sql_header holds a semicolon and no statement, which BigQuery refuses" ++ what, Json.quote s)] else []
    else [("config.sql_header does not end with a semicolon, so it becomes part of the statement that follows" ++ what, Json.quote s)]
  | some v => [("config.sql_header is not a text" ++ what, v.render)]

/-- 意味: 列の記述の一覧（`columns` の組。書かれた順）。 -/
def columnEntries (e : Json) : List (String × Json) := ((e.get? "columns").getD .null).fields

/-- 意味: 制約の一覧に、種類 `kind` の制約があること。 -/
def hasConstraint (kind : String) (c : Json) : Bool :=
  (((c.get? "constraints").bind Json.items?).getD []).any fun x => x.getStr? "type" == some kind

/-- 意味: 列に書かれた制約を、dbt と同じ順で、列の横に書く形にしたもの。外部キーは含まない（`foreignProblems` が調べる）。 -/
def besideOf (c : Json) : List String :=
  (((c.get? "constraints").bind Json.items?).getD []).flatMap fun x =>
    if x.getStr? "type" == some "not_null" then ["not null"] else if x.getStr? "type" == some "primary_key" then [besideKey] else []

/-- 意味: 強制される契約の列の一覧（書かれた順）。契約を強制しなければ空。 -/
def contractOf (e : Json) : List ContractColumn :=
  if enforced e then
    (columnEntries e).map fun kv =>
      let name := (kv.2.getStr? "name").getD kv.1
      { name := if (kv.2.get? "quote").bind Json.bool? == some true then backquoted name else name
        dataType := (kv.2.getStr? "data_type").getD ""
        notNull := hasConstraint "not_null" kv.2
        beside := besideOf kv.2 }
  else []

/-- dbt writes `not_null`, `primary_key` and `foreign_key` into the statement, `unique` and `check` not at all for BigQuery. The primary key is analysed with the creating
statement (`keysOf`), a foreign key is not, because that needs the other table (`foreignProblems`). Nothing but names may stand in them.

意味: 制約一つが、キーの表（`constraintFields`）に合い、契約の意味を変えない形で書かれていること。文に書かれる主キーと外部キーでは、名前、列、参照先のどれも、名前だけからなる。 -/
def constraintOk (x : Json) : Bool :=
  let text (k : String) := (x.getStr? k).getD ""
  let names (k : String) := ((x.get? k).bind Json.strs?).getD []
  let plain := (text "name" == "" || nameText (text "name")) && (names "columns").all nameText
  (classifyObject constraintFields "" x).isEmpty &&
  match x.getStr? "type" with
  | some "not_null" => (text "expression").isEmpty
  | some "primary_key" => plain && (text "expression").isEmpty
  | some "foreign_key" => plain &&
      if text "to" != "" && !(names "to_columns").isEmpty then nameText (text "to") && (names "to_columns").all nameText
      else (text "expression").isEmpty || referenceText (text "expression")
  | some t => ["unique", "check"].contains t
  | none => false

/-- 意味: 制約の一覧のうち、種類が `kind` で、契約の意味を変えない形のもの。 -/
def constraintsOf (kind : String) (c : Json) : List Json :=
  (((c.get? "constraints").bind Json.items?).getD []).filter fun x => x.getStr? "type" == some kind && constraintOk x

/-- dbt writes the key of a column beside the column and gives it no name there; the key of a model may have one, and BigQuery refuses the statement then, as the analyzer does.

意味: 強制される契約の、モデルに書かれた主キーを、テーブルを作る文の、列の一覧の後に置く形にしたもの。列に書かれたものは、列の横に書く（`besideOf`）。強制しなければ空。

例: `primary key (id) not enforced`。 -/
def keysOf (e : Json) : List String :=
  if !enforced e then [] else
  (constraintsOf "primary_key" e).map fun x =>
    (match x.getStr? "name" with | none | some "" => "" | some n => "constraint " ++ n ++ " ") ++
      "primary key (" ++ ", ".intercalate (((x.get? "columns").bind Json.strs?).getD []) ++ ") not enforced"

/-- 意味: 強制される契約の外部キー。左はキーの列、右は制約。列に書かれたものでは、その列。 -/
def foreignKeys (e : Json) : List (List String × Json) :=
  if !enforced e || kindOf e == .view then [] else
  ((contractOf e).zip (columnEntries e)).flatMap (fun x => (constraintsOf "foreign_key" x.2.2).map ([x.1.name], ·)) ++
  (constraintsOf "foreign_key" e).map fun x => (((x.get? "columns").bind Json.strs?).getD [], x)

/-- 意味: 外部キーが参照するテーブルと、名前の挙がっている列の数。`REFERENCES` の後に、書かれたまま置かれるものでは、`(` の前と、括弧の中の名前の数。 -/
def foreignTarget (x : Json) : String × Nat :=
  let columns := ((x.get? "to_columns").bind Json.strs?).getD []
  match x.getStr? "to", columns with
  | some t, _ :: _ => if t.isEmpty then written else (t, columns.length)
  | _, _ => written
where
  written : String × Nat :=
    let ps := GoogleSql.Lex.lex ((x.getStr? "expression").getD "").toList
    (String.ofList ((ps.takeWhile (!·.is '(')).flatMap (·.chars)), ((ps.dropWhile (!·.is '(')).filter fun p => p.is ',').length + 1)

/-- 意味: 名前を、逆引用符を除き、大文字と小文字を区別せずに比べる形にしたもの。 -/
def bareName (s : String) : String := (String.ofList (s.toList.filter (· != '`'))).toLower

/-- BigQuery refuses a reference without a dataset (observed 2026-12-26), and dbt sets no default dataset.

意味: 強制される契約の制約のうち、BigQuery がどの実行でも受け付けないもの。1 つの列に 2 度書かれた NOT NULL、参照先にデータセットの無い外部キー、契約に無い列、列の無い外部キー、
参照先と数の合わない列。 -/
def foreignProblems (e : Json) : List (String × String) :=
  (if !enforced e || kindOf e == .view then [] else
    ((columnEntries e).filter fun kv => 1 < (constraintsOf "not_null" kv.2).length).map fun kv => ("two not_null constraints of one column, which BigQuery refuses", kv.1)) ++
  ((foreignKeys e).filter fun x => ((foreignTarget x.2).1.splitOn ".").length < 2).map (fun x => ("a foreign key that refers to a table without its dataset, which BigQuery refuses", x.2.render)) ++
  ((foreignKeys e).filter fun x => x.1.isEmpty || x.1.length != (foreignTarget x.2).2 || !x.1.all fun n => ((contractOf e).map (bareName ·.name)).contains (bareName n)).map fun x =>
    ("a foreign key whose columns are not columns of the contract, or not as many as those it refers to", x.2.render)

/-- dbt sets no default project for the statement, so BigQuery takes the project the job runs in. It is read as the project of the table; if the job runs in another one, the reference is to a
table of another project, or to none, and the statement fails (`GoogleSql.foreignText` asks to confirm that it does not).

意味: 強制される契約の外部キーを、文が加えるキーと同じ規則で確かめられる形にしたもの（`Translate.keyFault?`）。 -/
def foreignOf (e : Json) : List ForeignKey :=
  (foreignKeys e).map fun x =>
    let bare (cs : List Char) : String := String.ofList (cs.filter fun c => c != '`' && !c.isWhitespace)
    let to := bare (foreignTarget x.2).1.toList
    { name := (x.2.getStr? "name").getD "", columns := x.1.map (bare ·.toList)
      to := if (to.splitOn ".").length = 2 then ((e.getStr? "database").getD "") ++ "." ++ to else to
      refers := match x.2.getStr? "to", ((x.2.get? "to_columns").bind Json.strs?).getD [] with
        | some t, c :: cs => if t.isEmpty then written x.2 else (c :: cs).map (bare ·.toList)
        | _, _ => written x.2 }
where
  written (x : Json) : List String :=
    let inner := ((GoogleSql.Lex.lex ((x.getStr? "expression").getD "").toList).dropWhile (!·.is '(')).drop 1
    ((String.ofList (((inner.takeWhile (!·.is ')')).flatMap (·.chars)).filter fun c => c != '`' && !c.isWhitespace)).splitOn ",")

/-- 意味: 強制される契約の外部キーのうち、同じ名前が 2 度あるもの。BigQuery は、同じ名前の制約を 2 つ宣言する文を断る（2026-12-26 に観測）。列に書かれた制約の名前は、文に書かれないので数えない。 -/
def twiceNamed (e : Json) : List (String × String) :=
  if !enforced e || kindOf e == .view then [] else
    let names := ((constraintsOf "foreign_key" e).filterMap (·.getStr? "name")).map (LetterCase.letterKey ·) |>.filter (!·.isEmpty)
    if names.eraseDups.length = names.length then [] else [("two constraints of the enforced contract with one name, which BigQuery refuses", ", ".intercalate (names.map String.ofList))]

/-- 意味: 強制される契約のうち、送られる文を決められないもの。ビューでは、dbt は契約をクエリの列と比べるだけで、送る文には書かないので、
型の無い列だけを挙げる。 -/
def contractProblems (e : Json) : List (String × String) :=
  if !enforced e then [] else
    (if (columnEntries e).isEmpty then [("enforced contract without columns", "")] else []) ++
    (columnEntries e).flatMap (fun kv =>
      let type := ((kv.2.getStr? "data_type").getD "").toLower
      (if blankText type then [("column of an enforced contract without data_type", kv.1)] else []) ++
      if kindOf e == .view then [] else
      (if kv.1.contains '.' || (type.splitOn "struct").length > 1 || (type.splitOn "record").length > 1 then
        [("nested column in an enforced contract", kv.1 ++ " " ++ type)] else []) ++
      ((((kv.2.get? "constraints").bind Json.items?).getD []).filter (!constraintOk ·)).map fun x =>
        ("constraint in an enforced contract: columns." ++ kv.1, x.render)) ++
    if kindOf e == .view then [] else
    ((((e.get? "constraints").bind Json.items?).getD []).filter (!constraintOk ·)).map fun x =>
      ("constraint in an enforced contract", x.render)

/-- 意味: 分割の宣言が書かれていること。ビューでは使われない。 -/
def partitionDeclared (e : Json) : Bool :=
  kindOf e != .view && !unset (((configOf e).get? "partition_by").getD .null)

/-- 意味: 分割の宣言の、整数の範囲の値。数として書かれていなければ「なし」。 -/
def rangeOf (p : Json) : Option (String × String × String) :=
  (p.get? "range").bind fun r =>
    match r.get? "start", r.get? "end", r.get? "interval" with
    | some (.num a), some (.num b), some (.num c) => some (a, b, c)
    | _, _, _ => none

/-- 意味: モデルの分割の宣言。文字列の値は、dbt と同じく小文字にする。書かれていないか、読めないものは
「なし」（読めないものは `partitionProblems` が挙げる）。 -/
def partitionOf (e : Json) : Option PartitionSpec :=
  if !partitionDeclared e then none else
  ((configOf e).get? "partition_by").bind fun p =>
    (p.getStr? "field").map fun field =>
      { field := field.toLower
        dataType := ((p.getStr? "data_type").getD "date").toLower
        granularity := ((p.getStr? "granularity").getD "day").toLower
        range := rangeOf p }

/-- 意味: 分割の列の名前。設定では、逆引用符で囲んで書いてもよい。列の名前として読めなければ、書かれたまま。 -/
def partitionColumn (p : PartitionSpec) : String := (((clauseColumns p.field).filter (·.length == 1)).bind List.head?).getD p.field

/-- 意味: 分割の宣言が、パーティションを複製のジョブで置き換えるとしていること（`copy_partitions`）。 -/
def copiesPartitions (e : Json) : Bool :=
  partitionDeclared e && (((configOf e).get? "partition_by").bind (·.get? "copy_partitions")).bind Json.bool? == some true

/-- dbt reads `partition_by` with these types and stops when a value has another one (`PartitionConfig.parse`: "Could not parse partition config"); `null` is no text and
no truth value either. For a materialized view it leaves the last two members out first.

意味: 分割の宣言の項目のうち、dbt が受け付けない型の値を持つもの。例: `copy_partitions: 'true'` と `granularity: null`。 -/
def partitionTypeProblems (e : Json) : List (String × String) :=
  ((((configOf e).get? "partition_by").getD .null).fields).filterMap fun kv =>
    let bad (what : String) := some ("config.partition_by." ++ kv.1 ++ " is not " ++ what ++ ": dbt stops", kv.2.render)
    if ["data_type", "granularity"].contains kv.1 then if kv.2.str?.isSome then none else bad "a text"
    else if ["copy_partitions", "time_ingestion_partitioning"].contains kv.1 && kindOf e != .materializedView then if kv.2.bool?.isSome then none else bad "true or false"
    else if kv.1 == "range" then if kv.2.same .null || Json.isObj kv.2 then none else bad "a start, an end and an interval"
    else none

/-- 意味: 分割の宣言のうち、読めないものと、dbt か BigQuery がどの実行でも受け付けないもの（`partitionTypeProblems`、`rangeProblem`）。
常に作り直す増分更新のモデルでも、dbt は、`copy_partitions` に合わない方式なら、作り直す前に止まる。 -/
def partitionProblems (e : Json) : List (String × String) :=
  if !partitionDeclared e then [] else
  match partitionOf e with
  | none => [("config.partition_by names no field", (((configOf e).get? "partition_by").getD .null).render)]
  | some p =>
    (if ["date", "timestamp", "datetime", "int64"].contains p.dataType then [] else
      [("config.partition_by.data_type", Json.quote p.dataType)]) ++
    (if p.dataType == "int64" && p.range.isNone then
      [("config.partition_by of an int64 column without a range of numbers", "")] else []) ++
    (if p.dataType == "int64" then p.range.toList.filterMap fun (a, b, i) => (rangeTextProblem a b i).map fun why =>
      ("config.partition_by.range that BigQuery refuses (" ++ why ++ ")", a ++ ", " ++ b ++ ", " ++ i) else []) ++
    (if (configOf e).getStr? "materialized" == some "incremental" && alwaysRebuilt e && copiesPartitions e && strategyOf e != some "insert_overwrite" then
      [("config.partition_by.copy_partitions with a strategy other than insert_overwrite and microbatch: dbt stops, also with full_refresh: true", "true")] else []) ++
    partitionTypeProblems e

/-- 意味: 設定に書かれた文字列の一覧（無いか `null` なら空）。 -/
def listOf (k : String) (e : Json) : List String := (((configOf e).get? k).bind Json.strs?).getD []

/-- 意味: 増分更新のモデルの設定のうち、一覧でなければならないのに一覧でないものと、同時に書けないものと、除く列の名前の、
ASCII の外の、大文字と小文字のある文字（`DbtUpdate.updated`）と、`on_schema_change` の、dbt の知らない値。dbt が更新する列の設定を読むのは、方式が merge のときだけである。 -/
def listProblems (e : Json) : List (String × String) :=
  if kindOf e != .incremental then [] else
    (match (configOf e).get? "on_schema_change" with
      | none | some .null => []
      | some v => if ["ignore", "fail", "append_new_columns", "sync_all_columns"].any fun s => v.same (.str s) then [] else
        [("config.on_schema_change is none of ignore, fail, append_new_columns and sync_all_columns", v.render ++ "; dbt uses ignore in its place and only logs a warning")]) ++
    (["predicates", "incremental_predicates", "partitions", "merge_update_columns", "merge_exclude_columns"].filterMap
      fun k => match (configOf e).get? k with
        | none | some .null => none
        | some v => if isStrs v then none else some ("not a list of texts: config." ++ k, v.render)) ++
    if !["merge"].contains ((strategyOf e).getD "merge") then [] else
    (if (listOf "merge_update_columns" e).isEmpty || (listOf "merge_exclude_columns" e).isEmpty then [] else [Never.mergeColumns.on "dbt fails"]) ++
    ((listOf "merge_exclude_columns" e).filter (·.toList.any LetterCase.cased)).map fun c =>
      ("a name in config.merge_exclude_columns with a letter outside ASCII that has capital and small forms: which columns dbt leaves is not known", Json.quote c)

/-- 意味: `cluster_by` の列（文字列一つなら、それだけの一覧）。 -/
def clusterOf (e : Json) : List String :=
  match (configOf e).get? "cluster_by" with
  | some (.str s) => [s]
  | some v => (v.strs?).getD []
  | none => []

/-- dbt writes the column alone for days of a DATE, `date_trunc`, `datetime_trunc` or `timestamp_trunc` after the declared type, and
`range_bucket` for `int64`; each takes a column of the declared type only.

意味: モデルのテーブルを作る文の、`partition by` と `cluster by` が挙げる列。 -/
def layoutOf (e : Json) : List LayoutColumn :=
  ((partitionOf e).map fun p => (⟨partitionColumn p, [p.dataType.toUpper], some (p.dataType != "int64")⟩ : LayoutColumn)).toList ++ clusterColumns (clusterOf e)

/-- The objects inside a model whose keys are classified, with their tables and places.

意味: モデルの中の、規則がキーを調べるオブジェクトの一覧（キーの表、場所の名前、値）。`depends_on`、
`columns` の各列の記述、設定の `contract`、フック、`partition_by`（使われるとき）。

例: 2 つの列の記述を持つモデルでは、`depends_on` と `contract` と合わせて 4 つ。 -/
def nestedObjects (custom : Bool) (e : Json) : List (List Field × String × Json) :=
  (e.get? "depends_on").toList.map (dependsOnFields, "depends_on", ·) ++
  (columnEntries e).map (fun kv => (withCustom custom columnFields kv.2, "columns." ++ kv.1, kv.2)) ++
  ((configOf e).get? "contract").toList.map (contractFields, "config.contract", ·) ++
  (hooksOf "pre-hook" e).map (hookFields, "config.pre-hook", ·) ++
  (hooksOf "post-hook" e).map (hookFields, "config.post-hook", ·) ++
  if partitionDeclared e then ((configOf e).get? "partition_by").toList.map (partitionFields, "config.partition_by", ·)
  else []

/-- 意味: モデルの中のオブジェクト（`nestedObjects`）について、キーの表に照らして、対応範囲の外にある
理由を挙げる。

例: `partition_by` に `copy_partitions: true` があれば、（`config.partition_by.copy_partitions`、`true`）。 -/
def nestedUnsupported (custom : Bool) (e : Json) : List (String × String) :=
  (nestedObjects custom e).flatMap fun x => classifyObject x.1 x.2.1 x.2.2

/-- dbt writes the cluster columns, the partition column and its granularity into the creating
statement as they are (`Flowtract.Adapter.clauseWords`); for a view it writes none of them.

意味: テーブルを作る文にそのまま書かれる `cluster_by` と `partition_by` の値のうち、列の名前か、時間の単位として読めないもの。
列を一つも挙げない `cluster_by`（空の一覧など）も挙げる。dbt は、`null` でなければ、列の無い `cluster by` を書き、文は失敗する。
空の `partition_by` では、dbt 自身が失敗する。
マテリアライズドビューでは、dbt は、どちらも空なら書かない。`date` の列は、時間ごとには分割できない。

例: `cluster_by: "id options(…)"` と `cluster_by: []` は挙がる。`cluster_by: "a, b"` は挙がらない。 -/
def clauseProblems (e : Json) : List (String × String) :=
  if kindOf e == .view then [] else
  clusterProblems "config.cluster_by" (clusterOf e) ++
  (match (configOf e).get? "cluster_by" with
    | none | some .null | some (.str _) => []
    | some v => if kindOf e == .materializedView && unset v then [] else if (clusterOf e).isEmpty then
        [Never.clusterEmpty.on v.render] else []) ++
  (match (configOf e).get? "partition_by" with
    | none | some .null => []
    | some v => if unset v && kindOf e != .materializedView then [Never.partitionEmpty.on v.render] else []) ++
  match partitionOf e with
  | none => []
  | some p =>
    (if p.dataType == "date" && p.granularity == "hour" then
      [Never.dateByHour.on (Json.quote p.field)] else []) ++
    (if (clauseColumns p.field).any (·.length == 1) then [] else
      [("config.partition_by.field is not the name of one column", Json.quote p.field)]) ++
    (if p.dataType == "int64" || ["hour", "day", "month", "year"].contains p.granularity then [] else
      [("config.partition_by.granularity is none of hour, day, month and year", Json.quote p.granularity)])

/-- 意味: 0 より大きい数か、それを数字と 1 つまでの `.` だけで書いた文字列であること（`positiveText`）。例: `1.5`。`1.2.3`、`0`、`-1` は違う。 -/
def isPositive : Json → Bool
  | .num s | .str s => positiveText s
  | _ => false

/-- `INTERVAL x HOUR` in `TIMESTAMP_ADD` takes a whole number. With 0 BigQuery creates the table, and it is gone at once (2026-12-26).

意味: 1 以上の整数か、それだけを書いた文字列であること。例: `24`。`1.5` と `0` は違う。 -/
def isWhole : Json → Bool
  | .num s | .str s => countWord s
  | _ => false

/-- For a materialized view dbt computes the time itself (`timedelta(hours=…)`), which fails for a text; it passes 0, `false` and the empty text over.

意味: 値が、dbt がマテリアライズドビューの期限を計算できる 0 より大きい数か、読み飛ばすもの（0、`false`、空の文字列）であること。 -/
def isDuration : Json → Bool
  | .num s => positiveText s || !(s.toList.any fun c => c.isDigit && c != '0')
  | .str s => s == ""
  | .bool b => !b
  | _ => false

/-- 意味: 時間の数 `v` だけ後の時刻を、テーブルの期限にできるかどうか（`GoogleSql.expiryFits`）。整数でない数は、端数を切り捨てて調べ、0 になるものは調べない。実行の時点によって変わるなら「なし」。 -/
def hoursFit : Json → Option Bool
  | .num s | .str s => match (s.takeWhile (· != '.')).toNat? with
    | some (n + 1) => GoogleSql.expiryFits ((n + 1) * 3600)
    | _ => some true
  | _ => some true

/-- 意味: 真偽値か、それだけを書いた文字列であること。 -/
def isTruth : Json → Bool
  | .bool _ => true
  | .str s => ["true", "false"].contains s.toLower
  | _ => false

/-- dbt writes these values between `OPTIONS(` and `)` as they are, `kms_key_name` between single quotation marks. Labels, tags and descriptions are left out here: dbt writes
them as texts with escapes of its own. Which kind sends which option: `get_common_options`, `get_table_options`, `get_view_options` and `BigQueryOptionsConfig` of dbt-bigquery 1.12.5.

意味: 要素 `e` について、dbt が `OPTIONS` の中にそのまま書く設定の表。設定の名前、値がその形であるか、形の説明。種類ごとに、dbt が送る設定だけを挙げる。ビューでは期限だけ、マテリアライズドビュー
だけのものは、そこでだけである。`enable_refresh` が偽なら、dbt は更新の間隔と `max_staleness` を送らない。絞り込みの必須化は、`partition_by` があるときだけ送る。 -/
def optionShapes (e : Json) : List (String × (Json → Bool) × String) :=
  let key : String × (Json → Bool) × String :=
    ("kms_key_name", fun v => (v.str?).any fun s => quotedOnce '\'' s && GoogleSql.keyText s, "the name of a key, such as projects/p/locations/l/keyRings/r/cryptoKeys/k, without quotation marks and backslashes")
  let written (k : String) := !(((configOf e).get? k).getD .null).isNull
  if kindOf e == .view then [("hours_to_expiration", fun v => isWhole v && hoursFit v != some false, "a whole number of hours greater than 0, written with digits only, that ends before the year 10000")]
  else if kindOf e == .materializedView then
    [("hours_to_expiration", fun v => isDuration v && hoursFit v != some false, "a number of hours greater than 0, without quotation marks, that ends before the year 10000: dbt computes with it"), key, ("enable_refresh", isTruth, "true or false")] ++
      (if ((configOf e).get? "enable_refresh").any (fun v => v.bool? == some false || (v.str?).any (·.toLower == "false")) then [] else
        [("refresh_interval_minutes", isPositive, "a number greater than 0"),
          ("max_staleness", fun v => (v.str?).any (optionFits "max_staleness"), OptionKind.interval.form)]) ++
      [("expiration_timestamp", fun v => (v.str?).any (optionFits "expiration_timestamp"), OptionKind.instant.form)]
  else
    [("hours_to_expiration", fun v => isWhole v && hoursFit v != some false, "a whole number of hours greater than 0, written with digits only, that ends before the year 10000"), key, ("enable_change_history", isTruth, "true or false")] ++
      if written "partition_by" then [("require_partition_filter", isTruth, "true or false")] else []

/-- 意味: `optionShapes` の設定のうち、Flowtract が計算しない値が書かれているものについて、外で確認する事実。 -/
def optionPremises (e : Json) : List (String × String) :=
  (optionShapes e).flatMap fun x => if ["max_staleness", "expiration_timestamp"].contains x.1 then
    ((configOf e).getStr? x.1).toList.flatMap (computedPremises ("config." ++ x.1) x.1)
    else if x.1 == "hours_to_expiration" then
      (((configOf e).get? x.1).filter fun v => (hoursFit v).isNone).toList.map fun v => ("config." ++ x.1, GoogleSql.computedOption "expiration_timestamp" ("the time " ++ v.render ++ " hours after the start"))
    else []

/-- 意味: dbt が `OPTIONS` の中にそのまま書く設定のうち、決まった形でないもの。 -/
def optionProblems (e : Json) : List (String × String) :=
  (optionShapes e).filterMap fun x =>
    match (configOf e).get? x.1 with
    | none | some .null => none
    | some v => if x.2.1 v then none else some ("config." ++ x.1 ++ " is not " ++ x.2.2, v.render)

/-- dbt asks for the truth of the value, as Python has it.

意味: 設定 `key` が書かれていて、空（`null`、`false`、0、空の文字列、空の一覧）でないこと。文字列の `"false"` は、空でない。 -/
def switchedOn (key : String) (c : Json) : Bool :=
  match c.get? key with
  | none | some .null | some (.bool false) | some (.str "") | some (.arr []) | some (.obj []) => false
  | some (.num n) => (n.toList.takeWhile fun c => c != 'e' && c != 'E').any fun c => '1' ≤ c && c ≤ '9'
  | some _ => true

/-- dbt asks for the truth of the value, as Python has it, so that the text `"true"`, and `"false"` too, switches it on (`persist_column_docs`, dbt-core 1.12.8).

意味: dbt が、列の説明を書き込むこと。`persist_docs.columns` が空でなく、記述された列がある。 -/
def writesColumnDocs (e : Json) : Bool := ((configOf e).get? "persist_docs").any (switchedOn "columns") && !(columnEntries e).isEmpty

/-- For a materialized view dbt takes the `description` of `config` only, if `persist_docs` is not empty. The description of an ordinary view and of a table is that of the model.

意味: dbt が、テーブルかビューを作る文の `OPTIONS` に書く説明。書かなければ「なし」。 -/
def writtenDescription (e : Json) : Option String :=
  if kindOf e == .materializedView then if switchedOn "persist_docs" (configOf e) then (configOf e).getStr? "description" else none
  else if ((configOf e).get? "persist_docs").any (switchedOn "relation") then e.getStr? "description" else none

/-- For every kind dbt sends the description of the model through the API too, after it has made the table or view (`persist_docs` and `alter_relation_comment`, adapters.sql). For a materialized view that is another text than the one in `OPTIONS`.

意味: dbt が書き込む、テーブルかビューの説明の一覧。作る文に書くものと、作ったあとに API で送るもの。同じものは 1 度だけ。 -/
def sentDescriptions (e : Json) : List String :=
  ((writtenDescription e).toList ++ if ((configOf e).get? "persist_docs").any (switchedOn "relation") then (e.getStr? "description").toList else []).eraseDups

/-- `json.dumps` of Python, without the quotation marks around it: `sql_escape` of dbt-bigquery. A character above U+FFFF becomes the two halves of a surrogate pair,
`\ud83d\ude00`; GoogleSQL refuses a half, and so does the analyzer, which reads this text in the creating statement. Every other escape means the same character in GoogleSQL.

意味: 文字列 `s` を、JSON の文字列の書き方に直したもの。ASCII の印字できる文字のほかは、`\u` と 16 進の 4 桁で書く。 -/
def jsonEscaped (s : String) : String :=
  let unit (n : Nat) : List Char := '\\' :: 'u' :: [n / 4096 % 16, n / 256 % 16, n / 16 % 16, n % 16].map Nat.digitChar
  String.ofList (s.toList.flatMap fun c =>
    let n := c.toNat
    if c == '"' then ['\\', '"'] else if c == '\\' then ['\\', '\\'] else if c == '\n' then ['\\', 'n'] else if c == '\r' then ['\\', 'r'] else if c == '\t' then ['\\', 't']
    else if n == 8 then ['\\', 'b'] else if n == 12 then ['\\', 'f'] else if 32 ≤ n && n < 127 then [c]
    else if n < 65536 then unit n else unit (55296 + (n - 65536) / 1024) ++ unit (56320 + (n - 65536) % 1024))

#guard jsonEscaped "a\"b\\\n注😀" == "a\\\"b\\\\\\n\\u6ce8\\ud83d\\ude00"

/-- The analyzer refuses the halves of a surrogate pair too; the rule stands here so that the reason names the setting and the way out.

意味: `persist_docs` が書き込む説明のうち、BigQuery が許す長さを超えるものと、dbt が GoogleSQL の文字列として書けない文字（U+FFFF より後ろの文字。絵文字など）のあるもの。列の説明は API で付くので、どの文字でもよい。
マテリアライズドビューの列の説明も挙げる。dbt は、どの種類でも、作ったあとに `update_table` でスキーマを送る（`persist_docs`、`update_columns`、dbt-bigquery 1.12.5）が、BigQuery は、マテリアライズドビューではそれを拒む
（2026-12-28 に、API で 1 度観測した）。 -/
def docProblems (e : Json) : List (String × String) :=
  let columns := if ((configOf e).get? "persist_docs").any (switchedOn "columns") then (columnEntries e).filterMap (·.2.getStr? "description") else []
  (((sentDescriptions e).filter (GoogleSql.descriptionTooLong false)).map fun s =>
      ("the description is longer than the 16,384 characters BigQuery allows for a table, and persist_docs writes it", toString s.length)) ++
  (if kindOf e == .materializedView && writesColumnDocs e then
    [Never.materializedColumnDocs.on (toString (columnEntries e).length ++ " columns")] else []) ++
  ((columns.filter (GoogleSql.descriptionTooLong true)).map fun s =>
      ("the description of a column is longer than the 1,024 characters BigQuery allows, and persist_docs.columns writes it", toString s.length)) ++
  ((writtenDescription e).toList.filter fun s => s.toList.any fun c => decide (0xFFFF < c.val)).map fun s =>
    ("the description has a character above U+FFFF (an emoji, a rare character) and persist_docs.relation is on: dbt writes it as an escape that BigQuery refuses, and the statement that creates the table fails; leave the character out, or switch persist_docs.relation off", Json.quote s)

/-- 意味: モデルに付けるラベル。書かれた設定の名前（`labels` か、`labels_from_meta` があれば `meta` も）と、キーと値。同じキーなら `labels` が優先する。 -/
def labelsOf (e : Json) : List (String × String × Json) :=
  let of (key : String) := (((configOf e).get? key).getD .null).fields
  let added := if switchedOn "labels_from_meta" (configOf e) && (kindOf e != .materializedView || writesPointer true e) then (of "meta").filter fun kv => !(of "labels").any (·.1 == kv.1) else []
  (of "labels").map (("labels", ·)) ++ added.map (("meta", ·))

/-- `OPTIONS(labels = [('key', 'value')])` takes pairs of texts, and so does `tags`. dbt writes another value as Python prints it: a number, `True`,
`None`, a list. BigQuery refuses such a list. A text is written as Python prints it as well, in the quotation marks that need the fewest escapes; the escapes
it uses (`\\`, `\'`, `\n`, `\r`, `\t`, `\x`, `\u`, `\U`) mean the same characters in GoogleSQL, so every text arrives as it is. The `meta` of a
materialized view is not written with it, but with the view for its latest version.

意味: テーブルのラベル（`labels`。`labels_from_meta` があれば `meta` も）とタグ（`resource_tags`）のうち、値が文字列でないものと、
ラベルのうち、キーか値が BigQuery の許さないもの（`labelText`）と、タグのうち、キーが `tagKeyText` の形でないものと、ラベルが 64 個を超えること。dbt はそのまま `OPTIONS` に書くので、テーブルを作る文が失敗する。

例: `labels: {priority: 1}` では、`labels.priority`。`labels: {priority: '1'}` なら、空。`labels: {team: 'Sales Team'}` では、`labels.team`。 -/
def labelProblems (e : Json) : List (String × String) :=
  let of (key : String) := (((configOf e).get? key).getD .null).fields
  let labels := labelsOf e
  (if labels.length ≤ 64 then [] else [("more labels on a table than the 64 BigQuery allows (config.labels, config.meta with labels_from_meta)", toString labels.length)]) ++
  (labels ++ (of "resource_tags").map (("resource_tags", ·))).filterMap fun x =>
    match x.2.2.str? with
    | some v =>
      if x.1 == "resource_tags" then
        if GoogleSql.tagKeyText x.2.1 && GoogleSql.tagText v then none else
          some ("a tag of the table that BigQuery does not know by this name, so that the statement creating the table fails; write the project or the organization of the key before it, such as shop-project/env, and the short name of a value: config.resource_tags." ++ x.2.1, x.2.2.render)
      else if (GoogleSql.labelText true x.2.1 && GoogleSql.labelText false v) then none else
        some ("a label of the table that BigQuery does not allow, so that the statement creating the table fails: " ++ GoogleSql.labelRule ++ "; write it so" ++
          (if x.1 == "meta" then ", or switch labels_from_meta off" else "") ++ ": config." ++ x.1 ++ "." ++ x.2.1, x.2.2.render)
    | none =>
      some ("a label or tag of the table whose value is no text: dbt writes it into OPTIONS as it is, and BigQuery refuses the statement; write the value in quotation marks" ++
        (if x.1 == "meta" then ", or switch labels_from_meta off" else "") ++ ": config." ++ x.1 ++ "." ++ x.2.1, x.2.2.render)

/-- 意味: 末尾の空白、改行、ASCII の外の文字を除いたもの。dbt は、文字列一つの `unique_key` を、末尾の空白を除いてから書くので、注釈を終わらせる改行も消える。
dbt が空白とみなす文字は ASCII の外にもあるので、ASCII の外の文字は、どれも除いて調べる。 -/
def trailTrimmed (s : String) : String := String.ofList (s.toList.reverse.dropWhile fun c => c.val ≤ 32 || c.val ≥ 127).reverse

#guard trailTrimmed "order_id -- the key\n" == "order_id -- the key" && trailTrimmed " a" == " a"

/-- 意味: モデルの宣言のうち、dbt が文に書き入れる文字列（書き入れるとおりの形）。書かれた設定の名前と組にして並べる。 -/
def writtenTexts (e : Json) : List (String × String) :=
  (if kindOf e != .incremental then [] else
    (match DeclaredKey.ofJson ((configOf e).get? "unique_key") with
      | .text s => if s.isEmpty then [] else [("config.unique_key", trailTrimmed s)]
      | .columns names => names.map ("config.unique_key", ·)
      | _ => []) ++
    ["predicates", "incremental_predicates", "partitions", "merge_update_columns"].flatMap fun k => (listOf k e).map ("config." ++ k, ·))

/-- For every kind of model dbt first sends a query of its own, `select cast(null as <data_type>) as <name>, …`, to compare the columns; for a table it writes both into the creating statement too.

意味: 強制される契約の列のうち、名前が名前だけでないものと、型が 1 つの型として読めないもの。dbt は、ビューでも、名前と型を確認の問い合わせにそのまま書く。 -/
def contractTextProblems (e : Json) : List (String × String) :=
  ((contractOf e).filter (!nameText ·.name)).map (fun c => ("the name of a column of an enforced contract is not a name", Json.quote c.name)) ++
  ((contractOf e).filter (!typeText ·.dataType)).map fun c => ("the data_type of a column of an enforced contract is not one type: columns." ++ c.name, Json.quote c.dataType)

/-- 意味: `partition_expiration_days` の値のうち、0 より大きい数でも、それだけを書いた文字列でもないもの。dbt は値をそのまま OPTIONS の中に書くので、ほかの設定を
書き足す文字列でありうる。日付か時刻で分割しないテーブルに書かれた期限も挙げる。BigQuery は、テーブルを作るその文を拒む（2026-12-26 に観察した）。ビューでは、どちらの種類でも送られない。 -/
def expiryProblems (e : Json) : List (String × String) :=
  if kindOf e == .view || kindOf e == .materializedView then [] else
  match (configOf e).get? "partition_expiration_days" with
  | none | some .null => []
  | some v => (if isPositive v then [] else [("config.partition_expiration_days is not a number greater than 0", v.render)]) ++
      if (partitionOf e).any (·.dataType != "int64") then [] else
        [("config.partition_expiration_days for a table that config.partition_by does not partition by a date or a time: BigQuery refuses the statement that creates the table", v.render)]

/-- 意味: 強制される契約の列。どれかの名前か型が決まった形でなければ（`contractTextProblems` が断る）、空。 -/
def plainContract (e : Json) : List ContractColumn :=
  if (contractOf e).all fun c => nameText c.name && typeText c.dataType then contractOf e else []

/-- The expiration of a materialized view with `hours_to_expiration` is a time that dbt computes itself; it is not in this text (`hoursFit` is its rule).

意味: dbt が、テーブルかビューを作る文の `OPTIONS` に書く設定の、名前と値の文字列。断られる値のもの（`optionProblems`、`labelProblems`、`expiryProblems`）は除く。 -/
def optionsOf (e : Json) : List (String × String) :=
  let text : Json → String := fun | .str s => s | v => v.render
  let shaped (k : String) : Option String :=
    (((configOf e).get? k).filter fun v => !v.isNull && (optionShapes e).any fun x => x.1 == k && x.2.1 v).map text
  let pairs (l : List (String × Json)) : String := "[" ++ ", ".intercalate (l.map fun kv => "('" ++ kv.1 ++ "', '" ++ text kv.2 ++ "')") ++ "]"
  let tags := (((configOf e).get? "resource_tags").getD .null).fields
  let as (name : String) (v : Option String) : List (String × String) := v.toList.map (name, ·)
  (if kindOf e == .materializedView then [] else as "expiration_timestamp" ((shaped "hours_to_expiration").map ("TIMESTAMP_ADD(CURRENT_TIMESTAMP(), INTERVAL " ++ · ++ " hour)"))) ++
    as "description" ((if (docProblems e).isEmpty then writtenDescription e else none).map ("\"\"\"" ++ jsonEscaped · ++ "\"\"\"")) ++
    (if (labelProblems e).isEmpty then
      (if (labelsOf e).isEmpty then [] else [("labels", pairs ((labelsOf e).map (·.2)))]) ++ if tags.isEmpty then [] else [("tags", pairs tags)] else []) ++
    as "kms_key_name" ((shaped "kms_key_name").map ("'" ++ · ++ "'")) ++
    (if (expiryProblems e).isEmpty && kindOf e != .view && kindOf e != .materializedView then
      as "partition_expiration_days" ((((configOf e).get? "partition_expiration_days").filter (!·.isNull)).map text) else []) ++
    (["require_partition_filter", "enable_change_history", "enable_refresh", "refresh_interval_minutes", "max_staleness", "expiration_timestamp"].flatMap fun k => as k (shaped k))

/-- 意味: モデルか `snapshot` のテーブルかビューを作る文の、分割とクラスタ化の句。断られる句（`partitionProblems`、`clusterProblems`）は除く。ビューには書かれない。 -/
def clausesOf (e : Json) : String :=
  if kindOf e == .view then ""
  else storedAs (if (partitionProblems e).isEmpty then (partitionOf e).map (·.clause) else none) ((clusterOf e).filter fun s => (clauseColumns s).isSome)

/-- 意味: 設定に書かれた `partition_expiration_days` の値。書かれていないか null なら空。 -/
def expirationDays (e : Json) : List Json :=
  ((configOf e).fields.filter fun kv => kv.1 == "partition_expiration_days" && !kv.2.same .null).map (·.2)

/-- 意味: モデルか `snapshot` に設定する期限で、どの行が消えうるか。分割は、日付か時刻の列によるもの（`partition_by` の `field` と `granularity`）だけを使う。分割か日数が
読めなければ、どの行も消えうる。 -/
def expiryOf (e : Json) : Schema.Expiry :=
  match expirationDays e with
  | [] => .never
  | [.num d] | [.str d] =>
    .ofDays ((partitionOf e).bind fun p =>
      if ["date", "timestamp", "datetime"].contains p.dataType then (Schema.PartitionUnit.ofName? p.granularity).map (partitionColumn p, ·) else none) (some d)
  | _ => .anyRow

/-- The materialization of a materialized view also runs the hooks with `transaction: false` (`materialized_view_setup` and
`materialized_view_teardown` of dbt-adapters), before and after the others, and sends a statement `commit;` before each group. BigQuery fails
with it, because no transaction is open (observed on 2026-12-28).

意味: マテリアライズドビューの、`transaction: false` のフック。表・ビュー・増分更新と違って dbt が実行するので、断る理由になる。 -/
def outsideHookProblems (e : Json) : List (String × String) :=
  if kindOf e = .materializedView then
    (["pre-hook", "post-hook"].flatMap fun key => ((hooksOf key e).filter (!hookRuns ·)).map fun h =>
      ("a hook with transaction: false of a materialized view, before which dbt sends a statement `commit;` that BigQuery refuses, also when the hook is empty; remove the hook, or leave transaction: false out: config." ++ key, h.render))
  else []

/-- 意味: 要素 `e` の `grants` のために dbt が送る GRANT の、対象の種類（dbt-bigquery 1.12.5 の `apply_grants.sql` は `on {{ relation.type }}` と書く）。 -/
def grantKind (e : Json) : String :=
  if e.getStr? "resource_type" = some "function" then "FUNCTION" else
  match kindOf e with
  | .view => "VIEW"
  | .materializedView => "MATERIALIZED VIEW"
  | _ => "TABLE"

/-- 意味: `grants` の、1 つの役割に書かれた相手の一覧。文字列か、文字列の配列か、`null` でなければ「なし」。 -/
def granteesOf (v : Json) : Option (List String) :=
  match v with
  | .null => some []
  | .str s => some [s]
  | .arr xs => xs.mapM Json.str?
  | _ => none

/-- **dbt writes the users of a role into its SQL as they are**, each between double quotation marks.

意味: `grants` の相手の文字列に、引用符 `"` も `\` も制御文字も無いこと。 -/
def granteePlain (s : String) : Bool := s.toList.all fun c => c != '"' && c != '\\' && 32 ≤ c.toNat && c.toNat != 127

/-- 意味: 設定 `grants` の、役割と書かれた値の組。書かれていなければ空。 -/
def grantsOf (e : Json) : List (String × Json) := (((configOf e).get? "grants").getD .null).fields

/-- For a new table dbt sends one GRANT per role that names someone. For a table that is there it compares with the present rights, takes away what the setting
does not name (`revokePremise`, also for a role without a name), and gives only what is missing. Which of these a run sends is not in the artifact, so that the rule for GRANT in
a script (`GoogleSql.Tree.grantRefusal`) is asked for every role that names someone, and for the type of the resource whenever a role is written.

意味: 設定 `grants` のうち、断るもの。役割と、与える相手の一覧の組として読めないもの、文書が対象として挙げない種類のもの、スクリプトの GRANT が断る役割。 -/
def grantProblems (e : Json) : List (String × String) :=
  match (configOf e).get? "grants" with
  | none | some .null => []
  | some v =>
    if !v.isObj then [("config.grants is not a list of roles", v.render)] else
    let kind := grantKind e
    if !v.fields.isEmpty && !GoogleSql.Tree.grantKinds.contains kind then ((GoogleSql.Tree.grantRefusal kind []).toList.map fun r => ("config.grants", r.1)) else
    v.fields.filterMap fun kv => match granteesOf kv.2 with
      | none => some ("config.grants does not name the users of a role as texts", kv.2.render)
      | some [] => (GoogleSql.Tree.roleNameReason kv.1).map fun r => ("config.grants", r)
      | some who => match who.find? (!granteePlain ·) with
        | some w => some ("config.grants names a user with a quotation mark, a backslash or a control character, which would change the SQL that dbt sends", w.quote)
        | none => (GoogleSql.Tree.grantRefusal kind [kv.1]).map fun r => ("config.grants", r.1)

/-- **What dbt puts into its GRANT cannot leave its quotation marks**, where nothing is refused.

題名: 断る理由の無い `grants` では、相手のある役割の名前に逆引用符も空白も `;` も無く、相手の文字列に引用符も `\` も無い

変数:
* `e` — dbt のノードの要素
* `kv` — 設定 `grants` の、役割と書かれた値の組
* `who` — その役割を与える相手の一覧。例: `user:a@example.com` -/
theorem grants_plain {e : Json} (h : grantProblems e = []) {kv : String × Json} (hkv : kv ∈ grantsOf e) {who : List String}
    (hw : granteesOf kv.2 = some who) (ne : who ≠ []) :
    ('`' ∉ kv.1.toList ∧ ' ' ∉ kv.1.toList ∧ ';' ∉ kv.1.toList) ∧ ∀ w ∈ who, '"' ∉ w.toList ∧ '\\' ∉ w.toList := by
  unfold grantsOf at hkv
  unfold grantProblems at h
  split at h
  · rename_i hg; rw [hg] at hkv; cases hkv
  · rename_i hg; rw [hg] at hkv; cases hkv
  · rename_i v _ hg
    rw [hg] at hkv
    dsimp only at h
    split at h
    · cases h
    split at h
    · rename_i hk
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
      simp only [GoogleSql.Tree.grantRefusal, hk.2, Bool.not_false, ite_true] at h
      cases h
    have hx := List.filterMap_eq_nil_iff.1 h kv hkv
    rw [hw] at hx
    split at hx
    · rename_i hc; cases hc
    · rename_i hc; cases hc; exact absurd rfl ne
    rename_i hc
    cases hc
    split at hx
    · cases hx
    rename_i hf
    refine ⟨(GoogleSql.Tree.grantRefusal_plain (Option.map_eq_none_iff.1 hx) kv.1 (List.mem_singleton.2 rfl)).2, fun w hm => ?_⟩
    have ok := List.find?_eq_none.1 hf w hm
    simp only [Bool.not_eq_true', Bool.not_eq_false] at ok
    have all := List.all_eq_true.1 ok
    exact ⟨fun hq => absurd (all _ hq) (by decide), fun hq => absurd (all _ hq) (by decide)⟩

/-- 意味: 設定 `grants` のために dbt が役割ごとに送る GRANT について、外で確認する事実。スクリプトの GRANT と同じ文（`GoogleSql.Tree.grantNotes`）。 -/
def grantPremises (e : Json) : List (String × String) :=
  (grantsOf e).flatMap fun kv => match granteesOf kv.2 with
    | none | some [] => []
    | some who => (GoogleSql.Tree.grantNotes (some ("config.grants of " ++ nameOf "alias" e)) [kv.1] (fun all => who.map (GoogleSql.Tree.shownString all))
        (grantKind e ++ " " ++ nameOf "alias" e)).map ("config.grants", ·)

/-- `_update_column_dict` of dbt-bigquery 1.12.5 writes `policyTags` together with the description.

意味: 列の説明とともに、dbt が列のポリシータグを書き込むことについて、外で確認する事実。 -/
def columnDocsPremise : String :=
  "After the table or view is written, dbt writes the descriptions of the documented columns and with them their policy tags: those that policy_tags names, and none where it names none. The stored rows are unchanged, but which values a reader sees can change. Confirm outside that BigQuery accepts this, and that the readers, the later models among them, can read the columns unmasked."

/-- 意味: `persist_docs` が列の説明を書き込み、記述された列があるときの、外で確認する事実。マテリアライズドビューでは、前提にせず断る（`docProblems`）。 -/
def columnDocsPremises (e : Json) : List (String × String) :=
  if kindOf e != .materializedView && writesColumnDocs e then
    [("config.persist_docs", columnDocsPremise)] else []

/-- 意味: 最新の版のために dbt が書くビューの、テーブル名の部分。設定 `latest_version_pointer` の `alias`、書かれていなければモデルの名前。 -/
def pointerLeaf (e : Json) : String :=
  let given := (((((configOf e).get? "latest_version_pointer").bind (·.getStr? "alias")).getD "").trimAscii).toString
  if given.isEmpty then (e.getStr? "name").getD "" else given

/-- 意味: 版のあるモデルで、最新の版のためのビューの名前（`pointerLeaf`）が、そのまま引用符の間に書ける名前でないこと。dbt は、その名前でビューを作る文を送る。 -/
def pointerTextProblems (e : Json) : List (String × String) :=
  if ((e.get? "version").getD .null).isNull || leafOk (pointerLeaf e) then [] else
    [("the name of the view for the latest version is no plain name", Json.quote (pointerLeaf e))]

/-- The analysed CREATE statement of the model shows the primary key of its contract, but not the foreign keys (`foreignOf`), so what a hook does to keys cannot be judged beside those.

意味: 強制される契約が外部キーを宣言するモデルの、キーか制約という語か、列を消すか名前か型を変える語のあるフックと、計算した文か手続きを実行するフック。 -/
def hookKeyProblems (ctx : Context) (e : Json) : List (String × String) :=
  if (foreignKeys e).isEmpty then [] else
    ((hookSql ctx "pre-hook" e ++ hookSql ctx "post-hook" e).filter fun s =>
      let has := (statementWords s).contains
      ["KEY", "CONSTRAINT", "EXECUTE", "CALL"].any has || (has "COLUMN" && ["DROP", "RENAME", "DATA"].any has)).map fun s =>
      ("a hook about keys or about the name, the type or the presence of a column, or one that runs a computed text or a procedure, beside a foreign key of the enforced contract; declare the keys in the hooks only, or leave these statements out", Json.quote s)

/-- BigQuery refuses a reference to a table without a primary key (observed 2026-12-26). dbt creates such a table with a key only if its contract or a hook says so.

意味: 強制される契約の外部キーのうち、このプロジェクトの、主キーを宣言しないモデルのテーブルか、ビューを参照するもの。主キーの宣言は、強制される契約か、キーという語のあるフックにあるとみなす。ほかの
テーブルについては、外で確認する事実にする（`Translate.keyPremises`）。 -/
def keylessProblems (ctx : Context) (e : Json) : List (String × String) :=
  ((foreignKeys e).filter fun x =>
    let target := bareName (foreignTarget x.2).1.trimAscii.toString
    ctx.views.any (fun v => (ctx.names.lookup v.1).any fun n => bareName n == target) || ctx.tables.any fun t =>
      (kindOf t.2 == .table || kindOf t.2 == .incremental) && bareName (relationOf t.2) == target && (keysOf t.2).isEmpty && (contractOf t.2).all (·.keyApart.isEmpty) &&
        !(hookSql ctx "pre-hook" t.2 ++ hookSql ctx "post-hook" t.2).any fun s => (statementWords s).contains "KEY").map fun x =>
    ("a foreign key that refers to a view, or to a model without a primary key, which BigQuery refuses; declare a primary key in the enforced contract of that model, which has to make a table", x.2.render)

/-- 意味: 強制される契約の外部キーのうち、このプロジェクトのモデル、シード、`snapshot` が作るテーブルを、依存先に挙げないまま参照するもの。どちらが先に作られるかが決まらない。 -/
def unorderedProblems (ctx : Context) (e : Json) : List (String × String) :=
  let own := bareName (relationOf e)
  let deps := (depsOf ctx e).map bareName
  ((foreignOf e).filter fun k => bareName k.to != own && !deps.contains (bareName k.to) &&
    ctx.names.any fun n => ["model.", "seed.", "snapshot."].any (fun p => n.1.startsWith p) && bareName n.2 == bareName k.to).map fun k =>
      ("a foreign key to a table that the project makes, on which the model does not depend, so that nothing fixes which is made first; write to: ref('model') in the constraint", k.to)

/-- dbt-bigquery 1.12.5 writes the rows to delete as `datetime_trunc(column, unit) in unnest(…)` for a DATETIME column and as `(column - MOD(column - start, interval)) in unnest(…)`
for a range of integers (`PartitionConfig.render_wrapped`). BigQuery was seen to refuse them on a table that requires a filter: by day and the range on 2026-12-26, by hour, month and
year on 2026-12-27, one statement each. Other forms were accepted or not tried, and stay with the premise (`filterPremise`).

意味: 絞り込みが必須の増分更新のモデルが、分割の置き換え（`insert_overwrite` か `microbatch`）で送る MERGE を、BigQuery が絞り込みの無い文として拒むこと。`partitions` も `copy_partitions` も無く、
分割が、DATETIME の列によるもの（時、日、月、年のどれでも）か、幅が 1 でない整数の範囲であるとき。 -/
def overwriteProblems (e : Json) : List (String × String) :=
  if kindOf e == .incremental && ["insert_overwrite", "microbatch"].contains ((strategyOf e).getD "") && (listOf "partitions" e).isEmpty && !copiesPartitions e &&
      ((configOf e).get? "require_partition_filter").bind Json.bool? == some true then
    ((partitionOf e).toList.filter fun p => p.dataType == "datetime" || p.dataType == "int64" && p.range.any (·.2.2 != "1")).map fun p =>
      ("config.require_partition_filter with a replacement of partitions: BigQuery was seen to refuse the MERGE dbt sends for a DATETIME column and for a range of integers with an interval other than 1, "
        ++ "because its condition on the partitioning column is no partition filter. Partition by a DATE or TIMESTAMP column, use the strategy merge, or leave require_partition_filter out",
        p.wrapped "" ++ " in unnest(dbt_partitions_for_replacement)")
  else []

/-- **The texts that the settings give, joined as they stand in the statement**, up to the place where the query begins. Each setting is refused for a form of its own; here the result is asked, whatever the settings are.

意味: テーブルかビューを作るジョブの、設定から組み立てる部分。前から、作る文の始め、`OPTIONS` の括弧の中。ビューのほかは、さらに、契約の列、クエリを包む `select`、`cluster by`、`partition by`、`_dbt_max_partition` の宣言。 -/
def joinedTexts (e : Json) : List String :=
  let compared := if (plainContract e).isEmpty then [] else [("dbt_contract", contractTypes (plainContract e)), ("dbt_query", "(select as struct * from")]
  let options := "options (" ++ ", ".intercalate ((optionsOf e ++ compared).map fun o => o.1 ++ " = " ++ o.2)
  if kindOf e == .view then ["create or replace table " ++ relationOf e, options] else
    ["create or replace table " ++ relationOf e ++ contractColumns (contractOf e) (keysOf e), options, "select " ++ ", ".intercalate ((contractOf e).map (·.name))] ++
      ("cluster by " ++ ", ".intercalate (clusterOf e)) :: (partitionOf e).toList.flatMap fun p => [p.clause, p.maxDeclaration (relationOf e)]

/-- 意味: モデルのテーブルを作るジョブの、設定から組み立てる部分（`joinedTexts`）のうち、引用符か注釈が閉じないもの。閉じなければ、後に続くクエリの意味が変わる。 -/
def joinedProblems (e : Json) : List (String × String) :=
  ((joinedTexts e).filter fun s => !GoogleSql.Lex.isSealed (GoogleSql.Lex.lex s.toList)).map fun s =>
    ("the settings, joined as dbt writes them into the statement that creates the table, leave a comment or a quotation mark open", Json.quote s)

/-- 意味: 設定に書かれた内容のうち、送られる SQL を成果物から正確に決められないものと、`grants` が与える、断る役割と、BigQuery が拒む更新の文（`overwriteProblems`）。 -/
def settingProblems (ctx : Context) (e : Json) : List (String × String) :=
  joinedProblems e ++ (hookKeyProblems ctx e ++ keylessProblems ctx e ++ unorderedProblems ctx e) ++ hookProblems ctx "pre-hook" e ++ hookProblems ctx "post-hook" e ++ headerProblems "" e ++ contractProblems e ++
    partitionProblems e ++ listProblems e ++ clauseProblems e ++ expiryProblems e ++ outsideHookProblems e ++ pointerTextProblems e ++ docProblems e ++ labelProblems e ++ overwriteProblems e ++ foreignProblems e ++ twiceNamed e ++
    (grantProblems e ++ optionProblems e ++ placedProblems (writtenTexts e) ++ contractTextProblems e)

/-- 意味: モデルに宣言された設定の一覧。 -/
def modelSettings (custom : Bool) (e : Json) : List DeclaredSetting :=
  settingsIn nodeFields "" e ++ settingsIn (configTable custom e) "config." (configOf e) ++
    (nestedObjects custom e).flatMap fun x => settingsIn x.1 (x.2.1 ++ ".") x.2.2

/-- 意味: 増分更新のモデルが、期間ごとに分けて実行されること（方式が `microbatch`）。 -/
def microbatch (e : Json) : Bool :=
  strategyOf e == some "microbatch" && kindOf e == .incremental

/-- 意味: モデルの設定が伴う、外で確認する事実の一覧。 -/
def modelPremises (custom : Bool) (e : Json) : List (String × String) :=
  premisesIn nodeFields "" e ++ premisesIn (configTable custom e) "config." (configOf e) ++
    (nestedObjects custom e).flatMap (fun x => premisesIn x.1 (x.2.1 ++ ".") x.2.2) ++
    (grantPremises e ++ columnDocsPremises e ++ optionPremises e ++ if microbatch e then [("config.incremental_strategy", batchPremise)] else [])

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

/-- 意味: 組み込みのマクロに取って代わりうるマクロについて、外で確認すること。 -/
def standardPremise : String :=
  "A macro of a package other than dbt / dbt_bigquery that, by its name, can replace a built-in macro. The macro body is not read. To be confirmed outside Flowtract: the statements that create and update the tables of the verified closure are the standard ones of dbt-bigquery (CREATE OR REPLACE TABLE ... AS for creation and full refresh, MERGE on the unique key / INSERT for the incremental run), i.e. this macro does not change them."

/-- 意味: マクロの名前 `name` が定める、組み込みのどれでもない独自のマテリアライゼーションの名前。組み込みと同じ種類のものか、マテリアライゼーションの
マクロでなければ「なし」。名前の最後の部分は、アダプタの名前（`bigquery`、`default` など）である。

例: `materialization_two_step_bigquery` では `two_step`。`materialization_table_bigquery` では「なし」。 -/
def ownMaterialization (m : Json) (name : Option String) : Option String :=
  let kind (n : String) : Option String :=
    if n.startsWith "materialization_" then some ("_".intercalate ((n.drop 16).toString.splitOn "_").dropLast) else none
  match name.bind kind with
  | some k => if k = "" || ((builtinMacroNames m).filterMap kind).contains k then none else some k
  | none => none

/-- 意味: `macroWarnings` の警告が確認を求めること。 -/
def macroPremise (m : Json) (name : Option String) : String :=
  match ownMaterialization m name with
  | some k => "This macro defines the materialization " ++ k ++ ", which is none of dbt: it replaces no built-in macro of that name, and no node of another materialization runs it. The macro body is not read. A node that uses it is a table made by a program: it is outside the supported range without an external contract, and under one, that the macro makes the table as the contract states, and changes nothing else, is to be confirmed outside Flowtract."
  | none => standardPremise

/-- The macros of the manifest that are reported as warnings: macros of a package other
than the built-in ones that can replace a built-in macro. Reported with the key of the
entry (its `unique_id`) and with what has to be confirmed outside (`macroPremise`).

意味: マニフェストのマクロのうち、警告として報告するもの。組み込み以外のパッケージ（プロジェクト
自身、導入したパッケージ）のマクロで、組み込みのマクロに取って代わりうるもの（`replacesBuiltin`）。
その要素のキー（`unique_id`）と、外で確認すべきこと（更新の処理が標準のものであること。独自の
マテリアライゼーションでは、契約のとおりにテーブルを作ること）を挙げる。
マクロの本文は読まないので、実際に取って代わるかどうか、取って代わったときに何を実行するかは
判定しない。警告は、対応範囲の外にする理由ではない: 成果物から、更新の処理が標準のモデルと
食い違うと分かったとき（宣言された方式・マテリアライゼーションが対応していない、など）だけ、
対応範囲の外にする。 -/
def macroWarnings (m : Json) : List Warning :=
  ((entries m "macros").filter fun kv =>
    !isBuiltinMacro kv.2 && replacesBuiltin (builtinBases m) (kv.2.getStr? "name")).map
    fun kv =>
      { code := "macro_may_replace_builtin", subject := kv.1
        confirm := macroPremise m (kv.2.getStr? "name") }

/-! ## Nodes -/

/-- 意味: ほかのコンパイル結果（増分の状態のもの、全件更新のもの）のマニフェストにある、識別名
`id` のノードのコンパイル済みコード。そのコンパイル結果が与えられていない、そのノードが無い、
コードが無いときは「なし」。 -/
def incrementalCode (inc : Option Json) (id : String) : Option String :=
  inc.bind fun m => (((m.get? "nodes").bind (·.get? id)).bind (·.getStr? "compiled_code"))

/-- 意味: モデルが、作り直さないと宣言されていること（設定 `full_refresh` が `false`）。 -/
def neverRebuilt (e : Json) : Bool :=
  ((configOf e).get? "full_refresh").bind Json.bool? == some false

/-- 意味: ほかのコンパイル結果のマニフェストにある、識別名 `id` のノード。無ければ「なし」。 -/
def otherEntry (other : Option Json) (id : String) : Option Json :=
  other.bind fun m => (m.get? "nodes").bind (·.get? id)

/-- 意味: `microbatch` のバッチの大きさ（書かれたまま。無ければ空）。 -/
def batchSize (e : Json) : String := ((configOf e).getStr? "batch_size").getD ""

/-- 意味: バッチの期間を表す変数の宣言。`microbatch` のモデルでなければ空。 -/
def batchDeclarations (e : Json) : List String := if microbatch e then windowDeclarations (batchSize e) else []

/-- The rendering of a compiled text for one batch. dbt renders the model again in every batch, with a filter around the tables that
declare `event_time`; no compile result has that rendering.

意味: コンパイル済みコード `code` に、dbt がバッチごとに加える期間の条件を付けたもの。`microbatch` のモデルでなければ `code` のまま。条件を付けられない
ものも `code` のままで、そのモデルは対応範囲外になる（`batchProblems`）。 -/
def batchedQuery (ctx : Context) (e : Json) (code : String) : String :=
  if microbatch e then (batchCode (hookNames ctx e) ((e.getStr? "raw_code").getD "") code).getD code else code

/-- 意味: 増分更新のモデルの、更新の文を書くもとになる宣言。`sql_header` は、増分の状態のコンパイル結果の
もの、ほかは作成の状態のものを読む。 -/
def statementOf (inc : Option Json) (e : Json) : UpdateStatement :=
  let first := listOf "predicates" e
  dbtStatement (strategyOf e) (DeclaredKey.ofJson ((configOf e).get? "unique_key"))
    (listOf "partitions" e)
    { method := .merge .none
      predicates := if first.isEmpty then listOf "incremental_predicates" e else first
      partition := partitionOf e
      requireFilter := ((configOf e).get? "require_partition_filter").bind Json.bool? == some true
      updateColumns := listOf "merge_update_columns" e
      excludeColumns := listOf "merge_exclude_columns" e
      compared := ["fail", "append_new_columns", "sync_all_columns"].contains
        (((configOf e).getStr? "on_schema_change").getD "")
      header := (otherEntry inc (idOf e)).bind headerOf
      contract := contractOf e
      keys := keysOf e
      clusterBy := clusterOf e
      declarations := batchDeclarations e
      copied := copiesPartitions e }

/-- 意味: 増分更新のモデルの、更新の宣言（成果物から読んだもの）。増分クエリは、増分の状態の
コンパイル結果の同じノードのコンパイル済みコード。全件更新のクエリは、全件更新のコンパイル結果の
同じノードのコンパイル済みコード（作成のクエリと同じでも、そのまま持つ。契約を強制するときは、契約の列を
選ぶ形に包む）。ただし、作り直さないと宣言されたモデルは、全件更新のクエリを持たない。`microbatch` のモデルでは、どちらのクエリにも、
バッチの期間の条件を付ける（`batchedQuery`）。 -/
def incrementalOf (ctx : Context) (inc fr : Option Json) (e : Json) : RawIncremental :=
  let cfg := configOf e
  let strategy := strategyOf e
  let key := DeclaredKey.ofJson (cfg.get? "unique_key")
  { query := (incrementalCode inc (idOf e)).map (batchedQuery ctx e), strategy := strategy, uniqueKey := key
    update := (dbtUpdate strategy key).settled (statementOf inc e)
    fullRefresh := dbtFullRefresh ((cfg.get? "full_refresh").bind Json.bool?)
    refresh := if neverRebuilt e then none
      else ((incrementalCode fr (idOf e)).map (batchedQuery ctx e)).map (contractQuery (contractOf e))
    statement := statementOf inc e }

/-- 意味: テーブルを作る文を含むジョブ。`sql_header` があれば、同じジョブの先頭に置く。クエリ `code` が
`_dbt_max_partition` を含む増分更新のモデルでは、dbt が加える変数の宣言が、その前に付く。常に作り直すモデル（`alwaysRebuilt`）でも付く。
`microbatch` のモデルでは、期間の変数の宣言（`batchDeclarations`）が、いちばん前に付く。 -/
def creationJob (e : Json) (header code : Option String) : List Piece :=
  (batchDeclarations e).map (fun s => .sql .declaration (s ++ ";")) ++
  (if (configOf e).getStr? "materialized" == some "incremental" then
    (maxPartition (partitionOf e) (relationOf e) (code.getD "")).toList.map fun s => .sql .declaration (s ++ ";")
  else []) ++ header.toList.map (.sql .header) ++ [.main]

/-- 意味: テーブルを作る文と同じジョブで送る `sql_header`。マテリアライズドビューでは、dbt は送らない。 -/
def sentHeader (e : Json) : Option String := if kindOf e = .materializedView then none else headerOf e

/-- Whether a run of dbt keeps an existing materialized view: `full_refresh` is not `true`.

意味: dbt の実行が、既にあるマテリアライズドビューを残すこと（設定 `full_refresh` が `true` でない）。 -/
def viewKept (e : Json) : Bool := ((configOf e).get? "full_refresh").bind Json.bool? != some true

/-- `max_staleness` is sent only while `enable_refresh` is not `false`.

意味: マテリアライズドビューが、どの時点の行を返してよいと宣言されているか。dbt が実行のたびに作り直すか（`full_refresh: true`）には依らない。 -/
def servesOf (e : Json) : Freshness :=
  if kindOf e = .materializedView ∧ !unset (((configOf e).get? "max_staleness").getD .null) ∧
      ((configOf e).get? "enable_refresh").bind Json.bool? ≠ some false then
    if partitionDeclared e then .olderByPartition else .older
  else .current

/-- What dbt sends for a model, per run.

意味: モデルの実行の種類ごとに送るもの。`pre-hook` を一つずつ別のジョブで、次にテーブルを書く文のジョブ、
最後に `post-hook` を一つずつ別のジョブで送る。増分更新の文のジョブの中の `sql_header` は、更新の宣言
（`DbtUpdate.header`）が持つ。 -/
def runsOf (ctx : Context) (fr : Option Json) (e : Json) : Runs :=
  let around (main : List Piece) : List (List Piece) :=
    (hookSql ctx "pre-hook" e).map ([.sql .before ·]) ++ [main] ++ (hookSql ctx "post-hook" e).map ([.sql .after ·])
  let creation := around (creationJob e (sentHeader e) ((e.getStr? "compiled_code").map (batchedQuery ctx e)))
  if kindOf e == .incremental then
    { create := creation
      refresh := around (creationJob e ((otherEntry fr (idOf e)).bind headerOf) ((incrementalCode fr (idOf e)).map (batchedQuery ctx e)))
      incremental := around [.main] }
  else Runs.always creation

/-- 意味: `nodes` の要素が、`on-run-start` か `on-run-end` のフックであること。 -/
def isOperation (e : Json) : Bool := e.getStr? "resource_type" == some "operation"

/-- 意味: フック `e` を、1 つの種類の実行のために展開したもの。作成では作成の状態の、全件更新では全件更新の、増分更新では増分の状態のコンパイル結果にある、同じ識別名の要素。
そのコンパイル結果が渡されていなければ、`e` 自身。渡されたものに要素が無ければ「なし」。 -/
def renderingFor (inc fr : Option Json) (e : Json) : RunPath → Option Json
  | .create => some e
  | .refresh => if fr.isNone then some e else otherEntry fr (idOf e)
  | .incremental => if inc.isNone then some e else otherEntry inc (idOf e)

/-- A hook of the project can ask for the flag of the run or for the state of the warehouse, so that each compile result has a text of its own.

意味: `on-run-start` か `on-run-end` のフックが、実行の種類ごとに送るもの。その種類の実行のコンパイル結果のコードが、作成の状態のものと違えば、そのコード（無ければ、何も送らない）。 -/
def operationRuns (inc fr : Option Json) (e : Json) : Runs :=
  let on (path : RunPath) : List (List Piece) :=
    let code := (renderingFor inc fr e path).bind (·.getStr? "compiled_code")
    if code = e.getStr? "compiled_code" then [[.main]] else [code.toList.map (.sql .operation)]
  ⟨on .create, on .refresh, on .incremental⟩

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

/-- 意味: ノードが増分更新のモデルであること（言語を問わない）。 -/
def isIncrementalModel (e : Json) : Bool :=
  e.getStr? "resource_type" == some "model" &&
    (configOf e).getStr? "materialized" == some "incremental"

/-- What the compile result of the explicit full refresh shows that the model cannot
express: SQL that depends on the full-refresh flag of a run where the model has no
full-refresh run.

意味: 全件更新のコンパイル結果から分かる、形式モデルが表せないこと。(1) テーブル・ビューのモデルの
コンパイル済みコードが、全件更新の指定の有無で変わる（モデルには、テーブル・ビューのクエリは一つ
しか無い）。(2) 作り直さないと宣言された（`full_refresh: false`）増分更新のモデルのコンパイル済み
コードが、全件更新の指定のもとで、作成のクエリとも増分クエリとも違う（dbt は、この宣言があっても、
指定が付いた実行では本文を指定つきで展開する。そのクエリは、指定なしのどのコンパイル結果にも
無い）。(3) テーブル・ビューとして読むモデル（常に作り直す増分更新のモデルを含む）のコンパイル済みコードか `sql_header` が、
増分の状態のコンパイル結果で作成の状態と違う。本文がコンパイルのたびに変わる（`invocation_id`、`run_started_at`、問い合わせの
結果、倉庫の状態などに依る）ので、どちらの SQL が実行されるとも言えない。どれも、そのノードを対応範囲の外にする。
全件更新のコンパイル結果が与えられていなければ、(1) と (2) は
挙げない（見分けられない。そのときは、テーブル・ビュー・作り直さないと宣言された増分更新の
モデルのすべてに、警告 `flag_dependence_not_checked` を出す。`flagWarnings`）。全件更新が許されている
増分更新のモデルでは挙げない（そのコードは、全件更新のクエリとして読む）。

**この比較の限界。** 全件更新のコンパイル結果は、指定つきの展開の一つだけである。それがどの倉庫の
状態で作られたかは、成果物に記録されない。作り直さないと宣言されたモデルでは、指定が付いた実行の
本文の展開は、テーブルがあるかどうかにも依る（テーブルがあれば `is_incremental()` は真のまま、
無ければ偽）。したがって、与えられた一つの展開が作成のクエリか増分クエリと同じであっても、もう
一方の状態での指定つきの展開がモデルのクエリと同じであることは分からない。そのため、そうしたモデル
には、全件更新のコンパイル結果が与えられていても、警告 `flag_dependence_one_rendering` を出す。 -/
def flagDependence (inc fr : Option Json) (e : Json) : List (String × String) :=
  if kindOf e != .incremental && (otherEntry inc (idOf e)).any (fun o =>
      o.getStr? "compiled_code" != e.getStr? "compiled_code" || headerOf o != headerOf e) then
    [("compiled code in the incremental state",
      "differs from the one of the creation state: the SQL of a table or view changes from compile to compile (invocation_id, run_started_at, the result of a query, the state of the warehouse)")]
  else if fr.isNone then []
  else if kindOf e == .incremental then
    if neverRebuilt e &&
        !(incrementalCode fr (idOf e) == e.getStr? "compiled_code" ||
          incrementalCode fr (idOf e) == incrementalCode inc (idOf e)) then
      [("compiled code under the full-refresh flag",
        "differs from both the creation and the incremental compiled code although full_refresh is false: the SQL depends on the flag of a run")]
    else if neverRebuilt e && (otherEntry fr (idOf e)).bind headerOf != (otherEntry inc (idOf e)).bind headerOf &&
        (otherEntry fr (idOf e)).bind headerOf != headerOf e then
      [("config.sql_header under the full-refresh flag",
        "differs from both the creation and the incremental one although full_refresh is false")]
    else []
  else if (otherEntry fr (idOf e)).bind headerOf != headerOf e then
    [("config.sql_header under the full-refresh flag",
      "differs from the one without the flag: the SQL sent for a table or view depends on the flag of a run")]
  else if incrementalCode fr (idOf e) == e.getStr? "compiled_code" then []
  else
    [("compiled code under the full-refresh flag",
      "differs from the compiled code without the flag: the SQL of a table or view depends on the flag of a run")]

/-- **The declared sources that a rendering of an incremental model names.** dbt computes `depends_on` once, with the creation
branch, so that a source used only in the incremental branch is not in it. A source is an external input and has nothing
upstream; what is named without being read is only a dependency too many. A name in a comment or a string literal does not
count (`uncommented`): it would give the model the reasons of a source it does not read.

意味: 増分更新のモデルの、どれかのコンパイル結果のコードに、注釈と文字列リテラルの外で書かれているソースの名前の一覧。
ほかのモデルでは、無い。 -/
def namedSources (ctx : Context) (inc fr : Option Json) (e : Json) : List String :=
  if kindOf e == .incremental then
    let codes := ((e.getStr? "compiled_code").toList ++ (incrementalCode inc (idOf e)).toList ++
      (incrementalCode fr (idOf e)).toList).map fun s => String.ofList (uncommented s.toList)
    (ctx.sourceTexts.filter fun t => codes.any fun c => decide (1 < (c.splitOn t.1).length)).map (·.2)
  else []

/-- 意味: モデルの依存先。書かれたもの（`depsOf`）と、コードに書かれているソース（`namedSources`）。 -/
def modelDeps (ctx : Context) (inc fr : Option Json) (e : Json) : List String := (depsOf ctx e ++ namedSources ctx inc fr e).eraseDups

/-- 意味: モデルが依存するソースとシードのうち、規則に合わないものの理由。 -/
def sourceProblems (ctx : Context) (inc fr : Option Json) (e : Json) : List (String × String) :=
  (modelDeps ctx inc fr e).flatMap fun name => (ctx.badSources.lookup name).getD [] ++ (ctx.badSeeds.lookup name).getD []

/-! ### Materialized views that dbt keeps -/

/-- 意味: 識別名の一覧の中の、`passed` にあるものを、その依存先に置き換えることを、変わらなくなるまで、多くとも `n` 回くり返したもの。

例: ビュー `v` がテーブル `t` だけに依存すれば、`v` は `t` になる。 -/
def expandAll (passed : List (String × List String)) : Nat → List String → List String
  | 0, ids => ids
  | n + 1, ids =>
    let next := (ids.flatMap fun id => (passed.lookup id).getD [id]).eraseDups
    if next == ids then ids else expandAll passed n next

/-- 意味: モデルが、直接に、または一時的なモデルと論理ビューを通して読む、このプロジェクトのテーブルの、識別名と要素。 -/
def basesOf (ctx : Context) (e : Json) : List (String × Json) :=
  let passed := ctx.ephemeral ++ ctx.views
  (expandAll passed (passed.length + 1) (dependsOn e)).filterMap fun id => (ctx.tables.lookup id).map (id, ·)

/-- 意味: フックか `sql_header` の SQL が、テーブルを消すか作り直すかもしれないこと。注釈と文字列の外にある語だけで見分けるので、
一時的な関数を作る文なども当たる。 -/
def mayReplace (sql : String) : Bool :=
  ["CREATE", "DROP", "RENAME", "EXECUTE", "CALL"].any (statementWords sql).contains

/-- 意味: dbt 自身の `materialized` の名前と、そのほかの種類の要素の実体化の名前。 -/
def builtinMaterializations : List String :=
  ["table", "view", "incremental", "materialized_view", "ephemeral", "snapshot", "seed", "test", "unit", "clone", "copy", "function", "unknown"]

/-- 意味: モデルのテーブルを、問い合わせでなくプログラムが作ること。Python で書かれ、`materialized` が `table` であるか、SQL で書かれ、
`materialized` が dbt 自身のものでない（プロジェクトかパッケージのマクロが定める）。どちらも、コンパイル済みのコードを持つものに限る。 -/
def isProgramTable (e : Json) : Bool :=
  (e.getStr? "resource_type" == some "model") && ((e.getStr? "compiled_code").any (!blankText ·) &&
    ((e.getStr? "language" == some "python" && (configOf e).getStr? "materialized" == some "table") ||
      (e.getStr? "language" == some "sql" && ((configOf e).getStr? "materialized").any (!builtinMaterializations.contains ·))))

/-- 意味: 要素 `b`（識別名 `id`）のテーブルを、全件更新の指定が無い実行でも作り直すこと。テーブルのモデルと、作り直すかもしれない SQL を前後に送るもの。
プログラムが作るテーブル（`isProgramTable`）は、作り直さないと言えないので、作り直すものとする。 -/
def replacedAlways (ctx : Context) (inc : Option Json) (id : String) (b : Json) : Bool :=
  kindOf b == .table || isProgramTable b ||
    (hookSql ctx "pre-hook" b ++ hookSql ctx "post-hook" b ++ (headerOf b).toList ++ ((otherEntry inc id).bind headerOf).toList).any mayReplace

/-- After a base table was replaced, every read and every refresh of a materialized view over it fails until the view is created again
(`TrustBoundary`, materialized views). dbt refreshes or alters an existing view; it creates it again under the full-refresh flag or `full_refresh: true`, and
otherwise only where partitioning or clustering changed.

意味: dbt が残すマテリアライズドビューが、実行の中で作り直されるテーブルの上にあること。その実行の後、ビューは読めない。だから、対応範囲の外にある理由にする。
増分更新のテーブルは、全件更新の指定がある実行で作り直される。その実行はビューも作り直すので、ビューに `full_refresh: false` があるときだけ挙げる。 -/
def keptProblems (ctx : Context) (inc : Option Json) (e : Json) : List (String × String) :=
  if kindOf e = .materializedView ∧ viewKept e = true then
    (basesOf ctx e).flatMap fun b =>
      if replacedAlways ctx inc b.1 b.2 = true then
        [("a materialized view that dbt keeps, over a table that a run replaces: BigQuery then refuses every read of the view until it is created again",
          nameOf "alias" b.2 ++ (if isProgramTable b.2 then " is made by a program, and nothing says that this keeps the table" else " is replaced") ++ "; set `full_refresh: true` on the materialized view, so that every run creates it again after its base tables (the flag `--full-refresh` does this for one run only, and `on_configuration_change` only where partitioning or clustering changed)")]
      else if kindOf b.2 = .incremental ∧ neverRebuilt e = true ∧ neverRebuilt b.2 = false then
        [("a materialized view with `full_refresh: false`, over a table that a full refresh replaces: BigQuery then refuses every read of the view until it is created again",
          nameOf "alias" b.2 ++ " is replaced by a full refresh; remove `full_refresh: false` from the materialized view, or set `full_refresh: true` on it")]
      else []
  else []

/-- 意味: テーブルを作る文が使うクエリ。契約を強制するテーブルと増分更新のモデルでは、コンパイル済みコードを、
契約の列を選ぶ形に包む（`contractQuery`）。ほかはコンパイル済みコードのまま。 -/
def sentQuery (kind : NodeKind) (e : Json) (code : String) : String :=
  match kind with
  | .table | .incremental => contractQuery (contractOf e) code
  | _ => code

/-- The settings in which another compile result differs. dbt renders the arguments of `config(…)` while it parses, so that a
value made from `invocation_id` or `run_started_at` is another one in every compile. A setting without effect is
left out, and so is `sql_header`, which is read from each compile result (`headerOf`).

意味: 同じモデルの、2 つのコンパイル結果の要素 `e` と `o` で値が違う設定のキーの一覧。効果が無いと分類したキー（種別が両方で同じとき）と、
コンパイル結果ごとに別に読む `sql_header` は挙げない。書かれていないことと `null` は同じとみなす。

例: `post_hook` に `invocation_id` を埋め込んだモデルでは、`post-hook`。`labels` に埋め込んだだけなら、空。 -/
def changedSettings (e o : Json) : List String :=
  ((configOf e).keys ++ (configOf o).keys).eraseDups.filter fun k =>
    k != "sql_header" &&
    (match findField (configFields (kindOf e)) k with
      | some { cls := .noEffect, .. } => kindOf e != kindOf o
      | _ => true) &&
    !(((configOf e).get? k).getD .null).same (((configOf o).get? k).getD .null)

/-- 意味: `changedSettings` の設定を、対応範囲の外にある理由として書いたもの。`what` は、2 つ目のコンパイル結果の呼び名。 -/
def changedProblems (what : String) (e o : Json) : List (String × String) :=
  (changedSettings e o).map fun k =>
    ("config." ++ k ++ what,
      "differs from the one of the creation state: the value changes from compile to compile (invocation_id, run_started_at, the full-refresh flag)")

/-- 意味: モデルの本文に、自分のテーブルを表す `{{ this }}` があること。 -/
def namesThis (raw : String) : Bool :=
  let text := lineFeeds raw.toList
  ((hookPieces text.length text).getD []).any fun p =>
    match p.tableName with
    | some (.own _) => true
    | _ => false

/-- Whether the code may read the table of the model itself, or a table whose name is not written in full.

意味: コードが、モデル自身のテーブルを読むかもしれないこと。注釈と文字列の外に、自分のテーブルの名前（大文字と小文字は区別しない）か、`_dbt_max_partition`、
名前の中の逆斜線、ワイルドカード、テーブルの情報の一覧があれば、真。 -/
def mayReadOwn (e : Json) (code : String) : Bool :=
  let text := (String.ofList (uncommented code.toList)).toLower
  (((e.getStr? "alias").getD "").toLower :: ["_dbt_max_partition", "\\", "*`", "information_schema", "__tables__"]).any fun w =>
    (text.splitOn w).length > 1

/-- Batches of dbt can run at the same time. If a batch reads the table of the model, what it finds then depends on the other batches. dbt runs them one
after another if `concurrent_batches` is false, or if it is not set and the model names `this`.

意味: `microbatch` のモデルについての、対応範囲の外にある理由。バッチの大きさ、分割の単位との一致（違うか、単位が書かれていなければ、dbt が止まる）、フックと `sql_header`（最初か最後のバッチでだけ
送られる）、Flowtract が加える変数と同じ名前、同時に動きうるバッチが自分のテーブルを読むこと、期間の条件を付けられない本文（`batchCode`）を挙げる。

例: 本文に `{% if is_incremental() %}` があるモデルでは、最後の理由。 -/
def batchProblems (ctx : Context) (e : Json) : List (String × String) :=
  if !microbatch e then [] else
  let raw := (e.getStr? "raw_code").getD ""
  let code := (e.getStr? "compiled_code").getD ""
  (if ["hour", "day", "month", "year"].contains (batchSize e) then [] else
    [("config.batch_size of a microbatch model is none of hour, day, month and year", Json.quote (batchSize e))]) ++
  (if ((configOf e).get? "partition_by").bind (·.getStr? "granularity") == some (batchSize e) then [] else
    [Never.batchGranularity.on (Json.quote (batchSize e))]) ++
  (if (hooksOf "pre-hook" e ++ hooksOf "post-hook" e).any hookRuns then
    [("hook of a microbatch model", "dbt sends it only before the first or after the last batch of a run, and the artifact does not say which batches a run has")] else []) ++
  (if (headerOf e).isSome then
    [("config.sql_header of a microbatch model", "it is rendered again for every batch, and the artifact has only the rendering without a batch")] else []) ++
  (if ((raw ++ code).toLower.splitOn "flowtract_batch").length > 1 then
    [("microbatch", "the text contains flowtract_batch, the beginning of names that Flowtract uses for the time span of a batch")] else []) ++
  (if mayReadOwn e code && !(match ((configOf e).get? "concurrent_batches").bind Json.bool? with
      | some b => !b
      | none => namesThis raw) then
    [("a microbatch model that may read its own table while other batches run", "set concurrent_batches: false")] else []) ++
  if (batchCode (hookNames ctx e) raw code).isSome then [] else
    [("microbatch model whose text for a batch cannot be derived",
      "the filter on event_time that dbt adds in every batch is in no artifact. Flowtract derives it if raw_code consists of SQL, {# comments #}, one or more calls of config() and {{ this }}, {{ ref('model') }} and {{ source('source', 'table') }} outside quotations and comments, "
      ++ "if every event_time is the plain name of a column that is not declared to be quoted (dbt writes it in double quotes, which BigQuery reads as a text), if no referenced model is ephemeral, and if the result without the filters is compiled_code; Jinja statements, other macros, var() and the marks {{- and -}} are not read")]

/-- 意味: ほかのコンパイル結果の、`microbatch` のモデルの要素 `o` が、作成の状態のもの `e` と違うこと。本文に展開のたびに変わるものが無ければ、同じになる。 -/
def renderingProblems (e o : Json) : List (String × String) :=
  if microbatch e && (o.getStr? "compiled_code" != e.getStr? "compiled_code" || (headerOf o).isSome) then
    [("compiled code of a microbatch model", "differs between the compile results: the SQL of a batch is not known")]
  else []

/-- The node read from one entry of `nodes`.

意味: `nodes` の要素一つから読み取ったノード。作成のクエリは、1 つ目のコンパイル結果の
`compiled_code` そのもの（契約を強制するテーブルと増分更新のモデルでは、dbt と同じく、契約の列を選ぶ形に
包んだもの）。増分更新のモデルなら、更新の宣言を持つ（必要なコンパイル結果が
与えられていないときは、種別が「その他」になり、宣言を持たない）。全件更新のコンパイル結果が
与えられていれば、全件更新の指定に依存するコード（`flagDependence`）も、対応範囲の外にある理由に
加える。対応している種別のモデルでは、
ノードのキー、設定のキー、中のオブジェクトのキーを表に照らし、関係の書き方、送られる SQL を決められること
（`settingProblems`）、設定がほかのコンパイル結果でも同じこと（`changedSettings`）、依存するソースも確かめて、
対応範囲の外にある理由を挙げる。`microbatch` のモデルでは、クエリにバッチの期間の条件を付け（`batchedQuery`）、付けられない理由も
挙げる（`batchProblems`、`renderingProblems`）。 -/
def modelNode (ctx : Context) (inc fr : Option Json) (e : Json) : RawNode :=
  let kind := nodeKind inc fr e
  { name := nameOf "alias" e, kind := kind, aliases := [], declaredDeps := modelDeps ctx inc fr e
    compiledSql := ((e.getStr? "compiled_code").map (batchedQuery ctx e)).map (sentQuery kind e)
    incremental := if kind = .incremental then some (incrementalOf ctx inc fr e) else none
    relation := relationOf e
    runs := if supportedNodeKind kind then runsOf ctx fr e else if isOperation e then operationRuns inc fr e else {}
    contract := if kind = .table ∨ kind = .incremental then contractOf e else []
    keys := if kind = .table ∨ kind = .incremental then keysOf e else []
    foreign := if kind = .table ∨ kind = .incremental then foreignOf e else []
    compared := if kind = .table ∨ kind = .incremental ∨ kind = .view then plainContract e else []
    layout := if kind = .table ∨ kind = .incremental ∨ kind = .materializedView then layoutOf e else []
    clauses := if kind = .table ∨ kind = .incremental ∨ kind = .materializedView ∨ kind = .view then clausesOf e else ""
    options := if kind = .table ∨ kind = .incremental ∨ kind = .materializedView ∨ kind = .view then optionsOf e else []
    wrapped := kind = .table ∨ kind = .incremental
    filterOn := if ((configOf e).get? "require_partition_filter").bind Json.bool? == some true then (partitionOf e).map partitionColumn else none
    expires := if kind = .table ∨ kind = .incremental then expiryOf e else .never
    serves := servesOf e
    updates := (configOf e).getStr? "materialized" == some "incremental"
    declaredUnsupported :=
      if supportedNodeKind kind then
        classify nodeFields "" e ++ classify (configTable ctx.custom e) "config." (configOf e) ++
        nestedUnsupported ctx.custom e ++ flagDependence inc fr e ++
        (if relationOk "alias" e then [] else
          [("relation_name is not `database`.`schema`.`alias` with names that can be put between backquotes as they are (none empty; no backquote, backslash, control character, quotation mark, dot, $ or *)",
            ((e.get? "relation_name").getD .null).render)]) ++
        (settingProblems ctx e ++ batchProblems ctx e ++
          ((otherEntry inc (idOf e)).toList ++ (otherEntry fr (idOf e)).toList).flatMap (renderingProblems e)) ++
        ((otherEntry inc (idOf e)).toList.flatMap fun o =>
          headerProblems " (incremental compile result)" o ++ changedProblems " (incremental compile result)" e o) ++
        ((otherEntry fr (idOf e)).toList.flatMap fun o =>
          headerProblems " (full-refresh compile result)" o ++ changedProblems " (full-refresh compile result)" e o) ++
        (sourceProblems ctx inc fr e ++ (keptProblems ctx inc e ++ ephemeralProblems ctx e))
      else [] }

/-! ### Models whose table a program makes

A model in Python, and a model in SQL with a materialization that is not one of dbt: the project or a package defines it as a macro, which may send
any statement, so that the compiled code is not the content of the table. Of both only the external contract of the table says what the rows are.

dbt replaces the table of a model in Python by what the program returns. It applies neither an enforced contract nor `sql_header` to it, and an
incremental model in Python goes another way (a temporary table and a statement); that one stays outside the supported range. -/

/-- The whole configuration is part of it: the code can ask for any setting (`dbt.config.get`, `dbt.config.meta_get`), also for one that has
no effect on a model in SQL. The macros a materialization consists of are not part of it (`Translate.externalTexts` says so).

意味: テーブルを作るプログラムの、成果物から分かる全体。言語、コード、設定の全体。 -/
def programText (e : Json) : String :=
  (Json.obj [("language", (e.get? "language").getD .null), ("compiled_code", (e.get? "compiled_code").getD .null), ("config", configOf e)]).render

/-- 意味: プログラムがテーブルを作るモデルの、別のコンパイル結果 `o` との違い。コードの違いも、設定の違いも挙げる。 -/
def programChanges (what : String) (e o : Json) : List (String × String) :=
  (if programText e = programText o then [] else
    [("the code of a model made by a program" ++ what, "differs from the one of the creation state")]) ++ changedProblems what e o

/-- The keys a project invented are refused here: a program can read them.

意味: プログラムがテーブルを作るモデルの、対応範囲の外にある理由。規則に無いキーと、使われている機能のキー（中のオブジェクトのものも）、関係の書き方、
分割とクラスタの宣言、`OPTIONS` の値、最新の版のためのビューの名前、フック、`sql_header`、強制される契約、ほかのコンパイル結果との違い、依存するソースとシードの欠陥、キーの値の形。 -/
def programReasons (ctx : Context) (inc fr : Option Json) (e : Json) : List (String × String) :=
  classify nodeFields "" e ++ classify (configTable false e) "config." (configOf e) ++ nestedUnsupported false e ++
  (if relationOk "alias" e then [] else
    [("relation_name is not `database`.`schema`.`alias` with names that can be put between backquotes as they are (none empty; no backquote, backslash, control character, quotation mark, dot, $ or *)", ((e.get? "relation_name").getD .null).render)]) ++
  (partitionProblems e ++ clauseProblems e ++ grantProblems e ++ optionProblems e ++ expiryProblems e ++ pointerTextProblems e ++ repeatProblems "" e ++
    -- the labels of such a model are written with the view for its latest version only
    if writesPointer true e then labelProblems e else []) ++
  ((hooksOf "pre-hook" e ++ hooksOf "post-hook" e).map fun h => ("hook on a model made by a program", h.render)) ++
  ((headerOf e).toList.map fun h => ("config.sql_header on a model made by a program: whether it is sent is not known", Json.quote h)) ++
  (if enforced e then [("enforced contract on a model made by a program: whether it is applied to the table is not known", "config.contract")] else []) ++
  ((otherEntry inc (idOf e)).toList.flatMap (programChanges " (incremental compile result)" e)) ++
  ((otherEntry fr (idOf e)).toList.flatMap (programChanges " (full-refresh compile result)" e)) ++
  ((depsOf ctx e).flatMap fun name => (ctx.badSources.lookup name).getD [] ++ (ctx.badSeeds.lookup name).getD []) ++
  (shapeProblems nodeFields "node" e ++ shapeProblems (configTable false e) "config" (configOf e)).map
    ("a key of a model made by a program is missing or has an unexpected form", ·) ++
  ephemeralProblems ctx e

/-- The node of a model made by a program: a table without SQL, with the program in its place. Another node is left as it is. For a model in Python dbt sends no
statement with the clauses: it gives the names of the columns to the program that writes the table.

意味: プログラムがテーブルを作るモデルなら、ノードの種別をテーブルにし、SQL の代わりにプログラムを持たせ、設定にある分割とクラスタ化、分割の期限と、対応範囲の外にある理由を加えたもの。ほかの要素では、
何も変えない。 -/
def programAt (ctx : Context) (inc fr : Option Json) (e : Json) (n : RawNode) : RawNode :=
  { n with
    kind := if isProgramTable e then .table else n.kind
    compiledSql := if isProgramTable e then none else n.compiledSql
    external := if isProgramTable e then some (programText e) else n.external
    runs := if isProgramTable e then Runs.always [[.main]] else n.runs
    expires := if isProgramTable e then expiryOf e else n.expires
    layout := if isProgramTable e then layoutOf e else n.layout
    clauses := if isProgramTable e then (if e.getStr? "language" == some "python" then "" else clausesOf e) else n.clauses
    options := if isProgramTable e then (if e.getStr? "language" == some "python" then [] else optionsOf e) else n.options
    declaredUnsupported := if isProgramTable e then programReasons ctx inc fr e ++ n.declaredUnsupported else n.declaredUnsupported }

/-- 意味: 要素を読み取ったノードの種別。プログラムが作るテーブルのモデルはテーブル、ほかは `nodeKind`。 -/
def kindRead (inc fr : Option Json) (e : Json) : NodeKind := if isProgramTable e then .table else nodeKind inc fr e

theorem program_kind (e : Json) (h : isProgramTable e = true) : ∃ s, kindOf e = .other s := by
  simp only [isProgramTable, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨h1, -, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := h
  · exact ⟨_, by simp [kindOf, h1, h2]; rfl⟩
  · cases hm : (configOf e).getStr? "materialized" with
    | none => rw [hm] at h3; cases h3
    | some mat =>
      rw [hm] at h3
      simp only [Option.any_some, builtinMaterializations, List.contains_cons, List.contains_nil, Bool.or_false, Bool.not_eq_true', Bool.or_eq_false_iff,
        beq_eq_false_iff_ne] at h3
      exact ⟨"model/" ++ mat ++ "/" ++ "sql", by simp [kindOf, h1, h2, hm, h3]⟩

theorem kindRead_incremental (inc fr : Option Json) (e : Json) :
    kindRead inc fr e = .incremental ↔ nodeKind inc fr e = .incremental := by
  unfold kindRead
  by_cases hp : isProgramTable e = true
  · obtain ⟨s, hs⟩ := program_kind e hp
    have hn : nodeKind inc fr e = .other s := by simp [nodeKind, hs]
    rw [ite_eq_left hp, hn]
    constructor <;> nofun
  · rw [ite_eq_right hp]

theorem programAt_other (ctx : Context) (inc fr : Option Json) (e : Json) (n : RawNode) (h : isProgramTable e = false) :
    programAt ctx inc fr e n = n := by
  unfold programAt
  simp only [h, Bool.false_eq_true, ite_false]

/-- 題名: プログラムがテーブルを作る dbt モデルのノードには、規則に合わない宣言が、すべて対応範囲外の理由として付く

変数:
* `ctx` — 読むのに要る、マニフェストのほかの部分
* `inc`、`fr` — 増分の状態のものと、全件更新のもの（あれば）
* `e` — `nodes` の要素。例: Python のモデル
* `n` — 宣言から読み取ったノード
* `x` — 理由の一つ。例: 強制される契約 -/
theorem programAt_reasons (ctx : Context) (inc fr : Option Json) (e : Json) (n : RawNode) (h : isProgramTable e = true) :
    ∀ x ∈ programReasons ctx inc fr e, x ∈ (programAt ctx inc fr e n).unsupported := fun x hx => by
  have hd : (programAt ctx inc fr e n).declaredUnsupported = programReasons ctx inc fr e ++ n.declaredUnsupported := ite_eq_left h
  unfold RawNode.unsupported
  rw [hd]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hx))

/-- 題名: 規則の知らないキーか、使われている機能のキーを持つ、プログラムがテーブルを作る dbt のモデルは、対応範囲外の理由を持つ

A setting a project invented is refused here in every version: the program can read it.

変数:
* `ctx` — 読むのに要る、マニフェストのほかの部分
* `inc`、`fr` — 増分の状態のものと、全件更新のもの（あれば）
* `e` — `nodes` の要素。例: 設定 `my_key` を持つ Python のモデル
* `n` — 宣言から読み取ったノード
* `table` — キーの表。モデルの要素のものか、設定のもの
* `obj` — その表で読むオブジェクト。モデルの要素か、その設定
* `pre` — 理由に書くキーの名前の、前の部分
* `k` — そのキー。例: `my_key`
* `v` — その値
* `f` — キーの表にある、そのキーの定義（あれば）
* `defaults` — 機能が使われていないことを表す値の一覧 -/
theorem program_key_unsupported (ctx : Context) (inc fr : Option Json) (e : Json) (n : RawNode) (h : isProgramTable e = true)
    (table : List Field) (obj : Json) (pre : String)
    (hobj : (table = nodeFields ∧ obj = e ∧ pre = "") ∨ (table = configTable false e ∧ obj = configOf e ∧ pre = "config."))
    (k : String) (v : Json) (hkv : (k, v) ∈ obj.fields)
    (hu : findField table k = none ∨
      ∃ f defaults, findField table k = some f ∧ f.cls = .feature defaults ∧ defaults.any v.same = false) :
    (programAt ctx inc fr e n).unsupported ≠ [] := by
  intro hnil
  have hin : ∀ x ∈ classify table pre obj, x ∈ programReasons ctx inc fr e := by
    rcases hobj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3] <;> intro x hx
    · simp only [programReasons, List.mem_append, hx, true_or]
    · simp only [programReasons, List.mem_append, hx, or_true, true_or]
  have hc : classify table pre obj = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
    have hr := programAt_reasons ctx inc fr e n h x (hin x hx)
    rw [hnil] at hr
    cases hr
  obtain ⟨f, hf, hdef⟩ := classify_nil _ _ _ hc k v hkv
  rcases hu with hnone | ⟨f', defaults, hf', hcls, hany⟩
  · rw [hnone] at hf
    cases hf
  · rw [hf'] at hf
    cases hf
    rw [hdef defaults hcls] at hany
    cases hany

/-- 意味: 関数の引数の一覧（要素のまま）。書かれていなければ空。 -/
def functionArguments (e : Json) : List Json := ((e.get? "arguments").bind Json.items?).getD []

/-- 意味: Jinja が値を文に書く形。文字列はそのまま、ほかの値は JSON の書き方。 -/
def writtenValue (v : Json) : String := (v.str?).getD v.render

/-- The body and the options of a function, for the five pairs of language and kind that dbt-bigquery 1.12.5 has a template for (`<type>_function_<language>`); for any other
pair the statement comes from a macro of the project.

意味: 関数の本体と、Python の関数の設定のうち、書き入れる場所を終わらせうるもの。本体は、SQL なら括弧の中に、JavaScript と Python なら `r'''` と `'''` の間に
書かれる。dbt に文のひな形が無い言語と種類の組では、その組。 -/
def functionBodyProblems (e : Json) : List (String × String) :=
  let config := configOf e
  let body := (e.getStr? "compiled_code").getD ""
  let literal := if quotedBody body then [] else [("the body of a function can end the quotation it is written into: compiled_code", Json.quote body)]
  match e.getStr? "language", config.getStr? "type" with
  | some "sql", some "scalar" | some "sql", some "aggregate" => placedProblems [("compiled_code", body ++ "\n")]
  | some "javascript", some "scalar" | some "javascript", some "aggregate" => literal
  | some "python", some "scalar" => literal ++
      ((["runtime_version", "entry_point"].filter fun k => !quotedOnce '"' (writtenValue ((config.get? k).getD .null))).map fun k =>
        ("config." ++ k ++ " of a function can end the quotation it is written into", ((config.get? k).getD .null).render)) ++
      match (config.get? "packages").getD .null with
      | .null => []
      | v => if v.strs?.any (·.all (quotedOnce '\'')) then [] else [("config.packages of a function can end the quotation it is written into, or is no list of texts", v.render)]
  | l, t => [("a function in a language or of a type for which dbt has no statement of its own", (l.getD "") ++ " " ++ (t.getD ""))]

/-- 意味: 関数の要素の文字列のうち、dbt が関数を作る文にそのまま書き、その場所を終わらせうるもの。名前、引数の名前と型、結果の型、本体、設定。

例: `returns` の `data_type` が `` float64 as (1); delete from `t` where true; -- `` である関数では、その型。 -/
def functionTextProblems (e : Json) : List (String × String) :=
  let returns := (((e.get? "returns").bind (·.getStr? "data_type")).getD "")
  (if relationOk "alias" e then [] else [("relation_name of a function is not `database`.`schema`.`alias` with names that can be put between backquotes as they are (none empty; no backquote, backslash, control character, quotation mark, dot, $ or *)", ((e.get? "relation_name").getD .null).render)]) ++
  (((functionArguments e).filter fun a => !(nameText ((a.getStr? "name").getD "") && argumentType ((a.getStr? "data_type").getD ""))).map fun a =>
    ("an argument of a function is not a name and one type", a.render)) ++
  (if typeText returns then [] else [("returns.data_type of a function is not one type", Json.quote returns)]) ++
  functionBodyProblems e

/-- What dbt sends for a function besides its definition, or in its place, and what no rule knows. dbt runs the hooks before and after the definition, and they can write any
table.

意味: 節 `functions` の要素を、関数を定義するだけのものとは扱えない理由。フックと、多重定義と、別の方法で実体化する設定と、それを作る文が決まらないこと（`functionText?`）と、規則の知らないキー（最上位、設定、
`depends_on` の中）と、文にそのまま書かれて場所を終わらせうる文字列（`functionTextProblems`）。

例: `pre-hook` に `delete from t where true` を持つ関数では、そのフック。 -/
def functionProblems (e : Json) : List (String × String) :=
  let config := configOf e
  (["pre-hook", "post-hook"].flatMap fun k => match config.get? k with
    | none | some .null => []
    | some (.arr hs) => hs.map fun h => ("config." ++ k ++ " of a function: dbt sends this SQL when it makes the function", h.render)
    | some v => [("config." ++ k ++ " of a function: dbt sends this SQL when it makes the function", v.render)]) ++
  (match e.get? "overloads" with
    | none | some .null | some (.arr []) => []
    | some v => [("a function with overloads: dbt sends one CREATE OR REPLACE FUNCTION for each, all under one name, and in BigQuery each of them replaces the one before; make every one a function with a name of its own", v.render)]) ++
  (if config.getStr? "materialized" == some "function" then []
  else [("a function that is not made in the standard way: config.materialized", ((config.get? "materialized").getD .null).render)]) ++
  (classify functionFields "" e ++ classifyAt functionConfigFields "" e "config" ++ classifyAt dependsOnFields "" e "depends_on").map
    (fun f => ("function: " ++ f.1, f.2)) ++
  ((grantProblems e).map (fun f => ("function: " ++ f.1, f.2)) ++
    (if (functionText? e).isSome then [] else [("a function whose statement is not known: its name, an argument, its result, its compiled code or an option of a Python function is missing, or dbt has no statement for the language and the type", idOf e)]) ++
    functionTextProblems e)

/-- 意味: 関数の要素のうち、それを作る文とフックを決める部分。 -/
def functionParts (e : Json) : List String :=
  (["relation_name", "language", "returns", "arguments", "overloads", "compiled_code"].map fun k => ((e.get? k).getD .null).render) ++
    ["type", "materialized", "volatility", "runtime_version", "entry_point", "packages", "pre-hook", "post-hook"].map fun k => (((configOf e).get? k).getD .null).render

/-- 意味: 関数の定義が、ほかのコンパイル結果で違うこと。 -/
def functionVaries (other : Option Json) (e : Json) : Bool :=
  other.any fun m => (entries m "functions").any fun kv => idOf kv.2 == idOf e && functionParts kv.2 != functionParts e

/-- 意味: 要素が作る関数の名前（引用符を除いた `relation_name`）。例: `p.mart.js_len`。 -/
def functionPath (e : Json) : String := String.ofList (((e.getStr? "relation_name").getD "").toList.filter (· != '`'))

/-- A function is an operation that sends the statement dbt writes for it, in every language. So its definition goes the way of every other: a body that is read replaces the call, and an external contract has to
state this statement, whose body is looked into. It stays a node, so that what it depends on is in the closure too.

意味: 補助の節（`exposures`、`unit_tests` など）の要素から読み取ったノード。名前（識別名）と
依存先だけを持ち、種別は「その他（節の名前）」。関数は、定義することのほかに何も送らず、それを作る文が決まれば（`functionText?`）「操作」とし、
その文を持たせる。フックか多重定義があれば、対応範囲の外とする（`functionProblems`）。 -/
def auxNode (ctx : Context) (inc fr : Option Json) (sec : String) (e : Json) : RawNode :=
  let n : RawNode := { name := idOf e, kind := .other sec, aliases := [], declaredDeps := depsOf ctx e, compiledSql := none }
  if sec = "functions" then
    let alone := (functionProblems e).isEmpty
    { n with
      defined := [functionPath e]
      kind := if alone then .operation else n.kind
      compiledSql := if alone then functionText? e else none
      runs := if alone then Runs.always ((functionText? e).toList.map fun text => [.sql .operation text]) else n.runs
      declaredUnsupported := functionProblems e ++ if functionVaries inc e || functionVaries fr e then
        [("function", "the definition of the function is not the same in the compile results")] else [] }
  else n

/-! ### Snapshots -/

/-- 意味: `nodes` の要素が、`snapshot` であること。 -/
def isSnapshot (e : Json) : Bool := e.getStr? "resource_type" == some "snapshot"

private theorem isSeed_of_isSnapshot {e : Json} (h : isSnapshot e = true) : isSeed e = false := by
  unfold isSnapshot at h
  unfold isSeed
  rw [eq_of_beq h]
  rfl

theorem program_no_snapshot {e : Json} (h : isProgramTable e = true) : isSnapshot e = false := by
  simp only [isProgramTable, Bool.and_eq_true, beq_iff_eq] at h
  simp [isSnapshot, h.1]

theorem program_no_seed {e : Json} (h : isProgramTable e = true) : isSeed e = false := by
  simp only [isProgramTable, Bool.and_eq_true, beq_iff_eq] at h
  simp [isSeed, h.1]

theorem snapshot_no_program {e : Json} (h : isSnapshot e = true) : isProgramTable e = false :=
  Bool.eq_false_iff.2 fun hp => by rw [program_no_snapshot hp] at h; cases h

/-- An expression of the author that dbt writes into its statements as it is. A comment or a semicolon in it would change the
text around it.

意味: `snapshot` の設定に書かれた式。`null` と空の文字列は「なし」。文字列でないもの、空白だけのもの、書き入れる場所を終わらせうるもの、注釈を
含むものは、読めない。 -/
def snapshotText (place : String) (v : Json) : Except (String × String) (Option String) :=
  match v with
  | .null => .ok none
  | .str s =>
    if s.isEmpty then .ok none
    else if !GoogleSql.Lex.standsAlone s || (GoogleSql.Lex.lex s.toList).any (·.kind == .comment) then
      .error (place ++ " cannot be written into the statements dbt sends (blank, an open quotation or bracket, a comment, a semicolon, or a backslash in a quotation that starts no escape of GoogleSQL)", Json.quote s)
    else .ok (some s)
  | v => .error (place ++ " is not a text", v.render)

/-- 意味: 名前 `key` の設定の値。書かれていなければ `null`。 -/
def configValue (key : String) (e : Json) : Json := ((configOf e).get? key).getD .null

/-- 意味: `snapshot` のキーの設定を読んだもの。書かれていないものと、式でない要素のあるものは、読めない。 -/
def snapshotKeyOf (e : Json) : Except (String × String) SnapshotKey :=
  match configValue "unique_key" e with
  | .arr vs => do
    let es ← vs.mapM fun v => snapshotText "an element of config.unique_key" v
    if es.isEmpty || es.contains none then .error ("config.unique_key has no key or an empty one", (Json.arr vs).render)
    else .ok (.listed (es.filterMap id))
  | v => do
    match ← snapshotText "config.unique_key" v with
    | some s => .ok (.one s)
    | none => .error ("a snapshot without config.unique_key", v.render)

/-- 意味: 引用符なしで書ける、英字・数字・下線だけの列の名前であること。 -/
def plainName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: r => (c.isAlpha || c == '_') && r.all fun x => x.isAlphanum || x == '_'

/-- The reserved keywords of GoogleSQL, as the official page on the lexical structure lists them.

意味: GoogleSQL の予約語。引用符なしでは、列の名前として書けない。 -/
def reservedWords : List String :=
  ["ALL", "AND", "ANY", "ARRAY", "AS", "ASC", "ASSERT_ROWS_MODIFIED", "AT", "BETWEEN", "BY", "CASE", "CAST",
    "COLLATE", "CONTAINS", "CREATE", "CROSS", "CUBE", "CURRENT", "DEFAULT", "DEFINE", "DESC", "DISTINCT", "ELSE",
    "END", "ENUM", "ESCAPE", "EXCEPT", "EXCLUDE", "EXISTS", "EXTRACT", "FALSE", "FETCH", "FOLLOWING", "FOR", "FROM",
    "FULL", "GRAPH_TABLE", "GROUP", "GROUPING", "GROUPS", "HASH", "HAVING", "IF", "IGNORE", "IN", "INNER",
    "INTERSECT", "INTERVAL", "INTO", "IS", "JOIN", "LATERAL", "LEFT", "LIKE", "LIMIT", "LOOKUP", "MERGE", "NATURAL",
    "NEW", "NO", "NOT", "NULL", "NULLS", "OF", "ON", "OR", "ORDER", "OUTER", "OVER", "PARTITION", "PRECEDING",
    "PROTO", "QUALIFY", "RANGE", "RECURSIVE", "RESPECT", "RIGHT", "ROLLUP", "ROWS", "SELECT", "SET", "SOME",
    "STRUCT", "TABLESAMPLE", "THEN", "TO", "TREAT", "TRUE", "UNBOUNDED", "UNION", "UNNEST", "USING", "WHEN", "WHERE",
    "WINDOW", "WITH", "WITHIN"]

/-- dbt writes a name of `check_cols` as it is into a query of its own, of which it takes the names of the columns. BigQuery names
the column of `` `a` `` `a`, and blanks around a name are no part of it.

意味: `check_cols` に書いた文字列 `s` が指す列の名前。前後の空白と、逆引用符を除く。引用符なしの予約語と、英字・数字・下線のほかの文字を含む
名前は、「なし」。

例: `` `order` `` は `order`、` status ` は `status`。引用符の無い `order` と、`customer-id` は「なし」。 -/
def checkedName? (s : String) : Option String :=
  match (s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace with
  | '`' :: r =>
    match r.reverse with
    | '`' :: name => if plainName (String.ofList name) then some (String.ofList name) else none
    | _ => none
  | r =>
    let name := String.ofList r.reverse
    if plainName name && !reservedWords.contains name.toUpper then some name else none

/-- A name written twice makes the query of dbt fail, and with it the run.

意味: `check_cols` に並べた文字列が指す列の名前の一覧。読めないものか、大文字と小文字を区別しない重複があれば「なし」。 -/
def checkedNames? (cols : List String) : Option (List String) :=
  (cols.mapM checkedName?).filter fun names => (names.map String.toLower).eraseDups.length == names.length

/-- 意味: `snapshot` の方法の設定を読んだもの。dbt が誤りとする組み合わせと、`timestamp` と `check` のほかの方法は、読めない。 -/
def snapshotStrategyOf (e : Json) : Except (String × String) SnapshotStrategy := do
  let at_ ← snapshotText "config.updated_at" (configValue "updated_at" e)
  let cols := configValue "check_cols" e
  match (configOf e).getStr? "strategy" with
  | some "timestamp" =>
    match at_, unset cols with
    | some a, true => .ok (.timestamp a)
    | none, _ => .error ("a snapshot with the strategy timestamp without config.updated_at", "")
    | some _, false => .error ("config.check_cols with the strategy timestamp", cols.render)
  | some "check" =>
    match cols with
    | .str "all" => .ok (.check none at_)
    | v => match v.strs? with
      | some (c :: cs) =>
        match checkedNames? (c :: cs) with
        | some names => .ok (.check (some names) at_)
        | none => .error ("config.check_cols has a name written twice, a reserved word without backquotes, or a text that is not read as the name of a column (letters, digits and _, with or without backquotes around it)", v.render)
      | _ => .error ("config.check_cols is neither all nor a list with at least one column", v.render)
  | _ => .error ("a snapshot strategy other than timestamp and check", (configValue "strategy" e).render)

/-- 意味: 消えたキーの扱いの設定を読んだもの。新旧 2 つの書き方を同時に使ったものは、dbt が誤りとする。 -/
def hardDeletesOf (e : Json) : Except (String × String) HardDeletes :=
  match configValue "hard_deletes" e, configValue "invalidate_hard_deletes" e with
  | .null, .null | .null, .bool false => .ok .ignore
  | .null, .bool true => .ok .invalidate
  | .str "ignore", .null => .ok .ignore
  | .str "invalidate", .null => .ok .invalidate
  | .str "new_record", .null => .ok .newRecord
  | a, b => .error ("config.hard_deletes and config.invalidate_hard_deletes are not one of the forms dbt accepts",
      a.render ++ ", " ++ b.render)

/-- 意味: dbt が加える列の名前の設定を読んだもの。知らないキー、列の名前でない値、大文字と小文字を区別しないで同じ名前の組は、読めない。 -/
def snapshotNamesOf (e : Json) : Except (String × String) SnapshotNames :=
  let v := configValue "snapshot_meta_column_names" e
  let known := ["dbt_valid_from", "dbt_valid_to", "dbt_scd_id", "dbt_updated_at", "dbt_is_deleted"]
  let named (k : String) : Option String :=
    match (v.get? k).getD .null with
    | .null => some k
    | .str s => if plainName s then some s else none
    | _ => none
  if !(v.isNull || v.isObj) || v.keys.any (fun k => !known.contains k) then
    .error ("config.snapshot_meta_column_names has another form than the examined one", v.render)
  else
    match known.mapM named with
    | some [from_, to_, id_, at_, deleted] =>
      if ([from_, to_, id_, at_, deleted].map String.toLower).eraseDups.length == 5 then
        .ok { validFrom := from_, validTo := to_, scdId := id_, updatedAt := at_, isDeleted := deleted }
      else .error ("config.snapshot_meta_column_names gives two columns one name", v.render)
    | _ => .error ("config.snapshot_meta_column_names has a value that is not a plain column name", v.render)

/-- The declaration of a snapshot, or the first reason why it cannot be read.

意味: `snapshot` の宣言を読んだもの。読めなければ、最初に見つかった理由。 -/
def snapshotRead (e : Json) : Except (String × String) SnapshotUpdate := do
  let strategy ← snapshotStrategyOf e
  let key ← snapshotKeyOf e
  let hardDeletes ← hardDeletesOf e
  let validToCurrent ← snapshotText "config.dbt_valid_to_current" (configValue "dbt_valid_to_current" e)
  let names ← snapshotNamesOf e
  -- dbt looks this column up in the existing table by its lower-case name.
  if hardDeletes == .newRecord && names.isDeleted.toLower != names.isDeleted then
    .error ("config.snapshot_meta_column_names.dbt_is_deleted has a capital letter, with hard_deletes: new_record", Json.quote names.isDeleted)
  else
    .ok { strategy, key, hardDeletes, validToCurrent, names, partition := partitionOf e, clusterBy := clusterOf e }

/-- 意味: `snapshot` の宣言。読めなければ「なし」。 -/
def snapshotOf (e : Json) : Option SnapshotUpdate :=
  match snapshotRead e with
  | .ok u => some u
  | .error _ => none

/-- 意味: `snapshot` の宣言を読めない理由。読めても、設定から組み立てる列の一覧の引用符か注釈が閉じなければ、それが理由になる。どちらでもなければ空。 -/
def snapshotRefusal (e : Json) : List (String × String) :=
  match snapshotRead e with
  | .ok u => if GoogleSql.Lex.isSealed (GoogleSql.Lex.lex u.selected.toList) then [] else
      [("the settings of a snapshot, joined as dbt writes them into the query that creates the table, leave a comment or a quotation mark open", Json.quote u.selected)]
  | .error r => [r]

/-- dbt runs the hooks with `transaction: false` of a snapshot, unlike those of a model on BigQuery. Before the first of them, before and after the run, it sends a job `commit;`, also when the
hook is empty (`run_hooks` of dbt-adapters 1.25.0, hooks.sql, lines 3 to 7). BigQuery fails with it, because no transaction is open (observed on 2026-12-28).

意味: `snapshot` のフックのうち、`transaction: false` のもの。空のものも含む。1 つでもあれば、その `snapshot` のどの実行も失敗するので、断る理由になる。 -/
def snapshotHooks (e : Json) : List (String × String) :=
  ["pre-hook", "post-hook"].flatMap fun key => ((hooksOf key e).filter (!hookRuns ·)).map fun h =>
    ("a hook with transaction: false of a snapshot, before which dbt sends a statement `commit;` that BigQuery refuses, also when the hook is empty; remove the hook, or leave transaction: false out: config." ++ key, h.render)

/-- 意味: `snapshot` が、対応範囲の外にある理由の一覧。宣言を読めないこと、知らないキーと対応していない設定、実行の場所を決めていない
フック、送る SQL を決められない設定、値の型や必須のキーの欠陥、ほかのコンパイル結果と違うコード、強制される契約、規則に合わないソースとシード。 -/
def snapshotUnsupported (ctx : Context) (inc fr : Option Json) (e : Json) : List (String × String) :=
  snapshotRefusal e ++ (classify snapshotFields "config." (configOf e) ++ (classify nodeFields "" e ++ (snapshotHooks e ++
    (nestedUnsupported false e ++
      ((shapeProblems nodeFields "snapshot" e ++ shapeProblems snapshotFields "snapshot: config" (configOf e)).map fun s => (s, "")) ++
      (if blankText ((e.getStr? "compiled_code").getD "") then [("a snapshot without compiled code", "")] else []) ++
      (if (e.getStr? "compiled_path").isNone then [("a snapshot without a compiled file to compare the code with", "")] else []) ++
      (if relationOk "alias" e then [] else
        [("relation_name is not `database`.`schema`.`alias` with names that can be put between backquotes as they are (none empty; no backquote, backslash, control character, quotation mark, dot, $ or *)", ((e.get? "relation_name").getD .null).render)]) ++
      (if enforced e then [("an enforced contract of a snapshot", "")] else []) ++
      flagDependence inc fr e ++ settingProblems ctx e ++ ephemeralProblems ctx e ++
      (depsOf ctx e).eraseDups.flatMap fun name => (ctx.badSources.lookup name).getD [] ++ (ctx.badSeeds.lookup name).getD []))))

/-- 意味: `snapshot` の実行ごとに送るもの。フックは 1 つずつ別のジョブ。`sql_header` を持つ `snapshot` は断る（`snapshotOwnFields`）。 -/
def snapshotRuns (ctx : Context) (e : Json) : Runs :=
  let around (main : List Piece) : List (List Piece) :=
    (hookSql ctx "pre-hook" e).map ([.sql .before ·]) ++ [main] ++ (hookSql ctx "post-hook" e).map ([.sql .after ·])
  let jobs := around [.main]
  { create := jobs, refresh := jobs, incremental := jobs }

/-- The node read from a snapshot. dbt compiles its query once and wraps it, for the creation and for the update; there is no run that
rebuilds the table.

意味: `snapshot` から読み取ったノード。宣言を読めれば、作り直されることの無い増分更新のノードで、作成のクエリは、書かれたクエリに dbt の列を
加えたもの、増分クエリは、書かれたクエリそのもの。分割の期限の設定があれば、モデルと同じく、行が消える期限を持つ。読めなければ、種別「その他（snapshot）」で、理由を挙げる。 -/
def snapshotNode (ctx : Context) (inc fr : Option Json) (e : Json) : RawNode :=
  match e.getStr? "compiled_code", snapshotOf e with
  | some q, some u =>
    { name := nameOf "alias" e, kind := .incremental, aliases := [], declaredDeps := (depsOf ctx e).eraseDups
      compiledSql := some (u.creation q)
      incremental := some
        { query := some q, strategy := (configOf e).getStr? "strategy"
          uniqueKey := DeclaredKey.ofJson ((configOf e).get? "unique_key")
          update := .byStatement, fullRefresh := .never, refresh := none, statement := .snapshot u }
      relation := relationOf e, runs := snapshotRuns ctx e, expires := expiryOf e, clauses := clausesOf e, options := optionsOf e, layout := layoutOf e, wrapped := true
      declaredUnsupported := snapshotUnsupported ctx inc fr e }
  | code, _ =>
    { name := nameOf "alias" e, kind := .other "snapshot", aliases := [], declaredDeps := (depsOf ctx e).eraseDups
      compiledSql := code, relation := relationOf e
      declaredUnsupported := snapshotUnsupported ctx inc fr e }

/-- 意味: `nodes` の要素一つから読み取ったノード。`snapshot` は `snapshotNode`、ほかは `modelNode`。 -/
def entryNode (ctx : Context) (inc fr : Option Json) (e : Json) : RawNode :=
  if isSnapshot e then snapshotNode ctx inc fr e else modelNode ctx inc fr e

/-- 題名: dbt のモデルとスナップショットについて、送る文にテーブルの名前として書く文字列は、`relation_name` そのものである

変数:
* `ctx` — マニフェストから作った文脈
* `inc`、`fr` — 増分更新と全件更新のマニフェスト
* `e` — `nodes` の要素
* `r` — `relation_name` の値。例: `` `p`.`mart`.`orders` `` -/
theorem relation_written (ctx : Context) (inc fr : Option Json) (e : Json) {r : String} (h : e.getStr? "relation_name" = some r) :
    (entryNode ctx inc fr e).relation = r := by
  have hr : relationOf e = r := by simp [relationOf, h]
  unfold entryNode
  split
  · unfold snapshotNode
    split <;> exact hr
  · exact hr

/-- 意味: `snapshot` に宣言された設定の一覧。 -/
def snapshotSettings (e : Json) : List DeclaredSetting :=
  settingsIn nodeFields "" e ++ settingsIn snapshotFields "config." (configOf e) ++
    (nestedObjects false e).flatMap fun x => settingsIn x.1 (x.2.1 ++ ".") x.2.2

/-- What has to be confirmed about every snapshot.

意味: どの `snapshot` についても、外で確認する事実の一覧。 -/
def snapshotFacts : List String :=
  [ "If something with the name of the snapshot exists before a run, it is a table (dbt stops at a view), and it has exactly the columns the creation of the snapshot writes: the same names with the same capital and small letters, and the same types. Otherwise dbt adds or changes columns first, and with the strategy check treats every row as changed when the query has a new column; the state after such a run is not covered.",
    "The snapshot is run by dbt build, or by dbt snapshot in its place in the order of the dependencies: dbt run does not run snapshots. In between, nothing else writes the tables that the closure reads.",
    "The SQL of the snapshot does not depend on the full-refresh flag or on the state of the warehouse at the time of compiling. dbt compiles it again for every run; compile results that were given were compared, one that was not given was not.",
    "dbt sends the standard statements for snapshots: no macro of the project or of a package replaces the strategy, the hash of the arguments, the intermediate table, the comparison of values or the MERGE." ]

/-- 意味: `snapshot` ごとの警告。設定が伴う確認する事実と、どの `snapshot` についても確認する事実（`snapshotFacts`）。 -/
def snapshotWarnings (m : Json) : List Warning :=
  ((entries m "nodes").filter fun kv => isSnapshot kv.2).flatMap fun kv =>
    settingWarnings (nameOf "alias" kv.2) (premisesIn nodeFields "" kv.2 ++ premisesIn snapshotFields "config." (configOf kv.2) ++
      (grantPremises kv.2 ++ columnDocsPremises kv.2 ++ (nestedObjects false kv.2).flatMap fun x => premisesIn x.1 (x.2.1 ++ ".") x.2.2)) ++
    snapshotFacts.map fun s => { code := "snapshot_run", subject := nameOf "alias" kv.2, confirm := s, node := nameOf "alias" kv.2 }

/-- 意味: マニフェストの `metadata`。無ければ空のオブジェクト。 -/
def metadata (m : Json) : Json := (m.get? "metadata").getD (.obj [])

/-- 意味: マニフェストに書かれた dbt の版。 -/
def version (m : Json) : String := ((metadata m).getStr? "dbt_version").getD ""

/-- Whether a version of dbt belongs to the line 1.x, to which the examined version belongs. Examined were dbt-core 1.12.8 and dbt-bigquery 1.12.5 only: the tables were made
from them. Other versions 1 were not examined. A search with regular expressions for the ways a setting is read, in dbt-core 1.0.9, 1.3.8 and 1.5.12 to 1.12.8 and in dbt-bigquery
1.0.0 to 1.11, found no key that a model on BigQuery reads and that is missing in the tables; names that are computed escape such a search. dbt 2 is another program with settings of its own.

意味: dbt の版の値 `v` が、1.x の系列のものか。調べたのは、その中の 1.12.8 だけである。 -/
def isLineOne (v : String) : Bool := v.toList.take 2 == ['1', '.']

/-- Whether a key that no rule knows is accepted with a fact to confirm (`withCustom`). The artifacts do not tell a key of the project from a setting of dbt: `config` holds both in the
same form. In the line 1.x the tables name the settings of the examined version, so that another key is most probably one of the project, and what remains is the fact to confirm. In another
line it may just as well be a setting that nobody examined.

意味: 規則が知らない設定を、確認する事実（`unknownKeyPremise`）を付けて受け入れてよいか。1.x の系列（`isLineOne`）の版でだけ受け入れる。ほかの系列では、利用者が決めたキーか、調べていない設定かを、
成果物から見分けられない。組み込みのマクロに取って代わりうるマクロが、作成・更新の文を変えないことは、そのマクロについての警告が確認を求める（`macroWarnings`）。 -/
def customAllowed (m : Json) : Bool := isLineOne (version m)

/-- What dbt writes for the declared `event_time` of a table in the filter. dbt quotes it if the entry of the column says so, or else the configuration of the
source, and it does so with the general column class (`dbt.adapters.base.column`), not with that of BigQuery: the filter then has the name in double quotes, which
BigQuery reads as a text, and the cast of that text to TIMESTAMP fails. Such a declaration is therefore not read.

意味: 要素に宣言された `event_time` の、SQL での書き方。宣言が無ければ「なし」。列の名前一つでなければ、読めないものとして空の文字列。列の記述の `quote`（無ければ、ソースの
`quoting.column`）が真のときも、空の文字列: dbt は名前を二重引用符で囲み、BigQuery はそれを列でなく文字列として読む。

例: `event_time: at` は `at`、`event_time: "date(at)"` は空の文字列。 -/
def eventField (e : Json) : Option String :=
  match (configOf e).get? "event_time" with
  | none | some .null => none
  | some (.str f) =>
    if f.isEmpty then none
    else if !plainColumn f then some ""
    else
      let own := ((columnEntries e).find? fun kv => (kv.2.getStr? "name").getD kv.1 == f).bind fun kv =>
        (kv.2.get? "quote").bind Json.bool?
      let all := ((e.get? "quoting").bind (·.get? "column")).bind Json.bool?
      some (if own.getD (all.getD false) then "" else f)
  | some _ => some ""

/-- 意味: 要素を、フックが名前で指せるテーブルとして見たもの。識別名と組にする。`name` が無ければ「なし」。テーブルを持たない
一時的なモデルなど、`relation_name` が決まった形でないものには、書き方が無い。 -/
def hookTable (leaf group : String) (e : Json) : Option (String × HookTable) :=
  (e.getStr? "name").map fun name =>
    (idOf e, { group := e.getStr? group, name, text := if relationOk leaf e then e.getStr? "relation_name" else none
               eventTime := eventField e })

/-- dbt looks a name of a hook or a model up among the macros and packages of the project before its own
`this`, `ref`, `source`, `config`, `target`, `model` and `invocation_id`.

意味: マクロ `e` が、フックと本文の中で取って代わる語。マクロかそのパッケージの名前が `this`、`ref`、`source`、`config`、`target`、`model`、`invocation_id` のどれかなら、その語。 -/
def shadowedBy (e : Json) : List String :=
  ["this", "ref", "source", "config", "target", "model", "invocation_id"].filter fun w => e.getStr? "name" == some w || e.getStr? "package_name" == some w

/-- 意味: 組み込みでないマクロが、フックの中で取って代わる語の一覧。 -/
def hookShadowsOf (m : Json) : List String :=
  ((entries m "macros").filter fun kv => !isBuiltinMacro kv.2).flatMap fun kv => shadowedBy kv.2

/-- 意味: ソース一つについての、対応範囲の外にある理由。`names`（ノードの名前の一覧）に同じ名前があることも、理由になる。 -/
def problemsOfSource (names : List String) (e : Json) : List (String × String) :=
  (classify sourceFields "" e ++
    (if relationOk "identifier" e || metadataSourceOk e then [] else
      [("relation_name is not `database`.`schema`.`identifier` with names that can be put between backquotes as they are (none empty; no backquote, backslash, control character, quotation mark, dot, $ or *, except * at the end of the identifier)",
        ((e.get? "relation_name").getD .null).render)]) ++
    (if names.contains (nameOf "identifier" e) then
      [("the declared source is a table that a node of this project builds",
        "dbt does not order the run by it; use ref() instead of source()")]
     else [])).map
    fun f => ("source " ++ nameOf "identifier" e ++ ": " ++ f.1, f.2)

/-- 意味: シードの `column_types` の値のうち、型一つと読めないもの。行の無いファイルでは、dbt は空のテーブルを作る文に、型をそのまま書く。 -/
def seedTypeProblems (e : Json) : List (String × String) :=
  ((((configOf e).get? "column_types").getD .null).fields.filter fun kv => !(kv.2.str?).any typeText).map fun kv =>
    ("config.column_types is not one type: " ++ kv.1, kv.2.render)

/-- 意味: シード一つについての、対応範囲の外にある理由。設定の表に無いキー、対応していない設定（読み込みの前後の SQL など）、
関係の書き方の違いを挙げる。シードを読むモデルの理由になる。 -/
def problemsOfSeed (e : Json) : List (String × String) :=
  (classify seedFields "" e ++ classifyAt seedConfigFields "" e "config" ++ grantProblems e ++ optionProblems e ++ expiryProblems e ++ seedTypeProblems e ++ docProblems e ++ labelProblems e ++
    (if relationOk "alias" e then [] else
      [("relation_name is not `database`.`schema`.`alias` with names that can be put between backquotes as they are (none empty; no backquote, backslash, control character, quotation mark, dot, $ or *)", ((e.get? "relation_name").getD .null).render)])).map
    fun f => ("seed " ++ nameOf "alias" e ++ ": " ++ f.1, f.2)

/-- What the artifact says about the table of a seed. The checksum is taken only where it is one: of a file
above 1 MiB dbt records the path of the file instead, which is neither an identification nor to be shown.

意味: シードのテーブルについて、成果物に書かれていること。型は `config.column_types` に書かれたもの。識別値は、dbt が内容の
SHA-256 を記録したときだけのもの（大きなファイルについて、dbt は内容の代わりにパスを記録する）。 -/
def seedTable (e : Json) : FileTable :=
  { name := nameOf "alias" e
    types := (((configOf e).get? "column_types").getD .null).fields.map fun kv => (kv.1, (kv.2.str?).getD kv.2.render)
    checksum := (e.get? "checksum").bind fun c => if c.getStr? "name" == some "sha256" then c.getStr? "checksum" else none }

/-- 意味: マニフェストのシードの一覧（`seedTable`）。 -/
def seedTables (m : Json) : List FileTable :=
  ((entries m "nodes").filter fun kv => isSeed kv.2).map fun kv => seedTable kv.2

/-- What has to be confirmed about the rows and the columns of a seed. It is listed for every seed.

意味: シードを入力テーブルとして扱うときに、外で確認する事実の文。行がファイルのものであること、読み込みが読む文より前に終わったこと、dbt が推測した型を挙げる。
ファイルの内容について要件が頼ることは、これとは別に、要件の前提として書く。 -/
def seedPremise (e : Json) : String :=
  let t := seedTable e
  "The table holds the rows that the last successful dbt seed or dbt build, run without --empty, loaded from the CSV file of the seed" ++
  (match t.checksum with
    | some c => "; the text of that file has the checksum " ++ c ++ " (SHA-256 of the text as dbt normalises it, not the output of sha256sum)"
    | none => "; dbt recorded no checksum of the file because of its size, so the artifacts do not show whether the file was changed") ++
  ". The load ended before the first statement of the run that reads the table, or that reads a wildcard table its name matches. Its rows may change between two statements of a run; what is assumed of them has to hold whenever a statement reads them. Flowtract does not read the file, and the processing that makes these rows - the file and its loading - is no part of what is verified: what a requirement needs of the rows is stated as an assumption. " ++
  (if t.types.isEmpty then "The artifact states the type of no column; dbt inferred all of them from the values in the file."
   else "The artifact states the types of these columns: " ++ ", ".intercalate (t.types.map (·.1)) ++
    ". dbt inferred the types of the others from the values in the file, and it ignores a stated name that is not, letter case included, a column of the file.")

/-- 意味: シードの設定と列の記述が伴う、外で確認する事実（場所と文）。 -/
def seedPremises (e : Json) : List (String × String) :=
  premisesIn seedFields "" e ++ premisesIn seedConfigFields "config." (configOf e) ++
    (grantPremises e ++ columnDocsPremises e ++ (columnEntries e).flatMap fun c => premisesIn columnFields ("columns." ++ c.1 ++ ".") c.2)

/-- 意味: シードの読み込みについての警告。どのシードについても必ずある。 -/
def seedLoad (e : Json) : Warning :=
  { code := "seed_load", subject := nameOf "alias" e, confirm := seedPremise e, node := nameOf "alias" e }

/-- The warnings about a seed. A seed is no node, so its hooks are in no list of nodes that were not analysed; the
warning about them belongs to no node and is therefore handed on for every target.

意味: シード一つについての警告。読み込みの前提、設定が伴う確認する事実、読み込みの前後に送られる SQL。 -/
def seedWarnings (e : Json) : List Warning :=
  seedLoad e :: (settingWarnings (nameOf "alias" e) (seedPremises e) ++
    (["pre-hook", "post-hook"].flatMap fun key => (hooksOf key e).map fun h =>
      { code := "seed_hook", subject := nameOf "alias" e ++ ": config." ++ key ++ " " ++ ((h.get? "sql").getD .null).render
        confirm := "dbt sends this SQL when it loads the seed; it was not analysed. A model that reads the seed is outside the supported range. To be confirmed outside Flowtract for every other table: the SQL changes no table that the verified table is computed from." }))

/-- 意味: 1 つ以上あり、どれも同じときの、その値。 -/
def agreed (xs : List String) : Option String :=
  match xs with
  | [] => none
  | x :: r => if r.all (· == x) then some x else none

/-- The project of the target. With its own `generate_database_name`, dbt gives it to a model or seed without a `database` (a catalog may name another project: such an entry is not used). A project that
has a macro of that name decides it itself. The value is a stated premise (`hookWarnings`). Sources are not used: dbt writes null for `unrendered_database` also where the source names its project with `project:`,
the other word for `database`.

意味: 成果物に現れる、実行先のプロジェクト。どの現れも同じでなければ「なし」。 -/
def targetProject (m : Json) : Option String :=
  agreed ((entries m "nodes").filterMap fun kv =>
      let c := configOf kv.2
      if !(kv.2.getStr? "resource_type").any ["model", "seed"].contains || !((c.get? "catalog_name").getD .null).isNull then none
      else match c.get? "database" with
        | some .null => kv.2.getStr? "database"
        | _ => none)

/-- The dataset of the target. The built-in `generate_schema_name` gives an entry without a `schema` this one, and an entry with the `schema` s the one named by it,
an underscore and s. A macro of the project often gives s alone; such an entry shows nothing. The value is a stated premise (`hookWarnings`).

意味: 成果物に現れる、実行先のデータセット。どの現れも同じでなければ「なし」。例: `schema: mart` のモデルが `prod_mart` に作られるなら、`prod`。 -/
def targetSchema (m : Json) : Option String :=
  (agreed ((entries m "nodes").filterMap fun kv =>
    if !(kv.2.getStr? "resource_type").any ["model", "seed"].contains then none
    else match (configOf kv.2).get? "schema", kv.2.getStr? "schema" with
      | some .null, some s => some s
      | some (.str c), some s =>
        let own := trimSpace c.toList
        if s.toList == own then none
        else if ('_' :: own).isSuffixOf s.toList then some (String.ofList (s.toList.take (s.toList.length - own.length - 1)))
        else some ""
      | _, _ => none)).filter (!·.isEmpty)

/-- 意味: 成果物に記録された、実行先の名前（`dbt compile --target` で指定したとき）。`r` は `run_results.json`。 -/
def targetName (r : Option Json) : Option String := (r.bind (·.get? "args")).bind (·.getStr? "target")

/-- 意味: フックの中の `target` の項目のうち、成果物から決まるものと、その値。 -/
def targetValues (m : Json) (r : Option Json) : List (String × String) :=
  let named (keys : List String) (v : Option String) := v.toList.flatMap fun x => keys.map (·, x)
  named ["project", "database"] (targetProject m) ++ named ["dataset", "schema"] (targetSchema m) ++
    named ["name", "target_name"] (targetName r) ++ named ["type"] ((metadata m).getStr? "adapter_type")

/-- 意味: マニフェストから作る、ノードを読むときの文脈。`r` は、作成の状態の `run_results.json`。 -/
def contextOf (m : Json) (r : Option Json := none) : Context :=
  let names := nodeNames m
  let ephemeral := ((entries m "nodes").filter fun kv => isEphemeral kv.2).map fun kv => (idOf kv.2, dependsOn kv.2)
  { names := idMap m
    hookRefs := (entries m "nodes").filterMap fun kv => hookTable "alias" "package_name" kv.2
    hookSources := (entries m "sources").filterMap fun kv => hookTable "identifier" "source_name" kv.2
    hookShadows := hookShadowsOf m
    target := targetValues m r
    ephemeral, behind := behindAll ephemeral
    badEphemerals := ((entries m "nodes").filter fun kv => isEphemeral kv.2 && !(problemsOfEphemeral kv.2).isEmpty).map
      fun kv => (idOf kv.2, problemsOfEphemeral kv.2)
    badSources := ((entries m "sources").filter fun kv => !(problemsOfSource names kv.2).isEmpty).map
      fun kv => (sourceName names kv.2, problemsOfSource names kv.2)
    badSeeds := ((entries m "nodes").filter fun kv => isSeed kv.2 && !(problemsOfSeed kv.2).isEmpty).map
      fun kv => (nameOf "alias" kv.2, problemsOfSeed kv.2)
    custom := customAllowed m
    sourceTexts := (entries m "sources").filterMap fun kv =>
      if names.contains (nameOf "identifier" kv.2) then none
      else (kv.2.getStr? "relation_name").map (·, nameOf "identifier" kv.2)
    views := ((entries m "nodes").filter fun kv => kindOf kv.2 == .view).map fun kv => (idOf kv.2, dependsOn kv.2)
    tables := ((entries m "nodes").filter fun kv => !isSeed kv.2 && kindOf kv.2 != .view).map fun kv => (idOf kv.2, kv.2) }

/-- 題名: dbt のマニフェストを読むとき、一時的なモデルの依存に循環が無ければ、どの一時的なモデルもちょうど 1 回だけ置き換えられる

The chain from the reading: `Adapter.recognise` calls `read`, `read` calls `nodes` once and `writers` once, and these take `contextOf` once and once per given manifest.
That `contextOf` makes `behind` from this table (`behindAll`) is its definition and not part of the statement: an equation would hold for the definition
that follows every path too.

変数:
* `m` — 作成の状態のマニフェスト
* `r` — その `run_results.json`（あれば）
* `id` — 一時的なモデルの識別名。例: `model.shop.eph` -/
theorem context_behind_once (m : Json) (r : Option Json) (hc : ∀ id, ¬ Once.Below (contextOf m r).ephemeral id id) :
    let eph := (contextOf m r).ephemeral
    let make := fun ds : List (String × Option (List String)) => (ds.flatMap fun d => d.2.getD [d.1]).eraseDups
    Once.settle eph make ((eph.map (·.2.length)).sum + 2 * eph.length) (eph.map (·.1, none)) [] = some (behindTable eph) ∧
      ((behindTable eph).map (·.1)).Nodup ∧ ∀ id, id ∈ (behindTable eph).map (·.1) ↔ id ∈ eph.map (·.1) :=
  Once.table_once _ _ _ hc

/-- 意味: マニフェストから読み取ったノードの一覧。シードを除く `nodes` の要素、補助の節の要素の順。シードは入力テーブルである（`sources`）。 -/
def nodes (m : Json) (inc fr : Option Json) (r : Option Json := none) : List RawNode :=
  let ctx := contextOf m r
  ((entries m "nodes").filter fun kv => !isSeed kv.2).map (fun kv => programAt ctx inc fr kv.2 (entryNode ctx inc fr kv.2)) ++
    auxSections.flatMap fun sec => (entries m sec).map fun kv => auxNode ctx inc fr sec kv.2

theorem kindOf_supported {e : Json} (h : supportedNodeKind (kindOf e) = true) :
    e.getStr? "resource_type" = some "model" ∧ e.getStr? "language" = some "sql" ∧
      ∃ mat ∈ ["table", "view", "incremental", "materialized_view"], (configOf e).getStr? "materialized" = some mat := by
  have get {o : Option String} {s : String} (hs : s ≠ "unknown") (ho : o.getD "unknown" = s) : o = some s := by
    cases o with
    | none => exact absurd ho.symm hs
    | some _ => exact congrArg some ho
  unfold kindOf at h
  dsimp only at h
  split at h
  · rename_i h1
    split at h
    · rename_i h2
      refine ⟨get (by decide) h1, get (by decide) h2, ?_⟩
      split at h
      · rename_i h3; exact ⟨_, by simp, get (by decide) h3⟩
      · split at h
        · rename_i h3; exact ⟨_, by simp, get (by decide) h3⟩
        · split at h
          · rename_i h3; exact ⟨_, by simp, get (by decide) h3⟩
          · split at h
            · rename_i h3; exact ⟨_, by simp, get (by decide) h3⟩
            · cases h
    · cases h
  · cases h

/-- **Only what dbt is known to send statements for is read as something Flowtract supports.** Every other kind of entry is a node of kind `other`: a target whose closure holds one is
refused (`target_order_closure`). The statements dbt has for each kind were read in dbt-bigquery 1.12.5; that this list of kinds is what the rules know is what is proved here.

題名: 対応する種別で読み取られる dbt のノードは、SQL で書いた 4 種類のモデル、snapshot、プログラムが作るテーブル、断る理由の無い関数のどれかである

変数:
* `m` — 作成の状態のマニフェスト。例: `manifest.json` の値
* `inc`、`fr` — 増分の状態のものと、全件更新のもの（あれば）
* `n` — 読み取ったノード。例: 種別「増分更新」のノード -/
theorem supported_kinds (m : Json) (inc fr : Option Json) (n : RawNode) {r : Option Json} (hn : n ∈ nodes m inc fr r) (h : supportedNodeKind n.kind = true) :
    (∃ kv ∈ entries m "nodes", n = programAt (contextOf m r) inc fr kv.2 (entryNode (contextOf m r) inc fr kv.2) ∧
      (isProgramTable kv.2 = true ∨ isSnapshot kv.2 = true ∨
        kv.2.getStr? "resource_type" = some "model" ∧ kv.2.getStr? "language" = some "sql" ∧
          ∃ mat ∈ ["table", "view", "incremental", "materialized_view"], (configOf kv.2).getStr? "materialized" = some mat)) ∨
    ∃ kv ∈ entries m "functions", n = auxNode (contextOf m r) inc fr "functions" kv.2 ∧ functionProblems kv.2 = [] := by
  unfold nodes at hn
  rcases List.mem_append.1 hn with hn | hn
  · obtain ⟨kv, hkv, rfl⟩ := List.mem_map.1 hn
    refine .inl ⟨kv, (List.mem_filter.1 hkv).1, rfl, ?_⟩
    by_cases hp : isProgramTable kv.2 = true
    · exact .inl hp
    by_cases hs : isSnapshot kv.2 = true
    · exact .inr (.inl hs)
    refine .inr (.inr (kindOf_supported ?_))
    rw [programAt_other _ _ _ _ _ (by simpa using hp)] at h
    unfold entryNode at h
    rw [ite_eq_right hs] at h
    change supportedNodeKind (nodeKind inc fr kv.2) = true at h
    unfold nodeKind at h
    split at h
    · cases h
    · split at h
      · cases h
      · exact h
  · obtain ⟨sec, _, hn⟩ := List.mem_flatMap.1 hn
    obtain ⟨kv, hkv, rfl⟩ := List.mem_map.1 hn
    by_cases hs : sec = "functions"
    · subst hs
      refine .inr ⟨kv, hkv, rfl, ?_⟩
      cases hf : functionProblems kv.2 with
      | nil => rfl
      | cons x xs => simp [auxNode, hf, supportedNodeKind] at h
    · simp [auxNode, hs, supportedNodeKind] at h

/-- 意味: マニフェストから読み取った入力テーブルの名前の一覧。宣言されたソース（`sourceName`）と、シード。 -/
def sources (m : Json) : List String :=
  let names := nodeNames m
  (entries m "sources").map (fun kv => sourceName names kv.2) ++
    ((entries m "nodes").filter fun kv => isSeed kv.2).map fun kv => nameOf "alias" kv.2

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
    else if isSeed kv.2 then
      shapeProblems seedFields (label ++ " node " ++ kv.1) kv.2 ++
      shapeProblems seedConfigFields (label ++ " node " ++ kv.1 ++ " config") (configOf kv.2)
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
`compiled_code` を持つどのノードと関数についても、`compiled_path`（`normalPath` で直したもの）の末尾が
そのパスであるファイルがあり、
内容が（改行の前の CR を除いて）一致すること。ファイルが無い、UTF-8 でない、内容が食い違う
ときは、成果物が「使えない」。`compiled_path` を持たないノードは、対応している種別のモデル、プログラムがテーブルを作るモデル、作る文が決まる関数なら
「使えない」とし、コードをどこにも使わないもの（フック、操作など）なら
照らし合わせない。`snapshot` では、対応範囲の外にある理由になる（`snapshotUnsupported`）。 -/
def textProblems (label : String) (m : Json) (texts : List (String × Option String)) :
    List String :=
  (entries m "nodes" ++ entries m "functions").flatMap fun kv =>
    match kv.2.getStr? "compiled_code" with
    | none => []
    | some code =>
      match kv.2.getStr? "compiled_path" with
      | none =>
        -- A node of a kind that is never supported (a hook, an operation) may carry
        -- compiled code without a file; its code is not used for anything.
        if supportedNodeKind (kindOf kv.2) || isProgramTable kv.2 || (functionText? kv.2).isSome then
          [label ++ ": node " ++ kv.1 ++ " has compiled code but no compiled_path"]
        else []
      | some path =>
        let file := normalPath path
        match texts.find? fun t => file == t.1 || file.endsWith ("/" ++ t.1) with
        | none => [label ++ ": the compiled file of node " ++ kv.1 ++ " is missing"]
        | some (_, none) =>
          [label ++ ": the compiled file of node " ++ kv.1 ++ " is not valid UTF-8"]
        | some (_, some text) =>
          if dropCr text == dropCr code then []
          else [label ++ ": the compiled file of node " ++ kv.1 ++
            " differs from compiled_code in the manifest"]

/-- The items of a list in an order that depends on the items only.

意味: 配列の要素を、書き方の順に並べ直したもの。配列でない値は、そのまま。並びに意味の無い一覧を比べるために使う。 -/
def inAnyOrder : Json → Json
  | .arr xs => .arr (xs.mergeSort fun a b => decide (a.render ≤ b.render))
  | j => j

/-- 意味: 要素の書き方のうち、同じ本文を読み直すだけで並びが変わりうる一覧の並びを、そろえたもの。依存先（`depends_on.nodes`）と、`source` の呼び出しの一覧（`sources`）、`ref` の呼び出しの
一覧（`refs`）である。dbt は、本文を実行せずに読んだとき、`source` の呼び出しを集合で受け渡すので、2 つ以上のソースを読むモデルでは、並びがコンパイルの
たびに変わる（調べた版で観察した）。どの規則も、この並びを使わない: 依存先は作成の状態のものを読み、`refs` と `sources` は「効果が無い」。何が入っているかの違いは、残る（`inAnyOrder_perm`）。 -/
def withoutListOrder (e : Json) : Json :=
  match e with
  | .obj fs => .obj (fs.map fun kv =>
      if kv.1 == "sources" || kv.1 == "refs" then (kv.1, inAnyOrder kv.2)
      else if kv.1 == "depends_on" then (kv.1, match kv.2 with
        | .obj ds => .obj (ds.map fun d => if d.1 == "nodes" then (d.1, inAnyOrder d.2) else d)
        | j => j)
      else kv)
  | j => j

theorem sameItems_texts : ∀ {a b : List Json}, (∀ x ∈ a, ∃ s, x = .str s) → Json.sameItems a b = true → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [Json.sameItems] at h
  | _ :: _, [], _, h => by simp [Json.sameItems] at h
  | x :: xs, y :: ys, hx, h => by
    obtain ⟨s, rfl⟩ := hx x (List.mem_cons_self ..)
    rw [Json.sameItems, Bool.and_eq_true] at h
    rw [sameItems_texts (fun z hz => hx z (List.mem_cons_of_mem _ hz)) h.2]
    cases y <;> simp_all [Json.same]

/-- 題名: 並びをそろえて同じになる文字列の一覧は、同じ文字列を同じ回数だけ持つ

変数:
* `a` — 一方の一覧
* `b` — もう一方の一覧 -/
theorem inAnyOrder_perm {a b : List Json} (ha : ∀ x ∈ a, ∃ s, x = .str s)
    (h : (inAnyOrder (.arr a)).same (inAnyOrder (.arr b)) = true) : a.Perm b := by
  unfold inAnyOrder Json.same at h
  have := sameItems_texts (fun x hx => ha x (List.mem_mergeSort.1 hx)) h
  exact (List.mergeSort_perm a _).symm.trans (this ▸ List.mergeSort_perm b _)

/-- 意味: ノードの値から、コンパイルのたびに決まる部分を取り除いたもの: 作成時刻と、展開の結果である `compiled_code`、`extra_ctes`（使った
一時的なモデルの展開済みの SQL。`compiled_code` に含まれている）、`depends_on` の `macros`、設定の `sql_header`（コンパイル結果ごとに別に
読む）と、コンパイルした場所を含む `compiled_path`（ファイルとの対応は、コンパイル結果ごとに `textProblems` が
確かめる）と `root_path`（シードにだけ書かれる、プロジェクトの絶対パス）。`depends_on.macros` は、そのコンパイルで本文を展開
したときに実際に呼ばれたマクロの一覧で、展開された分岐によって変わる（調べた版の実際の成果物で、
全件更新の指定のもとで `is_incremental()` に達しない本文のモデルは、この一覧に `is_incremental`
を持たなかった）。読み取りの規則は、この一覧を使わない（`dependsOnFields` で「効果が無い」）。
対応している種別のモデルでは、設定（`config`）の全体と、その写し（`unrendered_config`、`tags`、`meta`。どれも読み取りに
使わない）も取り除く。設定の違いは、モデルごとに判定する（`changedSettings`）。ほかの種別の要素の設定は、比べるために残す。
種別が、一方でだけ対応しているものになるときも、残した設定の違いとして見つかる。依存先と、`source`、`ref` の呼び出しの一覧は、並びをそろえる（`withoutListOrder`）。 -/
def withoutRendering (e : Json) : Json :=
  withoutListOrder <| match e.without (["created_at", "compiled_code", "compiled_path", "root_path", "extra_ctes"] ++
      (if supportedNodeKind (kindOf e) then ["config", "unrendered_config", "tags", "meta"] else [])) with
  | .obj fs => .obj (fs.map fun kv =>
      if kv.1 == "depends_on" then (kv.1, kv.2.without ["macros"])
      else if kv.1 == "config" then (kv.1, kv.2.without ["sql_header"]) else kv)
  | j => j

-- Two sources in another order are no difference; another source is one, and so is one of them twice.
#guard
    let node (a b : String) : Json := .obj [("sources", .arr [.arr [.str "raw", .str a], .arr [.str "raw", .str b]]),
      ("depends_on", .obj [("macros", .arr []), ("nodes", .arr [.str ("source.p.raw." ++ a), .str ("source.p.raw." ++ b)])])]
    (withoutRendering (node "eu" "us")).same (withoutRendering (node "us" "eu")) &&
      !(withoutRendering (node "eu" "us")).same (withoutRendering (node "us" "ca")) &&
      !(withoutRendering (node "eu" "us")).same (withoutRendering (node "us" "us"))

/-- The sections whose content is not compared between two compile results: `disabled` has no effect on what is
read, and its entries are lists with times of their own; the other three are computed by dbt from sections that are compared.

意味: 2 つのコンパイル結果の間で、内容を比べない節の一覧。`disabled` は読み取りに影響せず、要素ごとに作成時刻を持つ。ほかの 3 つは、
dbt が、比べる節（ノードの依存先など）から計算したものである。 -/
def derivedSections : List String := ["disabled", "parent_map", "child_map", "group_map"]

/-- 意味: 2 つのコンパイル結果を比べる前に、節の値から、比べない部分を取り除いたもの。`nodes` と `functions` の要素からは、
コンパイルのたびに決まる部分（`withoutRendering`）を、ほかの節の要素からは作成時刻（`created_at`）を除く。
コンパイル済みコードの違いは、「使えない」ではなく、ノードごとに判定する（`flagDependence`）。内容を比べない節
（`derivedSections`）は、節があるかどうかだけを残す。 -/
def comparable (sec : String) (v : Json) : Json :=
  if derivedSections.contains sec then .null
  else match v with
  | .obj es => .obj (es.map fun kv =>
      (kv.1, if sec == "nodes" || sec == "functions" then withoutRendering kv.2 else kv.2.without ["created_at"]))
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

/-- The order of the declared columns.

意味: 2 つのコンパイル結果の間で、`nodes` の要素それぞれの、宣言された列（`columns`）のキーの並びが同じであることを
確かめる検査。値どうしの比較（`Json.same`）はオブジェクトの組の順序に依らないので、順序に意味のある列の並びは別に
比べる。違えば、成果物は「使えない」。列は作成の状態のマニフェストから読むので、ほかのコンパイル結果で列の順が違うと、
どちらが正しいか分からない。**節の要素の並びは比べない。** dbt は、変わったファイルだけを読み直すとき、その要素を節の
最後に移すので、同じプロジェクトでも並びは違いうる。ノードとソースの順は作成の状態のものを使い、ほかのコンパイル結果の
要素は識別名で引く。一方にしか無い要素は、`pairProblems` が見つける。

例: 増分の状態のマニフェストで、あるモデルの列が `customer_id`、`order_id` の順、作成の状態では
`order_id`、`customer_id` の順なら、欠陥として挙げる。 -/
def orderProblems (what : String) (c i : Json) : List String :=
  ((entries c "nodes").filter fun kv =>
      ((entries i "nodes").lookup kv.1).map (fun e => ((e.get? "columns").getD .null).keys) !=
        some ((kv.2.get? "columns").getD .null).keys &&
      ((entries i "nodes").lookup kv.1).isSome).map
    (fun kv => "--compiled and " ++ what ++ ": the two compile results do not list the same declared columns of node " ++ kv.1 ++ " in the same order (a column is in only one of them, or the order differs)")

/-- **Two compile results must be of the same project in the same state.** They may differ
only in the times, the invocation, and what a rendering determines (`withoutRendering`). A
difference of the compiled code is judged for the node (`flagDependence`), not for the artifact.

意味: 2 つのコンパイル結果（作成の状態のものと、増分の状態のもの、または全件更新のもの）が、同じ
プロジェクトの同じ状態から作られたものであることを確かめる検査。`metadata` 以外のすべての節が、
作成時刻と、コンパイルのたびに決まる部分（`withoutRendering`）を除いて一致し（`derivedSections` の節は、
あるかどうかだけを比べる）、`metadata` のうち版・アダプタ・
プロジェクト・引用の設定・環境が一致し、`run_results.json` の変数（`args.vars`）と、書かれていれば
ターゲットとプロファイルの名前（`args.target`、`args.profile`。どちらにも無ければ一致とする）が
一致すること。マクロの本文、ノードの元のコード・依存、ソースも、この比較に含まれる（対応している種別のモデルの設定は、
モデルごとに判定する。`changedSettings`）。値の
比較はオブジェクトの組の順序に依らないので、宣言された列の並びは、`orderProblems` で別に比べる。`what` は、
報告に書く、2 つ目のコンパイル結果の呼び名。 -/
def pairProblems (what : String) (c i : Json) (crr irr : Json) : List String :=
  orderProblems what c i ++
  (((c.keys ++ i.keys).eraseDups.filter (· != "metadata")).filter fun k =>
      !sameOpt ((c.get? k).map (comparable k)) ((i.get? k).map (comparable k))).map
    (fun k => "--compiled and " ++ what ++ ": the two compile results differ in " ++ k ++
      " (apart from times and from what each compile renders anew)") ++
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
2 つが食い違う点。`wantFlag` は、`x` が全件更新のコンパイル結果のとき真。 -/
def secondProblems (wantFlag : Bool) (c x : Compiled) : List String :=
  (match c.manifest, x.manifest with
    | some cm, some xm => invocationProblems c.label x.label cm xm
    | _, _ => []) ++
  compiledProblems wantFlag x ++
  match c.manifest, x.manifest, c.runResults, x.runResults with
  | some cm, some xm, some crr, some xrr => pairProblems x.label cm xm crr xrr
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

/-- What the manifest declares, outside the nodes, that is refused.

意味: マニフェストが、ノードの外で宣言している、受け入れられないものの一覧。マニフェストと `metadata` の、
知らないキー。どのノードにも帰せられないので、成果物全体が対応範囲の外になる。ソースについての理由は、
それを読むノードの理由になる（`sourceProblems`）。 -/
def unsupported (m : Json) : List (String × String × String) :=
  (classify topFields "" m).map (fun f => ("", f.1, f.2)) ++
  (classify metadataFields "metadata." (metadata m)).map (fun f => ("", f.1, f.2))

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
ノードでは、全件更新のための証明を別に書く必要が無い（`Verify.Program.goals_without_refresh`）。 -/
def sameRefresh (m : Json) (fr : Option Json) : List String :=
  ((entries m "nodes").filter fun kv =>
    isIncrementalModel kv.2 && !neverRebuilt kv.2 && fr.isSome &&
      kv.2.getStr? "compiled_code" == incrementalCode fr kv.1).map fun kv =>
    nameOf "alias" kv.2

/-- 意味: 要素が、テーブル、ビュー、マテリアライズドビューのどれかのモデルであること。 -/
def isTableOrView (e : Json) : Bool := kindOf e == .table || kindOf e == .view || kindOf e == .materializedView

/-- 意味: 名前が `name` の `snapshot` か関数を、全件更新の指定つきの展開と比べていないことの警告。 -/
def flagUnseen (name : String) : Warning :=
  { code := "flag_dependence_not_checked", subject := name
    confirm := "No compile result of the explicit full refresh was given, so the SQL of this snapshot or function was not compared with its rendering under the full-refresh flag. dbt passes the flag (flags.FULL_REFRESH) to every rendering, and a run with the flag does not rebuild a snapshot. To be confirmed outside Flowtract: this SQL does not depend on the full-refresh request of a run." }

/-- The warnings about SQL that may depend on the full-refresh request of a run.

意味: 本文が実行時の全件更新の指定に依存しうることについての警告。全件更新の指定は、増分更新の
モデルだけでなく、どのモデルの本文の展開にも渡る（`flags.FULL_REFRESH`）。形式モデルは、テーブル・
ビューにはクエリを一つ、作り直さないと宣言された増分更新のモデルには作成のクエリと増分クエリ
だけを持つので、これらの本文が指定に依存しないことが、検証結果の前提になる。

* 全件更新のコンパイル結果が与えられていないとき: テーブル・ビューのモデル（プログラムがテーブルを作るものも含む）、`snapshot`、関数と、作り直さないと宣言
  された増分更新のモデルの**すべて**に、`flag_dependence_not_checked`（何も比べていない）。
* 与えられているとき: テーブル・ビュー・`snapshot`・関数は比べてあり（違えば対応範囲外。`flagDependence`、`functionVaries`）、警告は
  出さない。作り直さないと宣言された増分更新のモデルには `flag_dependence_one_rendering`（指定つきの
  展開の一つとだけ比べた。そのコンパイルのときの倉庫の状態は記録されていない）。

警告の対象は、成果物のすべてのモデルであり、対象の依存閉包に限らない。

対象の指定がテーブル・ビューだけを閉包に持つときにも全件更新のコンパイル結果を要求する、という
規則にはしていない（実装者の判断、未承認。オーナーの未決事項）。 -/
def flagWarnings (m : Json) (fr : Option Json) : List Warning :=
  (if fr.isNone then (entries m "functions").map fun kv => flagUnseen (idOf kv.2) else []) ++
  (entries m "nodes").filterMap fun kv =>
    if fr.isNone then
      if isSnapshot kv.2 then some (flagUnseen (nameOf "alias" kv.2)) else
      if isTableOrView kv.2 || isProgramTable kv.2 then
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

/-- 意味: マニフェスト `m` の、`on-run-start` と `on-run-end` のフックの名前の並び。 -/
def projectHooks (m : Json) : List String := ((entries m "nodes").filter fun kv => isOperation kv.2).map fun kv => nameOf "alias" kv.2

/-- 意味: 名前が `names` の、プロジェクトのフックの文を、渡されていないコンパイル結果のものとは比べていないことの警告。`inc` と `fr` は、増分の状態のものと、全件更新のもの。 -/
def hookUnseen (inc fr : Option Json) (names : List String) : Warning :=
  { code := "hook_text_not_compared", subject := ", ".intercalate names
    confirm := "dbt renders the hooks of the project (on-run-start, on-run-end) anew for every run. What a hook does before the nodes concerns the same run, what it does after them the next one. No compile result was given of " ++
      " or of ".intercalate ((if inc.isNone then ["the incremental state (--compiled-incremental)"] else []) ++ if fr.isNone then ["the explicit full refresh (--compiled-full-refresh)"] else []) ++
      ", so what these hooks send in such a run is not known and was not examined. To be confirmed outside Flowtract: in such a run they send what they send in the creation state, or at least make, change and drop the same functions, procedures, models, views and tables in the same way." }

/-- **One warning for all hooks**, whatever their creation text says: a hook that only writes a log there can drop a function under the full-refresh flag. A hook after the nodes is named as well, since the next run meets what it left.

意味: `on-run-start` か `on-run-end` のフックがあり、増分の状態か全件更新のコンパイル結果が渡されていないときの、1 つの警告。すべてのフックを挙げる。 -/
def hookTextWarnings (m : Json) (inc fr : Option Json) : List Warning :=
  if (inc.isSome && fr.isSome) || (projectHooks m).isEmpty then [] else [hookUnseen inc fr (projectHooks m)]

/-- 意味: バージョンのあるモデルの最新の版で、設定 `latest_version_pointer.enabled` が書かれていないこと。dbt は、このとき、
版の付かない名前のビューを書くかどうかを、実行の指定から決める。 -/
def latestByDefault (e : Json) : Bool :=
  match e.get? "version", e.get? "latest_version" with
  | some v, some l => !v.isNull && v.same l &&
    ((((configOf e).get? "latest_version_pointer").bind (·.get? "enabled")).getD .null).isNull
  | _, _ => false

/-- 意味: 実行の指定 `latest_version_pointer_enabled_by_default` が有効であること。作成の状態の `run_results.json` の `args` による。 -/
def pointerDefault (rr : Option Json) : Bool :=
  (rr.bind fun r => (runArgs r).get? "latest_version_pointer_enabled_by_default").bind Json.bool? == some true

/-- The database and the schema are those of the model; the name is the one the setting gives, or that of the model
(`generate_latest_version_pointer_alias`). A macro of the project can choose another one (`pointerNamed`).

意味: そのビューの名前。例: `p.mart.orders`（モデルのテーブルは `p.mart.orders_v2`）。 -/
def pointerName (e : Json) : String :=
  qualified ((e.getStr? "database").getD "") ((e.getStr? "schema").getD "") (pointerLeaf e)

/-- 意味: 最新の版のために dbt が書くビューの名前と、もとのモデルのテーブルの名前の一覧。 -/
def pointers (m : Json) (rr : Option Json) : List (String × String) :=
  ((entries m "nodes").filter fun kv => writesPointer (pointerDefault rr) kv.2).map fun kv => (pointerName kv.2, nameOf "alias" kv.2)

/-- 意味: そのビューの名前を、プロジェクトかパッケージのマクロが決めうること。 -/
def pointerNamed (m : Json) : Bool :=
  (entries m "macros").any fun kv => !isBuiltinMacro kv.2 && (kv.2.getStr? "name").any fun n => dispatchBase n == "generate_latest_version_pointer_alias"

/-- 意味: そのビューの名前を、プロジェクトのマクロが決めるときに、外で確認する事実。 -/
def pointerNamePremise : String :=
  "A macro of the project (generate_latest_version_pointer_alias) decides under which name dbt writes the additional view of this model, and Flowtract does not read it. To be confirmed outside Flowtract: the view has the name of no table that the verified closure makes or reads, and of no function that it calls."

/-- 意味: 実行の指定 `latest_version_pointer_enabled_by_default` が有効なとき（作成の状態の `run_results.json` の `args`）の、最新の版の
モデルについての警告。確認する事実は、モデルの設定で有効にしたときと同じ（`pointerPremise`）。マクロが名前を決めうるときは、そのことを、どの対象にも伝える。 -/
def pointerWarnings (m : Json) (rr : Option Json) : List Warning :=
  (if pointerNamed m then (pointers m rr).map fun p => { code := "pointer_name_from_macro", subject := p.2, confirm := pointerNamePremise } else []) ++
  if pointerDefault rr then
    ((entries m "nodes").filter fun kv => (supportedNodeKind (kindOf kv.2) || isProgramTable kv.2) && latestByDefault kv.2).flatMap fun kv =>
      settingWarnings (nameOf "alias" kv.2) [("args.latest_version_pointer_enabled_by_default", pointerPremise)]
  else []

/-- 意味: dbt が残すマテリアライズドビューが、いまの SQL から作られたものであることの前提。 -/
def keptPremise : String :=
  "dbt does not notice that the SQL of a materialized view was edited, nor that `max_staleness` was removed or switched off by `enable_refresh: false`: the existing object keeps both until a full refresh. To be confirmed outside Flowtract: the object was created from this SQL and with these options (run the model once with `--full-refresh` after such a change - where `full_refresh: false` is set, dbt ignores that flag and the object has to be dropped first -, or compare the definition of the object in the warehouse)."

/-- 意味: 残るマテリアライズドビューが、実行の始まりに読めることの前提。実行が自分で作り直すテーブルについては、前提にせず断る（`keptProblems`）。 -/
def readableAtStartPremise : String :=
  "BigQuery refuses every read of a materialized view after a table it reads was deleted or replaced, until the view is created again. To be confirmed outside Flowtract: when a run starts, an existing view can be read, that is, since it was created nothing deleted or replaced a source it reads, a seed (`dbt seed` and `dbt build` delete and load it again), or an incremental table or snapshot of the project (a run with `--full-refresh` that selects such a table also has to select the view)."

/-- 意味: マテリアライズドビューのモデルについて、外で確認する事実。問い合わせを BigQuery が受け付けることと、dbt が既にあるビューを残すときの 2 つの前提。 -/
def materializedPremises (e : Json) : List (String × String) :=
  if kindOf e = .materializedView then
    [("config.materialized", "BigQuery accepts the query for a materialized view.")] ++
    (if viewKept e then
      [("config.full_refresh", keptPremise), ("depends_on", readableAtStartPremise)]
      else [])
  else []

/-- 意味: モデル一つについての警告。設定が伴う確認する事実、実行されないフック、マテリアライズドビューについて確認する事実。 -/
def modelWarnings (custom : Bool) (e : Json) : List Warning :=
  settingWarnings (nameOf "alias" e) (modelPremises custom e) ++
  (settingWarnings (nameOf "alias" e) (materializedPremises e) ++
  (if kindOf e = .materializedView then [] else ["pre-hook", "post-hook"]).flatMap fun key => ((hooksOf key e).filter (!hookRuns ·)).map fun h =>
    { code := "hook_not_run", subject := nameOf "alias" e ++ ": config." ++ key ++ " " ++ ((h.get? "sql").getD .null).render
      confirm := "dbt does not run a hook with transaction: false for a table, a view or an incremental model on BigQuery. To be confirmed outside Flowtract: nothing depends on this SQL having been run."
      node := nameOf "alias" e })

/-- 意味: 一時的なモデルの `sql_header` について、外で確認する事実。 -/
def headerPremise : String :=
  "dbt does not send the sql_header of an ephemeral model: it only puts its SQL into the models that use it. This was examined for dbt 1; for dbt 2 it is only concluded from what an ephemeral model is. To be confirmed outside Flowtract: nothing depends on this SQL having been run, and with dbt 2 also that dbt does not run it."

/-- The warnings about an ephemeral model. It is no node of a closure, so that they belong to no node and are handed on for every target.

意味: 一時的なモデル一つについての警告。設定が伴う確認する事実と、実行されないフックと、送られない `sql_header`。dbt は、一時的なモデルを
コンパイルするだけで、実行しない。 -/
def ephemeralWarnings (e : Json) : List Warning :=
  (premisesIn nodeFields "" e ++ premisesIn (ephemeralTable e) "config." (configOf e)).map (fun p =>
    { code := "setting_premise", subject := nameOf "alias" e ++ ": " ++ p.1, confirm := p.2 }) ++
  (match (configOf e).get? "sql_header" with
  | none | some .null | some (.str "") => []
  | some h => [{ code := "header_not_sent", subject := nameOf "alias" e ++ ": config.sql_header " ++ h.render, confirm := headerPremise }]) ++
  ["pre-hook", "post-hook"].flatMap fun key => ((match (configOf e).get? key with
    | none | some .null => []
    | some v => (Json.items? v).getD [v]) : List Json).map fun h =>
    { code := "hook_not_run", subject := nameOf "alias" e ++ ": config." ++ key ++ " " ++ ((h.get? "sql").getD h).render
      confirm := "dbt does not run the hooks of an ephemeral model: it only puts its SQL into the models that use it. This was examined for dbt 1; for dbt 2 it is only concluded from what an ephemeral model is. To be confirmed outside Flowtract: nothing depends on this SQL having been run, and with dbt 2 also that dbt does not run it." }

/-- 意味: 関数一つについての警告。設定が伴う確認する事実。 -/
def functionWarnings (e : Json) : List Warning :=
  settingWarnings (idOf e) (premisesIn functionFields "" e ++ premisesIn functionConfigFields "config." (configOf e))

/-- 意味: モデル（一時的なものも）、関数、ソース、シード、`snapshot` ごとの警告。`rr` は、作成の状態の `run_results.json`。 -/
def nodeWarnings (m : Json) (rr : Option Json) : List Warning :=
  ((entries m "nodes").filter fun kv => supportedNodeKind (kindOf kv.2) || isProgramTable kv.2).flatMap
    (fun kv => modelWarnings (customAllowed m) kv.2) ++
  ((((entries m "sources").flatMap fun kv =>
    settingWarnings (nameOf "identifier" kv.2) (premisesIn sourceFields "" kv.2 ++
      (columnEntries kv.2).flatMap fun c => premisesIn columnFields ("columns." ++ c.1 ++ ".") c.2)) ++
  pointerWarnings m rr ++ (((entries m "nodes").filter fun kv => isEphemeral kv.2).flatMap fun kv => ephemeralWarnings kv.2) ++
  ((entries m "functions").flatMap fun kv => functionWarnings kv.2) ++ snapshotWarnings m) ++
  ((entries m "nodes").filter fun kv => isSeed kv.2).flatMap fun kv => seedWarnings kv.2)

/-- 意味: マニフェストのどれかの要素のフックに、`{{ … }}` の中身として書かれた名前の一覧。 -/
def hookUses (m : Json) : List HookName :=
  (entries m "nodes").flatMap fun kv => ["pre-hook", "post-hook"].flatMap fun key => (hooksOf key kv.2).flatMap fun h =>
    let raw := ((h.getStr? "sql").getD "").toList
    ((hookPieces raw.length raw).getD []).filterMap HookPiece.tableName

/-- The values of `target` that hooks use are read from the compile. A run for another target has others, and a macro of the project may decide the names they are read from.
The warnings belong to no node: the hook of any node may write a table that another one reads.

意味: フックの中の `target` の値について、読んだ値とともに、外部で確認する事実。`r` は、作成の状態の `run_results.json`。スキーマかプロジェクトの名前を決めるマクロがプロジェクトにあるときは、そのことも述べる。 -/
def hookWarnings (m : Json) (r : Option Json) : List Warning :=
  let uses := hookUses m
  let foreign := (entries m "macros").filter fun kv => !isBuiltinMacro kv.2
  let decides (key : String) : Bool := foreign.any fun kv => (kv.2.getStr? "name").all fun n => n == key || ("__" ++ key).toList.isSuffixOf n.toList
  let value (keys : List String) (origin : String) (macroName : Option String) (v : Option String) : List Warning :=
    if uses.any (fun u => keys.any fun k => u == .target k) then v.toList.map fun v =>
      let named := "target." ++ (keys.head?.getD "")
      { code := "setting_premise", subject := "hooks: " ++ named
        confirm := "A hook uses " ++ named ++ ", whose value the artifact does not name as such. It was read as " ++ v ++ ", from " ++ origin ++
          (match macroName.filter decides with
            | some n => "; the project has a macro " ++ n ++ " that decides these names, so that they can differ from the setting of the target"
            | none => "") ++ ". To be confirmed outside Flowtract: " ++ named ++ " is " ++ v ++ " in the run, which is made for the same target as the compile." }
    else []
  let entriesOf := "the entries of the project that have no value of their own or the one dbt's own rule would give"
  value ["schema", "dataset"] entriesOf (some "generate_schema_name") (targetSchema m) ++ value ["project", "database"] entriesOf (some "generate_database_name") (targetProject m) ++
    value ["name", "target_name"] "the target given to dbt compile" none (targetName r)

/-- 意味: この読み取りの警告。ツールの版が調べた版でないこと、組み込みのマクロに取って代わりうる
マクロ（`macroWarnings`）、本文が全件更新の指定に依存しうること（`flagWarnings`）、設定が伴う確認する
事実（`nodeWarnings`）、フックの中の値について確認する事実（`hookWarnings`）。 -/
def warnings (m : Json) (fr rr : Option Json) : List Warning :=
  (if confirmedVersions.contains (version m) then [] else
    [ { code := "version_not_confirmed", subject := "dbt " ++ version m
        confirm := "The artifacts have the structure the reading rules know (manifest v12, run-results v6, every key classified), but this dbt-core version is not the examined one (" ++ Studied.Product.dbtCore.version ++ "). To be confirmed outside Flowtract: this version writes the artifacts with the same meaning and runs the same statements as the examined one." } ]) ++
  macroWarnings m ++
  flagWarnings m fr ++
  hookWarnings m rr ++
  nodeWarnings m rr

/-- 意味: この読み取りに当てはまる注記。 -/
def notes (m : Json) (inc fr : Option Json) : List String :=
  [ "Which compile result is of which state is the caller's statement (--compiled: creation state, without the full-refresh flag; --compiled-incremental: the tables exist, without the flag; --compiled-full-refresh: with the flag). The artifacts record the flag (run_results.json, args.full_refresh), which is checked; they do not record the state of the warehouse, which is not checked.",
    "Three compile results cover three renderings of each model: first creation, incremental run, explicit full refresh. They do not cover every branch a project can write in Jinja (a branch on a variable, on the target, on the time, on the result of a query against the warehouse, ...): only the SQL that was compiled is read.",
    "Declared dependencies are `depends_on.nodes` as written. dbt computes them with the creation branch: a source used only in the incremental branch is not among them, so the declared sources that the compiled code of an incremental model names are added; the model's own table is never among them. That every table the SQL reads is among them is checked when the SQL is analysed, not here.",
    "Columns are the ones the project describes; that the SQL produces them is not checked.",
    "Not visible in the artifacts and not checked: environment variables, the profile and target unless given on the command line (then args.target / args.profile are compared between the compile results), results of macros that query the warehouse during compilation, the version of dbt-bigquery and its behaviour flags, a dispatch configuration of the project. Of the arguments of the invocation only which, empty, full_refresh, defer, favor_state, introspect, sample, select, exclude, selector, vars, target, profile and latest_version_pointer_enabled_by_default are examined.",
    "Macros: a macro of a package other than dbt / dbt_bigquery whose name, without a leading default__ / bigquery__, is the name (without such a prefix) of a built-in macro, or whose name starts with materialization_, is reported as a warning (except generate_schema_name, generate_alias_name, generate_database_name). Macro bodies are not read. That the statements which create and update the tables are the standard ones of dbt-bigquery is an outside premise of every later verification result, with or without such a warning; the built-in macros themselves are not compared with the released packages.",
    "Full refresh: for an incremental model whose full refresh is allowed, the query of an explicit full refresh is the compiled code of the compile result made with --full-refresh. A model declared never to be rebuilt (full_refresh: false) needs none; dbt still renders its body with the flag set when a run is given the flag; with --compiled-full-refresh one such rendering is compared (the state of the warehouse of that compile is not recorded), without it nothing is compared, and in both cases a warning names the model. Without --compiled-full-refresh the same holds for every table and view (flags.FULL_REFRESH reaches the body of every model): each gets the warning flag_dependence_not_checked. A model with full_refresh: true is rebuilt at every run and is read as a table. A full-refresh request read through a project macro, invocation_args_dict or a setting of dbt_project.yml was not examined.",
    "Hooks and operations (on-run-start, on-run-end, pre-hook and post-hook of other models) appear as nodes that are not supported nodes; their SQL is not analysed here (pre-hook and post-hook of a model are delivered with it). They are not part of a table's closure unless declared as its dependency. That nothing outside the closure of a verified table (such a hook, another project, a manual change) writes the tables of the closure is an outside premise, not checked. Statements a macro executes while a model is rendered or run (run_query, statement) and dbt run-operation are in no list of nodes." ] ++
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
    [ "VERSION NOT CONFIRMED: tool version " ++ version m ++ " is not the examined version (" ++ Studied.Product.dbtCore.version ++ "). The compile results were read on the assumption that they have the same form and meaning; this was not checked." ])

/-- 意味: 文字の並び `w` が、`s` のどこかに続けて現れること。 -/
def hasInfix (w : List Char) : List Char → Bool
  | [] => w.isEmpty
  | c :: s => w.isPrefixOf (c :: s) || hasInfix w s

/-- What dbt runs while it renders a text is in no compiled code: a query of `run_query`, a `call statement`, a method of the adapter. Other macros are not read.

意味: 要素の、書かれたままのコードに、書き出すときに SQL を実行しうる Jinja（`run_query`、`statement`、`adapter` のメソッド）があること。ほかのマクロの中は、見ていない。 -/
def runsWhileRendered (e : Json) : Bool :=
  let code := (((e.getStr? "raw_code").getD "").toList.filter fun c => !c.isWhitespace).map Char.toLower
  ["run_query", "statement(", "adapter."].any fun w => hasInfix w.toList code

/-- A hook with `transaction: false` counts as well, although dbt runs it for a materialized view only.

意味: マニフェストの要素 `e` が送る SQL。フックのすべてと `sql_header`。コンパイルされたコードは、2 つ以上の文に分かれるときだけ持つ（dbt は、ビューの問い合わせを、括弧に入れずに自分の文へ書き入れる）。決められないフックは、書かれたままの文字列を持つ。プロジェクトのフック（`on-run-start` など）では、そのコードも持つ。
プログラムが作るテーブルと、決められないフックのある要素と、書き出すときに SQL を実行しうる Jinja のある要素（`runsWhileRendered`）と、対応していない種別か更新の方式（プロジェクトが定めたものなど）のモデルは、何を実行するかが、ここからはすべては分からない。 -/
def writerOf (ctx : Context) (e : Json) : Writer :=
  let raws := (hooksOf "pre-hook" e ++ hooksOf "post-hook" e).filterMap (·.getStr? "sql")
  let hooks := raws.map fun raw => (raw, hookText (hookNames ctx e) raw)
  let code := (e.getStr? "compiled_code").filter (!blankText ·)
  let run := e.getStr? "resource_type" == some "operation"
  let turn (t : String) : Bool := run && match e.get? "tags" with | some (.arr ts) => ts.any fun x => x.same (.str t) | _ => false
  let made := (configOf e).getStr? "materialized"
  let unseen := (if runsWhileRendered e then ["run SQL while their code is rendered (run_query, statement, adapter)"] else []) ++
    (if run && code.isNone && (e.getStr? "raw_code").isNone then ["have no text in the artifact"] else []) ++
    if (e.getStr? "resource_type" == some "model" && !supportedNodeKind (kindOf e) && made != some "ephemeral") || (kindOf e == .incremental &&
      match dbtUpdate (strategyOf e) (DeclaredKey.ofJson ((configOf e).get? "unique_key")) with | .other _ => true | _ => false) then
      [if e.getStr? "language" == some "python" then "are programs in Python" else if made.any (!builtinMaterializations.contains ·) then "have a materialization of the project" else "have a kind or an update that Flowtract does not read"]
    else []
  { first := turn "on-run-start", last := turn "on-run-end", name := nameOf "alias" e
    texts := hooks.map (fun h => h.2.getD h.1) ++ (headerOf e).toList ++ if run then (code.or (e.getStr? "raw_code")).toList else severalAmong code.toList
    hidden := !unseen.isEmpty || hooks.any (·.2.isNone) || (run && code.isNone)
    unseen }

/-- 意味: 渡されたコンパイル結果のマニフェストのどれかにある、要素のそれぞれが送る SQL。シードと、関数（ツールの作る文が定義する名前と、本体の SQL を持つ。`Writer.defines`）も含む。テストと、知らない種類の要素は、書き出すときに SQL を実行しうるか、種類が分からないときだけ、
実行するものの分からない要素として含む。分析は実行されない。テストは、`sql_header` があるか、コードが 2 つ以上の文に分かれるときだけ含む（結果をビューとして残すテストのコードを、dbt は、括弧に入れずに自分の文へ書き入れる）。ほかのテストの文は、自分のもののほかに何も書かない。 -/
def writers (ms : List Json) (r : Option Json := none) : List Writer :=
  ms.flatMap fun m =>
    let ctx := contextOf m r
    ((entries m "nodes" ++ entries m "functions").filter fun kv => match kv.2.getStr? "resource_type" with
      | some "analysis" => false
      | some "test" => runsWhileRendered kv.2 || (writerOf ctx kv.2).texts != []
      | _ => true).map fun kv =>
        let w := writerOf ctx kv.2
        let routine := kv.2.getStr? "resource_type" == some "function"
        let body := if kv.2.getStr? "language" == some "sql" then (kv.2.getStr? "compiled_code").toList else []
        let bare := routine && kv.2.getStr? "language" == some "sql" && body.isEmpty
        let w := if routine then { w with name := idOf kv.2, defines := [functionPath kv.2], bodies := body, hidden := w.hidden || bare, unseen := w.unseen ++ if bare then ["have a body that the artifact does not show"] else [] } else w
        let known := (kv.2.getStr? "resource_type").any ["model", "seed", "snapshot", "operation"].contains || ((routine || kv.2.getStr? "resource_type" == some "test") && !runsWhileRendered kv.2)
        { w with hidden := w.hidden || !known, unseen := if known then w.unseen else w.unseen ++ ["have a kind or an update that Flowtract does not read"] }

/-- 意味: マニフェスト 1 つの述べる順序。`nodes` の要素のそれぞれについて、`depends_on.nodes` に書かれた依存先と、それ自身の名前の組。一時的なモデルも、待たれる要素として含む。シードは、`dbt run` が動かさないので、含まない。 -/
def orderIn (m : Json) : List (String × String) :=
  let es := (entries m "nodes").filter fun kv => !isSeed kv.2
  let names : Std.HashMap String String := .ofList (es.map fun kv => (kv.1, nameOf "alias" kv.2))
  es.flatMap fun kv => (dependsOn kv.2).filterMap fun id => names[id]?.map (·, nameOf "alias" kv.2)

/-- 意味: 渡されたコンパイル結果のマニフェストのどれもが述べる順序。 -/
def order (m : Json) (rest : List Json) : List (String × String) :=
  let others := rest.map fun x => Std.HashSet.ofList (orderIn x)
  (orderIn m).filter fun p => others.all (·.contains p)

/-- The reading of the compile results of dbt.

意味: dbt のコンパイル結果（作成の状態のものと、あれば増分の状態のもの、全件更新のもの）の
読み取り。ノード、ソース、実行先（`metadata.adapter_type`）、形式の版、dbt の版、使えない理由、
成果物全体について対応範囲の外にある理由、警告を作る。ノードとソースと設定は、作成の状態の
マニフェストから読む。ほかの 2 つから読むのは、増分更新のモデルのコンパイル済みコードと `sql_header`、`on-run-start` と `on-run-end` のフックのコード（`operationRuns`）と、
どの要素も実行しうる SQL（`writers`）である。

作成の状態のものだけから読むことが、ほかのコンパイル結果でも成り立つ理由:
* 要素の一覧、依存先、フックの種類（`tags`）と順（`index`）、マクロの本文、ソース、シード、関数の名前は、違えば成果物を使えない（`pairProblems`。定理は `same_facts`）。
* モデルの `pre-hook` と `post-hook` とほかの設定、テーブルとビューのコードは、違えばそのモデルを断る（`changedSettings`、`flagDependence`、`programChanges`）。
* 関数の定義は、違えばその関数を断る（`functionVaries`）。
* ほかの種類の要素（テスト、分析など）は、対応していない種別のノードで、依存閉包にあれば断る。閉包に無ければ、先に作るものには数えない。 -/
def read (c : Compiled) (i f : Option Compiled) : Reading :=
  let m := c.manifest.getD (.obj [])
  let inc := i.bind (·.manifest)
  let fr := f.bind (·.manifest)
  { extraction := ⟨.dbt, ("dbt", version m), ⟨nodes m inc fr c.runResults, sources m⟩⟩
    warehouse := ((metadata m).getStr? "adapter_type").getD ""
    formatVersion := ((metadata m).getStr? "dbt_schema_version").getD ""
    versionConfirmed := confirmedVersions.contains (version m)
    malformed := malformed c i f
    unsupported := unsupported m
    info := ((entries m "nodes").filter fun kv => !isSeed kv.2).map (fun kv =>
        { name := nameOf "alias" kv.2, id := kv.1, columns := some (columnsOf kv.2)
          settings := if supportedNodeKind (kindOf kv.2) || isProgramTable kv.2 then modelSettings (customAllowed m) kv.2
            else if isSnapshot kv.2 then snapshotSettings kv.2 else [] }) ++
      auxSections.flatMap fun sec => (entries m sec).map fun kv => { name := idOf kv.2, id := kv.1, columns := none }
    sameBranches := sameBranches m inc
    notes := notes m inc fr
    warnings := warnings m fr c.runResults ++ hookTextWarnings m inc fr
    fileTables := seedTables m
    pointers := pointers m c.runResults
    writers := writers (m :: (inc.toList ++ fr.toList)) c.runResults
    order := order m (inc.toList ++ fr.toList) }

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
* `ctx` — ノードを読むときの文脈。例: マニフェストから作ったもの
* `fr` — 全件更新のマニフェスト（あれば）。例: `--compiled-full-refresh` の `manifest.json` の値
* `e` — `nodes` の要素で、増分更新のモデルであるもの。例: モデル `orders_current` -/
theorem incremental_without_result_missing (ctx : Context)
    (fr : Option Json) (e : Json) (h : kindOf e = .incremental) :
    (modelNode ctx none fr e).kind = .other noIncrementalResult ∧
      (modelNode ctx none fr e).incremental = none ∧
      (modelNode ctx none fr e).unsupported ≠ [] := by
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
* `ctx` — ノードを読むときの文脈。例: マニフェストから作ったもの
* `inc` — 増分の状態のマニフェスト。例: 2 つ目の `manifest.json` の値
* `e` — `nodes` の要素で、増分更新のモデルであるもの。例: モデル `orders_current` -/
theorem incremental_without_refresh_missing (ctx : Context) (inc : Json)
    (e : Json) (h : kindOf e = .incremental) (hn : neverRebuilt e = false) :
    (modelNode ctx (some inc) none e).kind = .other noFullRefreshResult ∧
      (modelNode ctx (some inc) none e).incremental = none ∧
      (modelNode ctx (some inc) none e).unsupported ≠ [] := by
  have hk : nodeKind (some inc) none e = .other noFullRefreshResult := by
    simp [nodeKind, h, hn]
  refine ⟨hk, by simp [modelNode, hk], ?_⟩
  simp [RawNode.unsupported, modelNode, hk, supportedNodeKind]

/-- 題名: コンパイル結果どうしの比較で本文が全件更新の指定やコンパイルごとに変わると分かった dbt のモデルは、対応しているノードとして読み取られない

**A table or view whose compiled code changes under the full-refresh flag, and a model
declared never to be rebuilt whose compiled code under the flag is neither its creation
nor its incremental code, are never read as supported.**

**与えられたコンパイル結果どうしで、形式モデルが表せないコードの違い（`flagDependence`:
全件更新の指定の有無でコードが変わるテーブル・ビュー、増分の状態のコンパイル結果でコードが違うテーブル・ビュー、作り直さないと
宣言されているのに指定のもとでの
コードが作成のクエリとも増分クエリとも違う増分更新のモデル）が見つかったモデルは、対応している
ノードとして読み取られることはない。** 全件更新のコンパイル結果が与えられていないときは、指定への
依存は見分けられない（信頼境界）。

変数:
* `ctx` — ノードを読むときの文脈。例: マニフェストから作ったもの
* `inc` — 増分の状態のマニフェスト（あれば）。例: 2 つ目の `manifest.json` の値
* `fr` — 全件更新のマニフェスト（あれば）。例: `--compiled-full-refresh` の `manifest.json` の値
* `e` — `nodes` の要素。例: 本文が `flags.FULL_REFRESH` を読むテーブルのモデル -/
theorem flag_dependent_unsupported (ctx : Context) (inc fr : Option Json)
    (e : Json) (h : flagDependence inc fr e ≠ []) : (modelNode ctx inc fr e).unsupported ≠ [] := by
  intro hnil
  simp only [RawNode.unsupported, List.append_eq_nil_iff] at hnil
  obtain ⟨⟨hkind, hdecl⟩, -⟩ := hnil
  have hs : supportedNodeKind (nodeKind inc fr e) = true := by
    cases hsk : supportedNodeKind (nodeKind inc fr e) with
    | true => rfl
    | false => simp [modelNode, hsk] at hkind
  simp only [modelNode, hs, ↓reduceIte, List.append_eq_nil_iff] at hdecl
  exact h hdecl.1.1.1.1.1.2

/-- 題名: 増分の状態のコンパイル結果でコードか sql_header が作成の状態と違う、増分更新でない dbt のモデルは、対応しているノードとして読み取られない

**A table or view whose text changes from compile to compile is outside the supported range by itself.** The
artifact stays usable, so that other targets are not affected.

違いは、そのノードだけの理由になる。成果物の全体を「使えない」とはしない。

変数:
* `ctx` — ノードを読むときの文脈。例: マニフェストから作ったもの
* `inc` — 増分の状態のマニフェスト（あれば）。例: 2 つ目の `manifest.json` の値
* `fr` — 全件更新のマニフェスト（あれば）。例: 無し
* `e` — `nodes` の要素。例: `'{{ invocation_id }}' as dbt_run_id` を選ぶテーブルのモデル
* `o` — 増分の状態のマニフェストの、同じ識別名の要素。例: 別の `invocation_id` が書かれたもの -/
theorem changed_rendering_unsupported (ctx : Context) (inc fr : Option Json) (e o : Json)
    (hk : kindOf e ≠ .incremental) (ho : otherEntry inc (idOf e) = some o)
    (hd : o.getStr? "compiled_code" ≠ e.getStr? "compiled_code" ∨ headerOf o ≠ headerOf e) :
    (modelNode ctx inc fr e).unsupported ≠ [] := by
  refine flag_dependent_unsupported ctx inc fr e ?_
  have h1 : (kindOf e != .incremental) = true := by simpa using hk
  have h2 : (o.getStr? "compiled_code" != e.getStr? "compiled_code" || headerOf o != headerOf e) = true := by
    rcases hd with h | h <;> simp [h]
  have h3 : (kindOf e != .incremental && (otherEntry inc (idOf e)).any (fun o =>
      o.getStr? "compiled_code" != e.getStr? "compiled_code" || headerOf o != headerOf e)) = true := by
    rw [h1, ho]
    exact h2
  unfold flagDependence
  rw [ite_eq_left h3]
  exact List.cons_ne_nil _ _

/-- 題名: 結果に影響しうる設定が、与えられたコンパイル結果の間で違う dbt のモデルは、対応しているノードとして読み取られない

**A model whose settings change from compile to compile is outside the supported range by itself.** What the update
statement and the hooks say is then not known. The artifact stays usable, so that other targets are not affected.

違いは、そのノードだけの理由になる。効果が無いと分類した設定（`labels` など）の違いは、理由にならない。

変数:
* `ctx` — ノードを読むときの文脈。例: マニフェストから作ったもの
* `inc` — 増分の状態のマニフェスト（あれば）。例: 2 つ目の `manifest.json` の値
* `fr` — 全件更新のマニフェスト（あれば）。例: 無し
* `e` — `nodes` の要素。例: `post_hook` に `invocation_id` を埋め込んだモデル
* `o` — ほかのコンパイル結果の、同じ識別名の要素。例: 別の `invocation_id` が書かれたもの -/
theorem changed_config_unsupported (ctx : Context) (inc fr : Option Json) (e o : Json)
    (ho : otherEntry inc (idOf e) = some o ∨ otherEntry fr (idOf e) = some o)
    (hd : changedSettings e o ≠ []) : (modelNode ctx inc fr e).unsupported ≠ [] := by
  intro hnil
  simp only [RawNode.unsupported, List.append_eq_nil_iff] at hnil
  obtain ⟨⟨hkind, hdecl⟩, -⟩ := hnil
  have hs : supportedNodeKind (nodeKind inc fr e) = true := by
    cases hsk : supportedNodeKind (nodeKind inc fr e) with
    | true => rfl
    | false => simp [modelNode, hsk] at hkind
  simp only [modelNode, hs, ↓reduceIte, List.append_eq_nil_iff] at hdecl
  have key : ∀ what, changedProblems what e o ≠ [] := fun what h => hd (List.map_eq_nil_iff.1 h)
  rcases ho with ho | ho
  · have h1 : headerProblems " (incremental compile result)" o ++
        changedProblems " (incremental compile result)" e o = [] :=
      List.flatMap_eq_nil_iff.1 hdecl.1.1.2 o (by simp [ho])
    exact key _ (List.append_eq_nil_iff.1 h1).2
  · have h1 : headerProblems " (full-refresh compile result)" o ++
        changedProblems " (full-refresh compile result)" e o = [] :=
      List.flatMap_eq_nil_iff.1 hdecl.1.2 o (by simp [ho])
    exact key _ (List.append_eq_nil_iff.1 h1).2

/-- 題名: Python で書かれたか、独自の方法で実体化する dbt のモデルは、SQL を持たず、プログラムを持つテーブルとして読み取られ、規則に合わない宣言はすべて理由になる

**A model that is a table in Python or has a materialization of the project is read as a table without SQL that has its program**; its code is
never taken for the content of the table, and every
declaration the rules do not accept is a reason for refusal.

変数:
* `c`、`i`、`f` — 作成の状態、増分の状態、全件更新のコンパイル結果
* `m` — 作成の状態のマニフェスト
* `id` — ノードの識別名。例: `model.shop.py_order_counts`
* `e` — その要素
* `n` — 対応する、読み取ったノード
* `x` — 対応範囲の外にある理由の一つ -/
theorem program_table_read (c : Compiled) (i f : Option Compiled) (m : Json) (hm : c.manifest = some m)
    (id : String) (e : Json) (he : (id, e) ∈ entries m "nodes") (h : isProgramTable e = true) :
    ∃ n ∈ (read c i f).extraction.content.nodes, n.name = nameOf "alias" e ∧ n.kind = .table ∧ n.compiledSql = none ∧
      n.external = some (programText e) ∧
      ∀ x ∈ programReasons (contextOf m c.runResults) (i.bind (·.manifest)) (f.bind (·.manifest)) e, x ∈ n.unsupported := by
  refine ⟨programAt (contextOf m c.runResults) (i.bind (·.manifest)) (f.bind (·.manifest)) e
      (modelNode (contextOf m c.runResults) (i.bind (·.manifest)) (f.bind (·.manifest)) e),
    ?_, rfl, ite_eq_left h, ite_eq_left h, ite_eq_left h, programAt_reasons _ _ _ e _ h⟩
  show _ ∈ nodes (c.manifest.getD (.obj [])) (i.bind (·.manifest)) (f.bind (·.manifest)) c.runResults
  rw [hm]
  exact List.mem_append_left _ (List.mem_map.2 ⟨(id, e), List.mem_filter.2 ⟨he, by simp [program_no_seed h]⟩, by simp [entryNode, program_no_snapshot h]⟩)

/-- 題名: dbt のマニフェストの、シードでないどの要素も、作成のクエリ・依存先・増分クエリ・全件更新のクエリ・更新の宣言を、それぞれのコンパイル結果に書かれたとおりに持つノードとして読み取られる

**Every node of the manifest is read, and what is read is what is written** (with an enforced
contract: inside the selection of the columns of the contract, as dbt sends it, `sentQuery`). For each
entry of `nodes` of the creation compile result that is no seed (`seed_read` is about the seeds) the reading has a node whose creation
query is the entry's `compiled_code`, whose declared dependencies are its
`depends_on.nodes` and the sources its code names (`modelDeps`), and — if it is carried as an incremental node — whose incremental
query is the `compiled_code` of the same node in the compile result of the incremental
state, whose full-refresh query is the `compiled_code` of the same node in the compile
result of the explicit full refresh unless the model is declared never to be rebuilt (the
creation query is never used in the place of either), and whose update is what the mapping
rule gives for `incremental_strategy` and `unique_key`.

**作成の状態のマニフェストの `nodes` の、シードでも `snapshot` でもないどの要素についても（`snapshot` は `snapshot_read`）、読み取り結果にノードがあり、その作成の
クエリは要素の `compiled_code` そのもの（契約を強制するときは、それを契約の列を選ぶ形に包んだもの）、宣言された依存先は `depends_on.nodes` を名前に直した
ものと、増分更新のモデルのコードに書かれているソース（`modelDeps`）である。** 種別は、要素が増分更新のモデルでなければ、要素が宣言する種別そのものである。
例外は、プログラムがテーブルを作るモデル（`isProgramTable`）で、種別はテーブル、作成のクエリは「なし」で、コードはプログラムとして持つ（`program_table_read`）。増分
更新のノードとして読み取られたなら、増分クエリは、増分の状態のコンパイル結果の同じノードの
`compiled_code` そのもの、全件更新のクエリは、作り直さないと宣言されたモデルでは「なし」、それ
以外では全件更新のコンパイル結果の同じノードの `compiled_code` そのもの（どちらも、作成のクエリで
代えることはない）、更新は、書かれた `incremental_strategy` と `unique_key` に対応づけの規則を
当てたもの、全件更新を許すかどうかは `full_refresh` から決めたものである。`microbatch` のモデルでは、3 つのクエリのどれも、`compiled_code` に
dbt がバッチごとに加える期間の条件を付けたもの（`batchedQuery`）である。ほかのモデルでは、付けるものは無い（`batchedQuery_other`）。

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
    (id : String) (e : Json) (he : (id, e) ∈ entries m "nodes") (hd : isSeed e = false) (hs : isSnapshot e = false) :
    ∃ n ∈ (read c i f).extraction.content.nodes,
      n.name = nameOf "alias" e ∧
      n.kind = kindRead (i.bind (·.manifest)) (f.bind (·.manifest)) e ∧
      (kindOf e ≠ .incremental → isProgramTable e = false → n.kind = kindOf e) ∧
      n.compiledSql = (if isProgramTable e then none
        else ((e.getStr? "compiled_code").map (batchedQuery (contextOf m c.runResults) e)).map
          (sentQuery (nodeKind (i.bind (·.manifest)) (f.bind (·.manifest)) e) e)) ∧ n.declaredDeps = modelDeps (contextOf m c.runResults) (i.bind (·.manifest)) (f.bind (·.manifest)) e ∧
      (n.kind ≠ .incremental → n.incremental = none) ∧
      (n.kind = .incremental → ∃ inc, n.incremental = some inc ∧
        inc.query = (incrementalCode (i.bind (·.manifest)) (idOf e)).map (batchedQuery (contextOf m c.runResults) e) ∧
        inc.refresh = (if neverRebuilt e then none
          else ((incrementalCode (f.bind (·.manifest)) (idOf e)).map (batchedQuery (contextOf m c.runResults) e)).map (contractQuery (contractOf e))) ∧
        inc.strategy = strategyOf e ∧
        inc.uniqueKey = DeclaredKey.ofJson ((configOf e).get? "unique_key") ∧
        inc.update = (dbtUpdate inc.strategy inc.uniqueKey).settled inc.statement ∧
        inc.statement = statementOf (i.bind (·.manifest)) e ∧
        inc.fullRefresh = dbtFullRefresh (((configOf e).get? "full_refresh").bind Json.bool?)) := by
  refine ⟨programAt (contextOf m c.runResults) (i.bind (·.manifest)) (f.bind (·.manifest)) e
      (modelNode (contextOf m c.runResults) (i.bind (·.manifest)) (f.bind (·.manifest)) e), ?_, rfl, rfl,
    fun hne hp => ?_, rfl, rfl, fun hk => ?_, fun hk => ?_⟩
  · show _ ∈ nodes (c.manifest.getD (.obj [])) (i.bind (·.manifest)) (f.bind (·.manifest)) c.runResults
    rw [hm]
    exact List.mem_append_left _ (List.mem_map.2 ⟨(id, e), List.mem_filter.2 ⟨he, by simp [hd]⟩, by simp [entryNode, hs]⟩)
  · show kindRead (i.bind (·.manifest)) (f.bind (·.manifest)) e = kindOf e
    simp [kindRead, hp, nodeKind, hne]
  · have hk' : nodeKind (i.bind (·.manifest)) (f.bind (·.manifest)) e ≠ .incremental := fun h => hk ((kindRead_incremental _ _ e).2 h)
    show (modelNode (contextOf m c.runResults) (i.bind (·.manifest)) (f.bind (·.manifest)) e).incremental = none
    simp [modelNode, hk']
  · have hk' : nodeKind (i.bind (·.manifest)) (f.bind (·.manifest)) e = .incremental := (kindRead_incremental _ _ e).1 hk
    have hi : (modelNode (contextOf m c.runResults) (i.bind (·.manifest)) (f.bind (·.manifest)) e).incremental =
        some (incrementalOf (contextOf m c.runResults) (i.bind (·.manifest)) (f.bind (·.manifest)) e) := by simp [modelNode, hk']
    exact ⟨incrementalOf (contextOf m c.runResults) (i.bind (·.manifest)) (f.bind (·.manifest)) e, hi,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 題名: microbatch でない dbt のモデルのクエリには、何も付け加えられない

変数:
* `ctx` — ノードを読むときの文脈。例: マニフェストから作ったもの
* `e` — `nodes` の要素。例: 方式が `merge` のモデル
* `code` — コンパイル済みコード。例: `select 1 as id` -/
theorem batchedQuery_other (ctx : Context) (e : Json) (code : String) (h : microbatch e = false) :
    batchedQuery ctx e code = code := by simp [batchedQuery, h]

/-- 題名: 期間の条件を付けられない microbatch の dbt のモデルは、対応範囲外の理由を持つ

**The compiled code, which has no filter, is never verified in the place of the code of a batch.** If no text for a batch can be
derived, there is a reason; if one can, it is the query (`batchCode_written` says what it is).

変数:
* `ctx` — ノードを読むときの文脈。例: マニフェストから作ったもの
* `inc` — 増分の状態のマニフェスト（あれば）。例: 2 つ目の `manifest.json` の値
* `fr` — 全件更新のマニフェスト（あれば）。例: `--compiled-full-refresh` の `manifest.json` の値
* `e` — `nodes` の要素。例: 方式が `microbatch` のモデル
* `code` — 作成の状態のコンパイル済みコード。例: `` select * from `p`.`raw`.`ev` `` -/
theorem batch_text_derived (ctx : Context) (inc fr : Option Json) (e : Json) (code : String) (hb : microbatch e = true)
    (hc : e.getStr? "compiled_code" = some code) (h : (modelNode ctx inc fr e).unsupported = []) :
    batchCode (hookNames ctx e) ((e.getStr? "raw_code").getD "") code = some (batchedQuery ctx e code) := by
  simp only [RawNode.unsupported, List.append_eq_nil_iff] at h
  obtain ⟨⟨hkind, hdecl⟩, -⟩ := h
  have hs : supportedNodeKind (nodeKind inc fr e) = true := by
    cases hsk : supportedNodeKind (nodeKind inc fr e) with
    | true => rfl
    | false => simp [modelNode, hsk] at hkind
  simp only [modelNode, hs, ↓reduceIte, List.append_eq_nil_iff] at hdecl
  have hp : batchProblems ctx e = [] := hdecl.1.1.1.2.1.2
  unfold batchProblems at hp
  simp only [hb, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some, List.append_eq_nil_iff] at hp
  have hd := hp.2
  unfold batchedQuery
  rw [ite_eq_left hb]
  cases hx : batchCode (hookNames ctx e) ((e.getStr? "raw_code").getD "") code with
  | some s => rfl
  | none => simp [hx] at hd

/-- 題名: dbt のモデルの項目かその設定に、規則に無いキーか、既定値以外の値を持つ意味の無い機能のキーがあれば、そのモデルは対応範囲外の理由を持つ

**A model with a key the rules do not know, or with a feature that is used, in the
node or in its `config`, is never read as supported.**

**規則が知らないキーを持つモデル、または意味を定めていない機能が使われているモデルは、対応して
いるノードとして読み取られることはない。** ノードのキーについても、設定（`config`）のキーに
ついても同じである。

変数:
* `ctx` — ノードを読むときの文脈。例: マニフェストから作ったもの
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
theorem model_unknown_or_feature_unsupported (ctx : Context)
    (inc fr : Option Json) (e : Json) (table : List Field) (obj : Json) (pre : String)
    (hobj : (table = nodeFields ∧ obj = e ∧ pre = "") ∨
      (table = configTable ctx.custom e ∧ obj = configOf e ∧ pre = "config."))
    (k : String) (v : Json) (hkv : (k, v) ∈ obj.fields)
    (h : findField table k = none ∨
      ∃ f defaults, findField table k = some f ∧ f.cls = .feature defaults ∧
        defaults.any v.same = false) :
    (modelNode ctx inc fr e).unsupported ≠ [] := by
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
    rcases hobj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hdecl.1.1.1.1.1.1.1.1
    · exact hdecl.1.1.1.1.1.1.1.2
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
* `ctx` — ノードを読むときの文脈。例: マニフェストから作ったもの
* `inc` — 増分の状態のマニフェスト（あれば）。例: 2 つ目の `manifest.json` の値
* `fr` — 全件更新のマニフェスト（あれば）。例: `--compiled-full-refresh` の `manifest.json` の値
* `e` — `nodes` の要素。例: 列の記述に制約（`constraints`）を持つモデル -/
theorem model_nested_unsupported (ctx : Context) (inc fr : Option Json)
    (e : Json) (h : nestedUnsupported ctx.custom e ≠ []) : (modelNode ctx inc fr e).unsupported ≠ [] := by
  intro hnil
  simp only [RawNode.unsupported, List.append_eq_nil_iff] at hnil
  obtain ⟨⟨hkind, hdecl⟩, -⟩ := hnil
  have hs : supportedNodeKind (nodeKind inc fr e) = true := by
    cases hsk : supportedNodeKind (nodeKind inc fr e) with
    | true => rfl
    | false => simp [modelNode, hsk] at hkind
  simp only [modelNode, hs, ↓reduceIte, List.append_eq_nil_iff] at hdecl
  exact h hdecl.1.1.1.1.1.1.2

/-- 題名: 組み込み以外のマクロで、名前から見て組み込みのマクロに取って代わりうるものがあれば、読み取りの警告にそのマクロが挙がる

**A macro of another package that can replace a built-in macro is always reported as a
warning, with its identifier.** It does not put the artifact outside the supported range.

**組み込み以外のパッケージのマクロで、組み込みのマクロに取って代わりうるもの（`replacesBuiltin`）が
マニフェストにあれば、読み取りの警告に、そのマクロの識別名を対象とする警告
（`macro_may_replace_builtin`）が、そのマクロについて確かめることの文とともに、必ずある。** 警告は、成果物を対応範囲の外にしない。この定理が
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
    ∃ w ∈ (read c i f).warnings, w.code = "macro_may_replace_builtin" ∧ w.subject = kv.1 ∧ w.confirm = macroPremise m (kv.2.getStr? "name") := by
  have hw : ∃ w ∈ macroWarnings m, w.code = "macro_may_replace_builtin" ∧ w.subject = kv.1 ∧ w.confirm = macroPremise m (kv.2.getStr? "name") :=
    ⟨_, List.mem_map.2 ⟨kv, List.mem_filter.2 ⟨hkv, by simp [hb, hr]⟩, rfl⟩, rfl, rfl, rfl⟩
  obtain ⟨w, hw, hcode, hsubject, hconfirm⟩ := hw
  refine ⟨w, ?_, hcode, hsubject, hconfirm⟩
  refine List.mem_append_left _ ?_
  show _ ∈ warnings (c.manifest.getD (.obj [])) (f.bind (·.manifest)) c.runResults
  rw [hm]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hw)))

/-- 題名: 全件更新のコンパイル結果が無いときのテーブル・ビューのモデルと `snapshot`、作り直さないと宣言された増分更新のモデルには、本文が全件更新の指定に依存しうることの警告が必ず付く

**Every model whose SQL may depend on the full-refresh request of a run, without the
model having a place for it, is named in a warning.**

**本文が実行時の全件更新の指定に依存しても形式モデルがそれを表せないモデルは、必ず警告に挙がる。**
全件更新のコンパイル結果が与えられていなければ、テーブル・ビューのモデル（Python のものと、プロジェクトの作った方法で実体化するものも含む）、`snapshot`、作り直さないと宣言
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
    (h : ((isSnapshot kv.2 || (isTableOrView kv.2 || isProgramTable kv.2)) = true ∧ f.bind (·.manifest) = none) ∨
      (isIncrementalModel kv.2 && neverRebuilt kv.2) = true) :
    ∃ w ∈ (read c i f).warnings, w.subject = nameOf "alias" kv.2 ∧
      (w.code = "flag_dependence_not_checked" ∨ w.code = "flag_dependence_one_rendering") := by
  have hw : ∃ w ∈ flagWarnings m (f.bind (·.manifest)), w.subject = nameOf "alias" kv.2 ∧
      (w.code = "flag_dependence_not_checked" ∨ w.code = "flag_dependence_one_rendering") := by
    unfold flagWarnings
    cases hf : f.bind (·.manifest) with
    | none =>
      by_cases hs : isSnapshot kv.2 = true
      · exact ⟨_, List.mem_append_right _ (List.mem_filterMap.2 ⟨kv, hkv, by simp only [Option.isNone_none, ↓reduceIte, hs]; rfl⟩),
          rfl, Or.inl rfl⟩
      by_cases ht : (isTableOrView kv.2 || isProgramTable kv.2) = true
      · exact ⟨_, List.mem_append_right _ (List.mem_filterMap.2 ⟨kv, hkv, by simp only [Option.isNone_none, ↓reduceIte, hs, ht]; rfl⟩),
          rfl, Or.inl rfl⟩
      · have hn : (isIncrementalModel kv.2 && neverRebuilt kv.2) = true := by
          rcases h with ⟨h1, -⟩ | h2
          · exact absurd h1 (by simp [hs, ht])
          · exact h2
        exact ⟨_, List.mem_append_right _ (List.mem_filterMap.2 ⟨kv, hkv, by simp only [Option.isNone_none, ↓reduceIte, hs, ht, hn]; rfl⟩),
          rfl, Or.inl rfl⟩
    | some fm =>
      have hn : (isIncrementalModel kv.2 && neverRebuilt kv.2) = true := by
        rcases h with ⟨-, h1⟩ | h2
        · rw [hf] at h1; cases h1
        · exact h2
      exact ⟨_, List.mem_append_right _ (List.mem_filterMap.2 ⟨kv, hkv, by simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hn]; rfl⟩),
        rfl, Or.inr rfl⟩
  obtain ⟨w, hw, hsubject, hcode⟩ := hw
  refine ⟨w, ?_, hsubject, hcode⟩
  refine List.mem_append_left _ ?_
  show _ ∈ warnings (c.manifest.getD (.obj [])) (f.bind (·.manifest)) c.runResults
  rw [hm]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hw))

/-- 題名: 全件更新のコンパイル結果が無いとき、dbt の関数には、定義が全件更新の指定に依存しうることの警告が必ず付く

With such a result the definitions are compared, and a function whose definition differs is outside the supported range (`functionVaries`).

変数:
* `c` — 作成の状態のコンパイル結果。例: `target` ディレクトリを読んだもの
* `i`、`f` — 増分の状態のもの、全件更新のもの（あれば）。例: 無し
* `m` — 作成の状態のマニフェスト。例: `manifest.json` の値
* `kv` — 節 `functions` の要素（識別名と値）。例: 関数 `function.shop.net`
* `w` — その警告 -/
theorem function_flag_warned (c : Compiled) (i f : Option Compiled) (m : Json) (hm : c.manifest = some m) (kv : String × Json)
    (hkv : kv ∈ entries m "functions") (hf : f.bind (·.manifest) = none) :
    ∃ w ∈ (read c i f).warnings, w.subject = idOf kv.2 ∧ w.code = "flag_dependence_not_checked" := by
  refine ⟨flagUnseen (idOf kv.2), ?_, rfl, rfl⟩
  refine List.mem_append_left _ ?_
  show _ ∈ warnings (c.manifest.getD (.obj [])) (f.bind (·.manifest)) c.runResults
  rw [hm, hf]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hkv))))

/-- 意味: 最新の版のために dbt がビューを書くモデルは、どれも、そのビューの名前とともに読み取られる。閉包の中にあるかどうかは問わない。 -/
theorem pointer_read (c : Compiled) (i f : Option Compiled) (m : Json) (hm : c.manifest = some m) (kv : String × Json)
    (hkv : kv ∈ entries m "nodes") (h : writesPointer (pointerDefault c.runResults) kv.2 = true) :
    (pointerName kv.2, nameOf "alias" kv.2) ∈ (read c i f).pointers := by
  show _ ∈ pointers (c.manifest.getD (.obj [])) c.runResults
  rw [hm]
  exact List.mem_map.2 ⟨kv, List.mem_filter.2 ⟨hkv, h⟩, rfl⟩

/-- 意味: 関数の、規則の知らないキーは、最上位にあっても設定の中にあっても、理由に挙がる。 -/
theorem function_unknown_key (e : Json) (k : String) (v : Json)
    (h : (k, v) ∈ e.fields ∧ findField functionFields k = none ∨ (k, v) ∈ (configOf e).fields ∧ findField functionConfigFields k = none) :
    ∃ x ∈ functionProblems e, x.2 = v.render := by
  unfold functionProblems
  dsimp only
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨_, List.mem_append_left _ <| List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_append_left _ (List.mem_append_left _ (classify_unknown _ _ _ k v h1 h2)), rfl⟩), rfl⟩
  · refine ⟨_, List.mem_append_left _ <| List.mem_append_right _ (List.mem_map.2 ⟨("unknown key: " ++ "config." ++ k, v.render),
      List.mem_append_left _ (List.mem_append_right _ ?_), rfl⟩), rfl⟩
    unfold configOf at h1
    unfold classifyAt
    cases hc : e.get? "config" with
    | none => rw [hc] at h1; cases h1
    | some c =>
      rw [hc] at h1
      cases c with
      | obj fs => exact List.mem_append_left _ (classify_unknown functionConfigFields "config." (.obj fs) k v h1 h2)
      | _ => cases h1

/-- 題名: フックのある dbt の関数、標準でない方法で作る関数、規則の知らないキーのある関数は、対応範囲の外のノードとして読み取られる

**The SQL that dbt sends beside the definition of a function is never overlooked.** With `dependency_kept`: a node that declares the function as a
dependency has a node outside the supported range in its closure.

変数:
* `c` — 作成の状態のコンパイル結果。例: `--compiled` で指定したディレクトリの内容
* `i`、`f` — 増分の状態のもの、全件更新のもの（あれば）。例: 無し
* `m` — `c` のマニフェスト。例: `manifest.json` の値
* `kv` — 節 `functions` の要素（識別名と値）。例: `pre-hook` を持つ関数
* `x` — 関数を定義するだけのものとは扱えない理由。例: そのフック
* `n` — 読み取ったノード。例: 種別「その他（functions）」のノード -/
theorem function_problem_unsupported (c : Compiled) (i f : Option Compiled) (m : Json) (hm : c.manifest = some m)
    (kv : String × Json) (hkv : kv ∈ entries m "functions") (x : String × String) (hx : x ∈ functionProblems kv.2) :
    ∃ n ∈ (read c i f).extraction.content.nodes, n.name = idOf kv.2 ∧ supportedNodeKind n.kind = false ∧ x ∈ n.unsupported := by
  refine ⟨auxNode (contextOf m c.runResults) (i.bind (·.manifest)) (f.bind (·.manifest)) "functions" kv.2, ?_, rfl, ?_, ?_⟩
  · show _ ∈ nodes (c.manifest.getD (.obj [])) (i.bind (·.manifest)) (f.bind (·.manifest)) c.runResults
    rw [hm]
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨"functions", by decide, List.mem_map.2 ⟨kv, hkv, rfl⟩⟩)
  · have hp : (functionProblems kv.2).isEmpty = false := by
      cases h : functionProblems kv.2 with
      | nil => rw [h] at hx; cases hx
      | cons => rfl
    simp only [auxNode, ↓reduceIte, hp, Bool.false_eq_true]
    decide
  · unfold RawNode.unsupported
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [auxNode, ↓reduceIte]
    exact List.mem_append_left _ hx

/-- **No text of a function ends its place.** With `function_problem_unsupported`: a function for which this does not hold is outside the supported range, whether its definition
is read or it needs a contract.

題名: 断る理由の無い dbt の関数では、引数の名前と型、結果の型は書き入れる場所を終わらせず、本体は、SQL なら書き入れる場所を終わらせず、ほかの言語ならちょうど 1 つの文字列になる

変数:
* `e` — 節 `functions` の要素。例: JavaScript の関数 -/
theorem function_texts_alone (e : Json) (h : functionProblems e = []) :
    (∀ a ∈ functionArguments e, GoogleSql.Lex.standsAlone ((a.getStr? "name").getD "") = true ∧ GoogleSql.Lex.standsAlone ((a.getStr? "data_type").getD "") = true) ∧
      GoogleSql.Lex.standsAlone (((e.get? "returns").bind (·.getStr? "data_type")).getD "") = true ∧
      if e.getStr? "language" = some "sql" then GoogleSql.Lex.standsAlone ((e.getStr? "compiled_code").getD "" ++ "\n") = true
      else ∃ p, GoogleSql.Lex.lex ("r'''\n" ++ (e.getStr? "compiled_code").getD "" ++ "\n    '''").toList = [p] ∧ p.kind = .text := by
  unfold functionProblems at h
  have h1 := (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).2).2
  unfold functionTextProblems at h1
  obtain ⟨h2, hb⟩ := List.append_eq_nil_iff.1 h1
  obtain ⟨h3, hr⟩ := List.append_eq_nil_iff.1 h2
  have ha := (List.append_eq_nil_iff.1 h3).2
  refine ⟨fun a hm => ?_, ?_, ?_⟩
  · have := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 ha) a hm
    have := Bool.and_eq_true_iff.1 (by simpa using this : (nameText ((a.getStr? "name").getD "") && argumentType ((a.getStr? "data_type").getD "")) = true)
    exact ⟨accepted_texts_alone (.inr (.inr (.inl this.1))), argumentType_alone this.2⟩
  · by_cases ht : typeText (((e.get? "returns").bind (·.getStr? "data_type")).getD "") = true
    · exact accepted_texts_alone (.inr (.inl ht))
    · simp [ht] at hr
  · have lit : ∀ {x : String × String} {r : List (String × String)}, (if quotedBody ((e.getStr? "compiled_code").getD "") then [] else [x]) ++ r = [] →
        quotedBody ((e.getStr? "compiled_code").getD "") = true := by
      intro x r hx
      by_cases hq : quotedBody ((e.getStr? "compiled_code").getD "") = true
      · exact hq
      · simp [hq] at hx
    have sq : placedProblems [("compiled_code", (e.getStr? "compiled_code").getD "" ++ "\n")] = [] →
        GoogleSql.Lex.standsAlone ((e.getStr? "compiled_code").getD "" ++ "\n") = true := by
      intro hx
      have := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 hx) _ (List.mem_singleton.2 rfl)
      simpa using this
    unfold functionBodyProblems at hb
    dsimp only at hb
    split at hb <;> rename_i hl ht
    · rw [ite_eq_left hl]; exact sq hb
    · rw [ite_eq_left hl]; exact sq hb
    · rw [ite_eq_right (by rw [hl]; decide)]; exact quoted_body (lit (r := []) ((List.append_nil _).trans hb))
    · rw [ite_eq_right (by rw [hl]; decide)]; exact quoted_body (lit (r := []) ((List.append_nil _).trans hb))
    · rw [ite_eq_right (by rw [hl]; decide)]; exact quoted_body (lit ((List.append_assoc _ _ _).symm.trans hb))
    · cases hb

/-- **No function of the project is passed over.** In every language: what a contract states, or a body that is read, is compared with this statement.

題名: 節 `functions` のどの要素も、対応範囲の外とされるか、dbt がその関数を作るために送る文を持つ操作として読み取られる

述べていないこと: `functionText?` が、dbt の送る文であること。dbt-bigquery のひな形を読んで書いた。

変数:
* `ctx` — マニフェストのほかの部分から読むこと
* `inc`、`fr` — 増分の状態のマニフェスト、全件更新のもの（あれば）
* `e` — 節 `functions` の要素。例: JavaScript の関数 -/
theorem function_sent (ctx : Context) (inc fr : Option Json) (e : Json) :
    let n := auxNode ctx inc fr "functions" e
    n.unsupported ≠ [] ∨ (n.kind = .operation ∧ ∃ text, functionText? e = some text ∧ n.runs = Runs.always [[.sql .operation text]]) := by
  dsimp only
  by_cases h : functionProblems e = []
  · refine .inr ⟨by simp [auxNode, h], ?_⟩
    have h1 := h
    unfold functionProblems at h1
    have h2 := (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 h1).2).1).2
    split at h2
    · rename_i hs
      obtain ⟨text, ht⟩ := Option.isSome_iff_exists.1 hs
      exact ⟨text, ht, by simp [auxNode, h, ht]⟩
    · cases h2
  · refine .inl fun hu => ?_
    simp only [auxNode, ↓reduceIte, RawNode.unsupported, List.append_eq_nil_iff] at hu
    exact h hu.1.2.1

/-- 題名: dbt のマニフェストの補助の節の要素は名前と依存先を保った対応範囲外のノードとして、ソースは宣言されたソースとして、どれも読み取られる

**Every entry of the other sections and every source of the manifest is read.**
Together with `node_read` and `seed_read`: no entry of the sections the rules read is dropped.

**作成の状態のマニフェストの補助の節（`exposures`、`unit_tests` など）のどの要素についても、
読み取り結果に、その識別名と宣言された依存先を持つノードがあり（種別は「その他」。定義することのほかに何も送らない関数だけは「操作」）、`sources` のどの要素の名前（`sourceName`）も、宣言されたソースにある。** `node_read` と
`seed_read` を合わせて、規則が読む節のどの要素も落とさない。これら以外の節（規則が知らない最上位のキー）がある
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
      n.name = idOf kv.2 ∧ (n.kind = .other sec ∨ sec = "functions" ∧ functionProblems kv.2 = [] ∧ n.kind = .operation) ∧ n.declaredDeps = depsOf (contextOf m c.runResults) kv.2) ∧
    ∀ kv ∈ entries m "sources",
      sourceName (nodeNames m) kv.2 ∈ (read c i f).extraction.content.sources := by
  refine ⟨fun sec hsec kv hkv => ⟨auxNode (contextOf m c.runResults) (i.bind (·.manifest)) (f.bind (·.manifest)) sec kv.2, ?_, ?_, ?_, ?_⟩,
    fun kv hkv => ?_⟩
  · show _ ∈ nodes (c.manifest.getD (.obj [])) (i.bind (·.manifest)) (f.bind (·.manifest)) c.runResults
    rw [hm]
    exact List.mem_append_right _
      (List.mem_flatMap.2 ⟨sec, hsec, List.mem_map.2 ⟨kv, hkv, rfl⟩⟩)
  · unfold auxNode; dsimp only; repeat' split
    all_goals rfl
  · unfold auxNode; dsimp only
    split
    · next hs =>
      cases hp : functionProblems kv.2 with
      | nil => exact .inr ⟨hs, rfl, by simp⟩
      | cons => exact .inl (by simp)
    · exact .inl rfl
  · unfold auxNode; dsimp only; repeat' split
    all_goals rfl
  · show _ ∈ sources (c.manifest.getD (.obj []))
    rw [hm]
    exact List.mem_append_left _ (List.mem_map.2 ⟨kv, hkv, rfl⟩)

/-- 題名: dbt のどのシードも、宣言されたソースとして読み取られ、成果物に書かれた型とともに伝わり、読み込みについて外で確認する事実が必ず警告に挙がる

**A seed is an input, never silently one.** Its name is among the external inputs, what the artifact says about its
columns is handed on (`Translate.step_seed_declared` compares it with the declared schema), and the fact about its load is
listed. The rows of the file are not read.

変数:
* `c` — 作成の状態のコンパイル結果。例: `--compiled` で指定したディレクトリの内容
* `i`、`f` — 増分の状態のもの、全件更新のもの（あれば）。例: 無し
* `m` — `c` のマニフェスト。例: `manifest.json` の値
* `kv` — `nodes` の要素（識別名と値）。例: シード `country_names`
* `w` — その警告。例: 種類 `seed_load` の警告 -/
theorem seed_read (c : Compiled) (i f : Option Compiled) (m : Json) (hm : c.manifest = some m)
    (kv : String × Json) (hkv : kv ∈ entries m "nodes") (hs : isSeed kv.2 = true) :
    nameOf "alias" kv.2 ∈ (read c i f).extraction.content.sources ∧
      seedTable kv.2 ∈ (read c i f).fileTables ∧ (seedTable kv.2).name = nameOf "alias" kv.2 ∧
      ∃ w ∈ (read c i f).warnings, w.code = "seed_load" ∧ w.node = nameOf "alias" kv.2 ∧ w.confirm = seedPremise kv.2 := by
  have hk : kv ∈ (entries m "nodes").filter fun kv => isSeed kv.2 := List.mem_filter.2 ⟨hkv, hs⟩
  refine ⟨?_, ?_, rfl, seedLoad kv.2, ?_, rfl, rfl, rfl⟩
  · show _ ∈ sources (c.manifest.getD (.obj []))
    rw [hm]
    exact List.mem_append_right _ (List.mem_map.2 ⟨kv, hk, rfl⟩)
  · show _ ∈ seedTables (c.manifest.getD (.obj []))
    rw [hm]
    exact List.mem_map.2 ⟨kv, hk, rfl⟩
  · refine List.mem_append_left _ ?_
    show _ ∈ warnings (c.manifest.getD (.obj [])) (f.bind (·.manifest)) c.runResults
    rw [hm]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨kv, hk, List.mem_cons_self⟩)))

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
    exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton.2 rfl))))), rfl⟩

/-- 題名: dbt のモデルの中のどのオブジェクトに、知らないキー、使われている機能のキー、型の違う値があっても、そのノードは対応範囲外の理由を持つ

**モデルの `depends_on`、`columns` のどれかの列の記述、設定の `contract`・フック・`partition_by` に、規則が
知らないキーか、既定値以外の値を持つ機能のキーか、キーの表の期待と違う型の値があれば、そのモデルは、対応しているノードとして読み取られない。**
オブジェクトでない値も、必須のキーが無いときも同じである。例: フックの `transaction` の値が文字列 `"false"` か 0。

変数:
* `ctx` — ノードを読むときの文脈。例: マニフェストから作ったもの
* `inc` — 増分の状態のマニフェスト（あれば）。例: 2 つ目の `manifest.json` の値
* `fr` — 全件更新のマニフェスト（あれば）。例: `--compiled-full-refresh` の `manifest.json` の値
* `e` — `nodes` の要素。例: `partition_by` に `copy_partitions: true` を書いたモデル
* `x` — その中のオブジェクトの、キーの表・場所・値。例: `partition_by` のもの -/
theorem model_nested_key_unsupported (ctx : Context) (inc fr : Option Json)
    (e : Json) (x : List Field × String × Json) (hx : x ∈ nestedObjects ctx.custom e)
    (h : Unaccepted x.1 x.2.2) : (modelNode ctx inc fr e).unsupported ≠ [] := by
  apply model_nested_unsupported
  intro hnil
  exact classifyObject_unaccepted _ _ _ h (List.flatMap_eq_nil_iff.1 hnil x hx)

/-- 題名: 1.x でない系列の dbtの成果物では、規則が知らない設定を持つ dbt のモデルは、その名前を dbt 2 が定めていて値が空のときを除いて、対応範囲外の理由を持つ

調べていない設定かもしれず、成果物からは見分けられないからである。1.x の系列の版では、名前を挙げた警告とともに
受け入れる（`custom_key_warned`）。

変数:
* `ctx` — ノードを読むときの文脈。例: 版が `2.0.20` のマニフェストから作ったもの
* `inc` — 増分の状態のマニフェスト（あれば）。例: 2 つ目の `manifest.json` の値
* `fr` — 全件更新のマニフェスト（あれば）。例: `--compiled-full-refresh` の `manifest.json` の値
* `e` — `nodes` の要素。例: 設定 `my_key` を持つモデル
* `k` — そのキー。例: `my_key`
* `v` — その値。例: `"zzz"` -/
theorem custom_key_unsupported (ctx : Context) (hc : ctx.custom = false) (inc fr : Option Json) (e : Json)
    (k : String) (v : Json) (hkv : (k, v) ∈ (configOf e).fields) (h : findField (configFields (kindOf e)) k = none)
    (hv : findField laterFields k = none ∨
      ∃ f defaults, findField laterFields k = some f ∧ f.cls = .feature defaults ∧ defaults.any v.same = false) :
    (modelNode ctx inc fr e).unsupported ≠ [] := by
  have e1 : findField (configTable ctx.custom e) k = findField laterFields k := by
    rw [hc]; exact withLater_none h
  exact model_unknown_or_feature_unsupported ctx inc fr e _ _ _ (.inr ⟨rfl, rfl, rfl⟩) k v hkv (by rw [e1]; exact hv)

/-- 題名: 送られる SQL を成果物から正確に決められない設定か、規則に合わないソースへの依存があれば、dbt のモデルは対応範囲外の理由を持つ

実行時に展開される Jinja を含むフック、マテリアライズドビューの `transaction: false` のフック、文として終わっていない `sql_header`、読めない契約や分割の宣言、文字列でないラベルの値、dbt が正しく書けない説明が
当たる。

変数:
* `ctx` — ノードを読むときの文脈。例: マニフェストから作ったもの
* `inc` — 増分の状態のマニフェスト（あれば）。例: 2 つ目の `manifest.json` の値
* `fr` — 全件更新のマニフェスト（あれば）。例: `--compiled-full-refresh` の `manifest.json` の値
* `e` — `nodes` の要素。例: `pre-hook` に `{{ my_macro() }}` を書いたモデル -/
theorem unwritable_setting_unsupported (ctx : Context) (inc fr : Option Json) (e : Json)
    (h : settingProblems ctx e ≠ [] ∨ sourceProblems ctx inc fr e ≠ []) : (modelNode ctx inc fr e).unsupported ≠ [] := by
  intro hnil
  simp only [RawNode.unsupported, List.append_eq_nil_iff] at hnil
  obtain ⟨⟨hkind, hdecl⟩, -⟩ := hnil
  have hs : supportedNodeKind (nodeKind inc fr e) = true := by
    cases hsk : supportedNodeKind (nodeKind inc fr e) with
    | true => rfl
    | false => simp [modelNode, hsk] at hkind
  simp only [modelNode, hs, ↓reduceIte, List.append_eq_nil_iff] at hdecl
  rcases h with h | h
  · exact h hdecl.1.1.1.2.1.1
  · exact h hdecl.2.1

/-- 題名: 引用符・注釈・括弧が中で閉じていないか、`;` を含む文字列を、文に書き入れる設定に持つ dbt のモデルは、対応範囲外の理由を持つ

変数:
* `ctx` — ノードを読むときの文脈。例: マニフェストから作ったもの
* `inc` — 増分の状態のマニフェスト（あれば）。例: 2 つ目の `manifest.json` の値
* `fr` — 全件更新のマニフェスト（あれば）。例: `--compiled-full-refresh` の `manifest.json` の値
* `e` — `nodes` の要素。例: 増分更新のモデル
* `x` — 書かれた設定の名前と文字列。例: `config.incremental_predicates` と `true) or (true` -/
theorem written_text_unsupported (ctx : Context) (inc fr : Option Json) (e : Json) (x : String × String) (h : x ∈ writtenTexts e)
    (hx : GoogleSql.Lex.standsAlone x.2 = false) : (modelNode ctx inc fr e).unsupported ≠ [] := by
  refine unwritable_setting_unsupported ctx inc fr e (.inl fun hnil => ?_)
  unfold settingProblems at hnil
  have h1 := (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 hnil).2).1).2
  unfold placedProblems at h1
  have h2 := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 h1) x h
  simp [hx] at h2

/-- 題名: 強制される契約に、名前でない列の名前か、1 つの型として読めない型を持つ dbt のモデルは、対応範囲外の理由を持つ

変数:
* `ctx` — ノードを読むときの文脈。例: マニフェストから作ったもの
* `inc` — 増分の状態のマニフェスト（あれば）。例: 2 つ目の `manifest.json` の値
* `fr` — 全件更新のマニフェスト（あれば）。例: `--compiled-full-refresh` の `manifest.json` の値
* `e` — `nodes` の要素。例: 契約を強制するビュー
* `c` — 契約の列。例: 型が `int64) as x) ; select 1 --` のもの -/
theorem contract_text_unsupported (ctx : Context) (inc fr : Option Json) (e : Json) (c : ContractColumn) (h : c ∈ contractOf e)
    (hc : nameText c.name = false ∨ typeText c.dataType = false) : (modelNode ctx inc fr e).unsupported ≠ [] := by
  refine unwritable_setting_unsupported ctx inc fr e (.inl fun hnil => ?_)
  unfold settingProblems at hnil
  have h1 := (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 hnil).2).2
  unfold contractTextProblems at h1
  obtain ⟨h2, h3⟩ := List.append_eq_nil_iff.1 h1
  have h2 := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 h2) c h
  have h3 := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 h3) c h
  rcases hc with hc | hc
  · simp [hc] at h2
  · simp [hc] at h3

/-- 題名: 契約を強制する dbt のモデルのクエリが、dbt の宣言する変数を使えば、そのモデルは対応範囲外の理由を持つ

変数:
* `ctx` — ノードを読むときの文脈。例: マニフェストから作ったもの
* `inc` — 増分の状態のマニフェスト（あれば）。例: 2 つ目の `manifest.json` の値
* `fr` — 全件更新のマニフェスト（あれば）。例: `--compiled-full-refresh` の `manifest.json` の値
* `e` — `nodes` の要素。例: 契約を強制する増分更新のモデル
* `o` — 同じモデルの、どれかのコンパイル結果での要素
* `q` — そのコンパイル済みコード。例: `… where d >= _dbt_max_partition`
* `v` — dbt が宣言する変数の名前。例: `_DBT_MAX_PARTITION` -/
theorem repeated_query_unsupported (ctx : Context) (inc fr : Option Json) (e o : Json) (q v : String)
    (ho : o = e ∨ otherEntry inc (idOf e) = some o ∨ otherEntry fr (idOf e) = some o) (he : enforced o = true)
    (hq : o.getStr? "compiled_code" = some q) (hv : v ∈ toolVariables) (hw : v ∈ statementWords q) : (modelNode ctx inc fr e).unsupported ≠ [] := by
  have key : ∀ what, headerProblems what o ≠ [] := by
    intro what hnil
    have h1 := (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 hnil).1).1
    unfold repeatProblems at h1
    have h2 := (List.append_eq_nil_iff.1 h1).1
    simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hq, Option.getD_some] at h2
    have h3 := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 (List.append_eq_nil_iff.1 h2).2) v hv
    exact h3 (List.contains_iff_mem.2 (List.mem_append_right _ hw))
  rcases ho with rfl | ho
  · refine unwritable_setting_unsupported ctx inc fr o (.inl fun hnil => ?_)
    unfold settingProblems at hnil
    simp only [List.append_eq_nil_iff] at hnil
    exact key "" (by simp_all)
  · intro hnil
    simp only [RawNode.unsupported, List.append_eq_nil_iff] at hnil
    obtain ⟨⟨hkind, hdecl⟩, -⟩ := hnil
    have hs : supportedNodeKind (nodeKind inc fr e) = true := by
      cases hsk : supportedNodeKind (nodeKind inc fr e) with
      | true => rfl
      | false => simp [modelNode, hsk] at hkind
    simp only [modelNode, hs, ↓reduceIte, List.append_eq_nil_iff] at hdecl
    rcases ho with ho | ho
    · have h1 : headerProblems " (incremental compile result)" o ++ changedProblems " (incremental compile result)" e o = [] :=
        List.flatMap_eq_nil_iff.1 hdecl.1.1.2 o (by simp [ho])
      exact key _ (List.append_eq_nil_iff.1 h1).1
    · have h1 : headerProblems " (full-refresh compile result)" o ++ changedProblems " (full-refresh compile result)" e o = [] :=
        List.flatMap_eq_nil_iff.1 hdecl.1.2 o (by simp [ho])
      exact key _ (List.append_eq_nil_iff.1 h1).1

/-- 題名: OPTIONS に書き込まれる設定が決まった形でない dbt のモデルは、対応範囲外の理由を持つ

変数:
* `ctx` — ノードを読むときの文脈。例: マニフェストから作ったもの
* `inc` — 増分の状態のマニフェスト（あれば）。例: 2 つ目の `manifest.json` の値
* `fr` — 全件更新のマニフェスト（あれば）。例: `--compiled-full-refresh` の `manifest.json` の値
* `e` — `nodes` の要素
* `x` — 設定の名前と、値の形。例: `hours_to_expiration` と、数であること
* `v` — 書かれた値。例: `1 hour) as select 2 --` -/
theorem option_unsupported (ctx : Context) (inc fr : Option Json) (e : Json) (x : String × (Json → Bool) × String) (hx : x ∈ optionShapes e) (v : Json)
    (hv : (configOf e).get? x.1 = some v) (hn : v ≠ .null) (h : x.2.1 v = false) : (modelNode ctx inc fr e).unsupported ≠ [] := by
  refine unwritable_setting_unsupported ctx inc fr e (.inl fun hnil => ?_)
  unfold settingProblems at hnil
  have h1 := (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 hnil).2).1).1).2
  have h2 := List.filterMap_eq_nil_iff.1 h1 x hx
  rw [hv] at h2
  cases v with
  | null => exact hn rfl
  | _ => simp [h] at h2

/-- 題名: 強制される契約に、受け付けない形の制約を持つ dbt のテーブルは、対応範囲外の理由を持つ

変数:
* `ctx` — ノードを読むときの文脈。例: マニフェストから作ったもの
* `inc` — 増分の状態のマニフェスト（あれば）。例: 2 つ目の `manifest.json` の値
* `fr` — 全件更新のマニフェスト（あれば）。例: `--compiled-full-refresh` の `manifest.json` の値
* `e` — `nodes` の要素
* `x` — モデルか列の制約の宣言。例: 式に `not enforced) as (select 2) --` を持つ主キー -/
theorem constraint_unsupported (ctx : Context) (inc fr : Option Json) (e x : Json) (he : enforced e = true) (hv : kindOf e ≠ .view)
    (hx : x ∈ ((e.get? "constraints").bind Json.items?).getD [] ∨ ∃ kv ∈ columnEntries e, x ∈ ((kv.2.get? "constraints").bind Json.items?).getD [])
    (h : constraintOk x = false) : (modelNode ctx inc fr e).unsupported ≠ [] := by
  refine unwritable_setting_unsupported ctx inc fr e (.inl fun hnil => ?_)
  have h0 : contractProblems e = [] := by
    unfold settingProblems at hnil
    simp only [List.append_eq_nil_iff] at hnil
    simp only [hnil]
  unfold contractProblems at h0
  have hk : (kindOf e == .view) = false := by simpa using hv
  simp only [he, hk, Bool.not_true, Bool.false_eq_true, ite_false, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.flatMap_eq_nil_iff] at h0
  rcases hx with hx | ⟨kv, hkv, hx⟩
  · exact h0.2 x hx (by simp [h])
  · exact (h0.1.2 kv hkv).2.2 x hx (by simp [h])

private theorem lookup_of_mem {β : Type} {a : String} :
    ∀ (l : List (String × β)) (b : β), (a, b) ∈ l → ∃ c, l.lookup a = some c ∧ (a, c) ∈ l
  | [], _, h => by cases h
  | (k, v) :: l, b, h => by
    simp only [List.lookup_cons]
    cases hk : a == k with
    | true =>
      have hak : a = k := by simpa using hk
      subst hak
      exact ⟨v, rfl, List.mem_cons_self⟩
    | false =>
      have hne : a ≠ k := by simpa using hk
      rcases List.mem_cons.1 h with h | h
      · cases h
        exact absurd rfl hne
      · obtain ⟨c, h1, h2⟩ := lookup_of_mem l b h
        exact ⟨c, h1, List.mem_cons_of_mem _ h2⟩

/-- 題名: 同じプロジェクトのノードが作るテーブルを指すソースに依存する dbt のモデルは、対応範囲外の理由を持つ

dbt は、そのノードを先に実行するとは限らないので、読む内容が決まらない。読まないモデルには影響せず、成果物の全体も拒否しない。

変数:
* `m` — 作成の状態のマニフェスト。例: `manifest.json` の値
* `inc` — 増分の状態のマニフェスト（あれば）。例: 無し
* `fr` — 全件更新のマニフェスト（あれば）。例: 無し
* `e` — `nodes` の要素。例: `source('mart', 'customers')` を読むモデル
* `s` — `sources` の要素。例: モデル `customers` が作るテーブルを指すもの
* `id` — その識別名。例: `source.shop.mart.customers` -/
theorem source_of_node_unsupported (m : Json) (inc fr : Option Json) (e s : Json) (id : String)
    (hs : (id, s) ∈ entries m "sources") (hn : nameOf "identifier" s ∈ nodeNames m)
    (hd : sourceName (nodeNames m) s ∈ modelDeps (contextOf m) inc fr e) :
    (modelNode (contextOf m) inc fr e).unsupported ≠ [] := by
  refine unwritable_setting_unsupported _ inc fr e (.inr fun hnil => ?_)
  have hb : (contextOf m).badSources =
      ((entries m "sources").filter fun kv => !(problemsOfSource (nodeNames m) kv.2).isEmpty).map
        fun kv => (sourceName (nodeNames m) kv.2, problemsOfSource (nodeNames m) kv.2) := rfl
  have h1 : ((contextOf m).badSources.lookup (sourceName (nodeNames m) s)).getD [] = [] :=
    (List.append_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1 hnil _ hd)).1
  have hp : problemsOfSource (nodeNames m) s ≠ [] := by simp [problemsOfSource, hn]
  have hmem : (sourceName (nodeNames m) s, problemsOfSource (nodeNames m) s) ∈ (contextOf m).badSources := by
    rw [hb]
    exact List.mem_map.2 ⟨(id, s), List.mem_filter.2 ⟨hs, by simpa using hp⟩, rfl⟩
  obtain ⟨r, hr, hrm⟩ := lookup_of_mem _ _ hmem
  rw [hr] at h1
  rw [hb] at hrm
  obtain ⟨kv, hkv, heq⟩ := List.mem_map.1 hrm
  have h2 : problemsOfSource (nodeNames m) kv.2 = r := congrArg Prod.snd heq
  have h3 : r = [] := h1
  have h4 := (List.mem_filter.1 hkv).2
  simp [h2, h3] at h4

/-- 補助定理: 規則に合わないシードの理由は、ノードを読むときの文脈に、その名前で載っている。 -/
private theorem badSeeds_lookup {m s : Json} {id : String} (hs : (id, s) ∈ entries m "nodes") (hk : isSeed s = true) (hp : problemsOfSeed s ≠ []) :
    ((contextOf m).badSeeds.lookup (nameOf "alias" s)).getD [] ≠ [] := by
  intro h1
  have hb : (contextOf m).badSeeds =
      ((entries m "nodes").filter fun kv => isSeed kv.2 && !(problemsOfSeed kv.2).isEmpty).map
        fun kv => (nameOf "alias" kv.2, problemsOfSeed kv.2) := rfl
  have hmem : (nameOf "alias" s, problemsOfSeed s) ∈ (contextOf m).badSeeds := by
    rw [hb]
    exact List.mem_map.2 ⟨(id, s), List.mem_filter.2 ⟨hs, by simpa [hk] using hp⟩, rfl⟩
  obtain ⟨r, hr, hrm⟩ := lookup_of_mem _ _ hmem
  rw [hr] at h1
  rw [hb] at hrm
  obtain ⟨kv, hkv, heq⟩ := List.mem_map.1 hrm
  have h2 : problemsOfSeed kv.2 = r := congrArg Prod.snd heq
  have h3 : r = [] := h1
  have h4 := (List.mem_filter.1 hkv).2
  simp [h2, h3] at h4

/-- 題名: 規則に合わないシード（知らないキー、対応していない設定、読み込みの前後の SQL など）に依存する dbt のモデルは、対応範囲外の理由を持つ

読まないモデルには影響せず、成果物の全体も拒否しない。

変数:
* `m` — 作成の状態のマニフェスト。例: `manifest.json` の値
* `inc` — 増分の状態のマニフェスト（あれば）。例: 無し
* `fr` — 全件更新のマニフェスト（あれば）。例: 無し
* `e` — `nodes` の要素。例: `ref('country_names')` を読むモデル
* `s` — シードの要素。例: `post-hook` を持つ `country_names`
* `id` — その識別名。例: `seed.shop.country_names` -/
theorem seed_problem_unsupported (m : Json) (inc fr : Option Json) (e s : Json) (id : String)
    (hs : (id, s) ∈ entries m "nodes") (hk : isSeed s = true) (hp : problemsOfSeed s ≠ [])
    (hd : nameOf "alias" s ∈ modelDeps (contextOf m) inc fr e) : (modelNode (contextOf m) inc fr e).unsupported ≠ [] := by
  exact unwritable_setting_unsupported _ inc fr e (.inr fun hnil =>
    badSeeds_lookup hs hk hp (List.append_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1 hnil _ hd)).2)

/-- 題名: dbt が残すマテリアライズドビューは、実行のたびに作り直されるテーブルを読むか、全件更新で作り直されるテーブルを読み、自分は作り直さないと宣言されていれば、対応範囲外の理由を持つ

もとのテーブルが作り直されると、BigQuery は、ビューを作り直すまで、そのビューを読めない。

変数:
* `ctx` — ノードを読むときの文脈。例: マニフェストから作ったもの
* `inc` — 増分の状態のマニフェスト（あれば）。例: 無し
* `fr` — 全件更新のマニフェスト（あれば）。例: 無し
* `e` — マテリアライズドビューの要素。例: `ref('orders')` を読むもの
* `b` — もとのテーブルの要素。例: テーブルのモデル `orders`
* `id` — その識別名。例: `model.shop.orders` -/
theorem kept_over_replaced_unsupported (ctx : Context) (inc fr : Option Json) (e b : Json) (id : String)
    (hk : kindOf e = .materializedView) (hv : viewKept e = true) (hb : (id, b) ∈ basesOf ctx e)
    (hr : replacedAlways ctx inc id b = true ∨ (kindOf b = .incremental ∧ neverRebuilt e = true ∧ neverRebuilt b = false)) :
    (modelNode ctx inc fr e).unsupported ≠ [] := by
  intro hnil
  simp only [RawNode.unsupported, List.append_eq_nil_iff] at hnil
  obtain ⟨⟨hkind, hdecl⟩, -⟩ := hnil
  have hs : supportedNodeKind (nodeKind inc fr e) = true := by
    cases hsk : supportedNodeKind (nodeKind inc fr e) with
    | true => rfl
    | false => simp [modelNode, hsk] at hkind
  simp only [modelNode, hs, ↓reduceIte, List.append_eq_nil_iff] at hdecl
  have h := hdecl.2.2
  rw [keptProblems, ite_eq_left ⟨hk, hv⟩] at h
  have h1 := List.flatMap_eq_nil_iff.1 h.1 _ hb
  by_cases ha : replacedAlways ctx inc id b = true
  · simp [ha] at h1
  · rcases hr with hr | hr
    · exact ha hr
    · simp [ha, hr] at h1

/-- 題名: dbt のモデルが送る SQL は、書かれた順のフックを一つずつ別のジョブで、本体の文の前後に置いたもので、`sql_header` は本体と同じジョブの先頭に置かれる

**What is sent around the query is what is written, in the order written.** Of the hooks only those
that dbt does not run and blank ones are left out (`hookSql`); the text of a hook is the one of the
artifact with `{{ this }}`, `{{ ref(…) }}` and `{{ source(…) }}` replaced by the names of the tables
(`hookText_rendered`, `hook_names_dependency`).

変数:
* `ctx` — ノードを読むときの文脈。例: マニフェストから作ったもの
* `fr` — 全件更新のマニフェスト（あれば）。例: `--compiled-full-refresh` の `manifest.json` の値
* `e` — `nodes` の要素。例: `pre-hook` を 2 つ持つモデル
* `path` — 実行の種類。例: 増分更新
* `job` — テーブルを書く文を含むジョブ。例: `sql_header` と本体。増分更新のモデルの更新では、本体だけ（`sql_header` は、更新の宣言が持つ）。ほかでは、本体を最後に置いた、テーブルを作るジョブ（`creationJob`）。`microbatch` のモデルでは、期間の条件を付けたコードから作る
* `s` — フックの SQL。例: `{{ this }}` をテーブルの名前に置き換えた `delete` 文
* `h` — 成果物に書かれたフック。例: `{"sql": "delete from {{ this }} …", "transaction": true}`
* `raw` — その SQL。例: `delete from {{ this }} …` -/
theorem sends_written (ctx : Context) (fr : Option Json) (e : Json) :
    (∀ path, ∃ job, job.getLast? = some Piece.main ∧
      (kindOf e = .incremental ∧ path = .incremental ∧ job = [.main] ∨
        kindOf e = .incremental ∧ path = .refresh ∧ job = creationJob e ((otherEntry fr (idOf e)).bind headerOf) ((incrementalCode fr (idOf e)).map (batchedQuery ctx e)) ∨
        (kindOf e = .incremental → path = .create) ∧ job = creationJob e (sentHeader e) ((e.getStr? "compiled_code").map (batchedQuery ctx e))) ∧
      (runsOf ctx fr e).on path = (hookSql ctx "pre-hook" e).map ([.sql .before ·]) ++ [job] ++
        (hookSql ctx "post-hook" e).map ([.sql .after ·])) ∧
    ∀ key, ∀ s ∈ hookSql ctx key e, ∃ h ∈ hooksOf key e, hookRuns h = true ∧
      ∃ raw, h.getStr? "sql" = some raw ∧ hookSent ctx e raw = some s := by
  refine ⟨fun path => ?_, fun key s hs => ?_⟩
  · unfold runsOf
    split
    · rename_i hk
      have hk : kindOf e = .incremental := by simpa using hk
      cases path
      · exact ⟨_, by simp [creationJob], .inr (.inr ⟨fun _ => rfl, rfl⟩), rfl⟩
      · exact ⟨_, by simp [creationJob], .inr (.inl ⟨hk, rfl, rfl⟩), rfl⟩
      · exact ⟨[.main], rfl, .inl ⟨hk, rfl, rfl⟩, rfl⟩
    · rename_i hk
      refine ⟨creationJob e (sentHeader e) ((e.getStr? "compiled_code").map (batchedQuery ctx e)), by simp [creationJob], .inr (.inr ⟨fun h => absurd (by simpa using h) hk, rfl⟩), ?_⟩
      cases path <;> rfl
  · obtain ⟨hs, -⟩ := List.mem_filter.1 hs
    obtain ⟨h, hh, hb⟩ := List.mem_filterMap.1 hs
    obtain ⟨hh, hr⟩ := List.mem_filter.1 hh
    obtain ⟨raw, h1, h2⟩ := Option.bind_eq_some_iff.1 hb
    exact ⟨h, hh, hr, raw, h1, h2⟩

/-- 意味: 並び `sent` が、モデル `e` に `key` で書かれたフックのうち、dbt が実行するものの SQL のすべてを、書かれた順に並べたものから、空白だけのものを除いたものであること。
どのフックの SQL も、名前の置き換えと、両端の空白を除くことで決まる（`hookSent`）。 -/
def HooksSent (ctx : Context) (key : String) (e : Json) (sent : List String) : Prop :=
  ∃ texts : List String, sent = texts.filter (!blankText ·) ∧
    texts.map some = ((hooksOf key e).filter hookRuns).map fun h => (h.getStr? "sql").bind (hookSent ctx e)

theorem hookSql_sent {ctx : Context} {key : String} {e : Json} (h : hookProblems ctx key e = []) : HooksSent ctx key e (hookSql ctx key e) := by
  refine ⟨_, rfl, ?_⟩
  have h : ∀ x ∈ (hooksOf key e).filter hookRuns, ∃ s, (x.getStr? "sql").bind (hookSent ctx e) = some s := fun x hx => by
    have hp := List.filterMap_eq_nil_iff.1 h x hx
    cases hs : x.getStr? "sql" with
    | none => rw [hs] at hp; cases hp
    | some raw =>
      cases ht : hookSent ctx e raw with
      | none => simp only [hs, ht, reduceCtorEq] at hp
      | some s => exact ⟨s, ht⟩
  generalize (hooksOf key e).filter hookRuns = l at h
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨s, hs⟩ := h x List.mem_cons_self
    rw [List.filterMap_cons_some (f := fun h : Json => (h.getStr? "sql").bind (hookSent ctx e)) hs, List.map_cons, List.map_cons, hs, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- **Every hook that is sent holds a statement**, and none ends inside a comment or a quotation.

題名: 断る理由の無いフックは、送られるどの文字列も文を含み、注釈や引用符の途中で終わらない

注釈だけのフックも、dbt は 1 つのジョブとして送り、BigQuery はそれを誤りとする。

述べていないこと: 含まれる文が、正しい SQL であること。

変数:
* `ctx`、`e` — 読み取りの文脈と、モデルの記録
* `key` — `pre-hook` か `post-hook`
* `s` — 送られる文字列。例: `insert into t values (1)` -/
theorem hook_states {ctx : Context} {key : String} {e : Json} (h : hookProblems ctx key e = []) : ∀ s ∈ hookSql ctx key e, wholeText s = true ∧ noStatement s = false := by
  intro s hs
  obtain ⟨y, hy, hx⟩ := List.mem_filterMap.1 (List.mem_filter.1 hs).1
  obtain ⟨raw, h1, h2⟩ := Option.bind_eq_some_iff.1 hx
  have := List.filterMap_eq_nil_iff.1 h y hy
  rw [h1] at this
  simp only [h2] at this
  split at this
  · rename_i hw
    split at this
    · cases this
    · rename_i hn; exact ⟨hw, by simpa using hn⟩
  · cases this

/-- **No hook is left out in silence.**

題名: 対応しているノードとして読み取った dbt のモデルと snapshot では、書かれたフックのうち dbt が実行するものは、空白だけのものを除いてすべて、書かれた順に、一つずつ別のジョブで、本体の文の前後に置かれる

SQL を決められないフックが 1 つでもあれば、ノードは対応範囲外である。dbt が実行しない `transaction: false` のフックは、モデルでは警告が挙がり、snapshot では対応範囲外の理由になる
（`snapshot_outside_hook`）。

変数:
* `ctx` — ノードを読むときの文脈。例: マニフェストから作ったもの
* `inc` — 増分の状態のマニフェスト（あれば）。例: 2 つ目の `manifest.json` の値
* `fr` — 全件更新のマニフェスト（あれば）。例: `--compiled-full-refresh` の `manifest.json` の値
* `e` — `nodes` の要素。例: `pre-hook` を 2 つ持つモデル
* `path` — 実行の種類。例: 増分更新
* `before` — 本体の前に送るフックの SQL
* `job` — テーブルを書く文を含むジョブ
* `after` — 本体の後に送るフックの SQL -/
theorem hooks_kept (ctx : Context) (inc fr : Option Json) (e : Json) (h : (entryNode ctx inc fr e).unsupported = []) :
    ∀ path, ∃ before job after, (entryNode ctx inc fr e).runs.on path = before.map ([.sql .before ·]) ++ [job] ++ after.map ([.sql .after ·]) ∧
      job.getLast? = some Piece.main ∧ HooksSent ctx "pre-hook" e before ∧ HooksSent ctx "post-hook" e after := by
  intro path
  unfold entryNode at h ⊢
  split at h
  · rename_i hs
    rw [ite_eq_left hs]
    have hd : snapshotUnsupported ctx inc fr e = [] ∧ (snapshotNode ctx inc fr e).runs = snapshotRuns ctx e := by
      unfold snapshotNode at h ⊢
      split at h
      · simp only [RawNode.unsupported, List.append_eq_nil_iff] at h
        exact ⟨h.1.2, rfl⟩
      · simp [RawNode.unsupported, supportedNodeKind] at h
    have hp : settingProblems ctx e = [] := by
      have := hd.1
      simp only [snapshotUnsupported, List.append_eq_nil_iff] at this
      simp only [this]
    simp only [settingProblems, List.append_eq_nil_iff] at hp
    rw [hd.2]
    exact ⟨_, [.main], _, by cases path <;> rfl, rfl, hookSql_sent (by simp only [hp]), hookSql_sent (by simp only [hp])⟩
  · rename_i hs
    rw [ite_eq_right hs]
    have hp : settingProblems ctx e = [] := Classical.byContradiction fun hn => unwritable_setting_unsupported ctx inc fr e (.inl hn) h
    have hk : supportedNodeKind (nodeKind inc fr e) = true := by
      cases hsk : supportedNodeKind (nodeKind inc fr e) with
      | true => rfl
      | false => simp [RawNode.unsupported, modelNode, hsk] at h
    have hr : (modelNode ctx inc fr e).runs = runsOf ctx fr e := by simp [modelNode, hk]
    simp only [settingProblems, List.append_eq_nil_iff] at hp
    obtain ⟨job, h1, -, h2⟩ := (sends_written ctx fr e).1 path
    rw [hr]
    exact ⟨_, job, _, h2, h1, hookSql_sent (by simp only [hp]), hookSql_sent (by simp only [hp])⟩

private theorem near_mem {es : List (String × Json)} {leaf group : String} {e : Json} {t : HookTable}
    (h : t ∈ ((es.filterMap fun kv => hookTable leaf group kv.2).filter fun x => (dependsOn e).contains x.1).map (·.2)) :
    ∃ kv ∈ es, idOf kv.2 ∈ dependsOn e ∧ kv.2.getStr? "name" = some t.name ∧ kv.2.getStr? group = t.group ∧
      ∀ s, t.text = some s → kv.2.getStr? "relation_name" = some s := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  obtain ⟨hx, hd⟩ := List.mem_filter.1 hx
  obtain ⟨kv, hkv, hx⟩ := List.mem_filterMap.1 hx
  unfold hookTable at hx
  obtain ⟨name, hn, rfl⟩ := Option.map_eq_some_iff.1 hx
  refine ⟨kv, hkv, by simpa using hd, hn, rfl, fun s hs => ?_⟩
  change (if relationOk leaf kv.2 then kv.2.getStr? "relation_name" else none) = some s at hs
  split at hs
  · exact hs
  · cases hs

/-- 題名: dbt のフックの中の ref と source の値は、そのモデルが依存すると書かれた、その名前の要素の relation_name である

dbt も、フックの `ref` と `source` を、プロジェクトを読むときに `depends_on.nodes` に加える。したがって、フックが `ref` か `source` で
指すテーブルは、モデルの依存先にある。名前を直接書いたテーブルについては、何も述べない。

変数:
* `m` — 作成の状態のマニフェスト。例: `manifest.json` の値
* `e` — `nodes` の要素。例: `post-hook` に `{{ ref('orders') }}` を書いたモデル
* `s` — 置き換える値。例: `` `p`.`mart`.`orders` ``
* `g` — 書かれたパッケージかソースの名前。例: 無し
* `name` — 書かれた名前。例: `orders`
* `kv` — 指される要素。例: モデル `model.shop.orders` -/
theorem hook_names_dependency (m e : Json) (s : String) :
    (∀ g name, (hookNames (contextOf m) e).value (.ref g name) = some s →
      ∃ kv ∈ entries m "nodes", idOf kv.2 ∈ dependsOn e ∧ kv.2.getStr? "name" = some name ∧
        (∀ p, g = some p → kv.2.getStr? "package_name" = some p) ∧ kv.2.getStr? "relation_name" = some s) ∧
    ∀ g name, (hookNames (contextOf m) e).value (.source g name) = some s →
      ∃ kv ∈ entries m "sources", idOf kv.2 ∈ dependsOn e ∧ kv.2.getStr? "name" = some name ∧
        kv.2.getStr? "source_name" = some g ∧ kv.2.getStr? "relation_name" = some s := by
  refine ⟨fun g name h => ?_, fun g name h => ?_⟩
  · simp only [HookNames.value] at h
    split at h
    · cases h
    · obtain ⟨t, ht, hn, hg, hs⟩ := theTable_mem h
      obtain ⟨kv, hkv, h1, h2, h3, h4⟩ :=
        near_mem (es := entries m "nodes") (leaf := "alias") (group := "package_name") (e := e) ht
      exact ⟨kv, hkv, h1, by rw [h2, hn], fun p hp => by rw [h3, hg p hp], h4 s hs⟩
  · simp only [HookNames.value] at h
    split at h
    · cases h
    · obtain ⟨t, ht, hn, hg, hs⟩ := theTable_mem h
      obtain ⟨kv, hkv, h1, h2, h3, h4⟩ :=
        near_mem (es := entries m "sources") (leaf := "identifier") (group := "source_name") (e := e) ht
      exact ⟨kv, hkv, h1, by rw [h2, hn], by rw [h3, hg g rfl], h4 s hs⟩

/-- 題名: 確認する事実を伴う dbt のモデルの設定は、必ず、そのモデルについての警告になる

変数:
* `c` — 作成の状態のコンパイル結果。例: `--compiled` で指定したディレクトリの内容
* `i`、`f` — 増分の状態のもの、全件更新のもの（あれば）。例: 無し
* `m` — `c` のマニフェスト。例: `manifest.json` の値
* `kv` — `nodes` の要素（識別名と値）。例: `cluster_by` を持つモデル
* `x` — 設定のキーと、確認する事実。例: `config.cluster_by` のもの
* `w` — その警告。例: 種類 `setting_premise` の警告 -/
theorem premise_warned (c : Compiled) (i f : Option Compiled) (m : Json) (hm : c.manifest = some m)
    (kv : String × Json) (hkv : kv ∈ entries m "nodes") (hs : supportedNodeKind (kindOf kv.2) = true)
    (x : String × String) (hx : x ∈ modelPremises (customAllowed m) kv.2) :
    ∃ w ∈ (read c i f).warnings, w.node = nameOf "alias" kv.2 ∧
      w.subject = nameOf "alias" kv.2 ++ ": " ++ x.1 ∧ w.confirm = x.2 := by
  refine ⟨{ code := "setting_premise", subject := nameOf "alias" kv.2 ++ ": " ++ x.1, confirm := x.2, node := nameOf "alias" kv.2 }, ?_, rfl, rfl, rfl⟩
  refine List.mem_append_left _ ?_
  show _ ∈ warnings (c.manifest.getD (.obj [])) (f.bind (·.manifest)) c.runResults
  rw [hm]
  refine List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨kv, List.mem_filter.2 ⟨hkv, by simp [hs]⟩, ?_⟩))
  exact List.mem_append_left _ (List.mem_map.2 ⟨x, hx, rfl⟩)

private theorem expiryOf_loses {e : Json} {kv : String × Json} (h : kv ∈ (configOf e).fields) (hk : kv.1 = "partition_expiration_days")
    (hv : kv.2.same .null = false) : (expiryOf e).loses = true := by
  have hm : kv.2 ∈ expirationDays e :=
    List.mem_map_of_mem (List.mem_filter.2 ⟨h, by simp [hk, hv]⟩)
  unfold expiryOf
  split
  · rename_i h0; rw [h0] at hm; cases hm
  · exact ofDays_loses ..
  · exact ofDays_loses ..
  · rfl

private theorem kindOf_statement (e : Json) : kindOf e ≠ .operation := by
  unfold kindOf; dsimp only
  repeat' split
  all_goals exact nofun

/-- 意味: 要素 `e` の `config` を照らすキーの表。`snapshot` では `snapshotFields`、ほかではモデルの表（`configTable`）。 -/
def fieldsRead (custom : Bool) (e : Json) : List Field := if isSnapshot e then snapshotFields else configTable custom e

private theorem fieldsRead_expiry {custom : Bool} {e : Json} {g : Field} {ds : List Json} {c : String}
    (hg : findField (fieldsRead custom e) "partition_expiration_days" = some g) (hc : g.cls = .premise ds c) :
    (isSnapshot e = true ∨ kindOf e ≠ .view ∧ kindOf e ≠ .materializedView) ∧ ds = [.null] := by
  unfold fieldsRead at hg
  split at hg
  · rename_i hs
    have : findField snapshotFields "partition_expiration_days" = findField (configFields .table) "partition_expiration_days" := by rfl
    rw [this] at hg
    cases hg; cases hc; exact ⟨.inl hs, rfl⟩
  · have hw : ∀ {l : List Field} {x : Field}, findField l "partition_expiration_days" = some x →
        findField (withCustom custom l (configOf e)) "partition_expiration_days" = some x := fun {l x} h => by
      unfold withCustom findField at *
      split
      · rw [List.find?_append, h]; rfl
      · exact withLater_some h
    unfold configTable at hg
    cases hk : kindOf e <;> rw [hk] at hg <;> (rw [hw (by rfl)] at hg; cases hg; cases hc) <;>
      exact ⟨.inr ⟨nofun, nofun⟩, rfl⟩

/-- **No partition expiration is accepted and then forgotten.** The premise says that the loss of the rows is part of the formal model; this is the
theorem that the node carries what the model needs for it. It holds for models, for snapshots and for models whose table a program makes.

題名: 分割の期限の前提が挙がる dbt の要素からは、行が消える期限を持つノードか、対応していないノードが読み取られる

前提の文は、行が消えることが形式モデルに入っていると述べる。この定理は、そのためにモデルが要るものを、ノードが持つことを述べる。モデル、`snapshot`、プログラムがテーブルを作るモデルの
どれでも成り立つ。対応していないノードになるのは、必要なコンパイル結果が無い増分更新のモデルや、宣言を読めない `snapshot` などで、種別は「その他」である。

述べていないこと: どの行が消えうるか。これは `expiryOf` が決め、分割か日数が読めなければ、どの行も消えうるとする。

変数:
* `c` — 作成の状態のコンパイル結果。例: `--compiled` で指定したディレクトリの内容
* `i`、`f` — 増分の状態のもの、全件更新のもの（あれば）。例: 無し
* `m` — `c` のマニフェスト
* `kv` — `nodes` の要素（識別名と値）。例: `partition_expiration_days` を 30 とした `snapshot`
* `n` — 読み取ったノード -/
theorem expiry_carried (c : Compiled) (i f : Option Compiled) (m : Json) (hm : c.manifest = some m)
    (kv : String × Json) (hkv : kv ∈ entries m "nodes") (hs : isSeed kv.2 = false)
    (hx : ("config.partition_expiration_days", partitionExpiryPremise) ∈ premisesIn (fieldsRead (customAllowed m) kv.2) "config." (configOf kv.2)) :
    ∃ n ∈ (read c i f).extraction.content.nodes, n.name = nameOf "alias" kv.2 ∧ (n.expires.loses = true ∨ ∃ s, n.kind = .other s) := by
  obtain ⟨p, hp, hk, g, ds, hg, hc, hd⟩ := premise_from (k := "partition_expiration_days") hx
  obtain ⟨hr, rfl⟩ := fieldsRead_expiry hg hc
  have hl := expiryOf_loses hp hk (by simpa using hd)
  refine ⟨programAt (contextOf m c.runResults) (i.bind (·.manifest)) (f.bind (·.manifest)) kv.2 (entryNode (contextOf m c.runResults) (i.bind (·.manifest)) (f.bind (·.manifest)) kv.2), ?_, ?_, ?_⟩
  · show _ ∈ nodes (c.manifest.getD (.obj [])) (i.bind (·.manifest)) (f.bind (·.manifest)) c.runResults
    rw [hm]
    exact List.mem_append_left _ (List.mem_map.2 ⟨kv, List.mem_filter.2 ⟨hkv, by simp [hs]⟩, rfl⟩)
  · show (entryNode _ _ _ _).name = _
    unfold entryNode snapshotNode
    split
    · split <;> rfl
    · rfl
  · unfold programAt
    dsimp only
    by_cases hj : isProgramTable kv.2 = true
    · left; rw [ite_eq_left hj]; exact hl
    · rw [ite_eq_right hj, ite_eq_right hj]
      unfold entryNode snapshotNode
      split
      · split
        · exact .inl hl
        · exact .inr ⟨_, rfl⟩
      · rename_i hn
        obtain ⟨h1, h2⟩ := hr.resolve_left hn
        show (ite (nodeKind _ _ _ = .table ∨ nodeKind _ _ _ = .incremental) (expiryOf kv.2) .never).loses = true ∨ ∃ s, nodeKind _ _ _ = .other s
        cases hq : nodeKind (i.bind (·.manifest)) (f.bind (·.manifest)) kv.2 with
        | table => exact .inl hl
        | incremental => exact .inl hl
        | other s => exact .inr ⟨s, rfl⟩
        | _ =>
          have := nodeKind_supported _ _ kv.2 (by rw [hq]; rfl)
          rw [hq] at this
          first | exact absurd this.symm h1 | exact absurd this.symm h2 | exact absurd this.symm (kindOf_statement _)

private theorem custom_premise {custom : Bool} {table : List Field} {pre : String} {obj : Json} {k : String}
    {v : Json} (hc : custom = true) (hkv : (k, v) ∈ obj.fields) (h : findField table k = none) :
    (pre ++ k, unknownKeyPremise k) ∈ premisesIn (withCustom custom table obj) pre obj := by
  subst hc
  cases hf : findField (withCustom true table obj) k with
  | none => exact absurd hf (withCustom_key (List.mem_map.2 ⟨(k, v), hkv, rfl⟩))
  | some g =>
    rcases withCustom_field hf with h1 | ⟨-, ⟨-, h1⟩ | ⟨h1, -⟩⟩
    · rw [h] at h1; cases h1
    · exact premise_listed _ pre _ k v hkv g hf [] _ h1 rfl
    · cases h1

/-- 題名: 1.x の系列の dbt の成果物で受け入れる、規則の知らないキーは、どれも、モデルとキーの名前を挙げた警告になる

**A key that no rule knows is never accepted silently.** The warning names the model and the place of
the key, in the configuration or in the description of a column.

変数:
* `c` — 作成の状態のコンパイル結果。例: `--compiled` で指定したディレクトリの内容
* `i`、`f` — 増分の状態のもの、全件更新のもの（あれば）。例: 無し
* `m` — `c` のマニフェスト。例: 版が `1.12.8` のもの
* `kv` — `nodes` の要素（識別名と値）。例: 設定 `my_key` を持つモデル
* `k` — 規則の知らないキー。例: `my_key`
* `v` — その値。例: `"zzz"`
* `place` — キーの場所。例: `config.my_key`
* `d` — 列の記述（名前と値）。例: `order_id` のもの
* `w` — その警告。例: 種類 `setting_premise` の警告 -/
theorem custom_key_warned (c : Compiled) (i f : Option Compiled) (m : Json) (hm : c.manifest = some m)
    (hc : customAllowed m = true) (kv : String × Json) (hkv : kv ∈ entries m "nodes")
    (hs : supportedNodeKind (kindOf kv.2) = true) (k : String) (v : Json) (place : String)
    (h : ((k, v) ∈ (configOf kv.2).fields ∧ findField (configFields (kindOf kv.2)) k = none ∧
        place = "config." ++ k) ∨
      ∃ d ∈ columnEntries kv.2, (k, v) ∈ d.2.fields ∧ findField columnFields k = none ∧
        place = "columns." ++ d.1 ++ "." ++ k) :
    ∃ w ∈ (read c i f).warnings, w.node = nameOf "alias" kv.2 ∧
      w.subject = nameOf "alias" kv.2 ++ ": " ++ place ∧ w.confirm = unknownKeyPremise k := by
  rcases h with ⟨h1, h2, rfl⟩ | ⟨d, hd, h1, h2, rfl⟩
  · refine premise_warned c i f m hm kv hkv hs ("config." ++ k, unknownKeyPremise k) ?_
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (custom_premise hc h1 h2)))
  · refine premise_warned c i f m hm kv hkv hs ("columns." ++ d.1 ++ "." ++ k, unknownKeyPremise k) ?_
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
      ⟨(withCustom (customAllowed m) columnFields d.2, "columns." ++ d.1, d.2), ?_, custom_premise hc h1 h2⟩))
    simp only [nestedObjects, List.mem_append]
    exact .inl (.inl (.inl (.inl (.inr (List.mem_map.2 ⟨d, hd, rfl⟩)))))

/-! ### Snapshots -/

/-- 題名: dbt のマニフェストの snapshot は、宣言をすべて読めれば、作り直されることの無い増分更新のノードとして読み取られる

**A snapshot is read as an incremental node that is never rebuilt.** Its creation query is the compiled code wrapped as dbt wraps it, its
incremental query is the compiled code itself, and its update statement is written from the declaration that was read.

**作成の状態のマニフェストの `nodes` のどの `snapshot` についても、読み取り結果にノードがあり、依存先は `depends_on.nodes` を名前に
直したものである。宣言（方法、キー、消えたキーの扱い、列の名前など）を読めれば、そのノードは増分更新のノードで、作成のクエリは、
`compiled_code` に dbt の列を加えたもの、増分クエリは `compiled_code` そのもの、更新の文は読んだ宣言から書き、全件更新の実行は無い。**

変数:
* `c` — 作成の状態のコンパイル結果。例: `--compiled` で指定したディレクトリの内容
* `i` — 増分の状態のコンパイル結果（あれば）
* `f` — 全件更新のコンパイル結果（あれば）
* `m` — 作成の状態のマニフェスト
* `id` — ノードの識別名。例: `snapshot.shop.orders_snapshot`
* `e` — その要素
* `n` — 対応する、読み取ったノード
* `q` — `compiled_code`。例: `SELECT order_id, updated_at FROM …`
* `u` — 読んだ宣言。例: 方法が `timestamp`、キーが `order_id`
* `inc` — そのノードの増分更新の宣言 -/
theorem snapshot_read (c : Compiled) (i f : Option Compiled) (m : Json) (hm : c.manifest = some m)
    (id : String) (e : Json) (he : (id, e) ∈ entries m "nodes") (hs : isSnapshot e = true) :
    ∃ n ∈ (read c i f).extraction.content.nodes,
      n.name = nameOf "alias" e ∧ n.declaredDeps = (depsOf (contextOf m c.runResults) e).eraseDups ∧
      ∀ q u, e.getStr? "compiled_code" = some q → snapshotOf e = some u →
        n.kind = .incremental ∧ n.compiledSql = some (u.creation q) ∧
        ∃ inc, n.incremental = some inc ∧ inc.query = some q ∧ inc.statement = .snapshot u ∧
          inc.fullRefresh = .never ∧ inc.refresh = none := by
  refine ⟨snapshotNode (contextOf m c.runResults) (i.bind (·.manifest)) (f.bind (·.manifest)) e, ?_, ?_, ?_, fun q u hq hu => ?_⟩
  · show _ ∈ nodes (c.manifest.getD (.obj [])) (i.bind (·.manifest)) (f.bind (·.manifest)) c.runResults
    rw [hm]
    exact List.mem_append_left _ (List.mem_map.2 ⟨(id, e), List.mem_filter.2 ⟨he, by simp [isSeed_of_isSnapshot hs]⟩, by
      simp only [entryNode, hs, ↓reduceIte, Option.getD_some, programAt_other _ _ _ _ _ (snapshot_no_program hs)]⟩)
  · unfold snapshotNode
    split <;> rfl
  · unfold snapshotNode
    split <;> rfl
  · unfold snapshotNode
    rw [hq, hu]
    exact ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

/-- 題名: dbt の要素が `depends_on` に挙げる依存先は、要素がモデル、プログラムがテーブルを作るモデル、`snapshot`、一時的なモデル、補助の節の要素のどれでも、読み取ったノードの依存先になる。一時的なモデルだけは、その依存先に置き換わり、置き換えきれなければ、一時的なモデルの名前が依存先に残る

**No entry of `depends_on` is dropped, whichever way the entry is read and whatever the dependency is**: a function, for example, stays a
dependency also if its definition is not read. An ephemeral model that is left (a cycle) is a node of an unsupported kind.

変数:
* `c` — 作成の状態のコンパイル結果。例: `--compiled` で指定したディレクトリの内容
* `i`、`f` — 増分の状態のもの、全件更新のもの（あれば）。例: 無し
* `m` — `c` のマニフェスト。例: `manifest.json` の値
* `sec` — 節の名前。`nodes`（シードを除く）か、補助の節
* `kv` — その要素（識別名と値）。例: 関数 `f` を呼ぶ `snapshot`
* `id` — `depends_on.nodes` に書かれた識別名。例: `function.shop.f`
* `x` — `id` から、一時的なモデルを通ってたどり着くもの。`id` が一時的なモデルでなければ、`id` そのもの
* `n` — 要素から読み取ったノード
* `y` — 残った一時的なモデル。`id` から `x` までの途中にある -/
theorem dependency_kept (c : Compiled) (i f : Option Compiled) (m : Json) (hm : c.manifest = some m) {sec : String} {kv : String × Json}
    (hsec : sec = "nodes" ∧ isSeed kv.2 = false ∨ sec ∈ auxSections) (hkv : kv ∈ entries m sec) {id x : String} (hid : id ∈ dependsOn kv.2)
    (hx : BehindEphemeral (contextOf m c.runResults).ephemeral id x) :
    ∃ n ∈ (read c i f).extraction.content.nodes, (n.name = nameOf "alias" kv.2 ∨ n.name = idOf kv.2) ∧
      (((contextOf m c.runResults).names.lookup x).getD x ∈ n.declaredDeps ∨
        ∃ y, ThroughEphemeral (contextOf m c.runResults).ephemeral id y ∧ BehindEphemeral (contextOf m c.runResults).ephemeral y x ∧ ((contextOf m c.runResults).names.lookup y).getD y ∈ n.declaredDeps) := by
  have h : ∃ n ∈ (read c i f).extraction.content.nodes, (n.name = nameOf "alias" kv.2 ∨ n.name = idOf kv.2) ∧
      ∀ t ∈ depsOf (contextOf m c.runResults) kv.2, t ∈ n.declaredDeps := by
    rcases hsec with ⟨rfl, hd⟩ | hsec
    · cases hs : isSnapshot kv.2 with
      | true =>
        obtain ⟨n, hn, h1, h2, -⟩ := snapshot_read c i f m hm kv.1 kv.2 hkv hs
        exact ⟨n, hn, .inl h1, fun t ht => by rw [h2]; exact List.mem_eraseDups.2 ht⟩
      | false =>
        obtain ⟨n, hn, h1, -, -, -, h2, -⟩ := node_read c i f m hm kv.1 kv.2 hkv hd hs
        exact ⟨n, hn, .inl h1, fun t ht => by rw [h2]; exact List.mem_eraseDups.2 (List.mem_append_left _ ht)⟩
    · obtain ⟨n, hn, h1, -, h2⟩ := (entries_read c i f m hm).1 sec hsec kv hkv
      exact ⟨n, hn, .inr h1, fun t ht => by rw [h2]; exact ht⟩
  obtain ⟨n, hn, h1, h2⟩ := h
  refine ⟨n, hn, h1, ?_⟩
  rcases depsOf_keeps (contextOf m c.runResults) rfl kv.2 hid hx with h3 | ⟨y, hy, hy', h3⟩
  · exact .inl (h2 _ h3)
  · exact .inr ⟨y, hy, hy', h2 _ h3⟩

/-- 補助定理: `snapshot` について挙がった理由は、どれも、読み取ったノードが対応範囲の外にある理由になる。 -/
theorem snapshot_reason_kept {ctx : Context} {inc fr : Option Json} {e : Json} {r : String × String}
    (h : r ∈ snapshotUnsupported ctx inc fr e) : (snapshotNode ctx inc fr e).unsupported ≠ [] := by
  have hd : (snapshotNode ctx inc fr e).declaredUnsupported = snapshotUnsupported ctx inc fr e := by
    unfold snapshotNode
    split <;> rfl
  intro hnil
  simp only [RawNode.unsupported, List.append_eq_nil_iff] at hnil
  have h1 := hnil.1.2
  rw [hd] at h1
  rw [h1] at h
  cases h

/-- 題名: 規則に合わないシードに依存する dbt の snapshot は、対応範囲外の理由を持つ

変数:
* `m` — 作成の状態のマニフェスト
* `inc` — 増分の状態のマニフェスト（あれば）
* `fr` — 全件更新のマニフェスト（あれば）
* `e` — `nodes` の要素。例: `ref('country_names')` を読む `snapshot`
* `s` — シードの要素。例: `post-hook` を持つ `country_names`
* `id` — その識別名。例: `seed.shop.country_names` -/
theorem snapshot_seed_unsupported (m : Json) (inc fr : Option Json) (e s : Json) (id : String)
    (hs : (id, s) ∈ entries m "nodes") (hk : isSeed s = true) (hp : problemsOfSeed s ≠ [])
    (hd : nameOf "alias" s ∈ depsOf (contextOf m) e) : (snapshotNode (contextOf m) inc fr e).unsupported ≠ [] := by
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ (badSeeds_lookup hs hk hp)
  refine snapshot_reason_kept (r := r) ?_
  unfold snapshotUnsupported
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_))))
  exact List.mem_flatMap.2 ⟨_, List.mem_eraseDups.2 hd, List.mem_append_right _ hr⟩

/-- 題名: 宣言を読めない snapshot は、対応範囲外の理由を持つ

`timestamp` と `check` のほかの方法、キーの無いもの、dbt が誤りとする設定の組み合わせ、知らない形の列の名前の設定などが当たる。

変数:
* `ctx` — ノードを読むときの文脈
* `inc` — 増分の状態のマニフェスト（あれば）
* `fr` — 全件更新のマニフェスト（あれば）
* `e` — `nodes` の要素。例: 方法が `my_strategy` の `snapshot` -/
theorem snapshot_unread_unsupported (ctx : Context) (inc fr : Option Json) (e : Json) (h : snapshotOf e = none) :
    (snapshotNode ctx inc fr e).unsupported ≠ [] := by
  cases hr : snapshotRead e with
  | ok u =>
    unfold snapshotOf at h
    rw [hr] at h
    cases h
  | error r =>
    refine snapshot_reason_kept (r := r) (List.mem_append_left _ ?_)
    unfold snapshotRefusal
    rw [hr]
    exact List.mem_singleton.2 rfl

/-- 題名: snapshot の設定に規則の知らないキーがあれば、どの版の dbt の成果物でも、その snapshot は対応範囲外の理由を持つ

変数:
* `ctx` — ノードを読むときの文脈
* `inc` — 増分の状態のマニフェスト（あれば）
* `fr` — 全件更新のマニフェスト（あれば）
* `e` — `nodes` の要素。例: 設定 `my_key` を持つ `snapshot`
* `k` — そのキー。例: `my_key`
* `v` — その値 -/
theorem snapshot_unclassified_key (ctx : Context) (inc fr : Option Json) (e : Json) (k : String) (v : Json)
    (hkv : (k, v) ∈ (configOf e).fields) (hk : findField snapshotFields k = none) :
    (snapshotNode ctx inc fr e).unsupported ≠ [] :=
  snapshot_reason_kept (List.mem_append_right _ (List.mem_append_left _
    (classify_unknown snapshotFields "config." (configOf e) k v hkv hk)))

/-- 題名: transaction が false のフックを持つ snapshot は、そのフックが空でも、対応範囲外の理由を持つ

dbt は、モデルと違って、このフックを実行し、その前に `commit;` を送る。開いたトランザクションは無いので、BigQuery はそれを拒む。フックが空でも送る。

変数:
* `ctx` — ノードを読むときの文脈
* `inc` — 増分の状態のマニフェスト（あれば）
* `fr` — 全件更新のマニフェスト（あれば）
* `e` — `nodes` の要素
* `key` — フックの種類。例: `post-hook`
* `h` — そのフック。例: `{"sql": "", "transaction": false}` -/
theorem snapshot_outside_hook (ctx : Context) (inc fr : Option Json) (e : Json) (key : String)
    (hkey : key ∈ ["pre-hook", "post-hook"]) (h : Json) (hh : h ∈ hooksOf key e) (hr : hookRuns h = false) :
    (snapshotNode ctx inc fr e).unsupported ≠ [] :=
  snapshot_reason_kept (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_flatMap.2 ⟨key, hkey, List.mem_map.2 ⟨h, List.mem_filter.2 ⟨hh, by simp [hr]⟩, rfl⟩⟩)))))

/-- 題名: どの snapshot についても、外で確認する事実は、必ず、その snapshot の名前を付けた警告になる

変数:
* `c` — 作成の状態のコンパイル結果
* `i` — 増分の状態のコンパイル結果（あれば）
* `f` — 全件更新のコンパイル結果（あれば）
* `m` — 作成の状態のマニフェスト
* `kv` — `nodes` の要素（識別名と値）。例: `orders_snapshot`
* `s` — 確認する事実の文
* `w` — その警告 -/
theorem snapshot_warned (c : Compiled) (i f : Option Compiled) (m : Json) (hm : c.manifest = some m)
    (kv : String × Json) (hkv : kv ∈ entries m "nodes") (hs : isSnapshot kv.2 = true) (s : String) (hx : s ∈ snapshotFacts) :
    ∃ w ∈ (read c i f).warnings, w.node = nameOf "alias" kv.2 ∧ w.confirm = s := by
  refine ⟨{ code := "snapshot_run", subject := nameOf "alias" kv.2, confirm := s, node := nameOf "alias" kv.2 }, ?_, rfl, rfl⟩
  refine List.mem_append_left _ ?_
  show _ ∈ warnings (c.manifest.getD (.obj [])) (f.bind (·.manifest)) c.runResults
  rw [hm]
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨kv, List.mem_filter.2 ⟨hkv, hs⟩, ?_⟩))))
  exact List.mem_append_right _ (List.mem_map.2 ⟨s, hx, rfl⟩)

/-- 題名: 規則の知らないキーを持つ dbt の一時的なモデルの SQL を埋め込む要素は、モデル、プログラムがテーブルを作るモデル、`snapshot` のどれでも、対応範囲外の理由を持つノードとして読み取られる

An ephemeral model builds nothing, so that its own node is in no closure; its reasons are therefore those of every node its SQL is put into, also
through other ephemeral models.

変数:
* `c` — 作成の状態のコンパイル結果。例: `--compiled` で指定したディレクトリの内容
* `i`、`f` — 増分の状態のもの、全件更新のもの（あれば）。例: 無し
* `m` — `c` のマニフェスト。例: `manifest.json` の値
* `kv` — `nodes` の、シードでない要素（識別名と値）。例: 一時的なモデルを `ref()` で読むモデル
* `b` — 一時的なモデルの要素（識別名と値）。例: キー `new_key` を持つもの
* `id` — `kv` の `depends_on.nodes` に書かれた識別名
* `n` — `kv` から読み取ったノード -/
theorem ephemeral_problem_unsupported (c : Compiled) (i f : Option Compiled) (m : Json) (hm : c.manifest = some m) {kv b : String × Json}
    (hkv : kv ∈ entries m "nodes") (hd : isSeed kv.2 = false) (hb : b ∈ entries m "nodes") (he : isEphemeral b.2 = true)
    (hp : problemsOfEphemeral b.2 ≠ []) {id : String} (hid : id ∈ dependsOn kv.2)
    (hx : ThroughEphemeral (contextOf m c.runResults).ephemeral id (idOf b.2)) :
    ∃ n ∈ (read c i f).extraction.content.nodes, n.name = nameOf "alias" kv.2 ∧ n.unsupported ≠ [] := by
  have hmem : (idOf b.2, problemsOfEphemeral b.2) ∈ (contextOf m c.runResults).badEphemerals :=
    List.mem_map.2 ⟨b, List.mem_filter.2 ⟨hb, by simpa [he] using hp⟩, rfl⟩
  obtain ⟨rs, hr, hrm⟩ := lookup_of_mem _ _ hmem
  obtain ⟨b', hb', heq⟩ := List.mem_map.1 hrm
  have hrs : rs ≠ [] := by
    have h1 := (List.mem_filter.1 hb').2
    have h3 : problemsOfEphemeral b'.2 = rs := congrArg Prod.snd heq
    intro h2
    simp [h3, h2] at h1
  obtain ⟨r, hrr⟩ := List.exists_mem_of_ne_nil _ hrs
  have hin := ephemeralProblems_covers hid hx hr hrr
  let inc := i.bind (·.manifest)
  let fr := f.bind (·.manifest)
  refine ⟨programAt (contextOf m c.runResults) inc fr kv.2 (entryNode (contextOf m c.runResults) inc fr kv.2), ?_, ?_, ?_⟩
  · show _ ∈ nodes (c.manifest.getD (.obj [])) (i.bind (·.manifest)) (f.bind (·.manifest)) c.runResults
    rw [hm]
    exact List.mem_append_left _ (List.mem_map.2 ⟨kv, List.mem_filter.2 ⟨hkv, by simp [hd]⟩, rfl⟩)
  · show (entryNode (contextOf m c.runResults) inc fr kv.2).name = _
    unfold entryNode snapshotNode modelNode
    split <;> try split
    all_goals rfl
  · cases hpt : isProgramTable kv.2 with
    | true =>
      exact List.ne_nil_of_mem (programAt_reasons _ _ _ _ _ hpt r (by unfold programReasons; exact List.mem_append_right _ hin))
    | false =>
      rw [programAt_other _ _ _ _ _ hpt]
      unfold entryNode
      split
      · refine snapshot_reason_kept (r := r) ?_
        unfold snapshotUnsupported
        simp only [List.mem_append, hin, true_or, or_true]
      · intro hnil
        simp only [RawNode.unsupported, List.append_eq_nil_iff] at hnil
        obtain ⟨⟨hkind, hdecl⟩, -⟩ := hnil
        have hs : supportedNodeKind (nodeKind inc fr kv.2) = true := by
          cases hsk : supportedNodeKind (nodeKind inc fr kv.2) with
          | true => rfl
          | false => simp [modelNode, hsk] at hkind
        simp only [modelNode, hs, ↓reduceIte, List.append_eq_nil_iff] at hdecl
        rw [hdecl.2.2.2] at hin
        cases hin

end Flowtract.Adapter.Dbt
