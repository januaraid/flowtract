import Flowtract.Report

/-!
# Flowtract.Cli — the input contract of the command line

The command line is the interface for people's scripts, for CI and for external AI. This
module fixes its **contract**, not its spelling: the operations, the options each
operation takes, which are required, how an input is rejected, and what the exit code
means. Concrete command and option names are data (`Operation.name`, `Opt.name`) and may
change without changing the contract.

* `parse` turns the raw input — an operation word and option/value pairs — into an
  `Invocation` or a `UsageError`. It never guesses: an unknown operation, an unknown
  option, an option given twice, a missing required option, a value that is not
  acceptable, and an option combination that is not allowed are all errors
  (`parse_ok_iff`). It is total and deterministic.
* The **target** is named exactly. A name that the compiled graph does not resolve to
  exactly one node is rejected (`resolveTarget`, `resolveTarget_unique`): no pattern, no
  "closest match".
* **Three axes, given explicitly**: the pipeline framework, the SQL dialect and the
  execution engine are three separate options (`framework`, `dialect`, `engine`). An
  operation about a pipeline needs all three (`verify_names_combination`). A combination
  that is not in the supported list ends the run as unsupported, and a combination that
  disagrees with the framework that produced a compiled artifact or with what the compiled
  configuration states ends it as unusable input; neither is processed on a guess
  (`combinationOutcome`, `combination_checked`, `framework_mismatch_rejected`).
* **Requirement verification** (`verify`) is about one pipeline: the current compiled
  artifacts, named with the options of `translate` (`compiled`, and for dbt
  `compiled-incremental` and `compiled-full-refresh`), and the current Lean specification
  in the Lean project `project` (`verify_names_artifacts`). `check` and `instruct` take
  the same options when they are about a pipeline (checking, proving, repairing a proof).
  Flowtract fetches no sources, chooses
  no commit and runs no compiler.
* The Lean specification may lie in the project itself or in another directory
  (`Invocation.requirementsRoot`); nothing requires either to be a Git repository.
* A requirement is **authored** without a pipeline: `instruct` for a new requirement
  takes the target, for an amendment also the directory of the specification (`taskOk`), for a
  repair the kind of product;
  naming a pipeline there is wrong use (`authoring_takes_no_pipeline`): what an existing
  pipeline does is examined by the external AI and people themselves, and is not the requirement.
  `check` without a pipeline checks a requirement draft structurally. The option
  `artifact` names the kind of product (`requirement` or `proof`); a proof is checked
  only with a pipeline (`selectionOk`). Flowtract takes no
  natural-language requirement text: how a requirement is arrived at is between people
  and the AI they use. Verification is a separate step.
* **Resource limits** are options with finite defaults defined here (`Limits`,
  `defaultLimits`, `Invocation.limits`; the defaults, 3600 seconds and 8192 megabytes, are
  provisional and are adjusted after measurements with real pipelines): a time limit and
  a memory limit for every operation that runs a checker. There is no configuration file and no value that means
  "unlimited" (`limits_positive`); a value that is not a positive number is a usage error
  (`limits_given`).
* Outside the build area `.flowtract`, an existing file is replaced only with the explicit option
  `overwrite` or, for a generated file nobody changed, by generating it again
  (`Effects.no_overwrite_unless_explicit`).
* There is no operation that approves, signs off or records a review, none that decides
  whether something may be released, and none that reaches a database: approval, release
  and access control belong to the systems an organization already uses.
* **No operation is refused for lack of an isolation mechanism.** Flowtract does not
  require a sandbox of the operating system, a container or a virtual machine in order to
  run. What it does itself is bounded (`Flowtract.Effects`); what Lean code supplied by
  the user does while Lean elaborates or runs it is not restricted by Flowtract, and
  preparing an isolated environment for code that is not trusted is up to the user or
  their organization. The self-description says so (`Description.notes`).
* `Outcome` is what an operation produces; `exitCode` maps it to the process exit code
  through its exit class (`ExitClass`):

  | code | class | when |
  |---|---|---|
  | 0 | success | a delivered answer; an acceptable product; a requirement verification in which every proposition is proved and the integrity of input and evidence is confirmed |
  | 1 | not established | the verification was decided without an inconsistency of the evidence, on usable input inside the supported range, and a proposition is not proved or has a counterexample, or the specification has no proposition at all; a product with problems |
  | 2 | usage | the invocation itself is wrong |
  | 3 | unusable input | artifacts missing, unreadable or inconsistent; evidence that does not belong to the run or that corresponds to no proposition of the specification |
  | 4 | unsupported | closure, function, configuration or environment outside the supported range |
  | 5 | failure | Flowtract's own processing failed (a checker crashed, an I/O error) or the execution environment lacks something the run needs (a required toolchain that is not installed); the run was interrupted by a resource limit; or an anomaly of the verification mechanism was found, reported with the conflicting evidence: the checkers accepted both a proof and a counterexample for the same proposition (the proof is one that passes the kernel check and the audit for the generated goal and uses only stated assumptions, with or without a satisfiability witness), or the checkers judged valid both a satisfiability witness for an assumption set and a proof of contradiction for a set contained in it — the same set or a strict subset, as sets of assumption identities (order and repetition ignored; each the set stated for a proposition or the set a proof uses; for the same or for different propositions; counted only when attached to a proof that passes the checks for the generated goal and uses only stated assumptions, so only sets within the stated assumptions; a contradiction of a set next to a witness of a strict subset of it is not an anomaly). A run that ends this way is a technical failure as a whole: no row of its report, "proved" included, is a result to rely on |

  When several apply, the order is fixed: a wrong invocation runs nothing (2); a failure
  of Flowtract's own processing or an interruption ends the run without a report (5); a
  run that reaches a report takes the class of the first failing condition of the report
  (`Report.exitClass`, `verifyConditions`), in the order: conflicting evidence (5); the
  usability of the input — specification, target, agreement with the specification read
  from the input, provenance of the evidence, evidence matching a proposition,
  implementation version — (3); the supported range — execution environment, dependency
  closure — (4); the statements fitting the target (3; after the support conditions,
  because the columns of the target are known only for a closure that translates); no
  proposition or a proposition not proved (1); and success (0) only if no condition
  fails. A conflict of the evidence is therefore reported as 5 whatever else is wrong
  with the request (`exit_verify_five_iff`). Under a configuration outside the supported
  range no proposition is proved and none has a confirmed counterexample, whatever
  evidence is presented (`requirementVerdict_unsupported`), so proofs and counterexamples
  submitted there cannot form a conflict (`hasAnomaly_precheck`): the run ends with 4 (decided, owner directive of
  2026-12-12, fifth). A required toolchain that is not installed is a problem of the
  execution environment: the run ends as `failed` (5), not as unusable input (decided,
  same directive).

  What a piece of evidence declares about its author's own search — a tool failure, a
  timeout, an unsupported construct (`Artifact.toolFailure`, `Artifact.timeout`,
  `Artifact.unsupported`) — is not a failure of Flowtract: the proposition is then not
  proved (1). A failure of Flowtract's own checkers is never expressed as evidence or as
  the result of a proposition; it is the outcome `failed` or `interrupted` (5). That the
  product maps its own failures this way is an obligation on the product, not a theorem.

  The classes have pairwise different codes (`ExitClass.code_inj`); 0 means success and
  nothing else (`exit_zero_iff`); 5 means a failed or interrupted run, which carries no
  report, or a report whose first failing condition — the first of all conditions — is
  the consistency of the evidence
  (`exit_five_iff`) — never a success, never "not proved", never a counterexample. A
  specification without a proposition is never a success: it ends with 1
  (`exit_verify_one_iff`). The exit code does not depend on the output format
  (`exit_format_independent`): human-readable and machine-readable output are two
  renderings of the same outcome. The detailed reasons are in the report. What a calling
  system accepts is its own decision; Flowtract reports and decides no release.

Rendering — the text and the JSON — is not defined here; it is an implementation
obligation that both are functions of the `Outcome`.
-/

namespace Flowtract.Cli

open Flowtract

/-! ## Operations and options -/

inductive Framework where
  | dataform
  | dbt
  deriving DecidableEq, Repr

inductive Format where
  /-- Text for people. -/
  | human
  /-- Machine-readable (JSON). -/
  | json
  /-- Lean source text. Only the operation `translate` has it (`Operation.formats`): the
  translated model as declarations of a Lean module.

  意味: Lean のソース。操作 `translate` だけが持つ形式で、変換した形式モデルを Lean のモジュールの
  宣言として書き出す。 -/
  | lean
  deriving DecidableEq, Repr

/-- The kinds of work an external AI does with Flowtract (see `Flowtract.Assist`). -/
inductive Task where
  /-- Write a new requirement in Lean: propositions and assumptions. -/
  | formalize
  /-- Add to, change or retire parts of an existing requirement.

  意味: 外部の AI が行う作業の種類の一つ「要件の改訂」。既にある要件に、追加、変更、廃止を行う。

  例: テーブル `sales_daily` の現在の要件に、新しい条件を一つ書き足す作業。 -/
  | amend
  /-- Produce a proof of a proposition of the specification. -/
  | prove
  /-- Check a product and correct it from the reported errors. -/
  | repair
  deriving DecidableEq, Repr

/-- 意味: コマンドラインで選べる操作（サブコマンド）の種類。説明、作業指示、検査、要件検証、
コンパイル済み成果物の読み取り、コンパイル済み SQL の形式モデルへの変換、カタログ生成、カタログの
組み立て、適用可能性の診断など。

例: `flowtract verify ...` と打ったときの操作は「要件検証」。 -/
inductive Operation where
  /-- Describe the command line itself: operations, options, exit codes, default limits. -/
  | describe
  /-- Give the work package of a task: instruction, inputs, definitions, schema,
  destination, check. -/
  | instruct
  /-- Check a product without deciding a verification: a requirement draft structurally
  (no pipeline and no proof is needed), or proof evidence against the generated goals of a
  selected pipeline. -/
  | check
  /-- Decide the requirement verification and report. -/
  | verify
  /-- Read the official compiled artifacts of a Dataform or dbt project and report what
  was read: the nodes with their compiled SQL, kinds, declared dependencies and update
  declarations, a dependency order, what is outside the supported range, and what makes
  the artifacts unusable. It analyses no SQL, generates no proof goal and verifies
  nothing; its answer is never a verification result.

  意味: Dataform または dbt の公式のコンパイル済み成果物を読み取り、読み取った内容を報告する操作。
  ノードとそのコンパイル済み SQL・種別・宣言された依存・更新の宣言、依存の順、対応範囲の外に
  あるもの、成果物が使えない理由を答える。SQL の解析、証明目標の生成、検証はしない。その答えは
  検証結果ではない。 -/
  | read
  /-- Translate the compiled SQL of one target and of its dependency closure into the
  formal model (`Flowtract.Translate`): the reading of `read`, the declared schemas of the
  external input tables from the Lean project, the analysis of every query by the pinned
  analyzer, and the conversion of the analyzer's answer into `Flowtract.GoogleSql.Core.Closure`. It
  generates no proof goal and verifies nothing; its answer is never a verification result.

  意味: 対象とその依存閉包のコンパイル済み SQL を、形式モデルに変換する操作。`read` と同じ読み取り、
  Lean のプロジェクトにある外部入力テーブルのスキーマ宣言、固定した解析器による各クエリの解析、
  解析器の答えから形式モデルの問い合わせへの変換を行う。証明目標の生成も検証もしない。その答えは
  検証結果ではない。 -/
  | translate
  /-- Assess how far a project, or one target with its dependency closure, lies within the
  supported range (`Flowtract.Assess`), before any requirement or proof exists: what the
  nodes use, every obstacle that can be found independently, what information is missing. The
  verdict "within the range" is the conversion of `translate`. It verifies nothing.

  意味: プロジェクトの全体、または対象 1 つとその依存閉包が、どこまで対応範囲にあるかを診断する操作
  （適用可能性診断）。要件も証明も要らない。ノードが使っている機能、独立に見つけられる妨げのすべて、
  不足している情報を答える。「範囲内」という判定は、`translate` の変換そのものの結果である。検証は
  しない。 -/
  | assess
  /-- Generate the catalog data of the requirements of one project (`Flowtract.Catalog`).
  Needs no proof and no AI. -/
  | docs
  /-- Assemble generated catalog data of one or more projects into one self-contained
  file that is read in a browser. Reads only generated catalog data; processes no Lean
  source and publishes nothing. -/
  | docsSite
  /-- Prepare a new Lean project for Flowtract in the output directory: `flowtract.toml`,
  `lakefile.toml`, `lean-toolchain`, `.gitignore` and empty modules of the requirement systems,
  the declared schemas and the evidence (`Flowtract.Setup.initFiles`). It writes nothing when one
  of these files exists already. It also places the compiled modules of the formal package that the release carries
  (`Flowtract.Setup.initPlace`). It reads nothing else, starts only the program that runs these definitions
  (`flowtract-translate`) and fetches nothing.

  意味: 出力先に、Flowtract のための新しい Lean プロジェクトを用意する操作。書くファイルの一つでも
  既にあれば、何も書かない。リリースに入っている形式パッケージのコンパイル済みのモジュールも置く。
  ほかに読むものも、取得するものも無い。起動するのは、この定義を実行するプログラム（`flowtract-translate`）だけである。 -/
  | init
  /-- Report how the Lean project of a release of Flowtract is brought to the release of this
  executable: the revision of the formal package in `lakefile.toml`, the `lean-toolchain`, and
  the steps of migration of the specification. Only with `--apply yes` it changes, in the project,
  exactly the line of the revision (and the line `subDir` of the earlier form) of the requirement of
  the formal package and the file `lean-toolchain`, and places the compiled modules of the formal package that the release
  carries (`Flowtract.Setup.upgradePlace`), and nothing else (`Flowtract.Setup.upgradeAnswer`).

  意味: プロジェクトを、この実行ファイルのリリースに合わせる方法を報告する操作。`--apply yes` のときだけ、
  形式パッケージの要求の `rev` の行（以前の形の `subDir` の行）と `lean-toolchain` を書き換え、リリースに入っている形式パッケージの
  コンパイル済みのモジュールを置き、ほかは変えない。 -/
  | upgrade
  /-- Make the Lean toolchain of this release available on the computer (`Flowtract.Provision`), once,
  after Flowtract was unpacked. The only operation that is there to fetch something: it starts `elan` or
  `curl` for one archive named in this specification. It writes into Flowtract's own directory for the
  user, or lets elan write this one toolchain; it reads and changes no project.

  意味: このリリースが使う Lean のツールチェーンを、計算機に用意する操作。導入の後に 1 回行う。何かを取得する
  ための操作は、これだけである。使えるものが既にあれば、何もしない。プロジェクトは読まず、変えない。 -/
  | setup
  deriving DecidableEq, Repr

def Operation.all : List Operation :=
  [.describe, .instruct, .check, .verify, .read, .translate, .assess, .docs, .docsSite, .init, .upgrade, .setup]

theorem Operation.mem_all (o : Operation) : o ∈ Operation.all := by
  cases o <;> simp [Operation.all]

/-- 意味: 操作をコマンドラインで指定するときの語（綴り）。

例: 「要件検証」の語は `verify`、「カタログの組み立て」の語は `docs-site`。 -/
def Operation.name : Operation → String
  | .describe => "describe"
  | .instruct => "instruct"
  | .check => "check"
  | .verify => "verify"
  | .read => "read"
  | .translate => "translate"
  | .assess => "assess"
  | .docs => "docs"
  | .docsSite => "docs-site"
  | .init => "init"
  | .upgrade => "upgrade"
  | .setup => "setup"

/-- 意味: コマンドラインで指定できるオプションの種類（フレームワーク、方言、実行エンジン、
プロジェクト、仕様のディレクトリ、対象、出力先、資源の上限など）。

例: `--target sales_daily` と書いたときのオプションは「対象」。 -/
inductive Opt where
  /-- The pipeline framework whose official compiled artifact is read.

  意味: パイプラインの枠組み（どの公式 CLI のコンパイル済み成果物を読むか）を指定するオプション。
  例: `--framework dbt`。 -/
  | framework
  /-- The SQL dialect of the compiled SQL.

  意味: コンパイル済み SQL の方言を指定するオプション。例: `--dialect googlesql`。 -/
  | dialect
  /-- The execution engine that runs the compiled SQL.

  意味: コンパイル済み SQL を実行するエンジンを指定するオプション。例: `--engine bigquery`。 -/
  | engine
  /-- Directory of the Lean project of the user: the directory with `flowtract.toml`, the
  declared schemas of the external input tables, the requirement systems and the proofs
  (the same meaning for `translate`, `verify`, `check` and `instruct`; for `docs` the
  project whose catalog is generated). The compiled artifacts of Dataform / dbt are named
  separately (`compiled`).

  意味: 利用者の Lean プロジェクトのディレクトリを指定するオプション。`flowtract.toml`、外部入力
  テーブルのスキーマの宣言、要件体系、証明があるディレクトリ（`translate`、`verify`、`check`、
  `instruct` で同じ意味）。Dataform / dbt のコンパイル済み成果物は、別のオプション（`compiled`）で
  指定する。例: `--project flowtract`。 -/
  | project
  /-- The compiled artifact the operation reads (`read`, `translate`, `verify`, and
  `check` and `instruct` when they are about a pipeline). Dataform: the file that holds the
  output of `dataform compile --json`. dbt: the directory `dbt compile` wrote (`target`),
  compiled in the state in which the tables are created (first run or full refresh).

  意味: 操作（`read`、`translate`、`verify`、パイプラインを指定した `check` と `instruct`）が読む
  コンパイル済み成果物を指定するオプション。Dataform では
  `dataform compile --json` の出力を収めたファイル、dbt では `dbt compile` が書いたディレクトリ
  （`target`）で、テーブルを作る状態（初回の作成または全件更新）でコンパイルしたもの。
  例: `--compiled target-creation`。 -/
  | compiled
  /-- dbt only: the directory `dbt compile` wrote in the state in which the incremental
  tables already exist, from which the compiled incremental queries are read. That the two
  directories were compiled in these two states is the caller's statement; Flowtract
  checks that the two agree in everything else. Not an option for Dataform, whose single
  artifact holds both queries.

  意味: dbt だけのオプション。増分更新のテーブルが既にある状態で `dbt compile` が書いたディレクトリ
  を指定し、そこからコンパイル済みの増分クエリを読む。2 つのディレクトリがそれぞれの状態で
  コンパイルされたことは、呼び出し側の申告である（Flowtract は、それ以外の点で 2 つが一致する
  ことを確かめる）。Dataform では指定できない（一つの成果物が両方のクエリを持つ）。
  例: `--compiled-incremental target-incremental`。 -/
  | compiledIncremental
  /-- dbt only: the directory `dbt compile --full-refresh` wrote, from which the queries of
  the explicit full refresh are read. dbt renders a model once more under the full-refresh
  flag, so the query of an explicit full refresh can differ from the one of the first
  creation and from the incremental one. Needed for every incremental model whose full
  refresh the project allows; without it such a model is not read as an incremental node,
  and a target whose closure contains it is unusable input (exit code 3: a required
  compile result is missing). That the directory was compiled with the flag is checked from what the artifacts
  record (`run_results.json`, `args.full_refresh`). Not an option for Dataform, which
  rebuilds with the creation query of the one artifact.

  意味: dbt だけのオプション。`dbt compile --full-refresh` が書いたディレクトリを指定し、そこから
  明示的な全件更新のクエリを読む。dbt は全件更新の指定のもとでモデルをもう一度展開するので、
  明示的な全件更新のクエリは、初回の作成のクエリとも増分クエリとも違うことがある。全件更新が
  許されている増分更新のモデルには、これが要る（無ければ、そのモデルは増分更新のノードとして
  読み取られず、それを依存閉包に含む対象は「入力が使えない」、終了コード 3 になる）。
  このディレクトリが全件更新の指定のもとでコンパイルされたことは、成果物が記録している範囲で
  確かめる（`run_results.json` の `args.full_refresh`）。Dataform では指定できない（全件更新は、
  一つの成果物の作成のクエリを使う）。
  例: `--compiled-full-refresh target-full-refresh`。 -/
  | compiledFullRefresh
  /-- Directory of the Lean specification; the project itself if absent. -/
  | requirements
  | target
  | task
  /-- The kind of product to check or to repair: `requirement` (a requirement system of
  the project) or `proof` (the evidence of the project; needs a pipeline). The product
  itself is read from the Lean project (`project`); the option names no file.

  意味: 検査する（または直す）成果物の種類を指定するオプション。`requirement`（プロジェクトの
  要件体系）か `proof`（プロジェクトの証拠。パイプラインの指定が要る）。成果物そのものは Lean
  プロジェクト（`project`）から読む。ファイルを指定するオプションではない。
  例: `--artifact requirement`。 -/
  | artifact
  | format
  /-- Directory of the requirement artifacts to compare with (difference view). -/
  | baseline
  /-- Directory with saved verification results to show in the catalog (`docs` only): the
  files `verify` wrote with `saveResult`. They are shown together with what they are
  about; they are never an input of a verification.

  意味: カタログに示す、保存した検証結果のディレクトリを指定するオプション（`docs` だけ）。`verify` が
  `saveResult` の指定で書いたファイルを読む。新しい検証の入力にはならない。
  例: `--results flowtract-results`。 -/
  | results
  /-- Directory whose subdirectories are the generated catalog data to assemble, one per
  project. Each of them must be catalog data; nothing else is looked for. -/
  | catalogs
  /-- Directory the operation may write to. It must not be one of the directories the
  operation reads.

  意味: 操作が書き込んでよい出力ディレクトリを指定するオプション。その操作が読む
  ディレクトリと同じであってはならない。

  例: `--out out/report`。 -/
  | out
  /-- Directory into which `verify` writes its result as a document for review
  (`Flowtract.Verify.Saved`), in addition to the report. Without this option nothing is
  saved. It must not be one of the directories the operation reads, and the shell refuses
  it inside the Lean project or inside a package the project requires by a local path, so
  that a saved result is never among the sources a later run copies. The document contains
  the compiled SQL and can be confidential; what is done with it is the user's decision.

  意味: `verify` が、検証の結果を、レビューのための文書（`Flowtract.Verify.Saved`）として書き込む
  ディレクトリを指定するオプション。指定しなければ、何も保存しない。文書はコンパイル済みの SQL を含み、
  機密の情報を含みうる。リポジトリに入れるか、共有・公開するかは、利用者が決める。Lean プロジェクトの
  中や、ローカルのパスで指定したパッケージの中は、保存先にできない（次の実行が写すソースに入らないように）。
  例: `--save-result flowtract-results`（Lean プロジェクト `flowtract` の隣）。 -/
  | saveResult
  /-- Explicit permission to replace files that already exist in the output directory.
  Its only value is `yes`. -/
  | overwrite
  /-- The time limit of the run, in seconds: a positive number.

  意味: 実行の時間の上限（秒）を指定するオプション。値は正の整数。例: `--time-limit 600`。 -/
  | timeLimit
  /-- The memory limit of the run, in megabytes: a positive number.

  意味: 実行のメモリの上限（メガバイト）を指定するオプション。値は正の整数。
  例: `--memory-limit 4096`。 -/
  | memoryLimit
  /-- The root of the Lean modules `init` writes: a Lean name of one component that begins with
  an upper-case letter.

  意味: `init` が書く Lean のモジュールの根の名前。例: `--name Sales`。 -/
  | moduleName
  /-- The permission of `upgrade` to change the project. Its only value is `yes`.

  意味: `upgrade` にプロジェクトの変更を許すオプション。値は `yes` だけ。 -/
  | apply
  /-- A file with metadata of tables, obtained from BigQuery before (`assess` only): table
  resources, or rows of `INFORMATION_SCHEMA.COLUMNS`, as JSON (`Flowtract.Assess.Metadata`).

  意味: 前もって BigQuery から取り出しておいた、テーブルのメタデータの JSON ファイルを指定する
  オプション（`assess` だけ）。診断は、ここに書かれた列を、Lean の宣言が無い入力テーブルの列として
  使う。例: `--metadata columns.json`。 -/
  | metadata
  /-- Print the summary of an assessment instead of the assessment (`assess` only): `counts`
  or `presence`. The summary is built from a closed vocabulary only
  (`Flowtract.Assess.Summary`).

  意味: 診断の代わりに、その集計を出すオプション（`assess` だけ）。`counts` は件数つき、`presence` は
  機能の有無だけ。集計は、決まった語彙だけから作る。例: `--summary presence`。 -/
  | summary
  /-- Only show what `setup` would do (`setup` only). Its only value is `yes`.

  意味: `setup` が何をするかを示すだけで、何も取得せず、何も書かないようにするオプション。値は `yes` だけ。 -/
  | plan
  /-- An archive of the toolchain that was fetched before (`setup` only): it is compared with the
  SHA-256 this release names, and used instead of fetching one.

  意味: 前もって取得しておいた、ツールチェーンの書庫のファイルを指定するオプション（`setup` だけ）。
  例: `--archive lean-4.36.0-linux.tar.zst`。 -/
  | archive
  deriving DecidableEq, Repr

def Opt.all : List Opt :=
  [.framework, .dialect, .engine, .project, .compiled, .compiledIncremental,
   .compiledFullRefresh, .requirements,
   .target, .task,
   .artifact, .format, .baseline, .results, .catalogs, .out, .saveResult, .overwrite,
   .timeLimit, .memoryLimit, .moduleName, .apply, .metadata, .summary, .plan, .archive]

theorem Opt.mem_all (o : Opt) : o ∈ Opt.all := by
  cases o <;> simp [Opt.all]

/-- 意味: オプションをコマンドラインで指定するときの名前（綴り）。

例: 「出力ディレクトリ」のオプションの名前は `out`、「時間の上限」は `time-limit`。 -/
def Opt.name : Opt → String
  | .framework => "framework"
  | .dialect => "dialect"
  | .engine => "engine"
  | .project => "project"
  | .compiled => "compiled"
  | .compiledIncremental => "compiled-incremental"
  | .compiledFullRefresh => "compiled-full-refresh"
  | .requirements => "requirements"
  | .target => "target"
  | .task => "task"
  | .artifact => "artifact"
  | .format => "format"
  | .baseline => "baseline"
  | .results => "results"
  | .catalogs => "catalogs"
  | .out => "out"
  | .saveResult => "save-result"
  | .overwrite => "overwrite"
  | .timeLimit => "time-limit"
  | .memoryLimit => "memory-limit"
  | .moduleName => "name"
  | .apply => "apply"
  | .metadata => "metadata"
  | .summary => "summary"
  | .plan => "plan"
  | .archive => "archive"

theorem Operation.name_inj (a b : Operation) (h : a.name = b.name) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem Opt.name_inj (a b : Opt) (h : a.name = b.name) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The three axes of the processing: framework, SQL dialect, execution engine.

意味: 処理の種類を決める三つの軸（パイプラインの枠組み、SQL の方言、実行エンジン）を指定する
オプション。三つは別々の軸で、どれも明示して与える。 -/
def axisOpts : List Opt := [.framework, .dialect, .engine]

/-- The options an operation needs to say which pipeline it is about.

意味: 一つのパイプラインを指すのに要るオプション。三つの軸、プロジェクトのディレクトリ、対象。 -/
def pipelineOpts : List Opt := axisOpts ++ [.project, .compiled, .target]

/-- The options that set the resource limits. -/
def limitOpts : List Opt := [.timeLimit, .memoryLimit]

/-- Options that must be given. -/
def Operation.required : Operation → List Opt
  | .describe => []
  | .instruct => [.task]
  | .check => [.artifact, .project]
  | .verify => pipelineOpts
  | .read => axisOpts ++ [.compiled]
  | .translate => axisOpts ++ [.project, .compiled, .target]
  | .assess => axisOpts ++ [.compiled]
  | .docs => [.requirements, .out]
  | .docsSite => [.catalogs, .out]
  | .init => [.out]
  | .upgrade => [.project]
  | .setup => []

/-- Options that may be given in addition. -/
def Operation.optional : Operation → List Opt
  | .describe => [.format] ++ limitOpts
  | .instruct =>
    axisOpts ++ [.project, .compiled, .compiledIncremental, .compiledFullRefresh, .target,
      .requirements, .artifact, .format, .out, .overwrite] ++ limitOpts
  | .check =>
    axisOpts ++ [.compiled, .compiledIncremental, .compiledFullRefresh, .target, .requirements,
      .format] ++ limitOpts
  | .verify =>
    [.compiledIncremental, .compiledFullRefresh, .requirements, .format, .out, .saveResult,
      .overwrite] ++ limitOpts
  | .read => [.compiledIncremental, .compiledFullRefresh, .target, .format] ++ limitOpts
  | .translate =>
    [.compiledIncremental, .compiledFullRefresh, .format, .out, .overwrite] ++ limitOpts
  | .assess =>
    [.compiledIncremental, .compiledFullRefresh, .target, .project, .metadata, .summary, .format] ++
      limitOpts
  | .docs =>
    [.framework, .baseline, .results, .dialect, .engine, .compiled,
      .compiledIncremental, .compiledFullRefresh, .overwrite] ++ limitOpts
  | .docsSite => [.overwrite]
  | .init => [.moduleName, .format] ++ limitOpts
  | .upgrade => [.apply, .format] ++ limitOpts
  | .setup => [.plan, .archive, .timeLimit, .memoryLimit, .format]

def Operation.allowed (o : Operation) : List Opt := o.required ++ o.optional

/-! ## Parsing -/

/-- The raw input: the operation word and the option/value pairs, as given.

意味: コマンドラインに打たれたままの入力。操作を表す語と、オプション名と値の組の並び。まだ
何も確かめていない。

例: 操作の語 `verify` と、`(target, sales_daily)`、`(project, .)` などの組の並び。 -/
structure Raw where
  /-- 意味: 入力された操作の語（そのままの文字列）。例: `verify`。 -/
  operation : String
  /-- 意味: 入力されたオプション名と値の組の並び（そのままの文字列、入力された順）。
  例: `(target, sales_daily)`、`(project, .)`。 -/
  options : List (String × String)
  deriving DecidableEq, Repr

/-- 意味: コマンドの呼び出し方そのものの誤りの種類。知らない操作、知らないオプション、その
操作では使えないオプション、同じオプションの重複、必須オプションの不足、受け付けない値、
パイプラインの指定が中途半端、のいずれか。

例: `--target` を二度書いた呼び出しは「オプションの重複」。 -/
inductive UsageError where
  | unknownOperation (word : String)
  | unknownOption (name : String)
  /-- The option exists but is not an option of this operation. -/
  | notApplicable (opt : Opt)
  | duplicateOption (opt : Opt)
  | missingOption (opt : Opt)
  | invalidValue (opt : Opt) (value : String)
  /-- `instruct` and `check` name one pipeline completely or none; and `instruct` is given
  what its task needs, and no pipeline where its task takes none. -/
  | incompleteSelection
  deriving DecidableEq, Repr

def findOperation (word : String) : Option Operation := Operation.all.find? (·.name == word)

def findOpt (name : String) : Option Opt := Opt.all.find? (·.name == name)

theorem findOperation_name (o : Operation) : findOperation o.name = some o := by
  cases o <;> decide

theorem findOpt_name (o : Opt) : findOpt o.name = some o := by
  cases o <;> decide

theorem findOperation_some {w : String} {o : Operation} (h : findOperation w = some o) :
    o.name = w := by
  have := List.find?_some h
  simpa using this

theorem findOpt_some {n : String} {o : Opt} (h : findOpt n = some o) : o.name = n := by
  have := List.find?_some h
  simpa using this

/-- Option names resolved to options; the first unknown name is the error. -/
def resolveOpts : List (String × String) → Except UsageError (List (Opt × String))
  | [] => .ok []
  | (n, v) :: rest =>
    match findOpt n with
    | none => .error (.unknownOption n)
    | some o =>
      match resolveOpts rest with
      | .ok xs => .ok ((o, v) :: xs)
      | .error e => .error e

def parseFramework (v : String) : Option Framework :=
  if v = "dataform" then some .dataform else if v = "dbt" then some .dbt else none

def parseFormat (v : String) : Option Format :=
  if v = "human" then some .human else if v = "json" then some .json
  else if v = "lean" then some .lean else none

/-- The output formats an operation has. `translate` answers a machine-readable document
or Lean source and has no text for people; every other operation has the two forms
`human` and `json`.

意味: 操作ごとの、選べる出力の形式。`translate` は機械可読（JSON）か Lean のソース。それ以外の
操作は、人が読む形式か機械可読（JSON）。

例: `read --format lean` は受け付けない。`translate --format human` も受け付けない。 -/
def Operation.formats : Operation → List Format
  | .translate => [.json, .lean]
  | _ => [.human, .json]

/-- The format an operation uses when none is given: the first of its formats. -/
def Operation.defaultFormat : Operation → Format
  | .translate => .json
  | _ => .human

/-- The value of `--format` names a format the operation has. A value that names no
format at all is not judged here (`valueOk` rejects it). -/
def formatOk (op : Operation) (o : Opt) (v : String) : Bool :=
  o != .format ||
    match parseFormat v with
    | some f => op.formats.contains f
    | none => true

/-- The kinds of product the option `artifact` names.

意味: オプション `artifact` が指定する成果物の種類。要件（要件体系）か、証明（証拠）。 -/
inductive ArtifactKind where
  | requirement
  | proof
  deriving DecidableEq, Repr

def parseArtifact (v : String) : Option ArtifactKind :=
  if v = "requirement" then some .requirement else if v = "proof" then some .proof else none

def parseTask (v : String) : Option Task :=
  if v = "formalize" then some .formalize
  else if v = "amend" then some .amend
  else if v = "prove" then some .prove
  else if v = "repair" then some .repair
  else none

/-- The two forms of the summary of an assessment.

意味: 診断の集計の 2 つの形。件数つき（`counts`）と、機能の有無だけ（`presence`）。 -/
inductive SummaryForm where
  | counts
  | presence
  deriving DecidableEq, Repr

def parseSummary (v : String) : Option SummaryForm :=
  if v = "counts" then some .counts else if v = "presence" then some .presence else none

/-- A decimal number, digit by digit; anything that is not a digit gives no number.

意味: 文字列を十進の自然数として読む。数字でない文字が一つでもあれば、読めない（結果なし）。

例: `600` は 600。`10m` や `-1` は読めない。 -/
def parseNat (v : String) : Option Nat :=
  v.toList.foldl
    (fun acc ch => acc.bind fun n => if ch.isDigit then some (n * 10 + (ch.toNat - 48)) else none)
    (some 0)

/-- The value of a limit option: a positive decimal number. Zero is not a limit, and no
value means "unlimited".

意味: 資源の上限のオプションの値を読む。正の十進の整数だけを受け付ける。0 は受け付けず、
「無制限」を表す値は無い。

例: `600` は 600。`0`、`unlimited`、空の文字列は読めない。 -/
def parseLimit (v : String) : Option Nat :=
  (parseNat v).bind fun n => if n = 0 then none else some n

/-- A root name of Lean modules that `init` may write: one component, an upper-case ASCII letter
followed by ASCII letters and digits (so it is also a plain file name), and not a name Windows
reserves for a device (`CON`, `PRN`, `AUX`, `NUL`, `COM1`–`COM9`, `LPT1`–`LPT9`, in any letter case),
which cannot be the name of a file or directory there.

意味: `init` が書くモジュールの根の名前として受け付けるもの。英大文字で始まり、英字と数字だけからなり、
Windows が装置に予約した名前（大文字と小文字を区別しない）ではない。 -/
def moduleNameOk (v : String) : Bool :=
  let reserved := ["CON", "PRN", "AUX", "NUL"] ++
    ((List.range 9).map fun k => "COM" ++ toString (k + 1)) ++ ((List.range 9).map fun k => "LPT" ++ toString (k + 1))
  !reserved.contains v.toUpper &&
  match v.toList with
  | c :: rest => c.isUpper && c.toNat < 128 && rest.all fun d => d.isAlphanum && d.toNat < 128
  | [] => false

/-- Values of options with a fixed set of values must be one of them, a limit must be a
positive number, and an empty value is never accepted. The values of the three axes are
names: whether the named combination is supported is not a question of usage but an
outcome of its own (`combinationOutcome`). -/
def valueOk (o : Opt) (v : String) : Bool :=
  v != "" &&
    match o with
    | .format => (parseFormat v).isSome
    | .task => (parseTask v).isSome
    | .artifact => (parseArtifact v).isSome
    | .summary => (parseSummary v).isSome
    | .overwrite | .apply | .plan => v == "yes"
    | .moduleName => moduleNameOk v
    | .timeLimit | .memoryLimit => (parseLimit v).isSome
    | _ => true

/-- What the options of an invocation select.

意味: 呼び出しのオプションが何を指しているか。何も指していないか、一つのパイプラインを指して
いるか。

例: 三つの軸、`project`、`target` をすべて指定した呼び出しは「一つのパイプライン」。 -/
inductive Selection where
  /-- 意味: パイプラインを指していない（要件の下書きだけを扱う）。 -/
  | none
  /-- 意味: 一つのパイプラインを、要るオプションをすべて指定して指している。 -/
  | pipeline
  deriving DecidableEq, Repr

/-- What the given options select: nothing, or one pipeline (all of `pipelineOpts`).
Anything in between selects nothing validly.

意味: 指定されたオプションの集まりが何を指しているかを決める。軸もプロジェクトも一つも指定して
いなければ「なし」、一つのパイプラインに要るものがすべてあれば「パイプライン」。それ以外
（中途半端な指定）は決められない。

例: `framework` だけを指定し `project` を指定しない集まりは、決められない。 -/
def selectionOf (gs : List Opt) : Option Selection :=
  if (axisOpts ++ [Opt.compiled, Opt.compiledIncremental, Opt.compiledFullRefresh]).all
      (!gs.contains ·) then some .none
  else if pipelineOpts.all gs.contains then some .pipeline
  else none

/-- What a task needs to be told. A **new** requirement is written for a target: no
pipeline, no verification request. **Amending** needs, in addition, where the current
specification is: the directory that holds it, or the Lean project whose requirement systems it
is. Neither takes a pipeline, and neither does repairing a requirement (`selectionOk`, `authoring_takes_no_pipeline`): an external AI that wants to know
what a pipeline does now reads its source and its compiled artifacts itself. Proving is about one pipeline. Repairing is about one product; a proof is repaired against
the goals of one pipeline, as it is checked (`selectionOk`). -/
def taskOk (t : Task) (gs : List Opt) (sel : Selection) : Bool :=
  match t with
  | .formalize => gs.contains .target && sel == .none
  | .amend =>
    gs.contains .target && (gs.contains .requirements || gs.contains .project) && sel == .none
  | .prove => sel != .none
  | .repair => gs.contains .artifact

/-- The task an option list names, if it names a valid one. -/
def taskOf (opts : List (Opt × String)) : Option Task :=
  (opts.find? fun x => x.1 == .task).bind fun x => parseTask x.2

/-- The kind of product an option list names, if it names a valid one. -/
def artifactOf (opts : List (Opt × String)) : Option ArtifactKind :=
  (opts.find? fun x => x.1 == .artifact).bind fun x => parseArtifact x.2

/-- **What `docs` needs to compare saved results with compiled artifacts**: the artifacts
are named with the three axes and with saved results, or not at all.

意味: `docs` にコンパイル済み成果物を渡すのは、保存した検証結果と比べるためだけなので、成果物、
フレームワーク、方言、実行エンジンのどれかを指定するときは、三つの軸、`compiled`、`results` がすべて要る。

例: `--compiled` だけを指定し `--results` を指定しない `docs` は、受け付けない。`--results` と `--framework`
だけを指定する `docs` も、受け付けない。 -/
def docsSelectionOk (gs : List Opt) : Bool :=
  [Opt.framework, .dialect, .engine, .compiled, .compiledIncremental, .compiledFullRefresh].all
      (!gs.contains ·) ||
    (axisOpts ++ [Opt.compiled, .results]).all gs.contains

/-- `instruct` and `check` select a pipeline completely or none; `instruct` is given what
its task needs. `docs` names compiled artifacts completely or not at all
(`docsSelectionOk`). `check` without a selection checks a requirement draft; checking a proof
needs a pipeline, because a proof is checked against the goal generated from the compiled
artifacts. -/
def selectionOk (op : Operation) (opts : List (Opt × String)) : Bool :=
  let gs := opts.map (·.1)
  match op with
  | .instruct =>
    match selectionOf gs with
    | none => false
    | some sel =>
      match taskOf opts with
      | some t => taskOk t gs sel && (t != .repair || (artifactOf opts).all fun k => (k == .proof) == (sel == .pipeline))
      | none => true
  | .check =>
    match selectionOf gs with
    | none => false
    | some sel => artifactOf opts != some .proof || sel == .pipeline
  | .docs => docsSelectionOk gs
  | _ => true

/-- The violations of the contract, in a fixed order. -/
def violations (op : Operation) (opts : List (Opt × String)) : List UsageError :=
  let gs := opts.map (·.1)
  (gs.filter (!op.allowed.contains ·)).map .notApplicable ++
  (Opt.all.filter (fun o => decide (1 < gs.count o))).map .duplicateOption ++
  (op.required.filter (!gs.contains ·)).map .missingOption ++
  (opts.filter (fun x => !valueOk x.1 x.2)).map (fun x => .invalidValue x.1 x.2) ++
  (opts.filter (fun x => !formatOk op x.1 x.2)).map (fun x => .invalidValue x.1 x.2) ++
  (if selectionOk op opts then [] else [.incompleteSelection])

/-- A checked invocation.

意味: 確認を通ったコマンドの呼び出し。どの操作かと、指定されたオプションとその値の並び。

例: 操作「要件検証」に、対象 `sales_daily`、プロジェクトのディレクトリなどを指定した呼び出し。 -/
structure Invocation where
  /-- 意味: この呼び出しが選んだ操作。例: 「要件検証」。 -/
  operation : Operation
  /-- 意味: この呼び出しで指定されたオプションと値の組の並び。例: （対象, `sales_daily`）、
  （プロジェクト, `.`）。 -/
  options : List (Opt × String)
  deriving DecidableEq, Repr

/-- 意味: 打たれたままの入力を確かめて、コマンドの呼び出しにするか、呼び出し方の誤りを返す。
知らない操作の語、知らないオプション名、契約違反（重複、不足、受け付けない値など）は誤りと
して返し、推測で補うことはしない。

例: 操作の語 `verify` と必要なオプションがそろった入力は「要件検証」の呼び出しになり、操作の語
`verfy` の入力は「知らない操作」の誤りになる。 -/
def parse (raw : Raw) : Except UsageError Invocation :=
  match findOperation raw.operation with
  | none => .error (.unknownOperation raw.operation)
  | some op =>
    match resolveOpts raw.options with
    | .error e => .error e
    | .ok opts =>
      match violations op opts with
      | [] => .ok ⟨op, opts⟩
      | e :: _ => .error e

/-- What a well-formed invocation is.

意味: コマンドの呼び出しが整っていること。その操作で使えるオプションだけが指定され、同じ
オプションが二度なく、必須のオプションがすべてあり、どの値も受け付けられるもので、
パイプラインの指定が全部そろっているか全くないかのどちらかであること。

例: `verify` に、フレームワーク、方言、実行エンジン、プロジェクト、対象を一つずつ指定した
呼び出しは整っている。 -/
structure WellFormed (inv : Invocation) : Prop where
  /-- Only options of the operation. -/
  applicable : ∀ x ∈ inv.options, x.1 ∈ inv.operation.allowed
  /-- No option twice. -/
  unique : (inv.options.map (·.1)).Nodup
  /-- Every required option. -/
  complete : ∀ o ∈ inv.operation.required, o ∈ inv.options.map (·.1)
  /-- Every value acceptable. -/
  values : ∀ x ∈ inv.options, valueOk x.1 x.2 = true
  /-- A given format is one the operation has. -/
  formats : ∀ x ∈ inv.options, formatOk inv.operation x.1 x.2 = true
  selection : selectionOk inv.operation inv.options = true

theorem resolveOpts_ok : ∀ (raw : List (String × String)) (opts : List (Opt × String)),
    resolveOpts raw = .ok opts → raw = opts.map fun x => (x.1.name, x.2)
  | [], opts, h => by
    cases h
    rfl
  | (n, v) :: rest, opts, h => by
    unfold resolveOpts at h
    cases ho : findOpt n with
    | none => simp [ho] at h
    | some o =>
      cases hr : resolveOpts rest with
      | error e => simp [ho, hr] at h
      | ok xs =>
        simp only [ho, hr, Except.ok.injEq] at h
        subst h
        simp [findOpt_some ho, resolveOpts_ok rest xs hr]

theorem count_le_one_iff_nodup {α : Type} [DecidableEq α] (l : List α) :
    (∀ a, l.count a ≤ 1) ↔ l.Nodup := List.nodup_iff_count.symm

theorem violations_nil_iff (op : Operation) (opts : List (Opt × String)) :
    violations op opts = [] ↔ WellFormed ⟨op, opts⟩ := by
  simp only [violations, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff,
    Bool.not_eq_true', Bool.not_eq_false, decide_eq_true_eq, List.contains_iff_mem,
    ite_eq_left_iff, reduceCtorEq, imp_false, Bool.not_eq_true, Nat.not_lt]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h4'⟩, h5⟩
    refine ⟨fun x hx => ?_, ?_, fun o ho => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · have := h1 x.1 (List.mem_map_of_mem hx)
      simpa using this
    · exact (count_le_one_iff_nodup _).1 fun a => h2 a (Opt.mem_all a)
    · have := h3 o ho
      simpa using this
    · have := h4 x hx
      simpa using this
    · have := h4' x hx
      simpa using this
    · cases hs : selectionOk op opts
      · exact absurd hs (by simpa using h5)
      · rfl
  · intro hw
    refine ⟨⟨⟨⟨⟨fun o ho => ?_, fun a _ => ?_⟩, fun o ho => ?_⟩, fun x hx => ?_⟩,
      fun x hx => ?_⟩, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ho
      simpa using hw.applicable x hx
    · exact (count_le_one_iff_nodup _).2 hw.unique a
    · simpa using hw.complete o ho
    · simpa using hw.values x hx
    · simpa using hw.formats x hx
    · simp [hw.selection]

/-- 題名: コマンドラインの入力が呼び出しとして受け付けられるのは、操作とオプションが入力どおりで、その呼び出しが整っているとき、かつそのときに限る

**`parse` accepts exactly the well-formed inputs**: the operation word names an
operation, every option name names an option, and the invocation is well formed. Nothing
else is accepted, and what is accepted is the input as given.

変数:
* `raw` — コマンドラインに打たれたままの入力。例: 操作の語 `verify` と `(target, sales_daily)` などの組の並び
* `inv` — その入力から得られるコマンドの呼び出し。例: 対象 `sales_daily` を指定した「要件検証」の呼び出し -/
theorem parse_ok_iff (raw : Raw) (inv : Invocation) :
    parse raw = .ok inv ↔
      raw.operation = inv.operation.name ∧
      raw.options = inv.options.map (fun x => (x.1.name, x.2)) ∧ WellFormed inv := by
  constructor
  · intro h
    unfold parse at h
    cases hop : findOperation raw.operation with
    | none => simp [hop] at h
    | some op =>
      cases hr : resolveOpts raw.options with
      | error e => simp [hop, hr] at h
      | ok opts =>
        cases hv : violations op opts with
        | cons e es => simp [hop, hr, hv] at h
        | nil =>
          simp only [hop, hr, hv, Except.ok.injEq] at h
          subst h
          exact ⟨(findOperation_some hop).symm, resolveOpts_ok _ _ hr,
            (violations_nil_iff op opts).1 hv⟩
  · rintro ⟨hop, hopts, hw⟩
    have hres : ∀ l : List (Opt × String),
        resolveOpts (l.map fun x => (x.1.name, x.2)) = .ok l := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih => simp [resolveOpts, findOpt_name, ih]
    unfold parse
    rw [hop, findOperation_name, hopts, hres]
    simp only
    rw [(violations_nil_iff inv.operation inv.options).2 hw]

/-- 題名: どの操作の語とも一致しない語の入力は、受け付けられない

An unknown operation word is rejected.

変数:
* `raw` — 操作の語がどの操作の語とも一致しない入力。例: 操作の語が `verfy` の入力
* `o` — 任意の操作（どの操作の語も入力の語と一致しない）。例: 「要件検証」（語は `verify`）
* `inv` — 任意のコマンドの呼び出し（入力がこれとして受け付けられることはない）。例: 「要件検証」の呼び出し -/
theorem unknown_operation_rejected (raw : Raw) (h : ∀ o : Operation, o.name ≠ raw.operation)
    (inv : Invocation) : parse raw ≠ .ok inv := fun hp =>
  h inv.operation ((parse_ok_iff raw inv).1 hp).1.symm

/-- 題名: どのオプション名とも一致しない名前を一つでも含む入力は、受け付けられない

An unknown option is rejected, wherever it stands.

変数:
* `raw` — コマンドラインに打たれたままの入力。例: 操作の語 `verify` と `(targt, sales_daily)` を含む組の並び
* `n` — 入力に含まれる、どのオプションの名前とも一致しないオプション名。例: `targt`
* `v` — その名前に付けられた値。例: `sales_daily`
* `o` — 任意のオプション（どのオプションの名前も `n` と一致しない）。例: 「対象」（名前は `target`）
* `inv` — 任意のコマンドの呼び出し（入力がこれとして受け付けられることはない）。例: 「要件検証」の呼び出し -/
theorem unknown_option_rejected (raw : Raw) (n v : String) (hm : (n, v) ∈ raw.options)
    (h : ∀ o : Opt, o.name ≠ n) (inv : Invocation) : parse raw ≠ .ok inv := fun hp => by
  rw [((parse_ok_iff raw inv).1 hp).2.1] at hm
  obtain ⟨x, _, hx⟩ := List.mem_map.1 hm
  exact h x.1 (congrArg Prod.fst hx)

/-- 題名: 受け付けられた呼び出しでは、どのオプションの値も一つに決まる

An accepted invocation gives every option at most one value: there is no "last one
wins".

変数:
* `raw` — コマンドラインに打たれたままの入力。例: 操作の語 `verify` と `(target, sales_daily)` などの組の並び
* `inv` — その入力が受け付けられて得られたコマンドの呼び出し。例: 対象 `sales_daily` を指定した「要件検証」の呼び出し
* `o` — 値を調べるオプション。例: 「対象」
* `v` — 呼び出しの中でそのオプションに付いている値。例: `sales_daily`
* `w` — 呼び出しの中で同じオプションに付いている値（`v` と同じになる）。例: `sales_daily` -/
theorem value_unique (raw : Raw) (inv : Invocation) (h : parse raw = .ok inv) (o : Opt)
    (v w : String) (hv : (o, v) ∈ inv.options) (hw : (o, w) ∈ inv.options) : v = w := by
  have hn := ((parse_ok_iff raw inv).1 h).2.2.unique
  have key : ∀ (l : List (Opt × String)), (l.map (·.1)).Nodup → (o, v) ∈ l → (o, w) ∈ l → v = w := by
    intro l
    induction l with
    | nil => intro _ h1; cases h1
    | cons x xs ih =>
      intro hnd h1 h2
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.1 h1 with e1 | m1 <;> rcases List.mem_cons.1 h2 with e2 | m2
      · exact congrArg Prod.snd (e1.trans e2.symm)
      · subst e1
        exact absurd (List.mem_map.2 ⟨(o, w), m2, rfl⟩) hnd.1
      · subst e2
        exact absurd (List.mem_map.2 ⟨(o, v), m1, rfl⟩) hnd.1
      · exact ih hnd.2 m1 m2
  exact key _ hn hv hw

/-- The value of an option.

意味: コマンドの呼び出しの中で、あるオプションに指定された値。指定されていなければ「なし」。

例: `--out out/report` を指定した呼び出しで「出力ディレクトリ」を引くと `out/report`、
指定していない呼び出しでは「なし」。 -/
def Invocation.get (inv : Invocation) (o : Opt) : Option String := inv.options.lookup o

theorem lookup_mem {l : List (Opt × String)} {o : Opt} {v : String}
    (h : l.lookup o = some v) : (o, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    obtain ⟨a, b⟩ := x
    by_cases hoa : o = a
    · subst hoa
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · have hne : (o == a) = false := by simpa using hoa
      simp only [List.lookup_cons, hne] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem lookup_of_mem {l : List (Opt × String)} {o : Opt} (h : o ∈ l.map (·.1)) :
    ∃ v, l.lookup o = some v := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    obtain ⟨a, b⟩ := x
    by_cases hoa : o = a
    · subst hoa
      exact ⟨b, by simp⟩
    · have hne : (o == a) = false := by simpa using hoa
      have hin : o ∈ xs.map (·.1) := by
        rcases List.mem_cons.1 h with h' | h'
        · exact absurd h' hoa
        · exact h'
      obtain ⟨v, hv⟩ := ih hin
      exact ⟨v, by simp [List.lookup_cons, hne, hv]⟩

/-- The output format; if none is given, the default of the operation (human-readable,
for `translate` the machine-readable document). -/
def Invocation.format (inv : Invocation) : Format :=
  ((inv.get .format).bind parseFormat).getD inv.operation.defaultFormat

/-- Where the specification is read from: the given directory, or the project itself.
Both arrangements are valid; neither has to be a Git repository. -/
def Invocation.requirementsRoot (inv : Invocation) : Option String :=
  match inv.get .requirements with
  | some d => some d
  | none => inv.get .project

/-! ## Resource limits -/

/-- 意味: 一回の実行に課す資源の上限。時間（秒）とメモリ（メガバイト）で、どちらも有限の自然数で
ある。「無制限」を表す値は無い。上限は Lean の内部の制限とは別に、実行全体に課すものである。

例: 時間 600 秒、メモリ 4096 メガバイト。 -/
structure Limits where
  /-- 意味: 実行の時間の上限（秒）。超えたら実行を中断する。例: 600。 -/
  timeSeconds : Nat
  /-- 意味: 実行が使うメモリの上限（メガバイト）。超えたら実行を中断する。例: 4096。 -/
  memoryMegabytes : Nat
  deriving DecidableEq, Repr

/-- The limits that apply when the invocation names none. The values are provisional
defaults: they are adjusted after measurements with real pipelines.

意味: 呼び出しが上限を指定しないときに使う既定の上限。有限の値で、コマンドラインのオプションで
変えられる。値（時間 3600 秒、メモリ 8192 メガバイト）は暫定の既定値で、実際のパイプラインで
計測したあとに調整する。

例: 時間 3600 秒、メモリ 8192 メガバイト。 -/
def defaultLimits : Limits := ⟨3600, 8192⟩

/-- 意味: 呼び出しに適用される資源の上限。オプションで指定された値があればその値、無ければ
既定の値。設定ファイルは読まない。

例: `--time-limit 600` だけを指定した呼び出しの上限は、時間 600 秒と、既定のメモリ。 -/
def Invocation.limits (inv : Invocation) : Limits :=
  ⟨((inv.get .timeLimit).bind parseLimit).getD defaultLimits.timeSeconds,
    ((inv.get .memoryLimit).bind parseLimit).getD defaultLimits.memoryMegabytes⟩

theorem parseLimit_pos {v : String} {n : Nat} (h : parseLimit v = some n) : 0 < n := by
  unfold parseLimit at h
  cases hp : parseNat v with
  | none => simp [hp] at h
  | some m =>
    simp only [hp, Option.bind_some] at h
    by_cases hm : m = 0
    · simp [hm] at h
    · simp only [hm, ↓reduceIte, Option.some.injEq] at h
      omega

/-- 題名: どの呼び出しでも、時間の上限とメモリの上限はどちらも 0 より大きい

**どの呼び出しにも、有限で正の上限が適用される。** 時間の上限もメモリの上限も 0 より大きい
自然数であり、「無制限」になることは無い。

変数:
* `inv` — 任意のコマンドの呼び出し。例: 上限を指定していない「要件検証」の呼び出し -/
theorem limits_positive (inv : Invocation) :
    0 < inv.limits.timeSeconds ∧ 0 < inv.limits.memoryMegabytes := by
  constructor
  · show 0 < ((inv.get .timeLimit).bind parseLimit).getD defaultLimits.timeSeconds
    cases h : (inv.get .timeLimit).bind parseLimit with
    | none => decide
    | some n =>
      obtain ⟨v, _, hv⟩ := Option.bind_eq_some_iff.1 h
      exact parseLimit_pos hv
  · show 0 < ((inv.get .memoryLimit).bind parseLimit).getD defaultLimits.memoryMegabytes
    cases h : (inv.get .memoryLimit).bind parseLimit with
    | none => decide
    | some n =>
      obtain ⟨v, _, hv⟩ := Option.bind_eq_some_iff.1 h
      exact parseLimit_pos hv

/-- 題名: 指定しなかった上限には、時間とメモリのそれぞれについて、既定の値が適用される

**時間の上限を指定しなければ既定の時間が、メモリの上限を指定しなければ既定のメモリが適用される。**
もう一方を指定したかどうかには依らない。

変数:
* `inv` — コマンドの呼び出し。例: `--time-limit 600` だけを指定した「要件検証」の呼び出し（メモリの上限は既定の値） -/
theorem limits_default (inv : Invocation) :
    (inv.get .timeLimit = none → inv.limits.timeSeconds = defaultLimits.timeSeconds) ∧
      (inv.get .memoryLimit = none → inv.limits.memoryMegabytes = defaultLimits.memoryMegabytes) :=
  ⟨fun h => by simp [Invocation.limits, h], fun h => by simp [Invocation.limits, h]⟩

/-- 題名: 整った呼び出しで指定された時間とメモリの上限は、正の数として読め、読んだ値がそのまま適用される

**受け付けた呼び出しで指定された上限は、正の数として読め、その値がそのまま適用される。**
数として読めない値や 0 を指定した入力は、呼び出し方の誤りとして拒否されている。

変数:
* `inv` — 整っているコマンドの呼び出し。例: `--time-limit 600` を指定した「要件検証」の呼び出し
* `t` — 時間の上限として指定された値（文字列）。例: `600`
* `m` — メモリの上限として指定された値（文字列）。例: `4096`
* `n` — その値を読んだ正の数。例: 600 -/
theorem limits_given (inv : Invocation) (hw : WellFormed inv) :
    (∀ t, inv.get .timeLimit = some t →
      ∃ n, parseLimit t = some n ∧ inv.limits.timeSeconds = n) ∧
    (∀ m, inv.get .memoryLimit = some m →
      ∃ n, parseLimit m = some n ∧ inv.limits.memoryMegabytes = n) := by
  constructor
  · intro t ht
    have hv := hw.values (.timeLimit, t) (lookup_mem ht)
    simp only [valueOk, Bool.and_eq_true, Option.isSome_iff_exists] at hv
    obtain ⟨n, hn⟩ := hv.2
    exact ⟨n, hn, by simp [Invocation.limits, ht, hn]⟩
  · intro m hm
    have hv := hw.values (.memoryLimit, m) (lookup_mem hm)
    simp only [valueOk, Bool.and_eq_true, Option.isSome_iff_exists] at hv
    obtain ⟨n, hn⟩ := hv.2
    exact ⟨n, hn, by simp [Invocation.limits, hm, hn]⟩

/-! ## The target is named exactly -/

/-- 意味: 対象の名前を一つのノードに決められない理由。その名前に当たるものがない（不明）か、
当たるものが複数ある（あいまい）かのどちらか。あいまいな場合は候補をすべて伴う。

例: 名前 `orders` を別名に持つノードが `stg.orders` と `tmp.orders` の二つある場合は「あいまい」。 -/
inductive TargetError where
  | unknown (name : String)
  | ambiguous (name : String) (candidates : List String)
  deriving DecidableEq, Repr

/-- The node a target name denotes in the compiled graph: the only candidate.

意味: 指定された対象の名前が、コンパイル済みの依存グラフのどのノードを指すかを決める。候補が
ちょうど一つのときだけその名前を返し、候補がなければ「不明」、複数あれば「あいまい」の誤りを
返す。

例: 名前 `mart.sales` の候補が `mart.sales` だけなら `mart.sales` に決まる。 -/
def resolveTarget (g : Dependency.Graph) (name : String) : Except TargetError String :=
  match g.candidates name with
  | [] => .error (.unknown name)
  | [x] => .ok x
  | xs => .error (.ambiguous name xs)

/-- 題名: 対象の名前がノードに決まるのは、その名前の候補がちょうど一つのとき、かつそのときに限る

A target is accepted exactly if the name has one candidate, and then it is that candidate:
no rule of preference resolves a name. What happens to the other names is
`resolveTarget_refused`.

変数:
* `g` — 公式のコンパイル結果から得た依存グラフ。例: `mart.sales` と `stg.orders` をノードに持つグラフ
* `name` — コマンドで指定された対象の名前。例: `mart.sales`
* `x` — その名前が指すと決まったノードの名前。例: `mart.sales` -/
theorem resolveTarget_unique (g : Dependency.Graph) (name x : String) :
    resolveTarget g name = .ok x ↔ g.candidates name = [x] := by
  unfold resolveTarget
  cases h : g.candidates name with
  | nil => simp
  | cons a t => cases t <;> simp

/-- 題名: 候補が無い名前は「不明」として、候補が 2 つ以上ある名前は「あいまい」として、すべての候補とともに断る

**A name that is not accepted is refused with what is known about it**: a name without a
candidate as unknown, a name with several candidates as ambiguous, with all of them, in
the order of the graph.

変数:
* `g` — 公式のコンパイル結果から得た依存グラフ。例: `mart.sales` を 2 つのプロジェクトに持つグラフ
* `name` — コマンドで指定された対象の名前。例: `mart.sales`
* `e` — 断る理由。例: 2 つの候補を挙げた「あいまい」 -/
theorem resolveTarget_refused (g : Dependency.Graph) (name : String) (e : TargetError) :
    resolveTarget g name = .error e ↔
      (g.candidates name = [] ∧ e = .unknown name) ∨
        (2 ≤ (g.candidates name).length ∧ e = .ambiguous name (g.candidates name)) := by
  unfold resolveTarget
  match h : g.candidates name with
  | [] => simp [eq_comm]
  | [x] => simp
  | a :: b :: t => simp [eq_comm]

/-! ## The three axes: framework, SQL dialect, execution engine

The SQL parser is a fourth, independent axis of the design (owner decision 2026-12-13,
seventh directive). It is not an option of the command line: no parser is adopted yet,
and no mechanism for exchanging one is built before it is needed. The same parser is to
be used on every operating system (`Flowtract.TrustBoundary`, REQ-48). -/

/-- 意味: 処理の種類を決める三つの軸の組合せ。パイプラインの枠組み、SQL の方言、実行エンジンの
名前からなる。三つは別々の軸で、呼び出しが明示して与える。

例: 枠組み `dbt`、方言 `googlesql`、エンジン `bigquery`。 -/
structure Combination where
  /-- 意味: パイプラインの枠組みの名前。例: `dbt` -/
  framework : String
  /-- 意味: SQL の方言の名前。例: `googlesql` -/
  dialect : String
  /-- 意味: 実行エンジンの名前。例: `bigquery` -/
  engine : String
  deriving DecidableEq, Repr

/-- The combinations Flowtract processes. A closed list.

意味: Flowtract が処理する組合せの一覧。ここに無い組合せは処理しない。

例: （`dataform`、`googlesql`、`bigquery`）と（`dbt`、`googlesql`、`bigquery`）の二つ。 -/
def supportedCombinations : List Combination :=
  [⟨"dataform", supportedDialect, supportedEngine⟩, ⟨"dbt", supportedDialect, supportedEngine⟩]

/-- 意味: 組合せが、処理する組合せの一覧にあるかどうか。

例: （`dbt`、`googlesql`、`bigquery`）は真。（`dbt`、`postgresql`、`bigquery`）は偽。 -/
def Combination.supported (k : Combination) : Bool := supportedCombinations.contains k

/-- The combination an invocation names: present exactly when all three axes are given.

意味: 呼び出しが明示した三つの軸の組合せ。三つのオプションがすべて指定されているときだけ
決まる。足りない軸を既定値や推測で補うことはしない。

例: `--framework dbt --dialect googlesql --engine bigquery` を指定した呼び出しの組合せ。 -/
def Invocation.combination (inv : Invocation) : Option Combination :=
  match inv.get .framework, inv.get .dialect, inv.get .engine with
  | some f, some d, some e => some ⟨f, d, e⟩
  | _, _, _ => none

/-- 題名: 対応する組合せは、既知の枠組みと、形式意味論のある方言・実行エンジンからなる

A supported combination names a known framework and exactly the dialect and the
engine the formal semantics is given for.

変数:
* `k` — 処理する組合せの一覧にある組合せ。例: （`dbt`、`googlesql`、`bigquery`） -/
theorem supported_combination (k : Combination) (h : k.supported = true) :
    (parseFramework k.framework).isSome = true ∧ k.dialect = supportedDialect ∧
      k.engine = supportedEngine := by
  simp only [Combination.supported, supportedCombinations, List.contains_iff_mem,
    List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact ⟨by decide, rfl, rfl⟩

/-- 題名: 整った要件検証の呼び出しでは、枠組み・方言・実行エンジンの組合せが必ず決まる

**要件検証の呼び出しは、三つの軸をすべて明示している。** 整っている呼び出しなら、
枠組み・方言・実行エンジンの組合せが必ず決まる。

変数:
* `inv` — 整っている、要件検証の呼び出し。例: `flowtract verify --framework dbt --dialect googlesql --engine bigquery --project flowtract --compiled target --target sales_daily`
* `k` — その呼び出しが明示した組合せ。例: （`dbt`、`googlesql`、`bigquery`） -/
theorem verify_names_combination (inv : Invocation) (hw : WellFormed inv)
    (hop : inv.operation = .verify) :
    ∃ k, inv.combination = some k := by
  have hreq : ∀ o ∈ axisOpts, o ∈ inv.operation.required := by
    intro o ho
    rw [hop]
    simp only [Operation.required, pipelineOpts, List.mem_append]
    exact Or.inl ho
  obtain ⟨f, hf⟩ := lookup_of_mem (hw.complete .framework (hreq _ (by simp [axisOpts])))
  obtain ⟨d, hd⟩ := lookup_of_mem (hw.complete .dialect (hreq _ (by simp [axisOpts])))
  obtain ⟨e, he⟩ := lookup_of_mem (hw.complete .engine (hreq _ (by simp [axisOpts])))
  exact ⟨⟨f, d, e⟩, by simp [Invocation.combination, Invocation.get, hf, hd, he]⟩

/-- 題名: 受け付けられた要件検証の呼び出しは、Lean のプロジェクトを必ず指定している

**受け付けた要件検証の呼び出しは、プロジェクトを明示している。** プロジェクトは、要件体系と
証明のある Lean プロジェクトのディレクトリである（コンパイル済み成果物を明示していることは
`verify_names_artifacts`）。Flowtract が版を選んだり、既定の場所を推測したりすることは無い。

変数:
* `raw` — コマンドラインに打たれたままの入力。例: 操作の語 `verify` と `(project, .)` などの組の並び
* `inv` — その入力から得られるコマンドの呼び出し。例: 対象 `sales_daily` を指定した「要件検証」の呼び出し
* `v` — 呼び出しが `project` に指定した値。例: `.` -/
theorem compiled_artifacts_named (raw : Raw) (inv : Invocation) (h : parse raw = .ok inv)
    (hop : inv.operation = .verify) : ∃ v, inv.get .project = some v := by
  obtain ⟨_, _, hw⟩ := (parse_ok_iff raw inv).1 h
  exact lookup_of_mem (hw.complete .project (by rw [hop]; decide))

/-- 題名: 受け付けられた要件検証の呼び出しは、コンパイル済み成果物と対象を必ず指定している

**An accepted verification names the compiled artifact and the target.** Flowtract
looks for no artifact at a default place and chooses no target.

**受け付けた要件検証の呼び出しは、コンパイル済み成果物と対象を明示している。** Flowtract が、既定の
場所から成果物を探したり、対象を選んだりすることは無い。

変数:
* `raw` — コマンドラインに打たれたままの入力。例: 操作の語 `verify` と `(compiled, target)` などの組の並び
* `inv` — その入力から得られるコマンドの呼び出し。例: 対象 `sales_daily` を指定した「要件検証」の呼び出し
* `a` — 呼び出しが `compiled` に指定した値。例: `target`
* `t` — 呼び出しが `target` に指定した値。例: `sales_daily` -/
theorem verify_names_artifacts (raw : Raw) (inv : Invocation) (h : parse raw = .ok inv)
    (hop : inv.operation = .verify) :
    (∃ a, inv.get .compiled = some a) ∧ ∃ t, inv.get .target = some t := by
  obtain ⟨_, _, hw⟩ := (parse_ok_iff raw inv).1 h
  exact ⟨lookup_of_mem (hw.complete .compiled (by rw [hop]; decide)),
    lookup_of_mem (hw.complete .target (by rw [hop]; decide))⟩

/-- 題名: 要件を書く作業（新規作成、変更、下書きの修正）の呼び出しは、パイプラインを指すオプションが 1 つでもあれば受け付けられない

**An accepted request for writing, changing or repairing a requirement names no pipeline**: neither an axis
nor a compiled artifact. What the present SQL does is therefore never handed over by this
operation as if it were material of the requirement.

変数:
* `raw` — コマンドラインに打たれたままの入力。例: 操作の語 `instruct` と `(task, formalize)` などの組の並び
* `inv` — その入力から得られるコマンドの呼び出し
* `o` — パイプラインを指すオプション。例: `--compiled` -/
theorem authoring_takes_no_pipeline (raw : Raw) (inv : Invocation) (h : parse raw = .ok inv)
    (hop : inv.operation = .instruct)
    (ht : taskOf inv.options = some .formalize ∨ taskOf inv.options = some .amend ∨
      taskOf inv.options = some .repair ∧ artifactOf inv.options = some .requirement) :
    ∀ o ∈ [Opt.framework, .dialect, .engine, .compiled, .compiledIncremental, .compiledFullRefresh],
      inv.get o = none := by
  obtain ⟨_, _, hw⟩ := (parse_ok_iff raw inv).1 h
  have hs := hw.selection
  have key : selectionOf (inv.options.map (·.1)) = some .none := by
    rw [hop] at hs
    simp only [selectionOk] at hs
    cases hsel : selectionOf (inv.options.map (·.1)) with
    | none => simp [hsel] at hs
    | some sel =>
      cases sel with
      | none => rfl
      | pipeline => rcases ht with ht | ht | ⟨ht, ha⟩ <;> simp_all [taskOk]
  have hall : ∀ o ∈ axisOpts ++ [Opt.compiled, .compiledIncremental, .compiledFullRefresh],
      o ∉ inv.options.map (·.1) := by
    unfold selectionOf at key
    split at key
    · rename_i hc
      intro o ho
      simpa using List.all_eq_true.1 hc o ho
    · split at key <;> simp at key
  intro o ho
  have hn := hall o (by simpa [axisOpts] using ho)
  cases hg : inv.get o with
  | none => rfl
  | some v => exact absurd (List.mem_map_of_mem (f := (·.1)) (lookup_mem hg)) hn

/-! ## Outcomes and exit codes -/

/-- Why the inputs of an operation cannot be used (see `Flowtract.Adapter`).

意味: 操作に与えられた入力が使えない理由。対象の名前を決められない、コンパイル結果・仕様・
与えられた成果物が欠けている・読めない・整合しない、明示した軸の組合せがコンパイル済みの設定や
コンパイル済み成果物を作った枠組みと食い違う、のいずれか。

例: 指定したプロジェクトにコンパイル結果のファイルがない。 -/
inductive InputError where
  | target (e : TargetError)
  /-- The compiled artifact, the specification or a given product is missing, unreadable
  or inconsistent. -/
  | artifact (detail : String)
  /-- The combination the invocation names disagrees with what a compiled configuration
  states.

  意味: 呼び出しが明示した組合せ `declared` が、コンパイル済みの実行設定に書かれた方言
  `dialect`・エンジン `engine` と食い違っている。どちらが正しいかを推測して処理することはしない。 -/
  | combination (declared : Combination) (dialect engine : String)
  /-- The framework the invocation names is not the framework that produced a compiled
  artifact.

  意味: 呼び出しが明示した組合せ `declared` の枠組みが、コンパイル済み成果物を作った枠組み
  `found` と食い違っている。どちらが正しいかを推測して処理することはしない。 -/
  | framework (declared : Combination) (found : Framework)
  deriving DecidableEq, Repr

/-- Why an operation is outside the supported range before any verification is decided.

意味: 検証の判定に入る前に、処理が対応範囲の外にあると分かった理由。明示された軸の組合せが
処理する組合せの一覧に無い、または、読み取ったコンパイル済み成果物が、形式的な意味を定めて
いないものを宣言している。

例: 方言に `postgresql` を指定した呼び出し。 -/
inductive UnsupportedError where
  /-- 意味: 明示された組合せ `k` が、処理する組合せの一覧に無い。 -/
  | combination (k : Combination)
  /-- The compiled artifacts were read and declare something without formal meaning: for
  the artifact as a whole (`node` is empty) or for a node of the closure of the target.

  意味: コンパイル済み成果物を読み取れたが、形式的な意味を定めていないものが宣言されている。
  `items` はその一覧（ノードの名前、機能の名前、書かれた内容）。ノードの名前が空の項目は、成果物
  全体についてのもの（読み取りの規則が知らないキーなど）。
  例: （`p.mart.sales`、`update method`、`insert_overwrite`）。 -/
  | artifact (items : List (String × String × String))
  deriving DecidableEq, Repr

/-- 意味: 資源の上限の種類。時間かメモリか。

例: 証明の検査が時間の上限を超えたときは「時間」。 -/
inductive LimitKind where
  | time
  | memory
  deriving DecidableEq, Repr

inductive Outcome where
  /-- The invocation itself is wrong.

  意味: 操作の結果の一つ「呼び出し方が誤っている」。`e` はその誤りの内容。

  例: 必須の `--target` がない呼び出し。 -/
  | usage (e : UsageError)
  /-- The inputs are not usable; nothing was verified.

  意味: 操作の結果の一つ「入力が使えない」。何も検証されていない。`e` はその理由。

  例: 指定した対象の名前に当たるノードがない。 -/
  | input (e : InputError)
  /-- The processing is outside the supported range; nothing was verified.

  意味: 操作の結果の一つ「対応範囲外」。何も検証されていない。`e` はその理由。依存閉包や関数が
  対応範囲外であることは、検証の報告の中で報告される（その場合の結果は `verified`）。

  例: 処理する組合せの一覧に無い方言を指定した呼び出し。 -/
  | unsupported (e : UnsupportedError)
  /-- Flowtract's own processing failed; nothing is concluded.

  意味: 操作の結果の一つ「処理の失敗」。Flowtract 自身の処理（検査に使うツールの実行、入出力）が
  失敗した、または実行環境に必要なものが無い（必要なツールチェーンが導入されていない）ために、
  何も結論していない。報告は伴わない。`detail` は失敗の内容。証拠を作った側が申告した
  探索の失敗（`Artifact.toolFailure`）はこれではない。入力が使えないこと（終了コード 3）でもない。

  例: 証明検査プログラムが異常終了した。必要な Lean のツールチェーンが導入されていない。 -/
  | failed (detail : String)
  /-- The run was stopped by a resource limit; nothing is concluded.

  意味: 操作の結果の一つ「上限による中断」。資源の上限 `limit` を超えたので実行を止めた。報告は
  伴わず、どの命題も証明済みとはしない。要件が成り立たないことも、反例があることも意味しない。

  例: 時間の上限 600 秒を超えた検証。 -/
  | interrupted (limit : LimitKind)
  /-- A requirement verification was decided; the report says how.

  意味: 操作の結果の一つ「要件検証の判定が出た」。成立したかどうかと、その内訳は報告 `report` に
  書かれる。

  例: `verify` が判定を出し、「成立しない」とその理由を報告した。 -/
  | verified (report : Report)
  /-- A product was checked: the diagnostics found (none = acceptable). -/
  | checked (problems : Nat)
  /-- An answer was delivered (description, work package, catalog). -/
  | delivered

/-- 意味: 操作の結果から決まる終了の大分類。答えを届けた・問題の無い成果物は「成功」、判定の出た
検証は報告から決まる分類（`Report.exitClass`）、問題のある成果物は「成立しない」、呼び出し方の
誤り・使えない入力・対応範囲外はそれぞれの分類、Flowtract 自身の処理の失敗と上限による中断は
「失敗」。複数が当てはまるときの順は決まっている: 呼び出し方の誤りは何も実行しない。処理の失敗と
中断は報告を伴わずに終わる。報告まで進んだ実行は、報告の条件の並び順で決まる（証拠の矛盾が最初）。

例: 時間の上限で中断された検証の大分類は「失敗」。 -/
def Outcome.exitClass : Outcome → ExitClass
  | .usage _ => .usage
  | .input _ => .unusableInput
  | .unsupported _ => .unsupported
  | .failed _ => .failure
  | .interrupted _ => .failure
  | .verified report => report.exitClass
  | .checked n => if n = 0 then .success else .notEstablished
  | .delivered => .success

/-- 意味: 操作の結果から決まるプロセスの終了コード。終了の大分類のコードである（成功 0、
成立しない 1、呼び出し方の誤り 2、入力が使えない 3、対応範囲外 4、失敗と中断 5）。

例: `verify` で未証明の命題が残ったときの終了コードは 1。コンパイル成果物が読めなかったときは 3。 -/
def exitCode (o : Outcome) : Nat := o.exitClass.code

/-- 題名: 終了コード 0 の結果は、答えの引き渡し、成立した報告書を持つ要件検証、問題の無い検査のどれかだけである

**Exit code 0 means success and nothing else**: an established requirement
verification, a product without a problem, or a delivered answer.

This is a statement about an outcome value. For an outcome that carries a report it says
that the conditions listed in that report all hold; that the report is the one computed
from the checkers and the request — and therefore that exit code 0 means the verification
is established — holds for the outcomes built by `verifyOutcome` (`exit_verify`). That
the product builds its outcomes of `verify` by exactly this function is an obligation on
the product (`OBL-CLI-006` in `Flowtract.Obligations`), not a theorem about every value of
`Outcome`.

変数:
* `o` — 操作の結果。例: 成立した要件検証の報告を伴う結果
* `r` — 要件検証の報告。例: 条件がすべて成立と並んだ報告 -/
theorem exit_zero_iff (o : Outcome) :
    exitCode o = 0 ↔
      o = .delivered ∨ (∃ r, o = .verified r ∧ r.established = true) ∨ o = .checked 0 := by
  show o.exitClass.code = ExitClass.success.code ↔ _
  rw [ExitClass.code_inj]
  cases o with
  | usage e => simp [Outcome.exitClass]
  | input e => simp [Outcome.exitClass]
  | unsupported e => simp [Outcome.exitClass]
  | failed d => simp [Outcome.exitClass]
  | interrupted k => simp [Outcome.exitClass]
  | verified r => simp [Outcome.exitClass, Report.exitClass_success_iff]
  | checked n => cases n <;> simp [Outcome.exitClass]
  | delivered => simp [Outcome.exitClass]

/-- The outcome of deciding a requirement verification: its report.

意味: 要件検証を判定する操作の結果。その判定について作られた報告を伴う「要件検証の判定が出た」
という結果になる。

例: `verify` の実行で、検証の依頼について作られた報告を伴う結果。 -/
def verifyOutcome (c : Checkers) (r : Request) : Outcome :=
  .verified (mkReport c r)

/-- 題名: 要件検証の終了コードが 0 になるのは、検証が成立するとき、かつそのときに限る

**要件検証の終了コードが 0 になるのは、検証が成立したとき、かつそのときに限る。** すなわち、
仕様の命題がすべて証明済みで、入力と証拠の整合も確かめられたときだけである。

変数:
* `c` — 判定に使う検査の一式（証明の検査、監査、依存グラフの読み取りなど）。例: 製品が実装する検査の一式
* `r` — 検証の依頼。例: 対象テーブル `sales_daily` について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem exit_verify (c : Checkers) (r : Request) :
    exitCode (verifyOutcome c r) = 0 ↔ verify c r = true := by
  show (mkReport c r).exitClass.code = ExitClass.success.code ↔ _
  rw [ExitClass.code_inj, Report.exitClass_success_iff, mkReport_established]

/-- 題名: 要件検証の終了コードが 1 になるのは、異常が無く入力が使え対応範囲内で、命題が無いか証明済みでない命題があるとき、かつそのときに限る

**要件検証の終了コードが 1 になるのは、証拠に矛盾が無く、入力が使え、処理が対応範囲内に
あり、それでも証明が足りないとき、かつそのときに限る。** 仕様に命題が一つも無いか、結果が
「証明済み」でない命題がある。同じ命題に検査を通った証明と確認済みの反例の両方がある場合と、同じ
前提の集合について充足可能性の証人と矛盾の証明の両方が有効と判定された場合（終了
コード 5）、入力の不備（終了コード 3。仕様のどの命題にも対応しない証拠が添えられている場合を
含む）、対応範囲外（終了コード 4）は、1 にならない。

検証する命題が一つも無い仕様の検証は、終了コード 0 にならず、1 になる。入力は使え、処理は対応
範囲内にあり、何も失敗していないので 3・4・5 のどれにも当たらず、証明された命題が無いので 0 でも
ない。「形式検証が成立しない」を表すのが 1 である。報告の条件の一覧は、理由が未証明の命題では
なく「命題が無い」こと（条件 `nonempty`）であると示す。

変数:
* `c` — 判定に使う検査の一式。例: 製品が実装する検査の一式
* `r` — 検証の依頼。例: 対象テーブル `sales_daily` について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題のうち、結果が「証明済み」でないもの。例: 証明が時間切れで終わった要件 REQ-SALES-02 の事後条件 -/
theorem exit_verify_one_iff (c : Checkers) (r : Request) :
    exitCode (verifyOutcome c r) = 1 ↔
      (∀ p ∈ r.spec.propositions, ¬ HasAnomaly c r p) ∧
      r.spec.WellFormed ∧ r.spec.target = r.target ∧
      c.spec r.spec.specDigest r.target = some r.spec ∧ BindingsValid r ∧
      EvidenceMatched r ∧
      VersionValid c r.spec.target r.impl.version r.closureOrder ∧
      closureStatus c r.impl.version = .supported ∧ TypesValid c r ∧
      (r.spec.propositions = [] ∨ ∃ p ∈ r.spec.propositions, rowResult c r p ≠ .proved) := by
  rw [← exit_notEstablished_iff]
  show (mkReport c r).exitClass.code = ExitClass.notEstablished.code ↔ _
  rw [ExitClass.code_inj]

/-- 題名: 要件検証の終了コードが 5 になるのは、ある命題に技術的な異常があるとき、かつそのときに限る

**同じ命題に、検査を通った証明と確認済みの反例の両方が出された要件検証と、ある前提の集合の
充足可能性の証人と、その集合に含まれる集合（同じ集合か真部分集合）の矛盾の証明の両方が有効と
判定された要件検証は、終了コード 5 で終わる。** ほかの条件（証拠の来歴、ほかの命題の文の型など）が成り立つかどうかには依らない。検証の
仕組みの技術的な異常（`HasAnomaly`）であり、証明済み（0）にも、成立しない（1）にも、入力が
使えない（3）にも、対応範囲外（4）にもならない。逆に、判定の出た要件検証の終了コードが 5 に
なるのはこの二つの場合だけである。どちらの証拠も優先されず、食い違いに加わる証拠を持つ命題の行は
「未証明」（理由: 証拠の食い違い）のままで、食い違った証拠は報告の診断（`Report.conflicts`、
`Report.assumptionConflicts`）に並ぶ。

二つ目の場合は、命題ごとの条件（`HasSatConflict`）で述べてあるが、依頼の証拠の全体について
「ある前提の集合の証人と、その集合に含まれる集合の矛盾の証明の両方が有効と判定されている」
ことと同じである（`satConflict_iff`）。証人と矛盾の証明が、同じ命題の証拠に添えられているか、
別々の命題の証拠に添えられているか、明示された前提についてのものか、証明が使った前提に
ついてのものかは問わない。含まれるとは、並び順と重複を除いて、矛盾の証明の側の前提の識別が
どれも証人の側の集合にあることである（同じ集合でも、真部分集合でもよい）。逆向き（ある集合の
矛盾の証明と、その真部分集合の証人）は、これに当たらない。

充足可能性の証人と矛盾の証明は、今回生成した証明目標について証明検査と監査を通り、明示された
前提だけを使う証明に添えられたものだけを数える（`satOf_accepted`）。したがって、数える前提の
集合は、明示された前提の範囲内のものだけであり（`carriesSat_within`）、どちらの側も、今回生成した
証明目標（検証中の実装の版、同じ意味論のダイジェスト）を申告した証拠である
（`carriesSat_current_goal`）。使われない証拠に添え
られたものは、結果を変えない（`hasSatConflict_cons_inert`）。仕様に無い前提を使う証明に添え
られたものも、異常を作ることも隠すことも無い（`unstated_evidence_no_anomaly`）。

5 で終わった検証の報告は、全体として技術的な失敗の報告である。異常があるとき検査器は健全でない
ので（`hasAnomaly_unsound`）、その報告のどの行も、「証明済み」と示された行を含めて、依拠してよい
結果ではない。

ここで言う「検査を通った証明」は、現在の仕様と実装から今回生成した証明目標について証明検査と
監査を通り、明示された前提だけを使う証明である（`checkedProof`）。明示された前提の充足可能性の
証人が別にあるかどうか、明示された前提の矛盾が示されているかどうかは、この判定を変えない
（`checked_proof_counterexample_failure`）。通常の「証明済み」に要る充足可能性の検査は変わらない。
確認済みの反例が無く、矛盾が示された集合を含む集合（同じ集合を含む）についての有効な充足可能性の
証人も無ければ、明示された
前提の矛盾が示されていても 5 にはならず、その命題が未証明であるにとどまる
（`assumption_contradiction_not_conflict`）。

「検査を通った証明」「確認済みの反例」「有効な証人」「有効な矛盾の証明」があると言えるのは、その
命題の検査が形式化された意味論の中で行えるときだけである（`HasConflict`、`HasSatClaim`）。
実装の版が検査済みで対応範囲内になく、または命題の文が対象テーブルに合わなければ、有効な証拠は
無く、ここで言う異常も無い。

変数:
* `c` — 判定に使う検査の一式。例: 製品が実装する検査の一式
* `r` — 検証の依頼。例: 対象テーブル `sales_daily` について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 技術的な異常のある、仕様の命題。例: 証明と反例の両方が検査を通った、要件 REQ-SALES-01 の事後条件 -/
theorem exit_verify_five_iff (c : Checkers) (r : Request) :
    exitCode (verifyOutcome c r) = 5 ↔ ∃ p ∈ r.spec.propositions, HasAnomaly c r p := by
  rw [← exit_failure_iff]
  show (mkReport c r).exitClass.code = ExitClass.failure.code ↔ _
  rw [ExitClass.code_inj]

/-- 題名: 呼び出しの誤り・入力の不備・対応範囲外・処理の失敗・中断は、それぞれ終了コード 2・3・4・5・5 になる

A wrong invocation, unusable input, unsupported processing, a failure of Flowtract's
own processing and an interruption each have their fixed non-zero code.

変数:
* `e` — 呼び出し方の誤り。例: 必須のオプション `target` の不足
* `i` — 入力が使えない理由。例: 指定した対象の名前に当たるノードがない
* `u` — 対応範囲外である理由。例: 処理する組合せの一覧に無い方言の指定
* `d` — Flowtract 自身の処理の失敗の内容。例: 証明検査プログラムの異常終了
* `k` — 超えた上限の種類。例: 時間 -/
theorem exit_classes (e : UsageError) (i : InputError) (u : UnsupportedError) (d : String)
    (k : LimitKind) :
    exitCode (.usage e) = 2 ∧ exitCode (.input i) = 3 ∧ exitCode (.unsupported u) = 4 ∧
      exitCode (.failed d) = 5 ∧ exitCode (.interrupted k) = 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 題名: 終了コード 2 は、呼び出し方の誤りだけを表す

**終了コード 2 は、呼び出し方の誤りだけを表す。**

変数:
* `o` — 操作の結果。例: 必須のオプションが足りない呼び出しの結果
* `e` — 呼び出し方の誤り。例: 必須のオプション `target` の不足 -/
theorem exit_two_iff (o : Outcome) : exitCode o = 2 ↔ ∃ e, o = .usage e := by
  show o.exitClass.code = ExitClass.usage.code ↔ _
  rw [ExitClass.code_inj]
  cases o with
  | usage e => simp [Outcome.exitClass]
  | input e => simp [Outcome.exitClass]
  | unsupported e => simp [Outcome.exitClass]
  | failed d => simp [Outcome.exitClass]
  | interrupted k => simp [Outcome.exitClass]
  | verified r => simp [Outcome.exitClass, r.exitClass_not_usage]
  | checked n => cases n <;> simp [Outcome.exitClass]
  | delivered => simp [Outcome.exitClass]

/-- 題名: 終了コードが 5 になるのは、処理の失敗、資源の上限による中断、技術的な異常で止まった報告のどれかのとき、かつそのときに限る

**終了コード 5 は、Flowtract 自身の処理の失敗、資源の上限による中断、証拠の矛盾のどれか
だけを表す。** はじめの二つの結果は報告を伴わない。三つ目は、報告の条件のうち最初に成り立たない
ものが「証拠に矛盾が無い」（`evidenceConsistent`。条件の並びの先頭）である報告を伴う結果で、同じ
命題に検査を通った証明と確認済みの反例の両方がある場合、または、ある前提の集合の充足可能性の
証人と、その集合に含まれる集合（同じ集合か真部分集合）の矛盾の証明の両方が有効と判定された
場合である（`exit_verify_five_iff`）。
したがって、終了コード 5 の結果が成功（終了コード 0）であることは無く、「成立しない」（終了
コード 1）であることも無い。上限の超過や中断は、要件の不成立でも反例でもない。

この定理は両方向である: 終了コードが 5 になるのは、結果がこの三つのどれかであるとき、かつそのときに
限る。ただし、Flowtract 自身の処理が失敗したときに製品が必ず結果 `failed` を作ること（失敗を命題の「未証明」や証拠の
判定として報告しないこと）は、この定理ではなく、製品の実装に求めることである。

変数:
* `o` — 操作の結果。例: 時間の上限で中断された検証の結果
* `d` — Flowtract 自身の処理の失敗の内容。例: 証明検査プログラムの異常終了
* `k` — 超えた上限の種類。例: 時間
* `r` — 要件検証の報告。例: 条件「証拠に矛盾が無い」が最初に不成立と並んだ報告 -/
theorem exit_five_iff (o : Outcome) :
    exitCode o = 5 ↔ (∃ d, o = .failed d) ∨ (∃ k, o = .interrupted k) ∨
      ∃ r, o = .verified r ∧ firstFailed r.conditions = some .evidenceConsistent := by
  show o.exitClass.code = ExitClass.failure.code ↔ _
  rw [ExitClass.code_inj]
  cases o with
  | usage e => simp [Outcome.exitClass]
  | input e => simp [Outcome.exitClass]
  | unsupported e => simp [Outcome.exitClass]
  | failed d => simp [Outcome.exitClass]
  | interrupted k => simp [Outcome.exitClass]
  | verified r => simp [Outcome.exitClass, r.exitClass_failure_iff]
  | checked n => cases n <;> simp [Outcome.exitClass]
  | delivered => simp [Outcome.exitClass]

/-! ## The end of a build of the project -/

/-- What the shell knows about a build of the Lean project that has ended: the exit status
of the build tool, and the resource limit the shell saw reached during the build — because
it stopped the build itself, or because the operating system says that a program of the
build had used as much memory as the limit allows. Which limits can be seen differs by
operating system; the rule (`buildOutcome`) does not.

意味: 終わったビルドについて、シェルが知っていること。ビルドツールの終了ステータス（自分で終わらなかった
ときは「なし」）と、ビルドの間に達したと特定できた資源の上限（特定できなければ「なし」）。特定できる
ことは OS によって違うが、判定の規則（`buildOutcome`）は違わない。

例: ステータス 1 で、Windows の記録から、コンパイラの 1 つがメモリの上限に達していたと分かったビルド。 -/
structure BuildEnd where
  /-- 意味: ビルドツールの終了ステータス。自分で終わらなかったとき（止められた、異常終了した）は「なし」。 -/
  status : Option Nat
  /-- 意味: 達したと特定できた資源の上限。特定できなければ「なし」。 -/
  reached : Option LimitKind

/-- **The end of a run whose build has ended**; `none`: the build succeeded and the run goes
on. A limit that was identified is an interruption (5). A build that failed on its own,
without such a limit, is a project that cannot be used (3): the cause is not identified
further. A build tool that did not end by itself, without an identified limit, is a failure
of the processing (5).

The rule has no operating system among its arguments. The shell has the end for a reached limit
before it builds anything (`limitText`). Which of the cases it is — a status from 1 to 255 is
one of the build tool's own, any other end is none — is found by the shell (`workspace.rs`),
which ends as this rule says: a second writing of two constants, 3 and 5.

意味: ビルドが終わったときの、実行の終わり方。成功なら「なし」（実行は続く）。達した上限が特定できた
なら「上限による中断」（5）。上限が特定できず、ビルドが自分で失敗したなら「入力が使えない」（3）。
ビルドツールが自分で終わらなかったなら「処理の失敗」（5）。 -/
def buildOutcome (b : BuildEnd) (detail : String) : Option Outcome :=
  match b.status, b.reached with
  | some 0, _ => none
  | _, some k => some (.interrupted k)
  | some _, none => some (.input (.artifact detail))
  | none, none => some (.failed detail)

/-- 題名: 失敗したビルドの終了コードは、資源の上限への到達が特定できれば 5、特定できずビルドが自分で失敗したなら 3、自分で終わらなかったなら 5 である

**A failed build ends with 5 if a resource limit was identified, whatever the operating
system, and with 3 if it failed on its own and no limit was identified.**

変数:
* `b` — 終わったビルドについて分かっていること
* `detail` — ビルドの出力などの詳しい内容
* `o` — その実行の終わり方 -/
theorem buildOutcome_exit (b : BuildEnd) (detail : String) (o : Outcome)
    (h : buildOutcome b detail = some o) :
    (exitCode o = 5 ↔ b.reached ≠ none ∨ b.status = none) ∧
      (exitCode o = 3 ↔ b.reached = none ∧ b.status ≠ none) := by
  obtain ⟨s, r⟩ := b
  unfold buildOutcome at h
  split at h
  · cases h
  · cases h
    simp_all [exitCode, Outcome.exitClass, ExitClass.code]
  · cases h
    simp_all [exitCode, Outcome.exitClass, ExitClass.code]
  · cases h
    simp_all [exitCode, Outcome.exitClass, ExitClass.code]

/-- 題名: ビルドのあとに実行が続くのは、ビルドツールが成功で終わったとき、かつそのときに限る

A run goes on after a build exactly if the build tool ended with status 0.

変数:
* `b` — 終わったビルドについて分かっていること
* `detail` — ビルドの出力などの詳しい内容 -/
theorem buildOutcome_none_iff (b : BuildEnd) (detail : String) :
    buildOutcome b detail = none ↔ b.status = some 0 := by
  obtain ⟨s, r⟩ := b
  match s, r with
  | some 0, _ => simp [buildOutcome]
  | some (n + 1), none | some (n + 1), some _ => simp [buildOutcome]
  | none, none | none, some _ => simp [buildOutcome]

/-- **What the end of a run says when a limit was reached**, told apart by what is known:
the shell stopped a program at the limit, or a build failed by itself and the operating
system says that a program of it had reached the memory limit. In the second case that the
limit made the build fail is a conclusion, and the text says so.

意味: 上限に達したときに、実行の終わりが述べること。分かっている事実で分ける。シェルが上限で止めた
（`stopped`）か、ビルドが自分で失敗し、その中のプログラムがメモリの上限に達していたと OS の記録から
分かった（`buildFailed`）か。後者では、失敗の原因が上限であることは推定であり、文もそう述べる。 -/
inductive LimitSeen where
  | stopped
  | buildFailed
  deriving DecidableEq, Repr

/-- 意味: 上限に達したことを述べる文の初め。どの上限か、何が分かっていて、何が推定かを述べる。 -/
def limitText (limits : Limits) (k : LimitKind) (seen : LimitSeen) : String :=
  let limit := match k with
    | .time => "the time limit of " ++ toString limits.timeSeconds ++ " seconds (--time-limit)"
    | .memory =>
      "the memory limit of " ++ toString limits.memoryMegabytes ++ " megabytes (--memory-limit)"
  match seen with
  | .stopped => "interrupted: " ++ limit ++ " was exceeded; the run was stopped"
  | .buildFailed =>
    "interrupted: a program that the build of the Lean project had started reached " ++ limit ++
      ", and the build failed. Both were observed; that the build failed because of the limit is concluded from them, not observed"

/-- The output of an operation: the outcome, rendered in the requested format. -/
structure Output where
  format : Format
  outcome : Outcome

/-- 題名: 終了コードは、出力の形式（テキストか JSON か）に依らない

The exit code does not depend on the output format: text and JSON are two renderings
of one outcome. -/
theorem exit_format_independent (o : Outcome) (f g : Format) :
    exitCode (Output.mk f o).outcome = exitCode (Output.mk g o).outcome := rfl

/-! ### The combination is checked before anything is processed -/

/-- What the named combination ends the run with, if it cannot be processed: unsupported
if it is not in the list, unusable input if the compiled artifact was produced by another
framework or the compiled configuration states another dialect or engine. `none`: the run
proceeds.

意味: 呼び出しが明示した軸の組合せを、処理に入る前に確かめた結果。組合せが処理する組合せの一覧に
無ければ「対応範囲外」の結果、コンパイル済み成果物を作った枠組み `framework` が明示された枠組みと
違うか、コンパイル済みの実行設定 `cfg` が別の方言やエンジンを述べていれば「入力が使えない」の
結果になる。問題が無ければ（または呼び出しが組合せを指定する操作でなければ）結果は無く、処理に
進む。食い違いをどちらかに寄せて処理することはしない。

例: `--framework dbt` を指定したのに、読み取った成果物が Dataform のコンパイル結果なら、
「入力が使えない」。`--dialect googlesql` を指定したのに、コンパイル済みの設定の方言が
`postgresql` の場合も同じ。 -/
def combinationOutcome (inv : Invocation) (framework : Framework) (cfg : ExecConfig) :
    Option Outcome :=
  match inv.combination with
  | none => none
  | some k =>
    if k.supported then
      if parseFramework k.framework = some framework then
        if cfg.dialect = k.dialect ∧ cfg.engine = k.engine then none
        else some (.input (.combination k cfg.dialect cfg.engine))
      else some (.input (.framework k framework))
    else some (.unsupported (.combination k))

/-- 題名: 組合せの検査を通るのは、組合せが対応一覧にあり、成果物の枠組みと実行設定の方言・エンジンが指定と一致するときだけである

**未対応の組合せと、食い違った組合せは、推測で処理されない。** 処理に進むのは、明示された
組合せが処理する組合せの一覧にあり、読み取ったコンパイル済み成果物が明示された枠組みの作った
ものであり、読み取った実行設定の方言とエンジンが、明示されたものと一致するときだけである。

変数:
* `inv` — コマンドの呼び出し。例: `--framework dbt --dialect googlesql --engine bigquery` を指定した「要件検証」の呼び出し
* `framework` — 読み取ったコンパイル済み成果物を作った枠組み。例: dbt
* `cfg` — コンパイル済み成果物から読み取った実行設定。例: 方言 `googlesql`、エンジン `bigquery` の設定
* `k` — 呼び出しが明示した組合せ。例: （`dbt`、`googlesql`、`bigquery`） -/
theorem combination_checked (inv : Invocation) (framework : Framework) (cfg : ExecConfig)
    (h : combinationOutcome inv framework cfg = none)
    (k : Combination) (hk : inv.combination = some k) :
    k.supported = true ∧ parseFramework k.framework = some framework ∧
      cfg.dialect = k.dialect ∧ cfg.engine = k.engine := by
  unfold combinationOutcome at h
  rw [hk] at h
  cases hs : k.supported with
  | false => simp [hs] at h
  | true =>
    simp only [hs, ↓reduceIte] at h
    by_cases hf : parseFramework k.framework = some framework
    · by_cases hc : cfg.dialect = k.dialect ∧ cfg.engine = k.engine
      · exact ⟨rfl, hf, hc⟩
      · simp [hf, hc] at h
    · simp [hf] at h

/-- 題名: 対応一覧にある組合せでも、成果物を作った枠組みが指定と違えば、終了コード 3 で終わる

**枠組みの食い違いは「入力が使えない」で終わる。** 明示された組合せが処理する組合せの一覧に
あっても、読み取ったコンパイル済み成果物が別の枠組みで作られていれば、処理には進まず、
終了コードは 3 である。

変数:
* `inv` — コマンドの呼び出し。例: `--framework dbt` を指定した「要件検証」の呼び出し
* `framework` — 読み取ったコンパイル済み成果物を作った枠組み（明示された枠組みと違う）。例: Dataform
* `cfg` — コンパイル済み成果物から読み取った実行設定。例: 方言 `googlesql` の設定
* `k` — 呼び出しが明示した組合せ。例: （`dbt`、`googlesql`、`bigquery`）
* `o` — 組合せを確かめた結果として出た、操作の結果。例: 「入力が使えない」の結果 -/
theorem framework_mismatch_rejected (inv : Invocation) (framework : Framework)
    (cfg : ExecConfig) (k : Combination) (hk : inv.combination = some k)
    (hs : k.supported = true) (hne : parseFramework k.framework ≠ some framework) :
    ∃ o, combinationOutcome inv framework cfg = some o ∧ exitCode o = 3 := by
  unfold combinationOutcome
  rw [hk]
  simp only [hs, ↓reduceIte, hne]
  exact ⟨_, rfl, rfl⟩

/-- 題名: 組合せを理由に止めた実行は、一覧に無い組合せなら終了コード 4、一覧にあって食い違うなら 3 で終わる

**組合せを理由に処理を止めた実行は、対応範囲外（終了コード 4）か、入力が使えない（終了コード
3）で終わる。** 一覧に無い組合せは前者、コンパイル済み成果物を作った枠組みやコンパイル済みの
設定と食い違う組合せは後者である。

変数:
* `inv` — コマンドの呼び出し。例: `--dialect postgresql` を指定した「要件検証」の呼び出し
* `framework` — 読み取ったコンパイル済み成果物を作った枠組み。例: dbt
* `cfg` — コンパイル済み成果物から読み取った実行設定。例: 方言 `googlesql` の設定
* `o` — 組合せを確かめた結果として出た、操作の結果。例: 「対応範囲外」の結果
* `k` — 呼び出しが明示した組合せ。例: （`dbt`、`postgresql`、`bigquery`） -/
theorem combination_exit (inv : Invocation) (framework : Framework) (cfg : ExecConfig)
    (o : Outcome) (h : combinationOutcome inv framework cfg = some o) :
    ∃ k, inv.combination = some k ∧
      ((k.supported = false ∧ exitCode o = 4) ∨ (k.supported = true ∧ exitCode o = 3)) := by
  unfold combinationOutcome at h
  cases hk : inv.combination with
  | none => simp [hk] at h
  | some k =>
    refine ⟨k, rfl, ?_⟩
    rw [hk] at h
    cases hs : k.supported with
    | false =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact Or.inl ⟨rfl, rfl⟩
    | true =>
      simp only [hs, ↓reduceIte] at h
      by_cases hf : parseFramework k.framework = some framework
      · by_cases hc : cfg.dialect = k.dialect ∧ cfg.engine = k.engine
        · simp [hf, hc] at h
        · simp only [hf, hc, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact Or.inr ⟨rfl, rfl⟩
      · simp only [hf, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact Or.inr ⟨rfl, rfl⟩

/-! ## Self-description -/

/-- What `describe` tells about one operation. -/
structure OperationDoc where
  operation : Operation
  name : String
  required : List String
  optional : List String
  deriving DecidableEq, Repr

/-- 意味: 終了の大分類のすべて。`describe` が終了コードを説明するのに使う。 -/
def exitClasses : List ExitClass :=
  [.success, .notEstablished, .usage, .unusableInput, .unsupported, .failure]

/-- What to say of an assertion that a table names among its dependencies, for external AI (`Assist.Directive.stayWithinSupport`).

意味: 依存先に挙げられたアサーションについての文。依存は実行の順序だけを決め、アサーションが成り立つことは証明の前提にならない。
失敗したアサーションは後のテーブルを止めるので、検証のために依存を外してはならない。 -/
def assertionDependency : String :=
  "A table may depend on a Dataform assertion. The dependency decides the order of the run only: that the assertion holds is never a premise of a proof and replaces none. It is a protection, since a failing assertion stops the tables after it: never remove it to get a verification"

/-- The notes of the self-description: what a user of the command line has to know that
the tables do not say. Fixed sentences.

意味: `describe` 操作が答える注記。操作やオプションの表からは読み取れない、利用にあたって知って
おくべきことを、決まった文で述べる。信頼境界（Flowtract 自身が行うことと、利用者が与えた Lean の
コードが行うことの違い）と、資源の上限の既定値が暫定であることを含む。 -/
def usageNotes : List String :=
  ["--out names a directory, not a file (in `translate` too), and so does --save-result of `verify`.",
   "Flowtract itself does not modify its input files, writes outside its build area `.flowtract` only into the output directory that is named (and, for `upgrade --apply yes` only, `lakefile.toml` and `lean-toolchain` of the named project, and for `init` and `upgrade --apply yes` the compiled modules of the Flowtract Lean package, placed in `.lake/packages/flowtract-formal/.lake/build` of the project; `upgrade` first renames what was compiled there for another release, and deletes nothing), replaces an existing file there only with the explicit option or by generating again a generated file nobody changed (`init` never replaces one), communicates with nothing outside, and neither connects to a database nor runs SQL.",
   "`setup` is the operation that has something fetched: it starts elan or curl for the one Lean toolchain of this release, and writes into Flowtract's own directory for the user (the environment variable FLOWTRACT_HOME, otherwise `.local/share/flowtract` in the home directory of the user), or lets elan write that toolchain. It reads and changes no project, and `--plan yes` only shows what it would do.",
   "The operations verify, check, instruct and translate, and assess where a project is named, build the Lean project, so that Lean elaborates and runs the Lean code of the specification and of the proofs; docs runs the model generator, which loads the compiled Lean modules of the project. Flowtract does not restrict the side effects of that code and requires no isolation mechanism. Run these operations only on code you trust, or inside an isolated environment that you or your organization prepare.",
   "Isolation of the environment and logical soundness of proofs are different matters: the kernel check and the audit of axioms are applied in every environment.",
   "The default resource limits are provisional. Exceeding a limit or an interruption ends the run with exit code 5; it is neither a failed requirement nor a counterexample."]

/-- What `describe` tells: the operations with their options, the exit codes with their
classes, the default resource limits, and the notes.

意味: `describe` 操作が答える、コマンドライン自身の説明。操作とそのオプション、終了コードと
その意味（終了の大分類）、資源の上限の既定値、注記からなる。

例: 操作 12 個、終了コード 0〜5、既定の上限（時間とメモリ）、信頼境界についての注記。 -/
structure Description where
  /-- 意味: 操作それぞれの説明（名前、必須のオプション、任意のオプション）。 -/
  operations : List OperationDoc
  /-- 意味: 終了コードと、それが表す終了の大分類の組の一覧。 -/
  exitCodes : List (Nat × ExitClass)
  /-- 意味: 上限を指定しないときに適用される既定の上限。 -/
  defaultLimits : Limits
  /-- 意味: 利用にあたっての注記（信頼境界など）。 -/
  notes : List String
  deriving DecidableEq, Repr

/-- The description of the command line, computed from the same tables the parser and the
exit code use. -/
def describe : Description :=
  { operations := Operation.all.map fun o =>
      ⟨o, o.name, o.required.map Opt.name, o.optional.map Opt.name⟩
    exitCodes := exitClasses.map fun k => (k.code, k)
    defaultLimits := defaultLimits
    notes := usageNotes }

/-- 題名: 自己説明はどの操作も載せ、操作が受け付けるオプションは説明に載るものとちょうど一致する

**The description is complete and exact**: every operation is described, and an
option is accepted for an operation exactly when the description lists it. -/
theorem describe_complete (o : Operation) :
    ∃ d ∈ describe.operations, d.operation = o ∧ d.name = o.name ∧
      ∀ opt : Opt, opt ∈ o.allowed ↔ opt.name ∈ d.required ++ d.optional := by
  refine ⟨⟨o, o.name, o.required.map Opt.name, o.optional.map Opt.name⟩,
    List.mem_map.2 ⟨o, Operation.mem_all o, rfl⟩, rfl, rfl, fun opt => ?_⟩
  simp only [Operation.allowed, List.mem_append, List.mem_map]
  constructor
  · rintro (h | h)
    · exact Or.inl ⟨opt, h, rfl⟩
    · exact Or.inr ⟨opt, h, rfl⟩
  · rintro (⟨x, hx, hn⟩ | ⟨x, hx, hn⟩)
    · rw [← Opt.name_inj x opt hn]; exact Or.inl hx
    · rw [← Opt.name_inj x opt hn]; exact Or.inr hx

/-- 題名: describe の説明には、どの結果の終了コードもその大分類と組で載り、同じ終了コードが 2 回載ることは無い

**`describe` は、起こりうる終了コードをすべて、その意味とともに説明する。** どの結果の
終了コードも、その終了の大分類と組になって説明に載っており、同じ終了コードが二つの意味で載る
ことは無い。

変数:
* `o` — 操作の任意の結果。例: 時間の上限で中断された検証の結果 -/
theorem describe_exit_codes :
    (∀ o : Outcome, (exitCode o, o.exitClass) ∈ describe.exitCodes) ∧
      (describe.exitCodes.map (·.1)).Nodup := by
  refine ⟨fun o => ?_, by decide⟩
  show (o.exitClass.code, o.exitClass) ∈ exitClasses.map fun k => (k.code, k)
  exact List.mem_map.2 ⟨o.exitClass, by cases o.exitClass <;> simp [exitClasses], rfl⟩

end Flowtract.Cli
