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
  artifact in `project` and the current Lean specification. **Equivalence verification**
  (`equiv`) is a separate operation: the old and the new compiled artifacts are given
  explicitly (`old-project`, `new-project`), together with the directory of the
  specification and the target. Flowtract fetches no sources, chooses no commit and runs
  no compiler.
* The Lean specification may lie in the project itself or in another directory
  (`Invocation.requirementsRoot`); nothing requires either to be a Git repository.
* A requirement is **authored** without a pipeline: `instruct` for a new requirement
  takes the target, for an amendment also the directory of the specification (`taskOk`);
  `check` without a pipeline checks a requirement draft structurally. Flowtract takes no
  natural-language requirement text: how a requirement is arrived at is between people
  and the AI they use. Verification is a separate step.
* **Resource limits** are options with finite defaults defined here (`Limits`,
  `defaultLimits`, `Invocation.limits`): a time limit and a memory limit for every
  operation that runs a checker. There is no configuration file and no value that means
  "unlimited" (`limits_positive`); a value that is not a positive number is a usage error
  (`limits_given`).
* An existing file is replaced only with the explicit option `overwrite`
  (`Effects.no_overwrite_unless_explicit`).
* There is no operation that approves, signs off or records a review, none that decides
  whether something may be released, and none that reaches a database: approval, release
  and access control belong to the systems an organization already uses.
* `Outcome` is what an operation produces; `exitCode` maps it to the process exit code
  through its exit class (`ExitClass`):

  | code | class | when |
  |---|---|---|
  | 0 | success | a delivered answer; an acceptable product; a requirement verification in which every proposition is proved and the integrity of input and evidence is confirmed; an established equivalence |
  | 1 | not established | the verification was decided on usable input inside the supported range, and a proposition is not proved or refuted (or there is none); the equivalence is not established for lack of a valid proof; a product with problems |
  | 2 | usage | the invocation itself is wrong |
  | 3 | unusable input | artifacts missing, unreadable or inconsistent; evidence that does not belong to the run |
  | 4 | unsupported | closure, function, configuration or environment outside the supported range |
  | 5 | failure | a tool failed, or the run was interrupted by a resource limit |

  The classes have pairwise different codes (`ExitClass.code_inj`); 0 means success and
  nothing else (`exit_zero_iff`); a failed or interrupted run carries no report, so it is
  never a success and never shows a proved proposition (`exit_five_iff`). The exit code
  does not depend on the output format (`exit_format_independent`): human-readable and
  machine-readable output are two renderings of the same outcome. What a calling system
  accepts is its own decision; Flowtract reports and decides no release.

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
  deriving DecidableEq, Repr

/-- The kinds of work an external AI does with Flowtract (see `Flowtract.Assist`). -/
inductive Task where
  /-- Write a new requirement in Lean: propositions and assumptions. -/
  | formalize
  /-- Add to, change or retire parts of an existing requirement.

  意味: 外部の AI が行う作業の種類の一つ「要件の改訂」。既にある要件に、追加、変更、廃止を行う。

  例: テーブル `sales_daily` の現在の要件に、新しい条件を一つ書き足す作業。 -/
  | amend
  /-- Produce a proof: of a proposition of the specification, or of the preservation
  statement of an equivalence verification. -/
  | prove
  /-- Check a product and correct it from the reported errors. -/
  | repair
  deriving DecidableEq, Repr

/-- 意味: コマンドラインで選べる操作（サブコマンド）の種類。説明、作業指示、検査、要件検証、
等価性検証、カタログ生成、カタログの組み立ての七つ。

例: `flowtract verify ...` と打ったときの操作は「要件検証」。 -/
inductive Operation where
  /-- Describe the command line itself: operations, options, exit codes, default limits. -/
  | describe
  /-- Give the work package of a task: instruction, inputs, definitions, schema,
  destination, check. -/
  | instruct
  /-- Check a product without deciding a verification: a requirement draft structurally
  (no pipeline and no proof is needed), or proof evidence against the generated goals of a
  selected pipeline or of a selected pair of versions. -/
  | check
  /-- Decide the requirement verification and report. -/
  | verify
  /-- Decide the equivalence verification of an old and a new version, both given
  explicitly, and report.

  意味: 操作「等価性検証」。明示的に与えた旧い版と新しい版のコンパイル済み成果物について、
  明示された前提と観測範囲のもとで出力が一致するかを判定し、報告する。要件検証とは別の操作で
  ある。 -/
  | equiv
  /-- Generate the catalog data of the requirements of one project (`Flowtract.Catalog`).
  Needs no proof and no AI. -/
  | docs
  /-- Assemble generated catalog data of one or more projects into one self-contained
  file that is read in a browser. Reads only generated catalog data; processes no Lean
  source and publishes nothing. -/
  | docsSite
  deriving DecidableEq, Repr

def Operation.all : List Operation :=
  [.describe, .instruct, .check, .verify, .equiv, .docs, .docsSite]

theorem Operation.mem_all (o : Operation) : o ∈ Operation.all := by
  cases o <;> simp [Operation.all]

/-- 意味: 操作をコマンドラインで指定するときの語（綴り）。

例: 「要件検証」の語は `verify`、「等価性検証」の語は `equiv`、「カタログの組み立て」の語は
`docs-site`。 -/
def Operation.name : Operation → String
  | .describe => "describe"
  | .instruct => "instruct"
  | .check => "check"
  | .verify => "verify"
  | .equiv => "equiv"
  | .docs => "docs"
  | .docsSite => "docs-site"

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
  /-- Directory of the Dataform / dbt project (with its official compiled artifact). -/
  | project
  /-- Directory of the old version of the project, with its official compiled artifact
  (equivalence verification).

  意味: 等価性検証で比べる旧い版のプロジェクトのディレクトリ（その公式のコンパイル済み成果物を
  含む）を指定するオプション。例: `--old-project build/v11`。 -/
  | oldProject
  /-- Directory of the new version of the project, with its official compiled artifact
  (equivalence verification).

  意味: 等価性検証で比べる新しい版のプロジェクトのディレクトリ（その公式のコンパイル済み成果物を
  含む）を指定するオプション。例: `--new-project build/v12`。 -/
  | newProject
  /-- Directory of the Lean specification; the project itself if absent. -/
  | requirements
  | target
  | task
  /-- The product to check or to repair. -/
  | artifact
  | format
  /-- Directory of the requirement artifacts to compare with (difference view). -/
  | baseline
  /-- Directory with stored verification reports and evidence to show. -/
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
  deriving DecidableEq, Repr

def Opt.all : List Opt :=
  [.framework, .dialect, .engine, .project, .oldProject, .newProject, .requirements, .target,
   .task, .artifact, .format, .baseline, .results, .catalogs, .out, .overwrite, .timeLimit,
   .memoryLimit]

theorem Opt.mem_all (o : Opt) : o ∈ Opt.all := by
  cases o <;> simp [Opt.all]

/-- 意味: オプションをコマンドラインで指定するときの名前（綴り）。

例: 「出力ディレクトリ」のオプションの名前は `out`、「旧い版のプロジェクト」は `old-project`。 -/
def Opt.name : Opt → String
  | .framework => "framework"
  | .dialect => "dialect"
  | .engine => "engine"
  | .project => "project"
  | .oldProject => "old-project"
  | .newProject => "new-project"
  | .requirements => "requirements"
  | .target => "target"
  | .task => "task"
  | .artifact => "artifact"
  | .format => "format"
  | .baseline => "baseline"
  | .results => "results"
  | .catalogs => "catalogs"
  | .out => "out"
  | .overwrite => "overwrite"
  | .timeLimit => "time-limit"
  | .memoryLimit => "memory-limit"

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
def pipelineOpts : List Opt := axisOpts ++ [.project, .target]

/-- The options an operation needs to say which two versions it compares.

意味: 比べる二つの版を指すのに要るオプション。三つの軸、旧い版と新しい版のプロジェクトの
ディレクトリ、対象、仕様のディレクトリ。 -/
def equivOpts : List Opt := axisOpts ++ [.oldProject, .newProject, .target, .requirements]

/-- The options that set the resource limits. -/
def limitOpts : List Opt := [.timeLimit, .memoryLimit]

/-- Options that must be given. -/
def Operation.required : Operation → List Opt
  | .describe => []
  | .instruct => [.task]
  | .check => [.artifact]
  | .verify => pipelineOpts
  | .equiv => equivOpts
  | .docs => [.requirements, .out]
  | .docsSite => [.catalogs, .out]

/-- Options that may be given in addition. -/
def Operation.optional : Operation → List Opt
  | .describe => [.format]
  | .instruct =>
    axisOpts ++ [.project, .oldProject, .newProject, .target, .requirements, .artifact, .format]
  | .check =>
    axisOpts ++ [.project, .oldProject, .newProject, .target, .requirements, .format] ++ limitOpts
  | .verify => [.requirements, .format, .out, .overwrite] ++ limitOpts
  | .equiv => [.format, .out, .overwrite] ++ limitOpts
  | .docs => [.project, .framework, .baseline, .results, .overwrite] ++ limitOpts
  | .docsSite => [.overwrite]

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
  /-- `instruct` and `check` name one pipeline completely, a pair of versions completely,
  or neither; and `instruct` is given what its task needs. -/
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
  if v = "human" then some .human else if v = "json" then some .json else none

def parseTask (v : String) : Option Task :=
  if v = "formalize" then some .formalize
  else if v = "amend" then some .amend
  else if v = "prove" then some .prove
  else if v = "repair" then some .repair
  else none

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

/-- Values of options with a fixed set of values must be one of them, a limit must be a
positive number, and an empty value is never accepted. The values of the three axes are
names: whether the named combination is supported is not a question of usage but an
outcome of its own (`combinationOutcome`). -/
def valueOk (o : Opt) (v : String) : Bool :=
  v != "" &&
    match o with
    | .format => (parseFormat v).isSome
    | .task => (parseTask v).isSome
    | .overwrite => v == "yes"
    | .timeLimit | .memoryLimit => (parseLimit v).isSome
    | _ => true

/-- What the options of an invocation select.

意味: 呼び出しのオプションが何を指しているか。何も指していない、一つのパイプラインを指している、
比べる二つの版を指している、のどれか。

例: 三つの軸、`project`、`target` をすべて指定した呼び出しは「一つのパイプライン」。 -/
inductive Selection where
  /-- 意味: パイプラインも、比べる二つの版も指していない（要件の下書きだけを扱う）。 -/
  | none
  /-- 意味: 一つのパイプラインを、要るオプションをすべて指定して指している。 -/
  | pipeline
  /-- 意味: 比べる旧い版と新しい版を、要るオプションをすべて指定して指している。 -/
  | equivalence
  deriving DecidableEq, Repr

/-- What the given options select: nothing, one pipeline (all of `pipelineOpts`, no old or
new project), or a pair of versions (all of `equivOpts`, no single project). Anything in
between selects nothing validly.

意味: 指定されたオプションの集まりが何を指しているかを決める。軸もプロジェクトも一つも指定して
いなければ「なし」、一つのパイプラインに要るものがすべてあり旧い版・新しい版の指定が無ければ
「パイプライン」、二つの版に要るものがすべてあり単独のプロジェクトの指定が無ければ「二つの版」。
それ以外（中途半端な指定や、両方の混在）は決められない。

例: `framework` だけを指定し `project` を指定しない集まりは、決められない。 -/
def selectionOf (gs : List Opt) : Option Selection :=
  if (axisOpts ++ [Opt.project, Opt.oldProject, Opt.newProject]).all (!gs.contains ·) then some .none
  else if pipelineOpts.all gs.contains && !gs.contains .oldProject && !gs.contains .newProject
  then some .pipeline
  else if equivOpts.all gs.contains && !gs.contains .project then some .equivalence
  else none

/-- What a task needs to be told. A **new** requirement is written for a target: no
pipeline, no verification request. **Amending** needs, in addition, the directory that
holds the current specification. Proving is about one pipeline or about a pair of
versions. Repairing is about one product. -/
def taskOk (t : Task) (gs : List Opt) (sel : Selection) : Bool :=
  match t with
  | .formalize => gs.contains .target
  | .amend => gs.contains .target && gs.contains .requirements
  | .prove => sel != .none
  | .repair => gs.contains .artifact

/-- The task an option list names, if it names a valid one. -/
def taskOf (opts : List (Opt × String)) : Option Task :=
  (opts.find? fun x => x.1 == .task).bind fun x => parseTask x.2

/-- `instruct` and `check` select a pipeline completely, a pair of versions completely,
or neither; `instruct` is given what its task needs. `check` without a selection checks a
requirement draft. -/
def selectionOk (op : Operation) (opts : List (Opt × String)) : Bool :=
  let gs := opts.map (·.1)
  match op with
  | .instruct =>
    match selectionOf gs with
    | none => false
    | some sel =>
      match taskOf opts with
      | some t => taskOk t gs sel
      | none => true
  | .check => (selectionOf gs).isSome
  | _ => true

/-- The violations of the contract, in a fixed order. -/
def violations (op : Operation) (opts : List (Opt × String)) : List UsageError :=
  let gs := opts.map (·.1)
  (gs.filter (!op.allowed.contains ·)).map .notApplicable ++
  (Opt.all.filter (fun o => decide (1 < gs.count o))).map .duplicateOption ++
  (op.required.filter (!gs.contains ·)).map .missingOption ++
  (opts.filter (fun x => !valueOk x.1 x.2)).map (fun x => .invalidValue x.1 x.2) ++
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
パイプライン（または比べる二つの版）の指定が全部そろっているか全くないかのどちらかであること。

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
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨fun x hx => ?_, ?_, fun o ho => ?_, fun x hx => ?_, ?_⟩
    · have := h1 x.1 (List.mem_map_of_mem hx)
      simpa using this
    · exact (count_le_one_iff_nodup _).1 fun a => h2 a (Opt.mem_all a)
    · have := h3 o ho
      simpa using this
    · have := h4 x hx
      simpa using this
    · cases hs : selectionOk op opts
      · exact absurd hs (by simpa using h5)
      · rfl
  · intro hw
    refine ⟨⟨⟨⟨fun o ho => ?_, fun a _ => ?_⟩, fun o ho => ?_⟩, fun x hx => ?_⟩, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ho
      simpa using hw.applicable x hx
    · exact (count_le_one_iff_nodup _).2 hw.unique a
    · simpa using hw.complete o ho
    · simpa using hw.values x hx
    · simp [hw.selection]

/-- **`parse` accepts exactly the well-formed inputs**: the operation word names an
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

/-- An unknown operation word is rejected.

変数:
* `raw` — 操作の語がどの操作の語とも一致しない入力。例: 操作の語が `verfy` の入力
* `o` — 任意の操作（どの操作の語も入力の語と一致しない）。例: 「要件検証」（語は `verify`）
* `inv` — 任意のコマンドの呼び出し（入力がこれとして受け付けられることはない）。例: 「要件検証」の呼び出し -/
theorem unknown_operation_rejected (raw : Raw) (h : ∀ o : Operation, o.name ≠ raw.operation)
    (inv : Invocation) : parse raw ≠ .ok inv := fun hp =>
  h inv.operation ((parse_ok_iff raw inv).1 hp).1.symm

/-- An unknown option is rejected, wherever it stands.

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

/-- An accepted invocation gives every option at most one value: there is no "last one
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

/-- The output format; human-readable if none is given. -/
def Invocation.format (inv : Invocation) : Format :=
  ((inv.get .format).bind parseFormat).getD .human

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

/-- The limits that apply when the invocation names none. The values are provisional:
they are fixed when the product is implemented and its performance is measured.

意味: 呼び出しが上限を指定しないときに使う既定の上限。有限の値である。値そのものは暫定で、製品の
実装と性能の測定の段階で決める。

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

/-- **どの呼び出しにも、有限で正の上限が適用される。** 時間の上限もメモリの上限も 0 より大きい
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

/-- **上限を指定しない呼び出しには、既定の上限が適用される。**

変数:
* `inv` — 時間の上限もメモリの上限も指定していない呼び出し。例: `flowtract verify` を上限のオプションなしで呼んだもの -/
theorem limits_default (inv : Invocation) (ht : inv.get .timeLimit = none)
    (hm : inv.get .memoryLimit = none) : inv.limits = defaultLimits := by
  simp [Invocation.limits, ht, hm, defaultLimits]

/-- **受け付けた呼び出しで指定された上限は、正の数として読め、その値がそのまま適用される。**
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

/-- A target is accepted only if the name denotes exactly one node; an ambiguous name is
reported with all its candidates and never resolved by a rule of preference.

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

/-! ## The three axes: framework, SQL dialect, execution engine -/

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

/-- A supported combination names a known framework and exactly the dialect and the
engine the formal semantics is given for.

変数:
* `k` — 処理する組合せの一覧にある組合せ。例: （`dbt`、`googlesql`、`bigquery`） -/
theorem supported_combination (k : Combination) (h : k.supported = true) :
    (parseFramework k.framework).isSome = true ∧ k.dialect = supportedDialect ∧
      k.engine = supportedEngine := by
  simp only [Combination.supported, supportedCombinations, List.contains_iff_mem,
    List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact ⟨by decide, rfl, rfl⟩

/-- **要件検証と等価性検証の呼び出しは、三つの軸をすべて明示している。** 整っている呼び出しなら、
枠組み・方言・実行エンジンの組合せが必ず決まる。

変数:
* `inv` — 整っている、要件検証または等価性検証の呼び出し。例: `flowtract verify --framework dbt --dialect googlesql --engine bigquery --project . --target sales_daily`
* `k` — その呼び出しが明示した組合せ。例: （`dbt`、`googlesql`、`bigquery`） -/
theorem verify_names_combination (inv : Invocation) (hw : WellFormed inv)
    (hop : inv.operation = .verify ∨ inv.operation = .equiv) :
    ∃ k, inv.combination = some k := by
  have hreq : ∀ o ∈ axisOpts, o ∈ inv.operation.required := by
    intro o ho
    rcases hop with h | h <;> rw [h] <;>
      simp only [Operation.required, pipelineOpts, equivOpts, List.mem_append] <;> exact Or.inl ho
  obtain ⟨f, hf⟩ := lookup_of_mem (hw.complete .framework (hreq _ (by simp [axisOpts])))
  obtain ⟨d, hd⟩ := lookup_of_mem (hw.complete .dialect (hreq _ (by simp [axisOpts])))
  obtain ⟨e, he⟩ := lookup_of_mem (hw.complete .engine (hreq _ (by simp [axisOpts])))
  exact ⟨⟨f, d, e⟩, by simp [Invocation.combination, Invocation.get, hf, hd, he]⟩

/-- **受け付けた要件検証の呼び出しは、現行のコンパイル成果物だけを指し、受け付けた等価性検証の
呼び出しは、新旧のコンパイル成果物を両方とも明示している。** 要件検証は `project` を持ち、
`old-project` も `new-project` も持たない。等価性検証は `old-project` と `new-project` を
持ち、`project` を持たない。

変数:
* `raw` — コマンドラインに打たれたままの入力。例: 操作の語 `verify` と `(project, .)` などの組の並び
* `inv` — その入力から得られるコマンドの呼び出し。例: 対象 `sales_daily` を指定した「要件検証」の呼び出し -/
theorem compiled_artifacts_named (raw : Raw) (inv : Invocation) (h : parse raw = .ok inv) :
    (inv.operation = .verify →
      (∃ v, inv.get .project = some v) ∧ inv.get .oldProject = none ∧
        inv.get .newProject = none) ∧
    (inv.operation = .equiv →
      (∃ v, inv.get .oldProject = some v) ∧ (∃ v, inv.get .newProject = some v) ∧
        inv.get .project = none) := by
  obtain ⟨_, _, hw⟩ := (parse_ok_iff raw inv).1 h
  have absent : ∀ o, o ∉ inv.operation.allowed → inv.get o = none := by
    intro o ho
    cases hg : inv.get o with
    | none => rfl
    | some v => exact absurd (hw.applicable _ (lookup_mem hg)) ho
  have present : ∀ o, o ∈ inv.operation.required → ∃ v, inv.get o = some v := fun o ho =>
    lookup_of_mem (hw.complete o ho)
  constructor
  · intro hop
    rw [hop] at absent present
    exact ⟨present _ (by decide), absent _ (by decide), absent _ (by decide)⟩
  · intro hop
    rw [hop] at absent present
    exact ⟨present _ (by decide), present _ (by decide), absent _ (by decide)⟩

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
処理する組合せの一覧に無いか、非信頼のプログラムを隔離して処理する仕組みをこの環境で強制
できないかのどちらか。

例: 方言に `postgresql` を指定した呼び出し。 -/
inductive UnsupportedError where
  /-- 意味: 明示された組合せ `k` が、処理する組合せの一覧に無い。 -/
  | combination (k : Combination)
  /-- 意味: Lean のソースや証明の成果物を隔離して処理する仕組みを、この環境では強制できない。
  その場合は処理しない。 -/
  | isolationUnavailable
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
  対応範囲外であることは、検証の報告の中で報告される（その場合の結果は `verified` か `compared`）。

  例: 処理する組合せの一覧に無い方言を指定した呼び出し。 -/
  | unsupported (e : UnsupportedError)
  /-- A tool failed; nothing is concluded.

  意味: 操作の結果の一つ「処理の失敗」。検査に使うツールが失敗し、何も結論していない。報告は
  伴わない。`detail` は失敗の内容。

  例: 証明検査プログラムが異常終了した。 -/
  | failed (detail : String)
  /-- The run was stopped by a resource limit; nothing is concluded.

  意味: 操作の結果の一つ「上限による中断」。資源の上限 `limit` を超えたので実行を止めた。報告は
  伴わず、どの命題も証明済みとはしない。

  例: 時間の上限 600 秒を超えた検証。 -/
  | interrupted (limit : LimitKind)
  /-- A requirement verification was decided; the report says how.

  意味: 操作の結果の一つ「要件検証の判定が出た」。成立したかどうかと、その内訳は報告 `report` に
  書かれる。

  例: `verify` が判定を出し、「成立しない」とその理由を報告した。 -/
  | verified (report : Report)
  /-- An equivalence verification was decided; the report says how.

  意味: 操作の結果の一つ「等価性検証の判定が出た」。成立したかどうかと、その内訳は報告 `report`
  に書かれる。

  例: `equiv` が判定を出し、「成立」と報告した。 -/
  | compared (report : EquivReport)
  /-- A product was checked: the diagnostics found (none = acceptable). -/
  | checked (problems : Nat)
  /-- An answer was delivered (description, work package, catalog). -/
  | delivered

/-- 意味: 操作の結果から決まる終了の大分類。答えを届けた・問題の無い成果物は「成功」、判定の出た
検証は報告から決まる分類、問題のある成果物は「成立しない」、呼び出し方の誤り・使えない入力・
対応範囲外はそれぞれの分類、ツールの失敗と上限による中断は「失敗」。

例: 時間の上限で中断された検証の大分類は「失敗」。 -/
def Outcome.exitClass : Outcome → ExitClass
  | .usage _ => .usage
  | .input _ => .unusableInput
  | .unsupported _ => .unsupported
  | .failed _ => .failure
  | .interrupted _ => .failure
  | .verified report => report.exitClass
  | .compared report => report.exitClass
  | .checked n => if n = 0 then .success else .notEstablished
  | .delivered => .success

/-- 意味: 操作の結果から決まるプロセスの終了コード。終了の大分類のコードである（成功 0、
成立しない 1、呼び出し方の誤り 2、入力が使えない 3、対応範囲外 4、失敗と中断 5）。

例: `verify` で未証明の命題が残ったときの終了コードは 1。コンパイル成果物が読めなかったときは 3。 -/
def exitCode (o : Outcome) : Nat := o.exitClass.code

/-- **Exit code 0 means success and nothing else**: an established requirement
verification, an established equivalence verification, a product without a problem, or a
delivered answer.

This is a statement about an outcome value. For an outcome that carries a report it says
that the conditions listed in that report all hold; that the report is the one computed
from the checkers and the request — and therefore that exit code 0 means the verification
is established — holds for the outcomes built by `verifyOutcome` and `equivOutcome`
(`exit_verify`, `exit_equiv`). That the product builds its outcomes of `verify` and
`equiv` by exactly these two functions is an obligation on the product
(`OBL-CLI-006`, `OBL-CLI-007` in `Flowtract.Obligations`), not a theorem about every
value of `Outcome`.

変数:
* `o` — 操作の結果。例: 成立した要件検証の報告を伴う結果
* `r` — 要件検証の報告。例: 条件がすべて成立と並んだ報告
* `r#2` — 等価性検証の報告。例: 条件がすべて成立と並んだ報告 -/
theorem exit_zero_iff (o : Outcome) :
    exitCode o = 0 ↔
      o = .delivered ∨ (∃ r, o = .verified r ∧ r.established = true) ∨
        (∃ r, o = .compared r ∧ r.established = true) ∨ o = .checked 0 := by
  show o.exitClass.code = ExitClass.success.code ↔ _
  rw [ExitClass.code_inj]
  cases o with
  | usage e => simp [Outcome.exitClass]
  | input e => simp [Outcome.exitClass]
  | unsupported e => simp [Outcome.exitClass]
  | failed d => simp [Outcome.exitClass]
  | interrupted k => simp [Outcome.exitClass]
  | verified r => simp [Outcome.exitClass, Report.exitClass_success_iff]
  | compared r => simp [Outcome.exitClass, EquivReport.exitClass_success_iff]
  | checked n => cases n <;> simp [Outcome.exitClass]
  | delivered => simp [Outcome.exitClass]

/-- The outcome of deciding a requirement verification: its report.

意味: 要件検証を判定する操作の結果。その判定について作られた報告を伴う「要件検証の判定が出た」
という結果になる。

例: `verify` の実行で、検証の依頼について作られた報告を伴う結果。 -/
def verifyOutcome (c : Checkers) (r : Request) : Outcome :=
  .verified (mkReport c r)

/-- The outcome of deciding an equivalence verification: its report.

意味: 等価性検証を判定する操作の結果。その判定について作られた報告を伴う「等価性検証の判定が
出た」という結果になる。

例: `equiv` の実行で、等価性検証の依頼について作られた報告を伴う結果。 -/
def equivOutcome (c : Checkers) (q : EquivRequest) : Outcome :=
  .compared (mkEquivReport c q)

/-- **要件検証の終了コードが 0 になるのは、検証が成立したとき、かつそのときに限る。** すなわち、
仕様の命題がすべて証明済みで、入力と証拠の整合も確かめられたときだけである。

変数:
* `c` — 判定に使う検査の一式（証明の検査、監査、依存グラフの読み取りなど）。例: 製品が実装する検査の一式
* `r` — 検証の依頼。例: 対象テーブル `sales_daily` について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem exit_verify (c : Checkers) (r : Request) :
    exitCode (verifyOutcome c r) = 0 ↔ verify c r = true := by
  show (mkReport c r).exitClass.code = ExitClass.success.code ↔ _
  rw [ExitClass.code_inj, Report.exitClass_success_iff, mkReport_established]

/-- **等価性検証の終了コードが 0 になるのは、等価性検証が成立したとき、かつそのときに限る。**

変数:
* `c` — 判定に使う検査の一式。例: 製品が実装する検査の一式
* `q` — 等価性検証の依頼。例: sales_daily について旧い版 v11 と新しい版 v12 を比べる依頼 -/
theorem exit_equiv (c : Checkers) (q : EquivRequest) :
    exitCode (equivOutcome c q) = 0 ↔ equivalent c q = true := by
  show (mkEquivReport c q).exitClass.code = ExitClass.success.code ↔ _
  rw [ExitClass.code_inj, EquivReport.exitClass_success_iff, mkEquivReport_established]

/-- **要件検証の終了コードが 1 になるのは、入力が使え、処理が対応範囲内にあり、それでも証明が
足りないとき、かつそのときに限る。** 仕様に命題が一つも無いか、結果が「証明済み」でない命題が
ある。入力の不備（終了コード 3）や対応範囲外（終了コード 4）は、1 にならない。

変数:
* `c` — 判定に使う検査の一式。例: 製品が実装する検査の一式
* `r` — 検証の依頼。例: 対象テーブル `sales_daily` について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題のうち、結果が「証明済み」でないもの。例: 証明が時間切れで終わった要件 REQ-SALES-02 の事後条件 -/
theorem exit_verify_one_iff (c : Checkers) (r : Request) :
    exitCode (verifyOutcome c r) = 1 ↔
      r.spec.WellFormed ∧ r.spec.target = r.target ∧
      c.spec r.spec.specDigest r.target = some r.spec ∧ BindingsValid r ∧
      VersionValid c r.spec.target r.impl.version r.closureOrder ∧
      closureStatus c r.impl.version = .supported ∧ TypesValid c r ∧
      (r.spec.propositions = [] ∨ ∃ p ∈ r.spec.propositions, rowResult c r p ≠ .proved) := by
  rw [← exit_notEstablished_iff]
  show (mkReport c r).exitClass.code = ExitClass.notEstablished.code ↔ _
  rw [ExitClass.code_inj]

/-- A wrong invocation, unusable input, unsupported processing, a tool failure and an
interruption each have their fixed non-zero code.

変数:
* `e` — 呼び出し方の誤り。例: 必須のオプション `target` の不足
* `i` — 入力が使えない理由。例: 指定した対象の名前に当たるノードがない
* `u` — 対応範囲外である理由。例: 処理する組合せの一覧に無い方言の指定
* `d` — ツールの失敗の内容。例: 証明検査プログラムの異常終了
* `k` — 超えた上限の種類。例: 時間 -/
theorem exit_classes (e : UsageError) (i : InputError) (u : UnsupportedError) (d : String)
    (k : LimitKind) :
    exitCode (.usage e) = 2 ∧ exitCode (.input i) = 3 ∧ exitCode (.unsupported u) = 4 ∧
      exitCode (.failed d) = 5 ∧ exitCode (.interrupted k) = 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **終了コード 2 は、呼び出し方の誤りだけを表す。**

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
  | verified r => simp [Outcome.exitClass, r.exitClass_decided.1]
  | compared r => simp [Outcome.exitClass, r.exitClass_decided.1]
  | checked n => cases n <;> simp [Outcome.exitClass]
  | delivered => simp [Outcome.exitClass]

/-- **終了コード 5 は、ツールの失敗と、資源の上限による中断だけを表す。** どちらの結果も報告を
伴わない。したがって、失敗した実行や中断された実行が成功（終了コード 0）になることは無く、
命題を証明済みと示すことも無い。逆に、報告を伴う結果の終了コードが 5 になることは無い。

変数:
* `o` — 操作の結果。例: 時間の上限で中断された検証の結果
* `d` — ツールの失敗の内容。例: 証明検査プログラムの異常終了
* `k` — 超えた上限の種類。例: 時間 -/
theorem exit_five_iff (o : Outcome) :
    exitCode o = 5 ↔ (∃ d, o = .failed d) ∨ ∃ k, o = .interrupted k := by
  show o.exitClass.code = ExitClass.failure.code ↔ _
  rw [ExitClass.code_inj]
  cases o with
  | usage e => simp [Outcome.exitClass]
  | input e => simp [Outcome.exitClass]
  | unsupported e => simp [Outcome.exitClass]
  | failed d => simp [Outcome.exitClass]
  | interrupted k => simp [Outcome.exitClass]
  | verified r => simp [Outcome.exitClass, r.exitClass_decided.2]
  | compared r => simp [Outcome.exitClass, r.exitClass_decided.2]
  | checked n => cases n <;> simp [Outcome.exitClass]
  | delivered => simp [Outcome.exitClass]

/-- The output of an operation: the outcome, rendered in the requested format. -/
structure Output where
  format : Format
  outcome : Outcome

/-- The exit code does not depend on the output format: text and JSON are two renderings
of one outcome. -/
theorem exit_format_independent (o : Outcome) (f g : Format) :
    exitCode (Output.mk f o).outcome = exitCode (Output.mk g o).outcome := rfl

/-! ### The combination is checked before anything is processed -/

/-- What the named combination ends the run with, if it cannot be processed: unsupported
if it is not in the list, unusable input if a compiled artifact was produced by another
framework or a compiled configuration states another dialect or engine. `none`: the run
proceeds.

意味: 呼び出しが明示した軸の組合せを、処理に入る前に確かめた結果。組合せが処理する組合せの一覧に
無ければ「対応範囲外」の結果、コンパイル済み成果物を作った枠組み `frameworks` のどれかが明示
された枠組みと違うか、コンパイル済みの実行設定 `cfgs` のどれかが別の方言やエンジンを述べて
いれば「入力が使えない」の結果になる。問題が無ければ（または呼び出しが組合せを指定する操作で
なければ）結果は無く、処理に進む。食い違いをどちらかに寄せて処理することはしない。

例: `--framework dbt` を指定したのに、読み取った成果物が Dataform のコンパイル結果なら、
「入力が使えない」。`--dialect googlesql` を指定したのに、コンパイル済みの設定の方言が
`postgresql` の場合も同じ。 -/
def combinationOutcome (inv : Invocation) (frameworks : List Framework)
    (cfgs : List ExecConfig) : Option Outcome :=
  match inv.combination with
  | none => none
  | some k =>
    if k.supported then
      match frameworks.find? fun f => parseFramework k.framework != some f with
      | some f => some (.input (.framework k f))
      | none =>
        match cfgs.find? fun cfg => !(cfg.dialect == k.dialect && cfg.engine == k.engine) with
        | none => none
        | some cfg => some (.input (.combination k cfg.dialect cfg.engine))
    else some (.unsupported (.combination k))

/-- **未対応の組合せと、食い違った組合せは、推測で処理されない。** 処理に進むのは、明示された
組合せが処理する組合せの一覧にあり、読み取ったどのコンパイル済み成果物も明示された枠組みが
作ったものであり、読み取ったどの実行設定の方言とエンジンも、明示されたものと一致するときだけ
である。

変数:
* `inv` — コマンドの呼び出し。例: `--framework dbt --dialect googlesql --engine bigquery` を指定した「要件検証」の呼び出し
* `frameworks` — 読み取ったコンパイル済み成果物それぞれを作った枠組みの一覧（等価性検証では新旧の二つ）。例: dbt 一つ
* `cfgs` — コンパイル済み成果物から読み取った実行設定の一覧（等価性検証では新旧の二つ）。例: 方言 `googlesql`、エンジン `bigquery` の設定一つ
* `k` — 呼び出しが明示した組合せ。例: （`dbt`、`googlesql`、`bigquery`）
* `f` — 読み取った成果物を作った枠組みの任意の一つ。例: 新しい版の成果物を作った dbt
* `cfg` — 読み取った実行設定の任意の一つ。例: 新しい版の実行設定 -/
theorem combination_checked (inv : Invocation) (frameworks : List Framework)
    (cfgs : List ExecConfig) (h : combinationOutcome inv frameworks cfgs = none)
    (k : Combination) (hk : inv.combination = some k) :
    k.supported = true ∧ (∀ f ∈ frameworks, parseFramework k.framework = some f) ∧
      ∀ cfg ∈ cfgs, cfg.dialect = k.dialect ∧ cfg.engine = k.engine := by
  unfold combinationOutcome at h
  rw [hk] at h
  cases hs : k.supported with
  | false => simp [hs] at h
  | true =>
    simp only [hs, ↓reduceIte] at h
    cases hfw : frameworks.find? fun f => parseFramework k.framework != some f with
    | some x => simp only [hfw, reduceCtorEq] at h
    | none =>
      simp only [hfw] at h
      refine ⟨rfl, fun f hf => ?_, fun cfg hcfg => ?_⟩
      · have := List.find?_eq_none.1 hfw f hf
        simpa using this
      · cases hf : cfgs.find? fun cfg => !(cfg.dialect == k.dialect && cfg.engine == k.engine) with
        | some x => simp only [hf, reduceCtorEq] at h
        | none =>
          have := List.find?_eq_none.1 hf cfg hcfg
          simpa using this

/-- **枠組みの食い違いは「入力が使えない」で終わる。** 明示された組合せが処理する組合せの一覧に
あっても、読み取ったコンパイル済み成果物のどれかが別の枠組みで作られていれば、処理には進まず、
終了コードは 3 である。

変数:
* `inv` — コマンドの呼び出し。例: `--framework dbt` を指定した「要件検証」の呼び出し
* `frameworks` — 読み取ったコンパイル済み成果物それぞれを作った枠組みの一覧。例: Dataform 一つ
* `cfgs` — コンパイル済み成果物から読み取った実行設定の一覧。例: 方言 `googlesql` の設定一つ
* `k` — 呼び出しが明示した組合せ。例: （`dbt`、`googlesql`、`bigquery`）
* `f` — 読み取った成果物を作った枠組みのうち、明示された枠組みと違うもの。例: Dataform
* `o` — 組合せを確かめた結果として出た、操作の結果。例: 「入力が使えない」の結果 -/
theorem framework_mismatch_rejected (inv : Invocation) (frameworks : List Framework)
    (cfgs : List ExecConfig) (k : Combination) (hk : inv.combination = some k)
    (hs : k.supported = true) (f : Framework) (hf : f ∈ frameworks)
    (hne : parseFramework k.framework ≠ some f) :
    ∃ o, combinationOutcome inv frameworks cfgs = some o ∧ exitCode o = 3 := by
  unfold combinationOutcome
  rw [hk]
  simp only [hs, ↓reduceIte]
  cases hfw : frameworks.find? fun f => parseFramework k.framework != some f with
  | some x => exact ⟨_, rfl, rfl⟩
  | none =>
    have := List.find?_eq_none.1 hfw f hf
    exact absurd (by simpa using this) hne

/-- **組合せを理由に処理を止めた実行は、対応範囲外（終了コード 4）か、入力が使えない（終了コード
3）で終わる。** 一覧に無い組合せは前者、コンパイル済み成果物を作った枠組みやコンパイル済みの
設定と食い違う組合せは後者である。

変数:
* `inv` — コマンドの呼び出し。例: `--dialect postgresql` を指定した「要件検証」の呼び出し
* `frameworks` — 読み取ったコンパイル済み成果物それぞれを作った枠組みの一覧。例: dbt 一つ
* `cfgs` — コンパイル済み成果物から読み取った実行設定の一覧。例: 方言 `googlesql` の設定一つ
* `o` — 組合せを確かめた結果として出た、操作の結果。例: 「対応範囲外」の結果
* `k` — 呼び出しが明示した組合せ。例: （`dbt`、`postgresql`、`bigquery`） -/
theorem combination_exit (inv : Invocation) (frameworks : List Framework)
    (cfgs : List ExecConfig) (o : Outcome)
    (h : combinationOutcome inv frameworks cfgs = some o) :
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
      cases hfw : frameworks.find? fun f => parseFramework k.framework != some f with
      | some x =>
        simp only [hfw, Option.some.injEq] at h
        subst h
        exact Or.inr ⟨rfl, rfl⟩
      | none =>
        simp only [hfw] at h
        cases hf : cfgs.find? fun cfg => !(cfg.dialect == k.dialect && cfg.engine == k.engine) with
        | none => simp only [hf, reduceCtorEq] at h
        | some x =>
          simp only [hf, Option.some.injEq] at h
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

/-- What `describe` tells: the operations with their options, the exit codes with their
classes, and the default resource limits.

意味: `describe` 操作が答える、コマンドライン自身の説明。操作とそのオプション、終了コードと
その意味（終了の大分類）、資源の上限の既定値からなる。

例: 操作 7 個、終了コード 0〜5、既定の上限（時間とメモリ）。 -/
structure Description where
  /-- 意味: 操作それぞれの説明（名前、必須のオプション、任意のオプション）。 -/
  operations : List OperationDoc
  /-- 意味: 終了コードと、それが表す終了の大分類の組の一覧。 -/
  exitCodes : List (Nat × ExitClass)
  /-- 意味: 上限を指定しないときに適用される既定の上限。 -/
  defaultLimits : Limits
  deriving DecidableEq, Repr

/-- The description of the command line, computed from the same tables the parser and the
exit code use. -/
def describe : Description :=
  { operations := Operation.all.map fun o =>
      ⟨o, o.name, o.required.map Opt.name, o.optional.map Opt.name⟩
    exitCodes := exitClasses.map fun k => (k.code, k)
    defaultLimits := defaultLimits }

/-- **The description is complete and exact**: every operation is described, and an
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

/-- **`describe` は、起こりうる終了コードをすべて、その意味とともに説明する。** どの結果の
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
