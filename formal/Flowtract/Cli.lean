import Flowtract.Report

/-!
# Flowtract.Cli — the input contract of the command line
(REQ-05, REQ-16, REQ-17, D05)

The command line is the interface for people's scripts, for CI and for external AI. This
module fixes its **contract**, not its spelling: the operations, the options each
operation takes, which are required, how an input is rejected, and what the exit code
means. Concrete command and option names are data (`Operation.name`, `Opt.name`) and may
change without changing the contract.

* `parse` turns the raw input — an operation word and option/value pairs — into an
  `Invocation` or a `UsageError`. It never guesses: an unknown operation, an unknown
  option, an option given twice, a missing required option, a value that is not one of
  the listed ones, and an option combination that is not allowed are all errors
  (`parse_ok_iff`). It is total and deterministic.
* The **target** is named exactly. A name that the compiled graph does not resolve to
  exactly one node is rejected (`resolveTarget`, `resolveTarget_unique`): no pattern, no
  "closest match".
* The requirement repository may be the project itself or another directory
  (`Invocation.requirementsRoot`); nothing requires either to be a Git repository.
* A requirement is **authored** without a pipeline: `instruct` for a new requirement
  takes the target, for an amendment also the requirement repository (`taskNeeds`);
  `check` without a pipeline checks a requirement draft structurally. Flowtract takes no
  natural-language requirement text: how a requirement is arrived at is between people
  and the AI they use. Verification is a separate step about one pipeline.
* An existing file is replaced only with the explicit option `overwrite`
  (`Effects.no_overwrite_unless_explicit`).
* There is no operation that approves, signs off or records a review: approval and
  access control belong to the systems an organization already uses.
* `Outcome` is what an operation produces; `exitCode` maps it to the process exit code:
  0 only for a passed gate or a delivered answer, and different codes for "the gate did
  not pass", "the input was not usable" and "the invocation was wrong"
  (`exit_zero_iff`). The exit code does not depend on the output format
  (`exit_format_independent`): human-readable and machine-readable output are two
  renderings of the same outcome.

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
  /-- Write a new requirement in Lean: propositions, assumptions, examples. -/
  | formalize
  /-- Add to, change or retire parts of an existing requirement.

  意味: 外部の AI が行う作業の種類の一つ「要件の改訂」。既にある要件に、追加、変更、廃止を行う。

  例: テーブル `sales_daily` の現在の要件に、新しい条件を一つ書き足す作業。 -/
  | amend
  /-- Produce a proof. -/
  | prove
  /-- Check a product and correct it from the reported errors. -/
  | repair
  deriving DecidableEq, Repr

/-- 意味: コマンドラインで選べる操作（サブコマンド）の種類。説明、作業指示、検査、検証、
リリース判定、カタログ生成、カタログサイトの組み立て、検査クエリの実行の八つ。

例: `flowtract verify ...` と打ったときの操作は「検証」。 -/
inductive Operation where
  /-- Describe the command line itself: operations, options, exit codes. -/
  | describe
  /-- Give the work package of a task: instruction, inputs, definitions, schema,
  destination, check. -/
  | instruct
  /-- Check a product without deciding a gate: a requirement draft structurally (no
  pipeline, no stored requirement and no proof is needed), or proof evidence against the
  generated goals of a selected pipeline. -/
  | check
  /-- Decide the proof gate and report. -/
  | verify
  /-- Decide the release gate and report. -/
  | release
  /-- Generate the catalog data of the requirements of one project (`Flowtract.Catalog`).
  Needs no proof and no AI. -/
  | docs
  /-- Assemble generated catalog data of one or more projects into a site that is read in
  a browser: as static files, and as one self-contained file. Reads only generated
  catalog data; processes no Lean source and publishes nothing. -/
  | docsSite
  /-- Run the generated check queries on BigQuery. The only operation that touches
  BigQuery; never run implicitly.

  意味: 生成された検査クエリを BigQuery で実行する操作。BigQuery に触れる唯一の操作で、
  暗黙に実行されることはない。

  例: `flowtract run-checks ...` で、前提「`orders` の `customer_id` 列は NULL でない」の
  検査クエリを指定のスナップショットに対して実行する。 -/
  | runChecks
  deriving DecidableEq, Repr

def Operation.all : List Operation :=
  [.describe, .instruct, .check, .verify, .release, .docs, .docsSite, .runChecks]

theorem Operation.mem_all (o : Operation) : o ∈ Operation.all := by
  cases o <;> simp [Operation.all]

/-- 意味: 操作をコマンドラインで指定するときの語（綴り）。

例: 「検査クエリの実行」の語は `run-checks`、「検証」の語は `verify`。 -/
def Operation.name : Operation → String
  | .describe => "describe"
  | .instruct => "instruct"
  | .check => "check"
  | .verify => "verify"
  | .release => "release"
  | .docs => "docs"
  | .docsSite => "docs-site"
  | .runChecks => "run-checks"

/-- 意味: コマンドラインで指定できるオプションの種類（フレームワーク、プロジェクト、要件
リポジトリ、対象、要件の版、スナップショット、実行コンテキスト、出力先など）。

例: `--target sales_daily` と書いたときのオプションは「対象」。 -/
inductive Opt where
  | framework
  /-- Directory of the Dataform / dbt project (with its official compiled artifact). -/
  | project
  /-- Directory of the requirement repository; the project itself if absent. -/
  | requirements
  | target
  /-- Identifier of the stated requirement revision. -/
  | revision
  /-- 意味: 検証や検査が読むデータのスナップショット（どの時点のデータか）を指定するオプション。

  例: `--snapshot 2026-12-01T00:00:00Z`。 -/
  | snapshot
  /-- 意味: 実行コンテキスト（どの環境・設定で実行するか）を指定するオプション。

  例: `--context prod-eu`。 -/
  | context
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
  deriving DecidableEq, Repr

def Opt.all : List Opt :=
  [.framework, .project, .requirements, .target, .revision, .snapshot, .context, .task,
   .artifact, .format, .baseline, .results, .catalogs, .out, .overwrite]

theorem Opt.mem_all (o : Opt) : o ∈ Opt.all := by
  cases o <;> simp [Opt.all]

/-- 意味: オプションをコマンドラインで指定するときの名前（綴り）。

例: 「出力ディレクトリ」のオプションの名前は `out`。 -/
def Opt.name : Opt → String
  | .framework => "framework"
  | .project => "project"
  | .requirements => "requirements"
  | .target => "target"
  | .revision => "revision"
  | .snapshot => "snapshot"
  | .context => "context"
  | .task => "task"
  | .artifact => "artifact"
  | .format => "format"
  | .baseline => "baseline"
  | .results => "results"
  | .catalogs => "catalogs"
  | .out => "out"
  | .overwrite => "overwrite"

theorem Operation.name_inj (a b : Operation) (h : a.name = b.name) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem Opt.name_inj (a b : Opt) (h : a.name = b.name) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The options an operation needs to say what it is about (REQ-05). -/
def pipelineOpts : List Opt := [.framework, .project, .target, .revision]

/-- Options that must be given. -/
def Operation.required : Operation → List Opt
  | .describe => []
  | .instruct => [.task]
  | .check => [.artifact]
  | .verify => pipelineOpts
  | .release => pipelineOpts ++ [.snapshot, .context]
  | .docs => [.requirements, .out]
  | .docsSite => [.catalogs, .out]
  | .runChecks => pipelineOpts ++ [.snapshot, .context, .out]

/-- Options that may be given in addition. -/
def Operation.optional : Operation → List Opt
  | .describe => [.format]
  | .instruct => pipelineOpts ++ [.requirements, .artifact, .format]
  | .check => pipelineOpts ++ [.requirements, .format]
  | .verify => [.requirements, .format, .out, .overwrite]
  | .release => [.requirements, .format, .out, .overwrite]
  | .docs => [.project, .framework, .baseline, .results, .overwrite]
  | .docsSite => [.overwrite]
  | .runChecks => [.requirements, .format, .overwrite]

def Operation.allowed (o : Operation) : List Opt := o.required ++ o.optional

/-! ## Parsing -/

/-- The raw input: the operation word and the option/value pairs, as given.

意味: コマンドラインに打たれたままの入力。操作を表す語と、オプション名と値の組の並び。まだ
何も確かめていない。

例: 操作の語 `verify` と、`(target, sales_daily)`、`(revision, r3)` などの組の並び。 -/
structure Raw where
  /-- 意味: 入力された操作の語（そのままの文字列）。例: `verify`。 -/
  operation : String
  /-- 意味: 入力されたオプション名と値の組の並び（そのままの文字列、入力された順）。
  例: `(target, sales_daily)`、`(revision, r3)`。 -/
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
  /-- `instruct` for a task about a pipeline needs all of the pipeline options or none. -/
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

/-- Values of options with a fixed set of values must be one of them; an empty value is
never accepted. -/
def valueOk (o : Opt) (v : String) : Bool :=
  v != "" &&
    match o with
    | .framework => (parseFramework v).isSome
    | .format => (parseFormat v).isSome
    | .task => (parseTask v).isSome
    | .overwrite => v == "yes"
    | _ => true

/-- What a task needs to be told. A **new** requirement is written for a target: no
pipeline, no stored requirement, no verification request. **Amending** needs, in
addition, the requirement repository that holds the current requirement. Proving is
about one pipeline. Repairing is about one product. -/
def taskNeeds : Task → List Opt
  | .formalize => [.target]
  | .amend => [.target, .requirements]
  | .prove => pipelineOpts
  | .repair => [.artifact]

/-- The task an option list names, if it names a valid one. -/
def taskOf (opts : List (Opt × String)) : Option Task :=
  (opts.find? fun x => x.1 == .task).bind fun x => parseTask x.2

/-- A pipeline is selected completely or not at all; `instruct` is given what its task
needs. `check` without a pipeline checks a requirement draft. -/
def selectionOk (op : Operation) (opts : List (Opt × String)) : Bool :=
  let gs := opts.map (·.1)
  let pipeline := pipelineOpts.all gs.contains || [Opt.framework, .project, .revision].all (!gs.contains ·)
  match op with
  | .instruct =>
    pipeline && match taskOf opts with
      | some t => (taskNeeds t).all gs.contains
      | none => true
  | .check => pipeline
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

例: 操作「検証」に、対象 `sales_daily`、要件の版 `r3` などを指定した呼び出し。 -/
structure Invocation where
  /-- 意味: この呼び出しが選んだ操作。例: 「検証」。 -/
  operation : Operation
  /-- 意味: この呼び出しで指定されたオプションと値の組の並び。例: （対象, `sales_daily`）、
  （要件の版, `r3`）。 -/
  options : List (Opt × String)
  deriving DecidableEq, Repr

/-- 意味: 打たれたままの入力を確かめて、コマンドの呼び出しにするか、呼び出し方の誤りを返す。
知らない操作の語、知らないオプション名、契約違反（重複、不足、受け付けない値など）は誤りと
して返し、推測で補うことはしない。

例: 操作の語 `verify` と必要なオプションがそろった入力は「検証」の呼び出しになり、操作の語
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

例: `verify` に、フレームワーク、プロジェクト、対象、要件の版を一つずつ指定した呼び出しは
整っている。 -/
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
* `inv` — その入力から得られるコマンドの呼び出し。例: 対象 `sales_daily` を指定した「検証」の呼び出し -/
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
* `o` — 任意の操作（どの操作の語も入力の語と一致しない）。例: 「検証」（語は `verify`）
* `inv` — 任意のコマンドの呼び出し（入力がこれとして受け付けられることはない）。例: 「検証」の呼び出し -/
theorem unknown_operation_rejected (raw : Raw) (h : ∀ o : Operation, o.name ≠ raw.operation)
    (inv : Invocation) : parse raw ≠ .ok inv := fun hp =>
  h inv.operation ((parse_ok_iff raw inv).1 hp).1.symm

/-- An unknown option is rejected, wherever it stands.

変数:
* `raw` — コマンドラインに打たれたままの入力。例: 操作の語 `verify` と `(targt, sales_daily)` を含む組の並び
* `n` — 入力に含まれる、どのオプションの名前とも一致しないオプション名。例: `targt`
* `v` — その名前に付けられた値。例: `sales_daily`
* `o` — 任意のオプション（どのオプションの名前も `n` と一致しない）。例: 「対象」（名前は `target`）
* `inv` — 任意のコマンドの呼び出し（入力がこれとして受け付けられることはない）。例: 「検証」の呼び出し -/
theorem unknown_option_rejected (raw : Raw) (n v : String) (hm : (n, v) ∈ raw.options)
    (h : ∀ o : Opt, o.name ≠ n) (inv : Invocation) : parse raw ≠ .ok inv := fun hp => by
  rw [((parse_ok_iff raw inv).1 hp).2.1] at hm
  obtain ⟨x, _, hx⟩ := List.mem_map.1 hm
  exact h x.1 (congrArg Prod.fst hx)

/-- An accepted invocation gives every option at most one value: there is no "last one
wins".

変数:
* `raw` — コマンドラインに打たれたままの入力。例: 操作の語 `verify` と `(target, sales_daily)` などの組の並び
* `inv` — その入力が受け付けられて得られたコマンドの呼び出し。例: 対象 `sales_daily` を指定した「検証」の呼び出し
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

/-- The output format; human-readable if none is given. -/
def Invocation.format (inv : Invocation) : Format :=
  ((inv.get .format).bind parseFormat).getD .human

/-- Where the requirements are read from: the given requirement repository, or the
project itself. Both arrangements are valid; neither has to be a Git repository. -/
def Invocation.requirementsRoot (inv : Invocation) : Option String :=
  match inv.get .requirements with
  | some d => some d
  | none => inv.get .project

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

/-! ## Outcomes and exit codes -/

/-- Why the inputs of an operation cannot be used (see `Flowtract.Adapter`).

意味: 操作に与えられた入力が使えない理由。対象の名前を決められないか、コンパイル結果・要件の
版・保存された成果物が欠けている、読めない、または整合しないかのどちらか。

例: 指定したプロジェクトにコンパイル結果のファイルがない。 -/
inductive InputError where
  | target (e : TargetError)
  /-- The compiled artifact, the requirement revision or a stored product is missing,
  unreadable or inconsistent. -/
  | artifact (detail : String)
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
  /-- A gate was decided; the report says how.

  意味: 操作の結果の一つ「ゲートの判定が出た」。通ったか通らなかったかと、その内訳は報告
  `report` に書かれる。

  例: `verify` が判定を出し、「通らない」とその理由を報告した。 -/
  | decided (report : Report)
  /-- A product was checked: the diagnostics found (none = acceptable). -/
  | checked (problems : Nat)
  /-- An answer was delivered (description, work package, catalog, check results). -/
  | delivered

/-- 意味: 操作の結果から決まるプロセスの終了コード。答えを届けた、ゲートが通った、検査で
問題がなかった場合は 0、ゲートが通らないか検査で問題があった場合は 1、呼び出し方の誤りは 2、
入力が使えない場合は 3。

例: `verify` のゲートが通らなかったときの終了コードは 1。 -/
def exitCode : Outcome → Nat
  | .delivered => 0
  | .decided report => if report.decision then 0 else 1
  | .checked n => if n = 0 then 0 else 1
  | .usage _ => 2
  | .input _ => 3

/-- **Exit code 0 means success and nothing else**: a gate that passed, a product without
a problem, or a delivered answer. A gate that did not pass, a wrong invocation and
unusable inputs each have their own non-zero code. -/
theorem exit_zero_iff (o : Outcome) :
    exitCode o = 0 ↔
      o = .delivered ∨ (∃ r, o = .decided r ∧ r.decision = true) ∨ o = .checked 0 := by
  cases o with
  | usage e => simp [exitCode]
  | input e => simp [exitCode]
  | decided r => cases h : r.decision <;> simp [exitCode, h]
  | checked n => cases n <;> simp [exitCode]
  | delivered => simp [exitCode]

/-- The outcome of deciding a gate: the report of that gate.

意味: ゲートを判定する操作の結果。その判定について作られた報告を伴う「ゲートの判定が出た」
という結果になる。

例: `release` の実行で、リリースの依頼について作られた報告を伴う結果。 -/
def decide (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest) (tests : List TestSpec) :
    Outcome :=
  .decided (mkReport c sel rr tests)

/-- **The exit code of a decided gate is the decision of the gate.**

変数:
* `c` — 判定に使う検査の一式（証明の検査、監査、依存グラフの読み取りなど）。例: 製品が実装する検査の一式
* `sel` — どのゲートで判定するか（証明ゲートかリリースゲートか）。例: リリースゲート
* `rr` — 判定にかけるリリースの依頼（検証の依頼、スナップショット、実行コンテキスト、検査の記録）。例: 対象テーブル `sales_daily` の検証の依頼に、スナップショットと検査の記録を添えたもの
* `tests` — 報告に載せる既存テストの一覧。例: dbt の `not_null` テスト 1 件 -/
theorem exit_decide (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) :
    exitCode (decide c sel rr tests) = 0 ↔ ciDecision c sel rr = true := by
  simp only [decide, exitCode, mkReport_decision]
  cases ciDecision c sel rr <;> simp

/-- A wrong invocation or unusable input never exits with 0, and the two are told apart
from a gate that did not pass.

変数:
* `e` — 呼び出し方の誤り。例: 必須のオプション `target` の不足
* `i` — 入力が使えない理由。例: 指定した対象の名前に当たるノードがない
* `r` — ゲートの判定についての報告。例: 「通らない」と判定された検証の報告 -/
theorem exit_classes (e : UsageError) (i : InputError) (r : Report) :
    exitCode (.usage e) = 2 ∧ exitCode (.input i) = 3 ∧ exitCode (.decided r) ≤ 1 := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [exitCode]
  split <;> simp

/-- The output of an operation: the outcome, rendered in the requested format. -/
structure Output where
  format : Format
  outcome : Outcome

/-- The exit code does not depend on the output format: text and JSON are two renderings
of one outcome. -/
theorem exit_format_independent (o : Outcome) (f g : Format) :
    exitCode (Output.mk f o).outcome = exitCode (Output.mk g o).outcome := rfl

/-! ## Self-description -/

/-- What `describe` tells about one operation. -/
structure OperationDoc where
  operation : Operation
  name : String
  required : List String
  optional : List String
  deriving DecidableEq, Repr

/-- The description of the command line, computed from the same tables the parser uses. -/
def describe : List OperationDoc :=
  Operation.all.map fun o =>
    ⟨o, o.name, o.required.map Opt.name, o.optional.map Opt.name⟩

/-- **The description is complete and exact**: every operation is described, and an
option is accepted for an operation exactly when the description lists it. -/
theorem describe_complete (o : Operation) :
    ∃ d ∈ describe, d.operation = o ∧ d.name = o.name ∧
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

end Flowtract.Cli
