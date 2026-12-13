import Flowtract.Translate.Model
import Flowtract.Translate.Sound
import Flowtract.Resolved.Read
import Flowtract.Resolved.Preserve
import Flowtract.Schema.Json

/-!
# Flowtract.Translate — the operation `translate`, one step at a time

`translate` converts the compiled SQL of one target and of its dependency closure into
the formal model. The analysis of SQL is done by the pinned analyzer module, which the
shell runs; everything else — what is asked of the analyzer, what its answers mean, and
the whole judgement with its exit code — is the function `step` of this file, run as it
is by the executable `flowtract-translate`.

`step` is a pure function and keeps no state. The shell calls it with everything it has:
the command line as typed and the content of the compiled artifacts (the document of
`read`), the declared schemas, what it observed of the analyzer bundle and of the runtime,
the descriptor set, and the answers to every request of the earlier rounds. `step`
answers either with the requests it still needs (`need`) or with the end of the run.

## The number of rounds is bounded here, not by the shell

Every `need` states `roundsLeft`: an upper bound of the number of further `need` answers
of the run once the requests of this one are answered. The first `need` (the table names
of every node of the closure) states the number of nodes of the closure; a later `need`
is given when `d` nodes are translated and states `nodes − d − 1`, because the answers to
its requests translate at least one more node. The value therefore falls strictly from
one `need` to the next, and a run has at most `nodes + 1` of them, however deep the
closure is. The shell needs no constant of its own: **a `need` whose `roundsLeft` is not
smaller than that of the `need` before it is a failure of the tool (5)**, and so is a
`need` after one that stated 0. That the value falls is a property of `step` that is
described here and not proved.

## Order of the judgement

0. **Before the first step** the shell asks for the judgement of the command line alone
   (`proceed?`, the mode `--check-options` of the executable) and then obtains the declared
   schemas from the Lean project (`flowtract-model --schemas`). A project the model
   generator cannot use ends the run there; that end is decided by the shell from the exit
   code of the generator and is **not** a definition of this file (stated so that the order
   written here is the real one: a project without usable schemas is reported before the
   reading of the artifacts is judged).
1. **The command line** is checked as an invocation of `translate` (`Cli.parse`): wrong
   use ends with exit code 2. The fields of the hand-over that repeat options must agree
   with the options (a disagreement is a failure of the hand-over, 5).
2. **The reading of `read`**, unchanged: the same artifacts under the same rules
   (`Adapter.readAnswer`, with the options `read` has). Whatever `read` refuses is
   refused here with the same outcome (`refused`).
3. **The analyzer bundle and the runtime** the shell reports must be exactly the pinned
   ones (`Analyzer.pinned`, `Analyzer.pinnedRuntime`), and the descriptor set handed over
   must have the pinned digest and must be readable: otherwise failure (5).
4. **The declared schemas**: the document must be readable; a declaration with types
   nested deeper than `Schema.maxDepth` is outside the supported range (4), any other
   unreadable document is a failure (5: it is written by our own program). The identity of
   the schemas is **recomputed here** from the declarations that were read — the SHA-256
   of the document `Schema.toJson` writes, as `flowtract-model --schemas` prints it — and
   a hand-over that claims another digest is a failure (5). The declarations must be well
   formed, every external input of the closure must have a declaration, and no node of
   the project may have one (3).
5. **Incremental nodes**: a closure with an incremental node is outside the supported
   range (4): the conversion of incremental updates is not established.
6. **Round A, the tables each query mentions**: for every node of the closure the analyzer
   lists the table names of its SQL (`ft_extract_table_names`). With these — looked up by
   the name of the node, not by the text of its SQL — the common dependency graph is built
   (`Adapter.RawNode.toNode`, as `Adapter.toGraph` does) and checked by the existing
   `Dependency.checkClosure`: every table the SQL mentions is exactly one node or declared
   source and a declared dependency of the node, no creation query reads its own table,
   and every declared dependency is read. A disagreement is unusable input (3).
7. **Round B, analysis in dependency order**: the catalog of a node holds exactly its
   declared dependencies — a declared source with its declared schema, a node with the
   output schema derived from its own translation (`Resolved.derivedColumns`,
   `internalTable`). A node is asked for once all the nodes it depends on are translated.
8. **Per answer**: a statement the analyzer rejects is outside the supported range (4),
   with the analyzer's message verbatim — it cannot be told apart whether the SQL is
   invalid or the analyzer build or the declared schema does not accept valid SQL; a
   request the module does not serve, a failure of the module and a trap are failures
   (5). An accepted answer is decoded (`Proto.decode`; a failure is 5), read
   (`Resolved.read`) and converted (`Resolved.convert`); their refusals are 4 or 5 by
   their kind. The table the converted query reads must be the tables of round A
   (otherwise the two entry points of the analyzer disagree: 5).
9. **The model**: the nodes with their queries are typed as a whole by the existing
   `Pipeline.typeDag` under the model schemas of the inputs. A failure is a failure of the
   tool (5), and so is a node whose typed output schema is not the list of its derived
   column types: both are internal inconsistencies (see the judgements below).
10. **The answer** (`Translation`).

## Judgements of the implementer in this file (not decided by the owner)

The owner's classes are: 3 unusable input, 4 outside the supported range, 5 failure of the
tool. Where a case had to be put into one of them, it was done as follows; each is open
to the owner's decision.

* **A statement the analyzer rejects is 4, not 3.** Invalid SQL would be unusable input
  (3), valid SQL that this analyzer build or the declared schema does not accept would be
  outside the supported range (4). The status of the analyzer does not tell the two
  apart, and nothing here guesses: the outcome is 4 and the message says both
  possibilities ("invalid SQL, or SQL/schema this analyzer build does not accept"). So a
  fixture whose SQL is invalid on purpose ends with 4.
* **A typing failure of the translated closure is 5.** `Resolved.read` accepts a call only
  with a usable registry entry for exactly its signature, with arguments of exactly the
  parameter types and a literal of its type, and `convert` replaces a column reference by
  a position of the same type; a query built this way is expected to type-check, and its
  output types are the derived ones (`Resolved.derived_types_eq`). There is no theorem
  that the typing cannot fail; if it does, the parts of the tool disagree with each other,
  which is not a property of the SQL.
* **A memory limit below the fixed memory of the analyzer is 3.** See the resource limits
  below.
* **A declaration nested deeper than `Schema.maxDepth` is 4** (a limit of this reader on
  what a declaration may contain); **a declaration that is not well formed is 3**.
* **A column of a type unknown to the analyzer in a table a statement reads is 4**, also
  when the statement does not use the column (`Flowtract.Analyzer.Request`, limitation).

## Resource limits

`translate` has the options `--time-limit` (seconds) and `--memory-limit` (megabytes,
2^20 bytes each) with the defaults of every operation (`Cli.defaultLimits`, 3,600 s and
8,192 MB; `Cli.Invocation.limits`), as `Effects.limits_cover_programs` requires of an
operation that starts programs. The limits of the invocation are stated to the shell
before anything is started (`proceed?`), with the end of the run for each limit
(`interruptedFinal`: exit code 5, nothing translated, no file written). What they bound:

* **time** — the whole run, from its start to the printing of its end: the model
  generator, every call of the translator and every call of the analyzer module;
* **memory** — each started program (the model generator, the translator), and the
  analyzer module. The memory of the analyzer module is the fixed limit of the pinned
  runtime (`Analyzer.pinnedRuntime.memoryLimit`, 1 GiB), which is part of the identity of
  the analysis and is not changed by the option; a call that exceeds it is a trap (5).
  A requested memory limit below that fixed memory cannot be applied to the analyzer and
  is refused as unusable input (3) rather than ignored.

Enforcing the limits (stopping the started programs and the analyzer, and ending the run
with `interruptedFinal`) is done by the shell and is not proved; the memory the shell
itself needs for the documents it transports is not bounded by the memory limit.

## Declared dependencies that only another branch reads

`Dependency.checkClosure` requires every declared dependency of a node to be read by one
of its queries. Dataform declares the dependencies of both queries of an incremental
table in one list, so for an incremental node the creation query alone need not read all
of them; the check therefore takes the references of the incremental query into account
(`Node.allRefs`). In this version that case does not arise: a closure with an
incremental node is refused at step 5, before any query is analysed, and for a table or
view the one query must read every declared dependency. A declared dependency that no
query reads (for example a dbt `-- depends_on:` hint) is unusable input (3) by the
existing rule.

## What is checked about the exchange with the analyzer, and what is not

Checked: every answer belongs to a request of this run (an answer to a request that was
not asked, and two answers to one request, are failures). **Not checked, because it
cannot be seen from here**: that the shell sent exactly the bytes of the request and
returned exactly the bytes of the module's answer. The digests of both are in the answer
of the translation (`identity.requests`), computed from the bytes `step` built and
received.

**An answer is not bound to its request by its content.** The answer of the analyzer
(`AnalyzeResponse`) repeats neither the SQL text nor the catalog nor the options; an
answer is matched with its request by the identifier the shell returns with it, and by
nothing else. What the content of an answer does bind: the tables the resolved statement
scans must be exactly the tables the other entry point listed for the same node, and
every scanned column must agree with the catalog of this request (position, name, type:
`Resolved.convert`). An answer to another statement over the same tables and columns
would not be noticed. That the shell pairs requests and answers correctly is a trust
boundary of the transport.

## The closure as a whole

For a closure of create-only nodes the composition is a theorem
(`translate_dag_sound`): a run of the resolved statements in dependency order means the
same as the pipeline model of the converted queries. Its premises are computed by `step`
(conversion against the declared sources and the derived tables of the nodes before,
typing of the whole model), but **that the answer of `step` satisfies them is not a
theorem** (`Flowtract.Translate.Sound`).
-/

namespace Flowtract.Translate

open Flowtract.Adapter (Json ReadInput Answer RawNode Content)
open Flowtract.Proto (Descriptors Msg)
open Flowtract.Sql (Query Registry SqlType)

/-! ## What the shell hands over and what a step answers -/

/-- 意味: モジュールの 1 回の呼び出しの結果。状態（0: 受理、1: 解析器が文を拒否、2: インターフェースの
外の要求、3: 解析器またはブリッジの失敗）と内容、またはトラップ（燃料・メモリの上限を含む）。 -/
inductive Reply where
  | answer (status : Nat) (payload : ByteArray)
  | trap (text : String)

/-- 意味: 以前の段で求めた要求 1 つへの答え。 -/
structure Response where
  id : String
  reply : Reply

/-- 意味: 解析器への要求 1 つ。識別名（実行全体で一意）、入口、要求のバイト列。 -/
structure Request where
  id : String
  entry : Analyzer.Entry
  payload : ByteArray

/-- What the shell hands over in every round.

意味: シェルが各段で渡すもの全体。打たれたままのコマンドラインと成果物の内容（`read` と同じ文書）、
オプションを写した項目、スキーマの宣言の文書とその SHA-256、解析器とランタイムについてシェルが
観測したこと、記述子集合、これまでの要求への答え。 -/
structure StepInput where
  framework : String
  dialect : String
  engine : String
  target : String
  format : String
  read : ReadInput
  schemas : Json
  schemasSha256 : String
  bundle : Bundle
  descriptor : ByteArray
  responses : List Response

/-- 意味: 1 段の答え。解析器への要求（`need`）、`read` の規則による拒否（その結果のまま）、変換の
規則による終了（結果と文）、成功した変換、のいずれか。 -/
inductive StepOutput where
  /-- The requests still needed; never empty. `roundsLeft` is an upper bound of the number
  of further `need` answers of the run once these requests are answered. -/
  | need (requests : List Request) (roundsLeft : Nat)
  /-- The reading refused: the answer of `read`, unchanged. -/
  | refused (answer : Answer)
  /-- The translation ends without a result. -/
  | stopped (outcome : Cli.Outcome) (message : String)
  /-- The translation succeeded. `toFile` says whether an output directory was named. -/
  | done (format : Cli.Format) (toFile : Bool) (result : Translation)

/-- 意味: 終了の結果（要求のときは「なし」）。終了コードはここから決まる。 -/
def StepOutput.outcome? : StepOutput → Option Cli.Outcome
  | .need _ _ => none
  | .refused a => some a.outcome
  | .stopped o _ => some o
  | .done _ _ _ => some .delivered

/-- What the shell prints at the end of a run.

意味: 実行の終わりにシェルが出すもの。終了コード、標準出力に出す文字、標準エラーに出す文字。 -/
structure Final where
  exit : Nat
  stdout : String
  stderr : String
  /-- The file to write into the directory `--out` names: its plain name and its content.
  Present only for a successful translation of an invocation that names `--out`. -/
  file : Option (String × String) := none
  deriving DecidableEq, Repr

/-- The name of the file a translation is written to when an output directory is named.

意味: 出力ディレクトリが指定されたときに、変換の結果を書くファイルの名前。 -/
def outputFileName : Cli.Format → String
  | .lean => "Translated.lean"
  | _ => "translation.json"

/-- **The end of a run, as the shell prints it.** A successful translation is written to
the standard output; in the Lean format the first statement goes to the standard error,
because the standard output is Lean source. With `--out`, the translation is written
instead as the one file `outputFileName` into the named directory (the write is subject
to `Flowtract.Effects.allowed`: the directory is none the invocation reads, and an
existing file is replaced only with `--overwrite yes`), nothing goes to the standard
output and the first statement goes to the standard error. A run that does not end with
exit code 0 writes no file (`final_file_only_on_success`).
Every other end prints one line on the standard error and nothing on the standard
output. `readMessage` is the one-line text of a refusal of the reading, the same text
`flowtract read` prints.

意味: 実行の終わりにシェルが出すもの。成功した変換は標準出力に書く（Lean の形式では、最初の文は
標準エラーに出す）。`--out` があるときは、標準出力の代わりに、指定されたディレクトリの決まった名前の
ファイル 1 つに書き、最初の文は標準エラーに出す。それ以外の終了は、標準エラーに 1 行だけ出し、標準
出力には何も出さない。終了コードが 0 でない実行は、ファイルを書かない。 -/
def StepOutput.final? (readMessage : Answer → String) : StepOutput → Option Final
  | .need _ _ => none
  | .refused a => some ⟨Cli.exitCode a.outcome, "", readMessage a ++ "\n", none⟩
  | .stopped o m => some ⟨Cli.exitCode o, "", m ++ "\n", none⟩
  | .done f true t =>
    some ⟨0, "", deliveredMessage t ++ "\n",
      some (outputFileName f, match f with
        | .lean => t.render
        | _ => renderJson t.toJson ++ "\n")⟩
  | .done .lean false t => some ⟨0, t.render, deliveredMessage t ++ "\n", none⟩
  | .done _ false t => some ⟨0, renderJson t.toJson ++ "\n", "", none⟩

/-- A run that does not end with exit code 0 names no file to write.

意味: 終了コードが 0 でない実行は、書くファイルを持たない。 -/
theorem final_file_only_on_success (readMessage : Answer → String) (o : StepOutput) (f : Final)
    (h : o.final? readMessage = some f) (hf : f.file.isSome) : f.exit = 0 := by
  cases o with
  | need => cases h
  | refused a => cases h; cases hf
  | stopped o m => cases h; cases hf
  | done fmt toFile t =>
    cases toFile <;> cases fmt <;> simp only [StepOutput.final?, Option.some.injEq] at h <;>
      subst h <;> first | rfl | cases hf

/-! ## Ends of a run -/

abbrev M := Except StepOutput

def stopInput {α : Type} (detail : String) : M α :=
  .error (.stopped (.input (.artifact detail)) ("unusable input: " ++ detail))

def stopUnsupported {α : Type} (node feature detail : String) : M α :=
  .error (.stopped (.unsupported (.artifact [(node, feature, detail)]))
    ("outside the supported range: " ++ (if node = "" then "" else node ++ ": ") ++ feature ++
      ": " ++ detail))

def stopFailed {α : Type} (detail : String) : M α :=
  .error (.stopped (.failed detail) ("failure of the tool: " ++ detail))

/-- One line for a usage error of `translate`. -/
def usageMessage : Cli.UsageError → String
  | .unknownOperation w => "unknown operation: " ++ w
  | .unknownOption n => "unknown option: --" ++ n
  | .notApplicable o => "option --" ++ o.name ++ " cannot be used with translate"
  | .duplicateOption o => "option --" ++ o.name ++ " is given more than once"
  | .missingOption o => "required option --" ++ o.name ++ " is missing"
  | .invalidValue o v => "option --" ++ o.name ++ " has a value that is not accepted: " ++ v
  | .incompleteSelection => "the options do not name one pipeline completely"

/-! ## Steps 1 to 4 -/

/-- The megabyte of the memory limit, in bytes. -/
def megabyte : Nat := 1048576

/-- **The judgement of the command line.** The options as typed are checked as an
invocation of `translate` by `Cli.parse`: an unknown option, an option given twice, a
missing required option (`--framework`, `--dialect`, `--engine`, `--project`,
`--compiled`, `--target`), a value that is not accepted (`--format` other than `json` or
`lean`, `--overwrite` other than `yes`, a limit that is not a positive number) is wrong
use (2). The resource limits (`--time-limit`, `--memory-limit`) are accepted; the limits
of the run are `Cli.Invocation.limits` (the defaults where none is given). A memory limit
below the fixed memory of the analyzer (`Analyzer.pinnedRuntime.memoryLimit`) cannot be
applied to the analyzer and is refused as unusable input (3) rather than ignored.

意味: コマンドラインの判定。打たれたままのオプションを、`translate` の呼び出しとして `Cli.parse` で
確かめる。誤りは呼び出し方の誤り（終了コード 2）。資源の上限のオプションは受け付ける（指定が
無ければ既定の上限）。解析器に固定したメモリの上限より小さいメモリの上限は、解析器に適用できない
ので、無視せずに、使えない入力（終了コード 3）として断る。 -/
def invocation (options : List (String × String)) : M Cli.Invocation :=
  match Cli.parse ⟨Cli.Operation.translate.name, options⟩ with
  | .error e => .error (.stopped (.usage e) (usageMessage e))
  | .ok inv =>
    if inv.limits.memoryMegabytes * megabyte < Analyzer.pinnedRuntime.memoryLimit then
      stopInput ("option --" ++ Cli.Opt.memoryLimit.name ++ " " ++
        toString inv.limits.memoryMegabytes ++
        " is below the fixed memory of the analyzer (" ++
        toString (Analyzer.pinnedRuntime.memoryLimit / megabyte) ++
        " megabytes), which this version cannot lower: the limit cannot be applied")
    else pure inv

/-- The end of a run that a resource limit stops: exit code 5, one line on the standard
error, nothing on the standard output and no file.

意味: 資源の上限で止めた実行の終わり。終了コード 5、標準エラーに 1 行、標準出力には何も出さず、
ファイルも書かない。何も変換されておらず、要件が成り立たないことも意味しない。 -/
def interruptedFinal (limits : Cli.Limits) (k : Cli.LimitKind) : Final :=
  ⟨Cli.exitCode (.interrupted k), "",
    (match k with
      | .time =>
        "interrupted: the time limit of " ++ toString limits.timeSeconds ++
          " seconds (--time-limit) was exceeded"
      | .memory =>
        "interrupted: the memory limit of " ++ toString limits.memoryMegabytes ++
          " megabytes (--memory-limit) was exceeded") ++
      "; the run was stopped, nothing was translated and no file was written. This is a technical interruption, not a result about the SQL.\n",
    none⟩

/-- What the shell is told before it starts anything, when the command line alone does not
end the run: the limits of the run and the end to print when one of them stops it.

意味: コマンドラインだけでは実行が終わらないときに、シェルが何かを始める前に受け取るもの。実行の
資源の上限と、それぞれの上限で止めたときの実行の終わり。 -/
structure Proceed where
  limits : Cli.Limits
  onTime : Final
  onMemory : Final
  deriving DecidableEq, Repr

/-- The end of a run that the command line alone decides, if it decides one. The shell may
ask for it before it starts anything else; `step` makes the same judgement first.

意味: コマンドラインだけで決まる実行の終わり（あれば）。シェルは、ほかの何かを始める前にこれを
求めてよい。`step` も最初に同じ判定をする。 -/
def invocationFault? (options : List (String × String)) : Option StepOutput :=
  match invocation options with
  | .ok _ => none
  | .error o => some o

/-- **The judgement of the command line alone, with the limits of the run.** Either the end
of the run (`invocationFault?`), or the limits the shell applies to everything it starts
and the two ends for a run a limit stops.

意味: コマンドラインだけの判定と、実行の上限。実行の終わり（あれば）か、シェルが起動するものすべてに
課す上限と、上限で止めたときの 2 通りの実行の終わり。 -/
def proceed? (options : List (String × String)) : Except StepOutput Proceed :=
  match invocation options with
  | .error o => .error o
  | .ok inv =>
    .ok ⟨inv.limits, interruptedFinal inv.limits .time, interruptedFinal inv.limits .memory⟩

/-- A run that a limit stops ends with exit code 5 and names no file to write.

意味: 上限で止めた実行は、終了コード 5 で終わり、書くファイルを持たない。 -/
theorem interruptedFinal_exit (limits : Cli.Limits) (k : Cli.LimitKind) :
    (interruptedFinal limits k).exit = 5 ∧ (interruptedFinal limits k).file = none ∧
      (interruptedFinal limits k).stdout = "" := by
  cases k <;> exact ⟨rfl, rfl, rfl⟩

/-- 意味: `translate` の呼び出しから、同じ成果物を読む `read` の呼び出しに渡すオプション。`read` が
持つオプションのうち、出力の形式を除いたもの（形式は読み取りの内容に関わらない）。 -/
def readOptions (options : List (String × String)) : List (String × String) :=
  options.filter fun o =>
    ((Cli.Operation.read.allowed.filter (· ≠ .format)).map Cli.Opt.name).contains o.1

/-- The first difference between the reported bundle and the pinned one. -/
def bundleFault? (b : Bundle) : Option String :=
  let p := Analyzer.pinned
  if b.abiVersion ≠ p.abiVersion then
    some ("the analyzer module has interface version " ++ toString b.abiVersion ++
      ", the pinned one is " ++ toString p.abiVersion)
  else if b.moduleSha256 ≠ p.moduleSha256 then
    some ("the analyzer module (sha256 " ++ b.moduleSha256 ++ ") is not the pinned one (" ++
      p.moduleSha256 ++ ")")
  else if b.descriptorSha256 ≠ p.descriptorSha256 then
    some ("the descriptor set (sha256 " ++ b.descriptorSha256 ++ ") is not the pinned one (" ++
      p.descriptorSha256 ++ ")")
  else if b.identity ≠ p.identity then
    some "the identity text of the analyzer module is not the pinned one"
  else if b.runtime ≠ Analyzer.pinnedRuntime then
    some "the WebAssembly runtime or its limits are not the pinned ones"
  else none

/-! ## Messages of refusals -/

def scopeFaultText : Resolved.ScopeFault → String
  | .indexOutOfRange t i =>
    "the scan of " ++ t ++ " lists position " ++ toString i ++ ", which the table given to the analyzer does not have"
  | .columnDisagrees t i =>
    "the scan of " ++ t ++ " disagrees with the table given to the analyzer at position " ++ toString i
  | .idBoundTwice => "a column id is bound twice"
  | .unboundColumn id => "column id " ++ toString id ++ " is used and not bound"
  | .refTypeDisagrees id => "a reference to column id " ++ toString id ++ " states another type than the column"
  | .outputNotProjected id => "output column id " ++ toString id ++ " is not passed on by the top projection"

/-- 意味: 変換を断る理由を述べた文。 -/
def refusalText : Resolved.Refusal → String
  | .noOutputColumn => "the analyzer's answer is inconsistent: the statement has no output column"
  | .unsupportedShape =>
    "the statement is not of the supported form (a selection of columns and expressions over one table, with an optional WHERE condition)"
  | .computedNotInSelectOrder id =>
    "a computed column (id " ++ toString id ++ ") is not output exactly once, in the order of the select list"
  | .noValueRead t c k =>
    "column " ++ c ++ " of table " ++ t ++ " has type " ++ k ++ ", which has no value semantics, and the statement reads it"
  | .noValueOutput t c k =>
    "column " ++ c ++ " of table " ++ t ++ " has type " ++ k ++ ", which has no value semantics, and the statement outputs it"
  | .outputNameInternal n => "an output column has no name of its own (" ++ n ++ ")"
  | .outputNameUnsupported n =>
    "the output column name " ++ n ++ " is not a letter or _ followed by letters, digits or _"
  | .outputNameReserved n => "the output column name " ++ n ++ " begins like a name BigQuery reserves"
  | .outputNameDuplicate n => "two output columns are named " ++ n ++ " (letter case ignored)"
  | .tableNotDeclared t => "the statement scans " ++ t ++ ", which is not a table given to the analyzer"
  | .illScoped f => "the analyzer's answer is inconsistent: " ++ scopeFaultText f

def stopRefusal {α : Type} (node : String) (kind : Resolved.RefusalKind) (text : String) : M α :=
  match kind with
  | .unsupported => stopUnsupported node "SQL" text
  | .toolFailure => stopFailed ("node " ++ node ++ ": " ++ text)

/-! ## The exchange with the analyzer -/

def namesId (node : String) : String := "names:" ++ node
def analyzeId (node : String) : String := "analyze:" ++ node

/-- The text of a payload, for a message; bytes that are not UTF-8 are not shown. -/
def payloadText (b : ByteArray) : String :=
  match String.fromUTF8? b with
  | some s => s
  | none => "(a message that is not UTF-8)"

/-- 意味: 要求への答えを、入口の答えの型のメッセージにする。まだ答えが無ければ「なし」。解析器が
文を拒否したら対応範囲外（解析器の文をそのまま添える）、インターフェースの外の要求・モジュールの
失敗・トラップ・読めない答えは道具の失敗。 -/
def answerOf (ds : Descriptors) (responses : List Response) (node : String) (r : Request) :
    M (Option (Msg × ByteArray)) :=
  match responses.find? (·.id == r.id) with
  | none => pure none
  | some resp =>
    match resp.reply with
    | .trap text =>
      stopFailed ("request " ++ r.id ++ ": the analyzer module trapped or exceeded a limit: " ++ text)
    | .answer 0 payload =>
      match Proto.decode ds r.entry.responseType payload with
      | .ok m => pure (some (m, payload))
      | .error e =>
        stopFailed ("request " ++ r.id ++ ": the answer of the analyzer cannot be decoded (" ++
          " / ".intercalate e.path ++ "): " ++ e.detail)
    | .answer 1 payload =>
      stopUnsupported node
        "statement rejected by the analyzer (invalid SQL, or SQL/schema this analyzer build does not accept)"
        (payloadText payload)
    | .answer 2 payload =>
      stopFailed ("request " ++ r.id ++ ": the analyzer module does not serve this request: " ++
        payloadText payload)
    | .answer 3 payload =>
      stopFailed ("request " ++ r.id ++ ": the analyzer module failed: " ++ payloadText payload)
    | .answer s _ =>
      stopFailed ("request " ++ r.id ++ ": unknown status " ++ toString s)

def encodeRequest (ds : Descriptors) (id : String) (entry : Analyzer.Entry) (m : Msg) : M Request :=
  match Proto.encode ds m with
  | .ok b => pure ⟨id, entry, b⟩
  | .error e => stopFailed ("request " ++ id ++ " cannot be encoded with the descriptor set: " ++ e)

/-! ## Round A: the declared dependencies against what the SQL mentions -/

/-- 意味: 依存閉包の検査（`Dependency.checkClosure`）が通らないとき、最初に見つかる食い違いを述べた文。
判定には使わない（判定は検査そのもの）。 -/
def closureDiagnosis (g : Dependency.Graph) (C : List String) : String :=
  let perNode (n : String) : Option String :=
    match g.find? n with
    | none => some ("node " ++ n ++ " is not in the dependency graph")
    | some node =>
      match node.sqlRefs.findSome? (fun r =>
          match g.resolve r with
          | none =>
            some (if (g.candidates r).isEmpty then
                "the SQL of node " ++ n ++ " mentions the table " ++ r ++
                  ", which is neither a node nor a declared source of the project under that name (a table is named by its full name project.dataset.table, in the same letter case)"
              else "the SQL of node " ++ n ++ " mentions " ++ r ++ ", which names more than one node or source")
          | some x =>
            if x == n then some ("the query of node " ++ n ++ " reads its own table")
            else if node.declaredDeps.contains x then none
            else some ("the SQL of node " ++ n ++ " reads " ++ x ++ ", which is not among its declared dependencies")) with
      | some m => some m
      | none =>
        (node.declaredDeps.find? fun d => !node.allRefs.any fun r => g.resolve r == some d).map
          fun d => "node " ++ n ++ " declares the dependency " ++ d ++ ", which its SQL does not read"
  match C.findSome? perNode with
  | some m => m
  | none => "the declared dependencies of the closure and the tables its SQL reads do not agree"

/-! ## Round B -/

/-- The tables of a scan tree. -/
def scanTables : Resolved.Scan → List String
  | .table name _ => [name]
  | .filter input _ => scanTables input
  | .project input _ _ => scanTables input

/-- What is known of a node of the closure while the rounds go on. -/
structure Progress where
  /-- The translated nodes, in dependency order. -/
  done : List NodeOut
  /-- The requests that can be asked now. -/
  needed : List Request
  /-- The exchanges of the translated nodes. -/
  exchanges : List Exchange

/-- 意味: ノード 1 つの解析の答えを、形式モデルのクエリにする。答えを読み（`Resolved.read`）、変換し
（`Resolved.convert`）、出力の列を求め（`Resolved.derivedColumns`）、読むテーブルが、テーブル名の
取り出しの結果（`mentioned`。解決済みの名前）と同じであることを確かめる。 -/
def translateNode (tables : List Schema.Table) (node : String) (mentioned : List String)
    (response : Msg) : M (Query × List Resolved.DerivedColumn × List String) :=
  match Resolved.read response with
  | .error e => stopRefusal node e.kind e.describe
  | .ok r =>
    match Resolved.convert tables r, Resolved.derivedColumns r with
    | .error e, _ => stopRefusal node e.kind (refusalText e)
    | _, .error e => stopRefusal node e.kind (refusalText e)
    | .ok q, .ok cols =>
      let reads := Analyzer.distinct (scanTables r.scan)
      if reads.all mentioned.contains && mentioned.all reads.contains then pure (q, cols, reads)
      else
        stopFailed ("node " ++ node ++ ": the tables of the resolved statement (" ++
          ", ".intercalate reads ++ ") are not the tables the analyzer listed for the same statement (" ++
          ", ".intercalate mentioned ++ ")")

/-! ## The step -/

/-- **One step of the operation `translate`.** `sha` computes the SHA-256 of bytes, in
lower-case hexadecimal (it is used for the digest of the descriptor set, of the node
definitions, and of the requests and answers; the executable passes the implementation).

意味: 操作 `translate` の 1 段。シェルが渡したものから、解析器への次の要求か、実行の終わりを決める。
判定の順は、冒頭のとおり。状態を持たず、同じ入力には同じ答えを返す。 -/
def step (sha : ByteArray → String) (i : StepInput) : StepOutput :=
  let run : M StepOutput := do
    -- 1. the command line
    let inv ← invocation i.read.options
    let typed (o : Cli.Opt) : String := (inv.get o).getD ""
    if i.framework ≠ typed .framework ∨ i.dialect ≠ typed .dialect ∨ i.engine ≠ typed .engine ∨
        i.target ≠ typed .target ∨ i.format ≠ typed .format then
      stopFailed "the hand-over disagrees with the command line it carries (framework, dialect, engine, target or format)"
    -- 2. the reading of `read`
    let answer := Adapter.readAnswer
      { operation := Cli.Operation.read.name, options := readOptions i.read.options
        artifacts := i.read.artifacts }
    let (report, tr) ← match answer.outcome, answer.report with
      | .delivered, some rep =>
        match rep.target with
        | some tr => pure (rep, tr)
        | none => stopFailed "the reading delivered no target"
      | _, _ => .error (.refused answer)
    let content := report.reading.extraction.content
    -- 3. the analyzer bundle
    if let some fault := bundleFault? i.bundle then stopFailed fault
    if sha i.descriptor ≠ Analyzer.pinned.descriptorSha256 then
      stopFailed "the descriptor set handed over does not have the pinned digest"
    let ds ← match Descriptors.ofFileDescriptorSet i.descriptor with
      | .ok ds => pure ds
      | .error e => stopFailed ("the descriptor set cannot be read: " ++ e)
    -- 4. the declared schemas
    let declared ← match Schema.ofJson i.schemas with
      | .ok ts => pure ts
      | .error e =>
        if e = Schema.nestedTooDeeply then
          stopUnsupported "" "declared schema"
            ("a declared type is nested deeper than " ++ toString Schema.maxDepth ++ " levels")
        else stopFailed ("the document of the declared schemas cannot be read: " ++ e)
    let schemasDigest := sha ((Schema.toJson declared).render ++ "\n").toUTF8
    if schemasDigest ≠ i.schemasSha256 then
      stopFailed ("the declared schemas handed over have the digest " ++ schemasDigest ++
        " (SHA-256 of the document flowtract-schemas/1 of the declarations that were read), the hand-over claims " ++
        i.schemasSha256)
    if !Schema.wellFormed declared then
      stopInput ("the declared schemas are not well formed (" ++ Schema.wellFormedRule ++ ")")
    if let some t := declared.find? fun t => content.names.contains t.table then
      stopInput ("a schema is declared for " ++ t.table ++
        ", which is a node of the project: the columns of a node are derived from its SQL, not declared")
    let sources ← tr.sources.mapM fun s =>
      match declared.find? (·.table == s) with
      | some t => pure t
      | none =>
        stopInput ("the external input table " ++ s ++
          " has no declared schema in the Lean project (the constant the project names with [catalog] schemas)")
    -- 5. incremental nodes
    let nodes ← tr.closure.mapM fun n =>
      match content.nodes.find? (·.name == n) with
      | some node => pure node
      | none => stopFailed ("node " ++ n ++ " of the closure is not in the reading")
    if let some n := nodes.find? (·.incremental.isSome) then
      stopUnsupported n.name "incremental update" "conversion of incremental updates not established"
    let sqls ← nodes.mapM fun n =>
      match n.compiledSql with
      | some sql => pure (n, sql)
      | none => stopFailed ("node " ++ n.name ++ " has no compiled SQL")
    -- answers must belong to requests of this run
    let known := nodes.flatMap fun n => [namesId n.name, analyzeId n.name]
    if let some r := i.responses.find? fun r => !known.contains r.id then
      stopFailed ("an answer to the request " ++ r.id ++ ", which was not asked")
    if !(i.responses.map (·.id)).Nodup then stopFailed "two answers to one request"
    -- 6. round A
    let namesRequests ← sqls.mapM fun (n, sql) =>
      encodeRequest ds (namesId n.name) .extractTableNames
        (Analyzer.extractRequest Analyzer.settings sql)
    let namesAnswers ← ((sqls.zip namesRequests).mapM fun ((n, sql), r) => do
      match ← answerOf ds i.responses n.name r with
      | none => pure (n, sql, r, none)
      | some (m, payload) =>
        match Analyzer.tableNames? m with
        | some names => pure (n, sql, r, some (names, payload))
        | none => stopFailed ("request " ++ r.id ++ ": the answer is not a list of table names"))
    let missing := namesAnswers.filterMap fun (_, _, r, a) => if a.isNone then some r else none
    if !missing.isEmpty then .error (.need missing nodes.length)
    let mentioned : List (RawNode × String × Request × List String × ByteArray) :=
      namesAnswers.filterMap fun (n, sql, r, a) => a.map fun (names, payload) => (n, sql, r, names, payload)
    -- The names a node's SQL mentions, looked up by the name of the node (a node outside
    -- the closure was not asked for and has none; the check below reads only the closure).
    let refsOf (node : String) : String → List String := fun _ =>
      ((mentioned.find? fun (n, _, _, _, _) => n.name == node).map fun (_, _, _, names, _) => names).getD []
    let digest (d : Adapter.Definition) : String := sha d.canonical.toUTF8
    let g : Dependency.Graph :=
      { nodes := content.nodes.map fun n => Adapter.RawNode.toNode (refsOf n.name) digest n
        sources := content.sources }
    if !Dependency.checkClosure g tr.name tr.closure then stopInput (closureDiagnosis g tr.closure)
    -- 7. and 8. round B
    let progress ← mentioned.foldlM (init := (⟨[], [], []⟩ : Progress))
      fun p (n, sql, namesRequest, names, namesPayload) => do
        let depNodes := n.declaredDeps.filter content.names.contains
        if !depNodes.all fun d => p.done.any (·.name == d) then pure p
        else
          let tables ← n.declaredDeps.mapM fun d =>
            match p.done.find? (·.name == d), sources.find? (·.table == d) with
            | some dn, _ => pure (internalTable dn.name dn.columns)
            | none, some t => pure t
            | none, none => stopFailed ("dependency " ++ d ++ " of node " ++ n.name ++ " has no schema")
          let message ← match Analyzer.analyzeRequest Analyzer.settings tables sql with
            | .ok m => pure m
            | .error (.unknownType t c ty) =>
              stopUnsupported n.name "type unknown to the analyzer"
                (Analyzer.RequestRefusal.describe (.unknownType t c ty))
            | .error (.tableName t) => stopInput (Analyzer.RequestRefusal.describe (.tableName t))
          let request ← encodeRequest ds (analyzeId n.name) .analyze message
          match ← answerOf ds i.responses n.name request with
          | none => pure { p with needed := p.needed ++ [request] }
          | some (m, payload) =>
            let resolved := names.filterMap g.resolve
            let (q, cols, reads) ← translateNode tables n.name resolved m
            pure { p with
              done := p.done ++ [⟨n.name, digest n.definition, Adapter.kindName n.kind, q, cols, reads⟩]
              exchanges := p.exchanges ++
                [⟨namesRequest.id, namesRequest.entry.name, sha namesRequest.payload, sha namesPayload⟩,
                 ⟨request.id, request.entry.name, sha request.payload, sha payload⟩] }
    if !progress.needed.isEmpty then
      .error (.need progress.needed (nodes.length - progress.done.length - 1))
    if progress.done.length ≠ nodes.length then
      stopFailed "a node of the closure could be neither translated nor asked for"
    -- 9. the model as a whole
    let model := progress.done.map fun n => (n.name, Pipeline.NodeProgram.table n.query)
    let catalog : Pipeline.Catalog := fun name =>
      (sources.find? (·.table == name)).map (·.modelSchema)
    let typed ← match Pipeline.typeDag Registry.core catalog model with
      | some cat => pure cat
      | none =>
        match Pipeline.typeCulprit Registry.core catalog model with
        | some (n, _) =>
          stopFailed ("node " ++ n ++ ": the translated query is not well typed in the formal model (an inconsistency between the reading of the analyzer's answer, the conversion and the typing)")
        | none => stopFailed "the translated closure is not well typed in the formal model"
    if let some n := progress.done.find? fun n => typed n.name ≠ some (n.columns.map (·.type)) then
      stopFailed ("node " ++ n.name ++ ": the output column types derived from the analyzer's answer are not the ones the typing of the converted query gives")
    -- 10. the answer
    pure (.done inv.format (inv.get .out).isSome
      { framework := i.framework
        target := tr.name
        order := tr.closure
        nodes := progress.done
        sources := sources
        bundle := i.bundle
        settings := Analyzer.settings
        schemasSha256 := schemasDigest
        artifacts := i.read.artifacts.flatMap fun a =>
          a.files.map (fun f => (a.option, f.name, f.sha256)) ++
            a.texts.map (fun t => (a.option, t.path, t.sha256))
        exchanges := progress.exchanges
        warnings := report.reading.warnings
        readingPremises := Adapter.outsidePremises report.reading
        notAnalysed := tr.outside })
  match run with
  | .ok o => o
  | .error o => o

end Flowtract.Translate
