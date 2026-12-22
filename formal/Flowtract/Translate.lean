import Flowtract.Translate.Model
import Flowtract.Translate.Sound
import Flowtract.GoogleSql.Resolved.Read
import Flowtract.GoogleSql.Resolved.Preserve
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
   ones (`GoogleSql.Analyzer.pinned`, `GoogleSql.Analyzer.pinnedRuntime` — among them that the machine code
   of the analyzer is the one compiled when the executable was built and embedded in it),
   the machine that code was compiled for must be a pinned one (`GoogleSql.Analyzer.pinnedMachines`:
   the base instruction set of the architecture, no optional CPU feature), and the
   descriptor set handed over must have the pinned digest and must be readable: otherwise
   failure (5). The digest of the module is the one the build of the executable recorded
   for the module it compiled; the module itself is not in the executable.
4. **The declared schemas**: the document must be readable; a declaration with types
   nested deeper than `Schema.maxDepth` is outside the supported range (4), any other
   unreadable document is a failure (5: it is written by our own program). The identity of
   the schemas is **recomputed here** from the declarations that were read — the SHA-256
   of the document `Schema.toJson` writes, as `flowtract-model --schemas` prints it — and
   a hand-over that claims another digest is a failure (5). The declarations must be well
   formed, every external input of the closure must have a declaration, and no node of
   the project may have one (3).
5. **The kinds of the nodes**: a closure with an incremental node is outside the supported
   range (4): the conversion of incremental updates is not established. A target that is
   a logical view whose closure contains a table is outside the supported range (4): what
   such a view shows depends on two input states (`Old.Pipeline.closureSem`), and no meaning
   is given to it.
6. **Round A, the tables each query mentions**: for every node of the closure the analyzer
   lists the table names of its SQL (`ft_extract_table_names`). With these — looked up by
   the name of the node, not by the text of its SQL — the common dependency graph is built
   (`Adapter.RawNode.toNode`, as `Adapter.toGraph` does) and checked by the existing
   `Dependency.checkClosure`: every table the SQL mentions is exactly one node or declared
   source and a declared dependency of the node, no creation query reads its own table,
   and every declared dependency is read. A disagreement is unusable input (3).
7. **Round B, analysis in dependency order**: the catalog of a node holds exactly its
   declared dependencies — a declared source with its declared schema, a node with the
   output schema derived from its own translation (`GoogleSql.Resolved.derivedColumns`,
   `internalTable`). A node is asked for once all the nodes it depends on are translated.
8. **Per answer**: a statement the analyzer rejects is outside the supported range (4),
   with the analyzer's message verbatim — it cannot be told apart whether the SQL is
   invalid or the analyzer build or the declared schema does not accept valid SQL; a
   request the module does not serve, a failure of the module and a trap are failures
   (5). An accepted answer is decoded (`Proto.decode`; a failure is 5), read
   (`GoogleSql.Resolved.read`) and converted (`GoogleSql.Resolved.convert`); their refusals are 4 or 5 by
   their kind. The table the converted query reads must be the tables of round A
   (otherwise the two entry points of the analyzer disagree: 5).
9. **The model** (`deliver`): every node is a table or a logical view
   (`Old.Pipeline.ClosureNode`, from the kind of the node in the reading). The names of the
   inputs and of the nodes must be pairwise different, and the nodes with their queries
   are typed as a whole (`Old.Pipeline.typeClosure`, which is the existing `Old.Pipeline.typeDag`)
   under the model schemas of the inputs. A failure is a failure of the tool (5), and so
   is a node whose typed output schema is not the list of its derived column types: these
   are internal inconsistencies (see the judgements below). A logical view whose query —
   read through the views before it — is not in the fragment that cannot fail
   (`Old.Pipeline.inexactView?`, `GoogleSql.Query.ExactIn`: for example a view with `+` or `ABS`) is
   outside the supported range (4): BigQuery was observed to run readers of such a view
   successfully without evaluating the failing expression, and the model gives no meaning
   to that.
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
* **A typing failure of the translated closure is 5.** `GoogleSql.Resolved.read` accepts a call only
  with a usable registry entry for exactly its signature, with arguments of exactly the
  parameter types and a literal of its type, and `convert` replaces a column reference by
  a position of the same type; a query built this way is expected to type-check, and its
  output types are the derived ones (`GoogleSql.Resolved.derived_types_eq`). There is no theorem
  that the typing cannot fail; if it does, the parts of the tool disagree with each other,
  which is not a property of the SQL.
* **A memory limit below the fixed memory of the analyzer is 3.** See the resource limits
  below.
* **A declaration nested deeper than `Schema.maxDepth` is 4** (a limit of this reader on
  what a declaration may contain); **a declaration that is not well formed is 3**.
* **A column of a type unknown to the analyzer in a table a statement reads is 4**, also
  when the statement does not use the column (`Flowtract.GoogleSql.Analyzer.Request`, limitation).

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
  runtime (`GoogleSql.Analyzer.pinnedRuntime.memoryLimit`, 1 GiB), which is part of the identity of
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
`GoogleSql.Resolved.convert`). An answer to another statement over the same tables and columns
would not be noticed. That the shell pairs requests and answers correctly is a trust
boundary of the transport.

## The closure as a whole

For a closure of tables and logical views the composition is a theorem
(`translate_closure_sound`, `Flowtract.Translate.Sound`): a run of the resolved statements
in dependency order — a statement that creates a view evaluates nothing, a reader
evaluates the view — means the same as the pipeline model of the converted queries
(`Old.Pipeline.closureSem`). **That a translation `step` delivers satisfies the premises of
that theorem is a theorem as well** (`step_translated`), about `step` itself, which is
written as a composition of named phases for that purpose (`static`, `prepare`,
`roundBStep`, `finish`, `deliver`); `step_sound` composes the two. They are statements
about one call: every resolved statement is `GoogleSql.Resolved.read` of `Proto.decode` of the
answer that call was handed for the request `analyze:<node>`.

## What is proved and what is left to checks of the implementation

About the answers of the analyzer, the function numbers and the hand-over of the shell.
"Proved" means a machine-checked theorem about the definitions this module runs; "check"
means a deterministic comparison the definition makes at run time (a violation ends the
run); "trusted" means neither.

| matter | proved | checked at run time | trusted |
|---|---|---|---|
| requests of the first round (table names) | they do not depend on any answer: `static_responses` | — | — |
| requests of the second round (analysis) | — | the catalog of a request is built from the declarations and the translations so far | that the request of a node is the same in every call of a run; that `roundsLeft` falls |
| answer ↔ request | every delivered statement is `GoogleSql.Resolved.read` of `Proto.decode` of the answer handed over under the identifier of the node's request: `step_translated`, `Verify.step_statements_faithful` | scanned tables = tables the other entry point listed; scanned columns agree with the catalog of the request; identifiers unique | that the answer is the module's answer to that request (an answer repeats neither the SQL nor the catalog); that the shell hands the same answers to every call |
| bytes → message | `Proto.decode_faithful` | descriptor set has the pinned SHA-256 | that `Proto.Encodes` is the protocol-buffer encoding; that the descriptor set describes the module's messages |
| message → statement | `GoogleSql.Resolved.read_written`, `GoogleSql.Resolved.read_refuses_unwritten`, `GoogleSql.Resolved.read_determines`, `GoogleSql.Resolved.message_fields_allowed` | — | the reasons of the ignorable information (`GoogleSql.Resolved.Ignorable`); the table of defaults |
| function name and signature number → registered function | one registry function per pair and one pair per function: `GoogleSql.Resolved.builtins_registered`, `GoogleSql.Resolved.Examples.builtins_injective`; the name read back from an accepted call is the name of the table: `GoogleSql.Resolved.builtinName_of_builtin` | argument and result types of the call agree with the registry entry | that the number means that function in the pinned build |
| statement → query | `GoogleSql.Resolved.convert_preserves`, `GoogleSql.Resolved.unread_irrelevant` | — | that `GoogleSql.Resolved.sem` is the meaning of GoogleSQL and BigQuery |
| closure | `step_translated`, `step_sound` (tables and logical views: `Old.Pipeline.closureSem`; the statement side treats views by the same definition as the model, so the treatment of a reader of a view is not checked by them) | — | that the framework and BigQuery run the statements this way; how BigQuery evaluates a reader of a view (`Flowtract.TrustBoundary`) |
| translation ↔ artifact (`Flowtract.Translate.Artifact`) | the reading was delivered and target and closure are its own: `step_reading_delivered`; the nodes are the closure in order, exactly what the declared dependencies reach: `step_closure_exact`; a node reads exactly its declared dependencies: `step_reads_declared`; its statement answers the request built from its compiled SQL: `step_request_of_compiled_sql`; nothing outside the supported range, no incremental node: `step_closure_supported`, `step_no_incremental` | — | that the artifact describes the project that is run |
| module, runtime, limits | — | SHA-256 of module and descriptor set, runtime name, version and limits as the shell reports them equal the pinned ones | that the shell reports what it applied; the runtime; the operating system |
| hand-over of the shell (documents, bytes of requests and answers, the output file) | `final_file_only_on_success`, `interruptedFinal_exit` | digest of the declared schemas recomputed; the artifacts read as `read` reads them | the transport code (Rust and the executable): checked by scripts/check_translate.py, not proved |

Still not theorems: that the answer of the analyzer is the resolution of the SQL of the
node against the catalog of the request; that the shell hands the same answers to every
call of a run (the requests of round A do not depend on the answers: `static_responses`;
that the request of round B for a node is the same in every round is not proved); that
`roundsLeft` falls; a round trip of `Proto.decode` with the encoder.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (Json ReadInput Answer RawNode Content)
open Flowtract.Proto (Descriptors Msg)
open Flowtract.GoogleSql (Query Registry SqlType)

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
  entry : GoogleSql.Analyzer.Entry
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
  /-- 意味: スキーマの宣言を持つ定数の名前。 -/
  schemasConstant : String := ""
  /-- 意味: 契約を持つ定数の名前、その文書（`flowtract-contracts/1`）、文書の SHA-256。契約の無いプロジェクトでは「なし」。 -/
  contracts : Option (String × Json × String) := none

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

/-- 題名: 変換の実行の終わりが書くファイルを持つなら、終了コードは 0 である

A run that does not end with exit code 0 names no file to write.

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

/-- An end of a step that is not a delivered translation: the requests still needed, the
refusal of the reading, or the end without a result.

意味: 変換を渡さない 1 段の終わり。解析器への要求、`read` の規則による拒否、結果の無い終了。 -/
inductive Stop where
  | need (requests : List Request) (roundsLeft : Nat)
  | refused (answer : Answer)
  | stopped (outcome : Cli.Outcome) (message : String)

def Stop.output : Stop → StepOutput
  | .need requests roundsLeft => .need requests roundsLeft
  | .refused answer => .refused answer
  | .stopped outcome message => .stopped outcome message

abbrev M := Except Stop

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
  | .incompleteSelection => "the options do not fit together: a pipeline is named completely (--project, --compiled, --target and the three axes) or not at all; a proof needs one; instruct for a requirement (formalize, amend, repair --artifact requirement) takes none"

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
below the fixed memory of the analyzer (`GoogleSql.Analyzer.pinnedRuntime.memoryLimit`) cannot be
applied to the analyzer and is refused as unusable input (3) rather than ignored.

意味: コマンドラインの判定。打たれたままのオプションを、`translate` の呼び出しとして `Cli.parse` で
確かめる。誤りは呼び出し方の誤り（終了コード 2）。資源の上限のオプションは受け付ける（指定が
無ければ既定の上限）。解析器に固定したメモリの上限より小さいメモリの上限は、解析器に適用できない
ので、無視せずに、使えない入力（終了コード 3）として断る。 -/
def invocation (options : List (String × String)) : M Cli.Invocation :=
  match Cli.parse ⟨Cli.Operation.translate.name, options⟩ with
  | .error e => .error (.stopped (.usage e) (usageMessage e))
  | .ok inv =>
    if inv.limits.memoryMegabytes * megabyte < GoogleSql.Analyzer.pinnedRuntime.memoryLimit then
      stopInput ("option --" ++ Cli.Opt.memoryLimit.name ++ " " ++
        toString inv.limits.memoryMegabytes ++
        " is below the fixed memory of the analyzer (" ++
        toString (GoogleSql.Analyzer.pinnedRuntime.memoryLimit / megabyte) ++
        " megabytes), which this version cannot lower: the limit cannot be applied")
    else pure inv

/-- The end of a run that a resource limit stops: exit code 5, one line on the standard
error, nothing on the standard output and no file.

意味: 資源の上限で止めた実行の終わり。終了コード 5、標準エラーに 1 行、標準出力には何も出さず、
ファイルも書かない。何も変換されておらず、要件が成り立たないことも意味しない。 -/
def interruptedFinal (limits : Cli.Limits) (k : Cli.LimitKind)
    (seen : Cli.LimitSeen := .stopped) : Final :=
  ⟨Cli.exitCode (.interrupted k), "",
    Cli.limitText limits k seen ++
      "; nothing was translated and no file was written. This is a technical interruption, not a result about the SQL.\n",
    none⟩

/-- What the shell is told before it starts anything, when the command line alone does not
end the run: the limits of the run, the end to print when one of them stops it, and the end
to print when a build failed and a program of it had reached the memory limit.

意味: コマンドラインだけでは実行が終わらないときに、シェルが何かを始める前に受け取るもの。実行の
資源の上限、それぞれの上限で止めたときの実行の終わり、ビルドが失敗し、その中のプログラムがメモリの
上限に達していたときの実行の終わり。 -/
structure Proceed where
  limits : Cli.Limits
  onTime : Final
  onMemory : Final
  onBuildMemory : Final
  deriving DecidableEq, Repr

/-- The end of a run that the command line alone decides, if it decides one. The shell may
ask for it before it starts anything else; `step` makes the same judgement first.

意味: コマンドラインだけで決まる実行の終わり（あれば）。シェルは、ほかの何かを始める前にこれを
求めてよい。`step` も最初に同じ判定をする。 -/
def invocationFault? (options : List (String × String)) : Option StepOutput :=
  match invocation options with
  | .ok _ => none
  | .error o => some o.output

/-- **The judgement of the command line alone, with the limits of the run.** Either the end
of the run (`invocationFault?`), or the limits the shell applies to everything it starts
and the two ends for a run a limit stops.

意味: コマンドラインだけの判定と、実行の上限。実行の終わり（あれば）か、シェルが起動するものすべてに
課す上限と、上限で止めたときの 2 通りの実行の終わり。 -/
def proceed? (options : List (String × String)) : Except StepOutput Proceed :=
  match invocation options with
  | .error o => .error o.output
  | .ok inv =>
    .ok ⟨inv.limits, interruptedFinal inv.limits .time, interruptedFinal inv.limits .memory,
      interruptedFinal inv.limits .memory .buildFailed⟩

/-- 題名: 上限で止めた変換の実行は、終了コード 5 で終わり、出力ファイルを書かず標準出力に何も出さない

A run that a limit stops ends with exit code 5 and names no file to write.

意味: 上限で止めた実行は、終了コード 5 で終わり、書くファイルを持たない。 -/
theorem interruptedFinal_exit (limits : Cli.Limits) (k : Cli.LimitKind) (seen : Cli.LimitSeen) :
    (interruptedFinal limits k seen).exit = 5 ∧ (interruptedFinal limits k seen).file = none ∧
      (interruptedFinal limits k seen).stdout = "" := by
  cases k <;> exact ⟨rfl, rfl, rfl⟩

/-- 意味: `translate` の呼び出しから、同じ成果物を読む `read` の呼び出しに渡すオプション。`read` が
持つオプションのうち、出力の形式を除いたもの（形式は読み取りの内容に関わらない）。 -/
def readOptions (options : List (String × String)) : List (String × String) :=
  options.filter fun o =>
    ((Cli.Operation.read.allowed.filter (· ≠ .format)).map Cli.Opt.name).contains o.1

/-- The first difference between the reported bundle and the pinned one. -/
def bundleFault? (b : Bundle) : Option String :=
  let p := GoogleSql.Analyzer.pinned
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
  else if b.runtime ≠ GoogleSql.Analyzer.pinnedRuntime then
    some "the WebAssembly runtime, its limits or the way the machine code of the analyzer is made are not the pinned ones"
  else if b.machine ∉ GoogleSql.Analyzer.pinnedMachines then
    some ("the machine code of the analyzer was compiled for the architecture " ++ b.machine.architecture ++
      " with the CPU features [" ++ ", ".intercalate b.machine.cpuFeatures ++
      "], which is not a pinned machine (the base instruction set of x86_64 or of aarch64, no optional CPU feature)")
  else none

/-- The report of an executable that is the pinned one except for the runtime settings and
the machine given (for the examples below). -/
private def reportWith (r : GoogleSql.Analyzer.Runtime) (m : GoogleSql.Analyzer.Machine) : Bundle :=
  { moduleSha256 := GoogleSql.Analyzer.pinned.moduleSha256
    descriptorSha256 := GoogleSql.Analyzer.pinned.descriptorSha256
    identity := GoogleSql.Analyzer.pinned.identity
    abiVersion := GoogleSql.Analyzer.pinned.abiVersion
    runtime := r
    machine := m }

set_option maxRecDepth 100000 in
/-- Machine code compiled at build time for the base instruction set of x86-64, and of
AArch64, is accepted. -/
example :
    bundleFault? (reportWith GoogleSql.Analyzer.pinnedRuntime ⟨"x86_64", []⟩) = none ∧
      bundleFault? (reportWith GoogleSql.Analyzer.pinnedRuntime ⟨"aarch64", []⟩) = none := by decide

set_option maxRecDepth 100000 in
/-- A program that reports any other way of making the machine code (compiling at start,
a cache), machine code that uses an optional CPU feature, and machine code for another
architecture are not the pinned ones. -/
example :
    (bundleFault? (reportWith { GoogleSql.Analyzer.pinnedRuntime with machineCode := "compiled-at-start" }
        ⟨"x86_64", []⟩)).isSome ∧
      (bundleFault? (reportWith GoogleSql.Analyzer.pinnedRuntime ⟨"x86_64", ["has_avx2"]⟩)).isSome ∧
      (bundleFault? (reportWith GoogleSql.Analyzer.pinnedRuntime ⟨"riscv64", []⟩)).isSome := by decide

/-! ## Messages of refusals -/

def scopeFaultText : GoogleSql.Resolved.ScopeFault → String
  | .indexOutOfRange t i =>
    "the scan of " ++ t ++ " lists position " ++ toString i ++ ", which the table given to the analyzer does not have"
  | .columnDisagrees t i =>
    "the scan of " ++ t ++ " disagrees with the table given to the analyzer at position " ++ toString i
  | .idBoundTwice => "a column id is bound twice"
  | .unboundColumn id => "column id " ++ toString id ++ " is used and not bound"
  | .refTypeDisagrees id => "a reference to column id " ++ toString id ++ " states another type than the column"
  | .outputNotProjected id => "output column id " ++ toString id ++ " is not passed on by the top projection"

/-- 意味: 変換を断る理由を述べた文。 -/
def refusalText : GoogleSql.Resolved.Refusal → String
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

def stopRefusal {α : Type} (node : String) (kind : GoogleSql.Resolved.RefusalKind) (text : String) : M α :=
  match kind with
  | .unsupported => stopUnsupported node "SQL" (text ++ "." ++ GoogleSql.unsupportedAdvice)
  | .toolFailure => stopFailed ("node " ++ node ++ ": " ++ text)

/-! ## The exchange with the analyzer -/

def namesId (node : String) : String := "names:" ++ node
def analyzeId (node : String) : String := "analyze:" ++ node

/-- The text of a payload, for a message; bytes that are not UTF-8 are not shown. -/
def payloadText (b : ByteArray) : String :=
  match String.fromUTF8? b with
  | some s => s
  | none => "(a message that is not UTF-8)"

/-- 意味: 解析器が文を拒否したことの見出し。関数かモデルが見つからないときは、契約が要るか、名前が知られていないと述べる。解析器の
答えからは、そのどちらであるかは分からない。 -/
def rejectedFeature (text : String) : String :=
  if ["Function not found: ", "Table-valued function not found: ", "Model not found: "].any (text.startsWith ·) then
    "a function or a model that is not known here (external processing needs a contract in the Lean project; otherwise the name is unknown to this analyzer)"
  else "statement rejected by the analyzer (invalid SQL, or SQL/schema this analyzer build does not accept)"

/-- 意味: 要求への答えを、入口の答えの型のメッセージにする。まだ答えが無ければ「なし」。解析器が
文を拒否したら対応範囲外（解析器の文をそのまま添える）、インターフェースの外の要求・モジュールの
失敗・トラップ・読めない答えは道具の失敗。 -/
def answerOf (ds : Descriptors) (responses : List Response) (node : String) (r : Request) :
    M (Option (Msg × ByteArray)) :=
  match responses.find? (·.id == r.id) with
  | none => .ok none
  | some resp =>
    match resp.reply with
    | .trap text =>
      stopFailed ("request " ++ r.id ++ ": the analyzer module trapped or exceeded a limit: " ++ text)
    | .answer 0 payload =>
      match Proto.decode ds r.entry.responseType payload with
      | .ok m => .ok (some (m, payload))
      | .error e =>
        stopFailed ("request " ++ r.id ++ ": the answer of the analyzer cannot be decoded (" ++
          " / ".intercalate e.path ++ "): " ++ e.detail)
    | .answer 1 payload => stopUnsupported node (rejectedFeature (payloadText payload)) (payloadText payload)
    | .answer 2 payload =>
      stopFailed ("request " ++ r.id ++ ": the analyzer module does not serve this request: " ++
        payloadText payload)
    | .answer 3 payload =>
      stopFailed ("request " ++ r.id ++ ": the analyzer module failed: " ++ payloadText payload)
    | .answer s _ =>
      stopFailed ("request " ++ r.id ++ ": unknown status " ++ toString s)

def encodeRequest (ds : Descriptors) (id : String) (entry : GoogleSql.Analyzer.Entry) (m : Msg) : M Request :=
  match Proto.encode ds m with
  | .ok b => .ok ⟨id, entry, b⟩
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

/-- What is known of a node of the closure while the rounds go on. -/
structure Progress where
  /-- The translated nodes, in dependency order. -/
  done : List NodeOut
  /-- The requests that can be asked now. -/
  needed : List Request
  /-- The exchanges of the translated nodes. -/
  exchanges : List Exchange

/-- 意味: ノード 1 つの解析の答えを、形式モデルのクエリにする。答えを読み（`GoogleSql.Resolved.read`）、変換し
（`GoogleSql.Resolved.convert`）、出力の列を求め（`GoogleSql.Resolved.derivedColumns`）、読むテーブルが、テーブル名の
取り出しの結果（`mentioned`。解決済みの名前）と同じであること、解析器に渡したテーブルをどれも走査
していることを確かめる。 -/
def translateNode (tables : List Schema.Table) (node : String) (mentioned : List String)
    (response : Msg) :
    M (GoogleSql.Resolved.QueryStmt × Query × List GoogleSql.Resolved.DerivedColumn × List String) :=
  match GoogleSql.Resolved.read response with
  | .error e => stopRefusal node e.kind e.describe
  | .ok r =>
    match GoogleSql.Resolved.convert tables r, GoogleSql.Resolved.derivedColumns r with
    | .error e, _ => stopRefusal node e.kind (refusalText e)
    | _, .error e => stopRefusal node e.kind (refusalText e)
    | .ok q, .ok cols =>
      let reads := GoogleSql.Analyzer.distinct (scanTables r.scan)
      if reads.all mentioned.contains && mentioned.all reads.contains then
        if tables.all fun t => (scanTables r.scan).contains t.table then .ok (r, q, cols, reads)
        else
          stopFailed ("node " ++ node ++
            ": a table given to the analyzer for this statement is not scanned by the resolved statement")
      else
        stopFailed ("node " ++ node ++ ": the tables of the resolved statement (" ++
          ", ".intercalate reads ++ ") are not the tables the analyzer listed for the same statement (" ++
          ", ".intercalate mentioned ++ ")")

/-! ## The phases of a step -/

/-- What a step knows before any answer of the analyzer is looked at: steps 1 to 5 of the
judgement. It is computed from the hand-over without the answers (`static_responses`).

意味: 解析器の答えを見る前に決まること（判定の 1〜5）。コマンドライン、読み取りの報告と対象、
スキーマの識別値、閉包が読む外部入力テーブルの宣言、閉包のノードとそのコンパイル済み SQL。
渡された答えには依らない。 -/
structure Static where
  inv : Cli.Invocation
  report : Adapter.ReadReport
  tr : Adapter.TargetReport
  schemasDigest : String
  sources : List Schema.Table
  /-- The nodes of the closure, in dependency order, with their compiled SQL. -/
  sqls : List (RawNode × String)

def Static.content (st : Static) : Content := st.report.reading.extraction.content

/-- Step 1, second half: the fields of the hand-over that repeat options agree with them. -/
def checkHandOver (i : StepInput) (inv : Cli.Invocation) : M Unit :=
  let typed (o : Cli.Opt) : String := (inv.get o).getD ""
  if i.framework ≠ typed .framework ∨ i.dialect ≠ typed .dialect ∨ i.engine ≠ typed .engine ∨
      i.target ≠ typed .target ∨ i.format ≠ typed .format then
    stopFailed "the hand-over disagrees with the command line it carries (framework, dialect, engine, target or format)"
  else .ok ()

/-- The answer of the operation `read` on the artifacts of the hand-over.

意味: 渡された成果物とコマンドラインについての、操作 `read` の答え。`translate` と `verify` は、
成果物を必ずこの答えを通して読む。 -/
def StepInput.reading (i : StepInput) : Answer :=
  Adapter.readAnswer
    { operation := Cli.Operation.read.name, options := readOptions i.read.options
      artifacts := i.read.artifacts }

/-- Step 2: the report and the target of a delivered reading; any other answer of `read`
ends the run as it is. -/
def targetReading (i : StepInput) : M (Adapter.ReadReport × Adapter.TargetReport) :=
  match i.reading.outcome, i.reading.report with
  | .delivered, some rep =>
    match rep.target with
    | some tr => .ok (rep, tr)
    | none => stopFailed "the reading delivered no target"
  | _, _ => .error (.refused i.reading)

/-- Step 3: the analyzer bundle, the runtime and the descriptor set are the pinned ones. -/
def checkBundle (sha : ByteArray → String) (i : StepInput) : M Unit :=
  match bundleFault? i.bundle with
  | some fault => stopFailed fault
  | none =>
    if sha i.descriptor ≠ GoogleSql.Analyzer.pinned.descriptorSha256 then
      stopFailed "the descriptor set handed over does not have the pinned digest"
    else
      match Descriptors.ofFileDescriptorSet i.descriptor with
      | .error e => stopFailed ("the descriptor set cannot be read: " ++ e)
      | .ok _ => .ok ()

/-- Step 4: the declared schemas with their recomputed digest. No node of the project has a
declaration. -/
def declaredSchemas (sha : ByteArray → String) (i : StepInput) (content : Content) :
    M (List Schema.Table × String) :=
  match Schema.ofJson i.schemas with
  | .error e =>
    if e = Schema.nestedTooDeeply then
      stopUnsupported "" "declared schema"
        ("a declared type is nested deeper than " ++ toString Schema.maxDepth ++ " levels")
    else stopFailed ("the document of the declared schemas cannot be read: " ++ e)
  | .ok declared =>
    let schemasDigest := sha ((Schema.toJson declared).render ++ "\n").toUTF8
    if schemasDigest ≠ i.schemasSha256 then
      stopFailed ("the declared schemas handed over have the digest " ++ schemasDigest ++
        " (SHA-256 of the document flowtract-schemas/1 of the declarations that were read), the hand-over claims " ++
        i.schemasSha256)
    else if !Schema.wellFormed declared then
      stopInput ("the declared schemas are not well formed (" ++ Schema.wellFormedRule ++ ")")
    else
      match declared.find? fun t => content.names.contains t.table with
      | some t =>
        stopInput ("a schema is declared for " ++ t.table ++
          ", which is a node of the project: the columns of a node are derived from its SQL, not declared")
      | none => .ok (declared, schemasDigest)

/-- Step 4: the declarations of the external inputs of the closure, in their order.

意味: 閉包が読む外部入力テーブルの宣言を、その並びのまま求める。宣言の無いものがあれば
「入力が使えない」。 -/
def sourcesOf (declared : List Schema.Table) (names : List String) : M (List Schema.Table) :=
  names.mapM fun s =>
    match declared.find? (·.table == s) with
    | some t => .ok t
    | none =>
      stopInput ("the external input table " ++ s ++
        " has no declared schema in the Lean project (the constant the project names with [catalog] schemas)")

/-- The nodes of the closure as the reading has them, in the order of the closure. -/
def closureNodes (content : Content) (closure : List String) : M (List RawNode) :=
  closure.mapM fun n =>
    match content.nodes.find? (·.name == n) with
    | some node => .ok node
    | none => stopFailed ("node " ++ n ++ " of the closure is not in the reading")

/-- Step 5: a closure with an incremental node, and a logical view over a table, are outside
the supported range. -/
def checkKinds (target : String) (nodes : List RawNode) : M Unit :=
  match nodes.find? (·.incremental.isSome) with
  | some n =>
    stopUnsupported n.name "incremental update" "conversion of incremental updates not established"
  | none =>
    if (nodes.find? (·.name == target)).any (·.kind == .view) then
      match nodes.find? (·.kind != .view) with
      | some n =>
        stopUnsupported target "view over a table"
          ("the target is a logical view and its closure contains the table " ++ n.name ++
            ": what such a view shows depends on the inputs at the time the table was last run and on the inputs at the time the view is read; this meaning over two input states is not supported")
      | none => .ok ()
    else .ok ()

/-- The nodes with the compiled SQL the artifact has for them. -/
def nodeSqls (nodes : List RawNode) : M (List (RawNode × String)) :=
  nodes.mapM fun n =>
    match n.compiledSql with
    | some sql => .ok (n, sql)
    | none => stopFailed ("node " ++ n.name ++ " has no compiled SQL")

/-- Steps 1 to 5 of the judgement (the command line, the reading, the bundle, the declared
schemas, the kinds of the nodes).

意味: 判定の 1〜5。コマンドライン、`read` の読み取り、解析器の束、宣言されたスキーマ、閉包のノードの
種別（増分更新のノードを含む閉包と、対象が論理ビューでテーブルを含む閉包は、対応範囲外）。 -/
def static (sha : ByteArray → String) (i : StepInput) : M Static := do
  let inv ← invocation i.read.options
  checkHandOver i inv
  let (report, tr) ← targetReading i
  let content := report.reading.extraction.content
  checkBundle sha i
  let (declared, schemasDigest) ← declaredSchemas sha i content
  let sources ← sourcesOf declared tr.sources
  let nodes ← closureNodes content tr.closure
  checkKinds tr.name nodes
  let sqls ← nodeSqls nodes
  pure ⟨inv, report, tr, schemasDigest, sources, sqls⟩

/-- A node of the closure with the table names the analyzer listed for its SQL (round A). -/
structure Mentioned where
  node : RawNode
  sql : String
  request : Request
  names : List String
  payload : ByteArray

/-- Answers must belong to requests of this run. -/
def checkResponses (nodes : List RawNode) (responses : List Response) : M Unit := do
  let known := nodes.flatMap fun n => [namesId n.name, analyzeId n.name]
  if let some r := responses.find? fun r => !known.contains r.id then
    stopFailed ("an answer to the request " ++ r.id ++ ", which was not asked")
  if !(responses.map (·.id)).Nodup then stopFailed "two answers to one request"

/-- **The requests of round A**: for every node of the closure, the request for the table
names its SQL mentions. A function of the descriptor set and of the nodes with their SQL;
no answer takes part.

意味: 第 A 段の要求。閉包のノードごとに、その SQL が挙げるテーブル名を求める要求。記述子集合と、
ノードとその SQL だけから決まり、答えには依らない。 -/
def namesRequests (ds : Descriptors) (sqls : List (RawNode × String)) : M (List Request) :=
  sqls.mapM fun x =>
    encodeRequest ds (namesId x.1.name) .extractTableNames
      (GoogleSql.Analyzer.extractRequest GoogleSql.Analyzer.settings x.2)

/-- Round A: the answers to the requests for table names; the requests still unanswered
are asked for. -/
def roundA (ds : Descriptors) (responses : List Response) (sqls : List (RawNode × String))
    (asked : List Request) : M (List Mentioned) := do
  let namesAnswers ← ((sqls.zip asked).mapM fun ((n, sql), r) => do
    match ← answerOf ds responses n.name r with
    | none => pure (n, sql, r, none)
    | some (m, payload) =>
      match GoogleSql.Analyzer.tableNames? m with
      | some names => pure (n, sql, r, some (names, payload))
      | none => stopFailed ("request " ++ r.id ++ ": the answer is not a list of table names"))
  let missing := namesAnswers.filterMap fun (_, _, r, a) => if a.isNone then some r else none
  if !missing.isEmpty then .error (.need missing sqls.length)
  pure (namesAnswers.filterMap fun (n, sql, r, a) =>
    a.map fun (names, payload) => ⟨n, sql, r, names, payload⟩)

/-- The dependency graph of the project with, for the nodes of the closure, the table
names the analyzer listed (looked up by the name of the node; a node outside the closure
was not asked for and has none: the check reads only the closure). -/
def graphOf (sha : ByteArray → String) (content : Content) (mentioned : List Mentioned) :
    Dependency.Graph :=
  let refsOf (node : String) : String → List String := fun _ =>
    ((mentioned.find? fun x => x.node.name == node).map (·.names)).getD []
  { nodes := content.nodes.map fun n =>
      Adapter.RawNode.toNode (refsOf n.name) (fun d => sha d.canonical.toUTF8) n
    sources := content.sources }

/-- Step 6: the answers belong to requests, round A, and the check of the declared
dependencies against what the SQL mentions. -/
def prepare (sha : ByteArray → String) (ds : Descriptors) (responses : List Response)
    (st : Static) : M (List Mentioned × Dependency.Graph) := do
  checkResponses (st.sqls.map (·.1)) responses
  let asked ← namesRequests ds st.sqls
  let mentioned ← roundA ds responses st.sqls asked
  let g := graphOf sha st.content mentioned
  if !Dependency.checkClosure g st.tr.name st.tr.closure then
    stopInput (closureDiagnosis g st.tr.closure)
  pure (mentioned, g)

/-- **The tables a node is analysed against**: one per declared dependency — the declared
schema of a source, or the table of a translated node with the columns derived from its
own translation (`internalTable`).

意味: ノードを解析するときに解析器に渡すテーブル。宣言された依存先ごとに 1 つ: 宣言された入力なら
その宣言、変換済みのノードなら、その変換から導出した列を持つテーブル。 -/
def nodeTables (sources : List Schema.Table) (done : List NodeOut) (node : String)
    (deps : List String) : M (List Schema.Table) :=
  deps.mapM fun d =>
    match sources.find? (·.table == d), done.find? (·.name == d) with
    | some t, _ => .ok t
    | none, some dn => .ok (internalTable dn.name dn.columns)
    | none, none => stopFailed ("dependency " ++ d ++ " of node " ++ node ++ " has no schema")

/-- **The request of round B for one node**: a function of the descriptor set, the tables
the node is analysed against, its name and its SQL; no answer takes part other than
through the derived columns in `tables`.

意味: 第 B 段の、ノード 1 つの解析の要求。記述子集合、解析に使うテーブル、ノードの名前と SQL だけから
決まる。 -/
def analyzeRequestOf (ds : Descriptors) (tables : List Schema.Table) (node sql : String) :
    M Request :=
  match GoogleSql.Analyzer.analyzeRequest GoogleSql.Analyzer.settings tables sql with
  | .ok m => encodeRequest ds (analyzeId node) .analyze m
  | .error (.unknownType t c ty) =>
    stopUnsupported node "type unknown to the analyzer"
      (GoogleSql.Analyzer.RequestRefusal.describe (.unknownType t c ty))
  | .error (.tableName t) => stopInput (GoogleSql.Analyzer.RequestRefusal.describe (.tableName t))

/-- Steps 7 and 8 for one node of the closure: skipped while a node it depends on is not
translated; asked for when its answer is missing; otherwise translated. -/
def roundBStep (sha : ByteArray → String) (ds : Descriptors) (responses : List Response)
    (names : List String) (sources : List Schema.Table) (g : Dependency.Graph) (p : Progress)
    (x : Mentioned) : M Progress :=
  if !((x.node.declaredDeps.filter names.contains).all fun d => p.done.any (·.name == d)) then
    .ok p
  else
    match nodeTables sources p.done x.node.name x.node.declaredDeps with
    | .error e => .error e
    | .ok tables =>
      match analyzeRequestOf ds tables x.node.name x.sql with
      | .error e => .error e
      | .ok request =>
        match answerOf ds responses x.node.name request with
        | .error e => .error e
        | .ok none => .ok { p with needed := p.needed ++ [request] }
        | .ok (some (m, payload)) =>
          match translateNode tables x.node.name (x.names.filterMap g.resolve) m with
          | .error e => .error e
          | .ok (r, q, cols, reads) =>
            .ok { p with
              done := p.done ++
                [{ name := x.node.name
                   definitionDigest := sha x.node.definition.canonical.toUTF8
                   kind := Adapter.kindName x.node.kind
                   view := x.node.kind == .view
                   query := q, columns := cols, reads := reads, stmt := r, tables := tables }]
              exchanges := p.exchanges ++
                [⟨x.request.id, x.request.entry.name, sha x.request.payload, sha x.payload⟩,
                 ⟨request.id, request.entry.name, sha request.payload, sha payload⟩] }

/-- The translation of a finished run. -/
def assemble (i : StepInput) (st : Static) (progress : Progress) : Translation :=
  { framework := i.framework
    target := st.tr.name
    order := st.tr.closure
    nodes := progress.done
    sources := st.sources
    bundle := i.bundle
    settings := GoogleSql.Analyzer.settings
    schemasSha256 := st.schemasDigest
    artifacts := i.read.artifacts.flatMap fun a =>
      a.files.map (fun f => (a.option, f.name, f.sha256)) ++
        a.texts.map (fun t => (a.option, t.path, t.sha256))
    exchanges := progress.exchanges
    warnings := st.report.reading.warnings
    readingPremises := Adapter.outsidePremises st.report.reading
    notAnalysed := st.tr.outside }

/-- The translated node as an item of the closure theorems. -/
def NodeOut.item (n : NodeOut) : Item :=
  { name := n.name, stmt := n.stmt, tables := n.tables, query := n.query, columns := n.columns
    view := n.view }

/-- 意味: 変換の結果のノードを、閉包の定理（`translate_closure_sound`）の言葉で並べたもの。 -/
def Translation.items (t : Translation) : List Item := t.nodes.map NodeOut.item

/-- 意味: 変換の結果の、解決済みの文の並び（テーブルを作る文と、論理ビューを作る文）。 -/
def Translation.stmts (t : Translation) : List (String × Stmt) := closureStmts t.items

/-- **Step 9: what is checked of a translation before it is delivered.** The names of the
sources and of the nodes are pairwise different; the target has a meaning in the model
(`Old.Pipeline.targetSupported`); the model is well typed as a whole (`Old.Pipeline.typeClosure`)
with the derived column types; the query of every logical view is in the fragment that
cannot fail (`Old.Pipeline.inexactView?`; otherwise outside the supported range).

意味: 変換を渡す前に確かめること。入力のテーブルとノードの名前がどれも互いに異なる。対象について
モデルの意味が定まっている。モデルの全体が型付けでき、導出した列の型と一致する。論理ビューの
クエリがどれも、失敗しない範囲にある（そうでなければ対応範囲外として断る）。 -/
def deliver (format : Cli.Format) (toFile : Bool) (t : Translation) :
    M (Cli.Format × Bool × Translation) :=
  if (t.sources.map (·.table) ++ t.nodes.map (·.name)).Nodup then
    if Old.Pipeline.targetSupported t.model t.target then
      match Old.Pipeline.typeClosure Registry.core (catalogOf t.sources) t.model with
      | none =>
        match Old.Pipeline.typeCulprit Registry.core (catalogOf t.sources)
            (t.model.map fun x => (x.1, x.2.program)) with
        | some (n, _) =>
          stopFailed ("node " ++ n ++ ": the translated query is not well typed in the formal model (an inconsistency between the reading of the analyzer's answer, the conversion and the typing)")
        | none => stopFailed "the translated closure is not well typed in the formal model"
      | some typed =>
        match t.nodes.find? fun n => typed n.name ≠ some (n.columns.map (·.type)) with
        | some n =>
          stopFailed ("node " ++ n.name ++ ": the output column types derived from the analyzer's answer are not the ones the typing of the converted query gives")
        | none =>
          match Old.Pipeline.inexactView? Registry.core typed (catalogOf t.sources) [] t.model with
          | some n =>
            stopUnsupported n "logical view whose query may fail"
              "the query of this view (or of a view it reads) contains an expression that can fail on some input, or is not in the fragment with exactly one result; BigQuery may run a reader of such a view successfully without evaluating the failing expression, and no meaning is given to that here"
          | none => .ok (format, toFile, t)
    else
      stopFailed "the target is a logical view and the closure contains a table (expected to be refused earlier)"
  else stopFailed "two tables of the closure (external inputs and nodes) have the same name"

/-- The end of the rounds: the requests still needed, or step 9 and the answer. -/
def finish (i : StepInput) (st : Static) (progress : Progress) :
    M (Cli.Format × Bool × Translation) :=
  if !progress.needed.isEmpty then
    .error (.need progress.needed (st.sqls.length - progress.done.length - 1))
  else if progress.done.length ≠ st.sqls.length then
    stopFailed "a node of the closure could be neither translated nor asked for"
  else deliver st.inv.format (st.inv.get .out).isSome (assemble i st progress)

/-- The judgement of one step: the delivered translation, or the end without one. -/
def run (sha : ByteArray → String) (i : StepInput) : M (Cli.Format × Bool × Translation) :=
  match static sha i with
  | .error e => .error e
  | .ok st =>
    match Descriptors.ofFileDescriptorSet i.descriptor with
    | .error e => stopFailed ("the descriptor set cannot be read: " ++ e)
    | .ok ds =>
      match prepare sha ds i.responses st with
      | .error e => .error e
      | .ok mg =>
        match mg.1.foldlM (roundBStep sha ds i.responses st.content.names st.sources mg.2)
            (⟨[], [], []⟩ : Progress) with
        | .error e => .error e
        | .ok progress => finish i st progress

/-! ## The step -/

/-- **One step of the operation `translate`.** `sha` computes the SHA-256 of bytes, in
lower-case hexadecimal (it is used for the digest of the descriptor set, of the node
definitions, and of the requests and answers; the executable passes the implementation).

意味: 操作 `translate` の 1 段。シェルが渡したものから、解析器への次の要求か、実行の終わりを決める。
判定の順は、冒頭のとおり。状態を持たず、同じ入力には同じ答えを返す。 -/
def step (sha : ByteArray → String) (i : StepInput) : StepOutput :=
  match run sha i with
  | .ok (format, toFile, t) => .done format toFile t
  | .error e => e.output

/-! ## What a delivered translation satisfies

The theorems of this section are about `step` itself, the function the executable runs.
For one call that ends with a delivered translation they establish the premises of
`translate_closure_sound` and say where every resolved statement comes from: it is
`GoogleSql.Resolved.read` of `Proto.decode` of the answer the hand-over carries for the request
`analyze:<node>`. They say nothing about a run of several calls (that the answers of a
later call are those of an earlier one is the shell's), about the analyzer (that the
answer is the resolution of the SQL of the node against the catalog of the request), or
about the decoder and the reader beyond their being the functions applied. -/

theorem foldlM_inv {α β ε : Type} (I : β → Prop) (f : β → α → Except ε β)
    (hstep : ∀ p x p', I p → f p x = .ok p' → I p') :
    ∀ (l : List α) (init r : β), I init → l.foldlM f init = .ok r → I r
  | [], init, r, h0, h => by
    have : init = r := by simpa [pure, Except.pure] using h
    exact this ▸ h0
  | x :: l, init, r, h0, h => by
    rw [List.foldlM_cons] at h
    cases hx : f init x with
    | error e => simp [hx, bind, Except.bind] at h
    | ok p =>
      have h' : l.foldlM f p = .ok r := by simpa [hx, bind, Except.bind] using h
      exact foldlM_inv I f hstep l p r (hstep _ _ _ h0 hx) h'

theorem mapM_ok_mem {α β ε : Type} (f : α → Except ε β) :
    ∀ (l : List α) (r : List β), l.mapM f = .ok r → ∀ b ∈ r, ∃ a ∈ l, f a = .ok b
  | [], r, h, b, hb => by
    have : r = [] := by simpa [pure, Except.pure] using h.symm
    subst this
    cases hb
  | a :: l, r, h, b, hb => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | error e => simp [ha, bind, Except.bind] at h
    | ok b0 =>
      cases hl : l.mapM f with
      | error e => simp [ha, hl, bind, Except.bind] at h
      | ok bs =>
        have : b0 :: bs = r := by simpa [ha, hl, bind, Except.bind, pure, Except.pure] using h
        subst this
        rcases List.mem_cons.1 hb with rfl | hb'
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨a', ha', hfa⟩ := mapM_ok_mem f l bs hl b hb'
          exact ⟨a', List.mem_cons_of_mem _ ha', hfa⟩

theorem translated_snoc : ∀ (items : List Item) (S : List Schema.Table) (it : Item),
    Translated S items →
    (∀ t ∈ it.tables, (S ++ items.map Item.table).find? (·.table == t.table) = some t) →
    GoogleSql.Resolved.convert it.tables it.stmt = .ok it.query →
    GoogleSql.Resolved.derivedColumns it.stmt = .ok it.columns →
    Translated S (items ++ [it])
  | [], S, it, _, h1, h2, h3 => ⟨by simpa using h1, h2, h3, trivial⟩
  | x :: rest, S, it, h, h1, h2, h3 => by
    obtain ⟨a, b, c, d⟩ := h
    exact ⟨a, b, c, translated_snoc rest _ it d (by simpa [List.append_assoc] using h1) h2 h3⟩

theorem find_itemTables (d : String) : ∀ (done : List NodeOut),
    ((done.map NodeOut.item).map Item.table).find? (·.table == d) =
      (done.find? (·.name == d)).map fun n => internalTable n.name n.columns
  | [] => rfl
  | n :: rest => by
    simp only [List.map_cons, List.find?_cons]
    rw [find_itemTables d rest]
    have e : ((Item.table (NodeOut.item n)).table == d) = (n.name == d) := rfl
    rw [e]
    cases (n.name == d) <;> rfl

theorem nodeTables_find {sources : List Schema.Table} {done : List NodeOut} {node : String}
    {deps : List String} {tables : List Schema.Table}
    (h : nodeTables sources done node deps = .ok tables) :
    ∀ t ∈ tables,
      (sources ++ (done.map NodeOut.item).map Item.table).find? (·.table == t.table) = some t := by
  intro t ht
  obtain ⟨d, -, hd⟩ := mapM_ok_mem _ deps tables h t ht
  cases hs : sources.find? (·.table == d) with
  | some t0 =>
    simp only [hs] at hd
    cases hd
    have heq : t.table = d := by simpa using List.find?_some hs
    rw [List.find?_append, heq, hs]
    rfl
  | none =>
    cases hn : done.find? (·.name == d) with
    | none => simp [hs, hn, stopFailed] at hd
    | some dn =>
      simp only [hs, hn] at hd
      cases hd
      have heq : dn.name = d := by simpa using List.find?_some hn
      have ht' : (internalTable dn.name dn.columns).table = d := heq
      rw [List.find?_append, ht', hs, find_itemTables d done, hn]
      rfl

theorem analyzeRequestOf_ok {ds : Descriptors} {tables : List Schema.Table} {node sql : String}
    {r : Request} (h : analyzeRequestOf ds tables node sql = .ok r) :
    r.id = analyzeId node ∧ r.entry = .analyze := by
  unfold analyzeRequestOf at h
  split at h
  · unfold encodeRequest at h
    split at h
    · cases h
      exact ⟨rfl, rfl⟩
    · cases h
  · cases h
  · cases h

theorem answerOf_some {ds : Descriptors} {responses : List Response} {node : String}
    {r : Request} {m : Msg} {payload : ByteArray}
    (h : answerOf ds responses node r = .ok (some (m, payload))) :
    ∃ resp, responses.find? (·.id == r.id) = some resp ∧ resp.reply = .answer 0 payload ∧
      Proto.decode ds r.entry.responseType payload = .ok m := by
  unfold answerOf at h
  split at h
  · cases h
  · rename_i resp hf
    split at h
    · cases h
    · rename_i p hr
      split at h
      · rename_i m' hd
        cases h
        exact ⟨resp, hf, hr, hd⟩
      · cases h
    · cases h
    · cases h
    · cases h
    · cases h

theorem translateNode_ok {tables : List Schema.Table} {node : String} {mentioned : List String}
    {m : Msg} {r : GoogleSql.Resolved.QueryStmt} {q : Query} {cols : List GoogleSql.Resolved.DerivedColumn}
    {reads : List String} (h : translateNode tables node mentioned m = .ok (r, q, cols, reads)) :
    GoogleSql.Resolved.read m = .ok r ∧ GoogleSql.Resolved.convert tables r = .ok q ∧
      GoogleSql.Resolved.derivedColumns r = .ok cols ∧ ∀ t ∈ tables, t.table ∈ scanTables r.scan := by
  unfold translateNode at h
  split at h
  · unfold stopRefusal at h
    split at h <;> cases h
  · rename_i r' hread
    split at h
    · unfold stopRefusal at h
      split at h <;> cases h
    · unfold stopRefusal at h
      split at h <;> cases h
    · rename_i q' cols' hc hd
      simp only at h
      split at h
      · split at h
        · rename_i hall
          cases h
          refine ⟨hread, hc, hd, ?_⟩
          intro t ht
          have := List.all_eq_true.1 hall t ht
          simpa using this
        · cases h
      · cases h

/-- 意味: 変換したノードの解決済みの文が、渡された答えから読んだものであること。要求
`analyze:<ノード名>` への答えが渡された答えの中にあり、解析器がそれを受理した答え（状態 0）として
返していて、その中身を記述子集合で復号し（`Proto.decode`）、許可リストで読んだもの
（`GoogleSql.Resolved.read`）が、そのノードの文である。加えて、その文は、解析のときに渡されたテーブルを
どれも走査している。

例: `mart.valid_orders` の文は、要求 `analyze:flowtract-fixture.mart.valid_orders` への答えの
バイト列を復号して読んだ SELECT 文の木である。 -/
def Analysed (ds : Descriptors) (responses : List Response) (n : NodeOut) : Prop :=
  (∀ t ∈ n.tables, t.table ∈ scanTables n.stmt.scan) ∧
    ∃ resp payload m, responses.find? (·.id == analyzeId n.name) = some resp ∧
      resp.reply = .answer 0 payload ∧
      Proto.decode ds GoogleSql.Analyzer.Entry.analyze.responseType payload = .ok m ∧
      GoogleSql.Resolved.read m = .ok n.stmt

theorem roundBStep_inv (sha : ByteArray → String) (ds : Descriptors) (responses : List Response)
    (names : List String) (sources : List Schema.Table) (g : Dependency.Graph)
    (p : Progress) (x : Mentioned) (p' : Progress)
    (hI : Translated sources (p.done.map NodeOut.item) ∧ ∀ n ∈ p.done, Analysed ds responses n)
    (h : roundBStep sha ds responses names sources g p x = .ok p') :
    Translated sources (p'.done.map NodeOut.item) ∧ ∀ n ∈ p'.done, Analysed ds responses n := by
  unfold roundBStep at h
  split at h
  · cases h
    exact hI
  · split at h
    · cases h
    · rename_i tables htab
      split at h
      · cases h
      · rename_i request hreq
        split at h
        · cases h
        · cases h
          exact hI
        · rename_i m payload hans
          split at h
          · cases h
          · rename_i r q cols reads htr
            cases h
            obtain ⟨hread, hconv, hder, hscan⟩ := translateNode_ok htr
            obtain ⟨hid, hentry⟩ := analyzeRequestOf_ok hreq
            obtain ⟨resp, hf, hr, hd⟩ := answerOf_some hans
            rw [hid] at hf
            rw [hentry] at hd
            refine ⟨?_, ?_⟩
            · simp only [List.map_append, List.map_cons, List.map_nil]
              exact translated_snoc _ _ _ hI.1 (nodeTables_find htab) hconv hder
            · intro n hn
              rcases List.mem_append.1 hn with hn | hn
              · exact hI.2 n hn
              · simp only [List.mem_singleton] at hn
                subst hn
                exact ⟨hscan, resp, payload, m, hf, hr, hd, hread⟩

/-- **What holds of a translation that `step` delivers.** The premises of
`translate_closure_sound`, the checks of step 9, and the origin of every statement.

意味: `step` が渡した変換について成り立つこと。意味保存の定理（`translate_closure_sound`）の前提の
すべてと、渡す前の検査と、各ノードの文の出どころ。

* `nodup` — 入力のテーブルの名前とノードの名前が、どれも互いに異なる。
* `translated` — ノードが、入力の宣言と、それより前のノードの導出した列のもとで、順に変換された
  ものである。
* `scanned` — どのノードの文も、変換のときに渡されたテーブルを、すべて走査している。
* `typed` — モデルの全体が型付けできる。
* `model` — 渡したモデルは、変換したノードの並びが定めるモデルである。
* `supported` — 対象について、モデルの意味が定まっている（論理ビューが対象なら、閉包は論理ビュー
  だけである）。
* `exact` — 論理ビューのクエリは、どれも失敗しない範囲にある。
* `analysed` — 各ノードの文は、渡された答えを復号して読んだものである（`Analysed`）。 -/
structure Established (i : StepInput) (T : Translation) : Prop where
  nodup : (T.sources.map (·.table) ++ T.items.map (·.name)).Nodup
  translated : Translated T.sources T.items
  scanned : ∀ it ∈ T.items, ∀ t ∈ it.tables, t.table ∈ scanTables it.stmt.scan
  typed : (Old.Pipeline.typeClosure Registry.core (catalogOf T.sources) (closureModel T.items)).isSome
  model : closureModel T.items = T.model
  supported : Old.Pipeline.targetSupported T.model T.target = true
  exact : ∃ typed, Old.Pipeline.typeClosure Registry.core (catalogOf T.sources) T.model = some typed ∧
    Old.Pipeline.inexactView? Registry.core typed (catalogOf T.sources) [] T.model = none
  analysed : ∃ ds, Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧
    ∀ n ∈ T.nodes, Analysed ds i.responses n

theorem closureModel_items (T : Translation) : closureModel T.items = T.model := by
  simp only [closureModel, Translation.items, Translation.model, List.map_map]
  rfl

theorem deliver_ok {format format' : Cli.Format} {toFile toFile' : Bool} {t T : Translation}
    (h : deliver format toFile t = .ok (format', toFile', T)) :
    T = t ∧ (t.sources.map (·.table) ++ t.nodes.map (·.name)).Nodup ∧
      Old.Pipeline.targetSupported t.model t.target = true ∧
      ∃ typed, Old.Pipeline.typeClosure Registry.core (catalogOf t.sources) t.model = some typed ∧
        Old.Pipeline.inexactView? Registry.core typed (catalogOf t.sources) [] t.model = none := by
  unfold deliver at h
  split at h
  · rename_i hnd
    split at h
    · rename_i hsup
      split at h
      · split at h <;> cases h
      · rename_i typed hty
        split at h
        · cases h
        · split at h
          · cases h
          · rename_i hx
            cases h
            exact ⟨rfl, hnd, hsup, typed, hty, hx⟩
    · cases h
  · cases h

/-- 題名: 変換の判定が変換を渡したなら、その変換は意味保存の定理の前提をすべて満たし、各ノードの文は渡された答えを読んだもの

**`step` が変換を渡したなら、その変換は意味保存の定理の前提をすべて満たし、各ノードの文は、
渡された答えを復号して読んだものである。** 実行ファイルが動かす関数 `step` そのものについての定理で
ある。1 回の呼び出しについて述べる: 入力 `i` に対して `step` が変換 `T` を渡して終わったなら、
`Established i T` が成り立つ。

述べていないこと: 解析器の答えが、そのノードの SQL を、要求のカタログのもとで解決したものであること
（信頼境界）。複数回の呼び出しのあいだで、シェルが同じ答えを渡すこと。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体。例: `mart.valid_orders` を対象とする最後の段の入力
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか。例: JSON、書かない
* `T` — 渡された変換。例: `mart.valid_orders` 1 ノードの変換 -/
theorem step_translated (sha : ByteArray → String) (i : StepInput) (format : Cli.Format)
    (toFile : Bool) (T : Translation) (h : step sha i = .done format toFile T) :
    Established i T := by
  unfold step at h
  split at h
  · rename_i f tf t hrun
    cases h
    unfold run at hrun
    split at hrun
    · cases hrun
    · rename_i st hst
      split at hrun
      · cases hrun
      · rename_i ds hds
        split at hrun
        · cases hrun
        · rename_i mg hprep
          split at hrun
          · cases hrun
          · rename_i progress hfold
            have hinv := foldlM_inv
              (fun p : Progress => Translated st.sources (p.done.map NodeOut.item) ∧
                ∀ n ∈ p.done, Analysed ds i.responses n)
              _ (fun p x p' hI hp => roundBStep_inv sha ds i.responses _ _ _ p x p' hI hp)
              mg.1 ⟨[], [], []⟩ progress ⟨trivial, fun n hn => nomatch hn⟩ hfold
            unfold finish at hrun
            split at hrun
            · cases hrun
            · split at hrun
              · cases hrun
              · obtain ⟨rfl, hnd, hsup, typed, hty, hx⟩ := deliver_ok hrun
                have hm := closureModel_items (assemble i st progress)
                have hnames : (assemble i st progress).items.map (·.name) =
                    (assemble i st progress).nodes.map (·.name) := by
                  simp only [Translation.items, List.map_map]
                  rfl
                exact
                  { nodup := by rw [hnames]; exact hnd
                    translated := hinv.1
                    scanned := by
                      intro it hit
                      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hit
                      exact (hinv.2 n hn).1
                    typed := by rw [hm, hty]; rfl
                    model := hm
                    supported := hsup
                    exact := ⟨typed, hty, hx⟩
                    analysed := ⟨ds, hds, hinv.2⟩ }
  · rename_i e _
    cases e <;> cases h

/-- 題名: 変換の判定が渡した変換では、宣言に合う入力について、解決済みの文の実行と形式モデルが対象に許す結果は同じ

**`step` が渡した変換について、解決済みの文を依存の順に実行することと、渡した形式モデルは、
対象について同じ結果を許す。** 入力のデータベースが、宣言された入力テーブルのスキーマに合っている
とき、渡された答えを復号して読んだ文（テーブルを作る文と、論理ビューを作る文）を実行して対象に
ついて許される結果は、渡したモデル（`Translation.model`）が `Old.Pipeline.closureSem` のもとで、値の
モデルのデータベースについて許す結果と、ちょうど同じである。`step_translated` と
`translate_closure_sound` を合わせたもので、前提は `step` が変換を渡したことと、データベースが宣言に
合っていることだけである。

述べていないこと: 文の実行の定義（`closureStmtsSem`）が、枠組みと BigQuery の実際の実行であること。
とくに、文の側でのビューの扱い（`stmtWithViews`）は、モデルの側（`Old.Pipeline.withViews`）と同じ定義を
解決済みの文の上に書き直したものなので、この定理は、ビューを読む文の扱い（ビューを先に評価してから
読む。加えて、ビューの絞り込みを外した行の上で読む側が失敗するなら、失敗を許す）を独立には確かめて
いない（信頼境界）。
解析器の答えが、その SQL の解決であること。読み取り（`GoogleSql.Resolved.read`）と復号（`Proto.decode`）が、
答えの意味を落としていないこと。

変数:
* `sha`、`i`、`format`、`toFile`、`T` — `step_translated` と同じ
* `ctx` — 実行時の文脈。例: ある実行の時刻と設定
* `db` — 宣言されたすべての列を持つ入力データベース。例: `raw.orders` に 6 列の行が 3 つ
* `o` — 対象についての結果。例: 2 行のテーブルを返して成功した -/
theorem step_sound {U : Type} (sha : ByteArray → String) (i : StepInput) (format : Cli.Format)
    (toFile : Bool) (T : Translation) (h : step sha i = .done format toFile T) (ctx : GoogleSql.Ctx)
    (db : GoogleSql.Resolved.FullDb U) (hdb : GoogleSql.Resolved.FullConforms T.sources db) (o : Outcome GoogleSql.Table) :
    closureStmtsSem ⟨Registry.core, ctx⟩ (GoogleSql.Resolved.layoutOf (schemasAfter T.sources T.items))
        T.stmts T.target db o ↔
      Old.Pipeline.closureSem (GoogleSql.srcSem ⟨Registry.core, ctx⟩) Old.Pipeline.queryReads
        Old.Pipeline.queryUnfiltered T.model T.target
        (GoogleSql.Resolved.erase (GoogleSql.Resolved.layoutOf (schemasAfter T.sources T.items)) db) o := by
  have e := step_translated sha i format toFile T h
  rw [← e.model]
  exact translate_closure_sound (env := ⟨Registry.core, ctx⟩) GoogleSql.core_consistent T.sources
    T.items T.target e.nodup e.translated e.scanned e.typed db hdb o

/-- 題名: 変換の判定の1〜5と第A段の解析器への要求は、渡された解析器の答えによらない

**判定の 1〜5 と、第 A 段の要求は、渡された答えに依らない。** 答えの一覧だけが違う 2 つの入力に
対して、`static` は同じ結果を返す。したがって、段を重ねても、読み取り、対象、閉包、入力の宣言、
各ノードの SQL と、それらだけから決まる第 A 段の要求（`namesRequests`）は変わらない。

変数:
* `sha` — バイト列の SHA-256 を求める関数
* `i` — シェルが渡したもの全体
* `rs` — 別の答えの一覧。例: 次の段で渡される、答えが 1 つ増えた一覧 -/
theorem static_responses (sha : ByteArray → String) (i : StepInput) (rs : List Response) :
    static sha { i with responses := rs } = static sha i := rfl

end Flowtract.Translate
