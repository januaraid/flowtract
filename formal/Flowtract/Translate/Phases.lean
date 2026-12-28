import Flowtract.Proto.OwnTable
import Flowtract.GoogleSql.Analyzer.Paired
import Flowtract.Translate.Delivered
import Flowtract.Translate.Declare
import Flowtract.Translate.Places
import Flowtract.Schema.Json
import Flowtract.Schema.Import
import Std.Data.HashMap

/-!
# Flowtract.Translate.Phases — the parts of a step before a statement is read

What the shell hands over, the ends of a run, and steps 1 to 6 of the judgement (`Flowtract.Translate`),
each as a function of its own, with what is known when it succeeds.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (Json ReadInput Answer RawNode Content)
open Flowtract.Proto (Descriptors Msg)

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

/-! ### One request, two calls

An answer about the meaning of a statement never passes without the one about its syntax: the identifiers say which of the two an answer is, and `joined` makes a failure of a meaning alone and of one with two answers about its syntax. -/

/-- 意味: 文字列 `s` が `tag` で始まれば、その残り。 -/
def afterTag? (tag s : String) : Option String := if tag.toList.isPrefixOf s.toList then some (String.ofList (s.toList.drop tag.toList.length)) else none

theorem afterTag_append (tag s : String) : afterTag? tag (tag ++ s) = some s := by simp [afterTag?, String.toList_append]

theorem afterTag_some {tag s r : String} (h : afterTag? tag s = some r) : s = tag ++ r := by
  unfold afterTag? at h
  split at h
  · rename_i hp
    cases h
    obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 hp
    apply String.toList_inj.1
    rw [String.toList_append, String.toList_ofList, ← ht, List.drop_left]
  · cases h

/-- 意味: 要求の識別名 `id` のうち、解析の呼び出しのものと、構文木の呼び出しのもの。 -/
def meaningId (id : String) : String := "meaning:" ++ id
def syntaxId (id : String) : String := "syntax:" ++ id

/-- 意味: 要求 `r` を、モジュールの 1 回の呼び出しごとに分けたもの。解析の要求は、解析と、同じ文字列の構文木の 2 つになる（`GoogleSql.Analyzer.Paired`）。 -/
def Request.calls (r : Request) : List Request := match r.entry, GoogleSql.Analyzer.unpack r.payload with
  | .analyze, some (a, s) => [⟨meaningId r.id, .analyze, a⟩, ⟨syntaxId r.id, .parseScript, s⟩]
  | _, _ => [r]

/-- 意味: 要求の識別名 `ids` に対して、呼び出しの識別名でありうるもの。 -/
def callIds (ids : List String) : List String := ids.flatMap fun i => [i, meaningId i, syntaxId i]

/-- 意味: 解析の答えと、同じ文字列の構文木の答えを、1 つの答えにしたもの。どちらかが受理でなければ、その答え。 -/
def Reply.beside : Reply → Reply → Reply
  | .answer 0 a, .answer 0 s => if a.size < 256 ^ 8 then .answer 0 (GoogleSql.Analyzer.pack a s) else .trap "the answer is too long"
  | .answer 0 _, r => r
  | r, _ => r

/-- The answers about the syntax, by the identifier of the request. Two answers to one request are a failure: nothing says which of them is right. -/
private def syntaxReplies (rs : List Response) (m : Std.HashMap String Reply) : Std.HashMap String Reply :=
  rs.foldl (fun m r => match afterTag? "syntax:" r.id with
    | some i => m.insert i (if (m[i]?).isSome then .trap "there are two answers about the syntax of this statement" else r.reply)
    | none => m) m

/-- 意味: 呼び出しごとの答えを、要求（`Request`）ごとの答えに戻したもの。解析の答えに、構文木の答えが無いか、2 つ以上あれば、モジュールの失敗として扱う。 -/
def joined (rs : List Response) : List Response :=
  let beside := syntaxReplies rs ∅
  rs.filterMap fun r => match afterTag? "meaning:" r.id with
    | some i => some ⟨i, (beside[i]?).elim (.trap "there is no answer about the syntax of this statement") r.reply.beside⟩
    | none => if (afterTag? "syntax:" r.id).isSome then none else some r

private theorem syntaxReplies_one {i : String} {n : Nat} {v : ByteArray} : ∀ (rs : List Response) (m : Std.HashMap String Reply), (syntaxReplies rs m)[i]? = some (.answer n v) →
    (m[i]? = some (.answer n v) ∧ rs.filter (·.id = syntaxId i) = []) ∨ (m[i]? = none ∧ rs.filter (·.id = syntaxId i) = [⟨syntaxId i, .answer n v⟩])
  | [], _, h => .inl ⟨h, rfl⟩
  | r :: rs, m, h => by
    have ih := syntaxReplies_one rs _ h
    dsimp only at ih
    split at ih
    · rename_i j hj
      have hr := afterTag_some hj
      rw [Std.HashMap.getElem?_insert] at ih
      by_cases e : j = i
      · subst e
        have hid : r.id = syntaxId j := hr
        simp only [beq_self_eq_true, ite_true] at ih
        rcases ih with ⟨h1, h2⟩ | ⟨h1, _⟩
        · split at h1
          · cases h1
          · rename_i hn
            refine .inr ⟨by simpa using hn, ?_⟩
            rw [List.filter_cons, ite_eq_left (by simp [hid]), h2]
            obtain ⟨a, b⟩ := r
            cases hid; cases h1; rfl
        · cases h1
      · have hid : r.id ≠ syntaxId i := fun h => e (by
          have h1 := afterTag_append "syntax:" i
          rw [show "syntax:" ++ i = r.id from h.symm, hj] at h1
          exact Option.some.inj h1)
        simp only [beq_iff_eq, e, ite_false] at ih
        rwa [List.filter_cons, ite_eq_right (by simp [hid])]
    · rename_i hj
      have hid : r.id ≠ syntaxId i := fun h => by
        have h1 := afterTag_append "syntax:" i
        rw [show "syntax:" ++ i = r.id from h.symm, hj] at h1
        cases h1
      rwa [List.filter_cons, ite_eq_right (by simp [hid])]

private theorem beside_ok {a s : Reply} {p : ByteArray} (h : a.beside s = .answer 0 p) :
    ∃ x y, a = .answer 0 x ∧ s = .answer 0 y ∧ GoogleSql.Analyzer.unpack p = some (x, y) := by
  unfold Reply.beside at h
  split at h
  · split at h
    · rename_i hs
      cases h
      exact ⟨_, _, rfl, rfl, GoogleSql.Analyzer.unpack_pack hs⟩
    · cases h
  all_goals (subst h; simp_all)

/-- 題名: 受理された答えは、呼び出しへの答えそのものか、同じ識別名の、解析の答えと構文木の答えの対である

構文木の答えが無い解析の答えと、同じ要求への構文木の答えが 2 つ以上ある解析の答えは、受理された答えにならない。

変数:
* `rs` — 呼び出しごとの答え
* `r` — 要求ごとに戻した答えの 1 つ
* `p` — その内容 -/
theorem joined_from {rs : List Response} {r : Response} {p : ByteArray} (h : r ∈ joined rs) (hp : r.reply = .answer 0 p) :
    (r ∈ rs ∧ afterTag? "meaning:" r.id = none ∧ afterTag? "syntax:" r.id = none) ∨
      ∃ a s, ⟨meaningId r.id, .answer 0 a⟩ ∈ rs ∧ rs.filter (·.id = syntaxId r.id) = [⟨syntaxId r.id, .answer 0 s⟩] ∧ GoogleSql.Analyzer.unpack p = some (a, s) := by
  obtain ⟨x, hx, h⟩ := List.mem_filterMap.1 h
  split at h
  · rename_i i hi
    cases h
    dsimp only at hp ⊢
    cases hb : (syntaxReplies rs ∅)[i]? with
    | none => rw [hb] at hp; cases hp
    | some v =>
      rw [hb, Option.elim_some] at hp
      obtain ⟨n, w⟩ := x
      cases afterTag_some hi
      obtain ⟨a, b, h1, h2, h3⟩ := beside_ok hp
      dsimp only at h1
      subst h1 h2
      exact .inr ⟨a, b, hx, ((syntaxReplies_one rs ∅ hb).resolve_left (by simp)).2, h3⟩
  · rename_i hm
    split at h
    · cases h
    · rename_i hs
      cases h
      exact .inl ⟨hx, hm, by simpa using hs⟩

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
  /-- 意味: 契約を持つ定数の名前、その文書（`flowtract-contracts/3`）、文書の SHA-256。契約の無いプロジェクトでは「なし」。 -/
  contracts : Option (String × Json × String) := none
  /-- 意味: これまでの答えの中の、`VECTOR_SEARCH` の呼び出しの形。プロジェクトに契約が無いときの契約を、これから作る（`withSearches`）。何が入っていても、
  述べることは変わらない。 -/
  made : List Searched := []

/-- 意味: 答えの中の `VECTOR_SEARCH` の呼び出しの形を、答えから読んで書き入れたもの。変換の 1 段（`step`）の前に行う。読めない答えがあれば、道具の失敗。 -/
def StepInput.searched (i : StepInput) : Except String StepInput :=
  (searchesIn i.descriptor (i.responses.filterMap fun r => match r.reply with | .answer 0 p => some p | _ => none)).map fun made => { i with made }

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

/-! ## Ends of a run -/

/-- An end of a step that is not a delivered translation: the requests still needed, the
refusal of the reading, or the end without a result.

意味: 変換を渡さない 1 段の終わり。解析器への要求、`read` の規則による拒否、結果の無い終了。 -/
inductive Stop where
  | need (requests : List Request) (roundsLeft : Nat)
  | refused (answer : Answer)
  | stopped (outcome : Cli.Outcome) (message : String)

abbrev M := Except Stop

def stopInput {α : Type} (detail : String) : M α :=
  .error (.stopped (.input (.artifact detail)) ("unusable input: " ++ detail))

def stopUnsupported {α : Type} (node feature detail : String) : M α :=
  .error (.stopped (.unsupported (.artifact [(node, feature, detail)]))
    ("outside the supported range: " ++ (if node = "" then "" else node ++ ": ") ++ feature ++
      ": " ++ detail))

def stopFailed {α : Type} (detail : String) : M α :=
  .error (.stopped (.failed detail) ("failure of the tool: " ++ detail))

/-- The most answers a run asks the analyzer for. How many a pipeline needs is not known before its scripts are read. -/
def requestLimit : Nat := 1000000

/-- 意味: 要求 `rs` の答えを求める。`roundsLeft` は、これまでの答えの数を上限から引いた数で、答えが増えるたびに減る。上限に達したら、道具の失敗。 -/
def stopNeed {α : Type} (responses : List Response) (rs : List Request) : M α :=
  if responses.length < requestLimit then .error (.need rs (requestLimit - responses.length))
  else stopFailed ("more than " ++ toString requestLimit ++ " requests for the analyzer")

theorem stopNeed_ne {α : Type} {responses : List Response} {rs : List Request} {x : α} : stopNeed responses rs ≠ .ok x := by
  unfold stopNeed; split <;> nofun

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

/-! ## The exchange with the analyzer -/

def namesId (node : String) : String := "names:" ++ node
def analyzeId (node : String) : String := "analyze:" ++ node

/-- The text of a payload, for a message; bytes that are not UTF-8 are not shown. -/
def payloadText (b : ByteArray) : String :=
  match String.fromUTF8? b with
  | some s => s
  | none => "(a message that is not UTF-8)"

/-- 意味: 解析器に渡した表関数の宣言が、入力の表の列の名前を断ったこと。名前の無い列、同じ名前の列、関数の新しい列と同じ名前の列は、
Flowtract が対応していないのであり、SQL の誤りとは限らない。

例: `Invalid table-valued function ML.PREDICT [at 1:16]; output of PREDICT: two columns named p1`。 -/
def refusedColumns (text : String) : Bool :=
  text.startsWith "Invalid table-valued function " &&
    [": two columns named ", ": a column without a name"].any fun s => decide (1 < (text.splitOn s).length)

/-- The words of a name that puts words with a capital together: `CreateView` is `Create`, `View`. -/
def camelWords : List Char → List (List Char)
  | [] => []
  | c :: cs => match camelWords cs with
    | [] => [[c]]
    | w :: ws => if w.head?.any Char.isUpper then [c] :: w :: ws else (c :: w) :: ws

/-- 意味: 「この種類の文には対応していない」という解析器の答えが述べる、文の種類を、SQL の言葉にしたもの。ほかの答えでは「なし」。

例: `Statement not supported: CreateViewStatement [at 1:1]` では `CREATE VIEW`、`AuxLoadDataStatement` では `LOAD DATA`。 -/
def statementKind? (text : String) : Option String :=
  let start := "Statement not supported: ".toList
  if start.isPrefixOf text.toList then
    let ws := ((camelWords ((text.toList.drop start.length).takeWhile Char.isAlpha)).map String.ofList).filter fun w => w != "Statement" && w != "Aux"
    if ws.isEmpty then none else some (" ".intercalate (ws.map String.toUpper))
  else none

/-- 意味: 解析器が文を拒否したことの見出し。関数かモデルが見つからないときは、契約が要るか、名前が知られていないと述べる。テーブルが見つからないときは、ありうる理由を挙げる。解析器の
答えからは、そのどちらであるかは分からない。 -/
def rejectedFeature (text : String) : String :=
  if let some k := statementKind? text then "the statement " ++ k ++ ", a kind of statement outside the supported range"
  else if ["Function not found: ", "Table-valued function not found: ", "Model not found: "].any (text.startsWith ·) then
    "a function or a model that is not known here (external processing needs a contract in the Lean project, and so does a function of the project whose definition is not SQL, or whose body reads tables that no node of the project makes; otherwise the name is unknown to this analyzer)"
  else if refusedColumns text then
    "a table given to an external table function (a limit of Flowtract, not an error of the SQL: every column of that table needs a name, and none may have the name of another one or of an output column of the function, letter case ignored)"
  else if text.startsWith "Table not found: " then
    "statement rejected by the analyzer: a table it reads is not known here (the node does not declare it as a dependency, it has no declared schema, or the body of a function of the project reads it: Flowtract reads no such body. If a node of the project makes the table, write the query of the function into the statement; if none does, declare the table as a dependency of this node too, and write an external contract for the function; at a CALL or an EXECUTE IMMEDIATE that contracts describe, also a table whose rows a contract says it changes, `gives := .table`, and that is not there: write `.newTable` if the processing makes it (a temporary table cannot be declared so), and `.nothing` if the pipeline does not read it)"
  else "statement rejected by the analyzer (invalid SQL, or SQL/schema this analyzer build does not accept" ++ (if (text.splitOn "Templated_SQL_Function:").length > 1 then
      "; in the message, Templated_SQL_Function:f is the function f of the script" else "") ++ ")"

/-- 意味: 解析器の答えの木が、読み取りの上限（`Proto.maxDepth`）より深いことの見出しと、その説明。SQL は正しくてよく、道具の失敗でもない。
Flowtract が読む深さの限界である。

例: `a + b + c + …` は、項の数だけ深くなる。 -/
def nestingFeature : String := "a statement nested deeper than the reader follows"

def nestingText : String :=
  "the tree of this statement is nested deeper than " ++ toString Proto.maxDepth ++ " messages, the limit of the reader (a limit of Flowtract, not an error of the SQL). An expression nests one level per operation: a sum a + b + c + … is as deep as it has terms. Divide it, for example with parentheses into sums of parts, or into columns of an earlier query"

/-- 意味: 解析器の失敗の文が、書式 `%t`、`%T` で書けない型の値についてのものであること。解析器は、そのような FORMAT の呼び出しを断る代わりに失敗する。

例: `%t` なら `INTERNAL: Invalid type for MakeValueAsStringSetter: GEOGRAPHY [at 1:8]`、`%T` なら `MakeValueLiteralSetter`。 -/
def unprintable (text : String) : Bool :=
  ["MakeValueAsStringSetter", "MakeValueLiteralSetter"].any fun f => text.startsWith ("INTERNAL: Invalid type for " ++ f ++ ": ")

def unprintableFeature : String := "FORMAT with %t or %T of a type that this analyzer cannot write (GEOGRAPHY and the like; a limit of Flowtract, not an error of the SQL: write the value with a function of its type, for example ST_ASTEXT)"

/-- 意味: 解析器の失敗の文が、SQL で書いた関数の呼び出しを本体に置き換えられないことを述べていること。原因は SQL の書き方で、道具の失敗ではない。

例: 呼び出しに付けたヒント、本体の `LIMIT` に書いた引数、本体の `WITH RECURSIVE`（`UNIMPLEMENTED: Recursive CTEs inside inlined SQL functions are not supported`）。 -/
def unexpandedCall (text : String) : Bool :=
  (text.splitOn "SQL defined function").length > 1 || (text.splitOn "inlined SQL functions").length > 1 || text.startsWith "INTERNAL: Resolved AST validation failed: " && (text.splitOn "$inlined_").length > 1

def unexpandedFeature : String :=
  "statement rejected by the analyzer: it cannot put the body of a function written in SQL in the place of a call (a limit of Flowtract, not an error of the SQL: a call with a hint, or a parameter of the function in LIMIT, OFFSET or a WITH query of its body, or WITH RECURSIVE in its body)"

/-- 意味: 解析器の失敗のうち、対応範囲外として断るものの見出し。 -/
def failureFeature (text : String) : String := if unexpandedCall text then unexpandedFeature else unprintableFeature

/-- 意味: 解析器の失敗のうち、対応範囲外として断るものの説明。展開の失敗では、解析器の内部の木を除く。 -/
def failureText (text : String) : String :=
  if unexpandedCall text then (if text.startsWith "INTERNAL: " then "a parameter stands where the analyzer allows no column" else (text.splitOn "\n").headD "") else text

/-- 意味: 要求への答えを、入口の答えの型のメッセージにする。まだ答えが無ければ「なし」。解析器が
文を拒否したら対応範囲外（解析器の文をそのまま添える）、`%t` で書けない型の値の FORMAT による失敗と、関数の本体を展開できない失敗も対応範囲外、解析器がもともと知っている関数を契約が宣言していれば入力の不備、インターフェースの外の要求・モジュールの
失敗・トラップ・読めない答えは道具の失敗。ただし、深すぎて読めない答えは対応範囲外。`say` は、解析器の文を、添える前に書き直すもの（`Flowtract.Translate.queryPlaces`）。 -/
def answerOf (ds : Descriptors) (responses : List Response) (node : String) (r : Request) (say : String → String := id) :
    M (Option (Msg × ByteArray)) :=
  match responses.find? (·.id == r.id) with
  | none => .ok none
  | some resp =>
    match resp.reply with
    | .trap text =>
      stopFailed ("node " ++ node ++ ": the analyzer module trapped or exceeded a limit on a statement of this node (request " ++ r.id ++ "): " ++ text)
    | .answer 0 payload =>
      match r.entry.decode ds payload with
      | .ok m => .ok (some (m, payload))
      | .error e =>
        if e.kind = .tooDeep then stopUnsupported node nestingFeature nestingText
        else stopFailed ("request " ++ r.id ++ ": the answer of the analyzer cannot be decoded (" ++
          " / ".intercalate e.path ++ "): " ++ e.detail)
    | .answer 1 payload => stopUnsupported node (rejectedFeature (payloadText payload)) (say (payloadText payload))
    | .answer 2 payload =>
      if (payloadText payload).endsWith " exists already" then
        stopInput ("a contract declares a function that the analyzer knows itself, so that the declaration can never be used: " ++ payloadText payload)
      else stopFailed ("request " ++ r.id ++ ": the analyzer module does not serve this request: " ++
        payloadText payload)
    | .answer 3 payload =>
      if unprintable (payloadText payload) || unexpandedCall (payloadText payload) then stopUnsupported node (failureFeature (payloadText payload)) (say (failureText (payloadText payload)))
      else stopFailed ("node " ++ node ++ ": the analyzer module failed on a statement of this node, which says nothing about the SQL (request " ++ r.id ++ "): " ++ say (payloadText payload))
    | .answer s _ =>
      stopFailed ("request " ++ r.id ++ ": unknown status " ++ toString s)

def encodeRequest (ds : Descriptors) (id : String) (entry : GoogleSql.Analyzer.Entry) (m : Msg) : M Request :=
  match Proto.encode ds m with
  | .ok b => .ok ⟨id, entry, b⟩
  | .error e => stopFailed ("request " ++ id ++ " cannot be encoded with the descriptor set: " ++ e)

/-- **Both requests from one text.** The text whose syntax is asked for is the one the message about the meaning states, with `rest` behind it.

意味: メッセージ `m` が述べる文の解析と、その文に `rest` を続けたものの構文木を求める要求。`rest` は、解析器が展開する関数の本体（`withBodies`）で、そのような関数が無ければ空。 -/
def encodeAnalysis (ds : Descriptors) (id rest : String) (m : Msg) : M Request := match m.get? "sql_statement" with
  | some [.str sql] => match Proto.encode ds m, Proto.encode ds (GoogleSql.Analyzer.scriptRequest GoogleSql.Analyzer.settings (sql ++ rest)) with
    | .ok a, .ok s => if a.size < 256 ^ 8 then .ok ⟨id, .analyze, GoogleSql.Analyzer.pack a s⟩ else stopFailed ("request " ++ id ++ " is too long")
    | .error e, _ | _, .error e => stopFailed ("request " ++ id ++ " cannot be encoded with the descriptor set: " ++ e)
  | _ => stopFailed ("request " ++ id ++ " states no statement")

/-- 題名: 解析の要求は、文の解析の呼び出しと、同じ文の構文木の呼び出しの、2 つに分かれる

構文木を求める文字列は、解析を求めるメッセージが述べる文に、`rest` を続けたものである。

変数:
* `ds` — メッセージの型の一覧
* `id` — 要求の識別名
* `rest` — 文に続ける文字列
* `m` — 解析を求めるメッセージ
* `r` — 要求 -/
theorem encodeAnalysis_ok {ds : Descriptors} {id rest : String} {m : Msg} {r : Request} (h : encodeAnalysis ds id rest m = .ok r) : r.id = id ∧ r.entry = .analyze ∧
    ∃ sql a s, m.get? "sql_statement" = some [.str sql] ∧ Proto.encode ds m = .ok a ∧
      Proto.encode ds (GoogleSql.Analyzer.scriptRequest GoogleSql.Analyzer.settings (sql ++ rest)) = .ok s ∧
      r.calls = [⟨meaningId id, .analyze, a⟩, ⟨syntaxId id, .parseScript, s⟩] := by
  unfold encodeAnalysis at h
  split at h
  · rename_i sql hq
    split at h
    · rename_i a s ha hs
      split at h
      · rename_i hz
        cases h
        exact ⟨rfl, rfl, sql, a, s, hq, ha, hs, by simp [Request.calls, GoogleSql.Analyzer.unpack_pack hz]⟩
      · cases h
    all_goals cases h
  · cases h

/-! ## Round A: the declared dependencies against what the SQL mentions -/

/-- 意味: 宣言されていない依存先 `x` を読むノードに見える内容（`Adapter.Sight`）を述べ、直し方を添える、断る文の続き。 -/
def sightText (x : String) : Option Adapter.Sight → String
  | some .before => ", which the declared order makes after it: the node finds what earlier runs left there, and no table at all in a first run. To verify under what you know of those contents, declare their columns as the schema of the table " ++ Adapter.pastName x ++ " beside the external inputs, and state the premises about that table. The first run fails, so that normal execution and with it a verification cannot be established, unless a CREATE TABLE IF NOT EXISTS of the table is sent before the read"
  | some (.either partway) => ", which is not among its declared dependencies, and no declared order says which of the two runs first: the node may find what earlier runs left there, no table, or what this run makes" ++
      (if partway then ", also between two statements of the node that makes it" else "") ++ ". Declare " ++ x ++ " as a dependency of the node. " ++
      "To verify for either contents instead, where the reader and " ++ x ++ " are both tables made by one query alone, declare the columns as the schema of the table " ++ Adapter.pastName x ++ " beside the external inputs. In a first run the reader fails if it comes first, so that normal execution and with it a verification cannot be established then"
  | _ => ", which is not among its declared dependencies"

/-- 意味: プロジェクト `c` で、ノードがテーブルを読むときに見える内容。断る理由の文にだけ使う。 -/
def seenIn (c : Content) (n t : String) : Option Adapter.Sight :=
  (Adapter.Order.of c.nodes c.sources).sight n t (c.nodes.find? (·.name == t))

/-- 意味: どのノードの名前でもなく、宣言されたソースの名前でもない `r` と、大文字と小文字だけが違うか、前の部分（プロジェクトなど）が無いだけの、プロジェクトの名前。 -/
def nearName? (g : Dependency.Graph) (r : String) : Option String :=
  let k := LetterCase.letterKey r
  (g.nodes.map (·.name) ++ g.sources).find? fun x => let y := LetterCase.letterKey x; y == k || ('.' :: k).isSuffixOf y

/-- 意味: 近い名前 `x` を読めば見える内容を述べる文。`nearName?` の見つけた名前に続ける。 -/
def nearText (x : String) : Option Adapter.Sight → String
  | some .thisRun => ", which the declared order makes before the node: under that name the node reads what this run makes"
  | some .input => ", a declared source"
  | some .own => ", the table of the node itself"
  | s => sightText x s

/-- 意味: 依存閉包の検査（`Dependency.checkClosure`）が通らないとき、最初に見つかる食い違いを述べた文。
判定には使わない（判定は検査そのもの）。`seen` は、ノードがテーブルを読むときに見える内容。 -/
def closureDiagnosis (seen : String → String → Option Adapter.Sight) (g : Dependency.Graph) (C : List String) : String :=
  let perNode (n : String) : Option String :=
    match g.find? n with
    | none => some ("node " ++ n ++ " is not in the dependency graph")
    | some node =>
      node.sqlRefs.findSome? fun r =>
          match g.resolve r with
          | none =>
            some (if (g.candidates r).isEmpty then
                "the SQL of node " ++ n ++ " mentions the table " ++ r ++
                  ", which is neither a node nor a declared source of the project under that name (a table is named by its full name project.dataset.table, in the same letter case)" ++
                    match nearName? g r with
                    | some x => ". The project has " ++ x ++ nearText x (seen n x)
                    | none => ""
              else "the SQL of node " ++ n ++ " mentions " ++ r ++ ", which names more than one node or source")
          | some x =>
            if x == n then some ("the query of node " ++ n ++ " reads its own table")
            else if node.declaredDeps.contains x then none
            else some ("the SQL of node " ++ n ++ " reads " ++ x ++
              if (g.find? x).any (·.kind == .other "assertion") then
                ", the view of an assertion that is disabled or not among the declared dependencies of the node"
              else sightText x (seen n x))
  match C.findSome? perNode with
  | some m => m
  | none => "a declared dependency of the closure is the node itself, or neither a declared source nor an earlier node"

/-! ## Steps 1 to 5 -/

/-- What a step knows before any answer of the analyzer is looked at: steps 1 to 5 of the
judgement. It is computed from the hand-over without the answers.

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

/-- dbt-bigquery compares the two itself (`is_replaceable`, `Adapter.standardStatementsAsks`); Dataform does not.

意味: ツールが、分割かクラスタ化の違う自分のテーブルを、作り直す前に消すこと。 -/
def Static.drops (st : Static) : Bool := decide (st.report.reading.extraction.framework = .dbt)

/-- 意味: ツールがファイルから行を入れるテーブル（dbt の seed）の名前。 -/
def Static.files (st : Static) : List String := st.report.reading.fileTables.map (·.name)

/-- Step 1, second half: the fields of the hand-over that repeat options agree with them. -/
def checkHandOver (i : StepInput) (inv : Cli.Invocation) : M Unit :=
  let typed (o : Cli.Opt) : String := (inv.get o).getD ""
  if i.framework ≠ typed .framework ∨ i.dialect ≠ typed .dialect ∨ i.engine ≠ typed .engine ∨
      i.target ≠ typed .target ∨ i.format ≠ typed .format then
    stopFailed "the hand-over disagrees with the command line it carries (framework, dialect, engine, target or format)"
  else .ok ()

/-- 意味: 前までの実行が残した内容の、作者の宣言（名前が `Adapter.pastName` の形のもの）。 -/
def pastsOf (declared : List Schema.Table) : List Schema.Table := declared.filter (Adapter.isPastName ·.table)

/-- 意味: 宣言の文書 `schemas` にある `pastsOf`。文書を読めなければ空で、`declaredSchemas` が断る。 -/
def pastsIn (schemas : Json) : List Schema.Table :=
  match Schema.ofJson schemas with
  | .ok declared => pastsOf declared
  | .error _ => []

/-- 意味: 操作 `read` に渡すもの。渡された成果物と、前までの実行が残した内容の宣言。宣言が、渡されたスキーマのものであることは、`declaredSchemas` が確かめる。 -/
def StepInput.readInput (i : StepInput) : Adapter.ReadInput :=
  { operation := Cli.Operation.read.name, options := readOptions i.read.options
    artifacts := i.read.artifacts, declared := i.read.declared }

/-- The answer of the operation `read` on the artifacts of the hand-over.

意味: 渡された成果物とコマンドラインについての、操作 `read` の答え。`translate` と `verify` は、
成果物を必ずこの答えを通して読む。 -/
def StepInput.reading (i : StepInput) : Answer :=
  Adapter.readAnswer i.readInput

/-- Step 2: the report and the target of a delivered reading; any other answer of `read`
ends the run as it is. -/
def targetReading (i : StepInput) : M (Adapter.ReadReport × Adapter.TargetReport) :=
  match i.reading.outcome, i.reading.report with
  | .delivered, some rep =>
    match rep.target with
    | some tr => .ok (rep, tr)
    | none => stopFailed "the reading delivered no target"
  | _, _ => .error (.refused i.reading)

/-- Step 3: the analyzer bundle, the runtime and the descriptor set are the pinned ones, and the descriptor set describes itself as it was read. -/
def checkBundle (sha : ByteArray → String) (i : StepInput) : M Unit :=
  match bundleFault? i.bundle with
  | some fault => stopFailed fault
  | none =>
    if sha i.descriptor ≠ GoogleSql.Analyzer.pinned.descriptorSha256 then
      stopFailed "the descriptor set handed over does not have the pinned digest"
    else
      match Descriptors.checked i.descriptor with
      | .error e => stopFailed ("the descriptor set cannot be read: " ++ e)
      | .ok ds => if ds.syntaxKinds = GoogleSql.Analyzer.pinnedKinds then .ok () else
          stopFailed "the descriptor set handed over has other kinds of syntax nodes than this version of Flowtract was made for"

/-- 題名: 検査を通った記述子では、構文木の種類と、名前や値を持ちうる項目が、`pinnedKinds` のとおりである

変数:
* `sha` — ハッシュの計算
* `i` — 入力 -/
theorem checkBundle_kinds {sha : ByteArray → String} {i : StepInput} (h : checkBundle sha i = .ok ()) :
    ∃ ds, Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ ds.syntaxKinds = GoogleSql.Analyzer.pinnedKinds := by
  unfold checkBundle at h
  repeat' split at h
  all_goals first | (cases h; done) | exact ⟨_, (Descriptors.checked_says ‹_›).1, ‹_›⟩

/-- 題名: 検査を通った記述子は、自分について述べることと、番号で読んだ型の表が合う

The hand-written numbers of `descriptor.proto` are compared, in every run, with what the descriptor set of the analyzer says by its official names.

変数:
* `sha` — ハッシュの計算
* `i` — 入力 -/
theorem checkBundle_says {sha : ByteArray → String} {i : StepInput} (h : checkBundle sha i = .ok ()) :
    ∃ ds, Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ ds.SaysItself i.descriptor := by
  unfold checkBundle at h
  repeat' split at h
  all_goals first | (cases h; done) | exact ⟨_, Descriptors.checked_says ‹_›⟩

/-- 意味: 宣言 `ages`（行が期限で消えるテーブルだけの並び）によるテーブル `t` の期限。`t` そのものの宣言が 1 つだけ当たれば、その期限。`t` を含む
ワイルドカードテーブルの宣言が当たるときと、いくつも当たるときは、どの行も消えうる。どれも当たらなければ、消えない。

例: `p.raw.log_*` だけが期限つきで宣言されていれば、`p.raw.log_1` は、どの行も消えうる。 -/
def declaredExpiry (ages : List Schema.Table) (t : String) : Schema.Expiry :=
  match ages.filter fun a => a.table == t || a.covers t with
  | [] => .never
  | [a] => if a.table = t then a.expires else .anyRow
  | _ => .anyRow

/-- 意味: 宣言のうち、行が期限で消えるもの。 -/
def agesOf (declared : List Schema.Table) : List Schema.Table := declared.filter (·.expires.loses)

/-- 意味: 渡されたスキーマの宣言のうち、行が期限で消えるもの。宣言を読めなければ空。 -/
def StepInput.ages (i : StepInput) : List Schema.Table :=
  match Schema.ofJson i.schemas with
  | .ok declared => agesOf declared
  | .error _ => []

/-- One table can have two declarations: under its own name, and as one of the tables of a wildcard table. BigQuery deletes its rows by one setting, so an
expiration that one of them states holds for both.

意味: 入力テーブルの宣言 `t` に、ほかの宣言が同じ行について述べる期限を加えたもの。`ages` に、`t` を含むワイルドカードテーブルか、`t` に含まれるテーブルが
あれば、`t` のどの行も消えうる。なければ、`t` のまま。

例: `p.raw.log_1` が期限つきで宣言されていれば、期限なしで宣言された `p.raw.log_*` の、どの行も消えうる。 -/
def aged (ages : List Schema.Table) (t : Schema.Table) : Schema.Table :=
  if ages.any fun a => a.table != t.table && (a.covers t.table || t.covers a.table) then { t with expires := .anyRow } else t

theorem aged_same (ages : List Schema.Table) (t : Schema.Table) : (aged ages t).table = t.table ∧ (aged ages t).columns = t.columns ∧
    ((aged ages t).expires = t.expires ∨ (aged ages t).expires = .anyRow) := by
  unfold aged; split
  · exact ⟨rfl, rfl, .inr rfl⟩
  · exact ⟨rfl, rfl, .inl rfl⟩

theorem aged_external (ages : List Schema.Table) (t : Schema.Table) : (aged ages t).external = t.external := by
  unfold aged; split <;> rfl

/-- 題名: 行が期限で消えると宣言されたテーブルを名前で含むか、それに含まれるテーブルは、宣言に期限が無くても、どの行も消えうるものとして扱う

変数:
* `ages` — 行が期限で消えると宣言されたテーブル
* `t` — 入力テーブルの宣言。例: `p.raw.log_*`
* `a` — 期限のある、ほかの宣言。例: `p.raw.log_1` -/
theorem aged_any {ages : List Schema.Table} {t a : Schema.Table} (ha : a ∈ ages) (hn : a.table ≠ t.table) (hc : a.covers t.table = true ∨ t.covers a.table = true) :
    (aged ages t).expires = .anyRow := by
  unfold aged
  rw [ite_eq_left (List.any_eq_true.2 ⟨a, ha, by simpa [hn] using hc⟩)]

/-- 題名: テーブルについて宣言された期限は、宣言のとおりか、どの行も消えうるとする、より広いものになる

変数:
* `ages` — 行が期限で消えると宣言されたテーブル
* `a` — そのうちの 1 つ
* `t` — `a` そのものか、ワイルドカードテーブル `a` に含まれるテーブルの名前 -/
theorem declaredExpiry_kept {ages : List Schema.Table} {a : Schema.Table} {t : String} (ha : a ∈ ages) (ht : a.table = t ∨ a.covers t = true) :
    declaredExpiry ages t = a.expires ∨ declaredExpiry ages t = .anyRow := by
  have hm : a ∈ ages.filter fun a => a.table == t || a.covers t := List.mem_filter.2 ⟨ha, by simpa using ht⟩
  unfold declaredExpiry
  split
  · rename_i h; rw [h] at hm; cases hm
  · rename_i b h
    rw [h, List.mem_singleton] at hm; subst hm
    split
    · exact .inl rfl
    · exact .inr rfl
  · exact .inr rfl

/-- Step 4: the declared schemas with their recomputed digest. No node of the project has a
declaration, and none belongs to a wildcard table that is declared to lose rows by age: whether that holds for the table of the node cannot be told. -/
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
    else if i.read.declared ≠ pastsOf declared then
      stopFailed "the contents of earlier runs that were handed over to the reading are not those the declared schemas have"
    else if !Schema.wellFormed declared then
      stopInput ("the declared schemas are not well formed (" ++ Schema.wellFormedRule ++ ")")
    else
      match declared.find? fun t => content.names.contains t.table && !(Adapter.isPastName t.table && !t.expires.loses) with
      | some t =>
        stopInput ("a schema is declared for " ++ t.table ++
          ", which is a node of the project: the columns of a node are derived from its SQL, not declared")
      | none =>
        match (agesOf declared).findSome? fun t => (content.names.find? fun n => t.covers n || Schema.Table.covers { table := n, columns := [] } t.table).map (t.table, ·) with
        | some (t, n) =>
          stopInput ("the table " ++ t ++ " is declared with rows that are deleted by age (expires), and its name matches, as that of a wildcard table, " ++ n ++
            ", which is a node of the project: whether the table of the node loses rows cannot be told. State the expiration of the node in its own settings, " ++
            "and declare the other tables under names that do not match the node")
        | none => .ok (declared, schemasDigest)

/-- The declarations that are accepted are those of the document, each table once. -/
theorem declaredSchemas_once {sha : ByteArray → String} {i : StepInput} {content : Content} {declared : List Schema.Table} {digest : String}
    (h : declaredSchemas sha i content = .ok (declared, digest)) : Schema.ofJson i.schemas = .ok declared ∧ (declared.map (·.table)).Nodup := by
  unfold declaredSchemas at h
  split at h
  · split at h <;> cases h
  · rename_i ts hts
    simp only at h
    split at h
    · cases h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hw
        have hn : (ts.map fun t => Schema.nameKey t.table).Nodup := by
          have := Bool.not_eq_false _ ▸ (Bool.not_eq_true' _ ▸ hw)
          simp only [Schema.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at this
          exact this.2
        have ho : (ts.map (·.table)).Nodup := by
          rw [show (ts.map fun t => Schema.nameKey t.table) = (ts.map (·.table)).map Schema.nameKey by rw [List.map_map]; rfl] at hn
          exact List.Pairwise.of_map Schema.nameKey (fun _ _ hne e => hne (congrArg _ e)) hn
        split at h
        · cases h
        · split at h <;> cases h
          exact ⟨hts, ho⟩

/-- 題名: 受け付けた宣言では、行が期限で消えると宣言されたテーブルは、プロジェクトのノードのテーブルではなく、ワイルドカードテーブルとしてそれを含むことも、それに含まれることも無い

変数:
* `sha` — SHA-256 の計算
* `i` — 1 段の入力
* `content` — 成果物の中身
* `declared`、`digest` — 受け付けた宣言と、その識別値 -/
theorem declaredSchemas_ages {sha : ByteArray → String} {i : StepInput} {content : Content} {declared : List Schema.Table} {digest : String}
    (h : declaredSchemas sha i content = .ok (declared, digest)) :
    i.ages = agesOf declared ∧ ∀ a ∈ i.ages, ∀ n ∈ content.names, a.table ≠ n ∧ a.covers n = false ∧
      Schema.Table.covers { table := n, columns := [] } a.table = false := by
  unfold declaredSchemas at h
  split at h
  · split at h <;> cases h
  · rename_i ds hds
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i h1
          split at h
          · cases h
          · rename_i h2
            cases h
            have e : i.ages = agesOf declared := by simp only [StepInput.ages, hds]
            refine ⟨e, fun a ha n hn => ⟨fun hc => ?_, ?_⟩⟩
            · rw [e] at ha
              have := List.find?_eq_none.1 h1 a (List.mem_filter.1 ha).1
              exact this (by rw [hc, List.contains_iff_mem.2 hn, (List.mem_filter.1 ha).2]; simp)
            · have := Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h2 a (e ▸ ha))
              simpa using List.find?_eq_none.1 this n hn

theorem declaredSchemas_unique {sha : ByteArray → String} {i : StepInput} {content : Content} {declared : List Schema.Table} {digest : String}
    (h : declaredSchemas sha i content = .ok (declared, digest)) {a b : Schema.Table} (ha : a ∈ declared) (hb : b ∈ declared) (hn : a.table = b.table) : a = b := by
  have hw : Schema.wellFormed declared = true := by
    unfold declaredSchemas at h
    split at h
    · split at h <;> cases h
    · dsimp only at h
      split at h
      · cases h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i hw
          split at h
          · cases h
          · split at h <;> cases h
            simpa using hw
  unfold Schema.wellFormed at hw
  have hd := of_decide_eq_true (Bool.and_eq_true_iff.1 hw).2
  clear hw h
  induction declared with
  | nil => cases ha
  | cons c l ih =>
    rw [List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.1 ha with e | ha' <;> rcases List.mem_cons.1 hb with e' | hb'
    · rw [e, e']
    · exact absurd (List.mem_map.2 ⟨b, hb', by rw [← hn, e]⟩) hd.1
    · exact absurd (List.mem_map.2 ⟨a, ha', by rw [hn, e']⟩) hd.1
    · exact ih ha' hb' hd.2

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

/-- 意味: 閉包のノードが書くテーブルが、閉包の読むワイルドカードテーブルの名前に合えば断る。閉包の中で作るテーブルを、外部の入力として扱うことに
なるからである。その行は、実行の途中でも変わる。 -/
def checkWildcards (sources : List Schema.Table) (closure : List String) : M Unit :=
  match closure.find? fun n => sources.any (·.covers n) with
  | some n =>
    stopUnsupported n "wildcard table with a table of the pipeline"
      "the name of this table matches a wildcard table the pipeline reads, so the rows of that wildcard table change while the pipeline runs; this is not supported"
  | none => .ok ()

theorem checkWildcards_ok {sources : List Schema.Table} {closure : List String} (h : checkWildcards sources closure = .ok ()) :
    ∀ t ∈ sources, ∀ n ∈ closure, t.covers n = false := by
  intro t ht n hn
  unfold checkWildcards at h
  split at h
  · cases h
  · rename_i hx
    have := List.find?_eq_none.1 hx n hn
    simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at this
    exact this t ht

/-- 意味: 名前が、閉包のテーブルか、閉包が読む外部入力テーブルの、過去の版の名前であること。ワイルドカードの形の名前と、BigQuery の情報の名前は除く。 -/
def isVersionOf (sources closure : List String) (n : String) : Bool :=
  GoogleSql.Tree.current n != n && (sources ++ closure).contains (GoogleSql.Tree.current n) && !(sources ++ closure).contains n &&
    n.toList.getLast? != some '*' && !Schema.metadataName n

/-- 意味: プロジェクトが宣言した、閉包に関わるテーブルの過去の版。SQL が読むかどうかは問わない。 -/
def versionsOf (declared : List Schema.Table) (sources closure : List String) : List Schema.Table :=
  ((declared.map (·.table)).filter (isVersionOf sources closure)).eraseDups.filterMap fun d => declared.find? (·.table = d)

/-- The nodes of the closure as the reading has them, in the order of the closure. -/
def closureNodes (content : Content) (closure : List String) : M (List RawNode) :=
  closure.mapM fun n =>
    match content.nodes.find? (·.name == n) with
    | some node => .ok node
    | none => stopFailed ("node " ++ n ++ " of the closure is not in the reading")

/-- 意味: ノードの実行が、クエリの結果を自分のテーブルに書くことだけからなるかどうか。更新でもなく、前後に実行する
SQL も、強制される列の契約も無い。契約があると、列の順序、型への変換、長さや NULL の制限は、クエリではなく、送る文が決める。そうでない
ノードと、ほかの要素がキーを宣言するテーブルのノード（`RawNode.late`）と、最初に確かめるキーのあるノード（`RawNode.readKeys`）は、送るジョブを文ごとに読む（`Translate.Scripts`）。 -/
def queryOnly (n : RawNode) : Bool := n.incremental.isNone && n.runs.onlyMain && n.contract.isEmpty && n.late.isEmpty && n.readKeys.isEmpty

/-- 意味: コンパイル済みのクエリだけから変換するノードには、強制される列の契約が無い。 -/
theorem queryOnly_contract {n : RawNode} (h : queryOnly n = true) : n.contract = [] := by
  simp only [queryOnly, Bool.and_eq_true, List.isEmpty_iff] at h
  exact h.1.1.2

/-- 意味: ノードの宣言に、更新も、NULL を許さない列も無いこと。論理ビューとマテリアライズドビューには行を書き込まないので、どちらの宣言も扱わない。 -/
def plainView (n : RawNode) : Bool := n.incremental.isNone && n.contract.all (!·.notNull)

/-- **A query that is several statements.** The tool puts the text of the query into its own statement, `create or replace table t as select 1; delete from u where true`, and BigQuery
runs both. For a node of one query the analyzer is asked about one statement; that it refuses a text with a second one is what it does, not something Flowtract
proves. So such a text is refused before the analyzer is asked. The other nodes are read as scripts, statement by statement, and need no such rule.

意味: クエリだけを送るノード（`queryOnly`）のクエリが、`;` で 2 つ以上の文に分かれること（`Adapter.severalAmong`。終わりの `;` は数えない）。操作は、文の並びを自分で書くので、含まない。 -/
def severalInQuery (n : RawNode) : Bool := queryOnly n && n.kind != .operation && !(Adapter.severalAmong n.compiledSql.toList).isEmpty

/-- 意味: クエリが 2 つ以上の文に分かれることの、断る理由の名前。 -/
def severalFeature : String := "several statements in a query"

/-- Step 5: a logical or materialized view that is declared like a table that is written is outside the supported range. Whether the SQL sent before and
after its query can be passed over is judged when the statements are read (`viewStep`). A function that stays and that two nodes define is refused too, and so is a query that is several statements. -/
def checkKinds (nodes : List RawNode) : M Unit :=
  match nodes.find? fun n => n.kind.computed && !plainView n with
  | some n =>
    stopUnsupported n.name "declaration on a view"
      "the artifact declares an update, or a column that is NOT NULL, for a view or a materialized view, into which no rows are written; this is not supported"
  | none =>
    match Adapter.functionClash? nodes with
    | some (f, a, b) =>
      stopUnsupported b "CREATE FUNCTION" ("the function " ++ f ++ " is defined by " ++ a ++ " and by " ++ b ++ " (letter case ignored): which definition a call finds depends on the order of the run; define it in one place")
    | none =>
      match nodes.find? severalInQuery with
      | some n =>
        stopUnsupported n.name severalFeature
          "a statement stands behind a ; in the query. The tool writes the query into a statement of its own, so what follows is sent as a further statement; send it before or after the query (pre_operations, post_operations, hooks), where Flowtract reads it"
      | none => .ok ()

/-! ### Metadata as an input

The rows of an external input may be other ones for every statement, and the readings then have names of their own (`Translate.Readings`). The metadata of
BigQuery (`Schema.metadataName`) changes with every table the run makes, so this is what it needs, and nothing is assumed of its rows. Processing that is known by
a contract only, a program that makes a table (`externalTexts`) or a statement of a script (`Tree.effectNote`), may read it as well: how often and when it reads is not known, and that
the contract holds for contents that all it reads had together at one moment of that time is confirmed outside, for metadata as for every table that can change meanwhile. -/

/-- 意味: 型の引数から、書かなくても同じである位取り 0 を除く。例: 10、0 は、10 だけにする。 -/
def withoutZeroScale : List Nat → List Nat
  | [p, 0] => [p]
  | ps => ps

/-- The type a seed states for a column, with its parameters. dbt hands the text to BigQuery as it is, which does not
distinguish letter case.

意味: シードの `column_types` に書かれた型の名前から、宣言の型と、型の引数。知らない名前は `other` になり、どの既知の型とも等しくならない。

例: `string` は STRING、`bigint` は INT64、`numeric(10, 2)` は NUMERIC と引数 10、2。 -/
def seedType (s : String) : Schema.ColType × List Nat :=
  match (s.toUpper.replace " " "").splitOn "(" with
  | [t, ps] => (Schema.typeOfName t, withoutZeroScale (((ps.replace ")" "").splitOn ",").filterMap Schema.natOfText?))
  | _ => (Schema.typeOfName (s.toUpper.replace " " ""), [])

/-- Where the declared schema of a table that is loaded from a file contradicts the artifact. dbt loads a seed with every
column NULLABLE, into a table without partitions, from a CSV file, which holds neither an array nor a STRUCT.

意味: ファイルから読み込むテーブル（dbt のシード）の宣言が、成果物に書かれたことと合わないところ。NULL を許さない列、ファイルが持てない形の列、
`column_types` に同じ名前で書かれた型と違う型の列を挙げる。無ければ「なし」。ファイルそのものは読まない。

例: `column_types` に `code: string` とあるのに、列 `code` を INT64 と宣言していれば、その旨の文。 -/
def seedFault? (f : Adapter.FileTable) (t : Schema.Table) : Option String :=
  t.columns.findSome? fun c =>
    let at_ := "the declared schema of the dbt seed " ++ f.name ++ " does not fit the artifact: column " ++ c.name
    if c.mode == .required then
      some (at_ ++ " is declared REQUIRED, but dbt loads every column of a seed as NULLABLE; declare it NULLABLE and state that it has no NULL as an assumption")
    else if c.mode == .repeated || c.pseudo || (c.type matches .struct _) then
      some (at_ ++ " is declared as an array, a STRUCT or a pseudo column, which the table of a seed does not have")
    else (f.types.lookup c.name).bind fun s =>
      if seedType s = (c.type, withoutZeroScale c.params) then none
      else some (at_ ++ " is declared " ++ c.type.name ++
        (if c.params.isEmpty then "" else "(" ++ ", ".intercalate (c.params.map toString) ++ ")") ++
        ", and config.column_types of the seed says " ++ s)

/-- 意味: 閉包が読むシードのどれかの宣言が、成果物に書かれたことと合わなければ、「入力が使えない」。 -/
def checkSeeds (files : List Adapter.FileTable) (sources : List Schema.Table) : M Unit :=
  match files.findSome? fun f => sources.findSome? fun t => if t.table = f.name then seedFault? f t else none with
  | some d => stopInput d
  | none => .ok ()

theorem checkSeeds_ok {files : List Adapter.FileTable} {sources : List Schema.Table} (h : checkSeeds files sources = .ok ()) :
    ∀ f ∈ files, ∀ t ∈ sources, t.table = f.name → seedFault? f t = none := by
  intro f hf t ht he
  unfold checkSeeds at h
  split at h
  · cases h
  · rename_i hx
    have h1 := List.findSome?_eq_none_iff.1 (List.findSome?_eq_none_iff.1 hx f hf) t ht
    simpa [he] using h1

/-! ## Step 6: the tables the SQL mentions -/

/-- A node of the closure with the table names the analyzer listed for its SQL (round A). -/
structure Mentioned where
  node : RawNode
  sql : String
  request : Request
  names : List String
  payload : ByteArray

/-- 意味: 前後に文を実行するノードか更新するノードで、クエリの挙げる名前 `t` が、同じノードの前の文が作るテーブルであること。部分が 1 つだけの名前の一時テーブルと、
どの実行の種類でも前後の文が作り直してから書くほかのテーブル（`RawNode.beside` にあって、依存先に無いもの）である。作っていなければ、文を読むときに解析器が拒否する（`scriptStep`）。 -/
def madeByNode (n : RawNode) (t : String) : Bool := !queryOnly n && (!t.toList.contains '.' || (n.beside.contains t && !n.declaredDeps.contains t))

/-- 意味: SQL の挙げる名前の、ノードにとって表すもの（`Adapter.RawNode.meant`）。 -/
def Mentioned.reads (x : Mentioned) : List String := x.names.map x.node.meant

/-- 意味: 宣言された依存と照合する名前。同じノードの前の文が作るテーブル（`madeByNode`）を除く。 -/
def Mentioned.refs (x : Mentioned) : List String := x.reads.filter (!madeByNode x.node ·)

/-- Answers must belong to requests of this run. -/
def checkResponses (nodes : List RawNode) (responses : List Response) : M Unit := do
  let known := nodes.flatMap fun n => [namesId n.name, analyzeId n.name]
  let scripts := (nodes.filter (!queryOnly ·)).flatMap fun n => ["parse:" ++ n.name ++ ":", "statement:" ++ n.name ++ ":"]
  if let some r := responses.find? fun r => !known.contains r.id && !scripts.any (r.id.startsWith ·) then
    stopFailed ("an answer to the request " ++ r.id ++ ", which was not asked")
  if !(responses.map (·.id)).Nodup then stopFailed "two answers to one request"

/-- 意味: 第 A 段で、読むテーブルの名前を尋ねる SQL。操作は、文の並びを送り、1 つの問い合わせではないので、何も読まない問い合わせにする。操作が
宣言せずに読むテーブルは、文を 1 つずつ解析するときに、解析器の知らないテーブルとして断られる（`scriptStep`）。 -/
def namesText (x : RawNode × String) : String := if x.1.kind == .operation then "SELECT 1" else x.2

/-- **The requests of round A**: for every node of the closure, the request for the table
names its SQL mentions. A function of the descriptor set and of the nodes with their SQL;
no answer takes part.

意味: 第 A 段の要求。閉包のノードごとに、その SQL が挙げるテーブル名を求める要求。記述子集合と、
ノードとその SQL だけから決まり、答えには依らない。 -/
def namesRequests (ds : Descriptors) (sqls : List (RawNode × String)) : M (List Request) :=
  sqls.mapM fun x =>
    encodeRequest ds (namesId x.1.name) .extractTableNames
      (GoogleSql.Analyzer.extractRequest GoogleSql.Analyzer.settings (namesText x))

/-- 意味: ノードの SQL が読む名前 `names` のうち、実行の順序のためだけの依存（`RawNode.ordering`。Dataform のアサーション）であるもの。無ければ「なし」。 -/
def assertionRead? (n : RawNode) (names : List String) : Option String := names.find? n.ordering.contains

/-- 意味: アサーションのビューを読むクエリを断る理由。 -/
def assertionReadText (view : String) : String :=
  "the SQL reads " ++ view ++ ", the view of a Dataform assertion. The dependency on an assertion is used for the order of the run only: " ++
    "an assertion is a node without a formal meaning, so nothing is known about the rows of its view"

/-- 意味: ノードの SQL が、アサーションのビューを読まないことの検査。`names` は、読むテーブルの名前。 -/
def readsNoAssertion (n : RawNode) (names : Option (List String)) : M Unit :=
  match (names.getD []) |> assertionRead? n with
  | some r => stopUnsupported n.name "a query that reads the view of an assertion" (assertionReadText r)
  | none => pure ()

/-- Round A: the answers to the requests for table names; the requests still unanswered
are asked for. A query that reads the view of an assertion is refused here: the check against the
declared dependencies would call the view undeclared. -/
def roundA (ds : Descriptors) (responses : List Response) (sqls : List (RawNode × String))
    (asked : List Request) : M (List Mentioned) := do
  let namesAnswers ← ((sqls.zip asked).mapM fun ((n, sql), r) => do
    match ← answerOf ds responses n.name r (alonePlaces n sql) with
    | none => pure (n, sql, r, none)
    | some (m, payload) =>
      match GoogleSql.Analyzer.tableNames? m with
      | some names => pure (n, sql, r, some (names, payload))
      | none => stopFailed ("request " ++ r.id ++ ": the answer is not a list of table names"))
  let missing := namesAnswers.filterMap fun (_, _, r, a) => if a.isNone then some r else none
  if !missing.isEmpty then stopNeed responses missing
  let _ ← namesAnswers.mapM fun (n, _, _, a) => readsNoAssertion n (a.map (·.1))
  pure (namesAnswers.filterMap fun (n, sql, r, a) =>
    a.map fun (names, payload) => ⟨n, sql, r, names, payload⟩)

/-- The dependency graph of the project with, for the nodes of the closure, the table
names the analyzer listed (looked up by the name of the node; a node outside the closure
was not asked for and has none: the check reads only the closure). A temporary table that the statements
of a node make, or a table they make anew beside the node's own, is no name of the graph (`Mentioned.refs`). -/
def graphOf (sha : ByteArray → String) (content : Content) (mentioned : List Mentioned) :
    Dependency.Graph :=
  let refsOf (node : String) : String → List String := fun _ =>
    ((mentioned.find? fun x => x.node.name == node).map (·.refs)).getD []
  { nodes := content.nodes.map fun n =>
      Adapter.RawNode.toNode (refsOf n.name) (fun d => sha d.canonical.toUTF8) n
    sources := content.sources }

/-! ## What is known when a part succeeds -/

open Flowtract.Adapter (ReadReport TargetReport)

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

/-- How the message of the analyzer is told changes no answer that can be read. -/
theorem answerOf_say {ds : Descriptors} {responses : List Response} {node : String} {r : Request} {say : String → String} {x : Option (Msg × ByteArray)} :
    answerOf ds responses node r say = .ok x ↔ answerOf ds responses node r = .ok x := by
  have ne : ∀ {n f a b : String}, ((stopUnsupported n f a : M (Option (Msg × ByteArray))) = .ok x) ↔ stopUnsupported n f b = .ok x := by simp [stopUnsupported]
  have nf : ∀ {a b : String}, ((stopFailed a : M (Option (Msg × ByteArray))) = .ok x) ↔ stopFailed b = .ok x := by simp [stopFailed]
  unfold answerOf
  split
  · exact .rfl
  · split
    all_goals first | exact .rfl | exact ne | (split <;> first | exact .rfl | exact ne | exact nf)

theorem answerOf_some {ds : Descriptors} {responses : List Response} {node : String}
    {r : Request} {m : Msg} {payload : ByteArray} {say : String → String}
    (h : answerOf ds responses node r say = .ok (some (m, payload))) :
    ∃ resp, responses.find? (·.id == r.id) = some resp ∧ resp.reply = .answer 0 payload ∧
      r.entry.decode ds payload = .ok m := by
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
      · split at h <;> cases h
    · cases h
    · split at h <;> cases h
    · split at h <;> cases h
    · cases h

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- A `mapM` that keeps a value keeps the list of these values. -/
theorem mapM_map_eq {α β γ ε : Type} (f : α → Except ε β) (a : α → γ) (b : β → γ)
    (hf : ∀ x y, f x = .ok y → b y = a x) :
    ∀ (l : List α) (r : List β), l.mapM f = .ok r → r.map b = l.map a
  | [], r, h => by
    simp only [List.mapM_nil, pure, Except.pure] at h
    cases h
    rfl
  | x :: l, r, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨ys, hys, h⟩ := bind_ok h
    cases h
    simp [hf _ _ hy, mapM_map_eq f a b hf l ys hys]

theorem targetReading_ok {i : StepInput} {rep : ReadReport} {tr : TargetReport}
    (h : targetReading i = .ok (rep, tr)) :
    i.reading.outcome = .delivered ∧ i.reading.report = some rep ∧ rep.target = some tr := by
  unfold targetReading at h
  split at h
  · rename_i rep' ho hr
    split at h
    · rename_i tr' ht
      cases h
      exact ⟨ho, hr, ht⟩
    · cases h
  · cases h

/-- 題名: 変換が扱う論理ビューとマテリアライズドビューには、どれも、更新の宣言も、NULL を許さない列の宣言も無い

変数:
* `nodes` — 依存閉包のノード
* `n` — そのうちの 1 つ -/
theorem checkKinds_ok {nodes : List RawNode}
    (h : checkKinds nodes = .ok ()) : ∀ n ∈ nodes, n.kind.computed = true → plainView n = true := by
  unfold checkKinds at h
  split at h
  · cases h
  · rename_i hf
    intro n hn hv
    simpa [hv] using List.find?_eq_none.1 hf n hn

/-- 題名: 変換する依存閉包では、残る関数のそれぞれを定義するノードは、多くても 1 つである

変数:
* `nodes` — 依存閉包のノード -/
theorem checkKinds_functions {nodes : List RawNode} (h : checkKinds nodes = .ok ()) :
    nodes.Pairwise fun n m => ∀ f ∈ n.defines, ∀ g ∈ m.defines, GoogleSql.mayName f g = false := by
  unfold checkKinds at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hf
      exact Adapter.functionClash_none hf

/-- 意味: `checkKinds` が通さないときは、対応範囲の外として断る。 -/
theorem checkKinds_refused {nodes : List RawNode} (h : checkKinds nodes ≠ .ok ()) : ∃ m f t, checkKinds nodes = stopUnsupported m f t := by
  unfold checkKinds at h ⊢
  split
  · exact ⟨_, _, _, rfl⟩
  · split
    · exact ⟨_, _, _, rfl⟩
    · split
      · exact ⟨_, _, _, rfl⟩
      · rename_i h1 _ h2 _ h3
        simp only [h1, h2, h3] at h
        exact absurd rfl h

/-- 題名: 変換が始まる依存閉包では、クエリだけを送るどのノードのクエリも、2 つ以上の文に分かれない

変数:
* `nodes` — 依存閉包のノード
* `n` — そのうちの 1 つ -/
theorem checkKinds_single {nodes : List RawNode} (h : checkKinds nodes = .ok ()) : ∀ n ∈ nodes, severalInQuery n = false := by
  unfold checkKinds at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i hf
        intro n hn
        simpa using List.find?_eq_none.1 hf n hn

theorem mentioned_all : ∀ {answers : List (RawNode × String × Request × Option (List String × ByteArray))}, (∀ y ∈ answers, y.2.2.2.isSome) →
    (answers.filterMap fun (n, sql, r, a) => a.map fun (names, payload) => (⟨n, sql, r, names, payload⟩ : Mentioned)).map (fun m => (m.node, m.sql)) =
      answers.map fun y => (y.1, y.2.1)
  | [], _ => rfl
  | (_, _, _, none) :: _, h => nomatch h _ List.mem_cons_self
  | (_, _, _, some _) :: _, h => congrArg _ (mentioned_all fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem roundA_ok {ds : Descriptors} {responses : List Response}
    {sqls : List (RawNode × String)} {asked : List Request} {mentioned : List Mentioned}
    (hlen : asked.length = sqls.length) (h : roundA ds responses sqls asked = .ok mentioned) :
    mentioned.map (fun m => (m.node, m.sql)) = sqls := by
  unfold roundA at h
  obtain ⟨answers, ha, h⟩ := bind_ok h
  have hk := mapM_map_eq _ (fun x : (RawNode × String) × Request => x.1)
    (fun y : RawNode × String × Request × Option (List String × ByteArray) => (y.1, y.2.1))
    (fun x y hxy => by
      obtain ⟨⟨n, sql⟩, r⟩ := x
      obtain ⟨a, -, hxy⟩ := bind_ok hxy
      split at hxy
      · cases hxy; rfl
      · split at hxy <;> cases hxy
        rfl) (sqls.zip asked) answers ha
  have hz : (sqls.zip asked).map (·.1) = sqls := List.map_fst_zip (by omega)
  rw [hz] at hk
  dsimp only at h
  split at h
  · obtain ⟨_, h, -⟩ := bind_ok h; exact absurd h stopNeed_ne
  · rename_i hm
    obtain ⟨_, -, h2⟩ := bind_ok h
    cases h2
    have hall : ∀ y ∈ answers, y.2.2.2.isSome := by
      intro y hy
      cases hs : y.2.2.2 with
      | some _ => rfl
      | none =>
        exfalso
        simp only [Bool.not_eq_true, Bool.not_eq_false', List.isEmpty_iff] at hm
        have := List.filterMap_eq_nil_iff.1 hm y hy
        simp [hs] at this
    rw [← hk]
    exact mentioned_all hall

end Flowtract.Translate
