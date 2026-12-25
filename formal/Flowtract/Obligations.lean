import Flowtract.Cli
import Flowtract.Effects
import Flowtract.Reading.Document
import Flowtract.Reading.Term

/-!
# Flowtract.Obligations — proof obligations of the Rust implementation

**Executable pure functions of this specification are run as they are**: where a
definition here is computable and fast enough, the product executes the Lean definition
and does not implement it a second time in Rust. Such a function needs no obligation,
because there is no second implementation that could differ. Rust does the command line,
input and output, process control, the hand-over of data and the assembly of the catalog
page.

Run directly, without an obligation:

* the verification core — `verify`, `classify`, `observeWith`, `genGoal`,
  `versionOk`, `closureStatus`, the lowering and the type check of SQL, the
  registry and its support tables. `versionOk` includes the check that the given closure
  is exactly the set of nodes reachable from the target
  (`Dependency.checkClosure_reachable`) and that every query of the resolved definition of
  every node of the closure (the creation query and, for an incremental node, the
  incremental query and the full-refresh query where the node has one of its own) reads a
  declared dependency of that node — the incremental query may also read the node's own
  table before the run (`verify_reads_declared`); neither is done a second time in Rust;
* the reports — `mkReport`, `Report.exitClass`, `Review.refutations`, and the lists of
  outside premises the report carries (`closureExpectedTables` with
  `Pipeline.expectedTables`, `outsideWriters`);
* the work interface for external AI — `Assist.package`, `Assist.diagnose`,
  `Assist.draftProblems`; the normalization of an extraction (`Adapter.normalize`); the
  resolution of a target name (`Cli.resolveTarget`) and the check of the named
  combination (`Cli.combinationOutcome`), which work on data the Lean side already holds;
* the reading of compiled artifacts (the operation `read`, executable `flowtract-read`) —
  `Adapter.readAnswer` with everything it uses: `Cli.parse`, the reading rules
  `Adapter.Dataform.read` and `Adapter.Dbt.read` (classification of keys
  `Adapter.classify`, the mapping of the declared update `Adapter.dataformUpdate` /
  `Adapter.dbtUpdate` with `Adapter.DeclaredUpdate.settled`, the settings with their classes
  `Adapter.settingsIn`, what a run of a node sends `Adapter.Runs`, the text of an update
  `Adapter.UpdateStatement.jobs`, the checks of the dbt artifacts `Adapter.Dbt.malformed`, the
  warnings `Adapter.Dbt.warnings` / `Adapter.Dataform.warnings` and the outside premises
  `Adapter.outsidePremises`),
  `Adapter.problems`, `Adapter.dependencyOrder`, `Adapter.resolveTarget`,
  `Adapter.targetClosure`, `Cli.exitCode`, and the canonical text of a node's definition
  `Adapter.Definition.canonical` with the name of the node (`Adapter.RawNode.identityText`). The shell hands over the content of the files and
  prints the answer; it selects no field and decides nothing, so there is no obligation
  of agreement for it. What the shell and the executable do around the definitions is a
  trust boundary (`TrustBoundary`);
* the translation of compiled SQL (the operation `translate`, executable
  `flowtract-translate`) — `Translate.step` with everything it uses: `Cli.parse`,
  `Adapter.readAnswer`, the pinned analyzer build and its settings (`GoogleSql.Analyzer.pinned`,
  `GoogleSql.Analyzer.pinnedRuntime`, `GoogleSql.Analyzer.settings`), the requests (`GoogleSql.Analyzer.analyzeRequest`,
  `GoogleSql.Analyzer.extractRequest`, `Proto.encode`), the decoding and reading of the answers
  (`Proto.decode`, about which `Proto.decode_faithful` is proved, and `GoogleSql.Tree.read`,
  the invertible rules of `GoogleSql.Tree.Rule`, about which `GoogleSql.Tree.read_written`,
  `read_determines`, `read_constants` and `read_names` are proved), the conversion
  (`GoogleSql.Tree.Pipeline.conv`, about which `Translate.step_preserved` and `Translate.step_run` are proved),
  the declarations of external functions and models in a request (`Translate.registrations`, `Translate.models`),
  the dependency check (`Adapter.toGraph`, `Dependency.checkClosure`), the phases of the step (`Translate.fixed`,
  `Translate.prepared`, `Translate.nodeStep`, `Translate.finished`), the checks of the result
  (`Translate.Delivered.Checked`), the generated premises (`Translate.Delivered.premises`), the codecs of the contracts
  (`Translate.contractsOfJson`, `Translate.contractsJson`) and of
  the declared schemas (`Schema.ofJson`) and the two forms of the answer
  (`Translate.Delivered.toJson`, `Translate.Delivered.render`,
  `Translate.StepOutput.final?`); the reading of declared schemas and contracts as literals
  (`Generator.Schemas.read`, `Generator.Contracts`, in the model generator) and the conversion of table metadata
  (`Schema.ofBigQueryTableJson`, `Schema.render`). The shell runs the analyzer module on
  the requests the step states and hands the answers back as bytes; it looks into neither
  and decides nothing about SQL, so there is no obligation of agreement for it. What the
  shell does around the definitions — running the module under the reported limits,
  starting the generator, writing the one output file (`Effects.allowed`) — is a trust
  boundary (`TrustBoundary`);
* the verification of a pipeline (the operations `verify`, `check` and `instruct`, executable
  of the verifier) — `Verify.outcome` with everything it uses: the model of the run
  (`Verify.modelOf`, from the answer of `Translate.step` computed in the same run; the
  judgement repeats the checks of `Translate.Delivered.Checked` on it, `Verify.deliverable`, so
  that nothing is decided for a translation the step would not deliver), the
  identification of the requirement system (`Spec.System.identity`), the structural
  problems (`Spec.System.problems`, `Spec.evidenceProblems`, `Verify.draftProblems`), the
  stated output columns and those of the SQL (`Spec.System.outputColumns`,
  `Verify.outputColumnsOf`, `columnDifferences`), the
  expected theorems of an evidence item (`Verify.expected`, for a counterexample the
  refutation it must prove), the judgement of the facts about a theorem
  (`Verify.TheoremFact.accepted`, `Verify.allowedAxioms`) and about a counterexample
  candidate (`Verify.Entry.refutes`), the tree of the data of a counterexample
  (`Verify.Counterexample.toTree`), the checkers and
  the request (`Verify.checkers`, `Verify.request`), `Cli.verifyOutcome` and `mkReport`
  unchanged, the outcomes of the draft check and of the proof check
  (`Verify.draftOutcome`, `Verify.proofOutcome`), and the texts (`Verify.headline`,
  `Verify.reportJson`, `Verify.reportText`, `Verify.goalsModule`, `Verify.workPackageJson`);
  the decision how a generated file is written (`Effects.writeEffect`,
  `Effects.unchanged`, `Effects.generatedAs`). The shell starts the programs, hands over the content of the
  files and the answers of the analyzer as bytes, and prints or writes what the verifier
  decided; it selects no field of a requirement system, of evidence or of a report and
  decides nothing, so there is no obligation of agreement for it. What the verifier
  program does with Lean's own interfaces and hands to these definitions as facts — loading
  the compiled modules, reading the literals, writing the tree of the model as a term and
  asking the kernel about the certificates and about every theorem (the model term itself is
  not trusted: `Verify.Certificate`), replaying a theorem in the kernel, collecting
  axioms, computing digests — is no definition of this specification and is a trust
  boundary (`Verify.Run`, `TrustBoundary`);
* the display model of the requirement catalog — `Catalog.ofTm`, `Catalog.statementView`,
  `Catalog.catalog`, `Catalog.diff`, `Catalog.requirementDelta`, `Reach.reach`,
  `Catalog.display`, `Table.agrees`;
* the scope of the semantics digest — `SemanticsDigest.closure` (the hash of the closure
  and the reading of the environment are outside the specification; `TrustBoundary`).

What this does not cover is a trust boundary and is listed in `Flowtract.TrustBoundary`:
the Lean compiler and runtime that execute the definitions, the serialization of the data
handed to Rust, and the rendering of it. Should a measurement show that one of these
definitions is not practical to run as Lean, the function gets an obligation here in the
change that moves it to Rust, with the reason recorded.

Every Lean reference definition that the product **does** implement in Rust gets an
obligation: a proposition about a *candidate implementation* `f : Impl`, given as a
named statement in `Flowtract.Obligations.Stmt`. These are the functions of the Rust
shell: reading the command line, the exit code, the outcome a verification ends with (it
must be the one built from the report the Lean definition computes,
`Cli.verifyOutcome`), the self-description, the resource limits that apply to an
invocation (`OBL-CLI-005`) and the permission of effects. Forms:
* `refines`: `f` computes the same value as the Lean reference on all inputs;
* `effectBounded`: everything `f` does to the outside world is permitted.

An obligation is discharged by a Lean theorem of type `Stmt.X impl`, where `impl` is the
Lean translation of the Rust code; Lean checks it like any other theorem. Until then it is
open. Tests and reviews never discharge an obligation. Faithfulness of the translation
(Charon/Aeneas) and of the build to the Rust sources is outside Lean (trust boundary).

The list is maintained by review: a new computable definition that the product must
implement in Rust is added here in the change that introduces it.

One obligation is on the way of a reading from the generator to the screen
(`OBL-READ-001`): the generator hands over the pieces (`Reading.Blocks.segments`, serialized
as the member `lines`), the page is made from them by a Lean definition
(`Viewer.Ctx.readingView`), and a short program puts its texts into the page of the browser.
The characters shown must be exactly the pieces joined (`Reading.joined`), so that what a
person reads is the text that was read back to its structure (`reading_drawn`). That the page
made in Lean has exactly the characters of the pieces it was given is proved
(`Viewer.reading_characters`); open are the way through the file and the program in the browser.

Apart from that, the catalog page has no obligation here. What it shows and what its operations do are
the definitions of `Flowtract.Viewer`, run as they are. How the file is assembled (Rust) and how the
short program of the page carries events and changes is described by no Lean definition; it is checked
outside Lean (`scripts/check_catalog.py`, `scripts/check_viewer.py`) and listed in `Flowtract.TrustBoundary`.
-/

namespace Flowtract.Obligations

open Flowtract

inductive Form where
  | refines
  | effectBounded
  deriving DecidableEq, Repr

/-- 意味: Rust の実装が満たすべき証明義務一件。識別子、対象の Rust の項目、対応する Lean の
参照定義、義務の形、候補の実装の型、その実装についての命題からなる。

例: 「コマンドラインの読み取り `cli::parse` は、Lean の `Cli.parse` と同じ値を計算する」という義務。 -/
structure Obligation where
  /-- 意味: 証明義務の識別子。例: `OBL-CLI-001` -/
  id : String
  /-- 意味: 義務の対象である Rust の項目の名前。例: `cli::parse` -/
  rustItem : String
  /-- 意味: 対応する Lean の参照定義の名前。例: `Flowtract.Cli.parse` -/
  leanRef : Lean.Name
  /-- 意味: 義務の形（参照定義と同じ値を計算する、または働きかけが許可の範囲内である）。 -/
  form : Form
  /-- 意味: 候補の実装の型。 -/
  Impl : Type
  /-- A constant of `Stmt`.

  意味: 候補の実装について証明すべき命題。 -/
  statement : Impl → Prop

/-! ## Obligation statements (named, so that proofs can be checked against them) -/

namespace Stmt

/-- Parsing of the command line. -/
def CLI_001 (f : Cli.Raw → Except Cli.UsageError Cli.Invocation) : Prop := ∀ raw, f raw = Cli.parse raw
/-- Exit code of an outcome. -/
def CLI_002 (f : Cli.Outcome → Nat) : Prop := ∀ o, f o = Cli.exitCode o
/-- Self-description of the command line. -/
def CLI_004 (f : Cli.Description) : Prop := f = Cli.describe
/-- The resource limits of an invocation. -/
def CLI_005 (f : Cli.Invocation → Cli.Limits) : Prop := ∀ inv, f inv = inv.limits
/-- The outcome a requirement verification ends with is the one built from the report that
the Lean definition computes from the checkers and the request — never an outcome with a
report assembled elsewhere. -/
def CLI_006 (f : Checkers → Request → Cli.Outcome) : Prop := ∀ c r, f c r = Cli.verifyOutcome c r
/-- The permission of effects. -/
def EFFECT_001 (f : Effects.Grant → Effects.Effect → Bool) : Prop :=
  ∀ g e, f g e = Effects.allowed g e
/-- Every effect an operation performs is permitted. `f` gives the effects of a run with
the given grant and inputs of type `ι`. -/
def EFFECT_002 {ι : Type} (f : Effects.Grant → ι → List Effects.Effect) : Prop :=
  ∀ g x, Effects.Permitted g (f g x)

/-- The characters the page shows for a reading are the pieces it was given, joined: none
changed, left out or added. `f` gives the characters drawn for the pieces. -/
def READ_001 (f : List Reading.Segment → Reading.Txt) : Prop := ∀ ss, f ss = Reading.joined ss

end Stmt

def catalog : List Obligation := [
  ⟨"OBL-CLI-001", "cli::parse", ``Flowtract.Cli.parse, .refines, _, Stmt.CLI_001⟩,
  ⟨"OBL-CLI-002", "cli::exit_code", ``Flowtract.Cli.exitCode, .refines, _, Stmt.CLI_002⟩,
  ⟨"OBL-CLI-004", "cli::describe", ``Flowtract.Cli.describe, .refines, _, Stmt.CLI_004⟩,
  ⟨"OBL-CLI-005", "cli::limits", ``Flowtract.Cli.Invocation.limits, .refines, _, Stmt.CLI_005⟩,
  ⟨"OBL-CLI-006", "cli::verify_outcome", ``Flowtract.Cli.verifyOutcome, .refines, _,
    Stmt.CLI_006⟩,
  ⟨"OBL-EFFECT-001", "effects::allowed", ``Flowtract.Effects.allowed, .refines, _,
    Stmt.EFFECT_001⟩,
  ⟨"OBL-EFFECT-002", "effects::run", ``Flowtract.Effects.Permitted, .effectBounded,
    Effects.Grant → Unit → List Effects.Effect, Stmt.EFFECT_002⟩,
  ⟨"OBL-READ-001", "catalog page: drawing of a reading", ``Flowtract.Reading.joined, .refines, _,
    Stmt.READ_001⟩
]

/-- 題名: 実装の義務の識別子は互いに異なる

Obligation identifiers are unique. -/
theorem ids_unique : (catalog.map (·.id)).Nodup := by decide

/-! ## What a discharged obligation gives -/

/-- 題名: 参照定義と同じ値を計算するコマンドライン読取りの実装が呼出しを受け付けるのは、操作名と選択肢がそのまま対応し、呼出しの形が整っているとき、かつそのときに限る

An implementation that refines the parser accepts exactly the well-formed inputs. -/
theorem parse_refines (f : Cli.Raw → Except Cli.UsageError Cli.Invocation) (h : Stmt.CLI_001 f)
    (raw : Cli.Raw) (inv : Cli.Invocation) :
    f raw = .ok inv ↔ raw.operation = inv.operation.name ∧
      raw.options = inv.options.map (fun x => (x.1.name, x.2)) ∧ Cli.WellFormed inv := by
  rw [h]
  exact Cli.parse_ok_iff raw inv

/-- 題名: 終了コードの実装が参照定義と一致するなら、要件検証の終了コードが 0 になるのは検証が成立するとき、かつそのときに限る

**終了コードの実装が参照定義と一致するなら、要件検証の終了コードが 0 になるのは検証が成立
したとき、かつそのときに限る。**

変数:
* `f` — 終了コードを計算する候補の実装。例: Rust の `cli::exit_code` を Lean に写したもの
* `c` — 判定に使う検査の一式。例: 製品が実装する検査の一式
* `r` — 検証の依頼。例: 対象テーブル `sales_daily` について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem exit_code_refines (f : Cli.Outcome → Nat) (h : Stmt.CLI_002 f) (c : Checkers)
    (r : Request) : f (Cli.verifyOutcome c r) = 0 ↔ verify c r = true := by
  rw [h]
  exact Cli.exit_verify c r

/-- 題名: 結果の組み立てと終了コードの実装が参照定義と一致するなら、製品の要件検証が 0 で終わるのは検証が成立するとき、かつそのときに限る

**検証の結果の組み立てと終了コードの実装がどちらも参照定義と一致するなら、製品の要件検証が
終了コード 0 で終わるのは検証が成立したとき、かつそのときに限る。** 終了コードの定理（`Cli.exit_zero_iff`）は結果の値についての定理であり、報告が検査器と
依頼から計算されたものであることは、この義務が補う。

変数:
* `out` — 要件検証の結果を組み立てる候補の実装。例: Rust の `cli::verify_outcome` を Lean に写したもの
* `f` — 終了コードを計算する候補の実装。例: Rust の `cli::exit_code` を Lean に写したもの
* `c` — 判定に使う検査の一式。例: 製品が実装する検査の一式
* `r` — 検証の依頼。例: 対象テーブル `sales_daily` について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem outcome_refines (out : Checkers → Request → Cli.Outcome) (f : Cli.Outcome → Nat)
    (ho : Stmt.CLI_006 out) (h : Stmt.CLI_002 f) (c : Checkers) (r : Request) :
    f (out c r) = 0 ↔ verify c r = true := by
  rw [ho, h]
  exact Cli.exit_verify c r

/-- 題名: 上限の読み取りの実装が参照定義と一致するなら、どの呼び出しにも、正の時間と記憶の上限が適用される

**上限の読み取りの実装が参照定義と一致するなら、どの呼び出しにも有限で正の上限が適用
される。**

変数:
* `f` — 呼び出しから資源の上限を読み取る候補の実装。例: Rust の `cli::limits` を Lean に写したもの
* `inv` — 任意のコマンドの呼び出し。例: 上限を指定していない「要件検証」の呼び出し -/
theorem limits_refines (f : Cli.Invocation → Cli.Limits) (h : Stmt.CLI_005 f)
    (inv : Cli.Invocation) : 0 < (f inv).timeSeconds ∧ 0 < (f inv).memoryMegabytes := by
  rw [h]
  exact Cli.limits_positive inv

/-- 題名: 働きかけが許可の範囲に収まる実装は、どんな入力についても外部と通信しない

An implementation whose effects are bounded by the permission makes no external
communication, whatever its inputs are. -/
theorem effects_bounded_safe {ι : Type} (f : Effects.Grant → ι → List Effects.Effect)
    (h : Stmt.EFFECT_002 f) (g : Effects.Grant) (x : ι) :
    ∀ e ∈ f g x, e.cls ≠ .externalCommunication :=
  Effects.permitted_safe g (f g x) (h g x)

/-- **画面の描き方が参照定義と一致するなら、画面に出る読み下しの文字は、読み戻しを確かめた
文字列そのものであり、そこから読み戻せるのは、その読み下しの構造だけである。**

変数:
* `f` — 読み下しの断片から画面に出す文字を作る候補の実装。例: 生成器の出力から画面の文字までを Lean に写したもの
* `ix` — カタログ全体の文法の索引
* `bs` — 出してよいとされた（自分の文字列から自分だけが読み戻された）読み下し -/
theorem reading_drawn (f : List Reading.Segment → Reading.Txt) (h : Stmt.READ_001 f)
    {G : Reading.Grammar} (ix : Reading.Index G) (bs : Reading.Blocks) (ha : Reading.Accepted ix bs) :
    f bs.segments = bs.text ∧ Reading.read ix (f bs.segments) = some bs := by
  rw [h, Reading.segments_text]
  exact ⟨rfl, ha⟩

/-! ## The obligations of the readings of propositions

That a reading says what its proposition says is an obligation of Flowtract itself. It is
divided below into the parts the comparison of a reading consists of, each with how it is
discharged: by a theorem of this specification, by a check made for every reading when the
catalog is generated, by trust in a stated piece of code or in Lean, by the judgement of
people, or by a check of the implementation. The soundness of the comparison is proved
(`Reading.check_sound`); that is why the generator that makes a reading — the front end
that turns a proposition into words — needs no proof: whatever it writes is read back from
the characters and compared, and a mistake of it either makes the comparison fail, and the
reading is not shown, or does not change what is shown. -/

/-- 意味: 読み下しの保証の扱い。 -/
inductive DutyStatus where
  /-- この形式仕様の定理で保証する。 -/
  | proved
  /-- この形式仕様の定理で保証する。ただし定理は、信頼する項目（`remaining` に名前を挙げる）を
  前提にする。 -/
  | provedGiven
  /-- 読み下しを作るたびに、プログラムが確かめる（定理ではない）。 -/
  | checkedPerRun
  /-- 信頼する（明示した信頼境界）。 -/
  | trusted
  /-- 人の判断と独立したレビューに委ねる。 -/
  | humanReview
  /-- 実装の検査に委ねる。 -/
  | implementationCheck
  deriving DecidableEq, Repr

/-- 意味: 読み下しの保証の 1 項目。何を保証するか、その扱い、根拠の定理、残るもの。 -/
structure ReadingDuty where
  id : String
  subject : String
  status : DutyStatus
  theorems : List Lean.Name
  remaining : String

/-- 意味: **読み下しの保証の一覧。** 未完了のもの（`trusted`、`checkedPerRun` で、将来定理に
できるもの）は、`remaining` にその理由と計画を書く。 -/
def readingDuties : List ReadingDuty := [
  ⟨"RD-TERM", "元の Lean の項と、照合で比べる写し（Reading.Term）が対応すること", .trusted, [],
    "写しを作るプログラム（Generator/Reading/Export.lean の toTerm）を信頼する。束縛された変数は番号に、定数は名前（名前の部分を 1 つずつ書き、2 つの違う名前が同じ文字列にならない形。nameKey）と正規化した宇宙レベル（levelKey）に、引数は Lean が明示とする引数だけを書かれる引数とする。定理の命題は、既定の引数の印（autoParam、optParam。値が最初の引数である簡約可能な定義）を外した項を元の項とする（Generator/Reading/Vocabulary.lean の withoutDefaults。外した項は宣言の型と定義上等しい）。計画: 写しから Lean の項を組み立て直して元の項と比べる検査を毎回行えば、信頼の範囲をさらに狭められる（未実施）。"⟩,
  ⟨"RD-LOGIC", "読み下しの構造（まとまりの列）と、それが述べる論理が、互いに失われずに移ること", .proved,
    [``Reading.logic_lossless, ``Reading.understand_spec], ""⟩,
  ⟨"RD-TEXT", "表示する文字列から、文法だけで、ただ 1 つの構造と論理が読み戻せること", .proved,
    [``Reading.read_sound, ``Reading.read_unique, ``Reading.understand_unique, ``Reading.same_text,
      ``Reading.same_text_logic, ``Reading.segments_text], ""⟩,
  ⟨"RD-CHECK", "照合が違いを見つけず、Lean への問いの答えが正しければ、文字列から読み戻して組み立てた項は元の命題に対応し、書かれる部分（定数とその宇宙レベル、束縛された変数、束縛の種類、∀・∃・`fun`・`let` の束縛の型すなわち ∀ と ∃ の範囲とならばの前提、明示の引数、場合分けの調べる値と枝）がすべて一致すること。Lean の原文で示す部分は、その文字を Lean がその場所で読んだ項が元の部分そのものであること。したがって、同じ文字列の読み下しに対応する 2 つの命題は、書かれる部分がすべて一致すること。写せなかった部分は何とも対応しないこと", .proved,
    [``Reading.check_sound, ``Reading.written_eq, ``Reading.written_resolved, ``Reading.corresponds_determined,
      ``Reading.readback_sound, ``Reading.corresponds_gapfree], ""⟩,
  ⟨"RD-LEAN", "照合が Lean に任せるもの: 書かれない引数が Lean にとって同じこと（簡約可能な定義とインスタンスの展開まで）、2 つの照合関数が同じ関数であること、書かれない証明がその命題の証明であること。Lean の原文で示す部分の文字を、組み立てた項のその場所で Lean の構文解析器と項の組み立て（elaborator）が読んだ結果", .trusted, [],
    "Lean の定義上の等しさの判定（isDefEq）、構文解析器と elaborator、および問いの場所まで 2 つの項をたどるプログラム（Generator/Reading/Export.lean の atPlace）と原文の部分を読むプログラム（同じファイルの readLeaf）を信頼する。問いと答えは照合のたびに計算する（answer）。原文の部分は、元の命題を見ずに、組み立てた項の変数（文が付けた名前と、文が述べた型）と、組み立てた項がその場所で期待する型で読む。読む環境を作るプログラムも信頼する: 文が名指す定数を集めること（Check.lean の roundTrip と Export.lean の leafConstants）、そのモジュールと読み込むモジュールを求めること（Back.lean の modulesOf）、そのインスタンスを加えること（Back.lean の instances と、その結果の置き場 instanceCache）、Lean の配布物の表を据えること（Check.lean の prepare）。読む環境は、カタログの対象のプロジェクトの環境に、文が名指す定数のモジュールのインスタンスを加えたもので、文字列とプロジェクトで決まる（プロジェクトの環境の拡張、たとえば簡約の設定や単一化のヒントも読み方に効く）。インスタンスの置き場は、同じプロジェクトの同じ環境（読み込んだモジュールの見出しと、それまでのインスタンスが同じ物）にだけ使い、別の環境のものを混ぜない。マクロと elaborator の表は Lean の配布物のもの。読めない文字、読んだ結果に未定の部分やエラーの代わりに置かれた項が残る文字は、照合の規則で原文の部分として認めない。表示器の文字は照合に使わない。Lean の判断に残るのは、書かれない引数（簡約可能な定義とインスタンスの展開で同じもの）、照合関数（定義の展開で同じもの）、証明（証明の無関係性）だけで、組み立てた項に書かれない証明が無いとき、2 つの異なる命題が同じ文字列に読まれるのは、書かれない引数と照合関数だけが違う場合に限る（corresponds_determined）。書かれない証明があるときは、この定理は何も言わない。"⟩,
  ⟨"RD-MEANING", "読み戻した論理と語彙の辞書から Lean の項を組み立てること（文の言葉が何を指すかを決めるもの）", .trusted, [],
    "生成器のプログラム（Generator/Reading/Back.lean）。組み立ては元の命題を受け取らない。束縛（∀、∃、`fun`、`let`、場合分けの枝の変数）には文が付けた名前を付ける。原文の部分を読むときの変数の名前はこれによる。型が既定値（自然数）でしか決まらない数があれば組み立てはそれを報告し、生成器はその数を型付きで書き直す（文が型を述べない数は、文のほかの部分から型が決まる）。組み立ての誤りは、照合で見つかって読み下しが出ないか、言葉の指す項の誤りとして残る。列を名前で示した所では、行がどのテーブルのものかを、組み立てた項の前提（テーブル名からの参照、要件の文の対象、要素であること）から決め、名前を宣言の位置に戻す（Generator/Reading/Columns.lean。戻すこと自体は定理 posOf_nameAt）。最終テーブルの列の名前は、要件の文が明示したものを使う。テーブルの取り違えは、位置が違えば照合で見つかり、位置が同じなら名前の誤りとして残る。後者は、論理の言い方と語彙の型板の言葉が、その項を正しく述べているかという人の判断（RD-WORDS）に含まれる。"⟩,
  ⟨"RD-READS", "前提が読む表と列の一覧が、前提の値に影響しうる列を落とさないこと", .trusted, [],
    "生成器のプログラム（Generator/Premises.lean）。列に絞って挙げるのは、決まった形（行の位置 i の値、並びの各行への map・filterMap・flatMap・any・all、filter の条件、行の数、行であること、行があること）だけで、それ以外の使い方は、その表のすべての列として挙げる。`match` で表の内容を取り出すときは、型がちょうど `some 表` の枝だけを表そのものとみなす。行や残りの並びに分ける型があれば、その表のすべての列として挙げる。調べる量には上限があり、達したときは列に絞らず、前提が宣言した表の全体を挙げ、その理由を示す。定理ではない。読まない列まで挙げることはある。"⟩,
  ⟨"RD-SHORT", "表示上の省略（書かれない引数）、別名、並べ替えが、元の構造を復元できること", .provedGiven,
    [``Reading.check_sound, ``Reading.corresponds_determined],
    "RD-LEAN と RD-MEANING を前提にする。別名は組み立て（Back.lean、RD-MEANING）で展開され、並べ替えは行わない（命題の順のまま）。省略した引数は Lean の推論で補い、補った結果は照合で比べる。その比較は Lean の判断である（RD-LEAN）。束縛の型は省略しない（照合で項として比べる）。"⟩,
  ⟨"RD-PART", "一部を Lean の原文で示す読み下しでは、原文の部分の文字を Lean がその場所で読んだ項が元の命題のその部分そのもので、文字に省略の印を含まず、残りは対応すること。対応しなければ命題全体を原文で示し、理由を残すこと", .provedGiven,
    [``Reading.check_sound, ``Reading.corresponds_determined],
    "RD-LEAN を前提にする: 原文で示す部分の文字を Lean が読んだ結果。文字から元の部分が読み戻せない部分（数の型、書かれない引数、∃・`fun`・`let` の型、構造体の型、宇宙レベル、別のモジュールの private な名前など、表示器が書かないものを含む部分）は、原文の部分として示さない。原文の部分の意味は、Lean の配布物の記法の規則（数の既定の型を含む）による。どの部分を原文に戻すかを選ぶ手順は生成器のプログラムで、その選び方は保証の対象ではない（選んだ結果を照合する）。"⟩,
  ⟨"RD-PLACE", "読み下し、構造の表、数式、Lean の原文が、同じ部分に同じ場所を持つこと", .checkedPerRun, [],
    "生成器が生成のたびに命題と照合する（Generator/Pretty.lean の runFaults、Generator/Math.lean の mathOf）。定理ではない。"⟩,
  ⟨"RD-VERDICT", "読み下しを作れないこと、読み下しの問題が、検証の判定と終了コードを変えないこと", .implementationCheck, [],
    "検証（Verify.outcome）の入力に読み下しは無く、検証器（formal/Verifier）は読み下しの生成器を読み込まない。形による保証で、定理ではない。"⟩,
  ⟨"RD-WORDS", "論理の言い方と語彙の型板の日本語が、命題と定義の意味を正しく述べていること、人がそのとおりに理解すること", .humanReview, [],
    "往復の照合では分からない。独立したレビューと人の判断に委ねる。"⟩,
  ⟨"RD-DRAW", "画面が、渡された断片の文字を、変えず、落とさず、足さずに描くこと", .implementationCheck, [],
    "義務 OBL-READ-001（未解消）。ページを作る定義が断片の文字を変えないことは証明した（Viewer.reading_characters）。残るのは、断片をファイルに書いて読み戻すことと、ブラウザーの短いプログラムである。"⟩
]

/-- The identifiers of the reading duties are unique. -/
theorem readingDuty_ids_unique : (readingDuties.map (·.id)).Nodup := by
  simp [readingDuties]

/-- Every reading duty discharged by proof names a theorem, one proved under trusted items names
those items too, and every other names what remains. -/
theorem readingDuties_stated :
    readingDuties.all (fun d => match d.status with
      | .proved => !d.theorems.isEmpty
      | .provedGiven => !d.theorems.isEmpty && !d.remaining.isEmpty
      | _ => !d.remaining.isEmpty) = true := by
  simp [readingDuties]

end Flowtract.Obligations
