import Flowtract.Verify.DataText
import Flowtract.Verify.ErrorsApart
import Flowtract.GoogleSql.Tree.Limits
import Flowtract.Translate.Declare
import Flowtract.Effects
import Flowtract.GoogleSql.Tree.Script.Passed
import Flowtract.Verify.Topics

/-!
# Flowtract.Verify.Render — what `verify` and `instruct` print and write

The texts of the product are definitions of the specification, so that the product prints
what the specification says and nothing is worded a second time elsewhere:

* `headline` — the first line of every answer of `verify`. It says plainly ESTABLISHED or
  NOT ESTABLISHED, and that "proved" means under the listed assumptions.
* `reportJson` — the verification report as the document `flowtract-verify-output/5`.
* `reportText` — the same report as text for people.
* `goalsModule` — the Lean source of the generated module: the model of the run and one
  definition per goal. This is the body of the file: the program that writes it puts the
  marker line of generated files before it (`Effects.generated`).
* `workPackageJson` — the work package for an external AI, as the document
  `flowtract-work-package/4`: the package of `Assist.package` together with the concrete
  goals of the run.

Everything here is a function of the input of the run (`Input`), of its outcome and, for
the work package, of the package. A rendering decides nothing: the outcome and the exit
code are those of `Flowtract.Verify.Run`, and a rendering never turns "not proved" into
anything else. These definitions are **not** roots of the semantics digest: a change of a
wording does not change what a goal means.

What is not proved: that the JSON text is well-formed JSON for every input (it is built
with the renderer the translation uses, `Translate.renderJson`), and that the generated
Lean source elaborates to the model it was rendered from (checked by the product on every
run: the verifier compares the type of a theorem with the goal built from the model of
the run, not with the text of this module).
-/

namespace Flowtract.Verify

open Flowtract.Adapter (Json)
open Flowtract.Translate (renderJson strs nat ContractDecl relSyn stageSyn typeSyn calleeSyn modelColumns contractStatement sizeStatement OrderingDependency)
open Flowtract.GoogleSql.Core (Datum Value Row Table SqlType SizeKind)
open Flowtract.Schema (leanStr)

/-- 意味: 検証の報告の文書の形式の名前。 -/
def outputFormat : String := "flowtract-verify-output/5"

/-- 意味: 作業パッケージの文書の形式の名前。 -/
def packageFormat : String := "flowtract-work-package/4"

/-! ## Names of the values of a report -/

def kindName : ObligationKind → String
  | .post => "post"
  | .success => "success"

def resultName : Result → String
  | .proved => "proved"
  | .notProved => "notProved"
  | .refuted => "counterexample"

def reasonName : NotProvedReason → String
  | .noEvidence => "noEvidence"
  | .conflictingEvidence => "conflictingEvidence"
  | .unstatedAssumption => "unstatedAssumption"
  | .invalidAssumptions => "contradictoryAssumptions"
  | .unknown => "proofNotAccepted"
  | .unsupported => "unsupported"
  | .error => "error"
  | .unusableInput => "unusableInput"
  | .outputColumns => "outputColumns"

/-- What to do after a change of the packages a project requires, in words that are right in
every state of the packages. These texts are constants and do not know the state; where the
product knows it, the command line says which step is needed. Why the order matters: in a
damaged package `lake` and `git` work on a repository in a directory above it.

意味: プロジェクトが要求するパッケージを変えたあとの手順の文。パッケージのディレクトリがどんな状態でも、
このとおりに行えば、上のディレクトリのリポジトリに触れない。 -/
def renewPackages : String := "Then have lake take up the change: if the packages directory of the project (.lake/packages) has a link in it, is one, or has a package you do not know to be a sound repository of its own, remove it first (of a link only the link, not what it leads to), but leave a directory flowtract-formal with nothing in it but .lake: it has the compiled modules flowtract init or upgrade placed; and then run `lake update flowtract-formal` and `lake build` in the project (this moves the Flowtract Lean package only; every other package stays at the revision lake-manifest.json pins)"

/-- The step after a change of the package a project requires when the project cannot be compiled yet:
as `renewPackages`, without the build.

意味: プロジェクトがまだコンパイルできないとき（仕様の移行の途中）に、パッケージだけを取り替える手順の文。 -/
def updatePackage : String := "If the packages directory of the project (.lake/packages) has a link in it, is one, or has a package you do not know to be a sound repository of its own, remove it first (of a link only the link, not what it leads to), but leave a directory flowtract-formal with nothing in it but .lake: it has the compiled modules flowtract init or upgrade placed. Then run `lake update flowtract-formal` in the project: it moves the Flowtract Lean package only"

/-- The step after `init`: the project is new and has no packages directory. -/
def firstPackage (dir : String) : String :=
  "In " ++ dir ++ ", run `lake update flowtract-formal` and then `lake build`: this fetches the Lean package of this release (Flowtract itself fetches nothing) and writes lake-manifest.json"

/-- What a reason means, in one sentence. -/
def reasonText : NotProvedReason → String
  | .noEvidence => "no evidence was given for this proposition"
  | .conflictingEvidence => "the evidence for this proposition contradicts itself"
  | .unstatedAssumption => "the proof uses an assumption the requirement system does not state for this proposition"
  | .invalidAssumptions => "the stated assumptions were shown to be contradictory"
  | .unknown => "no proof was accepted for the goal of this run together with a satisfiability witness of the stated assumptions"
  | .unsupported => "the closure or the execution environment is outside the supported range"
  | .error => "the theorem named as the proof is missing, is not a proof of the goal generated in this run, was not accepted by the kernel, or depends on an axiom that is not allowed; or a counterexample candidate given for this proposition was not confirmed (such a candidate is not a counterexample)"
  | .unusableInput => "the input of this proposition cannot be used (the statement is not defined for the target with its columns, or the implementation identity does not check)"
  | .outputColumns => "a proof was accepted, but the proposition is not shown as proved: the SQL does not give the final table the output columns the specification states (their names, types and order; letter case counts)"

def conditionName : VerifyCondition → String
  | .evidenceConsistent => "evidenceConsistent"
  | .wellFormed => "wellFormed"
  | .target => "target"
  | .specification => "specification"
  | .bindings => "bindings"
  | .evidenceMatched => "evidenceMatched"
  | .implementation => "implementation"
  | .environment => "environment"
  | .support => "support"
  | .types => "types"
  | .outputColumns => "outputColumns"
  | .nonempty => "nonempty"
  | .obligations => "obligations"

/-- What a failing condition means, in one sentence. -/
def conditionText : VerifyCondition → String
  | .evidenceConsistent => "the evidence contradicts itself: an anomaly of the verification mechanism"
  | .wellFormed => "the requirement system is not well formed (a proposition key is repeated, or one assumption name has two contents)"
  | .target => "the requirement system is about another target than the one named"
  | .specification => "the requirement system is not the one read from the project"
  | .bindings => "evidence does not belong to this run"
  | .evidenceMatched => "evidence names a proposition the requirement system does not have"
  | .implementation => "the dependency closure does not check against the compiled artifacts"
  | .environment => "the execution environment is outside the supported range (the semantics digest of the project is not the one of this tool, or the dialect, the engine or a node kind is not supported). When the two semantics digests of the identification differ, the Flowtract Lean package the project is built against is not the one of this tool: make the revision the project requires (the entry flowtract-formal of its lakefile.toml) the release this tool comes from, which `flowtract --version` names. " ++ renewPackages
  | .support => "the dependency closure is outside the supported range"
  | .types => "a statement does not fit the target and its columns, an assumption is not defined, or an assumption is about a table that is not a legitimate input. Is it a declared table that no statement of the SQL reads? Then a join may be missing in the SQL"
  | .outputColumns => "the SQL does not give the final table the output columns the specification states (their names, types and order; letter case counts)"
  | .nonempty => "the requirement system has no proposition: there is nothing to verify"
  | .obligations => "a proposition is not proved"

def useName : AssumptionUse → String
  | .needsConfirmation => "needsOutsideConfirmation"
  | .unused => "unusedInThisRun"
  | .undetermined => "undetermined"

def aboutName : AssumptionAbout → String
  | .preState => "stateBeforeUpdate"
  | .generated => "statedByFlowtract"
  | .otherInputs => "otherInputs"

def closureName : ClosureStatus → String
  | .supported => "supported"
  | .unresolved => "unresolved"
  | .illTyped => "illTyped"

def supportName : NodeSupport → String
  | .supported => "supported"
  | .unresolved => "unresolved"

/-- 意味: 前提の出どころの、機械可読の名前。 -/
def originName : PremiseOrigin → String
  | .author => "author"
  | .inputSchema => "inputSchema"
  | .stateSchema => "existingSchema"
  | .environment => "executionEnvironment"
  | .clock => "currentTime"
  | .contract => "externalContract"

def originText : PremiseOrigin → String
  | .author => "stated by the author of the requirements"
  | .inputSchema => "from the declared schema of an input table"
  | .stateSchema => "the columns the SQL gives a table that keeps its content, expected of the table if it is there before the run"
  | .environment => "generated by Flowtract: the capacity of the execution environment"
  | .clock => "generated by Flowtract: the moment of the run, because the SQL uses the current date or time"
  | .contract => "about external processing: a contract that the project declares, or, where the name says so, properties taken from the BigQuery documentation"

/-- 意味: 報告が述べる前提のうち、外部の処理の契約の名前。同じ契約は 1 回だけ。 -/
def contractNames (r : Report) : List String :=
  ((r.assumptionRows.filter (·.origin == some .contract)).map (·.assumption.1)).eraseDups

/-! ## The proposition of normal execution in a report -/

/-- 意味: 報告の行のキーが、Flowtract が加える正常実行の命題のものか。 -/
def isRunKey (key : String × ObligationKind) : Bool :=
  key.1 == Spec.normalExecutionId && key.2 == .success

/-- 意味: 報告の中の、正常実行の命題の行。無ければ「なし」（命題が 1 つも無い要件体系）。 -/
def runRow (r : Report) : Option ObligationRow := r.obligations.find? fun row => isRunKey row.key

/-- 意味: 報告の中の、作成者の命題の行（正常実行の命題の行を除いたもの）。 -/
def businessRows (r : Report) : List ObligationRow := r.obligations.filter fun row => !isRunKey row.key

/-- **What the first line and the reason of a report are computed from**: the conditions of
the report in their order, and per proposition (in the order of the report) its identifier,
whether it is the proposition of normal execution, and its result. A saved result
(`Flowtract.Verify.Saved`) states exactly these, so that its first line and its reason can be
computed again from the rest of it.

意味: 報告の最初の行と機械可読の理由を決める情報。報告の条件（並び順のまま）と、命題ごと（報告の
並び順）の識別子、正常実行の命題かどうか、結果。保存した検証結果も、これと同じ情報を持つので、その
最初の行と理由を、残りの内容から計算し直せる。 -/
structure Summary where
  conditions : List (VerifyCondition × Bool)
  rows : List (String × Bool × Result)
  /-- 意味: 仕様が述べる出力の列と、SQL の出力の列の、食い違い。 -/
  differences : List ColumnDifference
  /-- 意味: 正常実行に反すると確認された反例が、どれも、スクリプトの文ではなく、Flowtract の読み取りの確認の失敗であるか。 -/
  misread : Bool := false

/-- 意味: 報告の要約。 -/
def Summary.of (r : Report) (misread : Bool := false) : Summary :=
  { conditions := r.conditions
    rows := r.obligations.map fun row => (row.key.1, isRunKey row.key, row.result)
    differences := r.columnDifferences
    misread }

/-- 意味: 要約から読み取る、検証が成立したかどうか。条件がすべて成り立つときに真。 -/
def Summary.established (s : Summary) : Bool := s.conditions.all (·.2)

/-- 意味: 要約から決まる終了コード（最初に成り立たない条件の分類のコード）。 -/
def Summary.exitCode (s : Summary) : Nat := (exitClassOf VerifyCondition.exitClass s.conditions).code

/-- 意味: 要約の中の、作成者の命題の数。 -/
def Summary.businessCount (s : Summary) : Nat := (s.rows.filter fun x => !x.2.1).length

/-- 意味: 「作成者の命題はどれも証明済みで、正常実行の命題だけが証明済みでない」要約か。検証が成立
しない理由が、正常実行の証明が無いことだけである場合を、機械可読の理由として区別するために使う。 -/
def Summary.onlyRunUnproved (s : Summary) : Bool :=
  (s.rows.filter fun x => !x.2.1).all (·.2.2 == .proved) &&
    (match s.rows.find? (·.2.1) with
      | some x => x.2.2 != .proved
      | none => false)

/-- 意味: 要約の中で、結果が「反例」である命題の識別子（正常実行の命題を含む）。 -/
def Summary.refutedKeys (s : Summary) : List String :=
  (s.rows.filter (·.2.2 == .refuted)).map (·.1)

/-- The report and its summary agree on whether it is established and on the exit code.

**報告と、その要約は、成立したかどうかと終了コードが一致する。**

変数:
* `r` — 検証の報告。例: 成立した報告 -/
theorem Summary.of_agrees (r : Report) :
    (Summary.of r).established = r.established ∧
      (Summary.of r).exitCode = Cli.exitCode (.verified r) := ⟨rfl, rfl⟩

/-- 意味: 出力の列 1 つを、名前と型で書いた文。列が無ければ no column。 -/
def columnText : Option OutputColumn → String
  | some c => c.name ++ " " ++ c.type.text
  | none => "no column"

/-- 意味: 食い違いを述べる文での、出力の列 1 つ。もう一方の名前と並べて、目では違いが分からないかもしれない文字が
あれば、その位置と符号位置を添える。 -/
def differingColumnText (c other : Option OutputColumn) : String :=
  match c, other with
  | some c, some o => shownName c.name o.name ++ " " ++ c.type.text
  | c, _ => columnText c

/-- 意味: 出力の列の食い違い 1 件を述べる文。位置は、人が読む文では先頭を 1 と数える。

例: `column 2: stated amount_cents INT64, in the SQL price INT64`。 -/
def differenceText (d : ColumnDifference) : String :=
  "column " ++ toString (d.position + 1) ++ ": stated " ++ differingColumnText d.stated d.actual ++
    ", in the SQL " ++ differingColumnText d.actual d.stated

/-- 意味: 出力の列が食い違う報告の、最初の行に書く理由。実装の SQL が、仕様の述べる列を持たないこと。 -/
def columnsHeadline (ds : List ColumnDifference) : String :=
  "the SQL does not give the final table the output columns the specification states (" ++
    "; ".intercalate (ds.map differenceText) ++ ")"

/-- What a confirmed counterexample is and is not; written wherever one is reported.

意味: 確認された反例が何であり、何でないかを述べた文。反例を報告するところに必ず添える。反例は、
形式モデルの上で確かめたものであり、実際の BigQuery での再現を確かめたものではない。形式モデルは、
BigQuery の仕様が排除しない結果を安全側に広く許すので、モデルが許す実行が実際の BigQuery で起こるとは
限らない。 -/
def counterexampleScope : String :=
  "This is a counterexample in the formal model, confirmed by a Lean proof the kernel checked: the input below satisfies the declared schemas (every row has exactly the columns of the value model, in each a value of the declared type, no NULL where the declaration says REQUIRED, no NULL array and no array with a NULL element; the rows of a table that keeps its content between runs have the columns the SQL gives it) and the stated assumptions the goal of the proposition is stated under (the common assumptions of the requirement system and the individual assumptions of the proposition; for normal execution all stated assumptions); the answers of external processing it uses are permitted by the contracts; and the formal model of the given compiled artifacts permits the run below on it. It is not a reproduction on BigQuery: Flowtract ran no SQL and read no data, and the formal model permits every behaviour the documented semantics and the contracts do not exclude, so a run the model permits need not occur on a real system."

/-- What the assumed values of functions of a counterexample are, and what they are not. -/
def assumedValuesText : String :=
  "Assumed, not observed: values of built-in functions of which Flowtract knows only some facts. Confirmed is only that they fit these facts and that the result does not depend on any such value that is not listed. The real function need not give them. What the counterexample shows is that the proposition does not follow from the known facts."

/-- What the answers of external processing in a counterexample are.

意味: 反例のデータに書かれた、外部の処理の答えが何であるかを述べた文。答えは作成者が仮定したもので、契約が許すことだけが確かめられて
いる。実際の処理がそう答えるとは限らない。 -/
def assumedAnswersText : String :=
  "Assumed, not observed: the answers of external processing that this run uses. Confirmed is only that the contracts permit them and that the result does not depend on any answer that is not listed. The real processing need not answer so. What the counterexample shows is that the proposition does not follow from the contracts."

/-- The limit of the model that a failing run may show; written with every counterexample to
normal execution and in the trust statements.

意味: 形式モデルが、WHERE などの条件が落とす行の上でも式の失敗を許すこと、したがって、そのような行での失敗が反例として確認されうる
こと、そのような反例は実際の BigQuery では再現しないかもしれないことを述べた文。正常実行への反例の報告と、信頼境界の文に書く。 -/
def droppedRowLimit : String :=
  "The formal model permits the error of an expression also on a row that a condition such as WHERE drops (Flowtract.GoogleSql.Core.Rel.Fault: no order is assumed between a condition and the expressions computed from the same rows). So a WHERE guard does not exclude a run-time error in the model, and an error on such a row is a confirmable counterexample to normal execution although an evaluation that applies the condition first succeeds; it need not reproduce on BigQuery. Ways out: IF or CASE around the expression, the SAFE. form of the function, or a stated assumption on the input. A guard on a column of the other side of an outer join does not hold for this: a row of the side the join keeps can be met with NULL in those columns although it has a partner, because a condition may have dropped the partner first; write the guard so that it also excludes the error where they are NULL, or on a column of the same side. IF, CASE, COALESCE, AND and OR do not protect a subquery or a call of an external function inside them: the formal model permits that these are computed, with the operand of IN (SELECT …), although the value is not needed (the documentation does not exclude it, and BigQuery was observed to fail so with IN, EXISTS and ARRAY subqueries). There the condition belongs inside the operand, as in IF(x = 0, NULL, DIV(10, x)) IN (SELECT …), or around the expression that can fail inside the subquery."

/-- 意味: 反例が確認された報告の、最初の行に書く理由。 -/
def counterexampleHeadline (s : Summary) : String :=
  let shown := if s.misread then s.refutedKeys.filter (· != Spec.normalExecutionId) else s.refutedKeys
  (if s.misread then "for an input shown in the report, Flowtract's own reading of the script does not hold, so normal execution is not proved; the run that fails was confirmed in the formal model only, where a check of Flowtract's own fails and not a statement of the script: this does not show that the SQL violates a requirement (see the report)" ++
    (if shown.isEmpty then "" else ". Besides, ") else "") ++
  if shown.isEmpty then "" else
  "a counterexample in the formal model was confirmed for " ++ ", ".intercalate shown ++
    ": an input that satisfies the declared schemas and the stated assumptions, and a run on it that the formal model and the contracts permit, that violates the proposition (see the report; this is not a reproduction on BigQuery)"

/-- What normal execution means, in one sentence; written wherever its result is reported.

意味: 正常実行の保証が何であるかを 1 文で述べたもの。その結果を報告するところに必ず添える。 -/
def runScope : String :=
  "Normal execution is a requirement Flowtract adds to every requirement system (the author neither writes it nor can remove it): on every input that satisfies the declared schemas (every row has exactly the columns of the value model, in each a value of the declared type or NULL, no NULL where the declaration says REQUIRED, no NULL array and no array with a NULL element; that the real tables have the declared schema is an outside premise) and all the assumptions the requirement system states (where a table of the pipeline keeps its content between runs: whether it is absent before the run or holds any rows of the columns the SQL gives it, as long as they satisfy these assumptions), and for every answer of external processing that the contracts permit, no run of the formal model of the pipeline can meet a run-time error, and so every run succeeds. A failure that a contract permits counts as an error. Where the SQL counts rows or measures lengths, that these numbers fit INT64 is a premise that Flowtract states (see the outside premises). A verification is established only with its proof. It is a statement about the formal model: quotas, other resource limits, permissions and failures of the framework or of the job are outside it, and so is a stop because an assertion of the pipeline failed. So is the success of the statements that Flowtract passes over, because they change neither rows nor columns and no later statement depends on them (GRANT and the setting of descriptions, for example): they are listed with this result, and if one fails, the statements after it do not run."

/-- What stays to be done when normal execution is not proved. -/
def runUnprovedText : String :=
  "normal execution is not proved: nothing shows that the pipeline runs without a run-time error under the stated assumptions. Until that is proved, a proved proposition about the output speaks only of runs that succeed in the formal model, and nothing about the output is guaranteed for the SQL itself. If a run-time error is possible, handle it in the SQL, prove from the upstream SQL that it cannot occur, or state the property of the input that excludes it as an assumption in Lean, no stronger than needed. A failure that the contract of external processing permits has to be excluded by the contract, and only if the real processing is known not to fail. A condition such as WHERE does not discharge an error of an expression: the formal model also permits it on a row the condition drops; use IF or CASE around the expression, the `SAFE.` form of the function, or a stated assumption that bounds the input. IF and CASE do not protect a subquery or a call of an external function inside them: write the condition inside its operand or inside the subquery"

/-- What it means that an item of evidence names no satisfiability theorem, and what is to be done.
That none was given shows nothing about the assumptions.

意味: 証拠に、充足可能性の定理が挙がっていないときに述べる文。証明できなかったことと、前提が矛盾していることを
混同しないように、考えられる場合を分けて、それぞれで何をするかを述べる。 -/
def noWitnessText : String :=
  "no satisfiability theorem was given (the field `witness` of the evidence is missing): a proof counts only together with a theorem that the stated assumptions can hold together, because assumptions that cannot would prove anything. That none was given does not show that they contradict each other"

/-- What to do about a missing satisfiability theorem, per case. -/
def noWitnessTodo : String :=
  "the proof is accepted by the kernel; what is missing is the satisfiability theorem, so the SQL need not change for this. (1) It was forgotten: name it in `witness` (`satGoal_nil` serves where nothing is assumed, `satGoal_of_input` where the SQL measures no size). (2) No method was found: write one concrete input that satisfies every stated assumption and the declared schemas, show that the contracts can be met (Flowtract.GoogleSql.Core.Contract.Realizable), and prove `satGoal` with it. (3) The assumptions cannot hold together: prove that (from all of them, `False`), and tell the owner of the requirements which ones; do not drop or weaken one to get a result. Say which of the three you established: a proof that was not found is not a contradiction"

/-- **What the accepted satisfiability theorem shows about the rows of the input tables**, and no more.

意味: 前提の両立の証明が、入力テーブルの行の有無について示したことを述べる文。証明が示したことだけを述べ、推測しない。検証の成否には
関わらない。 -/
def witnessRowsText : WitnessRows → String
  | .filled => "the assumptions are proved to hold together also for input in which every input table has rows"
  | .empty => "the assumptions are proved to hold together for empty input tables; whether they can hold together when the tables have rows is not confirmed"
  | .onlyEmpty => "the assumptions are proved to hold together ONLY when every input table is empty: no input with rows satisfies them, so the result says nothing about real data"
  | .unstated => "the assumptions are proved to hold together; whether they can when the input tables have rows is not confirmed, because the theorem does not say it"

def witnessRowsName : WitnessRows → String
  | .filled => "nonEmptyTables"
  | .empty => "emptyTables"
  | .onlyEmpty => "onlyEmptyTables"
  | .unstated => "notStated"

/-! ## The first line -/

/-- The words that say what "proved" means, at the end of the first line of a report. -/
def provedScope : String :=
  " \"Proved\" means: proved by a Lean proof, for the formal model of the given compiled artifacts, under the listed assumptions, the contracts of external processing and the outside premises; nothing was confirmed on real data, and no release decision is made."

/-- **The first line of a report**, from its summary (`headline` of a report is this).

意味: 報告の最初の行を、報告の要約から作ったもの。`extra` は、成立したときに、結びの文の前に置く文。 -/
def verifiedHeadline (target : String) (s : Summary) (extra : String := "") : String :=
  if s.established then
    "VERIFICATION ESTABLISHED: every formal proposition of the requirement system of " ++ target ++
      " (" ++ toString s.businessCount ++ ") is proved, and so is the normal execution of the pipeline under the stated assumptions; the SQL gives the final table exactly the output columns the specification states (names, types and order)." ++ extra ++ provedScope
  else
    "VERIFICATION NOT ESTABLISHED for " ++ target ++ ": " ++
      (match firstFailed s.conditions with
        | some .obligations =>
          if s.refutedKeys != [] then counterexampleHeadline s
          else if s.onlyRunUnproved then
            "every formal proposition of the requirement system (" ++ toString s.businessCount ++
              ") is proved, but " ++ runUnprovedText
          else conditionText .obligations
        | some .outputColumns => columnsHeadline s.differences
        | some .types =>
          if typesDiffer s.differences then columnsHeadline s.differences else conditionText .types
        | some k => conditionText k
        | none => "a condition of the verification does not hold") ++ "." ++ provedScope

/-- The sentence of the first line that says how many conditions are not formalized; empty when there
is none.

意味: 最初の行で、形式命題の無い条件の件数を述べる文。無ければ空。 -/
def unformalizedHeadline (n : Nat) : String :=
  if n = 0 then "" else
    " NOT COVERED: " ++ toString n ++ (if n = 1 then " condition is" else " conditions are") ++
      " written in words only, and nothing is claimed for " ++ (if n = 1 then "it" else "them") ++ " (see the report)."

/-- The sentence of the first line that names the contracts the result rests on; empty when there is none.

意味: 最初の行で、結果が頼る外部の処理の契約を挙げる文。無ければ空。契約に頼る結果を、無条件の保証として示さないため。 -/
def contractsHeadline (names : List String) : String :=
  if names.isEmpty then "" else
    " CONDITIONAL ON CONTRACTS: the result rests on " ++ ", ".intercalate names ++
      "; that the real external processing satisfies " ++ (if names.length = 1 then "it" else "them") ++ " was not looked at."

/-- **The first line of every answer of `verify`.** ESTABLISHED only for a report in which
every condition holds; everything else is NOT ESTABLISHED, with what kind of end it is.

意味: `verify` のどの答えでも最初に置く行。報告のすべての条件が成り立つときだけ「成立」
（ESTABLISHED）、それ以外はすべて「不成立」（NOT ESTABLISHED）で、どういう終わり方かを添える。
成立の行は、作成者の命題の件数と、正常実行も証明済みであることを述べる。作成者の命題がすべて証明済みで
正常実行だけが証明されていないときは、そのことを述べる。
成立の行は、結果が頼る外部の処理の契約があればその名前を、形式命題の無い条件があればその件数を述べる。
「証明済み」が、並べた前提のもとでの証明であり、実データで確かめたものではないことも述べる。

例: 命題 3 件がすべて証明済みなら `VERIFICATION ESTABLISHED: …`。 -/
def headline (target : String) (o : Cli.Outcome) (misread : Bool := false) : String :=
  match o with
  | .verified r => verifiedHeadline target (Summary.of r misread) (contractsHeadline (contractNames r) ++ unformalizedHeadline r.unformalized.length)
  | .failed d =>
    "VERIFICATION NOT ESTABLISHED for " ++ target ++
      ": the processing of the tool failed and nothing is concluded (" ++ d ++ "). This is not a statement about the requirements or the SQL."
  | .interrupted _ =>
    "VERIFICATION NOT ESTABLISHED for " ++ target ++
      ": the run was stopped by a resource limit and nothing is concluded."
  | .input _ =>
    "VERIFICATION NOT ESTABLISHED for " ++ target ++ ": the input cannot be used; nothing was verified."
  | .unsupported _ =>
    "VERIFICATION NOT ESTABLISHED for " ++ target ++
      ": the processing is outside the supported range; nothing was verified."
  | .usage _ => "VERIFICATION NOT ESTABLISHED: the invocation is wrong; nothing was run."
  | .checked _ | .delivered => "VERIFICATION NOT ESTABLISHED: no verification was requested."

/-! What is proved about the resolved statements for a confirmed counterexample, per case: said with the counterexample
(`inSqlText`) and in the trust boundary. -/

/-- A result of the evaluation as written (`counterexample_run`). -/
def inSqlSuccess : String := "Proved for this run (the same theorem): the resolved statements of the SQL permit the result shown, on such complete tables, not only the formal model made from them. Where a node sends a script, these are the statements made from it; that they permit nothing more than the script as it is written is not proved."

/-- A run-time error of the evaluation as written (`counterexample_run_failed`). -/
def inSqlFailure : String := "Proved for this run (the same theorem): the resolved statements of the SQL permit a run-time error on such complete tables, not only the formal model made from them. That it is of the kind and at the place shown is confirmed for the formal model only: there the evaluation in the order of the analyzed query has no result, and the error shown is a reason of it. The order is that of the analyzed query, which is not always the order of the text: the select list of a SELECT with HAVING, QUALIFY or LIMIT is computed before that condition, so also for a group or row the condition drops (with HAVING, except the window functions of the list and what is computed from their values, which come after it; aggregates in the arguments of such a function still come before it). An expression in the select list of an outer query is computed after the conditions of the subquery it reads and after the WHERE of that outer query. Where a node sends a script, these are the statements made from it; that they permit nothing more than the script as it is written is not proved."

/-- A run in which rows break a declared key, in the evaluation as written (`counterexample_run_failed`: the check of the key is one of the statements). -/
def inSqlKey : String := "Proved for this run (the same theorem): the statements made from the SQL, with the checks of the declared keys that Flowtract adds, permit on such complete tables a run in which such a check, or a statement, does not succeed. That it is the check of the key shown is confirmed for the formal model only. A broken key is no error of the SQL: every statement can succeed."

/-- A run that may rest on an earlier evaluation. -/
def inSqlEarly : String := "The run is one of the formal model. That the resolved statements of the SQL permit it is proved only for a run in the written order, not for one that may rest on an earlier evaluation: the formal model drops no run that they permit, and may permit more."

/-- **What a verification rests on and cannot establish**; stated in every report, after
the statements of the translation (`Translate.trustStatements`).

意味: 検証が拠って立ち、検証自身では確かめられないこと（信頼境界）。変換の信頼境界の文に続けて、
どの報告にも書く。 -/
def trustTitled : List (String × String) :=
  [ ("The Lean kernel, and the three axioms a proof may use",
      "A proposition is reported as proved when the Lean kernel accepted a theorem of the project as a proof of the goal generated in this run from the model of the given compiled artifacts, and the theorem depends on no axiom other than propext, Classical.choice and Quot.sound. The goal is built by the verifier from the translation of this run, never read from a generated file: a proof made for another model, another statement or other assumptions is not accepted. What the kernel is asked is stated over a certificate of the model: the verifier writes the model of this run, with all its cases (each table that keeps its content between runs is there or not before the run, a full refresh is asked for or not), a second time as a tree of numbers, texts and lists (Flowtract.Verify.Program.toTree, a definition of the specification that is proved to determine the model, Program.toTree_injective), the kernel must accept that the model term the verifier built has exactly this tree, and for every theorem the kernel must accept that it proves the goal for every model with this tree (Flowtract.Verify.certPost and its siblings; equivalent to the goal of the model by the theorem certPost_iff). So the correctness of the large model term the verifier builds is not trusted: a wrong term is either rejected by the kernel, which ends the run as a failure, or cannot make the kernel accept a proof for another model. In the same way the kernel must find the requirement systems and the evidence, as the constants of the project define them, equal to what the verifier read from them (Flowtract.Spec.systemsTree, evidenceTree; for the requirement systems equal up to the texts written for people — titles, purposes, the words of conditions, descriptions —, which the verifier does not certify and which change no verdict and no exit code: Flowtract.Verify.outcome_of_systemTree; a title, purpose or condition text is shown in this report only where it is written as a text literal), and the data it read of the contracts of external processing equal to those of the constant the goals refer to, with no two contracts for one callee and with every query of the closure well typed under them (Flowtract.Verify.certDeclared), and the declarations of the external input tables, as the constant of schemas of the project defines them, equal to what the verifier read from it (Flowtract.Verify.schemasTree), of which every input table in the goals must be the one declaration of that table (Flowtract.Verify.verified_schemas); otherwise the run ends as a failure. Trusted: the Lean kernel and toolchain and the loading of the compiled modules of the project; the compiled code of the verifier that computes the tree of the model of this run and writes it as a literal (numerals, string literals and list constructors only); that naming a constant of the project by its name (the statements, the assumptions, the theorems, the constants of the systems and of the evidence) refers to that constant; and the code of the verifier that puts these questions to the kernel and records the answers (the second check of every theorem and of what it depends on, the collection of axioms)."),
    ("That the reading and copying of the Lean project yields its sources as they were at one moment",
      "The requirement system, the statements, the assumptions, the evidence and the proofs are read from the compiled modules of the Lean project. In every run Flowtract takes the lock of its build area (waiting while another run of the project is going on), then takes a copy of the sources as they are at that time and has lake build that copy, in its own build area inside the project (the directory .flowtract/build; the build directory .lake/build of the user is neither read nor changed). Copied are the files of the project directory and of the directory of every package that the manifest of the project (lake-manifest.json) names by a local path, directly or through another package, without their directories .lake, .flowtract and .git; a package named by a local path is copied wherever its directory lies, also inside the packages directory of the project. Inside these directories no link is followed: a symbolic link or a junction there that leads to a file or a directory ends the run as unusable input, and a link that leads nowhere is left out. Links at or above the paths the caller names (the project directory, every path of a compiled artifact) and above the directory of a package named by a local path are followed: after the run has the lock all these paths are resolved in one step, before anything is read, and for each the entries on the way to it are taken (of a link: which entry it is, its times and its target; of any other entry: which entry it is); they are taken again after everything was read twice and must be the same, and a project path that leads to another directory than when the run began, or a way through a link that Flowtract cannot take itself, ends the run as unusable input. The compiled Dataform or dbt artifacts of the run are read in the same two passes as the sources. Every file, of the sources and of the artifacts, is read a second time after all were read once, and at both readings Flowtract takes what the file system says about the file and about its directory (which file it is, its size, the times of its last change); the run ends as unusable input unless the bytes and these facts agree between the two readings. Shown by this, when it succeeds: every file had the same bytes at two readings, was the same file with the same size and the same times of its last change at both, and all first readings came before all second readings. Not shown: that no program wrote in between. In particular a write through a memory mapping is not seen (on Windows it changes neither time of the file while the mapping is open; on Linux the times are set only when the changed pages are written back): a program that changes a file through a mapping and changes it back between the two readings can make the run take a content that did not exist at one moment. With that limit, what is verified is one consistent content of the sources and of the artifacts together, the one of a moment after the run took the lock: a source that is edited while the run goes on changes nothing of that run, and the identification of the specification in this report is computed from what was compiled of the copy. The copy is built in two phases: first the modules of the specification (the modules flowtract.toml names under [verify] specification, with the modules they import), without the proofs; then the modules of the proofs. Nothing an earlier run compiled of the modules of the project itself or of a package named by a local path is used again: at the start of every run, under a lock that one run holds at a time, the build directory of the area is removed, and these modules are compiled from the copy of their sources in a directory of the run that is new and empty, so that a change of a source, or of a file inside the project or inside such a package that a source reads while it is compiled, is judged by the run that follows it. In every run the goals are generated anew and the kernel is asked about every theorem. The lake processes of the run are given a directory that is new and empty as their artifact cache. Not copied and used as lake finds them: the packages the manifest names at a fixed revision of a repository (Mathlib for example), each in its own directory of the packages directory of the project, and the formal package of Flowtract; lake builds a module of them again only when it finds it out of date. Every loaded module that has the name of a module of the formal package must be, wherever it was read from, the compiled module this tool was built with (compared by the size and a 64-bit hash of the file), and a package that the project names by a local path under the name of the formal package must hold no other module and must not name an output directory of its own; otherwise the run ends as unusable input. The modules flowtract.toml names and the modules that define the requirement systems, the statements, the assumptions and the evidence must be read from the build of the copy of the project, and every other module that is not of the Lean distribution from the directory of the run or from one of the places that are used as found; a run in which a module is read from elsewhere ends as unusable input before anything is judged."),
    ("That the program which judges reads the specification that was built before the proofs",
      "The requirement system, the statements and the assumptions are read only from modules of the first phase: a run ends as unusable input if one of them is defined in a module that was built with the proofs, or if the specification imports a module of the proofs or the generated goals module. What is judged is bound to the first phase by content, inside the program that judges. After the first phase, before any module of the proofs is compiled, the verifier loads the compiled specification and computes an identification (SHA-256) of the declarations it has loaded: the constant of the requirement systems, every statement and assumption the systems name, the definitions of the proof goals and of the semantics, and every declaration of the project, of the formal package and of any other package the project requires that these refer to through types, bodies of definitions and constructors, so that a change of a definition the specification depends on changes the identification (a declaration of the Lean distribution enters with its name, kind and type, not its body). After the proofs were built, the verifier that judges loads the modules into memory of its own, which is not shared with the files (it checks that the Lean runtime says so), computes the same identification from what it has loaded, and ends the run as unusable input unless it is the one of the first phase. The goal terms, the comparison of types, the second check by the kernel and the collection of axioms read that same loaded content, and the run ends as a failure if a constant of the goal terms is outside the identification. So a compiled file of the specification that is changed after the first phase, whether it is left changed or put back, either changes the declarations the judging program has loaded, which ends the run, or does not, and then takes no part. In addition the SHA-256 of every compiled file read as the specification is recorded after the first phase and compared after the proofs were built and after the verifier has answered; this sees a file that is left changed early and is not what the statement above rests on. The evidence only names theorems, and a theorem is checked again by the kernel wherever it is defined. A proof file does not supply or replace the statement it is checked against by what it defines or by changing compiled files of the specification while it is built, except by the means stated next."),
    ("The code of the project and of its packages, which runs without a sandbox, and the programs of this machine",
      "Building a Lean project runs code of the project with the rights of the caller: its lakefile, and macros, elaborators and commands such as #eval in its source files, also in a proof file. Flowtract does not restrict what that code does (there is no sandbox; an isolated environment for Lean code that is not trusted is the responsibility of the user). Flowtract presupposes a normal development environment; deliberate tampering by another program, a tampered tool, package or toolchain and malicious code of the project or of a package it requires are a trust boundary. Not excluded, and each able to make a run report a verification that the sources do not support: a program that is already running when the run begins (left by an earlier run, by an earlier build of the project or by anything else) and changes compiled files while the first phase is built or identified, since the identification then describes the changed specification; code of the lakefile or of the specification modules themselves, which runs in the first phase; code that changes the executables of Flowtract, the Lean toolchain with its compiled modules, lake, or the memory of a running program of the run. The identification binds the judgement to what the first phase gave; it does not show that the first phase gave the compilation of the sources."),
    ("The build tool lake, the Lean compiler, and the program code that copies and compares the sources",
      "Trusted in addition: the build tool lake and the Lean compiler, that is, that the compiled files of the first phase are the compilation of source files, and of the source files the reader takes for the sources of the project; for the compiled modules of a package at a fixed revision, which is used as found, also that lake builds a module again when its source or what it imports has changed (lake does not see a file that a source of such a package reads while it is compiled). Trusted as program code that is proved nowhere: the copying of the sources and the comparison that shows the copy to be the content of one moment (not seen: a file that is changed and changed back between the two readings through a memory mapping, or by a program that also sets the times of the file back; a link on the way to a named path that is pointed elsewhere and pointed back in quick succession between the two times the way is looked at (on Windows the change time of a junction follows such a change with a lag); a directory on the way to a named path that is no link and is exchanged by renames for another one and exchanged back between the two times the way is looked at; a change on a file system that does not keep which file a file is and when it was changed, or whose clock differs from the clock of this machine), the manifest written for the copy, and the lock. Which files lake compiles is what the lakefile of the project, and of a package it requires, says; in the lakefile.toml of the copy of the project and of a copied package Flowtract takes out the keys of the output directories (buildDir, leanLibDir, nativeLibDir, binDir, irDir) and sets, for the project, the directory of the fetched packages, and changes nothing else. Not covered by the copy: a file outside the project directory and outside the directories of the copied packages that a lakefile names as a source or that a source reads while it is compiled by an absolute path or by a path that leaves its package; such a file is read where it is, at the moment the build reads it. A package named by a local path that is configured by a lakefile written in Lean, or for which the manifest names another configuration file than lakefile.toml, is outside the supported range: the run ends before anything is built."),
    ("The compiled modules of packages at a fixed revision, which are used as found",
      "The compiled modules of the packages that are used as found — the packages the manifest of the project names at a fixed revision of a repository, Mathlib for example, and the formal package of Flowtract, which is part of the tool — are the files lake resolves for the project: before lake is started, Flowtract reads from the files of the repository of a package at a fixed revision that it is a repository of its own at the revision the manifest names, and asks git, where git can be started, whether the repository it works on there is that one and none above it (local changes in a checkout are not looked for), lake is told where they are and fetches and checks out none (nor does it download the compiled release of a package whose own lakefile asks for one), lake builds their modules in their own directories when it finds them out of date, the run does not build them from nothing, and the bytes of the modules of a package at a fixed revision are compared with nothing, except those of the formal package. Of the formal package, however the project obtains it, every compiled module the project loads that this tool has too must have the size and the 64-bit hash (the hash function of the Lean runtime, which is not a cryptographic hash) of the compiled module this tool was built with, and, when the project names the package by a local path, a module the tool does not have is refused: the name of the package identifies nothing, and a formal package that was changed and compiled again is not used. That comparison is program code of the verifier; it reads the file again after the module was loaded, and it does not withstand a file constructed to have the same size and hash. The compiled modules of the formal package can be the ones the release of this tool carried, which flowtract init or flowtract upgrade placed in the project: that they are the compilation of the published source is then not derived again on this computer and rests on the build of the release, as the programs of the release do; without the directory .lake/packages/flowtract-formal/.lake/build they are compiled from the source. How a package was fetched and built is outside Flowtract. Checked of them: the declarations that the semantics digest covers are compared with the ones of this tool; every declaration a theorem or a goal refers to is checked again by the kernel (which shows that it is well typed, not that it is the compilation of its source), and every axiom a theorem reaches, in whatever package, is collected, so that a proof resting on an axiom other than the permitted three is not accepted; and those of their declarations that the specification and the proof goals refer to are part of the identification described above and of the identification of the requirement system, so that a change of a definition the specification depends on changes them, and a change during the run, after the first phase, ends the run. Not detected: a compiled module of a package at a fixed revision that was altered before the run, except a module of the formal package that is compared as said, unless its declarations covered by these identifications differ. Such a module can change what the source files of the project mean when they are compiled — an added macro, notation, elaborator, instance or coercion can make the compiled requirement another one than its source text says — and it can give a declaration that the identifications do not cover another content than its source."),
    ("The Lean distribution, whose content is compared with nothing",
      "The Lean distribution is the one the toolchain selection of the project names; the version and the source revision written in its compiled files must be those of the Lean this tool was built with, and its content is not compared with anything."),
    ("What a proved goal says of the SQL of this run, and which failures it does not speak about (quotas, permissions and the like)",
      "What a proved goal says about the SQL of this run is a theorem (Flowtract.Verify.verified_run; Flowtract.Verify.verified_core states the same of the formal model alone): for every day of the run and every external processing that satisfies the contracts, on all input tables that have the declared columns and conform to the declared schemas, from every state before the run (each table that keeps its content between runs is absent, or holds any rows of the columns the SQL gives it), whether or not a full refresh is asked for where the project permits one, as long as the input tables and that state satisfy all the stated assumptions, and provided that the measured sizes fit INT64 and that the moments at which the SQL asks for the current time are from the year 2000 to the year 2099 and follow the order of the run, where that is a listed premise, the formal model has a run that succeeds and none that can fail; every run that the resolved statements read from the analyzer's answers permit succeeds; and what it leaves in the target satisfies the statement of every postcondition proposition. That the resolved statements permit such a run at all is a theorem, too (Flowtract.Verify.verified_run_exists). The only premise about the translation is that the translation step delivered it; what the translation itself rests on is stated above. Normal execution is a statement about the formal SQL semantics: failures that semantics does not have (quotas, resource limits, permissions, failures of the framework or of the job) are not excluded by it."),
    ("What a contract leaves open is assumed nowhere, and the real processing is confirmed outside",
      "A contract of external processing is a declaration of the project, never a fact Flowtract looked at. A result that rests on a contract holds for every behaviour the contract permits, and for the real processing only if that satisfies the contract. What a contract does not say is assumed nowhere: not that the same input gives the same answer, not the absence of NULL, not a number of rows, not the absence of failure. That one external processing can satisfy the contracts, together with all other premises, is part of the satisfiability theorem of the evidence; that the real one does is confirmed outside Flowtract."),
    ("The premises of a proof that its author did not write: they come from the schemas, the SQL, the contracts, the environment and the moment of the run",
      "The premises of a proof have six origins, and the report names the one of each: the author of the requirements, the declared schema of an input table, the columns the SQL gives a table that keeps its content between runs, the capacity of the execution environment, the moment of the run, and a contract. The two about the execution environment are generated by Flowtract, from a closed list, and only where the SQL needs them: where it measures the size in question, that a number of rows, a row number or a length is within INT64 (Flowtract.GoogleSql.Core.SizeKind); where a statement uses the current date or time, that such statements and the one that makes the target begin from 2000-01-01 on and before 2100-01-01 (UTC), and in the order of the run: a statement not before an earlier one of its node, nor before one of a node its node reads (Flowtract.GoogleSql.Core.MomentsFit). The second says nothing about dates and times in the input data. Flowtract never generates that a division by zero, an overflow of a sum or another error does not occur."),
    ("That Dataform runs no node that depends on a failed assertion; that an assertion holds is assumed nowhere",
      "A dependency on a Dataform assertion decides the order of the run only. That an assertion holds is no premise and no conclusion of a proof. When an assertion fails, Dataform does not run the nodes that depend on it, and their tables stay as they were; normal execution does not say that this does not happen."),
    ("That the assumptions can hold together also for input tables with rows, where the report does not say so",
      "What the satisfiability theorem shows about the rows of the input tables is reported per proposition as far as the theorem states it (Flowtract.Verify.satShown). It decides nothing: assumptions that only empty tables satisfy are accepted, and a proof under them says nothing about tables with rows."),
    ("That a confirmed counterexample also happens on BigQuery: it is a run of the formal model",
      "A proposition is reported as counterexample only when the Lean kernel accepted a theorem of the project as a proof that the data of a constant of the project are a counterexample for the model of this run (Flowtract.Verify.postRefutes, runRefutes): the data name declared input tables, and tables of the closure that keep their content between runs, only; the input, with the rows before the run, is one that these tables can hold (Flowtract.Verify.InputRow, the same schema premises as those of the proof goals) and satisfies the stated assumptions the goal of the proposition is stated under (the common assumptions and the individual assumptions of the proposition; for normal execution all stated assumptions); the contracts permit the answers of external processing that the data assume; the formal model permits a run on them that shows what the data say, whatever the answers and days are that the data do not list; and that run violates the statement or can meet the stated error; allowed axioms only. The question is put over the tree of the model of this run and over the tree of the data the verifier read from the constant, which the kernel must find equal to the tree of the constant itself (Flowtract.Verify.certPostRefutes and certRunRefutes, equivalent to the refutation by certPostRefutes_iff and certRunRefutes_iff), so the data printed in a report are the data the theorem is about. A candidate for which any of this is not confirmed is reported as not confirmed and is not a counterexample. A counterexample is one in the formal model: nothing was run on BigQuery, the model permits every behaviour the documented semantics and the contracts do not exclude, and a run it permits need not occur on a real system; the choices of the engine in the presented run (the order in which rows are seen, the rows computed early) are part of the proof and are not reported. Where the data of a failing run state a cause (the node, the place in its query, the row, the kind of the error), that cause is part of the proposition the kernel confirmed (Flowtract.Verify.Counterexample.CauseHolds) and is reported as confirmed: it is one cause that exists in the formal model, never shown to be the only one. Where the data state no cause, the kind of the error is confirmed and no place is. That complete input tables of the formal model exist for the input of a confirmed counterexample — every declared table with every declared column — is a theorem of the specification (Flowtract.Verify.confirmed_counterexample_realizable). What is known of the resolved statements depends on the run. A result, conditions evaluated where the query has them: " ++ inSqlSuccess ++ " A run-time error, conditions evaluated where the query has them: " ++ inSqlFailure ++ " Any other run: " ++ inSqlEarly ++ " The theorem says nothing about a real environment, and the contents of the columns outside the value model are abstract in the model. Proofs and counterexamples speak about the same contents of the declared input tables (Flowtract.Verify.admissible_data). In machine-readable documents every INT64 value is a text of decimal digits with its type beside it, never a JSON number. " ++ droppedRowLimit ++ " Trusted as for a proof: the kernel, the loading of the compiled modules, and the code of the verifier that reads the data, writes their tree as a literal, puts the question and records the answer."),
    ("That the requirements are the right ones, and that their Lean statements say what was intended: people judge it",
      "Whether a requirement is the right requirement, and whether its Lean statement says what was intended, is not established by any proof. People judge it."),
    ("That the real input tables and existing tables are as declared or derived, views among the inputs included",
      "The stated assumptions, the declared schemas of the external input tables, and the columns the SQL gives a table that keeps its content between runs are premises of the proofs. Of such a table the premise is only that its rows, if it is there before the run, have these columns with these types, that an array in them is not NULL and has no NULL element, and that they hold no FLOAT64 -0.0; no NOT NULL and no length is assumed of them. Of a declared schema the premises are: the columns of the value model with their types; that a column with the mode REQUIRED holds no NULL, and neither does a REQUIRED field of a STRUCT that is there; and that there is no NULL array, no array with a NULL element and no FLOAT64 -0.0. The last three rest on what BigQuery documents about stored tables: writing a NULL array stores an empty one, writing an array with a NULL element fails, and -0.0 cannot be stored. They are premises about the external input tables and about the rows that a table which keeps its content has before the run, and about nothing else. The results of upstream nodes, logical views and intermediate values get no such premise. If an external input is in fact a view, its arrays may be NULL or have NULL elements and its FLOAT64 values may be -0.0, and that this is not so has to be confirmed. Flowtract generates them from the declaration, and the author states nothing twice. For a REQUIRED column outside the value model (a type without value semantics, a collation) no such premise is stated, and none is needed, because no converted statement reads it. A constraint that BigQuery does not enforce (PRIMARY KEY, FOREIGN KEY) is never a premise unless it is stated as an assumption. The columns of intermediate tables and of the target are never taken as REQUIRED. That they hold in a real environment is confirmed outside Flowtract (they are listed in the report as outside premises and as assumptions needing outside confirmation). An assumption is listed there because it is among the hypotheses of an accepted proof, not because the proof could not do without it."),
    ("That the compiled artifacts are what production runs, and the other facts about production that are not established",
      "The verified object is the formal model of the given compiled artifacts. That these artifacts are what production runs, that the compile conditions are exhaustive, that the compiled SQL is valid in the real BigQuery environment, that nothing outside the dependency closure writes the tables, that an external input keeps its rows while one statement reads it (a MERGE and its subqueries are one statement), and that the framework sends exactly the statements Flowtract writes is not established."),
    ("That the digest which identifies the formal semantics is computed correctly",
      "The semantics digest identifies the formal semantics the goals are stated in. That the value built into the tool is the digest of the definitions compiled into the tool, the reading of the Lean environment it is computed from, and the hash function, are trusted."),
    ("That the identifications of specification, statements, assumptions and proofs are computed correctly",
      "The identification of the specification, of statements, assumptions and proofs is computed from the compiled project by the verifier; it identifies what was checked and manages no versions. The report is computed from the target, the columns and the declared tables of the named statements and assumptions; their propositional content is read by the Lean kernel only."),
    ("That a generated file whose first line fits its content was not changed by you",
      "A file in the output directory is replaced without --overwrite only when it is a file Flowtract generated and nobody has changed since: the first line of the generated goals module, of the work package, of the instruction text and of a saved verification result carries the SHA-256 of all the rest of the file, and a file whose first line is not that line for its present content is left as it is. So a change you make to a generated file is not overwritten unless you ask for it (or write the hash of the changed text into the first line yourself).") ]

/-- 意味: 検証の信頼境界の文の全文。 -/
def trustStatements : List String := trustTitled.map (·.2)

/-- What a proved postcondition does not say; written next to every proposition of the
kind `post` that is reported as proved.

意味: 証明済みの事後条件が述べていないこと。種類が `post` の命題を「証明済み」と報告するところに、
必ず添える文。事後条件は「成功した実行の結果は文を満たす」であり、それだけでは「実行が成功する」とは
述べない。実行時エラーが起こりうるあいだは、エラーにならなかった SQL の結果についても述べない（モデルが挙げない結果がありうる。
`Closure.Sem`）。明示した前提のもとでどの実行も成功することは、Flowtract が生成する正常実行の命題が述べ、
報告では別に示す。検証が成立するのは、その命題も証明されたときだけである。 -/
def postScope : String :=
  "This is a statement about the runs that succeed in the formal model: whenever such a run succeeds on admissible inputs, the resulting table satisfies the statement. By itself it does not say that a run succeeds. Nor does it say, where a run-time error is possible, what the SQL gives when it does not fail (the real engine may succeed where the model has only the failing run, for example when nothing reads the failing column): beside a possible error the resolved statements may permit a result that the model does not list. Both follow together with normal execution, the proposition that no run meets an error under the stated assumptions, which Flowtract generates and reports apart; a verification is established only when that proposition is proved too."

/-- What a verification of a target that is a logical view does not say; written in every
report whose target is a view and whose closure has only views (`viewScopeOf`).

意味: 最終成果物が論理ビューである検証が述べていないこと。対象がビューで、閉包にテーブルが無い報告に必ず添える文。
モデルが述べるのは、参照の時点でのビュー自身のクエリの結果であり、依存閉包の外でそのビューを読む
クエリ（利用者のクエリ、他のプロジェクト）は、モデルに含まれない。 -/
def viewScope : String :=
  "The target is a logical view. What is verified is the view's own query: the rows it yields at a moment of reference, for every input database that satisfies the premises at that moment. A query outside the dependency closure that reads the view is not part of the model: nothing is said about what such a reader returns, and a proposition of the kind success says that the view's own query cannot fail, not that a reader of the view cannot fail (BigQuery may evaluate a reader's expressions also on rows that the filter of the view drops)." ++ Translate.viewRowsText

/-- Whether the target is a logical or a materialized view, also where the model has the rows it shows as a last table (`Translate.settled`).

意味: 最終成果物が論理ビューかマテリアライズドビューであるか。 -/
def viewTarget (d : Translate.Delivered) : Bool :=
  d.nodes.any fun n => n.name == d.target && (n.kind == Adapter.kindName .view || n.kind == Adapter.kindName .materializedView)

/-- Whether a run of the closure builds a table; a view target over tables counts, for the model has its rows as a last table.

意味: 閉包の実行が、テーブルを作るか。 -/
def buildsTables (d : Translate.Delivered) : Bool := d.nodes.any (!·.view)

/-- 意味: 対象がビューである報告に添える文。閉包がテーブルを作るかどうかで、いつの行について述べるかが違う。 -/
def viewScopeOf (d : Translate.Delivered) : String := if buildsTables d then Translate.settledViewScope else viewScope

/-- **Where the requirement system of a run was read from**: facts of the invocation and of
the project that the report repeats so that a reader can find what was verified. They take
no part in any judgement.

意味: 今回の実行の要件体系をどこから読んだか。報告に、読者が検証の対象をたどれるように書く事実
（要件体系の定数とそのモジュール、証拠の定数とそのモジュール、プロジェクトの設定が挙げた仕様と証明の
モジュール）。判定には関わらない。モジュールが分からないときは空。 -/
structure Origin where
  systems : String
  systemsModule : String
  evidence : String
  evidenceModule : String
  specificationModules : List String
  proofModules : List String

def Origin.toJson (g : Origin) : Json :=
  .obj [("systems", .str g.systems), ("systemsModule", .str g.systemsModule),
    ("evidence", .str g.evidence), ("evidenceModule", .str g.evidenceModule),
    ("specificationModules", strs g.specificationModules), ("proofModules", strs g.proofModules)]

/-! ## The report as a document -/

def refJson (a : String × Digest) : Json := .obj [("name", .str a.1), ("digest", .str a.2)]

def optStr : Option String → Json
  | some s => .str s
  | none => .null

/-- The names a system gives a proposition: its requirement, its condition — the label
(`Spec.conditionLabel`: requirement and position) and the text —, the statement constant and the
assumption constants.

意味: 命題が属する要件と条件。条件は、要件の識別子と位置で決まる名前（`label`）で指し、文（`condition`）は
表示のためだけに持つ。 -/
structure PropositionText where
  requirement : String
  title : String
  label : String
  condition : String
  proposition : Spec.Proposition

/-- 意味: 要件体系の作成者の命題それぞれに、属する要件と条件を添えた一覧。 -/
def propositionTexts (s : Spec.System) : List PropositionText :=
  s.requirements.flatMap fun r => r.conditions.zipIdx.flatMap fun (c, k) =>
    c.propositions.map fun p => ⟨r.id, r.title, Spec.conditionLabel r.id k, c.text, p⟩

/-- 題名: 命題に添えられた要件と条件の名前は、その命題が実際に属する要件と条件のものである

**The label given with a proposition is that of the condition it belongs to**: the requirement is
one of the system, and the proposition is among those of the condition at the position the label
names. The label depends on no text for people.

**命題に添える条件の名前は、その命題が属する条件の名前（要件の識別子と位置）である。** 条件の文には
よらない。

変数:
* `s` — 要件体系。例: `mart.valid_orders` の要件体系
* `t` — 命題と、それに添えた要件・条件 -/
theorem propositionTexts_place (s : Spec.System) (t : PropositionText) (h : t ∈ propositionTexts s) :
    ∃ r ∈ s.requirements, ∃ c k, r.conditions[k]? = some c ∧ t.proposition ∈ c.propositions ∧
      t.requirement = r.id ∧ t.label = Spec.conditionLabel r.id k := by
  simp only [propositionTexts, List.mem_flatMap, List.mem_map, Prod.exists] at h
  obtain ⟨r, hr, c, k, hck, p, hp, rfl⟩ := h
  exact ⟨r, hr, c, k, by simpa using List.mem_zipIdx_iff_getElem?.1 hck, hp, rfl, rfl⟩

/-- 意味: 正常実行の命題が属する条件の名前（共通の要件の、ただ 1 つの条件）。 -/
def runConditionLabel : String := Spec.conditionLabel Spec.normalExecutionId 0

/-- The title of the common requirement in the report, whose fixed texts are English (the catalog
shows `Spec.commonRequirementTitle`). -/
def runTitle : String :=
  "normal execution: on every input that satisfies the stated assumptions, the pipeline runs successfully in the formal model"

def findText (s : Spec.System) (key : String × ObligationKind) : Option PropositionText :=
  (propositionTexts s).find? fun t => t.proposition.id == key.1 && t.proposition.kind == key.2

def namesLean (ns : List Lean.Name) : String :=
  "[" ++ ", ".intercalate (ns.map (·.toString)) ++ "]"

/-- The Lean term of a concrete goal, with `model` for the model of the run, or `program` where the pipeline has cases (a table that
keeps its content between runs) or scripts. `all` is the constant of the contracts
the project names, or `[]`.

意味: 具体的な証明目標の、Lean の項としての文字（モデルは `model` と書く。内容を持ち越すテーブルか、いくつもの文からなるノードが
あれば、場合をすべて含むパイプラインを `program` と書く。`all` は契約の定数の名前で、無ければ `[]`）。証拠が挙げる定理は、
この形で、`model` が今回の実行のモデルである型を持たなければならない。

例: `Flowtract.Verify.postGoal model [] Shop.amountsPositive []`。 -/
def GoalTerm.lean (plain : Bool) (all : String) (g : GoalTerm) : String :=
  let term (name : String) (args : List String) : String :=
    (if plain then "Flowtract.Verify." ++ name ++ " model " else "Flowtract.Verify.Program." ++ name ++ " program ") ++ " ".intercalate (all :: args)
  match g with
  | .post s as => term "postGoal" [s.toString, namesLean as]
  | .success s as => term "successGoal" [s.toString, namesLean as]
  | .run as => term "runGoal" [namesLean as]
  | .sat as => term "satGoal" [namesLean as]
  | .postRefutes s as c => term "postRefutes" [s.toString, namesLean as, c.toString]
  | .runRefutes as c => term "runRefutes" [namesLean as, c.toString]

/-- 意味: 目標を、場合分けの無い形式モデルで述べるか。どのノードも 1 つの問い合わせで作り直すときに限る。そうでなければ、場合をすべて含む
パイプラインで述べる。どちらの形でも、検査が確かめる命題は同じである（`Program.plain_program`、`Model.program_post` など）。 -/
def Input.plain (i : Input) : Bool := i.model.plain?.isSome

/-- 意味: 証明目標の中で、プロジェクトの契約を指す項。契約の定数の名前か、無ければ空の並び。 -/
def Input.contractsTerm (i : Input) : String := i.translation.constants.contracts.getD "[]"

def Input.goalLean (i : Input) (g : GoalTerm) : String := g.lean i.plain i.contractsTerm

/-- 意味: 正常実行の命題に明示された前提の定数の名前。共通の前提、続いて、すべての命題の前提のうち
共通の前提に無いもの（重複なし）。要件体系が名前で挙げた前提の全体である。 -/
def runStated (s : Spec.System) : List Lean.Name := s.commonAssumptions ++ s.runAssumptions

def theoremFactJson (f : TheoremFact) : Json :=
  .obj [("theorem", .str f.name.toString), ("present", .bool f.present), ("digest", .str f.digest),
    ("typeIsGoalOfThisRun", .str (match f.typeMatches with
      | .yes => "yes" | .no => "no" | .failed _ => "checkFailed")),
    ("kernelAccepted", .str (match f.replayed with
      | .yes => "yes" | .no => "no" | .failed _ => "checkFailed")),
    ("axioms", strs (f.axioms.map (·.toString))),
    ("axiomsAllowed", .bool f.clean)]

/-- 意味: 宣言されたテーブルの、値のモデルに残した列の名前（宣言の順）。反例のデータの行は、この列を
この順に持つ。 -/
def keptNames (t : Schema.Table) : List String := (modelColumns t).map (·.1.name)

/-- 意味: 宣言されたテーブルの、値のモデルに残した列の型の名前（宣言の順）。 -/
def keptTypes (t : Schema.Table) : List String := (modelColumns t).map (·.2.text)

/-- 意味: ノードの出力の列の名前（変換が導出したもの）。ノードが無ければ空。 -/
def nodeColumns (i : Input) (node : String) : List String :=
  match i.translation.goal.nodes.find? (·.name == node) with
  | some n => n.columns.map (·.1)
  | none => []

/-- 意味: 場合 `p` に実行する文のうち、`node` という名前のテーブルを作る文の、出力の列の名前と型の名前。いくつもの文からなるノードの、途中の
テーブルにも使える。無ければ空。 -/
def statementColumns (i : Input) (p : Case) (node : String) : List String × List String :=
  match (i.translation.goal.trees.nodes p).find? (·.name == node) with
  | some y => (y.stmt.output.map (·.1), y.stmt.output.map fun c =>
      match GoogleSql.Tree.sqlType c.2.type with | .ok t => t.text | .error _ => "")
  | none => ([], [])

/-- 意味: 反例の出力の行を示すときの、最終テーブルの列の名前。仕様が述べる名前を、位置の順に使う（命題は位置で列を
指し、人はその名前で命題を読む）。SQL の出力の列の名前との違いは、出力の列の項目が別に示す。述べる列が読み取れないか、
数が SQL と違えば、SQL から導出した名前を使う。 -/
def targetColumns (i : Input) : List String :=
  let sql := nodeColumns i i.translation.target
  match i.system.outputColumns i.consts with
  | some cs => if cs.length = sql.length then cs.map (·.name) else sql
  | none => sql

/-- 意味: モデルの最終成果物の出力の列の型の名前。 -/
def targetTypes (i : Input) : List String :=
  match i.translation.nodes.find? (·.name == i.translation.target) with
  | some n => n.columns.map (·.2.text)
  | none => []

/-- What a confirmed cause is and is not; written with every confirmed cause.

意味: 確認された原因が何であり、何でないかを述べた文。確認された原因に必ず添える。原因は、反例のデータが
述べ、カーネルが受理した定理がモデルについて示した内容の一部である。それは、形式モデルの上に在る原因の
1 つであり、唯一の原因ではない。 -/
def causeScope : String :=
  "This cause is part of what the Lean kernel confirmed: the data of the counterexample state it, and the accepted theorem proves for the model of this run that the stated error is possible at the stated place on the stated row; where the data claim the evaluation as written, that this evaluation has no result there and for this reason (Flowtract.Verify.Counterexample.CauseHolds and WrittenShows, parts of Flowtract.Verify.runRefutes). The values of the operands of the failing call and the table the row is from, where they are shown, follow from this (Flowtract.Verify.callOf_fact, Flowtract.Verify.sourceOf_fact). It is ONE cause that exists in the formal model, not the only one: other rows, other places and other nodes may make the run fail as well, and nothing is said about them."

/-- What is said when the data of a failing run state no cause. -/
def noCauseText : String :=
  "The data of this counterexample state no cause. Confirmed is that the formal model permits a run on the input that can meet an error of the stated kind; which node, which place in its query and which row is NOT part of what the kernel confirmed. To have it confirmed, state it in the data (the field `cause` of Flowtract.Verify.Counterexample)."

/-- What the realizability theorem says and does not say; written with every confirmed
counterexample.

意味: 反例の入力が、宣言されたすべての列を持つテーブルのモデルの上で実現できること（定理
`confirmed_counterexample_realizable`）と、
実際の環境については何も述べないことを述べた文。確認された反例に必ず添える。 -/
def realizabilityText : String :=
  "Realizable in the formal model (a theorem of the specification, Flowtract.Verify.confirmed_counterexample_realizable, not a check of this run): for the input printed here complete input tables of the formal model exist — every declared input table with every declared column, also the columns the value model leaves out — that conform to the declared schemas, whose view through the value model is exactly this input, and that satisfy the stated assumptions. This is a statement about the formal model only. Whether such data exist or can exist in a real environment is NOT confirmed: the cells of the columns outside the value model are abstract in the model (no value of their types is constructed), and every constraint of the real tables other than the declared columns, types and modes is a premise only where it is stated as an assumption in Lean."

/-- 意味: 確認された反例の実行を、変換の前の SQL の解析木の意味も許すことが、定理から言えるか。書かれた順で起こると述べた反例では言える
（`counterexample_run`、`counterexample_run_failed`）。 -/
def Counterexample.inSql (cx : Counterexample) : Bool := cx.reference == .written

/-- **What a confirmed counterexample says about the execution context.** The data state the day of the run where
it matters, and every answer of external processing the run uses; what they do not state was shown not to matter
(`Counterexample.Presents.shows`). The choices of the engine are in the proof only.

意味: 確認された反例が、実行時の文脈について述べること。実行日と外部の処理の答えは、結果に関わるものがデータにすべて書かれている。
エンジンの選択（行を見る順序など）は証明の中にだけあり、報告には示さない。 -/
def executionContextText : String :=
  "Execution context: the result shown depends on no day of the run and on no answer of external processing other than those listed with the data; this is part of what the kernel confirmed. The choices of the engine that lead to it (the order in which rows are seen, the rows computed before a condition drops them) are choices the formal model permits; they are in the proof and are not printed here."

/-- The setting of a node is known by its warning (`Adapter.Dbt.expiry_carried`, `Adapter.Dataform.expiry_carried`), a declared table by its declaration, and an
expiration that a statement of an operation sets by the translation (`Translate.assembled_fading`).

意味: 閉包が読むか作るテーブルのうち、行が期限で消えうるものの名前。入力テーブル、期限つきで宣言されていて閉包の文が作るテーブル、期限の設定を持つノード、
操作の文が期限を設定したテーブルの順。行を保存しないビューは含まない。 -/
def expiringTables (i : Input) : List String :=
  let nodes := i.translation.nodes
  let made := nodes.flatMap fun n => n.name :: (n.source.others n.name).map (·.1)
  let set := (i.translation.warnings.filter (·.confirm == Adapter.partitionExpiryPremise)).map (·.node)
  (((i.model.inputs ++ i.declared.filter fun t => made.contains t.table).filter (·.expires.loses)).map (·.table) ++
    (nodes.filter fun n => set.contains n.name && n.kind != Adapter.kindName .view).map (·.name) ++ i.translation.fading).eraseDups

/-- 意味: 行が期限で消えるテーブルがあるとき、反例の実行時の文脈に加える文の前半。後に、テーブルの名前が続く。 -/
def expiredRowsText : String :=
  " Rows that an expiration removes: in this run, the rows that can have reached their expiration may be gone separately at every place that reads the table, also at two places of one statement; which rows are gone at which place is part of the proof and is not printed here. A row that is gone for one statement can be there again for a later one; once BigQuery has deleted a row, a later statement that reads the present table does not find it again, unless a statement writes it. This report does not show whether the counterexample rests on that; its evidence in Lean does. Whether one query of BigQuery can show such a difference within itself is not confirmed. The tables with an expiration are: "

/-- 意味: この反例の、実行時の文脈の文。行が期限で消えるテーブルがあれば、消え方と、そのテーブルを加える。 -/
def Input.contextText (i : Input) : String :=
  executionContextText ++ (if (expiringTables i).isEmpty then "" else expiredRowsText ++ ", ".intercalate (expiringTables i) ++ ".")

/-- **The columns in which the input of a candidate has a value the declared table cannot hold** (table,
column): a value of another type, a NULL where the declaration says REQUIRED, a NULL array or an array with a NULL
element. A candidate with one is never confirmed (`InputRow`, part of `Counterexample.Presents`); for a confirmed
counterexample this list is empty. Computed for the report, to name the columns to the author.

意味: 候補の入力に、宣言されたテーブルが持ちえない値がある列（テーブルと列の名前）。型の違う値、REQUIRED の場所の NULL、NULL の配列、
NULL の要素を持つ配列。それを持つ候補が反例として確認されることは無い（`InputRow`）。確認されなかった候補の作成者に列を示すために
計算する。 -/
def unfitColumns (P : Program) (cx : Counterexample) : List (String × String) :=
  let m := cx.model P
  cx.inputs.flatMap fun x =>
    match m.inputs.find? (·.table == x.1) with
    | none => []
    | some t =>
      (modelColumns t).zipIdx.filterMap fun (c, p) =>
        if x.2.any fun r => match r[p]? with
          | some v => !(columnHonoured c.1 v && decide (Row.Stored [v] [c.2]))
          | none => true
        then some (x.1, c.1.name) else none

def unfitText : String :=
  "The input of the candidate has a value that the declared table cannot hold: a value of another type, a NULL where the declaration says REQUIRED, a NULL array, an array with a NULL element, or a FLOAT64 -0.0 (a table stores 0.0). Such an input is never confirmed as a counterexample (Flowtract.Verify.InputRow). The proof goals do not speak about such an input either. If the real table can hold it, the declared schema is wrong and has to be corrected; an array column of BigQuery never holds NULL and has no NULL element."

/-- 意味: 実行の前に読めるテーブルの宣言。外部の入力テーブルと、内容を持ち越すテーブルの期待するスキーマ。 -/
def Input.before (i : Input) (table : String) : Option Schema.Table := (i.model.inputs ++ i.model.states).find? (·.table == table)

/-- 意味: 場合 `p` のモデルの中のテーブル（実行の前に読めるテーブル、または実行する文の結果）の、値のモデルでの列の名前と
型の名前。どちらでもなければ空。報告で、行の値（NULL を含む）に型を添えるために使う。 -/
def tableColumnsOf (i : Input) (p : Case) (table : String) : List String × List String :=
  match i.before table with
  | some t => (keptNames t, keptTypes t)
  | none => statementColumns i p table

/-- 意味: MERGE のソースの列（解析器の答えの、結合の右側の列）。`GoogleSql.Tree.actScan` の作る走査から読む。 -/
def mergeSource : GoogleSql.Tree.Scan → Option (List GoogleSql.Tree.Col)
  | .project _ _ q => mergeSource q
  | .join _ "FULL" _ r _ _ => some r.head.all.dropLast
  | _ => none

/-- **A failing MERGE, as a person knows it.**

意味: 失敗した MERGE について、報告に示すもの。
* `table` — MERGE が書くテーブル。
* `columns`、`source` — テーブルの列とソースの列の、名前と型の名前。
* `clash` — 失敗を示す行。求められなければ「なし」。 -/
structure FailingMerge where
  table : String
  columns : List String × List String
  source : List String × List String
  clash : Option MergeClash

/-- 意味: 反例の述べる原因が、複数の行が対応する MERGE の失敗なら、その内容。 -/
def failingMerge (i : Input) (cx : Counterexample) : Option FailingMerge :=
  cx.cause.bind fun c =>
    let m := cx.model i.model
    if !cx.failsInMerge m c then none else
    let table := (i.translation.trees.findSome? fun s => (s.2.sequences s.1).findSome? fun xs => (xs.find? (·.name == c.node)).map fun x => Translate.copiedFrom (Translate.writtenTable s.1 xs x)).getD c.node
    let clash := cx.mergeClash m c
    let old := statementColumns i cx.case (c.node ++ "#old")
    let src := (((i.translation.goal.trees.nodes cx.case).find? (·.name == c.node ++ "#acts")).bind (mergeSource ·.stmt.scan)).getD []
    let width := clash.elim 0 fun k => (k.partners.head?.map (·.length)).getD 0
    some { table, clash, columns := (old.1.dropLast, old.2.dropLast)
           source := if src.length == width then (src.map (·.name), src.map fun c => match GoogleSql.Tree.sqlType c.type with | .ok t => t.text | .error _ => "") else ([], []) }

/-- 意味: `failingMerge` の、ON が比べる列の値。テーブルの列、ソースの列、値。 -/
def FailingMerge.keys (f : FailingMerge) : List (String × String × GoogleSql.Core.Value) :=
  (f.clash.elim [] (·.equal)).map fun x => ((f.columns.1[x.1]?).getD s!"column {x.1}", (f.source.1[x.2.1]?).getD s!"column {x.2.1}", x.2.2)

/-- 意味: 失敗した MERGE の文書。 -/
def FailingMerge.json (f : FailingMerge) : Json :=
  .obj [("table", .str f.table), ("confirmedByKernel", .bool false),
    ("certain", (f.clash.map (.bool ·.certain)).getD .null),
    ("keys", .arr (f.keys.map fun x => .obj [("column", .str x.1), ("sourceColumn", .str x.2.1), ("value", valueJson x.2.2)])),
    ("columns", strs f.columns.1), ("columnTypes", strs f.columns.2),
    ("row", (f.clash.map fun k => .arr (k.row.map valueJson)).getD .null),
    ("sourceColumns", strs f.source.1), ("sourceColumnTypes", strs f.source.2),
    ("sourceRows", (f.clash.map (rowsJson ·.partners)).getD .null),
    ("text", .str (mergeRowsText f.clash.isSome))]

/-- **The stated cause of a failing run as a document.** `confirmed` says whether the
candidate was confirmed: only then is the cause a confirmed fact.

意味: 失敗する実行について述べられた原因の文書。`confirmed` は、候補が確認されたかどうか。確認された
ときに限り、原因は確認された事実である。 -/
def causeJson (i : Input) (confirmed : Bool) (cx : Counterexample) (c : GoogleSql.Core.NodeCause) : Json :=
  let source := cx.sourceOf (cx.model i.model) c
  let t := (source.map (tableColumnsOf i cx.case)).getD ([], [])
  .obj ([("confirmedByKernel", .bool confirmed)] ++
    causeMembers (cx.model i.model) (fun n => (tableColumnsOf i cx.case n).1) (statementColumns i cx.case c.node).1 ((failingMerge i cx).map (·.table)) cx c ++
    [("merge", ((failingMerge i cx).map (·.json)).getD .null)] ++
    -- the table the row is a row of (`sourceOf_fact`), and its columns
    [("sourceTable", optStr source), ("rowColumns", strs t.1), ("rowColumnTypes", strs t.2)] ++
    [("text", .str (if confirmed then causeScope
      else "Stated by the author of the candidate. The candidate was NOT confirmed, so this cause is not a confirmed fact.")), ("namesText", .str namesScope)])

/-- 意味: 反例の実行で、スクリプトの条件の付いた文が実行されたかについての説明。`none` は、分からなかったとき。 -/
def branchesText (known : Bool) : String :=
  (if known then "Which statements the run of this counterexample took. Computed by Flowtract from the data, for the run in which the engine makes no choice of its own and which ends as shown; the Lean kernel did not confirm it. "
    else "Which statements the run of this counterexample took is not known: the run in which the engine makes no choice of its own does not end as shown. ") ++
    Translate.conditionsText

/-- 意味: 条件のテーブル `flag` で文を行うかどうかを決める、パイプラインのノードの名前。反例の場合の、ノードの文から求める。 -/
def branchNode (i : Input) (cx : Counterexample) (flag : String) : Option String :=
  (i.model.nodes.find? fun x => (gateFlags (x.2.closure x.1 (cx.case x.1))).contains flag).map (·.1)

/-- 意味: 条件 1 つについて、反例の実行でどうなったかを述べる言葉。 -/
def branchLine (i : Input) (cx : Counterexample) (x : String × Option Bool) : String :=
  (match branchNode i cx x.1 with
    | some n => n ++ ": "
    | none => "") ++ match Translate.scriptCondition? x.1, x.2 with
    | some c, some b => Translate.conditionName x.1 ++ (if b then " was taken: its statements were run" else " was not taken: its statements were not run") ++
        match c.other, b with
        | false, true => " (the condition was TRUE)"
        | false, false => " (the condition was FALSE or NULL, or an enclosing branch was not taken)"
        | true, true => " (the condition was FALSE or NULL)"
        | true, false => " (the condition was TRUE, or an enclosing branch was not taken)"
    | none, some b => Translate.conditionName x.1 ++ (if b then " was TRUE: its statements were run" else " was not TRUE: its statements were not run")
    | _, none => Translate.conditionName x.1 ++ " was not reached: the run failed before it"

/-- 意味: 反例の実行で、スクリプトの条件の付いた文が実行されたかを述べる項目。条件の付いた文が無ければ、項目も無い。 -/
def branchFields (i : Input) (cx : Counterexample) : List (String × Json) :=
  let m := cx.model i.model
  if (gateFlags m.nodes).isEmpty then [] else
    let known := cx.branches m
    [("branches", .obj [("confirmedByKernel", .bool false),
      ("conditions", match known with
        | none => .null
        | some l => .arr (l.map fun x => .obj [("node", optStr (branchNode i cx x.1)),
            ("condition", ((Translate.scriptCondition? x.1).map fun c => nat c.number).getD .null),
            ("otherSide", ((Translate.scriptCondition? x.1).map fun c => .bool c.other).getD .null),
            ("taken", (x.2.map .bool).getD .null), ("text", .str (branchLine i cx x))])),
      ("text", .str (branchesText known.isSome))])]

/-- 意味: 文の報告での、反例の実行で実行された文の行。 -/
def branchLines (i : Input) (cx : Counterexample) : List String :=
  let m := cx.model i.model
  if (gateFlags m.nodes).isEmpty then [] else
    match cx.branches m with
    | none => ["        " ++ branchesText false]
    | some l => ["        " ++ branchesText true] ++ l.map fun x => "          " ++ branchLine i cx x

def builtinValueLine (x : GoogleSql.Core.BuiltinValue) : String :=
  (match x.node with
    | some n => "in node " ++ n ++ ": "
    | none => "") ++ x.fn.entry.text ++ "(" ++ ", ".intercalate (x.args.map valueText) ++ ") = " ++
    match x.result with
    | .ok v => valueText v
    | .error e => "failure: " ++ errorText e

def builtinValueJson (x : GoogleSql.Core.BuiltinValue) : Json :=
  .obj [("function", .str x.fn.entry.text), ("arguments", .arr (x.args.map valueJson)), ("node", optStr x.node), ("text", .str (builtinValueLine x))]

/-- 意味: 反例が仮定した、外部の処理の答え 1 つの文書。答えが失敗なら `failure`。 -/
def answerJson (x : ExternalAnswer) : Json :=
  .obj [("node", .str x.node), ("path", .arr (x.place.map nat)), ("callee", (calleeSyn x.callee).json),
    ("constants", .arr (x.consts.map valueJson)), ("input", rowsJson x.rows),
    ("answer", match x.answer with
      | some t => .obj [("kind", .str "rows"), ("rows", rowsJson t)]
      | none => .obj [("kind", .str "failure")])]

/-- What the data say about the place where conditions are evaluated, in words.

意味: 反例の実行が、条件を早く評価することに頼るかどうかを述べた文。頼る場合は、実際の BigQuery で起こるとは限らない理由になる。 -/
def referenceText : Reference → String
  | .written => "The same is shown by the run that evaluates every condition where the analyzed query has it, and nothing earlier than there. The order is that of the analyzed query, which is not always the order of the text: the select list of a SELECT with HAVING, QUALIFY or LIMIT is computed before that condition, so also for a group or row the condition drops (with HAVING, except the window functions of the list and what is computed from their values, which come after it; aggregates in the arguments of such a function still come before it). An expression in the select list of an outer query is computed after the conditions of the subquery it reads and after the WHERE of that outer query. That the run computes the select list for a group or row such a condition drops does not say that BigQuery does: the documentation gives no guarantee either way. In the few statements tried on BigQuery, a division by zero in the select list failed for a row that QUALIFY or ORDER BY … LIMIT drops, and did not fail for a group that HAVING drops. The run also computes what nothing reads: the columns of a subquery or of a WITH query that the query around it does not use, and the expressions of an ORDER BY whose order has no effect (in a subquery without LIMIT, or in the query of an INSERT). An error there leaves this run without a result, too, and this does not say that BigQuery fails: the documentation gives no guarantee either way, and in the few statements of this kind tried on BigQuery none failed. For an error, the claim means: that run has no result, and the error shown is a reason of it."
  | .early => "The run may rest on the rule of the formal model that BigQuery may evaluate a condition or an expression earlier than the query has it, for example an expression on a row that a condition drops, a sum of a part of the rows in an order of adding that the engine chooses (a partial sum can overflow although the whole sum does not), a subquery or an external call inside an IF, CASE, AND or OR that does not need it, or an argument that the body of a called function does not use. The data do not claim that the evaluation in the written order shows the same; where a subquery or an external call inside an expression fails in the run, such a claim is not accepted. The documentation of BigQuery does not exclude such an evaluation; whether it happens for this SQL is not known."

/-- 意味: 条件の評価の位置についての主張の、機械可読の名前。 -/
def referenceCode : Reference → String
  | .written => "asWritten"
  | .early => "earlyEvaluation"

/-- 意味: 反例が、書かれた順の評価でも起こるか（`Counterexample.writtenOrder`）。MERGE の失敗は、示した行について失敗が確かなら、早い評価に頼らない。公式の文書から決まらないときと、行を示せないときは、分からない。 -/
def orderOf (i : Input) (cx : Counterexample) : Option Bool :=
  match failingMerge i cx with
  | some f => if f.clash.any (·.certain) then some true else none
  | none => cx.writtenOrder (cx.model i.model)

/-- 意味: `orderOf` の答えの、機械可読の名前。 -/
def orderCode : Option Bool → String
  | some true => "alsoAsWritten"
  | some false => "earlyOnly"
  | none => "undetermined"

/-- 意味: 反例の評価の順序について、計算したことを述べる項目。カーネルが確認したことではないと示す。データが書かれた順の評価を主張しているか、MERGE の失敗であれば、無い（別の文が述べる）。 -/
def orderFields (i : Input) (cx : Counterexample) : List (String × Json) :=
  if cx.reference == .written || (failingMerge i cx).isSome then [] else
    [("writtenOrder", .obj [("code", .str (orderCode (orderOf i cx))), ("confirmedByKernel", .bool false), ("text", .str (orderText (cx.shown.fails) (orderOf i cx)))])]

/-- 意味: 反例の場合について述べる文。 -/
def caseScope : String :=
  "The counterexample is a run of this case. A table that keeps its content between runs is present before the run exactly if the data list its rows (an empty table is present; a table that is not listed does not exist yet). The rows listed for it are its content BEFORE the run. A full refresh is asked for only where the project permits one."

/-- What is said beside the rows a run brought and took away. -/
def changeText : String :=
  "What the run did to the rows of the final table, computed by Flowtract from its content before and after the run. For a confirmed counterexample it is proved (Flowtract.Verify.Program.postRefutes_change) that the content before is the rows that stayed and the rows that are gone, and the content after the rows that stayed and the rows that appeared, each with its number of repetitions. Rows are the same when all their values are the same: a row that the run deleted and wrote again with the same values, as a full refresh does, counts as one that stayed, and a row in which a value was changed counts as one row that is gone and one that appeared. Which rows violate the requirement is not determined: the statement is about the whole table."

/-- 意味: 反例の実行が最終テーブルの行に何をしたかの文書。残った行は数だけを書く。テーブルが前に無かったか、実行が失敗するなら `null`。 -/
def changeJson (i : Input) (cx : Counterexample) : Json :=
  match cx.change i.model with
  | some c => .obj [("keptRows", nat c.kept.length), ("added", rowsJson c.added), ("removed", rowsJson c.removed), ("text", .str changeText)]
  | none => .null

/-- 意味: 反例の失敗が、Flowtract がスクリプトから計算したことの確認（`isGuess`）の失敗であるか。`some true` は、述べた原因がそれであること、`some false` は、データが原因を
述べておらず、モデルにそうしたノードがあるので、そうかもしれないこと。値なしは、そうでないこと。 -/
def Counterexample.ownCheck (cx : Counterexample) (m : Model) : Option Bool := match cx.shown, cx.reference, cx.cause with
  | .failure _, .early, some c => if GoogleSql.Core.isGuess c.node then some true else none
  | .failure _, .early, none => if m.nodes.any (GoogleSql.Core.isGuess ·.1) then some false else none
  | _, _, _ => none

/-- 意味: 解析木の意味について述べる文。成功した結果、エラー、宣言されたキーが破られること、早い評価に依るもの、MERGE の失敗を分ける。 -/
def inSqlText (i : Input) (cx : Counterexample) : String := match cx.reference, cx.shown with
  | .written, .success _ => inSqlSuccess
  | .written, .failure _ => if cx.cause.any (GoogleSql.Tree.isKeyed ·.node) then inSqlKey else inSqlFailure
  | .early, _ => if (failingMerge i cx).isSome then mergeSqlText else inSqlEarly

/-- 意味: 反例の失敗が、宣言されたキーの確認（`GoogleSql.Tree.isKeyed`）の失敗であるか。`some true` は、述べた原因がそれであること、`some false` は、データが原因を述べておらず、モデルにそうした
ノードがあるので、そうかもしれないこと。値なしは、そうでないこと。 -/
def Counterexample.keyCheck (cx : Counterexample) (m : Model) : Option Bool := match cx.shown, cx.cause with
  | .failure _, some c => if GoogleSql.Tree.isKeyed c.node then some true else none
  | .failure _, none => if m.nodes.any (GoogleSql.Tree.isKeyed ·.1) then some false else none
  | _, _ => none

/-- **The data of a counterexample as a document**: per declared input table the names of
the columns of the value model and the rows; the days of the run and the answers of external processing it assumes;
the presented outcome (the output table with the column names of the target, or the error with its place, if stated);
the note of the author, marked as not checked.

意味: 反例のデータの文書。宣言された入力テーブルごとの、値のモデルの列の名前と行。仮定した実行日と、外部の処理の答え。提示された結果
（対象の列の名前つきの出力のテーブル、またはエラーと、述べていればその場所）。作成者の覚え書き（Flowtract が
確かめていないことを明記する）。 -/
def counterexampleDataJson (i : Input) (confirmed : Bool) (cx : Counterexample) : Json :=
  .obj <| [("case", if i.model.states.isEmpty then .null else .obj
      [("tablesThatKeepTheirContent", .arr (i.model.states.map fun t =>
        .obj [("table", .str t.table), ("beforeTheRun", .str (if (cx.case t.table).present then "present" else "absent")),
          ("fullRefresh", .bool (cx.case t.table).refresh)])),
       ("text", .str caseScope)]),
    ("inputs", .arr (cx.inputs.map fun x =>
      .obj [("table", .str x.1),
        ("columns", strs (((i.before x.1).map keptNames).getD [])),
        ("columnTypes", strs (((i.before x.1).map keptTypes).getD [])),
        ("rows", rowsJson x.2)])),
    ("days", .arr (cx.days.map fun d => .obj [("node", .str d.1), ("day", .str (dateText d.2))])),
    ("times", .arr (cx.times.map fun d => .obj [("node", .str d.1), ("time", .str (timestampText d.2))])),
    ("assumedFunctionValues", .obj [("values", .arr (cx.builtins.map builtinValueJson)),
      ("text", if cx.builtins.isEmpty then .null else .str assumedValuesText)]),
    ("assumedAnswers", .obj [("answers", .arr (cx.answers.map answerJson)),
      ("text", if cx.answers.isEmpty then .null else .str assumedAnswersText)]),
    ("outcome", match cx.shown with
      | .success t => .obj [("kind", .str "success"), ("table", .str i.translation.target),
          ("columns", strs (targetColumns i)), ("columnTypes", strs (targetTypes i)),
          ("rows", rowsJson t), ("change", changeJson i cx)]
      | .failure e => .obj [("kind", .str "failure"),
          ("text", .str (if cx.keyCheck (cx.model i.model) == some true then brokenKeyText else failureText)),
          ("error", if cx.keyCheck (cx.model i.model) == some true then .obj [("code", .str brokenKeyCode), ("text", .str brokenKeyText)]
            else errorJson (failingMerge i cx).isSome e),
          ("cause", match cx.cause with
            | some c => causeJson i confirmed cx c
            | none => .null),
          ("causeText", match cx.cause with
            | some _ => .null
            | none => .str noCauseText),
          ("ownCheck", match cx.ownCheck (cx.model i.model) with
            | some b => .obj [("certain", .bool b), ("text", .str (ownCheckText b))]
            | none => .null),
          ("keyCheck", match cx.keyCheck (cx.model i.model) with
            | some b => .obj [("certain", .bool b), ("text", .str (keyCheckText b))]
            | none => .null)]),
    ("evaluation", .obj ([("reference", .str (referenceCode cx.reference)), ("confirmedByKernel", .bool (confirmed && (failingMerge i cx).isNone)),
      ("text", .str (match failingMerge i cx with
        | some f => mergeEvaluationText (f.clash.map (·.certain))
        | none => referenceText cx.reference))] ++ orderFields i cx)),
    ("authorNote", .obj [("text", .str cx.note),
      ("checkedByFlowtract", .bool false)])] ++ branchFields i cx

/-- What the fact table says is wrong with a counterexample candidate, in words; empty when
the counterexample is confirmed. A candidate with a problem is **not** a counterexample,
and nothing follows from it about the requirement.

意味: 反例の候補について、事実の表が述べている不都合を言葉にしたもの。反例が確認されていれば空。
不都合のある候補は反例ではなく、要件については何も言えない。 -/
def candidateProblems (i : Input) (en : Entry) : List String :=
  match en.evidence.counterexample, en.fact with
  | none, _ => []
  | some _, none => ["nothing could be asked about the candidate: the requirement system has no such proposition"]
  | some c, some f =>
    let name := "`" ++ f.proof.name.toString ++ "`"
    (if f.counterexample.isSome then [] else
      -- the reason the reader gives, where it gives one; else what it can be
      [if f.unread.isEmpty then "the data constant `" ++ c.toString ++ "` is not in the compiled project, is not of type Flowtract.Verify.Counterexample, or is not written as a literal (tables, rows, answers and values written out)"
        else "the data of the counterexample could not be read: " ++ f.unread]) ++
    (match f.counterexample.map (unfitColumns i.model) with
      | some (x :: xs) => [unfitText ++ " Columns: " ++
          ", ".intercalate ((x :: xs).map fun y => y.1 ++ "." ++ y.2)]
      | _ => []) ++
    (if !f.proof.present then ["the theorem " ++ name ++ " is not in the compiled project"] else
      (match f.proof.replayed with
        | .yes => []
        | .no => ["the theorem " ++ name ++ " was not accepted by the Lean kernel in the second check"]
        | .failed d => ["the theorem " ++ name ++ ": the check gave no answer (" ++ d ++ ")"]) ++
      (match f.proof.replayed, f.proof.typeMatches, f.counterexample with
        | .yes, .no, some _ => ["the theorem " ++ name ++ " does not prove the refutation of this run: " ++ i.goalLean f.proof.goal ++ ", with `model` the model of the compiled artifacts given in this run. It may be about another model (for example the implementation before a change), another statement, other assumptions (the input must satisfy every assumption stated for the proposition), other contracts or other data"]
        | .yes, .failed d, _ => ["the theorem " ++ name ++ ": the comparison of its type with the refutation of this run gave no answer (" ++ d ++ ")"]
        | _, _, _ => []) ++
      (if f.proof.clean then [] else
        ["the theorem " ++ name ++ " depends on axioms that are not allowed: " ++
          ", ".intercalate ((f.proof.axioms.filter fun a => !allowedAxioms.contains a).map (·.toString))]))

/-- 意味: 証拠の、前提の両立の証明が示した、入力テーブルの行の有無。両立の証明が受理されていないとき、入力テーブルが無いとき、反例の
証拠のときは「なし」。 -/
def witnessShown (i : Input) (en : Entry) : Option WitnessRows :=
  match en.evidence.counterexample, en.fact, en.expected with
  | none, some f, some x => if f.witness.accepted x.witness && f.witness.clean && !i.model.inputs.isEmpty then some f.witnessRows else none
  | _, _, _ => none

def entryJson (i : Input) (en : Entry) : Json :=
  .obj ([("proposition", .str en.evidence.proposition), ("kind", .str (kindName en.evidence.kind)),
    ("proof", .str en.evidence.proof.toString),
    ("used", strs (en.evidence.used.map (·.toString))),
    ("witness", .str en.evidence.witness.toString),
    ("role", .str (if en.evidence.counterexample.isSome then "counterexampleCandidate" else "proof")),
    ("accepted", if en.evidence.counterexample.isSome then .null else .bool (en.proofAccepted && en.proofClean)),
    ("facts", match en.fact with
      | none => .null
      | some f => .obj [("proof", theoremFactJson f.proof), ("witness", theoremFactJson f.witness),
          ("usedWitness", match f.usedWitness with
            | some w => theoremFactJson w
            | none => .null)]),
    ("witnessRows", match witnessShown i en with
      | some k => .obj [("code", .str (witnessRowsName k)), ("text", .str (witnessRowsText k))]
      | none => .null)] ++
    match en.evidence.counterexample with
    | none => []
    | some c =>
      [("counterexample", .obj [("data", .str c.toString), ("theorem", .str en.evidence.proof.toString),
        ("refutation", optStr (en.expected.map fun x => i.goalLean x.proof)),
        ("confirmed", .bool en.refutes),
        ("problems", strs (if en.refutes then [] else candidateProblems i en)),
        ("unfitColumns", .arr (((en.fact.bind (·.counterexample)).map fun cx =>
          (unfitColumns i.model cx).map fun x =>
            .obj [("table", .str x.1), ("column", .str x.2)]).getD [])),
        ("meaning", .str (if en.refutes then counterexampleScope
          else "This candidate was not confirmed. It is not a counterexample, and nothing follows from it about the requirement or the SQL.")),
        ("content", match en.fact.bind (·.counterexample) with
          | some cx => counterexampleDataJson i en.refutes cx
          | none => .null)])])

/-- 意味: 確認された反例の報告に書く、期待される性質と、要件を満たさない理由の文（文の報告と JSON の
報告で同じ文を使う）。 -/
def expectedRun : String := "no run of the formal model on an admissible input, with any answers the contracts permit, can meet an error"
def expectedPost : String := "the table of every successful run on an admissible input satisfies the statement"

/-- 意味: 名前 `n` の要件の文か前提を、人に示す書き方。作成者の題名があれば、題名に続けて、括弧の中に名前。無ければ、名前だけ。 -/
def titled (i : Input) (n : String) : String := match i.aids.titles.lookup n with
  | some t => t ++ " (" ++ n ++ ")"
  | none => n

/-- 意味: 要件の文か前提の一覧を、題名つきで並べた文。 -/
def titledText (i : Input) (ns : List Lean.Name) : String :=
  if ns.isEmpty then "(none)" else "; ".intercalate (ns.map fun n => titled i n.toString)
def reasonRun : String := "on the input below the formal model permits a run that can meet a run-time error"
def reasonPost : String := "on the input below the formal model permits a successful run whose table does not satisfy the statement"

/-- 意味: 確認された反例が、Flowtract の読み取りの確認の失敗だと、述べた原因から分かるか。 -/
def Entry.ownCheck (i : Input) (en : Entry) : Bool :=
  (en.fact.bind (·.counterexample)).any fun cx => cx.ownCheck (cx.model i.model) == some true

/-- 意味: 正常実行への反例 1 件の理由の文。 -/
def runReason (i : Input) (en : Entry) : String :=
  if en.ownCheck i then reasonOwnCheck
  else if (en.fact.bind (·.counterexample)).any fun cx => cx.keyCheck (cx.model i.model) == some true then reasonKeyCheck
  else reasonRun

/-- 意味: 名前 `n` の要件の文が内容を引くテーブルの名前のうちに、定義から読めなかったものがあるか。 -/
def openNames (i : Input) (n : String) : Bool := i.consts.any fun c => c.name.toString == n && c.tablesOpen

/-- 意味: 内容を引くテーブルの名前を、すべては読めなかった要件の文に添える文。 -/
def openNamesText : String :=
  "The statement looks up a table under a name that Flowtract could not read from the definition, so it was not checked that the name is one of an input. Under a name that is no input, a condition says nothing about the pipeline, and a counterexample to it can come from the name alone. Write one lookup per table, with the name as a text or texts joined with ++ (not a name taken from a list, a field or an interpolated text)."

/-- 意味: 名前 `n` の要件の文が内容を引くのに、SQL のどの文も読まない、宣言されたテーブル。 -/
def unreadNames (i : Input) (n : String) : List String :=
  (i.unread.map (·.table)).filter fun t => i.consts.any fun c => c.name.toString == n && c.tables.contains t

/-- 意味: 読まれないテーブルを引く要件の文に添える文。 -/
def unreadNamesText (ts : List String) : String :=
  ", ".intercalate ts ++ ": declared, but no statement of the dependency closure reads it. Is a join missing in the SQL? The requirement can be proved only if it holds whatever rows this table has; a counterexample lists its rows."

/-- 意味: 文 `n` に添える、`unreadNamesText` の文。無ければ値なし。 -/
def unreadNote (i : Input) (n : Option String) : Option String :=
  let ts := n.elim [] (unreadNames i)
  if ts.isEmpty then none else some (unreadNamesText ts)

/-- 意味: 要件の文が、SQL の読まないテーブルを引く命題ごとの、`unreadNamesText` の文。`check` が添える。 -/
def unreadNotes (i : Input) : List String :=
  i.system.propositions.filterMap fun p => (unreadNote i (some p.statement.toString)).map ("table not read, " ++ p.id ++ ": " ++ ·)

/-- 意味: 要件の文が、複数の読み取りがある入力を、テーブルの名前だけで引く命題ごとの、そのことを述べる文。`instruct` が添える。 -/
def plainNotes (i : Input) : List String :=
  let several := i.translation.readings.filter fun x => x.apart && x.several
  i.system.propositions.filterMap fun p =>
    let used := several.filter fun x => i.consts.any fun c => c.name == p.statement && c.tables.contains x.table
    if used.isEmpty then none else
      some (p.id ++ " looks up " ++ "; ".intercalate (used.map fun x => x.table ++ ", which has several readings (" ++ ", ".intercalate x.names ++ ")") ++
        ": it can be proved only if it holds whichever reading is meant. If one reading is meant, write its name in the statement.")

/-- 意味: 名前 `n` で書いた入力の内容が、どの文が読んだものか。文ごとに読み取りの名前を分けた入力についてだけ、値がある。`c` は、反例の場合。その場合に、その名前で読む文が無ければ、そう述べる。 -/
def readBy (i : Input) (c : Case) (n : String) : Option String :=
  let branch (m : String) : Nat := match i.model.nodes.lookup m with
    | some (.update u) => if (c m).refresh && u.refresh.isSome then 2 else if (c m).present then 1 else 0
    | _ => 0
  (i.translation.readings.filter (·.apart)).findSome? fun x =>
    if x.table = n && x.several then
      let happen := ((i.model.amongAt c).lookup n).getD x.names |>.filter fun r => (x.statement branch r).isSome
      some (if happen.isEmpty then "the plain name; no statement of this case reads the table, so a requirement with this name has to hold for any rows that fit the declaration"
        else "the plain name; its rows are those of a reading whose statement this run carries out (a statement in a branch that is not taken is none; if none of them is carried out, the rows of any of the readings). The readings of this case: " ++ ", ".intercalate happen)
    else if x.names.contains n then some ((x.statement branch n).getD "no statement of this case reads the table under this name, so its rows have no influence on the run") else none

/-- 意味: 前提の行に書くテーブル。入力のスキーマの前提は、その入力だけを書く。複数の文が読む入力では、名前の定めがほかのテーブルにもよるが、確認することではない。 -/
def askedTables (a : AssumptionRow) : List String := if a.origin = some .inputSchema then a.declared.take 1 else a.declared

/-- **A confirmed counterexample in the report**: what is violated (requirement, condition,
formal proposition), the final table and the tables upstream, the concrete input, the
premises that hold on it, the expected property, the actual result in the formal model,
the reason, and that it is a counterexample in the formal model.

意味: 報告の中の、確認された反例 1 件。何に反するか（要件、条件、形式命題）、最終成果物のテーブルと
上流のテーブル、具体的な入力データ、その入力で成り立つ前提、期待される性質、形式モデルでの実際の結果
（または実行時エラー）、要件を満たさない理由、形式モデルの上で確認した反例であること。機械的に確認した
事実（`confirmed`）と、作成者の覚え書き（`authorNote`）を分けて書く。 -/
def confirmedJson (i : Input) (row : ObligationRow) (en : Entry) : Json :=
  let t := findText i.system row.key
  let run := isRunKey row.key
  .obj [("proposition", .str row.key.1), ("kind", .str (kindName row.key.2)),
    ("violates", .str (if run || row.key.2 == .success then "normalExecution" else "businessRequirement")),
    ("requirement", if run then .str Spec.normalExecutionId else optStr (t.map (·.requirement))),
    ("requirementTitle", if run then .str runTitle else optStr (t.map (·.title))),
    ("conditionLabel", if run then .str runConditionLabel else optStr (t.map (·.label))),
    ("condition", if run then .str runScope else optStr (t.map (·.condition))),
    ("statement", if run then .null else optStr (t.map (·.proposition.statement.toString))),
    ("tableNames", if (t.map (·.proposition.statement.toString)).any (openNames i) then .str openNamesText else .null),
    ("unreadTables", optStr (unreadNote i (t.map (·.proposition.statement.toString)))),
    ("inputsReadBy", .arr (i.model.inputs.filterMap fun x => ((en.fact.bind (·.counterexample)).bind fun cx => readBy i cx.case x.table).map fun y => .obj [("name", .str x.table), ("statement", .str y)])),
    ("refutedGoal", optStr (en.expected.map fun x => match x.proof with
      | .postRefutes s as _ => i.goalLean (.post s as)
      | .runRefutes as _ => i.goalLean (.run as)
      | g => i.goalLean g)),
    ("target", .str i.translation.target),
    ("upstream", .obj [("inputTables", strs (i.model.inputs.map (·.table))),
      ("closure", strs (i.translation.nodes.map (·.name)))]),
    ("premisesThatHold", .obj
      [("declaredSchemas", strs (i.model.inputs.map (·.table))),
       ("statedAssumptions", strs (row.assumptions.filterMap fun a =>
          if i.premises.contains a then none else some a.1)),
       ("text", .str (if run then
          "the input satisfies the declared schemas (every row is one the declared table can hold) and ALL the assumptions the requirement system states (the common ones and the individual ones of every proposition): the set the goal of normal execution is stated under"
        else
          "the input satisfies the declared schemas (every row is one the declared table can hold), the common assumptions of the requirement system and the individual assumptions of this proposition: the set the goal of this proposition is stated under. An individual assumption of another proposition need not hold on it"))]),
    ("expected", .str (if run || row.key.2 == .success
      then expectedRun
      else expectedPost ++
        ((t.map fun x => ": " ++ titled i x.proposition.statement.toString ++ " (condition: " ++ x.condition ++ ")").getD ""))),
    ("reason", .str (if run || row.key.2 == .success
      then runReason i en
      else reasonPost)),
    ("confirmed", .obj [("theorem", .str en.evidence.proof.toString),
      ("proves", optStr (en.expected.map fun x => i.goalLean x.proof)),
      ("data", optStr (en.evidence.counterexample.map (·.toString))),
      ("by", .str "the Lean kernel accepted the theorem as a proof of this proposition for the model of this run and the data printed here; allowed axioms only")]),
    ("scope", .str "formalModel"),
    ("scopeText", .str counterexampleScope),
    ("executionContext", .obj [("confirmed", .bool en.refutes), ("text", .str i.contextText)]),
    ("reproducedOnBigQuery", .bool false),
    ("realizability", .obj [("inFormalModel", .str "theorem"),
      ("inRealEnvironment", .str "notConfirmed"),
      ("text", .str realizabilityText),
      ("runOfTheSql", .obj ((en.fact.bind (·.counterexample)).map (fun cx =>
        [("proved", .bool cx.inSql), ("text", .str (inSqlText i cx))]) |>.getD [])),
      ("unfitColumns", .arr (((en.fact.bind (·.counterexample)).map fun cx =>
        (unfitColumns i.model cx).map fun x =>
          .obj [("table", .str x.1), ("column", .str x.2)]).getD [])),
      ("unfitColumnsText", match (en.fact.bind (·.counterexample)).map (unfitColumns i.model) with
        | some (_ :: _) => .str unfitText
        | _ => .null)]),
    ("content", match en.fact.bind (·.counterexample) with
      | some cx => counterexampleDataJson i true cx
      | none => .null)]

/-- 意味: 報告の中の、確認された反例の一覧。結果が「反例」である命題の行ごとに、その命題の確認された
反例の証拠。 -/
def confirmedCounterexamples (i : Input) (r : Report) : List (ObligationRow × Entry) :=
  (r.obligations.filter (·.result == .refuted)).flatMap fun row =>
    ((entries i).filter fun en =>
      (en.evidence.proposition, en.evidence.kind) == row.key && en.refutes).map fun en => (row, en)

/-- 意味: 検証の結果の中で、正常実行に反すると確認された反例があり、そのどれもが、スクリプトの文ではなく、Flowtract の読み取りの確認の失敗であるか。 -/
def misread (i : Input) (o : Cli.Outcome) : Bool := match o with
  | .verified r =>
    let own := (confirmedCounterexamples i r).filter fun x => isRunKey x.1.key
    !own.isEmpty && own.all (·.2.ownCheck i)
  | _ => false

/-- 意味: 命題に与えられた証拠が、反例の候補だけで、そのどれも確認されなかったか。 -/
def onlyCandidates (i : Input) (key : String × ObligationKind) : Bool :=
  let own := (entries i).filter fun en => (en.evidence.proposition, en.evidence.kind) == key
  !own.isEmpty && own.all fun en => en.evidence.counterexample.isSome && !en.refutes

/-- The code of a reason in the row of a proposition. A proposition whose only evidence are
counterexample candidates that were not confirmed gets a code of its own; the result is the
same (not proved), only the wording is more specific.

意味: 命題の行に書く理由のコード。証拠が、確認されなかった反例の候補だけである命題には、専用のコード
（`counterexampleNotConfirmed`）を使う。結果（証明されていない）は変わらず、言い方だけが具体的になる。 -/
def rowReasonName (i : Input) (row : ObligationRow) (x : NotProvedReason) : String :=
  match x with
  | .error => if onlyCandidates i row.key then "counterexampleNotConfirmed" else reasonName x
  | _ => reasonName x

/-- 意味: 仕様が述べる出力の列と SQL の出力の列が、数か型で違うかどうか。違えば、仕様の文は対象の列について述べて
いないので、どの命題も判定されない。証明の不都合とは別のことである。 -/
def columnsUnusable (i : Input) : Bool :=
  match i.system.outputColumns i.consts, outputColumnsOf i.translation i.translation.target with
  | some s, some a => typesDiffer (columnDifferences s a)
  | _, _ => false

def rowReasonText (i : Input) (row : ObligationRow) (x : NotProvedReason) : String :=
  match x with
  | .unusableInput =>
    if columnsUnusable i then
      "the SQL gives other output columns than the ones this statement is about (their number or their types: see the output columns), so the proposition is not judged; this says nothing about its proof"
    else reasonText x
  | .error =>
    if onlyCandidates i row.key then
      "the only evidence given for this proposition are counterexample candidates, and none was confirmed: such a candidate is not a counterexample, nothing follows from it about the requirement or the SQL, and no proof was given (see what is wrong with each candidate below)"
    else reasonText x
  | _ => reasonText x

/-- 意味: 証明が及ぶ範囲の、機械可読の名前。 -/
def coverageName : RunCoverage → String
  | .every => "everyRunUnderTheAssumptionsUsed"
  | .underPreState => "runsWhoseStateSatisfiesTheAssumptions"
  | .nothing => "nothing"
  | .undetermined => "undetermined"

/-- 意味: 証明が及ぶ範囲を述べる語句。範囲の区分は対象のテーブルだけについてのものなので、上流のテーブルや入力についての前提が要ることも述べる。 -/
def coverageText : RunCoverage → String
  | .every => "every run that satisfies the assumptions the proof uses"
  | .underPreState => "every run that satisfies the assumptions the proof uses, some of which are about the rows the target holds before it"
  | .nothing => "nothing"
  | .undetermined => "not determined"

/-- 意味: 対象が内容を持ち越すテーブルであるとき、命題の行の証明がどの実行に及ぶか。テーブルが無い実行と在る実行に分ける。ほかの対象では空。 -/
def coverageJson : Option PreStateCoverage → Json
  | none => .null
  | some c => .obj [("tableAbsent", .str (coverageName c.initial)), ("tablePresent", .str (coverageName c.update))]

/-- 意味: `coverageJson` と同じことを、文の報告の 1 行にしたもの。 -/
def coverageLines : Option PreStateCoverage → List String
  | none => []
  | some c => ["      runs covered: where the target is not there before the run, " ++ coverageText c.initial ++
      "; where it is there, " ++ coverageText c.update ++ " (this alone says nothing about what holds after repeated runs)"]

/-- 意味: 閉包に `microbatch` のモデルがあるとき、報告の言う「実行」が何を指すかを述べる行。無ければ空。 -/
def batchLines (i : Input) : List String :=
  match Adapter.batchNodes i.translation.warnings with
  | [] => []
  | ns => ["      one batch: for " ++ ", ".intercalate ns ++ " a \"run\" in this report is one batch of the dbt strategy microbatch, not one invocation of dbt. One invocation can send several batches, and every batch starts from the rows the batch before it left; what is assumed about the rows before a run has to hold before every batch."]

/-- 意味: 名前 `n` の要件の文か前提の条件が、実行の時点を名指しするか。 -/
def namesMoment (i : Input) (n : String) : Bool := i.consts.any fun c => c.name.toString == n && c.moment

/-- 意味: 名前 `n` の要件の文か前提の条件が時点を名指しする、最終テーブルを作る文のほかの、実行の文の名前。 -/
def momentsNamed (i : Input) (n : String) : List String := (i.consts.find? (·.name.toString == n)).elim [] (·.moments)

/-- 意味: 報告の行のうち、要件の文か前提 `n` が、どの文の時点を名指しするかを述べるもの。無ければ空。 -/
def momentsText (i : Input) (n : String) : String :=
  (if (momentsNamed i n).isEmpty then "" else " Statements of the run whose moments it names: " ++ ", ".intercalate (momentsNamed i n) ++ ".") ++
    if i.consts.any fun c => c.name.toString == n && c.momentsOpen then " Some moment it names could not be read from its definition." else ""

def obligationJson (i : Input) (row : ObligationRow) : Json :=
  let t := findText i.system row.key
  .obj [("id", .str row.key.1), ("kind", .str (kindName row.key.2)),
    ("requirement", optStr (t.map (·.requirement))),
    ("conditionLabel", optStr (t.map (·.label))),
    ("condition", optStr (t.map (·.condition))),
    ("statement", optStr (t.map (·.proposition.statement.toString))),
    ("statementDigest", .str row.statement),
    ("momentOfRun", if (t.map (·.proposition.statement.toString)).any (namesMoment i) then .str Translate.momentStatementText else .null),
    ("momentsOfStatements", .arr (((t.map (·.proposition.statement.toString)).elim [] (momentsNamed i)).map .str)),
    ("tableNames", if (t.map (·.proposition.statement.toString)).any (openNames i) then .str openNamesText else .null),
    ("unreadTables", optStr (unreadNote i (t.map (·.proposition.statement.toString)))),
    ("coverage", coverageJson row.coverage),
    ("statedAssumptions", .arr (row.assumptions.map refJson)),
    ("commonAssumptions", strs (i.system.commonAssumptions.map (·.toString))),
    ("individualAssumptions", strs (((t.map (·.proposition.assumptions)).getD []).map (·.toString))),
    ("result", .str (resultName row.result)),
    ("scope", match row.result, row.key.2 with
      | .proved, .post => .str postScope
      | _, _ => .null),
    ("reasons", .arr (row.reasons.map fun x =>
      .obj [("code", .str (rowReasonName i row x)), ("text", .str (rowReasonText i row x))])),
    ("usedAssumptions", .arr (row.used.map fun u =>
      .obj [("name", .str u.assumption.1), ("digest", .str u.assumption.2), ("origin", optStr (u.origin.map originName)),
        ("about", optStr (u.about.map aboutName))])),
    ("evidence", .arr (((entries i).filter fun en =>
      (en.evidence.proposition, en.evidence.kind) == row.key).map (entryJson i)))]

/-- Under which assumptions normal execution is stated; written with its result.

意味: 正常実行の命題がどの前提のもとで述べられるかの文。その結果に必ず添える。 -/
def runAssumptionsText : String :=
  "Normal execution is stated under ALL the assumptions the requirement system states: the common assumptions and the individual assumptions of every proposition, together. An assumption that only normal execution needs (a bound that excludes an overflow, for example) is written as a common assumption. The satisfiability witness of normal execution is for this whole set: assumptions that cannot hold together establish nothing."

/-- **The statements that are passed over**, each with its node: their success is no part of normal execution.

意味: 読み飛ばした文の一覧。ノードと、文の種類と対象を述べる文との組。正常実行の結果は、これらの文の成功を含まない。 -/
def passedStatements (i : Input) : List (String × String) := i.translation.statementPremises.filter fun p => GoogleSql.Tree.isPassed p.2

/-- 意味: 読み飛ばした文 1 つの JSON。 -/
def passedJson (p : String × String) : Json := .obj [("table", .str p.1), ("text", .str p.2)]

/-- 意味: 宣言したキーを、文の後で確かめる（`GoogleSql.Tree.isKeyed`）パイプラインのノードの名前。 -/
def keyedNodes (i : Input) : List String := i.translation.keyed

/-- 意味: `keyedText` を、ノードの名前とともに述べる項目。キーを確かめるノードが無ければ、項目も無い。 -/
def keyedFields (i : Input) : List (String × Json) :=
  if (keyedNodes i).isEmpty then [] else [("declaredKeys", .obj [("nodes", strs (keyedNodes i)), ("text", .str keyedText)])]

/-- **What is known of each kind of failure.** The two kinds are all of them (`errors_apart`), so the proof of normal execution excludes both, and a counterexample to either
refutes it.

意味: 正常実行の行 `row` の結果から、失敗の種類ごとに分かること。 -/
def failureState (i : Input) (row : ObligationRow) (k : FailureKind) : FailureState :=
  if row.result == .proved then .excluded else
  let shown (p : Counterexample → Bool) : Bool := (entries i).any fun en => (en.evidence.proposition, en.evidence.kind) == row.key && en.refutes && (en.fact.bind (·.counterexample)).any p
  if k == .written && shown (·.reference == .written) then .shown true
  else if shown (orderOf i · == some (k == .written)) then .shown false
  else .open_

/-- **The result of normal execution in the report**, apart from the propositions of the
author: what it is, its goal, the assumptions it is stated under (all the assumptions the
requirement system states), the result with its reasons, the assumptions the accepted
proof has among its hypotheses, and the facts about the theorems the evidence names.

意味: 報告の中の、正常実行の要件（Flowtract がどの要件体系にも加える共通の要件）の結果。作成者の命題とは
別の項目にする。要件の識別子と、条件の名前も持つ。何を述べる命題か、証明目標、
明示された前提（要件体系が明示した前提のすべて）、結果と理由、受理された証明が仮定に持つ前提、証拠が
挙げた定理についての事実。 -/
def normalExecutionJson (i : Input) (row : ObligationRow) : Json :=
  .obj ([("id", .str row.key.1), ("kind", .str (kindName row.key.2)),
    ("generatedByFlowtract", .bool true),
    ("requirement", .str Spec.normalExecutionId),
    ("requirementTitle", .str runTitle),
    ("conditionLabel", .str runConditionLabel),
    ("text", .str runScope),
    ("passedOver", .arr ((passedStatements i).map passedJson)),
    ("goal", .str (i.goalLean (.run (runStated i.system)))),
    ("statedAssumptions", .arr (row.assumptions.map refJson)),
    ("commonAssumptions", strs (i.system.commonAssumptions.map (·.toString))),
    ("individualAssumptions", strs (i.system.runAssumptions.map (·.toString))),
    ("assumptionsText", .str runAssumptionsText),
    ("coverage", coverageJson row.coverage),
    ("result", .str (resultName row.result)),
    ("failureKinds", .obj [("text", .str failureKindsText), ("kinds", .arr ([FailureKind.written, .early].map fun k =>
      .obj [("code", .str k.code), ("text", .str k.text), ("state", .str (failureState i row k).code), ("stateText", .str (failureState i row k).text)]))]),
    ("reasons", .arr (row.reasons.map fun x =>
      .obj [("code", .str (rowReasonName i row x)), ("text", .str (rowReasonText i row x))])),
    ("usedAssumptions", .arr (row.used.map fun u =>
      .obj [("name", .str u.assumption.1), ("digest", .str u.assumption.2), ("origin", optStr (u.origin.map originName)),
        ("about", optStr (u.about.map aboutName))])),
    ("evidence", .arr (((entries i).filter fun en =>
      (en.evidence.proposition, en.evidence.kind) == row.key).map (entryJson i)))] ++ keyedFields i)

/-- **The assumption rows of a report, each once.** An individual assumption is among the
stated assumptions of its proposition and of normal execution, so the rows of the report
can hold the same row (the same assumption in the same class of use) more than once; the
rendered report lists it once per class.

意味: 報告の前提の行を、同じ行（同じ前提で、同じ使用の区分）は 1 回だけにしたもの。個別の前提は、その
命題と正常実行の両方の前提に入るので、報告の行に同じ行が 2 回現れうる。表示では、区分ごとに 1 回だけ示す。 -/
def rowsOnce (r : Report) : List AssumptionRow :=
  r.assumptionRows.foldl (fun acc a =>
    if acc.any (fun b => b.assumption == a.assumption && b.use == a.use) then acc else acc ++ [a]) []

/-- **How an assumption of the author is stated**: `common` for an assumption the
requirement system states for the whole system, `individual` for one stated for particular
propositions only. There is no other kind. None for a premise the run states itself (`originName` says where it is from).

意味: 作成者の前提の述べ方。`common` は要件体系が体系全体に置く共通の前提、`individual` は特定の命題だけに置く個別の前提。ほかの種類は
無い。実行が自分で置く前提には無い（どこから来たかは、出どころが述べる）。 -/
def assumptionScope (i : Input) (row : AssumptionRow) : Option String :=
  if row.origin != some .author then none
  else if i.system.commonAssumptions.any (·.toString == row.assumption.1) then some "common"
  else some "individual"

/-- 意味: その前提を個別の前提として挙げている命題の識別子。 -/
def statedBy (i : Input) (name : String) : List String :=
  (i.system.propositions.filter fun p => p.assumptions.any (·.toString == name)).map (·.id)

/-- 意味: 渡された変換の入力 `t`（読み取りの名前なら、その入力。動く時点の過去の版なら、もとのテーブル）に、どれかのノードの前後の文が書くこと。例: 監査の記録のテーブル。ほかの要素も書くテーブルでは、文は、その写しを
変える。決まった時点の過去の版は、書いても変わらないので、含まない。 -/
def writesInput (d : Translate.Delivered) (t : String) : Bool :=
  let v := Translate.inputNamed d.readings t
  let w := GoogleSql.Tree.current v
  (v == w || v == w ++ String.ofList GoogleSql.Tree.pastMark) && d.nodes.any fun n => [w, GoogleSql.Tree.copyName w].any fun x => !(Translate.versionsLeft n.name n.source x).isEmpty

/-- **The moments an assumption about a table can be about.**

意味: 行についての前提が述べうる時点。`beforeRun` は、実行の文がまだ書いていない時点（実行の前からある行）、`afterWrite` は、同じ実行のより前の文が書いた後、`perhaps` は、プロジェクトのほかの要素が
書いた後か前かが分からない時点、`version` は、書いた後か、そうかもしれない時点に、過去の版を読むこと。 -/
inductive RowsAt where
  | beforeRun
  | afterWrite
  | perhaps
  | version
  deriving DecidableEq, Repr

/-- 意味: 渡された変換で、名前 `t` の指しうる読み取りの、時点と、文の場所（`Translate.readerText`）。`t` が読み取りの名前でも、入力でもなければ、実行の前だけで、場所は空。 -/
def readsAt (d : Translate.Delivered) (t : String) : List (RowsAt × String) :=
  let v := Translate.inputNamed d.readings t
  match Translate.writtenBefore d.readings t with
  | [] => [(.beforeRun, "")]
  | ws => (ws.map fun w =>
      (if w.2.before || w.2.open? then if GoogleSql.Tree.current v != v then .version else if w.2.before then .afterWrite else .perhaps else .beforeRun, w.1)).eraseDups

/-- 意味: `readsAt` の時点だけ。 -/
def rowsAt (d : Translate.Delivered) (t : String) : List RowsAt := ((readsAt d t).map (·.1)).eraseDups

/-- **The name of a table in the text for one moment.** One name can stand for a reading before a write and one after it, for example in the creation and in the update of a node: then the
readings that are meant are named.

意味: 時点 `k` についての文で、`t` を呼ぶ名前。`t` の読み取りの時点が 1 つなら、名前だけ。いくつかあれば、その時点の読み取りの場所を添える。例: `p.log.runs [query 2 of p.mart.m (update)]`。 -/
def nameAt (d : Translate.Delivered) (k : RowsAt) (t : String) : String :=
  if (rowsAt d t).length ≤ 1 then t else t ++ " [" ++ ", ".intercalate (((readsAt d t).filter (·.1 == k)).map (·.2)) ++ "]"

/-- 意味: 時点ごとの、前提に添える文。 -/
def RowsAt.text : RowsAt → String
  | .beforeRun => Translate.stateBeforeRunText
  | .afterWrite => Translate.stateAfterWriteText
  | .perhaps => Translate.statePerhapsWrittenText
  | .version => Translate.statePastVersionText

/-- 意味: 前提の述べる時点 `xs` と、時点ごとのテーブルから、添える文を作ったもの。時点が 1 つなら、その文だけ。いくつかあれば、文ごとに、それがどのテーブルについてのものかを先に言う。 -/
def statesText : List (List String × RowsAt) → String
  | [x] => x.2.text
  | xs => " ".intercalate (xs.map fun x => "About " ++ ", ".intercalate x.1 ++ ": " ++ x.2.text)

/-- 意味: 作成者の前提が対象とするテーブルのうち、内容を持ち越すものと、パイプラインの文が書く入力。その前提は、これらのテーブルに実行の前からある行か、同じ実行の文が
書いた後に見つかる行（`rowsAt`）について述べる。対象のテーブルに限らず、上流のものも入る。 -/
def stateTables (i : Input) (row : AssumptionRow) : List String :=
  if row.origin = some .author then row.declared.filter fun t => i.model.states.any (·.table == t) || writesInput i.translation t else []

/-- 意味: `stateTables` のテーブルを、前提の述べうる時点ごとに分けたもの。時点がいくつかありうるテーブルは、そのどれにも、文の場所を添えて入る（`nameAt`）。 -/
def stateGroups (i : Input) (row : AssumptionRow) : List (List String × RowsAt) :=
  ([RowsAt.beforeRun, .afterWrite, .perhaps, .version].map fun k =>
    (((stateTables i row).filter fun t => (rowsAt i.translation t).contains k).map (nameAt i.translation k), k)).filter fun x => !x.1.isEmpty

/-- 意味: `stateTables` があるときに、前提に添える文。どの時点の行についての前提かを、時点ごとに、テーブルを挙げて述べる。 -/
def stateText (i : Input) (row : AssumptionRow) : String := statesText (stateGroups i row)

/-- 意味: まとめに載る命題 1 件。範囲と、使う前提のうち「実行の前の行」についてのもの（`about` に入るもの）の名前。 -/
def coveringJson (about : List (String × Digest)) (x : CoveringRow) : Json :=
  .obj [("proposition", .str x.key.1), ("coverage", .str (coverageName x.coverage)),
    ("assumptionsAboutTheRowsBefore", strs (((x.used.map (·.assumption)).filter about.contains).map (·.1)))]

/-- 意味: 文ごとに、テーブルが無い実行と在る実行のそれぞれについて確立している命題を並べたもの。対象が内容を持ち越すテーブルでなければ空。
上流のテーブルの、実行の前の行についての前提も挙げる。 -/
def runsCoveredJson (i : Input) (r : Report) : Json :=
  let about := (r.assumptionRows.filter fun a => !(stateTables i a).isEmpty).map (·.assumption)
  if r.statementCoverage.isEmpty then .null else
    .obj [("statements", .arr (r.statementCoverage.map fun c =>
        .obj [("statementDigest", .str c.statement), ("kind", .str (kindName c.kind)),
          ("tableAbsent", .arr (c.initial.map (coveringJson about))), ("tablePresent", .arr (c.update.map (coveringJson about)))])),
      ("text", .str Translate.runsCoveredText)]

def assumptionJson (i : Input) (row : AssumptionRow) : Json :=
  .obj [("name", .str row.assumption.1), ("digest", .str row.assumption.2),
    ("origin", optStr (row.origin.map originName)), ("scope", optStr (assumptionScope i row)),
    ("statedForPropositions", strs (statedBy i row.assumption.1)),
    ("tables", strs (askedTables row)), ("about", optStr ((if row.origin = some .inputSchema then some .otherInputs else row.about).map aboutName)),
    ("stateBeforeRun", if (stateTables i row).isEmpty then .null else
      .obj [("tables", strs (stateTables i row)), ("text", .str (stateText i row))]),
    ("momentOfRun", if namesMoment i row.assumption.1 then .str Translate.momentAssumptionText else .null),
    ("momentsOfStatements", .arr ((momentsNamed i row.assumption.1).map .str)),
    ("use", .str (useName row.use))]

/-- The two kinds of stated assumptions; written in the report and in the work package.

意味: 明示された前提の 2 つの種類を述べた文。報告と作業パッケージに書く。 -/
def statedKindsText : String :=
  "The assumptions an author states are of exactly two kinds. A common assumption (`commonAssumptions` of the requirement system) is a premise of every proposition and of normal execution. An individual assumption (`assumptions` of a proposition) is a premise of that proposition and of normal execution. The goal of a proposition is stated under the common assumptions and its own individual ones; the goal of normal execution under all of them. Every proof needs a satisfiability witness of exactly the set its goal is stated under. Every goal has further premises that nobody writes per proposition: the declared schemas of the input tables, the columns the SQL gives a table that keeps its content between runs, the contracts of the external processing the SQL calls, and, where the SQL measures sizes, the capacity of the execution environment."

/-- 意味: 内容を持ち越すテーブルの、期待するスキーマを述べる文。実際のテーブルのスキーマは読んでいない。 -/
def existingSchemaText (e : Pipeline.ExpectedTable) : String :=
  Translate.existingLead e.table (", ".intercalate (e.columns.map fun c => c.name.getD "(unnamed)" ++ " " ++ c.type.text)) ++ Ask.full Translate.existingAsks

def premiseJson : OutsidePremise → Json
  | .noInterference tables =>
    .obj [("kind", .str "noInterference"), ("tables", strs tables),
      ("text", .str Adapter.noInterferencePremise)]
  | .standardUpdate =>
    .obj [("kind", .str "standardUpdate"),
      ("text", .str Adapter.standardStatementsPremise)]
  | .existingSchema e =>
    .obj [("kind", .str "existingSchema"), ("table", .str e.table),
      ("columns", .arr (e.columns.map fun c => .obj [("name", optStr c.name), ("type", .str c.type.text)])),
      ("text", .str (existingSchemaText e))]
  | .inputSchema t =>
    .obj [("kind", .str "inputSchema"), ("table", .str t.table),
      ("columns", .arr (t.columns.map Schema.Column.toJson)),
      ("text", .str (Translate.inputSchemaStatement t))]

/-- 意味: 報告に書く、外部で確認する前提 1 件。報告の前提と入力テーブルのスキーマ、1 つの文が何度も参照する入力テーブルの行がその文の間は変わらないこと、SQL が BigQuery で有効で
あること、閉包が呼ぶ外部の処理の契約、Flowtract が生成した実行環境の容量と実行の時点の前提とそのもとになったノード、
読み取りの前提の文。 -/
inductive PrintedPremise where
  | premise (p : OutsidePremise)
  | sqlValidity
  | contract (constant : String) (reader : Option String) (c : ContractDecl)
  | environment (k : SizeKind) (nodes : List String)
  | clock (nodes : List String)
  | reading (text : String) (nodes : List String)
  | statementSuccess (node text : String)
  | inputsUnchanged (tables : List String)
  | rowsVisible (tables : List String)

/-- 意味: Flowtract が生成した、実行環境についての前提。容量についてのものと、現在の日付や時刻を使う文があれば、実行の時点についてのもの。 -/
def generatedPremises (T : Translate.Delivered) : List PrintedPremise :=
  T.premises.map (fun p => .environment p.1 p.2) ++ if T.clockNodes.isEmpty then [] else [.clock T.clockNodes]

/-- That an input keeps its rows during a statement: a premise only of the inputs that one statement refers to more than once.

意味: 1 つの文が 2 度以上参照する入力の行が、その文の中で同じであるという前提。そのような入力が無ければ、無い。文と文の間に入力が変わることは、モデルに含まれる。 -/
def inputsUnchangedOf (i : Input) : List PrintedPremise :=
  if i.translation.repeated.isEmpty then [] else [.inputsUnchanged i.translation.repeated]

/-- 意味: 行を次の実行に持ち越すテーブルの行と値が、実行するアカウントから隠されていないという前提。そのようなテーブルが閉包にあるときだけある。 -/
def rowsVisibleOf (d : Translate.Delivered) : List PrintedPremise :=
  if d.states.isEmpty then [] else [.rowsVisible (d.states.map (·.table))]

/-- 意味: 報告が、種類を付けて挙げる前提の文。読み取りも同じ文を挙げるので、その文は、種類の付いた 1 件だけを書く。 -/
def saidByKind (r : Report) : List String :=
  r.outsidePremises.filterMap fun
    | .noInterference _ => some Adapter.noInterferencePremise
    | .standardUpdate => some Adapter.standardStatementsPremise
    | _ => none

/-- The outside premises of a run: those of the report, the concrete schema of every
declared input table (which column of which table is expected to be what), that an input referred to twice by one statement holds still during it, the contracts of the external
processing the closure calls, the premises on the execution environment, and the premises of the reading. The text report and the JSON report print this list.

意味: 実行の外部の前提の一覧。報告の前提、宣言された外部入力テーブルごとの具体的なスキーマ（どのテーブルの
どの列が何であると期待しているか）、読み取りの前提。実際の環境は参照していない。 -/
def printedPremises (i : Input) (r : Report) : List PrintedPremise :=
  (r.outsidePremises ++ (i.translation.inputs ++ i.unread).map OutsidePremise.inputSchema).map PrintedPremise.premise ++ (inputsUnchangedOf i ++ rowsVisibleOf i.translation) ++
    [.sqlValidity] ++ i.translation.contracts.map (.contract i.contractsTerm i.translation.reader) ++
    generatedPremises i.translation ++ (i.translation.readingPremises.filter fun t => !(saidByKind r).contains t).map (fun t => PrintedPremise.reading t (i.translation.concerning t)) ++
    i.translation.statementPremises.map (fun p => .statementSuccess p.1 p.2)

def PrintedPremise.toJson : PrintedPremise → Json
  | .premise p => premiseJson p
  | .sqlValidity => .obj [("kind", .str "sqlValidity"), ("text", .str Translate.sqlValidityStatement)]
  | .contract constant reader c => .obj ([("kind", .str "contract"), ("origin", .str (originName .contract)), ("name", .str (contractRef c).1),
      ("callee", (calleeSyn c.callee).json), ("digest", .str c.digest),
      ("text", .str (contractStatement constant reader c))] ++ if c.made then [("made", .bool true)] else [("constant", .str constant), ("position", nat c.index)])
  | .environment k nodes => .obj [("kind", .str "executionEnvironment"), ("origin", .str (originName .environment)), ("size", .str (Translate.sizeName k)),
      ("nodes", strs nodes), ("text", .str (sizeStatement k))]
  | .clock nodes => .obj [("kind", .str "currentTime"), ("origin", .str (originName .clock)), ("nodes", strs nodes), ("text", .str Translate.clockStatement)]
  | .reading p ns => .obj ([("kind", .str "statement"), ("text", .str p)] ++ Translate.nodesMember ns)
  | .statementSuccess node p => .obj [("kind", .str "statementSuccess"), ("table", .str node), ("text", .str p)]
  | .inputsUnchanged ts => .obj [("kind", .str "inputsUnchanged"), ("tables", strs ts), ("text", .str Translate.inputsUnchangedText)]
  | .rowsVisible ts => .obj [("kind", .str "rowsVisible"), ("tables", strs ts), ("text", .str Translate.rowsVisibleText)]

def identityJson (i : Input) (g : Origin) : Json :=
  let t := i.translation
  .obj [("target", .str t.target),
    ("specification", .obj [("digest", .str i.specDigest), ("target", .str i.system.target),
      ("origin", g.toJson)]),
    ("implementation", .obj
      [("revision", .str i.revision),
       ("compiledArtifacts", .arr (t.artifacts.map fun a =>
          .obj [("option", .str a.1), ("name", .str a.2.1), ("sha256", .str a.2.2)])),
       ("closure", .arr (i.closure.map fun n => .obj [("node", .str n.1), ("definitionDigest", .str n.2)])),
       ("configuration", .obj [("framework", .str t.framework), ("dialect", .str i.dialect),
          ("engine", .str i.engine)]),
       ("schemasSha256", .str t.constants.schemasSha256),
       ("contracts", .obj [("constant", optStr t.constants.contracts), ("sha256", optStr t.constants.contractsSha256)]),
       ("analyzer", .obj [("moduleSha256", .str t.bundle.moduleSha256),
          ("descriptorSha256", .str t.bundle.descriptorSha256), ("identity", .str t.bundle.identity)]),
       ("requests", .arr (t.exchanges.map fun x =>
          .obj [("id", .str x.id), ("entry", .str x.entry), ("requestSha256", .str x.requestSha256),
            ("responseSha256", .str x.responseSha256)]))]),
    ("semanticsDigest", .obj [("project", .str i.projectSemantics), ("tool", .str i.toolSemantics),
      ("same", .bool (i.projectSemantics == i.toolSemantics))]),
    ("toolVersions", .arr (i.toolVersions.map fun v => .obj [("name", .str v.1), ("version", .str v.2)]))]

/-- **The machine-readable reason of a report**, from its summary (`reasonJson` of a report
is this).

意味: 報告の機械可読の理由を、報告の要約から作ったもの。 -/
def verifiedReason (s : Summary) : Json :=
  match firstFailed s.conditions with
  | none => .obj [("code", .str "established")]
  | some .obligations =>
    if s.refutedKeys != [] then
      .obj [("code", .str "counterexample"), ("text", .str (counterexampleHeadline s)),
        ("propositions", strs s.refutedKeys)]
    else if s.onlyRunUnproved then
      .obj [("code", .str "normalExecutionNotProved"), ("text", .str runUnprovedText)]
    else .obj [("code", .str (conditionName .obligations)), ("text", .str (conditionText .obligations))]
  | some .outputColumns =>
    .obj [("code", .str (conditionName .outputColumns)), ("text", .str (columnsHeadline s.differences))]
  | some .types =>
    .obj [("code", .str (conditionName .types)), ("text", .str
      (if typesDiffer s.differences then columnsHeadline s.differences ++ "; " ++ conditionText .types
        else conditionText .types))]
  | some k => .obj [("code", .str (conditionName k)), ("text", .str (conditionText k))]

/-- The machine-readable reason of an end. For a report that is not established only
because normal execution is not proved (every proposition of the author is proved), the
code is `normalExecutionNotProved`.

意味: 終わり方の、機械可読の理由。作成者の命題がすべて証明済みで、正常実行だけが証明されていない
ために成立しない報告では、コードは `normalExecutionNotProved`。 -/
def reasonJson (o : Cli.Outcome) (misread : Bool := false) : Json :=
  match o with
  | .verified r => verifiedReason (Summary.of r misread)
  | .failed d => .obj [("code", .str "processingFailed"), ("text", .str d)]
  | .interrupted .time => .obj [("code", .str "timeLimit")]
  | .interrupted .memory => .obj [("code", .str "memoryLimit")]
  | .input (.artifact d) => .obj [("code", .str "unusableInput"), ("text", .str d)]
  | .input _ => .obj [("code", .str "unusableInput")]
  | .unsupported _ => .obj [("code", .str "unsupported")]
  | .usage _ => .obj [("code", .str "usage")]
  | .checked n => .obj [("code", .str "checked"), ("problems", nat n)]
  | .delivered => .obj [("code", .str "delivered")]

/-- 意味: 報告に書く、形式命題の無い条件 1 件。条件の名前、要件の識別子、条件の文、作成者が書いた、形式化して
いない理由（書いていなければ空）。

例: `R-03#2`、`R-03`、「返品は売上から除く」、「返品の表がまだ無い」。 -/
structure UnformalizedCondition where
  label : String
  requirement : String
  text : String
  reason : String
  deriving DecidableEq, Repr

/-- 意味: 説明の文を、段落・見出し・箇条書きの区別なしに 1 つにつないだもの。 -/
def flatText (t : Describe.Text) : String :=
  " ".intercalate (t.flatMap fun
    | .heading s | .paragraph s => [s]
    | .list xs => xs)

/-- The conditions without a formal proposition, as the text report and the JSON report
list them.

意味: 報告に並べる、形式命題の無い条件の一覧。要件体系の順。文の報告と JSON の報告は、この同じ一覧を書く。 -/
def unformalizedConditions (s : Spec.System) : List UnformalizedCondition :=
  s.requirements.flatMap fun q => q.conditions.zipIdx.filterMap fun (c, k) =>
    if c.propositions.isEmpty then some ⟨Spec.conditionLabel q.id k, q.id, c.text, flatText c.description.notFormal⟩ else none

/-! ### The items both reports print -/

/-- 意味: 報告に並ぶ項目の種類。作成者の命題、正常実行、形式命題の無い条件、前提（外部で確認が要るもの、
今回の証明で使われなかったもの、使用を判定できないもの）、依存閉包のノード、どの命題にも当たらない証拠、
外部で確認する前提、閉包が呼ばないために前提にならなかった契約、アサーションへの順序だけの依存、宣言されていて SQL が読まない依存先。申告した証明目標が今回の目標と違う証拠の一覧（`Report.unused`）は、命題のキーに重複の
無い仕様の製品の実行では空なので（`unused_nil`。重複のある仕様は整っておらず、検証は成り立たない。多くは
入力が使えないもの）、報告の項目にしない。 -/
inductive ItemKind where
  | propositions
  | normalExecution
  | unformalized
  | needsConfirmation
  | unusedAssumptions
  | undetermined
  | nodes
  | unmatchedEvidence
  | outsidePremises
  | readingWarnings
  | unusedContracts
  | ordering
  | unreadDependencies
  | readings
  deriving DecidableEq, Repr

/-- 意味: 報告に並ぶ項目 1 件。 -/
inductive ReportItem where
  | proposition (row : ObligationRow)
  | run (row : ObligationRow)
  | unformalized (c : UnformalizedCondition)
  | assumption (a : AssumptionRow)
  | node (n : NodeRow)
  | unmatched (u : UnmatchedEvidence)
  | premise (p : PrintedPremise)
  | warning (w : Adapter.Warning)
  | unusedContract (c : ContractDecl)
  | ordering (o : OrderingDependency)
  | unread (node dependency : String)
  | reading (x : Translate.InputNames)

/-- **The items of a report**, per kind and in order. The text report and the JSON report
print these and nothing else of their kinds (`reports_same_items`).

意味: 報告に並べる項目の、種類ごとの一覧。文の報告と JSON の報告は、この同じ一覧から作る。 -/
def reportItems (i : Input) (r : Report) : ItemKind → List ReportItem
  | .propositions => (businessRows r).map .proposition
  | .normalExecution => (runRow r).toList.map .run
  | .unformalized => (unformalizedConditions i.system).map .unformalized
  | .needsConfirmation => ((rowsOnce r).filter (·.use == .needsConfirmation)).map .assumption
  | .unusedAssumptions => ((rowsOnce r).filter (·.use == .unused)).map .assumption
  | .undetermined => ((rowsOnce r).filter (·.use == .undetermined)).map .assumption
  | .nodes => r.nodes.map .node
  | .unmatchedEvidence => r.unmatched.map .unmatched
  | .outsidePremises => (printedPremises i r).map .premise
  | .readingWarnings => i.translation.warnings.map .warning
  | .unusedContracts => (i.translation.unusedContracts.filter (i.translation.unusedShown)).map .unusedContract
  | .ordering => i.translation.ordering.map .ordering
  | .unreadDependencies => i.translation.unread.map fun x => .unread x.1 x.2
  | .readings => (i.translation.readings.filter (·.apart)).map .reading

/-- 題名: 宣言されていて、ノードの問い合わせが読みも呼びもしない依存先は、どれも報告の項目になる

述べていないこと: その依存先が何のために宣言されたか。

変数:
* `i` — 検証の入力
* `r` — 検証の報告
* `n` — 変換したノード。例: `mart.valid_orders`
* `d` — そのノードが宣言する依存先。例: `ops.audit`
* `c` — そのノードが呼ぶ、契約のある相手 -/
theorem unread_reported (i : Input) (r : Report) (n : Translate.CoreNode) (hn : n ∈ i.translation.nodes) (d : String)
    (hd : d ∈ n.dependencies) (hr : d ∉ n.reads) (hc : ∀ c ∈ n.calls, c.fn ≠ d ∧ c.model ≠ some d) :
    .unread n.name d ∈ reportItems i r .unreadDependencies := by
  refine List.mem_map.2 ⟨(n.name, d), List.mem_flatMap.2 ⟨n, hn, List.mem_map.2 ⟨d, ?_, rfl⟩⟩, rfl⟩
  refine List.mem_filter.2 ⟨List.mem_eraseDups.2 hd, ?_⟩
  simpa [hr] using hc

/-- 意味: 報告の項目 1 件を、JSON の値にしたもの。 -/
def itemJson (i : Input) : ReportItem → Json
  | .proposition row => obligationJson i row
  | .run row => normalExecutionJson i row
  | .unformalized x => .obj [("condition", .str x.label), ("requirement", .str x.requirement),
      ("text", .str x.text), ("notFormalizedBecause", if x.reason = "" then .null else .str x.reason)]
  | .assumption a => assumptionJson i a
  | .node n => .obj [("node", .str n.name), ("definitionDigest", .str n.sql),
      ("support", .str (supportName n.support)),
      ("declaredUnsupported", .arr (n.declaredUnsupported.map fun d =>
        .obj [("feature", .str d.1), ("declared", .str d.2)]))]
  | .unmatched u => .obj [("proposition", .str u.key.1), ("kind", .str (kindName u.key.2)),
      ("reason", .str "the requirement system has no such proposition")]
  | .premise p => p.toJson
  | .warning w => Translate.warningJson w
  | .unusedContract c => .obj [("name", .str (contractRef c).1), ("position", nat c.index), ("digest", .str c.digest)]
  | .ordering o => .obj [("node", .str o.node), ("assertion", .str o.assertion)]
  | .unread n d => .obj [("node", .str n), ("dependency", .str d)]
  | .reading x => Translate.readingJson x

def itemsJson (i : Input) (r : Report) (k : ItemKind) : Json :=
  .arr ((reportItems i r k).map (itemJson i))

/-- 意味: 出力の列の並びを JSON で書いたもの。位置は先頭が 0。分からなければ `null`。 -/
def columnListJson : Option (List OutputColumn) → Json
  | none => .null
  | some cs => .arr (cs.zipIdx.map fun (c, k) =>
      .obj ([("position", nat k), ("name", .str c.name), ("type", .str (c.type.text))] ++
      (match c.type with
        | .array _ | .struct _ => [("typeStructure", Translate.typeJson c.type)]
        | _ => [])))

/-- **The output columns of the final table, as a member of the report**: the stated ones, those of
the SQL, whether they agree (`null` when one of the two is not known), and every difference.

意味: 報告の、出力の列の項目。仕様が述べる列、SQL の出力の列、一致するか（どちらかが分からなければ `null`）、
位置ごとの食い違い。食い違う名前に、目では違いが分からないかもしれない文字があれば、その位置と符号位置（`characters`）。 -/
def outputColumnsJson (stated actual : Option (List OutputColumn)) : Json :=
  let side (c other : Option OutputColumn) : Json := match c with
    | none => .null
    | some c =>
      let u := unusualCharacters c.name ((other.map (·.name)).getD c.name)
      .obj ([("name", .str c.name), ("type", .str (c.type.text))] ++
        (if u = "" then [] else [("characters", .str u)]))
  .obj [("agree", match stated, actual with
      | some s, some a => .bool (decide (columnDifferences s a = []))
      | _, _ => .null),
    ("stated", columnListJson stated), ("sql", columnListJson actual),
    ("differences", .arr ((match stated, actual with
      | some s, some a => columnDifferences s a
      | _, _ => []).map fun (d : ColumnDifference) =>
        .obj [("position", nat d.position), ("stated", side d.stated d.actual), ("sql", side d.actual d.stated)]))]

/-- 意味: 結果が契約に頼るときに添える文。契約のもとの結果を、無条件の保証として読まないように述べる。 -/
def contractsText : String :=
  "Every result of this report rests on these contracts of external processing. It is no unconditional guarantee: it holds as far as the real processing satisfies them, which is confirmed outside Flowtract."

/-- What an assertion of Dataform means for a verification; written where a node of the closure depends on one.

意味: Dataform のアサーションへの依存が、検証にとって何であるかを述べた文。閉包のノードがアサーションに依存するときに書く。 -/
def orderingText : String :=
  "These nodes run after an assertion of Dataform. That the assertion holds is no premise of any proof here and replaces none. If it fails, Dataform does not run the node, and its table stays as it was: the proof of normal execution does not exclude this stop."

/-- 意味: 宣言されていて SQL が読まない依存先について、検証が何を述べ、何を述べないかの文。そのような依存先があるときに書く。 -/
def unreadText : String :=
  "These declared dependencies are neither read nor called by the SQL of the node; they order the execution. They stay in the closure: a table is translated and its run belongs to normal execution, a logical view is translated and evaluated only where a node reads it, an external input table is no input of the verification and no premise is stated about it, and what only an external contract names is listed here and nowhere else. Such a dependency alone establishes nothing about the content of what it names."

/-- **The members of the report that hold its results**: the output columns, the conditions of an established
verification, the result of every proposition and of normal execution, the confirmed
counterexamples, the conditions without a proposition, the assumptions by class, the
closure, the evidence that matches no proposition, the outside premises. The report
(`reportJson`) and the saved result (`Flowtract.Verify.Saved.document`) are written with the
same members.

意味: 報告のうち、結果を持つ項目の並び。検証の報告（`reportJson`）と、保存する検証結果
（`Flowtract.Verify.Saved.document`）は、どちらもこの同じ項目で書く。 -/
def resultMembers (i : Input) (r : Report) : List (String × Json) :=
  [("outputColumns", outputColumnsJson r.statedColumns r.sqlColumns),
   ("conditions", .arr (r.conditions.map fun c =>
      .obj [("condition", .str (conditionName c.1)), ("holds", .bool c.2)])),
   ("propositions", itemsJson i r .propositions),
   ("normalExecution", match reportItems i r .normalExecution with
      | x :: _ => itemJson i x
      | [] => .null),
   ("counterexamples", .arr ((confirmedCounterexamples i r).map fun x => confirmedJson i x.1 x.2)),
   ("unformalizedConditions", itemsJson i r .unformalized),
   ("assumptions", .obj
      [("needingOutsideConfirmation", itemsJson i r .needsConfirmation),
       ("unusedInThisRun", itemsJson i r .unusedAssumptions),
       ("undetermined", itemsJson i r .undetermined),
       ("stated", .obj [("common", strs (i.system.commonAssumptions.map (·.toString))),
          ("individual", .arr (i.system.runAssumptions.map fun a =>
            .obj [("name", .str a.toString), ("propositions", strs (statedBy i a.toString))])),
          ("text", .str statedKindsText)]),
       ("runsCovered", runsCoveredJson i r)]),
   ("closure", .obj [("status", .str (closureName r.closure)), ("nodes", itemsJson i r .nodes)]),
   ("unmatchedEvidence", itemsJson i r .unmatchedEvidence),
   ("readings", itemsJson i r .readings),
   ("outsidePremises", itemsJson i r .outsidePremises),
   ("contracts", .obj [("used", strs (contractNames r)), ("text", if (contractNames r).isEmpty then .null else .str contractsText),
      ("notCalled", itemsJson i r .unusedContracts)]),
   ("ordering", .obj [("dependencies", itemsJson i r .ordering),
      ("text", if i.translation.ordering.isEmpty then .null else .str orderingText),
      ("unread", itemsJson i r .unreadDependencies),
      ("unreadText", if i.translation.unread.isEmpty then .null else .str unreadText)])]

/-- The members of the report about what it rests on: the trust boundary, the warnings of
the reading, the nodes outside the closure that were not analysed.

意味: 報告のうち、信頼境界、読み取りの警告、解析していない閉包の外のノードの項目。 -/
def basisMembers (i : Input) : List (String × Json) :=
  [("trustBoundary", strs (Translate.trustStatements ++ trustStatements)),
   ("warnings", .arr (i.translation.warnings.map fun w => itemJson i (.warning w))),
   ("notAnalysed", .arr (i.translation.notAnalysed.map fun f =>
      .obj [("node", .str f.1), ("feature", .str f.2.1), ("declared", .str f.2.2)]))]

/-- 意味: プロジェクトに在る証明目標のモジュールと今回の実行のものとの比較を、文書の値にしたもの。比べて
いなければ `null`。判定には使わない。 -/
def goalsModuleJson (i : Input) : Json :=
  match i.aids.goals with
  | none => .null
  | some g => .obj ([("module", .str g.module), ("isTheOneOfThisRun", .bool g.difference.isNone)] ++
      match g.difference with
      | none => []
      | some (n, a, b) => [("firstDifference", .obj [("line", nat n), ("project", .str a), ("thisRun", .str b)])])

/-- **The verification report as a document** (`flowtract-verify-output/5`). The first
member is the format, the second the first line (`headline`). A run without a report (a
failure of the tool, unusable input) has the identification and the reason, and no result
of any proposition.

意味: 検証の報告の文書（`flowtract-verify-output/5`）。対象、仕様と実装の識別、命題ごとの結果と
理由と証拠についての事実、形式化されていない条件、前提（外部で確認が要るもの、今回の証明で
使われなかったもの、判定できないもの）、対応範囲外のノード、どの命題にも
対応しない証拠、外部の前提（入力テーブルの具体的なスキーマを含む）、信頼境界、終了コードと機械可読の
理由、来歴。報告を伴わない終わり方（ツールの処理の失敗、入力が使えない）では、識別と理由だけを持ち、
命題の結果は 1 つも持たない。 -/
def reportJson (i : Input) (g : Origin) (o : Cli.Outcome) : Json :=
  let head : List (String × Json) :=
    [("schema", .str outputFormat),
     ("message", .str (headline i.translation.target o (misread i o))),
     ("established", .bool (match o with
        | .verified r => r.established
        | _ => false)),
     ("exit", nat (Cli.exitCode o)),
     ("reason", reasonJson o (misread i o)),
     ("identity", identityJson i g)] ++
    (if viewTarget i.translation then [("targetScope", .str (viewScopeOf i.translation))] else [])
  let body : List (String × Json) :=
    match o with
    | .verified r =>
      resultMembers i r
    | _ => []
  .obj (head ++ body ++ basisMembers i ++ [("goalsModule", goalsModuleJson i)])

/-! ## The report as text for people -/

def lines (xs : List String) : String := String.join (xs.map (· ++ "\n"))

/-- 意味: 文字が、行を改める文字か（改行、復帰、垂直タブ、改ページ、NEL、行区切り、段落区切り）。 -/
def isLineBreak (c : Char) : Bool :=
  c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c' || c == '\u0085' || c == ' ' || c == ' '

/-- 意味: 端末や画面で、見えないまま表示を変える文字の番号。制御文字（タブと、行を改める文字を除く）と、文字の並ぶ
向きを変える書式文字（双方向テキストの制御）。

例: ESC（端末の色や位置を変える列の始まり）、U+202E（後の文字を右から左に並べる）。 -/
def hiddenCodes : List Nat :=
  List.range 9 ++ (List.range 18).map (· + 14) ++ [127] ++ (List.range 32).map (· + 128) ++
    [0x61c, 0x200e, 0x200f, 0x202a, 0x202b, 0x202c, 0x202d, 0x202e, 0x2066, 0x2067, 0x2068, 0x2069]

/-- 意味: 見えないまま表示を変える文字か。 -/
def isHidden (c : Char) : Bool := hiddenCodes.contains c.toNat

/-- 意味: 番号を、見える文字の列にしたもの（4 桁の 16 進数）。例: ESC は `\u001b`。 -/
def escaped (n : Nat) : List Char :=
  let digit (k : Nat) : Char := "0123456789abcdef".toList.getD (k % 16) '0'
  ['\\', 'u', digit (n / 4096), digit (n / 256), digit (n / 16), digit n]

/-- **One logical line of the text report as one physical line**: every character that
breaks a line is written as the two characters `\n`, and every character that changes the display
without being seen (`isHidden`: ESC, controls of the text direction) as `\u` and its number. The text report prints texts that
authors wrote (notes, titles, conditions, identifiers, names of tables and columns); with
this no such text can begin a line of its own, so that no author text can look like a line
of the report (`oneLine_no_break`).

意味: 文の報告の 1 行を、物理的にも 1 行にしたもの。行を改める文字は、どれも 2 文字 `\n` に書き換える。
文の報告は、作成者が書いた文（覚え書き、題、条件、識別子、テーブルや列の名前）を載せる。この書き換えに
より、作成者の文が報告の新しい行を始めることは無く、報告の行に見える行を作ることはできない。見えないまま表示を
変える文字（端末の制御、文字の向き）も、見える番号に書き換える。

例: 覚え書き「1 行目⏎VERIFICATION ESTABLISHED」は、「1 行目\nVERIFICATION ESTABLISHED」という 1 行に
なる。 -/
def oneLine (s : String) : String :=
  String.ofList (s.toList.flatMap fun c => if isLineBreak c then ['\\', 'n'] else if isHidden c then escaped c.toNat else [c])

private theorem escaped_plain : ∀ n ∈ hiddenCodes, ∀ c ∈ escaped n, isLineBreak c = false ∧ isHidden c = false := by
  decide +kernel

private theorem oneLine_plain (s : String) :
    ∀ c ∈ (oneLine s).toList, isLineBreak c = false ∧ isHidden c = false := by
  intro c hc
  simp only [oneLine, String.toList_ofList, List.mem_flatMap] at hc
  obtain ⟨d, -, hd⟩ := hc
  by_cases h : isLineBreak d = true
  · simp only [h, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hd
    by_cases k : isHidden d = true
    · simp only [k, ↓reduceIte] at hd
      exact escaped_plain _ (List.contains_iff_mem.1 k) c hd
    · simp only [k, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hd
      subst hd
      exact ⟨by simpa using h, by simpa using k⟩

/-- **A line of the text report contains no line break.**

**文の報告の 1 行（`oneLine` を通したもの）は、行を改める文字を含まない。**

変数:
* `s` — 報告の 1 行にする文。例: 作成者の覚え書きを含む行 -/
theorem oneLine_no_break (s : String) : ∀ c ∈ (oneLine s).toList, isLineBreak c = false :=
  fun c hc => (oneLine_plain s c hc).1

/-- **A line of the text report contains no character that changes the display without being seen.**

**文の報告の 1 行は、見えないまま表示を変える文字（端末の制御、文字の向きの制御）を含まない。**

変数:
* `s` — 報告の 1 行にする文。例: ESC を含む、作成者の理由の文 -/
theorem oneLine_no_hidden (s : String) : ∀ c ∈ (oneLine s).toList, isHidden c = false :=
  fun c hc => (oneLine_plain s c hc).2

def bullet (xs : List String) : List String :=
  if xs.isEmpty then ["  (none)"] else xs.map ("  - " ++ ·)

def checkWord : Check → String
  | .yes => "yes"
  | .no => "no"
  | .failed d => "no answer (" ++ d ++ ")"

/-! ### Why a theorem is not a proof of its goal -/

/-- 意味: 2 つの行の並びを先頭から比べて、最初に違う行（番号、1 つ目の行、2 つ目の行）。同じなら「なし」。
`n` は先頭の行の番号。 -/
def firstDifference : Nat → List String → List String → Option (Nat × String × String)
  | _, [], [] => none
  | n, a :: as, b :: bs => if a = b then firstDifference (n + 1) as bs else some (n, a, b)
  | n, a :: _, [] => some (n, a, "")
  | n, [], b :: _ => some (n, "", b)

/-- 題名: 最初に違う行が見つからないのは、2 つの行の並びが同じときに限る

変数:
* `n` — 先頭の行の番号
* `as` — 1 つ目の行の並び
* `bs` — 2 つ目の行の並び -/
theorem firstDifference_none (n : Nat) (as bs : List String) :
    firstDifference n as bs = none ↔ as = bs := by
  induction as generalizing n bs with
  | nil => cases bs <;> simp [firstDifference]
  | cons a as ih =>
    cases bs with
    | nil => simp [firstDifference]
    | cons b bs =>
      by_cases h : a = b
      · simp [firstDifference, h, ih]
      · simp [firstDifference, h]

/-- 意味: 違う 2 行を、違いの始まる少し前から、長すぎないように切り出して並べた文。 -/
def differenceShown (a b : String) : String :=
  let same := ((a.toList.zip b.toList).takeWhile fun x => x.1 == x.2).length
  let start := same - 40
  let cut (s : String) : String :=
    let rest := s.toList.drop start
    (if start = 0 then "" else "…") ++ String.ofList (rest.take 160) ++ (if rest.length ≤ 160 then "" else "…")
  "`" ++ cut a ++ "`; this run: `" ++ cut b ++ "`"

/-- 意味: プロジェクトに在る証明目標のモジュールが、今回の実行のものかどうかを述べる文。違えば、最初の
違いと、することを書く。`columnsFirst` は、出力の列も違うので、先に列を直すかどうか。 -/
def goalsModuleText (columnsFirst : Bool := false) : Option GoalsOnDisk → String
  | none => "The goals module that flowtract.toml names is not among the sources of the project. flowtract instruct --task prove writes it, with --out naming the directory of the module."
  | some ⟨m, none⟩ => "The goals module `" ++ m ++ "` of the project is the one this run generates."
  | some ⟨m, some (n, a, b)⟩ =>
    "STALE GOALS: the goals module `" ++ m ++ "` of the project is not the one this run generates. First difference, line " ++
      toString n ++ ": in the project " ++ differenceShown a b ++
      ". The compiled SQL, the requirement system, the declared schemas or the version of Flowtract changed since it was generated, or it was edited. " ++
      (if columnsFirst then "First correct the output columns, which differ too (the SQL, or the stated columns if they are wrong). Then run" else "Run") ++
      " `flowtract instruct --task prove` with the pipeline options of this run and `--out <the directory of that module>`, then adapt the proofs whose goals changed"

/-- The limit of Lean the goals module of this run met, read from what the build printed.

意味: ビルドの出力 `said` が、証明目標のモジュール `module` そのものについて、Lean の上限で終わったと述べているとき、その上限の名前。モジュールのファイルの
エラーの行に、再帰の深さか計算時間の上限の文があるとき、または、できなかったものの一覧にそのモジュールがあり、スタックがあふれたと書かれているとき。
どちらも無ければ「なし」。証明のモジュールのエラーは、作者が直すものなので、ここには入らない。 -/
def goalsLimit? (module said : String) : Option String :=
  let lines := (said.replace "\\" "/").splitOn "\n"
  let file := module.replace "." "/" ++ ".lean:"
  let has (l w : String) : Bool := (l.splitOn w).length > 1
  let onGoals := lines.filter fun l => l.startsWith "error: " && has l file
  if onGoals.any (has · "maximum recursion depth") then some "the depth of recursion (maxRecDepth)"
  else if onGoals.any (has · "(deterministic) timeout") then some "the time for one definition (maxHeartbeats)"
  else if lines.any (·.trimAscii.copy == "- " ++ module) && lines.any (has · "Stack overflow detected") then some "the size of the stack"
  else none

/-- 意味: 今回の証明目標のモジュールを Lean が読み切れなかったことを、大きさとともに述べる文。上限の名前と、モジュールの文字数、モデルのノードの数を書く。 -/
def goalsTooLargeText (i : Input) (module source limit : String) : String :=
  "the goals module `" ++ module ++ "`, which Flowtract generated for this run, is too large for Lean: Lean reached a limit, " ++ limit ++
  ", while it read the module (" ++ toString source.length ++ " characters; the model has " ++ toString ((i.model.plain?.map (·.nodes.length)).getD i.model.nodes.length) ++
  " tables and views). Nothing was verified. This says nothing about the SQL, the requirements or the proofs, and no change of the proofs helps. " ++
  "What can help: a final table with a smaller dependency closure, or statements with fewer columns, branches or constants"

/-- 意味: 比べた結果、プロジェクトの証明目標のモジュールが今回のものと違うか。 -/
def staleGoals (i : Input) : Bool := (i.aids.goals.bind (·.difference)).isSome

/-- 意味: 目標が述べる要件の文を持つ命題の名前（「R-01.positive の目標」と補うため。同じ文を
持つものはすべて）。無ければ空。 -/
def goalOwner (i : Input) (g : GoalTerm) : String :=
  let owners : List Spec.Proposition := match g with
    | .post s _ | .success s _ => i.system.propositions.filter (·.statement == s)
    | .run _ => i.system.runProposition.toList
    | _ => []
  if owners.isEmpty then "" else " (the goal of " ++ ", ".intercalate (owners.map (·.id)) ++ ")"

/-- 意味: 前提の並びだけが違う目標に添える文。どの役割の定理にも当てはまる。 -/
def sameAssumptions : String := ". The list of assumptions has to be exactly the one of the goal, in that order: a proof that uses assumptions names them in the field `used` of its evidence item (`used := [``<assumption>, …]`; without the field: none)"

/-- Why a theorem the kernel accepted is not a proof of its goal, as far as the type of the
theorem was read (`Aids.states`).

意味: カーネルが受理した定理が、求める目標の証明でない理由。定理の型が述べる目標を読めたときは、それが
同じ目標を別のモデルについて述べたものか、別の目標かを分けて述べる。 -/
def mismatchText (i : Input) (f : TheoremFact) : String :=
  match i.aids.states.lookup f.name with
  | some g =>
    if g = f.goal then
      "it states this goal for another model than the one of this run (" ++
        (if staleGoals i then "the goals module is stale" else "the model its type names is not the one this run generates") ++ ")"
    else "it states " ++ i.goalLean g ++ goalOwner i g ++ "; the goal is " ++ i.goalLean f.goal ++
      (match g, f.goal with
        | .post s _, .post s' _ | .success s _, .success s' _ => if s == s' then sameAssumptions else ""
        | .run _, .run _ | .sat _, .sat _ => sameAssumptions
        | _, _ => "") ++
      ". Whether its model is the one of this run was not compared"
  | none => "its type was not recognised as a goal (Flowtract.Verify.postGoal, successGoal, runGoal, satGoal, satShown); the goal is " ++
      i.goalLean f.goal

/-- 意味: カーネルが受理したが、求める目標の証明ではなかった定理か。 -/
def TheoremFact.otherGoal (f : TheoremFact) : Bool := f.replayed == .yes && f.typeMatches == .no

/-- 意味: 証拠の中に、求める目標の証明ではない定理があるか。 -/
def anyOtherGoal (i : Input) : Bool :=
  (entries i).any fun en => match en.fact with
    | some f => (if en.evidence.counterexample.isSome then [f.proof]
        else f.proof :: f.witness :: f.usedWitness.toList).any (·.otherGoal)
    | none => false

/-- 意味: 仕様が述べる出力の列と SQL の出力の列に、名前・型・数のどれかの違いがあるか。 -/
def columnsDiffer (i : Input) : Bool :=
  match i.system.outputColumns i.consts, outputColumnsOf i.translation i.translation.target with
  | some s, some a => columnDifferences s a != []
  | _, _ => false

/-- What is said once about the goals module and the theorems that do not prove their goals; empty when the
module is the one of this run and there is no such theorem.

意味: 証明目標のモジュールが古いとき（いつも）と、目標の証明でない定理があるときに、1 度だけ述べる文。どちらも
無ければ空。ほかの対象についての証拠を使わなかったときは、その件数も述べる。 -/
def goalsNotes (i : Input) : List String :=
  (if staleGoals i || anyOtherGoal i then [goalsModuleText (columnsDiffer i) i.aids.goals] else []) ++
  (if anyOtherGoal i then ["If a goal of this run does not hold, write a counterexample instead of a proof."] else []) ++
  (if i.aids.elsewhere = 0 then [] else
    [toString i.aids.elsewhere ++ " item(s) of evidence are about other targets of the project and were not used in this run."])

/-- What the fact table says is wrong with one named theorem, in words; empty when the
theorem is accepted for its goal and depends on allowed axioms only.

意味: 名前で挙げた定理 1 つについて、事実の表が述べている不都合を言葉にしたもの（`role` は、その定理の
役割の呼び名）。目標の定理として受理され、認められた公理だけに依存していれば空。 -/
def factProblems (i : Input) (role : String) (f : TheoremFact) : List String :=
  let name := "`" ++ f.name.toString ++ "`"
  if f.name == .anonymous then [noWitnessText] else
  if !f.present then [role ++ " " ++ name ++ " is not in the compiled project"] else
    (match f.replayed with
      | .yes => []
      | .no => [role ++ " " ++ name ++ " was not accepted by the Lean kernel in the second check"]
      | .failed d => [role ++ " " ++ name ++ ": the check gave no answer (" ++ d ++ ")"]) ++
    (match f.replayed, f.typeMatches with
      | .yes, .no =>
        -- the right goal for another model, while the goals module is stale and the SQL gives other columns: both
        -- causes are said once elsewhere; every other fault of the theorem is named
        if columnsUnusable i && staleGoals i && i.aids.states.lookup f.name = some f.goal then [] else
        [role ++ " " ++ name ++ " does not prove the goal of this run: " ++ mismatchText i f]
      | .yes, .failed d => [role ++ " " ++ name ++ ": the comparison of its type with the goal gave no answer (" ++ d ++ ")"]
      | _, _ => []) ++
    (if f.clean then [] else
      [role ++ " " ++ name ++ " depends on axioms that are not allowed: " ++
        ", ".intercalate ((f.axioms.filter fun a => !allowedAxioms.contains a).map (·.toString))])

/-- The lines of a stated cause in the text report. -/
def causeLines (i : Input) (confirmed : Bool) (cx : Counterexample) (c : GoogleSql.Core.NodeCause) : List String :=
  [(if confirmed then "          cause CONFIRMED by the kernel (one cause, not the only possible one): "
     else "          cause stated by the author (NOT confirmed): ") ++
      "node " ++ c.node ++ "; " ++ placeText (cx.model i.model) (fun n => (tableColumnsOf i cx.case n).1) (statementColumns i cx.case c.node).1 ((failingMerge i cx).map (·.table)) cx c ++
      (if c.at_.row.isEmpty then "" else "; row (" ++ ", ".intercalate (c.at_.row.map cellText) ++ ")") ++
      (if GoogleSql.Tree.isKeyed c.node then "; found: " else "; error: ") ++
        if (failingMerge i cx).isSome then mergeErrorText else causeWords ((cx.planOf (cx.model i.model) c.node).bind (·.at c.at_.path)) c]

def tableLines (indent : String) (columns : List String) (t : Table) : List String :=
  [indent ++ "columns: " ++ (if columns.isEmpty then "(by position)" else ", ".intercalate columns)] ++
  (if t.isEmpty then [indent ++ "(no rows)"] else
    t.map fun r => indent ++ "row: " ++ ", ".intercalate (r.map valueText))

/-- 意味: 文の報告での、失敗した MERGE の行。 -/
def mergeLines (f : FailingMerge) : List String :=
  match f.clash with
  | none => ["          " ++ mergeRowsText false]
  | some k =>
    ["          rows of this failure (computed by Flowtract from the data, NOT confirmed by the kernel)" ++ (if f.keys.isEmpty then "" else ", matched by " ++
        ", ".intercalate (f.keys.map fun x => x.1 ++ " = " ++ x.2.1 ++ " of the source = " ++ valueText x.2.2)) ++ ":",
      "            the row of " ++ f.table ++ " before the MERGE:"] ++ tableLines "              " f.columns.1 [k.row] ++
      ["            the " ++ toString k.partners.length ++ " rows of the source that match it:"] ++ tableLines "              " f.source.1 k.partners

/-- 意味: 失敗した MERGE の、早い評価との関係を、短く言ったもの。 -/
def mergeWord : Option Bool → String
  | some true => "certain for the rows shown above; it does not rest on an early evaluation"
  | some false => "possible: the documentation of BigQuery does not settle whether a MERGE fails for these rows; it does not rest on an early evaluation"
  | none => "possible: whether it is certain is not known"

/-- 意味: 条件の評価の位置についての主張を、短く言ったもの。意味は、報告の反例についての注意（`counterexampleNotes`）にある。 -/
def referenceWord : Reference → String
  | .written => "in the written order"
  | .early => "may rest on an early evaluation"

/-- **What holds of every counterexample of the report, said once**: each text only if a counterexample of this report calls for it.

意味: 報告の反例に共通する注意。反例ごとには繰り返さず、1 度だけ書く。当てはまる反例があるものだけを書く。 -/
def counterexampleNotes (i : Input) : List String :=
  let cxs := (entries i).filterMap fun en => if en.refutes then en.fact.bind (·.counterexample) else none
  let note (head : String) (p : Counterexample → Bool) (text : String) : List String := if cxs.any p then ["  - " ++ head ++ ": " ++ text] else []
  let fails (cx : Counterexample) : Bool := match cx.shown with | .failure _ => true | .success _ => false
  let written (cx : Counterexample) : Bool := cx.reference == .written
  let merges (cx : Counterexample) : Bool := (failingMerge i cx).isSome
  let early (cx : Counterexample) : Bool := !written cx && !merges cx
  let ends (r : Option Bool) (cx : Counterexample) : Bool := (failingMerge i cx).any fun f => f.clash.map (·.certain) == r
  if cxs.isEmpty then [] else
  ["", "About the counterexamples of this report (said once; \"below\" and \"here\" mean the data printed with a counterexample):"] ++
    note "what it is" (fun _ => true) counterexampleScope ++
    note "its input" (fun _ => true) realizabilityText ++
    note "its run" (fun _ => true) i.contextText ++
    note "in the written order" written (referenceText .written) ++
    note "may rest on an early evaluation" early (referenceText .early) ++
    note "the SQL, for a successful run in the written order" (fun cx => written cx && !fails cx) inSqlSuccess ++
    note "the SQL, for a failing run in the written order" (fun cx => written cx && fails cx && inSqlText i cx != inSqlKey) inSqlFailure ++
    note "the SQL, for a run in the written order that breaks a declared key" (fun cx => written cx && fails cx && inSqlText i cx == inSqlKey) inSqlKey ++
    note "the SQL, for a run that may rest on an early evaluation" early inSqlEarly ++
    note "a failing MERGE" (fun cx => (failingMerge i cx).any (·.clash.isSome)) (mergeRowsText true) ++
    note "a failing MERGE that is certain" (ends (some true)) (mergeEvaluationText (some true)) ++
    note "a failing MERGE that the documentation leaves open" (ends (some false)) (mergeEvaluationText (some false)) ++
    note "a failing MERGE without rows" (ends none) (mergeEvaluationText none) ++
    note "the SQL, for a failing MERGE" merges mergeSqlText ++
    note "a confirmed cause" (·.cause.isSome) (causeScope ++ " " ++ namesScope) ++
    note "no cause" (fun cx => fails cx && cx.cause.isNone) noCauseText ++
    note "rows that appeared or are gone" (fun cx => (cx.change i.model).isSome) changeText ++
    note "values of functions" (!·.builtins.isEmpty) assumedValuesText ++
    note "answers of external processing" (!·.answers.isEmpty) assumedAnswersText

/-- The lines of the data of a counterexample in the text report.

意味: 文の報告での、反例のデータの行。入力テーブルごとの列と行、提示された結果、作成者の覚え書き。 -/
def dataLines (i : Input) (confirmed : Bool) (cx : Counterexample) : List String :=
  (if i.model.states.isEmpty then [] else ["        case: " ++ "; ".intercalate (i.model.states.map fun t =>
    t.table ++ (if (cx.case t.table).present then " exists before the run" else " does not exist yet") ++
      (if (cx.case t.table).refresh then ", full refresh" else ""))]) ++
  cx.inputs.flatMap (fun x =>
    ["        " ++ (if i.model.states.any (·.table == x.1) then "table before the run " else "input table ") ++ x.1 ++ " (the columns of the value model, in declared order):"] ++
      ((readBy i cx.case x.1).map ("          read by: " ++ ·)).toList ++
      tableLines "          " (((i.before x.1).map keptNames).getD []) x.2) ++
  cx.days.map (fun d => "        day of the run of " ++ d.1 ++ ": " ++ dateText d.2) ++
  cx.times.map (fun d => "        beginning of the run of " ++ d.1 ++ ": " ++ timestampText d.2) ++
  (if cx.builtins.isEmpty then [] else ["        values of functions (assumed, not observed):"]) ++
  cx.builtins.map (fun x => "          " ++ builtinValueLine x) ++
  (if cx.answers.isEmpty then [] else ["        answers of external processing (assumed, not observed):"]) ++
  cx.answers.flatMap (fun x =>
    ["          " ++ calleeName x.callee ++ " in node " ++ x.node ++
        (if x.consts.isEmpty then "" else ", with the constants (" ++ ", ".intercalate (x.consts.map valueText) ++ ")") ++ ", for the rows"] ++
      tableLines "            " [] x.rows ++
      (match x.answer with
        | some t => ["          answers"] ++ tableLines "            " [] t
        | none => ["          fails"])) ++
  (match cx.shown with
    | .success t =>
      ["        result of the run in the formal model: success; the table " ++ i.translation.target ++ " is:"] ++
        tableLines "          " (targetColumns i) t ++
        (match cx.change i.model with
          | some c =>
            ["        rows that appeared in this run (" ++ toString c.kept.length ++ " rows stayed):"] ++ tableLines "          " (targetColumns i) c.added ++
              ["        rows that are gone after this run:"] ++ tableLines "          " (targetColumns i) c.removed
          | none => [])
    | .failure e =>
      ["        result of the run in the formal model: " ++ if cx.keyCheck (cx.model i.model) == some true then brokenKeyText
          else "FAILURE is possible, by " ++ (if (failingMerge i cx).isSome then mergeErrorText else errorText e) ++
            " (such a run has no successful result; what statements before the failing one wrote may stay, except inside a transaction that is rolled back)"] ++
        (match cx.cause with
          | some c => causeLines i confirmed cx c ++ (failingMerge i cx).elim [] mergeLines
          | none => ["          (the data state no cause, so none is confirmed)"]) ++
        ((cx.ownCheck (cx.model i.model)).map fun b => "          NOTE: " ++ ownCheckText b).toList) ++
        ((cx.keyCheck (cx.model i.model)).map fun b => "          NOTE: " ++ keyCheckText b).toList ++
  branchLines i cx ++
  (match failingMerge i cx with
    | some f => ["        the failure of the MERGE is " ++ mergeWord (f.clash.map (·.certain))]
    | none => match cx.reference with
      | .written => [(if confirmed then "        evaluation (CONFIRMED): " else "        evaluation (stated by the author, NOT confirmed): ") ++ referenceWord .written]
      | .early =>
        ["        evaluation: the data do not claim the evaluation in the written order" ++ if orderOf i cx == some true then "" else "; the run " ++ referenceWord .early,
          "        order of evaluation (computed by Flowtract, NOT confirmed by the kernel): " ++ orderText (cx.shown.fails) (orderOf i cx)]) ++
  (if cx.note.isEmpty then [] else
    ["        note of the author (an explanation, NOT checked by Flowtract): " ++ cx.note])

/-- The lines of a counterexample candidate in the text report: confirmed with its data,
or not confirmed with what is wrong. A candidate that is not confirmed is never called a
counterexample.

意味: 文の報告での、反例の候補 1 件の行。確認されたものはデータとともに、確認されなかったものは
不都合とともに書く。確認されなかった候補を「反例」と呼ぶことは無い。 -/
def candidateLines (i : Input) (en : Entry) : List String :=
  let data := (en.evidence.counterexample.map (·.toString)).getD ""
  let key := (en.evidence.proposition, en.evidence.kind)
  let run := isRunKey key || en.evidence.kind == .success
  let t := findText i.system key
  if en.refutes then
    ["      counterexample CONFIRMED in the formal model (not a reproduction on BigQuery): data `" ++ data ++ "`, theorem `" ++ en.evidence.proof.toString ++ "`",
     "        violated: " ++ (if isRunKey key then "requirement " ++ Spec.normalExecutionId ++ " (" ++ runTitle ++ "), which Flowtract adds"
        else match t with
          | some x => "requirement " ++ x.requirement ++ " (" ++ x.title ++ "); condition: " ++ x.condition ++
""
          | none => "the proposition " ++ key.1),
     "        expected: " ++ (if run then expectedRun else expectedPost ++
        ((t.map fun x => ": " ++ titled i x.proposition.statement.toString).getD "")),
     "        reason: " ++ (if run then runReason i en else reasonPost),
     "        final table: " ++ i.translation.target ++ "; input tables upstream: " ++
        ", ".intercalate (i.model.inputs.map (·.table)) ++ "; dependency closure: " ++
        ", ".intercalate (i.translation.nodes.map (·.name)),
     "        confirmed by the Lean kernel: the theorem proves " ++
        ((en.expected.map fun x => i.goalLean x.proof).getD "") ++
        " (`" ++ (if i.plain then "model" else "program") ++ "` is the model of this run); allowed axioms only",
     "        premises that hold on the input: the declared schemas of " ++
        ", ".intercalate (i.model.inputs.map (·.table)) ++
        " (every row is one the declared table can hold); stated assumptions (" ++
        (if isRunKey key then "all the requirement system states" else "the common ones and the individual ones of this proposition") ++ "): " ++
        (match en.expected.map (·.proof) with
          | some (.postRefutes _ as _) | some (.runRefutes as _) =>
            if as.isEmpty then "(none stated)" else titledText i as
          | _ => "")] ++
    (if (t.map (·.proposition.statement.toString)).any (openNames i) then ["        names of tables: " ++ openNamesText] else []) ++
    ((unreadNote i (t.map (·.proposition.statement.toString))).map ("        table not read: " ++ ·)).toList ++
    (match en.fact.bind (·.counterexample) with
      | some cx =>
        dataLines i true cx
      | none => [])
  else
    ["      counterexample candidate NOT CONFIRMED (it is not a counterexample; nothing follows from it about the requirement or the SQL): data `" ++
        data ++ "`, theorem `" ++ en.evidence.proof.toString ++ "`"] ++
    (candidateProblems i en).map ("        problem: " ++ ·)

/-- What is wrong with one item of evidence, in words: a proof with its satisfiability theorems, or a
counterexample candidate.

意味: 証拠 1 件についての不都合を言葉にしたもの。証明なら、証明と充足可能性の定理について、反例の候補なら、
その候補について。 -/
def entryProblems (i : Input) (en : Entry) : List String :=
  if en.evidence.counterexample.isSome then (if en.refutes then [] else candidateProblems i en) else
  match en.fact with
  | none => []
  | some f =>
    factProblems i "the proof" f.proof ++ factProblems i "the satisfiability theorem" f.witness ++
      (match f.usedWitness with
        | some w => factProblems i "the satisfiability theorem of the used assumptions" w
        | none => [])

/-- 意味: 証明は、この実行の目標の証明として受理され、足りないのが充足可能性の定理だけである証拠か。定理が挙がっていないときも、挙げた定理が受理されないときも含む。 -/
def onlyWitnessMissing (i : Input) (en : Entry) : Bool :=
  en.evidence.counterexample.isNone && (match en.fact with
    | some f => (factProblems i "" f.proof).isEmpty && !(factProblems i "" f.witness).isEmpty
    | none => false)

/-- The lines of one item of evidence in the text report: the theorems it names and what
was established about each.

意味: 文の報告での、証拠 1 件の行。挙げた定理と、それぞれについて確かめた事実。 -/
def entryLines (i : Input) (en : Entry) : List String :=
  if en.evidence.counterexample.isSome then candidateLines i en else
  let one (role : String) (f : TheoremFact) : List String :=
    if f.name == .anonymous then ["      " ++ role ++ ": none given"] else
    ["      " ++ role ++ " `" ++ f.name.toString ++ "`: in the project " ++ (if f.present then "yes" else "no") ++
      "; accepted by the kernel " ++ checkWord f.replayed ++
      "; it proves the goal of this run " ++ checkWord f.typeMatches ++
      "; axioms: " ++ (if f.axioms.isEmpty then "none" else ", ".intercalate (f.axioms.map (·.toString))) ++
      (if f.clean then "" else " (NOT ALLOWED)")]
  match en.fact with
  | none => ["      evidence naming `" ++ en.evidence.proof.toString ++ "`: nothing was asked about it"]
  | some f =>
    one "proof" f.proof ++ one "satisfiability theorem" f.witness ++
      (match f.usedWitness with
        | some w => one "satisfiability theorem of the used assumptions" w
        | none => []) ++
    (witnessShown i en).toList.map (fun k => "      what the satisfiability theorem shows: " ++ witnessRowsText k) ++
    (entryProblems i en).map ("      problem: " ++ ·)

def namesText (ns : List Lean.Name) : String :=
  if ns.isEmpty then "(none)" else ", ".intercalate (ns.map (·.toString))

/-- 意味: 命題の行の「証明されていない」に添える文。証明は受理され、出力の列だけが違うときに、そのことを述べる。 -/
def onlyColumnsNote (row : ObligationRow) : String :=
  if row.reasons = [.outputColumns] then " (its proof was accepted; only the output columns of the SQL differ)" else ""

/-- 意味: 受理された証明が仮定に持つ前提 1 つの、名前と出どころ。 -/
def usedText (u : UsedAssumption) : String :=
  u.assumption.1 ++ (match u.origin with
    | some .author | none => ""
    | some o => " [" ++ originText o ++ "]")

def obligationLines (i : Input) (row : ObligationRow) : List String :=
  let t := findText i.system row.key
  let own := (entries i).filter fun en => (en.evidence.proposition, en.evidence.kind) == row.key
  ["  " ++ row.key.1 ++ " [" ++ kindName row.key.2 ++ "]: " ++
      (match row.result with
        | .proved => "PROVED (under the assumptions listed for it)"
        | .notProved => "NOT PROVED" ++ onlyColumnsNote row
        | .refuted => "COUNTEREXAMPLE (in the formal model: the requirement is violated; see the confirmed counterexample below)"),
   "      condition " ++ ((t.map (·.label)).getD "") ++ ": " ++ ((t.map (·.condition)).getD "(not found in the requirement system)"),
   "      statement: " ++ ((t.map fun x => titled i x.proposition.statement.toString).getD row.statement),
   "      stated assumptions: common: " ++ namesText i.system.commonAssumptions ++ "; individual: " ++
      namesText ((t.map (·.proposition.assumptions)).getD [])] ++
  (if (t.map (·.proposition.statement.toString)).any (namesMoment i) then ["      moment of the run: " ++ Translate.momentStatementText ++ (t.map (·.proposition.statement.toString)).elim "" (momentsText i)] else []) ++
  (if (t.map (·.proposition.statement.toString)).any (openNames i) then ["      names of tables: " ++ openNamesText] else []) ++
  ((unreadNote i (t.map (·.proposition.statement.toString))).map ("      table not read: " ++ ·)).toList ++
  (match row.result, row.key.2 with
    | .proved, .post => ["      scope: " ++ postScope]
    | _, _ => []) ++
  coverageLines row.coverage ++ batchLines i ++
  row.reasons.map (fun x => "      reason: " ++ rowReasonText i row x) ++
  own.flatMap (entryLines i) ++
  (if row.used.isEmpty then [] else
    ["      assumptions among the hypotheses of the accepted proof (listed because they are hypotheses of the proved goal, not because the proof needs them): " ++
      ", ".intercalate (row.used.map usedText)])

/-- The lines of normal execution in the text report.

意味: 文の報告での、正常実行の保証の行。結果、何を述べる命題か、証明目標、理由、証拠が挙げた定理に
ついての事実、受理された証明が仮定に持つ前提。 -/
def runLines (i : Input) (row : ObligationRow) : List String :=
  let own := (entries i).filter fun en => (en.evidence.proposition, en.evidence.kind) == row.key
  ["  " ++ row.key.1 ++ " [" ++ kindName row.key.2 ++ "]: " ++
      (match row.result with
        | .proved => "PROVED (under the assumptions listed for it)"
        | .notProved => "NOT PROVED" ++ onlyColumnsNote row
        | .refuted => "COUNTEREXAMPLE (in the formal model: a run that is not a success is permitted; see the confirmed counterexample below)"),
   "      what it says: " ++ runScope,
   "      goal: " ++ i.goalLean (.run (runStated i.system))] ++
  (if (keyedNodes i).isEmpty then [] else ["      declared keys (" ++ ", ".intercalate (keyedNodes i) ++ "): " ++ keyedText]) ++
  ["      stated assumptions (all): common: " ++ namesText i.system.commonAssumptions ++
      "; individual (of every proposition): " ++ namesText i.system.runAssumptions,
   "      " ++ runAssumptionsText] ++
  (passedStatements i).map (fun p => "      not covered: " ++ p.1 ++ ": " ++ p.2) ++
  coverageLines row.coverage ++ batchLines i ++
  ["      failures by kind: " ++ failureKindsText] ++ ([FailureKind.written, .early].map fun k => "        " ++ k.text ++ ": " ++ (failureState i row k).text) ++
  (match row.result with
    | .proved => []
    | .refuted => []
    -- with an accepted proof and other output columns there is nothing to do about normal execution
    | .notProved => if row.reasons = [.outputColumns] then [] else ["      to do: " ++ (if own.any (onlyWitnessMissing i) then noWitnessTodo else runUnprovedText) ++ "."]) ++
  row.reasons.map (fun x => "      reason: " ++ rowReasonText i row x) ++
  own.flatMap (entryLines i) ++
  (if row.used.isEmpty then [] else
    ["      assumptions among the hypotheses of the accepted proof (listed because they are hypotheses of the proved goal, not because the proof needs them): " ++
      ", ".intercalate (row.used.map usedText)])

/-- A statement shared with the documents of `read` and `translate`, with the references
to members of those documents put in words (the text report has no such members).

意味: `read` と `translate` の文書と共有している文を、文の報告用に、文書の項目名への参照を言葉に
置き換えたもの（文の報告には、その項目名が無い）。文の内容は変えない。 -/
def inWords (s : String) : String :=
  (s.replace " (identity.analyzer)" " (identified under \"Analyzer module\" above)").replace
    " (outsidePremises)" " (listed under the outside premises)"

def premiseText : OutsidePremise → String
  | .noInterference _ => Adapter.noInterferencePremise
  | .standardUpdate => Adapter.standardStatementsPremise
  | .existingSchema e => existingSchemaText e
  | .inputSchema t => Translate.inputSchemaStatement t

/-- 意味: 文の報告で、信頼境界の題名の前に書く行。 -/
def trustHead : String :=
  "What this verification rests on and cannot establish, by title. In full: trustBoundary of --format json, by these numbers. In outline: docs/verify-guide.md, chapter 8."

/-- 意味: 信頼していることのうち、プロジェクトの人が確かめたり、決めたりできることの題名。文の報告では、これらを先に書く。 -/
def trustOfProject : List String :=
  [ "That the real external functions, models and services satisfy their contracts",
    "That a program that makes a table (Python, own materialization, compiled at run time) satisfies the contract of that table",
    "That BigQuery stores no NULL array, no array with a NULL element and no -0.0 in a table (a view can show them), and that no requirement needs 0.0 and -0.0 told apart",
    "That the framework sends the statements that were translated, which no compiled artifact holds",
    "That dbt adds the filter of a microbatch as Flowtract writes it; which batches ran is not known",
    "The code of the project and of its packages, which runs without a sandbox, and the programs of this machine",
    "That the assumptions can hold together also for input tables with rows, where the report does not say so",
    "That the requirements are the right ones, and that their Lean statements say what was intended: people judge it",
    "That the real input tables and existing tables are as declared or derived, views among the inputs included",
    "That the compiled artifacts are what production runs, and the other facts about production that are not established" ]

#guard trustOfProject.all ((Translate.trustTitled ++ trustTitled).map (·.1)).contains

/-- 意味: 文の報告での、信頼境界の 1 つの部分。見出しと、番号の付いた題名。番号は、JSON の報告が全文を挙げる順である。 -/
def trustPart (head : String) (ofProject : Bool) : List String :=
  head :: (((Translate.trustTitled ++ trustTitled).zipIdx.filter fun x => trustOfProject.contains x.1.1 == ofProject).map fun x =>
    "    " ++ toString (x.2 + 1) ++ ". " ++ x.1.1)

/-- 意味: 文の報告での、信頼境界の行。人が確かめたり決めたりできることを先に、残りを後に書く。 -/
def trustLines : List String :=
  trustPart "  What people of the project can look at or decide:" true ++ trustPart "  Flowtract, its tools, and BigQuery itself:" false

/-- 意味: 前提 1 件が述べる事実。カタログと同じ規則で、JSON の値から決める。 -/
def PrintedPremise.topic (p : PrintedPremise) : ModelConditions.Topic := ModelConditions.topicOf (ModelConditions.entryOf p.toJson)

/-- 意味: 外部の前提を、事実ごとにまとめたもの。 -/
def premiseGroups (ps : List PrintedPremise) : List (ModelConditions.Topic × List PrintedPremise) := ModelConditions.grouped (·.topic) ps

/-- 意味: 前提が、名前を挙げて述べるテーブル。列や文と並べて挙げるもの（`PrintedPremise.lines`）は、ここには無い。 -/
def PrintedPremise.tables : PrintedPremise → List String
  | .premise (.noInterference ts) => ts
  | .clock ts | .reading _ ts | .inputsUnchanged ts | .rowsVisible ts => ts
  | _ => []

/-- **What a premise asks people to confirm.** The text of the premise in the JSON report is `lead` and then these asks with their explanations
(`PrintedPremise.text_json`); the text report prints the asks without the explanations.

`lead` asks for nothing: it names the table (and the columns of an existing one), which the text report prints before the asks (`own`).

意味: 前提 1 件が、確認するよう求めることの一覧。JSON の報告の文も、文の報告の行も、これから作る。 -/
def PrintedPremise.asks : PrintedPremise → List Ask
  | .premise (.noInterference _) => Adapter.noInterferenceAsks
  | .premise .standardUpdate => Adapter.standardStatementsAsks
  | .premise (.existingSchema _) => Translate.existingAsks
  | .premise (.inputSchema t) => Translate.schemaAsks t
  | .sqlValidity => Translate.sqlValidityAsks
  | .contract constant reader c => Translate.contractAsks constant reader c
  | .environment k _ => [Translate.sizeAsk k]
  | .clock _ => Translate.clockAsks
  | .reading p _ | .statementSuccess _ p => asksOf p
  | .inputsUnchanged _ => Translate.inputsUnchangedAsks
  | .rowsVisible _ => Translate.rowsVisibleAsks

/-- 意味: JSON の報告の文の、確認することより前に書く部分。スキーマの前提だけにあり、何についての前提か（テーブルと列）だけを述べる。文の報告では、同じことを
`own` が書く。 -/
def PrintedPremise.lead : PrintedPremise → String
  | .premise (.existingSchema e) => Translate.existingLead e.table (", ".intercalate (e.columns.map fun c => c.name.getD "(unnamed)" ++ " " ++ c.type.text))
  | .premise (.inputSchema t) => Translate.schemaLead t.table
  | _ => ""

/-- 題名: JSON の報告に載る外部の前提の文は、確認することの一覧から組み立てた全文である

**One list of asks.** So a condition added to a premise is an ask, and the text report prints every ask (`reports_same_premises`).

変数:
* `p` — 報告に書く前提 1 件 -/
theorem PrintedPremise.text_json (p : PrintedPremise) : p.toJson.getStr? "text" = some (p.lead ++ Ask.full p.asks) := by
  cases p with
  | premise p => cases p <;> (simp only [asks, lead, String.empty_append]; rfl)
  | reading t ns => simp only [asks, asksOf_full, lead, String.empty_append]; rfl
  | statementSuccess n t => simp only [asks, asksOf_full, lead, String.empty_append]; rfl
  | _ => simp only [asks, lead, String.empty_append]; rfl

/-- No premise is without an ask. -/
theorem PrintedPremise.asks_ne (p : PrintedPremise) : p.asks ≠ [] := by
  cases p with
  | premise p => cases p <;> first | exact List.cons_ne_nil _ _ | (simp [asks, Translate.schemaAsks, Translate.columnsAsks])
  | reading t _ => exact asksOf_ne t
  | statementSuccess _ t => exact asksOf_ne t
  | _ => exact List.cons_ne_nil _ _

/-- 意味: 前提 1 件の、確認することより前に書く行。スキーマの前提では、テーブルの列。契約の前提では、契約のダイジェスト。 -/
def PrintedPremise.own : PrintedPremise → List String
  | .premise (.inputSchema t) => [t.table ++ ": " ++ ", ".intercalate (t.columns.map (·.text)) ++ "."]
  | .premise (.existingSchema e) => [e.table ++ ": " ++ ", ".intercalate (e.columns.map fun c => c.name.getD "(unnamed)" ++ " " ++ c.type.text) ++ "."]
  | .contract _ _ c => [(contractRef c).1 ++ (if c.made then "." else " (digest " ++ c.digest ++ ").")]
  | _ => []

/-- 意味: 確認すること 1 つの、文の報告での行。ノードの送る文についてなら前にノードの名前を、容量についてなら後ろに、もとになったノードを書く。 -/
def PrintedPremise.askLine (p : PrintedPremise) (a : Ask) : String :=
  match p with
  | .statementSuccess node _ => node ++ ": " ++ a.en
  | .environment _ nodes => a.en ++ " (Because of the SQL of " ++ ", ".intercalate nodes ++ ".)"
  | _ => a.en

/-- 意味: 前提 1 件の、文の報告での行。 -/
def PrintedPremise.lines (p : PrintedPremise) : List String := p.own ++ p.asks.map p.askLine

/-- 意味: 1 つの事実の、文の報告での見出し。呼び名と、関わるテーブル。 -/
def groupHead (g : ModelConditions.Topic × List PrintedPremise) : String :=
  let ts := (g.2.flatMap (·.tables)).eraseDups
  "  - " ++ g.1.nameEn ++ (if ts.isEmpty then "" else " (" ++ ", ".intercalate ts ++ ")") ++ ":"

/-- 意味: 1 つの事実についての前提の、文の報告での行。確認することが 1 つなら見出しの行に続け、2 つ以上なら 1 つずつ行にする。同じことは 1 度だけ書く。 -/
def groupLines (g : ModelConditions.Topic × List PrintedPremise) : List String :=
  match (g.2.flatMap (·.lines)).eraseDups with
  | [l] => [groupHead g ++ " " ++ l]
  | ls => groupHead g :: ls.map ("      - " ++ ·)

/-- 意味: 前提が、このパイプラインの何かを名指しているか。 -/
def PrintedPremise.names : PrintedPremise → Bool
  | .statementSuccess .. | .environment .. => true
  | p => !p.tables.isEmpty

/-- 意味: 事実を挙げる場所。何かを名指す事実は、このパイプラインのところに挙げる。 -/
def groupPlace (g : ModelConditions.Topic × List PrintedPremise) : ModelConditions.Place :=
  if g.2.any (·.names) then .pipeline else g.1.place

/-- 意味: 文の報告で、外部の前提を分ける見出し。 -/
def premiseHeads : List (ModelConditions.Place × String) :=
  [(.pipeline, "  Of this pipeline:"), (.everyRun, "  Of every run:"), (.trusted, "  Trusted, and not to be confirmed run by run:")]

/-- 意味: 1 つの見出しと、その下に書く事実の行。事実が無ければ、見出しも書かない。 -/
def placeLines (ps : List PrintedPremise) (h : ModelConditions.Place × String) : List String :=
  match (premiseGroups ps).filter (groupPlace · = h.1) with
  | [] => []
  | g :: gs => h.2 :: (g :: gs).flatMap groupLines

/-- **The outside premises in the text report**: every fact once, first what differs from pipeline to pipeline.

意味: 文の報告の、外部の前提の行。同じ事実は 1 度だけ書く。説明を含む全文は、JSON の報告にある。 -/
def premiseLines (ps : List PrintedPremise) : List String :=
  premiseHeads.flatMap (placeLines ps)

/-- 意味: 報告の項目 1 件を、文の報告の行にしたもの。対応範囲内で、宣言された未対応の機能も無いノードは、
行を持たない。 -/
def itemLines (i : Input) : ReportItem → List String
  | .proposition row => obligationLines i row
  | .run row => runLines i row
  | .unformalized x => ["  - " ++ (x.label ++ ": " ++ x.text),
      "      " ++ (if x.reason = "" then "why it is not formalized: not stated by the author" else
        "why it is not formalized (the author's words): " ++ x.reason)]
  | .assumption a => ["  - " ++ (match a.use with
      | .needsConfirmation => titled i a.assumption.1 ++ (if (askedTables a).isEmpty then "" else " (tables: " ++ ", ".intercalate (askedTables a) ++ ")") ++
          ((a.origin.map fun o => ": " ++ originText o ++ (if o = .author then "" else " (what to confirm: under the outside premises)")).getD "") ++
          (if (stateTables i a).isEmpty then "" else
            ". About the rows of " ++ ", ".intercalate (stateTables i a) ++ (if (stateGroups i a).all (·.2 == .beforeRun) then " before the run: " else " at the readings meant: ") ++ stateText i a) ++
          (if namesMoment i a.assumption.1 then ". " ++ Translate.momentAssumptionText ++ momentsText i a.assumption.1 else "")
      | _ => titled i a.assumption.1)]
  | .node n => if n.support != .supported || !n.declaredUnsupported.isEmpty then
      ["  - " ++ (n.name ++ ": " ++ supportName n.support)] else []
  | .unmatched u => ["  - " ++ (u.key.1 ++ " [" ++ kindName u.key.2 ++
      "]: the requirement system has no such proposition")]
  | .premise p => p.lines
  | .warning w => ["  - " ++ w.about ++ ": " ++ inWords w.confirm]
  | .unusedContract c => ["  - " ++ (contractRef c).1]
  | .ordering o => ["  - " ++ o.node ++ " after " ++ o.assertion]
  | .unread n d => ["  - " ++ n ++ " after " ++ d]
  | .reading x => ("  - " ++ x.sentence) :: x.lines.map ("      " ++ ·)

/-- One section of the text report: its heading, the kinds of items printed under it, other
lines, and what stands there when there is nothing. -/
structure TextSection where
  head : List String
  kinds : List ItemKind := []
  other : List String := []
  empty : List String := ["  (none)"]

def TextSection.lines (i : Input) (r : Report) (s : TextSection) : List String :=
  let body := s.kinds.flatMap (fun k => (reportItems i r k).flatMap (itemLines i)) ++ s.other
  s.head ++ (if body.isEmpty then s.empty else body) ++ [""]

/-- The lines about the output columns in the text report: the differences first, then every
stated column.

意味: 文の報告の、出力の列の行。食い違いがあればそれを先に、続いて仕様が述べる列を、位置の順に並べる。 -/
def columnLines (stated actual : Option (List OutputColumn)) : List String :=
  (match stated, actual with
    | some s, some a =>
      if columnDifferences s a = [] then ["  The SQL gives exactly these columns: the same names (letter case included), types and order."]
      else "  DIFFERENT IN THE SQL:" :: (columnDifferences s a).map fun d => "  - " ++ differenceText d
    | _, _ => ["  (not compared)"]) ++
  (match stated with
    | some s => s.zipIdx.map fun (c, k) => "  " ++ toString (k + 1) ++ ". " ++ columnText (some c)
    | none => [])

/-- 意味: 出力の列が食い違うときに、受理された証明の数を述べる行。食い違わなければ無い。 -/
def acceptedDespiteColumns (r : Report) : List String :=
  match r.statedColumns, r.sqlColumns with
  | some s, some a =>
    if columnDifferences s a = [] || !r.obligations.any (fun row => row.reasons = [.outputColumns]) then [] else
    ["  The proofs of " ++ toString (r.obligations.filter fun row => row.reasons = [.outputColumns]).length ++ " of " ++
      toString r.obligations.length ++ " propositions (normal execution among them) were accepted; for these the difference of the columns is all that is wrong."]
  | _, _ => []

/-- The sections of the text report that hold its results. -/
def textSections (i : Input) (r : Report) : List TextSection :=
  [{ head := ["Output columns of the final table, as the specification states them:"], other := columnLines r.statedColumns r.sqlColumns ++ acceptedDespiteColumns r },
   { head := ["Propositions:"], kinds := [.propositions]
     empty := if r.obligations.isEmpty then ["  (none: there is nothing to verify)"] else [] },
   { head := ["Normal execution (the requirement " ++ Spec.normalExecutionId ++ ", which Flowtract adds to every requirement system; its author did not write it):"]
     kinds := [.normalExecution]
     other := counterexampleNotes i
     empty := ["  (none: a requirement system without a proposition has nothing to verify)"] },
   { head := ["Conditions written in words without a formal proposition (nothing is claimed for them):"]
     kinds := [.unformalized] },
   { head := ["Stated assumptions (what the two kinds mean: docs/verify-guide.md, chapter 3):",
       "  common (the whole requirement system): " ++ namesText i.system.commonAssumptions,
       "  individual: " ++ (if i.system.runAssumptions.isEmpty then "(none)" else
          "; ".intercalate (i.system.runAssumptions.map fun a =>
            a.toString ++ " (" ++ ", ".intercalate (statedBy i a.toString) ++ ")"))]
     empty := [] },
   { head := ["Assumptions that need confirmation outside Flowtract (a proof established in this run has them among its hypotheses; this does not mean that the proof could not do without them):"]
     kinds := [.needsConfirmation] },
   { head := ["Assumptions stated and not used by a proof established in this run (this does not mean that they hold, nor that they are unnecessary):"]
     kinds := [.unusedAssumptions] },
   { head := ["Assumptions whose use could not be determined:"], kinds := [.undetermined] },
   { head := ["Dependency closure: " ++ closureName r.closure], kinds := [.nodes] },
   { head := ["Nodes outside the dependency closure that were not analysed (information, not a rejection):"]
     other := i.translation.notAnalysed.map fun f => "  - " ++ (f.1 ++ ": " ++ f.2.1 ++ " " ++ f.2.2) },
   { head := ["Evidence that matches no proposition of the requirement system:"], kinds := [.unmatchedEvidence] },
   { head := ["Outside premises (not confirmed by Flowtract; no real environment was read). In full: outsidePremises of --format json. How to confirm each: docs/verify-guide.md, chapter 6.2."]
     other := premiseLines (printedPremises i r) },
   { head := ["Input tables with several readings:"], kinds := [.readings] },
   { head := ["To be confirmed outside Flowtract as well, because of what the compiled artifacts contain (settings, macros, hooks, seeds, snapshots, batches, versions):"]
     kinds := [.readingWarnings] },
   { head := ["Contracts of external processing the results rest on: " ++ (if (contractNames r).isEmpty then "(none)" else
        ", ".intercalate (contractNames r) ++ ". " ++ contractsText)]
     empty := [] },
   { head := ["Contracts of the project that the closure does not call (no premise of this run):"], kinds := [.unusedContracts] },
   { head := ["Nodes that run after an assertion of Dataform:" ++ (if i.translation.ordering.isEmpty then "" else " " ++ orderingText)]
     kinds := [.ordering] },
   { head := ["Declared dependencies the SQL does not read:" ++ (if i.translation.unread.isEmpty then "" else " " ++ unreadText)]
     kinds := [.unreadDependencies] }]

/-- **The lines of the verification report as text.** The first line is `headline`.

意味: 人が読む検証の報告の、行の並び。最初の行は `headline`。結果を書く節は、`reportJson` と同じ項目の
一覧（`reportItems`）から作り、判定を変えない。 -/
def reportLines (i : Input) (g : Origin) (o : Cli.Outcome) : List String :=
  let t := i.translation
  let inModule (m : String) := if m.isEmpty then "" else " (module " ++ m ++ ")"
  let head :=
    [headline t.target o (misread i o), "",
     "Exit code: " ++ toString (Cli.exitCode o), "",
     "Target: " ++ t.target] ++
    (if viewTarget i.translation then ["Scope of a view target: " ++ viewScopeOf i.translation] else []) ++
    ["Requirement systems: the constant " ++ g.systems ++ inModule g.systemsModule ++
       "; evidence: the constant " ++ g.evidence ++ inModule g.evidenceModule,
     "Specification (identification of the requirement system as compiled in this run): " ++ i.specDigest,
     "Compiled artifacts (" ++ toString t.artifacts.length ++ " file(s); option, file, SHA-256):"] ++
    t.artifacts.map (fun a => "  --" ++ a.1 ++ " " ++ (if a.2.1.isEmpty then "(the file named)" else a.2.1) ++ " " ++ a.2.2) ++
    ["Dependency closure: " ++ ", ".intercalate (i.closure.map fun n => n.1 ++ " (" ++ n.2 ++ ")"),
     "Framework, dialect, engine: " ++ t.framework ++ ", " ++ i.dialect ++ ", " ++ i.engine,
     "Declared schemas: " ++ t.constants.schemasSha256,
     "Contracts of external processing: " ++ (match t.constants.contracts with
        | some c => c ++ " (" ++ t.constants.contractsSha256.getD "" ++ ")"
        | none => "(none declared)"),
     "Analyzer module: " ++ t.bundle.moduleSha256 ++ " (descriptor set " ++ t.bundle.descriptorSha256 ++ ")",
     "Semantics digest: project " ++ i.projectSemantics ++ ", tool " ++ i.toolSemantics,
     "Tools: " ++ ", ".intercalate (i.toolVersions.map fun v => v.1 ++ " " ++ v.2), ""] ++
    (match o, goalsNotes i with
      | .verified _, x :: xs => "The goals module of the project:" :: bullet (x :: xs) ++ [""]
      | _, _ => [])
  let body :=
    match o with
    | .verified r => (textSections i r).flatMap (·.lines i r)
    | .input (.artifact d) => ["No proposition was judged.", "Reason: " ++ d, ""]
    | _ => ["No proposition was judged.", ""]
  (head ++ body ++ (trustHead :: trustLines)).map oneLine

/-- 意味: 検証の報告を、人が読む文にしたもの。 -/
def reportText (i : Input) (g : Origin) (o : Cli.Outcome) : String := lines (reportLines i g o)

/-! ## The generated Lean module -/

/-- The name of the definition of a goal inside the generated module: the identifier of
the proposition in guillemets, then the kind.

意味: 生成するモジュールの中での、証明目標の定義の名前。命題の識別子を «» で囲み、種類を続ける。

例: 命題 `R-01.positive` の事後条件は `«R-01.positive».post`。 -/
def goalName (id : String) (kind : ObligationKind) : String :=
  "«" ++ String.ofList (id.toList.map fun c => if c = '»' || c = '\n' || c = '\r' then '_' else c) ++
    "»." ++ kindName kind

/-- 意味: 契約の、値として読み取った部分を Lean のソースにしたもの。 -/
def contractLean (c : ContractDecl) : String :=
  let list (xs : List String) := "[" ++ ", ".intercalate xs ++ "]"
  let types (ts : List SqlType) := list (ts.map fun t => (typeSyn t).lean "")
  let named (fs : List (String × SqlType)) := list (fs.map fun f => "(" ++ leanStr f.1 ++ ", " ++ (typeSyn f.2).lean "" ++ ")")
  let form := match c.form with
    | .scalar ps t => ".scalar " ++ types ps ++ " " ++ (typeSyn t).lean ""
    | .aggregate ps t => ".aggregate " ++ types ps ++ " " ++ (typeSyn t).lean ""
    | .window ps t => ".window " ++ types ps ++ " " ++ (typeSyn t).lean ""
    | .rowwise ps o => ".rowwise " ++ types ps ++ " " ++ named o
    | .table ps o => ".table " ++ types ps ++ " " ++ named o
    | .tables is o => ".tables " ++ list (is.map types) ++ " " ++ named o
  let optNat (n : Option Nat) := match n with
    | some n => "some " ++ toString n
    | none => "none"
  "  { index := " ++ toString c.index ++ ", callee := " ++ (calleeSyn c.callee).lean "" ++ ", form := " ++ form ++
    ", inputs := " ++ list (c.inputs.map leanStr) ++ ", placement := " ++
    (match c.placement with | none => "none" | some .before => "some .before" | some .after => "some .after") ++ ",\n      consts := " ++ types c.consts ++
    ", options := " ++ list (c.options.map leanStr) ++
    ", rows := ⟨" ++ toString c.rows.min ++ ", " ++ optNat c.rows.max ++ "⟩, same := " ++
    (match c.same with
      | none => "none"
      | some x => "some ⟨" ++ (match x.scope with | .statement => ".statement" | .run => ".run" | .apart n => "(.apart " ++ leanStr n ++ ")") ++ ", " ++
          (match x.columns with
            | some l => "some " ++ list (l.map toString)
            | none => "none") ++ "⟩") ++
    (if c.fixed = [] then "" else ",\n      fixed := " ++ list (c.fixed.map fun x => "⟨" ++ toString x.arg ++ ", " ++ leanStr x.field ++ ", " ++
      (match x.value with | .bool b => ".bool " ++ toString b | .int i => ".int (" ++ toString i ++ ")" | .text s => ".text " ++ leanStr s) ++ "⟩")) ++
    (match c.knows with | none => "" | some f => ",\n      knows := some " ++ (Translate.ctorSyn f.ctor).lean "") ++
    ",\n      digest := " ++ leanStr c.digest ++
    (match c.effect with
      | none => ""
      | some e => ",\n      effect := some ⟨" ++ leanStr e.statement ++ ", " ++ (match e.reads with | [] => "[]" | ts => "[" ++ ", ".intercalate (ts.map leanStr) ++ "]") ++ ", " ++
          (match e.gives with | .table t => ".table " ++ leanStr t | .newTable t => ".newTable " ++ leanStr t | .result i => ".result " ++ toString i | .nothing => ".nothing") ++ "⟩") ++ (if c.made then ", made := true" else "") ++ (if c.guarded then ", guarded := true" else "") ++ " }"

/-- 意味: 複数の文が読む入力の名前と、その読み取りの名前の一覧を、Lean のソースにしたもの。無ければ空文字列。 -/
def amongLean (ms : List (String × List String)) : String :=
  if ms.isEmpty then "" else "\n    among := [" ++ ", ".intercalate (ms.map fun x => "(" ++ leanStr x.1 ++ ", [" ++ ", ".intercalate (x.2.map leanStr) ++ "])") ++ "]"

/-- The model of a run as Lean source.

意味: 実行のモデルを Lean のソースにしたもの。ノードは、テーブルかビューかと、実行計画と、出力の列の型で書く。 -/
def Model.lean (m : Model) : String :=
  let block (xs : List String) := "[" ++ (if xs.isEmpty then "" else "\n" ++ ",\n".intercalate xs) ++ " ]"
  "{ target := " ++ leanStr m.target ++ "\n    inputs := " ++ block (m.inputs.map Schema.Table.lean) ++
  (if m.contracts.isEmpty then "" else "\n    contracts := " ++ block (m.contracts.map contractLean)) ++
  "\n    nodes := " ++ block (m.nodes.map fun n =>
    let types (cols : List GoogleSql.Core.SqlType) := "[" ++ ", ".intercalate (cols.map fun t => (typeSyn t).lean "") ++ "]"
    let (kind, q, rows) := match n.2 with
      | .view q cols => (".view", q, types cols)
      | .table q cols => (".table", q, types cols)
      | .reading q cols => (".reading", q, types cols)
      | .result q d => (".result", q, "⟨" ++ types d.types ++ ", " ++ toString d.asRead ++ ", " ++ (Translate.gateSyn d.gate).lean "" ++ "⟩")
    "  (" ++ leanStr n.1 ++ ", " ++ kind ++ "\n      " ++ (relSyn q).lean "      " ++ "\n      " ++ rows ++ ")") ++
  (if m.clocks.isEmpty then "" else "\n    clocks := [" ++ ", ".intercalate (m.clocks.map leanStr) ++ "]") ++
  (if m.order.isEmpty then "" else "\n    order := [" ++ ", ".intercalate (m.order.map fun x => "(" ++ leanStr x.1 ++ ", " ++ leanStr x.2 ++ ")") ++ "]") ++ amongLean m.among ++ " }"

/-- A text inside a Lean comment, as written wherever that is safe: only the two pairs of
characters that open or close a comment (a slash next to a hyphen, in either order) are
broken, by a space between them, and a line break becomes a space. A name such as
`R-01.amounts-positive` or `flowtract-fixture.mart.valid_orders` stays as it is.

意味: Lean のコメントの中に置く文字。コメントを開く・閉じる 2 文字の並び（斜線とハイフンが隣り合う
もの。どちらの順でも）だけを、間に空白を入れて壊し、改行は空白にする。それ以外は書かれたとおりに置く。

例: `R-01.amounts-positive` はそのまま。 -/
def inComment (s : String) : String :=
  let rec go : List Char → List Char
    | '-' :: '/' :: rest => '-' :: ' ' :: go ('/' :: rest)
    | '/' :: '-' :: rest => '/' :: ' ' :: go ('-' :: rest)
    | c :: rest => (if c = '\n' || c = '\r' then ' ' else c) :: go rest
    | [] => []
  String.ofList (go s.toList)

/-- The name of the definition of the goal of normal execution inside the generated
module. A goal of a proposition has a name in guillemets followed by its kind
(`goalName`), so the two cannot be the same name.

意味: 生成するモジュールの中での、正常実行の証明目標の定義の名前。命題の目標の名前は «» で囲んだ
識別子に種類を続けたものなので、重なることは無い。 -/
def runGoalName : String := "normalExecution"

/-- The pipeline of a run with all its cases as Lean source.

意味: 今回の実行のパイプラインを、場合をすべて含む形で Lean のソースにしたもの。ノードは、1 つの問い合わせ、文の並び、場合ごとの文の並びのどれか。 -/
def programLean (P : Program) : String :=
  let block (xs : List String) := "[" ++ (if xs.isEmpty then "" else "\n" ++ ",\n".intercalate xs) ++ " ]"
  "{ target := " ++ leanStr P.target ++ "\n    inputs := " ++ block (P.inputs.map Schema.Table.lean) ++
  "\n    states := " ++ block (P.states.map Schema.Table.lean) ++
  (if P.contracts.isEmpty then "" else "\n    contracts := " ++ block (P.contracts.map contractLean)) ++
  "\n    nodes := " ++ block (P.nodes.map fun n => "  (" ++ leanStr n.1 ++ ", " ++ (stageSyn n.2).lean "      " ++ ")") ++ amongLean P.among ++ " }"

/-- 意味: 証明目標のモジュールの中で、モデルを書いた部分。モデルの大きさが、モジュールの大きさを決める。 -/
def modelSource (i : Input) : String :=
  match i.model.plain? with
  | some m => m.lean
  | none => programLean i.model

/-- 意味: 今回のモデルが、Lean の既定の上限を超えうる大きさか（`Schema.largeSource`）。このとき、証明目標のモジュールは上限の設定で始まり、作業パッケージは
証明のモジュールにも同じ設定を勧める。 -/
def largeModel (i : Input) : Bool := Schema.largeSource (modelSource i)

/-- **The generated Lean module**: the model of the run and, for every proposition of the
requirement system, the goal under the assumptions stated for it and the goal of their
satisfiability; then the goal of normal execution under all the stated assumptions and
the goal of their satisfiability (`normalExecution`, `normalExecution.sat`). `namespace` is where the definitions are put, `imports` the modules of the
project that define the statements and the assumptions. The marker line of generated
files is not part of this text: it is put first by `Effects.generated`.

A proof may state its theorem with these definitions (`theorem t : «R-01.positive».post`).
The file is a convenience for the author and never an input of the judgement: the
verifier builds the goal from the translation of the run and compares the type of the
theorem with it, so a module left over from another run makes the proof not accepted.

意味: 生成する Lean モジュールのソース。今回の実行のモデルと、対象テーブルの列と、要件体系の命題ごとに、明示された前提の
もとでの証明目標と、その前提の充足可能性の目標の定義。続いて、正常実行の証明目標（要件体系が明示した
前提すべてのもと）と、その前提の充足可能性の目標の定義（`normalExecution`、`normalExecution.sat`）。生成したファイルの印の行は含まない（書き出すときに `Effects.generated` が先頭に付ける）。証明の
作者は、これらの定義を使って定理を書ける。このファイルは作者のための便宜であり、判定の入力では
ない（検査は、今回の変換から目標を作って定理の型と比べるので、別の実行の残りのモジュールを使った
証明は受理されない）。

例: `def «R-01.positive».post : Prop := Flowtract.Verify.postGoal model Shop.amountsPositive []`。 -/
def goalsModule (i : Input) (namespaceName : Lean.Name) (imports : List Lean.Name) : String :=
  let stated := fun (p : Spec.Proposition) => i.system.commonAssumptions ++ p.assumptions
  let made := ((i.translation.warnings.filter fun w => ["seed_load", "disabled_table_is_input"].contains w.code).map (·.subject)).eraseDups
  -- the goals of a pipeline with cases are defined in a module of their own
  "import Flowtract.Verify\n" ++ (if i.model.plain?.isSome then "" else "import Flowtract.Verify.Cases\n") ++
  String.join (imports.map fun m => "import " ++ m.toString ++ "\n") ++
  "\n/-!\nGenerated by Flowtract from the compiled artifacts of one run. NOTHING IS PROVED HERE.\n\n" ++
  "The formal model of the dependency closure of " ++ inComment i.translation.target ++ " and the proof\n" ++
  "goals of its requirement system. A proof of a goal is a theorem whose type is the goal.\n" ++
  "A proof counts only together with a theorem of the satisfiability goal (`….sat`).\n" ++
  "Instead of `….sat`, which `satGoal` states, the theorem may prove the stronger `Flowtract.Verify." ++ (if i.model.plain?.isSome then "" else "Program.") ++ "satShown`\nwith `.filled`: that the assumptions also hold together when the input tables have rows. The report says which was shown.\n" ++
  "Every goal has as a premise that the input tables hold only rows their declared schemas permit\n(`Flowtract.Verify.InputRow`)" ++
  (if i.model.states.isEmpty then "" else ", that a table that keeps its content has, where it exists before the run, the\ncolumns its node makes") ++
  (if i.model.contracts.isEmpty then "" else ", that external processing satisfies its contracts") ++
  (if i.translation.premises.isEmpty then "" else ", that the sizes the SQL measures fit INT64") ++
  (if i.model.clocks.isEmpty then "" else ", that the statements that\nuse the current time, and the one that makes the target, begin from 2000-01-01 on and before 2100-01-01 (UTC), in the order of the run") ++ ".\n" ++
  (if i.model.among.isEmpty then "" else "Several statements read an input that `among` lists. Each reading has a name of its own; the plain name of the input\nstands for one of them, and it is not said which.\n") ++
  (if made.isEmpty then "" else "NOT VERIFIED is the processing that makes the rows of these input tables (a dbt seed, or a Dataform table\ndeclared disabled): " ++
    ", ".intercalate (made.map inComment) ++ ".\nWhat a proof needs of their rows has to be a stated assumption.\n") ++
  (match i.model.nodes.flatMap Translate.conditionLines with
    | [] => ""
    | ls => "Statements that a script runs on a condition. " ++ Translate.conditionsText ++ "\n" ++ String.join (ls.map fun x => "* " ++ inComment x ++ "\n")) ++
  "A verification is established only if the goal of normal execution (`normalExecution`) is\nproved as well.\n-/\n\n" ++
  "namespace " ++ namespaceName.toString ++ "\n\nopen Flowtract Flowtract.GoogleSql.Core\n\n" ++ Schema.largeOptions (modelSource i) ++
  (match i.model.plain? with
    | some m => "/-- The formal model of this run. -/\ndef model : Flowtract.Verify.Model :=\n  " ++ m.lean
    | none => "/-- The formal model of this run, with every case: which tables that keep their content exist before the run, and which are\nfully refreshed. `program.at p` is the model of the case `p`. -/\n" ++
        "def program : Flowtract.Verify.Program :=\n  " ++ programLean i.model) ++ "\n\n" ++
  String.join (i.system.propositions.map fun p =>
    "/-- Goal of proposition " ++ inComment p.id ++ " (" ++ kindName p.kind ++ "). -/\n" ++
    "def " ++ goalName p.id p.kind ++ " : Prop :=\n  " ++
    (match p.kind with
      | .post => i.goalLean (.post p.statement (stated p))
      | .success => i.goalLean (.success p.statement (stated p))) ++ "\n\n" ++
    "/-- The assumptions the goal of proposition " ++ inComment p.id ++ " is stated under (the common ones\nand its individual ones) can hold together. -/\n" ++
    "def " ++ goalName p.id p.kind ++ ".sat : Prop :=\n  " ++
    i.goalLean (.sat (stated p)) ++ "\n\n") ++
  (if i.system.propositions.isEmpty then "" else
    "/-- Goal of normal execution (generated by Flowtract for every requirement system): on every\n" ++
    "admissible input, under all the stated assumptions (the common ones and the individual ones\nof every proposition), every run of the model succeeds.\n" ++
    "Evidence item: proposition \"" ++ Spec.normalExecutionId ++ "\", kind `.success`. -/\n" ++
    "def " ++ runGoalName ++ " : Prop :=\n  " ++ i.goalLean (.run (runStated i.system)) ++ "\n\n" ++
    "/-- All the stated assumptions can hold together. -/\n" ++
    "def " ++ runGoalName ++ ".sat : Prop :=\n  " ++ i.goalLean (.sat (runStated i.system)) ++ "\n\n") ++
  "end " ++ namespaceName.toString ++ "\n"

/-! ## The work package -/

/-- The last component of the printed name of a value (`Flowtract.Assist.Directive.writeLean`
gives `writeLean`). -/
def tag {α : Type} [Repr α] (x : α) : String :=
  ((reprStr x).splitOn ".").getLast!

def unavailableJson : Assist.Unavailable → Json
  | .text d => .obj [("kind", .str "leanText"), ("digest", .str d)]
  | .goal k => .obj [("kind", .str "goal"), ("id", .str k.1), ("goalKind", .str (kindName k.2))]
  | .node n => .obj [("kind", .str "node"), ("node", .str n)]
  | .dependencies d => .obj [("kind", .str "dependencies"), ("digest", .str d)]

def materialJson (m : Assist.Material) : Json :=
  .obj [("digest", .str m.digest), ("lean", optStr m.text)]

/-- 意味: 要件の作成者が書いたのではなく、実行が自分で置く前提の、作業パッケージに入れる Lean の文。実行環境の容量と実行の時点についての前提と、BigQuery の文書から取った、`VECTOR_SEARCH` の性質。
入力テーブルのスキーマのように、プロジェクトの定義が元になるものは、その定義の文を読むので、ここには無い。 -/
def ownPremiseText (i : Input) (d : Digest) : Option String :=
  if i.model.sizes ≠ [] ∧ d = i.model.environmentRef.2 then
    some "-- added by Flowtract: every size this run measures (row counts, row numbers, lengths) is within INT64\nFlowtract.Verify.Program.environmentPremise program"
  else if i.model.clocks ≠ [] ∧ d = i.model.clockRef.2 then
    some "-- added by Flowtract: every statement that uses the current date or time, and the one that makes the target, begins from 2000-01-01 on and before 2100-01-01 (UTC), in the order of the run\nFlowtract.Verify.Program.clockPremise program"
  else if i.model.contracts.any fun c => c.made && c.digest = d then
    some "-- two properties of VECTOR_SEARCH taken from the BigQuery documentation (reference page \"Search functions\"), because the project states no contract for it; the entry of `contracts` in the model gives the shape of the call\nFlowtract.Translate.ContractDecl.builtin"
  else none

/-- **The context of a work package of a run**: what `Assist.package` needs from the
running tool. The Lean text of a goal is the concrete goal of this run (`i.goalLean`);
the Lean texts of definitions and their dependencies are given by the verifier program,
which reads them from the project (`text`, `deps`).

意味: 実行の作業パッケージの文脈。`Assist.package` が、実行中のツールから必要とするもの。証明目標の
Lean の文は、今回の実行の具体的な目標。定義の Lean の文と依存は、検査のプログラムがプロジェクトから
読んで与える。与えられなかったものは「取得できない」として診断に載り、依存なしとは扱わない。 -/
def contextOf (i : Input) (imports : List String) (library : List Digest)
    (text : Digest → Option String) (deps : Digest → Option (List Digest)) (limit : Nat) :
    Assist.Context :=
  { toolVersions := i.toolVersions
    semanticsDigest := i.toolSemantics
    imports := imports
    library := library
    text := fun d => (text d).or (ownPremiseText i d)
    deps := fun d => if (ownPremiseText i d).isSome then some ((deps d).getD []) else deps d
    limit := limit
    lowered := fun d => (i.translation.goal.nodes.find? (·.definitionDigest == d)).map fun n =>
      match n.stage with
        | .result q ⟨_, _, none⟩ | .view q _ => (relSyn q).lean ""
        | x => String.join ((Translate.conditionLines (n.name, x)).map fun l => "-- " ++ inComment l ++ "\n") ++ (stageSyn x).lean ""
    goalText := fun g => (i.spec.propositions.zip i.system.allPropositions).findSome? fun (ps, p) =>
      if genGoal i.spec i.impl.version ps (i.spec.statedFor ps) = g then
        some (
          if isRun p then i.goalLean (.run (i.system.commonAssumptions ++ p.assumptions))
          else match p.kind with
            | .post => i.goalLean (.post p.statement (i.system.commonAssumptions ++ p.assumptions))
            | .success => i.goalLean (.success p.statement (i.system.commonAssumptions ++ p.assumptions)))
      else none
    messages := fun _ => [] }

/-- 意味: 要件の文が使う定義で、プロジェクトの外のパッケージが提供し、作業パッケージに文を入れて
いないもの。名前と、それを定めるモジュールの名前。 -/
structure OutsideDefinition where
  name : Lean.Name
  module : Lean.Name
  deriving DecidableEq, Repr

/-- 意味: 入れていない定義 1 件の、文書での形。名前、モジュール、ライブラリ（モジュール名の先頭の
部分）、入れていないことの説明。 -/
def outsideJson (d : OutsideDefinition) : Json :=
  .obj [("name", .str d.name.toString), ("module", .str d.module.toString),
    ("library", .str d.module.getRoot.toString),
    ("text", .str "provided by this library, not included in the package; the project can import the module")]

/-- The rules of a package with their texts (`Assist.Directive.text`). -/
def directiveTextsJson (p : Assist.Package) : Json :=
  .arr (p.directives.map fun d => .obj [("name", .str (tag d)), ("text", .str d.text)])

/-- What a person reads of the requirements of a system, for the work package of a requirement:
every requirement with its title and its conditions, every condition with its label, its text, its
propositions (identifier, kind, statement constant, individual assumptions) and whether it has a
usage scene. Texts for people are as the verifier read them. -/
def systemJson (s : Spec.System) : Json :=
  .obj [("target", .str s.target), ("title", .str s.title),
    ("commonAssumptions", strs (s.commonAssumptions.map (·.toString))),
    ("requirements", .arr (s.requirements.map fun r =>
      .obj [("id", .str r.id), ("title", .str r.title),
        ("conditions", .arr (r.conditions.zipIdx.map fun (c, k) =>
          .obj [("label", .str (Spec.conditionLabel r.id k)), ("text", .str c.text),
            ("propositions", .arr (c.propositions.map fun q =>
              .obj [("id", .str q.id), ("kind", .str (kindName q.kind)),
                ("statement", .str q.statement.toString),
                ("individualAssumptions", strs (q.assumptions.map (·.toString)))]))]))]))]

/-- **The work package of a requirement as a document** (`flowtract-work-package/4`, tasks
`formalize`, `amend` and `repair` of a requirement): the package of `Assist.package` (task, rules
with their texts, definitions with their Lean text, statements, what is unavailable, products, how
to check, what Flowtract does not judge, the steps) together with what the project gives: the
current requirement system of the target (for `amend` and `repair`), the targets the project's
other requirement systems are about, the conditions without a formal proposition, and the problems
the check reported (for `repair`). The members of the work package of a proof that concern a
pipeline (model, goals, nodes, output columns of the SQL) are not in it: no pipeline was read.

意味: 要件の作業パッケージの文書。`Assist.package` のパッケージに、プロジェクトから得るもの（対象の
現行の要件体系、ほかの要件体系の対象、命題の無い条件、修正なら検査が挙げた問題）を添える。
パイプラインは読まないので、形式モデルや証明目標は入らない。 -/
def requirementPackageJson (p : Assist.Package) (current : Option Spec.System)
    (otherTargets : List String) (outside : List OutsideDefinition) (problems : List String)
    (checkCommand : String) : Json :=
  .obj [("schema", .str packageFormat),
    ("message", .str "WORK PACKAGE; NO VERIFICATION WAS PERFORMED OR ESTABLISHED. A requirement draft is checked with `flowtract check --artifact requirement`; a passing check is about structure only."),
    ("task", .str (tag p.task)),
    ("usable", .bool p.usable),
    ("unavailable", .arr (p.unavailable.map unavailableJson)),
    ("target", optStr p.target),
    ("toolVersions", .arr (p.toolVersions.map fun v => .obj [("name", .str v.1), ("version", .str v.2)])),
    ("semanticsDigest", .str p.semanticsDigest),
    ("directives", strs (p.directives.map tag)),
    ("directiveTexts", directiveTextsJson p),
    ("notJudged", strs (p.notJudged.map tag)),
    ("notJudgedTexts", .arr (p.notJudged.map fun n => .obj [("name", .str (tag n)), ("text", .str n.text)])),
    ("workflow", strs (p.workflow.map tag)),
    ("workflowTexts", .arr (p.workflow.map fun x => .obj [("step", .str (tag x)), ("text", .str x.text)])),
    ("products", .arr (p.products.map fun x =>
      .obj [("kind", .str (tag x.kind)), ("destination", .str x.destination),
        ("schema", strs (x.schema.map (·.toString)))])),
    ("check", .str p.check.name),
    ("checkCommand", .str checkCommand),
    ("imports", strs p.imports),
    ("currentSystem", match current with
      | some s => systemJson s
      | none => .null),
    ("otherTargets", strs otherTargets),
    ("unformalizedConditions", strs ((current.map (·.unformalized)).getD [])),
    ("problems", strs problems),
    ("functions", Translate.functionsJson p.functions),
    ("definitions", .arr (p.definitions.map materialJson)),
    ("statements", .arr (p.statements.map materialJson)),
    ("undeterminedDependencies", strs p.undetermined),
    ("definitionsNotIncluded", .arr (outside.map outsideJson))]

/-- **The work package as a document** (`flowtract-work-package/4`): the package of
`Assist.package` (task, rules, definitions with their Lean text, goals, nodes, products,
how to check, what Flowtract does not judge, what is unavailable) together with what is
concrete in this run: the generated module, every proposition with its requirement, its
condition, the names of its goal definitions and the constants it names, the declared
input tables, and the allowed axioms. A package that is not usable says so (`usable`);
unavailable information is listed and never read as "no dependencies".

意味: 作業パッケージの文書（`flowtract-work-package/4`）。`Assist.package` のパッケージ（作業の種類、
規則、Lean の文つきの定義、証明目標、ノード、成果物の出し方、検査の方法、Flowtract が判定しない
こと、取得できないもの）に、今回の実行で具体的に決まるもの（生成したモジュール、命題ごとの要件・
条件・目標の定義の名前・名前で挙げた定数、宣言された入力テーブル、文について外部で確認する前提、認められた公理）を添える。
使えないパッケージは、そう明示する。 -/
def workPackageJson (i : Input) (p : Assist.Package) (namespaceName : Lean.Name)
    (moduleFile : String) (moduleSource : String) (outside : List OutsideDefinition) : Json :=
  .obj [("schema", .str packageFormat),
    ("message", .str "WORK PACKAGE; NO VERIFICATION WAS PERFORMED OR ESTABLISHED. Products are checked with `flowtract check` and decided by `flowtract verify`."),
    ("task", .str (tag p.task)),
    ("usable", .bool p.usable),
    ("unavailable", .arr (p.unavailable.map unavailableJson)),
    ("target", optStr p.target),
    ("outputColumns", outputColumnsJson (i.system.outputColumns i.consts) (outputColumnsOf i.translation i.translation.target)),
    ("toolVersions", .arr (p.toolVersions.map fun v => .obj [("name", .str v.1), ("version", .str v.2)])),
    ("semanticsDigest", .str p.semanticsDigest),
    ("directives", strs (p.directives.map tag)),
    ("directiveTexts", directiveTextsJson p),
    ("notJudged", strs (p.notJudged.map tag)),
    ("notJudgedTexts", .arr (p.notJudged.map fun n => .obj [("name", .str (tag n)), ("text", .str n.text)])),
    ("workflow", strs (p.workflow.map tag)),
    ("workflowTexts", .arr (p.workflow.map fun x => .obj [("step", .str (tag x)), ("text", .str x.text)])),
    ("products", .arr (p.products.map fun x =>
      .obj [("kind", .str (tag x.kind)), ("destination", .str x.destination),
        ("schema", strs (x.schema.map (·.toString)))])),
    ("check", .str p.check.name),
    ("imports", strs p.imports),
    ("allowedAxioms", strs (allowedAxioms.map (·.toString))),
    ("forbidden", strs ["a proof with an omitted part", "an axiom other than the allowed ones",
      "a decision by compiled code instead of the kernel", "a definition that bypasses the kernel",
      "changing the generated module", "changing a statement or an assumption in order to make a proof pass",
      "code in a proof file that, while the file is built, writes or replaces files, starts programs or changes anything outside the proof"]),
    ("functions", Translate.functionsJson p.functions),
    ("definitions", .arr (p.definitions.map materialJson)),
    ("statements", .arr (p.statements.map materialJson)),
    ("undeterminedDependencies", strs p.undetermined),
    ("definitionsNotIncluded", .arr (outside.map outsideJson)),
    ("generatedModule", .obj [("file", .str moduleFile), ("namespace", .str namespaceName.toString),
      ("lean", .str moduleSource)]),
    ("model", .obj [("target", .str i.model.target),
      ("inputs", .arr (i.model.inputs.map Translate.sourceJson)),
      ("tablesThatKeepTheirContent", .arr (i.model.states.map Translate.sourceJson)),
      ("nodes", .arr (i.translation.goal.nodes.map Translate.nodeJson)),
      ("contracts", .arr (i.translation.contracts.map (PrintedPremise.toJson ∘ .contract i.contractsTerm i.translation.reader))),
      ("readings", .arr ((i.translation.readings.filter (·.apart)).map Translate.readingJson)),
      ("generatedPremises", .arr ((generatedPremises i.translation).map PrintedPremise.toJson)),
      ("statementPremises", .arr (i.translation.statementPremises.map fun x => (PrintedPremise.statementSuccess x.1 x.2).toJson))]),
    ("warnings", .arr (i.translation.warnings.map fun w => itemJson i (.warning w))),
    ("propositions", .arr ((propositionTexts i.system).map fun t =>
      let stated := i.system.commonAssumptions ++ t.proposition.assumptions
      .obj [("id", .str t.proposition.id), ("kind", .str (kindName t.proposition.kind)),
        ("requirement", .str t.requirement), ("title", .str t.title),
        ("conditionLabel", .str t.label), ("condition", .str t.condition),
        ("statement", .str t.proposition.statement.toString),
        ("unreadTables", optStr (unreadNote i (some t.proposition.statement.toString))),
        ("statedAssumptions", strs (stated.map (·.toString))),
        ("commonAssumptions", strs (i.system.commonAssumptions.map (·.toString))),
        ("individualAssumptions", strs (t.proposition.assumptions.map (·.toString))),
        ("goal", .str (namespaceName.toString ++ "." ++ goalName t.proposition.id t.proposition.kind)),
        ("goalLean", .str (match t.proposition.kind with
          | .post => i.goalLean (.post t.proposition.statement stated)
          | .success => i.goalLean (.success t.proposition.statement stated))),
        ("satisfiabilityGoal", .str (namespaceName.toString ++ "." ++
          goalName t.proposition.id t.proposition.kind ++ ".sat")),
        ("satisfiabilityGoalLean", .str (i.goalLean (.sat stated)))])),
    ("normalExecution",
      if i.system.propositions.isEmpty then .null else
        .obj ([("id", .str Spec.normalExecutionId), ("kind", .str (kindName .success)),
          ("generatedByFlowtract", .bool true),
          ("requirement", .str Spec.normalExecutionId),
          ("requirementTitle", .str runTitle),
          ("conditionLabel", .str runConditionLabel),
          ("text", .str runScope),
          ("statedAssumptions", strs ((runStated i.system).map (·.toString))),
          ("commonAssumptions", strs (i.system.commonAssumptions.map (·.toString))),
          ("individualAssumptions", strs (i.system.runAssumptions.map (·.toString))),
          ("assumptionsText", .str runAssumptionsText),
          ("failsForSomeData", .arr ((GoogleSql.Tree.DataLimit.nodes (Translate.treeDecls [] i.translation.contracts) i.translation.trees).map fun p =>
            .obj [("nodes", strs p.2), ("text", .str p.1.text)])),
          ("goal", .str (namespaceName.toString ++ "." ++ runGoalName)),
          ("goalLean", .str (i.goalLean (.run (runStated i.system)))),
          ("satisfiabilityGoal", .str (namespaceName.toString ++ "." ++ runGoalName ++ ".sat")),
          ("satisfiabilityGoalLean", .str (i.goalLean (.sat (runStated i.system)))),
          ("evidenceItem", .str ("{ proposition := \"" ++ Spec.normalExecutionId ++
            "\", kind := .success, proof := ``<theorem of the goal>, witness := ``<theorem of the satisfiability goal> }"))] ++ keyedFields i)),
    ("assumptionKinds", .str statedKindsText),
    ("unformalizedConditions", strs i.system.unformalized),
    ("goals", .arr (p.goals.map fun g =>
      .obj [("id", .str g.key.1), ("kind", .str (kindName g.key.2)), ("lean", optStr g.lean)])),
    ("diagnostics", strs (p.diagnostics.map fun d => reprStr d)),
    ("messages", strs p.messages),
    ("evidenceForm", .str ("One item of Flowtract.Spec.Evidence per proposition, and one for normal execution (proposition \"" ++ Spec.normalExecutionId ++ "\", kind .success): the proposition id and kind, the theorem that proves the goal, the assumptions it uses (the stated ones when the generated goal definition is proved as it is), and the theorem of the satisfiability goal. Without the item of normal execution no verification is established."))]

/-- 意味: 文書を、出力する文字にしたもの（末尾に改行 1 つ）。 -/
def renderDocument (j : Json) : String := renderJson j ++ "\n"

end Flowtract.Verify
