import Flowtract.Translate.Dropped
import Flowtract.Translate.Render
import Flowtract.Translate.Delivered
import Flowtract.GoogleSql.Tree.Zone
import Flowtract.GoogleSql.Tree.Script.Passed

/-!
# Flowtract.Verify.Asks — the asks behind the text of an outside premise

A reading hands over its premises as texts. Every text without names in it is one of `knownAsks`, so that the asks it was built from are found
again (`asksOf`); a text that is not known is one ask by itself, and nothing of it is lost (`asksOf_full`).

意味: 前提の文から、それを組み立てた、確認することの一覧を引く。知らない文は、それ全体を、確認すること 1 つとする。
-/

namespace Flowtract.Verify

/-- 意味: 名前の入らない前提の文のそれぞれについて、確認することの一覧。 -/
def knownAsks : List (List Ask) :=
  [ Adapter.unmodifiedAsks, Adapter.noInterferenceAsks, Adapter.standardStatementsAsks, Adapter.retryAsks, Adapter.emptyTableAsks, Adapter.completeRunAsks,
    Adapter.compileStateAsks, Adapter.compileSameAsks, Adapter.versionAsks, Adapter.expirationAsks, Adapter.undeclaredExpirationAsks,
    Adapter.fullRefreshAsks, Adapter.ownMacrosAsks, GoogleSql.Tree.zoneAsks, GoogleSql.Tree.datetimeAsks, GoogleSql.Tree.keyAsks,
    Translate.inputsUnchangedAsks, Translate.rowsVisibleAsks, Translate.viewReadingAsks, Translate.materializedReadingAsks,
    Translate.staleReadingAsks, Translate.zoneReadingAsks, Translate.operationAsks, Translate.versionAsks, Translate.droppedAsks, Translate.defaultCollationAsks,
    Translate.sqlValidityAsks, Translate.clockAsks, [Translate.sizeAsk .count], [Translate.sizeAsk .rowNumber], [Translate.sizeAsk .length] ]

/-- 意味: 前提の文 `t` が、確認するよう求めること。知らない文は、それ全体を 1 つとする（日本語は無い）。 -/
def asksOf (t : String) : List Ask := (knownAsks.find? (Ask.full · == t)).getD [{ en := t, ja := "" }]

/-- 題名: 前提の文から引いた、確認することの一覧の全文は、もとの文そのものである

変数:
* `t` — 前提の文 -/
theorem asksOf_full (t : String) : Ask.full (asksOf t) = t := by
  unfold asksOf
  cases h : knownAsks.find? (Ask.full · == t) with
  | none => simp [Ask.full, Ask.text]
  | some as => simpa using List.find?_some h

theorem asksOf_ne (t : String) : asksOf t ≠ [] := by
  have all : ∀ as ∈ knownAsks, as.isEmpty = false := by decide +kernel
  unfold asksOf
  cases h : knownAsks.find? (Ask.full · == t) with
  | none => simp
  | some as => intro e; have := all as (List.mem_of_find?_eq_some h); simp only [Option.getD_some] at e; rw [e] at this; cases this

/-- 意味: 反例の失敗が、Flowtract がスクリプトから計算したことの確認の失敗であるとき（真）と、そうかもしれないとき（偽）に、反例に添える文。 -/
def ownCheckText : Bool → String
  | true => "Flowtract's reading of the script does not hold for this input; the script itself need not fail. Flowtract computes from the script the text that an EXECUTE IMMEDIATE runs, a number behind LIMIT or OFFSET, and how often a loop is run, and checks each of them in the model. What fails in this run is such a check, not a statement of the script. For this input the model does not describe what the script does, so this counterexample does not show that the SQL violates the requirement. To prove normal execution, state the assumption on the input under which the computed text, number or count is right, or write the script without it."
  | false => "What fails in this run may be a check of Flowtract's own, not a statement of the script: Flowtract computes from the script the text that an EXECUTE IMMEDIATE runs, a number behind LIMIT or OFFSET, and how often a loop is run, and checks each of them in the model. Where such a check fails, the script itself need not fail. State the cause in the data (the field `cause` of Flowtract.Verify.Counterexample) to have it confirmed which it is: the node of such a check ends with #guess."

/-- 意味: 失敗する実行について、反例に添える文。失敗より前の文が書いたものが残ることがある。 -/
def failureText : String :=
  "a run-time error of the formal SQL semantics is possible: such a run has no successful result. What statements before the failing one wrote may stay, except inside a transaction that is rolled back"

/-- 意味: 複数の行が対応する MERGE の失敗を述べる文。 -/
def mergeErrorText : String := "a MERGE in which several rows of its source match one row of the table"

/-- 意味: 失敗した MERGE について示す行が、どこから来たかを述べる文。偽は、行を求められなかったとき。 -/
def mergeRowsText : Bool → String
  | true => "The rows of the failing MERGE. The Lean kernel confirmed that this MERGE can fail in this way; it did NOT confirm which rows make it fail. The rows are computed by Flowtract from the data, for the run in which the engine makes no choice of its own and which fails as shown (Flowtract.Verify.mergeClash_fact): one row of the table before the MERGE, and every row of the source that the ON condition matches with it. Other rows can fail as well."
  | false => "Which rows make this MERGE fail is not known: the run in which the engine makes no choice of its own does not fail as shown, or its rows could not be computed. The Lean kernel confirmed that this MERGE can fail in this way."

/-- 意味: 早い評価に頼りうると述べる反例について、書かれた順の評価でも起こるかを、Flowtract が計算して述べる文。 -/
def orderText (fails : Bool) : Option Bool → String
  | some true => "Computed by Flowtract from the data: the evaluation in the written order shows the same, so what is shown does not need an early evaluation. The Lean kernel did not confirm this, because the data do not claim it."
  | some false => if fails then "Computed by Flowtract from the data: the evaluation in the written order, in which the engine chooses nothing, does not fail on them. The failure is one that only an evaluation earlier than the written one permits, or another choice the model leaves to the engine. Whether BigQuery makes it is not known, and normal execution has to exclude it all the same. The Lean kernel did not confirm this computation."
    else "Computed by Flowtract from the data: the evaluation in the written order, in which the engine chooses nothing, has another result. What is shown is one that only another choice the model leaves to the engine permits. Whether BigQuery makes it is not known. The Lean kernel did not confirm this computation."
  | none => "Whether the evaluation in the written order shows the same was not determined."

/-- 意味: 正常実行が除く失敗の 2 つの種類。書かれた順の評価の失敗と、早い評価などだけが許す失敗。 -/
inductive FailureKind where
  | written
  | early
  deriving DecidableEq, Repr

def FailureKind.code : FailureKind → String
  | .written => "asWritten"
  | .early => "earlyOnly"

def FailureKind.text : FailureKind → String
  | .written => "failures of the evaluation in the written order: every condition stays where the analyzed query has it"
  | .early => "failures that only an earlier evaluation permits, while the evaluation in the written order has a result: for example an expression on a row that a condition drops, or parts of a sum added in another order"

/-- 意味: 失敗の種類 1 つについて、この実行で分かったこと。`excluded` は、証明が除いたこと。`shown` は、確認された反例があること。引数は、反例のデータが書かれた順の評価を主張し、種類もカーネルが確認したこと。いいえなら、種類は Flowtract が計算した。`open_` は、どちらでもないこと。 -/
inductive FailureState where
  | excluded
  | shown (claimed : Bool)
  | open_
  deriving DecidableEq, Repr

def FailureState.code : FailureState → String
  | .excluded => "excluded"
  | .shown _ => "possible"
  | .open_ => "notExcluded"

def FailureState.text : FailureState → String
  | .excluded => "excluded by the proof"
  | .shown true => "possible: a confirmed counterexample shows one, and its data claim this kind, so that the Lean kernel confirmed the kind too"
  | .shown false => "possible: a confirmed counterexample shows a failure that Flowtract computed to be of this kind; the Lean kernel confirmed the failure, not its kind"
  | .open_ => "not excluded: no proof, and no confirmed counterexample known to be of this kind"

def failureKindsText : String :=
  "Every run-time error the formal model permits is of one of these two kinds (proved: Flowtract.Verify.errors_apart). Normal execution excludes both, and a verification is established only then: the documentation of BigQuery does not exclude an early evaluation."

/-- 意味: MERGE の失敗と、早い評価の関係を述べる文。失敗が確かなとき、公式の文書からは決まらないとき、行を求められなかったとき。 -/
def mergeEvaluationText : Option Bool → String
  | some true => "This failure does not rest on an early evaluation. A MERGE fails if two or more rows of its source, each with a clause that applies, match one row of the table and one of these clauses writes it; that this is so for the rows shown is computed from the data. Which rows the source has can itself depend on a choice of the engine (a LIMIT without a complete order, for example); the run shown makes none. The data name the evaluation as possibly early only because the model computes this failure in a subquery of its own."
  | some false => "Whether BigQuery fails here is not settled by its documentation: several rows of the source match one row of the table, but only one of them has a clause that applies, or every clause that applies deletes the row. The model permits the failure. It does not rest on an early evaluation of a condition or an expression; the data name the evaluation as possibly early only because the model computes this failure in a subquery of its own."
  | none => "The data name the evaluation as possibly early because the model computes this failure of a MERGE in a subquery of its own. Whether the failure is certain is not known."

/-- 意味: MERGE の失敗について、SQL の解決済みの文がそれを許すことを証明していないことを述べる文。 -/
def mergeSqlText : String := "The run is one of the formal model. That the resolved statements of the SQL permit it is not proved for this run: the theorem is about data that claim the written order, and data about this failure of a MERGE cannot claim it, because the model computes the failure in a subquery of its own. The formal model drops no run that the statements permit, and may permit more."

/-- 意味: Flowtract の読み取りの確認の失敗だと分かっている反例に、理由として書く文。 -/
def reasonOwnCheck : String := "on the input below a check of Flowtract's own reading of the script fails in the formal model, not a statement of the script: this does not show that the SQL violates the requirement"

/-- 意味: 反例で破られるのが、パイプラインの宣言したキーであるとき（真）と、そうかもしれないとき（偽）に、反例に添える文。 -/
def keyCheckText : Bool → String
  | true => "In this run the rows of a table break a key that the pipeline declares for it. For a primary key: two rows have the same key, or a column of the key is NULL. For a foreign key: a row has values in all its columns that no row of the table it refers to has. No statement fails because of that. BigQuery does not check a declared key and does not notice this, but by its documentation it may rely on the key when it plans a query, and can then return other rows from a query that reads the table. The other propositions speak only of runs in which the declared keys hold, so they say nothing about this one. Flowtract checks the key after every statement that adds rows to the table or changes them while the key is declared, for a foreign key also after every statement of the script that changes the table it refers to and before the first statement where another node has changed that table, and after the statement that declares it, because later statements, and others who read the table at that time, may rely on it. If a later statement removes the rows that break the key, declare the key after that statement, or clean the rows before they are written. Otherwise correct the SQL, do not declare the key, or state the assumption on the input under which the key holds."
  | false => "What fails in this run may be the check of a key that the pipeline declares, not a statement: BigQuery does not check such a key, so that no statement fails there, but it may rely on it and return other rows. State the cause in the data (the field `cause` of Flowtract.Verify.Counterexample) to have it confirmed which it is: the node of such a check ends with #keyed."

/-- What such a run is called in place of a failure. The formal model gives it no result, so that every proposition speaks only of runs in which the keys hold. -/
def brokenKeyText : String := "the rows of a table break a key that the pipeline declares: no statement fails, but the formal model gives such a run no result"

/-- What normal execution says more where a node declares a key. -/
def keyedText : String :=
  "Flowtract also puts checks of the declared keys between the statements of these nodes, and normal execution says that these checks pass: a primary key is unique and without a NULL in its columns, and the values of a foreign key occur in the table it refers to. BigQuery does not check a declared key, but may rely on it and then return other rows, so that no other proposition holds of a run in which one is broken. Flowtract puts a check after the statements that add rows to the table or change them while the key is declared or can be there from an earlier run, for a foreign key also after the statements of the script that change the table it refers to and before the first statement of every run that finds the table there, after the statement that declares the key, and after the last statement where another entry of the project declares the key. Proved for the statements as they were read: from the first check to the last statement the keys hold (Flowtract.Translate.step_keys_hold, which also names the keys it does not count). A key of a table that the pipeline writes is checked before it can be relied on, or the translation is refused. Not proved, and open: that BigQuery returns what the formal model permits where rows that a foreign key refers to reach an expiration after a check and before a later reading. The outside premises name such keys only between tables that no SQL of the pipeline writes. The reason: later statements, and others who read the table at that time, may rely on it."

/-- 意味: 宣言されたキーが破られると分かっている反例に、理由として書く文。 -/
def reasonKeyCheck : String := "on the input below the formal model permits a run whose rows break a key that the pipeline declares: BigQuery does not notice it, and may return other rows from queries that read the table"

end Flowtract.Verify
