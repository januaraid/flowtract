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
    Translate.staleReadingAsks, Translate.zoneReadingAsks, Translate.operationAsks, Translate.versionAsks, Translate.defaultCollationAsks, Translate.intervalAsks,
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
  "Flowtract also puts checks of the declared keys between the statements of these nodes, and normal execution says that these checks pass: a primary key is unique and without a NULL in its columns, and the values of a foreign key occur in the table it refers to. BigQuery does not check a declared key, but may rely on it and then return other rows, so that no other proposition holds of a run in which one is broken. Flowtract puts a check after the statements that add rows to the table or change them while the key is declared or can be there from an earlier run, for a foreign key also after the statements of the script that change the table it refers to and before the first statement where another node has changed that table in this run, after the statement that declares the key, and after the last statement where another entry of the project declares the key. That no place is missed is not proved. The reason: later statements, and others who read the table at that time, may rely on it."

/-- 意味: 宣言されたキーが破られると分かっている反例に、理由として書く文。 -/
def reasonKeyCheck : String := "on the input below the formal model permits a run whose rows break a key that the pipeline declares: BigQuery does not notice it, and may return other rows from queries that read the table"

end Flowtract.Verify
