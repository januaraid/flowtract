import Flowtract.Translate.ReferenceSaid

/-!
# Flowtract.Translate.ScriptForms — which forms of a script are proved to be read as they are written

A list for people, computed from the constructors the reader has for the parts of a script (`GoogleSql.Tree.Control.Prog`, `GoogleSql.Tree.Script.Shape`): a constructor that is added has to be given a form here, or this
module does not compile. `partRole_form` ties "proved for a delivered translation" to what `step_said_run` accepts. The table in docs/script-forms.md is written from `formsTable` and compared by `formal/scripts/verify.sh`.
Whether a form that is called `matched` has its rule in `Reference.Matched`, and whether `Desk.shapes` accepts one that is called `checked`, is written by hand.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Part Shape)

/-- 意味: 書かれたスクリプトとの対応の証明の状態。

* `delivered` — 渡された変換について証明した（`step_said_run`）
* `checked` — 変換のたびに、書かれたスクリプトと比べて確かめる（`Desk.shapes`、`step_shaped_run`）。確かめられないものは断る
* `matched` — 対応の条件（`Matched`）を仮定した証明はあるが、変換のときに確かめる計算が無いので、いまは断る
* `unproved` — 証明していないので、いまは断る
* `refused` — 読み取りが断る -/
inductive FormState where
  | delivered
  | checked
  | matched
  | unproved
  | refused
  deriving DecidableEq

def FormState.words : FormState → String
  | .delivered => "渡された変換について済"
  | .checked => "変換のときに確かめて済"
  | .matched => "いまは断る（条件を仮定した証明はある）"
  | .unproved => "いまは断る（未証明）"
  | .refused => "断る"

/-- 意味: スクリプトの部分の形。`Shape` の構成子と、制御の構成子（`Control.Prog`）から来る。 -/
inductive ScriptForm where
  | change | ddl | plain | condition | raise | choice | handler | listLoop | loop | declare | set | fields | subject | caseTest | turn | row | unturned | close | execute | call | back | outside | procedure | tableFunction
  | commit | rollback | zone | leave | region | other
  deriving DecidableEq

def ScriptForm.all : List ScriptForm :=
  [.change, .ddl, .plain, .condition, .raise, .choice, .handler, .listLoop, .loop, .declare, .set, .fields, .subject, .caseTest, .turn, .row, .unturned, .close, .execute, .call, .back, .outside, .procedure, .tableFunction,
   .commit, .rollback, .zone, .leave, .region, .other]

theorem ScriptForm.mem_all (f : ScriptForm) : f ∈ ScriptForm.all := by cases f <;> decide

/-- 意味: 文か条件の場所の形。 -/
def shapeForm : Shape → ScriptForm
  | .change => .change
  | .statement true | .routine _ => .ddl
  | .statement false => .plain
  | .declare .. => .declare
  | .set .. => .set
  | .fields .. => .fields
  | .other _ => .other
  | .leave => .leave
  | .subject _ => .subject
  | .test none _ => .condition
  | .test (some _) _ => .caseTest
  | .turn _ => .turn
  | .row .. => .row
  | .unturned .. => .unturned
  | .close _ => .close
  | .execute _ => .execute
  | .call _ => .call
  | .back _ => .back
  | .outside .. => .outside
  | .defined .. => .procedure
  | .tableFunction .. => .tableFunction
  | .transaction _ none => .commit
  | .transaction _ (some _) => .rollback
  | .zone _ => .zone
  | .region => .region

/-- 意味: 文の並びの、最初の部分の形。並びが空なら「なし」。 -/
def progForm : GoogleSql.Tree.Control.Prog Part → Option ScriptForm
  | .done => none
  | .stmt a _ => some (shapeForm a.shape)
  | .raise .. => some .raise
  | .ifs .. => some .choice
  | .guarded .. => some .handler
  | .each .. => some .listLoop
  | .loop .. => some .loop

def ScriptForm.state : ScriptForm → FormState
  | .change | .ddl | .plain | .condition | .raise | .choice | .declare | .set => .delivered
  | .handler | .listLoop | .loop | .fields | .subject | .caseTest | .turn | .row | .unturned | .close | .commit | .leave | .region | .outside | .execute | .call | .back | .procedure => .checked
  | .rollback | .zone => .matched
  | .tableFunction => .unproved
  | .other => .refused

/-- 意味: 形の説明と、状態に付く条件か、足りないもの。 -/
def ScriptForm.words : ScriptForm → String × String
  | .change => ("SELECT、INSERT、UPDATE、DELETE、MERGE、TRUNCATE", "1 つの文として読んだもの。キーや既定の値の検査が付いて、いくつもの文になるものは、変換のときに確かめて済")
  | .ddl => ("CREATE、DROP、ALTER など", "1 つの文として読んだ CREATE と DROP。CREATE FUNCTION と、読む文の無いもの（GRANT、SET OPTIONS）は、変換のときに確かめて済。本体に問い合わせがあるか、ANY TYPE の引数を取る関数の CREATE FUNCTION は、いまは断る（未証明）。列を変える ALTER は、いまは断る（条件を仮定した証明はある）")
  | .plain => ("ASSERT など", "")
  | .condition => ("IF、ELSEIF、CASE WHEN の条件", "")
  | .raise => ("RAISE", "伝える文言は、区別しない")
  | .choice => ("IF、CASE による分岐", "どちらの部分も、この表の「渡された変換について済」の形だけか、必ず失敗するもの")
  | .handler => ("BEGIN … EXCEPTION WHEN ERROR", "ハンドラーが必ず失敗するものだけ。普通に終わりうるハンドラーは、断る")
  | .listLoop => ("FOR … IN", "行に FLOAT64 があるものは、断る")
  | .loop => ("WHILE、LOOP、REPEAT", "")
  | .declare => ("DECLARE", "名前 1 つに、値を入れる文を 1 つ読む。配列の変数も含む（NULL の配列は、NULL のままと空の配列の両方を許す）。配列や STRUCT の中の長さや桁数の制限、変数の型と違う型の定数は、変換のときに確かめて済。FLOAT64 を含む変数は、断る（0 の符号が失われるため）")
  | .set => ("SET x = e", "DECLARE と同じ")
  | .fields => ("SET (x, y) = e", "`(SELECT AS STRUCT …)` は、いつも 1 行のもの（FROM が無いか、GROUP BY の無い集計）だけ")
  | .subject => ("CASE x の x", "")
  | .caseTest => ("CASE x WHEN v の比較", "")
  | .turn => ("繰り返しの条件", "")
  | .row => ("FOR の 1 回分の行", "")
  | .unturned => ("行の無い FOR", "")
  | .close => ("BEGIN … END の終わり", "")
  | .execute => ("EXECUTE IMMEDIATE", "計算できる文字列は、文字列の式、USING の値、INTO の変数と、中の文を比べる。その文字列を BigQuery が、読んだ文と読むことは、別に示すこととして残る。中の文の種類は、文字列の構文木とは比べない。INTO の列は、変数と同じ型だけ（違えば断る）。文字列が既定の時間帯を設定するものは、いまは断る。契約によるもの（計算できない文字列）には、下の、外の手続きの CALL と同じ条件が付く。文字列が NULL のときに何が起きるかは、公式文書に無い（BigQuery で 1 回試したときは失敗した）ので、書かれた文の意味は、失敗、何もしないこと、INTO の変数が NULL になることのどれも許し、読んだ文は失敗する")
  | .call => ("スクリプトの作る手続きの CALL の始まり", "既定の時間帯を設定した後のものと、OUT か INOUT の引数が配列のものは、断る。引数の値に、値かエラーのどちらかがあることを仮定する（検査が示すのは、定数、変数と、モデルに意味のある関数と型の変換からなる式だけ。引数の型と違う型は、暗黙に変換されるものを含む）。比べるのは、引数の名前、型、向き、隠す変数、値を受け取る変数と、CALL ごとの本体。引数の型に長さか桁数のあるものは断る")
  | .back => ("その終わり", "")
  | .outside => ("外の手続きの CALL（契約による）", "契約の述べる効果の全部を、読んだ文と比べる。書くテーブル、入れる変数、契約の関数、関数の読むテーブル、引数の数である。列の対応と、引数の式の中身は、比べない（解析器の答え）。処理が契約のとおりにすること（外で確認）と、引数と文字列の式に値かエラーのどちらかがあることは、別に示すこととして残る。開いたトランザクションの中と、既定の時間帯を設定した後のものは、断る")
  | .procedure => ("CREATE OR REPLACE PROCEDURE", "スクリプト自身の文の並びにあるものだけ。本体は、その後の最初の CALL の所に開いたもので、CREATE の文字列と本体を比べることはしない。呼ばない手続きは、行も列も変えない文とする。BigQuery が断らないことは、別に示すこととして残る")
  | .tableFunction => ("CREATE TABLE FUNCTION", "書かれたスクリプトの対応する形が無い")
  | .commit => ("BEGIN TRANSACTION と COMMIT", "中の CREATE と DROP は、一時テーブルのものだけ（ほかは断る）")
  | .rollback => ("BEGIN TRANSACTION と ROLLBACK", "同上")
  | .zone => ("SET @@time_zone = e", "定数だけ。計算した時間帯は、証明ができるまで断る")
  | .leave => ("RETURN", "IF か、x の無い CASE の THEN の側で終わる RETURN の後の文は、ELSE の側に移して読む。ELSE の側で終わり THEN の側が続くもの、後ろに文のあるブロックと `CASE x` の中のもの、繰り返しとハンドラーの文の中のものと、呼び出した手続きの中のものは、断る。ハンドラーで守られた側（BEGIN から EXCEPTION まで）の RETURN は、後ろに文が無ければ受け付ける")
  | .region => ("分岐の部分と RAISE の場所の印", "文ではないので、読むものは無い")
  | .other => ("ほかの文", "")

/-- **"Proved for a delivered translation" is what the theorem accepts.**

題名: 一覧で「渡された変換について済」とした形の文と条件は、証明が受け付ける場所とちょうど同じである

変数:
* `a` — スクリプトの文か条件 -/
theorem partRole_form (a : Part) : decide (partRole a ≠ .other) = decide ((shapeForm a.shape).state = .delivered) := by
  unfold partRole shapeForm
  split <;> split <;> simp_all [ScriptForm.state]

/-- 意味: docs/script-forms.md に載せる表。 -/
def formsTable : String :=
  "| 形 | 状態 | 条件か、足りないもの |\n|---|---|---|\n" ++ String.join (ScriptForm.all.map fun f => "| " ++ f.words.1 ++ " | " ++ f.state.words ++ " | " ++ f.words.2 ++ " |\n")

end Flowtract.Translate
