import Flowtract.Words.Parts.TreeMeaning
import Flowtract.Words.Parts.ScriptNodes
import Flowtract.Words.Parts.ScriptRead
import Flowtract.Translate.Variables

/-!
# Flowtract.Words.Parts.ScriptVariables — words for a script before its variables became tables
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

reading_noun svValues : "変数の値" note "変数の名前ごとの、型と値。" := Tree.Values
reading_noun svTypes : "変数の型" note "読める変数の名前ごとの型。" := Tree.VarTypes
reading_noun svAssign : "変数に値を入れる文" note "DECLARE と SET。書かれたとおりの値の式を持つ。" := Tree.Assign
reading_noun svOriginal : "変数を残したままの文" note "変数を読む所が、変数のテーブルの読み取りに書き直される前の文。" := Tree.Original
reading_phrase svStep (M : Tree.Meaning) (τ : Tree.VarTypes) (E : String → Option Bool) (T : Tree.Tables) (st : Tree.State) (w : Tree.Original) (r : Except Err Tree.State) :
    "{M}と見える変数{τ}のもとで、状態{st}から{w}を実行した結果として、{r}が許される（スクリプトの前の内容：{T}、前からあるかの情報：{E}）"
  note "変数を読む式の値は、そのときの変数の値。" := Tree.Original.Step M τ E T st w r
reading_phrase svEv (E : String → Option Bool) (S : Tree.Meaning → Tree.Tables) (st : Tree.State) (ws : List (Tree.Meaning × Tree.VarTypes × Tree.Original)) (r : Tree.State × Option Err) :
    "変数を残したままの文の並び{ws}を、状態{st}から順に実行した結果として、{r}が許される（スクリプトの前の内容：{S}、前からあるかの情報：{E}）"
  note "変数を読む式の値は、そのときの変数の値。結果は、終わった後の状態と、エラーで終わったときのエラー。" := Tree.Original.Ev E S st ws r
reading_phrase svStuck (E : String → Option Bool) (S : Tree.Meaning → Tree.Tables) (st : Tree.State) (cs : List (Tree.Meaning × Tree.Command)) :
    "文の並び{cs}を状態{st}から順に実行すると、結果を捨てる問い合わせか、分岐の条件を付けた文で、許される結果が 1 つも無いものに着きうる（スクリプトの前の内容：{S}、前からあるかの情報：{E}）"
  := Tree.Script.Stuck E S st cs
reading_phrase svIdle (M : Tree.Meaning) (τ : Tree.VarTypes) (T : Tree.Tables) (st : Tree.State) (w : Tree.Original) (e : Err) :
    "{M}と見える変数{τ}のもとで、状態{st}で行を変える文{w}が、その中のサブクエリか外部の呼び出しが何かの行の上で起こしうるエラー{e}で終わりうる（スクリプトの前の内容：{T}）"
  := Tree.Original.Idle M τ T st w e
reading_phrase svWrittenItems (t : Translate.Desk) (j k : Nat) (s : Tree.Scope) (its : List Tree.Script.Item) (ws : List (Tree.VarTypes × Tree.Original)) :
    "{ws}は、ジョブ{j}の{k}番目からの文{its}を、変数を残したまま順に読んだものである（最初の文の前に見えるもの：{s}、読み取りに渡すもの：{t}）"
  note "番号は 0 から数える。文ごとに、見える変数の型が付く。" := Translate.WrittenItems t j k s its ws
reading_phrase svWritten (t : Translate.Desk) (j : Nat) (s : Tree.Scope) (texts : List String) (ws : List (Tree.VarTypes × Tree.Original)) :
    "{ws}は、{j}番目からのジョブの文字列{texts}の文を、変数を残したまま順に読んだものである（最初の文の前に見えるもの：{s}、読み取りに渡すもの：{t}）"
  note "番号は 0 から数える。文ごとに、見える変数の型が付く。" := Translate.Written t j s texts ws

end Flowtract.Words
