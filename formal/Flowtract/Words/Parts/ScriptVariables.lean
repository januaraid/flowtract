import Flowtract.Words.Parts.TreeMeaning
import Flowtract.Words.Parts.ScriptNodes
import Flowtract.Words.Parts.ScriptRead
import Flowtract.Translate.Variables

/-!
# Flowtract.Words.Parts.ScriptVariables — words for a script before its variables became tables and its calls became bodies
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

reading_noun svValues : "変数の値と関数の定義" note "変数の名前ごとの、型と値。それと、文が呼ぶ、スクリプトの関数の定義。" := Tree.Values
reading_phrase svValue (V : Tree.Values) (n : String) : "{V}での、変数{n}の型と値（変数でなければ値なし）" := V.value n
reading_phrase svValueDefs (V : Tree.Values) : "{V}の持つ、関数の名前と定義の並び" := V.defs
reading_noun svTypes : "変数の型と関数の定義" note "読める変数の名前ごとの型。それと、文が呼ぶ、スクリプトの関数の定義。" := Tree.VarTypes
reading_phrase svType (τ : Tree.VarTypes) (n : String) : "{τ}での、変数{n}の型（変数でなければ値なし）" := τ.type n
reading_phrase svTypeDefs (τ : Tree.VarTypes) : "{τ}の持つ、関数の名前と定義の並び" := τ.defs
reading_noun svFunDef : "スクリプトの関数の定義" note "引数ごとの列、結果の型、引数をその列として読む本体の式を持つ。" := Tree.FunDef
reading_phrase svFunParams (d : Tree.FunDef) : "{d}の引数の列" := d.params
reading_phrase svFunType (d : Tree.FunDef) : "{d}の結果の型" := d.type
reading_phrase svFunBody (d : Tree.FunDef) : "{d}の本体の式" := d.body
reading_phrase svFunEv (M : Tree.Meaning) (d : Tree.FunDef) (vs : List Core.Value) (r : Except Err Core.Value) :
    "{M}のもとで、{d}を引数の値{vs}で呼んだ結果として、{r}が許される" note "引数の列に値を入れた 1 行の上で、本体を計算した結果。" := d.Ev M vs r
reading_phrase svDefinition (ds : List (String × Tree.FunDef)) (f : Tree.Fn) : "{ds}にある、関数{f}の定義（スクリプトの関数の呼び出しでなければ値なし）" := Tree.definition ds f
reading_phrase svReading (M : Tree.Meaning) (V : Tree.Values) : "{M}に、{V}を加えた、関数の意味"
  note "変数を読むことの結果は、その変数の値だけ。スクリプトの関数の結果は、引数の値の上で本体を計算した結果。" := M.reading V
reading_noun svAssign : "変数に値を入れる文" note "DECLARE と SET。書かれたとおりの値の式を持つ。" := Tree.Assign
reading_noun svOriginal : "変数と関数の呼び出しを残したままの文" note "変数を読む所が、変数のテーブルの読み取りに書き直される前の文。" := Tree.Original
reading_phrase svStep (M : Tree.Meaning) (τ : Tree.VarTypes) (E : String → Option Bool) (T : Tree.Tables) (st : Tree.State) (w : Tree.Original) (r : Except Err Tree.State) :
    "{M}と見える変数{τ}のもとで、状態{st}から{w}を実行した結果として、{r}が許される（スクリプトの前の内容：{T}、前からあるかの情報：{E}）"
  note "変数を読む式の値は、そのときの変数の値。スクリプトの関数の呼び出しは、引数を計算してから、その値の上で本体を計算する。" := Tree.Original.Step M τ E T st w r
reading_phrase svEv (E : String → Option Bool) (S : Tree.Meaning → Tree.Tables) (st : Tree.State) (ws : List (Tree.Meaning × Tree.VarTypes × Tree.Original)) (r : Tree.State × Option Err) :
    "変数と関数の呼び出しを残したままの文の並び{ws}を、状態{st}から順に実行した結果として、{r}が許される（スクリプトの前の内容：{S}、前からあるかの情報：{E}）"
  note "変数を読む式の値は、そのときの変数の値。スクリプトの関数の呼び出しは、引数を計算してから、その値の上で本体を計算する。結果は、終わった後の状態と、エラーで終わったときのエラー。" := Tree.Original.Ev E S st ws r
reading_phrase svStuck (E : String → Option Bool) (S : Tree.Meaning → Tree.Tables) (st : Tree.State) (cs : List (Tree.Meaning × Tree.Command)) :
    "文の並び{cs}を状態{st}から順に実行すると、結果を捨てる問い合わせか、分岐の条件を付けた文で、許される結果が 1 つも無いものに着きうる（スクリプトの前の内容：{S}、前からあるかの情報：{E}）"
  := Tree.Script.Stuck E S st cs
reading_phrase svIdle (M : Tree.Meaning) (τ : Tree.VarTypes) (T : Tree.Tables) (st : Tree.State) (w : Tree.Original) (e : Err) :
    "{M}と見える変数{τ}のもとで、状態{st}で行を変える文{w}が、その中のサブクエリか外部の呼び出しが何かの行の上で起こしうるエラー{e}で終わりうる（スクリプトの前の内容：{T}）"
  := Tree.Original.Idle M τ T st w e
reading_phrase svIdles (S : Tree.Meaning → Tree.Tables) (ws : List (Tree.Meaning × Tree.VarTypes × Tree.Original)) :
    "文の並び{ws}のどれかの、行を変える文が、その中のサブクエリか外部の呼び出しが何かの行の上で起こしうるエラーで終わりうる（スクリプトの前の内容：{S}）"
  := Tree.Idles S ws
reading_phrase svWrittenItems (t : Translate.Desk) (j k : Nat) (s : Tree.Scope) (its : List Tree.Script.Item) (ws : List (Tree.VarTypes × Tree.Original)) :
    "{ws}は、ジョブ{j}の{k}番目からの文{its}を、変数と関数の呼び出しを残したまま順に読んだものである（最初の文の前に見えるもの：{s}、読み取りに渡すもの：{t}）"
  note "番号は 0 から数える。文ごとに、見える変数の型と、呼ぶ関数の定義が付く。" := Translate.WrittenItems t j k s its ws
reading_phrase svWritten (t : Translate.Desk) (j : Nat) (s : Tree.Scope) (texts : List String) (ws : List (Tree.VarTypes × Tree.Original)) :
    "{ws}は、{j}番目からのジョブの文字列{texts}の文を、変数と関数の呼び出しを残したまま順に読んだものである（最初の文の前に見えるもの：{s}、読み取りに渡すもの：{t}）"
  note "番号は 0 から数える。文ごとに、見える変数の型と、呼ぶ関数の定義が付く。" := Translate.Written t j s texts ws

end Flowtract.Words
