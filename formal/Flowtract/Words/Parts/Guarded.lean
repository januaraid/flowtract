import Flowtract.Words.Trees
import Flowtract.Words.Conversion
import Flowtract.Words.Core
import Flowtract.Words.Verify
import Flowtract.GoogleSql.Tree.Script

/-!
# Words for statements that are run on some paths only

The definitions by which a statement in a branch of IF or CASE gets its condition (`Core.Gate`, `Tree.Command.gated`). Each entry was written after reading its
definition.
-/

open Flowtract Flowtract.GoogleSql
namespace Flowtract.Words

open Core in
reading_noun gdGate : "文を実行する条件" note "条件の変数を持つテーブルと、文の直前の、書くテーブルの内容の名前。変数が TRUE のときだけ文を実行し、ほかでは直前の内容が残る。" := Gate
reading_phrase gdGateMk (f : String) (b : Option String) : "変数のテーブル{f}の値が TRUE のときだけ実行し、ほかでは直前の内容{b}を残すという条件" := Core.Gate.mk f b
reading_phrase gdGateFlag (g : Core.Gate) : "{g}の変数のテーブルの名前" := g.flag
reading_phrase gdGateBefore (g : Core.Gate) : "{g}の、文の直前の内容の名前（無ければ値なし）" := g.before
reading_phrase gdScopeBranch (s : Tree.Scope) (n : String) (cs : List Tree.Command) :
    "行を変える文{cs}を、変数{n}が TRUE のときだけ実行するものにしたもの（{s}に変数が無いか、行を変える文でなければ断る理由）" := Tree.Scope.branch s n cs
reading_phrase gdMade (c : Tree.Command) : "{c}は、結果を誰も読まない問い合わせである" note "条件が付いていてもよい。" := Tree.Command.Made c
reading_phrase gdOriginalMade (w : Tree.Original) : "{w}が、結果を誰も読まない問い合わせかどうか" := Tree.Original.made w
reading_phrase gdItemExposed (i : Tree.Script.Item) (m : Proto.Msg) : "{i}は一部の道でだけ実行する文で、解析器の答え{m}に、実行しない道でも計算されうる式があるかどうか" := Tree.Script.Item.exposed i m
reading_phrase gdCutFlag (c : Tree.Cut) : "{c}から作る文を実行するかどうかを決める変数の名前（行を変える文でないか、いつも実行するなら値なし）" := Tree.Cut.flag? c
reading_phrase gdItemGate (i : Tree.Script.Item) : "{i}を実行するかどうかを決める変数の名前（無ければ値なし）" := Tree.Script.Item.gate i
reading_phrase gdChanging : "行だけを変える文の、構文木での種類の一覧" := Tree.changingStatements

end Flowtract.Words
