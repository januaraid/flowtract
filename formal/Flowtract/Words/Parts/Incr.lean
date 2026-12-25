import Flowtract.Words.Parts.Cases
import Flowtract.Words.Parts.ScriptNodes
import Flowtract.Words.Parts.TreeParts
import Flowtract.Translate.Sends

/-!
# Words for a whole pipeline of statements (`Tree.Script.Runs`, `Translate.Sends`)

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

/-! ## A run of queries and scripts -/

reading_noun incrWork : "ノードが 1 つの場合に実行するもの" note "1 つの問い合わせか、文を順に実行するスクリプト。" := Tree.Work
reading_phrase incrWorkQuery (n : Tree.Node) : "1 つの問い合わせ{n}" := Tree.Work.query n
reading_phrase incrWorkScript (s : Tree.Names) (outs : List (String × String)) (cs : List Tree.Command) (ms : List String) :
    "文{cs}を順に実行するスクリプト（前もって分かっていること：{s}、残るテーブルの、文の中での名前と後のノードが読む名前：{outs}、文ごとの関数の意味を決めるノード：{ms}）"
  := Tree.Work.script s outs cs ms
reading_phrase incrWorksEv (T : Tree.Tables) (M : String → Tree.Meaning) (its : List (String × Tree.Item)) (ws : List Tree.Work) (r : Except Core.Err (List (String × Tree.Item))) :
    "{T}と、前のノードが作った内容{its}の上で、{ws}を、ノードごとの解析木の意味{M}で順に実行した結果として、{r}が許される"
  note "スクリプトは文を 1 つずつ実行する。後のノードが読むのは、スクリプトが成功した後に残るテーブルの内容だけ。" := Tree.Works.Ev T M its ws r
reading_phrase incrWorksLeaves (T : Tree.Tables) (M : String → Tree.Meaning) (ws : List Tree.Work) (t : String) (r : Except Core.Err (List (List Value))) :
    "{T}のもとで{ws}を、ノードごとの解析木の意味{M}で、文のまま順に実行すると、対象{t}の結果として{r}が許される"
  note "スクリプトは文を 1 つずつ実行する。後のノードが読むのは、スクリプトが成功した後に残るテーブルの内容だけ。" := Tree.Works.Leaves T M ws t r

/-! ## What a node of a translation sends -/

reading_phrase incrChosen (desk : String → Translate.Desk) (ts : List Schema.Table) (moved : List String) (n : Adapter.RawNode) (b : Core.Branch) (w : Translate.Script) :
    "{w}は、場合{b}に{n}が実行するスクリプトである（読み取りの材料：{desk}、依存先のテーブル：{ts}、増分更新で内容の変わったノード：{moved}）"
  note "テーブルが無ければ作成、在れば増分更新、全件更新を求められて宣言が許せば全件更新のスクリプト。" := Translate.Chosen desk ts moved n b w
reading_phrase incrSends (desk : String → Translate.Desk) (ts : List Schema.Table) (moved : List String) (n : Adapter.RawNode) (s : Tree.Stage) (b : Core.Branch) (w : Tree.Work) :
    "{w}は、場合{b}に{n}が実行するものである（変換が渡した処理：{s}、読み取りの材料：{desk}、依存先のテーブル：{ts}、増分更新で内容の変わったノード：{moved}）"
  note "スクリプトの文は、枠組みが送るジョブの文字列から切り出した文への、解析器の答えを読んだもの。" := Translate.Sends desk ts moved n s b w
reading_phrase incrFromArtifact (i : Translate.StepInput) (d : Translate.Delivered) (rep : Adapter.ReadReport) (ds : Proto.Descriptors) (cs : List Translate.ContractDecl)
    (n : Translate.CoreNode) (b : Core.Branch) (w : Tree.Work) :
    "{w}は、場合{b}に{d}の{n}が実行するもので、{i}に含まれる解析器の答えと、成果物の読み取り{rep}にあるそのノードの SQL から来る（メッセージの型の表：{ds}、契約：{cs}）"
  := Translate.FromArtifact i d rep ds cs n b w

reading_phrase incrStored {U : Type} (F : Translate.FullTables U) : "{F}を、解析木が読むテーブルの内容として見たもの" note "値の意味を持たない列は、値なしとして見える。" := F.stored

/-! ## The checks behind the comparison -/

reading_phrase incrEvery (n : String) (x : Tree.Stage) : "ノード{n}の処理{x}の、どの場合の文も並べたもの" := Tree.Stage.every n x
reading_phrase incrLeft (n : String) (x : Tree.Stage) : "ノード{n}の処理{x}が残すテーブルかビューの、後のノードが読む名前の並び" := Tree.Stage.left n x
reading_phrase incrHides (es : Tree.Stages) (m : String) : "{es}のどれかのノードの途中の内容の名前が{m}であるかどうか" note "後のノードが読める、残るテーブルの名前は、途中の内容の名前に含めない。" := Tree.Stages.hides es m
reading_phrase incrApart (es : Tree.Stages) : "{es}のどの文も、ほかのノードの途中の内容を読まず、再帰の作業テーブルの名前を持つ途中の内容も無いかどうか" := Tree.Stages.apart es
reading_phrase incrMadeAs (n : String) (own : Tree.ScopeTable) (c : List Tree.Node) :
    "作成の文{c}がテーブル{n}を、{own}の列の型で作るかどうか" := Translate.madeAs n own c

reading_names Flowtract.Translate.step_statements : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "cs" => "契約の一覧",
  "all" => "契約の定数", "U" => "対応外の列の中身の型", "F" => "全列の実行前のテーブル", "ws" => "各ノードの実行内容", "ds" => "型の表", "t" => "結果のテーブル"

end Flowtract.Words
