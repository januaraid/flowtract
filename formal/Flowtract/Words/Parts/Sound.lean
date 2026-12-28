import Flowtract.Words.Parts.Followed
import Flowtract.GoogleSql.Tree.Placed

/-!
# Flowtract.Words.Parts.Sound — words for what a node uses and who makes it, and for the order of the columns of a call

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

/-! ## Who makes what a node uses (`Adapter.Makers`) -/

reading_noun soMade : "使うもの"
  note "ノードの SQL が使う関数、手続き、モデル。" := Adapter.Made
reading_phrase soMadeName (o : Adapter.Made) : "{o}の名前" := o.name
reading_phrase soMadeWord (o : Adapter.Made) (w : Adapter.Word) : "{w}が、{o}の種類のものの名前の前に書く語かどうか" note "モデルなら MODEL、ほかは FUNCTION か PROCEDURE。" := o.word w
reading_phrase soMadeNamed (o : Adapter.Made) (n : String) : "書かれた名前{n}が、{o}を指しうるかどうか"
  note "プロジェクトか、データセットまでを省いた名前も、指しうるとする。大文字と小文字は区別しない。" := o.named n
reading_phrase soOnlyUsed (ws : List Adapter.Word) : "近い順に並べた前の語{ws}から、続く名前のものが使われるだけか、列や別名だと分かるかどうか" := Adapter.onlyUsed ws
reading_phrase soPastIf (ws : List Adapter.Word) : "語の並び{ws}から、初めの IF、NOT、EXISTS を除いた残り" := Adapter.pastIf ws
reading_phrase soMakes (x : Adapter.Writer) (o : Adapter.Made) : "{x}の SQL のどこかで、{o}を作るか、変えるか、消しうるかどうか"
  note "使われるだけだと分からない所の名前を、どれも数える。" := x.makes o
reading_phrase soSettled (ns : List Adapter.RawNode) (n : Adapter.RawNode) (x : Adapter.Writer) : "{x}と{n}のどちらが先に動くかが、プロジェクトのノード{ns}の宣言された依存から決まるか、同じノードのものかどうか"
  note "どのモデルよりも先か後に動く要素（dbt の on-run-start と on-run-end）は、決まっているとする。" := Adapter.settledOrder ns n x
reading_phrase soScanned (xs : List Adapter.Writer) : "要素{xs}と、それぞれの SQL の語の並び" := Adapter.scanned xs
reading_phrase soUnordered (xs : Adapter.Scanned) (ns : List Adapter.RawNode) (n : Adapter.RawNode) (os : List Adapter.Made) :
    "{n}の使う{os}のうち、{xs}のどれかが作りえて、どちらが先かが{ns}の依存から決まらないものと、その要素の名前" note "無ければ値なし。" := Adapter.unorderedMaker? xs ns n os
reading_phrase soObjects (d : Translate.Done) : "{d}の使う関数、手続き、モデルの一覧" note "契約が答えたものと、SQL の字面が挙げるもの。" := d.objects
reading_phrase soMakerFault (xs : List Adapter.Writer) (ns : List Adapter.RawNode) (ds : List Translate.Done) :
    "ノード{ds}の使うものを、成果物の要素{xs}のどれかが、{ns}の依存から順の決まらないときに作りうるための、断る理由" note "無ければ値なし。" := Translate.makerFault? xs ns ds

reading_names Flowtract.Adapter.Writer.makes_named : "x" => "要素", "text" => "SQLの文字列", "o" => "使うもの", "a" => "前の語の並び", "b" => "後の語の並び", "w" => "種類の語", "n" => "書かれた名前", "r" => "名前の後の語"
reading_names Flowtract.Adapter.makers_settled : "writers" => "成果物の要素", "nodes" => "プロジェクトのノード", "n" => "使うノード", "os" => "使うものの一覧", "o" => "使うもの", "x" => "要素"
reading_names Flowtract.Translate.makers_ordered : "writers" => "成果物の要素", "nodes" => "プロジェクトのノード", "done" => "読み終えたノード", "d" => "使うノード", "o" => "使うもの", "x" => "要素"
reading_names Flowtract.Translate.step_makers : "sha" => "ハッシュ関数", "i" => "渡したもの", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "d" => "変換", "f" => "固定の内容", "ds" => "記述子", "done" => "読み終えたノード",
  "e" => "使うノード", "o" => "使うもの", "x" => "要素"

/-! ## The order of the columns of a call (`Tree.Placed`) -/

reading_phrase soMoved (M : Tree.Meaning) (mv : Tree.Moves) : "{M}で、{mv}が並べ替えるどのテーブル関数も、もとの関数と同じ引数に、同じ行を、列だけを並べ替えて返し、同じ失敗をするという条件" := M.Moved mv
reading_phrase soPlaced (mv : Tree.Moves) (s : Tree.Stmt) : "{s}の、どの深さにあるテーブル関数の呼び出しも、{mv}で列を並べ替えた関数の呼び出しに書き直した文"
  note "呼び出しは、同じ列を、新しい位置で取り出す。ほかは変わらない。" := s.placed mv
reading_names Flowtract.GoogleSql.Tree.Stmt.placed_ev : "M" => "関数の意味", "mv" => "列の並べ替え", "tables" => "テーブル", "s" => "文", "res" => "結果"

end Flowtract.Words
