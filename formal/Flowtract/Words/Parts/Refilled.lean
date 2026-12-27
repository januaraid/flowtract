import Flowtract.Words.Parts.Whole
import Flowtract.Words.Parts.Scripts
import Flowtract.Words.Parts.ScriptRead
import Flowtract.Words.Parts.ScriptVariables
import Flowtract.GoogleSql.Tree.Script.Refilled

/-!
# Words for the tables that outside processing writes

What a contract of an effect says of a table, and what the script knows of the table afterwards. Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

reading_phrase rfGivesTable (g : Gives) : "{g}にあたるテーブルの名前（テーブルでなければ値なし）" := Gives.table? g
reading_phrase rfGivesMakes (g : Gives) : "{g}のテーブルを、処理が作るか作り直すかどうか" := Gives.makes g
reading_phrase rfUnzoned (s : Tree.Scope) : "{s}の、既定の値の記録から、前のタイムゾーンで計算した値を除いたもの"
  note "SET @@time_zone の無いスクリプトでは、そのまま。" := Tree.Scope.unzoned s
reading_phrase rfSameColumn (a b : String) : "{a}と{b}が、大文字と小文字を区別しなければ同じ列の名前かどうか" := Tree.sameColumn a b
reading_phrase rfOriginalOther (c : Tree.Command) : "変数への代入ではない文{c}" := Tree.Original.other c
reading_phrase rfServedPieces (s : Tree.Served) (w n q t : String) (own : Bool) (h : List String) :
    "{s}の述べるテーブル{n}の新しい行を、関数の呼び出し{q}から書く文の並び（処理：{w}、一時テーブル：{t}、テーブル自身を読むか：{own}、見えない変数：{h}）"
  note "作り直すと述べていれば作り直す文、行だけを変えると述べていれば行を入れ替える文。" := Tree.Served.pieces s w n q t own h

reading_names Flowtract.GoogleSql.Tree.item_refilled : "env" => "読み取りの環境", "s" => "見えるもの", "it" => "行の入れ替えの文", "m" => "解析器の答え", "r" => "読んだ結果",
  "columns" => "契約の結果の列", "x" => "文の動作", "t" => "書き先のテーブル", "ss" => "新しい行の元", "late" => "キーの確認の文", "y" => "知られているテーブル", "c" => "列", "n" => "結果の列名"

end Flowtract.Words
