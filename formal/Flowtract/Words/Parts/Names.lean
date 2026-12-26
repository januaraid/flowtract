import Flowtract.Words.Parts.Connected
import Flowtract.Translate.Names

/-!
# Flowtract.Words.Parts.Names — words for the names that a script uses

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

reading_phrase nmParts (s : String) : "名前{s}を、点で区切った部分の並び" := Tree.nameParts s
reading_phrase nmOnlyCase (a b : String) : "名前{a}と{b}の、区切った部分のうち、初めて違うもの（大文字と小文字だけが違わなければ値なし）" := Tree.onlyCase? a b
reading_phrase nmFirstOnlyCase (l : List String) : "名前の並び{l}の中の、大文字と小文字だけが違う 2 つの名前の、違う部分（無ければ値なし）" := Tree.firstOnlyCase? l
reading_phrase nmComputes (it : Tree.Script.Item) : "文{it}が、答えから式か問い合わせを読むものかどうか" note "読み飛ばす文、確認することだけを残す文、トランザクションの始まりと終わりは、そうでない。" := it.computes
reading_phrase nmCaseApart (l : List String) : "{l}の中に、大文字と小文字だけが違う 2 つの名前は無い" := Translate.CaseApart l
reading_phrase nmClear (t : Translate.Desk) (z : Translate.ReadItem) : "{z}では、テーブルも関数も名前のとおりに書かれていて、取り違えうる別の名前は無い（読み取りに渡すもの：{t}）"
  note "見えるテーブルどうし、呼べる関数どうしに、大文字と小文字だけが違う名前は無く、本体を読んだ関数の呼び出しを契約が答えることは無い。結果の列の順序が決まっていない呼び出しの結果は、列の名前だけで読む。" := Translate.NamesClear t z
reading_noun nmClearFn : "名前の取り違えが起こらないという条件" := Translate.NamesClear

reading_names Flowtract.GoogleSql.Tree.firstOnlyCase?_none : "l" => "名前の並び", "a" => "一方の名前", "b" => "他方の名前"
reading_names Flowtract.Translate.step_names_clear : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Translate.step_helpers_apart : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "ds" => "記述子",
  "cs" => "契約の一覧", "n" => "渡されたノード", "raw" => "成果物のノード", "tables" => "宣言した表", "x" => "途中のテーブルの名前", "s" => "プロジェクトの名前", "t" => "テーブル", "c" => "列"

end Flowtract.Words
