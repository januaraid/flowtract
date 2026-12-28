import Flowtract.Words.Parts.Answered
import Flowtract.Words.Parts.Before
import Flowtract.Words.Parts.Meanwhile
import Flowtract.Translate.ThinnedView

/-!
# Flowtract.Words.Parts.Thinned — words for views whose query is evaluated while rows go by age (`Translate.ThinnedView`)

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

reading_phrase tvReadView (desk : String → Translate.Desk) (ts : List Schema.Table) (moved : List String) (n : Adapter.RawNode) (sql : String) (q : Tree.Stmt) (f : String → String) (e : Schema.Expiry) :
    "{q}は、材料{desk}で読んだ、ビュー{n}の書き加えの無い問い合わせであり、名前の読み先は{f}、結果の行の期限は{e}である（SQL：{sql}、依存先のテーブル：{ts}、増分更新で内容の変わったノード：{moved}）"
  note "期限で行が消えることは、まだ書き加えていない。ほかの文も送るビューでは、送る文を読んだ並びの中の 1 つの文の問い合わせ。その文がビューを作るなら、ビューの行が自分の期限で消えることは無い。" := Translate.ReadView desk ts moved n sql q f e
reading_phrase tvThinnedView (D : Tree.Decls) (E : RunWorld) (ts : List Schema.Table) (f : String → String) (e : Schema.Expiry) (q : Tree.Stmt) (r : String) (S : Tree.Tables) (res : Except Err (List (List Value))) :
    "見えるテーブルの内容{S}のもとで、文{r}のためにビューの問い合わせ{q}を計算した結果として、{res}が許される（宣言：{D}、環境：{E}、依存先のテーブル：{ts}、名前の読み先：{f}、結果の行の期限：{e}）"
  note "走査のそれぞれが、消えうる行の違う一部を欠いてよく、結果の行からも、ビューの期限で消えうる行が消えてよい。期限つきのテーブルの行には、列の数だけの値があるとする。" := Translate.ThinnedView D E ts f e q r S res
reading_noun tvViewReading : "ビューの問い合わせの読み方" note "読んだとおりの問い合わせ、依存先のテーブル、名前の読み先、結果の行の期限、マテリアライズドビューかどうか。" := Translate.ViewReading
reading_phrase tvQuery (v : Translate.ViewReading) : "{v}の問い合わせ" := Translate.ViewReading.query v
reading_phrase tvTables (v : Translate.ViewReading) : "{v}の依存先のテーブル" := Translate.ViewReading.tables v
reading_phrase tvNames (v : Translate.ViewReading) : "{v}の名前の読み先" := Translate.ViewReading.names v
reading_phrase tvAge (v : Translate.ViewReading) : "{v}の結果の行の期限" := Translate.ViewReading.age v
reading_phrase tvCached (v : Translate.ViewReading) : "{v}がマテリアライズドビューのものかどうか" := Translate.ViewReading.cached v
reading_phrase tvThinning (D : Tree.Decls) (E : RunWorld) (k : String → Option Translate.ViewReading) : "ビューの読み方の表{k}の挙げるビューが、宣言{D}と環境{E}で与えてよい行の決まり"
  note "読んだとおりの問い合わせの、どの走査も消えうる行のいくつかを欠いてよい結果。マテリアライズドビューでは、その値のそれぞれが、計算したままか、保存した後の値。" := Translate.thinning D E k

reading_names Flowtract.Translate.step_thinned_run : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "cs" => "契約の一覧", "k" => "ビューの読み方の表", "raw" => "成果物のノード", "v" => "ビューの読み方", "s" => "渡された木",
  "p" => "場合", "all" => "契約の定数", "U" => "対応外の列の中身の型", "F" => "全列の入力テーブル", "post" => "要件の条件", "E'" => "もう一つの実行の世界", "res" => "実行の結果", "its" => "ノードの名前の内容", "t" => "結果のテーブル"
reading_names Flowtract.Translate.Origin.readView : "desk" => "読み取りの材料", "ages" => "期限つきの宣言", "tables" => "依存先テーブル", "moved" => "内容の変わったノード", "n" => "ビュー", "source" => "渡された処理", "snap" => "読んだ時点の写しかどうか",
  "D" => "解析木の宣言", "sql" => "SQL", "s" => "渡された木", "q" => "読んだ問い合わせ", "σ" => "名前の読み先", "e" => "結果の行の期限", "r" => "読む文の名前", "S" => "見えるテーブルの内容", "res" => "計算の結果"

end Flowtract.Words
