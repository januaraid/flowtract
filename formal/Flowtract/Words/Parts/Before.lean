import Flowtract.Words.Parts.Cases
import Flowtract.Translate.Kept
import Flowtract.Translate.Checked
import Flowtract.Translate.QueryNames
import Flowtract.Translate.Written
import Flowtract.GoogleSql.Core.Fails

/-!
# Flowtract.Words.Parts.Before — words for what stands before a node, and for the place of a failure

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

/-! ## What the nodes before a node leave (`Translate.Before`) -/

reading_phrase bfBefore (es : Tree.Stages) (n : String) : "{es}のうち、名前{n}のノードより前にあるもの" := es.before n
reading_phrase bfMovedBefore (es : Tree.Stages) : "{es}のうち、後のノードがその名前を、書いた後の内容の名前に読み替えるものの一覧"
  note "実行の前の内容を持ち越すノードの名前と、操作が自分の名前のほかに残すテーブルの名前。" := Translate.movedBefore es
reading_phrase bfShownBefore (ts : List Schema.Table) (es : Tree.Stages) : "入力の宣言{ts}と{es}の後のノードを読むときに、解析器へ宣言できる表の一覧"
  note "ノードの作るテーブルと、操作が残すテーブルは、その処理の作る列を持ち、同じ名前の入力の宣言に代わる。期限は、ここでは述べない。" := Translate.shownBefore ts es
reading_phrase bfDeclsBefore (D : Tree.Decls) (es : Tree.Stages) : "はじめの宣言{D}に、{es}の作るテーブルを加えた、後の文から見える宣言" := Translate.declsBefore D es
reading_phrase bfFileInputs (d : Translate.Delivered) : "{d}の入力テーブルのうち、操作が作る外部テーブルの、ファイルの行を表すものの宣言" := d.fileInputs
reading_phrase bfDeclared (i : Translate.StepInput) : "{i}が渡す、入力テーブルのスキーマの宣言（読めなければ空の一覧）" := i.declared
reading_phrase bfShownTables (i : Translate.StepInput) (es : Tree.Stages) (ts : List Schema.Table) :
    "{ts}のどの表の列も、{i}が渡すスキーマの宣言か、{es}の処理が作る、同じ名前のテーブルの列と、そのまま同じである"
  note "期限だけは、宣言と違ってよい。" := Translate.ShownTables i es ts
reading_phrase bfPlainPlan (snap : Bool) (desk : String → Translate.Desk) (D : Tree.Decls) (ts : List Schema.Table) (moved : List String) (n : Adapter.RawNode) (sql : String)
    (s : Tree.Stage) (pl : Option Rel) :
    "{n}の処理{s}とともに記録した、書き加える前の計画{pl}は、変換が何かを書き加えるビューか問い合わせなら、同じ SQL への答えを読んだ、書き加えの無い文の計画であり、そのほかでは値なしである（解析した SQL：{sql}、読み取りの材料：{desk}、依存先のテーブル：{ts}、増分更新で内容の変わったノード：{moved}、文から見える宣言：{D}、読んだ時点の写し取りとして載るか：{snap}）"
  note "書き加えるのは、期限で行が消えることと、マテリアライズドビューの保存した値と計算した値の違い。" := Translate.PlainPlan snap desk D ts moved n sql s pl
reading_phrase bfReadAfter (i : Translate.StepInput) (snap : Bool) (desk : String → Translate.Desk) (cs : List Translate.ContractDecl) (es : Tree.Stages) (ts : List Schema.Table)
    (n : Adapter.RawNode) (sql : String) (s : Tree.Stage) (pl : Option Rel) :
    "{n}は、{es}の後に読んだもので、依存先のテーブルの宣言{ts}、処理{s}、書き加える前の計画{pl}は、{i}が渡す宣言と、解析器の答えと、前のノードの処理から決まる（解析した SQL：{sql}、読み取りの材料：{desk}、契約：{cs}、読んだ時点の写し取りとして載るか：{snap}）"
  := Translate.ReadAfter i snap desk cs es ts n sql s pl
reading_phrase bfReadInTurn (i : Translate.StepInput) (d : Translate.Delivered) (ds : Proto.Descriptors) (cs : List Translate.ContractDecl) (done : List Translate.Done) :
    "{done}のどのノードも、{i}から{d}を渡した変換が、その並びでそれより前にあるノードの後に、成果物のノードを読んだものであり、宣言した表、処理、書き加える前の計画は、渡された宣言と、解析器の答えと、前のノードの処理から決まる（契約：{cs}、メッセージの型の表：{ds}）"
  := Translate.ReadInTurn i d ds cs done

reading_phrase bfConvertedBefore (D : Tree.Decls) (es : Tree.Stages) : "渡されたパイプラインの変換で、はじめの宣言{D}に{es}の結果を加えた、後のノードから見える宣言"
  note "加わるのは、ノードの後に読む名前だけである。更新するノードでは、更新の後の内容の名前である。" := Translate.convertedBefore D es
reading_phrase bfKeptNames (es : Tree.Stages) : "{es}のノードと、操作が自分の名前のほかに残すテーブルの、名前の一覧" := Translate.keptNames es
reading_phrase bfPlainText (snap : Bool) (desk : String → Translate.Desk) (D : Tree.Decls) (ts : List Schema.Table) (moved : List String) (n : Adapter.RawNode) (sql : String)
    (s : Tree.Stmt) (pl : Option Rel) :
    "{n}の渡された文{s}と、記録した計画{pl}は、解析器の答えを読んだ同じ 1 つの文から来ていて、渡された文には、行が期限で消えることの書き加え、更新されるテーブルを読む名前の替え、ビューとしての形のほかに違いが無い（記録が無ければ、検査は渡された計画そのものを見る）（解析した SQL：{sql}、読み取りの材料：{desk}、依存先のテーブル：{ts}、増分更新で内容の変わったノード：{moved}、文から見える宣言：{D}、読んだ時点の写し取りとして載るか：{snap}）"
  note "ビューとしての形は、論理ビューでは読む時点の写し取り、マテリアライズドビューでは保存した値と計算した値の違いの書き加え。" := Translate.PlainText snap desk D ts moved n sql s pl

/-! ## The place of a failure -/

reading_phrase bfSiteAt (q : Rel) (s : Site) (p : List Nat) : "計算の場所が{s}の問い合わせ{q}の中の、位置{p}の演算の、計算の場所"
  note "条件と結合の下では、行の一部しか要らないことも印してある。" := q.siteAt s p
reading_phrase bfRunReaches (E : RunWorld) (c : Core.Closure) (st : Nat → Step) (db : Core.Database) (n : String) (db' : Core.Database) :
    "{E}と選択{st}のもとで、入力{db}に対して{c}を実行すると、ノード{n}より前のノードはどれも成功し、その後のテーブルの状態は{db'}である"
  := Core.Closure.RunReaches E c st db n db'

/-! ## Names of variables -/

reading_names Flowtract.Translate.step_kept_checked : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "ds" => "型の表",
  "ks" => "契約の一覧", "tr" => "対象の報告", "sources" => "外部の入力テーブル", "done" => "読み終えたノードの並び", "cs" => "変換の並び"
reading_names Flowtract.Translate.step_view_plans : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "ds" => "型の表", "cs" => "契約の一覧",
  "done" => "読み終えたノードの並び", "xs" => "変換の並び", "k" => "位置", "e" => "読み終えたノード", "x" => "変換したノード", "s" => "渡された文", "v" => "写し取りの印", "snap" => "読む時点の印",
  "cols" => "出力の列", "q" => "渡された計画", "y" => "列の保存", "m" => "前のノードの残す名前", "n" => "名前"

end Flowtract.Words
