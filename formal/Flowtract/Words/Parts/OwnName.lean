import Flowtract.Words.Parts.Connected
import Flowtract.Translate.OwnName

/-!
# Flowtract.Words.Parts.OwnName — words for the name of a view that is made once

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

reading_phrase onWhole (t : Translate.Desk) (j : Nat) (s : Tree.Scope) (texts : List String) (zs : List Translate.ReadItem) :
    "{zs}は、番号{j}からのジョブ{texts}にあるすべての文を、送る順に読んだものである（最初の文の前に見えるもの：{s}、読み取りに渡すもの：{t}）" := Translate.Whole t j s texts zs
reading_phrase onMakes (z : Translate.ReadItem) (env : Tree.Env) (n : String) : "{z}は、名前{n}のテーブルを作る CREATE の文である（読み取りの環境：{env}）"
  note "OR REPLACE、IF NOT EXISTS、LIKE、COPY、CLONE のものと、一時的なテーブルを作るものも入る。外部テーブルとモデルを作る文は入らない。" := z.Makes env n false
reading_phrase onMakesAny (z : Translate.ReadItem) (env : Tree.Env) (n : String) (view : Bool) : "{z}は、名前{n}のビュー（{view}のとき）かテーブル（ほかのとき）を作る CREATE の文である（読み取りの環境：{env}）"
  note "OR REPLACE、IF NOT EXISTS、LIKE、COPY、CLONE のものと、一時的なテーブルを作るものも入る。外部テーブルとモデルを作る文は入らない。" := z.Makes env n view
reading_phrase onMadeOnce (env : Tree.Env) (n : String) (zs : List Translate.ReadItem) : "{zs}に、名前{n}のビューかテーブルを作る CREATE の文は、多くても 1 つである（読み取りの環境：{env}）" := Translate.MadeOnce env n zs
reading_phrase onNamedOnce (t : Translate.Desk) (n : Adapter.RawNode) (s : Tree.Scope) (texts : List String) :
    "ジョブ{texts}を{s}の見えるところから読んだ文のうち、ノード{n}の名前のビューかテーブルを作る CREATE の文は、多くても 1 つであり、そのノードが操作なら、その名前のテーブルを作る文は無い（読み取りに渡すもの：{t}）" := Translate.NamedOnce t n s texts

reading_names Flowtract.Translate.step_named_once : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "f" => "決まっているもの", "ds" => "記述子", "done" => "読み終えたノードの並び",
  "e" => "読み終えたノード", "v" => "ビューかどうか", "q" => "問い合わせ", "path" => "実行の種類", "before" => "初めの範囲", "texts" => "送る文字列"

end Flowtract.Words
