import Flowtract.Words.Parts.Noticed
import Flowtract.Words.Parts.Key
import Flowtract.Translate.CallsFound
import Flowtract.Translate.KeysFound

/-!
# Flowtract.Words.Parts.Found — words for what the searches in the texts find

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

reading_phrase fdBareCall (n : String) : "書かれた関数の名前{n}から、先頭の SAFE. を除いたもの" := Translate.bareCall n
reading_phrase fdMissed (ns : List String) (sql : String) (m : Proto.Msg) : "文{sql}を、名前{ns}のどれかを指しうる呼び出しが、答え{m}の構文木に在って文字列から見つからないために断る理由" := Translate.missedCalls ns sql m
reading_phrase fdCalls (t : Translate.Desk) (z : Translate.ReadItem) : "{z}の構文木に在る、見える関数か契約の関数を指しうる呼び出しは、どれも、文字列から見つけた呼び出しの中に在る（読み取りに渡すもの：{t}）"
  note "見つけた呼び出しについて確かめた、名前のとおりに書いてあることと、契約の関数を別の関数と取り違えないことも、構文木の呼び出しについて成り立つ。" := Translate.CallsFound t z
reading_noun fdCallsFn : "構文木の呼び出しが文字列から見つかっているという条件" := Translate.CallsFound
reading_phrase fdTrail (env : Tree.Env) (s : Tree.Scope) (zs : List Translate.ReadItem) (s' : Tree.Scope) : "{s}が見える所から、文{zs}を順に読むと、{s'}が見える所に来る（木の外に尋ねることは{env}）" := Translate.Trail env s zs s'

reading_names Flowtract.Translate.step_calls_found : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Translate.step_keys_found : "sha" => "SHA-256の計算", "i" => "シェルの入力", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "d" => "渡された変換", "f" => "固定したもの", "ds" => "記述子", "done" => "読み終えたノード",
  "e" => "見ているノード", "path" => "実行の種類", "before" => "最初の範囲", "texts" => "ジョブの文字列", "zs" => "読んだ文の並び", "s" => "最後の範囲", "z" => "読んだ文", "t" => "テーブル", "k" => "キー", "e'" => "キーの伝わるノード"
reading_phrase fdSpared (env : Tree.Env) (t : String) (k : TableKey) (zs : List Translate.ReadItem) : "文{zs}のどれも、テーブル{t}のキー{k}を無くしうるものでない（木の外に尋ねることは{env}）"
  note "どの文の前でも、テーブルと、キーの指すテーブルが、消されたか、まだ無いと分かっているものでないことを含む。" := Translate.KeySpared env t k zs

reading_names Flowtract.Translate.step_kept_keys_found : "sha" => "SHA-256の計算", "i" => "シェルの入力", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "d" => "渡された変換", "f" => "固定したもの", "ds" => "記述子", "done" => "読み終えたノード",
  "e" => "見ているノード", "path" => "実行の種類", "before" => "最初の範囲", "texts" => "ジョブの文字列", "zs" => "読んだ文の並び", "s" => "最後の範囲", "z" => "読んだ文", "t" => "テーブル", "k" => "キー", "e'" => "キーの伝わるノード", "xs" => "前の文", "ys" => "後の文", "c" => "作る文", "p" => "書かれた主キー"

end Flowtract.Words
