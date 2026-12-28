import Flowtract.Words.Parts.Followed
import Flowtract.Words.Parts.Ops
import Flowtract.Translate.Evolves

/-!
# Flowtract.Words.Parts.Evolves — words for what is there after all statements of a script

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

reading_phrase evCallees (q : Core.Rel) : "計画{q}が呼ぶ外部の処理の一覧" := q.callees
reading_phrase evItemsLeave (t : Translate.Desk) (j k : Nat) (s : Tree.Scope) (its : List Tree.Script.Item) (w v : Tree.Script.Things) :
    "{t}の{j}番目のジョブの文{its}（最初の番号{k}、最初の文の前に見えるもの{s}）が、順に、どれも成功するとき、在るものは{w}から{v}に替わる"
  note "文 1 つの後に在るものは、公式文書のとおりに、この仕様で定める。" := Translate.ItemsLeave t j k s its w v
reading_phrase evJobsLeave (t : Translate.Desk) (j : Nat) (s : Tree.Scope) (ts : List String) (w v : Tree.Script.Things) :
    "{t}の{j}番目からのジョブの文字列{ts}（最初の文の前に見えるもの{s}）のどの文も、順に、成功するとき、在るものは{w}から{v}に替わる"
  note "文 1 つの後に在るものは、公式文書のとおりに、この仕様で定める。" := Translate.JobsLeave t j s ts w v

reading_names Flowtract.Translate.step_calls : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "n" => "ノード", "q" => "問い合わせの計画", "f" => "外部の処理"
reading_names Flowtract.Translate.step_creates : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "f" => "決まっているもの", "ds" => "記述子", "done" => "読み終えたノードの並び",
  "e" => "読み終えたノード", "tables" => "宣言した表", "path" => "実行の種類", "before" => "初めの範囲", "texts" => "送る文字列", "z" => "読んだ文", "ddl" => "DDLか", "c" => "作成の文", "joined" => "変数の表", "k" => "在るものの種類"
reading_names Flowtract.Translate.step_objects : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "f" => "決まっているもの", "ds" => "記述子", "done" => "読み終えたノードの並び",
  "e" => "読み終えたノード", "tables" => "宣言した表", "path" => "実行の種類", "before" => "初めの範囲", "texts" => "送る文字列", "w" => "初めの状態", "w'" => "終わりの状態", "cs" => "読んだ文の並び", "s" => "終わりの範囲",
  "o" => "在るもの", "name" => "名前", "apart" => "データセットの名前か"
reading_names Flowtract.Translate.step_models_there : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "f" => "決まっているもの", "ds" => "記述子", "done" => "読み終えたノードの並び",
  "e" => "読み終えたノード", "tables" => "宣言した表", "path" => "実行の種類", "before" => "初めの範囲", "texts" => "送る文字列", "z" => "読んだ文", "ddl" => "DDLか", "st" => "文の写し", "joined" => "変数の表",
  "m" => "モデルの名前", "b" => "使うノード", "q" => "問い合わせの計画", "c" => "外部の処理", "k" => "書かれたモデルの名前", "w" => "初めの状態", "w'" => "終わりの状態"

end Flowtract.Words
