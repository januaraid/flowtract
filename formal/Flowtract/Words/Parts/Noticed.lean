import Flowtract.Words.Parts.Copied
import Flowtract.Words.Parts.Names
import Flowtract.Translate.Noticed

/-!
# Flowtract.Words.Parts.Noticed — words for what a delivered translation does not contain

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

reading_phrase ntExpiry (os : List Tree.RawOption) : "設定{os}に、分割の期限（partition_expiration_days）が書いてある"
  note "名前の大文字と小文字は区別しない。値は問わない。" := Tree.ExpiryWritten os
reading_phrase ntOptions (st : Tree.RawStmt) : "文{st}がテーブルかビューに付ける設定の一覧" note "CREATE TABLE と、ALTER の SET OPTIONS に書かれたもの。ほかの文では、空。" := st.tableOptions
reading_phrase ntDoes (s : Tree.Scope) (c : Tree.RawTable) : "{s}のもとで、作成の文{c}は、何もしない CREATE TABLE IF NOT EXISTS ではない"
  note "何もしないのは、テーブルが必ず在るときと、同じスクリプトの前の文がもう作り、その後に消していないとき。" := s.does c
reading_phrase ntCalled (t : Translate.Desk) (z : Translate.ReadItem) : "{z}の書く呼び出しは、読んだ関数のほかのものを指しえない（読み取りに渡すもの：{t}）"
  note "残る関数と同じ名前になりうる呼び出しは、関数の名前のとおりに書いてある。契約のある関数の呼び出しが、本体を読んだ関数を指すことも無い。" := Translate.CalledExactly t z
reading_noun ntCalledFn : "呼び出しが別の関数を指しえないという条件" := Translate.CalledExactly

reading_names Flowtract.Translate.step_no_expiry : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "ds" => "記述子", "cs" => "契約の全体", "raw" => "成果物のノード",
  "tables" => "宣言した表", "path" => "実行の種類", "before" => "最初の範囲", "texts" => "ジョブの文字列", "z" => "読んだ文", "ddl" => "作成か削除の文かどうか", "st" => "読んだ文の内容",
  "joined" => "足す変数のテーブル", "c" => "作成の文"
reading_names Flowtract.Translate.step_called_exactly : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"

end Flowtract.Words
