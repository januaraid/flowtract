import Flowtract.Words.Parts.Connected
import Flowtract.Translate.Rights

/-!
# Flowtract.Words.Parts.Rights — words for the rights that a script gives

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

reading_phrase rgMayGrant (r k : String) : "役割{r}は、種類{k}の対象に与えてよい"
  note "BigQuery が定めた役割の一覧にあり、文書がその役割を与える対象にその種類が入るか、組織かプロジェクトが自分で定義した役割である。" := Tree.MayGrant r k
reading_noun rgTableKinds : "テーブルとビューの種類の一覧（TABLE、VIEW、MATERIALIZED VIEW、EXTERNAL TABLE）" := Tree.tableKinds
reading_phrase rgCalled (s : Tree.Scope) (n k : String) (q : Bool) : "読み飛ばす文が、対象{n}を、{s}のもとで、種類{k}として正しく呼んでいる（IF EXISTS か：{q}）"
  note "無いと分かっているテーブルは、IF EXISTS と書いた文だけが名指す。見えないテーブルとビューの名前は、プロジェクト、データセット、名前の 3 つを持つ。見えているテーブルを、ほかの種類として扱わない。" := Tree.RightlyCalled s n k q
reading_phrase rgPassing (st : Tree.RawStmt) : "{st}が GRANT か、設定だけを変える ALTER のときの、対象の名前、文に書かれた種類、IF EXISTS と書かれているか（ほかの文なら値なし）" := st.passing?
reading_phrase rgClear (s : Tree.Scope) (st : Tree.RawStmt) : "{st}が与える権限と、その対象の呼び方は、{s}のもとで受け付けてよいものである"
  note "REVOKE は無い。GRANT は、文書が挙げる種類の対象に、与えてよい役割だけを、定数で書いた相手に与える。対象の名前と種類は、文の前に見えるもののとおりである。" := Tree.RawStmt.RightsClear s st

reading_names Flowtract.GoogleSql.Tree.grantRefusal_allowed : "kind" => "対象の種類", "roles" => "役割の一覧", "r" => "役割"
reading_names Flowtract.Translate.step_rights : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "t" => "読み取りの環境", "z" => "読んだ文",
  "ddl" => "作成か削除の文かどうか", "st" => "文の中身", "joined" => "結合する変数のテーブル"

end Flowtract.Words
