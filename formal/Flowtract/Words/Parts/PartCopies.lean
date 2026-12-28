import Flowtract.Verify.Stopped
import Flowtract.Translate.PartCopied
import Flowtract.Words.Rest

/-! # Words for tables in which only some partitions are replaced -/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

reading_phrase pcoPartly {α β : Type} [DecidableEq β] (part : α → β) (old new now : List α) :
    "行{now}のどのパーティションも、丸ごと{old}のものか、丸ごと{new}のものである（パーティションの決め方：{part}）" := Adapter.Partly part old new now
reading_phrase pcoReachedStopping (P : Verify.Program) (all : List Core.Contract) (as : List AssumptionDef) (n : String) (start : Table → Prop) (stop : Table → Table → Table → Prop) (t : Table) :
    "契約{all}と前提{as}を満たす{P}の実行を 0 回以上、途中で止まるものを含めて繰り返した後に、テーブル{n}の内容は{t}でありうる（最初の実行の前の内容についての条件：{start}、止まったときに残る内容の決め方：{stop}）"
  note "止まった実行も、終わりまで行ったなら成功したものである。ほかの入力は、実行のたびに変わってよい。" := P.ReachedStopping all as n start stop t

reading_names Flowtract.Adapter.copyAll_part : "part" => "パーティションの決め方", "new" => "中間テーブルの行", "q" => "見るパーティション", "ps" => "終えたパーティションの一覧", "old" => "元の行", "r" => "行"
reading_names Flowtract.Adapter.copyAll_partly : "part" => "パーティションの決め方", "old" => "更新前の行", "new" => "中間テーブルの行", "final" => "更新後の行", "ps" => "置き換えるパーティションの一覧", "qs" => "終えたパーティションの一覧", "q" => "パーティション", "r" => "行"
reading_names Flowtract.Adapter.partly_iff : "part" => "パーティションの決め方", "old" => "更新前の行", "new" => "複製の元の行", "now" => "途中の行", "qs" => "終えたパーティションの一覧"
reading_names Flowtract.Adapter.partly_repeats_key : "old" => "更新前の行", "new" => "中間テーブルの行", "ps" => "置き換えるパーティションの一覧", "qs" => "終えたパーティションの一覧", "q" => "パーティション", "r" => "行"
reading_names Flowtract.GoogleSql.Tree.merge_copies : "M" => "関数の意味", "x" => "文脈", "t" => "書き込み先", "s" => "ソース", "on" => "結合の条件", "c" => "削除の条件", "i" => "加える行の値の式", "part" => "パーティションの決め方", "ps" => "置き換えるパーティションの一覧", "rows" => "後の行", "ts" => "前の行", "ss" => "ソースの行", "new" => "加える行", "qs" => "終えたパーティションの一覧", "r" => "行", "b" => "ソースの1行", "v" => "値", "q" => "パーティション"
reading_names Flowtract.Verify.stopped_admissible : "part" => "パーティションの決め方", "m" => "モデル", "as" => "前提の一覧", "n" => "ノード名", "db" => "止まった実行の前の入力", "s" => "始めの内容", "t" => "完了後の内容", "now" => "停止時の内容", "u" => "入力テーブル", "r" => "行", "a" => "前提"
reading_names Flowtract.Verify.Program.after_stopped_runs : "P" => "パイプライン", "all" => "契約の一覧", "as" => "前提の一覧", "rd" => "要件の文", "n" => "ノード名", "inv" => "保たれる性質", "start" => "最初の内容の条件", "stop" => "停止時の内容の決め方", "db" => "入力", "s" => "始めの内容", "t" => "内容", "now" => "停止時の内容"
reading_names Flowtract.Verify.Program.after_partial_copies : "P" => "パイプライン", "all" => "契約の一覧", "as" => "前提の一覧", "rd" => "要件の文", "n" => "ノード名", "part" => "パーティションの決め方", "Q" => "パーティション1つの性質", "start" => "最初の内容の条件", "db" => "入力", "p" => "パーティション", "l" => "行の並び", "l'" => "並べ替えた行", "t" => "内容", "r" => "行"

end Flowtract.Words
