import Flowtract.Verify.Stopped
import Flowtract.Translate.CopiesSame
import Flowtract.Translate.CopyMeant
import Flowtract.Words.Rest

/-! # Words for tables in which only some partitions are replaced -/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

reading_phrase pcoPartly {α β : Type} [DecidableEq β] (part : α → β) (old new now : List α) :
    "行{now}のどのパーティションも、丸ごと{old}のものか、丸ごと{new}のものである（パーティションの決め方：{part}）" := Adapter.Partly part old new now
reading_phrase pcoReachedStopping (P : Verify.Program) (all : List Core.Contract) (as : List AssumptionDef) (n : String) (start : Table → Prop) (stop : Table → Table → Table → Prop) (t : Table) :
    "契約{all}と前提{as}を満たす{P}の実行を 0 回以上、途中で止まるものを含めて繰り返した後に、テーブル{n}の内容は{t}でありうる（最初の実行の前の内容についての条件：{start}、止まったときに残る内容の決め方：{stop}）"
  note "止まった実行も、終わりまで行ったなら成功したものである。ほかの入力は、実行のたびに変わってよい。" := P.ReachedStopping all as n start stop t

reading_noun copyKeyWord : "分割の決まり方" := Tree.CopyKey
reading_phrase copyKeySource (k : Tree.CopyKey) : "{k}の中間テーブルの名前" := k.source
reading_phrase copyKeyAt (k : Tree.CopyKey) : "{k}で読む列の、中間テーブルの中での位置の一覧" := k.at
reading_phrase copyKeyPlace (k : Tree.CopyKey) : "{k}の分割の列の、読む列の中での位置（先頭が 0）" := k.place
reading_phrase copyKeyCut (k : Tree.CopyKey) : "{k}で、列の値を分割の値にする関数" := k.cut
reading_phrase copyKeyPart (k : Tree.CopyKey) (r : List Value) : "行{r}の属する分割（決まり方：{k}）" := k.part r
reading_phrase copyKeyDivides (k : Tree.CopyKey) (x : Tree.ScopeTable) : "{k}の分割が、{x}を作った文の分割の句のものと同じかどうか"
  note "同じ列を、同じ単位に切り捨てること。DATE の列の日ごとの分割では、列そのものと DATE(列) を同じとみる。" := k.divides x
reading_phrase copyKeyOf (k : Tree.CopyKey) (v : Value) : "分割の列の値が{v}の行の属する分割（決まり方：{k}）" := k.of v
reading_phrase partitionCutOf (m : Proto.Msg) : "分割の句の式{m}が、列の値を日付や時刻の単位に切り捨てるもののときの、列の名前と切り捨てる関数（ほかの形なら値なし）" := Tree.partitionCut? m
reading_phrase namedColumnOf (m : Proto.Msg) : "式{m}が列の名前一つなら、その名前（そうでなければ値なし）" := Tree.namedColumn? m
reading_phrase calledBy (m : Proto.Msg) : "式{m}が関数の呼び出しなら、解析器での関数の名前と、引数の一覧（そうでなければ値なし）" := Tree.hoursFromNow.call? m
reading_phrase literalOf (m : Proto.Msg) : "式{m}が定数なら、その値の答え（そうでなければ値なし）" := Tree.hoursFromNow.literal? m
reading_phrase keptMsg (k : Tree.Kept) : "{k}の解析器の答え" := k.msg
reading_phrase protoGet (m : Proto.Msg) (n : String) : "{m}の項目{n}の値の一覧（項目が無ければ値なし）" := m.get? n
reading_phrase timePartNum (p : TimePart) : "単位{p}の、解析器での番号" := p.num
reading_phrase tyValues (t : Tree.Ty) : "解析器の型{t}の、値のモデルでの型（無ければ値なし）" := t.sql?
reading_phrase scopeTableSplit (t : Tree.ScopeTable) : "{t}を作った文の、分割の句の式の一覧と、クラスタ化の式の一覧の組（どの実行でも同じと分からなければ値なし）" := t.split
reading_phrase copyFormOf (env : Tree.Env) (target source : String) (cs : List Tree.Command) :
    "文の並び{cs}が、テーブル{target}の分割のうち{source}の行の属するものだけを置き換える、決まった形のときの、分割の決まり方（ほかの形なら値なし、読み取りの設定：{env}）"
  note "決まった形とは、変数の宣言、分割の無い行が無いことの確認、分割の一覧を変数に入れる文、結合の条件が FALSE で一覧の分割の行を消して中間テーブルの行を加える MERGE、中間テーブルを消す文が、この順に並ぶものである。" := Tree.copyForm? env target source cs
reading_phrase replacesParts (D : Tree.Decls) (target source : String) (cs : List Tree.Command) (k : Tree.CopyKey) :
    "文の並び{cs}をエラー無く実行し終えると、テーブル{target}の行は、{source}の行の属する分割を 1 つずつ複製で置き換えたときと同じである（分割の決まり方：{k}、宣言：{D}）"
  note "複製の一部だけが終わったときは、どの分割も、丸ごと前のものか、丸ごと後のものである。{source}が、実行の前の状態に在るときのことである。" := Tree.ReplacesParts D target source cs k
reading_phrase pcoOriginWith (snap : Bool) (desk : String → Translate.Desk) (ages tables : List Schema.Table) (moved : List String) (n : Adapter.RawNode) (sql : String) (fades : List String) (s : Tree.Stage) :
    "木{s}が、{n}の送る文字列への答えと、Flowtract の作った表と変数とから作られている（材料：{desk}、期限の宣言：{ages}、宣言した表：{tables}、後の内容を読むノード：{moved}、SQL：{sql}、文が期限を設定したテーブル：{fades}、ビューの写し取り：{snap}）" :=
  Translate.OriginWith snap desk ages tables moved n sql fades s
reading_phrase pcoOfJobs (desk : String → Translate.Desk) (ages tables : List Schema.Table) (moved : List String) (n : Adapter.RawNode) (b : Core.Branch) (t : Translate.Desk) (before : Tree.Scope)
    (texts : List String) (cs : List Tree.Command) (w : Tree.Work) :
    "場合{b}に{n}が実行する{w}が、ジョブの文字列{texts}から来て、読んだ文の並びが{cs}である（読み取りの材料：{t}、最初の文の前に見えるもの：{before}、道ごとの材料：{desk}、期限の宣言：{ages}、宣言した表：{tables}、後の内容を読むノード：{moved}）" :=
  Translate.OfJobs desk ages tables moved n b t before texts cs w
reading_phrase hasRows (T : Tree.Tables) (n : String) (m : Nat) (rows : List (List Value)) : "{T}でのテーブル{n}の、先頭の{m}列の行が、並びを別にして{rows}である" := Tree.HasRows T n m rows
reading_phrase scriptCopiesColumns (w : Translate.Script) (t : Translate.Desk) : "{w}で、複製の元になる途中のテーブルが、対象と同じ列を持ち、対象の分割とクラスタ化が作成の後と同じかどうか（読み取りの材料は{t}）" := w.copiesColumns t
reading_phrase scriptCopiesForm (w : Translate.Script) (t : Translate.Desk) : "{w}で、複製の代わりの文が、分割を置き換える決まった形に読め、その分割が対象のテーブルのものと同じかどうか（読み取りの材料は{t}）" := w.copiesForm t

reading_names Flowtract.Adapter.copyAll_part : "part" => "パーティションの決め方", "new" => "中間テーブルの行", "q" => "見るパーティション", "ps" => "終えたパーティションの一覧", "old" => "元の行", "r" => "行"
reading_names Flowtract.Adapter.copyAll_partly : "part" => "パーティションの決め方", "old" => "更新前の行", "new" => "中間テーブルの行", "final" => "更新後の行", "ps" => "置き換えるパーティションの一覧", "qs" => "終えたパーティションの一覧", "q" => "パーティション", "r" => "行"
reading_names Flowtract.Adapter.partly_iff : "part" => "パーティションの決め方", "old" => "更新前の行", "new" => "複製の元の行", "now" => "途中の行", "qs" => "終えたパーティションの一覧"
reading_names Flowtract.Adapter.partly_repeats_key : "old" => "更新前の行", "new" => "中間テーブルの行", "ps" => "置き換えるパーティションの一覧", "qs" => "終えたパーティションの一覧", "q" => "パーティション", "r" => "行"
reading_names Flowtract.GoogleSql.Tree.merge_copies : "M" => "関数の意味", "x" => "文脈", "t" => "書き込み先", "s" => "ソース", "on" => "結合の条件", "c" => "削除の条件", "i" => "加える行の値の式", "part" => "パーティションの決め方", "ps" => "置き換えるパーティションの一覧", "rows" => "後の行", "ts" => "前の行", "ss" => "ソースの行", "new" => "加える行", "qs" => "終えたパーティションの一覧", "r" => "行", "b" => "ソースの1行", "v" => "値", "q" => "パーティション"
reading_names Flowtract.Verify.stopped_admissible : "sha" => "ハッシュ関数", "si" => "変換の入力", "format" => "出力形式", "toFile" => "ファイル出力の指定", "T" => "渡された変換", "ts" => "追加の表", "all" => "契約の一覧", "as" => "前提の一覧", "part" => "パーティションの決め方", "db" => "止まった実行の前の入力", "db'" => "続く実行の入力", "s" => "始めの内容", "t" => "完了後の内容", "now" => "停止時の内容", "p" => "続く実行の場合", "u" => "入力テーブル", "a" => "前提"
reading_names Flowtract.Verify.Program.left_fits : "P" => "パイプライン", "all" => "契約の一覧", "as" => "前提の一覧", "u" => "期待するスキーマ", "db" => "入力", "t" => "残した行", "r" => "行", "cols" => "出力の列", "c" => "列"
reading_names Flowtract.GoogleSql.Tree.copies_run : "D" => "宣言", "target" => "対象のテーブル", "source" => "中間テーブル", "cs" => "文の並び", "k" => "分割の決まり方"
reading_names Flowtract.Translate.step_copies_read : "sha" => "ハッシュ関数", "i" => "変換の入力", "format" => "出力形式", "toFile" => "ファイル出力の指定", "d" => "渡された変換", "rep" => "読み取りの報告", "ds" => "記述子", "cs" => "契約の一覧", "n" => "ノード", "raw" => "成果物のノード", "c" => "作成の文", "u" => "更新の文", "refresh" => "全件更新の文", "k" => "中間テーブルより前のジョブの数", "source" => "中間テーブル", "tables" => "宣言した表", "own" => "作成後のテーブル", "texts" => "ジョブの文字列", "before" => "先の文", "seen" => "先の文の後の見えるもの", "copies" => "複製の代わりの文", "after" => "最終の見えるもの", "key" => "分割の決まり方", "x" => "複製の前の対象"
reading_names Flowtract.GoogleSql.Tree.CopyKey.divides_part : "k" => "置き換え方", "x" => "対象のテーブル", "p" => "分割の句の式", "rest" => "クラスタ化の式の一覧", "n" => "分割の列の名前", "t" => "分割の列の型", "n'" => "句の書く列の名前", "cut" => "切り捨てる関数", "r" => "テーブルの行", "v" => "分割の列の値", "s" => "値の型"
reading_names Flowtract.GoogleSql.Tree.partitionCut_meant : "m" => "分割の句の式", "n" => "列の名前", "cut" => "切り捨てる関数", "g" => "呼び出す関数の名前", "c" => "切り捨てる値の式", "p" => "単位の式", "zone" => "タイムゾーンの引数", "u" => "単位の値", "q" => "単位", "t" => "値の型"
reading_names Flowtract.Translate.OfJobs.copies : "snap" => "ビューの写し取りの有無", "desk" => "各道の材料", "ages" => "期限の宣言", "tables" => "宣言した表", "moved" => "名前の替わるノード", "fades" => "期限つきのテーブル", "n" => "成果物のノード", "b" => "場合", "sql" => "ノードのSQL", "c" => "作成の文", "u" => "更新の文", "rf" => "全件更新の文", "t" => "更新の材料", "before" => "最初の見えるもの", "texts" => "ジョブの文字列", "cmds" => "読んだ文", "w" => "実行するスクリプト", "inc" => "増分更新の宣言", "k" => "中間テーブルより前のジョブの数", "source" => "中間テーブル", "D" => "宣言", "pre" => "先の文", "copies" => "複製の代わりの文", "post" => "残りの文", "key" => "分割の決まり方", "first" => "中間テーブルの作成の文", "seen" => "その後の見えるもの", "x" => "複製の前の対象"
reading_names Flowtract.Verify.Program.after_stopped_runs : "P" => "パイプライン", "all" => "契約の一覧", "as" => "前提の一覧", "rd" => "要件の文", "n" => "ノード名", "inv" => "保たれる性質", "start" => "最初の内容の条件", "stop" => "停止時の内容の決め方", "db" => "入力", "s" => "始めの内容", "t" => "内容", "now" => "停止時の内容"
reading_names Flowtract.Verify.Program.after_partial_copies : "P" => "パイプライン", "all" => "契約の一覧", "as" => "前提の一覧", "rd" => "要件の文", "n" => "ノード名", "part" => "パーティションの決め方", "Q" => "パーティション1つの性質", "start" => "最初の内容の条件", "db" => "入力", "p" => "パーティション", "l" => "行の並び", "l'" => "並べ替えた行", "t" => "内容", "r" => "行"

end Flowtract.Words
