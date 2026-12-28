import Flowtract.Words.Parts.Knowable
import Flowtract.Words.Parts.Followed
import Flowtract.Translate.ReadThrough
import Flowtract.GoogleSql.Tree.PlainTvf

/-! # Words for the ways down to a read, and for the arguments handed over as a row -/

open Flowtract Flowtract.GoogleSql
namespace Flowtract.Words

reading_noun rwyLayer : "読み取りの上にあるもの" note "条件、計算しないという印、列を計算する段、列を位置で渡す段、列が渡らない境目のどれか。" := Tree.Layer
reading_noun rwyFragment : "式か走査" := Tree.Fragment
reading_phrase rwyScan (s : Tree.Scan) : "走査{s}" := Tree.Fragment.scan s
reading_phrase rwyExpr (e : Tree.Expr) : "式{e}" := Tree.Fragment.expr e
reading_phrase rwyCaught (ks : List Tree.ColId) (l : List Tree.Layer) : "{l}のうちのどれかの条件が、列{ks}のどれかを絞っているか、その読み取りは計算されない"
  note "列は、上の段へ、そのまま渡るか、絞り込みと認める関数で変えただけの列として渡るときに、まだその列とみなす。絞り込みと認める条件の形は、有限回の観察によって決めた一覧にある。" := Tree.Caught ks l
reading_phrase rwyHolds (ks : List Tree.ColId) (l : List Tree.Layer) (i : Tree.ColId) : "列{i}が、{l}の下の読み取りの列{ks}のどれかを持つ"
  note "そのまま渡ったか、絞り込みと認める関数で変えただけのもの。" := Tree.HoldsSplit ks l i
reading_phrase rwyWay (n : String) (g : Tree.Head) (ws : List (String × Tree.Scan)) (p : Tree.Fragment) (l : List Tree.Layer) :
    "{p}の中に、テーブル{n}（列は{g}）を読む所があり、その上にあるものは{l}である（使える WITH の名前：{ws}）" note "式の中の副問い合わせ、結合の両側、WITH の名前を通すものも、どれだけ深いものも入る。" := Tree.ReadWay n g ws p l
reading_phrase rwySplits (ks : Option (List String)) (g : Tree.Head) : "{g}のうち、名前が{ks}にある列の番号" note "名前が分からないか、そのような列が無ければ、すべての列。名前が 1 つも無いと分かっていれば、空。" := g.splits ks
reading_phrase rwyReadsAt (n : String) (g : Tree.Head) (c : Tree.Command) (l : List Tree.Layer) : "文{c}の中に、テーブルかビュー{n}（列は{g}）を読む所があり、その上にあるものは{l}である"
  note "どの深さの読み取りも入る。COPY と CLONE の元と、どこからも参照されない WITH の中のものは、入らない。" := c.ReadsAt n g l
reading_phrase rwyComputes (x : Translate.Done) (s : Tree.Stmt) : "{x}が、読む文の一部として計算される、問い合わせ{s}のビューである" := x.Computes s
reading_phrase rwyOutputs (s : Tree.Stmt) (ks : List Tree.ColId) (l : List Tree.Layer) (os : List String) : "{os}が、問い合わせ{s}の出力の列のうち、{l}の下の読み取りの列{ks}を持つものの名前である" := Translate.Outputs s ks l os
reading_phrase rwyLeavesOpen (d : Translate.Done) (ds : List Translate.Done) (v : String) (os : List String) :
    "ノード{ds}のうちのビュー{v}に、{d}のテーブルを、ビューの中のどの条件も絞らずに読む所があり、その分割の列を持つビューの列が{os}である" note "ビューのビューを通すものも入る。" := Translate.LeavesOpen d ds v os
reading_phrase rwyPlainTvf (E : List Tree.Extern) (h : Tree.Head) (n a : String) (rs : List Tree.Kept) (out : List (String × Tree.Ty)) (as : List Tree.TvfArg) (is : List Nat) (sig : Tree.Sig) :
    "テーブル関数{n}の呼び出し（引数：{as}、契約：{E}、列：{h}、別名：{a}、引数の説明：{rs}、結果の列：{out}、列の位置：{is}、シグネチャ：{sig}）の、契約が引数の値を行として受け取るなら、値の引数を 1 行の表に書き直した走査"
  note "ほかの呼び出しでは、書かれたままである。" := Tree.plainTvf E h n a rs out as is sig

reading_names Flowtract.GoogleSql.Tree.Scan.openReads_places : "t" => "テーブルの名前", "keys" => "分割の列名", "s" => "問い合わせの木", "g" => "テーブルの列", "l" => "上の段の並び"
reading_names Flowtract.GoogleSql.Tree.Command.openReads_places : "n" => "テーブルの名前", "keys" => "分割の列名", "c" => "調べる文", "g" => "テーブルの列", "l" => "上の段の並び"
reading_names Flowtract.Translate.viewReads_open : "d" => "要求の付いたノード", "ds" => "ノードの並び", "v" => "ビューの名前", "os" => "ビューの列名", "rs" => "残る読み取り", "os'" => "残る列名", "o" => "列名"
reading_names Flowtract.Translate.step_reads_filtered : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "f" => "決まっているもの", "ds" => "記述子", "done" => "読み終えたノードの並び",
  "e" => "要求の付いたノード", "x" => "送る側のノード", "a" => "調べる組", "g" => "読む列", "l" => "上の段の並び", "os" => "ビューの列名"
reading_names Flowtract.GoogleSql.Tree.plainTvf_ev : "D" => "宣言", "w" => "環境", "node" => "ノードの名前", "x" => "文脈", "o" => "外側の行", "h" => "見える列", "n" => "関数の名前", "a" => "別名", "rs" => "引数の説明", "out" => "結果の列", "as" => "引数",
  "is" => "列の位置", "sig" => "シグネチャ", "res" => "結果"

end Flowtract.Words
