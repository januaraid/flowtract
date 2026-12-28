import Flowtract.Words.Trees
import Flowtract.GoogleSql.Tree.Constant
import Flowtract.GoogleSql.Tree.Convert
import Flowtract.GoogleSql.Tree.Grouping
import Flowtract.GoogleSql.Tree.Keys
import Flowtract.GoogleSql.Tree.Table
import Flowtract.GoogleSql.Tree.Read
import Flowtract.GoogleSql.Tree.Script.Equiv
import Flowtract.GoogleSql.Tree.Script.Fit

/-!
# Flowtract.Words — words for the parts of the resolved trees and their conversion

Written constants, ordered scans, grouping sets, keys that are compared by a text, the tables of functions, and the
translation of scripts. Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words


/-! ## GoogleSql/Tree/Constant.lean -/

reading_noun constTokenWord : "定数の字句" note "SQL に書かれた定数を区切ったもの 1 つ。引用符の中身、語、記号 1 文字のどれか。空白と注釈は残さない。" := Tree.Token
reading_phrase constTokenQuoted (b : List Char) : "引用符の中身{b}" := Tree.Token.quoted b
reading_phrase constTokenWordOf (w : String) : "大文字にした語{w}" note "逆引用符の中の名前も、語として扱う。" := Tree.Token.word w
reading_phrase constTokenSign (c : Char) : "記号の 1 文字{c}" := Tree.Token.sign c
reading_phrase constLettersOf (n : Nat) (s : List Char) : "文字の並び{s}の中の英字の語を、大文字にした一覧（調べる手数の上限：{n}）" := Tree.lettersOf n s
reading_phrase constHarmless (b : List Char) : "引用符の中身{b}が、UTC と 1952 年以後の Asia/Tokyo のほかの時間帯の名前を含む日時ではありえないと見分けられるかどうか"
  note "終わりの Etc/UTC と、1952 年以後の年に付いた Asia/Tokyo は、除いて調べる。真になるのは、数字と日時の区切りのほかに T、Z、UTC、UNBOUNDED、NULL の語だけを使うとき、または、日付の始まり方をしていないとき。" := Tree.harmless b
reading_phrase constTimeWords : "日付と時刻に関わる語の一覧（DATE、TIME、DATETIME、TIMESTAMP、RANGE、ZONE）" := Tree.timeWords
reading_phrase constEnumsIn (m : Proto.Msg) : "{m}の中の選択肢の名前の一覧（どの深さにあるものも含む）" := Tree.enumsIn m
reading_phrase constEnumsInFields (fs : List (String × List Proto.Val)) : "フィールドの並び{fs}の中の選択肢の名前の一覧（どの深さにあるものも含む）" := Tree.enumsInF fs
reading_phrase constEnumsInValues (vs : List Proto.Val) : "フィールドの値の並び{vs}の中の選択肢の名前の一覧（どの深さにあるものも含む）" := Tree.enumsInV vs

/-! ## GoogleSql/Tree/Convert.lean -/

reading_noun orderedPlanWord : "順序のある実行計画"
  note "問い合わせと、その行を並べるキー。行をキーの順に並べたものが結果になる。同順位の行の順は決まらない。" := Tree.OrderedPlan
reading_phrase orderedPlanCur (p : Tree.OrderedPlan) : "{p}の列の並び" note "上に渡さない列の位置は、値なしになる。" := p.cur
reading_phrase orderedPlanRel (p : Tree.OrderedPlan) : "{p}の並べ替え前の問い合わせ" := p.rel
reading_phrase orderedPlanOrder (p : Tree.OrderedPlan) : "{p}の順序の指定" := p.order
reading_phrase orderedPlanMk (c : Tree.Slots) (q : Rel) (os : List (Core.Expr × Dir)) : "列の並び：{c}、並べ替え前の問い合わせ：{q}、順序：{os}からなる順序のある実行計画" := Tree.OrderedPlan.mk c q os
reading_phrase treeArrayBy (t : SqlType) (r : Tree.OrderedPlan) (j : Nat) : "{r}の順に位置{j}の列の値を集めた、型{t}の配列を 1 行で返す問い合わせ"
  note "ARRAY(SELECT … ORDER BY …) の値。位置は 0 から数える。行が無ければ、空の配列。" := Tree.arrayBy t r j
reading_phrase treeIgnoreOf (f : Tree.Fn) (n : String) : "{f}の呼び出しでの書き方{n}が NULL を除く指定かどうか（受け付けない書き方なら断る理由）" := Tree.ignoreOf f n
reading_phrase treeHavingOf (h : Option String) : "集約関数の HAVING の書き方{h}が MAX かどうか（MIN なら偽、書かれていなければ値なし、受け付けない書き方なら断る理由）" := Tree.havingOf h
reading_phrase treeLimitOf (l : Option Tree.Expr) : "集約関数の LIMIT の式{l}が表す数（書かれていなければ値なし、受け付けない式なら断る理由）" := Tree.limitOf l
reading_phrase treeAggMods (f : Tree.Fn) (w : Nat) (d : Bool) (n : String) (h : Option String) (os : List Tree.OrderItem) (l : Option Tree.Expr) :
    "行ごとに{w}個の式を計算する集約関数{f}の指定（DISTINCT：{d}、NULL の扱い：{n}、HAVING：{h}、順序：{os}、上限：{l}）を変換した結果"
  note "DISTINCT のほかに指定が無ければ値なし。式の数には、引数のほかに、HAVING の式と ORDER BY のキーも入る。" := Tree.aggMods f w d n h os l
reading_phrase treePosCall (p : PosFn) (es : List Core.Expr) (os : List (Core.Expr × Dir)) (g : Option Core.Frame) :
    "位置で決まる窓関数{p}を、引数{es}、変換した順序{os}、範囲{g}で呼ぶときの、形式モデルの窓関数と引数の組"
  note "順序のキーは、引数の後に並べて渡す。ROW_NUMBER と、引数が 1 つの LAG、LEAD には渡さない。" := Tree.posCall p es os g
reading_phrase treeFrameCall (a : AggCall) (os : List (Core.Expr × Dir)) (g : Core.Frame) :
    "集計{a}を、変換した順序{os}での範囲{g}について行うときの、形式モデルの窓関数と引数の組"
  note "順序のキーは、引数の後に並べて渡す。範囲が区画の全体のときと、ROWS で区画の先頭から現在の行までの SUM のときは、渡さない。" := Tree.frameCall a os g
reading_phrase treeScanSorted (d : Tree.Decls) (w : Tree.Withs) (o : Tree.Outer) (s : Tree.Scan) :
    "{d}、{w}、{o}のもとで、行の順序を保って{s}を変換した結果"
  note "ORDER BY と、その上の LIMIT、計算した列だけを受け付ける。ほかの形は断る。" := Tree.Scan.sorted d w o s

/-! ## GoogleSql/Tree/Grouping.lean -/

reading_phrase groupingSubsets {α : Type} (l : List α) : "{l}からいくつかの要素を選んだ並びのすべて" note "元の順のまま選ぶ。全部を選んだものと、1 つも選ばないものも入る。" := Tree.subsets l
reading_phrase groupingCountAll (gs : List Tree.GroupingSet) : "項目{gs}のそれぞれが表すグループ化の集合の数の、合計" := Tree.GroupingSet.countAll gs
reading_phrase groupingCountProduct (gs : List Tree.GroupingSet) : "項目{gs}のそれぞれが表すグループ化の集合の数の、積" := Tree.GroupingSet.countProduct gs
reading_phrase groupingExpand (g : Tree.GroupingSet) : "{g}が表すグループ化の集合の一覧"
  note "例：ROLLUP(a, b) は ()、(a)、(a, b)。CUBE(a, b) は (a, b)、(a)、(b)、()。" := Tree.GroupingSet.expand g
reading_phrase groupingExpandAll (gs : List Tree.GroupingSet) : "項目{gs}のそれぞれが表すグループ化の集合を、順につないだ一覧" := Tree.GroupingSet.expandAll gs
reading_phrase groupingExpandProduct (gs : List Tree.GroupingSet) : "項目{gs}のそれぞれからグループ化の集合を 1 つずつ選び、合わせてできる集合の一覧" := Tree.GroupingSet.expandProduct gs
reading_phrase groupingOpenTotal (cs : List Tree.Col) (s : Tree.Scan) (as : List (Tree.Col × Tree.Agg)) : "列{cs}を渡す、{s}の行全体の集計{as}の走査（入力の行が 0 件なら、結果は 1 行でも 0 行でもよい）"
  note "行が無いときの結果は、公式文書と参照実装が一致しないので、両方を許す。" := Tree.openTotal cs s as
reading_phrase groupingGroupedBy (h : Tree.Head) (s : Tree.Scan) (ks : List (Tree.Col × Tree.Expr)) (as : List (Tree.Col × Tree.Agg)) (cs : List (Tree.Col × Tree.Col))
    (one : List Tree.Col) :
    "{h}を渡す、キー{ks}のうち 1 つの集合{one}だけでまとめた、{s}の行の集計{as}（GROUPING の列：{cs}）"
  note "集合に入らないキーの列は NULL になる。GROUPING の列は、そのキーが集合にあれば 0、無ければ 1。" := Tree.groupedBy h s ks as cs one
reading_phrase groupingBodyWords (h : Tree.Head) (s : Tree.Scan) (ks : List (Tree.Col × Tree.Expr)) (as : List (Tree.Col × Tree.Agg)) (gs : List Tree.GroupingSet)
    (cs : List (Tree.Col × Tree.Col)) :
    "{h}を渡す、{s}の行のキー{ks}の集計{as}を、項目{gs}が表す集合ごとに行って UNION ALL でつないだ走査（GROUPING の列：{cs}）" := Tree.groupingBody h s ks as gs cs
reading_phrase groupingColsAll (gs : List Tree.GroupingSet) : "項目{gs}に出てくる列の並び" := Tree.GroupingSet.colsAll gs
reading_phrase groupingMaxSets : "1 つの集約に許すグループ化の集合の数の上限" note "4096。解析器の参照実装の上限と同じ。" := Tree.maxGroupingSets
reading_phrase groupingAggArgs (a : Tree.Agg) : "{a}が行ごとに計算する式の一覧" := Tree.Agg.args a
reading_phrase groupingReadHere (ks : List (Tree.Col × Tree.Expr)) (as : List (Tree.Col × Tree.Agg)) : "キー{ks}の式と集約{as}の引数が、入力の行から読む列の番号の一覧" := Tree.readHere ks as
reading_phrase groupingOnceApart (h : Tree.Head) (ks : List (Tree.Col × Tree.Expr)) (as : List (Tree.Col × Tree.Agg)) :
    "{h}の行で、列そのものでないキー{ks}を先に計算しても、キーの式と集約{as}の引数の値が変わらないと列の番号から分かるかどうか"
  note "読む列が、どれも入力の列で、計算した列ではないこと。" := Tree.onceApart h ks as
reading_phrase groupingKeysApart (h : Tree.Head) (ks : List (Tree.Col × Tree.Expr)) (as : List (Tree.Col × Tree.Agg)) :
    "{h}の行のキー{ks}と集約{as}の列を、番号で見分けられるかどうか" := Tree.keysApart h ks as
reading_phrase pivotApartWords (h : Tree.Head) (ks : List (Tree.Col × Tree.Expr)) (as : List Tree.Agg) (t : Tree.Expr) (vs : List Tree.Expr) (cs : List (Tree.Col × Int × Int)) :
    "{h}の行の PIVOT（キー：{ks}、集約：{as}、FOR の式：{t}、IN の値：{vs}、作る列：{cs}）の列を、番号で見分けられるかどうか" := Tree.pivotApart h ks as t vs cs
reading_phrase winArgs (f : Tree.Win) : "{f}の引数の式" := Tree.Win.args f
reading_phrase winGroupReads (g : Tree.WinGroup) : "{g}が、入力の行から読む列の番号" := Tree.WinGroup.reads g
reading_phrase winGroupMade (g : Tree.WinGroup) : "{g}の値を入れる列" := Tree.WinGroup.made g
reading_phrase windowsApartWords (h i : Tree.Head) (gs : List Tree.WinGroup) : "{i}の行の上の窓関数{gs}の走査（渡す列：{h}）の列を、番号で見分けられるかどうか"
  note "組を表す文字列で区画に分ける場合だけ確かめる。" := Tree.windowsApart h i gs
reading_phrase apartReasonsWords (m f : String) (ok : Bool) : "列を番号で見分けられるかどうか（{ok}）による、{m}の{f}を断る理由" := Tree.apartReasons m f ok
reading_phrase groupingReasonsWords (h : Tree.Head) (ks : List (Tree.Col × Tree.Expr)) (as : List (Tree.Col × Tree.Agg)) (gs : List Tree.GroupingSet) (cs : List (Tree.Col × Tree.Col)) :
    "{h}の行のキー{ks}、集約{as}、項目{gs}、GROUPING の列{cs}からなるグループ化の記述を断る理由の一覧"
  note "番号を見分けられない列、キーでない列を指すもの、グループ化の集合の無い GROUPING、集合を表さない項目、多すぎる集合を断る。" := Tree.groupingReasons h ks as gs cs

/-! ## GoogleSql/Tree/Keys.lean -/

reading_phrase keysAddedFn (n : String) : "読み取りが解析木に書き加える、名前{n}の関数" note "引数と結果の型の記録は持たない。" := Tree.addedFn n
reading_phrase keysColInexact (c : Tree.Col) : "{c}の型が、GROUP BY で同じ組に入る値が 1 つとは限らない型かどうか"
  note "FLOAT64、INTERVAL と、それらを含む配列と STRUCT。まとめられない型では、偽。" := Tree.Col.inexact c
reading_phrase keysKeyCol (i : Tree.ColId) (c : Tree.Col) : "{c}の値の組を表す文字列の列（列番号：{i}）" := Tree.keyCol i c
reading_phrase keysGroupKey (e : Tree.Expr) : "式{e}の値の入る組を表す文字列を計算する式" := Tree.groupKey e
reading_phrase keysMaxId (cs : List Tree.Col) : "{cs}の列番号の最大値（列が無ければ 0）" := Tree.maxId cs
reading_phrase keysIsCol (e : Tree.Expr) : "{e}が、同じ問い合わせの列をそのまま読む式かどうか" := Tree.Expr.isCol e
reading_phrase keysTextAggregate (h : Tree.Head) (s : Tree.Scan) (ks : List (Tree.Col × Tree.Expr)) (as : List (Tree.Col × Tree.Agg)) :
    "{h}を渡す、{s}の行のキー{ks}を必要なら組を表す文字列に置き換えた集計{as}" := Tree.textAggregate h s ks as
reading_phrase keysKeyRead (k : Tree.Col × Tree.Expr) : "先に計算した行から読む形にしたキー{k}" := Tree.keyRead k
reading_phrase keysKeyInput (s : Tree.Scan) (ks : List (Tree.Col × Tree.Expr)) : "{s}の行に、キー{ks}のうち列そのものでないものの値の列を足した走査" := Tree.keyInput s ks
reading_phrase keysAggregate (h : Tree.Head) (s : Tree.Scan) (ks : List (Tree.Col × Tree.Expr)) (as : List (Tree.Col × Tree.Agg)) :
    "{h}を渡す、組を表す文字列をキーに使った、{s}の行のキー{ks}ごとの集計{as}"
  note "同じ組に入る値が 1 つとは限らない型のキーだけを、文字列に置き換える。そのキーの列には、組のどれかの値（ANY_VALUE）が入る。" := Tree.keyedAggregate h s ks as
reading_phrase keysUnion (h : Tree.Head) (is : List (Tree.Scan × List Tree.Col)) : "{h}を渡す、入力{is}の UNION DISTINCT を、UNION ALL の行のすべての列での GROUP BY として書いた走査" := Tree.keyedUnion h is
reading_phrase keysWinInexact (g : Tree.WinGroup) : "{g}の PARTITION BY の列のうち、組を表す文字列に置き換える列" note "同じ組に入る値が 1 つとは限らない型の列。外側の問い合わせの列は除く。" := Tree.WinGroup.inexact g
reading_phrase keysAnalytic (h : Tree.Head) (s : Tree.Scan) (gs : List Tree.WinGroup) : "{h}を渡す、組を表す文字列で区画に分けた、{s}の行の上の窓関数{gs}の走査"
  note "同じ組に入る値が 1 つとは限らない型の PARTITION BY の列（外側の問い合わせの列は除く）だけを、文字列に置き換える。" := Tree.keyedAnalytic h s gs
reading_phrase keysReadAggregate (h : Tree.Head) (s : Tree.Scan) (ks : List (Tree.Col × Tree.Expr)) (as : List (Tree.Col × Tree.Agg)) :
    "{h}を渡す、{s}の行のキー{ks}ごとの集計{as}を、解析木にした走査"
  note "書かれたとおりの走査。必要なら、組を表す文字列をキーにした走査を添える。" := Tree.readAggregate h s ks as
reading_phrase keysSetKinds : "重複する行を 1 つにする集合演算の種類" := Tree.setKinds
reading_phrase keysSetApart (h : Tree.Head) (k : String) (is : List (Tree.Scan × List Tree.Col)) : "{h}を渡す、入力{is}の集合演算{k}を、読み取れるかどうか"
  note "値の等しさで組にできない型の列のある DISTINCT では、列を番号で見分けられ、どの列の型にも値の意味があり、列の数がそろっていることを求める。" := Tree.setApart h k is
reading_phrase keysReadSetOp (h : Tree.Head) (k : String) (is : List (Tree.Scan × List Tree.Col)) : "{h}を渡す、入力{is}の集合演算{k}を、解析木にした走査"
  note "書かれたとおりの走査。値の等しさで組にできない型の列があって、UNION、INTERSECT、EXCEPT の DISTINCT なら、組を表す文字列をキーにした走査を添える。" := Tree.readSetOp h k is
reading_phrase keysReadAnalytic (h : Tree.Head) (s : Tree.Scan) (gs : List Tree.WinGroup) : "{h}を渡す、{s}の行の上の窓関数{gs}を、解析木にした走査"
  note "書かれたとおりの走査。必要なら、組を表す文字列で区画に分けた走査を添える。" := Tree.readAnalytic h s gs

/-! ## GoogleSql/Tree/Names -/

reading_phrase namesCastFn (a t : SqlType) (s : Bool) : "値のモデルの型{a}から型{t}への変換を計算する関数（SAFE_CAST かどうか：{s}、定めていなければ値なし）"
  note "表に無い INT64 からの変換は、解析器が ERROR の呼び出しをその型の場所に置くためにだけ書く。その変換は、NULL でない値が来ればエラーになる。" := Tree.castFn a t s
reading_phrase namesCastOps : "文字列を数として読む関数の表（PARSE_NUMERIC、PARSE_BIGNUMERIC）" := Tree.castOps
reading_phrase namesJsonOps : "JSON の関数の表" := Tree.jsonOps
reading_phrase namesRoundHalfAway : "ちょうど中間の値を 0 から遠い側へ丸める方式の番号" note "ROUND の 3 番目の引数の ROUND_HALF_AWAY_FROM_ZERO。" := Tree.roundHalfAway
reading_phrase namesRoundHalfEven : "ちょうど中間の値を偶数の側へ丸める方式の番号" note "ROUND の 3 番目の引数の ROUND_HALF_EVEN。" := Tree.roundHalfEven
reading_phrase namesTimeOr (n : Nat) (f : IntervalFn) (g : NumberFn) : "引数を{n}個取り、結果の型が DATE、DATETIME、TIMESTAMP、INTERVAL なら{f}、そのほかなら{g}である演算子の意味" := Tree.timeOr n f g
reading_phrase namesOtherOps : "ほかの仲間に入らない関数の表" note "IS DISTINCT FROM、NET の関数、ERROR、SESSION_USER、圧縮の関数など。" := Tree.otherOps
reading_phrase namesOrAt (f : TimeFn) (z : TimeFact) (n : Nat) (b : Bool) : "引数が{n}個なら{f}、タイムゾーンの引数が 1 つ多ければ{z}とする、名前が表す関数の組（今の時刻を受け取るか：{b}）" := Tree.orAt f z n b
reading_phrase namesPerPart (ns : List String) (ps : TimePart → Bool) (op : TimePart → Tree.Op) :
    "名前{ns}の関数と、条件{ps}に合う日付と時刻の単位の組ごとに、{op}が与える意味を並べた、関数の表の行" := Tree.perPart ns ps op

/-! ## GoogleSql/Tree/Read.lean -/

reading_phrase readEncodedFields : "解析器の書き方のまま残す値の、答えの中での項目の名前と型の名前の表" note "BYTES、TIMESTAMP、DATETIME、TIME、GEOGRAPHY、NUMERIC、BIGNUMERIC、INTERVAL の値。" := Tree.encodedFields

/-! ## GoogleSql/Tree/Script -/

reading_phrase scriptNamesRight (T : Tree.Tables) (its : List (String × Tree.Item)) (s : Tree.Names) :
    "スクリプトの前の状態{s}に書かれた列の型は、{T}と、先に実行したノードの内容{its}について正しい"
  note "列の型が書かれたどのテーブルも、いまの内容はビューのものではなく、その型のテーブルに書き込んだままの値を持つ。" := Tree.Names.Right T its s
reading_phrase scriptWithMeaning (M : String → Tree.Meaning) (ms : List String) (cs : List Tree.Command) : "スクリプトの文{cs}のそれぞれに、同じ順のノード{ms}での解析木の意味{M}を添えた並び" := Tree.withMeaning M ms cs
reading_phrase scriptHelperNames : "スクリプトの変換が自分で書き加える関数の名前の一覧" := Tree.helperNames

end Flowtract.Words
