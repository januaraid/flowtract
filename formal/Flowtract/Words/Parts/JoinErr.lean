import Flowtract.Words.Trees
import Flowtract.GoogleSql.Core.Early
import Flowtract.GoogleSql.Core.Several
import Flowtract.GoogleSql.Tree.Script.Read

/-! # Flowtract.Words.Parts.JoinErr — words for the rows an expression may meet, and for what HAVING MAX reads on the way -/

namespace Flowtract.Words
open Flowtract.GoogleSql Flowtract.GoogleSql.Core

reading_phrase jeExprs (q : Rel) : "{q}の演算が計算する式の一覧" note "結合では、その条件。" := q.exprs
reading_phrase jeInputs (s : Site) (q : Rel) : "場所{s}にある{q}の、入力とその番号と場所の一覧" note "番号は 0 から数える。" := q.inputs s
reading_phrase jeCombine (xs : Nat → Option Cells) (q : Rel) : "入力ごとの行{xs}から、{q}の演算の式が評価される行として作れるもの"
  note "結合では、両側の行を並べたもの。行がまだ無い側の列は、まだ無い。条件が成り立つかどうかは問わない。" := q.combine xs
reading_phrase jePasses (e : Env) (o : Cells) (xs : Nat → Option Cells) (q : Rel) :
    "環境{e}と外側の行{o}のもとで、入力ごとの行{xs}から{q}が上の式に渡しうる行"
  note "演算自身の計算の結果の列は、まだ無い。外部結合が NULL で埋めた行と、配列の要素の行は、含まない。" := q.passes e o xs
reading_phrase jeNonePasses (on : CellFn) (c : Cells) (cs : List Cells) : "行{cs}のどの上でも、条件{on}に値があり、TRUE でない（条件が読む列は、行{c}にそろっている）"
  := NonePasses on c cs
reading_phrase jeUnpaired (on : CellFn) (rows : List Row) (a c : Cells) (cs : List Cells) :
    "結果{rows}の側の行{a}には、条件{on}を満たす相手が、組{cs}の中に無い（NULL を補った行：{c}）" := Unpaired on rows a c cs
reading_phrase jeBeside (k : Bool) (n : Nat) (on : CellFn) (c : Cells) (cs : List Cells) :
    "結合の片側の行に並べる、もう一方の側の{n}列（行を残すか：{k}、条件：{on}、NULL を補った行：{c}、組：{cs}）"
  note "行を残す結合で、条件を満たす組が無ければ NULL。そうでなければ、まだ無い。" := beside k n on c cs
reading_phrase jeJoined (on : CellFn) (a : Cells) (bs : List Cells) : "行{a}に、{bs}のうち条件{on}が TRUE になる相手を並べた行" := besideEach on a bs
reading_phrase jeAlone (n : Nat) (on : CellFn) (a : Cells) (cs : List Cells) :
    "組{cs}のどれも条件{on}を満たさないとき、行{a}に NULL を{n}個補った行（そうでなければ、何も無い）" := alone n on a cs
reading_phrase jeElements (e : CellFn) (k : Bool) (c : Cells) : "行{c}に配列{e}の要素とその番号を並べた行（要素が無いとき行を残すか：{k}）" := elements e k c
reading_phrase jeHollow (w : World) (q : Rel) (ch : Choice) (s : Site) (o : Cells) :
    "{w}で、場所{s}の{q}が、読む行が 1 行も無いときに返す行（エンジンの選択：{ch}、外側の行：{o}）" := q.hollow w ch s o
reading_phrase jeDrops (q : Rel) : "{q}の中に、行を落としうる条件か内部結合があるかどうか" := q.drops
reading_phrase jeDropsIn (q : Rel) : "サブクエリ{q}の中に、外側の行と結び付ける条件のほかに、行を落としうるものがあるかどうか" := q.dropsIn
reading_phrase jeFinds (q : Rel) (c : Cells) : "サブクエリ{q}が読む外側の行の列が、行{c}に、すべてあるかどうか" note "外側の行を読まないサブクエリでは、いつも成り立つ。" := q.finds c
reading_phrase jeOneRow (q : Rel) : "{q}が、FROM の無い 1 行かどうか" := q.oneRow
reading_phrase jeScanBare (s : Tree.Scan) : "{s}が、式を計算しない走査（テーブル、1 行、それらを条件なしで並べたもの）かどうか" := s.bare
reading_phrase jeAlways (cs : List Tree.Clause) (side : Tree.Side) : "句{cs}の中に、種類{side}のどの行にも条件なしで当てはまるものがあるかどうか" := Tree.Clause.always cs side
reading_phrase jeSpares (on : Tree.Expr) (cs : List Tree.Clause) : "条件{on}と句{cs}の MERGE が、使わないソースの行がありうるかどうか" := Tree.Clause.spares on cs
reading_phrase jeExprDrops (p : Core.Expr) : "条件{p}が行を落としうるかどうか" note "いつも TRUE の条件は、何も落とさない。" := p.drops
reading_phrase jeLeft (s : Site) (k : JoinKind) : "場所{s}にある結合（{k}）の、左側の場所" := s.left k
reading_phrase jeRight (s : Site) (k : JoinKind) : "場所{s}にある結合（{k}）の、右側の場所" := s.right k
reading_phrase jeRestricts (q : Rel) (i : Nat) : "{q}の演算が、入力{i}の行を落としうるかどうか" note "入力は 0 から数える。" := q.restricts i
reading_phrase jeWithin (q : Rel) (s : Site) (p : Rel) (t : Site) (b : Bool) :
    "場所{s}にある{q}の中の、場所{t}に{p}がある（途中に、行を落としうる演算があるか：{b}）" := Rel.Within q s p t b
reading_phrase jeTried (m : AggMods) (rows : List Row) : "行{rows}について、指定{m}の HAVING の値ごとに、その値の行から作った引数の行の並びの一覧"
  note "値が NULL か NaN の行は入らない。HAVING が無ければ空。" := m.tried rows
reading_phrase jeRowsWith (k : Nat) (x : Datum) (rows : List (List Value)) : "行{rows}のうち、位置{k}の値が{x}と等しいもの"
  note "位置は 0 から数える。NULL はどの値とも等しくない。" := Tree.rowsWith k x rows
reading_phrase jeReadFrom (f : Tree.Fn) (h : Option String) (k : Nat) (rows given : List (List Value)) :
    "集約関数{f}が、グループの行{rows}を{given}の順に読むこと（HAVING：{h}、引数の列の数：{k}）" := Tree.ReadFrom f h k rows given
reading_noun jeAnyValue : "解析器での ANY_VALUE の名前" := Tree.anyValueName
reading_phrase jeReadOf (c : List (List Value) → List (List Value)) (From : List (List Value) → Prop) (f : Tree.Fn) (w : Nat) (d : Bool) (n : String)
    (h : Option String) (os : List Tree.OrderItem) (l : Option Tree.Expr) (used : List (List Value)) :
    "集約関数{f}は、{From}を満たす{w}列の行の並びから、選び方{c}で残した行の引数{used}を読む（DISTINCT：{d}、NULL の扱い：{n}、HAVING：{h}、順序：{os}、上限：{l}）"
  := Tree.ReadOf c From f w d n h os l used
reading_phrase jeReadBefore (f : Tree.Fn) (w : Nat) (d : Bool) (n : String) (h : Option String) (os : List Tree.OrderItem) (l : Option Tree.Expr)
    (rows used : List (List Value)) :
    "集約関数{f}は、{w}列の行{rows}から、HAVING の値の端の行に出会う前に{used}を読むことがある（DISTINCT：{d}、NULL の扱い：{n}、HAVING：{h}、順序：{os}、上限：{l}）"
  := Tree.ReadBefore f w d n h os l rows used
reading_phrase jeCalled (M : Tree.Meaning) (f : Tree.Fn) (t : Tree.Ty) (w : Nat) (d : Bool) (n : String) (h : Option String) (os : List Tree.OrderItem)
    (l : Option Tree.Expr) (rows : List (List Value)) (r : Except Err Value) :
    "{M}では、型{t}の集約関数{f}を{w}列の行{rows}に対して呼び出した結果として{r}が許される（DISTINCT：{d}、NULL の扱い：{n}、HAVING：{h}、順序：{os}、上限：{l}）"
  := Tree.Called M f t w d n h os l rows r

reading_names Flowtract.GoogleSql.Core.Rel.combine_errs : "db" => "入力データ", "ch" => "エンジンの選択", "out" => "外側の行", "c" => "評価される行", "xs" => "各入力の行", "e" => "演算の式", "x" => "演算の入力", "a" => "入力の行"

end Flowtract.Words
