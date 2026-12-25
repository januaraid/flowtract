import Flowtract.Words.Trees
import Flowtract.GoogleSql.Core.Early
import Flowtract.GoogleSql.Tree.Sem

/-! # Flowtract.Words.Parts.JoinErr — words for the rows an expression may meet, and for what HAVING MAX reads on the way -/

namespace Flowtract.Words
open Flowtract.GoogleSql Flowtract.GoogleSql.Core

reading_phrase jeExprs (q : Rel) : "{q}の演算が計算する式の一覧" note "結合では、その条件。" := q.exprs
reading_phrase jeInputs (s : Site) (q : Rel) : "場所{s}にある{q}の、入力とその番号と場所の一覧" note "番号は 0 から数える。" := q.inputs s
reading_phrase jeCombine (xs : Nat → Option Cells) (q : Rel) : "入力ごとの行{xs}から、{q}の演算の式が評価される行として作れるもの"
  note "結合では、両側の行を並べたもの。行がまだ無い側の列は、まだ無い。条件が成り立つかどうかは問わない。" := q.combine xs
reading_phrase jePasses (e : Env) (o : Cells) (xs : Nat → Option Cells) (q : Rel) :
    "環境{e}と外側の行{o}のもとで、入力ごとの行{xs}から{q}が上の式に渡しうる行"
  note "外部結合が残す側の行は、もう一方の側の列を NULL で埋めた行としても渡される。演算自身の計算の結果の列は、まだ無い。" := q.passes e o xs
reading_phrase jePadded (k : JoinKind) (l r : Nat) (xs ys : List Cells) : "結合の種類{k}が残す側の行を、もう一方の側の列を NULL で埋めて並べたもの（左の行：{xs}、左の列の数：{l}、右の行：{ys}、右の列の数：{r}）"
  := Den.padded k l r xs ys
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
