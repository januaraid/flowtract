import Flowtract.Words.Trees
import Flowtract.Words.Conversion
import Flowtract.GoogleSql.Tree.Plain

/-!
# Flowtract.Words.Parts.Clauses — words for the clauses the conversion writes with other clauses

PIVOT, UNPIVOT and TABLESAMPLE as the analyzer's tree has them (`GoogleSql.Tree.Syntax`), what `GoogleSql.Tree.Plain`
writes in their place and in the place of INTERSECT DISTINCT and EXCEPT DISTINCT, and the range of LIMIT and OFFSET
(`GoogleSql.Core.Rel`). Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words


/-! ## The rows LIMIT and OFFSET take (`Core.Rel`) -/

reading_noun spanWord : "取り出す行の範囲" note "LIMIT と OFFSET の指定。並びの先頭からいくつ飛ばし、続けて多くてもいくつ取るか。" := Core.Span
reading_phrase spanSkip (n : Core.Span) : "{n}の飛ばす行数" := n.skip
reading_phrase spanCount (n : Core.Span) : "{n}の行数の上限" := n.count
reading_phrase spanMk (s c : Nat) : "先頭の{s}行を飛ばし、続く行を多くても{c}行取る範囲" := Core.Span.mk s c
reading_phrase spanCut {α : Type} (n : Core.Span) (l : List α) : "並び{l}のうち、範囲{n}に入る部分" := n.cut l
reading_phrase spanRest {α : Type} (n : Core.Span) (l : List α) : "並び{l}のうち、範囲{n}に入らない部分"
  note "飛ばした部分と、上限を超えた部分を、元の順のままつないだもの。" := n.rest l

/-! ## PIVOT, UNPIVOT and TABLESAMPLE in the tree (`Tree.Syntax`) -/

reading_phrase treeScanPivot (h : Tree.Head) (i : Tree.Scan) (ks : List (Tree.Col × Tree.Expr)) (calls : List Tree.Agg) (t : Tree.Expr) (vs : List Tree.Expr)
    (cs : List (Tree.Col × Int × Int)) :
    "{h}を渡す、{i}の PIVOT（キー：{ks}、集計：{calls}、FOR の式：{t}、IN の値：{vs}、作る列と集計の番号と値の番号：{cs}）"
  note "キーごとに行をまとめる。作る列には、FOR の式が IN の値と同じ行だけの集計が入る。このとき NULL どうしは同じとみなす。番号は 0 から数える。" := Tree.Scan.pivot h i ks calls t vs cs
reading_phrase treeScanUnpivot (h : Tree.Head) (i : Tree.Scan) (vs : List Tree.Col) (c : Tree.Col) (ls : List Tree.Expr) (as : List (List Tree.Col))
    (ps : List (Tree.Col × Tree.Expr)) (n : Bool) :
    "{h}を渡す、{i}の UNPIVOT（値を入れる列：{vs}、組の名前を入れる列：{c}、組の名前：{ls}、IN に並べた列の組：{as}、ほかに渡す列：{ps}、INCLUDE NULLS か：{n}）"
  note "1 行から、IN に並べた列の組ごとに 1 行を作る。INCLUDE NULLS でなければ、組の列の値がすべて NULL の行は作らない。" := Tree.Scan.unpivot h i vs c ls as ps n
reading_phrase treeScanSample (h : Tree.Head) (i : Tree.Scan) (m : String) (z : Tree.Expr) (u : String) :
    "{h}を渡す、{i}の TABLESAMPLE（方法：{m}、大きさ：{z}、単位：{u}）"
  note "どの行が何行残るかは決まっていない。1 行も残らないことも、すべて残ることもあるとする。方法や大きさの指定から、残る行の数を仮定しない。" := Tree.Scan.sample h i m z u

/-! ## Parts of what is written anew (`Tree.Plain`) -/

reading_phrase plainFreshId (cs : List Tree.Col) : "{cs}のどの列の番号よりも大きい、新しい列番号" note "いちばん大きい番号に 1 を足したもの。列が無ければ 1。" := Tree.freshId cs
reading_phrase plainBuiltin (n : String) : "書き直しで呼び出す GoogleSQL の関数{n}" note "シグネチャの記録は空で、SAFE. は付かない。" := Tree.builtin n
reading_phrase plainLeaves (E : List Tree.Extern) (f : Tree.Fn) : "{f}の名前が、登録された外部の関数{E}のどの名前とも違うかどうか" := Tree.Extern.leaves E f
reading_phrase plainBoolTy : "解析器での BOOL 型" := Tree.boolTy
reading_phrase plainBoolLit (b : Bool) : "値が{b}の、BOOL の定数だけの式" := Tree.boolLit b

/-! ## INTERSECT DISTINCT and EXCEPT DISTINCT (`Tree.Plain`) -/

reading_phrase plainFlagged (fcs : List Tree.Col) (i : Tree.Scan × List Tree.Col) (flags : List Bool) :
    "集合演算の入力{i}のどの行にも、列{fcs}として同じ真偽値{flags}を足した入力" := Tree.flagged fcs i flags
reading_phrase plainFlaggedFn (fcs : List Tree.Col) : "集合演算の入力の行に、列{fcs}として、渡された真偽値を足す関数" := Tree.flagged fcs
reading_phrase plainAllOf (h : Tree.Head) (cs : List Tree.Col) (s : Tree.Scan) :
    "{h}を渡す、{s}の行の、真偽値の列{cs}がどれも TRUE のものへの絞り込み" note "真偽値の列が 1 つも無ければ、元の走査のまま。" := Tree.allOf h cs s
reading_phrase plainBySource (h : Tree.Head) (f : Tree.Fn) (fcs : List Tree.Col) (is : List (Tree.Scan × List Tree.Col)) (flags : List (List Bool))
    (g : Tree.Head → Tree.Scan → List (Tree.Col × Tree.Expr) → List (Tree.Col × Tree.Agg) → Tree.Scan) :
    "{h}を渡す、入力{is}の行を値ごとの組にまとめ、残す組を真偽値の列で選ぶ走査（真偽値の列：{fcs}、入力ごとの真偽値：{flags}、組の中で真偽値をまとめる集約関数：{f}、グループ化の書き方：{g}）"
  note "まず、入力ごとに決まった真偽値を行に足す。値の等しい行を 1 つの組にまとめ、どの真偽値の列でも、まとめた値が TRUE になる組だけを残す。" := Tree.bySource h f fcs is flags g
reading_phrase plainSourceFlags (kind : String) (n : Nat) : "集合演算{kind}の{n}個の入力について、行に足す真偽値の、入力ごとの並び"
  note "INTERSECT DISTINCT では、入力の数だけの真偽値で、その入力に当たる位置だけが TRUE。ほかでは 1 つの真偽値で、最初の入力だけが TRUE。" := Tree.sourceFlags kind n
reading_phrase plainSourceFn (kind : String) : "集合演算{kind}で、組の中の真偽値をまとめる集約関数"
  note "INTERSECT DISTINCT では LOGICAL_OR（その入力の行が組に 1 つでもあれば TRUE）。ほかでは LOGICAL_AND（組の行がすべて最初の入力のものなら TRUE）。" := Tree.sourceFn kind
reading_phrase plainSetFits (h : Tree.Head) (is : List (Tree.Scan × List Tree.Col)) : "{h}を渡す、入力{is}の集合演算が、グループ化で書き直せる形かどうか"
  note "入力と渡す列が 1 つ以上あり、渡す列の番号が重ならず、どの入力の列の数も渡す列の数と等しく、どの列の型にも値の意味が定まっていること。" := Tree.setFits h is
reading_phrase plainSetOp (E : List Tree.Extern) (h : Tree.Head) (kind : String) (is : List (Tree.Scan × List Tree.Col)) :
    "{h}を渡す、入力{is}の集合演算{kind}を、書き直せればグループ化で書いた走査（外部の関数：{E}）"
  note "書き直すのは INTERSECT DISTINCT と EXCEPT DISTINCT だけ。ほかの演算、書き直せない形、書き直しで呼び出す関数と同じ名前の外部の関数があるときは、元の集合演算のまま。" := Tree.plainSet E h kind is

/-! ## PIVOT, UNPIVOT, TABLESAMPLE (`Tree.Plain`) -/

reading_phrase plainMark (p : Tree.Expr) : "{p}が TRUE なら TRUE、FALSE か NULL なら NULL になる式" := Tree.mark p
reading_phrase plainMarkFn : "条件の式を、TRUE なら TRUE、FALSE か NULL なら NULL になる式に変える関数" := Tree.mark
reading_phrase plainAggMarked (a : Tree.Agg) : "条件が TRUE の行だけを読む指定を HAVING MAX で書き直した{a}"
  note "条件の式を、TRUE か NULL になる印に変え、最大の印を持つ行を読む。条件の指定が無い集計は変えない。" := a.marked
reading_phrase plainPivotWords (E : List Tree.Extern) (h : Tree.Head) (i : Tree.Scan) (ks : List (Tree.Col × Tree.Expr)) (calls : List Tree.Agg) (t : Tree.Expr)
    (vs : List Tree.Expr) (cs : List (Tree.Col × Int × Int)) :
    "{h}を渡す、{i}の PIVOT を、書き直せればキーごとの集計で書いた走査（キー：{ks}、集計：{calls}、FOR の式：{t}、IN の値：{vs}、作る列と集計の番号と値の番号：{cs}、外部の関数：{E}）"
  note "書き直せなければ、元の PIVOT のまま。書き直せないのは、集計に HAVING がすでにあるとき、番号に当たる集計や値が無いとき、書き直しで呼び出す関数と同じ名前の外部の関数があるとき。"
  := Tree.plainPivot E h i ks calls t vs cs
reading_phrase plainAnySet (e : Tree.Col) (cs : List Tree.Col) (k : Nat) : "列{e}の STRUCT の、位置{k}から順に列{cs}に当たるフィールドに、NULL でない値が 1 つでもあるかを求める式"
  note "位置は 0 から数える。" := Tree.anySet e cs k
reading_phrase plainUnpivotFits (E : List Tree.Extern) (h : Tree.Head) (below vs : List Tree.Col) (c : Tree.Col) (ls : List Tree.Expr) (as : List (List Tree.Col)) (row : Tree.Ty) :
    "{h}を渡す UNPIVOT が、配列の展開で書き直せる形かどうか（読む列：{below}、値を入れる列：{vs}、組の名前を入れる列：{c}、組の名前：{ls}、IN に並べた列の組：{as}、配列の要素の型：{row}、外部の関数：{E}）"
  note "行の順序に意味が無く、組の名前がどれも定数で、名前の数と組の数が等しく、どの組の列の数も値を入れる列の数と等しく、要素の型に値の意味が定まっていること。渡す列のうち型に値の意味があるものは、読む列、値を入れる列、組の名前を入れる列のどれかに限る。書き直しで呼び出す関数と同じ名前の外部の関数があれば、書き直せない。"
  := Tree.unpivotFits E h below vs c ls as row
reading_phrase plainUnpivotRows (row : Tree.Ty) (as : List (List Tree.Col)) (ls : List Tree.Expr) : "列の組{as}のそれぞれの値と、その組の名前{ls}とを並べた、型{row}の STRUCT の式の一覧"
  := Tree.plainUnpivot.unpivotRows row as ls
reading_phrase plainUnpivotWords (E : List Tree.Extern) (h : Tree.Head) (i : Tree.Scan) (vs : List Tree.Col) (c : Tree.Col) (ls : List Tree.Expr) (as : List (List Tree.Col))
    (ps : List (Tree.Col × Tree.Expr)) (n : Bool) :
    "{h}を渡す、{i}の UNPIVOT を、書き直せれば配列の展開で書いた走査（値を入れる列：{vs}、組の名前を入れる列：{c}、組の名前：{ls}、IN に並べた列の組：{as}、ほかに渡す列：{ps}、INCLUDE NULLS か：{n}、外部の関数：{E}）"
  note "行ごとに、組の列の値と名前からなる STRUCT の配列を作って UNNEST で展開し、フィールドを列に取り出す。INCLUDE NULLS でなければ、値がすべて NULL の要素を除く。書き直せなければ、元の UNPIVOT のまま。"
  := Tree.plainUnpivot E h i vs c ls as ps n
reading_phrase plainSampleWords (E : List Tree.Extern) (h : Tree.Head) (i : Tree.Scan) (m : String) (z : Tree.Expr) (u : String) :
    "{h}を渡す、{i}の TABLESAMPLE を、書き直せれば行ごとの RAND() の値による絞り込みで書いた走査（方法：{m}、大きさ：{z}、単位：{u}、外部の関数：{E}）"
  note "RAND() < 0.5 の行を残す。RAND() の値は決まっていないので、どの行が残ることもある。0.5 は残る割合を表さない。書き直しで呼び出す関数と同じ名前の外部の関数があれば、元の TABLESAMPLE のまま。"
  := Tree.plainSample E h i m z u

/-! ## The whole tree written anew (`Tree.Plain`) -/

reading_phrase plainStmt (E : List Tree.Extern) (s : Tree.Stmt) : "{s}の集合演算、PIVOT、UNPIVOT、TABLESAMPLE を、書き直せればほかの走査で書いた文（外部の関数：{E}）"
  note "書き直せないものは、元のまま残る。出力する列は変わらない。" := s.plain E
reading_phrase plainStmtConv (D : Tree.Decls) (s : Tree.Stmt) : "{D}のもとで、{s}を書き直してから変換した結果"
  note "変換できれば、出力する列の名前と型、出力の順に列を並べた実行計画。できなければ断る理由。" := s.conv D
reading_phrase plainScan (E : List Tree.Extern) (s : Tree.Scan) : "{s}とその中の集合演算、PIVOT、UNPIVOT、TABLESAMPLE を、書き直せればほかの走査で書いたもの（外部の関数：{E}）"
  note "書き直せないものは、元のまま残る。同じ表を別の走査でも書いてあるグループ化では、その別の走査のほうだけを書き直す。" := s.plain E
reading_phrase plainScanOpt (E : List Tree.Extern) (s : Option Tree.Scan) : "あれば書き直した入力の走査{s}（外部の関数：{E}）" := Tree.Scan.plain? E s
reading_phrase plainExpr (E : List Tree.Extern) (a : Tree.Expr) : "中の副問い合わせを書き直した式{a}（外部の関数：{E}）" := a.plain E
reading_phrase plainExprs (E : List Tree.Extern) (as : List Tree.Expr) : "それぞれの中の副問い合わせを書き直した式の並び{as}（外部の関数：{E}）" := Tree.Exprs.plain E as
reading_phrase plainExprOpt (E : List Tree.Extern) (a : Option Tree.Expr) : "あれば中の副問い合わせを書き直した式{a}（外部の関数：{E}）" := Tree.Expr.plain? E a
reading_phrase plainComputed (E : List Tree.Extern) (cs : List (Tree.Col × Tree.Expr)) : "式の中の副問い合わせを書き直した、計算する列の並び{cs}（外部の関数：{E}）" := Tree.Computed.plain E cs
reading_phrase plainAggs (E : List Tree.Extern) (as : List (Tree.Col × Tree.Agg)) : "引数の中の副問い合わせを書き直した、集計の列の並び{as}（外部の関数：{E}）" := Tree.Aggs.plain E as
reading_phrase plainCalls (E : List Tree.Extern) (as : List Tree.Agg) : "引数の中の副問い合わせを書き直した、PIVOT の集計の並び{as}（外部の関数：{E}）" := Tree.Calls.plain E as
reading_phrase plainWins (E : List Tree.Extern) (ws : List (Tree.Col × Tree.Win)) : "引数の中の副問い合わせを書き直した、窓関数の列の並び{ws}（外部の関数：{E}）" := Tree.Wins.plain E ws
reading_phrase plainGroups (E : List Tree.Extern) (gs : List Tree.WinGroup) : "引数の中の副問い合わせを書き直した、区画と順序ごとの窓関数の組の並び{gs}（外部の関数：{E}）" := Tree.Groups.plain E gs
reading_phrase plainTvfArgs (E : List Tree.Extern) (as : List Tree.TvfArg) : "中の問い合わせを書き直した、テーブル関数の引数の並び{as}（外部の関数：{E}）" := Tree.TvfArgs.plain E as
reading_phrase plainEntries (E : List Tree.Extern) (es : List (String × Tree.Scan)) : "それぞれを書き直した、WITH の問い合わせの並び{es}（外部の関数：{E}）" := Tree.Entries.plain E es
reading_phrase plainInputs (E : List Tree.Extern) (is : List (Tree.Scan × List Tree.Col)) : "それぞれの走査を書き直した、集合演算の入力の並び{is}（外部の関数：{E}）" := Tree.Inputs.plain E is

end Flowtract.Words
