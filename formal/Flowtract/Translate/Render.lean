import Flowtract.GoogleSql.Tree.Script.Flag
import Flowtract.Schema.Import
import Flowtract.Translate.Contracts
import Flowtract.Translate.Declare
import Flowtract.Translate.Signature

/-!
# Flowtract.Translate.Render — how a translation is written

Both forms are computed from the `Delivered` alone:

* `Delivered.toJson` — the document `flowtract-translate-output/3`;
* `Delivered.render` — Lean source: the same closure as declarations of a module that imports the
  formal package (`--format lean`).

A plan is first written as a tree of named parts (`Syn`), and that tree is written as JSON and as Lean.
So there is one place that says how a plan is written (`relSyn`), and the two forms cannot name
different plans. That the Lean source elaborates to the plan it was written from is not proved; the
rendering of the fixture is built.

Every document says first that no verification was performed or established (`deliveredMessage`), and
it names what the conversion rests on: the outside premises, the contracts, the premises that Flowtract
generates, and the trust boundary.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (Json)
open Flowtract.Schema (leanStr)
open Flowtract.GoogleSql.Core (Rel Expr SqlType Value Datum Row Fn DatePart Dir JoinKind SubKind AggFn AggMods AggLib AggCall WinFn PosFn Bnd Frame Callee SizeKind Ctor Family Segment Stage Stages)

/-! ## A tree of named parts -/

/-- 意味: 書き出すための木。`node` は構成子とその名前つきの引数、`tuple` は名前つきの項目を持つ構造体、`line` は、Lean のソースで改行してから
書く部分、`absent` は、値が無く、JSON では項目ごと書かない部分。 -/
inductive Syn where
  | node (kind : String) (args : List (String × Syn))
  | tuple (fields : List (String × Syn))
  | list (xs : List Syn)
  | none
  | absent
  | some (x : Syn)
  | str (s : String)
  | nat (n : Nat)
  | int (i : Int)
  | bool (b : Bool)
  | line (x : Syn)

mutual
def Syn.json : Syn → Json
  | .node k args => .obj (("kind", .str k) :: Syn.jsonFields args)
  | .tuple fs => .obj (Syn.jsonFields fs)
  | .list xs => .arr (Syn.jsonAll xs)
  | .none | .absent => .null
  | .some x | .line x => x.json
  | .str s => .str s
  | .nat n => .num (toString n)
  | .int i => .str (toString i)
  | .bool b => .bool b
def Syn.jsonFields : List (String × Syn) → List (String × Json)
  | [] => []
  | (_, .absent) :: xs => Syn.jsonFields xs
  | (n, x) :: xs => (n, x.json) :: Syn.jsonFields xs
def Syn.jsonAll : List Syn → List Json
  | [] => []
  | x :: xs => x.json :: Syn.jsonAll xs
end

mutual
/-- `ind`: the indentation of the line the part begins on. -/
def Syn.lean (ind : String) : Syn → String
  | .node k [] => "." ++ k
  | .node k args => "(." ++ k ++ Syn.leanArgs ind args ++ ")"
  | .tuple fs => "⟨" ++ ", ".intercalate (Syn.leanFields ind fs) ++ "⟩"
  | .list xs => "[" ++ ", ".intercalate (Syn.leanAll ind xs) ++ "]"
  | .none | .absent => "none"
  | .some x => "(some " ++ x.lean ind ++ ")"
  | .str s => leanStr s
  | .nat n => toString n
  | .int i => "(" ++ toString i ++ ")"
  | .bool b => if b then "true" else "false"
  | .line x => "\n  " ++ ind ++ x.lean (ind ++ "  ")
def Syn.leanArgs (ind : String) : List (String × Syn) → String
  | [] => ""
  | (_, x) :: xs => " " ++ x.lean ind ++ Syn.leanArgs ind xs
def Syn.leanFields (ind : String) : List (String × Syn) → List String
  | [] => []
  | (_, x) :: xs => x.lean ind :: Syn.leanFields ind xs
def Syn.leanAll (ind : String) : List Syn → List String
  | [] => []
  | x :: xs => x.lean ind :: Syn.leanAll ind xs
end

def optSyn {α : Type} (f : α → Syn) : Option α → Syn
  | none => .none
  | some x => .some (f x)

/-! ## A plan as such a tree -/

mutual
def typeSyn : SqlType → Syn
  | .bool => .node "bool" [] | .int64 => .node "int64" [] | .float64 => .node "float64" []
  | .string => .node "string" [] | .date => .node "date" [] | .timestamp => .node "timestamp" [] | .json => .node "json" []
  | .numeric => .node "numeric" []
  | .bignumeric => .node "bignumeric" []
  | .bytes => .node "bytes" []
  | .time => .node "time" []
  | .datetime => .node "datetime" []
  | .interval => .node "interval" []
  | .geography => .node "geography" []
  | .range .date => .node "range" [("of", .node "date" [])] | .range .datetime => .node "range" [("of", .node "datetime" [])]
  | .range .timestamp => .node "range" [("of", .node "timestamp" [])]
  | .array t => .node "array" [("element", typeSyn t)]
  | .struct fs => .node "struct" [("fields", .list (fieldSyns fs))]
def fieldSyns : List (String × SqlType) → List Syn
  | [] => []
  | (n, t) :: fs => .tuple [("name", .str n), ("type", typeSyn t)] :: fieldSyns fs
end

mutual
/-- FLOAT64 is written by its 64 bits; a day is counted from 1970-01-01, a timestamp in microseconds from its start in UTC. -/
def datumSyn : Datum → Syn
  | .bool b => .node "bool" [("value", .bool b)]
  | .int i => .node "int" [("value", .int i)]
  | .float x => .node "float" [("value", .node "ofBits" [("bits", .int x.toBits.toNat)])]
  | .str s => .node "str" [("value", .str s)]
  | .date d => .node "date" [("day", .int d)]
  | .timestamp t => .node "timestamp" [("microseconds", .int t)]
  | .json s => .node "json" [("text", .str s)]
  | .numeric n => .node "numeric" [("units", .int n)]
  | .bignumeric n => .node "bignumeric" [("units", .int n)]
  | .bytes bs => .node "bytes" [("bs", .list (bs.map fun b => .int b.toNat))]
  | .time t => .node "time" [("us", .int t)]
  | .datetime t => .node "datetime" [("us", .int t)]
  | .interval m d u => .node "interval" [("months", .int m), ("days", .int d), ("ns", .int u)]
  | .geography s => .node "geography" [("text", .str s)]
  | .range a b => .node "range" [("start", optSyn .int a), ("stop", optSyn .int b)]
  | .arr xs => .node "arr" [("elements", .list (valueSyns xs))]
  | .struct xs => .node "struct" [("fields", .list (valueSyns xs))]
def valueSyn : Option Datum → Syn
  | none => .none
  | some d => .some (datumSyn d)
def valueSyns : List (Option Datum) → List Syn
  | [] => []
  | v :: vs => valueSyn v :: valueSyns vs
end

mutual
def ctorSyn : Ctor → Syn
  | .mk n as => .node n (ctorArgs as)
  | .nat n => .nat n
  | .str s => .str s
  | .type t => typeSyn t
  | .types ts => .list (ts.map typeSyn)
def ctorArgs : List Ctor → List (String × Syn)
  | [] => []
  | a :: as => ("function", ctorSyn a) :: ctorArgs as
end

def fnSyn : Fn → Syn
  | .now => .node "now" []
  | .lib f => .node "lib" [("function", ctorSyn (Family.ctor f))]
  | .builtin f => .node "builtin" [("function", ctorSyn f.ctor)]
  | .is b => .node "is" [("value", .bool b)]
  | .extract p => .node "extract" [("part", .node (match p with | .year => "year" | .month => "month" | .day => "day") [])]
  | .field i => .node "field" [("position", .nat i)]
  | .struct names => .node "struct" [("names", .list (names.map .str))]
  | .add => .node "add" [] | .sub => .node "sub" [] | .mul => .node "mul" [] | .div => .node "div" [] | .mod => .node "mod" []
  | .fdiv => .node "fdiv" [] | .neg => .node "neg" [] | .abs => .node "abs" [] | .eq => .node "eq" [] | .lt => .node "lt" []
  | .le => .node "le" [] | .not => .node "not" [] | .isNull => .node "isNull" [] | .concat => .node "concat" []
  | .length => .node "length" [] | .dateAdd => .node "dateAdd" [] | .dateDiff => .node "dateDiff" []
  | .dateTruncMonth => .node "dateTruncMonth" [] | .currentDate => .node "currentDate" [] | .toFloat => .node "toFloat" []
  | .arrayLength => .node "arrayLength" [] | .offset => .node "offset" []

mutual
def exprSyn : Expr → Syn
  | .col i => .node "col" [("position", .nat i)]
  | .outer i => .node "outer" [("position", .nat i)]
  | .lit t v => .node "lit" [("type", typeSyn t), ("value", valueSyn v)]
  | .call f as => .node "call" [("function", fnSyn f), ("arguments", .list (exprSyns as))]
  | .safe f as => .node "safe" [("function", fnSyn f), ("arguments", .list (exprSyns as))]
  | .conn b es => .node "conn" [("or", .bool b), ("arguments", .list (exprSyns es))]
  | .ite c a b => .node "ite" [("condition", exprSyn c), ("then", exprSyn a), ("else", exprSyn b)]
  | .ifNull a b => .node "ifNull" [("value", exprSyn a), ("default", exprSyn b)]
def exprSyns : List Expr → List Syn
  | [] => []
  | e :: es => exprSyn e :: exprSyns es
end

def calleeSyn (f : Callee) : Syn := .tuple [("function", .str f.fn), ("model", optSyn .str f.model), ("variant", .str f.variant)]

def rowSyn (r : Row) : Syn := .list (valueSyns r)

def dirSyn (d : Dir) : Syn := .tuple [("descending", .bool d.desc), ("farNulls", .bool d.farNulls)]

def modsSyn (m : AggMods) : Syn :=
  .tuple [("arguments", .nat m.args), ("distinct", .bool m.distinct), ("ignoreNulls", .bool m.ignoreNulls), ("havingMax", optSyn .bool m.having),
    ("order", .list (m.order.map dirSyn)), ("limit", optSyn .nat m.limit)]

def aggLibSyn : AggLib → Syn
  | .countIf => .node "countIf" [] | .concat => .node "concat" [] | .openSum => .node "openSum" [] | .openAvg => .node "openAvg" []
  | .openAvgInterval => .node "openAvgInterval" [] | .approxCount => .node "approxCount" []
  | .exactSum t => .node "exactSum" [("type", typeSyn t)]
  | .exactAvg t => .node "exactAvg" [("type", typeSyn t)]
  | .bits o => .node "bits" [("operation", .node (match o with | .and => "and" | .or => "or" | .xor => "xor") [])]
  | .extreme m t => .node "extreme" [("max", .bool m), ("type", typeSyn t)]
  | .join b => .node "join" [("bytes", .bool b)]
  | .stat s => .node "stat" [("function", .node (match s with
      | .varPop => "varPop" | .varSamp => "varSamp" | .stddevPop => "stddevPop" | .stddevSamp => "stddevSamp") [])]
  | .pairStat s => .node "pairStat" [("function", .node (match s with | .corr => "corr" | .covarPop => "covarPop" | .covarSamp => "covarSamp") [])]
  | .approxQuantiles t => .node "approxQuantiles" [("type", typeSyn t)]
  | .approxTopCount t => .node "approxTopCount" [("type", typeSyn t)]
  | .approxTopSum t w => .node "approxTopSum" [("type", typeSyn t), ("weight", typeSyn w)]
  | .sketch s => .node "sketch" [("function", .node (match s with
      | .hllInit => "hllInit" | .hllMerge => "hllMerge" | .hllMergePartial => "hllMergePartial" | .kllInitInt => "kllInitInt"
      | .kllInitFloat => "kllInitFloat" | .kllMergePartial => "kllMergePartial" | .kllMergeInt => "kllMergeInt" | .kllMergeFloat => "kllMergeFloat"
      | .kllPointInt => "kllPointInt" | .kllPointFloat => "kllPointFloat") [])]

def aggFnSyn : AggFn → Syn
  | .of m a => .node "of" [("modifiers", modsSyn m), ("aggregate", aggFnSyn a)]
  | .lib f => .node "lib" [("function", aggLibSyn f)]
  | .countStar => .node "countStar" [] | .count => .node "count" [] | .countDistinct => .node "countDistinct" [] | .sum => .node "sum" []
  | .min => .node "min" [] | .max => .node "max" [] | .anyValue => .node "anyValue" [] | .arrayAgg => .node "arrayAgg" []
  | .arrayAggBy l ds => .node "arrayAggBy" [("limit", optSyn .nat l), ("order", .list (ds.map dirSyn))]
  | .stringAgg s l ds => .node "stringAgg" [("separator", .str s), ("limit", optSyn .nat l), ("order", .list (ds.map dirSyn))]
  | .ext f consts => .node "ext" [("callee", calleeSyn f), ("constants", rowSyn consts)]

def bndSyn : Bnd → Syn
  | .free => .node "free" [] | .cur => .node "cur" []
  | .back k => .node "back" [("distance", .nat k)]
  | .ahead k => .node "ahead" [("distance", .nat k)]

def frameSyn (f : Frame) : Syn := .tuple [("range", .bool f.range), ("start", bndSyn f.lo), ("end", bndSyn f.hi)]

/-- The name of the constructor. -/
def freshName : GoogleSql.Core.FreshFn → String
  | .rand => "rand" | .uuid => "uuid" | .writtenTimestamp => "writtenTimestamp" | .writtenDate => "writtenDate"
  | .writtenDatetime => "writtenDatetime" | .writtenTime => "writtenTime" | .zero => "zero"

def posFnSyn : PosFn → Syn
  | .rowNumber => .node "rowNumber" [] | .rank => .node "rank" [] | .denseRank => .node "denseRank" [] | .percentRank => .node "percentRank" []
  | .cumeDist => .node "cumeDist" [] | .ntile => .node "ntile" []
  | .shift b => .node "shift" [("back", .bool b)]
  | .first b => .node "first" [("ignoreNulls", .bool b)]
  | .last b => .node "last" [("ignoreNulls", .bool b)]
  | .nth b => .node "nth" [("ignoreNulls", .bool b)]
  | .percentileCont t b => .node "percentileCont" [("type", typeSyn t), ("respectNulls", .bool b)]
  | .percentileDisc b => .node "percentileDisc" [("respectNulls", .bool b)]
  | .fresh f => .node "fresh" [("function", .node (freshName f) [])]

def winFnSyn : WinFn → Syn
  | .frame a n fr ds => .node "frame" [("aggregate", aggFnSyn a), ("arguments", .nat n), ("frame", frameSyn fr), ("order", .list (ds.map dirSyn))]
  | .pos f n fr ds => .node "pos" [("function", posFnSyn f), ("arguments", .nat n), ("frame", optSyn frameSyn fr), ("order", .list (ds.map dirSyn))]
  | .rowNumber => .node "rowNumber" [] | .lag => .node "lag" [] | .lead => .node "lead" [] | .sumRows => .node "sumRows" []
  | .whole a => .node "whole" [("aggregate", aggFnSyn a)]
  | .ext f consts => .node "ext" [("callee", calleeSyn f), ("constants", rowSyn consts)]

def orderSyn (l : List (Expr × Dir)) : Syn := .list (l.map fun x => .tuple [("key", exprSyn x.1), ("direction", dirSyn x.2)])

/-- **How a plan is written.** The arguments of every operator are in the order of its constructor; the plan it reads comes last. -/
def relSyn : Rel → Syn
  | .scan n => .node "scan" [("table", .str n)]
  | .values ts rows => .node "values" [("types", .list (ts.map typeSyn)), ("rows", .list (rows.map rowSyn))]
  | .filter p q => .node "filter" [("condition", exprSyn p), ("input", .line (relSyn q))]
  | .project es q => .node "project" [("expressions", .list (exprSyns es)), ("input", .line (relSyn q))]
  | .join k a b on l r => .node "join" [("join", .node (match k with | .inner => "inner" | .left => "left" | .full => "full") []),
      ("leftColumns", .nat a), ("rightColumns", .nat b), ("condition", exprSyn on), ("left", .line (relSyn l)), ("right", .line (relSyn r))]
  | .agg keys aggs q => .node "agg" [("keys", .list (exprSyns keys)),
      ("aggregates", .list (aggs.map fun a => .tuple [("function", aggFnSyn a.fn), ("arguments", .list (exprSyns a.args))])), ("input", .line (relSyn q))]
  | .window part order f args q => .node "window" [("partition", .list (exprSyns part)), ("order", orderSyn order), ("function", winFnSyn f),
      ("arguments", .list (exprSyns args)), ("input", .line (relSyn q))]
  | .unnest e o q => .node "unnest" [("array", exprSyn e), ("outer", .bool o), ("input", .line (relSyn q))]
  | .union l r => .node "union" [("left", .line (relSyn l)), ("right", .line (relSyn r))]
  | .distinct q => .node "distinct" [("input", .line (relSyn q))]
  | .limit order n q => .node "limit" [("order", orderSyn order), ("rows", .tuple [("skip", .nat n.skip), ("count", .nat n.count)]), ("input", .line (relSyn q))]
  | .apply k n sub q => .node "apply" [("subquery", .node (match k with | .exists => "exists" | .scalar => "scalar") []), ("inputColumns", .nat n),
      ("query", .line (relSyn sub)), ("input", .line (relSyn q))]
  | .call f consts args q => .node "call" [("callee", calleeSyn f), ("constants", rowSyn consts), ("arguments", .list (exprSyns args)),
      ("input", .line (relSyn q))]
  | .rowwise f consts is n q => .node "rowwise" [("callee", calleeSyn f), ("constants", rowSyn consts), ("columns", .list (is.map .nat)), ("newColumns", .nat n), ("input", .line (relSyn q))]
  | .table f consts q => .node "table" [("callee", calleeSyn f), ("constants", rowSyn consts), ("input", .line (relSyn q))]
  | .recur d b st => .node "recur" [("distinct", .bool d), ("base", .line (relSyn b)), ("step", .line (relSyn st))]

/-! ## Statements about the premises -/

/-- 意味: Flowtract が生成する前提の種類の、答えの中での名前と、その文。 -/
def sizeName : SizeKind → String
  | .count => "count"
  | .rowNumber => "rowNumber"
  | .length => "length"

/-- 意味: 実行環境の容量についての前提が、確認するよう求めること。 -/
def sizeAsk : SizeKind → Ask
  | .count => { en := "Every number of rows that a COUNT gives in this run is within INT64."
                ja := "この実行で COUNT が返すどの行数も、INT64 に収まる。" }
  | .rowNumber => { en := "Every number that ROW_NUMBER, RANK, DENSE_RANK or NTILE gives in this run is within INT64, and so is every number that the formal model gives to the rows of a table to follow them through a statement such as MERGE."
                    ja := "この実行で ROW_NUMBER、RANK、DENSE_RANK、NTILE が返すどの番号も、INT64 に収まる。MERGE のような文の前後で行を対応させるために、形式モデルが表の行に付ける番号も同じである。" }
  | .length => { en := "Every length of a string or an array that this run measures or builds is within INT64."
                 ja := "この実行で測る、または作る文字列や配列のどの長さも、INT64 に収まる。" }

/-- 意味: 実行環境の容量についての前提の文。 -/
def sizeStatement (k : SizeKind) : String := Ask.full [sizeAsk k]

/-- 意味: `clockStatement` が、外部で確認するよう求めること。 -/
def clockAsks : List Ask :=
  [
    { en := "Every statement of this run that uses the current date or time, and the statement that makes the target, begins at a moment from 2000-01-01 00:00:00 on and before 2100-01-01 00:00:00 (UTC)."
      ja := "この実行で現在の日付や時刻を使うどの文も、対象を作る文も、2000-01-01 00:00:00 以後、2100-01-01 00:00:00 より前（UTC）に始まる。" },
    { en := "These statements begin in the order of the run: none of them before an earlier one of its node, or before one of a node that its node reads, directly or through others."
      ja := "これらの文は、実行の順に始まる。どの文も、同じノードの前の文や、そのノードが直接または間接に読むノードの文より前には始まらない。" } ]

/-- 意味: Flowtract が生成する、実行の時点についての前提の文。 -/
def clockStatement : String := Ask.full clockAsks

/-- 意味: 契約 1 つについて確認すること。`callee` は外部の処理の名前、`index` と `constant` は、契約の一覧の中の位置とその定数。 -/
def contractAsk (callee index constant : String) : Ask :=
  { en := "The external processing " ++ callee ++ " behaves as its contract says (entry " ++ index ++ " of " ++ constant ++ ", counted from 0), at every call of a run: its results have the declared types and number of rows and satisfy the clauses of the contract, and it fails only where the contract says that it may."
    ja := "外部の処理 " ++ callee ++ " は、その契約（0 から数えて " ++ index ++ " 番目の項目。一覧の定数は " ++ constant ++ "）のとおりに振る舞う。実行の中のどの呼び出しでも、結果は宣言された型と行数を持ち、契約の条項を満たし、失敗するのは契約が許す場合だけである。"
    more := "The contract is a declaration of the project. Nothing about the real processing was looked at, and nothing the contract does not say is assumed."
    moreJa := "契約はプロジェクトの宣言である。実際の処理については何も調べておらず、契約が述べていないことは何も仮定していない。" }

/-- 意味: プロジェクトが契約を述べていない `VECTOR_SEARCH` について、BigQuery の文書から取った性質（`ContractDecl.builtin`）について確認すること。`callee` は契約の名前。 -/
def madeAsk (callee : String) : Ask :=
  { en := "The project states no contract for VECTOR_SEARCH, so Flowtract takes two properties of the calls of one shape (" ++ callee ++ ") from the BigQuery documentation (reference page \"Search functions\", VECTOR_SEARCH), and no further one. Every row of its result pairs one row of the query table (query) with one row of the base table (base), with all their columns unchanged, and has a FLOAT64 distance. One row of the query table is in at most top_k rows: 10 where the call does not give it; where its value is no constant of 1 or more, no limit is taken. Below, \"the contract\" means these properties and the shape of the call."
    ja := "プロジェクトは VECTOR_SEARCH の契約を述べていないので、1 つの形の呼び出し（" ++ callee ++ "）について、BigQuery の文書（検索関数のページの VECTOR_SEARCH）から取った 2 つの性質だけを仮定する。結果のどの行も、検索の表の 1 行（query）と、探される表の 1 行（base）とを、すべての列が変わらないまま組にしたもので、FLOAT64 の distance を持つ。検索の表の 1 行が現れるのは、多くても top_k 行である。呼び出しに書いていなければ 10 行とし、値が 1 以上の定数でなければ、上限を仮定しない。以下で「契約」というのは、これらの性質と、呼び出しの形のことである。"
    more := "The project declared nothing here. Not taken: that the rows are the nearest ones (a search that uses a vector index is approximate, and only one by brute force is exact), how many rows there are at least, what the distance is and of which kind (where the call does not give distance_type and an index is used, that of the index counts), which column of the query table is searched with where the call does not give query_column_to_search, that BigQuery accepts the base table (the page limits what a query given as the base may do), that equal calls give equal rows, and that a call succeeds. The limit used is the top_k that the conversion reads in the call; no theorem of Flowtract states this from the text of the statement to the result. A verification needs that a call succeeds for normal execution, so it is established only with an external contract that the project states for VECTOR_SEARCH."
    moreJa := "ここについて、プロジェクトは何も宣言していない。次のことは仮定していない：最も近い行であること（ベクトル索引を使う検索は近似であり、正確なのは総当たりの検索だけである）、行数の下限、distance の値と種類（distance_type を渡さず、索引が使われるときは、索引の種類になる）、query_column_to_search を渡さないときに検索の表のどの列が使われるか、探される表を BigQuery が受け付けること（文書は、探される表として書く問い合わせに制限を設けている）、同じ呼び出しが同じ行を返すこと、呼び出しが成功すること。使う上限は、変換が呼び出しから読み取った top_k の値であり、これを SQL の文から結果まで通して述べた定理は無い。正常実行の証明には、呼び出しが成功することが要るので、検証が成立するのは、プロジェクトが VECTOR_SEARCH の外部契約を述べたときだけである。" }

/-- 意味: 検索の行を 1 つの値（`query_value`）で渡す `VECTOR_SEARCH` について、BigQuery の文書から取った性質について確認すること（`madeAsk` と同じ条件のもとで）。`callee` は契約の名前。 -/
def madeValueAsk (callee : String) : Ask :=
  { en := "The project states no contract for VECTOR_SEARCH, so Flowtract takes two properties of the calls of one shape that give one value (query_value) in place of a query table (" ++ callee ++ ") from the BigQuery documentation (reference page \"Search functions\", VECTOR_SEARCH), and no further one. Every row of its result has one row of the base table (base), with all its columns unchanged, and a FLOAT64 distance, and no other column. The result has at most top_k rows: 10 where the call does not give it; where its value is no constant of 1 or more, no limit is taken. Below, \"the contract\" means these properties and the shape of the call."
    ja := "プロジェクトは VECTOR_SEARCH の契約を述べていないので、検索の表の代わりに 1 つの値（query_value）を渡す、1 つの形の呼び出し（" ++ callee ++ "）について、BigQuery の文書（検索関数のページの VECTOR_SEARCH）から取った 2 つの性質だけを仮定する。結果のどの行も、探される表の 1 行（base）を、すべての列が変わらないまま持ち、FLOAT64 の distance を持つ。ほかの列は無い。結果は、多くても top_k 行である。呼び出しに書いていなければ 10 行とし、値が 1 以上の定数でなければ、上限を仮定しない。以下で「契約」というのは、これらの性質と、呼び出しの形のことである。"
    more := "The project declared nothing here. Not taken: that the rows are the nearest ones (a search that uses a vector index is approximate, and only one by brute force is exact), how many rows there are at least, that a row of the base table comes back once at most, what the distance is and of which kind (where the call does not give distance_type and an index is used, that of the index counts), that BigQuery accepts the base table (the page limits what a query given as the base may do), that equal calls give equal rows, and that a call succeeds. The limit used is the top_k that the conversion reads in the call; no theorem of Flowtract states this from the text of the statement to the result. A verification needs that a call succeeds for normal execution, so it is established only with an external contract that the project states for VECTOR_SEARCH."
    moreJa := "ここについて、プロジェクトは何も宣言していない。次のことは仮定していない：最も近い行であること（ベクトル索引を使う検索は近似であり、正確なのは総当たりの検索だけである）、行数の下限、探される表の同じ行が 2 度返らないこと、distance の値と種類（distance_type を渡さず、索引が使われるときは、索引の種類になる）、探される表を BigQuery が受け付けること（文書は、探される表として書く問い合わせに制限を設けている）、同じ呼び出しが同じ行を返すこと、呼び出しが成功すること。使う上限は、変換が呼び出しから読み取った top_k の値であり、これを SQL の文から結果まで通して述べた定理は無い。正常実行の証明には、呼び出しが成功することが要るので、検証が成立するのは、プロジェクトが VECTOR_SEARCH の外部契約を述べたときだけである。" }

/-- 意味: Flowtract が文書から作った契約 `c` について確認すること。検索の行の渡し方によって、2 つのどちらか。 -/
def shapeAsk (c : ContractDecl) : Ask := if valued c then madeValueAsk c.callee.variant else madeAsk c.callee.variant

/-- 意味: 行ごとの表関数の契約について、加えて確認すること。結果にほかの列が無いこと、列の順序、入力の列の写し、1 行あたりの行数。 -/
def rowwiseAsk (p : Option GoogleSql.Core.Placement) : Ask :=
  { en := "This processing is called for every row of the table on its own. Every row of its result is that row, with all its columns unchanged, and the new columns that the contract lists, with exactly these names, upper and lower case included, and no other column, " ++
      (match p with
        | some .before => "the new ones before the columns of the table"
        | some .after => "the new ones after the columns of the table"
        | none => "in an order that the contract leaves open (Flowtract accepts only statements that read these columns by their names)") ++
      ". It gives as many rows for one row of the table as the contract states."
    ja := "この処理は、表の行ごとに別々に呼ばれる。結果のどの行も、すべての列が変わらないその行と、契約が挙げた新しい列とからなり、新しい列の名前は、大文字と小文字の別も含めて、挙げたとおりである。ほかの列は無い。" ++
      (match p with
        | some .before => "新しい列は、表の列の前に来る。"
        | some .after => "新しい列は、表の列の後に来る。"
        | none => "新しい列と表の列の順序は、契約が述べていない（Flowtract は、これらの列を名前で読む文だけを受け付ける）。") ++
      "表の 1 行に返る行の数は、契約が述べるとおりである。"
    more := "The documentation of BigQuery states no order of the columns, and one result row per input row for ML.PREDICT only. A column that the function returns and the contract does not list can change a result although the SQL never names it, for example under PIVOT or SELECT *, or where a name would otherwise mean a column of an outer query. So the contract has to list every column that the function returns."
    moreJa := "BigQuery の文書は、列の順序を述べておらず、入力の 1 行に 1 行が返ると述べているのは ML.PREDICT についてだけである。関数が返すのに契約に無い列は、SQL がその名前を書いていなくても、結果を変えうる。PIVOT や SELECT * の下にあるときや、その列が無ければ外側の問い合わせの列を指す名前があるときである。そのため、関数が返すすべての列を契約に挙げる必要がある。" }

/-- 意味: 表全体を渡す表関数と、表を受け取らない表関数の契約について、加えて確認すること。結果の列の名前と順序。`SELECT *` は、宣言した列をその順序で読むものとして変換する。 -/
def resultColumnsAsk : Ask :=
  { en := "Its result has exactly the columns that the contract lists, with exactly these names, upper and lower case included, and in this order. A SELECT * reads them so."
    ja := "その結果の列は、契約が挙げた列とちょうど同じで、名前（大文字と小文字の別も含む）も順序も挙げたとおりである。SELECT * は、列をそのように読む。" }

/-- 意味: 結果に STRING がある契約について、加えて確認すること。結果の文字列に照合順序が無いこと。 -/
def collationAsk : Ask :=
  { en := "No text in its results has a collation: neither a value or a column of type STRING, nor a field of a STRUCT or an element of an array at any depth."
    ja := "その結果の文字列は、どれも照合順序（collation）を持たない。STRING の値や列も、どの深さの STRUCT の項目や配列の要素も、そうである。"
    more := "A contract has no place to state a collation, and the model compares texts by their characters. With the collation und:ci, a condition s = 'a' also keeps 'A'."
    moreJa := "契約には照合順序を書く場所が無く、モデルは文字列を文字のとおりに比べる。照合順序が und:ci なら、条件 s = 'a' は 'A' も残す。" }

/-- 意味: 同じ引数に同じ結果を約束する契約（`same`）について、加えて確認すること。`run` は、約束が、1 つの文の中だけでなく、1 回の実行の全体についてのものか。`names` は、約束が
結果を決める列を選んでいる（`Same.columns`）なら、その名前。 -/
def sameAsk (run : Bool) (names : Option String) : Ask :=
  { en := "The contract promises equal results " ++
      (match names with
        | none => "for equal arguments"
        | some ns => "when the constant arguments and these columns are equal, whatever the other columns hold (# and a number is a position, counted from 0): [" ++ ns ++ "],") ++
      (if run then " in a whole run (same). So the processing makes no random choice, does not depend on the current time or on the default time zone (@@time_zone), and reads no table, model or service that changes during the run, also none that the pipeline itself writes, except what the SQL hands over to it."
        else " within one statement (same). So the processing makes no random choice, and it reads nothing that changes while the statement runs, except what the SQL hands over to it.") ++
      " The rows of a group, or of a table that the SQL hands over, count as equal in whatever order they come; those of a window only in the same order."
    ja := "契約は、" ++ (match names with
        | none => "同じ引数に"
        | some ns => "定数の引数と、次の列が同じなら、ほかの列が何であっても（# と数は、0 から数えた位置）：[" ++ ns ++ "]、") ++
      (if run then "同じ結果を返すと、1 回の実行の全体について約束している（same）。したがって、この処理は、偶然で決まる値を使わず、現在の時刻にも既定のタイムゾーン（@@time_zone）にも依らず、SQL が渡すもののほかには、実行の間に変わるテーブル、モデル、サービスを読まない。パイプライン自身が書くテーブルも読まない。"
        else "同じ結果を返すと、1 つの文の中について約束している（same）。したがって、この処理は、偶然で決まる値を使わず、SQL が渡すもののほかには、文の実行の間に変わるものを読まない。") ++
      "グループの行と、SQL が渡す表の行は、どの順序で来ても同じとみなす。ウィンドウの行は、順序も同じときだけ、同じとみなす。"
    more := "The proofs may use this wherever a call is evaluated again, for example at two references to a WITH name or to a view."
    moreJa := "証明は、呼び出しがもう一度計算される所（WITH の名前やビューを 2 回参照する所など）で、この約束を使うことができる。" }

/-- 意味: `GoogleSql.Tree.onceRule` の日本語。 -/
def onceRuleJa : String :=
  "FROM の項目、MERGE の元の表、SELECT の一覧の別名のどれかで、1 つの行について一度計算した値は、文のどこで読んでも同じである。NULLIF、CASE、IN、BETWEEN が 2 回以上使う値も、1 つである。WITH の名前やビューを参照する所は、それぞれ別に計算するので、値は違いうる。そのような関数を呼ぶ項目を結合すると、相手の行ごとに計算し直すので、値は行ごとに違いうる。ただし、1 回だけ計算することを、このノードの別の前提が述べているときを除く。"

/-- 意味: `GoogleSql.Tree.onceGround` の日本語。 -/
def onceGroundJa : String := "一度計算した値が同じであることを、このとおりに述べる BigQuery の文書は無い。RAND と GENERATE_UUID について、有限回の実行で見た。"

/-- 意味: 同じ引数に同じ結果を約束せず、効果も述べない契約について、加えて確認すること。効果を述べる契約の結果は、テーブルか変数に残り、計算し直されない。 -/
def onceAsk : Ask :=
  { en := "The contract does not promise equal results for equal arguments, so every evaluation can give another result. " ++ GoogleSql.Tree.onceRule
    ja := "契約は、同じ引数に同じ結果を返すとは約束していないので、計算のたびに違う結果になりうる。" ++ onceRuleJa
    more := GoogleSql.Tree.onceGround
    moreJa := onceGroundJa }

/-- 意味: 契約 `c` の、結果を決める列 `is` の名前。名前が無ければ、位置（0 から）。2 つ以上の表を渡す形では、位置 0 は表の番号である。 -/
def ContractDecl.columnNames (c : ContractDecl) (is : List Nat) : String :=
  ", ".intercalate (is.map fun i =>
    ((match c.form, i with
      | .tables .., 0 => none
      | .tables .., i + 1 => c.inputs[i]?
      | _, i => c.inputs[i]?).getD ("#" ++ toString i)))

/-- 意味: 対象が、実行の後に読むビューであるときに、契約について加えて確認すること。`run` は、契約が、1 回の実行の全体で、同じ引数に同じ結果を約束しているか。 -/
def readingAsk (run : Bool) : Ask :=
  { en := "The target is a view that is read after the run, and the calls of that reading behave so, too."
    ja := "対象は、実行の後に読むビューであり、それを読むときの呼び出しも、同じように振る舞う。"
    more := if run then "The contract promises equal results for equal arguments in a whole run. The goals use this promise within the run and within that reading, not between them: the view may show another result than the one a table of the run holds." else ""
    moreJa := if run then "契約は、1 回の実行の全体で、同じ引数に同じ結果を返すと約束している。証明目標は、この約束を、実行の中と、読むときの中とで別々に使い、両者の間では使わない。ビューが、実行の作ったテーブルにある結果と違う結果を示すこともありうる。" else "" }

/-- 意味: 契約の相手が、引数の型を宣言した関数であること。解析器が初めから持つ関数では、解析器の持つ宣言で決まる。スクリプトの
作る一時的な JavaScript の関数では、書かれている宣言の型を、変換が契約と比べる（`Tree.Decls.codeCall`）。作る文を述べる契約では、その文の書いた型と比べる（`WrittenTypes.Agrees`）。表を受け取る形の列は、変換されない。 -/
def ContractDecl.takesTyped (c : ContractDecl) : Bool :=
  c.form.inExpression && !c.form.input.isEmpty && c.knows.isNone && !isOwn c.callee.fn && !isTempFunction c.callee.fn && (definitionOf? c.callee.variant).isNone

/-- 意味: 式の中で呼ぶ関数の契約について、加えて確認すること。引数の型 `types` が、関数の宣言した型か、渡される型そのものであること。宣言した型なら、型の違う値は、変換してから渡される。 -/
def typesAsk (types : String) : Ask :=
  { en := "For each argument, the function declares exactly this type, or, where the parameter is of ANY TYPE, every call in the SQL to which Flowtract applies this contract, also one that passes a value of another type, has to pass exactly this type, the names of the fields of a STRUCT included: [" ++ types ++ "]."
    ja := "引数のそれぞれについて、関数がちょうどこの型を宣言している。ANY TYPE の引数なら、SQL の中の、Flowtract がこの契約を使うどの呼び出しも（別の型の値を渡しているものも含めて）、ちょうどこの型の値を渡していなければならない（STRUCT の項目の名前も含む）：[" ++ types ++ "]。"
    more := "Where the SQL passes a value of another type, for example an INT64 for a FLOAT64, the model hands over the converted value, as BigQuery does for a declared type. A parameter of ANY TYPE gets the value as the SQL passes it, and the function can answer otherwise. If this is the only contract for the function, a CAST around the argument makes sure of the type."
    moreJa := "SQL が別の型の値を渡す所では（例えば FLOAT64 に INT64）、モデルは、変換した値を渡す。宣言した型についての BigQuery と同じである。ANY TYPE の引数は、SQL が渡したままの値を受け取るので、関数は違う結果を返しうる。関数の契約がこの 1 つだけなら、引数を CAST で囲めば、型は確かになる。" }

/-- 意味: 契約の定数の引数を書いたもの。名前があれば `名前 => 型`、無ければ型。契約が値も述べていれば、型の後に、その値を続ける。例: `top_k => INT64 = 5`、
`STRUCT<flatten_json_output BOOL> (flatten_json_output = TRUE)`。 -/
def ContractDecl.constantTexts (c : ContractDecl) : String :=
  ", ".intercalate (c.consts.zipIdx.map fun (t, i) => (match c.options.getD i "" with | "" => "" | n => n ++ " => ") ++ t.text ++
    String.join ((c.fixed.filter (·.arg = i)).map fun x =>
      if x.field = "" then " = " ++ x.value.show else " (" ++ x.field ++ " = " ++ x.value.show ++ ")"))

/-- 意味: 引数の値を表の 1 行として受け取る契約の、引数の名前と型の並び。例: `n INT64, since DATE` -/
def ContractDecl.parameterTexts (c : ContractDecl) : String := ", ".intercalate ((GoogleSql.Tree.rowColumns c.contract).map fun x => x.1 ++ " " ++ x.2.text)

/-- 意味: 定数の引数のある表関数の契約について、加えて確認すること。契約 `constants` は、定数の型と、書いてある値のほかは決めないこと。 -/
def constantsAsk (constants : String) : Ask :=
  { en := "The contract fixes the types of the constant arguments, and a value only where one is written after the type: [" ++ constants ++ "]. What it says has to hold for all the values that the SQL gives where no value is written: with another value, the function can return other rows, columns or types."
    ja := "契約が決めているのは、定数の引数の型と、型の後に書いてある値だけである：[" ++ constants ++ "]。値を書いていない引数については、契約が述べることは、SQL が書いた値について成り立たなければならない。値が違えば、関数の返す行、列、型は違いうる。" }

/-- Observed once (2026-12-28): a table function that returns its parameter in two columns, called with `RAND()`, had one value in all its rows. The documentation does not say so.

意味: 引数の値を表の 1 行として受け取る表関数の契約について、加えて確認すること。計算するたびに値が変わりうる引数も、1 回の呼び出しの中では 1 つの値であること。 -/
def rowValueAsk : Ask :=
  { en := "Where an argument can have another value each time it is computed (RAND(), a subquery with ANY_VALUE or LIMIT without an order), one call of the function uses one value of it, wherever and for however many rows its body reads the parameter. Arguments whose value is settled, such as constants and variables, need no check."
    ja := "計算するたびに値が変わりうる引数（RAND()、ANY_VALUE や順序の無い LIMIT のある副問い合わせ）でも、関数の 1 回の呼び出しは、本体が引数をどこで、何行について読んでも、1 つの値を使う。定数や変数のように値が決まっている引数では、確認は要らない。"
    more := "The model computes the arguments once per call and hands them over as one row. The documentation of BigQuery does not say this. To need no check, put the value into a variable of the script first and pass the variable."
    moreJa := "モデルは、引数を呼び出しごとに 1 回計算し、1 行として渡す。BigQuery の文書は、このことを述べていない。確認を要らなくするには、値を先にスクリプトの変数に入れ、その変数を渡す。" }

/-- 意味: ファイルを読み込む JavaScript の関数の契約について、加えて確認すること。 -/
def libraryAsk : Ask :=
  { en := "The function loads files (OPTIONS (library = …)), of which only the addresses are known. In every run each address holds the file the contract was written for: whoever can write there can change what the function does, and neither the SQL nor the contract changes then."
    ja := "この関数はファイルを読み込む（OPTIONS (library = …)）。分かっているのは、その場所だけである。どの実行でも、それぞれの場所に、契約を書いたときと同じ内容のファイルがある。そこに書き込める人は、関数のすることを変えられ、そのとき SQL も契約も変わらない。" }

/-- 意味: 契約の相手が、ファイルを読み込む JavaScript の一時的な関数であること。 -/
def ContractDecl.loads (c : ContractDecl) : Bool := isTempFunction c.callee.fn && "library ".toList.isPrefixOf c.callee.variant.toList

/-- 意味: 関数や手続きの名前だけに結び付く契約について、加えて確認すること。 -/
def namedAsk : Ask :=
  { en := "The contract is tied to the name of the function or procedure only: it does not state the statement that makes it, and Flowtract sees no statement in the project that makes it. When the definition changes, the contract stays in use. Confirm after every change of the definition that it still does what the contract says. If it is a function, confirm also that it, and every function it calls, reads no table or view that this pipeline writes: no external contract may be stated about data that the pipeline makes itself."
    ja := "この契約は、関数か手続きの名前だけに結び付く。それを作る文を述べておらず、それを作る文は、プロジェクトに見つからない。定義が変わっても、契約は使われ続ける。定義を変えるたびに、契約のとおりであることを確認する。関数であれば、その関数も、それが呼ぶどの関数も、このパイプラインが書くテーブルやビューを読まないことも確認する。パイプラインが自分で作るデータについて、契約を述べることはできないためである。" }

/-- 意味: 関数を作る文を述べる契約について、加えて確認すること。文が同じままでも、関数のすることは変わりうる。 -/
def definedAsk : Ask :=
  { en := "The contract states the statement that makes the function, and a contract with another statement is refused. The function can still change while that statement stays the same: through the functions its body calls, the content of the tables it reads, the files it loads (OPTIONS (library = …)), and the code behind a connection (a remote function). Confirm that it does what the contract says with what these hold in every run."
    ja := "契約は、関数を作る文を述べており、文の違う契約は断られる。それでも、文が同じまま、関数のすることは変わりうる。本体が呼ぶ関数、読むテーブルの内容、読み込むファイル（OPTIONS (library = …)）、接続の先のコード（リモート関数）が変わるときである。どの実行でも、それらがそのときに持つものについて、関数が契約のとおりであることを確認する。" }

/-- 意味: 契約 `c` が述べる、関数を作る文が、型を書いていないところと、契約の述べる型（`WrittenTypes.open`）。文を述べていないか、文が型をすべて書いていれば、空。 -/
def ContractDecl.openTypes (c : ContractDecl) : List String :=
  (((definitionOf? c.callee.variant).bind signature?).map (·.open c)).getD []

/-- 意味: 関数を作る文が型を書いていないところ `places` について、加えて確認すること。ほかの型は、変換が文と比べた。 -/
def openTypesAsk (places : String) : Ask :=
  { en := "The statement does not write every type, and Flowtract cannot compare what it leaves out. The function has these types there: [" ++ places ++ "]. For a parameter of ANY TYPE, every call in the SQL to which Flowtract applies this contract passes exactly this type, the names of the fields of a STRUCT included, and no value that would have to be converted; for a result, the function gives exactly this type, or exactly these columns with their names and order."
    ja := "文は、型のすべてを書いてはおらず、書いていないところを Flowtract は比べられない。関数の型は、そこでは次のとおりである：[" ++ places ++ "]。ANY TYPE の引数には、SQL の中の、Flowtract がこの契約を使うどの呼び出しも、ちょうどこの型の値（STRUCT の項目の名前も含む）を渡し、変換の要る値を渡さない。結果については、関数が、ちょうどこの型か、ちょうどこの名前と順序の列を返す。" }

/-- 意味: 契約の書く名前に、プロジェクトの無いものがあるとき、加えて確認すること。 -/
def projectAsk : Ask :=
  { en := "The contract writes a name without a project. It is about the function, model or procedure of that name in the project that runs the statements, which no artifact states. Confirm which one that is, or write the name with its project in the contract and in the SQL."
    ja := "契約は、プロジェクトの無い名前を書いている。契約が述べるのは、文を実行するプロジェクトにある、その名前の関数、モデル、手続きである。どのプロジェクトで実行するかは、成果物からは分からない。それがどれであるかを確認するか、契約と SQL の両方に、プロジェクトを含む名前を書く。" }

/-- 意味: 契約の書く名前に、データセットから始まり、プロジェクトの無いものがあること。 -/
def ContractDecl.shortNamed (c : ContractDecl) : Bool :=
  (c.callee.fn :: c.callee.model.toList).any (fun n => (routine? n).any (·.1.length == 1)) || c.procedure?.any fun n => (GoogleSql.routineParts n).length == 2

/-- 意味: 契約の相手が、データセットの中の関数、表関数、手続きであり、関数を作る文を `variant` に述べていないこと。BigQuery の関数とモデルは入らない。 -/
def ContractDecl.byName (c : ContractDecl) : Bool := (definitionOf? c.callee.variant).isNone && ((routine? c.callee.fn).isSome || c.procedure?.isSome)

/-- 意味: 契約の相手が、値を定めきっていない組み込み関数であるときに、加えて確認すること。`types` は、契約の引数の型の並び。 -/
def knownAsk (types : String) : Ask :=
  { en := "This is a built-in function of which Flowtract itself knows some facts, not the value for every argument. These facts hold in every goal, and the contract adds to them for arguments of exactly these types: [" ++ types ++ "]. Confirm that the function of BigQuery gives only what the contract allows, and fails only where the contract allows a failure, for every argument the SQL can pass, also where the SQL calls it with SAFE."
    ja := "これは、Flowtract 自身が、いくつかの性質だけを知っていて、どの引数での値も知っているわけではない組み込み関数である。その性質は、どの証明目標でも成り立つ。契約は、ちょうど次の型の引数について、それに加えて約束する：[" ++ types ++ "]。SQL の渡しうるどの引数でも、BigQuery の関数が、契約の許す結果だけを返し、契約が失敗を許す所でだけ失敗することを確認する。SAFE. を付けて呼ぶ所も含む。" }

/-- 意味: `SAFE.` を付けた呼び出しのために作った契約について、加えて確認すること。 -/
def guardedAsk : Ask :=
  { en := "This is about the calls written with SAFE. Flowtract made it from the contract of the function: where the contract permits a failure, the result may be NULL, and otherwise it is what the contract permits; the call never fails. Confirm that the failures of the function which the contract permits are errors that a value of the arguments causes: SAFE. turns these into NULL, and not an internal error or a failure of the system."
    ja := "これは、SAFE. を付けて書いた呼び出しについての前提である。Flowtract が、関数の契約から作った。契約が失敗を許す引数では、結果が NULL でもよく、そのほかは、契約が許す結果である。呼び出しは失敗しない。契約が許す関数の失敗が、引数の値によるエラーであることを確認する。SAFE. が NULL に替えるのはこのエラーであり、内部エラーやシステムの障害ではない。" }

/-- 意味: 契約 1 つについて、外部で確認すること。`reader` は、対象が、実行の後に読むビューであるときの、その名前。 -/
def contractAsks (constant : String) (reader : Option String) (c : ContractDecl) : List Ask :=
  (if c.made then shapeAsk c else
    contractAsk (c.callee.fn ++ (match c.callee.model with | some m => " with the model " ++ m | none => "") ++
      (if c.callee.variant = "" then "" else " (" ++ c.callee.variant ++ ")")) (toString c.index) constant) ::
    ((if c.takesTyped then [typesAsk (", ".intercalate (c.form.input.map (·.text)))] else if takesRow c then [typesAsk c.parameterTexts, rowValueAsk] else []) ++ (if c.consts = [] then [] else [constantsAsk c.constantTexts]) ++
      (match c.form, c.placement with | .rowwise .., p => [rowwiseAsk p] | _, _ => []) ++
      (if c.form.whole?.isSome && c.effect.isNone then [resultColumnsAsk] else []) ++
      (if c.form.output.any (·.hasText) then [collationAsk] else []) ++
      (match c.same with | some s => [sameAsk (s.scope != .statement) (s.columns.map c.columnNames)] | none => if c.knows.isSome then [knownAsk (", ".intercalate (c.form.input.map (·.text)))] else if c.effect.isNone then [onceAsk] else []) ++ (if c.guarded then [guardedAsk] else []) ++ (if c.byName then [namedAsk] else []) ++ (if (definitionOf? c.callee.variant).isSome then [definedAsk] else []) ++ (if c.openTypes = [] then [] else [openTypesAsk ("; ".intercalate c.openTypes)]) ++ (if c.shortNamed then [projectAsk] else []) ++ (if c.loads then [libraryAsk] else []) ++
      if reader.isNone then [] else [readingAsk (c.same.any (·.scope == .run))])

/-- 題名: 契約についての前提は、式の中で呼ぶ関数か、引数の値を表の 1 行として受け取る表関数なら宣言した引数の型を、後者では引数が 1 回の呼び出しの中で 1 つの値であることも、定数の引数があれば契約が決めている型と値を、結果に文字列があれば照合順序が無いことを、表関数で効果を述べないものなら、結果の列が契約の挙げたものだけであることを、同じ結果を約束していればその約束が求めることを、約束も効果も無ければ 1 つの行の値の扱いを、名前だけに結び付くなら、そのことを、ファイルを読み込む関数なら、その内容が変わらないことを、SAFE. を付けた呼び出しのために作った契約なら、NULL に替わる失敗が何であるかを、文書から作った契約なら、そのことと、仮定していないことを述べる

変数:
* `h` — 契約の一覧の定数。例: Shop.contracts
* `r` — 対象が、実行の後に読むビューであるときの、その名前
* `c` — 契約 1 件
* `t` — 結果の列の型
* `s` — 同じ引数に同じ結果を返すという約束
* `i`、`o` — 行ごとの表関数の、入力の列の型と、結果の新しい列 -/
theorem contractAsks_told (h : String) (r : Option String) (c : ContractDecl) :
    (c.takesTyped = true → typesAsk (", ".intercalate (c.form.input.map (·.text))) ∈ contractAsks h r c) ∧
    (c.takesTyped = false → takesRow c = true → typesAsk c.parameterTexts ∈ contractAsks h r c ∧ rowValueAsk ∈ contractAsks h r c) ∧
    ((∃ t ∈ c.form.output, t.hasText = true) → collationAsk ∈ contractAsks h r c) ∧
    (c.form.whole?.isSome = true → c.effect = none → resultColumnsAsk ∈ contractAsks h r c) ∧
    (∀ s, c.same = some s → sameAsk (s.scope != .statement) (s.columns.map c.columnNames) ∈ contractAsks h r c) ∧
    (c.same = none → c.effect = none → c.knows = none → onceAsk ∈ contractAsks h r c) ∧
    (c.same = none → c.knows.isSome = true → knownAsk (", ".intercalate (c.form.input.map (·.text))) ∈ contractAsks h r c) ∧
    (∀ i o, c.form = .rowwise i o → rowwiseAsk c.placement ∈ contractAsks h r c) ∧
    (c.consts ≠ [] → constantsAsk c.constantTexts ∈ contractAsks h r c) ∧
    (c.byName = true → namedAsk ∈ contractAsks h r c) ∧
    ((definitionOf? c.callee.variant).isSome = true → definedAsk ∈ contractAsks h r c) ∧
    (c.openTypes ≠ [] → openTypesAsk ("; ".intercalate c.openTypes) ∈ contractAsks h r c) ∧
    (c.loads = true → libraryAsk ∈ contractAsks h r c) ∧
    (c.guarded = true → guardedAsk ∈ contractAsks h r c) ∧
    (c.made = true → shapeAsk c ∈ contractAsks h r c) := by
  refine ⟨fun ht => ?_, fun ht hr => by simp [contractAsks, ht, hr], fun hc => ?_, fun hw he => ?_, fun s hs => ?_, fun hs he hk => ?_, fun hs hk => by simp [contractAsks, hs, hk], fun i o hf => ?_, fun hc => ?_, fun hn => by simp [contractAsks, hn], fun hd => by simp [contractAsks, hd], fun ho => by simp [contractAsks, ho], fun hl => by simp [contractAsks, hl], fun hg => by simp [contractAsks, hg], fun hm => by simp [contractAsks, hm]⟩
  · simp [contractAsks, ht]
  · have hc := List.any_eq_true.2 hc
    simp [contractAsks, hc]
  · simp [contractAsks, hw, he]
  · simp [contractAsks, hs]
  · simp [contractAsks, hs, he, hk]
  · simp [contractAsks, hf]
  · simp [contractAsks, hc]

/-- 意味: 契約 1 つについての、外部で確認する前提の文。 -/
def contractStatement (constant : String) (reader : Option String) (c : ContractDecl) : String := Ask.full (contractAsks constant reader c)

/-! ## The processing of a node -/

/-- 意味: 文を実行する条件を書いたもの。条件の変数を持つテーブルと、文の直前の、書くテーブルの内容の名前。 -/
def gateSyn : Option GoogleSql.Core.Gate → Syn
  | none => .absent
  | some g => .some (.tuple [("runsOnlyIfTrue", .str g.flag), ("otherwiseKeeps", optSyn .str g.before)])

/-- 意味: 順に実行する文の並びを書いたもの。文ごとに、結果の名前、問い合わせ、列の型と、あれば、文を実行する条件。 -/
def segmentSyn (s : Segment) : Syn :=
  .list (s.map fun x => .line (.tuple [("name", .str x.1), ("query", relSyn x.2.rel), ("types", .list (x.2.cols.map typeSyn)), ("condition", gateSyn x.2.gate)]))

/-- 意味: スクリプトの後に読めるテーブルを書いたもの。テーブルの名前、最後の内容の名前、列の型。 -/
def outputSyn (o : GoogleSql.Core.Output) : Syn :=
  .tuple [("table", .str o.table), ("version", .str o.version), ("types", .list (o.cols.map typeSyn))]

/-- 意味: 実行の前の状態に応じた処理を書いたもの。 -/
def updateSyn (u : GoogleSql.Core.Update) : Syn :=
  .tuple [("types", .list (u.cols.map typeSyn)), ("create", segmentSyn u.create), ("update", segmentSyn u.update),
    ("refresh", match u.refresh with | some r => .some (segmentSyn r) | none => .none)]

/-- 意味: ノードの処理を、形式モデルの式として書いたもの。 -/
def stageSyn : Stage → Syn
  | .table q cols => .node "table" [("query", .line (relSyn q)), ("types", .line (.list (cols.map typeSyn)))]
  | .reading q cols => .node "reading" [("query", .line (relSyn q)), ("types", .line (.list (cols.map typeSyn)))]
  | .result q d => .node "result" [("query", .line (relSyn q)), ("rows", .line (.tuple [("types", .list (d.types.map typeSyn)), ("asRead", .bool d.asRead), ("condition", gateSyn d.gate)]))]
  | .view q cols => .node "view" [("query", .line (relSyn q)), ("types", .line (.list (cols.map typeSyn)))]
  | .cached q cols => .node "cached" [("query", .line (relSyn q)), ("types", .line (.list (cols.map typeSyn)))]
  | .script s outs => .node "script" [("statements", segmentSyn s), ("outputs", .line (.list (outs.map outputSyn)))]
  | .update u => .node "update" [("cases", .line (updateSyn u))]

/-- 意味: 答えの中での、ノードの処理の項目。1 つの問い合わせは `query`（行を、値を変えずに読む問い合わせへ渡すなら、`rowsAsRead` も）、文の並びは `statements`、その後に残るテーブルと最後の版は `outputs`、
実行の前の状態に応じた処理は `cases` に書く。 -/
def stageFields : Stage → List (String × Json)
  | .table q _ | .view q _ | .cached q _ => [("query", (relSyn q).json)]
  | .reading q _ => [("query", (relSyn q).json), ("rowsAsRead", .bool true)]
  | .result q d => [("query", (relSyn q).json), ("rowsAsRead", .bool d.asRead), ("condition", (gateSyn d.gate).json)]
  | .script s outs => [("statements", (segmentSyn s).json), ("outputs", .arr (outs.map fun o => (outputSyn o).json))]
  | .update u => [("cases", (updateSyn u).json)]

/-! ## The conditions of a script, in words -/

/-- 意味: スクリプトの、文を実行するかどうかを決める条件 1 つを、人に分かる言葉で指すもの。`number` は、IF と CASE の条件のうち、文を実行するかどうかを決めるものを、
書かれた順に 1 から数えた番号（CASE の WHEN と ELSEIF も、1 つずつ数える）。繰り返しと手続きの中の条件は、回ごと、呼び出しごとに新しい番号になる。作成と更新でスクリプトが
分かれるノードでは、それぞれを 1 から数える。`other` なら、その条件が成り立たないときの側（ELSE）。 -/
structure ScriptCondition where
  number : Nat
  other : Bool
  deriving DecidableEq

/-- 意味: 条件の値を持つテーブル `flag` が、スクリプトのどの条件のものか。条件のテーブルの名前でなければ「なし」。 -/
def scriptCondition? (flag : String) : Option ScriptCondition :=
  ((String.ofList (flag.toList.reverse.takeWhile Char.isDigit).reverse).toNat?.filter fun k => flag.endsWith (":" ++ GoogleSql.Tree.openName k)).map
    fun k => ⟨k / 2 + 1, k % 2 == 1⟩

/-- 意味: 条件のテーブル `flag` を、報告と作業パッケージで指す言葉。 -/
def conditionName (flag : String) : String :=
  match scriptCondition? flag with
  | some c => (if c.other then "the ELSE side of condition " else "condition ") ++ toString c.number ++ " of the script"
  | none => "a condition of the script"

/-- 意味: 文の並び `s` の、文を実行する条件。 -/
def segmentGates (s : Segment) : List GoogleSql.Core.Gate := s.filterMap (·.2.gate)

/-- 意味: ノードの文を実行する条件のテーブル。同じものは 1 つにする。 -/
def stageConditions : Stage → List String
  | .result _ d => d.gate.toList.map (·.flag)
  | .view .. | .cached .. => []
  | .script s _ => ((segmentGates s).map (·.flag)).eraseDups
  | .update u => ((segmentGates u.every).map (·.flag)).eraseDups

/-- 意味: 条件の番号の数え方と、条件が成り立たないときの文の扱いについての説明。 -/
def conditionsText : String :=
  "The conditions of a script that are numbered are those of IF, ELSEIF and WHEN that decide whether a statement is run, counted from 1 in the order of the text. A condition inside a loop or a procedure gets a new number in every round and in every call. Where a table has one script for its creation and one for its update, each is counted by itself. A statement is run if its condition is TRUE. If it is FALSE or NULL, or if an enclosing branch is not taken, the statement is not run: nothing of it is computed, it cannot fail, and the table it writes keeps its content."

/-- 意味: ノード `n` の条件を、名前ごとに言葉で述べた行。 -/
def conditionLines (n : String × Stage) : List String :=
  (stageConditions n.2).map fun f => "`" ++ f ++ "` holds whether the statements under " ++ conditionName f ++ " of " ++ n.1 ++ " are run"

/-! ## JSON -/

/-- 意味: 答えの中での、ノードの条件の項目。条件の付いた文が無ければ、項目も無い。 -/
def conditionFields (x : Stage) : List (String × Json) :=
  match stageConditions x with
  | [] => []
  | fs => [("conditions", .arr (fs.map fun f => .obj [("table", .str f), ("text", .str (conditionName f))])), ("conditionsText", .str conditionsText)]

def nodeJson (n : CoreNode) : Json :=
  .obj <| [("name", .str n.name), ("kind", .str n.kind), ("definitionDigest", .str n.definitionDigest),
    ("columns", .arr (n.columns.map fun c => .obj [("name", .str c.1), ("type", .str c.2.text)])),
    ("dependencies", strs n.dependencies), ("reads", strs n.reads), ("unread", strs n.unread), ("calls", .arr (n.calls.map fun c => (calleeSyn c).json))] ++ stageFields n.stage ++ conditionFields n.stage

/-- The columns of a declared table: those of the model with their positions, and those left out. -/
def sourceJson (t : Schema.Table) : Json :=
  .obj [("table", .str t.table), ("columns", .arr (t.columns.map Schema.Column.toJson)),
    ("model", .arr ((modelColumns t).zipIdx.map fun x =>
      .obj [("position", nat x.2), ("name", .str x.1.1.name), ("type", .str x.1.2.text), ("mode", .str x.1.1.mode.name)])),
    ("dropped", .arr ((leftOut t).map fun c =>
      .obj [("name", .str c.name), ("type", .str c.type.name), ("reason", .str (droppedReason c))]))]

/-- 意味: 入力の読み取りの名前と、それが指す文の JSON。 -/
def readingJson (x : InputNames) : Json :=
  .obj [("table", .str x.table), ("text", .str x.sentence),
    ("names", .arr (x.standsFor.map fun y => .obj [("name", .str y.1), ("statement", .str y.2)]))]

def Delivered.message (d : Delivered) : String := deliveredMessage d.target d.nodes.length d.inputs.length (d.contracts.filter fun c => !c.made).length (d.contracts.filter (·.made)).length

/-- 意味: 契約の定数の名前。無ければ空。 -/
def Delivered.contractsConstant (d : Delivered) : String := d.constants.contracts.getD ""

/-- 意味: 成功した変換の答え（`flowtract-translate-output/3`）。項目は決まった順に書く。 -/
def Delivered.toJson (d : Delivered) : Json :=
  .obj [("schema", .str outputFormat),
    ("outcome", .str "delivered"),
    ("exit", nat 0),
    ("message", .str d.message),
    ("verification", .str verificationState),
    ("framework", .str d.framework),
    ("target", .str d.target),
    ("order", strs (d.nodes.map (·.name))),
    ("nodes", .arr (d.nodes.map nodeJson)),
    ("sources", .arr (d.inputs.map sourceJson)),
    ("states", .arr (d.states.map sourceJson)),
    ("contracts", .arr (d.contracts.map (·.toJson))),
    ("unusedContracts", .arr ((d.unusedContracts.filter d.unusedShown).map (·.toJson))),
    ("generatedPremises", .arr <| (d.premises.map fun p =>
      .obj [("kind", .str (sizeName p.1)), ("nodes", strs p.2), ("text", .str (sizeStatement p.1))]) ++
      if d.clockNodes.isEmpty then [] else [.obj [("kind", .str "currentTime"), ("nodes", strs d.clockNodes), ("text", .str clockStatement)]]),
    ("readings", .arr ((d.readings.filter (·.apart)).map readingJson)),
    ("ordering", .arr (d.ordering.map fun o => .obj [("node", .str o.node), ("assertion", .str o.assertion)])),
    ("identity", .obj
      [("analyzer", .obj
        [("moduleSha256", .str d.bundle.moduleSha256),
         ("descriptorSha256", .str d.bundle.descriptorSha256),
         ("abiVersion", nat d.bundle.abiVersion),
         ("identity", .str d.bundle.identity),
         ("runtime", runtimeJson d.bundle.runtime),
         ("settings", settingsJson d.settings)]),
       ("schemasSha256", .str d.constants.schemasSha256),
       ("contractsSha256", (d.constants.contractsSha256.map .str).getD .null),
       ("artifacts", .arr (d.artifacts.map fun a =>
         .obj [("option", .str a.1), ("name", .str a.2.1), ("sha256", .str a.2.2)])),
       ("requests", .arr (d.exchanges.map fun x =>
         .obj [("id", .str x.id), ("entry", .str x.entry), ("requestSha256", .str x.requestSha256),
           ("responseSha256", .str x.responseSha256)]))]),
    ("outsidePremises", .arr
      (d.readingPremises.map (fun p => .obj ([("kind", .str "statement"), ("text", .str p)] ++ nodesMember (d.concerning p))) ++
        d.statementPremises.map (fun p => .obj [("kind", .str "statementSuccess"), ("table", .str p.1), ("text", .str p.2)]) ++
        [.obj [("kind", .str "sqlValidity"), ("text", .str sqlValidityStatement)]] ++
        d.inputs.map (fun s =>
          .obj [("kind", .str "inputSchema"), ("table", .str s.table),
            ("columns", .arr (s.columns.map Schema.Column.toJson)),
            ("text", .str (inputSchemaStatement s))]) ++
        d.states.map (fun s =>
          .obj [("kind", .str "stateSchema"), ("table", .str s.table),
            ("columns", .arr (s.columns.map Schema.Column.toJson)),
            ("text", .str (stateSchemaStatement s))]) ++
        d.contracts.map fun c =>
          .obj [("kind", .str "contract"), ("callee", (calleeSyn c.callee).json), ("text", .str (contractStatement d.contractsConstant d.reader c))])),
    ("trustBoundary", strs trustStatements),
    ("warnings", .arr (d.warnings.map warningJson)),
    ("notAnalysed", .arr (d.notAnalysed.map fun f =>
      .obj [("node", .str f.1), ("feature", .str f.2.1), ("declared", .str f.2.2)]))]

/-! ## Lean source -/

/-- A text inside a Lean comment: the comment delimiters cannot occur in it. -/
def commentSafe (s : String) : String :=
  (s.replace "-/" "- /").replace "/-" "/ -"

/-- A list of a definition, one element per line. -/
def leanLines (xs : List String) : String := "[" ++ (if xs.isEmpty then "" else "\n  " ++ ",\n  ".intercalate xs) ++ " ]\n\n"

/-- 意味: 変換した SQL と成果物が、外で確認するよう求めることの一覧。成果物の読み取りの前提、文が成功するという前提、SQL の有効性、読み取りの警告。
JSON の答えでは `outsidePremises` と `warnings` にある。スキーマと契約についての文は、別に書く。 -/
def Delivered.toConfirm (d : Delivered) : List String :=
  d.readingPremises.map (fun p => (if (d.concerning p).isEmpty then "" else ", ".intercalate (d.concerning p) ++ ": ") ++ p) ++ d.statementPremises.map (fun p => p.1 ++ ": " ++ p.2) ++ [sqlValidityStatement] ++
    d.warnings.map fun w => w.about ++ ": " ++ w.confirm

/-- 意味: 成功した変換の結果を、形式パッケージを読み込む Lean のモジュールのソースとして書いたもの。対象の名前、外部入力テーブルの宣言、依存の順に
並べたノードとその実行計画、出力の列の名前、呼び出す外部の処理、変換に関わったものの識別を、名前空間 `Translated` の定義として書く。冒頭の注記は、
検証を行っていないことと、変換が拠って立つ信頼境界（`trustStatements`）を述べる。 -/
def Delivered.render (d : Delivered) : String :=
  "import Flowtract.GoogleSql.Core.Paths\nimport Flowtract.Schema\n\n" ++
  "/-!\nWritten by `flowtract translate`. NO VERIFICATION WAS PERFORMED OR ESTABLISHED.\n\n" ++
  "The formal model of the compiled SQL of the target below and of its dependency closure:\n" ++
  "the processing of every node in dependency order (`Flowtract.GoogleSql.Core.Stage`): one plan\n" ++
  "(`Flowtract.GoogleSql.Core.Rel`) for a table, a logical or a materialized view, the statements of a script, or what a\n" ++
  "run does with a table that keeps its content, depending on the state before the run; and the declared schemas\n" ++
  "of the external input tables. A column of a plan is a position; in an input table only the columns\n" ++
  "whose type has a value semantics are counted, in the declared order. This file states no\n" ++
  "requirement and proves nothing. What took part is identified by the definitions at the end.\n\n" ++
  "What this translation rests on and cannot establish:\n\n" ++
  String.join ((trustStatements ++ d.contracts.map (contractStatement d.contractsConstant d.reader) ++
      ["The schemas of the external input tables are the ones declared in Lean (`inputs`); that the real tables have them is an outside premise."]).map
    fun x => "* " ++ commentSafe x ++ "\n") ++
  (match d.stages.flatMap conditionLines with
    | [] => ""
    | ls => "\nStatements that a script runs on a condition. " ++ conditionsText ++ "\n\n" ++ String.join (ls.map fun x => "* " ++ commentSafe x ++ "\n")) ++
  "\nTo be confirmed outside Flowtract:\n\n" ++
  String.join (d.toConfirm.map fun x => "* " ++ commentSafe x ++ "\n") ++
  "-/\n\n" ++
  "namespace Translated\n\nopen Flowtract Flowtract.GoogleSql.Core\n\n" ++
  "/-- The target of the translation. -/\ndef target : String := " ++ leanStr d.target ++ "\n\n" ++
  "/-- The declared schemas of the external input tables the closure reads. -/\n" ++
  "def inputs : List Schema.Table := " ++ "[\n" ++ ",\n".intercalate (d.inputs.map Schema.Table.lean) ++ " ]\n\n" ++
  "/-- The schemas the tables that keep their content are expected to have before a run. -/\n" ++
  "def states : List Schema.Table := " ++ "[\n" ++ ",\n".intercalate (d.states.map Schema.Table.lean) ++ " ]\n\n" ++
  "/-- The nodes of the closure in dependency order. -/\n" ++
  "def nodes : Stages := " ++
  leanLines (d.nodes.map fun n => "(" ++ leanStr n.name ++ ", " ++ (stageSyn n.stage).lean "    " ++ ")") ++
  "/-- The output column names of every node, in output order. -/\n" ++
  "def columnNames : List (String × List String) := " ++
  leanLines (d.nodes.map fun n => "(" ++ leanStr n.name ++ ", [" ++ ", ".intercalate (n.columns.map (leanStr ·.1)) ++ "])") ++
  "/-- The external processing the closure calls: the callee and the digest of its contract. -/\n" ++
  "def calls : List (Callee × String) := " ++
  leanLines (d.contracts.map fun c => "(" ++ (calleeSyn c.callee).lean "" ++ ", " ++ leanStr c.digest ++ ")") ++
  "/-- What took part in the translation, by content (SHA-256 in lower-case hexadecimal):\n" ++
  "the analyzer module, its descriptor set and its identity text, the declared schemas and contracts, the\n" ++
  "artifact files that were read (option, name, digest), the compiled definition of every\n" ++
  "node (name, digest) and every exchange with the analyzer (request, entry point, digest of\n" ++
  "the request, digest of the answer). -/\n" ++
  "structure Identity where\n" ++
  "  analyzerModuleSha256 : String\n  descriptorSha256 : String\n  analyzerIdentity : String\n" ++
  "  analyzerAbiVersion : Nat\n  schemasSha256 : String\n  contractsSha256 : Option String\n" ++
  "  artifacts : List (String × String × String)\n  definitions : List (String × String)\n" ++
  "  requests : List (String × String × String × String)\n\n" ++
  "/-- The identification of this translation. -/\n" ++
  "def identity : Identity :=\n" ++
  "  { analyzerModuleSha256 := " ++ leanStr d.bundle.moduleSha256 ++ "\n" ++
  "    descriptorSha256 := " ++ leanStr d.bundle.descriptorSha256 ++ "\n" ++
  "    analyzerIdentity := " ++ leanStr d.bundle.identity ++ "\n" ++
  "    analyzerAbiVersion := " ++ toString d.bundle.abiVersion ++ "\n" ++
  "    schemasSha256 := " ++ leanStr d.constants.schemasSha256 ++ "\n" ++
  "    contractsSha256 := " ++ (optSyn .str d.constants.contractsSha256).lean "" ++ "\n" ++
  "    artifacts := [" ++ ", ".intercalate (d.artifacts.map fun a =>
    "(" ++ leanStr a.1 ++ ", " ++ leanStr a.2.1 ++ ", " ++ leanStr a.2.2 ++ ")") ++ "]\n" ++
  "    definitions := [" ++ ", ".intercalate (d.nodes.map fun n =>
    "(" ++ leanStr n.name ++ ", " ++ leanStr n.definitionDigest ++ ")") ++ "]\n" ++
  "    requests := [" ++ ", ".intercalate (d.exchanges.map fun x =>
    "(" ++ leanStr x.id ++ ", " ++ leanStr x.entry ++ ", " ++ leanStr x.requestSha256 ++ ", " ++
      leanStr x.responseSha256 ++ ")") ++ "] }\n\nend Translated\n"

/-- 題名: 変換の結果を書いた Lean のモジュールにも、読み取りの警告がどれも、対象の名前とともに、外で確認することとして載る

変数:
* `d` — 成功した変換の結果
* `w` — 読み取りの警告 -/
theorem render_warns (d : Delivered) (w : Adapter.Warning) (h : w ∈ d.warnings) :
    ∃ before after, d.render = before ++ ("* " ++ commentSafe (w.about ++ ": " ++ w.confirm) ++ "\n") ++ after := by
  have hj : ∀ (l : List String) (x : String), x ∈ l → ∃ a b, String.join l = a ++ x ++ b := by
    intro l x hx
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hx
    exact ⟨String.join u, String.join v, by simp [String.join_append, String.join_cons, String.append_assoc]⟩
  have left : ∀ (x u t : String), (∃ a b, t = a ++ x ++ b) → ∃ a b, u ++ t = a ++ x ++ b := by
    rintro x u t ⟨a, b, rfl⟩; exact ⟨u ++ a, b, by simp only [String.append_assoc]⟩
  have right : ∀ (x u t : String), (∃ a b, t = a ++ x ++ b) → ∃ a b, t ++ u = a ++ x ++ b := by
    rintro x u t ⟨a, b, rfl⟩; exact ⟨a, b ++ u, by simp only [String.append_assoc]⟩
  have here := hj (d.toConfirm.map fun x => "* " ++ commentSafe x ++ "\n") _
    (List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem (f := fun w : Adapter.Warning => w.about ++ ": " ++ w.confirm) h)))
  unfold Delivered.render
  repeat (first | with_reducible exact left _ _ _ here | apply right)

end Flowtract.Translate
