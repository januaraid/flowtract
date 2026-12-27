import Flowtract.Verify.Run
import Flowtract.Verify.CauseFacts
import Flowtract.GoogleSql.Core.Settled
import Flowtract.Translate.Render
import Flowtract.Verify.Asks

/-!
# Flowtract.Verify.DataText — values, expressions and places of a query as text

What a report prints of the data of a counterexample: SQL values, the expressions of a plan and the place
in a query where an error arises. Everything here is for the reader. No judgement uses it, and none of it is
a root of the semantics digest.

A FLOAT64 value is written as the shortest decimal text that reads back as the same 64 bits (`floatText`); a
machine-readable document has the bits as well. An INT64 value is a text of digits, never a JSON number.
-/

namespace Flowtract.Verify

open Flowtract.Adapter (Json)
open Flowtract.Translate (strs nat)
open Flowtract.GoogleSql.Core

/-! ## Values -/

private def pad (n : Nat) (s : String) : String := String.ofList (List.replicate (n - s.length) '0') ++ s

/-- 意味: 日付を `年-月-日` で書いたもの。 -/
def dateText (d : Int) : String :=
  let (y, m, d) := civil d
  pad 4 (toString y) ++ "-" ++ pad 2 (toString m) ++ "-" ++ pad 2 (toString d)

/-- 意味: 1 日の中の時刻を、時分秒（マイクロ秒まで）で書いたもの。 -/
def timeText (us : Int) : String :=
  let rest : Nat := us.toNat
  let sec : Nat := rest / 1000000
  pad 2 (toString (sec / 3600)) ++ ":" ++ pad 2 (toString (sec / 60 % 60)) ++ ":" ++
    pad 2 (toString (sec % 60)) ++ "." ++ pad 6 (toString (rest % 1000000))

/-- 意味: 日付と時刻を、年月日と時分秒（マイクロ秒まで）で書いたもの。 -/
def datetimeText (us : Int) : String := dateText (us / 86400000000) ++ " " ++ timeText (us % 86400000000)

/-- 意味: 時刻を、UTC の年月日と時分秒（マイクロ秒まで）で書いたもの。 -/
def timestampText (us : Int) : String := datetimeText us ++ " UTC"

/-- 意味: `10 ^ places` 倍した整数で持つ数を、10 進の小数で書いたもの。小数部の終わりの 0 は書かない。 -/
def fixedText (places : Nat) (n : Int) : String :=
  let whole := n.natAbs / 10 ^ places
  let frac := ((pad places (toString (n.natAbs % 10 ^ places))).toList.reverse.dropWhile (· = '0')).reverse
  (if n < 0 then "-" else "") ++ toString whole ++ (if frac = [] then "" else "." ++ String.ofList frac)

/-- 意味: バイトの並びを、16 進の数字で書いたもの。 -/
def bytesText (bs : List UInt8) : String :=
  String.ofList (bs.flatMap fun b => [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)])

/-- 意味: INTERVAL の 3 つの部分を、単位を付けて並べたもの。 -/
def intervalText (m d u : Int) : String := toString m ++ " months " ++ toString d ++ " days " ++ toString u ++ " microseconds"

/-- 意味: RANGE の両端。値には、端の型（DATE か、そうでないか）が書かれていないので、数のまま書く。 -/
def rangeText (a b : Option Int) : String :=
  let bound := fun x : Option Int => (x.map toString).getD "UNBOUNDED"
  "[" ++ bound a ++ ", " ++ bound b ++ ")"

/-- The digits `d` with the point `e` places from the right (`d * 10 ^ (-e)`). -/
private def decimalText (d : Nat) (e : Int) : String :=
  let s := toString d
  if e ≤ 0 then
    if e ≥ -20 then s ++ String.ofList (List.replicate e.natAbs '0') ++ ".0" else s ++ "e" ++ toString e.natAbs
  else
    let k := e.toNat
    if k < s.length then String.ofList (s.toList.take (s.length - k)) ++ "." ++ String.ofList (s.toList.drop (s.length - k))
    else if k ≤ 25 then "0." ++ pad k s
    else s ++ "e-" ++ toString k

/-- 意味: FLOAT64 の値を、同じ値に読み戻せる、いちばん短い 10 進の文字で書いたもの。見つからなければ、64 ビットの並びを数で書く。 -/
def floatText (x : Float.Model) : String :=
  let b : Nat := x.toBits.toNat
  let sign := if b / 2 ^ 63 = 1 then "-" else ""
  let ex : Nat := b / 2 ^ 52 % 2048
  let frac : Nat := b % 2 ^ 52
  if ex = 2047 then (if frac = 0 then sign ++ "inf" else "NaN") else
  if ex = 0 ∧ frac = 0 then sign ++ "0.0" else
  let (m, e) : Nat × Int := if ex = 0 then (frac, -1074) else (frac + 2 ^ 52, (ex : Int) - 1075)
  let num := if e ≥ 0 then m * 2 ^ e.toNat else m
  let den := if e ≥ 0 then 1 else 2 ^ (-e).toNat
  -- the decimal exponent of the first digit, give or take one
  let top : Int := (toString num).length - (toString den).length
  let try? (n : Nat) : Option String :=
    let places : Int := (n : Int) - top
    let (p, q) := if places ≥ 0 then (num * 10 ^ places.toNat, den) else (num, den * 10 ^ (-places).toNat)
    let d := (2 * p + q) / (2 * q)
    if (Float.ofScientific d (places ≥ 0) places.natAbs).toBits.toNat = b % 2 ^ 63 then some (sign ++ decimalText d places) else none
  match (List.range 19).findSome? try? with
  | some s => s
  | none => "FLOAT64 with the bits " ++ toString b

mutual
/-- 意味: NULL でない SQL の値を、報告に書く文字にしたもの。文字列は引用符で囲む。配列は `[…]`、STRUCT は `(…)`。 -/
def datumText : Datum → String
  | .bool b => if b then "TRUE" else "FALSE"
  | .int n => toString n
  | .float x => floatText x
  | .str s => Translate.quote s
  | .date d => dateText d
  | .timestamp t => timestampText t
  | .json s => "JSON " ++ s
  | .numeric n => "NUMERIC " ++ fixedText 9 n
  | .bignumeric n => "BIGNUMERIC " ++ fixedText 38 n
  | .bytes bs => "BYTES 0x" ++ bytesText bs
  | .time t => timeText t
  | .datetime t => datetimeText t
  | .interval m d u => "INTERVAL " ++ intervalText m d u
  | .geography s => "GEOGRAPHY " ++ Translate.quote s
  | .range a b => "RANGE " ++ rangeText a b
  | .arr xs => "[" ++ ", ".intercalate (valueTexts xs) ++ "]"
  | .struct xs => "(" ++ ", ".intercalate (valueTexts xs) ++ ")"
def optText : Option Datum → String
  | none => "NULL"
  | some d => datumText d
def valueTexts : List (Option Datum) → List String
  | [] => []
  | v :: vs => optText v :: valueTexts vs
end

/-- 意味: SQL の値 1 つを、報告に書く文字にしたもの。NULL は `NULL`。 -/
def valueText (v : Value) : String := optText v

mutual
/-- **A value in a machine-readable document.** NULL is `null`; every other value is an object with its type
and its value. An INT64 value is a text of decimal digits, never a JSON number: a reader that takes JSON
numbers for floating point loses the digits of an integer beyond 2^53. FLOAT64 has the 64 bits as well.
The type of a NULL is the type of its column, which every table of a document lists.

意味: 機械可読の文書の中の、NULL でない値 1 つ。型と値を持つオブジェクト。INT64 の値は、JSON の数ではなく 10 進の数字の文字列で書く。
FLOAT64 には、64 ビットの並びを表す数も添える。日付は 1970-01-01 からの日数、時刻はその日の始まり（UTC）からのマイクロ秒を添える。
NUMERIC と BIGNUMERIC は 10 進の小数の文字列、BYTES は 16 進の数字の文字列。RANGE の両端は、DATE なら日数、ほかはマイクロ秒。

例: `9223372036854775807` は `{"type":"INT64","value":"9223372036854775807"}`。 -/
def datumJson : Datum → Json
  | .bool b => .obj [("type", .str "BOOL"), ("value", .bool b)]
  | .int n => .obj [("type", .str "INT64"), ("value", .str (toString n))]
  | .float x => .obj [("type", .str "FLOAT64"), ("value", .str (floatText x)), ("bits", .str (toString x.toBits.toNat))]
  | .str s => .obj [("type", .str "STRING"), ("value", .str s)]
  | .date d => .obj [("type", .str "DATE"), ("value", .str (dateText d)), ("days", .str (toString d))]
  | .timestamp t => .obj [("type", .str "TIMESTAMP"), ("value", .str (timestampText t)), ("microseconds", .str (toString t))]
  | .json s => .obj [("type", .str "JSON"), ("value", .str s)]
  | .numeric n => .obj [("type", .str "NUMERIC"), ("value", .str (fixedText 9 n))]
  | .bignumeric n => .obj [("type", .str "BIGNUMERIC"), ("value", .str (fixedText 38 n))]
  | .bytes bs => .obj [("type", .str "BYTES"), ("value", .str (bytesText bs))]
  | .time t => .obj [("type", .str "TIME"), ("value", .str (timeText t)), ("microseconds", .str (toString t))]
  | .datetime t => .obj [("type", .str "DATETIME"), ("value", .str (datetimeText t)), ("microseconds", .str (toString t))]
  | .interval m d u => .obj [("type", .str "INTERVAL"), ("value", .str (intervalText m d u)), ("months", .str (toString m)),
      ("days", .str (toString d)), ("microseconds", .str (toString u))]
  | .geography s => .obj [("type", .str "GEOGRAPHY"), ("value", .str s)]
  | .range a b => .obj [("type", .str "RANGE"), ("value", .str (rangeText a b)),
      ("start", (a.map fun x => Json.str (toString x)).getD .null), ("stop", (b.map fun x => Json.str (toString x)).getD .null)]
  | .arr xs => .obj [("type", .str "ARRAY"), ("value", .arr (valueJsons xs))]
  | .struct xs => .obj [("type", .str "STRUCT"), ("value", .arr (valueJsons xs))]
def optJson : Option Datum → Json
  | none => .null
  | some d => datumJson d
def valueJsons : List (Option Datum) → List Json
  | [] => []
  | v :: vs => optJson v :: valueJsons vs
end

def valueJson (v : Value) : Json := optJson v

def rowsJson (t : Table) : Json := .arr (t.map fun r => .arr (r.map valueJson))

/-! ## Expressions and operators -/

/-- 意味: 式の中の処理の名前。SQL での書き方に寄せる。 -/
def fnText : Fn → String
  | .is b => if b then "IS TRUE" else "IS FALSE"
  | .extract .year => "EXTRACT YEAR" | .extract .month => "EXTRACT MONTH" | .extract .day => "EXTRACT DAY"
  | .field i => "field " ++ toString i
  | .struct names => "STRUCT of " ++ ", ".intercalate names
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "DIV" | .mod => "MOD" | .fdiv => "/" | .neg => "negation" | .abs => "ABS"
  | .eq => "=" | .lt => "<" | .le => "<=" | .not => "NOT" | .isNull => "IS NULL" | .concat => "CONCAT" | .length => "LENGTH"
  | .dateAdd => "DATE_ADD" | .dateDiff => "DATE_DIFF" | .dateTruncMonth => "DATE_TRUNC MONTH" | .currentDate => "CURRENT_DATE"
  | .toFloat => "CAST AS FLOAT64" | .arrayLength => "ARRAY_LENGTH" | .offset => "OFFSET"
  | .now => "CURRENT_TIMESTAMP" | .lib f => Family.text f | .builtin f => f.entry.text

/-- 意味: 列の出どころ。テーブルの名前と、その列の名前。 -/
structure Label where
  table : String
  name : String
  deriving DecidableEq

/-- **Where the columns of a row come from**, as far as a column is passed on unchanged. `cols` are the names of the columns of
a table in the value model.

意味: 問い合わせの結果の行の、それぞれの列が、どのテーブルのどの列をそのまま渡したものか。計算した列は「なし」。行の後ろに付け加わる列
（集計の値、ウィンドウ関数の値、サブクエリの値、外部の処理の答えなど）は、並びに含めない。 -/
def rowLabels (cols : String → List String) : Rel → List (Option Label)
  | .scan n => (cols n).map fun c => some ⟨n, c⟩
  | .filter _ q | .limit _ _ q | .distinct q | .unnest _ _ q | .apply _ _ _ q | .call _ _ _ q
  | .window _ _ _ _ q | .rowwise _ _ _ _ q => rowLabels cols q
  | .project es q => passed (rowLabels cols q) es
  | .agg keys _ q => passed (rowLabels cols q) keys
  | .join _ wl _ _ l r => let ls := rowLabels cols l
    ls.take wl ++ List.replicate (wl - ls.length) none ++ rowLabels cols r
  | .union l r => let ls := rowLabels cols l
    if ls = rowLabels cols r then ls else []
  | .values .. | .table .. | .recur .. => []
where
  passed (ls : List (Option Label)) (es : List Expr) : List (Option Label) := es.map fun e => match e with
    | .col i => (ls[i]?).join
    | _ => none

/-- The last parts of the name of a table, as few as tell it from the other tables.

意味: テーブルの名前の、終わりの部分。`tables` のほかのテーブルと見分けられる、最も短いもの。

例: `raw.orders` と `raw.items` があるとき、`raw.orders` は `orders`。`raw.orders` と `stg.orders` があるときは、`raw.orders` のまま。 -/
def shortTable (tables : List String) (t : String) : String :=
  let parts := t.splitOn "."
  let last (k : Nat) (x : String) : List String := let p := x.splitOn "."; p.drop (p.length - k)
  match (List.range parts.length).find? fun k => 0 < k && tables.all fun x => decide (x = t) || last k x != last k t with
  | some k => ".".intercalate (last k t)
  | none => t

/-- 意味: 演算の式が読む行の、列の出どころ。テーブルは、モデルのテーブル `tables` の中で見分けられる短い名前で書く。 -/
def inputLabels (tables : List String) (cols : String → List String) (q : Rel) : List (Option Label) :=
  let ls := match q, q.kids with
    | .join .., _ => rowLabels cols q
    | _, k :: _ => rowLabels cols k
    | _, [] => []
  ls.map fun l => l.map fun x => { x with table := shortTable tables x.table }

/-- What a report says of the names of columns; written with the text of every cause. -/
def namesScope : String :=
  "How columns are named: `orders.order_id` is the column `order_id` of the table `orders` from which the value is read. It is NOT the name in the SQL: at this place the SQL may call the value otherwise, or call another value by this name, because a subquery, a view, a WITH clause, a select list or a pipe operator can give a column another name. A table is written with as many of the last parts of its name as tell it from the other tables of the model. `column 3` is the column at position 3 (counted from 0) of the row at this place, where the value is computed or its table is not determined. In `orders.order_id (column 3)` the position is added because the row holds this column of the table more than once, for example in a join of a table with itself. The names are display: what the kernel confirmed are the place, the row and the error."

/-- 意味: 行の `i` 番目の列を指す言葉。いつも、値を読んだテーブルの列を、テーブルの名前を付けて指す（`namesScope`）。SQL の中での名前では
ない。同じ列が行に 2 つ以上あれば（自己結合など）、位置を添える。出どころが分からなければ位置（先頭が 0）。 -/
def rowColumnText (ls : List (Option Label)) (i : Nat) : String :=
  let here := "column " ++ toString i
  match (ls[i]?).join with
  | none => here
  | some l => l.table ++ "." ++ l.name ++ if (ls.filter fun x => x = some l).length ≤ 1 then "" else " (" ++ here ++ ")"

mutual
/-- 意味: 実行計画の式を、読める文字にしたもの。`ls` は、式が読む行の列の出どころ。 -/
def exprText (ls : List (Option Label)) : Expr → String
  | .col i => rowColumnText ls i
  | .outer i => "outer column " ++ toString i
  | .lit _ v => valueText v
  | .call f as => fnText f ++ "(" ++ ", ".intercalate (exprTexts ls as) ++ ")"
  | .safe f as => "SAFE " ++ fnText f ++ "(" ++ ", ".intercalate (exprTexts ls as) ++ ")"
  | .conn b es => (if b then "OR(" else "AND(") ++ ", ".intercalate (exprTexts ls es) ++ ")"
  | .ite c a b => "IF(" ++ exprText ls c ++ ", " ++ exprText ls a ++ ", " ++ exprText ls b ++ ")"
  | .ifNull a b => "IFNULL(" ++ exprText ls a ++ ", " ++ exprText ls b ++ ")"
def exprTexts (ls : List (Option Label)) : List Expr → List String
  | [] => []
  | e :: es => exprText ls e :: exprTexts ls es
end

/-- 意味: 実行計画の演算を、機械可読の名前と、言葉で書いたもの。 -/
def opName : Rel → String × String
  | .scan n => ("scan", "reading the table " ++ n)
  | .values .. => ("values", "a list of given rows")
  | .filter .. => ("filter", "a condition on rows (WHERE, HAVING, QUALIFY, or the part of a join condition about one side)")
  | .project .. => ("project", "computing the columns of a select list")
  | .join .. => ("join", "a join")
  | .agg .. => ("aggregate", "grouping and aggregation")
  | .window .. => ("window", "a window function")
  | .unnest .. => ("unnest", "UNNEST of an array")
  | .union .. => ("union", "UNION ALL")
  | .distinct .. => ("distinct", "removing duplicate rows (DISTINCT)")
  | .limit .. => ("limit", "ORDER BY with LIMIT")
  | .apply .. => ("subquery", "a subquery inside an expression")
  | .call f .. => ("externalCall", "the external call of " ++ calleeName f)
  | .rowwise f .. => ("externalCall", "the external call of " ++ calleeName f)
  | .table f .. => ("externalCall", "the external call of " ++ calleeName f)
  | .recur d b s => ("recursion", if (Rel.recur d b s).isSettled then "the rows a statement writes, before the limits of their columns are checked" else "a recursive query (WITH RECURSIVE)")

/-! ## Errors and their places -/

def errorText : Err → String
  | .overflow => "overflow (a result outside the range of its type, or longer than the length or precision that is demanded)"
  | .divByZero => "division by zero"
  | .outOfRange => "an array position outside the array"
  | .argument => "an argument the function has no result for (such as a text that is no date), an ERROR the SQL calls, or a value that does not fit the column it is written to (NULL where NOT NULL is demanded, or a value that is too long)"
  | .manyRows => "a scalar subquery with more than one row, or a MERGE in which several rows of the source match one row of the table"
  | .nullElement => "an array with a NULL element in the result of a statement"
  | .external => "the failure of an external call"
  | .iterations => "a recursive query (WITH RECURSIVE) that has not ended within 500 iterations"
  | .size k => "a " ++ sizeName k ++ " outside INT64"
  | .unknownColumn => "unknown column"
  | .unknownTable => "unknown table"
  | .typeMismatch => "type mismatch"

/-- 意味: エラーの種類の、機械可読の名前。 -/
def errorCode : Err → String
  | .overflow => "overflow"
  | .divByZero => "divisionByZero"
  | .outOfRange => "arrayPositionOutOfRange"
  | .argument => "invalidArgument"
  | .manyRows => "scalarSubqueryRows"
  | .nullElement => "nullArrayElement"
  | .external => "externalFailure"
  | .iterations => "iterationLimit"
  | .size .count => "rowCountSize"
  | .size .rowNumber => "rowNumberSize"
  | .size .length => "lengthSize"
  | .unknownColumn => "unknownColumn"
  | .unknownTable => "unknownTable"
  | .typeMismatch => "typeMismatch"

/-- 意味: エラーの種類の文書。`merge` は、複数の行が対応する MERGE の失敗だと分かっていること。 -/
def errorJson (merge : Bool) (e : Err) (text : String := errorText e) : Json :=
  if merge then .obj [("code", .str "mergeSourceRows"), ("text", .str mergeErrorText)]
  else .obj [("code", .str (errorCode e)), ("text", .str text)]

/-- 意味: 行の 1 つの欄を文字にしたもの。まだ計算されていない列は、そう書く。 -/
def cellText : Option Value → String
  | some v => valueText v
  | none => "(not computed yet)"

/-- 意味: 原因の式と、その中でエラーを起こす部分式。式のエラーでなければ「なし」。 -/
def causeExprs (q : Rel) (c : Cause) : Option (Expr × Expr) :=
  c.expr.bind fun k => (q.exprs[k]?).bind fun e => (e.at c.sub).map (e, ·)

/-- 意味: エラーを起こす関数の名前。関数の呼び出しでなければ「なし」。 -/
def calledFn : Expr → Option String
  | .call f _ => some (fnText f)
  | .safe f _ => some ("SAFE " ++ fnText f)
  | _ => none

/-- 意味: 失敗する呼び出しの、オペランドの式と値の組。 -/
def FailingCall.pairs (k : FailingCall) : List (Expr × Value) := k.operands.zip k.values

/-- 意味: 原因のエラーを述べる言葉。`ERROR` の呼び出しでは、書く行の検査（文は `Tree.unfitText`）と、SQL に書かれた呼び出しを分ける。 -/
def causeErrorText (q : Option Rel) (c : Cause) : String :=
  match q.bind (causeExprs · c) with
  | some (_, .call (.builtin (.other .raise)) args) =>
    match args with
    | [.lit _ (some (.str t))] => if t = GoogleSql.Tree.unfitText then
        "a value that does not fit the column it is written to (NULL where NOT NULL is demanded, or a value that is too long)" else "an ERROR the SQL calls"
    | _ => "an ERROR the SQL calls"
  | _ => errorText c.err

/-- 意味: 宣言されたキーが破られることの、機械可読の名前。文のエラーではない。 -/
def brokenKeyCode : String := "declaredKeyBroken"

/-- 意味: 原因の種類の、機械可読の名前。宣言されたキーの確認（`GoogleSql.Tree.isKeyed`）では、エラーの種類でなく、キーが破られること。 -/
def causeCode (c : NodeCause) : String := if GoogleSql.Tree.isKeyed c.node then brokenKeyCode else errorCode c.at_.err

/-- 意味: 原因を述べる言葉。宣言されたキーの確認では、キーが破られること。 -/
def causeWords (q : Option Rel) (c : NodeCause) : String :=
  if GoogleSql.Tree.isKeyed c.node then "rows that break a declared key; no statement fails" else causeErrorText q c.at_

/-- 意味: モデルのテーブルの名前。宣言された入力テーブルと、閉包のノード。 -/
def Model.tables (m : Model) : List String := m.inputs.map (·.table) ++ m.nodes.map (·.1)

/-- 意味: 原因の場所を述べる言葉。演算、（あれば）式とその番号、（出力の列なら）列の名前、失敗する呼び出しとオペランドの値。`columns` は
ノードの出力の列の名前、`cols` はテーブルの列の名前、`merge` は、MERGE の失敗であれば、それが書くテーブルの名前。 -/
def placeText (m : Model) (cols : String → List String) (columns : List String) (merge : Option String) (cx : Counterexample) (c : NodeCause) : String :=
  if let some t := merge then "the MERGE into " ++ t else
  match (cx.planOf m c.node).bind (·.at c.at_.path) with
  | none => "an unknown place of the query"
  | some q =>
    let ls := inputLabels m.tables cols q
    (opName q).2 ++ match c.at_.expr with
    | none => ""
    | some k => ", expression " ++ toString k ++ " (counted from 0)" ++
      (match q, c.at_.path, columns[k]? with
        | .project .., [], some n => ", the output column " ++ n
        | _, _, _ => "") ++
      ((q.exprs[k]?.map fun e => ": " ++ exprText ls e).getD "") ++
      ((causeExprs q c.at_).map fun x => match calledFn x.2 with
        | some f => ", the call of " ++ f ++ (if c.at_.sub = [] then "" else ": " ++ exprText ls x.2)
        | none => "").getD "" ++
      ((cx.callOf m c).map fun k => " with the values " ++ ", ".intercalate (k.values.map valueText) ++ " of its operands").getD ""

/-- 意味: 原因の文書。場所は、実行計画（`Counterexample.planOf`）の中の位置（根から何番目の入力に進むか）でも書く。`operands` は、失敗する呼び出しのオペランドの式と値で、
反例が確認されているなら、確認された事実である（`callOf_fact`）。決まらないときは `null`。 -/
def causeMembers (m : Model) (cols : String → List String) (columns : List String) (merge : Option String) (cx : Counterexample) (c : NodeCause) :
    List (String × Json) :=
  let q := (cx.planOf m c.node).bind (·.at c.at_.path)
  let ls := (q.map (inputLabels m.tables cols)).getD []
  [("node", .str c.node),
   ("place", .obj [("path", .arr (c.at_.path.map nat)), ("operator", if merge.isSome then .str "merge" else ((q.map fun q => .str (opName q).1).getD .null)),
      ("expression", (c.at_.expr.map nat).getD .null),
      ("expressionText", ((c.at_.expr.bind fun k => q.bind (·.exprs[k]?)).map (.str <| exprText ls ·)).getD .null),
      ("subexpression", .arr (c.at_.sub.map nat)),
      ("function", (((q.bind (causeExprs · c.at_)).bind (calledFn ·.2)).map .str).getD .null),
      ("callText", (((q.bind (causeExprs · c.at_)).map (.str <| exprText ls ·.2))).getD .null),
      ("outputColumn", match q, c.at_.path, c.at_.expr with
        | some (.project ..), [], some k => (columns[k]?.map .str).getD .null
        | _, _, _ => .null),
      ("text", .str (placeText m cols columns merge cx c))]),
   ("operands", ((cx.callOf m c).map fun k => .arr (k.pairs.map fun x =>
      .obj [("text", .str (exprText ls x.1)), ("value", valueJson x.2)])).getD .null),
   ("row", .arr (c.at_.row.map fun v => match v with
      | some v => .obj [("value", valueJson v)]
      | none => .str "notComputed")),
   ("error", if GoogleSql.Tree.isKeyed c.node then .obj [("code", .str (causeCode c)), ("text", .str (causeWords q c))] else errorJson merge.isSome c.at_.err (causeErrorText q c.at_))]

end Flowtract.Verify
