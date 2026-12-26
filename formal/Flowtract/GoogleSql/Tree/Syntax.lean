import Flowtract.GoogleSql.Core.Lib.Nested
import Flowtract.GoogleSql.Tree.Rule
import Flowtract.GoogleSql.Core.Value

/-!
# Flowtract.GoogleSql.Tree.Syntax — the consumed part of the GoogleSQL Resolved AST

A typed model of the part of the analyzer's answer that Flowtract reads. It keeps the form of that
answer: columns are identified by **column ids**, every occurrence of a column is written out as
the answer writes it (id, table, name, type), and a node refers to the columns of the nodes below it
by id. Nothing here is positional and nothing refers to the core the queries are converted to.

Everything of an accepted answer is in the tree, except fields that hold their default value
(`Flowtract.GoogleSql.Tree.defaults`). A node kind or field that has no place here is refused when
the answer is read (`Flowtract.GoogleSql.Tree.Read`).

That a tree can be read does not mean that it is supported: which types, functions and options have a
meaning is decided by the reader's environment and by the conversion.
-/

namespace Flowtract.GoogleSql.Tree

open Core (SqlType)

/-- 意味: SQL の型。`simple` は構造を持たない型（解析器の種類の名前）。`enum` は関数の引数に現れる
列挙型（日付の部分など）。

例: `INT64` は `simple "INT64"`、`ARRAY<STRUCT<sku STRING, qty INT64>>` は `array (struct …)`。 -/
inductive Ty where
  | simple (kind : String)
  | array (elem : Ty)
  | range (elem : Ty)
  | struct (fields : List (String × Ty))
  | enum (name file : String)
  -- no derived `Repr`: for a nested type it is an opaque constant

instance : Inhabited Ty := ⟨.simple "BOOL"⟩

/-! ### Decidable equality (the derive handler does not cover the nested lists) -/

mutual
def Ty.beq : Ty → Ty → Bool
  | .simple a, .simple b => a == b
  | .array a, .array b => a.beq b
  | .range a, .range b => a.beq b
  | .struct a, .struct b => Ty.beqList a b
  | .enum n f, .enum n' f' => n == n' && f == f'
  | _, _ => false
def Ty.beqList : List (String × Ty) → List (String × Ty) → Bool
  | [], [] => true
  | (n, a) :: as, (m, b) :: bs => n == m && a.beq b && Ty.beqList as bs
  | _, _ => false
end

mutual
theorem Ty.beq_iff : ∀ a b : Ty, a.beq b = true ↔ a = b
  | .simple _, b => by cases b <;> simp [Ty.beq]
  | .array a, b => by
    cases b with
    | array b => simp [Ty.beq, Ty.beq_iff a b]
    | _ => simp [Ty.beq]
  | .range a, b => by
    cases b with
    | range b => simp [Ty.beq, Ty.beq_iff a b]
    | _ => simp [Ty.beq]
  | .struct as, b => by
    cases b with
    | struct bs => simp [Ty.beq, Ty.beqList_iff as bs]
    | _ => simp [Ty.beq]
  | .enum _ _, b => by cases b <;> simp [Ty.beq]
theorem Ty.beqList_iff : ∀ as bs : List (String × Ty), Ty.beqList as bs = true ↔ as = bs
  | [], bs => by cases bs <;> simp [Ty.beqList]
  | (n, a) :: as, bs => by
    cases bs with
    | nil => simp [Ty.beqList]
    | cons b bs =>
      obtain ⟨m, b⟩ := b
      simp [Ty.beqList, Ty.beq_iff a b, Ty.beqList_iff as bs, and_assoc]
end

instance : DecidableEq Ty := fun a b => decidable_of_iff _ (Ty.beq_iff a b)

/-- 意味: 解析器が列に付ける識別番号。1 つの文の中で、列を名前ではなくこの番号で指す。 -/
abbrev ColId := Nat

/-- 意味: 列 1 つの記述。識別番号、テーブルの名前（無ければ空）、列名、型。どの出現も答えのとおりに
持つ。同じ番号の出現がすべて同じ記述であることは、変換が確かめる。 -/
structure Col where
  id : ColId
  table : String
  name : String
  type : Ty
  deriving DecidableEq, Inhabited

/-- 意味: 解析器が自分の書き方で表した値（NUMERIC、BYTES、TIMESTAMP など）。`ValueProto` のどの項目に書かれていたかと、
書かれていたとおりの中身。どの値を表すかは、`Encoded.datum?` が定める。 -/
structure Encoded where
  field : String
  value : Proto.Val
  deriving DecidableEq

/-- 意味: 定数の値。`double` は 64 ビットの表現のまま持ち、`date` は 1970-01-01 からの日数、`enum` は
番号、`range` は始まりと終わり（端の無い側は `null`）。 -/
inductive Lit where
  | null
  | bool (b : Bool)
  | int (i : Int)
  | double (bits : UInt64)
  | string (s : String)
  | date (days : Int)
  | json (text : String)
  | enum (number : Int)
  | encoded (e : Encoded)
  | range (start stop : Lit)
  | array (elems : List Lit)
  | struct (fields : List Lit)
  deriving Inhabited

/-- 意味: 解決済みのシグネチャの引数（または結果）1 つ。`count` は実際に現れた個数。`options` は、
解析器が呼び出しを受け入れるために使った制約の記録で、呼び出しの意味を変えない。 -/
structure SigArg where
  kind : String
  type : Option Ty
  count : Int
  options : Option Kept
  deriving DecidableEq

/-- 意味: 解決済みのシグネチャ。`context` は、関数の登録の中でのシグネチャの番号。 -/
structure Sig where
  args : List SigArg
  ret : SigArg
  context : Int
  options : Option Kept
  deriving DecidableEq

/-- 意味: 呼び出された関数。解析器での名前、シグネチャ、`SAFE.` が付いているか。 -/
structure Fn where
  name : String
  sig : Sig
  safe : Bool
  deriving DecidableEq

/-- The name of the function the reader writes around a key (`Tree.Keys`). No name of the analyzer begins so. -/
def groupKeyName : String := "Flowtract:$group_key"

/-- The names of the functions the reader writes around an argument of TO_JSON_STRING (`Tree.Signed`). No name of the analyzer begins so. -/
def signedName : String := "Flowtract:$signed"
def zeroName : String := "Flowtract:$zero"

/-- The functions the reader writes for the current time in the default value of a column (`Tree.Script.Read`), with the analyzer's names of those that
are written there. No name of the analyzer begins so.

意味: 列の既定の値の中で、現在の時刻を使う関数の名前（解析器での名前）と、その代わりに置く関数の名前。 -/
def writtenNames : List (String × String) :=
  [("GoogleSQL:current_timestamp", "Flowtract:$written_timestamp"), ("GoogleSQL:current_date", "Flowtract:$written_date"),
    ("GoogleSQL:current_datetime", "Flowtract:$written_datetime"), ("GoogleSQL:current_time", "Flowtract:$written_time")]

/-- 意味: 読み取りが付け加える関数の名前。SQL には書けない。 -/
def addedNames : List String := [groupKeyName, signedName, zeroName] ++ writtenNames.map (·.2)

/-- 意味: 型に対応する、値の意味を定めた型。無ければ「なし」。 -/
def Ty.sql? : Ty → Option SqlType
  | .simple "BOOL" => some .bool
  | .simple "INT64" => some .int64
  | .simple "DOUBLE" => some .float64
  | .simple "STRING" => some .string
  | .simple "DATE" => some .date
  | .simple "TIMESTAMP" => some .timestamp
  | .simple "JSON" => some .json
  | .simple "NUMERIC" => some .numeric
  | .simple "BIGNUMERIC" => some .bignumeric
  | .simple "BYTES" => some .bytes
  | .simple "TIME" => some .time
  | .simple "DATETIME" => some .datetime
  | .simple "INTERVAL" => some .interval
  | .simple "GEOGRAPHY" => some .geography
  | .range (.simple "DATE") => some (.range .date)
  | .range (.simple "DATETIME") => some (.range .datetime)
  | .range (.simple "TIMESTAMP") => some (.range .timestamp)
  | .range _ => none
  | .simple _ | .enum _ _ => none
  | .array t => t.sql?.map .array
  | .struct fs => (fields fs).map .struct
where
  fields : List (String × Ty) → Option (List (String × SqlType))
    | [] => some []
    | (n, t) :: rest => do some ((n, ← t.sql?) :: (← fields rest))

/-- 意味: 列の並びのうち、型に値の意味があるもの。 -/
def kept (cs : List Col) : List Col := cs.filter (·.type.sql?.isSome)

/-- 意味: 走査が上に渡す列の並び（`all`。答えのとおり）と、行の順序に意味があると解析器が述べているか。`notes` は、SQL での
書き方についての解析器の注記で、行は変わらない。テーブル関数の引数に `TABLE t` と書かれた走査（`(SELECT * FROM t)` と同じ行を渡す）や、
集合演算の列の対応の付け方（`BY NAME`・`CORRESPONDING`。解析器が列を並べ替え済みなので、対応は位置による）を記す。 -/
structure Head where
  all : List Col
  ordered : Bool
  notes : List String := []
  deriving DecidableEq

/-- **The columns of the rows of a scan**: a column of a type without value semantics is no part of
them. The analyzer passes every column of a table through the scans above, also the ones nobody
reads; an expression that reads one has no outcome.

意味: 走査の行が持つ列。値の意味が無い型の列は、行に入らない。 -/
def Head.cols (h : Head) : List Col := kept h.all

/-- The positions, in the table, of the columns of the rows. `is`: the positions of all columns. -/
def Head.at (h : Head) (is : List Nat) : List Nat :=
  ((h.all.zip is).filter (·.1.type.sql?.isSome)).map (·.2)

/-- 意味: 並べ替えの 1 項目。列、外側の問い合わせの列か、降順か、NULL の位置の指定。 -/
structure OrderItem where
  col : Col
  correlated : Bool
  descending : Bool
  nulls : String
  deriving DecidableEq

/-- 意味: `GROUP BY` の `GROUPING SETS`・`ROLLUP`・`CUBE` の 1 項目。列は、グループ化のキーの列。`rollup` と `cube` の部分の並びは、まとめて扱う列の組
（`ROLLUP((a, b), c)` では `(a, b)` と `(c)`）。`list` は `GROUPING SETS (…)` 全体、`product` は、コンマで並べた項目の組み合わせ。 -/
inductive GroupingSet where
  | set (cols : List Col)
  | rollup (parts : List (List Col))
  | cube (parts : List (List Col))
  | list (items : List GroupingSet)
  | product (items : List GroupingSet)

mutual
/-- 意味: 名前解決を終えた式。 -/
inductive Expr where
  /-- A constant. `explicitType`: its type was written, or the analyzer folded a cast. -/
  | lit (type : Ty) (value : Lit) (explicitType : Bool) (floatId : Int)
  /-- A column of the rows the expression is computed on; `correlated`: of an outer query. -/
  | col (c : Col) (correlated : Bool)
  | call (fn : Fn) (type : Ty) (args : List Expr)
  | cast (type : Ty) (arg : Expr) (safe : Bool)
  | makeStruct (type : Ty) (fields : List Expr)
  | getField (type : Ty) (arg : Expr) (index : Nat)
  /-- A subquery as an expression. `kind` as the analyzer names it (SCALAR, EXISTS, IN, ARRAY). -/
  | subquery (type : Ty) (kind : String) (params : List (Col × Bool)) (input : Option Expr)
      (scan : Scan)
  /-- `WITH(a AS …, …, result)`: the variables in their order and the result. `body`: the same value written without variables, or with a subquery (`withBody`);
  the reader writes it, and it is what is given a meaning and converted. -/
  | withExpr (type : Ty) (vars : List (Col × Expr)) (result : Expr) (body : Expr)
/-- 意味: 集約関数の呼び出し。`args` は、グループの行ごとに計算する式の全部で、関数の引数、`HAVING MAX`・`HAVING MIN` の式（`having` があれば
1 つ）、`ORDER BY` のキーの列の順に並ぶ。`having` は `MAX` か `MIN`。`PIVOT` の意味を述べるところでは `WHERE` で、式の値が TRUE の行だけを読む。

例: `ARRAY_AGG(x ORDER BY k LIMIT 3)` の `args` は `x` と `k`。 -/
inductive Agg where
  | mk (fn : Fn) (type : Ty) (args : List Expr) (distinct : Bool) (nulls : String) (having : Option String)
      (order : List OrderItem) (limit : Option Expr)
/-- 意味: 窓の範囲の端。`offset` は「何行前」などの数。 -/
inductive Bound where
  | mk (kind : String) (offset : Option Expr)
/-- 意味: 窓関数の呼び出し。`frame` は範囲の単位と両端。 -/
inductive Win where
  | mk (fn : Fn) (type : Ty) (args : List Expr) (distinct : Bool) (nulls : String)
      (frame : Option (String × Bound × Bound))
/-- 意味: 同じ区画と順序を使う窓関数の組。区画と順序は、指定が無ければ「なし」。 -/
inductive WinGroup where
  | mk (partition : Option (List (Col × Bool))) (order : Option (List OrderItem))
      (fns : List (Col × Win))
/-- 意味: テーブル関数の引数。`relation` は、渡す問い合わせと、渡す列。 -/
inductive TvfArg where
  | scalar (e : Expr)
  | relation (scan : Scan) (cols : List Col)
  | model (name : String) (id : Int)
/-- 意味: 走査（行の集まりを作る処理）の木。 -/
inductive Scan where
  /-- One row without columns: a SELECT without FROM. -/
  | singleRow (head : Head)
  /-- `indexes`: the positions of the columns in the declared table. -/
  | table (head : Head) (name alias : String) (indexes : List Nat)
  | filter (head : Head) (input : Scan) (pred : Expr)
  | project (head : Head) (computed : List (Col × Expr)) (input : Scan)
  /-- `kind`: INNER, LEFT, RIGHT or FULL; no `on` for a cross join. -/
  | join (head : Head) (kind : String) (left right : Scan) (on : Option Expr) (usingClause : Bool)
  /-- No `keys`: one group, also for no row. -/
  | aggregate (head : Head) (input : Scan) (keys : List (Col × Expr)) (aggs : List (Col × Agg))
  /-- `GROUP BY` with GROUPING SETS, ROLLUP or CUBE: the parts as the analyzer writes them. `calls`: the column of a key and the column
  of `GROUPING` of it. `body`: the same table written with the other scans (`groupingBody`); the reader writes it, and it is what is
  given a meaning and converted. -/
  | grouping (head : Head) (input : Scan) (keys : List (Col × Expr)) (aggs : List (Col × Agg))
      (sets : List GroupingSet) (calls : List (Col × Col)) (body : Scan)
  /-- An aggregate, a set operation with DISTINCT, a PIVOT or an analytic scan that groups by a column of which equal values may be different ones (FLOAT64, INTERVAL,
  ARRAY, STRUCT), or an UNNEST joined under a condition. `written`: the scan as the analyzer writes it. `body`: the same table with a key that equal values
  share (`Tree.Keys`), or with the array of the elements that satisfy the condition (`Tree.ArrayOn`); the
  reader writes it, and it is what is given a meaning and converted. Also a table with FOR SYSTEM_TIME AS OF: its `body` reads the version under a name
  of its own (`Tree.Past`). -/
  | keyed (head : Head) (written : Scan) (body : Scan)
  | analytic (head : Head) (input : Scan) (groups : List WinGroup)
  /-- `kind`: UNION_ALL, UNION_DISTINCT, …; every input with its columns, in the order of `head`. -/
  | setOp (head : Head) (kind : String) (inputs : List (Scan × List Col))
  /-- UNNEST; without `input` over the arrays alone. -/
  | array (head : Head) (input : Option Scan) (arrays : List Expr) (elems : List Col)
      (offset : Option Col) (on : Option Expr) (outer : Bool)
  | withs (head : Head) (entries : List (String × Scan)) (query : Scan)
  | withRef (head : Head) (name : String)
  /-- `WITH RECURSIVE` with UNION ALL: a query that reads itself. `base`: the query that does not read the name; `step`: the one that does.
  Each is one query with its columns, in the order of `head`, written like the input of a set operation. -/
  | recursive (head : Head) (base step : List (Scan × List Col))
  /-- The name of the recursive query inside its own `step`: the new rows of the iteration before. -/
  | recursiveRef (head : Head)
  /-- A call of a table function. `output`: its columns; `indexes`: which of them `head` shows;
  `resolved`: the types of the arguments once more, as the analyzer saw them. -/
  | tvf (head : Head) (name alias : String) (resolved : List Kept) (output : List (String × Ty))
      (args : List TvfArg) (indexes : List Nat) (sig : Sig)
  /-- PIVOT. `cols`: every column it makes, with the positions of its call and of its value. -/
  | pivot (head : Head) (input : Scan) (keys : List (Col × Expr)) (calls : List Agg) (target : Expr) (values : List Expr)
      (cols : List (Col × Int × Int))
  /-- UNPIVOT. For every one of `args` a row, with the values of its columns in `values` and its label in `label`; `passed`: the other
  columns; `nulls`: INCLUDE NULLS. -/
  | unpivot (head : Head) (input : Scan) (values : List Col) (label : Col) (labels : List Expr) (args : List (List Col))
      (passed : List (Col × Expr)) (nulls : Bool)
  /-- TABLESAMPLE. -/
  | sample (head : Head) (input : Scan) (method : String) (size : Expr) (unit : String)
  | orderBy (head : Head) (input : Scan) (items : List OrderItem)
  | limit (head : Head) (input : Scan) (count : Option Expr) (offset : Option Expr)
end

instance : Inhabited Expr := ⟨.lit default .null false 0⟩
instance : Inhabited Scan := ⟨.singleRow ⟨[], false, []⟩⟩

/-- 意味: 解析を終えた問い合わせ文 1 つ。出力する列（名前と、走査の列）と走査の木。`asRead` は、結果を保存も返しもせず、別の問い合わせがビューとして読むこと。
解析器の答えには無く、対象が論理ビューのときに `Translate.settled` が付ける。 -/
structure Stmt where
  output : List (String × Col)
  scan : Scan
  asRead : Bool := false

/-- 意味: 解析器では関数の呼び出しでない式を、この木で呼び出しとして書くときの名前。書式を指定した `CAST`（`$cast_format`）、`STRING(L)` と `BYTES(L)`
への `CAST` の長さの制限（`$type_length`）、`NUMERIC(P, S)` と `BIGNUMERIC(P, S)` への `CAST` の桁数の制限（`$type_digits`）、JSON の欄の参照（`$json_field`）、
テーブルの列の、配列や STRUCT の中に書かれた制限（`$column_limits`）。 -/
def castFormatName : String := "GoogleSQL:$cast_format"
def typeLengthName : String := "GoogleSQL:$type_length"
def typeDigitsName : String := "GoogleSQL:$type_digits"
def jsonFieldName : String := "GoogleSQL:$json_field"
def columnLimitsName : String := "GoogleSQL:$column_limits"

/-- **The limits inside a column, as the type of an argument.** What a call means is chosen by its name and its types (`typedOf`), so the limits
stand in the signature, as a type no value has. `shapeOf?` reads them back.

意味: 列の中の制限 `c` を表す、型の形の印。 -/
def shapeType : Core.Conv → Ty
  | .limited l even n scale =>
    .struct [((match l with | .chars => "chars" | .octets => "octets" | .digits big => if big then "bignumeric" else "numeric"),
      .struct [(toString n, .simple "INT64"), (toString scale, .simple "INT64"), (if even then "even" else "away", .simple "INT64")])]
  | .elems c => .struct [("elems", shapeType c)]
  | .full c => .struct [("full", shapeType c)]
  | .struct c => .struct [("struct", shapeType c)]
  | .field n c rest => .struct [("field", .struct [(n, shapeType c)]), ("", shapeType rest)]
  | .needed n c rest => .struct [("needed", .struct [(n, shapeType c)]), ("", shapeType rest)]
  | .empty => .struct []
  | .keep | .toFloat | .by _ => .simple "INT64"

/-- 意味: 型の形の印 `t` が表す、列の中の制限。1 番目の引数は、読む深さの上限。 -/
def shapeOf? : Nat → Core.SqlType → Option Core.Conv
  | 0, _ => none
  | _ + 1, .int64 => some .keep
  | _ + 1, .struct [] => some .empty
  | k + 1, .struct [("elems", t)] => (shapeOf? k t).map .elems
  | k + 1, .struct [("full", t)] => (shapeOf? k t).map .full
  | k + 1, .struct [("struct", t)] => (shapeOf? k t).map .struct
  | k + 1, .struct [("field", .struct [(n, t)]), (_, r)] => (shapeOf? k t).bind fun c => (shapeOf? k r).map (.field n c)
  | k + 1, .struct [("needed", .struct [(n, t)]), (_, r)] => (shapeOf? k t).bind fun c => (shapeOf? k r).map (.needed n c)
  | _ + 1, .struct [(kind, .struct [(n, _), (s, _), (mode, _)])] => do
    let l : Core.TypeLimit ← match kind with
      | "chars" => some .chars
      | "octets" => some .octets
      | "numeric" => some (.digits false)
      | "bignumeric" => some (.digits true)
      | _ => none
    some (.limited l (mode == "even") (← n.toNat?) (← s.toNat?))
  | _, _ => none

/-- 意味: 列の中の制限の深さの上限。 -/
def shapeDepth : Nat := 10000

/-- 意味: 型が `t` の列に書く値に、列の中の制限 `c` を当てはめる関数。 -/
def limitsFn (t : Ty) (c : Core.Conv) : Fn :=
  ⟨columnLimitsName, ⟨[⟨"", some t, 1, none⟩, ⟨"", some (shapeType c), 1, none⟩], ⟨"", some t, 1, none⟩, 0, none⟩, false⟩

/-- 意味: 式の型。 -/
def Expr.type : Expr → Ty
  | .lit t .. => t
  | .col c _ => c.type
  | .call _ t _ => t
  | .cast t .. => t
  | .makeStruct t _ => t
  | .getField t .. => t
  | .subquery t .. => t
  | .withExpr t .. => t

/-- 意味: 走査が上に渡す列。 -/
def Scan.head : Scan → Head
  | .singleRow h | .table h .. | .filter h .. | .project h .. | .join h .. | .aggregate h .. | .grouping h .. | .keyed h ..
  | .analytic h .. | .setOp h .. | .array h .. | .withs h .. | .withRef h _ | .recursive h .. | .recursiveRef h | .tvf h ..
  | .pivot h .. | .unpivot h .. | .sample h .. | .orderBy h .. | .limit h .. => h

/-- The name of a type, for messages. -/
def Ty.show : Ty → String
  | .simple k => k
  | .array e => "ARRAY<" ++ e.show ++ ">"
  | .range e => "RANGE<" ++ e.show ++ ">"
  | .struct fs => "STRUCT<" ++ ", ".intercalate (showFields fs) ++ ">"
  | .enum n _ => "ENUM " ++ n
where
  showFields : List (String × Ty) → List String
    | [] => []
    | (n, t) :: rest => (if n = "" then t.show else n ++ " " ++ t.show) :: showFields rest

/-- The types of `n` rounds of the arguments that are repeated together. -/
def rounds (n : Nat) (group : List (Option Ty)) : List (Option Ty) :=
  (List.replicate n group).flatten

/-- True if the options of the argument say that it can occur any number of times. -/
def SigArg.repeated (a : SigArg) : Bool :=
  match a.options with
  | some o => o.msg.fields.lookup "cardinality" == some [.enum "REPEATED"]
  | none => false

/-- 意味: シグネチャが述べる、実際の引数の型の並び。続けて並ぶ繰り返しの引数は、組にして繰り返す
（`CASE WHEN a THEN x WHEN b THEN y` の引数は、条件、値、条件、値の順）。`group` は、組にしている
途中の引数。 -/
def expand : List SigArg → (group : List SigArg) → List (Option Ty)
  | [], g => flush g
  | a :: as, g =>
    if a.repeated then expand as (g ++ [a])
    else flush g ++ rounds a.count.toNat [a.type] ++ expand as []
where
  flush : List SigArg → List (Option Ty)
    | [] => []
    | g@(a :: _) => rounds a.count.toNat (g.map (·.type))

end Flowtract.GoogleSql.Tree
