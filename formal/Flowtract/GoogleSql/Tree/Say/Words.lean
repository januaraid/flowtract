import Flowtract.GoogleSql.Tree.Read

/-!
# Flowtract.GoogleSql.Tree.Say.Words — the message that says a tree

The reader (`Tree.Read`) turns the answer of the analyzer into a tree by a table of rules. If the table took the left input of a join for the
right one, `Tree.read_written` would still hold: the rule that reads and the one that writes are one definition. So what a tree **says** is written down
here a second time, without the rules: for every kind of node the message that says it, with the official names of the nodes, fields and enum values
of the resolved AST. That the reader reads nothing but what is said here is `Tree.read_says`
(`Say.Read`), for queries of every depth.

The grounds are the comments of the official page "Resolved AST" of GoogleSQL (`docs/resolved_ast.md` of the source the analyzer is built from), quoted at the
clauses. They matter most where two fields have the same type, because no type would notice an exchange.

What is left out of the comparison is a list by name (`leftOut`): fields of the answer that say nothing about the meaning, and the forms the reader writes itself.
A form of the second kind is undone here only if the list names it (`Omitted.rewrites`).

Shared with the reader, so that an error there is not noticed here: the names of the functions the reader writes, `current` (the name of the table of an earlier
version), `opaqueMark`, `Agg.takesMode`, and the parts that are kept as the analyzer wrote them (`Kept`, `Encoded`). What is written anew before the answer is read (`Restated`, in `Say.Stated`) is
described by the functions that do it: `stampText`, `callMsg`, `pastExpr`, `finerV`, `inZone`, `zonedText`.

The message does not say the parts the reader adds, although the meaning of the tree depends on them: the last arguments of an aggregate, which are the keys of its ORDER BY (`Agg.join`), the
types of the inner CAST and of the numbers of a CAST with a length or digits, and a body beside a scan or an expression (`Rewrite.groupingBody`, `.scanBody`, `.withBody`). That each of them is
what its definition gives is a condition on the tree (`Stmt.Written`). Under it a message says one query (`says_unique`), and every query that is read meets it (`read_as_written`).
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)

/-! ## The forms the reader writes itself -/

/-- 意味: 読み取りが、解析器の答えに無い形で木に書くもの。木がどの答えを言うかを述べるとき、もとに戻す。 -/
inductive Rewrite where
  /-- `Scan.grouping`: the body written for GROUPING SETS, ROLLUP and CUBE stands beside the parts, and says nothing. -/
  | groupingBody
  /-- `Scan.keyed`: a body written for a grouping, a set operation, PIVOT, an analytic scan, an UNNEST or a join stands beside the scan, and says nothing. -/
  | scanBody
  /-- `Expr.withExpr`: the body written for the expression stands beside the variables, and says nothing. -/
  | withBody
  /-- A table with FOR SYSTEM_TIME AS OF is a table of another name, and the time stands beside it. -/
  | earlierVersion
  /-- `CAST(… FORMAT …)` is a call of `$cast_format`. -/
  | castFormat
  /-- `CAST(… AS STRING(3))` and `CAST(… AS NUMERIC(5, 2))` are calls of `$type_length` and `$type_digits` on the cast. -/
  | typeNumbers
  /-- `json.field` is a call of `$json_field`. -/
  | jsonField
  /-- `MAX_BY(x, y)` is `ANY_VALUE(x HAVING MAX y)`, and `MIN_BY(x, y)` is `ANY_VALUE(x HAVING MIN y)`. -/
  | maxBy
  /-- The mode STRICT, which BIT_AND, BIT_OR and BIT_XOR of BYTES have as their last argument, is not in the tree. -/
  | strictMode
  /-- A function that may answer differently every time has one more argument, a new text. -/
  | newText
  /-- The first argument of TO_JSON_STRING stands in a call that allows -0 to be written as 0. -/
  | signedZero
  /-- How the columns of a set operation were matched is a note of the scan. -/
  | matchNotes
  /-- That WITH has the word RECURSIVE is a note of the scan. -/
  | recursiveWord
  deriving DecidableEq, Repr

/-- 意味: 答えのうち、読んだ木が言わない項目についての、根拠の種類。 -/
inductive Ground where
  /-- It says where something stands in the text. -/
  | place
  /-- It is no part of the analyzer's answer: Flowtract puts the marks of the syntax tree beside it, for the checks of how constants and names are written. -/
  | beside
  /-- It says how something was written, and the official page calls it without consequence for the meaning. -/
  | notation
  /-- It holds the value that the descriptor gives the field where it is absent. -/
  | descriptorDefault
  /-- It holds a message without any field. -/
  | emptyMessage
  deriving DecidableEq, Repr

/-- 意味: 解析器の答えと木を比べるときに、比べないもの。

* `fields` — 名前だけで、どのメッセージでも比べない項目と、その根拠
* `holders` — 場所（`Ground.place`）だけを持つとき、親の項目 `parent` ごと比べないメッセージの型
* `values` — メッセージの型、項目、値の組。項目がちょうどこの値を持つときに限り、書かれていないのと同じに扱う
* `rewrites` — 読み取りが自分で書く形。もとに戻してから比べる -/
structure Omitted where
  fields : List (String × Ground)
  holders : List String
  values : List (String × String × Val × Ground)
  rewrites : List Rewrite

/-! ## Writing messages -/

namespace Say

variable (R : List Rewrite)

/-- A message of the resolved AST or of its types: the official name, and the fields that are present, in the order of the descriptor. -/
def node (t : String) (fs : List (String × List Val)) : Msg := .mk ("googlesql." ++ t) fs
/-- A choice of node kinds with the one that is there. -/
def any (t name : String) (m : Msg) : Msg := node t [(name, [.msg m])]

/-- A field that holds one message. -/
def one (f : String) (m : Msg) : List (String × List Val) := [(f, [.msg m])]
/-- A field that holds a message or is absent. -/
def opt (f : String) : Option Msg → List (String × List Val)
  | none => []
  | some m => [(f, [.msg m])]
/-- A repeated field of messages; without an element it is absent. -/
def many (f : String) : List Msg → List (String × List Val)
  | [] => []
  | m :: ms => [(f, .msg m :: ms.map .msg)]
/-- A repeated field of numbers. -/
def numbers (f : String) : List Nat → List (String × List Val)
  | [] => []
  | n :: ns => [(f, .int n :: ns.map fun (n : Nat) => .int n)]
def str (f s : String) : List (String × List Val) := [(f, [.str s])]
def int (f : String) (i : Int) : List (String × List Val) := [(f, [.int i])]
/-- An enum value, by its official name. -/
def name (f k : String) : List (String × List Val) := [(f, [.enum k])]
/-- A truth value that is present only where it is true. -/
def flag (f : String) (b : Bool) : List (String × List Val) := if b then [(f, [.bool true])] else []
/-- A text that is present only where it is not empty. -/
def text (f s : String) : List (String × List Val) := if s = "" then [] else [(f, [.str s])]
/-- A number that is present only where it is not 0. -/
def number (f : String) (i : Int) : List (String × List Val) := if i = 0 then [] else [(f, [.int i])]

/-- `a` for a form that is on the list of those that are undone. -/
def undo {α : Type} [Inhabited α] (r : Rewrite) (a : α) : α := if r ∈ R then a else default

/-! ## Types, columns, constants -/

mutual
/-- 意味: 型を言うメッセージ（`TypeProto`）。 -/
def ty : Ty → Msg
  | .simple s => node "TypeProto" (name "type_kind" ("TYPE_" ++ s))
  | .array e => node "TypeProto" (name "type_kind" "TYPE_ARRAY" ++ one "array_type" (node "ArrayTypeProto" (one "element_type" (ty e))))
  | .struct fs => node "TypeProto" (name "type_kind" "TYPE_STRUCT" ++ one "struct_type" (node "StructTypeProto" (many "field" (tyFields fs))))
  | .enum n f => node "TypeProto" (name "type_kind" "TYPE_ENUM" ++ one "enum_type" (node "EnumTypeProto"
      (str "enum_name" n ++ str "enum_file_name" f ++ (match opaqueMark n with | some b => [("is_opaque", [.bool b])] | none => []))))
  | .range e => node "TypeProto" (name "type_kind" "TYPE_RANGE" ++ one "range_type" (node "RangeTypeProto" (one "element_type" (ty e))))
def tyFields : List (String × Ty) → List Msg
  | [] => []
  | (n, t) :: fs => node "StructFieldProto" (str "field_name" n ++ one "field_type" (ty t)) :: tyFields fs
end

/-- 意味: 列を言うメッセージ（`ResolvedColumnProto`）。 -/
def col (c : Col) : Msg :=
  node "ResolvedColumnProto" (int "column_id" c.id ++ text "table_name" c.table ++ str "name" c.name ++ one "type" (ty c.type))

/-- 意味: 式に共通の部分（`ResolvedExprProto`）。式の型。 -/
def exprOf (t : Ty) : Msg := node "ResolvedExprProto" (one "type" (ty t))

/-- "If <is_correlated> is true, this references a column from outside a subquery that is visible as a correlated column inside" (`ResolvedColumnRef`). -/
def colRef (c : Col) (correlated : Bool) : Msg :=
  node "ResolvedColumnRefProto" (one "parent" (exprOf c.type) ++ one "column" (col c) ++ flag "is_correlated" correlated)

mutual
/-- 意味: 値を言うメッセージ（`ValueProto`）。NULL では、どの項目も無い。 -/
def lit : Lit → Msg
  | .null => node "ValueProto" []
  | .int i => node "ValueProto" (int "int64_value" i)
  | .bool b => node "ValueProto" [("bool_value", [.bool b])]
  | .double d => node "ValueProto" [("double_value", [.double d])]
  | .string s => node "ValueProto" (str "string_value" s)
  | .date d => node "ValueProto" (int "date_value" d)
  | .enum e => node "ValueProto" (int "enum_value" e)
  | .array ls => node "ValueProto" (one "array_value" (node "ValueProto.Array" (many "element" (lits ls))))
  | .struct ls => node "ValueProto" (one "struct_value" (node "ValueProto.Struct" (many "field" (lits ls))))
  | .json s => node "ValueProto" (str "json_value" s)
  | .encoded e => node "ValueProto" [(e.field, [e.value])]
  | .range a b => node "ValueProto" (one "range_value" (node "ValueProto.Range" (one "start" (lit a) ++ one "end" (lit b))))
def lits : List Lit → List Msg
  | [] => []
  | l :: ls => lit l :: lits ls
end

/-- 意味: 定数を言うメッセージ（`ResolvedLiteralProto`）。 -/
def literal (t : Ty) (l : Lit) (explicitType : Bool) (floatId : Int) : Msg :=
  node "ResolvedLiteralProto" (one "parent" (exprOf t) ++ one "value" (node "ValueWithTypeProto" (one "type" (ty t) ++ one "value" (lit l))) ++
    flag "has_explicit_type" explicitType ++ number "float_literal_id" floatId)

/-- "String or integer literal for each column group" (`ResolvedUnpivotScan`): a literal by itself, not as an expression. -/
def label : Expr → Msg
  | .lit t l e i => literal t l e i
  | _ => default

/-! ## Calls -/

/-- 意味: シグネチャの引数か結果（`FunctionArgumentTypeProto`）。 -/
def sigArg (a : SigArg) : Msg :=
  node "FunctionArgumentTypeProto" (name "kind" a.kind ++ opt "type" (a.type.map ty) ++ int "num_occurrences" a.count ++ opt "options" (a.options.map (·.msg)))

/-- 意味: シグネチャ（`FunctionSignatureProto`）。 -/
def sig (s : Sig) : Msg :=
  node "FunctionSignatureProto" (many "argument" (s.args.map sigArg) ++ one "return_type" (sigArg s.ret) ++ int "context_id" s.context ++ opt "options" (s.options.map (·.msg)))

/-- "If error_mode=SAFE_ERROR_MODE, and if this function call returns a semantic error …, return NULL instead of an error" (`ResolvedFunctionCallBase`).
The arguments stand in their order in `argument_list`. -/
def call (f : Fn) (t : Ty) (args : List Msg) : Msg :=
  node "ResolvedFunctionCallBaseProto" (one "parent" (exprOf t) ++ one "function" (node "FunctionRefProto" (str "name" f.name)) ++ one "signature" (sig f.sig) ++
    many "argument_list" args ++ name "error_mode" (if f.safe then "SAFE_ERROR_MODE" else "DEFAULT_ERROR_MODE"))

/-- "Apply DISTINCT to the stream of input values before calling function"; "Apply IGNORE/RESPECT NULLS filtering to the stream of input values"
(`ResolvedNonScalarFunctionCallBase`). -/
def nonScalar (f : Fn) (t : Ty) (args : List Msg) (distinct : Bool) (nulls : String) : Msg :=
  node "ResolvedNonScalarFunctionCallBaseProto" (one "parent" (call f t args) ++ flag "distinct" distinct ++ name "null_handling_modifier" nulls)

/-- A call of an aggregate or analytic function as an expression. -/
def nonScalarExpr (kind : String) (m : Msg) : Msg :=
  any "AnyResolvedExprProto" "resolved_function_call_base_node" (any "AnyResolvedFunctionCallBaseProto" "resolved_non_scalar_function_call_base_node"
    (any "AnyResolvedNonScalarFunctionCallBaseProto" kind m))

/-- "NULLS_FIRST indicates that NULLS sort prior to non-NULL values, and NULLS_LAST indicates that NULLS sort after non-NULL values" (`ResolvedOrderByItem`). -/
def order (i : OrderItem) : Msg :=
  node "ResolvedOrderByItemProto" (one "column_ref" (colRef i.col i.correlated) ++ flag "is_descending" i.descending ++ name "null_order" i.nulls)

/-- A computed column (`ResolvedComputedColumn`): the column, and the expression it is computed by. -/
def computedOf (c : Col) (e : Msg) : Msg := node "ResolvedComputedColumnProto" (one "column" (col c) ++ one "expr" e)

/-- The computed column of an aggregate or analytic function. -/
def computedCallOf (c : Col) (e : Msg) : Msg :=
  any "AnyResolvedComputedColumnBaseProto" "resolved_computed_column_impl_node"
    (any "AnyResolvedComputedColumnImplProto" "resolved_computed_column_node" (computedOf c e))

/-- The mode STRICT as an argument. -/
def strict : Msg := any "AnyResolvedExprProto" "resolved_literal_node" (literal (.enum bitModeName bitModeFile) (.enum 1) false 0)

/-- "If an aggregate has arguments (x HAVING {MAX/MIN} y), the aggregate will be computed over only the x values in the rows with the maximal/minimal values of y"
(`ResolvedAggregateHavingModifier`). In the tree `args` are the arguments, then `y`, then the keys of ORDER BY, which are written again in `items`.

意味: 集約関数の呼び出し（`ResolvedAggregateFunctionCallProto`）。 -/
def aggregate (f : Fn) (t : Ty) (args : List Msg) (distinct : Bool) (nulls : String) (having : Option String) (items : List OrderItem) (limit : Option Msg) : Msg :=
  let args := args.take (args.length - items.length)
  let own := match having with | none => args | some _ => args.dropLast
  let y := match having with | none => none | some k => args.getLast?.map (k, ·)
  let (f, own, y) : Fn × List Msg × Option (String × Msg) := match y with
    | some (k, m) => if f.name = anyValueName ∧ f.sig.args.length = 2 ∧ .maxBy ∈ R then
        ({ f with name := if k = "MAX" then maxByName else minByName }, own ++ [m], none) else (f, own, y)
    | none => (f, own, y)
  let own := if Agg.takesMode f t then undo R .strictMode (own ++ [strict]) else own
  nonScalarExpr "resolved_aggregate_function_call_node" (node "ResolvedAggregateFunctionCallProto"
    (one "parent" (nonScalar f t own distinct nulls) ++ many "order_by_item_list" (items.map order) ++ opt "limit" limit ++
      opt "having_modifier" (y.map fun y => node "ResolvedAggregateHavingModifierProto" (name "kind" y.1 ++ one "having_expr" y.2))))

/-- "Window frame boundary expression that determines the first/last row of the moving window" (`ResolvedWindowFrameExpr`): `start_expr` the first, `end_expr` the last
("If the window frame is one-sided in the input query, the resolver will generate an implicit ending boundary", `ResolvedWindowFrame`).

意味: 窓関数の呼び出し（`ResolvedAnalyticFunctionCallProto`）。 -/
def analytic (f : Fn) (t : Ty) (args : List Msg) (distinct : Bool) (nulls : String) (frame : Option (String × Msg × Msg)) : Msg :=
  let args := if Agg.takesMode f t then undo R .strictMode (args ++ [strict]) else args
  nonScalarExpr "resolved_analytic_function_call_node" (node "ResolvedAnalyticFunctionCallProto"
    (one "parent" (nonScalar f t args distinct nulls) ++
      opt "window_frame" (frame.map fun w => node "ResolvedWindowFrameProto" (name "frame_unit" w.1 ++ one "start_expr" w.2.1 ++ one "end_expr" w.2.2))))

def boundOf (kind : String) (offset : Option Msg) : Msg :=
  node "ResolvedWindowFrameExprProto" (name "boundary_type" kind ++ opt "expression" offset)

/-! ## Casts -/

/-- "Whether to return NULL if the cast fails. This is set to true for SAFE_CAST"; "The format string specified by the optional FORMAT clause"; "The time zone
expression by the optional AT TIME ZONE clause"; "Type parameters can be specified inside parentheses following the type name" (`ResolvedCast`). -/
def cast (t : Ty) (a : Msg) (safe : Bool) (format zone : Option Msg) (numbers : List (String × List Val)) : Msg :=
  any "AnyResolvedExprProto" "resolved_cast_node" (node "ResolvedCastProto"
    (one "parent" (exprOf t) ++ one "expr" a ++ flag "return_null_on_error" safe ++ opt "format" format ++ opt "time_zone" zone ++
      (match numbers with
        | [] => []
        | ns => one "type_modifiers" (node "TypeModifiersProto" (one "type_parameters" (node "TypeParametersProto" ns))))))

def typeLength (n : Int) : List (String × List Val) := one "string_type_parameters" (node "StringTypeParametersProto" (int "max_length" n))
/-- The precision is the first number of `NUMERIC(5, 2)`, the scale the second one. -/
def typeDigits (p : Int) (s : Option Int) : List (String × List Val) :=
  one "numeric_type_parameters" (node "NumericTypeParametersProto" (int "precision" p ++ (match s with | some s => int "scale" s | none => [])))

end Say

end Flowtract.GoogleSql.Tree
