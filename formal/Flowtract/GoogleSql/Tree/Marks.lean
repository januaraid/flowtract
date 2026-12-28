import Flowtract.GoogleSql.Analyzer.SyntaxKinds
import Flowtract.GoogleSql.Tree.Rule
import Std.Data.DHashMap.Basic

/-!
# Flowtract.GoogleSql.Tree.Marks — what stands where in a statement, from the syntax tree of the parser

The analyzer finds tables and functions without regard to letter case, and it computes casts of constants, some of them otherwise than BigQuery. What was
written is therefore checked (`Tree.Named`, `Tree.Constant`, `Tree.Folded`). The answer about the meaning of a statement gives a place, and this place is not always that of the
name: for `FROM t |> DROP x` it is the whole query. What a name, a call, a constant or a conversion is, and where it ends, is not guessed from the characters here: it is taken from the
syntax tree that the parser of the same analyzer gives for the same text (`Analyzer.scriptRequest`; `Analyzer.Paired` asks for both together). Quotes, escapes, white space and comments
are the parser's business.

**Nothing is dropped.** `nodeKind` sorts every node of the tree. Which fields of a kind can hold a name, a type or a text is computed from the descriptors (`Analyzer.pinnedKinds`), and `settledFields` says for
such a field what it holds. A node with such a field that has no entry there is `unknown`, and so is a node of a kind the descriptors do not have (`content_settled`). An unknown node is never taken for one
that is not there: a name is refused where one stands (`Tree.tableReasons`, `Tree.nameReason`), and for the constants it counts as a conversion (`conversions_unknown`).

The tree itself is not kept. What the checks ask of it (`SyntaxMarks`) is computed once, when the answer is decoded, and stands beside the answer (`withSyntax`, `marks_withSyntax`).

Trusted: that the parser says what is written and where, and that `settledFields` says rightly what a field holds. A kind without such a field holds a value or a conversion only if it is among `literalKinds`,
`conversionKinds` or `typedOnly`.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val Descriptors)
open Flowtract.GoogleSql.Analyzer (bare? shortName isSyntax holdsContent pinnedKinds valueNodes)

/-- The only message in a field. -/
def oneMsg (m : Msg) (f : String) : Option Msg := match m.get? f with
  | some [.msg x] => some x
  | _ => none

/-! ## All nodes of a tree -/

mutual
/-- 意味: メッセージ自身と、どの深さにあるものも含めた、その中のすべてのメッセージ。 -/
def subs : Msg → List Msg
  | .mk t fs => .mk t fs :: subsF fs
def subsF : List (String × List Val) → List Msg
  | [] => []
  | (_, vs) :: rest => subsV vs ++ subsF rest
def subsV : List Val → List Msg
  | [] => []
  | .msg m :: vs => subs m ++ subsV vs
  | _ :: vs => subsV vs
end

/-- 意味: メッセージ `x` が、`m` 自身か、`m` の中の、どこかの深さにあるメッセージであること。 -/
inductive Within (x : Msg) : Msg → Prop
  | self : Within x x
  | field {m y : Msg} {f : String} {vs : List Val} : (f, vs) ∈ m.fields → .msg y ∈ vs → Within x y → Within x m

theorem subsV_mem {x y : Msg} {vs : List Val} (h : .msg y ∈ vs) (hx : x ∈ subs y) : x ∈ subsV vs := by
  induction vs with
  | nil => cases h
  | cons v vs ih =>
    rcases List.mem_cons.1 h with rfl | h1
    · rw [subsV]; exact List.mem_append_left _ hx
    · clear h
      cases v with
      | msg m => rw [subsV]; exact List.mem_append_right _ (ih h1)
      | _ => exact ih h1

theorem subsF_mem {x : Msg} {f : String} {vs : List Val} : ∀ {fs : List (String × List Val)}, (f, vs) ∈ fs → x ∈ subsV vs → x ∈ subsF fs
  | (g, ws) :: rest, h, hx => by
    rw [subsF]
    rcases List.mem_cons.1 h with h | h
    · cases h; exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (subsF_mem h hx)

/-- 題名: どの深さにあるメッセージも、一覧に載る

変数:
* `m` — 木
* `x` — その中のメッセージ -/
theorem subs_all {x m : Msg} (h : Within x m) : x ∈ subs m := by
  induction h with
  | self => cases x; exact List.mem_cons_self
  | @field m y f vs hf hy _ ih =>
    cases m
    exact List.mem_cons_of_mem _ (subsF_mem hf (subsV_mem hy ih))

mutual
theorem subs_within {x : Msg} : ∀ {m : Msg}, x ∈ subs m → Within x m
  | .mk t fs, h => by
    rcases List.mem_cons.1 h with h | h
    · exact h ▸ .self
    · obtain ⟨f, vs, y, h1, h2, h3⟩ := subsF_within h
      exact .field h1 h2 h3
theorem subsF_within {x : Msg} : ∀ {fs : List (String × List Val)}, x ∈ subsF fs → ∃ f vs y, (f, vs) ∈ fs ∧ .msg y ∈ vs ∧ Within x y
  | (f, vs) :: rest, h => by
    rw [subsF] at h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨y, h1, h2⟩ := subsV_within h
      exact ⟨f, vs, y, List.mem_cons_self, h1, h2⟩
    · obtain ⟨g, ws, y, h1, h2⟩ := subsF_within h
      exact ⟨g, ws, y, List.mem_cons_of_mem _ h1, h2⟩
theorem subsV_within {x : Msg} : ∀ {vs : List Val}, x ∈ subsV vs → ∃ y, .msg y ∈ vs ∧ Within x y
  | v :: vs, h => by
    have tail (h : x ∈ subsV vs) : ∃ y, Val.msg y ∈ v :: vs ∧ Within x y := by
      obtain ⟨y, h1, h2⟩ := subsV_within h
      exact ⟨y, List.mem_cons_of_mem _ h1, h2⟩
    cases v with
    | msg m =>
      rw [subsV] at h
      rcases List.mem_append.1 h with h | h
      · exact ⟨m, List.mem_cons_self, subs_within h⟩
      · exact tail h
    | _ => exact tail h
end

/-! ## What the fields hold -/

/-- 意味: 名前、型、文字列を持ちうる項目が、何を持つか。

* `table` — 読むか変えるか作るテーブルの名前。確かめる
* `function` — 呼び出す関数の名前。確かめる
* `model` — 渡すモデルの名前。確かめる
* `value` — 書かれた値。節そのものが一覧に載る
* `type` — 値を変換する先の型。節は変換である
* `object` — 文が作るか、消すか、変えるか、権限を付けるか、書き出すものの名前。その種類（テーブル、ビュー、モデル、スキーマ、索引、関数など）は文が決める。答えのテーブルの走査に当たる所ではないので、ここでは確かめない
* `part` — ほかの節の名前、型、値の一部分。それを持つ節の項目が、何の名前かを決める。式の中のパスは、列か変数を指す
* `label` — 列、別名、変数、引数、窓、制約、オプションなど、テーブルでも関数でもモデルでも型でも値でもないものの名前 -/
inductive FieldUse where
  | table
  | function
  | model
  | value
  | type
  | object
  | part
  | label
  deriving DecidableEq, Repr

/-- **What each field holds, for the statements that are read.** A field that is not here makes its node unknown where it occurs: those of statements and clauses that are not read, such as the
graph of GRAPH_TABLE. `Script.Kinds` lists those too, so that the build stops where a field of the descriptors is in neither list.

意味: 項目が何を持つかの一覧。節の種類（`AST…Proto` の `…`）と、その項目。 -/
def settledFields : List (FieldUse × List (String × List String)) :=
  [(.table,
    [("TablePathExpression", ["path_expr"]), ("TableClause", ["table_path"]), ("PathExpressionWithVersion", ["path_expr"]), ("TableDataSource", ["path_expr"]),
      ("InsertStatement", ["target_path"]), ("UpdateStatement", ["target_path"]), ("DeleteStatement", ["target_path"]), ("MergeStatement", ["target_path"]),
      ("TruncateStatement", ["target_path"]), ("CreateTableStmtBase", ["name", "like_table_name"]), ("CreateViewStatementBase", ["name"]),
      ("CreateIndexStatement", ["table_name"]), ("AlterIndexStatement", ["table_name"])]),
    (.function,
    [("FunctionCall", ["function"]), ("TVF", ["name"])]),
    (.model,
    [("ModelClause", ["model_path"]), ("ModelArg", ["model_path"])]),
    (.value,
    [("StringLiteral", ["string_value"]), ("BytesLiteral", ["bytes_value"])]),
    (.type,
    [("CastExpression", ["type"]), ("RangeLiteral", ["type"]), ("NewConstructor", ["type_name"]), ("BracedNewConstructor", ["type_name"]),
      ("StructBracedConstructor", ["type_name"]), ("TypedBracedConstructor", ["type_name"]), ("StructConstructorWithKeyword", ["struct_type"]),
      ("ArrayConstructor", ["type"]), ("VariableDeclaration", ["type"]), ("FunctionParameter", ["type"]), ("CreateFunctionStatement", ["return_type"]),
      ("SimpleColumnSchema", ["type_name"])]),
    (.object,
    [("DropStatement", ["name"]), ("DropIndexStatement", ["name", "table_name"]), ("AlterStatementBase", ["path"]), ("CreateModelStatement", ["name"]),
      ("ExportModelStatement", ["model_name_path"]), ("CreateSchemaStmtBase", ["name"]), ("GrantStatement", ["target_path"]), ("RevokeStatement", ["target_path"]),
      ("ForeignKeyReference", ["table_name"]), ("FunctionDeclaration", ["name"])]),
    (.part,
    [("PathExpression", ["names"]), ("PathExpressionList", ["path_expression_list"]), ("Identifier", ["id_string"]), ("IdentifierList", ["identifier_list"]),
      ("StringLiteral", ["components"]), ("BytesLiteral", ["components"]), ("StringLiteralComponent", ["string_value"]), ("PrintableLeaf", ["image"]),
      ("SimpleType", ["type_name"]), ("ArrayType", ["element_type"]), ("StructField", ["type"]), ("RangeType", ["element_type"]),
      ("MapType", ["key_type", "value_type"]), ("FunctionType", ["return_type"]), ("FunctionTypeArgList", ["args"]), ("TypeParameterList", ["parameters"]),
      ("TVFSchemaColumn", ["type"]), ("ParseLocationRange", ["filename"])]),
    (.label,
    [("Alias", ["identifier"]), ("AliasedGroupRows", ["alias"]), ("AliasedQuery", ["alias"]), ("IntoAlias", ["identifier"]),
      ("CreateIndexStatement", ["name"]), ("AssignmentFromStruct", ["variables"]), ("SingleAssignment", ["variable"]), ("ExecuteIntoClause", ["identifiers"]), ("ForInStatement", ["variable"]),
      ("VariableDeclaration", ["variable_list"]), ("ParameterExpr", ["name"]), ("SystemVariableExpr", ["path"]),
      ("FunctionParameter", ["name", "templated_parameter_type"]), ("NamedArgument", ["name"]),
      ("NewConstructorArg", ["optional_identifier", "optional_path_expression"]), ("DescriptorColumn", ["name"]), ("ColumnDefinition", ["name"]),
      ("ColumnList", ["identifiers"]), ("ColumnPosition", ["identifier"]), ("ColumnWithOptions", ["name"]), ("InsertColumnItem", ["identifier"]),
      ("PrimaryKeyElement", ["column"]), ("StructColumnField", ["name"]), ("StructField", ["name"]), ("TVFSchemaColumn", ["name"]), ("DotIdentifier", ["name"]),
      ("DotGeneralizedField", ["path"]), ("ReplaceFieldsArg", ["path_expression"]), ("UpdateSetValue", ["path"]), ("StarReplaceItem", ["alias"]),
      ("UsingClause", ["keys"]), ("PipeRenameItem", ["old_name", "new_name"]), ("PipeSetItem", ["column"]), ("UnpivotClause", ["unpivot_output_name_column"]),
      ("RowPatternVariable", ["name"]), ("WindowDefinition", ["name"]), ("WindowSpecification", ["base_window_name"]), ("WithModifier", ["identifier"]),
      ("Label", ["name"]), ("GrantStatement", ["target_type_parts"]), ("RevokeStatement", ["target_type_parts"]),
      ("Privilege", ["privilege_action", "paths"]), ("DropConstraintAction", ["constraint_name"]), ("CheckConstraint", ["constraint_name"]), ("ForeignKey", ["constraint_name"]), ("ForeignKeyColumnAttribute", ["constraint_name"]),
      ("PrimaryKey", ["constraint_name"]), ("HintEntry", ["qualifier", "name"]), ("OptionsEntry", ["name"]),
      ("IntervalExpr", ["date_part_name", "date_part_name_to"]), ("SampleClause", ["sample_method"]), ("SetOperationMetadata", ["op_type"]),
      ("CreateFunctionStmtBase", ["language"]), ("AddStoredColumnAction", ["column_name"]), ("AlterColumnDropDefaultAction", ["column_name"]),
      ("AlterColumnDropGeneratedAction", ["column_name"]), ("AlterColumnDropNotNullAction", ["column_name"]), ("AlterColumnOptionsAction", ["column_name"]),
      ("AlterColumnSetDefaultAction", ["column_name"]), ("AlterColumnSetGeneratedAction", ["column_name"]), ("AlterColumnTypeAction", ["column_name"]),
      ("DropColumnAction", ["column_name"]), ("DropStoredColumnAction", ["column_name"]), ("RenameColumnAction", ["column_name", "new_column_name"])])]

/-- 意味: 種類 `k` の節の項目 `f` が持つもの。一覧に無ければ「なし」。 -/
def fieldUse (k f : String) : Option FieldUse := (settledFields.find? fun x => x.2.any fun y => y.1 == k && y.2.contains f).map (·.1)

/-! ## The kinds of the nodes -/

/-- 意味: 構文木の節の種類。

* `table` — テーブルの名前を書く所を持つ節
* `call` — 関数か表関数の呼び出し
* `literal` — 書かれた値 1 つ
* `conversion` — 型を書いて値を変換する節。`CAST`、`DATE '…'`、型を書いた `STRUCT<…>(…)` と `ARRAY<…>[…]` など
* `carrier` — 中の値を、計算せずにそのまま渡す節。型を書かない `STRUCT(…)`、符号、種類の選択だけを表す節など
* `other` — そのほかの、知っている節
* `unknown` — 記述子に無い種類の節と、何を持つかが分かっていない項目を持つ節 -/
inductive NodeKind where
  | table
  | call
  | literal
  | conversion
  | carrier
  | other
  | unknown
  deriving DecidableEq, Repr

/-- 意味: `u` を持つと決めてある所。節の種類と、その項目。 -/
def placesOf (u : FieldUse) : List (String × String) := (settledFields.filter (·.1 = u)).flatMap fun x => x.2.flatMap fun y => y.2.map (y.1, ·)

/-- 意味: テーブルの名前を書く所。節の種類と、その項目。 -/
def tablePlaces : List (String × String) := placesOf .table

theorem place_listed {k f : String} {u : FieldUse} (h : fieldUse k f = some u) : (k, f) ∈ placesOf u := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  have hs : (x.2.any fun y => y.1 == k && y.2.contains f) = true := List.find?_some (p := fun x : FieldUse × List (String × List String) => x.2.any fun y => y.1 == k && y.2.contains f) hx
  obtain ⟨y, hy, he⟩ := List.any_eq_true.1 hs
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at he
  exact List.mem_flatMap.2 ⟨x, List.mem_filter.2 ⟨List.mem_of_find?_eq_some hx, by simp⟩, List.mem_flatMap.2 ⟨y, hy, List.mem_map.2 ⟨f, he.2, by rw [he.1]⟩⟩⟩

/-- 意味: 書かれた値の節の種類。 -/
def literalKinds : List String := ["StringLiteral", "BytesLiteral", "IntLiteral", "FloatLiteral", "BooleanLiteral", "NullLiteral", "MaxLiteral"]

/-- 意味: 型を書いて値を変換する節の種類。型が書かれたときだけ変換である節は、`typedOnly` にある。 -/
def conversionKinds : List String :=
  ["CastExpression", "DateOrTimeLiteral", "RangeLiteral", "NumericLiteral", "BigNumericLiteral", "JSONLiteral", "IntervalExpr", "NewConstructor", "BracedNewConstructor",
    "StructBracedConstructor", "TypedBracedConstructor"]

/-- 意味: 変換の節のうち、書かれた値そのものであるもの。 -/
def valueKinds : List String := ["DateOrTimeLiteral", "RangeLiteral", "NumericLiteral", "BigNumericLiteral", "JSONLiteral"]

/-- 意味: 型が書かれたときだけ変換である節の種類と、型の項目。`STRUCT(…)` と `[…]` のほか、変数の宣言、関数の引数と結果、列の宣言で、書かれた初めの値や結果が、その型に変換される。 -/
def typedOnly : List (String × String) :=
  [("StructConstructorWithKeyword", "struct_type"), ("ArrayConstructor", "type"), ("VariableDeclaration", "type"), ("FunctionParameter", "type"),
    ("CreateFunctionStatement", "return_type"), ("SimpleColumnSchema", "type_name")]

/-- 意味: 中の値を、計算せずにそのまま渡す節の種類。 -/
def carrierKinds : List String :=
  ["StructConstructorArg", "StructConstructorWithParens", "UnaryExpression", "ExpressionWithAlias", "BracedConstructor", "BracedConstructorField", "BracedConstructorFieldValue",
    "BracedConstructorExtendedExpr", "NewConstructorArg", "SqlFunctionBody", "ColumnSchema"]

/-- The entries of `settledFields` and the lists of kinds say the same: what holds a table, a function, a type or a value is of a kind that is looked at, and each written value is in the list. -/
example : (settledFields.all fun x => x.2.all fun y => match x.1 with
      | .function => y.1 ∈ ["FunctionCall", "TVF"]
      | .value => y.1 ∈ literalKinds
      | .type => y.1 ∈ conversionKinds || y.2.all fun f => (y.1, f) ∈ typedOnly
      | _ => true) = true ∧ valueNodes.all (fun k => k ∈ literalKinds ++ valueKinds) = true ∧ valueKinds.all (· ∈ conversionKinds) = true := by decide +kernel

/-- 意味: 節の種類 1 つについて分かっていること。`typed` は、その項目を持つときだけ変換とみなす、項目の名前。`open_` は、名前、型、文字列を持ちうるのに、何を持つかが `settledFields` に無い項目。 -/
structure KindFacts where
  kind : NodeKind
  typed : Option String := none
  open_ : List String := []
  deriving DecidableEq, Repr

/-- 意味: 固定した記述子にある、型 `t` の、名前、型、文字列を持ちうる項目。構文木の型でなければ「なし」。 -/
def contentFields? (t : String) : Option (List String) := match pinnedKinds.filter (·.1 == shortName t) with
  | [] => none
  | l => some (l.flatMap (·.2))

/-- 意味: 型 `t` の節の、`settledFields` での名前。 -/
def fieldKey (t : String) : String := (bare? "googlesql.AST" t).getD (shortName t)

/-- 意味: 型の名前が `t` である構文木の節の種類。記述子に無い型は `unknown` である。 -/
def kindFacts (t : String) : KindFacts := match contentFields? t with
  | none => { kind := .unknown }
  | some fs =>
    let k := fieldKey t
    { kind :=
        if (bare? "googlesql.AST" t).isNone then if (bare? "googlesql.AnyAST" t).isSome then .carrier else .other
        else if tablePlaces.any (·.1 = k) then .table else if k ∈ ["FunctionCall", "TVF"] then .call else if k ∈ literalKinds then .literal
        else if k ∈ conversionKinds then .conversion else if k ∈ carrierKinds || typedOnly.any (·.1 = k) then .carrier else .other
      typed := if (bare? "googlesql.AST" t).isSome then typedOnly.lookup k else none
      open_ := fs.filter fun f => (fieldUse k f).isNone }

/-- The facts about the types of the pinned build, computed once each: a statement has about as many nodes as characters. -/
private def factTable : Std.DHashMap String fun t => { r // r = Thunk.pure (kindFacts t) } :=
  pinnedKinds.foldl (fun s x => [("googlesql." ++ x.1 ++ "Proto"), x.1].foldl (fun s t => s.insert t ⟨Thunk.mk fun _ => kindFacts t, rfl⟩) s) ∅

private def kindFactsFast (t : String) : KindFacts := match factTable.get? t with
  | some r => r.1.get
  | none => kindFacts t

@[csimp] private theorem kindFacts_fast : @kindFacts = @kindFactsFast := by
  funext t
  unfold kindFactsFast
  split
  · rename_i r _; rw [r.2]; rfl
  · rfl

/-- 意味: 構文木の節 `m` の種類。記述子に無い種類の節と、何を持つかが分かっていない項目（`KindFacts.open_`）を実際に持つ節は、`unknown` である。 -/
def nodeKind (m : Msg) : NodeKind :=
  let k := kindFacts m.type
  if k.open_.any fun f => (m.get? f).isSome then .unknown else if k.typed.any fun f => (m.get? f).isSome then .conversion else k.kind

/-- 題名: 構文木の節が、名前、型、文字列を持ちうる項目を持てば、その項目が何を持つかは決めてあるか、節は知らない種類として扱われる

「持ちうる項目」は、答えを読むのに使う記述子から計算する。人が選んだ一覧ではない。

変数:
* `ds` — 答えを読むのに使う記述子
* `d` — その中の、構文木の型 1 つ
* `f` — その項目
* `m` — その型の節 -/
theorem content_settled {ds : Descriptors} (hp : ds.syntaxKinds = pinnedKinds) {d : Proto.MsgDesc} (hd : d ∈ ds.messages.toList) (hs : isSyntax d.name = true)
    {f : Proto.FieldDesc} (hf : f ∈ d.fields.toList) (hc : holdsContent d.name f = true) {m : Msg} (hm : m.type = d.name) (hv : (m.get? f.name).isSome = true) :
    nodeKind m = .unknown ∨ ∃ h, fieldUse (fieldKey m.type) f.name = some h := by
  cases h : fieldUse (fieldKey m.type) f.name with
  | some w => exact .inr ⟨w, rfl⟩
  | none =>
    refine .inl ?_
    have h1 : (shortName d.name, (d.fields.toList.filter (holdsContent d.name)).map (·.name)) ∈ pinnedKinds := by
      rw [← hp]; exact List.mem_map.2 ⟨d, List.mem_filter.2 ⟨hd, hs⟩, rfl⟩
    have h2 : _ ∈ pinnedKinds.filter (·.1 == shortName m.type) := List.mem_filter.2 ⟨h1, by simp [hm]⟩
    have h3 : f.name ∈ (kindFacts m.type).open_ := by
      unfold kindFacts contentFields?
      split
      · rename_i e; split at e
        · rename_i e1; rw [e1] at h2; cases h2
        · cases e
      · rename_i fs e
        split at e
        · cases e
        · cases e
          exact List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨_, h2, List.mem_map.2 ⟨f, List.mem_filter.2 ⟨hf, hc⟩, rfl⟩⟩, by rw [h]; rfl⟩
    unfold nodeKind
    exact ite_eq_left (List.any_eq_true.2 ⟨_, h3, hv⟩)

/-! ## The nodes that count -/

/-- 意味: 構文木 `s` の、名前、呼び出し、書かれた値、変換と、知らない節の一覧。 -/
def syntaxNodes (s : Msg) : List (NodeKind × Msg) := ((subs s).map fun x => (nodeKind x, x)).filter fun x => x.1 ≠ .other && x.1 ≠ .carrier

/-- 題名: 構文木のどの節も、一覧に載っているか、名前も値も変換も持たないと分かっている節である

知らない種類の節は、必ず一覧に載る。

変数:
* `s` — 構文木
* `x` — その中の、どの深さかにある節 -/
theorem nodes_all {s x : Msg} (h : Within x s) : (nodeKind x, x) ∈ syntaxNodes s ∨ nodeKind x = .other ∨ nodeKind x = .carrier := by
  by_cases h1 : nodeKind x = .other
  · exact .inr (.inl h1)
  · by_cases h2 : nodeKind x = .carrier
    · exact .inr (.inr h2)
    · exact .inl (List.mem_filter.2 ⟨List.mem_map.2 ⟨x, subs_all h, rfl⟩, by simp [h1, h2]⟩)

theorem nodes_within {s x : Msg} {k : NodeKind} (h : (k, x) ∈ syntaxNodes s) : k = nodeKind x ∧ Within x s := by
  obtain ⟨y, hy, he⟩ := List.mem_map.1 (List.mem_filter.1 h).1
  cases he
  exact ⟨rfl, subs_within hy⟩

/-! ## Places -/

/-- A place inside another one.

意味: 場所 `q` が、場所 `p` の中にあること。 -/
def insideOf (q p : Nat × Nat) : Bool := decide (p.1 ≤ q.1) && decide (q.2 ≤ p.2)

/-- 意味: 構文木の節の、文の中での場所（バイト）。節自身か、その親の部分に書かれている。`fuel` は、たどる数。 -/
def placeIn : (fuel : Nat) → Msg → Option (Nat × Nat)
  | 0, _ => none
  | n + 1, m => match oneMsg m "parse_location_range" with
    | some r => match r.get? "start", r.get? "end" with
      | some [.int a], some [.int b] => if 0 ≤ a ∧ a ≤ b then some (a.toNat, b.toNat) else none
      | _, _ => none
    | none => (oneMsg m "parent").bind (placeIn n)

/-- 意味: 構文木の節の場所。種類の選択だけを表す節では、選ばれた節の場所。 -/
def nodePlace (m : Msg) : Option (Nat × Nat) := match m with
  | .mk _ [(f, [.msg x])] => if f = "parent" then placeIn 16 m else placeIn 16 x
  | _ => placeIn 16 m

/-! ## Names -/

/-- 意味: 名前の部分を、`.` でつないだもの。引用符とエスケープは、構文解析で除かれている。例: `` `p.raw`. t `` では `p.raw.t`。 -/
def writtenPath (m : Msg) : Option String :=
  let path := (oneMsg m "ast_path_expression_node").getD m
  match (path.get? "names").getD [] with
  | [] => none
  | vs => (vs.mapM fun (v : Val) => match v with | .msg x => (match x.get? "id_string" with | some [.str s] => some s | _ => none) | _ => none).map (".".intercalate ·)

/-- 意味: 書かれた名前 1 つ。`name` は、名前（`writtenPath`）。読めなければ「なし」。`place` は、その場所。 -/
structure WrittenName where
  name : Option String
  place : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- 意味: 項目の値 1 つに書かれた名前。 -/
def nameIn : Val → WrittenName
  | .msg p => ⟨writtenPath p, nodePlace p⟩
  | _ => ⟨none, none⟩

/-- 意味: 節 `x` の、項目 `f` に書かれた名前。 -/
def namesAt (x : Msg) (f : String) : List WrittenName := ((x.get? f).getD []).map nameIn

/-- 意味: 構文木の節の一覧 `ks` に書かれた、テーブルの名前のすべて。読む所のほか、行を変える文の対象、新しいテーブルの名前、LIKE の元も含む。WITH 句の名前を読む所も含む。 -/
def tablesAmong (ks : List (NodeKind × Msg)) : List WrittenName := ks.flatMap fun x =>
  if x.1 = .table then (tablePlaces.filter fun p => bare? "googlesql.AST" x.2.type = some p.1).flatMap fun p => namesAt x.2 p.2 else []


/-- 意味: 構文木の節の一覧 `ks` に書かれた、`CREATE TABLE … LIKE` の元のテーブルの名前。 -/
def likesAmong (ks : List (NodeKind × Msg)) : List WrittenName := ks.flatMap fun x =>
  if x.1 = .table && x.2.type = "googlesql.ASTCreateTableStmtBaseProto" then namesAt x.2 "like_table_name" else []

/-- 意味: 書かれた呼び出し 1 つ。`name` は関数の名前、`models` は、引数に `MODEL` と書いて渡すモデルの名前。 -/
structure WrittenCall extends WrittenName where
  models : List (Option String)
  deriving DecidableEq, Repr

/-- 意味: 呼び出しの節 `x` の引数に書かれた、モデルの名前。 -/
def writtenModels (x : Msg) : List (Option String) :=
  (((x.get? "argument_entries").getD []).filterMap fun (v : Val) => match v with
    | .msg a => (oneMsg a "model_clause").map fun c => (oneMsg c "model_path").bind writtenPath
    | _ => none) ++
  (((x.get? "arguments").getD []).filterMap fun (v : Val) => match v with
    | .msg a => (oneMsg a "ast_model_arg_node").map fun c => (oneMsg c "model_path").bind writtenPath
    | _ => none)

/-- 意味: 呼び出しの節 `x` に書かれた名前とモデル。場所は、呼び出しの全体の場所。 -/
def callNode (x : Msg) : WrittenCall :=
  ⟨⟨(oneMsg x (if x.type = "googlesql.ASTTVFProto" then "name" else "function")).bind writtenPath, nodePlace x⟩, writtenModels x⟩

/-- 意味: 構文木の節の一覧 `ks` に書かれた、関数と表関数の呼び出しのすべて。 -/
def callsAmong (ks : List (NodeKind × Msg)) : List WrittenCall := ks.filterMap fun x => if x.1 = .call then some (callNode x.2) else none

/-- 意味: 場所 `p` の中にありうるもの。場所の分からないものも含む。 -/
def mayStandIn (p : Nat × Nat) (q : Option (Nat × Nat)) : Bool := q.all (insideOf · p)

/-! ## Conversions of written values -/

mutual
/-- 意味: 節 `m` が、書かれた値か、計算をせずに中の値をそのまま渡す節で、その先に書かれた値があること。知らない節にも、書かれた値がありうるとみる。 -/
def givesLiteral : Msg → Bool
  | .mk t fs => match nodeKind (.mk t fs) with
    | .literal | .unknown => true
    | .conversion => (bare? "googlesql.AST" t).any (· ∈ valueKinds) || givesLiteralF fs
    | .carrier => givesLiteralF fs
    | _ => false
def givesLiteralF : List (String × List Val) → Bool
  | [] => false
  | (_, vs) :: rest => givesLiteralV vs || givesLiteralF rest
def givesLiteralV : List Val → Bool
  | [] => false
  | .msg m :: vs => givesLiteral m || givesLiteralV vs
  | _ :: vs => givesLiteralV vs
end

/-- 意味: 節 `x`（種類 `k`）が、書かれた値を変換しうること。変換の節で、その値が関数や列の計算を経ていないもの（`givesLiteral`）と、知らない節。 -/
def convertsLiteral (k : NodeKind) (x : Msg) : Bool := k = .unknown || k = .conversion && givesLiteral x

/-! ## What the checks ask of a syntax tree -/

/-- 意味: 構文木について、検査が見るもののすべて。

* `tables` — 書かれたテーブルの名前。読む所のほか、行を変える文の対象、新しいテーブルの名前、LIKE の元、WITH 句の名前を読む所も含む
* `likes` — `CREATE TABLE … LIKE` の元のテーブルの名前
* `calls` — 関数と表関数の呼び出し
* `unknown` — 知らない種類の節の、種類の名前と場所
* `conversions` — 書かれた値を変換しうる節（`convertsLiteral`）の場所 -/
structure SyntaxMarks where
  tables : List WrittenName := []
  likes : List WrittenName := []
  calls : List WrittenCall := []
  unknown : List (String × Option (Nat × Nat)) := []
  conversions : List (Option (Nat × Nat)) := []
  deriving DecidableEq, Repr

/-- 意味: 構文木 `s` の `SyntaxMarks`。 -/
def marksOf (s : Msg) : SyntaxMarks :=
  let ks := syntaxNodes s
  { tables := tablesAmong ks
    likes := likesAmong ks
    calls := callsAmong ks
    unknown := ks.filterMap fun x => if x.1 = .unknown then some (x.2.type, nodePlace x.2) else none
    conversions := ks.filterMap fun x => if convertsLiteral x.1 x.2 then some (nodePlace x.2) else none }

/-- 題名: 知らない種類の節は、一覧に載る

変数:
* `s` — 構文木
* `x` — その中の節 -/
theorem unknown_all {s x : Msg} (h : Within x s) (hu : nodeKind x = .unknown) : (x.type, nodePlace x) ∈ (marksOf s).unknown := by
  rcases nodes_all h with h1 | h1 | h1
  · exact List.mem_filterMap.2 ⟨_, h1, by simp [hu]⟩
  · rw [hu] at h1; cases h1
  · rw [hu] at h1; cases h1

theorem unknown_nil {s : Msg} (h : ∀ x, Within x s → nodeKind x ≠ .unknown) : (marksOf s).unknown = [] := by
  refine List.filterMap_eq_nil_iff.2 fun ⟨k, x⟩ hx => ?_
  obtain ⟨rfl, hw⟩ := nodes_within hx
  simp [h x hw]

/-- 題名: 知らない種類の節は、書かれた値を変換しうるものとして数える

変数:
* `s` — 構文木
* `x` — その中の節 -/
theorem conversions_unknown {s x : Msg} (h : Within x s) (hu : nodeKind x = .unknown) : nodePlace x ∈ (marksOf s).conversions := by
  rcases nodes_all h with h1 | h1 | h1
  · exact List.mem_filterMap.2 ⟨_, h1, by simp [convertsLiteral, hu]⟩
  · rw [hu] at h1; cases h1
  · rw [hu] at h1; cases h1

/-- 題名: 書かれた値を変換する節は、どれも数える

変数:
* `s` — 構文木
* `x` — その中の、変換の節 -/
theorem conversions_all {s x : Msg} (h : Within x s) (hc : nodeKind x = .conversion) (hg : givesLiteral x = true) : nodePlace x ∈ (marksOf s).conversions := by
  rcases nodes_all h with h1 | h1 | h1
  · exact List.mem_filterMap.2 ⟨_, h1, by simp [convertsLiteral, hc, hg]⟩
  · rw [hc] at h1; cases h1
  · rw [hc] at h1; cases h1

/-! ## Beside the answer -/

private def putText : Option String → List Val
  | none => []
  | some s => [.str s]
private def getText : List Val → Option String
  | [.str s] => some s
  | _ => none
private def putPlace : Option (Nat × Nat) → List Val
  | none => []
  | some p => [.int p.1, .int p.2]
private def getPlace : List Val → Option (Nat × Nat)
  | [.int a, .int b] => some (a.toNat, b.toNat)
  | _ => none
private def putCall (c : WrittenCall) : Val := .msg (.mk "" [("name", putText c.name), ("place", putPlace c.place), ("models", c.models.map fun x => .msg (.mk "" [("name", putText x)]))])
private def getCall : Val → WrittenCall
  | .msg (.mk _ [(_, n), (_, p), (_, l)]) => ⟨⟨getText n, getPlace p⟩, l.map fun | .msg (.mk _ [(_, n)]) => getText n | _ => none⟩
  | _ => ⟨⟨none, none⟩, []⟩
private def putName (n : WrittenName) : Val := .msg (.mk "" [("name", putText n.name), ("place", putPlace n.place)])
private def getName : Val → WrittenName
  | .msg (.mk _ [(_, n), (_, p)]) => ⟨getText n, getPlace p⟩
  | _ => ⟨none, none⟩
private def putUnknown (x : String × Option (Nat × Nat)) : Val := .msg (.mk "" [("name", [.str x.1]), ("place", putPlace x.2)])
private def getUnknown : Val → String × Option (Nat × Nat)
  | .msg (.mk _ [(_, n), (_, p)]) => ((getText n).getD "", getPlace p)
  | _ => ("", none)
private def putSpot (p : Option (Nat × Nat)) : Val := .msg (.mk "" [("place", putPlace p)])
private def getSpot : Val → Option (Nat × Nat)
  | .msg (.mk _ [(_, p)]) => getPlace p
  | _ => none

private theorem text_back (s : Option String) : getText (putText s) = s := by cases s <;> rfl
private theorem place_back (p : Option (Nat × Nat)) : getPlace (putPlace p) = p := by cases p <;> rfl
private theorem all_back {α β : Type} {f : α → β} {g : β → α} (h : ∀ x, g (f x) = x) (l : List α) : (l.map f).map g = l := by
  rw [List.map_map]; exact (List.map_congr_left (g := id) fun x _ => h x).trans (List.map_id l)

/-- 意味: `SyntaxMarks` を、答えに添えるメッセージの形にしたもの。 -/
def SyntaxMarks.write (k : SyntaxMarks) : Msg := .mk "flowtract.Marks"
  [("tables", k.tables.map putName), ("likes", k.likes.map putName), ("calls", k.calls.map putCall), ("unknown", k.unknown.map putUnknown), ("conversions", k.conversions.map putSpot)]

private theorem within_leaf {x m : Msg} (hm : ∀ f vs, (f, vs) ∈ m.fields → ∀ y, .msg y ∉ vs) (h : Within x m) : x = m := by
  cases h with
  | self => rfl
  | field hf hv _ => exact absurd hv (hm _ _ hf _)
private theorem pair_leaf {t : String} {a b : String × List Val} (ha : ∀ y, .msg y ∉ a.2) (hb : ∀ y, .msg y ∉ b.2) : ∀ f vs, (f, vs) ∈ (Msg.mk t [a, b]).fields → ∀ y, .msg y ∉ vs := by
  intro f vs h
  rcases List.mem_cons.1 h with rfl | h
  · exact ha
  · cases List.mem_singleton.1 h; exact hb
private theorem text_leaf (s : Option String) (y : Msg) : .msg y ∉ putText s := by cases s <;> simp [putText]
private theorem place_leaf (p : Option (Nat × Nat)) (y : Msg) : .msg y ∉ putPlace p := by cases p <;> simp [putPlace]

/-- No message of the marks has the type of a message of the analyzer. -/
theorem write_types {x : Msg} {k : SyntaxMarks} (h : Within x k.write) : x.type = "flowtract.Marks" ∨ x.type = "" := by
  cases h with
  | self => exact .inl rfl
  | field hf hv h =>
    refine .inr ?_
    simp only [SyntaxMarks.write, Msg.fields, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hf
    rcases hf with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> obtain ⟨n, -, e⟩ := List.mem_map.1 hv
    · cases e; rw [within_leaf (pair_leaf (text_leaf _) (place_leaf _)) h]; rfl
    · cases e; rw [within_leaf (pair_leaf (text_leaf _) (place_leaf _)) h]; rfl
    · cases e
      cases h with
      | self => rfl
      | field hf hv h =>
        simp only [Msg.fields, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hf
        rcases hf with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact absurd hv (text_leaf _ _)
        · exact absurd hv (place_leaf _ _)
        · obtain ⟨_, -, e⟩ := List.mem_map.1 hv
          cases e; rw [within_leaf (fun f vs hf => by cases List.mem_singleton.1 hf; exact text_leaf _) h]; rfl
    · cases e; rw [within_leaf (pair_leaf (by simp) (place_leaf _)) h]; rfl
    · cases e; rw [within_leaf (fun f vs hf => by cases List.mem_singleton.1 hf; exact place_leaf _) h]; rfl

/-- 意味: `SyntaxMarks.write` の形のメッセージを、`SyntaxMarks` に戻したもの。 -/
def SyntaxMarks.read : Msg → SyntaxMarks
  | .mk _ [(_, t), (_, l), (_, c), (_, u), (_, v)] => ⟨t.map getName, l.map getName, c.map getCall, u.map getUnknown, v.map getSpot⟩
  | _ => {}

theorem SyntaxMarks.read_write (k : SyntaxMarks) : SyntaxMarks.read k.write = k := by
  obtain ⟨t, l, c, u, v⟩ := k
  have hn (n : WrittenName) : getName (putName n) = n := by simp [getName, putName, text_back, place_back]
  have hc (c : WrittenCall) : getCall (putCall c) = c := by
    simp only [getCall, putCall, text_back, place_back]
    simp [List.map_map, Function.comp_def, text_back]
  simp only [write, read, all_back hn, all_back hc]
  rw [all_back (fun x => by simp [getUnknown, putUnknown, getText, place_back]), all_back (fun x => by simp [getSpot, putSpot, place_back])]

/-- The name of the field that holds the `SyntaxMarks` of the syntax tree beside the answer of the analyzer (`Analyzer.Paired`). -/
def syntaxField : String := "flowtract_syntax"

/-- 意味: 答え `m` に、構文木 `s` について検査が見るもの（`marksOf`）を添えたもの。 -/
def withSyntax (m s : Msg) : Msg := .mk m.type (m.fields.filter (·.1 ≠ syntaxField) ++ [(syntaxField, [.msg (marksOf s).write])])

/-- 意味: 解析器の答え `m` に添えた、同じ文字列の構文木の `SyntaxMarks`。 -/
def marks (m : Msg) : SyntaxMarks := ((oneMsg m syntaxField).map SyntaxMarks.read).getD {}

/-- 意味: 答え `m` の文に書かれた、テーブルの名前のすべて。読む所のほか、行を変える文の対象、新しいテーブルの名前、LIKE の元も含む。WITH 句の名前を読む所も含む。 -/
def writtenTables (m : Msg) : List WrittenName := (marks m).tables

/-- 意味: 答え `m` の文に書かれた、`CREATE TABLE … LIKE` の元のテーブルの名前。 -/
def writtenLikes (m : Msg) : List WrittenName := (marks m).likes

/-- 意味: 答え `m` の文の、書かれた値を変換しうる節（`convertsLiteral`）の場所。 -/
def conversions (m : Msg) : List (Option (Nat × Nat)) := (marks m).conversions

/-- 意味: 答え `m` の文に書かれた、関数と表関数の呼び出しのすべて。場所は、呼び出しの全体の場所。 -/
def writtenCalls (m : Msg) : List WrittenCall := (marks m).calls

/-- 題名: 構文木を添えた答えからは、構文木について検査が見るものが、そのまま得られる

変数:
* `m` — 解析器の答え
* `s` — 同じ文字列の構文木 -/
theorem marks_withSyntax (m s : Msg) : marks (withSyntax m s) = marksOf s := by
  have h : (withSyntax m s).get? syntaxField = some [.msg (marksOf s).write] := by
    have (l : List (String × List Val)) (v : List Val) : (l.filter (·.1 ≠ syntaxField) ++ [(syntaxField, v)]).lookup syntaxField = some v := by
      induction l with
      | nil => simp
      | cons x l ih =>
        obtain ⟨f, w⟩ := x
        by_cases hf : f = syntaxField
        · simpa [hf] using ih
        · rw [List.filter_cons_of_pos (by simpa using hf), List.cons_append, List.lookup_cons, beq_eq_false_iff_ne.2 (Ne.symm hf)]
          exact ih
    exact this _ _
  unfold marks oneMsg
  rw [h]
  exact SyntaxMarks.read_write _

/-- 意味: 場所 `p` の中にありうる、知らない種類の節の、種類の名前。`us` は、知らない種類の節の一覧（`SyntaxMarks.unknown`）。 -/
def unknownIn (us : List (String × Option (Nat × Nat))) (p : Nat × Nat) : List String := us.filterMap fun x => if mayStandIn p x.2 then some x.1 else none

end Flowtract.GoogleSql.Tree
