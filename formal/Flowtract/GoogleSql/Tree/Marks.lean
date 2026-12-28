import Flowtract.GoogleSql.Lex
import Std.Data.DHashMap.Basic
import Flowtract.GoogleSql.Tree.Rule

/-!
# Flowtract.GoogleSql.Tree.Marks — what stands where in a statement, from the syntax tree of the parser

The analyzer finds tables and functions without regard to letter case, and it computes casts of constants, some of them otherwise than BigQuery. What was
written is therefore checked (`Tree.Named`, `Tree.Constant`, `Tree.Folded`). The answer about the meaning of a statement gives a place, and this place is not always that of the
name: for `FROM t |> DROP x` it is the whole query. What a name, a call, a constant or a conversion is, and where it ends, is not guessed from the characters here: it is taken from the
syntax tree that the parser of the same analyzer gives for the same text (`Analyzer.scriptRequest`; `Analyzer.Paired` asks for both together). Quotes, escapes, white space and comments
are the parser's business.

**Nothing is dropped.** `nodeKind` sorts every node of the tree. The kinds of the pinned descriptors are listed here one by one; a kind that is not in the list is `unknown`, and an
unknown node is never taken for one that is not there: it is in the table (`marks_all`), a name is refused where one stands (`Tree.tableReasons`, `Tree.nameReason`), and for the constants it counts
as a conversion (`conversions_unknown`).

Trusted: that the parser says what is written and where, and that the kinds listed as `other` hold no name of a table that a query reads, no call, no constant and no conversion.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)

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

/-! ## The kinds of the nodes -/

/-- 意味: 構文木の節の種類。

* `table` — テーブルの名前を書く所を持つ節
* `call` — 関数か表関数の呼び出し
* `literal` — 書かれた値 1 つ
* `conversion` — 型を書いて値を変換する節。`CAST`、`DATE '…'`、型を書いた `STRUCT<…>(…)` と `ARRAY<…>[…]` など
* `carrier` — 中の値を、計算せずにそのまま渡す節。型を書かない `STRUCT(…)`、符号、種類の選択だけを表す節など
* `other` — そのほかの、知っている節
* `unknown` — ここに挙げていない節 -/
inductive NodeKind where
  | table
  | call
  | literal
  | conversion
  | carrier
  | other
  | unknown
  deriving DecidableEq, Repr

/-- 意味: テーブルの名前を書く所。節の種類と、その項目。 -/
def tablePlaces : List (String × String) :=
  [("TablePathExpression", "path_expr"), ("TableClause", "table_path"), ("PathExpressionWithVersion", "path_expr"), ("TableDataSource", "path_expr"),
    ("InsertStatement", "target_path"), ("UpdateStatement", "target_path"), ("DeleteStatement", "target_path"), ("MergeStatement", "target_path"),
    ("TruncateStatement", "target_path"), ("CreateTableStmtBase", "name"), ("CreateTableStmtBase", "like_table_name")]

/-- 意味: 書かれた値の節の種類。 -/
def literalKinds : List String := ["StringLiteral", "BytesLiteral", "IntLiteral", "FloatLiteral", "BooleanLiteral", "NullLiteral", "MaxLiteral"]

/-- 意味: 型を書いて値を変換する節の種類。`STRUCT(…)` と `[…]` の節は、型が書かれたときだけ変換である（`typedOnly`）。 -/
def conversionKinds : List String :=
  ["CastExpression", "DateOrTimeLiteral", "RangeLiteral", "NumericLiteral", "BigNumericLiteral", "JSONLiteral", "IntervalExpr", "NewConstructor", "BracedNewConstructor",
    "StructBracedConstructor", "TypedBracedConstructor"]

/-- 意味: 変換の節のうち、書かれた値そのものであるもの。 -/
def valueKinds : List String := ["DateOrTimeLiteral", "RangeLiteral", "NumericLiteral", "BigNumericLiteral", "JSONLiteral"]

/-- 意味: 型が書かれたときだけ変換である節の種類と、型の項目。 -/
def typedOnly : List (String × String) := [("StructConstructorWithKeyword", "struct_type"), ("ArrayConstructor", "type")]

/-- 意味: 中の値を、計算せずにそのまま渡す節の種類。 -/
def carrierKinds : List String :=
  ["StructConstructorArg", "StructConstructorWithParens", "UnaryExpression", "ExpressionWithAlias", "BracedConstructor", "BracedConstructorField", "BracedConstructorFieldValue",
    "BracedConstructorExtendedExpr", "NewConstructorArg"]

/-- 意味: 種類の選択だけを表す節（`AnyAST…`）の種類。 -/
def choiceKinds : List String :=
  ["AlterAction", "AlterStatementBase", "BreakContinueStatement", "ColumnAttribute", "ColumnSchema", "CreateFunctionStmtBase", "CreateSchemaStmtBase",
    "CreateStatement", "CreateTableStmtBase", "CreateViewStatementBase", "DdlStatement", "DropIndexStatement", "ElementTypeColumnSchema", "Expression",
    "GeneralizedPathExpression", "GqlCallBase", "GqlOperator", "GqlRemoveItem", "GqlSetItem", "GraphElementPattern", "GraphInsertElementPattern",
    "GraphLabelExpression", "GraphPathBase", "Leaf", "LoopStatement", "ParameterExprBase", "PipeOperator", "PostfixTableOperator", "PrintableLeaf", "Quantifier",
    "QueryExpression", "RowPatternExpression", "ScriptStatement", "Statement", "TableConstraint", "TableDataSource", "TableElement", "TableExpression",
    "TransactionMode", "Type"]

/-- 意味: 記述子にある、残りのすべての節の種類。 -/
def otherKinds : List String :=
  ["AbortBatchStatement", "AddColumnAction", "AddConstraintAction", "AddStoredColumnAction", "AddSubEntityAction", "AddToRestricteeListClause", "AddTtlAction",
    "AfterMatchSkipClause", "Alias", "AliasedGroupRows", "AliasedQuery", "AliasedQueryExpression", "AliasedQueryList", "AliasedQueryModifiers", "AlignOperator",
    "AlignOriginExpression", "AlignWithinBoundExpr", "AlignWithinClause", "AlterAction", "AlterActionList", "AlterAllRowAccessPoliciesStatement",
    "AlterApproxViewStatement", "AlterColumnDropDefaultAction", "AlterColumnDropGeneratedAction", "AlterColumnDropNotNullAction", "AlterColumnOptionsAction",
    "AlterColumnSetDefaultAction", "AlterColumnSetGeneratedAction", "AlterColumnTypeAction", "AlterConnectionStatement", "AlterConstraintEnforcementAction",
    "AlterConstraintSetOptionsAction", "AlterDataPolicyStatement", "AlterDatabaseStatement", "AlterEntityStatement", "AlterExternalSchemaStatement",
    "AlterIndexStatement", "AlterMaterializedViewStatement", "AlterModelStatement", "AlterPrivilegeRestrictionStatement", "AlterRowAccessPolicyStatement",
    "AlterSchemaStatement", "AlterSequenceStatement", "AlterStatementBase", "AlterSubEntityAction", "AlterTableStatement", "AlterViewStatement",
    "AnalyticFunctionCall", "AnalyzeStatement", "AndExpr", "AnySomeAllOp", "ArrayColumnSchema", "ArrayElement", "ArrayType", "AssertRowsModified", "AssertStatement",
    "AssignmentFromStruct", "AtVersionClause", "AuxLoadDataFromFilesOptionsList", "AuxLoadDataPartitionsClause", "AuxLoadDataStatement", "BeginEndBlock",
    "BeginStatement", "BetweenExpression", "BinaryExpression", "BitwiseShiftExpression", "BoundedQuantifier", "BracedConstructorLhs", "BreakContinueStatement",
    "BreakStatement", "BytesLiteralComponent", "CallStatement", "CaseNoValueExpression", "CaseStatement", "CaseValueExpression", "CheckConstraint",
    "ClampedBetweenModifier", "CloneDataSource", "CloneDataSourceList", "CloneDataStatement", "ClusterBy", "Collate", "ColumnAttribute", "ColumnAttributeList",
    "ColumnDefinition", "ColumnList", "ColumnListSpec", "ColumnPosition", "ColumnSchema", "ColumnWithOptions", "ColumnWithOptionsList", "CommitStatement",
    "ConcatExpr", "ConnectionClause", "ConnectionKeyValuePair", "ContextShiftClause", "ContinueStatement", "CopyDataSource", "CreateApproxViewStatement",
    "CreateConnectionStatement", "CreateConstantStatement", "CreateDataPolicyStatement", "CreateDatabaseStatement", "CreateEntityStatement",
    "CreateExternalSchemaStatement", "CreateExternalTableStatement", "CreateFunctionStatement", "CreateFunctionStmtBase", "CreateIndexStatement",
    "CreateLiveTableStatement", "CreateLocalityGroupStatement", "CreateMaterializedViewStatement", "CreateModelStatement", "CreatePrivilegeRestrictionStatement",
    "CreateProcedureStatement", "CreatePropertyGraphStatement", "CreatePropertyGraphTypeStatement", "CreateRowAccessPolicyStatement", "CreateSchemaStatement",
    "CreateSchemaStmtBase", "CreateSequenceStatement", "CreateSnapshotStatement", "CreateSnapshotTableStatement", "CreateStatement", "CreateTableFunctionStatement",
    "CreateTableStatement", "CreateViewStatement", "CreateViewStatementBase", "Cube", "DdlStatement", "DefaultLiteral", "DefineMacroStatement", "DefineTableStatement",
    "DeleteUsingClause", "DescribeStatement", "Descriptor", "DescriptorColumn", "DescriptorColumnList", "DotGeneralizedField", "DotIdentifier", "DotStar",
    "DotStarWithModifiers", "DropAiIndexStatement", "DropAllRowAccessPoliciesStatement", "DropColumnAction", "DropConstraintAction", "DropEntityStatement",
    "DropFunctionStatement", "DropIndexStatement", "DropMaterializedViewStatement", "DropPrimaryKeyAction", "DropPrivilegeRestrictionStatement",
    "DropRowAccessPolicyStatement", "DropSearchIndexStatement", "DropSnapshotTableStatement", "DropStatement", "DropStoredColumnAction", "DropSubEntityAction",
    "DropTableFunctionStatement", "DropTtlAction", "DropVectorIndexStatement", "ElementTypeColumnSchema", "ElseifClause", "ElseifClauseList", "EmptyRowPattern",
    "EstimatorFunctionCall", "ExceptionHandler", "ExceptionHandlerList", "ExecuteImmediateStatement", "ExecuteIntoClause", "ExecuteUsingArgument",
    "ExecuteUsingClause", "ExplainStatement", "ExportDataStatement", "ExportMetadataStatement", "ExportModelStatement", "Expression", "ExpressionList",
    "ExpressionSubquery", "ExpressionWithOptAlias", "ExtractExpression", "FilterUsingClause", "FixedQuantifier", "ForInStatement", "ForVersionClause", "ForeignKey",
    "ForeignKeyActions", "ForeignKeyColumnAttribute", "ForeignKeyReference", "FormatClause", "FromClause", "FromQuery", "FunctionDeclaration", "FunctionParameter",
    "FunctionParameters", "FunctionRefArg", "FunctionType", "FunctionTypeArgList", "GeneralizedPathExpression", "GeneratedColumnInfo", "GqlCallBase", "GqlDelete",
    "GqlDeleteItem", "GqlFilter", "GqlFor", "GqlGraphPatternQuery", "GqlInlineSubqueryCall", "GqlInsert", "GqlLet", "GqlLetVariableDefinition",
    "GqlLetVariableDefinitionList", "GqlLinearOpsQuery", "GqlMatch", "GqlNamedCall", "GqlOperator", "GqlOperatorList", "GqlOrderByAndPage", "GqlPage", "GqlPageLimit",
    "GqlPageOffset", "GqlQuery", "GqlRemove", "GqlRemoveItem", "GqlRemoveLabelItem", "GqlRemovePropertyItem", "GqlReturn", "GqlSample", "GqlSet",
    "GqlSetAllPropertiesItem", "GqlSetItem", "GqlSetLabelItem", "GqlSetOperation", "GqlSetPropertyItem", "GqlWith", "GrantStatement", "GrantToClause", "GranteeList",
    "GraphClause", "GraphDerivedProperty", "GraphDerivedPropertyList", "GraphDynamicLabel", "GraphDynamicProperties", "GraphEdgePattern", "GraphElementLabel",
    "GraphElementLabelAndProperties", "GraphElementLabelAndPropertiesList", "GraphElementPattern", "GraphElementPatternFiller", "GraphElementTable",
    "GraphElementTableList", "GraphElementType", "GraphElementTypeList", "GraphInlinedEdgeDefinition", "GraphInsertEdgePattern", "GraphInsertElementPattern",
    "GraphInsertElementPatternFiller", "GraphInsertNodePattern", "GraphInsertPathPattern", "GraphIsLabeledPredicate", "GraphLabelExpression", "GraphLabelFilter",
    "GraphLabelOperation", "GraphLhsHint", "GraphNodePattern", "GraphNodeTableReference", "GraphNodeTypeReference", "GraphPathBase", "GraphPathMode",
    "GraphPathPattern", "GraphPathSearchPrefix", "GraphPathSearchPrefixCount", "GraphPattern", "GraphProperties", "GraphPropertyDeclaration",
    "GraphPropertyDeclarationList", "GraphPropertyNameAndValue", "GraphPropertySpecification", "GraphRhsHint", "GraphTableQuery", "GraphWildcardLabel", "GroupBy",
    "GroupByAll", "GroupRows", "GroupingItem", "GroupingItemOrder", "GroupingSet", "GroupingSetList", "Having", "HavingModifier", "HiddenColumnAttribute", "Hint",
    "HintEntry", "HintedStatement", "Identifier", "IdentifierList", "IdentityColumnIncrementBy", "IdentityColumnInfo", "IdentityColumnMaxValue",
    "IdentityColumnMinValue", "IdentityColumnStartWith", "IfStatement", "ImportStatement", "InExpression", "InList", "IndexAllColumns", "IndexAutoColumns",
    "IndexItemList", "IndexStoringExpressionList", "IndexUnnestExpressionList", "InferredTypeColumnSchema", "InputOutputClause", "InputTableArgument",
    "InsertColumnItem", "InsertColumnList", "InsertColumnUsingClause", "InsertValuesRow", "InsertValuesRowList", "IntOrUnbounded", "IntoAlias", "Join", "Label",
    "Lambda", "Leaf", "LikeExpression", "Limit", "LimitAll", "LimitOffset", "Location", "LockMode", "LoopStatement", "MacroBody", "MapColumnSchema", "MapType",
    "MatchRecognizeClause", "MergeAction", "MergeWhenClause", "MergeWhenClauseList", "MetricsClause", "ModelArg", "ModelClause", "ModuleStatement", "NamedArgument",
    "Node", "NotNullColumnAttribute", "NullOrder", "OnClause", "OnConflictClause", "OnOrUsingClauseList", "OptionsEntry", "OptionsList", "OrExpr", "OrderBy",
    "OrderingExpression", "ParameterAssignment", "ParameterExpr", "ParameterExprBase", "ParenthesizedJoin", "PartitionBy", "PartitionByWithOptAlias", "PathExpression",
    "PathExpressionList", "PipeAggregate", "PipeAlignOperator", "PipeAs", "PipeAssert", "PipeCall", "PipeCreateTable", "PipeDescribe", "PipeDistinct", "PipeDrop",
    "PipeExportData", "PipeExtend", "PipeFinish", "PipeFork", "PipeIf", "PipeIfCase", "PipeInsert", "PipeJoin", "PipeJoinLhsPlaceholder", "PipeLimitOffset", "PipeLog",
    "PipeMatchRecognize", "PipeOperator", "PipeOrderBy", "PipePivot", "PipeRecursiveUnion", "PipeRename", "PipeRenameItem", "PipeSelect", "PipeSet", "PipeSetItem",
    "PipeSetOperation", "PipeStaticDescribe", "PipeTablesample", "PipeTee", "PipeUnpivot", "PipeWhere", "PipeWindow", "PipeWith", "PivotClause", "PivotExpression",
    "PivotExpressionList", "PivotValue", "PivotValueList", "PostfixTableOperator", "PrimaryKey", "PrimaryKeyColumnAttribute", "PrimaryKeyElement",
    "PrimaryKeyElementList", "PrintableLeaf", "Privilege", "Privileges", "Qualify", "QuantifiedComparisonExpression", "Quantifier", "QuantifierBound", "Query",
    "QueryExpression", "QueryStatement", "RaiseStatement", "RangeColumnSchema", "RangeType", "RebuildAction", "RecursionDepthModifier",
    "RemoveFromRestricteeListClause", "RenameColumnAction", "RenameStatement", "RenameToClause", "RepeatStatement", "RepeatableClause", "ReplaceFieldsArg",
    "ReplaceFieldsExpression", "ReplaceTtlAction", "RestrictToClause", "ReturnStatement", "ReturningClause", "RevokeFromClause", "RevokeStatement",
    "RollbackStatement", "Rollup", "RowPatternAnchor", "RowPatternExpression", "RowPatternOperation", "RowPatternQuantification", "RowPatternVariable",
    "RunBatchStatement", "RunStatement", "SampleClause", "SampleSize", "SampleSuffix", "Script", "ScriptStatement", "Select", "SelectAs", "SelectColumn", "SelectList",
    "SequenceArg", "SetAsAction", "SetCollateClause", "SetConditionAction", "SetOperation", "SetOperationAllOrDistinct", "SetOperationColumnMatchMode",
    "SetOperationColumnPropagationMode", "SetOperationMetadata", "SetOperationMetadataList", "SetOperationType", "SetOptionsAction", "SetTransactionStatement",
    "ShowStatement", "SimpleColumnSchema", "SimpleType", "SingleAssignment", "SpannerAlterColumnAction", "SpannerInterleaveClause", "SpannerSetOnDeleteAction",
    "SpannerTableOptions", "SqlFunctionBody", "Star", "StarExceptList", "StarModifiers", "StarReplaceItem", "StarWithModifiers", "StartBatchStatement", "Statement",
    "StatementList", "StatementWithPipeOperators", "StringLiteralComponent", "StructColumnField", "StructColumnSchema", "StructField", "StructType", "Subpipeline",
    "SubpipelineStatement", "SymbolQuantifier", "SystemVariableAssignment", "SystemVariableExpr", "TVFArgument", "TVFSchema", "TVFSchemaColumn", "TableAndColumnInfo",
    "TableAndColumnInfoList", "TableConstraint", "TableElement", "TableElementList", "TableExpression", "TableSubquery", "TemplatedParameterType",
    "TransactionIsolationLevel", "TransactionMode", "TransactionModeList", "TransactionReadWriteMode", "TransformClause", "TtlClause", "Type", "TypeParameterList",
    "UndropStatement", "UnnestExpression", "UnnestExpressionWithOptAliasAndOffset", "UnpackExpression", "UnpivotClause", "UnpivotInItem", "UnpivotInItemLabel",
    "UnpivotInItemList", "UntilClause", "UpdateConstructor", "UpdateItem", "UpdateItemList", "UpdateSetValue", "UsingClause", "VariableDeclaration", "WhenThenClause",
    "WhenThenClauseList", "WhereClause", "WhileStatement", "WindowClause", "WindowDefinition", "WindowFrame", "WindowFrameExpr", "WindowSpecification", "WithClause",
    "WithClauseEntry", "WithConnectionClause", "WithExpression", "WithModifier", "WithOffset", "WithPartitionColumnsClause", "WithReportModifier", "WithTimestamp",
    "WithWeight", "YieldItemList"]

/-- 意味: 名前 `t` の、始まりの `p` と、終わりの `Proto` を除いたもの。その形でなければ「なし」。 -/
def bare? (p t : String) : Option String :=
  let cs := t.toList
  let q := p.toList
  if q.isPrefixOf cs && "Proto".toList.isSuffixOf cs && q.length + 5 ≤ cs.length then some (String.ofList ((cs.drop q.length).take (cs.length - q.length - 5))) else none

/-- 意味: 型の名前が `t` である構文木の節の種類。2 つ目は、その欄を持つときだけ変換とみなす、欄の名前。知らない型は `unknown` で、`other` にはならない。 -/
def typeKind (t : String) : NodeKind × Option String := match bare? "googlesql.AST" t with
  | some k =>
    if tablePlaces.any (·.1 = k) then (.table, none) else if k ∈ ["FunctionCall", "TVF"] then (.call, none) else if k ∈ literalKinds then (.literal, none)
    else if k ∈ conversionKinds then (.conversion, none) else if k ∈ carrierKinds then (.carrier, none)
    else match typedOnly.lookup k with
      | some f => (.carrier, some f)
      | none => if k ∈ otherKinds then (.other, none) else (.unknown, none)
  | none => match bare? "googlesql.AnyAST" t with
    | some k => if k ∈ choiceKinds then (.carrier, none) else (.unknown, none)
    | none => if t ∈ ["googlesql.local_service.ParseResponse", "googlesql.ParseLocationRangeProto"] then (.other, none) else (.unknown, none)

/-- The kinds of the types of the pinned build, computed once: a statement has about as many nodes as characters, and each is asked for its kind several times. -/
private def typeKinds : Std.DHashMap String fun t => { r // r = typeKind t } :=
  (["googlesql.local_service.ParseResponse", "googlesql.ParseLocationRangeProto"] ++ choiceKinds.map ("googlesql.AnyAST" ++ · ++ "Proto") ++
    (tablePlaces.map (·.1) ++ ["FunctionCall", "TVF"] ++ literalKinds ++ conversionKinds ++ carrierKinds ++ typedOnly.map (·.1) ++ otherKinds).map
      ("googlesql.AST" ++ · ++ "Proto")).foldl (fun s t => s.insert t ⟨typeKind t, rfl⟩) ∅

private def typeKindFast (t : String) : NodeKind × Option String := match typeKinds.get? t with
  | some r => r.1
  | none => typeKind t

@[csimp] private theorem typeKind_fast : @typeKind = @typeKindFast := by
  funext t
  unfold typeKindFast
  split
  · rename_i r _; exact r.2.symm
  · rfl

/-- 意味: 構文木の節 `m` の種類。知らない節は `unknown` で、`other` にはならない。 -/
def nodeKind (m : Msg) : NodeKind := match typeKind m.type with
  | (k, none) => k
  | (k, some f) => if (m.get? f).isSome then .conversion else k

/-! ## The table -/

/-- The name of the field that holds the syntax tree beside the answer of the analyzer (`Analyzer.Paired`). -/
def syntaxField : String := "flowtract_syntax"

/-- 意味: 解析器の答え `m` に添えた、同じ文字列の構文木。無ければ「なし」。 -/
def syntaxOf (m : Msg) : Option Msg := oneMsg m syntaxField

/-- 意味: 答え `m` に、構文木 `s` を添えたもの。 -/
def withSyntax (m s : Msg) : Msg := .mk m.type (m.fields ++ [(syntaxField, [.msg s])])

/-- 意味: 答え `m` に添えた構文木の、名前、呼び出し、書かれた値、変換と、知らない節の一覧。 -/
def marks (m : Msg) : List (NodeKind × Msg) :=
  ((syntaxOf m).map fun s => ((subs s).map fun x => (nodeKind x, x)).filter fun x => x.1 ≠ .other && x.1 ≠ .carrier).getD []

/-- 題名: 構文木のどの節も、一覧に載っているか、名前も値も変換も持たないと分かっている種類の節である

知らない種類の節は、必ず一覧に載る。

変数:
* `m` — 解析器の答え
* `s` — それに添えた構文木
* `x` — その中の、どの深さかにある節 -/
theorem marks_all {m s x : Msg} (hs : syntaxOf m = some s) (h : Within x s) : (nodeKind x, x) ∈ marks m ∨ nodeKind x = .other ∨ nodeKind x = .carrier := by
  by_cases h1 : nodeKind x = .other
  · exact .inr (.inl h1)
  · by_cases h2 : nodeKind x = .carrier
    · exact .inr (.inr h2)
    · refine .inl ?_
      rw [marks, hs, Option.map_some, Option.getD_some]
      exact List.mem_filter.2 ⟨List.mem_map.2 ⟨x, subs_all h, rfl⟩, by simp [h1, h2]⟩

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

/-- 意味: 節 `x` の、項目 `f` に書かれた名前。 -/
def namesAt (x : Msg) (f : String) : List WrittenName := ((x.get? f).getD []).map fun (v : Val) => match v with
  | .msg p => ⟨writtenPath p, nodePlace p⟩
  | _ => ⟨none, none⟩

/-- 意味: 構文木の節の一覧 `ks` に書かれた、テーブルの名前のすべて。読む所のほか、行を変える文の対象、新しいテーブルの名前、LIKE の元も含む。WITH 句の名前を読む所も含む。 -/
def tablesAmong (ks : List (NodeKind × Msg)) : List WrittenName := ks.flatMap fun x =>
  if x.1 = .table then (tablePlaces.filter fun p => bare? "googlesql.AST" x.2.type = some p.1).flatMap fun p => namesAt x.2 p.2 else []

/-- 意味: 答え `m` の文に書かれた、テーブルの名前のすべて。読む所のほか、行を変える文の対象、新しいテーブルの名前、LIKE の元も含む。WITH 句の名前を読む所も含む。 -/
def writtenTables (m : Msg) : List WrittenName := tablesAmong (marks m)

/-- 意味: 構文木の節の一覧 `ks` に書かれた、`CREATE TABLE … LIKE` の元のテーブルの名前。 -/
def likesAmong (ks : List (NodeKind × Msg)) : List WrittenName := ks.flatMap fun x =>
  if x.1 = .table && x.2.type = "googlesql.ASTCreateTableStmtBaseProto" then namesAt x.2 "like_table_name" else []

/-- 意味: 答え `m` の文に書かれた、`CREATE TABLE … LIKE` の元のテーブルの名前。 -/
def writtenLikes (m : Msg) : List WrittenName := likesAmong (marks m)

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

/-- 意味: 構文木の節の一覧 `ks` に書かれた、関数と表関数の呼び出しのすべて。場所は、呼び出しの全体の場所。 -/
def callsAmong (ks : List (NodeKind × Msg)) : List WrittenCall := ks.filterMap fun x =>
  if x.1 = .call then
    some ⟨⟨(oneMsg x.2 (if x.2.type = "googlesql.ASTTVFProto" then "name" else "function")).bind writtenPath, nodePlace x.2⟩, writtenModels x.2⟩
  else none

/-- 意味: 答え `m` の文に書かれた、関数と表関数の呼び出しのすべて。場所は、呼び出しの全体の場所。 -/
def writtenCalls (m : Msg) : List WrittenCall := callsAmong (marks m)

/-- 意味: 場所 `p` の中にありうるもの。場所の分からないものも含む。 -/
def mayStandIn (p : Nat × Nat) (q : Option (Nat × Nat)) : Bool := q.all (insideOf · p)

/-- 意味: 構文木の節の一覧 `ks` のうち、場所 `p` の中にありうる、知らない種類の節の、種類の名前。 -/
def unknownAmong (ks : List (NodeKind × Msg)) (p : Nat × Nat) : List String := ks.filterMap fun x =>
  if x.1 = .unknown && mayStandIn p (nodePlace x.2) then some x.2.type else none

/-- 意味: 答え `m` の文の、場所 `p` の中にありうる、知らない種類の節の、種類の名前。 -/
def unknownIn (m : Msg) (p : Nat × Nat) : List String := unknownAmong (marks m) p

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

/-- 意味: 答え `m` の文の、書かれた値を変換しうる節（`convertsLiteral`）の場所。 -/
def conversions (m : Msg) : List (Option (Nat × Nat)) := (marks m).filterMap fun x => if convertsLiteral x.1 x.2 then some (nodePlace x.2) else none

/-- 題名: 知らない種類の節は、書かれた値を変換しうるものとして数える

変数:
* `m` — 解析器の答え
* `s` — それに添えた構文木
* `x` — その中の節 -/
theorem conversions_unknown {m s x : Msg} (hs : syntaxOf m = some s) (h : Within x s) (hu : nodeKind x = .unknown) : nodePlace x ∈ conversions m := by
  rcases marks_all hs h with h1 | h1 | h1
  · exact List.mem_filterMap.2 ⟨_, h1, by simp [convertsLiteral, hu]⟩
  · rw [hu] at h1; cases h1
  · rw [hu] at h1; cases h1

/-- 題名: 書かれた値を変換する節は、どれも数える

変数:
* `m` — 解析器の答え
* `s` — それに添えた構文木
* `x` — その中の、変換の節 -/
theorem conversions_all {m s x : Msg} (hs : syntaxOf m = some s) (h : Within x s) (hc : nodeKind x = .conversion) (hg : givesLiteral x = true) : nodePlace x ∈ conversions m := by
  rcases marks_all hs h with h1 | h1 | h1
  · exact List.mem_filterMap.2 ⟨_, h1, by simp [convertsLiteral, hc, hg]⟩
  · rw [hc] at h1; cases h1
  · rw [hc] at h1; cases h1

end Flowtract.GoogleSql.Tree
