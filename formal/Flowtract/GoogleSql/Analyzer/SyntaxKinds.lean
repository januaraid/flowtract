import Flowtract.Proto.Descriptor

/-!
# Flowtract.GoogleSql.Analyzer.SyntaxKinds — which nodes of a syntax tree can hold a name, a type or a text

A node of the syntax tree that nobody reads must not hide a name or a value. Which fields of which nodes can hold one is no judgement here: `Descriptors.syntaxKinds` computes it from the descriptors
of the messages, and `pinnedKinds` is the result for the pinned build. Every run compares the two (`Translate.checkBundle`), and a run in which they differ ends as a failure. So what is proved of
`pinnedKinds` (`Tree.Marks`) is proved of the descriptors that decode the answer.

To move to another build: write down what `syntaxKinds` gives for it. A field without an entry in `Tree.settledFields` then makes its node unknown, and stops the build until it is settled or listed as left open (`Tree.Script.Kinds`).
-/

namespace Flowtract.GoogleSql.Analyzer

open Flowtract.Proto (Descriptors MsgDesc FieldDesc)

/-- 意味: 名前 `t` の、始まりの `p` と、終わりの `Proto` を除いたもの。その形でなければ「なし」。 -/
def bare? (p t : String) : Option String :=
  let cs := t.toList
  let q := p.toList
  if q.isPrefixOf cs && "Proto".toList.isSuffixOf cs && q.length + 5 ≤ cs.length then some (String.ofList ((cs.drop q.length).take (cs.length - q.length - 5))) else none

/-- 意味: メッセージの型 `t` の短い名前。例: `googlesql.ASTAliasProto` では `ASTAlias`。 -/
def shortName (t : String) : String := (bare? "googlesql." t).getD t

/-- 意味: メッセージの型 `t` が、構文木の節か、種類の選択だけを表す節（`AnyAST…`）か、構文木の答えそのものか、場所であること。 -/
def isSyntax (t : String) : Bool :=
  (bare? "googlesql.AST" t).isSome || (bare? "googlesql.AnyAST" t).isSome || t ∈ ["googlesql.local_service.ParseResponse", "googlesql.ParseLocationRangeProto"]

/-- 意味: 書かれた値そのものである節の種類（`AST…Proto` の `…`）。それぞれが一覧に載るので（`Tree.nodes`）、それを持つ項目を別に調べる必要は無い。 -/
def valueNodes : List String :=
  ["StringLiteral", "BytesLiteral", "IntLiteral", "FloatLiteral", "BooleanLiteral", "NullLiteral", "MaxLiteral", "DateOrTimeLiteral", "RangeLiteral", "NumericLiteral",
    "BigNumericLiteral", "JSONLiteral"]

/-- 意味: 種類の名前の終わりのうち、名前（識別子とパス）、型、値を持つ節のもの。 -/
def contentEnds : List String := ["Identifier", "IdentifierList", "PathExpression", "PathExpressionList", "Type", "Literal", "LiteralComponent", "Leaf"]

/-- **A field that can hold a name, a type or a text.** `parent` holds the part that a node shares with others; that part is a message, and a node, of its own. Of a node that only says which kind
follows, the message in the field is the node itself, so only a text of its own counts.

意味: 型 `t` のメッセージの項目 `f` が、名前、型、文字列を持ちうること。文字列かバイト列の項目と、名前か型の節を持つ項目。 -/
def holdsContent (t : String) (f : FieldDesc) : Bool := f.name != "parent" && match f.type with
  | .scalar .string | .scalar .bytes => true
  | .message _ => (bare? "googlesql.AnyAST" t).isNone && ((bare? "googlesql.AST" f.typeName).or (bare? "googlesql.AnyAST" f.typeName)).any fun k =>
      contentEnds.any (fun e => e.toList.isSuffixOf k.toList) && !valueNodes.contains k
  | _ => false

/-- 意味: 記述子にある、構文木のすべての種類と、それぞれの、名前、型、文字列を持ちうる項目（`holdsContent`）。 -/
def _root_.Flowtract.Proto.Descriptors.syntaxKinds (ds : Descriptors) : List (String × List String) :=
  (ds.messages.toList.filter fun md => isSyntax md.name).map fun md => (shortName md.name, (md.fields.toList.filter (holdsContent md.name)).map (·.name))

/-- 意味: 固定した解析器のビルドの記述子の `syntaxKinds`。 -/
def pinnedKinds : List (String × List String) :=
  [("ParseLocationRange", ["filename"]), ("AnyASTNode", []), ("ASTNode", []), ("AnyASTStatement", []), ("ASTStatement", []), ("ASTQueryStatement", []),
   ("ASTSubpipelineStatement", []), ("AnyASTQueryExpression", []), ("ASTQueryExpression", []), ("ASTAliasedQueryExpression", []), ("ASTQuery", []),
   ("ASTFromQuery", []), ("ASTSubpipeline", []), ("AnyASTPipeOperator", []), ("ASTPipeOperator", []), ("ASTPipeExtend", []),
   ("ASTPipeRenameItem", ["old_name", "new_name"]), ("ASTPipeRename", []), ("ASTPipeAggregate", []), ("ASTPipeSetOperation", []), ("ASTPipeJoin", []),
   ("ASTPipeCall", []), ("ASTPipeWindow", []), ("ASTPipeWhere", []), ("ASTPipeSelect", []), ("ASTPipeLimitOffset", []), ("ASTPipeOrderBy", []),
   ("ASTPipeDistinct", []), ("ASTPipeFinish", []), ("ASTPipeTablesample", []), ("ASTPipeMatchRecognize", []), ("ASTPipeAs", []), ("ASTPipeDescribe", []),
   ("ASTPipeStaticDescribe", []), ("ASTPipeAssert", []), ("ASTPipeLog", []), ("ASTPipeDrop", []), ("ASTPipeSetItem", ["column"]), ("ASTPipeSet", []),
   ("ASTPipePivot", []), ("ASTPipeUnpivot", []), ("ASTPipeIf", []), ("ASTPipeIfCase", []), ("ASTPipeFork", []), ("ASTPipeTee", []), ("ASTPipeWith", []),
   ("ASTPipeExportData", []), ("ASTPipeCreateTable", []), ("ASTPipeInsert", []), ("ASTSelect", []), ("ASTSelectList", []), ("ASTSelectColumn", []),
   ("AnyASTExpression", []), ("ASTExpression", []), ("AnyASTLeaf", []), ("ASTLeaf", []), ("AnyASTPrintableLeaf", []), ("ASTPrintableLeaf", ["image"]),
   ("ASTIntLiteral", []), ("ASTIdentifier", ["id_string"]), ("ASTAlias", ["identifier"]), ("AnyASTGeneralizedPathExpression", []),
   ("ASTGeneralizedPathExpression", []), ("ASTPathExpression", ["names"]), ("ASTPathExpressionWithVersion", ["path_expr"]), ("AnyASTPostfixTableOperator", []),
   ("ASTPostfixTableOperator", []), ("AnyASTTableExpression", []), ("ASTTableExpression", []), ("ASTTablePathExpression", ["path_expr"]), ("ASTGroupRows", []),
   ("ASTPipeJoinLhsPlaceholder", []), ("ASTFromClause", []), ("ASTDeleteUsingClause", []), ("ASTWhereClause", []), ("ASTBooleanLiteral", []), ("ASTAndExpr", []),
   ("ASTBinaryExpression", []), ("ASTStringLiteral", ["components", "string_value"]), ("ASTStringLiteralComponent", ["string_value"]), ("ASTStar", []),
   ("ASTOrExpr", []), ("ASTConcatExpr", []), ("ASTOrderingExpression", []), ("ASTOrderBy", []), ("ASTGroupingItemOrder", []), ("ASTGroupingItem", []),
   ("ASTGroupBy", []), ("ASTGroupByAll", []), ("ASTLimitAll", []), ("ASTLimit", []), ("ASTLimitOffset", []), ("ASTFloatLiteral", []), ("ASTNullLiteral", []),
   ("ASTOnClause", []), ("ASTAliasedQuery", ["alias"]), ("ASTJoin", []), ("ASTAliasedGroupRows", ["alias"]), ("ASTWithClauseEntry", []), ("ASTWithClause", []),
   ("ASTHaving", []), ("AnyASTType", []), ("ASTType", []), ("ASTSimpleType", ["type_name"]), ("ASTArrayType", ["element_type"]),
   ("ASTStructField", ["name", "type"]), ("ASTStructType", []), ("ASTFunctionTypeArgList", ["args"]), ("ASTFunctionType", ["return_type"]),
   ("ASTCastExpression", ["type"]), ("ASTSelectAs", ["type_name"]), ("ASTRollup", []), ("ASTCube", []), ("ASTGroupingSet", []), ("ASTGroupingSetList", []),
   ("ASTExpressionWithAlias", []), ("ASTFunctionCall", ["function"]), ("ASTChainedBaseExpr", []), ("ASTArrayConstructor", ["type"]),
   ("ASTStructConstructorArg", []), ("ASTStructConstructorWithParens", []), ("ASTStructConstructorWithKeyword", ["struct_type"]), ("ASTInExpression", []),
   ("ASTInList", []), ("ASTBetweenExpression", []), ("ASTNumericLiteral", []), ("ASTBigNumericLiteral", []), ("ASTBytesLiteral", ["components", "bytes_value"]),
   ("ASTBytesLiteralComponent", []), ("ASTDateOrTimeLiteral", []), ("ASTMaxLiteral", []), ("ASTJSONLiteral", []), ("ASTCaseValueExpression", []),
   ("ASTCaseNoValueExpression", []), ("ASTArrayElement", []), ("ASTBitwiseShiftExpression", []), ("ASTCollate", []), ("ASTDotGeneralizedField", ["path"]),
   ("ASTDotIdentifier", ["name"]), ("ASTDotStar", []), ("ASTDotStarWithModifiers", []), ("ASTExpressionSubquery", []), ("ASTExtractExpression", []),
   ("ASTHavingModifier", []), ("ASTIntervalExpr", ["date_part_name", "date_part_name_to"]), ("ASTSequenceArg", ["sequence_path"]),
   ("ASTFunctionRefArg", ["function_path"]), ("ASTModelArg", ["model_path"]), ("ASTNamedArgument", ["name"]), ("ASTInputTableArgument", []), ("ASTNullOrder", []),
   ("ASTOnOrUsingClauseList", []), ("ASTParenthesizedJoin", []), ("ASTPartitionBy", []), ("ASTSetOperation", []), ("ASTSetOperationMetadataList", []),
   ("ASTSetOperationAllOrDistinct", []), ("ASTSetOperationType", []), ("ASTSetOperationColumnMatchMode", []), ("ASTSetOperationColumnPropagationMode", []),
   ("ASTSetOperationMetadata", ["op_type"]), ("ASTStarExceptList", []), ("ASTStarModifiers", []), ("ASTStarReplaceItem", ["alias"]), ("ASTStarWithModifiers", []),
   ("ASTTableSubquery", []), ("ASTUnaryExpression", []), ("ASTExpressionWithOptAlias", []), ("ASTUnnestExpression", []), ("ASTWindowClause", []),
   ("ASTWindowDefinition", ["name"]), ("ASTWindowFrame", []), ("ASTWindowFrameExpr", []), ("ASTLikeExpression", []), ("ASTQuantifiedComparisonExpression", []),
   ("ASTWindowSpecification", ["base_window_name"]), ("ASTWithOffset", []), ("ASTAnySomeAllOp", []), ("AnyASTParameterExprBase", []), ("ASTParameterExprBase", []),
   ("ASTStatementList", []), ("AnyASTScriptStatement", []), ("ASTScriptStatement", []), ("ASTHintedStatement", []), ("ASTStatementWithPipeOperators", []),
   ("ASTExplainStatement", []), ("ASTDescribeStatement", ["optional_identifier", "name", "optional_from_name"]),
   ("ASTShowStatement", ["identifier", "optional_name"]), ("AnyASTTransactionMode", []), ("ASTTransactionMode", []),
   ("ASTTransactionIsolationLevel", ["identifier1", "identifier2"]), ("ASTTransactionReadWriteMode", []), ("ASTTransactionModeList", []), ("ASTBeginStatement", []),
   ("ASTSetTransactionStatement", []), ("ASTCommitStatement", []), ("ASTRollbackStatement", []), ("ASTStartBatchStatement", ["batch_type"]),
   ("ASTRunBatchStatement", []), ("ASTAbortBatchStatement", []), ("AnyASTDdlStatement", []), ("ASTDdlStatement", []),
   ("ASTDropEntityStatement", ["entity_type", "name"]), ("ASTDropFunctionStatement", ["name"]), ("ASTDropTableFunctionStatement", ["name"]),
   ("ASTDropAllRowAccessPoliciesStatement", ["table_name"]), ("ASTDropMaterializedViewStatement", ["name"]), ("ASTDropSnapshotTableStatement", ["name"]),
   ("AnyASTDropIndexStatement", []), ("ASTDropIndexStatement", ["name", "table_name"]), ("ASTDropSearchIndexStatement", []), ("ASTDropVectorIndexStatement", []),
   ("ASTDropAiIndexStatement", []), ("ASTRenameStatement", ["identifier", "old_name", "new_name"]), ("ASTImportStatement", ["name"]),
   ("ASTModuleStatement", ["name"]), ("ASTWithConnectionClause", []), ("ASTIntoAlias", ["identifier"]), ("ASTUnnestExpressionWithOptAliasAndOffset", []),
   ("ASTPivotExpression", []), ("ASTPivotValue", []), ("ASTPivotExpressionList", []), ("ASTPivotValueList", []), ("ASTPivotClause", []), ("ASTUnpivotInItem", []),
   ("ASTUnpivotInItemList", []), ("ASTUnpivotClause", ["unpivot_output_name_column"]), ("ASTUsingClause", ["keys"]), ("ASTAtVersionClause", []),
   ("ASTForVersionClause", []), ("ASTMatchRecognizeClause", []), ("ASTAfterMatchSkipClause", []), ("AnyASTRowPatternExpression", []),
   ("ASTRowPatternExpression", []), ("ASTRowPatternVariable", ["name"]), ("ASTRowPatternOperation", []), ("ASTEmptyRowPattern", []), ("ASTRowPatternAnchor", []),
   ("AnyASTQuantifier", []), ("ASTQuantifier", []), ("ASTBoundedQuantifier", []), ("ASTQuantifierBound", []), ("ASTFixedQuantifier", []),
   ("ASTSymbolQuantifier", []), ("ASTRowPatternQuantification", []), ("ASTQualify", []), ("ASTClampedBetweenModifier", []), ("ASTWithReportModifier", []),
   ("ASTFormatClause", []), ("ASTPathExpressionList", ["path_expression_list"]), ("ASTExpressionList", []), ("ASTParameterExpr", ["name"]),
   ("ASTSystemVariableExpr", ["path"]), ("ASTLambda", []), ("ASTAnalyticFunctionCall", []), ("ASTClusterBy", []),
   ("ASTNewConstructorArg", ["optional_identifier", "optional_path_expression"]), ("ASTNewConstructor", ["type_name"]), ("ASTBracedConstructorLhs", []),
   ("ASTBracedConstructorFieldValue", []), ("ASTBracedConstructorField", []), ("ASTBracedConstructorExtendedExpr", []), ("ASTBracedConstructor", []),
   ("ASTBracedNewConstructor", ["type_name"]), ("ASTUpdateConstructor", []), ("ASTStructBracedConstructor", ["type_name"]),
   ("ASTTypedBracedConstructor", ["type_name"]), ("ASTOptionsList", []), ("ASTOptionsEntry", ["name"]), ("AnyASTCreateStatement", []), ("ASTCreateStatement", []),
   ("ASTFunctionParameter", ["name", "type", "templated_parameter_type"]), ("ASTFunctionParameters", []), ("ASTFunctionDeclaration", ["name"]),
   ("ASTSqlFunctionBody", []), ("ASTTVFArgument", []), ("ASTTVF", ["name"]), ("ASTTableClause", ["table_path"]), ("ASTModelClause", ["model_path"]),
   ("ASTConnectionKeyValuePair", ["key"]), ("ASTConnectionClause", []), ("ASTGraphClause", ["graph_path"]), ("AnyASTTableDataSource", []),
   ("ASTTableDataSource", ["path_expr"]), ("ASTCloneDataSource", []), ("ASTCopyDataSource", []), ("ASTCloneDataSourceList", []),
   ("ASTCloneDataStatement", ["target_path"]), ("ASTCreateConnectionStatement", ["name"]), ("ASTCreateConstantStatement", ["name"]),
   ("ASTCreateDatabaseStatement", ["name"]), ("ASTCreateProcedureStatement", ["name", "language"]), ("AnyASTCreateSchemaStmtBase", []),
   ("ASTCreateSchemaStmtBase", ["name"]), ("ASTCreateSchemaStatement", []), ("ASTCreateExternalSchemaStatement", []), ("ASTAliasedQueryList", []),
   ("ASTTransformClause", []), ("ASTCreateModelStatement", ["name"]), ("ASTIndexAllColumns", []), ("ASTIndexAutoColumns", []), ("ASTIndexItemList", []),
   ("ASTIndexStoringExpressionList", []), ("ASTIndexUnnestExpressionList", []), ("ASTCreateIndexStatement", ["name", "table_name"]), ("ASTExportDataStatement", []),
   ("ASTExportModelStatement", ["model_name_path"]), ("ASTExportMetadataStatement", ["name_path"]), ("ASTCallStatement", ["procedure_name"]),
   ("ASTDefineTableStatement", ["name"]), ("ASTCreateLocalityGroupStatement", ["name"]), ("ASTWithPartitionColumnsClause", []),
   ("ASTCreateSnapshotStatement", ["name"]), ("ASTCreateSnapshotTableStatement", ["name"]), ("ASTTypeParameterList", ["parameters"]), ("ASTTVFSchema", []),
   ("ASTTVFSchemaColumn", ["name", "type"]), ("ASTTableAndColumnInfo", ["table_name"]), ("ASTTableAndColumnInfoList", []), ("ASTTemplatedParameterType", []),
   ("ASTDefaultLiteral", []), ("ASTAnalyzeStatement", []), ("ASTAssertStatement", []), ("ASTAssertRowsModified", []), ("ASTReturningClause", []),
   ("ASTOnConflictClause", ["unique_constraint_name"]), ("ASTDeleteStatement", ["target_path"]), ("AnyASTColumnAttribute", []), ("ASTColumnAttribute", []),
   ("ASTNotNullColumnAttribute", []), ("ASTHiddenColumnAttribute", []), ("ASTPrimaryKeyColumnAttribute", []), ("ASTForeignKeyColumnAttribute", ["constraint_name"]),
   ("ASTColumnAttributeList", []), ("ASTStructColumnField", ["name"]), ("ASTGeneratedColumnInfo", []), ("AnyASTTableElement", []), ("ASTTableElement", []),
   ("ASTColumnDefinition", ["name"]), ("ASTTableElementList", []), ("ASTColumnList", ["identifiers"]), ("ASTColumnPosition", ["identifier"]),
   ("ASTInsertValuesRow", []), ("ASTInsertValuesRowList", []), ("ASTInsertColumnUsingClause", []), ("ASTInsertColumnItem", ["identifier"]),
   ("ASTInsertColumnList", []), ("ASTInsertStatement", ["target_path"]), ("ASTUpdateSetValue", ["path"]), ("ASTUpdateItem", []), ("ASTUpdateItemList", []),
   ("ASTUpdateStatement", ["target_path"]), ("ASTTruncateStatement", ["target_path"]), ("ASTMergeAction", []), ("ASTMergeWhenClause", []),
   ("ASTMergeWhenClauseList", []), ("ASTMergeStatement", ["target_path"]), ("ASTPrivilege", ["privilege_action", "paths"]), ("ASTPrivileges", []),
   ("ASTGranteeList", []), ("ASTGrantStatement", ["target_type_parts", "target_path"]), ("ASTRevokeStatement", ["target_type_parts", "target_path"]),
   ("ASTRepeatableClause", []), ("ASTFilterFieldsArg", ["path_expression"]), ("ASTReplaceFieldsArg", ["path_expression"]), ("ASTReplaceFieldsExpression", []),
   ("ASTSampleSize", []), ("ASTWithWeight", []), ("ASTSampleSuffix", []), ("ASTSampleClause", ["sample_method"]), ("AnyASTAlterAction", []), ("ASTAlterAction", []),
   ("ASTSetOptionsAction", []), ("ASTSetAsAction", []), ("ASTAddConstraintAction", []), ("ASTDropPrimaryKeyAction", []),
   ("ASTDropConstraintAction", ["constraint_name"]), ("ASTAlterConstraintEnforcementAction", ["constraint_name"]),
   ("ASTAlterConstraintSetOptionsAction", ["constraint_name"]), ("ASTAddColumnAction", []), ("ASTAddStoredColumnAction", ["column_name"]),
   ("ASTDropStoredColumnAction", ["column_name"]), ("ASTDropColumnAction", ["column_name"]), ("ASTRenameColumnAction", ["column_name", "new_column_name"]),
   ("ASTAlterColumnTypeAction", ["column_name"]), ("ASTAlterColumnOptionsAction", ["column_name"]), ("ASTAlterColumnSetDefaultAction", ["column_name"]),
   ("ASTAlterColumnDropDefaultAction", ["column_name"]), ("ASTAlterColumnDropNotNullAction", ["column_name"]),
   ("ASTAlterColumnDropGeneratedAction", ["column_name"]), ("ASTAlterColumnSetGeneratedAction", ["column_name"]), ("ASTGrantToClause", []),
   ("ASTRestrictToClause", []), ("ASTAddToRestricteeListClause", []), ("ASTRemoveFromRestricteeListClause", []), ("ASTFilterUsingClause", []),
   ("ASTRevokeFromClause", []), ("ASTRenameToClause", ["new_name"]), ("ASTSetCollateClause", []), ("ASTAlterSubEntityAction", ["type", "name"]),
   ("ASTAddSubEntityAction", ["type", "name"]), ("ASTDropSubEntityAction", ["type", "name"]), ("ASTAddTtlAction", []), ("ASTReplaceTtlAction", []),
   ("ASTDropTtlAction", []), ("ASTAlterActionList", []), ("ASTAlterAllRowAccessPoliciesStatement", ["table_name_path"]), ("ASTForeignKeyActions", []),
   ("ASTForeignKeyReference", ["table_name"]), ("ASTScript", []), ("ASTElseifClause", []), ("ASTElseifClauseList", []), ("ASTIfStatement", []),
   ("ASTWhenThenClause", []), ("ASTWhenThenClauseList", []), ("ASTCaseStatement", []), ("ASTHint", []), ("ASTHintEntry", ["qualifier", "name"]),
   ("ASTUnpivotInItemLabel", []), ("ASTDescriptor", []), ("AnyASTColumnSchema", []), ("ASTColumnSchema", []), ("ASTSimpleColumnSchema", ["type_name"]),
   ("AnyASTElementTypeColumnSchema", []), ("ASTElementTypeColumnSchema", []), ("ASTArrayColumnSchema", []), ("ASTRangeColumnSchema", []),
   ("ASTMapColumnSchema", []), ("ASTPrimaryKeyElement", ["column"]), ("ASTPrimaryKeyElementList", []), ("AnyASTTableConstraint", []), ("ASTTableConstraint", []),
   ("ASTPrimaryKey", ["constraint_name"]), ("ASTForeignKey", ["constraint_name"]), ("ASTCheckConstraint", ["constraint_name"]), ("ASTDescriptorColumn", ["name"]),
   ("ASTDescriptorColumnList", []), ("ASTCreateEntityStatement", ["type", "name"]), ("ASTRaiseStatement", []), ("ASTExceptionHandler", []),
   ("ASTExceptionHandlerList", []), ("ASTBeginEndBlock", []), ("ASTIdentifierList", ["identifier_list"]), ("ASTVariableDeclaration", ["variable_list", "type"]),
   ("ASTUntilClause", []), ("AnyASTBreakContinueStatement", []), ("ASTBreakContinueStatement", []), ("ASTBreakStatement", []), ("ASTContinueStatement", []),
   ("ASTDropPrivilegeRestrictionStatement", ["object_type", "name_path"]), ("ASTDropRowAccessPolicyStatement", ["name", "table_name"]),
   ("ASTCreatePrivilegeRestrictionStatement", ["object_type", "name_path"]), ("ASTCreateRowAccessPolicyStatement", ["target_path", "name"]),
   ("ASTDropStatement", ["name"]), ("ASTReturnStatement", []), ("ASTSingleAssignment", ["variable"]), ("ASTParameterAssignment", []),
   ("ASTSystemVariableAssignment", []), ("ASTAssignmentFromStruct", ["variables"]), ("AnyASTCreateTableStmtBase", []),
   ("ASTCreateTableStmtBase", ["name", "like_table_name"]), ("ASTCreateTableStatement", []), ("ASTCreateExternalTableStatement", []),
   ("AnyASTCreateViewStatementBase", []), ("ASTCreateViewStatementBase", ["name"]), ("ASTCreateLiveTableStatement", []), ("ASTCreateViewStatement", []),
   ("ASTCreateMaterializedViewStatement", ["replica_source"]), ("ASTCreateApproxViewStatement", []), ("AnyASTLoopStatement", []), ("ASTLoopStatement", []),
   ("ASTWhileStatement", []), ("ASTRepeatStatement", []), ("ASTForInStatement", ["variable"]), ("AnyASTAlterStatementBase", []),
   ("ASTAlterStatementBase", ["path"]), ("ASTAlterConnectionStatement", []), ("ASTAlterDatabaseStatement", []), ("ASTAlterSchemaStatement", []),
   ("ASTAlterExternalSchemaStatement", []), ("ASTAlterTableStatement", []), ("ASTAlterViewStatement", []), ("ASTAlterMaterializedViewStatement", []),
   ("ASTAlterApproxViewStatement", []), ("ASTAlterModelStatement", []), ("ASTAlterPrivilegeRestrictionStatement", ["object_type"]),
   ("ASTAlterRowAccessPolicyStatement", ["name"]), ("ASTAlterEntityStatement", ["type"]), ("ASTRebuildAction", []), ("ASTAlterIndexStatement", ["table_name"]),
   ("AnyASTCreateFunctionStmtBase", []), ("ASTCreateFunctionStmtBase", ["language"]), ("ASTCreateFunctionStatement", ["return_type"]),
   ("ASTCreateTableFunctionStatement", []), ("ASTStructColumnSchema", []), ("ASTInferredTypeColumnSchema", []), ("ASTExecuteIntoClause", ["identifiers"]),
   ("ASTExecuteUsingArgument", []), ("ASTExecuteUsingClause", []), ("ASTExecuteImmediateStatement", []), ("ASTAuxLoadDataFromFilesOptionsList", []),
   ("ASTAuxLoadDataPartitionsClause", []), ("ASTAuxLoadDataStatement", []), ("ASTLabel", ["name"]), ("ASTWithExpression", []), ("ASTColumnListSpec", []),
   ("ASTUnpackExpression", []), ("ASTTtlClause", []), ("ASTLocation", []), ("ASTInputOutputClause", []), ("ASTSpannerTableOptions", []),
   ("ASTSpannerInterleaveClause", ["table_name"]), ("ASTSpannerAlterColumnAction", []), ("ASTSpannerSetOnDeleteAction", []), ("ASTRangeLiteral", ["type"]),
   ("ASTRangeType", ["element_type"]), ("ASTGraphElementTableList", []), ("ASTCreatePropertyGraphStatement", ["name"]),
   ("ASTCreatePropertyGraphTypeStatement", ["name"]), ("ASTGraphElementTypeList", ["element_types"]), ("ASTGraphElementType", ["name"]),
   ("ASTGraphNodeTypeReference", ["node_type_name"]), ("ASTGraphPropertyDeclarationList", []), ("ASTGraphPropertyDeclaration", ["name", "type"]),
   ("ASTGraphElementTable", ["name"]), ("ASTGraphNodeTableReference", ["node_table_identifier"]), ("ASTGraphElementLabelAndPropertiesList", []),
   ("ASTGraphElementLabelAndProperties", ["label_name"]), ("ASTGraphDerivedProperty", []), ("ASTGraphDerivedPropertyList", []), ("ASTGraphProperties", []),
   ("ASTGraphDynamicLabel", []), ("ASTGraphDynamicProperties", []), ("ASTGraphPattern", []), ("ASTGqlQuery", []), ("ASTGqlGraphPatternQuery", ["graph_reference"]),
   ("ASTGqlLinearOpsQuery", ["graph_reference"]), ("ASTGraphTableQuery", ["graph_reference"]), ("AnyASTGraphLabelExpression", []), ("ASTGraphLabelExpression", []),
   ("ASTGraphElementLabel", ["name"]), ("ASTGraphWildcardLabel", []), ("ASTGraphLabelOperation", []), ("ASTGraphLabelFilter", []),
   ("ASTGraphIsLabeledPredicate", []), ("ASTGraphElementPatternFiller", ["variable_name"]), ("ASTGraphPropertySpecification", []),
   ("ASTGraphPropertyNameAndValue", ["property_name"]), ("AnyASTGraphPathBase", []), ("ASTGraphPathBase", []), ("AnyASTGraphElementPattern", []),
   ("ASTGraphElementPattern", []), ("ASTGraphNodePattern", []), ("ASTGraphLhsHint", []), ("ASTGraphRhsHint", []), ("ASTGraphPathSearchPrefix", []),
   ("ASTGraphPathSearchPrefixCount", []), ("ASTGraphEdgePattern", []), ("ASTGraphPathMode", []), ("ASTGraphPathPattern", ["path_name"]), ("AnyASTGqlOperator", []),
   ("ASTGqlOperator", []), ("ASTGqlMatch", []), ("ASTGqlReturn", []), ("ASTGqlWith", []), ("ASTGqlFor", ["identifier"]), ("AnyASTGqlCallBase", []),
   ("ASTGqlCallBase", ["name_capture_list"]), ("ASTGqlNamedCall", []), ("ASTYieldItemList", []), ("ASTGqlInlineSubqueryCall", []), ("ASTGqlLet", []),
   ("ASTGqlLetVariableDefinitionList", []), ("ASTGqlLetVariableDefinition", ["identifier"]), ("ASTGqlFilter", []), ("ASTGqlOperatorList", []),
   ("ASTGqlSetOperation", []), ("ASTGqlPageLimit", []), ("ASTGqlPageOffset", []), ("ASTGqlPage", []), ("ASTGqlOrderByAndPage", []), ("ASTGqlSample", []),
   ("ASTGraphInsertPathPattern", []), ("ASTGraphInsertElementPatternFiller", ["variable_name"]), ("AnyASTGraphInsertElementPattern", []),
   ("ASTGraphInsertElementPattern", []), ("ASTGraphInsertNodePattern", []), ("ASTGraphInsertEdgePattern", []), ("ASTGqlInsert", []), ("AnyASTGqlSetItem", []),
   ("ASTGqlSetItem", []), ("ASTGqlSetPropertyItem", ["property_path"]), ("ASTGqlSetAllPropertiesItem", ["element_variable"]),
   ("ASTGqlSetLabelItem", ["element_variable", "label_name"]), ("ASTGqlSet", []), ("AnyASTGqlRemoveItem", []), ("ASTGqlRemoveItem", []),
   ("ASTGqlRemovePropertyItem", ["property_path"]), ("ASTGqlRemoveLabelItem", ["element_variable", "label_name"]), ("ASTGqlRemove", []),
   ("ASTGqlDeleteItem", ["element_variable"]), ("ASTGqlDelete", []), ("ASTWithModifier", ["identifier"]), ("ASTColumnWithOptions", ["name"]),
   ("ASTColumnWithOptionsList", []), ("ASTMacroBody", []), ("ASTDefineMacroStatement", ["name"]), ("ASTUndropStatement", ["name"]),
   ("ASTGraphInlinedEdgeDefinition", ["referenced_table"]), ("ASTIdentityColumnInfo", []), ("ASTIdentityColumnStartWith", []), ("ASTIdentityColumnIncrementBy", []),
   ("ASTIdentityColumnMaxValue", []), ("ASTIdentityColumnMinValue", []), ("ASTAliasedQueryModifiers", []), ("ASTIntOrUnbounded", []),
   ("ASTRecursionDepthModifier", []), ("ASTMapType", ["key_type", "value_type"]), ("ASTLockMode", []), ("ASTPipeRecursiveUnion", []),
   ("ASTRunStatement", ["target_path_expression"]), ("ASTCreateSequenceStatement", ["name"]), ("ASTAlterSequenceStatement", []), ("ASTContextShiftClause", []),
   ("ASTWithTimestamp", []), ("ASTAlignWithinBoundExpr", []), ("ASTAlignWithinClause", []), ("ASTPartitionByWithOptAlias", []), ("ASTEstimatorFunctionCall", []),
   ("ASTMetricsClause", []), ("ASTAlignOriginExpression", []), ("ASTAlignOperator", []), ("ASTPipeAlignOperator", []), ("ASTCreateDataPolicyStatement", ["name"]),
   ("ASTAlterDataPolicyStatement", []), ("ASTSetConditionAction", []), ("googlesql.local_service.ParseResponse", [])]

end Flowtract.GoogleSql.Analyzer
