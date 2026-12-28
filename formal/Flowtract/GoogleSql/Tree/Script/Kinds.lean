import Flowtract.GoogleSql.Tree.Script.Read

/-!
# Flowtract.GoogleSql.Tree.Script.Kinds — the lists of node kinds are complete

What a node of the syntax tree holds is said in lists written by hand (`settledFields`, `literalKinds`, `conversionKinds`, `carrierKinds`). A kind or a field that is in none of them is refused where it
matters (`content_settled`, `NodeKind.unknown`), so an omission proves nothing wrong; but it refuses SQL that is meant to be read, and only a sample would show it. Here **the build stops** instead:

* every field of the descriptors that can hold a name, a type or a text is settled, or listed as left open on purpose, and never both;
* every kind of statement a request may ask for is listed with the nodes it is written with, and none of them has a field that is left open;
* every kind whose name says that it is a value or a construction is in one of the lists of values and conversions, or is named here.

The descriptors are those of the pinned build (`Analyzer.pinnedKinds`), which every run compares with what it decodes the answer with (`Translate.checkBundle`). That a list says rightly what a field holds is
trusted, as before. The checks are computed by compiled code while the build runs (`#guard`); they are no theorems, because the kernel compares texts too slowly for tables of this size.
-/

namespace Flowtract.GoogleSql.Tree

open Analyzer (pinnedKinds bare?)

/-- 意味: 名前、型、文字列を持ちうるが、何を持つかを決めていない項目。どれも、読まない文か句のものである。それを持つ節は、`NodeKind.unknown` になる。 -/
def openFields : List (String × List String) :=
  [("SequenceArg", ["sequence_path"]), ("FunctionRefArg", ["function_path"]), ("SelectAs", ["type_name"]), ("GraphClause", ["graph_path"]), ("FilterFieldsArg", ["path_expression"]),
    ("TableAndColumnInfo", ["table_name"]), ("OnConflictClause", ["unique_constraint_name"]), ("ConnectionKeyValuePair", ["key"]), ("SpannerInterleaveClause", ["table_name"]),
    ("DescribeStatement", ["optional_identifier", "name", "optional_from_name"]), ("ShowStatement", ["identifier", "optional_name"]), ("TransactionIsolationLevel", ["identifier1", "identifier2"]),
    ("StartBatchStatement", ["batch_type"]), ("DropEntityStatement", ["entity_type", "name"]), ("DropFunctionStatement", ["name"]), ("DropTableFunctionStatement", ["name"]),
    ("DropAllRowAccessPoliciesStatement", ["table_name"]), ("DropMaterializedViewStatement", ["name"]), ("DropSnapshotTableStatement", ["name"]),
    ("RenameStatement", ["identifier", "old_name", "new_name"]), ("ImportStatement", ["name"]), ("ModuleStatement", ["name"]), ("CloneDataStatement", ["target_path"]),
    ("CreateConnectionStatement", ["name"]), ("CreateConstantStatement", ["name"]), ("CreateDatabaseStatement", ["name"]), ("CreateProcedureStatement", ["name", "language"]),
    ("ExportMetadataStatement", ["name_path"]), ("CallStatement", ["procedure_name"]), ("DefineTableStatement", ["name"]), ("CreateLocalityGroupStatement", ["name"]),
    ("CreateSnapshotStatement", ["name"]), ("CreateSnapshotTableStatement", ["name"]), ("AlterConstraintEnforcementAction", ["constraint_name"]),
    ("AlterConstraintSetOptionsAction", ["constraint_name"]), ("RenameToClause", ["new_name"]), ("AlterSubEntityAction", ["type", "name"]), ("AddSubEntityAction", ["type", "name"]),
    ("DropSubEntityAction", ["type", "name"]), ("AlterAllRowAccessPoliciesStatement", ["table_name_path"]), ("CreateEntityStatement", ["type", "name"]),
    ("DropPrivilegeRestrictionStatement", ["object_type", "name_path"]), ("DropRowAccessPolicyStatement", ["name", "table_name"]),
    ("CreatePrivilegeRestrictionStatement", ["object_type", "name_path"]), ("CreateRowAccessPolicyStatement", ["target_path", "name"]),
    ("CreateMaterializedViewStatement", ["replica_source"]), ("AlterPrivilegeRestrictionStatement", ["object_type"]), ("AlterRowAccessPolicyStatement", ["name"]),
    ("AlterEntityStatement", ["type"]), ("DefineMacroStatement", ["name"]), ("UndropStatement", ["name"]), ("RunStatement", ["target_path_expression"]),
    ("CreateSequenceStatement", ["name"]), ("CreateDataPolicyStatement", ["name"]), ("CreatePropertyGraphStatement", ["name"]), ("CreatePropertyGraphTypeStatement", ["name"]),
    ("GraphElementTypeList", ["element_types"]), ("GraphElementType", ["name"]), ("GraphNodeTypeReference", ["node_type_name"]), ("GraphPropertyDeclaration", ["name", "type"]),
    ("GraphElementTable", ["name"]), ("GraphNodeTableReference", ["node_table_identifier"]), ("GraphElementLabelAndProperties", ["label_name"]),
    ("GraphInlinedEdgeDefinition", ["referenced_table"]), ("GqlGraphPatternQuery", ["graph_reference"]), ("GqlLinearOpsQuery", ["graph_reference"]),
    ("GraphTableQuery", ["graph_reference"]), ("GraphElementLabel", ["name"]), ("GraphElementPatternFiller", ["variable_name"]), ("GraphPropertyNameAndValue", ["property_name"]),
    ("GraphPathPattern", ["path_name"]), ("GqlFor", ["identifier"]), ("GqlCallBase", ["name_capture_list"]), ("GqlLetVariableDefinition", ["identifier"]),
    ("GraphInsertElementPatternFiller", ["variable_name"]), ("GqlSetPropertyItem", ["property_path"]), ("GqlSetAllPropertiesItem", ["element_variable"]),
    ("GqlSetLabelItem", ["element_variable", "label_name"]), ("GqlRemovePropertyItem", ["property_path"]), ("GqlRemoveLabelItem", ["element_variable", "label_name"]),
    ("GqlDeleteItem", ["element_variable"])]

/-- 意味: 記述子の型の短い名前 `t` の、`settledFields` での名前。 -/
def keyOf (t : String) : String := fieldKey ("googlesql." ++ t ++ "Proto")

/-! Every field that can hold a name, a type or a text is settled or left open on purpose, and never both. -/
#guard pinnedKinds.all fun x => let k := keyOf x.1; x.2.all fun f => (fieldUse k f).isSome != openFields.any fun y => y.1 == k && y.2.contains f

/-! No entry is about a kind or a field that the descriptors do not have. -/
#guard (openFields ++ settledFields.flatMap (·.2)).all fun y => y.2.all fun f => pinnedKinds.any fun x => keyOf x.1 == y.1 && x.2.contains f

/-- 意味: 要求が許す文の種類（`scriptKinds`）のそれぞれと、その文を書く構文木の節の種類。文そのものの節と、その共通の部分と、受け付ける句と動作のもの。 -/
def statementNodes : List (String × List String) :=
  [("RESOLVED_QUERY_STMT", ["QueryStatement"]), ("RESOLVED_INSERT_STMT", ["InsertStatement", "ColumnList"]), ("RESOLVED_UPDATE_STMT", ["UpdateStatement", "UpdateSetValue"]),
    ("RESOLVED_DELETE_STMT", ["DeleteStatement"]), ("RESOLVED_MERGE_STMT", ["MergeStatement", "MergeAction", "ColumnList"]), ("RESOLVED_TRUNCATE_STMT", ["TruncateStatement"]),
    ("RESOLVED_CREATE_TABLE_STMT", ["CreateTableStatement", "CreateTableStmtBase", "CreateStatement", "ColumnDefinition", "PrimaryKey", "PrimaryKeyElement", "ForeignKey", "ForeignKeyReference",
      "ForeignKeyColumnAttribute", "OptionsEntry"]),
    ("RESOLVED_CREATE_TABLE_AS_SELECT_STMT", ["CreateTableStatement", "CreateTableStmtBase", "CreateStatement"]), ("RESOLVED_DROP_STMT", ["DropStatement", "DdlStatement"]),
    ("RESOLVED_ASSERT_STMT", ["AssertStatement"]), ("RESOLVED_GRANT_STMT", ["GrantStatement", "Privileges", "Privilege", "GranteeList"]),
    ("RESOLVED_REVOKE_STMT", ["RevokeStatement", "Privileges", "Privilege", "GranteeList"]), ("RESOLVED_ALTER_TABLE_SET_OPTIONS_STMT", ["AlterTableStatement", "AlterStatementBase", "SetOptionsAction"]),
    ("RESOLVED_ALTER_TABLE_STMT", ["AlterTableStatement", "AlterStatementBase", "SetOptionsAction", "AddColumnAction", "DropColumnAction", "RenameColumnAction", "AddConstraintAction",
      "DropPrimaryKeyAction", "DropConstraintAction", "AlterColumnOptionsAction", "AlterColumnDropNotNullAction", "AlterColumnTypeAction", "AlterColumnSetDefaultAction",
      "AlterColumnDropDefaultAction"]),
    ("RESOLVED_ALTER_VIEW_STMT", ["AlterViewStatement", "AlterStatementBase", "SetOptionsAction"]),
    ("RESOLVED_CREATE_FUNCTION_STMT", ["CreateFunctionStatement", "CreateFunctionStmtBase", "FunctionDeclaration", "FunctionParameter", "SqlFunctionBody"]),
    ("RESOLVED_CREATE_INDEX_STMT", ["CreateIndexStatement", "IndexItemList", "IndexStoringExpressionList", "IndexAllColumns"]), ("RESOLVED_ALTER_INDEX_STMT", ["AlterIndexStatement", "AlterStatementBase"]),
    ("RESOLVED_DROP_INDEX_STMT", ["DropIndexStatement", "DropSearchIndexStatement", "DropVectorIndexStatement"]),
    ("RESOLVED_CREATE_EXTERNAL_TABLE_STMT", ["CreateExternalTableStatement", "CreateTableStmtBase", "CreateStatement"]), ("RESOLVED_CREATE_MODEL_STMT", ["CreateModelStatement", "CreateStatement"]),
    ("RESOLVED_CREATE_VIEW_STMT", ["CreateViewStatement", "CreateViewStatementBase", "CreateStatement", "ColumnWithOptions"]), ("RESOLVED_ALTER_MODEL_STMT", ["AlterModelStatement", "AlterStatementBase"]),
    ("RESOLVED_ALTER_SCHEMA_STMT", ["AlterSchemaStatement", "AlterStatementBase"]), ("RESOLVED_ALTER_MATERIALIZED_VIEW_STMT", ["AlterMaterializedViewStatement", "AlterStatementBase"]),
    ("RESOLVED_CREATE_SCHEMA_STMT", ["CreateSchemaStatement", "CreateSchemaStmtBase", "CreateStatement"]), ("RESOLVED_EXPORT_MODEL_STMT", ["ExportModelStatement"]),
    ("RESOLVED_EXPORT_DATA_STMT", ["ExportDataStatement"])]

/-! A kind of statement that a request may ask for has its nodes listed, and each of them is in the descriptors and has no field that is left open. -/
#guard statementNodes.map (·.1) == scriptKinds
#guard statementNodes.all fun y => y.2.all fun k => let x := kindFacts ("googlesql.AST" ++ k ++ "Proto"); x.kind != .unknown && x.open_.isEmpty

/-- 意味: 名前からは値か組み立てに見えるが、書かれた値を変換することも渡すこともない節の種類。`BracedConstructorLhs` は項目の名前の側、`UpdateConstructor` は読まない関数、`DefaultLiteral` は `DEFAULT` という語。 -/
def noValueKinds : List String := ["BracedConstructorLhs", "UpdateConstructor", "DefaultLiteral"]

/-! Every kind that is named as a value, a construction or a cast is in a list, and every kind in a list is one of the descriptors. -/
#guard pinnedKinds.all fun x => match bare? "googlesql.AST" ("googlesql." ++ x.1 ++ "Proto") with
  | none => true
  | some k => !(["Literal", "Constructor", "Cast"].any fun w => (k.splitOn w).length != 1) ||
      (literalKinds ++ conversionKinds ++ carrierKinds ++ typedOnly.map (·.1) ++ noValueKinds ++ ["StringLiteralComponent", "BytesLiteralComponent"]).contains k
#guard (literalKinds ++ conversionKinds ++ carrierKinds ++ typedOnly.map (·.1) ++ noValueKinds).all fun k => pinnedKinds.any fun x => x.1 == "AST" ++ k

end Flowtract.GoogleSql.Tree
