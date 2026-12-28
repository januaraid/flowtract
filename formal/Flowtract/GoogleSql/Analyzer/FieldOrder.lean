import Flowtract.Proto.Descriptor

/-!
# Flowtract.GoogleSql.Analyzer.FieldOrder — the order in which the fields of an answer stand

The decoder puts the fields of a message in the order of its descriptor (`Proto.finishMsg`), and a rule takes them one after the other. A rule that names two fields in another order therefore reads
every answer that has only one of them, and fails on the first answer that has both: a failure of the tool for SQL that BigQuery runs. So the order is no matter of care: `Tree.message` asks for the proof
that the fields of the rule stand in the order written here (`placed`), and a rule in another order, with a field twice, or with a name the message type does not have does not compile.

`pinnedOrder` is not trusted. Every run computes the same table from the descriptors that decode the answers (`Descriptors.orderOf`) and ends as a failure where the two differ
(`Translate.checkBundle`, `Translate.checkBundle_order`).

To move to another build of the analyzer: write down what `orderOf` gives for it; the build then names the rules that no longer fit.
-/

namespace Flowtract.GoogleSql.Analyzer

open Flowtract.Proto (Descriptors)

/-- 意味: メッセージの型 `md` の項目が、どれも 1 つの oneof に属すること。そのようなメッセージには、項目は多くても 1 つしか現れない（`Proto.finishMsg` が、2 つ現れるものを断る）ので、順は問題にならない。 -/
def _root_.Flowtract.Proto.MsgDesc.alone (md : Flowtract.Proto.MsgDesc) : Bool := md.fields.size > 1 && md.fields.toList.all (·.oneof == some 0)

/-- 意味: 名前 `ts` のメッセージの型（始まりの `googlesql.` を除いた名前）ごとの、記述子 `ds` での、項目が互いに排他であること（`alone`）と、項目の名前の並び。記述子に無い型では空。 -/
def _root_.Flowtract.Proto.Descriptors.orderOf (ds : Descriptors) (ts : List String) : List (String × Bool × List String) :=
  ts.map fun t => (t, ((ds.message? ("googlesql." ++ t)).map fun md => (md.alone, md.fields.toList.map (·.name))).getD (false, []))

/-- Grouped by the number of bytes of the name, so that the kernel compares few texts to find a type. A type under a wrong length is not found, and its rule does not compile.

意味: 固定した解析器のビルドの、読み取りの規則があるメッセージの型と、項目が互いに排他であることと、項目の名前。名前の長さごとに分けてある。 -/
def pinnedBySize : List (Nat × List (String × Bool × List String)) :=
  [(9, [("TypeProto", false, ["type_kind", "array_type", "struct_type", "proto_type", "enum_type", "range_type", "graph_element_type", "graph_path_type",
    "map_type", "measure_type", "declarative_type", "file_descriptor_set", "extended_type_name"])]),
   (10, [("ValueProto", true, ["int32_value", "int64_value", "uint32_value", "uint64_value", "bool_value", "float_value", "double_value", "string_value",
     "bytes_value", "date_value", "enum_value", "array_value", "struct_value", "proto_value", "timestamp_value", "timestamp_pico_value",
     "timestamp_picos_value", "column_list_spec_value", "datetime_value", "time_value", "geography_value", "numeric_value", "bignumeric_value", "json_value",
     "interval_value", "tokenlist_value", "range_value", "uuid_value", "map_value", "variant_value", "__ValueProto__switch_must_have_a_default"])]),
   (13, [("ModelRefProto", false, ["name", "serialization_id", "full_name"]), ("EnumTypeProto", false, ["enum_name", "enum_file_name", "file_descriptor_set_index", "catalog_name_path", "is_opaque"]), ("TableRefProto", false,
     ["name", "serialization_id", "full_name"])]),
   (14, [("ArrayTypeProto", false, ["element_type"]), ("RangeTypeProto", false, ["element_type"])]),
   (15, [("StructTypeProto", false, ["field"])]),
   (16, [("FunctionRefProto", false, ["name"]), ("StructFieldProto", false, ["field_name", "field_type"]), ("TVFRelationProto", false, ["column",
     "is_value_table"]), ("ValueProto.Array", false, ["element"]), ("ValueProto.Range", false, ["start", "end"])]),
   (17, [("ResolvedCastProto", false, ["parent", "expr", "return_null_on_error", "extended_cast", "format", "time_zone", "type_modifiers"]),
     ("ResolvedCubeProto", false, ["parent", "cube_column_list"]), ("ResolvedExprProto", false, ["parent", "type", "type_annotation_map"]),
     ("ResolvedScanProto", false, ["parent", "column_list", "hint_list", "is_ordered", "node_source"]), ("TVFSignatureProto", false, ["argument", "options",
     "output_schema", "output_table_schema"]), ("ValueProto.Struct", false, ["field"])]),
   (18, [("ResolvedModelProto", false, ["parent", "model"]), ("TypeModifiersProto", false, ["type_parameters", "collation"]), ("ValueWithTypeProto", false,
     ["type", "annotation_map", "value"])]),
   (19, [("ResolvedColumnProto", false, ["column_id", "table_name", "name", "type", "annotation_map"]), ("ResolvedOptionProto", false, ["parent", "qualifier",
     "name", "value", "assignment_op"]), ("ResolvedRollupProto", false, ["parent", "rollup_column_list"]), ("TypeParametersProto", false,
     ["string_type_parameters", "numeric_type_parameters", "extended_type_parameters", "timestamp_type_parameters", "vector_type_parameters",
     "child_list"])]),
   (20, [("ResolvedLiteralProto", false, ["parent", "value", "has_explicit_type", "float_literal_id", "preserve_in_literal_remover"]),
     ("ResolvedTVFScanProto", false, ["parent", "tvf", "signature", "argument_list", "column_index_list", "alias", "function_call_signature"])]),
   (21, [("ResolvedDMLValueProto", false, ["parent", "value"]), ("ResolvedDropStmtProto", false, ["parent", "object_type", "is_if_exists", "name_path",
     "drop_mode"]), ("ResolvedJoinScanProto", false, ["parent", "join_type", "left_scan", "right_scan", "join_expr", "has_using", "is_lateral",
     "parameter_list"]), ("ResolvedWithExprProto", false, ["parent", "assignment_list", "expr"]), ("ResolvedWithScanProto", false, ["parent",
     "with_entry_list", "query", "recursive"])]),
   (22, [("FunctionSignatureProto", false, ["argument", "return_type", "context_id", "options"]), ("ResolvedArrayScanProto", false, ["parent", "input_scan",
     "array_expr_list", "element_column_list", "array_offset_column", "join_expr", "is_outer", "array_zip_mode"]), ("ResolvedColumnRefProto", false,
     ["parent", "column", "is_correlated"]), ("ResolvedGrantStmtProto", false, ["parent"]), ("ResolvedInsertRowProto", false, ["parent", "value_list"]),
     ("ResolvedMergeStmtProto", false, ["parent", "table_scan", "column_access_list", "from_scan", "merge_expr", "when_clause_list"]),
     ("ResolvedMergeWhenProto", false, ["parent", "match_type", "match_expr", "action_type", "insert_column_list", "insert_row", "update_item_list"]),
     ("ResolvedPivotScanProto", false, ["parent", "input_scan", "group_by_list", "pivot_expr_list", "for_expr", "pivot_value_list", "pivot_column_list",
     "pivot_value_collation"]), ("ResolvedPrivilegeProto", false, ["parent", "action_type", "unit_list"]), ("ResolvedQueryStmtProto", false, ["parent",
     "output_column_list", "is_value_table", "query"]), ("ResolvedTableScanProto", false, ["parent", "table", "for_system_time_expr", "column_index_list",
     "alias", "lock_mode", "read_as_row_type", "table_column_list", "name_string"]), ("ResolvedWithEntryProto", false, ["parent", "with_query_name",
     "with_subquery"]), ("TVFRelationColumnProto", false, ["name", "type", "is_pseudo_column", "is_passthrough_column", "annotation_map",
     "name_parse_location_range", "type_parse_location_range", "type_modifiers"])]),
   (23, [("ResolvedAssertStmtProto", false, ["parent", "expression", "description"]), ("ResolvedDMLDefaultProto", false, ["parent"]),
     ("ResolvedDeleteStmtProto", false, ["parent", "table_scan", "assert_rows_modified", "returning", "column_access_list", "array_offset_column",
     "where_expr", "timestamp_version_column", "using_scan"]), ("ResolvedFilterScanProto", false, ["parent", "input_scan", "filter_expr"]),
     ("ResolvedForeignKeyProto", false, ["parent", "constraint_name", "referencing_column_offset_list", "referenced_table", "referenced_column_offset_list",
     "match_mode", "update_action", "delete_action", "enforced", "option_list", "referencing_column_list"]), ("ResolvedInsertStmtProto", false, ["parent",
     "table_scan", "insert_mode", "assert_rows_modified", "returning", "insert_column_list", "query_parameter_list", "query", "query_output_column_list",
     "row_list", "column_access_list", "on_conflict_clause", "topologically_sorted_generated_column_id_list", "generated_column_expr_list",
     "timestamp_version_column", "temporal_at", "insert_column_using_list", "insert_row_column_list"]), ("ResolvedMakeStructProto", false, ["parent",
     "field_list"]), ("ResolvedPrimaryKeyProto", false, ["parent", "column_offset_list", "option_list", "unenforced", "constraint_name", "column_name_list"]),
     ("ResolvedRevokeStmtProto", false, ["parent"]), ("ResolvedSampleScanProto", false, ["parent", "input_scan", "method", "size", "unit",
     "repeatable_argument", "weight_column", "partition_by_list"]), ("ResolvedUnpivotArgProto", false, ["parent", "column_list"]), ("ResolvedUpdateItemProto",
     false, ["parent", "target", "set_value", "element_column", "update_item_element_list", "delete_list", "update_list", "insert_list"]),
     ("ResolvedUpdateStmtProto", false, ["parent", "table_scan", "column_access_list", "assert_rows_modified", "returning", "array_offset_column",
     "where_expr", "update_item_list", "from_scan", "topologically_sorted_generated_column_id_list", "generated_column_expr_list", "timestamp_version_column",
     "temporal_at"])]),
   (24, [("ResolvedGroupingSetProto", false, ["parent", "group_by_column_list"]), ("ResolvedOrderByItemProto", false, ["parent", "column_ref",
     "collation_name", "is_descending", "null_order", "collation"]), ("ResolvedOrderByScanProto", false, ["parent", "input_scan", "order_by_item_list"]),
     ("ResolvedPivotColumnProto", false, ["parent", "column", "pivot_expr_index", "pivot_value_index"]), ("ResolvedProjectScanProto", false, ["parent",
     "expr_list", "input_scan"]), ("ResolvedUnpivotScanProto", false, ["parent", "input_scan", "value_column_list", "label_column", "label_list",
     "unpivot_arg_list", "projected_input_column_list", "include_nulls"]), ("ResolvedWindowFrameProto", false, ["parent", "frame_unit", "start_expr",
     "end_expr"]), ("ResolvedWithRefScanProto", false, ["parent", "with_query_name"])]),
   (25, [("FunctionArgumentTypeProto", false, ["kind", "type", "num_occurrences", "options", "lambda", "type_modifiers"]), ("ResolvedAnalyticScanProto",
     false, ["parent", "input_scan", "function_group_list"]), ("ResolvedColumnHolderProto", false, ["parent", "column"]), ("ResolvedFunctionCallProto", false,
     ["parent", "function_call_info"]), ("ResolvedGetJsonFieldProto", false, ["parent", "expr", "field_name"]), ("ResolvedGroupingCallProto", false,
     ["parent", "group_by_column", "output_column"]), ("ResolvedOutputColumnProto", false, ["parent", "name", "column"]), ("ResolvedSubqueryExprProto", false,
     ["parent", "subquery_type", "parameter_list", "in_expr", "in_collation", "subquery", "hint_list"]), ("ResolvedTruncateStmtProto", false, ["parent",
     "table_scan", "where_expr"]), ("StringTypeParametersProto", true, ["max_length", "is_max_length"])]),
   (26, [("NumericTypeParametersProto", false, ["precision", "is_max_precision", "scale"]), ("ResolvedAggregateScanProto", false, ["parent"]),
     ("ResolvedAlterViewStmtProto", false, ["parent"]), ("ResolvedRecursiveScanProto", false, ["parent", "op_type", "non_recursive_term", "recursive_term",
     "recursion_depth_modifier"]), ("ResolvedSingleRowScanProto", false, ["parent"])]),
   (27, [("ResolvedAlterModelStmtProto", false, ["parent"]), ("ResolvedAlterTableStmtProto", false, ["parent", "table_scan"]), ("ResolvedComputedColumnProto",
     false, ["parent", "column", "expr"]), ("ResolvedCreateViewBaseProto", false, ["parent", "option_list", "output_column_list", "has_explicit_columns",
     "query", "sql", "sql_security", "is_value_table", "recursive", "column_definition_list"]), ("ResolvedCreateViewStmtProto", false, ["parent"]),
     ("ResolvedExportDataStmtProto", false, ["parent", "connection_list", "option_list", "output_column_list", "is_value_table", "query"]),
     ("ResolvedGetStructFieldProto", false, ["parent", "expr", "field_idx", "field_expr_is_positional"]), ("ResolvedWindowOrderingProto", false, ["parent",
     "order_by_item_list", "hint_list"]), ("TableValuedFunctionRefProto", false, ["name"])]),
   (28, [("ResolvedAddColumnActionProto", false, ["parent", "is_if_not_exists", "column_definition"]), ("ResolvedAlterObjectStmtProto", false, ["parent",
     "name_path", "alter_action_list", "is_if_exists"]), ("ResolvedAlterSchemaStmtProto", false, ["parent"]), ("ResolvedCreateModelStmtProto", false,
     ["parent", "option_list", "output_column_list", "query", "aliased_query_list", "transform_input_column_list", "transform_list",
     "transform_output_column_list", "transform_analytic_function_group_list", "input_column_definition_list", "output_column_definition_list", "is_remote",
     "connection_list"]), ("ResolvedCreateStatementProto", false, ["parent", "name_path", "create_scope", "create_mode"]), ("ResolvedCreateTableStmtProto",
     false, ["parent", "clone_from", "copy_from", "partition_by_list", "cluster_by_list"]), ("ResolvedExportModelStmtProto", false, ["parent",
     "model_name_path", "connection_list", "option_list"]), ("ResolvedGroupingSetListProto", false, ["parent", "elem_list"]), ("ResolvedLimitOffsetScanProto",
     false, ["parent", "input_scan", "limit", "offset"]), ("ResolvedWindowFrameExprProto", false, ["parent", "boundary_type", "expression"])]),
   (29, [("ResolvedColumnDefinitionProto", false, ["parent", "name", "type", "annotations", "is_hidden", "column", "generated_column_info", "default_value"]),
     ("ResolvedCreateSchemaStmtProto", false, ["parent", "collation_name"]), ("ResolvedDropColumnActionProto", false, ["parent", "is_if_exists", "name"]),
     ("ResolvedFunctionArgumentProto", false, ["parent", "expr", "scan", "model", "connection_list", "descriptor_arg", "argument_column_list",
     "inline_lambda", "sequence", "graph", "function_ref", "argument_alias", "partition_by_list", "order_by_list"]), ("ResolvedFunctionCallBaseProto", false,
     ["parent", "function", "signature", "argument_list", "generic_argument_list", "error_mode", "hint_list", "collation_list"]),
     ("ResolvedRecursiveRefScanProto", false, ["parent"]), ("ResolvedSetOperationItemProto", false, ["parent", "scan", "output_column_list"]),
     ("ResolvedSetOperationScanProto", false, ["parent", "op_type", "input_item_list", "column_match_mode", "column_propagation_mode"]),
     ("ResolvedSetOptionsActionProto", false, ["parent", "option_list"]), ("local_service.AnalyzeResponse", false, ["resolved_statement",
     "resolved_expression", "resume_byte_position"])]),
   (30, [("ResolvedAggregateScanBaseProto", false, ["parent", "input_scan", "group_by_list", "collation_list", "aggregate_list", "grouping_set_list",
     "rollup_column_list", "grouping_call_list"]), ("ResolvedAlterColumnActionProto", false, ["parent", "is_if_exists", "column"]),
     ("ResolvedColumnAnnotationsProto", false, ["parent", "collation_name", "not_null", "option_list", "child_list", "type_parameters"]),
     ("ResolvedGrantOrRevokeStmtProto", false, ["parent", "privilege_list", "object_type_list", "name_path", "grantee_list", "grantee_expr_list"])]),
   (31, [("ResolvedCreateFunctionStmtProto", false, ["parent", "has_explicit_return_type", "return_type", "argument_name_list", "signature", "is_aggregate",
     "language", "code", "aggregate_expression_list", "function_expression", "option_list", "sql_security", "determinism_level", "is_remote",
     "connection_list"]), ("ResolvedGroupingSetProductProto", false, ["parent", "input_list"]), ("ResolvedRenameColumnActionProto", false, ["parent",
     "is_if_exists", "name", "new_name"]), ("ResolvedWindowPartitioningProto", false, ["parent", "partition_by_list", "hint_list", "collation_list"])]),
   (32, [("ResolvedAddConstraintActionProto", false, ["parent", "is_if_not_exists", "constraint", "table"]), ("ResolvedCreateTableStmtBaseProto", false,
     ["parent", "option_list", "column_definition_list", "pseudo_column_list", "primary_key", "foreign_key_list", "check_constraint_list", "is_value_table",
     "like_table", "collation_name", "connection_list"])]),
   (33, [("ResolvedAnalyticFunctionCallProto", false, ["parent", "window_frame"]), ("ResolvedCreateSchemaStmtBaseProto", false, ["parent", "option_list"]),
     ("ResolvedDropConstraintActionProto", false, ["parent", "is_if_exists", "name"]), ("ResolvedDropPrimaryKeyActionProto", false, ["parent",
     "is_if_exists"]), ("ResolvedWithPartitionColumnsProto", false, ["parent", "column_definition_list"])]),
   (34, [("ResolvedAggregateFunctionCallProto", false, ["parent", "having_modifier", "order_by_item_list", "limit", "function_call_info", "group_by_list",
     "group_by_hint_list", "group_by_aggregate_list", "having_expr"]), ("ResolvedAnalyticFunctionGroupProto", false, ["parent", "partition_by", "order_by",
     "analytic_function_list"])]),
   (35, [("ResolvedGroupingSetMultiColumnProto", false, ["parent", "column_list"])]),
   (36, [("ResolvedAggregateHavingModifierProto", false, ["parent", "kind", "having_expr"]), ("ResolvedCreateExternalTableStmtProto", false, ["parent",
     "with_partition_columns"]), ("ResolvedCreateTableAsSelectStmtProto", false, ["parent"])]),
   (37, [("ResolvedAlterColumnOptionsActionProto", false, ["parent", "option_list"]), ("ResolvedAlterTableSetOptionsStmtProto", false, ["parent", "name_path",
     "option_list", "is_if_exists"])]),
   (38, [("ResolvedAlterMaterializedViewStmtProto", false, ["parent"]), ("ResolvedNonScalarFunctionCallBaseProto", false, ["parent", "distinct",
     "null_handling_modifier", "where_expr"])]),
   (40, [("ResolvedAlterColumnSetDefaultActionProto", false, ["parent", "default_value"]), ("ResolvedCreateTableAsSelectStmtBaseProto", false, ["parent",
     "partition_by_list", "cluster_by_list", "output_column_list", "query"])]),
   (41, [("ResolvedAlterColumnDropDefaultActionProto", false, ["parent"]), ("ResolvedAlterColumnDropNotNullActionProto", false, ["parent"]),
     ("ResolvedAlterColumnSetDataTypeActionProto", false, ["parent", "updated_type", "updated_type_parameters", "updated_annotations"])])]

/-- 意味: `pinnedBySize` の、型の一覧。項目の名前は、記述子の順。 -/
def pinnedOrder : List (String × Bool × List String) := pinnedBySize.flatMap (·.2)

/-- 意味: 型 `t` のメッセージの項目の名前 `fs` が、`pinnedOrder` にあり、その順に並び、重ならないこと。項目が互いに排他である型では、順は問わない。型が表に無ければ偽。 -/
def placed (t : String) (fs : List String) : Bool :=
  ((pinnedBySize.lookup t.utf8ByteSize).bind (·.lookup t)).any fun (alone, all) => fs.isSublist all || alone && fs.all all.contains && fs.eraseDups.length == fs.length

end Flowtract.GoogleSql.Analyzer
