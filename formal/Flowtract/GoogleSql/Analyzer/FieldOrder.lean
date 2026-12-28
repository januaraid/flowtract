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

/-- 意味: 名前 `ts` のメッセージの型（始まりの `googlesql.` を除いた名前）ごとの、記述子 `ds` での項目の名前の並び。記述子に無い型では空。 -/
def _root_.Flowtract.Proto.Descriptors.orderOf (ds : Descriptors) (ts : List String) : List (String × List String) :=
  ts.map fun t => (t, ((ds.message? ("googlesql." ++ t)).map fun md => md.fields.toList.map (·.name)).getD [])

/-- 意味: 固定した解析器のビルドの、読み取りの規則があるメッセージの型と、その項目の名前。記述子の順。 -/
def pinnedOrder : List (String × List String) :=
  [("ArrayTypeProto", ["element_type"]), ("EnumTypeProto", ["enum_name", "enum_file_name", "file_descriptor_set_index", "catalog_name_path", "is_opaque"]),
   ("FunctionArgumentTypeProto", ["kind", "type", "num_occurrences", "options", "lambda", "type_modifiers"]), ("FunctionRefProto", ["name"]),
   ("FunctionSignatureProto", ["argument", "return_type", "context_id", "options"]),
   ("NumericTypeParametersProto", ["precision", "is_max_precision", "scale"]), ("RangeTypeProto", ["element_type"]),
   ("ResolvedAddColumnActionProto", ["parent", "is_if_not_exists", "column_definition"]),
   ("ResolvedAddConstraintActionProto", ["parent", "is_if_not_exists", "constraint", "table"]),
   ("ResolvedAggregateFunctionCallProto", ["parent", "having_modifier", "order_by_item_list", "limit", "function_call_info", "group_by_list",
     "group_by_hint_list", "group_by_aggregate_list", "having_expr"]), ("ResolvedAggregateHavingModifierProto", ["parent", "kind", "having_expr"]),
   ("ResolvedAggregateScanBaseProto", ["parent", "input_scan", "group_by_list", "collation_list", "aggregate_list", "grouping_set_list",
     "rollup_column_list", "grouping_call_list"]), ("ResolvedAggregateScanProto", ["parent"]),
   ("ResolvedAlterColumnActionProto", ["parent", "is_if_exists", "column"]), ("ResolvedAlterColumnDropDefaultActionProto", ["parent"]),
   ("ResolvedAlterColumnDropNotNullActionProto", ["parent"]), ("ResolvedAlterColumnOptionsActionProto", ["parent", "option_list"]),
   ("ResolvedAlterColumnSetDataTypeActionProto", ["parent", "updated_type", "updated_type_parameters", "updated_annotations"]),
   ("ResolvedAlterColumnSetDefaultActionProto", ["parent", "default_value"]), ("ResolvedAlterMaterializedViewStmtProto", ["parent"]),
   ("ResolvedAlterModelStmtProto", ["parent"]), ("ResolvedAlterObjectStmtProto", ["parent", "name_path", "alter_action_list", "is_if_exists"]),
   ("ResolvedAlterSchemaStmtProto", ["parent"]), ("ResolvedAlterTableSetOptionsStmtProto", ["parent", "name_path", "option_list", "is_if_exists"]),
   ("ResolvedAlterTableStmtProto", ["parent", "table_scan"]), ("ResolvedAlterViewStmtProto", ["parent"]),
   ("ResolvedAnalyticFunctionCallProto", ["parent", "window_frame"]),
   ("ResolvedAnalyticFunctionGroupProto", ["parent", "partition_by", "order_by", "analytic_function_list"]),
   ("ResolvedAnalyticScanProto", ["parent", "input_scan", "function_group_list"]),
   ("ResolvedArrayScanProto", ["parent", "input_scan", "array_expr_list", "element_column_list", "array_offset_column", "join_expr", "is_outer",
     "array_zip_mode"]), ("ResolvedAssertStmtProto", ["parent", "expression", "description"]),
   ("ResolvedCastProto", ["parent", "expr", "return_null_on_error", "extended_cast", "format", "time_zone", "type_modifiers"]),
   ("ResolvedColumnAnnotationsProto", ["parent", "collation_name", "not_null", "option_list", "child_list", "type_parameters"]),
   ("ResolvedColumnDefinitionProto", ["parent", "name", "type", "annotations", "is_hidden", "column", "generated_column_info", "default_value"]),
   ("ResolvedColumnHolderProto", ["parent", "column"]), ("ResolvedColumnProto", ["column_id", "table_name", "name", "type", "annotation_map"]),
   ("ResolvedColumnRefProto", ["parent", "column", "is_correlated"]), ("ResolvedComputedColumnProto", ["parent", "column", "expr"]),
   ("ResolvedCreateExternalTableStmtProto", ["parent", "with_partition_columns"]),
   ("ResolvedCreateFunctionStmtProto", ["parent", "has_explicit_return_type", "return_type", "argument_name_list", "signature", "is_aggregate", "language",
     "code", "aggregate_expression_list", "function_expression", "option_list", "sql_security", "determinism_level", "is_remote", "connection_list"]),
   ("ResolvedCreateModelStmtProto", ["parent", "option_list", "output_column_list", "query", "aliased_query_list", "transform_input_column_list",
     "transform_list", "transform_output_column_list", "transform_analytic_function_group_list", "input_column_definition_list",
     "output_column_definition_list", "is_remote", "connection_list"]), ("ResolvedCreateSchemaStmtBaseProto", ["parent", "option_list"]),
   ("ResolvedCreateSchemaStmtProto", ["parent", "collation_name"]),
   ("ResolvedCreateStatementProto", ["parent", "name_path", "create_scope", "create_mode"]),
   ("ResolvedCreateTableAsSelectStmtBaseProto", ["parent", "partition_by_list", "cluster_by_list", "output_column_list", "query"]),
   ("ResolvedCreateTableAsSelectStmtProto", ["parent"]),
   ("ResolvedCreateTableStmtBaseProto", ["parent", "option_list", "column_definition_list", "pseudo_column_list", "primary_key", "foreign_key_list",
     "check_constraint_list", "is_value_table", "like_table", "collation_name", "connection_list"]),
   ("ResolvedCreateTableStmtProto", ["parent", "clone_from", "copy_from", "partition_by_list", "cluster_by_list"]),
   ("ResolvedCreateViewBaseProto", ["parent", "option_list", "output_column_list", "has_explicit_columns", "query", "sql", "sql_security", "is_value_table",
     "recursive", "column_definition_list"]), ("ResolvedCreateViewStmtProto", ["parent"]), ("ResolvedCubeProto", ["parent", "cube_column_list"]),
   ("ResolvedDMLDefaultProto", ["parent"]), ("ResolvedDMLValueProto", ["parent", "value"]),
   ("ResolvedDeleteStmtProto", ["parent", "table_scan", "assert_rows_modified", "returning", "column_access_list", "array_offset_column", "where_expr",
     "timestamp_version_column", "using_scan"]), ("ResolvedDropColumnActionProto", ["parent", "is_if_exists", "name"]),
   ("ResolvedDropConstraintActionProto", ["parent", "is_if_exists", "name"]), ("ResolvedDropPrimaryKeyActionProto", ["parent", "is_if_exists"]),
   ("ResolvedDropStmtProto", ["parent", "object_type", "is_if_exists", "name_path", "drop_mode"]),
   ("ResolvedExportDataStmtProto", ["parent", "connection_list", "option_list", "output_column_list", "is_value_table", "query"]),
   ("ResolvedExportModelStmtProto", ["parent", "model_name_path", "connection_list", "option_list"]),
   ("ResolvedExprProto", ["parent", "type", "type_annotation_map"]), ("ResolvedFilterScanProto", ["parent", "input_scan", "filter_expr"]),
   ("ResolvedForeignKeyProto", ["parent", "constraint_name", "referencing_column_offset_list", "referenced_table", "referenced_column_offset_list",
     "match_mode", "update_action", "delete_action", "enforced", "option_list", "referencing_column_list"]),
   ("ResolvedFunctionArgumentProto", ["parent", "expr", "scan", "model", "connection_list", "descriptor_arg", "argument_column_list", "inline_lambda",
     "sequence", "graph", "function_ref", "argument_alias", "partition_by_list", "order_by_list"]),
   ("ResolvedFunctionCallBaseProto", ["parent", "function", "signature", "argument_list", "generic_argument_list", "error_mode", "hint_list",
     "collation_list"]), ("ResolvedFunctionCallProto", ["parent", "function_call_info"]), ("ResolvedGetJsonFieldProto", ["parent", "expr", "field_name"]),
   ("ResolvedGetStructFieldProto", ["parent", "expr", "field_idx", "field_expr_is_positional"]),
   ("ResolvedGrantOrRevokeStmtProto", ["parent", "privilege_list", "object_type_list", "name_path", "grantee_list", "grantee_expr_list"]),
   ("ResolvedGrantStmtProto", ["parent"]), ("ResolvedGroupingCallProto", ["parent", "group_by_column", "output_column"]),
   ("ResolvedGroupingSetListProto", ["parent", "elem_list"]), ("ResolvedGroupingSetMultiColumnProto", ["parent", "column_list"]),
   ("ResolvedGroupingSetProductProto", ["parent", "input_list"]), ("ResolvedGroupingSetProto", ["parent", "group_by_column_list"]),
   ("ResolvedInsertRowProto", ["parent", "value_list"]),
   ("ResolvedInsertStmtProto", ["parent", "table_scan", "insert_mode", "assert_rows_modified", "returning", "insert_column_list", "query_parameter_list",
     "query", "query_output_column_list", "row_list", "column_access_list", "on_conflict_clause", "topologically_sorted_generated_column_id_list",
     "generated_column_expr_list", "timestamp_version_column", "temporal_at", "insert_column_using_list", "insert_row_column_list"]),
   ("ResolvedJoinScanProto", ["parent", "join_type", "left_scan", "right_scan", "join_expr", "has_using", "is_lateral", "parameter_list"]),
   ("ResolvedLimitOffsetScanProto", ["parent", "input_scan", "limit", "offset"]),
   ("ResolvedLiteralProto", ["parent", "value", "has_explicit_type", "float_literal_id", "preserve_in_literal_remover"]),
   ("ResolvedMakeStructProto", ["parent", "field_list"]),
   ("ResolvedMergeStmtProto", ["parent", "table_scan", "column_access_list", "from_scan", "merge_expr", "when_clause_list"]),
   ("ResolvedMergeWhenProto", ["parent", "match_type", "match_expr", "action_type", "insert_column_list", "insert_row", "update_item_list"]),
   ("ResolvedModelProto", ["parent", "model"]), ("ResolvedNonScalarFunctionCallBaseProto", ["parent", "distinct", "null_handling_modifier", "where_expr"]),
   ("ResolvedOptionProto", ["parent", "qualifier", "name", "value", "assignment_op"]),
   ("ResolvedOrderByItemProto", ["parent", "column_ref", "collation_name", "is_descending", "null_order", "collation"]),
   ("ResolvedOrderByScanProto", ["parent", "input_scan", "order_by_item_list"]), ("ResolvedOutputColumnProto", ["parent", "name", "column"]),
   ("ResolvedPivotColumnProto", ["parent", "column", "pivot_expr_index", "pivot_value_index"]),
   ("ResolvedPivotScanProto", ["parent", "input_scan", "group_by_list", "pivot_expr_list", "for_expr", "pivot_value_list", "pivot_column_list",
     "pivot_value_collation"]),
   ("ResolvedPrimaryKeyProto", ["parent", "column_offset_list", "option_list", "unenforced", "constraint_name", "column_name_list"]),
   ("ResolvedPrivilegeProto", ["parent", "action_type", "unit_list"]), ("ResolvedProjectScanProto", ["parent", "expr_list", "input_scan"]),
   ("ResolvedQueryStmtProto", ["parent", "output_column_list", "is_value_table", "query"]), ("ResolvedRecursiveRefScanProto", ["parent"]),
   ("ResolvedRecursiveScanProto", ["parent", "op_type", "non_recursive_term", "recursive_term", "recursion_depth_modifier"]),
   ("ResolvedRenameColumnActionProto", ["parent", "is_if_exists", "name", "new_name"]), ("ResolvedRevokeStmtProto", ["parent"]),
   ("ResolvedRollupProto", ["parent", "rollup_column_list"]),
   ("ResolvedSampleScanProto", ["parent", "input_scan", "method", "size", "unit", "repeatable_argument", "weight_column", "partition_by_list"]),
   ("ResolvedScanProto", ["parent", "column_list", "hint_list", "is_ordered", "node_source"]),
   ("ResolvedSetOperationItemProto", ["parent", "scan", "output_column_list"]),
   ("ResolvedSetOperationScanProto", ["parent", "op_type", "input_item_list", "column_match_mode", "column_propagation_mode"]),
   ("ResolvedSetOptionsActionProto", ["parent", "option_list"]), ("ResolvedSingleRowScanProto", ["parent"]),
   ("ResolvedSubqueryExprProto", ["parent", "subquery_type", "parameter_list", "in_expr", "in_collation", "subquery", "hint_list"]),
   ("ResolvedTVFScanProto", ["parent", "tvf", "signature", "argument_list", "column_index_list", "alias", "function_call_signature"]),
   ("ResolvedTableScanProto", ["parent", "table", "for_system_time_expr", "column_index_list", "alias", "lock_mode", "read_as_row_type", "table_column_list",
     "name_string"]), ("ResolvedTruncateStmtProto", ["parent", "table_scan", "where_expr"]), ("ResolvedUnpivotArgProto", ["parent", "column_list"]),
   ("ResolvedUnpivotScanProto", ["parent", "input_scan", "value_column_list", "label_column", "label_list", "unpivot_arg_list",
     "projected_input_column_list", "include_nulls"]),
   ("ResolvedUpdateItemProto", ["parent", "target", "set_value", "element_column", "update_item_element_list", "delete_list", "update_list", "insert_list"]),
   ("ResolvedUpdateStmtProto", ["parent", "table_scan", "column_access_list", "assert_rows_modified", "returning", "array_offset_column", "where_expr",
     "update_item_list", "from_scan", "topologically_sorted_generated_column_id_list", "generated_column_expr_list", "timestamp_version_column",
     "temporal_at"]), ("ResolvedWindowFrameExprProto", ["parent", "boundary_type", "expression"]),
   ("ResolvedWindowFrameProto", ["parent", "frame_unit", "start_expr", "end_expr"]),
   ("ResolvedWindowOrderingProto", ["parent", "order_by_item_list", "hint_list"]),
   ("ResolvedWindowPartitioningProto", ["parent", "partition_by_list", "hint_list", "collation_list"]),
   ("ResolvedWithEntryProto", ["parent", "with_query_name", "with_subquery"]), ("ResolvedWithExprProto", ["parent", "assignment_list", "expr"]),
   ("ResolvedWithPartitionColumnsProto", ["parent", "column_definition_list"]), ("ResolvedWithRefScanProto", ["parent", "with_query_name"]),
   ("ResolvedWithScanProto", ["parent", "with_entry_list", "query", "recursive"]), ("StringTypeParametersProto", ["max_length", "is_max_length"]),
   ("StructFieldProto", ["field_name", "field_type"]), ("StructTypeProto", ["field"]),
   ("TVFRelationColumnProto", ["name", "type", "is_pseudo_column", "is_passthrough_column", "annotation_map", "name_parse_location_range",
     "type_parse_location_range", "type_modifiers"]), ("TVFRelationProto", ["column", "is_value_table"]),
   ("TVFSignatureProto", ["argument", "options", "output_schema", "output_table_schema"]), ("TableRefProto", ["name", "serialization_id", "full_name"]),
   ("TableValuedFunctionRefProto", ["name"]), ("TypeModifiersProto", ["type_parameters", "collation"]),
   ("TypeParametersProto", ["string_type_parameters", "numeric_type_parameters", "extended_type_parameters", "timestamp_type_parameters",
     "vector_type_parameters", "child_list"]),
   ("TypeProto", ["type_kind", "array_type", "struct_type", "proto_type", "enum_type", "range_type", "graph_element_type", "graph_path_type", "map_type",
     "measure_type", "declarative_type", "file_descriptor_set", "extended_type_name"]),
   ("ValueProto", ["int32_value", "int64_value", "uint32_value", "uint64_value", "bool_value", "float_value", "double_value", "string_value", "bytes_value",
     "date_value", "enum_value", "array_value", "struct_value", "proto_value", "timestamp_value", "timestamp_pico_value", "timestamp_picos_value",
     "column_list_spec_value", "datetime_value", "time_value", "geography_value", "numeric_value", "bignumeric_value", "json_value", "interval_value",
     "tokenlist_value", "range_value", "uuid_value", "map_value", "variant_value", "__ValueProto__switch_must_have_a_default"]),
   ("ValueProto.Array", ["element"]), ("ValueProto.Range", ["start", "end"]), ("ValueProto.Struct", ["field"]),
   ("ValueWithTypeProto", ["type", "annotation_map", "value"]),
   ("local_service.AnalyzeResponse", ["resolved_statement", "resolved_expression", "resume_byte_position"])]

/-- 意味: 型 `t` のメッセージの項目の名前 `fs` が、`pinnedOrder` にあり、その順に並び、重ならないこと。型が表に無ければ偽。 -/
def placed (t : String) (fs : List String) : Bool := (pinnedOrder.lookup t).any (fs.isSublist ·)

end Flowtract.GoogleSql.Analyzer
