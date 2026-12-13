# Corpus: analyzer verdict and converter verdict per case

One row per case of the shared corpus (the case files are not part of this directory). A finite corpus is not a proof of anything.

```json
{
 "statements": 239,
 "helper_process_ms": [
  3094,
  3029
 ],
 "converter_process_ms": [
  597,
  360
 ],
 "module_load_ms": 1869.068,
 "init_ms": 2.479,
 "determinism": {
  "files_compared": 631,
  "identical": true
 },
 "by_class": {
  "analyzer rejected": 87,
  "converted-query-only": 15,
  "converter rejected: no-registry-entry": 3,
  "converter rejected: script-input": 4,
  "converter rejected: unconsumed-field": 1,
  "converter rejected: unsupported-function": 5,
  "converter rejected: unsupported-node": 79,
  "converter rejected: unsupported-shape": 1,
  "converter rejected: unsupported-type": 43,
  "converter rejected: unsupported-value": 1
 },
 "handover_bytes": {
  "median": 5283.5,
  "p95": 10391,
  "max": 22274
 },
 "response_pb_bytes": {
  "median": 1144.0,
  "p95": 2290,
  "max": 4790
 },
 "ms_per_statement": {
  "encode": {
   "median": 0.867,
   "p95": 0.954,
   "max": 1.396
  },
  "analyze": {
   "median": 2.404,
   "p95": 4.547,
   "max": 6.821
  },
  "to_json": {
   "median": 0.579,
   "p95": 0.764,
   "max": 1.499
  },
  "lean_parse": {
   "median": 0.034,
   "p95": 0.063,
   "max": 0.126
  },
  "lean_convert": {
   "median": 0.034,
   "p95": 0.06,
   "max": 0.138
  }
 }
}
```

| statement | analyzer | converter |
| --- | --- | --- |
| 001_select_columns | accepted | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) |
| 002_select_star | accepted | rejected · unsupported-type · `outputColumnList[1].column.type` · TYPE_STRING is not a type of the formal model (BOOL and INT64 only) |
| 003_select_literals_no_from | accepted | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedSingleRowScanNode` · this kind of scan has no rule in the converter |
| 004_select_distinct | accepted | rejected · unsupported-node · `query.resolvedAggregateScanBaseNode` · the query must be a projection over a table scan or a filter |
| 005_select_trailing_comma | accepted | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) |
| 006_select_double_quoted_string | accepted | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_STRING is not a type of the formal model (BOOL and INT64 only) |
| 007_where_not_and | accepted | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) |
| 008_where_like_between_in | accepted | rejected · no-registry-entry · `…ilterExpr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature` · $and (BOOL, BOOL, BOOL) -> BOOL has no usable entry in Registry.core |
| 009_where_non_bool_error | rejected | — |
| 010_where_ne_operators | accepted | rejected · unsupported-function · `…entList[0].resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.function` · GoogleSQL:$not_equal with signature id 109 (INT64, INT64) -> BOOL is not in the converter's list of built-in functions |
| 011_alias_expression | accepted | rejected · unsupported-function · `…st[1].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.function` · GoogleSQL:$multiply with signature id 44 (INT64, INT64) -> INT64 is not in the converter's list of built-in functions |
| 012_alias_anonymous | accepted | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) |
| 013_alias_in_where_error | rejected | — |
| 014_alias_duplicate_output_names | accepted | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) |
| 015_alias_order_by_limit | accepted | rejected · unsupported-node · `query.resolvedLimitOffsetScanNode` · the query must be a projection over a table scan or a filter |
| 016_alias_table_duplicate_error | rejected | — |
| 017_null_is_null | accepted | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) |
| 018_null_literal_equals | rejected | — |
| 019_null_three_valued_logic | accepted | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedSingleRowScanNode` · this kind of scan has no rule in the converter |
| 020_null_in_list | accepted | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedSingleRowScanNode` · this kind of scan has no rule in the converter |
| 021_null_not_in_subquery | accepted | rejected · unsupported-node · `…aseNode.resolvedFunctionCallNode.parent.argumentList[0].resolvedSubqueryExprNode` · this kind of expression has no rule in the converter |
| 022_null_coalesce_ifnull_nullif | accepted | rejected · unsupported-function · `…st[0].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.function` · GoogleSQL:coalesce with signature id 1101 (INT64, INT64) -> INT64 is not in the converter's list of built-in functions |
| 023_null_coalesce_supertype | accepted | rejected · unsupported-type · `…0].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.parent.type` · TYPE_DOUBLE is not a type of the formal model (BOOL and INT64 only) |
| 024_null_bare | accepted | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedSingleRowScanNode` · this kind of scan has no rule in the converter |
| 025_null_is_distinct_from | accepted | rejected · unsupported-function · `…st[0].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.function` · GoogleSQL:$is_distinct_from with signature id 269 (INT64, INT64) -> BOOL is not in the converter's list of built-in functions |
| 026_null_aggregate_empty | accepted | rejected · unsupported-node · `…ryStmtNode.query.resolvedProjectScanNode.inputScan.resolvedAggregateScanBaseNode` · this kind of scan has no rule in the converter |
| 027_null_aggregate_skips_null | accepted | rejected · unsupported-node · `…ryStmtNode.query.resolvedProjectScanNode.inputScan.resolvedAggregateScanBaseNode` · this kind of scan has no rule in the converter |
| 028_null_comparison_filter | accepted | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedSingleRowScanNode` · this kind of scan has no rule in the converter |
| 029_cast_basic | accepted | rejected · unsupported-node · `query.resolvedProjectScanNode.exprList[0].expr.resolvedCastNode` · this kind of expression has no rule in the converter |
| 030_cast_safe_cast | accepted | rejected · unsupported-value · `…ery.resolvedProjectScanNode.exprList[0].expr.resolvedLiteralNode.hasExplicitType` · true — only false has a meaning in the model (a literal with an explicit type (for example a folded CAST) has no rule; see README) |
| 031_cast_invalid_value_runtime | accepted | rejected · unsupported-node · `query.resolvedProjectScanNode.exprList[0].expr.resolvedCastNode` · this kind of expression has no rule in the converter |
| 032_cast_invalid_literal | accepted | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedSingleRowScanNode` · this kind of scan has no rule in the converter |
| 033_cast_disallowed_error | rejected | — |
| 034_coerce_arithmetic | accepted | rejected · unsupported-type · `…0].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.parent.type` · TYPE_NUMERIC is not a type of the formal model (BOOL and INT64 only) |
| 035_coerce_arithmetic_float_column | accepted | rejected · unsupported-type · `…0].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.parent.type` · TYPE_DOUBLE is not a type of the formal model (BOOL and INT64 only) |
| 036_coerce_comparison | accepted | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_NUMERIC is not a type of the formal model (BOOL and INT64 only) |
| 037_coerce_string_literal_to_date | accepted | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_DATE is not a type of the formal model (BOOL and INT64 only) |
| 038_coerce_string_column_to_date_error | rejected | — |
| 039_coerce_int_string_compare_error | rejected | — |
| 040_coerce_timestamp_date_compare_error | rejected | — |
| 041_coerce_string_literal_to_timestamp | accepted | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_TIMESTAMP is not a type of the formal model (BOOL and INT64 only) |
| 042_coerce_union_supertype | accepted | rejected · unsupported-node · `query.resolvedSetOperationScanNode` · the query must be a projection over a table scan or a filter |
| 043_coerce_union_incompatible_error | rejected | — |
| 044_coerce_union_column_count_error | rejected | — |
| 045_coerce_case_supertype | accepted | rejected · unsupported-type · `…0].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.parent.type` · TYPE_NUMERIC is not a type of the formal model (BOOL and INT64 only) |
| 046_coerce_case_incompatible_error | rejected | — |
| 047_coerce_function_arguments | accepted | rejected · unsupported-type · `…0].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.parent.type` · TYPE_DOUBLE is not a type of the formal model (BOOL and INT64 only) |
| 048_coerce_int64_overflow | accepted | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedSingleRowScanNode` · this kind of scan has no rule in the converter |
| 049_coerce_int64_overflow_column | accepted | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) |
| 050_coerce_concat_operator_error | accepted | rejected · unsupported-type · `…0].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.parent.type` · TYPE_STRING is not a type of the formal model (BOOL and INT64 only) |
| 051_coerce_string_plus_int_error | rejected | — |
| 052_coerce_division_by_zero | accepted | rejected · unsupported-type · `…0].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.parent.type` · TYPE_DOUBLE is not a type of the formal model (BOOL and INT64 only) |
| 053_case_searched | accepted | rejected · unsupported-type · `…0].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.parent.type` · TYPE_STRING is not a type of the formal model (BOOL and INT64 only) |
| 054_case_simple_null | accepted | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_STRING is not a type of the formal model (BOOL and INT64 only) |
| 055_case_condition_not_bool_error | rejected | — |
| 056_join_inner_on | accepted | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedJoinScanNode` · this kind of scan has no rule in the converter |
| 057_join_left | accepted | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedJoinScanNode` · this kind of scan has no rule in the converter |
| 058_join_full_using | accepted | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedProjectScanNode` · this kind of scan has no rule in the converter |
| 059_join_cross | accepted | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedJoinScanNode` · this kind of scan has no rule in the converter |
| 060_join_comma | accepted | rejected · unsupported-node · `…dProjectScanNode.inputScan.resolvedFilterScanNode.inputScan.resolvedJoinScanNode` · a filter has a rule only directly over a table scan |
| 061_join_using_select_star | accepted | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedJoinScanNode` · this kind of scan has no rule in the converter |
| 062_join_implicit_table_alias | rejected | — |
| 063_join_ambiguous_column_error | rejected | — |
| 064_join_on_type_mismatch_error | rejected | — |
| 065_join_missing_condition_error | rejected | — |
| 066_join_using_unknown_column_error | rejected | — |
| 067_group_count_sum | accepted | rejected · unsupported-node · `…ryStmtNode.query.resolvedProjectScanNode.inputScan.resolvedAggregateScanBaseNode` · this kind of scan has no rule in the converter |
| 068_group_count_distinct | accepted | rejected · unsupported-node · `…ryStmtNode.query.resolvedProjectScanNode.inputScan.resolvedAggregateScanBaseNode` · this kind of scan has no rule in the converter |
| 069_group_having | accepted | rejected · unsupported-node · `…canNode.inputScan.resolvedFilterScanNode.inputScan.resolvedAggregateScanBaseNode` · a filter has a rule only directly over a table scan |
| 070_group_by_ordinal | accepted | rejected · unsupported-node · `…ryStmtNode.query.resolvedProjectScanNode.inputScan.resolvedAggregateScanBaseNode` · this kind of scan has no rule in the converter |
| 071_group_by_alias | accepted | rejected · unsupported-node · `…ryStmtNode.query.resolvedProjectScanNode.inputScan.resolvedAggregateScanBaseNode` · this kind of scan has no rule in the converter |
| 072_group_by_all | accepted | rejected · unsupported-node · `…ryStmtNode.query.resolvedProjectScanNode.inputScan.resolvedAggregateScanBaseNode` · this kind of scan has no rule in the converter |
| 073_group_by_rollup | accepted | rejected · unsupported-node · `…ryStmtNode.query.resolvedProjectScanNode.inputScan.resolvedAggregateScanBaseNode` · this kind of scan has no rule in the converter |
| 074_group_sum_numeric_avg | accepted | rejected · unsupported-node · `…ryStmtNode.query.resolvedProjectScanNode.inputScan.resolvedAggregateScanBaseNode` · this kind of scan has no rule in the converter |
| 075_group_misc_aggregates | accepted | rejected · unsupported-node · `…ryStmtNode.query.resolvedProjectScanNode.inputScan.resolvedAggregateScanBaseNode` · this kind of scan has no rule in the converter |
| 076_group_non_grouped_column_error | rejected | — |
| 077_group_aggregate_in_where_error | rejected | — |
| 078_group_nested_aggregate_error | rejected | — |
| 079_group_sum_string_error | rejected | — |
| 080_group_mixed_without_group_by_error | rejected | — |
| 081_cte_simple | accepted | rejected · unsupported-node · `query.resolvedWithScanNode` · the query must be a projection over a table scan or a filter |
| 082_cte_chained | accepted | rejected · unsupported-node · `query.resolvedWithScanNode` · the query must be a projection over a table scan or a filter |
| 083_cte_shadows_table_name | accepted | rejected · unsupported-node · `query.resolvedWithScanNode` · the query must be a projection over a table scan or a filter |
| 084_cte_inner_shadows_outer | accepted | rejected · unsupported-node · `query.resolvedWithScanNode` · the query must be a projection over a table scan or a filter |
| 085_cte_recursive | accepted | rejected · unsupported-node · `query.resolvedWithScanNode` · the query must be a projection over a table scan or a filter |
| 086_cte_forward_reference_error | rejected | — |
| 087_cte_duplicate_name_error | rejected | — |
| 088_subquery_scalar | accepted | rejected · unsupported-node · `…StmtNode.query.resolvedProjectScanNode.exprList[0].expr.resolvedSubqueryExprNode` · this kind of expression has no rule in the converter |
| 089_subquery_in | accepted | rejected · unsupported-node · `…ectScanNode.inputScan.resolvedFilterScanNode.filterExpr.resolvedSubqueryExprNode` · this kind of expression has no rule in the converter |
| 090_subquery_exists_correlated | accepted | rejected · unsupported-node · `…ectScanNode.inputScan.resolvedFilterScanNode.filterExpr.resolvedSubqueryExprNode` · this kind of expression has no rule in the converter |
| 091_subquery_correlated_scalar | accepted | rejected · unsupported-node · `…StmtNode.query.resolvedProjectScanNode.exprList[0].expr.resolvedSubqueryExprNode` · this kind of expression has no rule in the converter |
| 092_subquery_array | accepted | rejected · unsupported-node · `…StmtNode.query.resolvedProjectScanNode.exprList[0].expr.resolvedSubqueryExprNode` · this kind of expression has no rule in the converter |
| 093_subquery_derived_table | accepted | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedProjectScanNode` · this kind of scan has no rule in the converter |
| 094_subquery_scalar_two_columns_error | rejected | — |
| 095_subquery_in_type_mismatch_error | rejected | — |
| 096_subquery_correlated_inner_shadows | accepted | rejected · unsupported-node · `…ectScanNode.inputScan.resolvedFilterScanNode.filterExpr.resolvedSubqueryExprNode` · this kind of expression has no rule in the converter |
| 097_window_row_number | accepted | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedAnalyticScanNode` · this kind of scan has no rule in the converter |
| 098_window_sum_frame | accepted | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedAnalyticScanNode` · this kind of scan has no rule in the converter |
| 099_window_named | accepted | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedAnalyticScanNode` · this kind of scan has no rule in the converter |
| 100_window_qualify | accepted | rejected · unsupported-node · `…jectScanNode.inputScan.resolvedFilterScanNode.inputScan.resolvedAnalyticScanNode` · a filter has a rule only directly over a table scan |
| 101_window_in_where_error | rejected | — |
| 102_window_unknown_named_error | rejected | — |
| 103_insert_values | accepted | rejected · unsupported-node · `resolvedInsertStmtNode` · this kind of statement has no rule in the converter |
| 104_insert_select | accepted | rejected · unsupported-node · `resolvedInsertStmtNode` · this kind of statement has no rule in the converter |
| 105_insert_without_column_list | accepted | rejected · unsupported-node · `resolvedInsertStmtNode` · this kind of statement has no rule in the converter |
| 106_insert_literal_coercion | accepted | rejected · unsupported-node · `resolvedInsertStmtNode` · this kind of statement has no rule in the converter |
| 107_insert_int_into_numeric | accepted | rejected · unsupported-node · `resolvedInsertStmtNode` · this kind of statement has no rule in the converter |
| 108_insert_column_count_error | rejected | — |
| 109_insert_type_mismatch_error | rejected | — |
| 110_insert_float_into_int_error | rejected | — |
| 111_insert_unknown_column_error | rejected | — |
| 112_insert_unknown_table_error | rejected | — |
| 113_update_where | accepted | rejected · unsupported-node · `resolvedUpdateStmtNode` · this kind of statement has no rule in the converter |
| 114_delete_where | accepted | rejected · unsupported-node · `resolvedDeleteStmtNode` · this kind of statement has no rule in the converter |
| 115_delete_without_where_error | rejected | — |
| 116_merge_key_equality | accepted | rejected · unsupported-node · `resolvedMergeStmtNode` · this kind of statement has no rule in the converter |
| 117_merge_dbt_form | accepted | rejected · unsupported-node · `resolvedMergeStmtNode` · this kind of statement has no rule in the converter |
| 118_merge_on_false | accepted | rejected · unsupported-node · `resolvedMergeStmtNode` · this kind of statement has no rule in the converter |
| 119_merge_not_matched_by_source | accepted | rejected · unsupported-node · `resolvedMergeStmtNode` · this kind of statement has no rule in the converter |
| 120_merge_insert_row | accepted | rejected · unsupported-node · `resolvedMergeStmtNode` · this kind of statement has no rule in the converter |
| 121_merge_update_type_error | rejected | — |
| 122_merge_unknown_source_column_error | rejected | — |
| 123_merge_on_not_bool_error | rejected | — |
| 124_bq_backtick_per_part | accepted | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) |
| 125_bq_dash_project_unquoted | accepted | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) |
| 126_bq_unnest_struct_field | accepted | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedArrayScanNode` · this kind of scan has no rule in the converter |
| 127_bq_array_struct_literals | accepted | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedSingleRowScanNode` · this kind of scan has no rule in the converter |
| 128_bq_array_functions | accepted | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_ARRAY is not a type of the formal model (BOOL and INT64 only) |
| 129_bq_select_star_except_replace | accepted | rejected · unsupported-function · `…st[0].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.function` · GoogleSQL:$multiply with signature id 44 (INT64, INT64) -> INT64 is not in the converter's list of built-in functions |
| 130_bq_select_star_except_unknown_error | rejected | — |
| 131_bq_select_as_struct | accepted | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedSingleRowScanNode` · this kind of scan has no rule in the converter |
| 132_bq_pivot | accepted | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedPivotScanNode` · this kind of scan has no rule in the converter |
| 133_bq_unpivot | accepted | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedUnpivotScanNode` · this kind of scan has no rule in the converter |
| 134_bq_pipe_syntax | accepted | rejected · unsupported-node · `query.resolvedOrderByScanNode` · the query must be a projection over a table scan or a filter |
| 135_bq_tablesample | accepted | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedSampleScanNode` · this kind of scan has no rule in the converter |
| 136_bq_partitiontime | accepted | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_TIMESTAMP is not a type of the formal model (BOOL and INT64 only) |
| 137_bq_partitiontime_on_plain_table_error | rejected | — |
| 138_bq_wildcard_table_suffix | accepted | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_STRING is not a type of the formal model (BOOL and INT64 only) |
| 139_bq_for_system_time | accepted | rejected · unconsumed-field · `….query.resolvedProjectScanNode.inputScan.resolvedTableScanNode.forSystemTimeExpr` · the field is present and the converter has no rule for it; value {"resolvedFunctionCallBaseNode":{"resolvedFunctionCallNode":{"functionCallI |
| 140_bq_query_parameters | accepted | rejected · unsupported-shape · `analyzer.options.parameters` · query parameters have no rule in the converter |
| 141_bq_query_parameter_missing_error | rejected | — |
| 142_bq_json_functions | accepted | rejected · unsupported-type · `…0].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.parent.type` · TYPE_STRING is not a type of the formal model (BOOL and INT64 only) |
| 143_bq_safe_prefix | accepted | rejected · unsupported-type · `…0].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.parent.type` · TYPE_STRING is not a type of the formal model (BOOL and INT64 only) |
| 144_bq_date_timestamp_functions | accepted | rejected · unsupported-type · `…0].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.parent.type` · TYPE_DATE is not a type of the formal model (BOOL and INT64 only) |
| 145_bq_string_functions | accepted | rejected · unsupported-type · `…0].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.parent.type` · TYPE_STRING is not a type of the formal model (BOOL and INT64 only) |
| 146_bq_set_operations_mixed | rejected | — |
| 147_bq_intersect_distinct | accepted | rejected · unsupported-node · `query.resolvedSetOperationScanNode` · the query must be a projection over a table scan or a filter |
| 148_bq_union_without_all_error | rejected | — |
| 149_bq_except_without_distinct_error | rejected | — |
| 150_bq_script_declare_begin | rejected | — |
| 151_bq_create_table_partition_options | accepted | rejected · unsupported-node · `resolvedCreateStatementNode` · this kind of statement has no rule in the converter |
| 152_bq_create_table_columns | rejected | — |
| 153_bq_create_view | accepted | rejected · unsupported-node · `resolvedCreateStatementNode` · this kind of statement has no rule in the converter |
| 154_bq_create_table_as_select_type_error | rejected | — |
| 155_udf_persistent_call | accepted | rejected · unsupported-type · `…0].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.parent.type` · TYPE_NUMERIC is not a type of the formal model (BOOL and INT64 only) |
| 156_udf_persistent_wrong_type_error | rejected | — |
| 157_udf_persistent_unknown_error | rejected | — |
| 158_udf_temp_sql | accepted | rejected · script-input · `entry_point` · the input was analysable only as a script of several statements; the tree is that of the last one |
| 159_udf_temp_sql_inferred_return | accepted | rejected · script-input · `entry_point` · the input was analysable only as a script of several statements; the tree is that of the last one |
| 160_udf_temp_js | accepted | rejected · script-input · `entry_point` · the input was analysable only as a script of several statements; the tree is that of the last one |
| 161_udf_temp_any_type | accepted | rejected · script-input · `entry_point` · the input was analysable only as a script of several statements; the tree is that of the last one |
| 162_syntax_keyword_typo | rejected | — |
| 163_syntax_missing_from_item | rejected | — |
| 164_syntax_unbalanced_paren | rejected | — |
| 165_syntax_reserved_alias | rejected | — |
| 166_syntax_unterminated_string | rejected | — |
| 167_syntax_double_where | rejected | — |
| 168_syntax_limit_without_count | rejected | — |
| 169_syntax_double_equals | rejected | — |
| 170_syntax_postgres_cast | accepted | rejected · unsupported-node · `query.resolvedProjectScanNode.exprList[0].expr.resolvedCastNode` · this kind of expression has no rule in the converter |
| 171_syntax_ilike | rejected | — |
| 172_syntax_select_top | rejected | — |
| 173_syntax_limit_comma | rejected | — |
| 174_syntax_group_by_before_where | rejected | — |
| 175_syntax_missing_select_list | rejected | — |
| 176_syntax_legacy_bracket_table | rejected | — |
| 177_syntax_two_statements_no_separator | rejected | — |
| 178_syntax_hash_comment_ok | accepted | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedSingleRowScanNode` · this kind of scan has no rule in the converter |
| 179_name_unknown_column_error | rejected | — |
| 180_name_unknown_table_error | rejected | — |
| 181_name_unqualified_table_error | rejected | — |
| 182_name_unknown_table_alias_error | rejected | — |
| 183_name_unknown_function_error | rejected | — |
| 184_name_unknown_struct_field_error | rejected | — |
| 185_name_order_by_unknown_error | rejected | — |
| 186_name_table_name_after_alias_error | rejected | — |
| 187_type_wrong_argument_type_error | rejected | — |
| 188_type_wrong_argument_count_error | rejected | — |
| 189_type_not_on_int_error | rejected | — |
| 190_type_bool_arithmetic_error | rejected | — |
| 191_type_date_add_wrong_type_error | rejected | — |
| 192_type_unnest_non_array_error | rejected | — |
| 193_type_array_of_mixed_error | rejected | — |
| 194_type_compare_struct_lt_error | rejected | — |
| 195_type_group_by_array_error | accepted | rejected · unsupported-node · `…ryStmtNode.query.resolvedProjectScanNode.inputScan.resolvedAggregateScanBaseNode` · this kind of scan has no rule in the converter |
| 196_type_in_list_mismatch_error | rejected | — |
| 197_type_between_mismatch_error | rejected | — |
| 198_type_having_non_bool_error | rejected | — |
| 199_type_limit_non_integer_error | rejected | — |
| 200_fx_dataform_customer_revenue_create | accepted | rejected · unsupported-node · `…ryStmtNode.query.resolvedProjectScanNode.inputScan.resolvedAggregateScanBaseNode` · this kind of scan has no rule in the converter |
| 201_fx_dataform_daily_revenue_create | accepted | rejected · unsupported-node · `…ryStmtNode.query.resolvedProjectScanNode.inputScan.resolvedAggregateScanBaseNode` · this kind of scan has no rule in the converter |
| 202_fx_dataform_daily_revenue_mv_create | rejected | — |
| 203_fx_dataform_disabled_table_create | accepted | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) |
| 204_fx_dataform_event_type_counts_create | accepted | rejected · unsupported-node · `…ryStmtNode.query.resolvedProjectScanNode.inputScan.resolvedAggregateScanBaseNode` · this kind of scan has no rule in the converter |
| 205_fx_dataform_events_incremental_ops_create | rejected | — |
| 206_fx_dataform_events_insert_overwrite_create | accepted | rejected · unsupported-type · `outputColumnList[2].column.type` · TYPE_TIMESTAMP is not a type of the formal model (BOOL and INT64 only) |
| 207_fx_dataform_events_insert_overwrite_incremental | accepted | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_TIMESTAMP is not a type of the formal model (BOOL and INT64 only) |
| 208_fx_dataform_events_merge_predicates_create | accepted | rejected · unsupported-type · `outputColumnList[2].column.type` · TYPE_TIMESTAMP is not a type of the formal model (BOOL and INT64 only) |
| 209_fx_dataform_events_partitioned_create | accepted | rejected · unsupported-type · `outputColumnList[2].column.type` · TYPE_STRING is not a type of the formal model (BOOL and INT64 only) |
| 210_fx_dataform_events_partitioned_incremental | accepted | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_TIMESTAMP is not a type of the formal model (BOOL and INT64 only) |
| 211_fx_dataform_events_protected_create | accepted | rejected · unsupported-type · `outputColumnList[2].column.type` · TYPE_TIMESTAMP is not a type of the formal model (BOOL and INT64 only) |
| 212_fx_dataform_events_protected_incremental | accepted | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_TIMESTAMP is not a type of the formal model (BOOL and INT64 only) |
| 213_fx_dataform_js_defined_table_create | accepted | **converted-query-only** (query only: column 1 (country) has type TYPE_STRING, which SqlType does …) |
| 214_fx_dataform_order_ids_seen_create | accepted | **converted-query-only** (query only: column 3 (order_date) has type TYPE_DATE, which SqlType does…) |
| 215_fx_dataform_order_ids_seen_incremental | accepted | rejected · unsupported-node · `…aseNode.resolvedFunctionCallNode.parent.argumentList[0].resolvedSubqueryExprNode` · this kind of expression has no rule in the converter |
| 216_fx_dataform_orders_current_create | accepted | rejected · unsupported-type · `outputColumnList[4].column.type` · TYPE_TIMESTAMP is not a type of the formal model (BOOL and INT64 only) |
| 217_fx_dataform_orders_current_incremental | accepted | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_TIMESTAMP is not a type of the formal model (BOOL and INT64 only) |
| 218_fx_dataform_orders_with_ops_create | rejected | — |
| 219_fx_dataform_shipped_events_create | accepted | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_STRING is not a type of the formal model (BOOL and INT64 only) |
| 220_fx_dataform_shipped_events_incremental | accepted | rejected · no-registry-entry · `…ilterExpr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature` · $and (BOOL, BOOL, BOOL) -> BOOL has no usable entry in Registry.core |
| 221_fx_dataform_valid_orders_create | accepted | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) |
| 222_fx_dataform_order_events_log_create | accepted | rejected · unsupported-type · `outputColumnList[2].column.type` · TYPE_STRING is not a type of the formal model (BOOL and INT64 only) |
| 223_fx_dataform_order_events_log_incremental | accepted | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_TIMESTAMP is not a type of the formal model (BOOL and INT64 only) |
| 224_fx_dataform_stg_customers_create | accepted | rejected · unsupported-type · `outputColumnList[1].column.type` · TYPE_STRING is not a type of the formal model (BOOL and INT64 only) |
| 225_fx_dataform_stg_orders_create | accepted | rejected · unsupported-type · `…0].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.parent.type` · TYPE_DATE is not a type of the formal model (BOOL and INT64 only) |
| 226_fx_dbt_order_events_log_create | accepted | rejected · unsupported-type · `outputColumnList[2].column.type` · TYPE_STRING is not a type of the formal model (BOOL and INT64 only) |
| 227_fx_dbt_stg_customers_create | accepted | rejected · unsupported-type · `outputColumnList[1].column.type` · TYPE_STRING is not a type of the formal model (BOOL and INT64 only) |
| 228_fx_dbt_stg_orders_create | accepted | rejected · unsupported-type · `…0].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.parent.type` · TYPE_DATE is not a type of the formal model (BOOL and INT64 only) |
| 229_fx_dbt_customer_revenue_create | accepted | rejected · unsupported-node · `…ryStmtNode.query.resolvedProjectScanNode.inputScan.resolvedAggregateScanBaseNode` · this kind of scan has no rule in the converter |
| 230_fx_dbt_daily_revenue_create | accepted | rejected · unsupported-node · `…ryStmtNode.query.resolvedProjectScanNode.inputScan.resolvedAggregateScanBaseNode` · this kind of scan has no rule in the converter |
| 231_fx_dbt_event_type_counts_create | accepted | rejected · unsupported-node · `…ryStmtNode.query.resolvedProjectScanNode.inputScan.resolvedAggregateScanBaseNode` · this kind of scan has no rule in the converter |
| 232_fx_dbt_orders_current_create | accepted | rejected · unsupported-type · `outputColumnList[4].column.type` · TYPE_TIMESTAMP is not a type of the formal model (BOOL and INT64 only) |
| 233_fx_dbt_valid_orders_create | accepted | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) |
| 234_fx_dbt_order_ids_seen_create | accepted | **converted-query-only** (query only: column 3 (order_date) has type TYPE_DATE, which SqlType does…) |
| 235_fx_dbt_shipped_events_create | accepted | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_STRING is not a type of the formal model (BOOL and INT64 only) |
| 236_fx_dbt_order_events_log_incremental | accepted | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_TIMESTAMP is not a type of the formal model (BOOL and INT64 only) |
| 237_fx_dbt_orders_current_incremental | accepted | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_TIMESTAMP is not a type of the formal model (BOOL and INT64 only) |
| 238_fx_dbt_order_ids_seen_incremental | accepted | rejected · unsupported-node · `…aseNode.resolvedFunctionCallNode.parent.argumentList[0].resolvedSubqueryExprNode` · this kind of expression has no rule in the converter |
| 239_fx_dbt_shipped_events_incremental | accepted | rejected · no-registry-entry · `…ilterExpr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature` · $and (BOOL, BOOL, BOOL) -> BOOL has no usable entry in Registry.core |

## Model terms of the converted statements

`001_select_columns` — output columns order_id INT64, amount_cents INT64

```lean
{ source := "flowtract-fixture.raw.orders", select := [(.col 0), (.col 2)], filter := (.lit .bool (some (.bool true))), orderBy := [], limit := none }
```

`005_select_trailing_comma` — output columns order_id INT64, amount_cents INT64

```lean
{ source := "flowtract-fixture.raw.orders", select := [(.col 0), (.col 2)], filter := (.lit .bool (some (.bool true))), orderBy := [], limit := none }
```

`007_where_not_and` — output columns order_id INT64

```lean
{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.call ⟨"$and", false⟩ ⟨[.bool, .bool], .bool⟩ [(.call ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [(.col 3)]), (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.lit .int64 (some (.int (0)))), (.col 2)])]), orderBy := [], limit := none }
```

`012_alias_anonymous` — output columns $col1 INT64, order_id INT64

```lean
{ source := "flowtract-fixture.raw.orders", select := [(.call ⟨"$add", false⟩ ⟨[.int64, .int64], .int64⟩ [(.col 2), (.lit .int64 (some (.int (1))))]), (.col 0)], filter := (.lit .bool (some (.bool true))), orderBy := [], limit := none }
```

`014_alias_duplicate_output_names` — output columns order_id INT64, order_id INT64

```lean
{ source := "flowtract-fixture.raw.orders", select := [(.col 0), (.col 0)], filter := (.lit .bool (some (.bool true))), orderBy := [], limit := none }
```

`017_null_is_null` — output columns order_id INT64, a BOOL, b BOOL

```lean
{ source := "flowtract-fixture.raw.orders", select := [(.col 0), (.call ⟨"$is_null", false⟩ ⟨[.int64], .bool⟩ [(.col 2)]), (.call ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [(.call ⟨"$is_null", false⟩ ⟨[.int64], .bool⟩ [(.col 2)])])], filter := (.lit .bool (some (.bool true))), orderBy := [], limit := none }
```

`049_coerce_int64_overflow_column` — output columns x INT64

```lean
{ source := "flowtract-fixture.raw.orders", select := [(.call ⟨"$add", false⟩ ⟨[.int64, .int64], .int64⟩ [(.col 2), (.lit .int64 (some (.int (9223372036854775807))))])], filter := (.lit .bool (some (.bool true))), orderBy := [], limit := none }
```

`124_bq_backtick_per_part` — output columns order_id INT64

```lean
{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.lit .bool (some (.bool true))), orderBy := [], limit := none }
```

`125_bq_dash_project_unquoted` — output columns order_id INT64

```lean
{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.lit .bool (some (.bool true))), orderBy := [], limit := none }
```

`203_fx_dataform_disabled_table_create` — output columns order_id INT64

```lean
{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.lit .bool (some (.bool true))), orderBy := [], limit := none }
```

`213_fx_dataform_js_defined_table_create` — output columns customer_id INT64

```lean
{ source := "flowtract-fixture.staging.stg_customers", select := [(.col 0)], filter := (.lit .bool (some (.bool true))), orderBy := [], limit := none }
```

`214_fx_dataform_order_ids_seen_create` — output columns order_id INT64

```lean
{ source := "flowtract-fixture.staging.stg_orders", select := [(.col 0)], filter := (.lit .bool (some (.bool true))), orderBy := [], limit := none }
```

`221_fx_dataform_valid_orders_create` — output columns order_id INT64, customer_id INT64, amount_cents INT64

```lean
{ source := "flowtract-fixture.raw.orders", select := [(.col 0), (.col 1), (.col 2)], filter := (.call ⟨"$and", false⟩ ⟨[.bool, .bool], .bool⟩ [(.call ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [(.col 3)]), (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.lit .int64 (some (.int (0)))), (.col 2)])]), orderBy := [], limit := none }
```

`233_fx_dbt_valid_orders_create` — output columns order_id INT64, customer_id INT64, amount_cents INT64

```lean
{ source := "flowtract-fixture.raw.orders", select := [(.col 0), (.col 1), (.col 2)], filter := (.call ⟨"$and", false⟩ ⟨[.bool, .bool], .bool⟩ [(.call ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [(.col 3)]), (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.lit .int64 (some (.int (0)))), (.col 2)])]), orderBy := [], limit := none }
```

`234_fx_dbt_order_ids_seen_create` — output columns order_id INT64

```lean
{ source := "flowtract-fixture.staging.stg_orders", select := [(.col 0)], filter := (.lit .bool (some (.bool true))), orderBy := [], limit := none }
```

