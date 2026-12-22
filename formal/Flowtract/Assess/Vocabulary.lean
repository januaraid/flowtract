/-!
# Flowtract.Assess.Vocabulary — the names the assessment may use in a summary

A summary of an assessment may leave the organisation, if its user decides so. It is therefore
built from a **closed** vocabulary: the lists of this file and nothing else. A name found in
the SQL of a user is only looked up here; a name that is not here has no place in a summary
and is counted as "another one" (`Flowtract.Assess.Feature`).

**These lists say nothing about what is supported.** They are names that are public and
common to everyone who uses BigQuery. Whether a statement is inside the supported range is
decided by the conversion of the product alone (`Flowtract.Translate`). A name missing here
makes a summary less informative and changes no judgement.

Origin: the function names are the headings of the function reference of BigQuery as read on
2026-12-22 (`research/googlesql-full/inventory`), with the names of the functions of BigQuery
ML and AI added by hand; the operator names and the node kinds are the names the pinned
analyzer module contains. That a list is complete is not claimed.
-/

namespace Flowtract.Assess

/-- 意味: 公開されている BigQuery の関数の名前。対応している関数の一覧ではない。 -/
def functionNames : List String :=
  [
    "ABS", "ACOS", "ACOSH", "AEAD.DECRYPT_BYTES", "AEAD.DECRYPT_STRING", "AEAD.ENCRYPT", "AGG", "AI.AGG",
    "AI.CLASSIFY", "AI.DETECT_ANOMALIES", "AI.EMBED", "AI.EVALUATE", "AI.FORECAST", "AI.GENERATE",
    "AI.GENERATE_BOOL", "AI.GENERATE_DOUBLE", "AI.GENERATE_EMBEDDING", "AI.GENERATE_INT", "AI.GENERATE_TABLE",
    "AI.GENERATE_TEXT", "AI.IF", "AI.SCORE", "AI.SEARCH", "AI.SIMILARITY", "ANY_VALUE", "APPENDS",
    "APPROX_COUNT_DISTINCT", "APPROX_QUANTILES", "APPROX_TOP_COUNT", "APPROX_TOP_SUM", "ARRAY", "ARRAY_AGG",
    "ARRAY_CONCAT", "ARRAY_CONCAT_AGG", "ARRAY_FIRST", "ARRAY_LAST", "ARRAY_LENGTH", "ARRAY_REVERSE",
    "ARRAY_SLICE", "ARRAY_TO_STRING", "ASCII", "ASIN", "ASINH", "ATAN", "ATAN2", "ATANH", "AVG", "BAG_OF_WORDS",
    "BIT_AND", "BIT_COUNT", "BIT_OR", "BIT_XOR", "BOOL", "BYTE_LENGTH", "CAST", "CBRT", "CEIL", "CEILING",
    "CHANGES", "CHARACTER_LENGTH", "CHAR_LENGTH", "CHR", "CODE_POINTS_TO_BYTES", "CODE_POINTS_TO_STRING",
    "COLLATE", "CONCAT", "CONTAINS_SUBSTR", "CORR", "COS", "COSH", "COSINE_DISTANCE", "COT", "COTH", "COUNT",
    "COUNTIF", "COVAR_POP", "COVAR_SAMP", "CSC", "CSCH", "CUME_DIST", "CURRENT_DATE", "CURRENT_DATETIME",
    "CURRENT_TIME", "CURRENT_TIMESTAMP", "DATE", "DATETIME", "DATETIME_ADD", "DATETIME_BUCKET", "DATETIME_DIFF",
    "DATETIME_SUB", "DATETIME_TRUNC", "DATE_ADD", "DATE_BUCKET", "DATE_DIFF", "DATE_FROM_UNIX_DATE", "DATE_SUB",
    "DATE_TRUNC", "DENSE_RANK", "DESTINATION_NODE_ID", "DETERMINISTIC_DECRYPT_BYTES",
    "DETERMINISTIC_DECRYPT_STRING", "DETERMINISTIC_ENCRYPT", "DIV", "DLP_DETERMINISTIC_DECRYPT",
    "DLP_DETERMINISTIC_ENCRYPT", "DLP_KEY_CHAIN", "EDGES", "EDIT_DISTANCE", "ELEMENT_ID", "ENDS_WITH", "ERROR",
    "EUCLIDEAN_DISTANCE", "EXP", "EXTERNAL_OBJECT_TRANSFORM", "EXTERNAL_QUERY", "EXTRACT", "FARM_FINGERPRINT",
    "FIRST_VALUE", "FLOAT64", "FLOOR", "FORMAT", "FORMAT_DATE", "FORMAT_DATETIME", "FORMAT_TIME",
    "FORMAT_TIMESTAMP", "FPE_DECRYPT", "FPE_ENCRYPT", "FROM_BASE32", "FROM_BASE64", "FROM_HEX", "GAP_FILL",
    "GENERATE_ARRAY", "GENERATE_DATE_ARRAY", "GENERATE_RANGE_ARRAY", "GENERATE_TIMESTAMP_ARRAY", "GENERATE_UUID",
    "GREATEST", "GROUPING", "HLL_COUNT.EXTRACT", "HLL_COUNT.INIT", "HLL_COUNT.MERGE", "HLL_COUNT.MERGE_PARTIAL",
    "IEEE_DIVIDE", "INITCAP", "INSTR", "INT64", "IS_ACYCLIC", "IS_INF", "IS_NAN", "IS_SIMPLE", "IS_TRAIL",
    "JSON_ARRAY", "JSON_ARRAY_APPEND", "JSON_ARRAY_INSERT", "JSON_EXTRACT", "JSON_EXTRACT_ARRAY",
    "JSON_EXTRACT_SCALAR", "JSON_EXTRACT_STRING_ARRAY", "JSON_FLATTEN", "JSON_KEYS", "JSON_OBJECT", "JSON_QUERY",
    "JSON_QUERY_ARRAY", "JSON_REMOVE", "JSON_SET", "JSON_STRIP_NULLS", "JSON_TYPE", "JSON_VALUE",
    "JSON_VALUE_ARRAY", "JUSTIFY_DAYS", "JUSTIFY_HOURS", "JUSTIFY_INTERVAL", "KEYS.ADD_KEY_FROM_RAW_BYTES",
    "KEYS.KEYSET_CHAIN", "KEYS.KEYSET_FROM_JSON", "KEYS.KEYSET_LENGTH", "KEYS.KEYSET_TO_JSON", "KEYS.NEW_KEYSET",
    "KEYS.NEW_WRAPPED_KEYSET", "KEYS.REWRAP_KEYSET", "KEYS.ROTATE_KEYSET", "KEYS.ROTATE_WRAPPED_KEYSET",
    "KLL_QUANTILES.EXTRACT_FLOAT64", "KLL_QUANTILES.EXTRACT_INT64", "KLL_QUANTILES.EXTRACT_POINT_FLOAT64",
    "KLL_QUANTILES.EXTRACT_POINT_INT64", "KLL_QUANTILES.INIT_FLOAT64", "KLL_QUANTILES.INIT_INT64",
    "KLL_QUANTILES.MERGE_FLOAT64", "KLL_QUANTILES.MERGE_INT64", "KLL_QUANTILES.MERGE_PARTIAL",
    "KLL_QUANTILES.MERGE_POINT_FLOAT64", "KLL_QUANTILES.MERGE_POINT_INT64", "LABELS", "LAG", "LAST_DAY",
    "LAST_VALUE", "LAX_BOOL", "LAX_FLOAT64", "LAX_INT64", "LAX_STRING", "LEAD", "LEAST", "LEFT", "LENGTH", "LN",
    "LOG", "LOG10", "LOGICAL_AND", "LOGICAL_OR", "LOWER", "LPAD", "LTRIM", "MAKE_INTERVAL", "MAX", "MAX_BY",
    "MD5", "MIN", "MIN_BY", "ML.ADVANCED_WEIGHTS", "ML.ANNOTATE_IMAGE", "ML.ARIMA_COEFFICIENTS",
    "ML.ARIMA_EVALUATE", "ML.BUCKETIZE", "ML.CENTROIDS", "ML.CONFUSION_MATRIX", "ML.CONVERT_COLOR_SPACE",
    "ML.CONVERT_IMAGE_TYPE", "ML.DECODE_IMAGE", "ML.DESCRIBE_DATA", "ML.DETECT_ANOMALIES", "ML.DISTANCE",
    "ML.EVALUATE", "ML.EXPLAIN_FORECAST", "ML.EXPLAIN_PREDICT", "ML.FEATURE_CROSS", "ML.FEATURE_IMPORTANCE",
    "ML.FEATURE_INFO", "ML.FORECAST", "ML.GENERATE_EMBEDDING", "ML.GENERATE_TEXT", "ML.GENERATE_TEXT_EMBEDDING",
    "ML.GLOBAL_EXPLAIN", "ML.HASH_BUCKETIZE", "ML.HOLIDAY_INFO", "ML.IMPUTER", "ML.LABEL_ENCODER", "ML.LP_NORM",
    "ML.MAX_ABS_SCALER", "ML.MIN_MAX_SCALER", "ML.MULTI_HOT_ENCODER", "ML.NGRAMS", "ML.NORMALIZER",
    "ML.ONE_HOT_ENCODER", "ML.POLYNOMIAL_EXPAND", "ML.PREDICT", "ML.PRINCIPAL_COMPONENTS",
    "ML.PRINCIPAL_COMPONENT_INFO", "ML.PROCESS_DOCUMENT", "ML.QUANTILE_BUCKETIZE", "ML.RECOMMEND",
    "ML.RECONSTRUCTION_LOSS", "ML.RESIZE_IMAGE", "ML.ROBUST_SCALER", "ML.ROC_CURVE", "ML.STANDARD_SCALER",
    "ML.TFDV_DESCRIBE", "ML.TFDV_VALIDATE", "ML.TRAINING_INFO", "ML.TRANSCRIBE", "ML.TRANSFORM", "ML.TRANSLATE",
    "ML.TREE_FEATURE", "ML.TRIAL_INFO", "ML.UNDERSTAND_TEXT", "ML.VALIDATE_DATA_DRIFT", "ML.VALIDATE_DATA_SKEW",
    "ML.WEIGHTS", "MOD", "NET.HOST", "NET.IPV4_FROM_INT64", "NET.IPV4_TO_INT64", "NET.IP_FROM_STRING",
    "NET.IP_NET_MASK", "NET.IP_TO_STRING", "NET.IP_TRUNC", "NET.PUBLIC_SUFFIX", "NET.REG_DOMAIN",
    "NET.SAFE_IP_FROM_STRING", "NODES", "NORMALIZE", "NORMALIZE_AND_CASEFOLD", "NTH_VALUE", "NTILE",
    "OBJ.FETCH_METADATA", "OBJ.GET_ACCESS_URL", "OBJ.GET_READ_URL", "OBJ.LIST", "OBJ.MAKE_REF", "OCTET_LENGTH",
    "PARSE_BIGNUMERIC", "PARSE_DATE", "PARSE_DATETIME", "PARSE_JSON", "PARSE_NUMERIC", "PARSE_TIME",
    "PARSE_TIMESTAMP", "PATH_FIRST", "PATH_LAST", "PATH_LENGTH", "PERCENTILE_CONT", "PERCENTILE_DISC",
    "PERCENT_RANK", "POW", "POWER", "RAND", "RANGE", "RANGE_BUCKET", "RANGE_CONTAINS", "RANGE_END",
    "RANGE_INTERSECT", "RANGE_OVERLAPS", "RANGE_SESSIONIZE", "RANGE_START", "RANK", "REGEXP_CONTAINS",
    "REGEXP_EXTRACT", "REGEXP_EXTRACT_ALL", "REGEXP_EXTRACT_GROUPS", "REGEXP_INSTR", "REGEXP_REPLACE",
    "REGEXP_SUBSTR", "REPEAT", "REPLACE", "REVERSE", "RIGHT", "ROUND", "ROW_NUMBER", "RPAD", "RTRIM",
    "S2_CELLIDFROMPOINT", "S2_COVERINGCELLIDS", "SAFE_ADD", "SAFE_CAST", "SAFE_CONVERT_BYTES_TO_STRING",
    "SAFE_DIVIDE", "SAFE_MULTIPLY", "SAFE_NEGATE", "SAFE_SUBTRACT", "SEARCH", "SEC", "SECH", "SECURE_CONTEXT",
    "SESSION_USER", "SHA1", "SHA256", "SHA512", "SIGN", "SIN", "SINH", "SOUNDEX", "SOURCE_NODE_ID", "SPLIT",
    "SQRT", "STARTS_WITH", "STDDEV", "STDDEV_POP", "STDDEV_SAMP", "STRING", "STRING_AGG", "STRPOS", "ST_ANGLE",
    "ST_AREA", "ST_ASBINARY", "ST_ASGEOJSON", "ST_ASTEXT", "ST_AZIMUTH", "ST_BOUNDARY", "ST_BOUNDINGBOX",
    "ST_BUFFER", "ST_BUFFERWITHTOLERANCE", "ST_CENTROID", "ST_CENTROID_AGG", "ST_CLOSESTPOINT",
    "ST_CLUSTERDBSCAN", "ST_CONTAINS", "ST_CONVEXHULL", "ST_COVEREDBY", "ST_COVERS", "ST_DIFFERENCE",
    "ST_DIMENSION", "ST_DISJOINT", "ST_DISTANCE", "ST_DUMP", "ST_DWITHIN", "ST_ENDPOINT", "ST_EQUALS",
    "ST_EXTENT", "ST_EXTERIORRING", "ST_GEOGFROM", "ST_GEOGFROMGEOJSON", "ST_GEOGFROMTEXT", "ST_GEOGFROMWKB",
    "ST_GEOGPOINT", "ST_GEOGPOINTFROMGEOHASH", "ST_GEOHASH", "ST_GEOMETRYTYPE", "ST_HAUSDORFFDISTANCE",
    "ST_HAUSDORFFDWITHIN", "ST_INTERIORRINGS", "ST_INTERSECTION", "ST_INTERSECTS", "ST_INTERSECTSBOX",
    "ST_ISCLOSED", "ST_ISCOLLECTION", "ST_ISEMPTY", "ST_ISRING", "ST_LENGTH", "ST_LINEINTERPOLATEPOINT",
    "ST_LINELOCATEPOINT", "ST_LINESUBSTRING", "ST_MAKELINE", "ST_MAKEPOLYGON", "ST_MAKEPOLYGONORIENTED",
    "ST_MAXDISTANCE", "ST_NPOINTS", "ST_NUMGEOMETRIES", "ST_NUMPOINTS", "ST_PERIMETER", "ST_POINTN",
    "ST_REGIONSTATS", "ST_SIMPLIFY", "ST_SNAPTOGRID", "ST_STARTPOINT", "ST_TOUCHES", "ST_UNION", "ST_UNION_AGG",
    "ST_WITHIN", "ST_X", "ST_Y", "SUBSTR", "SUBSTRING", "SUM", "TAN", "TANH", "TEXT_ANALYZE", "TF_IDF", "TIME",
    "TIMESTAMP", "TIMESTAMP_ADD", "TIMESTAMP_BUCKET", "TIMESTAMP_DIFF", "TIMESTAMP_MICROS", "TIMESTAMP_MILLIS",
    "TIMESTAMP_SECONDS", "TIMESTAMP_SUB", "TIMESTAMP_TRUNC", "TIME_ADD", "TIME_DIFF", "TIME_SUB", "TIME_TRUNC",
    "TO_BASE32", "TO_BASE64", "TO_CODE_POINTS", "TO_HEX", "TO_JSON", "TO_JSON_STRING", "TRANSLATE", "TRIM",
    "TRUNC", "TYPEOF", "UNICODE", "UNIX_DATE", "UNIX_MICROS", "UNIX_MILLIS", "UNIX_SECONDS", "UPPER", "VARIANCE",
    "VAR_POP", "VAR_SAMP", "VECTOR_INDEX.STATISTICS", "VECTOR_SEARCH", "ZSTD_COMPRESS",
    "ZSTD_DECOMPRESS_TO_BYTES", "ZSTD_DECOMPRESS_TO_STRING" ]

/-- 意味: 解析器が演算子などに付けている内部の名前（先頭の `$` を除いたもの）。対応している演算の
一覧ではない。例: `add` は `+`、`count_star` は `COUNT(*)`。 -/
def operatorNames : List String :=
  [
    "add", "subtract", "multiply", "divide", "unary_minus", "unary_plus", "and", "or", "not", "equal",
    "not_equal", "less", "less_or_equal", "greater", "greater_or_equal", "is_null", "is_true", "is_false",
    "is_distinct_from", "is_not_distinct_from", "between", "in", "in_array", "like", "like_any", "like_all",
    "not_like_any", "not_like_all", "like_any_array", "like_all_array", "not_like_any_array",
    "not_like_all_array", "eq_any", "eq_all", "ne_any", "ne_all", "lt_any", "lt_all", "le_any", "le_all",
    "gt_any", "gt_all", "ge_any", "ge_all", "eq_any_array", "eq_all_array", "ne_any_array", "ne_all_array",
    "lt_any_array", "lt_all_array", "le_any_array", "le_all_array", "gt_any_array", "gt_all_array",
    "ge_any_array", "ge_all_array", "case_no_value", "case_with_value", "concat_op", "count_star", "bitwise_and",
    "bitwise_or", "bitwise_xor", "bitwise_not", "bitwise_left_shift", "bitwise_right_shift", "array_at_offset",
    "array_at_ordinal", "safe_array_at_offset", "safe_array_at_ordinal", "subscript", "subscript_with_key",
    "subscript_with_offset", "subscript_with_ordinal", "safe_subscript_with_key", "safe_subscript_with_offset",
    "safe_subscript_with_ordinal", "proto_map_at_key", "safe_proto_map_at_key", "extract", "extract_date",
    "extract_time", "extract_datetime", "interval", "make_array", "grouping_call", "with_side_effects" ]

/-- 意味: 解析器の答えに現れうるノードの種類の名前（`resolved_` と `_node` を除いたもの）。対応して
いる構文の一覧ではない。例: `join_scan` は結合。 -/
def constructNames : List String :=
  [
    "abort_batch_stmt", "add_column_action", "add_column_identifier_action", "add_constraint_action",
    "add_stored_column_action", "add_sub_entity_action", "add_to_restrictee_list_action",
    "aggregate_function_call", "aggregate_having_modifier", "aggregate_scan_base", "aggregate_scan",
    "aggregation_threshold_aggregate_scan", "align_scan", "alter_action", "alter_all_row_access_policies_stmt",
    "alter_approx_view_stmt", "alter_column_action", "alter_column_drop_default_action",
    "alter_column_drop_generated_action", "alter_column_drop_not_null_action", "alter_column_options_action",
    "alter_column_set_data_type_action", "alter_column_set_default_action", "alter_column_set_generated_action",
    "alter_connection_stmt", "alter_data_policy_stmt", "alter_database_stmt", "alter_entity_stmt",
    "alter_external_schema_stmt", "alter_index_stmt", "alter_materialized_view_stmt", "alter_model_stmt",
    "alter_object_stmt", "alter_privilege_restriction_stmt", "alter_row_access_policy_stmt", "alter_schema_stmt",
    "alter_sequence_stmt", "alter_sub_entity_action", "alter_table_set_options_stmt", "alter_table_stmt",
    "alter_view_stmt", "analytic_function_call", "analytic_function_group", "analytic_scan", "analyze_stmt",
    "anonymized_aggregate_scan", "argument_def", "argument_list", "argument", "argument_ref", "array_aggregate",
    "array_scan", "assert_rows_modified", "assert_scan", "assert_stmt", "assignment_stmt",
    "aux_load_data_partition_filter", "aux_load_data_stmt", "barrier_scan", "begin_stmt", "call_stmt", "cast",
    "catalog_column_ref", "check_constraint", "clone_data_stmt", "column_annotations", "column_default_value",
    "column_definition", "column_holder", "column_ref", "commit_stmt", "computed_column_base",
    "computed_column_impl", "computed_column", "connection_key_value_pair", "connection_list", "connection",
    "constant", "constraint", "create_approx_view_stmt", "create_connection_stmt", "create_constant_stmt",
    "create_data_policy_stmt", "create_database_stmt", "create_entity_stmt", "create_external_schema_stmt",
    "create_external_table_stmt", "create_function_stmt", "create_index_stmt", "create_live_table_as_select_stmt",
    "create_live_table_stmt", "create_materialized_view_stmt", "create_model_aliased_query", "create_model_stmt",
    "create_privilege_restriction_stmt", "create_procedure_stmt", "create_property_graph_stmt",
    "create_property_graph_type_stmt", "create_row_access_policy_stmt", "create_schema_stmt_base",
    "create_schema_stmt", "create_sequence_stmt", "create_snapshot_table_stmt", "create_statement",
    "create_table_as_select_stmt_base", "create_table_as_select_stmt", "create_table_function_stmt",
    "create_table_stmt_base", "create_table_stmt", "create_view_base", "create_view_stmt",
    "create_with_entry_stmt", "cube", "deferred_computed_column", "define_table_stmt", "delete_scan",
    "delete_stmt", "describe_scan", "describe_stmt", "descriptor", "differential_privacy_aggregate_scan",
    "dmldefault", "dmlvalue", "drop_column_action", "drop_constraint_action", "drop_function_stmt",
    "drop_index_stmt", "drop_materialized_view_stmt", "drop_primary_key_action",
    "drop_privilege_restriction_stmt", "drop_row_access_policy_stmt", "drop_snapshot_table_stmt", "drop_stmt",
    "drop_stored_column_action", "drop_sub_entity_action", "drop_table_function_stmt", "estimator_function_call",
    "execute_as_role_scan", "execute_immediate_argument", "execute_immediate_stmt", "explain_stmt",
    "export_data_stmt", "export_metadata_stmt", "export_model_stmt", "expr", "expression_column",
    "extended_cast_element", "extended_cast", "filter_field_arg", "filter_field", "filter_scan",
    "filter_using_action", "finish_scan", "flatten", "flattened_arg", "foreign_key", "function_argument",
    "function_call_base", "function_call", "function_ref", "function_signature_holder", "generalized_query_stmt",
    "generalized_query_subpipeline", "generated_column_info", "get_json_field", "get_proto_field",
    "get_proto_oneof", "get_row_field", "get_struct_field", "get_variant_field", "grant_or_revoke_stmt",
    "grant_stmt", "grant_to_action", "graph_call_scan", "graph_delete_scan", "graph_dmlproperty_item",
    "graph_dynamic_label_specification", "graph_dynamic_properties_specification", "graph_edge_scan",
    "graph_element_identifier", "graph_element_label", "graph_element_property", "graph_element_scan",
    "graph_element_table", "graph_element_type", "graph_get_element_property", "graph_insert_element",
    "graph_insert_scan", "graph_is_labeled_predicate", "graph_label_expr", "graph_label_nary_expr", "graph_label",
    "graph_linear_scan", "graph_make_array_variable", "graph_make_element", "graph_node_scan",
    "graph_node_table_reference", "graph_path_cost", "graph_path_mode", "graph_path_pattern_quantifier",
    "graph_path_scan_base", "graph_path_scan", "graph_path_search_prefix", "graph_property_declaration",
    "graph_property_definition", "graph_ref_scan", "graph_scan_base", "graph_scan", "graph_table_scan",
    "graph_update_element", "graph_update_scan", "graph_wild_card_label", "group_rows_scan", "grouping_call",
    "grouping_set_base", "grouping_set_list", "grouping_set_multi_column", "grouping_set", "grouping_set_product",
    "identity_column_info", "import_stmt", "index_item", "inline_lambda", "insert_column_using_item",
    "insert_row", "insert_scan", "insert_stmt", "join_scan", "limit_offset_scan", "literal", "lock_mode",
    "log_scan", "make_map_entry", "make_map", "make_proto_field", "make_proto", "make_struct",
    "match_recognize_pattern_anchor", "match_recognize_pattern_empty", "match_recognize_pattern_expr",
    "match_recognize_pattern_operation", "match_recognize_pattern_quantification",
    "match_recognize_pattern_variable_ref", "match_recognize_scan", "match_recognize_variable_definition",
    "measure_group", "merge_stmt", "merge_when", "model", "module_stmt", "multi_stmt",
    "non_scalar_function_call_base", "object_unit", "on_conflict_clause", "option", "order_by_item",
    "order_by_scan", "output_column", "output_schema", "parameter", "pipe_create_table_scan",
    "pipe_export_data_scan", "pipe_fork_scan", "pipe_if_case", "pipe_if_scan", "pipe_tee_scan", "pivot_column",
    "pivot_scan", "primary_key", "privilege", "project_scan", "query_stmt", "rebuild_action",
    "recursion_depth_modifier", "recursive_ref_scan", "recursive_scan", "relation_argument_scan",
    "remove_from_restrictee_list_action", "rename_column_action", "rename_stmt", "rename_to_action",
    "replace_field_item", "replace_field", "restrict_to_action", "returning_clause", "revoke_from_action",
    "revoke_stmt", "rollback_stmt", "rollup", "run_batch_stmt", "sample_scan", "scan", "sequence",
    "set_as_action", "set_collate_clause", "set_condition_action", "set_operation_item", "set_operation_scan",
    "set_options_action", "set_transaction_stmt", "show_stmt", "single_row_scan", "start_batch_stmt", "statement",
    "statement_with_pipe_operators_stmt", "static_describe_scan", "string_with_location",
    "subpipeline_input_scan", "subpipeline", "subpipeline_stmt", "subquery_expr", "system_variable",
    "table_and_column_info", "table_scan", "terminal_query_stmt", "truncate_stmt", "tvfscan", "undrop_stmt",
    "unnest_item", "unpivot_arg", "unpivot_scan", "unset_argument_scan", "update_constructor",
    "update_field_item", "update_item_element", "update_item", "update_scan", "update_stmt", "window_frame_expr",
    "window_frame", "window_ordering", "window_partitioning", "with_entry", "with_expr", "with_partition_columns",
    "with_ref_scan", "with_scan", "within_bound_expr", "within_bounds" ]

/-- 意味: SQL の型の名前。値の意味論がある型の一覧ではない。 -/
def typeNames : List String :=
  ["BOOL", "INT64", "FLOAT64", "NUMERIC", "BIGNUMERIC", "STRING", "BYTES", "DATE", "TIME", "DATETIME",
    "TIMESTAMP", "INTERVAL", "JSON", "GEOGRAPHY", "ARRAY", "STRUCT", "RANGE", "UUID"]

/-- 意味: `constructNames` に加えて数える構文の名前（解析器のノードの種類ではなく、項目や、字面から
見分けるもの）。例: `for_system_time_expr` は `FOR SYSTEM_TIME AS OF`、`script` は複数の文からなる
スクリプト。 -/
def extraConstructNames : List String :=
  ["for_system_time_expr", "hint_list", "collation_name", "script", "create_function", "pipe_syntax", "qualify",
    "having"]

end Flowtract.Assess
