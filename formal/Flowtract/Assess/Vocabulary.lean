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

Origin: the function names are every name the pinned analyzer module answers to
(`research/googlesql-full/inventory/data/analyzer-probe.json`; `scripts/check_assess.py` compares
the two), and the headings of the function reference of BigQuery as read on 2026-12-22, with the
functions of BigQuery ML and AI; the operator names and the node kinds are the names the module
contains. The names of the options of a signature are the fields of the two messages of the
descriptor set of the module that hold them. That a list is complete is not claimed.
-/

namespace Flowtract.Assess

/-- 意味: 公開されている BigQuery の関数の名前。対応している関数の一覧ではない。 -/
def functionNames : List String :=
  [
    "ABS", "ACOS", "ACOSH", "ADD_MONTHS", "AEAD.DECRYPT_BYTES", "AEAD.DECRYPT_STRING", "AEAD.ENCRYPT",
    "AEAD.ENVELOPE_DECRYPT_BYTES", "AEAD.ENVELOPE_DECRYPT_STRING", "AEAD.ENVELOPE_ENCRYPT", "AGG", "AI.AGG",
    "AI.CLASSIFY", "AI.DETECT_ANOMALIES", "AI.EMBED", "AI.EVALUATE", "AI.FORECAST", "AI.GENERATE",
    "AI.GENERATE_BOOL", "AI.GENERATE_DOUBLE", "AI.GENERATE_EMBEDDING", "AI.GENERATE_INT", "AI.GENERATE_TABLE",
    "AI.GENERATE_TEXT", "AI.IF", "AI.SCORE", "AI.SEARCH", "AI.SIMILARITY", "ALL_DIFFERENT", "ANY_VALUE",
    "APPENDS", "APPLY", "APPROX_COSINE_DISTANCE", "APPROX_COUNT_DISTINCT", "APPROX_DOT_PRODUCT",
    "APPROX_EUCLIDEAN_DISTANCE", "APPROX_QUANTILES", "APPROX_TOP_COUNT", "APPROX_TOP_SUM", "ARRAY", "ARRAY_AGG",
    "ARRAY_AVG", "ARRAY_CONCAT", "ARRAY_CONCAT_AGG", "ARRAY_DISTINCT", "ARRAY_FILTER", "ARRAY_FIND_ALL",
    "ARRAY_FIRST", "ARRAY_FIRST_N", "ARRAY_INCLUDES", "ARRAY_INCLUDES_ALL", "ARRAY_INCLUDES_ANY",
    "ARRAY_IS_DISTINCT", "ARRAY_LAST", "ARRAY_LAST_N", "ARRAY_LENGTH", "ARRAY_MAX", "ARRAY_MIN",
    "ARRAY_OFFSETS", "ARRAY_REMOVE_FIRST_N", "ARRAY_REMOVE_LAST_N", "ARRAY_REVERSE", "ARRAY_SLICE", "ARRAY_SUM",
    "ARRAY_TO_STRING", "ARRAY_TRANSFORM", "ARRAY_ZIP", "ASCII", "ASIN", "ASINH", "ATAN", "ATAN2", "ATANH",
    "AVG", "BAG_OF_WORDS", "BIT_AND", "BIT_COUNT", "BIT_OR", "BIT_XOR", "BOOL", "BOOL_ARRAY", "BYTE_LENGTH",
    "CAST", "CBRT", "CEIL", "CEILING", "CHANGES", "CHARACTER_LENGTH", "CHAR_LENGTH", "CHR", "COALESCE",
    "CODE_POINTS_TO_BYTES", "CODE_POINTS_TO_STRING", "COLLATE", "CONCAT", "CONTAINS_SUBSTR", "CORR", "COS",
    "COSH", "COSINE_DISTANCE", "COT", "COTH", "COUNT", "COUNTIF", "COVAR_POP", "COVAR_SAMP", "CSC", "CSCH",
    "CUME_DIST", "CURRENT_DATE", "CURRENT_DATETIME", "CURRENT_TIME", "CURRENT_TIMESTAMP", "DATE", "DATETIME",
    "DATETIME_ADD", "DATETIME_BUCKET", "DATETIME_DIFF", "DATETIME_SUB", "DATETIME_TRUNC", "DATE_ADD",
    "DATE_BUCKET", "DATE_DIFF", "DATE_FROM_UNIX_DATE", "DATE_SUB", "DATE_TRUNC", "DENSE_RANK",
    "DESTINATION_NODE_ID", "DETERMINISTIC_DECRYPT_BYTES", "DETERMINISTIC_DECRYPT_STRING",
    "DETERMINISTIC_ENCRYPT", "DIV", "DLP_DETERMINISTIC_DECRYPT", "DLP_DETERMINISTIC_ENCRYPT", "DLP_KEY_CHAIN",
    "DOT_PRODUCT", "EDGES", "EDIT_DISTANCE", "ELEMENTWISE_AVG", "ELEMENTWISE_SUM", "ELEMENT_DEFINITION_NAME",
    "ELEMENT_DEFINITION_NAME_IS", "ELEMENT_ID", "ENDS_WITH", "ERROR", "EUCLIDEAN_DISTANCE", "EXP",
    "EXTERNAL_OBJECT_TRANSFORM", "EXTERNAL_QUERY", "EXTRACT", "FARM_FINGERPRINT", "FILTER_FIELDS",
    "FIRST_VALUE", "FLATTEN", "FLOAT32", "FLOAT32_ARRAY", "FLOAT64", "FLOAT64_ARRAY", "FLOOR", "FORMAT",
    "FORMAT_DATE", "FORMAT_DATETIME", "FORMAT_TIME", "FORMAT_TIMESTAMP", "FPE_DECRYPT", "FPE_ENCRYPT",
    "FROM_BASE32", "FROM_BASE64", "FROM_HEX", "GAP_FILL", "GENERATE_ARRAY", "GENERATE_DATE_ARRAY",
    "GENERATE_RANGE_ARRAY", "GENERATE_TIMESTAMP_ARRAY", "GENERATE_UUID", "GREATEST", "GROUPING",
    "HLL_COUNT.EXTRACT", "HLL_COUNT.INIT", "HLL_COUNT.MERGE", "HLL_COUNT.MERGE_PARTIAL", "IEEE_DIVIDE", "IF",
    "IFERROR", "IFNULL", "INITCAP", "INSTR", "INT64", "INT64_ARRAY", "ISERROR", "IS_ACYCLIC", "IS_FIRST",
    "IS_INF", "IS_LAST", "IS_NAN", "IS_SIMPLE", "IS_TRAIL", "JAROWINKLER_SIMILARITY", "JSON_ARRAY",
    "JSON_ARRAY_APPEND", "JSON_ARRAY_INSERT", "JSON_CONTAINS", "JSON_EXISTS", "JSON_EXISTS_ALL",
    "JSON_EXISTS_ANY", "JSON_EXTRACT", "JSON_EXTRACT_ARRAY", "JSON_EXTRACT_SCALAR", "JSON_EXTRACT_STRING_ARRAY",
    "JSON_FLATTEN", "JSON_KEYS", "JSON_OBJECT", "JSON_QUERY", "JSON_QUERY_ARRAY", "JSON_REMOVE", "JSON_SET",
    "JSON_STRIP_NULLS", "JSON_TYPE", "JSON_VALUE", "JSON_VALUE_ARRAY", "JUSTIFY_DAYS", "JUSTIFY_HOURS",
    "JUSTIFY_INTERVAL", "KEYS.ADD_KEY_FROM_RAW_BYTES", "KEYS.KEYSET_CHAIN", "KEYS.KEYSET_FROM_JSON",
    "KEYS.KEYSET_LENGTH", "KEYS.KEYSET_TO_JSON", "KEYS.NEW_KEYSET", "KEYS.NEW_WRAPPED_KEYSET",
    "KEYS.REWRAP_KEYSET", "KEYS.ROTATE_KEYSET", "KEYS.ROTATE_WRAPPED_KEYSET", "KLL_QUANTILES.EXTRACT_FLOAT64",
    "KLL_QUANTILES.EXTRACT_INT64", "KLL_QUANTILES.EXTRACT_POINT_FLOAT64", "KLL_QUANTILES.EXTRACT_POINT_INT64",
    "KLL_QUANTILES.EXTRACT_RELATIVE_RANK_INT64", "KLL_QUANTILES.INIT_FLOAT64", "KLL_QUANTILES.INIT_INT64",
    "KLL_QUANTILES.MERGE_FLOAT64", "KLL_QUANTILES.MERGE_INT64", "KLL_QUANTILES.MERGE_PARTIAL",
    "KLL_QUANTILES.MERGE_POINT_FLOAT64", "KLL_QUANTILES.MERGE_POINT_INT64",
    "KLL_QUANTILES.MERGE_RELATIVE_RANK_INT64", "L1_NORM", "L2_NORM", "LABELS", "LAG", "LAST_DAY", "LAST_VALUE",
    "LAX_BOOL", "LAX_BOOL_ARRAY", "LAX_FLOAT32", "LAX_FLOAT32_ARRAY", "LAX_FLOAT64", "LAX_FLOAT64_ARRAY",
    "LAX_INT64", "LAX_INT64_ARRAY", "LAX_STRING", "LAX_STRING_ARRAY", "LEAD", "LEAST", "LEFT", "LENGTH", "LN",
    "LOG", "LOG10", "LOGICAL_AND", "LOGICAL_OR", "LOWER", "LPAD", "LTRIM", "MAKE_INTERVAL",
    "MANHATTAN_DISTANCE", "MAP_CARDINALITY", "MAP_CONTAINS_KEY", "MAP_DELETE", "MAP_EMPTY",
    "MAP_ENTRIES_SORTED", "MAP_ENTRIES_UNSORTED", "MAP_FILTER", "MAP_FROM_ARRAY", "MAP_GET", "MAP_INSERT",
    "MAP_INSERT_OR_REPLACE", "MAP_KEYS_SORTED", "MAP_KEYS_UNSORTED", "MAP_REPLACE", "MAP_VALUES_SORTED",
    "MAP_VALUES_SORTED_BY_KEY", "MAP_VALUES_UNSORTED", "MAX", "MAX_BY", "MD5", "MIN", "MIN_BY",
    "ML.ADVANCED_WEIGHTS", "ML.ANNOTATE_IMAGE", "ML.ARIMA_COEFFICIENTS", "ML.ARIMA_EVALUATE", "ML.BUCKETIZE",
    "ML.CENTROIDS", "ML.CONFUSION_MATRIX", "ML.CONVERT_COLOR_SPACE", "ML.CONVERT_IMAGE_TYPE", "ML.DECODE_IMAGE",
    "ML.DESCRIBE_DATA", "ML.DETECT_ANOMALIES", "ML.DISTANCE", "ML.EVALUATE", "ML.EXPLAIN_FORECAST",
    "ML.EXPLAIN_PREDICT", "ML.FEATURE_CROSS", "ML.FEATURE_IMPORTANCE", "ML.FEATURE_INFO", "ML.FORECAST",
    "ML.GENERATE_EMBEDDING", "ML.GENERATE_TEXT", "ML.GENERATE_TEXT_EMBEDDING", "ML.GLOBAL_EXPLAIN",
    "ML.HASH_BUCKETIZE", "ML.HOLIDAY_INFO", "ML.IMPUTER", "ML.LABEL_ENCODER", "ML.LP_NORM", "ML.MAX_ABS_SCALER",
    "ML.MIN_MAX_SCALER", "ML.MULTI_HOT_ENCODER", "ML.NGRAMS", "ML.NORMALIZER", "ML.ONE_HOT_ENCODER",
    "ML.POLYNOMIAL_EXPAND", "ML.PREDICT", "ML.PRINCIPAL_COMPONENTS", "ML.PRINCIPAL_COMPONENT_INFO",
    "ML.PROCESS_DOCUMENT", "ML.QUANTILE_BUCKETIZE", "ML.RECOMMEND", "ML.RECONSTRUCTION_LOSS", "ML.RESIZE_IMAGE",
    "ML.ROBUST_SCALER", "ML.ROC_CURVE", "ML.STANDARD_SCALER", "ML.TFDV_DESCRIBE", "ML.TFDV_VALIDATE",
    "ML.TRAINING_INFO", "ML.TRANSCRIBE", "ML.TRANSFORM", "ML.TRANSLATE", "ML.TREE_FEATURE", "ML.TRIAL_INFO",
    "ML.UNDERSTAND_TEXT", "ML.VALIDATE_DATA_DRIFT", "ML.VALIDATE_DATA_SKEW", "ML.WEIGHTS", "MOD",
    "MONTHS_BETWEEN", "NET.FORMAT_IP", "NET.FORMAT_PACKED_IP", "NET.HOST", "NET.IPV4_FROM_INT64",
    "NET.IPV4_TO_INT64", "NET.IP_FROM_STRING", "NET.IP_IN_NET", "NET.IP_NET_MASK", "NET.IP_TO_STRING",
    "NET.IP_TRUNC", "NET.PARSE_IP", "NET.PARSE_PACKED_IP", "NET.PUBLIC_SUFFIX", "NET.REG_DOMAIN",
    "NET.SAFE_IP_FROM_STRING", "NEW_UUID", "NEXT", "NEXT_DAY", "NODES", "NORMALIZE", "NORMALIZE_AND_CASEFOLD",
    "NTH_VALUE", "NTILE", "NULLIF", "NULLIFERROR", "NULLIFZERO", "OBJ.FETCH_METADATA", "OBJ.GET_ACCESS_URL",
    "OBJ.GET_READ_URL", "OBJ.LIST", "OBJ.MAKE_REF", "OCTET_LENGTH", "PARSE_BIGNUMERIC", "PARSE_DATE",
    "PARSE_DATETIME", "PARSE_JSON", "PARSE_NUMERIC", "PARSE_TIME", "PARSE_TIMESTAMP", "PATH", "PATH_FIRST",
    "PATH_LAST", "PATH_LENGTH", "PERCENTILE_CONT", "PERCENTILE_DISC", "PERCENT_RANK", "PI", "PI_BIGNUMERIC",
    "PI_NUMERIC", "POW", "POWER", "PREV", "PROPERTY_EXISTS", "PROPERTY_NAMES", "PROTO_MAP_CONTAINS_KEY",
    "PROTO_MODIFY_MAP", "RAND", "RANGE", "RANGE_BUCKET", "RANGE_CONTAINS", "RANGE_END", "RANGE_INTERSECT",
    "RANGE_IS_END_UNBOUNDED", "RANGE_IS_START_UNBOUNDED", "RANGE_OVERLAPS", "RANGE_SESSIONIZE", "RANGE_START",
    "RANK", "REGEXP_CONTAINS", "REGEXP_EXTRACT", "REGEXP_EXTRACT_ALL", "REGEXP_EXTRACT_GROUPS", "REGEXP_INSTR",
    "REGEXP_REPLACE", "REGEXP_SUBSTR", "REPEAT", "REPLACE", "REVERSE", "RIGHT", "ROUND", "ROW_NUMBER", "RPAD",
    "RTRIM", "S2_CELLIDFROMPOINT", "S2_COVERINGCELLIDS", "SAFE_ADD", "SAFE_CAST",
    "SAFE_CONVERT_BYTES_TO_STRING", "SAFE_DIVIDE", "SAFE_MULTIPLY", "SAFE_NEGATE", "SAFE_SUBTRACT",
    "SAFE_TO_JSON", "SAME", "SEARCH", "SEC", "SECH", "SECURE_CONTEXT", "SESSION_USER", "SHA1", "SHA256",
    "SHA512", "SIGN", "SIN", "SINH", "SOUNDEX", "SOURCE_NODE_ID", "SPLIT", "SPLIT_SUBSTR", "SQRT",
    "STARTS_WITH", "STDDEV", "STDDEV_POP", "STDDEV_SAMP", "STRING", "STRING_AGG", "STRING_ARRAY", "STRPOS",
    "ST_ANGLE", "ST_AREA", "ST_ASBINARY", "ST_ASGEOJSON", "ST_ASKML", "ST_ASTEXT", "ST_AZIMUTH", "ST_BOUNDARY",
    "ST_BOUNDINGBOX", "ST_BUFFER", "ST_BUFFERWITHTOLERANCE", "ST_CENTROID", "ST_CENTROID_AGG",
    "ST_CLOSESTPOINT", "ST_CLUSTERDBSCAN", "ST_CONTAINS", "ST_CONVEXHULL", "ST_COVEREDBY", "ST_COVERS",
    "ST_DIFFERENCE", "ST_DIMENSION", "ST_DISJOINT", "ST_DISTANCE", "ST_DUMP", "ST_DUMPPOINTS", "ST_DWITHIN",
    "ST_ENDPOINT", "ST_EQUALS", "ST_EXTENT", "ST_EXTERIORRING", "ST_GEOGFROM", "ST_GEOGFROMGEOJSON",
    "ST_GEOGFROMKML", "ST_GEOGFROMTEXT", "ST_GEOGFROMWKB", "ST_GEOGPOINT", "ST_GEOGPOINTFROMGEOHASH",
    "ST_GEOHASH", "ST_GEOMETRYTYPE", "ST_HAUSDORFFDISTANCE", "ST_HAUSDORFFDWITHIN", "ST_INTERIORRINGS",
    "ST_INTERSECTION", "ST_INTERSECTS", "ST_INTERSECTSBOX", "ST_ISCLOSED", "ST_ISCOLLECTION", "ST_ISEMPTY",
    "ST_ISRING", "ST_LENGTH", "ST_LINEINTERPOLATEPOINT", "ST_LINELOCATEPOINT", "ST_LINESUBSTRING",
    "ST_MAKELINE", "ST_MAKEPOLYGON", "ST_MAKEPOLYGONORIENTED", "ST_MAXDISTANCE", "ST_NEAREST_NEIGHBORS",
    "ST_NPOINTS", "ST_NUMGEOMETRIES", "ST_NUMPOINTS", "ST_PERIMETER", "ST_POINTN", "ST_REGIONSTATS",
    "ST_SIMPLIFY", "ST_SNAPTOGRID", "ST_STARTPOINT", "ST_TOUCHES", "ST_UNARYUNION", "ST_UNION", "ST_UNION_AGG",
    "ST_WITHIN", "ST_X", "ST_Y", "SUBSTR", "SUBSTRING", "SUM", "TAN", "TANH", "TEXT_ANALYZE", "TF_IDF", "TIME",
    "TIMESTAMP", "TIMESTAMP_ADD", "TIMESTAMP_BUCKET", "TIMESTAMP_DIFF", "TIMESTAMP_FROM_UNIX_MICROS",
    "TIMESTAMP_FROM_UNIX_MILLIS", "TIMESTAMP_FROM_UNIX_SECONDS", "TIMESTAMP_MICROS", "TIMESTAMP_MILLIS",
    "TIMESTAMP_SECONDS", "TIMESTAMP_SUB", "TIMESTAMP_TRUNC", "TIME_ADD", "TIME_DIFF", "TIME_SUB", "TIME_TRUNC",
    "TO_BASE32", "TO_BASE64", "TO_CODE_POINTS", "TO_HEX", "TO_JSON", "TO_JSON_STRING", "TO_SECONDS_INTERVAL",
    "TRANSLATE", "TRIM", "TRUNC", "TYPEOF", "UNICODE", "UNIX_DATE", "UNIX_MICROS", "UNIX_MILLIS",
    "UNIX_SECONDS", "UPPER", "VARIANCE", "VAR_POP", "VAR_SAMP", "VECTOR_INDEX.STATISTICS", "VECTOR_SEARCH",
    "ZEROIFNULL", "ZSTD_COMPRESS", "ZSTD_DECOMPRESS_TO_BYTES", "ZSTD_DECOMPRESS_TO_STRING" ]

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

/-- 意味: SQL の型の名前。値の意味論がある型の一覧ではない。`TIMESTAMP(12)` は、マイクロ秒より細かい TIMESTAMP（`Tree.fineKind`）。`ENUM` は、`DATE_TRUNC(d, MONTH)` の
`MONTH` のような、引数に書く決まった語の型。 -/
def typeNames : List String :=
  ["BOOL", "INT64", "FLOAT64", "NUMERIC", "BIGNUMERIC", "STRING", "BYTES", "DATE", "TIME", "DATETIME",
    "TIMESTAMP", "TIMESTAMP(12)", "INTERVAL", "JSON", "GEOGRAPHY", "ARRAY", "STRUCT", "RANGE", "UUID", "ENUM"]

/-- 意味: `constructNames` に加えて数える構文の名前（解析器のノードの種類ではなく、項目や、字面から
見分けるもの）。例: `for_system_time_expr` は `FOR SYSTEM_TIME AS OF`、`script` は複数の文からなる
スクリプト、`pseudo_column` は `_PARTITIONTIME` のような、宣言に現れない列。 -/
def extraConstructNames : List String :=
  ["for_system_time_expr", "hint_list", "collation_name", "script", "create_function", "pipe_syntax", "qualify",
    "having", "pseudo_column", "having_modifier", "null_handling_modifier", "recursive", "lambda", "format",
    "is_value_table"]

/-- 意味: 構文の名前では数えない、GoogleSQL の文の種類の、SQL の言葉。構文木の文の種類から、問い合わせ、行を変える文、CREATE TABLE、CREATE FUNCTION、ALTER TABLE のような、
解析した文の構文として数えるもの（`constructNames`、`extraConstructNames`）と、スクリプトの制御の文を除いたもの。一覧に載ることは、その種類の文に対応していることも、対応していないことも述べない。 -/
def statementNames : List String :=
  ["ABORT BATCH", "ALTER AI INDEX", "ALTER ALL ROW ACCESS POLICIES", "ALTER APPROX VIEW", "ALTER ASSIGNMENT",
    "ALTER BI_CAPACITY", "ALTER CAPACITY", "ALTER CONNECTION", "ALTER DATA POLICY", "ALTER DATABASE",
    "ALTER ENTITY", "ALTER EXTERNAL SCHEMA", "ALTER INDEX", "ALTER MATERIALIZED VIEW", "ALTER MODEL",
    "ALTER ORGANIZATION", "ALTER PRIVILEGE RESTRICTION", "ALTER PROJECT", "ALTER RESERVATION",
    "ALTER ROW ACCESS POLICY", "ALTER SCHEMA", "ALTER SEARCH INDEX", "ALTER SEQUENCE", "ALTER VECTOR INDEX",
    "ANALYZE", "CLONE DATA", "CREATE AI INDEX", "CREATE APPROX VIEW", "CREATE ASSIGNMENT",
    "CREATE BI_CAPACITY", "CREATE CAPACITY", "CREATE CONNECTION", "CREATE CONSTANT", "CREATE DATA POLICY",
    "CREATE DATABASE", "CREATE ENTITY", "CREATE EXTERNAL SCHEMA", "CREATE EXTERNAL TABLE", "CREATE INDEX",
    "CREATE LIVE TABLE", "CREATE LOCALITY GROUP", "CREATE MATERIALIZED VIEW", "CREATE MODEL",
    "CREATE ORGANIZATION", "CREATE PRIVILEGE RESTRICTION", "CREATE PROCEDURE", "CREATE PROJECT",
    "CREATE PROPERTY GRAPH", "CREATE PROPERTY GRAPH TYPE", "CREATE RESERVATION", "CREATE ROW ACCESS POLICY",
    "CREATE SCHEMA", "CREATE SEARCH INDEX", "CREATE SEQUENCE", "CREATE SNAPSHOT", "CREATE SNAPSHOT TABLE",
    "CREATE TABLE FUNCTION", "CREATE VECTOR INDEX", "CREATE VIEW", "DEFINE MACRO", "DEFINE TABLE", "DESCRIBE",
    "DROP AGGREGATE FUNCTION", "DROP AI INDEX", "DROP ALL ROW ACCESS POLICIES", "DROP APPROX VIEW",
    "DROP ASSIGNMENT", "DROP BI_CAPACITY", "DROP CAPACITY", "DROP CONNECTION", "DROP CONSTANT",
    "DROP DATABASE", "DROP ENTITY", "DROP EXTERNAL SCHEMA", "DROP EXTERNAL TABLE", "DROP FUNCTION",
    "DROP INDEX", "DROP LIVE TABLE", "DROP MATERIALIZED VIEW", "DROP MODEL", "DROP ORGANIZATION",
    "DROP PRIVILEGE RESTRICTION", "DROP PROCEDURE", "DROP PROJECT", "DROP PROPERTY GRAPH",
    "DROP PROPERTY GRAPH TYPE", "DROP RESERVATION", "DROP ROW ACCESS POLICY", "DROP SCHEMA",
    "DROP SEARCH INDEX", "DROP SEQUENCE", "DROP SNAPSHOT TABLE", "DROP TABLE FUNCTION", "DROP VECTOR INDEX",
    "DROP VIEW", "EXPLAIN", "EXPORT DATA", "EXPORT METADATA", "EXPORT MODEL", "IMPORT", "LOAD DATA", "MODULE",
    "RENAME", "RUN", "RUN BATCH", "SET TRANSACTION", "SHOW", "START BATCH", "UNDROP"]

/-- 意味: 解析器の答えの中の、関数のシグネチャとその引数の「選択肢」の名前（メッセージ
`FunctionArgumentTypeOptionsProto` と `FunctionSignatureOptionsProto` のフィールド）。変換は、規則の無い
選択肢を持つ呼び出しを断る。 -/
def signatureOptionNames : List String :=
  ["cardinality", "must_be_constant", "must_be_non_null", "is_not_aggregate", "must_support_equality",
    "must_support_ordering", "min_value", "max_value", "extra_relation_input_columns_allowed",
    "relation_input_schema", "argument_name", "argument_name_parse_location", "argument_type_parse_location",
    "procedure_argument_mode", "argument_name_is_mandatory", "descriptor_resolution_table_offset",
    "default_value", "default_value_type", "argument_collation_mode", "uses_array_element_for_collation",
    "must_support_grouping", "array_element_must_support_equality", "array_element_must_support_ordering",
    "array_element_must_support_grouping", "named_argument_kind", "argument_alias_kind",
    "must_be_constant_expression", "constness_level", "supports_order_by", "is_deprecated",
    "additional_deprecation_warning", "required_language_feature", "is_aliased_signature",
    "propagates_collation", "uses_operation_collation", "rejects_collation", "rewrite_options"]

end Flowtract.Assess
