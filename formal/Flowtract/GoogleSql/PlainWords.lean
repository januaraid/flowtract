/-!
# Flowtract.GoogleSql.PlainWords — what a writer of SQL calls the kinds of the analyzer

The analyzer names the nodes of its answer and the functions by internal names
(`resolved_join_scan_node`, `GoogleSQL:$greater`). A refusal says these names, because they
identify exactly what was found; this table adds the word a writer of SQL knows. It is a help
for reading a message only: nothing is decided with it, and a name that is not in it is shown
without a word.
-/

namespace Flowtract.GoogleSql

/-- 意味: 解析器の内部の名前（ノードの種類、関数）と、SQL を書く人が使う言葉の対応表。

例: `resolved_join_scan_node` は「JOIN」。 -/
def plainWords : List (String × String) :=
  [ -- scans
    ("resolved_join_scan_node", "JOIN, or several tables in FROM"),
    ("resolved_aggregate_scan_node", "GROUP BY, DISTINCT or an aggregate function"),
    ("resolved_aggregate_scan_base_node", "GROUP BY, DISTINCT or an aggregate function"),
    ("resolved_analytic_scan_node", "a window function (OVER)"),
    ("resolved_set_operation_scan_node", "UNION, INTERSECT or EXCEPT"),
    ("resolved_order_by_scan_node", "ORDER BY"),
    ("resolved_limit_offset_scan_node", "LIMIT or OFFSET"),
    ("resolved_with_scan_node", "WITH (a common table expression)"),
    ("resolved_with_ref_scan_node", "a reference to a WITH table"),
    ("resolved_recursive_scan_node", "WITH RECURSIVE"),
    ("resolved_recursive_ref_scan_node", "a reference of a recursive query to itself"),
    ("resolved_array_scan_node", "UNNEST"),
    ("resolved_single_row_scan_node", "SELECT without FROM"),
    ("resolved_sample_scan_node", "TABLESAMPLE"),
    ("resolved_pivot_scan_node", "PIVOT"),
    ("resolved_unpivot_scan_node", "UNPIVOT"),
    ("resolved_tvfscan_node", "a table function"),
    -- expressions
    ("resolved_cast_node", "CAST or an implicit conversion of a type"),
    ("resolved_subquery_expr_node", "a subquery in an expression (IN, EXISTS, a scalar subquery)"),
    ("resolved_make_struct_node", "STRUCT"),
    ("resolved_get_struct_field_node", "a field of a STRUCT"),
    ("resolved_get_json_field_node", "a field of a JSON value"),
    ("resolved_aggregate_function_call_node", "an aggregate function"),
    ("resolved_analytic_function_call_node", "a window function (OVER)"),
    ("generic_argument_list", "a function written as an argument, e -> ..., or another argument that is no value"),
    -- functions
    ("GoogleSQL:$add", "+"),
    ("GoogleSQL:$and", "AND"),
    ("GoogleSQL:$or", "OR"),
    ("GoogleSQL:$not", "NOT"),
    ("GoogleSQL:$equal", "="),
    ("GoogleSQL:$less", "<"),
    ("GoogleSQL:$is_null", "IS NULL"),
    ("GoogleSQL:abs", "ABS"),
    ("GoogleSQL:$subtract", "-"),
    ("GoogleSQL:$multiply", "*"),
    ("GoogleSQL:$divide", "/"),
    ("GoogleSQL:$unary_minus", "- (sign)"),
    ("GoogleSQL:$greater", ">"),
    ("GoogleSQL:$greater_or_equal", ">="),
    ("GoogleSQL:$less_or_equal", "<="),
    ("GoogleSQL:$not_equal", "!= or <>"),
    ("GoogleSQL:$between", "BETWEEN"),
    ("GoogleSQL:$in", "IN"),
    ("GoogleSQL:$in_array", "IN UNNEST"),
    ("GoogleSQL:$like", "LIKE"),
    ("GoogleSQL:$like_any", "LIKE ANY"),
    ("GoogleSQL:$like_all", "LIKE ALL"),
    ("GoogleSQL:$not_like_any", "NOT LIKE ANY"),
    ("GoogleSQL:$not_like_all", "NOT LIKE ALL"),
    ("GoogleSQL:$like_any_array", "LIKE ANY UNNEST"),
    ("GoogleSQL:$like_all_array", "LIKE ALL UNNEST"),
    ("GoogleSQL:$not_like_any_array", "NOT LIKE ANY UNNEST"),
    ("GoogleSQL:$not_like_all_array", "NOT LIKE ALL UNNEST"),
    ("GoogleSQL:$concat_op", "||"),
    ("GoogleSQL:$case_no_value", "CASE"),
    ("GoogleSQL:$case_with_value", "CASE"),
    ("GoogleSQL:$is_true", "IS TRUE"),
    ("GoogleSQL:$is_false", "IS FALSE"),
    ("GoogleSQL:$is_distinct_from", "IS DISTINCT FROM"),
    ("GoogleSQL:$is_not_distinct_from", "IS NOT DISTINCT FROM"),
    ("GoogleSQL:$extract", "EXTRACT"),
    ("GoogleSQL:$extract_date", "EXTRACT(DATE …)"),
    ("GoogleSQL:$extract_time", "EXTRACT(TIME …)"),
    ("GoogleSQL:$extract_datetime", "EXTRACT(DATETIME …)"),
    ("GoogleSQL:$interval", "INTERVAL"),
    ("GoogleSQL:$count_star", "COUNT(*)"),
    ("GoogleSQL:$array_at_offset", "[OFFSET(…)]"),
    ("GoogleSQL:$safe_array_at_offset", "[SAFE_OFFSET(…)]"),
    ("GoogleSQL:$subscript", "json[…]"),
    ("GoogleSQL:$is_distinct_from", "IS DISTINCT FROM"),
    ("GoogleSQL:$is_not_distinct_from", "IS NOT DISTINCT FROM"),
    ("GoogleSQL:$array_at_ordinal", "[ORDINAL(…)]"),
    ("GoogleSQL:$safe_array_at_ordinal", "[SAFE_ORDINAL(…)]"),
    ("GoogleSQL:$make_array", "[…] (the array constructor)"),
    ("GoogleSQL:$bitwise_not", "~"),
    ("GoogleSQL:$bitwise_and", "&"),
    ("GoogleSQL:$bitwise_or", "|"),
    ("GoogleSQL:$bitwise_xor", "^"),
    ("GoogleSQL:$bitwise_left_shift", "<<"),
    ("GoogleSQL:$bitwise_right_shift", ">>"),
    ("GoogleSQL:$cast_format", "CAST(… AS … FORMAT …)"),
    ("GoogleSQL:$type_length", "CAST(… AS STRING(L) or BYTES(L))"),
    ("GoogleSQL:$type_digits", "CAST(… AS NUMERIC(P, S) or BIGNUMERIC(P, S))"),
    ("GoogleSQL:$column_limits", "a value written to a column with limits inside an ARRAY or STRUCT"),
    ("GoogleSQL:$json_field", "json.field"),
    ("GoogleSQL:$timestamp_in", "a text taken for a TIMESTAMP"),
    ("GoogleSQL:$zone_name", "SET @@time_zone") ]

/-- 意味: 1 つの関数の別の名前。解析器の答えには、いつも後ろの名前で現れる。 -/
def aliases : List (String × String) :=
  [("CEILING", "ceil"), ("POWER", "pow"), ("SUBSTRING", "substr"), ("CHARACTER_LENGTH", "char_length"), ("OCTET_LENGTH", "byte_length"),
   ("STDDEV", "stddev_samp"), ("VARIANCE", "var_samp"), ("REGEXP_SUBSTR", "regexp_extract")]

/-- 意味: 関数の、SQL での書き方。表に言葉があればそれ、無ければ、接頭辞の無い名前を大文字にしたもの（`GoogleSQL:safe_divide` は
`SAFE_DIVIDE`）。 -/
def functionWord (name : String) : String :=
  (plainWords.lookup name).getD (String.ofList ((if "GoogleSQL:".toList.isPrefixOf name.toList then name.toList.drop 10 else name.toList).map Char.toUpper))

/-- 意味: 内部の名前の後に付ける言葉（括弧つき）。表に無い名前には何も付けない。 -/
def inSql (name : String) : String :=
  match plainWords.lookup name with
  | some w => " (in SQL: " ++ w ++ ")"
  | none => ""

/-- What to do when the SQL is outside the supported range: said with every such refusal.

意味: SQL が対応範囲の外だったときに、次にすること。 -/
def unsupportedAdvice : String :=
  " What to do next: report this to the people who own the pipeline; nothing was verified, and it is no result about the requirements. Do not rewrite the SQL only to get past this: a rewritten query is another implementation, and whether to change it, to verify only the tables before it (as targets of their own) or to go without a verification is decided by people. `flowtract describe` lists the SQL this version supports."

end Flowtract.GoogleSql
