"""The hand-written cases of the corpus. <<X>> tokens stand for fictional table paths (see T)."""

P = "flowtract-fixture"
T = {
    "O": "raw.orders", "C": "raw.customers", "E": "raw.order_events", "P": "raw.products",
    "I": "raw.order_items", "PV": "raw.page_views", "SO": "staging.stg_orders",
    "SC": "staging.stg_customers", "VO": "mart.valid_orders", "OC": "mart.orders_current",
    "DR": "mart.daily_revenue", "SE": "mart.shipped_events", "OS": "mart.order_ids_seen",
}

A, SYN, SEM = "accept", "syntax_error", "semantic_error"
CASES = []


def case(name, cat, tests, expected, sql, cols=None, note=None, run=False, params=None):
    CASES.append(dict(name=name, category=cat, tests=tests, expected=expected, sql=sql,
                      cols=cols, note=note, run=run, params=params))


I64, S, B, F, N, D, TS = "INT64", "STRING", "BOOL", "FLOAT64", "NUMERIC", "DATE", "TIMESTAMP"

# ---------------- SELECT / WHERE / aliases
case("select_columns", "select", "plain column selection", A, "SELECT order_id, amount_cents FROM <<O>>", [["order_id", I64], ["amount_cents", I64]])
case("select_star", "select", "SELECT * expansion in table column order", A, "SELECT * FROM <<C>>", [["customer_id", I64], ["country", S], ["is_test", B]])
case("select_literals_no_from", "select", "literal types without FROM", A,
     "SELECT 1 AS i, 'a' AS s, TRUE AS b, 1.5 AS f, NUMERIC '1.5' AS n, DATE '2026-01-02' AS d, TIMESTAMP '2026-01-02 03:04:05+00' AS t, b'x' AS y",
     [["i", I64], ["s", S], ["b", B], ["f", F], ["n", N], ["d", D], ["t", TS], ["y", "BYTES"]], run=True)
case("select_distinct", "select", "SELECT DISTINCT", A, "SELECT DISTINCT customer_id FROM <<O>>", [["customer_id", I64]])
case("select_trailing_comma", "select", "trailing comma in the select list is allowed in GoogleSQL", A, "SELECT order_id, amount_cents, FROM <<O>>", [["order_id", I64], ["amount_cents", I64]])
case("select_double_quoted_string", "select", "double quotes delimit a STRING literal, not an identifier", A, "SELECT \"abc\" AS s, customer_id FROM <<C>> WHERE country = \"JP\"", [["s", S], ["customer_id", I64]])
case("where_not_and", "where", "NOT / AND / comparison (the fragment of the current Lean model)", A, "SELECT order_id FROM <<O>> WHERE NOT is_cancelled AND 0 < amount_cents", [["order_id", I64]])
case("where_like_between_in", "where", "LIKE, BETWEEN, IN list", A, "SELECT customer_id FROM <<C>> WHERE country LIKE 'J%' AND customer_id BETWEEN 1 AND 10 AND country IN ('JP', 'US')", [["customer_id", I64]])
case("where_non_bool_error", "where", "WHERE needs BOOL; INT64 is not coerced", SEM, "SELECT order_id FROM <<O>> WHERE amount_cents")
case("where_ne_operators", "where", "both != and <> are accepted", A, "SELECT order_id FROM <<O>> WHERE amount_cents != 0 AND customer_id <> 1", [["order_id", I64]])
case("alias_expression", "alias", "aliases with and without AS", A, "SELECT amount_cents + 1 AS plus_one, amount_cents * 2 twice FROM <<O>>", [["plus_one", I64], ["twice", I64]])
case("alias_anonymous", "alias", "an expression without alias gets a generated name (BigQuery: f0_)", A, "SELECT amount_cents + 1, order_id FROM <<O>>", [["f0_", I64], ["order_id", I64]])
case("alias_in_where_error", "alias", "a SELECT alias is not visible in WHERE", SEM, "SELECT amount_cents AS a FROM <<O>> WHERE a > 0")
case("alias_duplicate_output_names", "alias", "the same output name twice is allowed in a query result", A, "SELECT order_id, order_id FROM <<O>>", None, note="BigQuery renames the second column in the result schema")
case("alias_order_by_limit", "alias", "ORDER BY an alias, LIMIT/OFFSET", A, "SELECT order_id AS id FROM <<O>> ORDER BY id DESC LIMIT 2 OFFSET 1", [["id", I64]])
case("alias_table_duplicate_error", "alias", "the same table alias twice in FROM", SEM, "SELECT 1 AS x FROM <<O>> AS a JOIN <<C>> AS a ON TRUE")

# ---------------- NULL
case("null_is_null", "null", "IS NULL / IS NOT NULL", A, "SELECT order_id, amount_cents IS NULL AS a, amount_cents IS NOT NULL AS b FROM <<O>>", [["order_id", I64], ["a", B], ["b", B]], run=True)
case("null_literal_equals", "null", "comparison with the literal NULL", A, "SELECT 1 = NULL AS x", [["x", B]], note="docs: result NULL; an earlier note of the dev environment says BigQuery rejects a literal NULL operand of = in some positions", run=True)
case("null_three_valued_logic", "null", "Kleene AND/OR/NOT with typed NULL", A, "SELECT CAST(NULL AS INT64) = 1 AS eq, CAST(NULL AS BOOL) AND FALSE AS a, CAST(NULL AS BOOL) OR TRUE AS o, NOT CAST(NULL AS BOOL) AS n, CAST(NULL AS BOOL) AND TRUE AS a2",
     [["eq", B], ["a", B], ["o", B], ["n", B], ["a2", B]], note="expected values: NULL, false, true, NULL, NULL", run=True)
case("null_in_list", "null", "IN / NOT IN with NULL in the list", A, "SELECT 1 IN (2, NULL) AS a, 1 NOT IN (2, NULL) AS b, 1 IN (1, NULL) AS c, CAST(NULL AS INT64) IN (1) AS d",
     [["a", B], ["b", B], ["c", B], ["d", B]], note="expected values: NULL, NULL, true, NULL", run=True)
case("null_not_in_subquery", "null", "NOT IN (subquery) with NULLs on both sides", A, "SELECT event_id FROM <<E>> WHERE order_id NOT IN (SELECT customer_id FROM <<O>>)", [["event_id", I64]], note="the subquery returns a NULL, so no row qualifies", run=True)
case("null_coalesce_ifnull_nullif", "null", "COALESCE / IFNULL / NULLIF; type of an all-NULL COALESCE", A, "SELECT COALESCE(amount_cents, 0) AS a, IFNULL(amount_cents, 0) AS b, NULLIF(amount_cents, 0) AS c, COALESCE(NULL, NULL) AS d FROM <<O>>",
     [["a", I64], ["b", I64], ["c", I64], ["d", I64]], note="d: untyped NULL defaults to INT64", run=True)
case("null_coalesce_supertype", "null", "COALESCE over INT64 and FLOAT64 literal", A, "SELECT COALESCE(amount_cents, 1.5) AS x FROM <<O>>", [["x", F]])
case("null_bare", "null", "type of a bare NULL column", A, "SELECT NULL AS n", [["n", I64]])
case("null_is_distinct_from", "null", "IS DISTINCT FROM, IS TRUE, IS NOT FALSE", A, "SELECT amount_cents IS DISTINCT FROM NULL AS d, is_cancelled IS TRUE AS t, is_cancelled IS NOT FALSE AS f FROM <<O>>", [["d", B], ["t", B], ["f", B]], run=True)
case("null_aggregate_empty", "null", "aggregates over zero rows", A, "SELECT SUM(amount_cents) AS s, COUNT(amount_cents) AS c, COUNT(*) AS n, AVG(amount_cents) AS a, MIN(ordered_at) AS m FROM <<O>> WHERE FALSE",
     [["s", I64], ["c", I64], ["n", I64], ["a", F], ["m", TS]], note="expected values: NULL, 0, 0, NULL, NULL", run=True)
case("null_aggregate_skips_null", "null", "SUM/COUNT/AVG skip NULL inputs", A, "SELECT SUM(amount_cents) AS s, COUNT(amount_cents) AS c, COUNT(*) AS n, AVG(amount_cents) AS a FROM <<O>>", [["s", I64], ["c", I64], ["n", I64], ["a", F]], note="with the sample rows: 1200, 2, 3, 600.0", run=True)
case("null_comparison_filter", "null", "a NULL comparison drops the row; so does its negation", A, "SELECT (SELECT COUNT(*) FROM <<O>> WHERE amount_cents > 100) AS gt, (SELECT COUNT(*) FROM <<O>> WHERE NOT (amount_cents > 100)) AS not_gt", [["gt", I64], ["not_gt", I64]], note="with the sample rows: 1, 1 (three rows in the table)", run=True)

# ---------------- CAST and coercion
case("cast_basic", "cast", "explicit casts", A, "SELECT CAST(amount_cents AS STRING) AS s, CAST('12' AS INT64) AS i, CAST(amount_cents AS NUMERIC) AS n, CAST(amount_cents AS FLOAT64) AS f, CAST(1.5 AS INT64) AS r, CAST(2.5 AS INT64) AS r2, CAST(-2.5 AS INT64) AS r3 FROM <<O>>",
     [["s", S], ["i", I64], ["n", N], ["f", F], ["r", I64], ["r2", I64], ["r3", I64]], note="FLOAT64 to INT64 rounds half away from zero: 2, 3, -3", run=True)
case("cast_safe_cast", "cast", "SAFE_CAST returns NULL instead of an error", A, "SELECT SAFE_CAST('x' AS INT64) AS a, SAFE_CAST('2026-13-01' AS DATE) AS b, SAFE_CAST(country AS INT64) AS c FROM <<C>>", [["a", I64], ["b", D], ["c", I64]], run=True)
case("cast_invalid_value_runtime", "cast", "a cast that is well typed and fails on the value", A, "SELECT CAST(country AS INT64) AS a FROM <<C>>", [["a", I64]], note="analysis accepts; execution fails (Bad int64 value) with the sample rows", run=True)
case("cast_invalid_literal", "cast", "a cast of a constant that cannot succeed", A, "SELECT CAST('x' AS INT64) AS a", [["a", I64]], note="well typed; whether BigQuery reports it at analysis (constant folding) or at run time is what is observed", run=True)
case("cast_disallowed_error", "cast", "BOOL to DATE is not a valid cast", SEM, "SELECT CAST(is_cancelled AS DATE) AS d FROM <<O>>")
case("coerce_arithmetic", "coercion", "INT64 / NUMERIC / FLOAT64 in arithmetic", A, "SELECT quantity * unit_price AS a, quantity + 1.5 AS b, unit_price + 1.5 AS c, quantity / 2 AS d, DIV(quantity, 2) AS e, unit_price * 2 AS g, unit_price / 3 AS h FROM <<I>>",
     [["a", N], ["b", F], ["c", None], ["d", F], ["e", I64], ["g", N], ["h", N]], note="c (NUMERIC column + floating point literal) not predicted: literal coercion to NUMERIC or implicit coercion to FLOAT64", run=True)
case("coerce_arithmetic_float_column", "coercion", "NUMERIC column with FLOAT64 column", A, "SELECT price * weight_kg AS a, product_id + weight_kg AS b FROM <<P>>", [["a", F], ["b", F]])
case("coerce_comparison", "coercion", "comparison across numeric types", A, "SELECT quantity = unit_price AS a, quantity < 1.5 AS b, unit_price > 1 AS c FROM <<I>>", [["a", B], ["b", B], ["c", B]])
case("coerce_string_literal_to_date", "coercion", "a STRING literal is coerced to DATE in a comparison", A, "SELECT product_id FROM <<P>> WHERE released_on >= '2026-01-01'", [["product_id", I64]])
case("coerce_string_column_to_date_error", "coercion", "a STRING column is not coerced to DATE", SEM, "SELECT product_id FROM <<P>> WHERE released_on >= name")
case("coerce_int_string_compare_error", "coercion", "INT64 = STRING literal has no signature", SEM, "SELECT order_id = '1' AS x FROM <<O>>")
case("coerce_timestamp_date_compare_error", "coercion", "TIMESTAMP compared with DATE", SEM, "SELECT order_id FROM <<O>> WHERE ordered_at > DATE '2026-01-01'")
case("coerce_string_literal_to_timestamp", "coercion", "STRING literal coerced to TIMESTAMP", A, "SELECT order_id FROM <<O>> WHERE ordered_at > '2026-01-01'", [["order_id", I64]])
case("coerce_union_supertype", "coercion", "UNION ALL column supertypes", A, "SELECT quantity AS x, quantity AS y FROM <<I>> UNION ALL SELECT price, weight_kg FROM <<P>>", [["x", N], ["y", F]])
case("coerce_union_incompatible_error", "coercion", "UNION ALL of INT64 and STRING", SEM, "SELECT order_id FROM <<O>> UNION ALL SELECT country FROM <<C>>")
case("coerce_union_column_count_error", "coercion", "UNION ALL with different column counts", SEM, "SELECT order_id, customer_id FROM <<O>> UNION ALL SELECT customer_id FROM <<C>>")
case("coerce_case_supertype", "coercion", "CASE / IF branch supertypes", A, "SELECT CASE WHEN quantity > 1 THEN quantity ELSE unit_price END AS a, CASE WHEN quantity > 1 THEN 1 ELSE 2.5 END AS b, IF(quantity > 1, quantity, NULL) AS c FROM <<I>>", [["a", N], ["b", F], ["c", I64]])
case("coerce_case_incompatible_error", "coercion", "CASE branches INT64 and STRING", SEM, "SELECT CASE WHEN quantity > 1 THEN quantity ELSE 'many' END AS x FROM <<I>>")
case("coerce_function_arguments", "coercion", "INT64 arguments of FLOAT64 functions", A, "SELECT SQRT(4) AS a, ROUND(amount_cents / 3, 2) AS b, POW(2, 10) AS c, MOD(7, 2) AS d, ABS(amount_cents) AS e FROM <<O>>", [["a", F], ["b", F], ["c", F], ["d", I64], ["e", I64]])
case("coerce_int64_overflow", "coercion", "INT64 overflow of constants", A, "SELECT 9223372036854775807 + 1 AS x", [["x", I64]], note="well typed; overflow error at analysis (constant folding) or at run time", run=True)
case("coerce_int64_overflow_column", "coercion", "INT64 overflow at run time", A, "SELECT amount_cents + 9223372036854775807 AS x FROM <<O>>", [["x", I64]], note="analysis accepts; execution fails with the sample rows", run=True)
case("coerce_concat_operator_error", "coercion", "|| does not coerce INT64 to STRING", SEM, "SELECT amount_cents || 'x' AS s FROM <<O>>", run=True)
case("coerce_string_plus_int_error", "coercion", "'a' + 1", SEM, "SELECT 'a' + 1 AS x")
case("coerce_division_by_zero", "coercion", "SAFE_DIVIDE and IEEE_DIVIDE by zero", A, "SELECT SAFE_DIVIDE(1, 0) AS a, IEEE_DIVIDE(1, 0) AS b, SAFE_DIVIDE(amount_cents, 0) AS c FROM <<O>>", [["a", F], ["b", F], ["c", F]], run=True)

# ---------------- CASE
case("case_searched", "case", "searched CASE without ELSE (NULL)", A, "SELECT CASE WHEN amount_cents > 1000 THEN 'big' WHEN amount_cents > 0 THEN 'small' END AS size FROM <<O>>", [["size", S]], run=True)
case("case_simple_null", "case", "simple CASE: WHEN NULL never matches", A, "SELECT customer_id, CASE country WHEN 'JP' THEN 1 WHEN NULL THEN 2 ELSE 0 END AS x FROM <<C>>", [["customer_id", I64], ["x", I64]], note="the row with country NULL gives 0", run=True)
case("case_condition_not_bool_error", "case", "WHEN condition must be BOOL", SEM, "SELECT CASE WHEN amount_cents THEN 1 ELSE 0 END AS x FROM <<O>>")

# ---------------- JOIN
case("join_inner_on", "join", "INNER JOIN ... ON", A, "SELECT o.order_id, c.country FROM <<O>> AS o INNER JOIN <<C>> AS c ON o.customer_id = c.customer_id", [["order_id", I64], ["country", S]])
case("join_left", "join", "LEFT JOIN", A, "SELECT c.customer_id, o.order_id FROM <<C>> AS c LEFT JOIN <<O>> AS o ON o.customer_id = c.customer_id", [["customer_id", I64], ["order_id", I64]], run=True)
case("join_full_using", "join", "FULL JOIN ... USING; the USING column is the coalesced one", A, "SELECT order_id, o.amount_cents, e.event_type FROM <<O>> AS o FULL JOIN <<E>> AS e USING (order_id)", [["order_id", I64], ["amount_cents", I64], ["event_type", S]], run=True)
case("join_cross", "join", "CROSS JOIN", A, "SELECT c.customer_id, o.order_id FROM <<C>> AS c CROSS JOIN <<O>> AS o", [["customer_id", I64], ["order_id", I64]])
case("join_comma", "join", "comma join", A, "SELECT c.customer_id, o.order_id FROM <<C>> AS c, <<O>> AS o WHERE o.customer_id = c.customer_id", [["customer_id", I64], ["order_id", I64]])
case("join_using_select_star", "join", "SELECT * over USING: the key column appears once, first", A, "SELECT * FROM <<VO>> JOIN <<OS>> USING (order_id)", [["order_id", I64], ["customer_id", I64], ["amount_cents", I64]])
case("join_implicit_table_alias", "join", "the last path component is the implicit alias", A, "SELECT orders.order_id, customers.country FROM <<O>> JOIN <<C>> ON orders.customer_id = customers.customer_id", [["order_id", I64], ["country", S]])
case("join_ambiguous_column_error", "join", "unqualified column present on both sides", SEM, "SELECT order_id FROM <<O>> AS o JOIN <<E>> AS e ON o.order_id = e.order_id")
case("join_on_type_mismatch_error", "join", "ON compares INT64 with STRING", SEM, "SELECT o.order_id FROM <<O>> AS o JOIN <<C>> AS c ON o.customer_id = c.country")
case("join_missing_condition_error", "join", "INNER JOIN without ON / USING", SYN, "SELECT o.order_id FROM <<O>> AS o INNER JOIN <<C>> AS c", note="expected to be reported as a syntax error")
case("join_using_unknown_column_error", "join", "USING column missing on one side", SEM, "SELECT 1 AS x FROM <<O>> JOIN <<C>> USING (order_id)")

# ---------------- GROUP BY / aggregates
case("group_count_sum", "aggregate", "GROUP BY with COUNT(*) and SUM", A, "SELECT customer_id, COUNT(*) AS n, SUM(amount_cents) AS total FROM <<O>> GROUP BY customer_id", [["customer_id", I64], ["n", I64], ["total", I64]], note="NULL customer_id forms its own group", run=True)
case("group_count_distinct", "aggregate", "COUNT(DISTINCT ...)", A, "SELECT COUNT(DISTINCT customer_id) AS n FROM <<O>>", [["n", I64]], note="NULL is not counted: 1", run=True)
case("group_having", "aggregate", "HAVING", A, "SELECT customer_id, SUM(amount_cents) AS total FROM <<O>> GROUP BY customer_id HAVING SUM(amount_cents) > 100", [["customer_id", I64], ["total", I64]])
case("group_by_ordinal", "aggregate", "GROUP BY ordinal", A, "SELECT DATE(ordered_at) AS d, COUNT(*) AS n FROM <<O>> GROUP BY 1", [["d", D], ["n", I64]])
case("group_by_alias", "aggregate", "GROUP BY a SELECT alias", A, "SELECT DATE(ordered_at) AS d, COUNT(*) AS n FROM <<O>> GROUP BY d", [["d", D], ["n", I64]])
case("group_by_all", "aggregate", "GROUP BY ALL", A, "SELECT customer_id, is_cancelled, COUNT(*) AS n FROM <<O>> GROUP BY ALL", [["customer_id", I64], ["is_cancelled", B], ["n", I64]])
case("group_by_rollup", "aggregate", "GROUP BY ROLLUP", A, "SELECT customer_id, SUM(amount_cents) AS total FROM <<O>> GROUP BY ROLLUP (customer_id)", [["customer_id", I64], ["total", I64]])
case("group_sum_numeric_avg", "aggregate", "result types of SUM / AVG per input type", A, "SELECT SUM(unit_price) AS a, AVG(unit_price) AS b, AVG(quantity) AS c, SUM(quantity) AS d, MAX(unit_price) AS e FROM <<I>>", [["a", N], ["b", N], ["c", F], ["d", I64], ["e", N]])
case("group_misc_aggregates", "aggregate", "ARRAY_AGG / STRING_AGG / COUNTIF / ANY_VALUE / LOGICAL_OR", A, "SELECT ARRAY_AGG(order_id IGNORE NULLS ORDER BY order_id LIMIT 2) AS ids, STRING_AGG(CAST(order_id AS STRING), ',') AS s, COUNTIF(is_cancelled) AS c, ANY_VALUE(customer_id) AS v, LOGICAL_OR(is_cancelled) AS l, APPROX_COUNT_DISTINCT(customer_id) AS ad FROM <<O>>",
     [["ids", "ARRAY<INT64>"], ["s", S], ["c", I64], ["v", I64], ["l", B], ["ad", I64]])
case("group_non_grouped_column_error", "aggregate", "a column that is neither grouped nor aggregated", SEM, "SELECT customer_id, order_id, COUNT(*) AS n FROM <<O>> GROUP BY customer_id")
case("group_aggregate_in_where_error", "aggregate", "aggregate function in WHERE", SEM, "SELECT customer_id FROM <<O>> WHERE SUM(amount_cents) > 0 GROUP BY customer_id")
case("group_nested_aggregate_error", "aggregate", "aggregate of an aggregate", SEM, "SELECT SUM(COUNT(*)) AS x FROM <<O>>")
case("group_sum_string_error", "aggregate", "SUM over STRING", SEM, "SELECT SUM(country) AS x FROM <<C>>")
case("group_mixed_without_group_by_error", "aggregate", "aggregate and plain column without GROUP BY", SEM, "SELECT customer_id, COUNT(*) AS n FROM <<O>>")

# ---------------- CTE
case("cte_simple", "cte", "WITH", A, "WITH v AS (SELECT order_id, amount_cents FROM <<O>> WHERE NOT is_cancelled) SELECT order_id FROM v WHERE amount_cents > 0", [["order_id", I64]])
case("cte_chained", "cte", "a CTE that reads an earlier CTE", A, "WITH a AS (SELECT customer_id, amount_cents FROM <<O>>), b AS (SELECT customer_id, SUM(amount_cents) AS total FROM a GROUP BY customer_id) SELECT b.customer_id, b.total, c.country FROM b JOIN <<C>> AS c USING (customer_id)", [["customer_id", I64], ["total", I64], ["country", S]])
case("cte_shadows_table_name", "cte", "a CTE named like a table: the unqualified name is the CTE", A, "WITH orders AS (SELECT 'x' AS order_id) SELECT order_id FROM orders", [["order_id", S]])
case("cte_inner_shadows_outer", "cte", "an inner WITH shadows an outer CTE of the same name", A, "WITH t AS (SELECT 1 AS a), u AS (WITH t AS (SELECT 'x' AS a) SELECT a FROM t) SELECT t.a AS a1, u.a AS a2 FROM t CROSS JOIN u", [["a1", I64], ["a2", S]], run=True)
case("cte_recursive", "cte", "WITH RECURSIVE", A, "WITH RECURSIVE n AS (SELECT 1 AS i UNION ALL SELECT i + 1 FROM n WHERE i < 3) SELECT i FROM n", [["i", I64]])
case("cte_forward_reference_error", "cte", "a non-recursive CTE cannot read a later one", SEM, "WITH a AS (SELECT x FROM b), b AS (SELECT 1 AS x) SELECT x FROM a")
case("cte_duplicate_name_error", "cte", "two CTEs with the same name", SEM, "WITH a AS (SELECT 1 AS x), a AS (SELECT 2 AS x) SELECT x FROM a")

# ---------------- subqueries
case("subquery_scalar", "subquery", "scalar subquery", A, "SELECT order_id, (SELECT MAX(amount_cents) FROM <<O>>) AS mx FROM <<O>>", [["order_id", I64], ["mx", I64]])
case("subquery_in", "subquery", "IN (subquery)", A, "SELECT event_id FROM <<E>> WHERE order_id IN (SELECT order_id FROM <<VO>>)", [["event_id", I64]])
case("subquery_exists_correlated", "subquery", "correlated EXISTS", A, "SELECT c.customer_id FROM <<C>> AS c WHERE EXISTS (SELECT 1 FROM <<O>> AS o WHERE o.customer_id = c.customer_id)", [["customer_id", I64]])
case("subquery_correlated_scalar", "subquery", "correlated scalar subquery", A, "SELECT c.customer_id, (SELECT COUNT(*) FROM <<O>> AS o WHERE o.customer_id = c.customer_id) AS n FROM <<C>> AS c", [["customer_id", I64], ["n", I64]])
case("subquery_array", "subquery", "ARRAY subquery", A, "SELECT c.customer_id, ARRAY(SELECT o.order_id FROM <<O>> AS o WHERE o.customer_id = c.customer_id ORDER BY o.order_id) AS ids FROM <<C>> AS c", [["customer_id", I64], ["ids", "ARRAY<INT64>"]])
case("subquery_derived_table", "subquery", "subquery in FROM", A, "SELECT t.n FROM (SELECT COUNT(*) AS n FROM <<O>>) AS t", [["n", I64]])
case("subquery_scalar_two_columns_error", "subquery", "a scalar subquery with two columns", SEM, "SELECT (SELECT order_id, customer_id FROM <<O>>) AS x")
case("subquery_in_type_mismatch_error", "subquery", "IN subquery of another type", SEM, "SELECT order_id FROM <<O>> WHERE order_id IN (SELECT country FROM <<C>>)")
case("subquery_correlated_inner_shadows", "subquery", "an inner column hides the outer one of the same name", A, "SELECT o.order_id FROM <<O>> AS o WHERE EXISTS (SELECT 1 FROM <<E>> WHERE order_id = o.order_id)", [["order_id", I64]])

# ---------------- window functions
case("window_row_number", "window", "ROW_NUMBER", A, "SELECT order_id, ROW_NUMBER() OVER (PARTITION BY customer_id ORDER BY ordered_at DESC) AS rn FROM <<O>>", [["order_id", I64], ["rn", I64]])
case("window_sum_frame", "window", "SUM OVER with a frame; LAG", A, "SELECT order_id, SUM(amount_cents) OVER (PARTITION BY customer_id ORDER BY ordered_at ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW) AS running, LAG(amount_cents) OVER (PARTITION BY customer_id ORDER BY ordered_at) AS prev FROM <<O>>", [["order_id", I64], ["running", I64], ["prev", I64]])
case("window_named", "window", "named WINDOW", A, "SELECT order_id, RANK() OVER w AS r, SUM(amount_cents) OVER w AS s FROM <<O>> WINDOW w AS (PARTITION BY customer_id ORDER BY amount_cents)", [["order_id", I64], ["r", I64], ["s", I64]])
case("window_qualify", "window", "QUALIFY", A, "SELECT order_id, customer_id FROM <<O>> WHERE TRUE QUALIFY ROW_NUMBER() OVER (PARTITION BY customer_id ORDER BY updated_at DESC) = 1", [["order_id", I64], ["customer_id", I64]])
case("window_in_where_error", "window", "analytic function in WHERE", SEM, "SELECT order_id FROM <<O>> WHERE ROW_NUMBER() OVER (ORDER BY order_id) = 1")
case("window_unknown_named_error", "window", "OVER an undefined window name", SEM, "SELECT SUM(amount_cents) OVER w AS s FROM <<O>>")

# ---------------- INSERT / UPDATE / DELETE
case("insert_values", "insert", "INSERT ... VALUES", A, "INSERT INTO <<OS>> (order_id) VALUES (1), (2)")
case("insert_select", "insert", "INSERT ... SELECT", A, "INSERT INTO <<SE>> (event_id, order_id, occurred_at) SELECT event_id, order_id, occurred_at FROM <<E>> WHERE event_type = 'shipped'")
case("insert_without_column_list", "insert", "INSERT without column list", A, "INSERT INTO <<OS>> SELECT order_id FROM <<O>>")
case("insert_literal_coercion", "insert", "STRING literal into a DATE column", A, "INSERT INTO <<DR>> (order_date, revenue_cents, order_count) VALUES ('2026-01-01', 1, 1)")
case("insert_int_into_numeric", "insert", "INT64 expression into a NUMERIC column (implicit coercion)", A, "INSERT INTO <<I>> (order_id, product_id, quantity, unit_price) SELECT order_id, 1, 1, amount_cents FROM <<O>>")
case("insert_column_count_error", "insert", "more values than columns", SEM, "INSERT INTO <<OS>> (order_id) VALUES (1, 2)")
case("insert_type_mismatch_error", "insert", "STRING into an INT64 column", SEM, "INSERT INTO <<OS>> (order_id) VALUES ('a')")
case("insert_float_into_int_error", "insert", "FLOAT64 column expression into an INT64 column (no narrowing)", SEM, "INSERT INTO <<OS>> (order_id) SELECT weight_kg FROM <<P>>")
case("insert_unknown_column_error", "insert", "unknown target column", SEM, "INSERT INTO <<OS>> (nope) VALUES (1)")
case("insert_unknown_table_error", "insert", "unknown target table", SEM, "INSERT INTO `flowtract-fixture.mart.no_such_table` (order_id) VALUES (1)")
case("update_where", "dml", "UPDATE", A, "UPDATE <<OC>> SET amount_cents = 0, is_cancelled = TRUE WHERE order_id = 1")
case("delete_where", "dml", "DELETE", A, "DELETE FROM <<OC>> WHERE is_cancelled")
case("delete_without_where_error", "dml", "DELETE without WHERE is rejected by BigQuery", SYN, "DELETE FROM <<OC>>", note="GoogleSQL for BigQuery requires WHERE; the kind of error is as BigQuery reports it")

# ---------------- MERGE
MSRC = "(SELECT order_id, customer_id, amount_cents, is_cancelled, updated_at FROM <<O>>)"
case("merge_key_equality", "merge", "MERGE by key equality, update and insert (the form Dataform writes)", A,
     "MERGE <<OC>> T USING " + MSRC + " S ON T.order_id = S.order_id WHEN MATCHED THEN UPDATE SET `order_id` = S.order_id, `customer_id` = S.customer_id, `amount_cents` = S.amount_cents, `is_cancelled` = S.is_cancelled, `updated_at` = S.updated_at WHEN NOT MATCHED THEN INSERT (`order_id`, `customer_id`, `amount_cents`, `is_cancelled`, `updated_at`) VALUES (`order_id`, `customer_id`, `amount_cents`, `is_cancelled`, `updated_at`)")
case("merge_dbt_form", "merge", "MERGE as dbt-bigquery writes it (aliases DBT_INTERNAL_DEST / DBT_INTERNAL_SOURCE)", A,
     "merge into <<OC>> as DBT_INTERNAL_DEST using " + MSRC + " as DBT_INTERNAL_SOURCE on ((DBT_INTERNAL_SOURCE.order_id = DBT_INTERNAL_DEST.order_id)) when matched then update set `order_id` = DBT_INTERNAL_SOURCE.`order_id`, `amount_cents` = DBT_INTERNAL_SOURCE.`amount_cents` when not matched then insert (`order_id`, `customer_id`, `amount_cents`, `is_cancelled`, `updated_at`) values (`order_id`, `customer_id`, `amount_cents`, `is_cancelled`, `updated_at`)")
case("merge_on_false", "merge", "MERGE ... ON FALSE (dbt insert_overwrite form): delete by predicate and insert", A,
     "merge into <<SE>> as DBT_INTERNAL_DEST using (SELECT event_id, order_id, occurred_at FROM <<E>>) as DBT_INTERNAL_SOURCE on FALSE when not matched by source and DATE(DBT_INTERNAL_DEST.occurred_at) in (DATE '2026-01-01', DATE '2026-01-02') then delete when not matched then insert (`event_id`, `order_id`, `occurred_at`) values (`event_id`, `order_id`, `occurred_at`)")
case("merge_not_matched_by_source", "merge", "WHEN NOT MATCHED BY SOURCE THEN DELETE; conditions on WHEN", A,
     "MERGE INTO <<OC>> AS T USING <<O>> AS S ON T.order_id = S.order_id WHEN MATCHED AND S.is_cancelled THEN DELETE WHEN MATCHED THEN UPDATE SET amount_cents = S.amount_cents WHEN NOT MATCHED BY TARGET THEN INSERT (order_id, customer_id, amount_cents, is_cancelled, updated_at) VALUES (S.order_id, S.customer_id, S.amount_cents, S.is_cancelled, S.updated_at) WHEN NOT MATCHED BY SOURCE THEN DELETE")
case("merge_insert_row", "merge", "INSERT ROW", A, "MERGE INTO <<OS>> AS T USING (SELECT order_id FROM <<O>>) AS S ON T.order_id = S.order_id WHEN NOT MATCHED THEN INSERT ROW")
case("merge_update_type_error", "merge", "UPDATE SET with a STRING for an INT64 column", SEM, "MERGE INTO <<OC>> AS T USING <<C>> AS S ON T.customer_id = S.customer_id WHEN MATCHED THEN UPDATE SET amount_cents = S.country")
case("merge_unknown_source_column_error", "merge", "INSERT VALUES names a column the source does not have", SEM, "MERGE INTO <<OS>> AS T USING (SELECT customer_id FROM <<C>>) AS S ON T.order_id = S.customer_id WHEN NOT MATCHED THEN INSERT (order_id) VALUES (S.order_id)")
case("merge_on_not_bool_error", "merge", "ON expression is not BOOL", SEM, "MERGE INTO <<OS>> AS T USING (SELECT order_id FROM <<O>>) AS S ON T.order_id WHEN NOT MATCHED THEN INSERT ROW")

# ---------------- BigQuery-specific syntax
case("bq_backtick_per_part", "bigquery", "each path part quoted separately (as dbt writes)", A, "SELECT order_id FROM `flowtract-fixture`.`raw`.`orders`", [["order_id", I64]])
case("bq_dash_project_unquoted", "bigquery", "unquoted project id with a dash", A, "SELECT order_id FROM flowtract-fixture.raw.orders", [["order_id", I64]])
case("bq_unnest_struct_field", "bigquery", "UNNEST with correlated comma join, WITH OFFSET, STRUCT field access", A, "SELECT p.product_id, tag, off, p.dims.w AS w FROM <<P>> AS p, UNNEST(p.tags) AS tag WITH OFFSET AS off", [["product_id", I64], ["tag", S], ["off", I64], ["w", I64]])
case("bq_array_struct_literals", "bigquery", "ARRAY and STRUCT constructors, element access, element supertype", A, "SELECT [1, 2, 3] AS a, STRUCT(1 AS x, 'a' AS y) AS s, ARRAY<STRING>['a'] AS t, [1, 2.5] AS m, [1, 2, 3][OFFSET(0)] AS first, [1, 2][SAFE_OFFSET(5)] AS missing",
     [["a", "ARRAY<INT64>"], ["s", "STRUCT<x INT64, y STRING>"], ["t", "ARRAY<STRING>"], ["m", "ARRAY<FLOAT64>"], ["first", I64], ["missing", I64]])
case("bq_array_functions", "bigquery", "ARRAY_LENGTH, GENERATE_ARRAY, IN UNNEST", A, "SELECT ARRAY_LENGTH(tags) AS n, GENERATE_ARRAY(1, 3) AS g, 'new' IN UNNEST(tags) AS has_new, ARRAY_TO_STRING(tags, ',') AS joined FROM <<P>>", [["n", I64], ["g", "ARRAY<INT64>"], ["has_new", B], ["joined", S]])
case("bq_select_star_except_replace", "bigquery", "SELECT * EXCEPT (...) REPLACE (...)", A, "SELECT * EXCEPT (is_cancelled, updated_at) REPLACE (amount_cents * 2 AS amount_cents) FROM <<O>>", [["order_id", I64], ["customer_id", I64], ["amount_cents", I64], ["ordered_at", TS]])
case("bq_select_star_except_unknown_error", "bigquery", "EXCEPT names a column that does not exist", SEM, "SELECT * EXCEPT (nope) FROM <<O>>")
case("bq_select_as_struct", "bigquery", "SELECT AS STRUCT in an ARRAY subquery; SELECT AS VALUE", A, "SELECT ARRAY(SELECT AS STRUCT order_id, amount_cents FROM <<O>>) AS items, ARRAY(SELECT AS VALUE STRUCT(order_id AS id) FROM <<O>>) AS ids", [["items", "ARRAY<STRUCT<order_id INT64, amount_cents INT64>>"], ["ids", "ARRAY<STRUCT<id INT64>>"]])
case("bq_pivot", "bigquery", "PIVOT", A, "SELECT * FROM (SELECT order_id, event_type, event_id FROM <<E>>) PIVOT (COUNT(event_id) AS n FOR event_type IN ('shipped', 'paid'))", [["order_id", I64], ["n_shipped", I64], ["n_paid", I64]])
case("bq_unpivot", "bigquery", "UNPIVOT", A, "SELECT * FROM (SELECT order_id, amount_cents, customer_id FROM <<O>>) UNPIVOT (v FOR k IN (amount_cents, customer_id))", [["order_id", I64], ["v", I64], ["k", S]])
case("bq_pipe_syntax", "bigquery", "pipe syntax", A, "FROM <<O>> |> WHERE NOT is_cancelled |> AGGREGATE SUM(amount_cents) AS total GROUP BY customer_id |> ORDER BY total DESC", [["customer_id", I64], ["total", I64]])
case("bq_tablesample", "bigquery", "TABLESAMPLE", A, "SELECT order_id FROM <<O>> TABLESAMPLE SYSTEM (10 PERCENT)", [["order_id", I64]])
case("bq_partitiontime", "bigquery", "_PARTITIONTIME pseudo-column of an ingestion-time partitioned table", A, "SELECT view_id, _PARTITIONTIME AS pt FROM <<PV>> WHERE _PARTITIONTIME >= TIMESTAMP '2026-01-01'", [["view_id", I64], ["pt", TS]])
case("bq_partitiontime_on_plain_table_error", "bigquery", "_PARTITIONTIME on a table without ingestion-time partitioning", SEM, "SELECT _PARTITIONTIME AS pt FROM <<O>>")
case("bq_wildcard_table_suffix", "bigquery", "wildcard table and _TABLE_SUFFIX", A, "SELECT event_id, _TABLE_SUFFIX AS sfx FROM `flowtract-fixture.raw.events_*` WHERE _TABLE_SUFFIX BETWEEN '20260101' AND '20260102'", [["event_id", I64], ["sfx", S]])
case("bq_for_system_time", "bigquery", "FOR SYSTEM_TIME AS OF", A, "SELECT order_id FROM <<O>> FOR SYSTEM_TIME AS OF CURRENT_TIMESTAMP()", [["order_id", I64]])
case("bq_query_parameters", "bigquery", "named query parameters", A, "SELECT order_id FROM <<O>> WHERE customer_id = @cid AND ordered_at >= @since", [["order_id", I64]], params=[{"name": "cid", "type": "INT64", "value": "10"}, {"name": "since", "type": "TIMESTAMP", "value": "2026-01-01 00:00:00+00"}])
case("bq_query_parameter_missing_error", "bigquery", "a parameter that is not supplied", SEM, "SELECT order_id FROM <<O>> WHERE customer_id = @missing", note="also executed: a dry run may not check that every parameter is supplied", run=True)
case("bq_json_functions", "bigquery", "JSON type and functions", A, "SELECT JSON_VALUE(attrs, '$.color') AS s, JSON_QUERY(attrs, '$.a') AS q, attrs.color AS dot, PARSE_JSON('{\"a\": 1}') AS pj, TO_JSON_STRING(dims) AS js, INT64(attrs.n) AS n FROM <<P>>", [["s", S], ["q", "JSON"], ["dot", "JSON"], ["pj", "JSON"], ["js", S], ["n", I64]])
case("bq_safe_prefix", "bigquery", "SAFE. prefix", A, "SELECT SAFE.SUBSTR(name, 0, -1) AS a, SAFE.PARSE_DATE('%Y-%m-%d', name) AS b, SAFE.LOG(-1.0) AS c FROM <<P>>", [["a", S], ["b", D], ["c", F]])
case("bq_date_timestamp_functions", "bigquery", "date and timestamp functions", A, "SELECT DATE(ordered_at) AS d, DATE_TRUNC(DATE(ordered_at), MONTH) AS m, TIMESTAMP_DIFF(updated_at, ordered_at, SECOND) AS secs, EXTRACT(YEAR FROM ordered_at) AS y, DATE_ADD(DATE '2026-01-31', INTERVAL 1 MONTH) AS da, FORMAT_TIMESTAMP('%Y', ordered_at) AS fy, CURRENT_DATE() AS today, TIMESTAMP_SUB(CURRENT_TIMESTAMP(), INTERVAL 2 DAY) AS ts2, DATE(ordered_at, 'Asia/Tokyo') AS dj, TIMESTAMP_TRUNC(ordered_at, DAY) AS tt FROM <<O>>",
     [["d", D], ["m", D], ["secs", I64], ["y", I64], ["da", D], ["fy", S], ["today", D], ["ts2", TS], ["dj", D], ["tt", TS]])
case("bq_string_functions", "bigquery", "string functions", A, "SELECT CONCAT(country, '-', CAST(customer_id AS STRING)) AS a, LOWER(country) AS b, LENGTH(country) AS c, REGEXP_CONTAINS(country, r'^J') AS d, SPLIT(country, ',') AS e, FORMAT('%d', customer_id) AS f, country || '!' AS g, STARTS_WITH(country, 'J') AS h FROM <<C>>",
     [["a", S], ["b", S], ["c", I64], ["d", B], ["e", "ARRAY<STRING>"], ["f", S], ["g", S], ["h", B]])
case("bq_set_operations_mixed", "bigquery", "different set operators in one query without parentheses", A, "SELECT order_id FROM <<O>> EXCEPT DISTINCT SELECT order_id FROM <<E>> UNION DISTINCT SELECT order_id FROM <<VO>>", None, note="not predicted: GoogleSQL may require parentheses when different set operators are mixed; observed")
case("bq_intersect_distinct", "bigquery", "INTERSECT DISTINCT", A, "SELECT order_id FROM <<O>> INTERSECT DISTINCT SELECT order_id FROM <<E>>", [["order_id", I64]])
case("bq_union_without_all_error", "bigquery", "bare UNION (GoogleSQL requires ALL or DISTINCT)", SYN, "SELECT order_id FROM <<O>> UNION SELECT order_id FROM <<E>>")
case("bq_except_without_distinct_error", "bigquery", "bare EXCEPT", SYN, "SELECT order_id FROM <<O>> EXCEPT SELECT order_id FROM <<E>>")
case("bq_script_declare_begin", "bigquery", "scripting: DECLARE, SET, BEGIN ... END, IF, EXECUTE IMMEDIATE", A, "DECLARE watermark TIMESTAMP DEFAULT TIMESTAMP '2026-01-01';\nBEGIN\n  SET watermark = (SELECT MAX(occurred_at) FROM <<E>>);\n  IF watermark IS NOT NULL THEN\n    EXECUTE IMMEDIATE 'SELECT COUNT(*) FROM <<E>> WHERE occurred_at > ?' USING watermark;\n  END IF;\nEND;", note="a script; a dry run of a script gives no result schema")
case("bq_create_table_partition_options", "bigquery", "CREATE TABLE ... PARTITION BY ... CLUSTER BY ... OPTIONS ... AS SELECT", A, "CREATE OR REPLACE TABLE `flowtract-fixture.mart.events_by_day` PARTITION BY DATE(occurred_at) CLUSTER BY order_id OPTIONS (description = 'fictional', require_partition_filter = TRUE) AS SELECT event_id, order_id, occurred_at FROM <<E>>")
case("bq_create_table_columns", "bigquery", "CREATE TABLE with a column list and types", A, "CREATE TABLE IF NOT EXISTS `flowtract-fixture.mart.new_table` (id INT64 NOT NULL, label STRING OPTIONS (description = 'x'), amounts ARRAY<NUMERIC>, info STRUCT<a INT64, b DATE>) PARTITION BY _PARTITIONDATE")
case("bq_create_view", "bigquery", "CREATE OR REPLACE VIEW", A, "CREATE OR REPLACE VIEW `flowtract-fixture.staging.v_orders` AS SELECT order_id FROM <<O>>")
case("bq_create_table_as_select_type_error", "bigquery", "CREATE TABLE with declared column types that the query does not match", SEM, "CREATE OR REPLACE TABLE `flowtract-fixture.mart.typed` (order_id STRING) AS SELECT order_id FROM <<O>>")

# ---------------- UDF
case("udf_persistent_call", "udf", "call of a persistent SQL UDF", A, "SELECT order_id, `flowtract-fixture.lib.cents_to_units`(amount_cents) AS units FROM <<O>>", [["order_id", I64], ["units", N]])
case("udf_persistent_wrong_type_error", "udf", "persistent UDF called with a STRING", SEM, "SELECT `flowtract-fixture.lib.cents_to_units`('a') AS units")
case("udf_persistent_unknown_error", "udf", "unknown persistent function", SEM, "SELECT `flowtract-fixture.lib.no_such_fn`(1) AS x")
case("udf_temp_sql", "udf", "CREATE TEMP FUNCTION (SQL) and its use", A, "CREATE TEMP FUNCTION add_one(x INT64) RETURNS INT64 AS (x + 1);\nSELECT add_one(amount_cents) AS y FROM <<O>>", [["y", I64]])
case("udf_temp_sql_inferred_return", "udf", "temp SQL UDF without RETURNS: the type is inferred from the body", A, "CREATE TEMP FUNCTION half(x INT64) AS (x / 2);\nSELECT half(amount_cents) AS y FROM <<O>>", [["y", F]])
case("udf_temp_js", "udf", "JavaScript UDF", A, "CREATE TEMP FUNCTION js_len(s STRING) RETURNS INT64 LANGUAGE js AS r\"\"\"return s === null ? null : s.length;\"\"\";\nSELECT js_len(country) AS n FROM <<C>>", [["n", I64]])
case("udf_temp_any_type", "udf", "templated argument (ANY TYPE)", A, "CREATE TEMP FUNCTION twice(x ANY TYPE) AS (x + x);\nSELECT twice(amount_cents) AS a, twice(1.5) AS b FROM <<O>>", [["a", I64], ["b", F]])

# ---------------- intentional syntax errors
case("syntax_keyword_typo", "syntax_error", "misspelled keyword", SYN, "SELEC order_id FROM <<O>>")
case("syntax_missing_from_item", "syntax_error", "FROM without a table", SYN, "SELECT order_id FROM")
case("syntax_unbalanced_paren", "syntax_error", "unbalanced parenthesis", SYN, "SELECT (amount_cents + 1 FROM <<O>>")
case("syntax_reserved_alias", "syntax_error", "reserved keyword as alias", SYN, "SELECT order_id AS select FROM <<O>>")
case("syntax_unterminated_string", "syntax_error", "unterminated string literal", SYN, "SELECT 'abc AS s")
case("syntax_double_where", "syntax_error", "two WHERE clauses", SYN, "SELECT order_id FROM <<O>> WHERE TRUE WHERE FALSE")
case("syntax_limit_without_count", "syntax_error", "LIMIT without a number", SYN, "SELECT order_id FROM <<O>> LIMIT")
case("syntax_double_equals", "syntax_error", "== is not an operator", SYN, "SELECT order_id FROM <<O>> WHERE order_id == 1")
case("syntax_postgres_cast", "syntax_error", ":: cast of another dialect", SYN, "SELECT amount_cents::STRING AS s FROM <<O>>")
case("syntax_ilike", "syntax_error", "ILIKE of another dialect", SYN, "SELECT customer_id FROM <<C>> WHERE country ILIKE 'j%'")
case("syntax_select_top", "syntax_error", "SELECT TOP of another dialect", SYN, "SELECT TOP 1 order_id FROM <<O>>")
case("syntax_limit_comma", "syntax_error", "LIMIT a, b of another dialect", SYN, "SELECT order_id FROM <<O>> LIMIT 1, 2")
case("syntax_group_by_before_where", "syntax_error", "clauses in the wrong order", SYN, "SELECT customer_id FROM <<O>> GROUP BY customer_id WHERE TRUE")
case("syntax_missing_select_list", "syntax_error", "empty select list", SYN, "SELECT FROM <<O>>")
case("syntax_legacy_bracket_table", "syntax_error", "[bracket] table of legacy SQL", SYN, "SELECT order_id FROM [raw.orders]")
case("syntax_two_statements_no_separator", "syntax_error", "two statements without a semicolon", SYN, "SELECT 1 AS a SELECT 2 AS b")
case("syntax_hash_comment_ok", "syntax_error", "control case: # line comment is valid GoogleSQL and must be accepted", A, "SELECT 1 AS a # trailing comment\n-- another\n/* block */", [["a", I64]])

# ---------------- intentional name / type errors
case("name_unknown_column_error", "semantic_error", "unknown column", SEM, "SELECT no_such_column FROM <<O>>")
case("name_unknown_table_error", "semantic_error", "unknown table in an existing dataset", SEM, "SELECT 1 AS x FROM `flowtract-fixture.raw.no_such_table`")
case("name_unqualified_table_error", "semantic_error", "an unqualified table name without default dataset", SEM, "SELECT order_id FROM orders")
case("name_unknown_table_alias_error", "semantic_error", "unknown table alias as qualifier", SEM, "SELECT x.order_id FROM <<O>> AS o")
case("name_unknown_function_error", "semantic_error", "unknown function", SEM, "SELECT NO_SUCH_FUNCTION(order_id) AS x FROM <<O>>")
case("name_unknown_struct_field_error", "semantic_error", "unknown STRUCT field", SEM, "SELECT dims.z AS z FROM <<P>>")
case("name_order_by_unknown_error", "semantic_error", "ORDER BY an unknown name", SEM, "SELECT order_id FROM <<O>> ORDER BY nope")
case("name_table_name_after_alias_error", "semantic_error", "the table name is not visible once an alias is given", SEM, "SELECT orders.order_id FROM <<O>> AS o")
case("type_wrong_argument_type_error", "semantic_error", "LENGTH of INT64", SEM, "SELECT LENGTH(order_id) AS x FROM <<O>>")
case("type_wrong_argument_count_error", "semantic_error", "SUBSTR without arguments", SEM, "SELECT SUBSTR() AS x")
case("type_not_on_int_error", "semantic_error", "NOT applied to INT64", SEM, "SELECT NOT amount_cents AS x FROM <<O>>")
case("type_bool_arithmetic_error", "semantic_error", "BOOL + INT64", SEM, "SELECT is_cancelled + 1 AS x FROM <<O>>")
case("type_date_add_wrong_type_error", "semantic_error", "DATE_ADD on an INT64 column", SEM, "SELECT DATE_ADD(customer_id, INTERVAL 1 DAY) AS x FROM <<C>>")
case("type_unnest_non_array_error", "semantic_error", "UNNEST of a non-array", SEM, "SELECT x FROM <<C>> AS c, UNNEST(c.country) AS x")
case("type_array_of_mixed_error", "semantic_error", "ARRAY literal with INT64 and STRING", SEM, "SELECT [1, 'a'] AS x")
case("type_compare_struct_lt_error", "semantic_error", "< on STRUCT values", SEM, "SELECT dims < dims AS x FROM <<P>>")
case("type_group_by_array_error", "semantic_error", "GROUP BY an ARRAY column", SEM, "SELECT tags, COUNT(*) AS n FROM <<P>> GROUP BY tags", run=True)
case("type_in_list_mismatch_error", "semantic_error", "IN list of another type", SEM, "SELECT order_id FROM <<O>> WHERE order_id IN ('a', 'b')")
case("type_between_mismatch_error", "semantic_error", "BETWEEN with STRING bounds on INT64", SEM, "SELECT order_id FROM <<O>> WHERE order_id BETWEEN 'a' AND 'z'")
case("type_having_non_bool_error", "semantic_error", "HAVING with an INT64 expression", SEM, "SELECT customer_id FROM <<O>> GROUP BY customer_id HAVING COUNT(*)")
case("type_limit_non_integer_error", "semantic_error", "LIMIT with a STRING", SEM, "SELECT order_id FROM <<O>> LIMIT 'a'", note="may be reported as a syntax error")
