#!/usr/bin/env python3
"""Write the second probe corpus: expressions around a STRING literal with a NAMED time zone that the analyzer
folds while analysing (a build without a time zone database cannot convert it), in the layout of the shared
corpus.  usage: build_probes_tz.py <probes-tz dir>
Every name is fictional. The cases have no expectation: they exist to compare builds of the analyzer."""
import json, os, sys

Z = "'2026-01-01 00:00:00 Asia/Tokyo'"
SC = "SAFE_CAST(%s AS TIMESTAMP)" % Z
O = "`flowtract-fixture.raw.orders`"
C = "`flowtract-fixture.raw.customers`"
P = [
 # --- nested folds around the SAFE_CAST: does the difference leave the TIMESTAMP type?
 ("nest_cast_string", "SELECT CAST(%s AS STRING) AS v" % SC),
 ("nest_cast_date", "SELECT CAST(%s AS DATE) AS v" % SC),
 ("nest_cast_datetime", "SELECT CAST(%s AS DATETIME) AS v" % SC),
 ("nest_cast_time", "SELECT CAST(%s AS TIME) AS v" % SC),
 ("nest_safe_cast_string", "SELECT SAFE_CAST(%s AS STRING) AS v" % SC),
 ("nest_cast_date_string", "SELECT CAST(CAST(%s AS DATE) AS STRING) AS v" % SC),
 ("nest_cast_string_bytes", "SELECT CAST(CAST(%s AS STRING) AS BYTES) AS v" % SC),
 ("nest_cast_string_date_safe", "SELECT SAFE_CAST(CAST(CAST(%s AS DATE) AS STRING) AS DATE) AS v" % SC),
 ("nest_plain_cast_string", "SELECT CAST(CAST(%s AS TIMESTAMP) AS STRING) AS v" % Z),
 ("nest_plain_cast_date", "SELECT CAST(CAST(%s AS TIMESTAMP) AS DATE) AS v" % Z),
 ("nest_safe_outer_plain_inner", "SELECT SAFE_CAST(CAST(%s AS TIMESTAMP) AS STRING) AS v" % Z),
 # --- not folded: functions and operators over the folded literal (the TIMESTAMP literal stays in the tree)
 ("op_is_null", "SELECT %s IS NULL AS v" % SC),
 ("op_coalesce_unix_seconds", "SELECT COALESCE(UNIX_SECONDS(%s), 0) AS v" % SC),
 ("op_if_is_null", "SELECT IF(%s IS NULL, 1, 2) AS v" % SC),
 ("op_case_is_null", "SELECT CASE WHEN %s IS NULL THEN 'a' ELSE 'b' END AS v" % SC),
 ("op_ifnull", "SELECT IFNULL(%s, TIMESTAMP '2000-01-01 00:00:00+00') AS v" % SC),
 ("op_extract_date", "SELECT EXTRACT(DATE FROM %s) AS v" % SC),
 ("op_string_function", "SELECT STRING(%s) AS v" % SC),
 ("op_format_timestamp", "SELECT FORMAT_TIMESTAMP('%%F', %s) AS v" % SC),
 # --- SAFE. function calls and parse functions (functions are not evaluated by the analyzer)
 ("fn_safe_timestamp_one_arg", "SELECT SAFE.TIMESTAMP(%s) AS v" % Z),
 ("fn_safe_timestamp_zone_arg", "SELECT SAFE.TIMESTAMP('2026-01-01 00:00:00', 'Asia/Tokyo') AS v"),
 ("fn_safe_parse_timestamp_zone_arg", "SELECT SAFE.PARSE_TIMESTAMP('%F', '2026-01-01', 'Asia/Tokyo') AS v"),
 ("fn_safe_parse_timestamp_zone_in_text", "SELECT SAFE.PARSE_TIMESTAMP('%F %Z', '2026-01-01 Asia/Tokyo') AS v"),
 ("fn_safe_date_zone_arg", "SELECT SAFE.DATE(TIMESTAMP '2026-01-01 00:00:00+00', 'Asia/Tokyo') AS v"),
 ("fn_safe_cast_format", "SELECT SAFE_CAST('2026-01-01 Asia/Tokyo' AS TIMESTAMP FORMAT 'YYYY-MM-DD TZR') AS v"),
 # --- RANGE, ARRAY, STRUCT
 ("range_safe_cast", "SELECT SAFE_CAST('[2026-01-01 00:00:00 Asia/Tokyo, 2026-02-01 00:00:00 Asia/Tokyo)' AS RANGE<TIMESTAMP>) AS v"),
 ("range_cast", "SELECT CAST('[2026-01-01 00:00:00 Asia/Tokyo, 2026-02-01 00:00:00 Asia/Tokyo)' AS RANGE<TIMESTAMP>) AS v"),
 ("range_safe_cast_then_string", "SELECT CAST(SAFE_CAST('[2026-01-01 00:00:00 Asia/Tokyo, 2026-02-01 00:00:00 Asia/Tokyo)' AS RANGE<TIMESTAMP>) AS STRING) AS v"),
 ("array_of_safe_cast", "SELECT [%s] AS v" % SC),
 ("struct_of_safe_cast", "SELECT STRUCT(%s AS t) AS v" % SC),
 ("array_safe_cast_elements", "SELECT SAFE_CAST([%s] AS ARRAY<TIMESTAMP>) AS v" % Z),
 ("array_cast_elements", "SELECT CAST([%s] AS ARRAY<TIMESTAMP>) AS v" % Z),
 ("array_typed_constructor", "SELECT ARRAY<TIMESTAMP>[%s] AS v" % Z),
 ("struct_safe_cast_fields", "SELECT SAFE_CAST(STRUCT(%s AS t) AS STRUCT<t TIMESTAMP>) AS v" % Z),
 ("struct_typed_constructor", "SELECT STRUCT<t TIMESTAMP>(%s) AS v" % Z),
 ("array_safe_cast_then_string", "SELECT CAST(SAFE_CAST([%s] AS ARRAY<TIMESTAMP>) AS ARRAY<STRING>) AS v" % Z),
 # --- positions in statements
 ("pos_where_compare", "SELECT order_id FROM %s WHERE ordered_at > %s" % (O, SC)),
 ("pos_where_is_null", "SELECT order_id FROM %s WHERE %s IS NULL" % (O, SC)),
 ("pos_where_nested_string", "SELECT order_id FROM %s WHERE CAST(%s AS STRING) IS NULL" % (O, SC)),
 ("pos_join_on", "SELECT o.order_id FROM %s AS o JOIN %s AS c ON o.customer_id = c.customer_id AND %s IS NOT NULL" % (O, C, SC)),
 ("pos_insert_values_safe_cast", "INSERT INTO %s (order_id, customer_id, ordered_at) VALUES (1, 2, %s)" % (O, SC)),
 ("pos_insert_values_string", "INSERT INTO %s (order_id, customer_id, ordered_at) VALUES (1, 2, %s)" % (O, Z)),
 ("pos_insert_values_nested_string", "INSERT INTO %s (customer_id, country) VALUES (1, CAST(%s AS STRING))" % (C, SC)),
 ("pos_update_set", "UPDATE %s SET ordered_at = %s WHERE TRUE" % (O, SC)),
 ("pos_merge_condition", "MERGE %s AS t USING %s AS s ON t.customer_id = s.customer_id AND t.ordered_at > %s WHEN MATCHED THEN UPDATE SET order_id = 1" % (O, C, SC)),
 ("pos_merge_condition_nested_string", "MERGE %s AS t USING %s AS s ON t.customer_id = s.customer_id AND s.country = CAST(%s AS STRING) WHEN MATCHED THEN UPDATE SET order_id = 1" % (O, C, SC)),
 ("pos_limit_free_group_by", "SELECT CAST(%s AS DATE) AS d, COUNT(*) AS n FROM %s GROUP BY d" % (SC, O)),
 # --- other target types of a zone-carrying string
 ("other_safe_cast_datetime", "SELECT SAFE_CAST(%s AS DATETIME) AS v" % Z),
 ("other_safe_cast_date", "SELECT SAFE_CAST('2026-01-01 Asia/Tokyo' AS DATE) AS v"),
 ("other_safe_cast_time", "SELECT SAFE_CAST('00:00:00 Asia/Tokyo' AS TIME) AS v"),
 # --- controls: same shapes without a zone name
 ("ctl_offset_nested_string", "SELECT CAST(SAFE_CAST('2026-01-01 00:00:00+09' AS TIMESTAMP) AS STRING) AS v"),
 ("ctl_no_zone_nested_date", "SELECT CAST(SAFE_CAST('2026-01-01 00:00:00' AS TIMESTAMP) AS DATE) AS v"),
 ("ctl_utc_name_nested_string", "SELECT CAST(SAFE_CAST('2026-01-01 00:00:00 UTC' AS TIMESTAMP) AS STRING) AS v"),
 ("ctl_bad_int_nested_string", "SELECT CAST(SAFE_CAST('abc' AS INT64) AS STRING) AS v"),
 ("ctl_bad_timestamp_nested_string", "SELECT CAST(SAFE_CAST('not a timestamp' AS TIMESTAMP) AS STRING) AS v"),
 ("ctl_unknown_zone_nested_string", "SELECT CAST(SAFE_CAST('2026-01-01 00:00:00 Mars/Phobos' AS TIMESTAMP) AS STRING) AS v"),
 ("ctl_default_zone_literal_to_string", "SELECT CAST(TIMESTAMP '2026-01-01 00:00:00' AS STRING) AS v, CAST(TIMESTAMP '2026-01-01 00:00:00' AS DATE) AS d"),
]


def main():
    out = sys.argv[1]
    os.makedirs(os.path.join(out, "cases"), exist_ok=True)
    cases = []
    for i, (name, sql) in enumerate(P, 1):
        f = "cases/t%02d_%s.sql" % (i, name)
        open(os.path.join(out, f), "w", encoding="utf-8", newline="\n").write(sql + "\n")
        cases.append({"id": "t%02d" % i, "file": f, "category": name.split("_")[0], "tests": name, "expected": None})
    json.dump(cases, open(os.path.join(out, "cases.json"), "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    col = lambda n, t: {"name": n, "type": t, "mode": "NULLABLE"}
    schema = {"project": "flowtract-fixture", "tables": [
        {"dataset": "raw", "name": "orders", "kind": "table", "columns": [col("order_id", "INT64"), col("customer_id", "INT64"), col("ordered_at", "TIMESTAMP")]},
        {"dataset": "raw", "name": "customers", "kind": "table", "columns": [col("customer_id", "INT64"), col("country", "STRING")]}], "functions": []}
    json.dump(schema, open(os.path.join(out, "schema.json"), "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print(len(cases), "probe cases")


main()
