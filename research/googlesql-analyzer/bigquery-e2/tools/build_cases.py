#!/usr/bin/env python3
"""Writes the case files of the comparison with BigQuery (cases/analyzer.json, cases/semantics.json, cases/dml.json).

usage: python build_cases.py <research/googlesql-analyzer> <out dir (cases/)>

Everything is fictional: project `flowtract-fixture`, datasets `raw`, `e2`, `out`, `dml`, invented rows.

analyzer.json   group A: the analyzer module against BigQuery (time zones, constant folding, type inference).
                The time zone statements are the ones of own-module/probes-tz2 (all of them) and of
                official-native/probes-tz (the 57 earlier ones); in probes-tz2 the table name `raw.orders` is
                written out as `flowtract-fixture.raw.orders`, because the catalog of the product registers full
                names only. Nothing else is changed.
semantics.json  groups B (three-valued logic, NULL, bags, empty table, run-time errors), N (output columns of
                CREATE TABLE AS SELECT), C (unused columns of unsupported types), E (out of the supported range).
dml.json        group D: MERGE / INSERT / CREATE OR REPLACE TABLE AS, and the premises the docstring of
                formal/Flowtract/Sql/Dml.lean names.
"""
import json
import os
import re
import sys

P = "flowtract-fixture"
MAX = 9223372036854775807
MIN = -9223372036854775808


def T(name, ds="e2"):
    return "`%s.%s.%s`" % (P, ds, name)


def col(name, typ, mode="NULLABLE"):
    return {"name": name, "type": typ, "mode": mode}


def table(ds, name, columns, rows=None):
    return {"table": "%s.%s.%s" % (P, ds, name), "columns": columns, "rows": rows or []}


def sql_cell(text):
    """A cell of a column the value semantics does not cover: the SQL expression that makes it."""
    return {"sql": text}


def write(path, obj):
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        json.dump(obj, f, indent=1, ensure_ascii=False)
        f.write("\n")
    print("%s: %d cases" % (os.path.basename(path), len(obj["cases"])))


# ---------------------------------------------------------------------------------------------- group A

FOLD = [
    # (id, what, sql) -- constant folding and type inference without a table
    ("f01", "INT64 + FLOAT64 literal", "SELECT 1 + 1.5"),
    ("f02", "INT64 + NUMERIC literal", "SELECT 1 + NUMERIC '1.5'"),
    ("f03", "FLOAT64 + NUMERIC literal", "SELECT 1.5 + NUMERIC '1'"),
    ("f04", "literal cast STRING to INT64", "SELECT CAST('12' AS INT64)"),
    ("f05", "literal cast STRING with blank to INT64", "SELECT CAST(' 12' AS INT64)"),
    ("f06", "literal cast FLOAT64 to INT64 (rounding)", "SELECT CAST(1.5 AS INT64)"),
    ("f07", "literal cast FLOAT64 to INT64 (half away from zero)", "SELECT CAST(2.5 AS INT64)"),
    ("f08", "literal cast negative FLOAT64 to INT64", "SELECT CAST(-2.5 AS INT64)"),
    ("f09", "literal cast of a non-number", "SELECT CAST('abc' AS INT64)"),
    ("f10", "SAFE_CAST of a non-number", "SELECT SAFE_CAST('abc' AS INT64)"),
    ("f11", "literal cast BOOL to INT64", "SELECT CAST(TRUE AS INT64)"),
    ("f12", "literal cast INT64 to BOOL", "SELECT CAST(2 AS BOOL)"),
    ("f13", "literal cast STRING to BOOL", "SELECT CAST('true' AS BOOL)"),
    ("f14", "literal cast STRING to BOOL (not a BOOL text)", "SELECT CAST('yes' AS BOOL)"),
    ("f15", "INT64 overflow of constants", "SELECT 9223372036854775807 + 1"),
    ("f16", "integer literal above INT64", "SELECT 9223372036854775808"),
    ("f17", "least INT64 as a literal", "SELECT -9223372036854775808"),
    ("f18", "literal cast INT64 to FLOAT64", "SELECT CAST(9223372036854775807 AS FLOAT64)"),
    ("f19", "literal cast to DATE, day that does not exist", "SELECT CAST('2026-02-30' AS DATE)"),
    ("f20", "SAFE_CAST to DATE, day that does not exist", "SELECT SAFE_CAST('2026-02-30' AS DATE)"),
    ("f21", "literal cast to DATE without leading zeros", "SELECT CAST('2026-2-3' AS DATE)"),
    ("f22", "DATE compared with a STRING literal", "SELECT DATE '2026-01-01' < '2026-02-01'"),
    ("f23", "STRING literal compared with a DATE", "SELECT '2026-01-01' < DATE '2026-02-01'"),
    ("f24", "TIMESTAMP compared with a STRING literal with a named zone",
     "SELECT TIMESTAMP '2026-01-01 00:00:00+00' = '2026-01-01 09:00:00 Asia/Tokyo'"),
    ("f25", "INT64 = FLOAT64 literal", "SELECT 1 = 1.0"),
    ("f26", "INT64 < FLOAT64 literal", "SELECT 1 < 1.5"),
    ("f27", "INT64 = NUMERIC literal", "SELECT 1 = NUMERIC '1'"),
    ("f28", "STRING = INT64 literal", "SELECT '1' = 1"),
    ("f29", "corpus case 051: STRING + INT64", "SELECT 'abc' + 1"),
    ("f30", "BOOL = INT64 literal", "SELECT TRUE = 1"),
    ("f31", "BOOL + INT64 literal", "SELECT TRUE + 1"),
    ("f32", "INT64 + NULL", "SELECT 1 + NULL"),
    ("f33", "bare NULL", "SELECT NULL"),
    ("f34", "IF with INT64 and FLOAT64", "SELECT IF(TRUE, 1, 2.5)"),
    ("f35", "COALESCE with INT64 and FLOAT64", "SELECT COALESCE(1, 2.0)"),
    ("f36", "array of INT64 and FLOAT64", "SELECT [1, 2.0]"),
    ("f37", "IN with INT64 and FLOAT64", "SELECT 1 IN (1.0, 2)"),
    ("f38", "CASE with INT64 and NUMERIC", "SELECT CASE WHEN TRUE THEN 1 ELSE NUMERIC '2' END"),
    ("f39", "literal cast INT64 to NUMERIC", "SELECT CAST(1 AS NUMERIC)"),
    ("f40", "literal cast STRING to FLOAT64", "SELECT CAST('1.5' AS FLOAT64)"),
    ("f41", "literal cast INT64 to STRING", "SELECT CAST(1 AS STRING)"),
    ("f42", "literal cast FLOAT64 to STRING", "SELECT CAST(1.0 AS STRING)"),
    ("f43", "literal cast BOOL to STRING", "SELECT CAST(TRUE AS STRING)"),
    ("f44", "literal cast DATE to STRING", "SELECT CAST(DATE '2026-01-01' AS STRING)"),
    ("f45", "hexadecimal literal", "SELECT 0x10"),
    ("f46", "exponent literal", "SELECT 1e3"),
    ("f47", "literal cast out of the INT64 range", "SELECT CAST(1e30 AS INT64)"),
    ("f48", "literal cast of a text above INT64", "SELECT CAST('9223372036854775808' AS INT64)"),
    ("f49", "SAFE_CAST of a text above INT64", "SELECT SAFE_CAST('9223372036854775808' AS INT64)"),
    ("f50", "division of INT64 literals", "SELECT 1 / 2"),
    ("f51", "division by zero of literals", "SELECT 5 / 0"),
    ("f52", "DIV of literals", "SELECT DIV(7, 2)"),
    ("f53", "NULL = NULL", "SELECT NULL = NULL"),
    ("f54", "typed NULL compared", "SELECT CAST(NULL AS INT64) = 1"),
    ("f55", "literal cast STRING to TIMESTAMP without zone", "SELECT CAST('2026-01-01 12:00:00' AS TIMESTAMP)"),
    ("f56", "literal cast STRING to DATETIME", "SELECT CAST('2026-01-01 12:00:00' AS DATETIME)"),
    ("f57", "ABS of the least INT64 as constants", "SELECT ABS(-9223372036854775808)"),
    ("f58", "negation of the least INT64", "SELECT -(-9223372036854775808)"),
    ("f59", "zone name localtime in July", "SELECT TIMESTAMP '2026-07-01 00:00:00 localtime'"),
    ("f60", "America/Los_Angeles in July", "SELECT TIMESTAMP '2026-07-01 00:00:00 America/Los_Angeles'"),
    ("f61", "America/Los_Angeles in January", "SELECT TIMESTAMP '2026-01-01 00:00:00 America/Los_Angeles'"),
]

TYPED = [
    # (id, what, select list and rest, over the table e2.typed) -- implicit coercion against columns
    ("g01", "INT64 column = FLOAT64 literal", "SELECT i = 1.0 AS r FROM {t}"),
    ("g02", "INT64 column + FLOAT64 literal", "SELECT i + 1.5 AS r FROM {t}"),
    ("g03", "INT64 column + NUMERIC column", "SELECT i + n AS r FROM {t}"),
    ("g04", "INT64 column + FLOAT64 column", "SELECT i + f AS r FROM {t}"),
    ("g05", "NUMERIC column + FLOAT64 column", "SELECT n + f AS r FROM {t}"),
    ("g06", "INT64 column = STRING literal", "SELECT i = '1' AS r FROM {t}"),
    ("g07", "DATE column = STRING literal", "SELECT d = '2026-01-01' AS r FROM {t}"),
    ("g08", "TIMESTAMP column < STRING literal", "SELECT ts < '2026-01-01' AS r FROM {t}"),
    ("g09", "TIMESTAMP column < STRING literal with a named zone",
     "SELECT ts < '2026-01-01 00:00:00 Asia/Tokyo' AS r FROM {t}"),
    ("g10", "DATE column < TIMESTAMP column", "SELECT d < ts AS r FROM {t}"),
    ("g11", "BOOL column = INT64 literal", "SELECT b = 1 AS r FROM {t}"),
    ("g12", "INT64 column = BOOL literal", "SELECT i = TRUE AS r FROM {t}"),
    ("g13", "STRING column = INT64 literal", "SELECT s = 1 AS r FROM {t}"),
    ("g14", "STRING column < STRING literal", "SELECT s < 'a' AS r FROM {t}"),
    ("g15", "INT64 column < literal above INT64", "SELECT i < 9223372036854775808 AS r FROM {t}"),
    ("g16", "COALESCE of INT64 column and FLOAT64 literal", "SELECT COALESCE(i, 1.5) AS r FROM {t}"),
    ("g17", "IF with INT64 and NUMERIC columns", "SELECT IF(b, i, n) AS r FROM {t}"),
    ("g18", "INT64 column = NUMERIC column", "SELECT i = n AS r FROM {t}"),
    ("g19", "FLOAT64 column = NUMERIC column", "SELECT f = n AS r FROM {t}"),
    ("g20", "INT64 column IN INT64 and FLOAT64 literals", "SELECT i IN (1, 2.5) AS r FROM {t}"),
    ("g21", "INT64 column + STRING literal", "SELECT i + '1' AS r FROM {t}"),
    ("g22", "DATE column < STRING literal that is no date", "SELECT d < '2026-13-01' AS r FROM {t}"),
    ("g23", "TIMESTAMP column = STRING literal that is no timestamp", "SELECT ts = 'garbage' AS r FROM {t}"),
    ("g24", "TIMESTAMP column = STRING literal with an unknown zone",
     "SELECT ts = '2026-01-01 00:00:00 Asia/Tokio' AS r FROM {t}"),
    ("g25", "SAFE_CAST of a STRING column", "SELECT SAFE_CAST(s AS INT64) AS r FROM {t}"),
    ("g26", "INT64 column = INT64 literal", "SELECT i = 1 AS r FROM {t}"),
    ("g27", "INT64 column + INT64 literal", "SELECT i + 1 AS r FROM {t}"),
    ("g28", "DATE column = DATE of a TIMESTAMP literal", "SELECT d = DATE(TIMESTAMP '2026-01-01 00:00:00+00') AS r FROM {t}"),
    ("g29", "DATETIME literal against a TIMESTAMP column", "SELECT ts < DATETIME '2026-01-01 00:00:00' AS r FROM {t}"),
    ("g30", "FLOAT64 column = INT64 literal", "SELECT f = 1 AS r FROM {t}"),
]

# zone names the module refuses although a native build may resolve them from the machine, in more shapes
ZONE_NAMES = ["localtime", "libc:localtime", "libc:UTC", "posix/Asia/Tokyo", "right/Asia/Tokyo", "/etc/localtime",
              "file:/etc/localtime", "file:Asia/Tokyo", "posixrules", "Asia/../Asia/Tokyo", "Asia/Tokyo",
              "Asia/Tokio"]
ZONE_SHAPES = [
    ("fn", "SELECT TIMESTAMP('2026-01-01 00:00:00', '%s')"),
    ("str", "SELECT STRING(TIMESTAMP '2026-01-01 00:00:00+00', '%s')"),
    ("date", "SELECT DATE(TIMESTAMP '2026-01-01 00:00:00+00', '%s')"),
    ("safefn", "SELECT SAFE.TIMESTAMP('2026-01-01 00:00:00', '%s')"),
    ("nestdate", "SELECT CAST(SAFE_CAST('2026-01-01 00:00:00 %s' AS TIMESTAMP) AS DATE)"),
    ("isnull", "SELECT SAFE_CAST('2026-01-01 00:00:00 %s' AS TIMESTAMP) IS NULL"),
]


def needs_table(sql):
    return P in sql


def nondeterministic(sql):
    return "CURRENT_" in sql.upper()


def analyzer_cases(research):
    tables = [
        table("raw", "orders", [col("order_id", "INT64"), col("customer_id", "INT64"), col("ordered_at", "TIMESTAMP")]),
        table("raw", "customers", [col("customer_id", "INT64"), col("country", "STRING")]),
        table("e2", "typed", [col("i", "INT64"), col("f", "FLOAT64"), col("n", "NUMERIC"), col("s", "STRING"),
                              col("d", "DATE"), col("ts", "TIMESTAMP"), col("b", "BOOL")]),
    ]
    cases = []

    def add(cid, group, what, sql, **extra):
        mode = "dry" if needs_table(sql) else "execute"
        c = {"id": cid, "group": group, "what": what, "sql": sql, "bigquery": mode,
             "compare_value": mode == "execute" and not nondeterministic(sql)}
        c.update(extra)
        cases.append(c)

    tz2 = json.load(open(os.path.join(research, "own-module", "probes-tz2", "cases.json"), encoding="utf-8"))
    for c in tz2:
        sql = re.sub(r"(?<![.`\w])raw\.orders\b", "`%s.raw.orders`" % P, c["sql"])
        add("A_" + c["id"], "tz2:" + c["category"], c["moment"] or c["id"], sql, shape=c["shape"])
    tz1_dir = os.path.join(research, "official-native", "probes-tz")
    for c in json.load(open(os.path.join(tz1_dir, "cases.json"), encoding="utf-8")):
        sql = open(os.path.join(tz1_dir, c["file"]), encoding="utf-8").read().strip()
        add("A_" + os.path.splitext(os.path.basename(c["file"]))[0], "tz1:" + c["category"], c["tests"], sql, shape="tz1")
    n = 0
    for zone in ZONE_NAMES:
        for sid, shape in ZONE_SHAPES:
            n += 1
            add("A_n%03d_%s" % (n, sid), "zone-name", zone, shape % zone, shape=sid)
    for cid, what, sql in FOLD:
        add("A_" + cid, "folding", what, sql, shape="fold")
    for cid, what, sql in TYPED:
        add("A_" + cid, "coercion", what, sql.format(t=T("typed")), shape="typed")
    return {
        "comment": "Group A. Generated by tools/build_cases.py; fictional names. statement_kinds: the product "
                   "asks for query statements only; the three DML kinds are added for the probes that are DML.",
        "statement_kinds": ["RESOLVED_QUERY_STMT", "RESOLVED_INSERT_STMT", "RESOLVED_UPDATE_STMT", "RESOLVED_MERGE_STMT"],
        "tables": tables,
        "cases": cases,
    }


# ------------------------------------------------------------------------------------- groups B, N, C, E

def semantics_cases():
    tv = [True, False, None]
    t3 = table("e2", "t3", [col("a", "BOOL"), col("b", "BOOL")], [[a, b] for a in tv for b in tv])
    nums = table("e2", "nums", [col("id", "INT64"), col("x", "INT64"), col("y", "INT64")], [
        [1, 1, 2], [2, None, 5], [3, 5, None], [4, None, None], [5, 7, 7], [5, 7, 7], [6, -3, 0], [7, 0, 0],
        [8, 2, 1], [9, -5, -5], [10, MAX - 1, 1], [11, MIN + 1, -1], [12, MAX, 0], [13, MIN + 1, 0]])
    edge = table("e2", "edge", [col("id", "INT64"), col("x", "INT64"), col("y", "INT64"), col("keep", "BOOL")], [
        [1, MAX, 1, False], [2, MIN, -1, False], [3, 1, 1, True], [4, MIN, 0, None], [5, MAX, 0, True],
        [6, None, 1, True], [7, -7, 7, True]])
    edge2 = table("e2", "edge2", [col("id", "INT64"), col("x", "INT64"), col("y", "INT64"), col("keep", "BOOL")], [
        [1, MIN, 0, None], [2, 1, 1, True], [3, MAX, 1, None], [4, -1, 0, False]])
    edge3 = table("e2", "edge3", [col("id", "INT64"), col("x", "INT64"), col("y", "INT64"), col("keep", "BOOL")], [
        [1, MIN, 0, False], [2, 1, 1, True], [3, -1, 0, False]])
    empty = table("e2", "empty", [col("id", "INT64"), col("flag", "BOOL")], [])
    req = table("e2", "req", [col("id", "INT64", "REQUIRED"), col("flag", "BOOL", "REQUIRED"), col("opt", "INT64")],
                [[1, True, None], [2, False, 5], [2, False, 5]])
    ocols = [col("order_id", "INT64"), col("is_valid", "BOOL"), col("created_at", "TIMESTAMP"),
             col("metadata", "JSON"), col("location", "GEOGRAPHY")]
    ts, js, geo = "TIMESTAMP '%s'", "JSON '%s'", "ST_GEOGPOINT(%s, %s)"
    key_rows = [[1, True], [2, False], [3, None], [4, True], [4, True], [None, True]]
    rest_a = [[sql_cell(ts % "2026-01-01 00:00:00+00"), sql_cell(js % '{"k": 1}'), sql_cell(geo % (139.7, 35.7))],
              [sql_cell(ts % "2026-01-02 00:00:00+00"), sql_cell(js % "[1, 2]"), sql_cell(geo % (0, 0))],
              [sql_cell(ts % "2026-01-03 00:00:00+00"), sql_cell(js % "null"), sql_cell(geo % (10, 10))],
              [sql_cell(ts % "2026-01-04 00:00:00+00"), sql_cell(js % '"a"'), sql_cell(geo % (20, 20))],
              [sql_cell(ts % "2026-01-04 00:00:00+00"), sql_cell(js % '"a"'), sql_cell(geo % (20, 20))],
              [sql_cell(ts % "2026-01-06 00:00:00+00"), sql_cell(js % "1"), sql_cell(geo % (30, 30))]]
    rest_b = [[None, None, None],
              [sql_cell(ts % "1970-01-01 00:00:00+00"), None, sql_cell(geo % (-70, -30))],
              [None, sql_cell(js % '{"z": [true, null]}'), None],
              [sql_cell(ts % "9999-12-31 23:59:59.999999+00"), sql_cell(js % "0"), sql_cell(geo % (1, 1))],
              [sql_cell(ts % "0001-01-01 00:00:00+00"), sql_cell(js % '"b"'), sql_cell(geo % (2, 2))],
              [None, sql_cell(js % "false"), sql_cell("ST_GEOGFROMTEXT('LINESTRING(0 0, 1 1)')")]]
    orders_a = table("e2", "orders_a", ocols, [k + r for k, r in zip(key_rows, rest_a)])
    orders_b = table("e2", "orders_b", ocols, [k + r for k, r in zip(key_rows, rest_b)])
    strs = table("e2", "strs", [col("id", "INT64"), col("name", "STRING")], [[1, sql_cell("'a'")]])
    nums2 = table("e2", "nums2", [col("id", "INT64"), col("z", "INT64")], [[1, 10]])
    tables = [t3, nums, edge, edge2, edge3, empty, req, orders_a, orders_b, strs, nums2]
    cases = []

    def add(cid, group, what, sql, bigquery="execute", **extra):
        c = {"id": cid, "group": group, "what": what, "sql": sql, "bigquery": bigquery}
        c.update(extra)
        cases.append(c)

    t = T("t3")
    for i, (what, sql) in enumerate([
        ("AND truth table", "SELECT a, b, a AND b AS r FROM {t}"),
        ("OR truth table", "SELECT a, b, a OR b AS r FROM {t}"),
        ("NOT truth table", "SELECT a, NOT a AS r FROM {t}"),
        ("= on BOOL with NULL", "SELECT a, b, a = b AS r FROM {t}"),
        ("< on BOOL with NULL", "SELECT a, b, a < b AS r FROM {t}"),
        ("IS NULL", "SELECT a, a IS NULL AS r FROM {t}"),
        ("IS NOT NULL", "SELECT a, a IS NOT NULL AS r FROM {t}"),
        ("WHERE keeps TRUE only", "SELECT a, b FROM {t} WHERE a"),
        ("WHERE a AND b", "SELECT a, b FROM {t} WHERE a AND b"),
        ("WHERE a OR b", "SELECT a, b FROM {t} WHERE a OR b"),
        ("WHERE NOT a", "SELECT a, b FROM {t} WHERE NOT a"),
        ("WHERE a = b", "SELECT a, b FROM {t} WHERE a = b"),
        ("WHERE a IS NULL", "SELECT a, b FROM {t} WHERE a IS NULL"),
        ("WHERE a = TRUE", "SELECT a, b FROM {t} WHERE a = TRUE"),
        ("WHERE NOT (a AND b)", "SELECT a, b FROM {t} WHERE NOT (a AND b)"),
        ("NOT a OR b", "SELECT a, b, NOT a OR b AS r FROM {t}"),
        ("WHERE a IS NULL OR b", "SELECT a, b FROM {t} WHERE a IS NULL OR b"),
        ("WHERE TRUE", "SELECT a, b FROM {t} WHERE TRUE"),
        ("WHERE FALSE", "SELECT a, b FROM {t} WHERE FALSE"),
        ("WHERE typed NULL", "SELECT a, b FROM {t} WHERE CAST(NULL AS BOOL)"),
        ("WHERE bare NULL", "SELECT a, b FROM {t} WHERE NULL"),
        ("AND with three operands", "SELECT a, b, a AND b AND a AS r FROM {t}"),
        ("= against NULL-typed literal", "SELECT a, a = CAST(NULL AS BOOL) AS r FROM {t}"),
    ], 1):
        add("B_l%02d" % i, "B:3VL", what, sql.format(t=t))
    t = T("nums")
    for i, (what, sql) in enumerate([
        ("= on INT64 with NULL", "SELECT id, x = y AS r FROM {t}"),
        ("< on INT64 with NULL", "SELECT id, x < y AS r FROM {t}"),
        ("+ on INT64 with NULL", "SELECT id, x + y AS s FROM {t}"),
        ("ABS", "SELECT id, ABS(x) AS r FROM {t}"),
        ("WHERE x = y drops NULL", "SELECT id FROM {t} WHERE x = y"),
        ("WHERE x < y drops NULL", "SELECT id FROM {t} WHERE x < y"),
        ("WHERE x IS NULL", "SELECT id FROM {t} WHERE x IS NULL"),
        ("duplicate rows keep their multiplicity", "SELECT x, y FROM {t} WHERE id = 5"),
        ("projection makes duplicates", "SELECT x FROM {t}"),
        ("nested +", "SELECT id, x + 1 AS s, x + y + 1 AS u FROM {t} WHERE NOT (x IS NULL)"),
        ("literal on the right and on the left", "SELECT id, x = 1 AS r, 1 < x AS q FROM {t}"),
        ("SAFE.ABS", "SELECT id, SAFE.ABS(x) AS r FROM {t}"),
        ("< OR =", "SELECT id, x < y OR x = y AS r FROM {t}"),
        ("filter with + and NOT", "SELECT id FROM {t} WHERE x + y < 5 AND NOT (y = 0)"),
        ("greatest INT64 literal", "SELECT id FROM {t} WHERE x = 9223372036854775807"),
        ("negative literal", "SELECT id FROM {t} WHERE x = -5"),
        ("boundary sums that fit", "SELECT id, x + y AS s FROM {t} WHERE 9 < id"),
        ("ABS at the boundary that fits", "SELECT id, ABS(x) AS r FROM {t} WHERE 9 < id"),
        ("same column twice", "SELECT x, x AS x2 FROM {t} WHERE id < 3"),
        ("constant column", "SELECT id, 1 AS one, TRUE AS yes, CAST(NULL AS INT64) AS nothing FROM {t} WHERE id < 3"),
        ("table alias", "SELECT a.id FROM {t} AS a WHERE a.x < a.y"),
    ], 1):
        add("B_i%02d" % i, "B:INT64", what, sql.format(t=t))
    t = T("empty")
    for i, (what, sql) in enumerate([
        ("empty table", "SELECT id FROM {t}"),
        ("empty table with filter", "SELECT id, flag FROM {t} WHERE flag"),
        ("empty table with +", "SELECT id + 1 AS s FROM {t}"),
        ("constant overflow over an empty table", "SELECT id, 9223372036854775807 + 1 AS s FROM {t}"),
        ("ABS over an empty table", "SELECT id, ABS(id) AS a FROM {t} WHERE flag"),
        ("constant overflow in the filter of an empty table", "SELECT id FROM {t} WHERE 9223372036854775807 + 1 < 0"),
    ], 1):
        add("B_e%02d" % i, "B:empty", what, sql.format(t=t))
    t = T("edge")
    for i, (what, sql) in enumerate([
        ("+ overflows on a row that is kept", "SELECT id, x + y AS s FROM {t}"),
        ("ABS of the least INT64 on a row that is kept", "SELECT id, ABS(x) AS r FROM {t}"),
        ("+ overflows in the filter", "SELECT id FROM {t} WHERE x + y < 100"),
        ("+ overflows only on rows the filter removes (BOOL column)", "SELECT id, x + y AS s FROM {t} WHERE keep"),
        ("ABS fails only on rows the filter removes (BOOL column)", "SELECT id, ABS(x) AS r FROM {t} WHERE keep"),
        ("+ overflows only on rows the filter removes (id = 3)", "SELECT id, x + y AS s FROM {t} WHERE id = 3"),
        ("+ overflows, filter FALSE", "SELECT id, x + y AS s FROM {t} WHERE FALSE"),
        ("error behind AND, FALSE first", "SELECT id FROM {t} WHERE keep AND x + y < 100"),
        ("error behind AND, FALSE second", "SELECT id FROM {t} WHERE x + y < 100 AND keep"),
        ("FALSE OR error", "SELECT id FROM {t} WHERE keep OR x + y < 100"),
        ("TRUE OR error", "SELECT id FROM {t} WHERE NOT keep OR x + y < 100"),
        ("SAFE.ABS of the least INT64", "SELECT id, SAFE.ABS(x) AS r FROM {t}"),
        ("+ of a large literal, filter on the same column", "SELECT id, x + 9223372036854775807 AS s FROM {t} WHERE x < 1 AND keep"),
        ("constant overflow, filter FALSE", "SELECT id, 9223372036854775807 + 1 AS s FROM {t} WHERE FALSE"),
        ("ABS fails only on rows the filter removes (0 < x)", "SELECT id, ABS(x) AS r FROM {t} WHERE 0 < x"),
        ("ABS in the filter behind AND", "SELECT id FROM {t} WHERE keep AND ABS(x) = 1"),
        ("constant overflow on rows that are kept", "SELECT id, 9223372036854775807 + 1 AS s FROM {t}"),
        ("error in a select expression, filter is the negation of the error condition", "SELECT id, x + y AS s FROM {t} WHERE x < 100 AND -100 < x"),
        ("+ overflows only on rows the filter removes (IS NULL)", "SELECT id, x + y AS s FROM {t} WHERE x IS NULL"),
    ], 1):
        add("B_r%02d" % i, "B:error", what, sql.format(t=t))
    t = T("edge2")   # the only rows with an error have keep = NULL
    for i, (what, sql) in enumerate([
        ("NULL AND error in the filter", "SELECT id FROM {t} WHERE keep AND ABS(x) = 1"),
        ("error AND NULL in the filter", "SELECT id FROM {t} WHERE ABS(x) = 1 AND keep"),
        ("NULL AND error in the select list", "SELECT id, keep AND ABS(x) = 1 AS r FROM {t}"),
        ("error AND NULL in the select list", "SELECT id, ABS(x) = 1 AND keep AS r FROM {t}"),
        ("NULL OR error in the filter", "SELECT id FROM {t} WHERE keep OR ABS(x) = 1"),
        ("error OR NULL in the filter", "SELECT id FROM {t} WHERE ABS(x) = 1 OR keep"),
        ("NULL OR error in the select list", "SELECT id, keep OR ABS(x) = 1 AS r FROM {t}"),
        ("NULL AND overflow of + in the filter", "SELECT id FROM {t} WHERE keep AND x + y < 0"),
        ("NOT (NULL AND error) in the filter", "SELECT id FROM {t} WHERE NOT (keep AND ABS(x) = 1)"),
        ("NOT (NULL AND error) in the select list", "SELECT id, NOT (keep AND ABS(x) = 1) AS r FROM {t}"),
        ("NULL AND error, the result is not used as a condition", "SELECT id, (keep AND ABS(x) = 1) IS NULL AS r FROM {t}"),
    ], 20):
        add("B_r%02d" % i, "B:error", what, sql.format(t=t))
    t = T("edge3")   # the only row with an error has keep = FALSE
    for i, (what, sql) in enumerate([
        ("FALSE AND error in the select list", "SELECT id, keep AND ABS(x) = 1 AS r FROM {t}"),
        ("error AND FALSE in the select list", "SELECT id, ABS(x) = 1 AND keep AS r FROM {t}"),
        ("TRUE OR error in the select list", "SELECT id, NOT keep OR ABS(x) = 1 AS r FROM {t}"),
        ("TRUE OR error in the filter", "SELECT id FROM {t} WHERE NOT keep OR ABS(x) = 1"),
        ("error OR TRUE in the filter", "SELECT id FROM {t} WHERE ABS(x) = 1 OR NOT keep"),
        ("FALSE AND error in the filter", "SELECT id FROM {t} WHERE keep AND ABS(x) = 1"),
    ], 40):
        add("B_r%02d" % i, "B:error", what, sql.format(t=t))

    t = T("req")
    for i, (what, sql) in enumerate([
        ("columns as they are, REQUIRED sources", "SELECT id, flag, opt FROM {t}"),
        ("another order, with filter", "SELECT opt, id FROM {t} WHERE flag"),
        ("computed columns", "SELECT id + 1 AS s, flag AND flag AS f, ABS(id) AS a, id IS NULL AS n, id = opt AS q, id AS id2 FROM {t}"),
        ("letter case of names", "SELECT id AS Id, flag AS FLAG FROM {t}"),
        ("anonymous column", "SELECT id + 1 FROM {t}"),
        ("two anonymous columns", "SELECT id + 1, NOT flag FROM {t}"),
        ("duplicate name", "SELECT id, id FROM {t}"),
        ("duplicate name up to letter case", "SELECT id AS a, flag AS A FROM {t}"),
        ("duplicate name, computed", "SELECT id, id + 1 AS id FROM {t}"),
        ("reserved: _PARTITIONTIME", "SELECT id AS _PARTITIONTIME FROM {t}"),
        ("reserved: _PARTITIONDATE", "SELECT id AS _PARTITIONDATE FROM {t}"),
        ("reserved prefix: _PARTITION", "SELECT id AS _PARTITION_x FROM {t}"),
        ("reserved prefix: _TABLE_", "SELECT id AS _TABLE_x FROM {t}"),
        ("reserved prefix: _FILE_", "SELECT id AS _FILE_x FROM {t}"),
        ("reserved prefix: _ROW_TIMESTAMP", "SELECT id AS _ROW_TIMESTAMP FROM {t}"),
        ("reserved prefix: __ROOT__", "SELECT id AS __ROOT__x FROM {t}"),
        ("reserved prefix: _COLIDENTIFIER", "SELECT id AS _COLIDENTIFIER_x FROM {t}"),
        ("name with a blank", "SELECT id AS `my col` FROM {t}"),
        ("name that begins with a digit", "SELECT id AS `1abc` FROM {t}"),
        ("name with non-ASCII letters", "SELECT id AS `注文` FROM {t}"),
        ("name that begins with an underscore", "SELECT id AS _x FROM {t}"),
        ("name of the form BigQuery gives to anonymous columns", "SELECT id AS f0_ FROM {t}"),
        ("REQUIRED column through an identity expression", "SELECT id + 0 AS id FROM {t}"),
    ], 1):
        add("N_%02d" % i, "N:ctas", what, sql.format(t=t), ctas=True)

    for v in ("a", "b"):
        t = T("orders_" + v)
        for i, (what, sql, mode) in enumerate([
            ("the owner's example", "SELECT order_id FROM {t} WHERE is_valid = TRUE", "execute"),
            ("two value columns", "SELECT order_id, is_valid FROM {t} WHERE NOT (order_id IS NULL)", "execute"),
            ("computed column", "SELECT order_id + 1 AS n FROM {t} WHERE is_valid", "execute"),
            ("no filter", "SELECT is_valid, order_id FROM {t}", "execute"),
            ("SELECT *", "SELECT * FROM {t}", "execute"),
            ("SELECT * EXCEPT the unsupported columns", "SELECT * EXCEPT (created_at, metadata, location) FROM {t}", "execute"),
            ("SELECT * REPLACE", "SELECT * REPLACE (order_id + 1 AS order_id) FROM {t}", "dry"),
            ("filter reads an unsupported column", "SELECT order_id FROM {t} WHERE created_at IS NULL", "execute"),
            ("output of an unsupported column", "SELECT order_id, created_at FROM {t}", "dry"),
            ("DISTINCT", "SELECT DISTINCT order_id FROM {t}", "dry"),
            ("DISTINCT *", "SELECT DISTINCT * FROM {t}", "dry"),
            ("whole row as a STRUCT", "SELECT o FROM {t} AS o", "dry"),
            ("COUNT(*)", "SELECT COUNT(*) AS n FROM {t}", "dry"),
            ("comparison of whole rows", "SELECT order_id FROM {t} AS o WHERE o IS NOT NULL", "dry"),
        ], 1):
            add("C_%s%02d" % (v, i), "C:unused", what, sql.format(t=t), bigquery=mode, pair="%02d" % i)

    n, m, s = T("nums"), T("nums2"), T("strs")
    for i, (what, sql) in enumerate([
        ("ORDER BY", "SELECT id FROM {n} ORDER BY id"),
        ("LIMIT", "SELECT id FROM {n} LIMIT 1"),
        ("DISTINCT", "SELECT DISTINCT x FROM {n}"),
        ("JOIN", "SELECT a.id FROM {n} AS a JOIN {m} AS b ON a.id = b.id"),
        ("STRING column in the output", "SELECT name FROM {s}"),
        ("STRING column in the filter", "SELECT id FROM {s} WHERE name = 'a'"),
        ("GROUP BY and COUNT", "SELECT x, COUNT(*) AS c FROM {n} GROUP BY x"),
        ("subquery in FROM", "SELECT id FROM (SELECT id FROM {n})"),
        ("UNION ALL", "SELECT id FROM {n} UNION ALL SELECT id FROM {n}"),
        ("subtraction", "SELECT id, x - y AS d FROM {n}"),
        ("multiplication", "SELECT id, x * y AS p FROM {n}"),
        ("greater than", "SELECT id FROM {n} WHERE x > y"),
        ("less or equal", "SELECT id FROM {n} WHERE x <= y"),
        ("not equal", "SELECT id FROM {n} WHERE x != y"),
        ("IN", "SELECT id FROM {n} WHERE x IN (1, 2)"),
        ("BETWEEN", "SELECT id FROM {n} WHERE x BETWEEN 1 AND 5"),
        ("COALESCE", "SELECT id, COALESCE(x, 0) AS c FROM {n}"),
        ("IF", "SELECT id, IF(x IS NULL, 0, x) AS c FROM {n}"),
        ("CAST", "SELECT id, CAST(x AS STRING) AS c FROM {n}"),
        ("CASE", "SELECT id, CASE WHEN x < y THEN x ELSE y END AS c FROM {n}"),
        ("unary minus", "SELECT id, -x AS c FROM {n}"),
        ("division", "SELECT id, x / y AS c FROM {n}"),
        ("WITH", "WITH c AS (SELECT id FROM {n}) SELECT id FROM c"),
        ("EXISTS subquery", "SELECT id FROM {n} AS a WHERE EXISTS (SELECT 1 FROM {m} AS b WHERE b.id = a.id)"),
        ("no FROM", "SELECT 1 AS one"),
        ("FLOAT64 result", "SELECT id, x + 1.5 AS f FROM {n}"),
        ("comparison with a FLOAT64 literal", "SELECT id FROM {n} WHERE x = 1.0"),
        ("QUALIFY and a window function", "SELECT id FROM {n} WHERE TRUE QUALIFY ROW_NUMBER() OVER (ORDER BY id) = 1"),
        ("IS TRUE", "SELECT id FROM {n} WHERE (x < y) IS TRUE"),
        ("IS DISTINCT FROM", "SELECT id FROM {n} WHERE x IS DISTINCT FROM y"),
        ("SAFE_ADD", "SELECT id, SAFE_ADD(x, y) AS c FROM {n}"),
        ("AND with three operands", "SELECT id FROM {n} WHERE x < y AND y < 5 AND 0 < x"),
        ("typed NULL literal", "SELECT id, CAST(NULL AS INT64) AS nothing FROM {n}"),
    ], 1):
        add("E_%02d" % i, "E:range", what, sql.format(n=n, m=m, s=s), bigquery="dry")
    return {"comment": "Groups B, N, C, E. Generated by tools/build_cases.py; fictional names and rows. A cell "
                       "{\"sql\": ...} is the content of a column the value semantics does not cover.",
            "tables": tables, "cases": cases}


# ---------------------------------------------------------------------------------------------- group D

KV = [["k", "INT64", "NULLABLE"], ["v", "INT64", "NULLABLE"]]


def cols_sql(columns):
    return ",".join("`%s`" % c[0] for c in columns)


def merge_key(columns, keys, source_query, update=True):
    on = " and ".join("T.%s = S.%s" % (columns[k][0], columns[k][0]) for k in keys)
    upd = (" when matched then update set " + ", ".join("`%s` = S.`%s`" % (c[0], c[0]) for c in columns)) if update else ""
    return "merge {T} T using (%s) S on %s%s when not matched then insert (%s) values (%s)" % (
        source_query, on, upd, cols_sql(columns), cols_sql(columns))


def merge_insert_only(columns, source_query):
    return ("merge into {T} as DBT_INTERNAL_DEST using (%s) as DBT_INTERNAL_SOURCE on (FALSE) "
            "when not matched then insert (%s) values (%s)") % (source_query, cols_sql(columns), cols_sql(columns))


def insert_select(columns, source_query):
    return "insert into {T} (%s) select %s from (%s) as insertions" % (cols_sql(columns), cols_sql(columns), source_query)


def ctas(source_query):
    return "create or replace table {T} as %s" % source_query


def dml_cases():
    cases = []

    def add(cid, what, form, target, source, columns=KV, keys=None, source_columns=None, source_query=None,
            expect="agree", premise=None):
        source_columns = source_columns or columns
        q = source_query or ("select %s from {S}" % ", ".join(c[0] for c in source_columns))
        if form == "merge_key":
            st = merge_key(columns, keys, q)
        elif form == "merge_key_insert_only":
            st = merge_key(columns, keys, q, update=False)
        elif form == "merge_insert_only":
            st = merge_insert_only(columns, q)
        elif form == "insert_select":
            st = insert_select(columns, q)
        else:
            st = ctas(q)
        c = {"id": cid, "what": what, "form": form, "width": len(columns), "columns": columns,
             "source_columns": source_columns, "target": target, "source": source, "statement": st, "expect": expect}
        if keys is not None:
            c["keys"] = keys
        if premise:
            c["premise"] = premise
        cases.append(c)

    add("D_01", "update matched, insert unmatched, keep the rest", "merge_key", [[1, 100], [2, 200]], [[2, 250], [3, 300]], keys=[0])
    add("D_02", "one target row matched by two source rows", "merge_key", [[1, 100], [2, 200]], [[2, 250], [2, 260]], keys=[0])
    add("D_03", "NULL keys never match and are inserted", "merge_key", [[None, 100], [2, 200]], [[None, 500], [2, 250]], keys=[0])
    add("D_04", "duplicate unmatched source rows are all inserted", "merge_key", [[1, 100]], [[3, 300], [3, 300]], keys=[0])
    add("D_05", "duplicate target rows are both updated", "merge_key", [[2, 200], [2, 210]], [[2, 250]], keys=[0])
    add("D_06", "two source rows with NULL key", "merge_key", [[1, 100]], [[None, 1], [None, 1]], keys=[0])
    add("D_07", "empty target, duplicate source rows", "merge_key", [], [[1, 1], [1, 1]], keys=[0])
    add("D_08", "empty source", "merge_key", [[1, 100], [1, 100]], [], keys=[0])
    add("D_09", "no UPDATE clause, several source rows match one target row", "merge_key_insert_only",
        [[2, 200]], [[2, 250], [2, 260], [3, 300]], keys=[0])
    add("D_10", "ON FALSE insert-only merge", "merge_insert_only", [[1, 100], [2, 200]], [[2, 200], [2, 200]])
    add("D_11", "INSERT ... SELECT with duplicates", "insert_select", [[1, 100], [2, 200]], [[2, 200], [2, 200]])
    add("D_12", "INSERT ... SELECT into an empty table", "insert_select", [], [[None, None], [1, 1]])
    add("D_13", "INSERT into a missing table", "insert_select", None, [[1, 1]])
    add("D_14", "MERGE into a missing table", "merge_key", None, [[1, 1]], keys=[0])
    add("D_15", "insert-only MERGE into a missing table", "merge_insert_only", None, [[1, 1]])
    add("D_16", "CREATE OR REPLACE TABLE AS on an existing table", "create_or_replace", [[1, 100]], [[5, 5], [5, 5]])
    add("D_17", "CREATE OR REPLACE TABLE AS on an absent table", "create_or_replace", None, [[5, 5], [None, 5]])
    k3 = [["k1", "INT64", "NULLABLE"], ["k2", "INT64", "NULLABLE"], ["v", "INT64", "NULLABLE"]]
    add("D_18", "two key columns, NULL in one of them", "merge_key", [[1, None, 10], [1, 2, 20]],
        [[1, None, 11], [1, 2, 21], [2, 2, 22]], columns=k3, keys=[0, 1])
    kb = [["k", "BOOL", "NULLABLE"], ["v", "INT64", "NULLABLE"]]
    add("D_19", "BOOL key", "merge_key", [[True, 1], [False, 2], [None, 3]], [[True, 10], [None, 30]], columns=kb, keys=[0])
    add("D_20", "key column that is not the first column", "merge_key", [[100, 1], [200, 2]], [[250, 2], [300, 3]],
        columns=[["v", "INT64", "NULLABLE"], ["k", "INT64", "NULLABLE"]], keys=[1])
    add("D_21", "two target rows each matched by one source row, and a source row matching both duplicates",
        "merge_key", [[1, 100], [2, 200], [2, 201]], [[1, 150], [2, 250]], keys=[0])

    vk = [["v", "INT64", "NULLABLE"], ["k", "INT64", "NULLABLE"]]
    add("P_01", "INSERT: the query has the columns in another order", "insert_select", [[1, 100]], [[300, 3]],
        source_columns=vk, expect="differ", premise="2 (columns are positions here, names in the real statements)")
    add("P_02", "MERGE: the query has the columns in another order", "merge_key", [[1, 100], [2, 200]], [[250, 2], [300, 3]],
        keys=[0], source_columns=vk, expect="differ", premise="2 (columns are positions here, names in the real statements)")
    kvx = KV + [["extra", "INT64", "NULLABLE"]]
    add("P_03", "the query has one column more than the table", "insert_select", [[1, 100]], [[3, 300, 7]],
        source_columns=kvx, expect="agree", premise="3 (more columns: not written, as sourceColumns does)")
    add("P_04", "the query has one column less than the table", "insert_select", [[1, 100]], [[3]],
        source_columns=[KV[0]], expect="differ", premise="3 (fewer columns: the real statement is rejected, sourceColumns fills in NULL)")
    add("P_05", "NULL written into a REQUIRED column", "insert_select", [[1, 100]], [[None, 300]],
        columns=[["k", "INT64", "REQUIRED"], ["v", "INT64", "NULLABLE"]], source_columns=KV, expect="differ",
        premise="5 (a NULL written into a REQUIRED column is not described)")
    add("P_06", "MERGE: NULL written into a REQUIRED column", "merge_key", [[1, 100]], [[None, 300]], keys=[0],
        columns=[["k", "INT64", "REQUIRED"], ["v", "INT64", "NULLABLE"]], source_columns=KV, expect="differ",
        premise="5 (a NULL written into a REQUIRED column is not described)")
    add("P_07", "the table has one column more than the statement lists (the frameworks list the columns of the table; "
                "here the statement lists the two of the query)", "insert_select", [[1, 100, 9]], [[3, 300]],
        columns=KV, source_columns=KV, expect="not comparable", premise="3 (the width premise of the equivalence theorems)")
    cases[-1]["target_columns"] = kvx
    return {"comment": "Group D. Generated by tools/build_cases.py. {T} is the target table, {S} the table that "
                       "holds the rows of `source` (columns `source_columns`); the statements have the forms "
                       "formal/Flowtract/Sql/Dml.lean quotes from Dataform and dbt-bigquery. `expect` is what "
                       "the docstring of that file leads to expect (its premises).",
            "cases": cases}


def main(research, out):
    os.makedirs(out, exist_ok=True)
    write(os.path.join(out, "analyzer.json"), analyzer_cases(research))
    write(os.path.join(out, "semantics.json"), semantics_cases())
    write(os.path.join(out, "dml.json"), dml_cases())


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
