#!/usr/bin/env python3
"""Writes the cases of `flowtract translate` that are not real artifacts, and their list.

    python testdata/shop/tools/make_translate_cases.py <out dir> [--formal <formal dir>] [--bundle <analyzer bundle dir>]
    python testdata/shop/tools/make_translate_cases.py --list

Reads  testdata/shop/artifacts/real/dataform/compile.json and real/dbt/creation/   (exact CLI output; never modified here)
Writes <out dir>/dataform/<case>.json     Dataform compile results in which the compiled SQL of one or two
                                          tables was replaced (given as --compiled)
                                          or a setting or an operation was replaced (the settings cases)
       <out dir>/dbt/<case>/              dbt compile results (creation state) in which the settings, the contract
                                          or the compiled SQL of one model was replaced (given as --compiled)
       <out dir>/lean/                    the source of one small Lean project with the schema declarations
                                          of the project cases (needs --formal: the lakefile names that
                                          directory); it is built by the caller (`lake build`), which also
                                          makes its `lake-manifest.json`
       <out dir>/project/<case>/          per project case a Lean project with the same source and lakefile
                                          and a `flowtract.toml` that names one of those declarations (given
                                          as --project, after the caller copied the `lake-manifest.json` of
                                          <out dir>/lean into it: `translate` builds the project itself, in
                                          its build area, and needs the manifest)
       <out dir>/combined/<case>/         a project of that kind together with a Dataform compile result
                                          with replaced SQL (`compile.json`, given as --compiled)
       <out dir>/bundle/<case>/           with --bundle: an analyzer bundle whose module differs from the given
                                          one by one appended custom section (given to
                                          `flowtract-dev translate --analyzer-bundle`, which compares the
                                          files with the ones the program was built from and runs none)
With --list it writes testdata/shop/artifacts/TRANSLATE-CASES.md (the list of all cases; committed) and
nothing else. The out dir must not exist or must be empty; nothing of it is committed.

Standard library only, deterministic. **None of the written files is the output of Dataform, of dbt or of
the analyzer build.** The exit codes of the list are what the translator of the formal specification answered
when the list was last updated (scripts/check_translate.py compares every run with it); they are observations
of that translator, not decisions made here.
"""
import json
import shutil
import sys
from pathlib import Path

SHOP = Path(__file__).resolve().parent.parent
REAL = SHOP / "artifacts" / "real"
LIST = SHOP / "artifacts" / "TRANSLATE-CASES.md"
P = "flowtract-fixture."
VALID_ORDERS = P + "mart.valid_orders"
ORDERS = "`flowtract-fixture.raw.orders`"

DELIVERED, USAGE, INPUT, UNSUPPORTED, FAILED = "delivered (0)", "wrong use (2)", "unusable input (3)", "unsupported (4)", "failure of the tool (5)"

# Every node of the real artifacts as a target: (framework, target, outcome).
REAL_TARGETS = [(fw, t, {"0": DELIVERED, "3": INPUT, "4": UNSUPPORTED}[code]) for fw, t, code in (line.split() for line in """
dataform flowtract-fixture.mart.valid_orders 0
dataform flowtract-fixture.mart.orders_current 0
dataform flowtract-fixture.staging.order_events_log 0
dataform flowtract-fixture.staging.stg_customers 0
dataform flowtract-fixture.staging.stg_orders 0
dataform flowtract-fixture.mart.daily_revenue_mv 0
dataform flowtract-fixture.mart.disabled_table 3
dataform flowtract-fixture.mart.events_incremental_ops 0
dataform flowtract-fixture.mart.events_insert_overwrite 0
dataform flowtract-fixture.mart.events_merge_predicates 0
dataform flowtract-fixture.mart.events_partitioned 0
dataform flowtract-fixture.mart.events_protected 0
dataform flowtract-fixture.mart.jit_event_summary 4
dataform flowtract-fixture.mart.js_defined_table 0
dataform flowtract-fixture.mart.orders_with_ops 0
dataform flowtract-fixture.mart.op_customer_snapshot 0
dataform flowtract-fixture.staging.op_purge_old_events 4
dataform flowtract-fixture.assertions.mart_orders_with_ops_assertions_uniqueKey_0 4
dataform flowtract-fixture.assertions.mart_orders_with_ops_assertions_rowConditions 4
dataform flowtract-fixture.mart.order_ids_seen 0
dataform flowtract-fixture.mart.shipped_events 0
dataform flowtract-fixture.mart.daily_revenue_ambiguous 4
dataform flowtract-fixture.mart.customer_revenue 0
dataform flowtract-fixture.mart.daily_revenue 0
dataform flowtract-fixture.mart.event_type_counts 0
dataform flowtract-fixture.assertions.assert_revenue_not_negative 4
dbt flowtract-fixture.mart.valid_orders 0
dbt flowtract-fixture.mart.events_since_cutoff 0
dbt flowtract-fixture.mart.orders_current 0
dbt flowtract-fixture.staging.order_events_log 0
dbt flowtract-fixture.staging.stg_customers 0
dbt flowtract-fixture.staging.stg_orders 0
dbt model.shop.eph_recent_orders 4
dbt flowtract-fixture.mart.events_always_rebuilt 0
dbt flowtract-fixture.mart.events_insert_overwrite 0
dbt flowtract-fixture.mart.events_microbatch 0
dbt flowtract-fixture.mart.events_partitioned 0
dbt flowtract-fixture.mart.events_protected 0
dbt flowtract-fixture.mart.events_protected_flag_branch 4
dbt flowtract-fixture.mart.orders_expression_key 4
dbt flowtract-fixture.mart.orders_flag_table 4
dbt flowtract-fixture.mart.orders_merge_columns 0
dbt flowtract-fixture.mart.orders_string_key 0
dbt flowtract-fixture.mart.orders_via_ephemeral 0
dbt flowtract-fixture.mart.orders_with_hooks 0
dbt flowtract-fixture.mart.orders_snapshot 0
dbt flowtract-fixture.raw.country_names 3
dbt operation.shop.shop-on-run-start-0 4
dbt operation.shop.shop-on-run-end-0 4
dbt test.shop.unique_orders_merge_columns_order_id.2155999efe 4
dbt test.shop.not_null_orders_merge_columns_order_id.649fc20f3e 4
dbt unit_test.shop.order_events_log.order_events_log_incremental_branch 4
dbt unit_test.shop.order_events_log.order_events_log_creation_branch 4
dbt flowtract-fixture.mart.py_order_counts 4
dbt flowtract-fixture.mart.order_ids_seen 0
dbt flowtract-fixture.mart.shipped_events 0
dbt flowtract-fixture.mart.customer_revenue 0
dbt flowtract-fixture.mart.daily_revenue 0
dbt flowtract-fixture.mart.event_type_counts 0
dbt test.shop.assert_revenue_not_negative 4
dbt flowtract-fixture.mart.no_such_table 3
dataform flowtract-fixture.mart.no_such_table 3
""".strip().splitlines())]

DEEP_TERMS = 30000

# Dataform cases: (file name, {table name: compiled SQL}, target, what was changed, outcome).
# The declared dependencies are left as they are.
SQL_CASES = [
    ("columns-reordered.json", {"valid_orders": f"SELECT amount_cents + order_id AS s, is_cancelled, order_id FROM {ORDERS}"},
     VALID_ORDERS, "mart.valid_orders outputs an expression and columns in another order.", DELIVERED),
    ("safe-call.json", {"valid_orders": f"SELECT SAFE.ABS(order_id) AS s, order_id FROM {ORDERS}"},
     VALID_ORDERS, "mart.valid_orders calls a function in its SAFE form.", DELIVERED),
    ("two-nodes.json",
     {"stg_orders": f"SELECT order_id, customer_id, amount_cents, is_cancelled FROM {ORDERS} WHERE amount_cents IS NULL OR order_id = customer_id",
      "daily_revenue": "SELECT order_id, amount_cents + 1 AS amount_plus FROM `flowtract-fixture.staging.stg_orders` WHERE NOT is_cancelled AND ABS(amount_cents) < 5"},
     P + "mart.daily_revenue", "The table mart.daily_revenue reads the logical view staging.stg_orders, whose query cannot fail: a closure of two nodes.", DELIVERED),
    ("view-target.json",
     {"stg_orders": f"SELECT order_id, customer_id, amount_cents, is_cancelled FROM {ORDERS} WHERE amount_cents IS NULL OR order_id = customer_id"},
     P + "staging.stg_orders", "The target is the logical view staging.stg_orders, whose query cannot fail; its closure holds no table.", DELIVERED),
    ("view-may-fail.json",
     {"stg_orders": f"SELECT order_id, customer_id, amount_cents + 1 AS amount_plus, ABS(amount_cents) AS abs_amount, is_cancelled FROM {ORDERS} WHERE amount_cents IS NULL OR order_id = customer_id",
      "daily_revenue": "SELECT order_id, amount_plus FROM `flowtract-fixture.staging.stg_orders` WHERE NOT is_cancelled AND abs_amount < 5"},
     P + "mart.daily_revenue", "The logical view staging.stg_orders computes amount_cents + 1 and ABS(amount_cents), which can fail: the table that reads the view evaluates it, and the errors are errors of that table.", DELIVERED),
    ("syntax-error.json", {"valid_orders": f"SELECT order_id FROM {ORDERS} WHERE"},
     VALID_ORDERS, "The SQL of mart.valid_orders ends after WHERE.", UNSUPPORTED),
    ("unknown-column.json", {"valid_orders": f"SELECT nothing FROM {ORDERS}"},
     VALID_ORDERS, "mart.valid_orders selects a column the declared schema does not have.", UNSUPPORTED),
    ("timestamp-read.json", {"valid_orders": f"SELECT order_id FROM {ORDERS} WHERE ordered_at IS NULL"},
     VALID_ORDERS, "mart.valid_orders reads the TIMESTAMP column ordered_at in its filter.", DELIVERED),
    ("select-star.json", {"valid_orders": f"SELECT * FROM {ORDERS}"},
     VALID_ORDERS, "mart.valid_orders outputs every column, the TIMESTAMP columns included.", DELIVERED),
    ("three-way-and.json", {"valid_orders": f"SELECT order_id FROM {ORDERS} WHERE NOT is_cancelled AND 0 < amount_cents AND order_id = 1"},
     VALID_ORDERS, "The filter of mart.valid_orders is a conjunction of three conditions.", DELIVERED),
    ("unnamed-column.json", {"valid_orders": f"SELECT order_id + 1 FROM {ORDERS}"},
     VALID_ORDERS, "mart.valid_orders outputs an expression without a name.", UNSUPPORTED),
    ("duplicate-column.json", {"valid_orders": f"SELECT order_id, order_id AS Order_ID FROM {ORDERS}"},
     VALID_ORDERS, "mart.valid_orders outputs two columns whose names differ in letter case only.", UNSUPPORTED),
    ("column-twice.json", {"valid_orders": f"SELECT order_id, order_id AS same_id, s.a, s.b FROM {ORDERS} JOIN (SELECT customer_id AS a, customer_id AS b FROM {ORDERS}) AS s ON order_id = s.b"},
     VALID_ORDERS, "mart.valid_orders outputs one column under two names, and so does a subquery it joins.", DELIVERED),
    ("order-and-limit.json", {"valid_orders": f"SELECT order_id FROM {ORDERS} ORDER BY order_id LIMIT 3"},
     VALID_ORDERS, "mart.valid_orders has ORDER BY and LIMIT.", DELIVERED),
    ("in-subquery.json", {"valid_orders": f"SELECT order_id, amount_cents IN (SELECT customer_id FROM {ORDERS}) AS hit FROM {ORDERS} WHERE order_id IN (SELECT customer_id FROM {ORDERS})"},
     VALID_ORDERS, "mart.valid_orders uses `x IN (SELECT ...)` in its filter and in its output.", DELIVERED),
    ("array-subquery.json", {"valid_orders": f"SELECT order_id, ARRAY(SELECT customer_id FROM {ORDERS}) AS ids FROM {ORDERS}"},
     VALID_ORDERS, "mart.valid_orders outputs `ARRAY(SELECT ...)` over a query without an order.", DELIVERED),
    ("array-subquery-ordered.json", {"valid_orders": f"SELECT order_id, ARRAY(SELECT customer_id FROM {ORDERS} ORDER BY customer_id) AS ids FROM {ORDERS}"},
     VALID_ORDERS, "The same with ORDER BY inside the ARRAY.", DELIVERED),
    # Pipe syntax (`|>`): the analyzer resolves it to the same kinds of nodes as the standard notation, and the
    # same rules judge the resolved tree. `pipe-where-select.json` is the SQL of the fixture in pipe notation.
    ("pipe-where-select.json", {"valid_orders": f"FROM {ORDERS} |> WHERE NOT is_cancelled AND 0 < amount_cents |> SELECT order_id, customer_id, amount_cents"},
     VALID_ORDERS, "mart.valid_orders is the SQL of the fixture written in pipe syntax: FROM, then WHERE, then SELECT.", DELIVERED),
    ("pipe-select-only.json", {"valid_orders": f"FROM {ORDERS} |> SELECT order_id, customer_id, amount_cents"},
     VALID_ORDERS, "mart.valid_orders in pipe syntax without the filter: FROM, then SELECT.", DELIVERED),
    ("pipe-select-then-where.json", {"valid_orders": f"FROM {ORDERS} |> SELECT order_id, customer_id, amount_cents |> WHERE 0 < amount_cents"},
     VALID_ORDERS, "mart.valid_orders in pipe syntax with the filter after the SELECT (a filter over a projection).", DELIVERED),
    ("pipe-two-where.json", {"valid_orders": f"FROM {ORDERS} |> WHERE NOT is_cancelled |> WHERE 0 < amount_cents |> SELECT order_id, customer_id, amount_cents"},
     VALID_ORDERS, "mart.valid_orders in pipe syntax with two WHERE operators (a filter over a filter).", DELIVERED),
    ("pipe-aggregate.json", {"valid_orders": f"FROM {ORDERS} |> AGGREGATE COUNT(*) AS n GROUP BY customer_id"},
     VALID_ORDERS, "mart.valid_orders in pipe syntax with the AGGREGATE operator.", DELIVERED),
    ("pipe-limit.json", {"valid_orders": f"FROM {ORDERS} |> SELECT order_id |> LIMIT 3"},
     VALID_ORDERS, "mart.valid_orders in pipe syntax with the LIMIT operator.", DELIVERED),
    ("typed-literals.json", {"valid_orders": f"SELECT order_id + 9223372036854775807 AS x, -5 AS neg, TRUE AS t, CAST(NULL AS INT64) AS n FROM {ORDERS}"},
     VALID_ORDERS, "mart.valid_orders outputs literals, one of them a typed NULL.", DELIVERED),
    # Constants the analyzer folds, and time-dependent expressions: only a constant written in an accepted form
    # (Flowtract.GoogleSql.Tree.PermittedConstant) may reach a translated query.
    ("folded-safe-cast-host-zone.json", {"valid_orders": f"SELECT order_id FROM {ORDERS} WHERE SAFE_CAST('2020-01-01 00:00:00 localtime' AS TIMESTAMP) IS NULL"},
     VALID_ORDERS, "The filter of mart.valid_orders asks whether a SAFE_CAST to TIMESTAMP of a text with a host-style time zone name is NULL (the analyzer folds the cast).", UNSUPPORTED),
    ("folded-cast-chain-to-int64.json", {"valid_orders": f"SELECT order_id, SAFE_CAST(SAFE_CAST(SAFE_CAST('2020-01-01 00:00:00 localtime' AS TIMESTAMP) AS STRING) AS INT64) AS x FROM {ORDERS}"},
     VALID_ORDERS, "mart.valid_orders outputs an INT64 made by a chain of SAFE_CASTs through TIMESTAMP and STRING, with a host-style time zone name.", UNSUPPORTED),
    ("folded-cast-to-bool.json", {"valid_orders": f"SELECT order_id FROM {ORDERS} WHERE CAST('true' AS BOOL)"},
     VALID_ORDERS, "The filter of mart.valid_orders is an explicit cast of a text to BOOL, which the analyzer folds to a literal: one cast of a plain constant, a form that is accepted.", DELIVERED),
    # Constants the analyzer computes from a text (Flowtract.GoogleSql.Tree.ValueAgrees): BigQuery gives NULL, or an error, for a second with more than six digits
    # after the point, and 0.000000001 for 5e-10 as a NUMERIC (observed); the module gives a time and 0.
    ("folded-long-fraction.json", {"valid_orders": f"SELECT order_id, SAFE_CAST('2024-01-05T10:00:00.123456000Z' AS TIMESTAMP) AS x FROM {ORDERS}"},
     VALID_ORDERS, "mart.valid_orders outputs a SAFE_CAST to TIMESTAMP of a text with nine digits after the point of the second.", UNSUPPORTED),
    ("folded-long-fraction-array.json", {"valid_orders": f"SELECT order_id FROM {ORDERS} WHERE DATETIME '2024-01-05 10:00:00' IN UNNEST([DATETIME '2024-01-05 10:00:00', '2024-01-05 10:00:00.0000000'])"},
     VALID_ORDERS, "The filter of mart.valid_orders reads an array of DATETIME of which one text has seven digits after the point of the second.", UNSUPPORTED),
    ("folded-numeric-exponent.json", {"valid_orders": f"SELECT order_id, SAFE_CAST('5e-10' AS NUMERIC) AS x FROM {ORDERS}"},
     VALID_ORDERS, "mart.valid_orders outputs a SAFE_CAST to NUMERIC of 5e-10, written as a text.", UNSUPPORTED),
    ("folded-numeric-exponent-number.json", {"valid_orders": f"SELECT order_id, CAST(5e-10 AS NUMERIC) AS x FROM {ORDERS}"},
     VALID_ORDERS, "mart.valid_orders outputs a cast to NUMERIC of the number 5e-10.", UNSUPPORTED),
    ("folded-casts-of-numbers.json", {"valid_orders": f"SELECT order_id, CAST(1 AS BOOL) AS b, CAST(1e6 AS INT64) AS m, CAST(-1.5 AS INT64) AS i, CAST(100.0 AS INT64) AS h FROM {ORDERS}"},
     VALID_ORDERS, "mart.valid_orders outputs casts of numbers to BOOL and INT64.", DELIVERED),
    ("folded-offsets.json", {"valid_orders": f"SELECT order_id, TIMESTAMP '2024-01-05 10:00:00+0900' AS a, SAFE_CAST('2024-01-05 +09' AS TIMESTAMP) AS b, SAFE_CAST('2024-01-05 UTC' AS TIMESTAMP) AS c, SAFE_CAST('2024-01-05 10:00:00 +09:00' AS TIMESTAMP) AS d, CAST('nan' AS FLOAT64) AS n FROM {ORDERS}"},
     VALID_ORDERS, "mart.valid_orders outputs constants of texts with offsets from UTC (BigQuery reads the first two and gives NULL for a zone name directly behind a date and for a blank between a time and an offset), and NaN.", DELIVERED),
    ("folded-lines.json", {"valid_orders": f"SELECT order_id, '''one\r\ntwo''' AS a, r'''one\r\n\\two''' AS b FROM {ORDERS}"},
     VALID_ORDERS, "mart.valid_orders outputs texts of two lines, written in a file whose lines end with CR LF (the text has LF).", DELIVERED),
    ("folded-negative-zero.json", {"valid_orders": f"SELECT order_id, CAST(-(0.0) AS STRING) AS a, CAST(-0e0 AS STRING) AS b FROM {ORDERS}"},
     VALID_ORDERS, "mart.valid_orders outputs a negative zero as a text, which BigQuery writes with or without its sign, depending on the form.", UNSUPPORTED),
    ("folded-texts-beside-types.json", {"valid_orders": f"SELECT order_id, JSON '{{\"url\": \"https://a.b\", \"day\": \"2024-01-05\"}}' AS j, [STRUCT(DATE '2024-01-31' AS d, '2024-Q1' AS q, '10:30 AM' AS t)] AS a, DATE_ADD(DATE '2024-01-31', INTERVAL 7 DAY) AS w, 'delivered' AS s FROM {ORDERS}"},
     VALID_ORDERS, "mart.valid_orders outputs a JSON with an address and a date in its texts, and typed constants beside texts that begin like a date or a time.", DELIVERED),
    ("folded-values-that-agree.json", {"valid_orders": f"SELECT order_id, SAFE_CAST('2024-01-05T10:00:00.123456Z' AS TIMESTAMP) AS t, SAFE_CAST('15e-1' AS NUMERIC) AS n, SAFE_CAST('x' AS INT64) AS i, [DATE '2024-01-31', '2024-02-29'] AS d FROM {ORDERS}"},
     VALID_ORDERS, "mart.valid_orders outputs constants computed from texts that the model reads as the analyzer does.", DELIVERED),
    ("interval-of-nine-digits.json", {"valid_orders": f"SELECT order_id, INTERVAL '0:0:0.123456789' HOUR TO SECOND AS i, CAST('0-0 0 -0:0:0.0000001' AS INTERVAL) AS c, MAKE_INTERVAL(0, 0, 0, order_id) / 7 AS d FROM {ORDERS}"},
     VALID_ORDERS, "mart.valid_orders outputs INTERVAL values finer than a microsecond, as a literal and as a cast of a constant, and a quotient.", DELIVERED),
    ("interval-of-ten-digits.json", {"valid_orders": f"SELECT order_id, INTERVAL '0:0:0.1234567891' HOUR TO SECOND AS i FROM {ORDERS}"},
     VALID_ORDERS, "mart.valid_orders outputs an INTERVAL literal with ten digits after the point of a second, which BigQuery refuses.", UNSUPPORTED),
    ("cast-format-time-zone.json", {"valid_orders": f"SELECT order_id, CAST(CAST(TIMESTAMP '2020-01-01 00:00:00+00' AS STRING FORMAT 'HH24' AT TIME ZONE 'Asia/Tokyo') AS INT64) AS x FROM {ORDERS}"},
     VALID_ORDERS, "mart.valid_orders outputs an INT64 cast from a TIMESTAMP formatted in a named time zone.", DELIVERED),
    ("system-time-as-of.json", {"valid_orders": f"SELECT order_id FROM {ORDERS} FOR SYSTEM_TIME AS OF CURRENT_TIMESTAMP()"},
     VALID_ORDERS, "mart.valid_orders reads raw.orders FOR SYSTEM_TIME AS OF the current time; the project declares no such version.", UNSUPPORTED),
    ("timestamp-literal-factory-zone.json", {"valid_orders": f"SELECT order_id FROM {ORDERS} WHERE TIMESTAMP '2020-01-01 00:00:00 Factory' IS NULL"},
     VALID_ORDERS, "The filter of mart.valid_orders asks whether a TIMESTAMP literal with the zone name Factory is NULL.", UNSUPPORTED),
    ("undeclared-dependency.json", {"valid_orders": "SELECT customer_id FROM `flowtract-fixture.raw.customers`"},
     VALID_ORDERS, "mart.valid_orders reads raw.customers, a declared source that is not among its declared dependencies.", DELIVERED),
    ("declared-not-read.json", {"customer_revenue": "SELECT customer_id FROM `flowtract-fixture.staging.stg_customers`"},
     P + "mart.customer_revenue", "mart.customer_revenue reads staging.stg_customers only; mart.valid_orders stays among its declared dependencies.", DELIVERED),
    ("declared-not-read-unsupported.json", {"stg_orders": f"SELECT order_id FROM {ORDERS} FOR SYSTEM_TIME AS OF CURRENT_TIMESTAMP()", "daily_revenue": "SELECT 1 AS one"},
     P + "mart.daily_revenue", "mart.daily_revenue reads no table; staging.stg_orders, which reads raw.orders FOR SYSTEM_TIME AS OF the current time and so is outside the supported range, stays among its declared dependencies.", UNSUPPORTED),
    ("unknown-table.json", {"valid_orders": "SELECT order_id FROM `flowtract-fixture.raw.nothing`"},
     VALID_ORDERS, "mart.valid_orders reads a table that is neither a node nor a declared source.", INPUT),
    ("table-name-case.json", {"valid_orders": "SELECT order_id FROM `flowtract-fixture.raw.ORDERS`"},
     VALID_ORDERS, "mart.valid_orders names raw.orders in another letter case.", INPUT),
    ("reads-itself.json", {"valid_orders": "SELECT order_id FROM `flowtract-fixture.mart.valid_orders`"},
     VALID_ORDERS, "mart.valid_orders reads its own table, which nothing makes before the query in the first run.", UNSUPPORTED),
    ("deep-expression.json", {"valid_orders": "SELECT " + " + ".join(["order_id"] * DEEP_TERMS) + f" AS s FROM {ORDERS}"},
     VALID_ORDERS, f"mart.valid_orders outputs a sum of {DEEP_TERMS} terms: the analyzer module exhausts its stack (a trap), under the fixed limits of the run.", FAILED),
]

ORDERS_COLUMNS = """[ { name := "order_id", type := .int64 },
          { name := "customer_id", type := .int64 },
          { name := "amount_cents", type := .int64 },
          { name := "is_cancelled", type := .bool },
          { name := "ordered_at", type := .timestamp },
          { name := "updated_at", type := .timestamp }%s ]"""

# Project cases: (directory name, Lean constant, its definition, what the project declares, outcome).
# Read with the real Dataform artifact and the target mart.valid_orders.
PROJECT_CASES = [
    ("declared-as-the-fixture", "asFixture",
     'def asFixture : List Table :=\n  [ { table := "flowtract-fixture.raw.orders"\n      columns :=\n        ' + ORDERS_COLUMNS % "" + " } ]",
     "The declaration of raw.orders of the fixture, alone (the control of the cases below).", DELIVERED),
    ("no-declaration-of-the-source", "withoutOrders",
     'def withoutOrders : List Table :=\n  [ { table := "flowtract-fixture.raw.customers"\n      columns := [ { name := "customer_id", type := .int64 } ] } ]',
     "No schema is declared for raw.orders, which mart.valid_orders reads.", INPUT),
    ("unknown-type-in-the-source", "unknownType",
     'def unknownType : List Table :=\n  [ { table := "flowtract-fixture.raw.orders"\n      columns :=\n        ' + ORDERS_COLUMNS % ',\n          { name := "note", type := .other "FUTURETYPE" }' + " } ]",
     "raw.orders is declared with one more column, of a type the analyzer does not know (`.other \"FUTURETYPE\"`).", UNSUPPORTED),
    ("column-missing-in-the-declaration", "withoutAmount",
     'def withoutAmount : List Table :=\n  [ { table := "flowtract-fixture.raw.orders"\n      columns :=\n        [ { name := "order_id", type := .int64 },\n          { name := "customer_id", type := .int64 },\n          { name := "is_cancelled", type := .bool } ] } ]',
     "raw.orders is declared without the column amount_cents, which mart.valid_orders reads.", UNSUPPORTED),
    ("declaration-not-a-literal", "computed",
     "def computed : List Table := asFixture.map fun t => { t with table := t.table }",
     "The schema constant is computed by a function and is not a literal.", INPUT),
    ("no-such-constant", "absent", None,
     "`flowtract.toml` names a schema constant the project does not define.", INPUT),
]

DEEP_STRUCT = 33


def nested(depth):
    """A STRUCT type nested `depth` times around INT64, as Lean source."""
    t = ".int64"
    for _ in range(depth):
        t = f'.struct [.mk "f" ({t}) .nullable]'
    return t


PROJECT_CASES += [
    ("table-names-equal-up-to-case", "sameUpToCase",
     'def sameUpToCase : List Table :=\n  [ { table := "flowtract-fixture.raw.orders"\n      columns :=\n        ' + ORDERS_COLUMNS % ""
     + ' },\n    { table := "flowtract-fixture.raw.Orders"\n      columns := [ { name := "order_id", type := .int64 } ] } ]',
     "Two tables are declared whose names differ in letter case only (raw.orders, raw.Orders).", INPUT),
    ("blank-table-name-part", "blankPart",
     'def blankPart : List Table :=\n  [ { table := "flowtract-fixture.raw.orders"\n      columns :=\n        ' + ORDERS_COLUMNS % ""
     + ' },\n    { table := "flowtract-fixture. .customers"\n      columns := [ { name := "customer_id", type := .int64 } ] } ]',
     "A declared table has a name with a blank part (`flowtract-fixture. .customers`).", INPUT),
    ("declaration-nested-too-deep", "tooDeep",
     'def tooDeep : List Table :=\n  [ { table := "flowtract-fixture.raw.orders"\n      columns :=\n        ' + ORDERS_COLUMNS % (',\n          { name := "deep", type := ' + nested(DEEP_STRUCT) + ' }') + " } ]",
     f"raw.orders is declared with one more column, a STRUCT nested {DEEP_STRUCT} times.", UNSUPPORTED),
    ("no-schemas-key", None, None,
     "`flowtract.toml` has no `schemas` key: the project declares no schemas.", INPUT),
]

# Combined cases: (directory name, Lean constant, its definition, {table name: compiled SQL}, what, outcome).
# A project with its own declaration and a Dataform compile result with replaced SQL; target mart.valid_orders.
# UNUSED_COLUMNS: the columns of the table of the first case that are left out of the formal model, and those that are in it. Each of
# their types has a value semantics, so none is left out; a type the analyzer does not know is refused
# (`unknown-type-in-the-source`).
UNUSED_COLUMNS = []
MODEL_COLUMNS = ["order_id", "is_valid", "created_at", "payload", "location"]
COMBINED_CASES = [
    ("unused-columns", "mixedTypes",
     'def mixedTypes : List Table :=\n  [ { table := "flowtract-fixture.raw.orders"\n      columns :=\n        [ { name := "order_id", type := .int64 },\n'
     '          { name := "is_valid", type := .bool },\n          { name := "created_at", type := .timestamp },\n'
     '          { name := "payload", type := .json },\n          { name := "location", type := .geography } ] } ]',
     {"valid_orders": f"SELECT order_id FROM {ORDERS} WHERE is_valid = TRUE"},
     "raw.orders is declared with the columns order_id INT64, is_valid BOOL, created_at TIMESTAMP, payload JSON and location GEOGRAPHY; "
     "mart.valid_orders selects the INT64 column under a filter on the BOOL column (`SELECT order_id FROM ... WHERE is_valid = TRUE`). "
     "The three other columns are not used; every type has a value semantics, so all five columns are in the model and none is left out.", DELIVERED),
]
FINE = ('def fineTimes : List Table :=\n  [ { table := "flowtract-fixture.raw.orders"\n      columns :=\n        [ { name := "order_id", type := .int64 },\n'
        '          { name := "at", type := .timestamp, params := [12] } ] } ]')
COMBINED_CASES += [
    (f"finer-timestamp-{name}", "fineTimes", FINE if name == "not-read" else None, {"valid_orders": sql}, "raw.orders is declared with the columns order_id INT64 and at TIMESTAMP(12); " + what, outcome)
    for name, sql, what, outcome in [
        ("not-read", f"SELECT order_id FROM (SELECT * FROM {ORDERS})", "the statement reads order_id only, through a subquery that names every column.", DELIVERED),
        ("in-the-output", f"SELECT * FROM {ORDERS}", "the output is every column.", UNSUPPORTED),
        ("in-a-filter", f"SELECT order_id FROM {ORDERS} WHERE at IS NULL", "the filter asks whether the TIMESTAMP(12) is NULL.", UNSUPPORTED),
        ("in-distinct-rows", f"SELECT order_id FROM (SELECT DISTINCT * FROM {ORDERS})", "duplicates of whole rows are removed.", UNSUPPORTED),
    ]
]

# The statement that creates the table: settings, contracts and CREATE statements that BigQuery refuses at every run, beside the
# nearest ones that it accepts. The analyzer refuses some of them, a rule of the reading the others; both are 4.
SNAPSHOT = P + "mart.op_customer_snapshot"
CUSTOMERS = "`flowtract-fixture.staging.stg_customers`"
TIMES = "customer_id, TIMESTAMP '2024-01-01 00:00:00+00' AS ts, DATETIME '2024-01-01 00:00:00' AS dt, DATE '2024-01-01' AS d"


def bigquery(**settings):
    """The `bigquery` block of the Dataform table mart.valid_orders, with other compiled SQL if given."""
    def change(graph):
        for t in graph["tables"]:
            if t["target"]["name"] == "valid_orders":
                t["query"] = settings.pop("query", t["query"])
                t["preOps"] = settings.pop("preOps", [])
                if settings:
                    t["bigquery"] = settings
    return change


def create(columns, clauses, query):
    """The operation mart.op_customer_snapshot, whose own statement creates its table."""
    def change(graph):
        for o in graph["operations"]:
            if o["target"]["name"] == "op_customer_snapshot":
                o["queries"] = [f"CREATE OR REPLACE TABLE `flowtract-fixture.mart.op_customer_snapshot` {columns} {clauses} AS {query}"]
    return change


def makes_own(columns, clauses="", creation=None, name="valid_orders", **settings):
    """A Dataform table or incremental table: a statement before the query makes the table of the node if it is missing."""
    def change(graph):
        t = next(t for t in graph["tables"] if t["target"]["name"] == name)
        own = ".".join(t["target"][k] for k in ("database", "schema", "name"))
        t["preOps"] = [f"CREATE TABLE IF NOT EXISTS `{own}` ({columns}) {clauses}"]
        if creation:
            t["query"] = creation
        if t["type"] == "incremental":
            t["incrementalPreOps"] = t["preOps"]
        if settings:
            t["bigquery"] = settings
    return change


OWN_COLUMNS = "order_id INT64, customer_id INT64, amount_cents INT64"
OWN_QUERY = f"SELECT order_id, customer_id, amount_cents FROM {ORDERS} UNION ALL SELECT order_id, customer_id, amount_cents FROM `{VALID_ORDERS}` WHERE order_id < 10"
OWN_EVENTS = "event_id, order_id, event_type, occurred_at"
OWN_LOG = f"SELECT {OWN_EVENTS} FROM `{P}raw.order_events` UNION ALL SELECT {OWN_EVENTS} FROM `{P}staging.order_events_log` WHERE event_id < 10"
DAYS = f"SELECT order_id, ordered_at FROM {ORDERS}"
DAY_COLUMNS = "order_id INT64, ordered_at TIMESTAMP"
FOUR = "customer_id, country, customer_id AS c3, country AS c4"
# (file name, change of the compile result, target, what was changed, outcome)
SETTING_CASES = [
    ("cluster-by-reserved-word.json", bigquery(query=f"SELECT order_id AS `group` FROM {ORDERS}", clusterBy=["group"]),
     VALID_ORDERS, "mart.valid_orders is clustered by `group`, written without backquotes.", UNSUPPORTED),
    ("cluster-by-reserved-word-quoted.json", bigquery(query=f"SELECT order_id AS `group` FROM {ORDERS}", clusterBy=["`group`"]),
     VALID_ORDERS, "The same with backquotes in the setting.", DELIVERED),
    ("partition-by-select-word.json", bigquery(query=f"SELECT ordered_at AS `select` FROM {ORDERS}", partitionBy="DATE(select)"),
     VALID_ORDERS, "mart.valid_orders is partitioned by a reserved word without backquotes.", UNSUPPORTED),
    ("semicolon-with-pre-operation.json", bigquery(query=f"SELECT order_id FROM {ORDERS};\n", preOps=["DECLARE cutoff INT64 DEFAULT 0;"]),
     VALID_ORDERS, "The query of mart.valid_orders ends with a semicolon, and a statement is sent before it.", DELIVERED),
    ("semicolon-alone.json", bigquery(query=f"SELECT order_id FROM {ORDERS};\n"),
     VALID_ORDERS, "The same query without another statement.", DELIVERED),
    ("create-five-clustering-columns.json", create("", "CLUSTER BY customer_id, country, c3, c4, c5", f"SELECT {FOUR}, customer_id AS c5 FROM {CUSTOMERS}"),
     SNAPSHOT, "The operation creates a table with five clustering columns.", UNSUPPORTED),
    ("create-four-clustering-columns.json", create("", "CLUSTER BY customer_id, country, c3, c4", f"SELECT {FOUR} FROM {CUSTOMERS}"),
     SNAPSHOT, "The same with four, the most BigQuery allows.", DELIVERED),
    ("create-clustered-by-array.json", create("", "CLUSTER BY ids", f"SELECT [customer_id] AS ids FROM {CUSTOMERS}"),
     SNAPSHOT, "The operation creates a table clustered by an ARRAY column.", UNSUPPORTED),
    ("create-partitioned-by-string.json", create("", "PARTITION BY country", f"SELECT country FROM {CUSTOMERS}"),
     SNAPSHOT, "The operation creates a table partitioned by a STRING column.", UNSUPPORTED),
    ("create-partitioned-by-date-of-timestamp.json", create("", "PARTITION BY DATE(ts)", f"SELECT {TIMES} FROM {CUSTOMERS}"),
     SNAPSHOT, "The operation creates a table partitioned by the day of a TIMESTAMP column.", DELIVERED),
    ("create-partitioned-by-timestamp-month.json", create("", "PARTITION BY TIMESTAMP_TRUNC(ts, MONTH)", f"SELECT {TIMES} FROM {CUSTOMERS}"),
     SNAPSHOT, "The operation creates a table partitioned by the month of a TIMESTAMP column.", DELIVERED),
    ("create-partitioned-by-datetime-hour.json", create("", "PARTITION BY DATETIME_TRUNC(dt, HOUR)", f"SELECT {TIMES} FROM {CUSTOMERS}"),
     SNAPSHOT, "The operation creates a table partitioned by the hour of a DATETIME column.", DELIVERED),
    ("create-partitioned-by-date-year.json", create("", "PARTITION BY DATE_TRUNC(d, YEAR)", f"SELECT {TIMES} FROM {CUSTOMERS}"),
     SNAPSHOT, "The operation creates a table partitioned by the year of a DATE column.", DELIVERED),
    ("create-partitioned-by-integer-range.json", create("", "PARTITION BY RANGE_BUCKET(customer_id, GENERATE_ARRAY(0, 100, 10))", f"SELECT {TIMES} FROM {CUSTOMERS}"),
     SNAPSHOT, "The operation creates a table partitioned by a range of an INT64 column.", DELIVERED),
    ("create-partitioned-by-timestamp-minute.json", create("", "PARTITION BY TIMESTAMP_TRUNC(ts, MINUTE)", f"SELECT {TIMES} FROM {CUSTOMERS}"),
     SNAPSHOT, "The operation creates a table partitioned by the minute, which is no unit of partitions.", UNSUPPORTED),
    ("create-partitioned-by-date-in-utc.json", create("", "PARTITION BY DATE(ts, 'UTC')", f"SELECT {TIMES} FROM {CUSTOMERS}"),
     SNAPSHOT, "The operation creates a table partitioned with a time zone, which BigQuery refuses.", UNSUPPORTED),
    ("partition-by-date-in-utc.json", bigquery(query=f"SELECT order_id, ordered_at AS ts FROM {ORDERS}", partitionBy="DATE(ts, 'UTC')"),
     VALID_ORDERS, "The same expression in the settings of mart.valid_orders.", UNSUPPORTED),
    ("partition-by-date-in-utc-before-statement.json", bigquery(query=f"SELECT order_id, ordered_at AS ts FROM {ORDERS}", partitionBy="DATE(ts, 'UTC')", preOps=["DECLARE x INT64 DEFAULT 1"]),
     VALID_ORDERS, "The same with a statement before the query.", UNSUPPORTED),
    ("create-partitioned-by-timestamp-day-in-utc.json", create("", "PARTITION BY TIMESTAMP_TRUNC(ts, DAY, 'UTC')", f"SELECT {TIMES} FROM {CUSTOMERS}"),
     SNAPSHOT, "The operation creates a table partitioned with a time zone, which BigQuery refuses.", UNSUPPORTED),
    ("partition-by-timestamp-day-in-utc.json", bigquery(query=f"SELECT order_id, ordered_at AS ts FROM {ORDERS}", partitionBy="TIMESTAMP_TRUNC(ts, DAY, 'UTC')"),
     VALID_ORDERS, "The same expression in the settings of mart.valid_orders.", UNSUPPORTED),
    ("partition-by-timestamp-day-in-utc-before-statement.json", bigquery(query=f"SELECT order_id, ordered_at AS ts FROM {ORDERS}", partitionBy="TIMESTAMP_TRUNC(ts, DAY, 'UTC')", preOps=["DECLARE x INT64 DEFAULT 1"]),
     VALID_ORDERS, "The same with a statement before the query.", UNSUPPORTED),
    ("create-not-null-array.json", create("(ids ARRAY<INT64> NOT NULL)", "", f"SELECT [customer_id] AS ids FROM {CUSTOMERS}"),
     SNAPSHOT, "The operation creates a table with NOT NULL on an ARRAY column.", UNSUPPORTED),
    ("create-not-null-array-field.json", create("(s STRUCT<ids ARRAY<INT64> NOT NULL>)", "", f"SELECT STRUCT([customer_id] AS ids) AS s FROM {CUSTOMERS}"),
     SNAPSHOT, "The same on an ARRAY field of a STRUCT.", UNSUPPORTED),
    ("create-duplicate-column.json", create("", "", f"SELECT customer_id, country AS CUSTOMER_ID FROM {CUSTOMERS}"),
     SNAPSHOT, "The query of the operation has two columns whose names differ in letter case only.", UNSUPPORTED),
    ("create-unnamed-column.json", create("", "", f"SELECT customer_id + 1 FROM {CUSTOMERS}"),
     SNAPSHOT, "The query of the operation has a column without a name.", UNSUPPORTED),
    ("create-key-on-array.json", create("(ids ARRAY<INT64>, PRIMARY KEY (ids) NOT ENFORCED)", "", f"SELECT [customer_id] AS ids FROM {CUSTOMERS}"),
     SNAPSHOT, "The operation creates a table whose primary key is an ARRAY column.", UNSUPPORTED),
    ("own-table-made-if-missing.json", makes_own(OWN_COLUMNS, creation=OWN_QUERY), VALID_ORDERS,
     "A statement before the query of mart.valid_orders makes the table if it is missing, and the query reads its old rows: runs with and without the table are told apart.", DELIVERED),
    ("own-incremental-table-made-if-missing.json", makes_own("event_id INT64, order_id INT64, event_type STRING, occurred_at TIMESTAMP", creation=OWN_LOG, name="order_events_log"), P + "staging.order_events_log",
     "The same in an incremental table whose full refresh is allowed: the full refresh of a table that is there has statements of its own.", DELIVERED),
    ("own-table-made-with-the-same-days.json", makes_own(DAY_COLUMNS, "PARTITION BY DATE(ordered_at)", DAYS, partitionBy="TIMESTAMP_TRUNC(ordered_at, DAY)"), VALID_ORDERS,
     "The statement before the query partitions by DATE(ordered_at), the setting by TIMESTAMP_TRUNC(ordered_at, DAY): the same partitions.", DELIVERED),
    ("own-table-made-with-other-partitions.json", makes_own(DAY_COLUMNS, "PARTITION BY DATE(ordered_at)", DAYS, partitionBy="TIMESTAMP_TRUNC(ordered_at, MONTH)"), VALID_ORDERS,
     "The same with the month in the setting: the first run fails.", UNSUPPORTED),
]


VIEW_COLUMNS = {"order_id": "int64", "customer_id": "int64", "amount_cents": "int64", "order_date": "date", "updated_at": "timestamp"}


def model(types=("int64", "int64", "int64"), code=None, keys=(), column=(), name="valid_orders", enforced=True, description=None, **config):
    """A dbt model with an enforced contract: the types of its columns, the constraints of the model and of its first column, more settings."""
    def change(manifest, compiled):
        n = manifest["nodes"]["model.shop." + name]
        n["config"].update(config)
        if enforced:
            n["config"]["contract"]["enforced"] = n["contract"]["enforced"] = True
            if not n["columns"]:
                like = next(iter(manifest["nodes"]["model.shop.valid_orders"]["columns"].values()))
                n["columns"] = {c: {**like, "name": c, "data_type": t} for c, t in VIEW_COLUMNS.items()}
            for c, t in zip(n["columns"].values(), types):
                c["data_type"] = t
        n["constraints"] = [constraint(**k) for k in keys]
        if column:
            next(iter(n["columns"].values()))["constraints"] = [constraint(**k) for k in column]
        if description is not None:
            n["description"] = description
        if code is not None:
            n["compiled_code"] = code
            for f in compiled.rglob(name + ".sql"):
                f.write_text(code, encoding="utf-8", newline="\n")
    return change


def constraint(type, columns=None, name=None, to=None, to_columns=()):
    k = {"type": type, "name": name, "expression": None, "warn_unenforced": True, "warn_unsupported": True, "to": to, "to_columns": list(to_columns)}
    return k if columns is None else {**k, "columns": columns}


def key(*columns, **more):
    return dict(type="primary_key", columns=list(columns), **more)


NOT_NULL = dict(type="not_null")
SELECTED = f"SELECT %s, customer_id, amount_cents FROM {ORDERS}"
STG = P + "staging.stg_orders"
STG_SELECTED = f"SELECT %s, customer_id, amount_cents, DATE '2026-01-01' AS order_date, TIMESTAMP '2026-01-01 00:00:00+00' AS updated_at FROM {ORDERS}"
# (directory name, change of the manifest, target, what was changed, outcome); the target reads external inputs only
DBT_CASES = [
    ("contract", model(), VALID_ORDERS, "The contract of mart.valid_orders is enforced (the control of the cases below).", DELIVERED),
    ("contract-primary-key", model(keys=[key("order_id")]), VALID_ORDERS, "The contract declares a primary key.", DELIVERED),
    ("contract-named-primary-key", model(keys=[key("order_id", name="pk")]), VALID_ORDERS, "The primary key has a name, which dbt writes before it.", UNSUPPORTED),
    ("contract-two-primary-keys", model(keys=[key("order_id"), key("customer_id")]), VALID_ORDERS, "The contract declares two primary keys.", UNSUPPORTED),
    ("contract-primary-key-of-model-and-column", model(keys=[key("customer_id")], column=[dict(type="primary_key")]), VALID_ORDERS, "One primary key stands at the model and one at a column.", UNSUPPORTED),
    ("contract-key-without-columns", model(keys=[key()]), VALID_ORDERS, "The primary key names no column.", UNSUPPORTED),
    ("contract-key-of-unknown-column", model(keys=[key("nothing")]), VALID_ORDERS, "The primary key names a column the table does not have.", UNSUPPORTED),
    ("contract-key-names-a-column-twice", model(keys=[key("order_id", "order_id")]), VALID_ORDERS, "The primary key names a column twice.", UNSUPPORTED),
    ("contract-key-on-float64", model(("float64", "int64", "int64"), SELECTED % "CAST(order_id AS FLOAT64) AS order_id", keys=[key("order_id")]), VALID_ORDERS, "The primary key is a FLOAT64 column.", UNSUPPORTED),
    ("contract-key-on-array", model(("array<int64>", "int64", "int64"), SELECTED % "[order_id] AS order_id", keys=[key("order_id")]), VALID_ORDERS, "The primary key is an ARRAY column.", UNSUPPORTED),
    ("contract-array", model(("array<int64>", "int64", "int64"), SELECTED % "[order_id] AS order_id"), VALID_ORDERS, "A column of the contract is an ARRAY.", DELIVERED),
    ("contract-not-null", model(column=[NOT_NULL]), VALID_ORDERS, "A column of the contract is NOT NULL.", DELIVERED),
    ("contract-not-null-twice", model(column=[NOT_NULL, NOT_NULL]), VALID_ORDERS, "The constraint not_null stands twice at one column.", UNSUPPORTED),
    ("contract-not-null-array", model(("array<int64>", "int64", "int64"), SELECTED % "[order_id] AS order_id", column=[NOT_NULL]), VALID_ORDERS, "An ARRAY column of the contract is NOT NULL.", UNSUPPORTED),
    ("contract-reference-without-dataset", model(keys=[dict(type="foreign_key", columns=["order_id"], to="r2", to_columns=["order_id"])]), VALID_ORDERS, "A foreign key references a table without a dataset.", UNSUPPORTED),
    ("contract-reference-to-view", model(keys=[dict(type="foreign_key", columns=["order_id"], to="`flowtract-fixture`.`staging`.`stg_orders`", to_columns=["order_id"])]), VALID_ORDERS, "A foreign key references a view of the project.", UNSUPPORTED),
    ("contract-reference-to-table-without-key", model(keys=[dict(type="foreign_key", columns=["order_id"], to="`flowtract-fixture`.`mart`.`customer_revenue`", to_columns=["customer_id"])]), VALID_ORDERS, "A foreign key references a table of the project that declares no primary key.", UNSUPPORTED),
    ("contract-reference-to-outside-table", model(keys=[dict(type="foreign_key", columns=["order_id"], to="`flowtract-fixture`.`raw`.`orders`", to_columns=["order_id"])]), VALID_ORDERS, "A foreign key references an external table: that it has a primary key is a premise to confirm.", DELIVERED),
    ("view-contract", model(name="stg_orders"), STG, "The contract of the view staging.stg_orders is enforced.", DELIVERED),
    ("view-contract-unknown-type", model(("varchar",), name="stg_orders"), STG, "The contract of the view gives a column the type varchar.", UNSUPPORTED),
    ("view-contract-misspelt-type", model(("int46",), name="stg_orders"), STG, "The contract of the view gives a column the type int46.", UNSUPPORTED),
    ("contract-length", model(("numeric(10,2)", "string(2)", "int64"), f"SELECT CAST(order_id AS NUMERIC) AS order_id, 'a' AS customer_id, amount_cents FROM {ORDERS}"), VALID_ORDERS,
     "Two columns of the contract have a precision and a length; the query has a NUMERIC and a STRING. dbt compares neither.", DELIVERED),
    ("contract-length-of-another-type", model(("numeric(10,2)", "int64", "int64")), VALID_ORDERS, "The contract says NUMERIC(10,2) and the query INT64.", UNSUPPORTED),
    ("contract-more-columns-in-the-query", model(("numeric(3,1)", "int64", "int64"), SELECTED % "NUMERIC '1.5' AS order_id, order_id AS other"), VALID_ORDERS,
     "The query has a column more than the contract, one column of which has a precision.", UNSUPPORTED),
    ("contract-star", model(code=f"SELECT * FROM {ORDERS}"), VALID_ORDERS, "The query is SELECT * of a table with more columns than the contract.", UNSUPPORTED),
    ("contract-name-in-other-letters", model(code=f"SELECT order_id, customer_id, amount_cents AS Amount_Cents FROM {ORDERS}"), VALID_ORDERS,
     "A column of the query has the name of the contract in other letters (upper and lower case).", UNSUPPORTED),
    ("contract-other-order", model(code=f"SELECT amount_cents, order_id, customer_id FROM {ORDERS}"), VALID_ORDERS, "The query has the columns of the contract in another order.", DELIVERED),
    ("contract-pipe-drop", model(code=f"FROM {ORDERS} |> SELECT order_id, customer_id, amount_cents, order_id AS other |> DROP other"), VALID_ORDERS,
     "The query drops its fourth column with a pipe operator.", DELIVERED),
    ("contract-pipe-more-columns", model(code=f"FROM {ORDERS} |> SELECT order_id, customer_id, amount_cents, order_id AS other"), VALID_ORDERS, "The same without the DROP.", UNSUPPORTED),
    ("view-contract-name-in-other-letters", model(code=STG_SELECTED % "order_id AS Order_Id", name="stg_orders"), STG, "A column of the view has the name of the contract in other letters.", UNSUPPORTED),
    ("view-contract-semicolon", model(code=STG_SELECTED % "order_id" + ";", name="stg_orders"), STG,
     "The query of a view under a contract ends with a semicolon; dbt puts it into parentheses to compare the columns.", UNSUPPORTED),
    ("view-contract-array", model(("array<int64>",), STG_SELECTED % "[order_id] AS order_id", name="stg_orders"), STG, "A column of the view and of its contract is an ARRAY<INT64>.", DELIVERED),
    ("view-contract-array-of-another-type", model(("array<float64>",), STG_SELECTED % "[order_id] AS order_id", name="stg_orders"), STG, "The contract says ARRAY<FLOAT64>, the view has ARRAY<INT64>.", UNSUPPORTED),
    ("view-contract-struct", model(("struct<b int64, a string(3)>",), STG_SELECTED % "STRUCT('x' AS a, order_id AS b) AS order_id", name="stg_orders"), STG,
     "The contract has the fields of a STRUCT in another order, one with a length; dbt compares the fields by name.", DELIVERED),
    ("view-contract-struct-with-another-field", model(("struct<b int64>",), STG_SELECTED % "STRUCT(order_id AS a) AS order_id", name="stg_orders"), STG, "A field of a STRUCT has another name in the contract.", UNSUPPORTED),
    ("description-with-emoji", model(enforced=False, persist_docs={"relation": True}, description="orders \U0001F4E6"), VALID_ORDERS, "The description of mart.valid_orders has an emoji, and persist_docs writes it.", UNSUPPORTED),
    ("description-written", model(enforced=False, persist_docs={"relation": True}, description="orders \u6ce8\u6587"), VALID_ORDERS, "The same with other characters.", DELIVERED),
    ("own-table-made-by-a-hook", model(enforced=False, code=OWN_QUERY, **{"pre-hook": [{"sql": f"CREATE TABLE IF NOT EXISTS `{VALID_ORDERS}` ({OWN_COLUMNS})", "transaction": True, "index": None}]}), VALID_ORDERS,
     "A pre-hook of mart.valid_orders makes its table if it is missing, and the query reads its old rows.", DELIVERED),
    ("cluster-by-reserved-word", model(enforced=False, cluster_by=["group"]), VALID_ORDERS, "The model is clustered by `group`, written without backquotes.", UNSUPPORTED),
    ("partition-field-in-backquotes", model(enforced=False, code=f"SELECT DATE(ordered_at) AS day, order_id FROM {ORDERS}", partition_by={"field": "`day`", "data_type": "date"}), VALID_ORDERS, "The field of partition_by is written in backquotes.", DELIVERED),
]

# Contract cases: (directory name, Lean constant of the contracts, compiled SQL of mart.valid_orders, what, outcome).
# The declaration of raw.orders is the one of the fixture. The functions exist in BigQuery ML; the models are fictional.
CONTRACTS = """open Flowtract.GoogleSql.Core in
def predict : Contract :=
  { callee := { fn := "ML.PREDICT", model := some "flowtract-fixture.ml.a" }, form := .rowwise [.int64, .int64] [("low", .float64), ("high", .float64)]
    inputs := ["customer_id", "amount_cents"], placement := some .before, rows := { min := 1, max := some 1 } }

open Flowtract.GoogleSql.Core in
def predictWithoutPlace : Contract :=
  { callee := { fn := "ML.PREDICT", model := some "flowtract-fixture.ml.a" }, form := .rowwise [.int64, .int64] [("low", .float64), ("high", .float64)]
    inputs := ["customer_id", "amount_cents"] }

open Flowtract.GoogleSql.Core in
def otherOutput : Contract :=
  { callee := { fn := "ML.GENERATE_EMBEDDING", model := some "flowtract-fixture.ml.a" }, form := .rowwise [.int64] [("other", .float64)]
    inputs := ["customer_id"], placement := some .before }

open Flowtract.GoogleSql.Core in
def sameLastName : Contract :=
  { callee := { fn := "AI.PREDICT", model := some "flowtract-fixture.ml.a" }, form := .rowwise [.int64] [("other", .float64)]
    inputs := ["customer_id"], placement := some .before }

open Flowtract.GoogleSql.Core in
def predictTable : Contract :=
  { callee := { fn := "ML.PREDICT", model := some "flowtract-fixture.ml.a" }, form := .table [.int64, .int64] [("low", .float64), ("high", .float64)]
    inputs := ["customer_id", "amount_cents"], placement := some .before }
"""
CONTRACT_LISTS = {"onePredict": "predict", "withoutPlace": "predictWithoutPlace", "twoFunctions": "predict, otherOutput",
                  "sameLastNames": "predict, sameLastName", "placedTable": "predictTable"}
MODEL = "MODEL `flowtract-fixture.ml.a`"
CONTRACT_CASES = [
    ("contract-columns-passed-through", "onePredict",
     f"SELECT * FROM ML.PREDICT({MODEL}, (SELECT order_id, amount_cents, customer_id FROM {ORDERS}))",
     "The contract of ML.PREDICT names two input columns and states that the new columns come first; the call hands over the two in another order "
     "and one column more, and the output is every column.", DELIVERED),
    ("contract-column-missing", "onePredict", f"SELECT low FROM ML.PREDICT({MODEL}, (SELECT order_id, amount_cents FROM {ORDERS}))",
     "The call does not hand over a column the contract names.", UNSUPPORTED),
    ("contract-column-of-another-type", "onePredict",
     f"SELECT low FROM ML.PREDICT({MODEL}, (SELECT customer_id, is_cancelled AS amount_cents FROM {ORDERS}))",
     "The call hands over a column of the right name and another type.", UNSUPPORTED),
    ("contract-without-placement", "withoutPlace", f"SELECT low FROM ML.PREDICT({MODEL}, (SELECT customer_id, amount_cents FROM {ORDERS}))",
     "The contract does not state whether the new columns come before or after the input columns; the statement reads the result by name.", DELIVERED),
    ("contract-without-placement-star", "withoutPlace", f"SELECT * FROM ML.PREDICT({MODEL}, (SELECT customer_id, amount_cents FROM {ORDERS}))",
     "The same contract; the output of the statement has the columns in the order the contract does not state.", UNSUPPORTED),
    ("contract-unknown-options", "onePredict",
     f"SELECT low FROM ML.PREDICT({MODEL}, (SELECT customer_id, amount_cents FROM {ORDERS}), STRUCT(0.5 AS threshold))",
     "The call has an option the contract does not state.", UNSUPPORTED),
    ("contracts-sharing-a-model", "twoFunctions", f"SELECT low FROM ML.PREDICT({MODEL}, (SELECT customer_id, amount_cents FROM {ORDERS}))",
     "Two functions have contracts for one model with different output columns; the statement calls one of them.", DELIVERED),
    ("contracts-sharing-a-model-in-one-statement", "twoFunctions",
     f"SELECT a.low FROM ML.PREDICT({MODEL}, (SELECT customer_id, amount_cents FROM {ORDERS})) AS a "
     f"JOIN ML.GENERATE_EMBEDDING({MODEL}, (SELECT customer_id FROM {ORDERS})) AS b ON a.customer_id = b.customer_id",
     "The same contracts; the statement calls both functions.", DELIVERED),
    ("contracts-with-one-last-name", "sameLastNames", f"SELECT low FROM ML.PREDICT({MODEL}, (SELECT customer_id, amount_cents FROM {ORDERS}))",
     "ML.PREDICT and AI.PREDICT have contracts for one model with different output columns; the statement calls the first.", DELIVERED),
    ("contract-column-named-like-an-output", "onePredict",
     f"SELECT low FROM ML.PREDICT({MODEL}, (SELECT customer_id, amount_cents, order_id AS high FROM {ORDERS}))",
     "The call hands over one column more, with the name of an output column of the contract.", UNSUPPORTED),
    ("contract-placement-of-a-table-function", "placedTable", f"SELECT low FROM ML.PREDICT({MODEL}, (SELECT customer_id, amount_cents FROM {ORDERS}))",
     "The contract states a place of the new columns although its form is not row by row, so that the statement has no effect.", INPUT),
]

# Bundle cases: (directory name, what, outcome). Real Dataform artifact, target mart.valid_orders.
BUNDLE_CASES = [
    ("other-module", "The analyzer module has one more custom section (`ft`, empty) at its end: the same code, another SHA-256.", FAILED),
]


def lean_source():
    body = "\n\n".join([d for _, _, d, _, _ in PROJECT_CASES if d] + [d for _, _, d, _, _, _ in COMBINED_CASES if d]
                       + [CONTRACTS] + [f"def {n} : List Flowtract.GoogleSql.Core.Contract := [{l}]" for n, l in CONTRACT_LISTS.items()])
    return ("import Flowtract.Schema\nimport Flowtract.GoogleSql.Core.Contract\n\n/-!\nSchema declarations and contracts of the project cases of `flowtract translate`"
            " (testdata/shop/tools/make_translate_cases.py).\nFictional; written by that script.\n-/\n\n"
            "namespace Cases\n\nopen Flowtract.Schema\n\n" + body + "\n\nend Cases\n")


def write_artifact(path, graph_text, queries):
    """The real compile result with the compiled SQL of the tables named replaced."""
    graph = json.loads(graph_text)
    left = dict(queries)
    for t in graph["tables"]:
        if t["target"]["name"] in left:
            t["query"] = left.pop(t["target"]["name"])
    assert not left, path
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(graph, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")


def write_cases(out, formal, bundle):
    if out.exists() and any(out.iterdir()):
        sys.exit(f"{out} exists and is not empty")
    graph_text = (REAL / "dataform" / "compile.json").read_text(encoding="utf-8")
    (out / "dataform").mkdir(parents=True)
    for name, queries, _, _, _ in SQL_CASES:
        write_artifact(out / "dataform" / name, graph_text, queries)
    for name, change, _, _, _ in SETTING_CASES:
        graph = json.loads(graph_text)
        change(graph)
        (out / "dataform" / name).write_text(json.dumps(graph, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    for name, change, _, _, _ in DBT_CASES:
        d = out / "dbt" / name
        shutil.copytree(REAL / "dbt" / "creation", d)
        manifest = json.loads((d / "manifest.json").read_text(encoding="utf-8"))
        change(manifest, d / "compiled")
        (d / "manifest.json").write_text(json.dumps(manifest) + "\n", encoding="utf-8", newline="\n")
    if formal is not None:
        lean = out / "lean"
        lean.mkdir()
        lakefile = ('name = "translate-cases"\ndefaultTargets = ["Cases"]\n\n[[lean_lib]]\nname = "Cases"\n\n[[require]]\nname = "flowtract-formal"\npath = '
                    + json.dumps(formal.resolve().as_posix()) + "\n")
        toolchain = (formal / "lean-toolchain").read_text(encoding="utf-8")

        def lean_project(d):
            (d / "Cases.lean").write_text(lean_source(), encoding="utf-8", newline="\n")
            (d / "lakefile.toml").write_text(lakefile, encoding="utf-8", newline="\n")
            (d / "lean-toolchain").write_text(toolchain, encoding="utf-8", newline="\n")

        lean_project(lean)
        projects = [(out / "project" / name, constant, None) for name, constant, _, _, _ in PROJECT_CASES]
        for name, constant, _, queries, _, _ in COMBINED_CASES:
            projects.append((out / "combined" / name, constant, None))
            write_artifact(out / "combined" / name / "compile.json", graph_text, queries)
        for name, contracts, sql, _, _ in CONTRACT_CASES:
            projects.append((out / "combined" / name, "asFixture", contracts))
            write_artifact(out / "combined" / name / "compile.json", graph_text, {"valid_orders": sql})
        for d, constant, contracts in projects:
            d.mkdir(parents=True, exist_ok=True)
            schemas = f'schemas = "Cases.{constant}"\n' if constant else ""
            if contracts:
                schemas += f'contracts = "Cases.{contracts}"\n'
            (d / "flowtract.toml").write_text(f'[catalog]\nroots = ["Cases"]\nlib = ".lake/build/lib/lean"\nsrc = "."\n{schemas}', encoding="utf-8", newline="\n")
            lean_project(d)
    if bundle is not None:
        d = out / "bundle" / "other-module"
        d.mkdir(parents=True)
        module = (bundle / "flowtract_analyzer.wasm").read_bytes()
        # a custom section: id 0, 3 bytes: a name of 2 bytes, no content
        (d / "flowtract_analyzer.wasm").write_bytes(module + b"\x00\x03\x02ft")
        shutil.copyfile(bundle / "flowtract_analyzer.desc", d / "flowtract_analyzer.desc")


def write_list():
    rows = ["# Cases of `flowtract translate`", "",
            "Written by `python testdata/shop/tools/make_translate_cases.py --list`. Do not edit by hand; change the",
            "script and run it again. `scripts/check_translate.py` runs every case and compares the exit code with",
            "this list.", "",
             "Classes that no case here reaches, because no input from outside produces them: a typing failure of the",
             "translated closure and an empty output list (both a failure of the tool, 5, by the specification).", "",
            "*Outcome* is the outcome and exit code of `flowtract translate --framework ... --dialect googlesql",
            "--engine bigquery --project ... --target ...` for the case. It is what the translator of the formal",
            "specification answered when the list was last updated, not a decision made here. Exit code 0 means",
            "that the compiled SQL was converted into the formal model; **it is never a verification result**.",
            "A failure of the tool (5) is never a statement about the SQL.", "",
            "## Real artifacts", "",
            "Every node of the real artifacts (`artifacts/real/dataform/compile.json`; `artifacts/real/dbt/creation`,",
            "`incremental` and `full-refresh`) as the target, and one name that no node has, with the fixture project",
            "of the framework (`dataform/flowtract`, `dbt/flowtract`) as `--project`.", "",
            "| Case | Target | Outcome |", "| --- | --- | --- |"]
    rows += [f"| `real/{fw}` | `{t}` | {o} |" for fw, t, o in REAL_TARGETS]
    rows += ["", "## Dataform compile results with replaced SQL", "",
             "Derived from `artifacts/real/dataform/compile.json` by replacing the compiled SQL (`query`) of the tables",
             "named; everything else, the declared dependencies included, is unchanged. **None of these files is the",
             "output of Dataform.** Read with the fixture project `dataform/flowtract`.", "",
             "| Case | What was changed | Target | Outcome |", "| --- | --- | --- | --- |"]
    rows += [f"| `dataform/{n}` | {w} | `{t}` | {o} |" for n, _, t, w, o in SQL_CASES]
    rows += ["", "## Dataform compile results with other settings or operations", "",
             "As above; what was replaced is a setting of mart.valid_orders or the statement of the operation",
             "mart.op_customer_snapshot, which creates its table itself.", "",
             "| Case | What was changed | Target | Outcome |", "| --- | --- | --- | --- |"]
    rows += [f"| `dataform/{n}` | {w} | `{t}` | {o} |" for n, _, t, w, o in SETTING_CASES]
    rows += ["", "## dbt compile results with other settings", "",
             "Derived from `artifacts/real/dbt/creation/` by replacing the contract, the settings or the compiled SQL of one",
             "model. **None of these is the output of dbt.** Read with the fixture project `dbt/flowtract`; the targets",
             "need no other compile result.", "",
             "| Case | What was changed | Target | Outcome |", "| --- | --- | --- | --- |"]
    rows += [f"| `dbt/{n}/` | {w} | `{t}` | {o} |" for n, _, t, w, o in DBT_CASES]
    rows += ["", "## Projects with other schema declarations", "",
             "The real Dataform artifact, read with a generated Lean project whose `flowtract.toml` names another",
             "schema constant. Fictional declarations written by the script.", "",
             "| Case | What the project declares | Target | Outcome |", "| --- | --- | --- | --- |"]
    rows += [f"| `project/{n}/` | {w} | `{VALID_ORDERS}` | {o} |" for n, _, _, w, o in PROJECT_CASES]
    rows += ["", "## Projects with other schema declarations and replaced SQL", "",
             "A generated Lean project as above, together with a Dataform compile result derived from the real one by",
             "replacing the compiled SQL of mart.valid_orders (`compile.json` in the directory of the case).", "",
             "| Case | What the project declares and what the SQL is | Target | Outcome |", "| --- | --- | --- | --- |"]
    rows += [f"| `combined/{n}/` | {w} | `{VALID_ORDERS}` | {o} |" for n, _, _, _, w, o in COMBINED_CASES]
    rows += ["", "## Projects with contracts and replaced SQL", "",
             "As above; the project also declares contracts of external processing (`contracts` in `flowtract.toml`).", "",
             "| Case | What the contract and the call are | Target | Outcome |", "| --- | --- | --- | --- |"]
    rows += [f"| `combined/{n}/` | {w} | `{VALID_ORDERS}` | {o} |" for n, _, _, w, o in CONTRACT_CASES]
    rows += ["", "## Other analyzer bundles", "",
             "The real Dataform artifact and the fixture project, with an analyzer bundle named at run time",
             "(`flowtract-dev translate --analyzer-bundle`; the product has no such option). **The module of such a",
             "case is not a build of the analyzer.** The files of a bundle named at run time are compared with the",
             "ones the program was built from and are never run (the analyzer module is compiled to machine code",
             "when the program is built): the failure of such a case is the answer of the shell to a bundle that is",
             "not the one of its build, before the translator is asked. That the translator itself refuses a",
             "program built from another module is a definition of the specification (`Translate.bundleFault?`)",
             "and is reached by no case here, because it would need a program built from another module.", "",
             "| Case | What differs | Target | Outcome |", "| --- | --- | --- | --- |"]
    rows += [f"| `bundle/{n}/` | {w} | `{VALID_ORDERS}` | {o} |" for n, w, o in BUNDLE_CASES]
    LIST.write_text("\n".join(rows) + "\n", encoding="utf-8", newline="\n")


def unused_columns():
    """For scripts/check_translate.py: the case of the unused columns, the columns left out of the model and those in it."""
    return f"combined/{COMBINED_CASES[0][0]}/", (list(UNUSED_COLUMNS), list(MODEL_COLUMNS))


def main():
    if sys.version_info < (3, 10):
        print("this script needs Python 3.10 or later (it uses Path.write_text(newline=...)); found Python " + sys.version.split()[0])
        return 2
    sys.stdout.reconfigure(errors="replace")
    args = sys.argv[1:]
    if args == ["--list"]:
        write_list()
        return 0
    if not args or args[0].startswith("--"):
        print(__doc__)
        return 2
    out, formal, bundle = Path(args[0]), None, None
    rest = args[1:]
    while rest:
        if len(rest) < 2 or rest[0] not in ("--formal", "--bundle"):
            print(__doc__)
            return 2
        if rest[0] == "--formal":
            formal = Path(rest[1])
        else:
            bundle = Path(rest[1])
        rest = rest[2:]
    write_cases(out, formal, bundle)
    return 0


if __name__ == "__main__":
    sys.exit(main())
