# Cases of `flowtract translate`

Written by `python testdata/shop/tools/make_translate_cases.py --list`. Do not edit by hand; change the
script and run it again. `scripts/check_translate.py` runs every case and compares the exit code with
this list.

Classes that no case here reaches, because no input from outside produces them: a typing failure of the
translated closure and an empty output list (both a failure of the tool, 5, by the specification).

*Outcome* is the outcome and exit code of `flowtract translate --framework ... --dialect googlesql
--engine bigquery --project ... --target ...` for the case. It is what the translator of the formal
specification answered when the list was last updated, not a decision made here. Exit code 0 means
that the compiled SQL was converted into the formal model; **it is never a verification result**.
A failure of the tool (5) is never a statement about the SQL.

## Real artifacts

Every node of the real artifacts (`artifacts/real/dataform/compile.json`; `artifacts/real/dbt/creation`,
`incremental` and `full-refresh`) as the target, and one name that no node has, with the fixture project
of the framework (`dataform/flowtract`, `dbt/flowtract`) as `--project`.

| Case | Target | Outcome |
| --- | --- | --- |
| `real/dataform` | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `real/dataform` | `flowtract-fixture.mart.orders_current` | delivered (0) |
| `real/dataform` | `flowtract-fixture.staging.order_events_log` | delivered (0) |
| `real/dataform` | `flowtract-fixture.staging.stg_customers` | delivered (0) |
| `real/dataform` | `flowtract-fixture.staging.stg_orders` | delivered (0) |
| `real/dataform` | `flowtract-fixture.mart.daily_revenue_mv` | delivered (0) |
| `real/dataform` | `flowtract-fixture.mart.disabled_table` | unusable input (3) |
| `real/dataform` | `flowtract-fixture.mart.events_incremental_ops` | delivered (0) |
| `real/dataform` | `flowtract-fixture.mart.events_insert_overwrite` | delivered (0) |
| `real/dataform` | `flowtract-fixture.mart.events_merge_predicates` | delivered (0) |
| `real/dataform` | `flowtract-fixture.mart.events_partitioned` | delivered (0) |
| `real/dataform` | `flowtract-fixture.mart.events_protected` | delivered (0) |
| `real/dataform` | `flowtract-fixture.mart.jit_event_summary` | unsupported (4) |
| `real/dataform` | `flowtract-fixture.mart.js_defined_table` | delivered (0) |
| `real/dataform` | `flowtract-fixture.mart.orders_with_ops` | delivered (0) |
| `real/dataform` | `flowtract-fixture.mart.op_customer_snapshot` | delivered (0) |
| `real/dataform` | `flowtract-fixture.staging.op_purge_old_events` | unsupported (4) |
| `real/dataform` | `flowtract-fixture.assertions.mart_orders_with_ops_assertions_uniqueKey_0` | unsupported (4) |
| `real/dataform` | `flowtract-fixture.assertions.mart_orders_with_ops_assertions_rowConditions` | unsupported (4) |
| `real/dataform` | `flowtract-fixture.mart.order_ids_seen` | delivered (0) |
| `real/dataform` | `flowtract-fixture.mart.shipped_events` | delivered (0) |
| `real/dataform` | `flowtract-fixture.mart.daily_revenue_ambiguous` | unsupported (4) |
| `real/dataform` | `flowtract-fixture.mart.customer_revenue` | delivered (0) |
| `real/dataform` | `flowtract-fixture.mart.daily_revenue` | delivered (0) |
| `real/dataform` | `flowtract-fixture.mart.event_type_counts` | delivered (0) |
| `real/dataform` | `flowtract-fixture.assertions.assert_revenue_not_negative` | unsupported (4) |
| `real/dbt` | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `real/dbt` | `flowtract-fixture.mart.events_since_cutoff` | delivered (0) |
| `real/dbt` | `flowtract-fixture.mart.orders_current` | delivered (0) |
| `real/dbt` | `flowtract-fixture.staging.order_events_log` | delivered (0) |
| `real/dbt` | `flowtract-fixture.staging.stg_customers` | delivered (0) |
| `real/dbt` | `flowtract-fixture.staging.stg_orders` | delivered (0) |
| `real/dbt` | `model.shop.eph_recent_orders` | unsupported (4) |
| `real/dbt` | `flowtract-fixture.mart.events_always_rebuilt` | delivered (0) |
| `real/dbt` | `flowtract-fixture.mart.events_insert_overwrite` | delivered (0) |
| `real/dbt` | `flowtract-fixture.mart.events_microbatch` | delivered (0) |
| `real/dbt` | `flowtract-fixture.mart.events_partitioned` | delivered (0) |
| `real/dbt` | `flowtract-fixture.mart.events_protected` | delivered (0) |
| `real/dbt` | `flowtract-fixture.mart.events_protected_flag_branch` | unsupported (4) |
| `real/dbt` | `flowtract-fixture.mart.orders_expression_key` | unsupported (4) |
| `real/dbt` | `flowtract-fixture.mart.orders_flag_table` | unsupported (4) |
| `real/dbt` | `flowtract-fixture.mart.orders_merge_columns` | delivered (0) |
| `real/dbt` | `flowtract-fixture.mart.orders_string_key` | delivered (0) |
| `real/dbt` | `flowtract-fixture.mart.orders_via_ephemeral` | delivered (0) |
| `real/dbt` | `flowtract-fixture.mart.orders_with_hooks` | delivered (0) |
| `real/dbt` | `flowtract-fixture.mart.orders_snapshot` | delivered (0) |
| `real/dbt` | `flowtract-fixture.raw.country_names` | unusable input (3) |
| `real/dbt` | `operation.shop.shop-on-run-start-0` | unsupported (4) |
| `real/dbt` | `operation.shop.shop-on-run-end-0` | unsupported (4) |
| `real/dbt` | `test.shop.unique_orders_merge_columns_order_id.2155999efe` | unsupported (4) |
| `real/dbt` | `test.shop.not_null_orders_merge_columns_order_id.649fc20f3e` | unsupported (4) |
| `real/dbt` | `unit_test.shop.order_events_log.order_events_log_incremental_branch` | unsupported (4) |
| `real/dbt` | `unit_test.shop.order_events_log.order_events_log_creation_branch` | unsupported (4) |
| `real/dbt` | `flowtract-fixture.mart.py_order_counts` | unsupported (4) |
| `real/dbt` | `flowtract-fixture.mart.order_ids_seen` | delivered (0) |
| `real/dbt` | `flowtract-fixture.mart.shipped_events` | delivered (0) |
| `real/dbt` | `flowtract-fixture.mart.customer_revenue` | delivered (0) |
| `real/dbt` | `flowtract-fixture.mart.daily_revenue` | delivered (0) |
| `real/dbt` | `flowtract-fixture.mart.event_type_counts` | delivered (0) |
| `real/dbt` | `test.shop.assert_revenue_not_negative` | unsupported (4) |
| `real/dbt` | `flowtract-fixture.mart.no_such_table` | unusable input (3) |
| `real/dataform` | `flowtract-fixture.mart.no_such_table` | unusable input (3) |

## Dataform compile results with replaced SQL

Derived from `artifacts/real/dataform/compile.json` by replacing the compiled SQL (`query`) of the tables
named; everything else, the declared dependencies included, is unchanged. **None of these files is the
output of Dataform.** Read with the fixture project `dataform/flowtract`.

| Case | What was changed | Target | Outcome |
| --- | --- | --- | --- |
| `dataform/columns-reordered.json` | mart.valid_orders outputs an expression and columns in another order. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/safe-call.json` | mart.valid_orders calls a function in its SAFE form. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/two-nodes.json` | The table mart.daily_revenue reads the logical view staging.stg_orders, whose query cannot fail: a closure of two nodes. | `flowtract-fixture.mart.daily_revenue` | delivered (0) |
| `dataform/view-target.json` | The target is the logical view staging.stg_orders, whose query cannot fail; its closure holds no table. | `flowtract-fixture.staging.stg_orders` | delivered (0) |
| `dataform/view-may-fail.json` | The logical view staging.stg_orders computes amount_cents + 1 and ABS(amount_cents), which can fail: the table that reads the view evaluates it, and the errors are errors of that table. | `flowtract-fixture.mart.daily_revenue` | delivered (0) |
| `dataform/syntax-error.json` | The SQL of mart.valid_orders ends after WHERE. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dataform/unknown-column.json` | mart.valid_orders selects a column the declared schema does not have. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dataform/timestamp-read.json` | mart.valid_orders reads the TIMESTAMP column ordered_at in its filter. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/select-star.json` | mart.valid_orders outputs every column, the TIMESTAMP columns included. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/three-way-and.json` | The filter of mart.valid_orders is a conjunction of three conditions. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/unnamed-column.json` | mart.valid_orders outputs an expression without a name. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dataform/duplicate-column.json` | mart.valid_orders outputs two columns whose names differ in letter case only. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dataform/column-twice.json` | mart.valid_orders outputs one column under two names, and so does a subquery it joins. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/order-and-limit.json` | mart.valid_orders has ORDER BY and LIMIT. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/in-subquery.json` | mart.valid_orders uses `x IN (SELECT ...)` in its filter and in its output. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/array-subquery.json` | mart.valid_orders outputs `ARRAY(SELECT ...)` over a query without an order. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/array-subquery-ordered.json` | The same with ORDER BY inside the ARRAY. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/pipe-where-select.json` | mart.valid_orders is the SQL of the fixture written in pipe syntax: FROM, then WHERE, then SELECT. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/pipe-select-only.json` | mart.valid_orders in pipe syntax without the filter: FROM, then SELECT. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/pipe-select-then-where.json` | mart.valid_orders in pipe syntax with the filter after the SELECT (a filter over a projection). | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/pipe-two-where.json` | mart.valid_orders in pipe syntax with two WHERE operators (a filter over a filter). | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/pipe-aggregate.json` | mart.valid_orders in pipe syntax with the AGGREGATE operator. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/pipe-limit.json` | mart.valid_orders in pipe syntax with the LIMIT operator. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/typed-literals.json` | mart.valid_orders outputs literals, one of them a typed NULL. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/folded-safe-cast-host-zone.json` | The filter of mart.valid_orders asks whether a SAFE_CAST to TIMESTAMP of a text with a host-style time zone name is NULL (the analyzer folds the cast). | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dataform/folded-cast-chain-to-int64.json` | mart.valid_orders outputs an INT64 made by a chain of SAFE_CASTs through TIMESTAMP and STRING, with a host-style time zone name. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dataform/folded-cast-to-bool.json` | The filter of mart.valid_orders is an explicit cast of a text to BOOL, which the analyzer folds to a literal: one cast of a plain constant, a form that is accepted. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/folded-long-fraction.json` | mart.valid_orders outputs a SAFE_CAST to TIMESTAMP of a text with nine digits after the point of the second. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dataform/folded-long-fraction-array.json` | The filter of mart.valid_orders reads an array of DATETIME of which one text has seven digits after the point of the second. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dataform/folded-numeric-exponent.json` | mart.valid_orders outputs a SAFE_CAST to NUMERIC of 5e-10, written as a text. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dataform/folded-numeric-exponent-number.json` | mart.valid_orders outputs a cast to NUMERIC of the number 5e-10. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dataform/folded-casts-of-numbers.json` | mart.valid_orders outputs casts of numbers to BOOL and INT64. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/folded-offsets.json` | mart.valid_orders outputs constants of texts with offsets from UTC (BigQuery reads the first two and gives NULL for a zone name directly behind a date and for a blank between a time and an offset), and NaN. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/folded-lines.json` | mart.valid_orders outputs texts of two lines, written in a file whose lines end with CR LF (the text has LF). | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/folded-negative-zero.json` | mart.valid_orders outputs a negative zero as a text, which BigQuery writes with or without its sign, depending on the form. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dataform/folded-texts-beside-types.json` | mart.valid_orders outputs a JSON with an address and a date in its texts, and typed constants beside texts that begin like a date or a time. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/folded-values-that-agree.json` | mart.valid_orders outputs constants computed from texts that the model reads as the analyzer does. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/interval-of-nine-digits.json` | mart.valid_orders outputs INTERVAL values finer than a microsecond, as a literal and as a cast of a constant, and a quotient. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/interval-of-ten-digits.json` | mart.valid_orders outputs an INTERVAL literal with ten digits after the point of a second, which BigQuery refuses. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dataform/cast-format-time-zone.json` | mart.valid_orders outputs an INT64 cast from a TIMESTAMP formatted in a named time zone. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/system-time-as-of.json` | mart.valid_orders reads raw.orders FOR SYSTEM_TIME AS OF the current time; the project declares no such version. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dataform/timestamp-literal-factory-zone.json` | The filter of mart.valid_orders asks whether a TIMESTAMP literal with the zone name Factory is NULL. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dataform/undeclared-dependency.json` | mart.valid_orders reads raw.customers, a declared source that is not among its declared dependencies. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/declared-not-read.json` | mart.customer_revenue reads staging.stg_customers only; mart.valid_orders stays among its declared dependencies. | `flowtract-fixture.mart.customer_revenue` | delivered (0) |
| `dataform/declared-not-read-unsupported.json` | mart.daily_revenue reads no table; staging.stg_orders, which reads raw.orders FOR SYSTEM_TIME AS OF the current time and so is outside the supported range, stays among its declared dependencies. | `flowtract-fixture.mart.daily_revenue` | unsupported (4) |
| `dataform/unknown-table.json` | mart.valid_orders reads a table that is neither a node nor a declared source. | `flowtract-fixture.mart.valid_orders` | unusable input (3) |
| `dataform/table-name-case.json` | mart.valid_orders names raw.orders in another letter case. | `flowtract-fixture.mart.valid_orders` | unusable input (3) |
| `dataform/reads-itself.json` | mart.valid_orders reads its own table, which nothing makes before the query in the first run. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dataform/deep-expression.json` | mart.valid_orders outputs a sum of 30000 terms: the analyzer module exhausts its stack (a trap), under the fixed limits of the run. | `flowtract-fixture.mart.valid_orders` | failure of the tool (5) |

## Dataform compile results with other settings or operations

As above; what was replaced is a setting of mart.valid_orders or the statement of the operation
mart.op_customer_snapshot, which creates its table itself.

| Case | What was changed | Target | Outcome |
| --- | --- | --- | --- |
| `dataform/cluster-by-reserved-word.json` | mart.valid_orders is clustered by `group`, written without backquotes. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dataform/cluster-by-reserved-word-quoted.json` | The same with backquotes in the setting. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/partition-by-select-word.json` | mart.valid_orders is partitioned by a reserved word without backquotes. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dataform/semicolon-with-pre-operation.json` | The query of mart.valid_orders ends with a semicolon, and a statement is sent before it. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/semicolon-alone.json` | The same query without another statement. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/create-five-clustering-columns.json` | The operation creates a table with five clustering columns. | `flowtract-fixture.mart.op_customer_snapshot` | unsupported (4) |
| `dataform/create-four-clustering-columns.json` | The same with four, the most BigQuery allows. | `flowtract-fixture.mart.op_customer_snapshot` | delivered (0) |
| `dataform/create-clustered-by-array.json` | The operation creates a table clustered by an ARRAY column. | `flowtract-fixture.mart.op_customer_snapshot` | unsupported (4) |
| `dataform/create-partitioned-by-string.json` | The operation creates a table partitioned by a STRING column. | `flowtract-fixture.mart.op_customer_snapshot` | unsupported (4) |
| `dataform/create-partitioned-by-date-of-timestamp.json` | The operation creates a table partitioned by the day of a TIMESTAMP column. | `flowtract-fixture.mart.op_customer_snapshot` | delivered (0) |
| `dataform/create-partitioned-by-timestamp-month.json` | The operation creates a table partitioned by the month of a TIMESTAMP column. | `flowtract-fixture.mart.op_customer_snapshot` | delivered (0) |
| `dataform/create-partitioned-by-datetime-hour.json` | The operation creates a table partitioned by the hour of a DATETIME column. | `flowtract-fixture.mart.op_customer_snapshot` | delivered (0) |
| `dataform/create-partitioned-by-date-year.json` | The operation creates a table partitioned by the year of a DATE column. | `flowtract-fixture.mart.op_customer_snapshot` | delivered (0) |
| `dataform/create-partitioned-by-integer-range.json` | The operation creates a table partitioned by a range of an INT64 column. | `flowtract-fixture.mart.op_customer_snapshot` | delivered (0) |
| `dataform/create-partitioned-by-timestamp-minute.json` | The operation creates a table partitioned by the minute, which is no unit of partitions. | `flowtract-fixture.mart.op_customer_snapshot` | unsupported (4) |
| `dataform/create-partitioned-by-date-in-utc.json` | The operation creates a table partitioned with a time zone, which BigQuery refuses. | `flowtract-fixture.mart.op_customer_snapshot` | unsupported (4) |
| `dataform/partition-by-date-in-utc.json` | The same expression in the settings of mart.valid_orders. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dataform/partition-by-date-in-utc-before-statement.json` | The same with a statement before the query. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dataform/create-partitioned-by-timestamp-day-in-utc.json` | The operation creates a table partitioned with a time zone, which BigQuery refuses. | `flowtract-fixture.mart.op_customer_snapshot` | unsupported (4) |
| `dataform/partition-by-timestamp-day-in-utc.json` | The same expression in the settings of mart.valid_orders. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dataform/partition-by-timestamp-day-in-utc-before-statement.json` | The same with a statement before the query. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dataform/create-not-null-array.json` | The operation creates a table with NOT NULL on an ARRAY column. | `flowtract-fixture.mart.op_customer_snapshot` | unsupported (4) |
| `dataform/create-not-null-array-field.json` | The same on an ARRAY field of a STRUCT. | `flowtract-fixture.mart.op_customer_snapshot` | unsupported (4) |
| `dataform/create-duplicate-column.json` | The query of the operation has two columns whose names differ in letter case only. | `flowtract-fixture.mart.op_customer_snapshot` | unsupported (4) |
| `dataform/create-unnamed-column.json` | The query of the operation has a column without a name. | `flowtract-fixture.mart.op_customer_snapshot` | unsupported (4) |
| `dataform/create-key-on-array.json` | The operation creates a table whose primary key is an ARRAY column. | `flowtract-fixture.mart.op_customer_snapshot` | unsupported (4) |
| `dataform/own-table-made-if-missing.json` | A statement before the query of mart.valid_orders makes the table if it is missing, and the query reads its old rows: runs with and without the table are told apart. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/own-incremental-table-made-if-missing.json` | The same in an incremental table whose full refresh is allowed: the full refresh of a table that is there has statements of its own. | `flowtract-fixture.staging.order_events_log` | delivered (0) |
| `dataform/own-table-made-with-the-same-days.json` | The statement before the query partitions by DATE(ordered_at), the setting by TIMESTAMP_TRUNC(ordered_at, DAY): the same partitions. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dataform/own-table-made-with-other-partitions.json` | The same with the month in the setting: the first run fails. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |

## dbt compile results with other settings

Derived from `artifacts/real/dbt/creation/` by replacing the contract, the settings or the compiled SQL of one
model. **None of these is the output of dbt.** Read with the fixture project `dbt/flowtract`; the targets
need no other compile result.

| Case | What was changed | Target | Outcome |
| --- | --- | --- | --- |
| `dbt/contract/` | The contract of mart.valid_orders is enforced (the control of the cases below). | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dbt/contract-primary-key/` | The contract declares a primary key. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dbt/contract-named-primary-key/` | The primary key has a name, which dbt writes before it. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dbt/contract-two-primary-keys/` | The contract declares two primary keys. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dbt/contract-primary-key-of-model-and-column/` | One primary key stands at the model and one at a column. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dbt/contract-key-without-columns/` | The primary key names no column. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dbt/contract-key-of-unknown-column/` | The primary key names a column the table does not have. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dbt/contract-key-names-a-column-twice/` | The primary key names a column twice. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dbt/contract-key-on-float64/` | The primary key is a FLOAT64 column. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dbt/contract-key-on-array/` | The primary key is an ARRAY column. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dbt/contract-array/` | A column of the contract is an ARRAY. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dbt/contract-not-null/` | A column of the contract is NOT NULL. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dbt/contract-not-null-twice/` | The constraint not_null stands twice at one column. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dbt/contract-not-null-array/` | An ARRAY column of the contract is NOT NULL. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dbt/contract-reference-without-dataset/` | A foreign key references a table without a dataset. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dbt/contract-reference-to-view/` | A foreign key references a view of the project. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dbt/contract-reference-to-table-without-key/` | A foreign key references a table of the project that declares no primary key. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dbt/contract-reference-to-outside-table/` | A foreign key references an external table: that it has a primary key is a premise to confirm. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dbt/view-contract/` | The contract of the view staging.stg_orders is enforced. | `flowtract-fixture.staging.stg_orders` | delivered (0) |
| `dbt/view-contract-unknown-type/` | The contract of the view gives a column the type varchar. | `flowtract-fixture.staging.stg_orders` | unsupported (4) |
| `dbt/view-contract-misspelt-type/` | The contract of the view gives a column the type int46. | `flowtract-fixture.staging.stg_orders` | unsupported (4) |
| `dbt/contract-length/` | Two columns of the contract have a precision and a length; the query has a NUMERIC and a STRING. dbt compares neither. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dbt/contract-length-of-another-type/` | The contract says NUMERIC(10,2) and the query INT64. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dbt/contract-more-columns-in-the-query/` | The query has a column more than the contract, one column of which has a precision. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dbt/contract-star/` | The query is SELECT * of a table with more columns than the contract. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dbt/contract-name-in-other-letters/` | A column of the query has the name of the contract in other letters (upper and lower case). | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dbt/contract-other-order/` | The query has the columns of the contract in another order. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dbt/contract-pipe-drop/` | The query drops its fourth column with a pipe operator. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dbt/contract-pipe-more-columns/` | The same without the DROP. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dbt/view-contract-name-in-other-letters/` | A column of the view has the name of the contract in other letters. | `flowtract-fixture.staging.stg_orders` | unsupported (4) |
| `dbt/view-contract-semicolon/` | The query of a view under a contract ends with a semicolon; dbt puts it into parentheses to compare the columns. | `flowtract-fixture.staging.stg_orders` | unsupported (4) |
| `dbt/view-contract-array/` | A column of the view and of its contract is an ARRAY<INT64>. | `flowtract-fixture.staging.stg_orders` | delivered (0) |
| `dbt/view-contract-array-of-another-type/` | The contract says ARRAY<FLOAT64>, the view has ARRAY<INT64>. | `flowtract-fixture.staging.stg_orders` | unsupported (4) |
| `dbt/view-contract-struct/` | The contract has the fields of a STRUCT in another order, one with a length; dbt compares the fields by name. | `flowtract-fixture.staging.stg_orders` | delivered (0) |
| `dbt/view-contract-struct-with-another-field/` | A field of a STRUCT has another name in the contract. | `flowtract-fixture.staging.stg_orders` | unsupported (4) |
| `dbt/description-with-emoji/` | The description of mart.valid_orders has an emoji, and persist_docs writes it. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dbt/description-written/` | The same with other characters. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dbt/own-table-made-by-a-hook/` | A pre-hook of mart.valid_orders makes its table if it is missing, and the query reads its old rows. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `dbt/cluster-by-reserved-word/` | The model is clustered by `group`, written without backquotes. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `dbt/partition-field-in-backquotes/` | The field of partition_by is written in backquotes. | `flowtract-fixture.mart.valid_orders` | delivered (0) |

## Projects with other schema declarations

The real Dataform artifact, read with a generated Lean project whose `flowtract.toml` names another
schema constant. Fictional declarations written by the script.

| Case | What the project declares | Target | Outcome |
| --- | --- | --- | --- |
| `project/declared-as-the-fixture/` | The declaration of raw.orders of the fixture, alone (the control of the cases below). | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `project/no-declaration-of-the-source/` | No schema is declared for raw.orders, which mart.valid_orders reads. | `flowtract-fixture.mart.valid_orders` | unusable input (3) |
| `project/unknown-type-in-the-source/` | raw.orders is declared with one more column, of a type the analyzer does not know (`.other "FUTURETYPE"`). | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `project/column-missing-in-the-declaration/` | raw.orders is declared without the column amount_cents, which mart.valid_orders reads. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `project/declaration-not-a-literal/` | The schema constant is computed by a function and is not a literal. | `flowtract-fixture.mart.valid_orders` | unusable input (3) |
| `project/no-such-constant/` | `flowtract.toml` names a schema constant the project does not define. | `flowtract-fixture.mart.valid_orders` | unusable input (3) |
| `project/table-names-equal-up-to-case/` | Two tables are declared whose names differ in letter case only (raw.orders, raw.Orders). | `flowtract-fixture.mart.valid_orders` | unusable input (3) |
| `project/blank-table-name-part/` | A declared table has a name with a blank part (`flowtract-fixture. .customers`). | `flowtract-fixture.mart.valid_orders` | unusable input (3) |
| `project/declaration-nested-too-deep/` | raw.orders is declared with one more column, a STRUCT nested 33 times. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `project/no-schemas-key/` | `flowtract.toml` has no `schemas` key: the project declares no schemas. | `flowtract-fixture.mart.valid_orders` | unusable input (3) |

## Projects with other schema declarations and replaced SQL

A generated Lean project as above, together with a Dataform compile result derived from the real one by
replacing the compiled SQL of mart.valid_orders (`compile.json` in the directory of the case).

| Case | What the project declares and what the SQL is | Target | Outcome |
| --- | --- | --- | --- |
| `combined/unused-columns/` | raw.orders is declared with the columns order_id INT64, is_valid BOOL, created_at TIMESTAMP, payload JSON and location GEOGRAPHY; mart.valid_orders selects the INT64 column under a filter on the BOOL column (`SELECT order_id FROM ... WHERE is_valid = TRUE`). The three other columns are not used; every type has a value semantics, so all five columns are in the model and none is left out. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `combined/finer-timestamp-not-read/` | raw.orders is declared with the columns order_id INT64 and at TIMESTAMP(12); the statement reads order_id only, through a subquery that names every column. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `combined/finer-timestamp-in-the-output/` | raw.orders is declared with the columns order_id INT64 and at TIMESTAMP(12); the output is every column. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `combined/finer-timestamp-in-a-filter/` | raw.orders is declared with the columns order_id INT64 and at TIMESTAMP(12); the filter asks whether the TIMESTAMP(12) is NULL. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `combined/finer-timestamp-in-distinct-rows/` | raw.orders is declared with the columns order_id INT64 and at TIMESTAMP(12); duplicates of whole rows are removed. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |

## Projects with contracts and replaced SQL

As above; the project also declares contracts of external processing (`contracts` in `flowtract.toml`).

| Case | What the contract and the call are | Target | Outcome |
| --- | --- | --- | --- |
| `combined/contract-columns-passed-through/` | The contract of ML.PREDICT names two input columns and states that the new columns come first; the call hands over the two in another order and one column more, and the output is every column. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `combined/contract-column-missing/` | The call does not hand over a column the contract names. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `combined/contract-column-of-another-type/` | The call hands over a column of the right name and another type. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `combined/contract-without-placement/` | The contract does not state whether the new columns come before or after the input columns; the statement reads the result by name. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `combined/contract-without-placement-star/` | The same contract; the output of the statement has the columns in the order the contract does not state. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `combined/contract-unknown-options/` | The call has an option the contract does not state. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `combined/contracts-sharing-a-model/` | Two functions have contracts for one model with different output columns; the statement calls one of them. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `combined/contracts-sharing-a-model-in-one-statement/` | The same contracts; the statement calls both functions. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `combined/contracts-with-one-last-name/` | ML.PREDICT and AI.PREDICT have contracts for one model with different output columns; the statement calls the first. | `flowtract-fixture.mart.valid_orders` | delivered (0) |
| `combined/contract-column-named-like-an-output/` | The call hands over one column more, with the name of an output column of the contract. | `flowtract-fixture.mart.valid_orders` | unsupported (4) |
| `combined/contract-placement-of-a-table-function/` | The contract states a place of the new columns although its form is not row by row, so that the statement has no effect. | `flowtract-fixture.mart.valid_orders` | unusable input (3) |

## Other analyzer bundles

The real Dataform artifact and the fixture project, with an analyzer bundle named at run time
(`flowtract-dev translate --analyzer-bundle`; the product has no such option). **The module of such a
case is not a build of the analyzer.** The files of a bundle named at run time are compared with the
ones the program was built from and are never run (the analyzer module is compiled to machine code
when the program is built): the failure of such a case is the answer of the shell to a bundle that is
not the one of its build, before the translator is asked. That the translator itself refuses a
program built from another module is a definition of the specification (`Translate.bundleFault?`)
and is reached by no case here, because it would need a program built from another module.

| Case | What differs | Target | Outcome |
| --- | --- | --- | --- |
| `bundle/other-module/` | The analyzer module has one more custom section (`ft`, empty) at its end: the same code, another SHA-256. | `flowtract-fixture.mart.valid_orders` | failure of the tool (5) |
