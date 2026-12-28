-- Which partition expressions BigQuery takes, and which conditions satisfy a demanded partition filter: the questions the documentation leaves open, and
-- the forms Flowtract takes from the documentation alone.
--
-- `ds` stands for a dataset; the tables and their rows are invented. NOT RUN YET: "expected" is what the author of this file expects, and no answer.
-- "accepted": the statement runs, whatever rows it returns. "refused": it fails; for a query with the error "Cannot query over table ... without a
-- filter over column(s) ... that can be used for partition elimination".
-- "Flowtract today" says what is done with the form now:
--   recognised - it counts as a partition filter on the ground of the page. If the answer is "refused", the entry in Tree/Pruned.lean has to go.
--   premise    - it is not recognised, and that the table demands no filter is confirmed outside. If the answer is "accepted", it can be added.
--   refused    - the node is refused (4).
--
-- To run: each statement alone, without the cache of results. A finite number of answers is an observation and no proof.
-- Pages, read on 2026-12-28: https://docs.cloud.google.com/bigquery/docs/querying-partitioned-tables and
-- https://docs.cloud.google.com/bigquery/docs/reference/standard-sql/data-definition-language#partition_expression

-- Setup
CREATE TABLE ds.d20f_d (d DATE, v INT64) PARTITION BY d OPTIONS (require_partition_filter = TRUE);
CREATE TABLE ds.d20f_dt (dt DATETIME, v INT64) PARTITION BY DATETIME_TRUNC(dt, DAY) OPTIONS (require_partition_filter = TRUE);
CREATE TABLE ds.d20f_ts (ts TIMESTAMP, v INT64) PARTITION BY TIMESTAMP_TRUNC(ts, DAY) OPTIONS (require_partition_filter = TRUE);
CREATE TABLE ds.d20f_n (n INT64, v INT64) PARTITION BY RANGE_BUCKET(n, GENERATE_ARRAY(0, 100, 10)) OPTIONS (require_partition_filter = TRUE);
CREATE TABLE ds.d20f_in (v INT64) PARTITION BY _PARTITIONDATE OPTIONS (require_partition_filter = TRUE);
CREATE TABLE ds.d20f_inh (v INT64) PARTITION BY TIMESTAMP_TRUNC(_PARTITIONTIME, HOUR) OPTIONS (require_partition_filter = TRUE);
INSERT INTO ds.d20f_d (d, v) VALUES (DATE '2026-12-10', 1);
INSERT INTO ds.d20f_dt (dt, v) VALUES (DATETIME '2026-12-10 12:00:00', 1);
INSERT INTO ds.d20f_ts (ts, v) VALUES (TIMESTAMP '2026-12-10 12:00:00+00', 1);
INSERT INTO ds.d20f_n (n, v) VALUES (5, 1);
INSERT INTO ds.d20f_in (v) VALUES (1);
INSERT INTO ds.d20f_inh (v) VALUES (1);

-- Controls: without these answers the others say nothing
-- K1 no condition; expected: refused
SELECT v FROM ds.d20f_d;
-- K2 no condition; expected: refused
SELECT v FROM ds.d20f_dt;
-- K3 no condition; expected: refused
SELECT v FROM ds.d20f_ts;
-- K4 no condition; expected: refused
SELECT v FROM ds.d20f_n;
-- K5 no condition; expected: refused
SELECT v FROM ds.d20f_in;
-- K6 no condition; expected: refused
SELECT v FROM ds.d20f_inh;

-- Part P: forms the page names ("support partition pruning, if their additional arguments are constant") with units or arguments that were not tried.
-- Flowtract today: recognised
-- P1 DATE_TRUNC by WEEK(TUESDAY); expected: accepted
SELECT v FROM ds.d20f_d WHERE DATE_TRUNC(d, WEEK(TUESDAY)) >= DATE '2026-12-01';
-- P2 DATE_TRUNC by WEEK(WEDNESDAY); expected: accepted
SELECT v FROM ds.d20f_d WHERE DATE_TRUNC(d, WEEK(WEDNESDAY)) >= DATE '2026-12-01';
-- P3 DATE_TRUNC by WEEK(THURSDAY); expected: accepted
SELECT v FROM ds.d20f_d WHERE DATE_TRUNC(d, WEEK(THURSDAY)) >= DATE '2026-12-01';
-- P4 DATE_TRUNC by WEEK(FRIDAY); expected: accepted
SELECT v FROM ds.d20f_d WHERE DATE_TRUNC(d, WEEK(FRIDAY)) >= DATE '2026-12-01';
-- P5 DATE_TRUNC by WEEK(SATURDAY); expected: accepted
SELECT v FROM ds.d20f_d WHERE DATE_TRUNC(d, WEEK(SATURDAY)) >= DATE '2026-12-01';
-- P6 TIMESTAMP_TRUNC by WEEK(TUESDAY); expected: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_TRUNC(ts, WEEK(TUESDAY)) >= TIMESTAMP '2026-12-01 00:00:00+00';
-- P7 TIMESTAMP_TRUNC by SECOND; expected: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_TRUNC(ts, SECOND) >= TIMESTAMP '2026-12-01 00:00:00+00';
-- P8 TIMESTAMP_TRUNC by MILLISECOND; expected: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_TRUNC(ts, MILLISECOND) >= TIMESTAMP '2026-12-01 00:00:00+00';
-- P9 TIMESTAMP_TRUNC by MICROSECOND; expected: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_TRUNC(ts, MICROSECOND) >= TIMESTAMP '2026-12-01 00:00:00+00';
-- P10 TIMESTAMP_TRUNC with a time zone; expected: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_TRUNC(ts, DAY, 'Asia/Tokyo') >= TIMESTAMP '2026-12-01 00:00:00+00';
-- P11 DATE_ADD by WEEK; expected: accepted
SELECT v FROM ds.d20f_d WHERE DATE_ADD(d, INTERVAL 1 WEEK) >= DATE '2026-12-01';
-- P12 DATE_ADD by MONTH; expected: accepted
SELECT v FROM ds.d20f_d WHERE DATE_ADD(d, INTERVAL 1 MONTH) >= DATE '2026-12-01';
-- P13 DATE_ADD by QUARTER; expected: accepted
SELECT v FROM ds.d20f_d WHERE DATE_ADD(d, INTERVAL 1 QUARTER) >= DATE '2026-12-01';
-- P14 DATE_ADD by YEAR; expected: accepted
SELECT v FROM ds.d20f_d WHERE DATE_ADD(d, INTERVAL 1 YEAR) >= DATE '2026-12-01';
-- P15 DATE_SUB by MONTH; expected: accepted
SELECT v FROM ds.d20f_d WHERE DATE_SUB(d, INTERVAL 1 MONTH) >= DATE '2026-01-01';
-- P16 DATE_DIFF by WEEK; expected: accepted
SELECT v FROM ds.d20f_d WHERE DATE_DIFF(d, DATE '2026-12-01', WEEK) >= 0;
-- P17 DATE_DIFF by MONTH; expected: accepted
SELECT v FROM ds.d20f_d WHERE DATE_DIFF(d, DATE '2026-12-01', MONTH) >= 0;
-- P18 DATE_DIFF by ISOYEAR; expected: accepted
SELECT v FROM ds.d20f_d WHERE DATE_DIFF(d, DATE '2026-12-01', ISOYEAR) >= 0;
-- P19 DATETIME_DIFF by HOUR; expected: accepted
SELECT v FROM ds.d20f_dt WHERE DATETIME_DIFF(dt, DATETIME '2026-12-01', HOUR) >= 0;
-- P20 DATETIME_DIFF by MONTH; expected: accepted
SELECT v FROM ds.d20f_dt WHERE DATETIME_DIFF(dt, DATETIME '2026-12-01', MONTH) >= 0;
-- P21 TIMESTAMP_ADD by HOUR; expected: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_ADD(ts, INTERVAL 1 HOUR) >= TIMESTAMP '2026-12-01 00:00:00+00';
-- P22 TIMESTAMP_ADD by MICROSECOND; expected: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_ADD(ts, INTERVAL 1 MICROSECOND) >= TIMESTAMP '2026-12-01 00:00:00+00';
-- P23 TIMESTAMP_SUB by HOUR; expected: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_SUB(ts, INTERVAL 1 HOUR) >= TIMESTAMP '2026-01-01 00:00:00+00';
-- P24 TIMESTAMP_DIFF by HOUR; expected: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_DIFF(ts, TIMESTAMP '2026-12-01 00:00:00+00', HOUR) >= 0;
-- P25 TIMESTAMP_DIFF by SECOND; expected: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_DIFF(ts, TIMESTAMP '2026-12-01 00:00:00+00', SECOND) >= 0;
-- P26 EXTRACT(DATE) with a time zone; expected: accepted
SELECT v FROM ds.d20f_ts WHERE EXTRACT(DATE FROM ts AT TIME ZONE 'Asia/Tokyo') >= DATE '2026-12-01';
-- P27 EXTRACT(YEAR) with a time zone; expected: accepted
SELECT v FROM ds.d20f_ts WHERE EXTRACT(YEAR FROM ts AT TIME ZONE 'Asia/Tokyo') = 2026;
-- P28 FORMAT_TIMESTAMP with a time zone; expected: accepted
SELECT v FROM ds.d20f_ts WHERE FORMAT_TIMESTAMP('%F', ts, 'Asia/Tokyo') >= '2026-12-01';

-- Part I: a table partitioned by the time of ingestion. The page: "use either the _PARTITIONTIME or _PARTITIONDATE pseudocolumn".
-- Flowtract today: recognised, for either name, also where the declared expiration names _PARTITIONTIME
-- I1 _PARTITIONTIME; expected: accepted
SELECT v FROM ds.d20f_in WHERE _PARTITIONTIME >= TIMESTAMP '2026-12-01 00:00:00+00';
-- I2 _PARTITIONDATE; expected: accepted
SELECT v FROM ds.d20f_in WHERE _PARTITIONDATE >= DATE '2026-12-01';
-- I3 small letters; expected: accepted
SELECT v FROM ds.d20f_in WHERE _partitiontime >= TIMESTAMP '2026-12-01 00:00:00+00';
-- I4 one name in each of two reads; expected: accepted
SELECT a.v FROM (SELECT v FROM ds.d20f_in WHERE _PARTITIONTIME >= TIMESTAMP '2026-12-01 00:00:00+00') a JOIN (SELECT v FROM ds.d20f_in WHERE _PARTITIONDATE >= DATE '2026-12-01') b ON a.v = b.v;
-- I5 DATE of _PARTITIONTIME; expected: accepted
SELECT v FROM ds.d20f_in WHERE DATE(_PARTITIONTIME) >= DATE '2026-12-01';
-- I6 partitioned by hour; expected: accepted
SELECT v FROM ds.d20f_inh WHERE _PARTITIONTIME >= TIMESTAMP '2026-12-01 00:00:00+00';

-- Part O: conditions on the partitioning column that the page leaves open. Flowtract today: premise
-- O1 IS NULL (the page shows it with _PARTITIONTIME to read the streaming buffer); expected: accepted
SELECT v FROM ds.d20f_d WHERE d IS NULL;
-- O2 IS NULL on the pseudo column; expected: accepted
SELECT v FROM ds.d20f_in WHERE _PARTITIONTIME IS NULL;
-- O3 IS NOT NULL; expected: accepted
SELECT v FROM ds.d20f_d WHERE d IS NOT NULL;
-- O4 the condition dbt adds to its MERGE; expected: accepted
SELECT v FROM ds.d20f_d WHERE (d IS NULL OR d IS NOT NULL);
-- O5 OR of two conditions on the column; expected: accepted
SELECT v FROM ds.d20f_d WHERE d = DATE '2026-12-10' OR d = DATE '2026-12-12';
-- O6 OR with IS NULL (the page shows it for the streaming buffer); expected: accepted
SELECT v FROM ds.d20f_in WHERE _PARTITIONTIME = TIMESTAMP '2026-12-10 00:00:00+00' OR _PARTITIONTIME IS NULL;
-- O7 !=; expected: accepted
SELECT v FROM ds.d20f_d WHERE d != DATE '2026-12-10';
-- O8 IS NOT DISTINCT FROM; expected: accepted
SELECT v FROM ds.d20f_d WHERE d IS NOT DISTINCT FROM DATE '2026-12-10';
-- O9 NOT IN; expected: accepted
SELECT v FROM ds.d20f_d WHERE d NOT IN (DATE '2026-12-10');
-- O10 DATE_DIFF with the column second; expected: accepted
SELECT v FROM ds.d20f_d WHERE DATE_DIFF(DATE '2026-12-31', d, DAY) <= 30;
-- O11 TIMESTAMP_DIFF with the column second; expected: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_DIFF(TIMESTAMP '2026-12-31 00:00:00+00', ts, DAY) <= 30;
-- O12 DATE_TRUNC of a TIMESTAMP; expected: refused (the page has it in the list, without the type)
SELECT v FROM ds.d20f_ts WHERE DATE_TRUNC(ts, DAY) >= TIMESTAMP '2026-12-01 00:00:00+00';
-- O13 EXTRACT(MONTH), which the page does not name; expected: refused
SELECT v FROM ds.d20f_d WHERE EXTRACT(MONTH FROM d) = 12;
-- O14 an INTERVAL added with +, which the page does not name; expected: refused
SELECT v FROM ds.d20f_ts WHERE ts + INTERVAL 1 DAY >= TIMESTAMP '2026-12-01 00:00:00+00';

-- Part N: a table partitioned by an integer range. Flowtract today: premise for an input table, because its declaration cannot say how it is partitioned
-- N1 a constant; expected: accepted
SELECT v FROM ds.d20f_n WHERE n = 5;
-- N2 BETWEEN; expected: accepted
SELECT v FROM ds.d20f_n WHERE n BETWEEN 0 AND 20;
-- N3 IN UNNEST; expected: accepted
SELECT v FROM ds.d20f_n WHERE n IN UNNEST([5, 6]);
-- N4 a calculation with the column; expected: refused
SELECT v FROM ds.d20f_n WHERE n + 1 = 6;

-- Part C: partition expressions of CREATE TABLE. If one of them is accepted, drop the table it made.
-- C1 the time of ingestion with a query (the page: "cannot be used with the AS query_statement clause"); expected: refused. Flowtract today: refused
CREATE TABLE ds.d20f_c1 PARTITION BY _PARTITIONDATE AS SELECT 1 AS v;
-- C2 the same by TIMESTAMP_TRUNC; expected: refused. Flowtract today: refused
CREATE TABLE ds.d20f_c2 PARTITION BY TIMESTAMP_TRUNC(_PARTITIONTIME, HOUR) AS SELECT 1 AS v;
-- C3 DATE_TRUNC by DAY, which the page does not list; expected: refused. Flowtract today: refused
CREATE TABLE ds.d20f_c3 PARTITION BY DATE_TRUNC(d, DAY) AS SELECT DATE '2026-12-10' AS d;
-- C4 small letters and a quoted column; expected: accepted. Flowtract today: accepted
CREATE TABLE ds.d20f_c4 PARTITION BY timestamp_trunc(`Ts`, day) AS SELECT TIMESTAMP '2026-12-10 12:00:00+00' AS ts;
-- C5 RANGE_BUCKET without an interval; expected: accepted. Flowtract today: accepted
CREATE TABLE ds.d20f_c5 PARTITION BY RANGE_BUCKET(n, GENERATE_ARRAY(0, 100)) AS SELECT 5 AS n;
-- C6 DATE_TRUNC of a TIMESTAMP; expected: refused. Flowtract today: refused
CREATE TABLE ds.d20f_c6 PARTITION BY DATE_TRUNC(ts, MONTH) AS SELECT TIMESTAMP '2026-12-10 12:00:00+00' AS ts;

-- Cleanup
DROP TABLE ds.d20f_d;
DROP TABLE ds.d20f_dt;
DROP TABLE ds.d20f_ts;
DROP TABLE ds.d20f_n;
DROP TABLE ds.d20f_in;
DROP TABLE ds.d20f_inh;
DROP TABLE IF EXISTS ds.d20f_c1;
DROP TABLE IF EXISTS ds.d20f_c2;
DROP TABLE IF EXISTS ds.d20f_c3;
DROP TABLE IF EXISTS ds.d20f_c4;
DROP TABLE IF EXISTS ds.d20f_c5;
DROP TABLE IF EXISTS ds.d20f_c6;
