-- Which conditions satisfy a demanded partition filter (require_partition_filter): the forms that were not tried before 2026-12-28.
--
-- `ds` stands for a dataset; the tables and their rows are invented. All 66 statements were run on 2026-12-28, each once, and every answer was the expected
-- one: README.md and answers.json. "expected" was written before the run. "accepted": the query runs, whatever rows it returns. "refused": the error
-- "Cannot query over table ... without a filter over column(s) ... that can be used for partition elimination".
--
-- To run them again: each statement alone, without the cache of results. A finite number of answers is an observation and no proof.
-- Page: https://docs.cloud.google.com/bigquery/docs/querying-partitioned-tables, read on 2026-12-28.

-- Setup
CREATE TABLE ds.d20_d (d DATE, v INT64) PARTITION BY d OPTIONS (require_partition_filter = TRUE);
CREATE TABLE ds.d20_dt (dt DATETIME, v INT64) PARTITION BY DATETIME_TRUNC(dt, DAY) OPTIONS (require_partition_filter = TRUE);
CREATE TABLE ds.d20_ts (ts TIMESTAMP, v INT64) PARTITION BY TIMESTAMP_TRUNC(ts, DAY) OPTIONS (require_partition_filter = TRUE);
INSERT INTO ds.d20_d (d, v) VALUES (DATE '2026-12-10', 1);
INSERT INTO ds.d20_dt (dt, v) VALUES (DATETIME '2026-12-10 12:00:00', 1);
INSERT INTO ds.d20_ts (ts, v) VALUES (TIMESTAMP '2026-12-10 12:00:00+00', 1);

-- Controls: without these answers the others say nothing
-- K1 no condition; expected: refused
SELECT v FROM ds.d20_d;
-- K2 no condition; expected: refused
SELECT v FROM ds.d20_dt;
-- K3 no condition; expected: refused
SELECT v FROM ds.d20_ts;
-- K4 a constant; expected: accepted
SELECT v FROM ds.d20_d WHERE d >= DATE '2026-12-01';
-- K5 a constant; expected: accepted
SELECT v FROM ds.d20_dt WHERE dt >= DATETIME '2026-12-01 00:00:00';
-- K6 a constant; expected: accepted
SELECT v FROM ds.d20_ts WHERE ts >= TIMESTAMP '2026-12-01 00:00:00+00';

-- Part V: the function computes the value the column is compared with. Expected from "use a constant filter expression"; the page has no list of these
-- functions. "page example": the page shows it in a filter, about pruning.
-- V1 current_datetime; expected: accepted
SELECT v FROM ds.d20_dt WHERE dt >= CURRENT_DATETIME();
-- V2 current_timestamp (page example); expected: accepted
SELECT v FROM ds.d20_ts WHERE ts >= CURRENT_TIMESTAMP();
-- V3 date (uses 2; page example); expected: accepted
SELECT v FROM ds.d20_d WHERE d >= DATE(CURRENT_TIMESTAMP());
-- V4 datetime; expected: accepted
SELECT v FROM ds.d20_dt WHERE dt >= DATETIME(CURRENT_DATE());
-- V5 timestamp (page example); expected: accepted
SELECT v FROM ds.d20_ts WHERE ts >= TIMESTAMP(CURRENT_DATE());
-- V6 date_add; expected: accepted
SELECT v FROM ds.d20_d WHERE d <= DATE_ADD(CURRENT_DATE(), INTERVAL 3 DAY);
-- V7 date_diff; expected: accepted
SELECT v FROM ds.d20_d WHERE d >= DATE_FROM_UNIX_DATE(DATE_DIFF(CURRENT_DATE(), DATE '1971-01-01', DAY));
-- V8 datetime_add (uses 1); expected: accepted
SELECT v FROM ds.d20_dt WHERE dt <= DATETIME_ADD(CURRENT_DATETIME(), INTERVAL 3 DAY);
-- V9 datetime_sub (uses 1); expected: accepted
SELECT v FROM ds.d20_dt WHERE dt >= DATETIME_SUB(CURRENT_DATETIME(), INTERVAL 3 DAY);
-- V10 datetime_trunc (uses 1); expected: accepted
SELECT v FROM ds.d20_dt WHERE dt >= DATETIME_TRUNC(CURRENT_DATETIME(), DAY);
-- V11 timestamp_add (uses 2; page example); expected: accepted
SELECT v FROM ds.d20_ts WHERE ts <= TIMESTAMP_ADD(CURRENT_TIMESTAMP(), INTERVAL 1 DAY);
-- V12 timestamp_sub (uses 2; page example); expected: accepted
SELECT v FROM ds.d20_ts WHERE ts >= TIMESTAMP_SUB(CURRENT_TIMESTAMP(), INTERVAL 1 DAY);
-- V13 timestamp_trunc (uses 2; page example); expected: accepted
SELECT v FROM ds.d20_ts WHERE ts >= TIMESTAMP_TRUNC(CURRENT_TIMESTAMP(), DAY);
-- V14 timestamp_millis; expected: accepted
SELECT v FROM ds.d20_ts WHERE ts >= TIMESTAMP_MILLIS(DIV(3533068800000, 2));
-- V15 timestamp_micros; expected: accepted
SELECT v FROM ds.d20_ts WHERE ts >= TIMESTAMP_MICROS(DIV(3533068800000000, 2));
-- V16 parse_datetime; expected: accepted
SELECT v FROM ds.d20_dt WHERE dt >= PARSE_DATETIME('%Y-%m-%d', FORMAT_DATE('%Y-%m-%d', CURRENT_DATE()));
-- V17 parse_timestamp; expected: accepted
SELECT v FROM ds.d20_ts WHERE ts >= PARSE_TIMESTAMP('%Y-%m-%d', FORMAT_DATE('%Y-%m-%d', CURRENT_DATE()));
-- V18 format_datetime (uses 1); expected: accepted
SELECT v FROM ds.d20_d WHERE d >= PARSE_DATE('%Y-%m-%d', FORMAT_DATETIME('%Y-%m-%d', CURRENT_DATETIME()));
-- V19 format_timestamp (uses 2); expected: accepted
SELECT v FROM ds.d20_d WHERE d >= PARSE_DATE('%Y-%m-%d', FORMAT_TIMESTAMP('%Y-%m-%d', CURRENT_TIMESTAMP()));
-- V20 $extract; expected: accepted
SELECT v FROM ds.d20_d WHERE d >= DATE_FROM_UNIX_DATE(EXTRACT(YEAR FROM CURRENT_DATE()));
-- V21 $extract_date (uses 2); expected: accepted
SELECT v FROM ds.d20_d WHERE d >= EXTRACT(DATE FROM CURRENT_TIMESTAMP());
-- V22 $add; expected: accepted
SELECT v FROM ds.d20_d WHERE d >= DATE_FROM_UNIX_DATE(DIV(40000, 2) + 1);
-- V23 $subtract; expected: accepted
SELECT v FROM ds.d20_d WHERE d >= DATE_FROM_UNIX_DATE(DIV(40000, 2) - 1);
-- V24 $multiply; expected: accepted
SELECT v FROM ds.d20_d WHERE d >= DATE_FROM_UNIX_DATE(DIV(20000, 2) * 2);
-- V25 $unary_minus; expected: accepted
SELECT v FROM ds.d20_d WHERE d >= DATE_FROM_UNIX_DATE(-DIV(40000, 2));
-- V26 mod; expected: accepted
SELECT v FROM ds.d20_d WHERE d >= DATE_FROM_UNIX_DATE(MOD(DIV(80000, 2), 21000));
-- V27 concat; expected: accepted
SELECT v FROM ds.d20_d WHERE d >= PARSE_DATE('%Y-%m-%d', CONCAT(FORMAT_DATE('%Y', CURRENT_DATE()), '-01-01'));
-- V28 $concat_op; expected: accepted
SELECT v FROM ds.d20_d WHERE d >= PARSE_DATE('%Y-%m-%d', FORMAT_DATE('%Y', CURRENT_DATE()) || '-01-01');
-- V29 ifnull; expected: accepted
SELECT v FROM ds.d20_d WHERE d >= IFNULL(CURRENT_DATE(), DATE '2026-01-01');
-- V30 least; expected: accepted
SELECT v FROM ds.d20_d WHERE d >= LEAST(CURRENT_DATE(), DATE '2026-12-01');
-- V31 $equal; expected: accepted
SELECT v FROM ds.d20_d WHERE d >= IF(CURRENT_DATE() = DATE '2026-12-28', DATE '2026-12-01', DATE '2026-11-01');
-- V32 $not_equal; expected: accepted
SELECT v FROM ds.d20_d WHERE d >= IF(CURRENT_DATE() != DATE '2026-12-28', DATE '2026-12-01', DATE '2026-11-01');
-- V33 $less; expected: accepted
SELECT v FROM ds.d20_d WHERE d >= IF(CURRENT_DATE() < DATE '2026-12-28', DATE '2026-12-01', DATE '2026-11-01');
-- V34 $less_or_equal; expected: accepted
SELECT v FROM ds.d20_d WHERE d >= IF(CURRENT_DATE() <= DATE '2026-12-28', DATE '2026-12-01', DATE '2026-11-01');
-- V35 $greater; expected: accepted
SELECT v FROM ds.d20_d WHERE d >= IF(CURRENT_DATE() > DATE '2026-12-28', DATE '2026-12-01', DATE '2026-11-01');
-- V36 $greater_or_equal; expected: accepted
SELECT v FROM ds.d20_d WHERE d >= IF(CURRENT_DATE() >= DATE '2026-12-28', DATE '2026-12-01', DATE '2026-11-01');
-- V37 $interval (uses 2 and 23, here on a TIMESTAMP; page example); expected: accepted
SELECT v FROM ds.d20_ts WHERE ts >= CURRENT_TIMESTAMP() - INTERVAL 1 DAY;

-- Part C: a form of the column that the page names for pruning and that Flowtract did not accept before. Expected from the page.
-- C1 DATE_ADD of a DATE; expected: accepted
SELECT v FROM ds.d20_d WHERE DATE_ADD(d, INTERVAL 1 DAY) >= DATE '2026-12-01';
-- C2 DATE_DIFF of a DATE; expected: accepted
SELECT v FROM ds.d20_d WHERE DATE_DIFF(d, DATE '2026-12-01', DAY) >= 1;
-- C3 DATE_SUB of a DATE; expected: accepted
SELECT v FROM ds.d20_d WHERE DATE_SUB(d, INTERVAL 1 DAY) >= DATE '2026-12-01';
-- C4 EXTRACT(YEAR) of a DATE; expected: accepted
SELECT v FROM ds.d20_d WHERE EXTRACT(YEAR FROM d) = 2026;
-- C5 DATETIME_DIFF of a DATETIME; expected: accepted
SELECT v FROM ds.d20_dt WHERE DATETIME_DIFF(dt, DATETIME '2026-12-01 00:00:00', DAY) >= 1;
-- C6 TIMESTAMP_ADD of a TIMESTAMP; expected: accepted
SELECT v FROM ds.d20_ts WHERE TIMESTAMP_ADD(ts, INTERVAL 1 DAY) >= TIMESTAMP '2026-12-01 00:00:00+00';
-- C7 TIMESTAMP_DIFF of a TIMESTAMP; expected: accepted
SELECT v FROM ds.d20_ts WHERE TIMESTAMP_DIFF(ts, TIMESTAMP '2026-12-01 00:00:00+00', DAY) >= 1;
-- C8 TIMESTAMP_SUB of a TIMESTAMP; expected: accepted
SELECT v FROM ds.d20_ts WHERE TIMESTAMP_SUB(ts, INTERVAL 1 DAY) >= TIMESTAMP '2026-12-01 00:00:00+00';
-- C9 EXTRACT(DATE) of a TIMESTAMP; expected: accepted
SELECT v FROM ds.d20_ts WHERE EXTRACT(DATE FROM ts) = DATE '2026-12-10';
-- C10 EXTRACT(YEAR) of a TIMESTAMP; expected: accepted
SELECT v FROM ds.d20_ts WHERE EXTRACT(YEAR FROM ts) = 2026;
-- C11 FORMAT_TIMESTAMP with %F; expected: accepted
SELECT v FROM ds.d20_ts WHERE FORMAT_TIMESTAMP('%F', ts) = '2026-12-10';
-- C12 FORMAT_TIMESTAMP with %Y-%m-%d; expected: accepted
SELECT v FROM ds.d20_ts WHERE FORMAT_TIMESTAMP('%Y-%m-%d', ts) = '2026-12-10';
-- C13 FORMAT_TIMESTAMP with %Y%m%d; expected: accepted
SELECT v FROM ds.d20_ts WHERE FORMAT_TIMESTAMP('%Y%m%d', ts) = '20261210';
-- C14 DATE of a TIMESTAMP, IN UNNEST of a computed array; expected: accepted
SELECT v FROM ds.d20_ts WHERE DATE(ts) IN UNNEST(GENERATE_DATE_ARRAY(DATE '2026-12-01', CURRENT_DATE(), INTERVAL 1 DAY));

-- Part U: units of the two truncations that Flowtract accepts before on the page alone, which names the function and no unit.
-- U1 DATE_TRUNC by DAY; expected: accepted
SELECT v FROM ds.d20_d WHERE DATE_TRUNC(d, DAY) >= DATE '2026-01-01';
-- U2 DATE_TRUNC by WEEK(MONDAY); expected: accepted
SELECT v FROM ds.d20_d WHERE DATE_TRUNC(d, WEEK(MONDAY)) >= DATE '2026-01-01';
-- U3 DATE_TRUNC by ISOYEAR; expected: accepted
SELECT v FROM ds.d20_d WHERE DATE_TRUNC(d, ISOYEAR) >= DATE '2026-01-01';
-- U4 TIMESTAMP_TRUNC by MINUTE; expected: accepted
SELECT v FROM ds.d20_ts WHERE TIMESTAMP_TRUNC(ts, MINUTE) >= TIMESTAMP '2026-01-01 00:00:00+00';
-- U5 TIMESTAMP_TRUNC by DAY; expected: accepted
SELECT v FROM ds.d20_ts WHERE TIMESTAMP_TRUNC(ts, DAY) >= TIMESTAMP '2026-01-01 00:00:00+00';
-- U6 TIMESTAMP_TRUNC by WEEK(MONDAY); expected: accepted
SELECT v FROM ds.d20_ts WHERE TIMESTAMP_TRUNC(ts, WEEK(MONDAY)) >= TIMESTAMP '2026-01-01 00:00:00+00';
-- U7 TIMESTAMP_TRUNC by ISOWEEK; expected: accepted
SELECT v FROM ds.d20_ts WHERE TIMESTAMP_TRUNC(ts, ISOWEEK) >= TIMESTAMP '2026-01-01 00:00:00+00';
-- U8 TIMESTAMP_TRUNC by QUARTER; expected: accepted
SELECT v FROM ds.d20_ts WHERE TIMESTAMP_TRUNC(ts, QUARTER) >= TIMESTAMP '2026-01-01 00:00:00+00';
-- U9 TIMESTAMP_TRUNC by ISOYEAR; expected: accepted
SELECT v FROM ds.d20_ts WHERE TIMESTAMP_TRUNC(ts, ISOYEAR) >= TIMESTAMP '2026-01-01 00:00:00+00';

-- Part R: added after an independent review, run on 2026-12-28; the answers are in answers.json (`later`). expected: accepted
-- R4/R5 the forms of part C in other conditions; n is a variable of the script
SELECT v FROM ds.d20_d WHERE DATE_ADD(d, INTERVAL n DAY) >= DATE '2026-12-01';
SELECT v FROM ds.d20_d WHERE DATE_DIFF(d, CURRENT_DATE(), DAY) >= -60;
SELECT v FROM ds.d20_d WHERE EXTRACT(YEAR FROM d) IN (2025, 2026);
SELECT v FROM ds.d20_ts WHERE EXTRACT(YEAR FROM ts) IN UNNEST([2025, 2026]);
-- FORMAT_TIMESTAMP('%F', ts) BETWEEN two texts; the report does not give the texts
SELECT v FROM ds.d20_dt WHERE DATETIME_DIFF(dt, DATETIME '2026-12-01', DAY) < 60;
-- R6 C1 to C14 and U4 to U9 again on tables partitioned by TIMESTAMP_TRUNC(ts, HOUR), TIMESTAMP_TRUNC(ts, MONTH), DATE_TRUNC(d, MONTH) and DATETIME_TRUNC(dt, HOUR), each on the tables of its column type: 35 statements

-- Cleanup
DROP TABLE ds.d20_d;
DROP TABLE ds.d20_dt;
DROP TABLE ds.d20_ts;
