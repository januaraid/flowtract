-- Which partition expressions BigQuery takes, and which conditions satisfy a demanded partition filter: the questions the documentation leaves open, and
-- the forms Flowtract takes from the documentation alone.
--
-- `ds` stands for a dataset; the tables and their rows are invented. They were run on 2026-12-28, one run each: "answer" is
-- what BigQuery did, "expected" what was written before the run. A finite number of answers is an observation and no proof.
-- "accepted": the statement ran, whatever rows it returned. "refused": it failed; for a query with the error "Cannot query over table ... without a
-- filter over column(s) ... that can be used for partition elimination".
-- What Flowtract makes of the answers is in README.md and in formal/Flowtract/GoogleSql/Tree/Pruned.lean.
--
-- To run: each statement alone, without the cache of results.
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
-- K1 no condition; expected: refused; answer: refused
SELECT v FROM ds.d20f_d;
-- K2 no condition; expected: refused; answer: refused
SELECT v FROM ds.d20f_dt;
-- K3 no condition; expected: refused; answer: refused
SELECT v FROM ds.d20f_ts;
-- K4 no condition; expected: refused; answer: refused
SELECT v FROM ds.d20f_n;
-- K5 no condition; expected: refused; answer: refused
SELECT v FROM ds.d20f_in;
-- K6 no condition; expected: refused; answer: refused
SELECT v FROM ds.d20f_inh;

-- Part P: forms the page names ("support partition pruning, if their additional arguments are constant") with units or arguments that were not tried before
-- P1 DATE_TRUNC by WEEK(TUESDAY); expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE DATE_TRUNC(d, WEEK(TUESDAY)) >= DATE '2026-12-01';
-- P2 DATE_TRUNC by WEEK(WEDNESDAY); expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE DATE_TRUNC(d, WEEK(WEDNESDAY)) >= DATE '2026-12-01';
-- P3 DATE_TRUNC by WEEK(THURSDAY); expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE DATE_TRUNC(d, WEEK(THURSDAY)) >= DATE '2026-12-01';
-- P4 DATE_TRUNC by WEEK(FRIDAY); expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE DATE_TRUNC(d, WEEK(FRIDAY)) >= DATE '2026-12-01';
-- P5 DATE_TRUNC by WEEK(SATURDAY); expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE DATE_TRUNC(d, WEEK(SATURDAY)) >= DATE '2026-12-01';
-- P6 TIMESTAMP_TRUNC by WEEK(TUESDAY); expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_TRUNC(ts, WEEK(TUESDAY)) >= TIMESTAMP '2026-12-01 00:00:00+00';
-- P7 TIMESTAMP_TRUNC by SECOND; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_TRUNC(ts, SECOND) >= TIMESTAMP '2026-12-01 00:00:00+00';
-- P8 TIMESTAMP_TRUNC by MILLISECOND; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_TRUNC(ts, MILLISECOND) >= TIMESTAMP '2026-12-01 00:00:00+00';
-- P9 TIMESTAMP_TRUNC by MICROSECOND; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_TRUNC(ts, MICROSECOND) >= TIMESTAMP '2026-12-01 00:00:00+00';
-- P10 TIMESTAMP_TRUNC with a time zone; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_TRUNC(ts, DAY, 'Asia/Tokyo') >= TIMESTAMP '2026-12-01 00:00:00+00';
-- P11 DATE_ADD by WEEK; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE DATE_ADD(d, INTERVAL 1 WEEK) >= DATE '2026-12-01';
-- P12 DATE_ADD by MONTH; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE DATE_ADD(d, INTERVAL 1 MONTH) >= DATE '2026-12-01';
-- P13 DATE_ADD by QUARTER; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE DATE_ADD(d, INTERVAL 1 QUARTER) >= DATE '2026-12-01';
-- P14 DATE_ADD by YEAR; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE DATE_ADD(d, INTERVAL 1 YEAR) >= DATE '2026-12-01';
-- P15 DATE_SUB by MONTH; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE DATE_SUB(d, INTERVAL 1 MONTH) >= DATE '2026-01-01';
-- P16 DATE_DIFF by WEEK; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE DATE_DIFF(d, DATE '2026-12-01', WEEK) >= 0;
-- P17 DATE_DIFF by MONTH; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE DATE_DIFF(d, DATE '2026-12-01', MONTH) >= 0;
-- P18 DATE_DIFF by ISOYEAR; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE DATE_DIFF(d, DATE '2026-12-01', ISOYEAR) >= 0;
-- P19 DATETIME_DIFF by HOUR; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_dt WHERE DATETIME_DIFF(dt, DATETIME '2026-12-01', HOUR) >= 0;
-- P20 DATETIME_DIFF by MONTH; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_dt WHERE DATETIME_DIFF(dt, DATETIME '2026-12-01', MONTH) >= 0;
-- P21 TIMESTAMP_ADD by HOUR; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_ADD(ts, INTERVAL 1 HOUR) >= TIMESTAMP '2026-12-01 00:00:00+00';
-- P22 TIMESTAMP_ADD by MICROSECOND; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_ADD(ts, INTERVAL 1 MICROSECOND) >= TIMESTAMP '2026-12-01 00:00:00+00';
-- P23 TIMESTAMP_SUB by HOUR; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_SUB(ts, INTERVAL 1 HOUR) >= TIMESTAMP '2026-01-01 00:00:00+00';
-- P24 TIMESTAMP_DIFF by HOUR; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_DIFF(ts, TIMESTAMP '2026-12-01 00:00:00+00', HOUR) >= 0;
-- P25 TIMESTAMP_DIFF by SECOND; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_DIFF(ts, TIMESTAMP '2026-12-01 00:00:00+00', SECOND) >= 0;
-- P26 EXTRACT(DATE) with a time zone; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE EXTRACT(DATE FROM ts AT TIME ZONE 'Asia/Tokyo') >= DATE '2026-12-01';
-- P27 EXTRACT(YEAR) with a time zone; expected: accepted; answer: refused (NOT AS EXPECTED)
SELECT v FROM ds.d20f_ts WHERE EXTRACT(YEAR FROM ts AT TIME ZONE 'Asia/Tokyo') = 2026;
-- P28 FORMAT_TIMESTAMP with a time zone; expected: accepted; answer: refused (NOT AS EXPECTED)
SELECT v FROM ds.d20f_ts WHERE FORMAT_TIMESTAMP('%F', ts, 'Asia/Tokyo') >= '2026-12-01';

-- Part I: a table partitioned by the time of ingestion. The page: "use either the _PARTITIONTIME or _PARTITIONDATE pseudocolumn".
-- I1 _PARTITIONTIME; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_in WHERE _PARTITIONTIME >= TIMESTAMP '2026-12-01 00:00:00+00';
-- I2 _PARTITIONDATE; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_in WHERE _PARTITIONDATE >= DATE '2026-12-01';
-- I3 small letters; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_in WHERE _partitiontime >= TIMESTAMP '2026-12-01 00:00:00+00';
-- I4 one name in each of two reads; expected: accepted; answer: accepted
SELECT a.v FROM (SELECT v FROM ds.d20f_in WHERE _PARTITIONTIME >= TIMESTAMP '2026-12-01 00:00:00+00') a JOIN (SELECT v FROM ds.d20f_in WHERE _PARTITIONDATE >= DATE '2026-12-01') b ON a.v = b.v;
-- I5 DATE of _PARTITIONTIME; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_in WHERE DATE(_PARTITIONTIME) >= DATE '2026-12-01';
-- I6 partitioned by hour; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_inh WHERE _PARTITIONTIME >= TIMESTAMP '2026-12-01 00:00:00+00';

-- Part O: conditions on the partitioning column that the page leaves open.
-- O1 IS NULL (the page shows it with _PARTITIONTIME to read the streaming buffer); expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE d IS NULL;
-- O2 IS NULL on the pseudo column; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_in WHERE _PARTITIONTIME IS NULL;
-- O3 IS NOT NULL; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE d IS NOT NULL;
-- O4 the condition dbt adds to its MERGE; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE (d IS NULL OR d IS NOT NULL);
-- O5 OR of two conditions on the column; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE d = DATE '2026-12-10' OR d = DATE '2026-12-12';
-- O6 OR with IS NULL (the page shows it for the streaming buffer); expected: accepted; answer: accepted
SELECT v FROM ds.d20f_in WHERE _PARTITIONTIME = TIMESTAMP '2026-12-10 00:00:00+00' OR _PARTITIONTIME IS NULL;
-- O7 !=; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE d != DATE '2026-12-10';
-- O8 IS NOT DISTINCT FROM; expected: accepted; answer: refused (NOT AS EXPECTED)
SELECT v FROM ds.d20f_d WHERE d IS NOT DISTINCT FROM DATE '2026-12-10';
-- O9 NOT IN; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE d NOT IN (DATE '2026-12-10');
-- O10 DATE_DIFF with the column second; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE DATE_DIFF(DATE '2026-12-31', d, DAY) <= 30;
-- O11 TIMESTAMP_DIFF with the column second; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_DIFF(TIMESTAMP '2026-12-31 00:00:00+00', ts, DAY) <= 30;
-- O12 DATE_TRUNC of a TIMESTAMP; expected: refused; answer: accepted (NOT AS EXPECTED) (the page has it in the list, without the type)
SELECT v FROM ds.d20f_ts WHERE DATE_TRUNC(ts, DAY) >= TIMESTAMP '2026-12-01 00:00:00+00';
-- O13 EXTRACT(MONTH), which the page does not name; expected: refused; answer: refused
SELECT v FROM ds.d20f_d WHERE EXTRACT(MONTH FROM d) = 12;
-- O14 an INTERVAL added with +, which the page does not name; expected: refused; answer: refused
SELECT v FROM ds.d20f_ts WHERE ts + INTERVAL 1 DAY >= TIMESTAMP '2026-12-01 00:00:00+00';

-- Part N: a table partitioned by an integer range.
-- N1 a constant; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_n WHERE n = 5;
-- N2 BETWEEN; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_n WHERE n BETWEEN 0 AND 20;
-- N3 IN UNNEST; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_n WHERE n IN UNNEST([5, 6]);
-- N4 a calculation with the column; expected: refused; answer: refused
SELECT v FROM ds.d20f_n WHERE n + 1 = 6;

-- Part C: partition expressions of CREATE TABLE. If one of them is accepted, drop the table it made.
-- C1 the time of ingestion with a query (the page: "cannot be used with the AS query_statement clause"); expected: refused; answer: refused
CREATE TABLE ds.d20f_c1 PARTITION BY _PARTITIONDATE AS SELECT 1 AS v;
-- C2 the same by TIMESTAMP_TRUNC; expected: refused; answer: refused
CREATE TABLE ds.d20f_c2 PARTITION BY TIMESTAMP_TRUNC(_PARTITIONTIME, HOUR) AS SELECT 1 AS v;
-- C3 DATE_TRUNC by DAY, which the page does not list; expected: refused; answer: refused
CREATE TABLE ds.d20f_c3 PARTITION BY DATE_TRUNC(d, DAY) AS SELECT DATE '2026-12-10' AS d;
-- C4 small letters and a quoted column; expected: accepted; answer: accepted
CREATE TABLE ds.d20f_c4 PARTITION BY timestamp_trunc(`Ts`, day) AS SELECT TIMESTAMP '2026-12-10 12:00:00+00' AS ts;
-- C5 RANGE_BUCKET without an interval; expected: accepted; answer: accepted
CREATE TABLE ds.d20f_c5 PARTITION BY RANGE_BUCKET(n, GENERATE_ARRAY(0, 100)) AS SELECT 5 AS n;
-- C6 DATE_TRUNC of a TIMESTAMP; expected: refused; answer: accepted (NOT AS EXPECTED)
CREATE TABLE ds.d20f_c6 PARTITION BY DATE_TRUNC(ts, MONTH) AS SELECT TIMESTAMP '2026-12-10 12:00:00+00' AS ts;

-- Part Q: neighbours of the forms above, and some of the conditions in statements that change rows (Q51 to Q53)
CREATE TABLE ds.d20f_src (d DATE, v INT64);
INSERT INTO ds.d20f_src (d, v) VALUES (DATE '2026-12-10', 1);
-- Q1 TIMESTAMP_TRUNC by WEEK(WEDNESDAY); expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_TRUNC(ts, WEEK(WEDNESDAY)) >= TIMESTAMP '2026-12-01 00:00:00+00';
-- Q2 TIMESTAMP_TRUNC by WEEK(THURSDAY); expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_TRUNC(ts, WEEK(THURSDAY)) >= TIMESTAMP '2026-12-01 00:00:00+00';
-- Q3 TIMESTAMP_TRUNC by WEEK(FRIDAY); expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_TRUNC(ts, WEEK(FRIDAY)) >= TIMESTAMP '2026-12-01 00:00:00+00';
-- Q4 TIMESTAMP_TRUNC by WEEK(SATURDAY); expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_TRUNC(ts, WEEK(SATURDAY)) >= TIMESTAMP '2026-12-01 00:00:00+00';
-- Q5 TIMESTAMP_TRUNC by HOUR with a time zone; expected: accepted; answer: refused (NOT AS EXPECTED)
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_TRUNC(ts, HOUR, 'Asia/Tokyo') >= TIMESTAMP '2026-01-01 00:00:00+00';
-- Q6 TIMESTAMP_TRUNC by YEAR with a time zone; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_TRUNC(ts, YEAR, 'Asia/Tokyo') >= TIMESTAMP '2026-01-01 00:00:00+00';
-- Q7 DATE_TRUNC of a TIMESTAMP by HOUR; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE DATE_TRUNC(ts, HOUR) >= TIMESTAMP '2026-12-01 00:00:00+00';
-- Q8 DATE_TRUNC of a TIMESTAMP by MONTH; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE DATE_TRUNC(ts, MONTH) >= TIMESTAMP '2026-12-01 00:00:00+00';
-- Q9 DATE_SUB by WEEK; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE DATE_SUB(d, INTERVAL 1 WEEK) >= DATE '2025-01-01';
-- Q10 DATE_SUB by QUARTER; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE DATE_SUB(d, INTERVAL 1 QUARTER) >= DATE '2025-01-01';
-- Q11 DATE_SUB by YEAR; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE DATE_SUB(d, INTERVAL 1 YEAR) >= DATE '2025-01-01';
-- Q12 DATE_DIFF by WEEK(MONDAY); expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE DATE_DIFF(d, DATE '2026-12-01', WEEK(MONDAY)) >= 0;
-- Q13 DATE_DIFF by ISOWEEK; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE DATE_DIFF(d, DATE '2026-12-01', ISOWEEK) >= 0;
-- Q14 DATE_DIFF by QUARTER; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE DATE_DIFF(d, DATE '2026-12-01', QUARTER) >= 0;
-- Q15 DATE_DIFF by YEAR; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE DATE_DIFF(d, DATE '2026-12-01', YEAR) >= 0;
-- Q16 DATETIME_DIFF by SECOND; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_dt WHERE DATETIME_DIFF(dt, DATETIME '2026-12-01 00:00:00', SECOND) >= 0;
-- Q17 DATETIME_DIFF by MINUTE; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_dt WHERE DATETIME_DIFF(dt, DATETIME '2026-12-01 00:00:00', MINUTE) >= 0;
-- Q18 DATETIME_DIFF by WEEK; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_dt WHERE DATETIME_DIFF(dt, DATETIME '2026-12-01 00:00:00', WEEK) >= 0;
-- Q19 DATETIME_DIFF by YEAR; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_dt WHERE DATETIME_DIFF(dt, DATETIME '2026-12-01 00:00:00', YEAR) >= 0;
-- Q20 TIMESTAMP_ADD by SECOND; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_ADD(ts, INTERVAL 1 SECOND) >= TIMESTAMP '2026-12-01 00:00:00+00';
-- Q21 TIMESTAMP_ADD by MINUTE; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_ADD(ts, INTERVAL 1 MINUTE) >= TIMESTAMP '2026-12-01 00:00:00+00';
-- Q22 TIMESTAMP_SUB by SECOND; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_SUB(ts, INTERVAL 1 SECOND) >= TIMESTAMP '2026-12-01 00:00:00+00';
-- Q23 TIMESTAMP_SUB by MINUTE; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_SUB(ts, INTERVAL 1 MINUTE) >= TIMESTAMP '2026-12-01 00:00:00+00';
-- Q24 TIMESTAMP_DIFF by MINUTE; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_DIFF(ts, TIMESTAMP '2026-12-01 00:00:00+00', MINUTE) >= 0;
-- Q25 TIMESTAMP_DIFF by MILLISECOND; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_DIFF(ts, TIMESTAMP '2026-12-01 00:00:00+00', MILLISECOND) >= 0;
-- Q26 TIMESTAMP_DIFF by MICROSECOND; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_DIFF(ts, TIMESTAMP '2026-12-01 00:00:00+00', MICROSECOND) >= 0;
-- Q27 DATE_DIFF by MONTH with the column second; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE DATE_DIFF(DATE '2026-12-31', d, MONTH) <= 1;
-- Q28 TIMESTAMP_DIFF by HOUR with the column second; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE TIMESTAMP_DIFF(TIMESTAMP '2026-12-31 00:00:00+00', ts, HOUR) <= 1000;
-- Q29 DATETIME_DIFF by DAY with the column second; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_dt WHERE DATETIME_DIFF(DATETIME '2026-12-31 00:00:00', dt, DAY) <= 30;
-- Q30 IS NULL on a TIMESTAMP column; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE ts IS NULL;
-- Q31 the condition dbt adds to its MERGE, on a TIMESTAMP column; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE (ts IS NULL OR ts IS NOT NULL);
-- Q32 != on a TIMESTAMP column; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE ts != TIMESTAMP '2026-12-01 00:00:00+00';
-- Q33 OR of two equalities on a TIMESTAMP column; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_ts WHERE ts = TIMESTAMP '2026-12-01 00:00:00+00' OR ts = TIMESTAMP '2026-12-02 00:00:00+00';
-- Q34 IS NULL on a DATETIME column; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_dt WHERE dt IS NULL;
-- Q35 the condition dbt adds to its MERGE, on a DATETIME column; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_dt WHERE (dt IS NULL OR dt IS NOT NULL);
-- Q36 != on a DATETIME column; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_dt WHERE dt != DATETIME '2026-12-01 00:00:00';
-- Q37 OR of two equalities on a DATETIME column; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_dt WHERE dt = DATETIME '2026-12-01 00:00:00' OR dt = DATETIME '2026-12-02 00:00:00';
-- Q38 IS NULL on a INT64 column; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_n WHERE n IS NULL;
-- Q39 the condition dbt adds to its MERGE, on a INT64 column; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_n WHERE (n IS NULL OR n IS NOT NULL);
-- Q40 != on a INT64 column; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_n WHERE n != 7;
-- Q41 OR of two equalities on a INT64 column; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_n WHERE n = 7 OR n = 8;
-- Q42 IS NOT NULL on the pseudo column; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_in WHERE _PARTITIONTIME IS NOT NULL;
-- Q43 IS NULL on the other pseudo column; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_in WHERE _PARTITIONDATE IS NULL;
-- Q44 NOT IN with two values; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE d NOT IN (DATE '2026-12-11', DATE '2026-12-12');
-- Q45 OR of three equalities; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE d = DATE '2026-12-10' OR d = DATE '2026-12-11' OR d = DATE '2026-12-12';
-- Q46 OR of two ranges; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE d < DATE '2026-11-01' OR d >= DATE '2026-12-01';
-- Q47 OR of a range and IS NULL; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE d >= DATE '2026-12-01' OR d IS NULL;
-- Q48 OR of two ranges, each joined by AND; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE (d >= DATE '2026-11-01' AND d < DATE '2026-11-08') OR (d >= DATE '2026-12-01' AND d < DATE '2026-12-11');
-- Q49 OR of two functions of the column; expected: accepted; answer: accepted
SELECT v FROM ds.d20f_d WHERE DATE_TRUNC(d, MONTH) = DATE '2026-11-01' OR DATE_TRUNC(d, MONTH) = DATE '2026-12-01';
-- Q50 a control: OR with a condition on another column; expected: refused; answer: refused
SELECT v FROM ds.d20f_d WHERE d = DATE '2026-12-10' OR v = 1;
-- Q51 the condition of dbt in ON of a MERGE that updates and inserts, as dbt writes it; expected: accepted; answer: accepted
MERGE INTO ds.d20f_d t USING (SELECT d, v FROM ds.d20f_src) s ON (t.d IS NULL OR t.d IS NOT NULL) AND s.v = t.v WHEN MATCHED THEN UPDATE SET d = s.d WHEN NOT MATCHED THEN INSERT (d, v) VALUES (d, v);
-- Q52 IS NOT NULL as the condition of a DELETE; expected: accepted; answer: accepted
DELETE FROM ds.d20f_d WHERE d IS NOT NULL AND v = 99;
-- Q53 != as the condition of an UPDATE; expected: accepted; answer: accepted
UPDATE ds.d20f_d SET v = v WHERE d != DATE '2026-12-11';

-- Part M: the source of a MERGE. Run on 2026-12-28, one run each; reported as shapes, so no statements stand here. Every condition was joined by AND with s.v = t.v.
--   Every MERGE had exactly two clauses, and none had WHEN NOT MATCHED BY SOURCE: WHEN MATCHED THEN UPDATE SET <partitioning column> = s.<column>, and
--   WHEN NOT MATCHED THEN INSERT (<both columns>) VALUES (...). Two of them had UPDATE SET v = s.v instead: the one on _PARTITIONTIME, and one with a table as the source and the condition of dbt on a TIMESTAMP column.
--   So a row of constants as the source was tried only beside an INSERT clause.
--   source (SELECT ... FROM a table): accepted with (c IS NULL OR c IS NOT NULL) on a DATE, a TIMESTAMP and a DATETIME column, and on a TIMESTAMP column with ts >= a constant,
--     DATE(ts) >=, TIMESTAMP_TRUNC(ts, DAY) >=, ts IS NULL, ts IS NOT NULL, ts = a constant OR ts IS NULL.
--   source (SELECT DATE '...' d, 1 v), a row of constants: refused with (c IS NULL OR c IS NOT NULL) on a DATE, a TIMESTAMP, a DATETIME and an INT64 column and on _PARTITIONTIME.
--     Other conditions were not tried with such a source.
--   accepted: DELETE with (c IS NULL OR c IS NOT NULL) on a TIMESTAMP and a DATETIME column, UPDATE with it on a TIMESTAMP column.

-- Part S: MERGE with WHEN NOT MATCHED BY SOURCE. Run on 2026-12-28, one run each; reported as shapes, so no statements stand here. t is partitioned by a DATE column d that can be NULL and demands a filter,
-- the source u is a plain table, joined by s.k = t.k.
--   with WHEN NOT MATCHED [BY TARGET] THEN INSERT and WHEN NOT MATCHED BY SOURCE: refused with d >= a constant or d = a constant in ON, in the condition of BY SOURCE, in WHEN MATCHED, or in all of them;
--     with and without WHEN MATCHED; BY SOURCE with DELETE and with UPDATE. One of them, ON t.d >= a constant AND s.k = t.k with t.d >= a constant in BY SOURCE, was run once more on the same day and refused again
--     ("Cannot query over table ... without a filter over column(s) 'd'"). Accepted: ON FALSE with the INSERT and a filter in the condition of BY SOURCE, also (d IS NULL OR d IS NOT NULL).
--   with WHEN MATCHED and BY SOURCE, no INSERT:
--     accepted with d >=, = or != a constant, an OR of two equalities, or DATE_TRUNC(d, MONTH) = a constant, in ON and in the condition of BY SOURCE; with the filter in the condition of BY SOURCE only;
--       with d IS NOT NULL in ON and d >= a constant in the condition of BY SOURCE.
--     refused with d IS NOT NULL, d IS NULL, or (d IS NULL OR d IS NOT NULL) in the condition of BY SOURCE, also when ON has d >= a constant.
-- Part T: checks of the rule by an independent review, 2026-12-28, one run each, as shapes. All were accepted:
--   on a NOT NULL column: IS NOT NULL, IS NULL, the condition of dbt, also in a MERGE.
--   MERGE without INSERT: a constant key beside a table, no equality in ON, MAX or COUNT as the source. ON FALSE with INSERT and a table read only in a scalar subquery.
--   the conditions of parts O and Q over a subquery, a join, the kept side of a LEFT JOIN, and UNNEST; an OR of sides of different forms; != and NOT IN with CURRENT_DATE or CURRENT_TIMESTAMP;
--     NULL in the list of NOT IN; _PARTITIONTIME != a constant; a constant IN (d).
--   TIMESTAMP_TRUNC with the zones Asia/Kolkata and America/New_York and with a zone in a variable; a variable in OR and in !=.
--   on TIMESTAMP columns partitioned by month and by hour: TIMESTAMP_TRUNC, DATE_TRUNC, TIMESTAMP_DIFF, EXTRACT(DATE FROM ...), IS NULL OR IS NOT NULL.

-- Part U: statements behind the CREATE of the same script. Run on 2026-12-28, one run each, invented data; reported with the parts marked ... left out, so no complete statements stand here.
-- Each script began with CREATE OR REPLACE TABLE ds.d20f_u PARTITION BY d OPTIONS (require_partition_filter = TRUE) AS SELECT ...
--   refused ("Cannot query over table ... without a filter over column(s) 'd'"):
--     MERGE ds.d20f_u t USING ... s ON s.k = t.k WHEN MATCHED THEN UPDATE ...
--     UPDATE ds.d20f_u SET v = 20 WHERE k = 1
--   accepted:
--     MERGE ds.d20f_u t USING ... s ON s.k = t.k AND t.d > '2000-01-01' WHEN MATCHED THEN UPDATE ...
--     MERGE ds.d20f_u t USING ... s ON FALSE WHEN MATCHED THEN UPDATE ... WHEN NOT MATCHED BY SOURCE AND t.d = '2026-12-05' THEN DELETE

-- Part V: ON FALSE, conditions that are FALSE, and reads inside subqueries. Run on 2026-12-28, one run each, every statement on a table t of its own that demands a filter on d; the parts marked ... were left out in the report.
--   accepted:
--     DELETE FROM t WHERE FALSE
--     DELETE FROM t WHERE b, where b is a BOOL variable with the value FALSE
--     MERGE ... ON FALSE WHEN MATCHED THEN UPDATE
--     the same with WHEN NOT MATCHED THEN INSERT
--     the same with, in addition, WHEN NOT MATCHED BY SOURCE AND t.d = '2026-12-05' THEN DELETE
--     MERGE ... ON FALSE WHEN NOT MATCHED THEN INSERT
--     the same with WHEN NOT MATCHED BY SOURCE AND FALSE THEN DELETE
--   refused ("Cannot query over table ... without a filter"):
--     ASSERT EXISTS(SELECT 1 FROM t)
--     ASSERT (SELECT COUNT(*) FROM t) > 0
--   refused, in a second round of the same day:
--     ASSERT 1 IN (SELECT k FROM t)
--     ASSERT ARRAY_LENGTH(ARRAY(SELECT k FROM t)) > 0
--     IF EXISTS(SELECT 1 FROM t) THEN ...
--     INSERT INTO log (k) SELECT COUNT(*) FROM t
--   accepted in that round:
--     ASSERT EXISTS(SELECT 1 FROM t WHERE d > '2000-01-01')
--   A third round of the same day, by an independent review, one run each. b is a variable, DECLARE b BOOL DEFAULT TRUE; open stands for EXISTS(SELECT 1 FROM t).
--   refused:
--     DELETE FROM t WHERE 1 = 1
--     DELETE FROM t WHERE 1 = 1 AND k = 2
--     UPDATE t ... WHERE TRUE OR k = 1
--     ASSERT EXISTS(SELECT 1 FROM t WHERE 1 = 1)
--     DELETE FROM t WHERE b
--     DELETE FROM t WHERE b AND k = 2
--     ASSERT EXISTS(SELECT 1 FROM t WHERE b)
--     ASSERT IF(open, TRUE, FALSE)
--     ASSERT CASE WHEN open THEN TRUE ELSE FALSE END
--     ASSERT IFNULL(open, TRUE)
--     ASSERT COALESCE(open, TRUE)
--     SELECT COUNT(*) FROM (SELECT k FROM t)
--     SELECT COUNT(*) FROM UNNEST([1]) AS u CROSS JOIN t
--     ASSERT (SELECT MAX(d) FROM t) IS NOT NULL
--     WITH w AS (a read of t with a filter on d, and one without) ...
--     MERGE ... ON b WHEN MATCHED THEN ...
--   accepted:
--     ASSERT NOT EXISTS(SELECT 1 FROM t WHERE FALSE)
--     ASSERT NOT (FALSE AND open)
--     ASSERT TRUE OR open
--     ASSERT IF(TRUE, TRUE, open)
--     MERGE ... ON t.k = s.k WHEN MATCHED AND FALSE THEN UPDATE
--     MERGE ... ON t.k = s.k WHEN NOT MATCHED BY SOURCE AND FALSE THEN DELETE
--   DELETE FROM t WHERE b was accepted with the value FALSE and refused with TRUE: the answer depends on the value.
--   A fourth round of the same day, by the same review, 19 statements, one run each, own table t per statement. w is the view SELECT k, v, d FROM t; the source s of a MERGE is one row of constants, and no MERGE has an INSERT clause.
--   refused:
--     SELECT ... FROM t WHERE TRUE QUALIFY ROW_NUMBER() OVER (PARTITION BY k ORDER BY d DESC) = 1
--     SELECT k FROM t GROUP BY k HAVING COUNT(DISTINCT d) > 1
--     SELECT ... FROM (SELECT ROW_NUMBER() OVER (ORDER BY d) AS r ... FROM t) WHERE r = 1
--     SELECT ... FROM t WHERE IF(d IS NULL, 1, 0) = 1
--     SELECT ... FROM (SELECT EXTRACT(DAY FROM d) AS x ... FROM t) WHERE x = 5
--     SELECT ... FROM s LEFT JOIN t ON t.k = s.k WHERE t.d IS NULL
--     SELECT 1 FROM w
--     SELECT ... FROM w WHERE k = 1
--   accepted:
--     SELECT ... FROM w WHERE d = '2026-12-05'
--     MERGE ... ON t.k = s.k WHEN MATCHED AND t.d = ... THEN UPDATE
--     MERGE ... ON t.k = s.k WHEN NOT MATCHED BY SOURCE AND t.d = ... THEN DELETE
--     MERGE ... ON t.k = s.k AND t.d = ... WHEN MATCHED THEN UPDATE
--     SELECT k FROM t LIMIT 0
--     SELECT MAX(k) FROM t LIMIT 0
--     open AND FALSE
--     open OR TRUE
--     DELETE FROM t WHERE k = 1 AND FALSE
--     DELETE FROM t WHERE EXISTS(SELECT 1 FROM t) AND FALSE
--     IF(FALSE, open, TRUE)

-- Cleanup
DROP TABLE ds.d20f_d;
DROP TABLE ds.d20f_src;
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
