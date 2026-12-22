-- Questions of INV for real BigQuery. Fictional data only; every statement is a SELECT without tables unless said. Answers: EXPECTED = what the documents or the analyzer suggest.
-- Q2, Q4, Q5 were dropped: answered by the runs of the model study (18-20, 49, 59-62; 11, 64; 58).
-- Q1  QUALIFY without WHERE / GROUP BY / HAVING. Why: the pinned analyzer refuses it with the product settings (QUALIFY not reserved). EXPECTED: accepted, one row (1).
SELECT x FROM UNNEST([1,2,3]) AS x QUALIFY ROW_NUMBER() OVER (ORDER BY x) = 1;
-- Q3  the same with an aggregate in the branch not chosen. Why: the official reference may state an exception. EXPECTED: unknown, either 0 or a division error.
SELECT IF(COUNT(*) > 0, 0, SUM(DIV(1, d))) AS a FROM UNNEST([0]) AS d;
-- Q6  equality of arrays and JSON. Why: the analyzer accepts both, the documents say not comparable. EXPECTED: both rejected.
SELECT [1] = [1];
SELECT JSON '1' = JSON '1';
-- Q7  NaN, -0. EXPECTED: false, true, one group each (2 rows).
SELECT CAST('nan' AS FLOAT64) = CAST('nan' AS FLOAT64) AS a, CAST('-0.0' AS FLOAT64) = 0.0 AS b;
SELECT x, COUNT(*) AS n FROM UNNEST([CAST('nan' AS FLOAT64), CAST('nan' AS FLOAT64), 0.0, CAST('-0.0' AS FLOAT64)]) AS x GROUP BY x;
-- Q8  ties: two windows with the same ORDER BY. Why: W01, may the two orders of tied rows differ. EXPECTED: always equal in small runs (no proof).
SELECT COUNTIF(a != b) AS differing FROM (SELECT ROW_NUMBER() OVER (ORDER BY k) AS a, ROW_NUMBER() OVER (ORDER BY k, 1) AS b FROM (SELECT MOD(x, 7) AS k FROM UNNEST(GENERATE_ARRAY(1, 10000)) AS x));
-- Q9  NULL element in an output array. EXPECTED: an error that names the NULL element; the second gives 2.
SELECT [1, NULL] AS a;
SELECT ARRAY_LENGTH([1, NULL]) AS n;
-- Q10 calendar and zones. EXPECTED: 2026-02-28, 2024-02-29, then the zone data of BigQuery around the end of daylight saving.
SELECT DATE_ADD(DATE '2026-01-31', INTERVAL 1 MONTH), DATE_ADD(DATE '2023-02-28', INTERVAL 366 DAY), TIMESTAMP(DATETIME '2026-11-01 01:30:00', 'America/New_York'), TIMESTAMP(DATETIME '2026-03-08 02:30:00', 'America/New_York');
