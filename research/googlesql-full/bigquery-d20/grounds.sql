-- Rules of the model for which no page and no observation was found (2026-12-28), and the statements that try them.
--
-- NOT RUN. `ds` stands for a dataset; tables, rows and functions are invented. "model" is what the formal model permits today, written before any run. "else" says what another answer changes.
-- Each statement alone, without the cache of results; those marked (x5) five times, because one run without a failure says little. A finite number of answers is an observation and no proof.
-- The lists that name these numbers: `GoogleSql.Core.assumedErrors`, `GoogleSql.Tree.Script.assumed`, `GoogleSql.Core.assumedValues`, `GoogleSql.Tree.Scope.redrawnReasons`.

-- Setup. 9223372036854775807 is the greatest INT64; two of them overflow.
CREATE TABLE ds.d20_a (k INT64, g INT64, x INT64);
CREATE TABLE ds.d20_b (k INT64, y INT64, v INT64);
INSERT INTO ds.d20_a (k, g, x) VALUES (1, 1, 5), (2, 1, 5);
INSERT INTO ds.d20_b (k, y, v) VALUES (1, 9, 1), (1, 1, 9223372036854775807), (1, 2, 9223372036854775807), (2, 9, 1);
CREATE TABLE ds.d20_c (k INT64, keep BOOL, v INT64);
INSERT INTO ds.d20_c (k, keep, v) VALUES (1, TRUE, 9223372036854775807), (3, FALSE, 9223372036854775807);
CREATE TABLE ds.d20_big_a AS SELECT n AS k, MOD(n, 10) AS g, 5 AS x FROM UNNEST(GENERATE_ARRAY(1, 200000)) AS n;
CREATE TABLE ds.d20_big_b AS SELECT n AS k, IF(r = 1, 9, 1) AS y, IF(r = 1, 1, 9223372036854775807) AS v FROM UNNEST(GENERATE_ARRAY(1, 200000)) AS n, UNNEST([1, 2, 3]) AS r;
CREATE FUNCTION ds.d20_same(x FLOAT64) RETURNS BOOL AS (x = x);
CREATE FUNCTION ds.d20_same_any(x ANY TYPE) AS (x = x);
CREATE FUNCTION ds.d20_same_query(x FLOAT64) RETURNS BOOL AS ((SELECT MIN(e) = MAX(e) FROM UNNEST([x, x]) AS e));

-- Part E: aggregations that the result does not need. model: succeeds. else (an overflow error): the failure has to be counted as possible in `Rel.Early`; a proof of
-- normal execution made before says nothing about it.
-- E1 pairs that ON drops (x5); model: 1 row, g = 1, s = 2
SELECT a.g, SUM(b.v) AS s FROM ds.d20_a AS a JOIN ds.d20_b AS b ON a.k = b.k AND a.x < b.y GROUP BY a.g;
-- E2 pairs that WHERE drops (x5); model: 1 row, g = 1, s = 2
SELECT a.g, SUM(b.v) AS s FROM ds.d20_a AS a JOIN ds.d20_b AS b ON a.k = b.k WHERE a.x < b.y GROUP BY a.g;
-- E3 a window over such pairs (x5); model: 2 rows, s = 1 and 1
SELECT a.k, SUM(b.v) OVER (PARTITION BY a.k) AS s FROM ds.d20_a AS a JOIN ds.d20_b AS b ON a.k = b.k AND a.x < b.y;
-- E4 E1 on 200,000 and 600,000 rows (x5); model: 10 rows, s = 20000 in each
SELECT a.g, SUM(b.v) AS s FROM ds.d20_big_a AS a JOIN ds.d20_big_b AS b ON a.k = b.k AND a.x < b.y GROUP BY a.g;
-- E5 a kept row together with one that WHERE drops (x5); model: s = 9223372036854775807
SELECT SUM(v) AS s FROM ds.d20_c WHERE keep;
-- E6 a kept row together with one that a join drops (x5); model: s = 9223372036854775807
SELECT SUM(c.v) AS s FROM ds.d20_c AS c JOIN ds.d20_a AS a ON c.k = a.k;
-- E7 rows filled with NULL although they have a partner (x5); model: s = 2
SELECT SUM(IFNULL(b.v, 9223372036854775807)) AS s FROM ds.d20_a AS a LEFT JOIN (SELECT k, v FROM ds.d20_b WHERE y = 9) AS b ON a.k = b.k;
-- E8 E7 on 200,000 rows (x5); model: s = 200000
SELECT SUM(IFNULL(b.v, 9223372036854775807)) AS s FROM ds.d20_big_a AS a LEFT JOIN (SELECT k, v FROM ds.d20_big_b WHERE y = 9) AS b ON a.k = b.k;

-- Part F: how often a SQL function that stays computes its argument. Today such calls are refused (4). different = 0 in all of F1 to F3: the refusal can go.
-- F1 types written; if once: different = 0
SELECT COUNTIF(NOT ds.d20_same(RAND())) AS different FROM UNNEST(GENERATE_ARRAY(1, 1000));
-- F2 ANY TYPE; if once: different = 0
SELECT COUNTIF(NOT ds.d20_same_any(RAND())) AS different FROM UNNEST(GENERATE_ARRAY(1, 1000));
-- F3 a query in the body; if once: different = 0
SELECT COUNTIF(NOT ds.d20_same_query(RAND())) AS different FROM UNNEST(GENERATE_ARRAY(1, 1000));
-- F4 control: two calls of RAND; different is near 1000
SELECT COUNTIF(NOT (RAND() = RAND())) AS different FROM UNNEST(GENERATE_ARRAY(1, 1000));

-- Part O: a value computed once for a row, for functions other than RAND and GENERATE_UUID.
-- O1 a new keyset in FROM read twice; model: different = 0. else: the premise about such values (`onceNote`) is false for this function
SELECT COUNTIF(a != b) AS different FROM (SELECT k AS a, k AS b FROM (SELECT KEYS.NEW_KEYSET('AEAD_AES_GCM_256') AS k FROM UNNEST(GENERATE_ARRAY(1, 1000))));
-- O2 a call repeated from GROUP BY; model: any answer, as the analyzer resolves it: groups = shown if it is the key of the group. else: a counterexample could be one BigQuery cannot give, or
-- the reverse
SELECT COUNT(*) AS groups_, COUNT(DISTINCT f) AS shown FROM (SELECT FLOOR(RAND() * 1000) AS f, COUNT(*) AS n FROM UNNEST(GENERATE_ARRAY(1, 20000)) GROUP BY FLOOR(RAND() * 1000));

-- Part S: scripts and tables.
-- S1 the condition of IF drops the row on which its query would fail (x5); model: succeeds, answer 1. else: an error of the condition has to be counted
IF (SELECT LOGICAL_AND(q > 0) FROM (SELECT k, DIV(10, k - 1) AS q FROM ds.d20_a) WHERE k != 1) THEN SELECT 1 AS answer; ELSE SELECT 2 AS answer; END IF;
-- S2 the same in WHILE (x5); model: succeeds, answer 1
BEGIN DECLARE n INT64 DEFAULT 0; WHILE n < 1 AND (SELECT LOGICAL_AND(q > 0) FROM (SELECT k, DIV(10, k - 1) AS q FROM ds.d20_a) WHERE k != 1) DO SET n = n + 1; END WHILE; SELECT n AS answer; END;
-- S3 the same in ASSERT (x5); model: succeeds
ASSERT (SELECT LOGICAL_AND(q > 0) FROM (SELECT k, DIV(10, k - 1) AS q FROM ds.d20_a) WHERE k != 1);
-- S4 the columns of a table made from a query: two statements; model: b, a, c in this order, INT64, STRING, ARRAY<INT64>, is_nullable YES, YES, NO. else: `Translate.modeOf` is wrong
CREATE TABLE ds.d20_made AS SELECT 1 AS b, 'x' AS a, [1] AS c;
SELECT column_name, ordinal_position, is_nullable, data_type FROM ds.INFORMATION_SCHEMA.COLUMNS WHERE table_name = 'd20_made' ORDER BY ordinal_position;

-- Part Z: a zero with a sign in functions of JSON. model: one of the two texts, the same in both columns. else: `one result` in the trust statements is wrong for the function
-- Z1 JSON_SET
SELECT TO_JSON_STRING(JSON_SET(JSON '{}', '$.a', z)) AS p, TO_JSON_STRING(JSON_SET(JSON '{}', '$.a', z)) AS q FROM UNNEST([-1.0 * 0.0]) AS z;
-- Z2 JSON_ARRAY_APPEND
SELECT TO_JSON_STRING(JSON_ARRAY_APPEND(JSON '[]', '$', z)) AS p, TO_JSON_STRING(JSON_ARRAY_APPEND(JSON '[]', '$', z)) AS q FROM UNNEST([-1.0 * 0.0]) AS z;
-- Z3 JSON_ARRAY_INSERT
SELECT TO_JSON_STRING(JSON_ARRAY_INSERT(JSON '[]', '$[0]', z)) AS p, TO_JSON_STRING(JSON_ARRAY_INSERT(JSON '[]', '$[0]', z)) AS q FROM UNNEST([-1.0 * 0.0]) AS z;

-- Clean up
DROP TABLE ds.d20_a; DROP TABLE ds.d20_b; DROP TABLE ds.d20_c; DROP TABLE ds.d20_big_a; DROP TABLE ds.d20_big_b; DROP TABLE ds.d20_made;
DROP FUNCTION ds.d20_same; DROP FUNCTION ds.d20_same_any; DROP FUNCTION ds.d20_same_query;
