-- Rules of the model for which no page had been found, and the statements that try them.
--
-- RUN on 2026-12-28; the answers are in answers.json (`grounds`). `ds` stands for a dataset; tables, rows and functions are invented. "model" is what the formal model permits, written before the run; every answer was that. "else" says what another
-- answer would have changed. Each statement alone; those marked (x5) five times. X2, X3, X5 and X6 do not try a failure the model leaves out: the one conceivable there it permits anyway. A finite number of answers is an observation and no proof. The controls and part X were added for the run.
-- The lists that name these numbers: `GoogleSql.Core.uncountedErrors`, `GoogleSql.Core.observedValues`, `GoogleSql.Tree.Script.observed`.

-- Setup. 9223372036854775807 is the greatest INT64; two of them overflow.
CREATE TABLE ds.d20_a (k INT64, g INT64, x INT64);
CREATE TABLE ds.d20_b (k INT64, y INT64, v INT64);
INSERT INTO ds.d20_a (k, g, x) VALUES (1, 1, 5), (2, 1, 5);
INSERT INTO ds.d20_b (k, y, v) VALUES (1, 9, 1), (1, 1, 9223372036854775807), (1, 2, 9223372036854775807), (2, 9, 1);
CREATE TABLE ds.d20_c (k INT64, keep BOOL, v INT64);
INSERT INTO ds.d20_c (k, keep, v) VALUES (1, TRUE, 9223372036854775807), (3, FALSE, 9223372036854775807);
CREATE TABLE ds.d20_big_a AS SELECT n AS k, MOD(n, 10) AS g, 5 AS x FROM UNNEST(GENERATE_ARRAY(1, 200000)) AS n;
CREATE TABLE ds.d20_big_b AS SELECT n AS k, IF(r = 1, 9, 1) AS y, IF(r = 1, 1, 9223372036854775807) AS v FROM UNNEST(GENERATE_ARRAY(1, 200000)) AS n, UNNEST([1, 2, 3]) AS r;
CREATE TABLE ds.d20_pk (k INT64, g INT64, PRIMARY KEY (k) NOT ENFORCED);  -- 200,000 rows
CREATE TABLE ds.d20_fk (k INT64, y INT64, v INT64, FOREIGN KEY (k) REFERENCES ds.d20_pk (k) NOT ENFORCED);  -- the 600,000 rows of d20_big_b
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

-- E9, E10 controls: the sums that do overflow; model: fails with an overflow
SELECT a.g, SUM(b.v) AS s FROM ds.d20_big_a AS a JOIN ds.d20_big_b AS b ON a.k = b.k GROUP BY a.g;
SELECT SUM(v) AS s FROM ds.d20_c;

-- Part X: more forms (x5 each); model: succeeds.
-- X1 a join by declared keys, a group that does not exist; no row
SELECT a.k, SUM(b.v) s FROM ds.d20_fk b JOIN ds.d20_pk a ON b.k = a.k WHERE a.g = 99 GROUP BY a.k;
-- X2 declared keys, WHERE over the other side; 10 rows, s = 20000 in each
SELECT a.g, SUM(b.v) s FROM ds.d20_fk b JOIN ds.d20_pk a ON b.k = a.k WHERE b.y = 9 GROUP BY a.g;
-- X3 declared keys, grouped by the key; (200000, 1)
SELECT COUNT(*), MAX(s) FROM (SELECT a.k, SUM(b.v) s FROM ds.d20_fk b JOIN ds.d20_pk a ON b.k = a.k AND b.y > 5 GROUP BY a.k);
-- X4 a large table and a small one; 2
SELECT SUM(b.v) s FROM ds.d20_big_b b JOIN ds.d20_a a ON b.k = a.k AND b.y > a.x;
-- X5 a join without a match, grouped by the key of the large side; (0, NULL)
SELECT COUNT(*), MAX(s) FROM (SELECT b.k, SUM(b.v) s FROM ds.d20_big_b b JOIN ds.d20_a a ON b.k = a.k + 1000000 GROUP BY b.k);
-- X6 the condition outside a subquery that joins; 10 rows, s = 20000 in each
SELECT g, SUM(v) s FROM (SELECT a.g, b.v, b.y FROM ds.d20_big_a a JOIN ds.d20_big_b b ON a.k = b.k) WHERE y = 9 GROUP BY g;
-- X7 three tables, the condition over two of them; no row
SELECT a.g, SUM(b.v) s FROM ds.d20_big_a a JOIN ds.d20_big_b b ON a.k = b.k JOIN ds.d20_pk p ON p.k = b.k AND p.g + b.y > 1000 GROUP BY a.g;

-- Part F: how often a SQL function that stays computes its argument. Such calls were refused until this run.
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
-- O2b, O2c the same with GROUP BY f and with GROUP BY 1; model: the key of the group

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

-- Part R (R1 to R3, R7, R8): added after an independent review of the rules, run on 2026-12-28; the answers are in answers.json (`later`). The statements are written down from the report of the run: the rows of the tables of R7 and R8 are described
-- where the report gives no statement for them. model: succeeds, with the answer named.
-- R1 a temporary function that uses its argument twice; different = 0
CREATE TEMP FUNCTION f(x FLOAT64) AS (STRUCT(CAST(x AS STRING) AS p, CAST(x AS STRING) AS q)); SELECT COUNTIF(r.p != r.q) AS different FROM (SELECT f(RAND()) AS r FROM UNNEST(GENERATE_ARRAY(1, 1000)));
-- R2 a use for each of 1,000 elements in a query of the body, over 100 rows; 1
CREATE TEMP FUNCTION f(x FLOAT64) AS ((SELECT COUNT(DISTINCT x + 0 * n) FROM UNNEST(GENERATE_ARRAY(1, 1000)) AS n)); SELECT MAX(f(RAND())) AS most FROM UNNEST(GENERATE_ARRAY(1, 100));
-- R3 as R1, the function called by a second one; different = 0
-- R7 a window over one row at a time (x5), a table of two rows with the greatest INT64 each; both values
--   SUM(v) OVER (ORDER BY k ROWS BETWEEN CURRENT ROW AND CURRENT ROW)
-- R8a a row dropped because its array is empty (x5 with 2 rows, x5 with 200,000); the greatest INT64
--   SELECT SUM(a.v) FROM a, UNNEST(a.items)
-- R8b a subquery for a value with a condition inside (x5 with 2 rows, x5 with 200,000); the sum of the values
--   SUM(IFNULL((SELECT x.v FROM (SELECT * FROM b WHERE y = 9) x WHERE x.k = a.k), 9223372036854775807))
-- control: SUM(v) over the whole table fails with an overflow

-- Clean up
DROP TABLE ds.d20_a; DROP TABLE ds.d20_b; DROP TABLE ds.d20_c; DROP TABLE ds.d20_big_a; DROP TABLE ds.d20_big_b; DROP TABLE ds.d20_made; DROP TABLE ds.d20_fk; DROP TABLE ds.d20_pk;
DROP FUNCTION ds.d20_same; DROP FUNCTION ds.d20_same_any; DROP FUNCTION ds.d20_same_query;
