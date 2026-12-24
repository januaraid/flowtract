# (name, setup or query, sql). T is replaced by the dataset; every table is removed at the end.
SETUP = [
 "CREATE OR REPLACE TABLE T.d18_c (id INT64, name STRING, PRIMARY KEY (id) NOT ENFORCED)",
 "INSERT INTO T.d18_c VALUES (1,'a'),(1,'a2'),(2,'b')",
 "CREATE OR REPLACE TABLE T.d18_o (oid INT64, cid INT64, amount INT64, PRIMARY KEY (oid) NOT ENFORCED, FOREIGN KEY (cid) REFERENCES T.d18_c(id) NOT ENFORCED)",
 "INSERT INTO T.d18_o VALUES (10,1,5),(11,2,6),(12,9,7),(13,NULL,8)",
 "CREATE OR REPLACE TABLE T.d18_c0 (id INT64, name STRING)",
 "INSERT INTO T.d18_c0 SELECT * FROM T.d18_c",
 "CREATE OR REPLACE TABLE T.d18_o0 (oid INT64, cid INT64, amount INT64)",
 "INSERT INTO T.d18_o0 SELECT * FROM T.d18_o",
 "CREATE OR REPLACE TABLE T.d18_n (id INT64, PRIMARY KEY (id) NOT ENFORCED)",
 "INSERT INTO T.d18_n VALUES (1),(1),(2)",
 "CREATE OR REPLACE TABLE T.d18_s (k INT64, s STRUCT<a INT64 NOT NULL, b STRING>, r STRUCT<a INT64 NOT NULL, b STRING> NOT NULL, l ARRAY<STRUCT<a INT64 NOT NULL, b STRING>>, n STRUCT<i STRUCT<a INT64 NOT NULL>>)",
]
J = {
 "left_unused": "SELECT o.oid FROM T.d18_o{0} AS o LEFT JOIN T.d18_c{0} AS c ON o.cid = c.id ORDER BY 1",
 "inner_unused": "SELECT o.oid FROM T.d18_o{0} AS o JOIN T.d18_c{0} AS c ON o.cid = c.id ORDER BY 1",
 "left_used": "SELECT o.oid, c.name FROM T.d18_o{0} AS o LEFT JOIN T.d18_c{0} AS c ON o.cid = c.id ORDER BY 1, 2",
 "inner_used": "SELECT o.oid, c.name FROM T.d18_o{0} AS o JOIN T.d18_c{0} AS c ON o.cid = c.id ORDER BY 1, 2",
 "inner_count": "SELECT COUNT(*) AS n, SUM(o.amount) AS s FROM T.d18_o{0} AS o JOIN T.d18_c{0} AS c ON o.cid = c.id",
 "left_count": "SELECT COUNT(*) AS n, SUM(o.amount) AS s FROM T.d18_o{0} AS o LEFT JOIN T.d18_c{0} AS c ON o.cid = c.id",
 "right_unused": "SELECT o.oid FROM T.d18_c{0} AS c RIGHT JOIN T.d18_o{0} AS o ON o.cid = c.id ORDER BY 1",
 "exists": "SELECT o.oid FROM T.d18_o{0} AS o WHERE EXISTS (SELECT 1 FROM T.d18_c{0} AS c WHERE c.id = o.cid) ORDER BY 1",
 "in": "SELECT o.oid FROM T.d18_o{0} AS o WHERE o.cid IN (SELECT id FROM T.d18_c{0}) ORDER BY 1",
 "distinct_key": "SELECT DISTINCT id FROM T.d18_c{0} ORDER BY 1",
 "group_key": "SELECT id, COUNT(*) AS n FROM T.d18_c{0} GROUP BY id ORDER BY 1",
 "count_distinct": "SELECT COUNT(DISTINCT id) AS n FROM T.d18_c{0}",
 "scalar": "SELECT o.oid, (SELECT c.name FROM T.d18_c{0} AS c WHERE c.id = o.cid) AS name FROM T.d18_o{0} AS o WHERE o.oid = 11",
 "scalar_two": "SELECT o.oid, (SELECT c.name FROM T.d18_c{0} AS c WHERE c.id = o.cid) AS name FROM T.d18_o{0} AS o WHERE o.oid = 10",
 "row_number": "SELECT id FROM (SELECT id, ROW_NUMBER() OVER (PARTITION BY id ORDER BY name) AS n FROM T.d18_c{0}) WHERE n = 1 ORDER BY 1",
}
Q = {}
for k, v in J.items():
    Q[k + " declared"] = v.format(""); Q[k + " undeclared"] = v.format("0")
S = {
 "s1 parent NULL": "INSERT INTO T.d18_s VALUES (1, NULL, (1,'x'), [], NULL)",
 "s2 parent present, field NULL": "INSERT INTO T.d18_s VALUES (2, (NULL,'x'), (1,'x'), [], NULL)",
 "s3 required parent NULL": "INSERT INTO T.d18_s VALUES (3, (1,'x'), NULL, [], NULL)",
 "s4 required parent, field NULL": "INSERT INTO T.d18_s VALUES (4, (1,'x'), (NULL,'x'), [], NULL)",
 "s5 element, field NULL": "INSERT INTO T.d18_s VALUES (5, NULL, (1,'x'), [STRUCT(NULL AS a,'x' AS b)], NULL)",
 "s6 element NULL": "INSERT INTO T.d18_s VALUES (6, NULL, (1,'x'), [CAST(NULL AS STRUCT<a INT64, b STRING>)], NULL)",
 "s7 array NULL": "INSERT INTO T.d18_s VALUES (7, NULL, (1,'x'), NULL, NULL)",
 "s8 inner parent NULL": "INSERT INTO T.d18_s VALUES (8, NULL, (1,'x'), [], STRUCT(NULL))",
 "s9 inner present, field NULL": "INSERT INTO T.d18_s VALUES (9, NULL, (1,'x'), [], STRUCT(STRUCT(NULL)))",
 "s10 all present": "INSERT INTO T.d18_s VALUES (10, (3,NULL), (1,NULL), [STRUCT(4 AS a, CAST(NULL AS STRING) AS b)], STRUCT(STRUCT(5)))",
 "s11 update parent to NULL": "UPDATE T.d18_s SET s = NULL WHERE k = 10",
 "s12 update field to NULL": "UPDATE T.d18_s SET r.a = NULL WHERE k = 10",
 "s13 read": "SELECT k, s IS NULL AS s_null, s.a IS NULL AS sa_null, r.a AS ra, ARRAY_LENGTH(l) AS len, n IS NULL AS n_null, n.i IS NULL AS ni_null, n.i.a IS NULL AS nia_null FROM T.d18_s ORDER BY k",
 "s14 parent NULL is not equal to fields NULL": "SELECT k, s.a IS NULL AND s.b IS NULL AS both_null, s IS NULL AS parent FROM T.d18_s ORDER BY k",
}
Q |= S
CLEAN = [f"DROP TABLE IF EXISTS T.d18_{t}" for t in ("o","c","o0","c0","n","s")]
