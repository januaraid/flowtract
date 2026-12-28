# `FOR` が `UNNEST` の行をどの順に取るかを、BigQuery の実機で見た記録（2026-12-29）

**公式文書の述べること。** 手続き言語の頁の `FOR...IN` は、順序は「決まっていない。一番外側に `ORDER BY` か `UNNEST` の配列演算子があるときを除く」と述べ、`UNNEST` のときの順がどれかを書いていない。問い合わせの構文の頁と配列の頁は、`UNNEST` が要素の順序を失わせ、`WITH OFFSET` と `ORDER BY` で戻せると述べる。だから、要素の順であることは、公式文書からは決まらない。

**観測。** `ORDER BY` の無い小さな `FOR` を 4 つ、1 回ずつ実行した。どれも、回は配列の要素の順に進んだ。実行したのは BigQuery の開発環境を扱う別の作業者で、ここには、その報告を書き写した。

```sql
DECLARE s STRING DEFAULT ''; FOR r IN (SELECT x FROM UNNEST([3, 1, 2]) AS x) DO SET s = CONCAT(s, ',', CAST(r.x AS STRING)); END FOR; SELECT s;
-- ,3,1,2
```

```sql
DECLARE s STRING DEFAULT ''; FOR r IN (SELECT x FROM UNNEST(['c', 'a', 'b', 'c', 'd']) AS x WHERE x != 'a') DO SET s = CONCAT(s, ',', r.x); END FOR; SELECT s;
-- ,c,b,c,d
```

```sql
DECLARE s STRING DEFAULT ''; FOR r IN (SELECT DISTINCT x FROM UNNEST(['c', 'a', 'b', 'c', 'd']) AS x) DO SET s = CONCAT(s, ',', r.x); END FOR; SELECT s;
-- ,c,a,b,d
```

```sql
DECLARE s STRING DEFAULT ''; FOR r IN (SELECT a FROM UNNEST([STRUCT('z' AS a, 1 AS b), STRUCT('y', 2), STRUCT('x', 3)])) DO SET s = CONCAT(s, ',', r.a); END FOR; SELECT s;
-- ,z,y,x
```

**Flowtract での扱い。** この観測は、何の根拠にもしない。書かれた `FOR` の意味（`World.Listed`、`formal/Flowtract/GoogleSql/Tree/Script/Reference.lean`）は、`ORDER BY` が無ければ、どの順も許す。2 回以上の `FOR` は、`WITH OFFSET AS i ORDER BY i` が無ければ断る（4）。

**述べていないこと。** 有限回の観測で、証明ではない。大きな配列、`GENERATE_ARRAY`、ほかの日の実行では試していない。
