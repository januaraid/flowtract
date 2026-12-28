# 絞り込みの要求（`require_partition_filter`）を満たす条件の形を、BigQuery の実機で確かめた記録（2026-12-28）

同じ日の、変数に入った NULL の配列の記録は、[null-array-variables.md](null-array-variables.md) に、`ROLLBACK` と一時テーブルの記録は、[rollback-temporary-tables.md](rollback-temporary-tables.md) にある。 2026-12-29 の、`FOR` が `UNNEST` の行を取る順の記録は、[for-unnest-order.md](for-unnest-order.md) にある。

20 回目の指示の P3-5。架空の小さな表だけを使った。文は [partition-filter.sql](partition-filter.sql)、答えは [answers.json](answers.json) にある。

- **実行のしかた**: 66 の文を 1 回ずつ。どれも、変数の宣言を 1 つ置いたスクリプトの、ただ 1 つの問い合わせとして、結果のキャッシュを使わずに実行した。表は 1 行ずつ。実行したのは BigQuery の開発環境を扱う別の作業者で、ここには、その報告を書き写した。
- **答え**: 66 のすべてが、実行の前に書いた予想のとおりだった。条件の無い K1〜K3 は断られ、ほかの 63 は受け付けられた。

| 部 | 確かめたこと | 数 | 答え |
|---|---|---|---|
| K | 条件が無い（3）、定数と比べる（3） | 6 | 断られた 3、受け付けた 3 |
| V | 列と比べる値を計算する関数 | 37 | どれも受け付けた |
| C | 公式文書がパーティションの除外について挙げる、列の関数の形 | 14 | どれも受け付けた |
| U | `DATE_TRUNC` と `TIMESTAMP_TRUNC` の、確かめていなかった単位 | 9 | どれも受け付けた |

**Flowtract での扱い。** 受け付けた形を、`formal/Flowtract/GoogleSql/Tree/Pruned.lean` の一覧に、この観察を根拠として加えた。関数、単位、引数の順、書式は、試したものだけである（`DATE_ADD` などの単位は `DAY`、`EXTRACT` は `YEAR` と TIMESTAMP の `DATE`、`FORMAT_TIMESTAMP` は 3 つの書式）。定数を置く引数には、値が実行の前に決まる式のどれも認め、比較の種類とテーブルの分割の単位は限らない。

**述べていないこと。** 有限回の観測で、証明ではない。試していない形（ほかの単位、引数の順、時間帯の引数、`SAFE.` の付いた関数）のことは、分からない。実際に除外されるパーティションの数は、見ていない。

## 分割の式と、絞り込みの残る形（2026-12-28）

[partition-forms.sql](partition-forms.sql) の K、P、I、O、N、C の部の 64 の文と、その後に Q の部の 53 の文を 1 回ずつ、架空の表だけで実行した。答えは、文ごとに同じファイルに書いてある。実行したのは、BigQuery の開発環境を扱う別の作業者で、ここには、その報告を書き写した。

| 部 | 確かめたこと | 数 | 答え |
|---|---|---|---|
| K | 条件が無い | 6 | どれも断られた |
| P | 公式文書が挙げる関数の、確かめていなかった単位と、時間帯の引数 | 28 | 26 は受け付けた。**P27 と P28（`EXTRACT(YEAR FROM ts AT TIME ZONE …)` と `FORMAT_TIMESTAMP('%F', ts, 時間帯)`）は断られた** |
| I | 取り込みの時刻の疑似列 | 6 | どれも受け付けた |
| O | 文書が決めていない条件 | 14 | O1〜O7、O9〜O12 は受け付けた。O8（`IS NOT DISTINCT FROM`）、O13、O14 は断られた |
| N | 整数の範囲の分割 | 4 | N1〜N3 は受け付けた。N4（列の計算）は断られた |
| C | テーブルを作る分割の式 | 6 | C1〜C3 は断られた。C4〜C6 は受け付けた |
| Q | 隣の形（ほかの単位、ほかの型の列、長い `OR` と `NOT IN`、行を変える文） | 53 | Q5（`TIMESTAMP_TRUNC(ts, HOUR, 時間帯)`）と、対照の Q50（`OR` の片側が別の列の条件）は断られた。ほかの 51 は受け付けた |

予想と違ったのは、P27、P28、O8、Q5（断られた）と、O12（TIMESTAMP の列の `DATE_TRUNC(ts, DAY)`）、C6（`PARTITION BY DATE_TRUNC(ts, MONTH)`）（受け付けた）である。C6 で作られた表がどう分割されたかは、見ていない。

同じ表で、報告にある 31 の形も 1 回ずつ実行した（報告は形だけを書くので、文は残していない）。

- 受け付けた: `EXTRACT(YEAR FROM ts)` の `=` と `>=`、`EXTRACT(YEAR FROM d) =`、`EXTRACT(YEAR FROM dt) =`、`EXTRACT(DATE FROM ts) >=`、`EXTRACT(DATE FROM ts AT TIME ZONE 'UTC') >=`、`DATE(ts, 'Asia/Tokyo') >=`、`FORMAT_TIMESTAMP` の `'%F'` と `'%Y%m%d'` の `>=`、`TIMESTAMP_TRUNC(ts, MONTH, 'Asia/Tokyo') >=`、`DATE_TRUNC(d, MONTH)` の `=` と 2 つの日付の `IN`、`DATE_TRUNC(d, WEEK(TUESDAY)) =`、`DATE_DIFF(d, 日付, MONTH) = 0`、`TIMESTAMP_DIFF(ts, 時刻, HOUR) < 1000`、`TIMESTAMP_TRUNC(ts, ISOWEEK) =`、`DATE_DIFF(CURRENT_DATE(), d, DAY) <= 30`、`DATE_DIFF(d, CURRENT_DATE(), DAY) >= -30`、`CAST(ts AS DATE) >=`
- 断られた: `EXTRACT(YEAR FROM ts AT TIME ZONE 'UTC') =`、同じ式の `'Asia/Tokyo'` の `>=`、`DATETIME(ts, 'Asia/Tokyo') >=`、`FORMAT_TIMESTAMP` の `'%Y-%m' =`、`'%d/%m/%Y' =`、`'%Y-%m-%d'` と `'Asia/Tokyo'` の `=`、`FORMAT_DATE` の `'%F' >=`、`'%Y-%m' =`、`'%d/%m/%Y' =`、`FORMAT_DATETIME('%F', dt) >=`、`FORMAT('%t', d) >=`、`CAST(d AS STRING) >=`

**Flowtract での扱い。** 「文書が挙げる関数なら、ほかの引数が定数であれば、どれも要求を満たす」という読み方は、P27 と P28 で否定された。関数、列の型、引数の数と順、単位、書式は、受け付けるのを観察したものだけを認める（`formal/Flowtract/GoogleSql/Tree/Pruned.lean` の `columnForms`）。O と Q の部で受け付けた条件は、文書に無いので、観察だけを根拠に認める。`IS NULL`、`IS NOT NULL`、`!=`、`NOT IN` は、列そのものについてのものに限る（`Expr.columnAlone?`）。`OR` は、どの側も、同じ列だけについての認める条件であるときに限る（`Expr.restricts`）。どの条件の組も試したわけではない。入力テーブルの INT64 の列の条件は、宣言が分割のしかたを書けないので、前提を残す。C6 の形は、文書に無いので、断ったままにする。

**MERGE のソース。** 絞り込みと認めるかどうかは、MERGE ではソースにもよる。どの条件も、`s.v = t.v` と `AND` でつないだ。文は残していない（形は [partition-forms.sql](partition-forms.sql) の M の部）。どの MERGE も、句は `WHEN MATCHED THEN UPDATE` と `WHEN NOT MATCHED THEN INSERT` の 2 つで、`WHEN NOT MATCHED BY SOURCE` は無い。`UPDATE` は、分割の列を書き換えるものと、2 つだけ、ほかの列 `v` を書き換えるもの（`_PARTITIONTIME` のものと、テーブルをソースに dbt の条件を TIMESTAMP の列で試したものの 1 つ）である。

| ソース | 条件 | 答え |
|---|---|---|
| テーブルを読む問い合わせ | dbt が加える `(c IS NULL OR c IS NOT NULL)` を DATE、TIMESTAMP、DATETIME の列で。TIMESTAMP の列では、`ts >=`、`DATE(ts) >=`、`TIMESTAMP_TRUNC(ts, DAY) >=`、`IS NULL`、`IS NOT NULL`、`=` か `IS NULL` も | どれも受け付けた |
| 定数の行 | dbt が加える条件を、DATE、TIMESTAMP、DATETIME、INT64 の列と `_PARTITIONTIME` で。ほかの条件は試していない | どれも断られた |

dbt の条件の DELETE（TIMESTAMP と DATETIME の列）と UPDATE（TIMESTAMP の列）は、受け付けた。定数の行をソースにして `INSERT` の無い MERGE は、このときには試していない（2026-12-28 の V の部の終わりにある）。2026-12-26 に受け付けた、`INSERT` の無い MERGE のソースが何だったかは、記録に無い。そのため、`INSERT` のある MERGE では、`ON` の絞り込みを、ソースの行がどれもテーブルから来ると分かるときだけ数える。`INSERT` の無い MERGE では、2026-12-28 の V の部の後、ソースが何でも、`ON` の絞り込みを数える。どちらでも、`ON FALSE` は、ソースがテーブルを読むときだけ数える。数えないときは、前提を残す。

**MERGE の `WHEN NOT MATCHED BY SOURCE`。** DATE の列 `d` で分割したテーブルと、ふつうのテーブルのソースで、1 回ずつ試した（形は partition-forms.sql の S の部）。

| 句 | 条件 | 答え |
|---|---|---|
| `INSERT` と `BY SOURCE`（`WHEN MATCHED` はあってもなくても） | `d >= 定数` か `d = 定数` を、`ON`、`BY SOURCE` の条件、`WHEN MATCHED`、そのすべてに | どれも断られた |
| 同じ句で `ON FALSE` | `BY SOURCE` の条件に絞り込み。`(d IS NULL OR d IS NOT NULL)` も | 受け付けた |
| `WHEN MATCHED` と `BY SOURCE`、`INSERT` なし | `>=`、`=`、`!=`、2 つの `=` の `OR`、`DATE_TRUNC(d, MONTH) =` を、`ON` と `BY SOURCE` の両方に。`BY SOURCE` だけに。`ON` に `d IS NOT NULL`、`BY SOURCE` に `d >= 定数` | どれも受け付けた |
| 同じ句 | `BY SOURCE` の条件に `d IS NOT NULL`、`d IS NULL`、その 2 つの `OR`。`ON` に `d >= 定数` があるときも | どれも断られた |

同じ日に、`ON t.d >= 定数 AND s.k = t.k` で、`INSERT` と、`t.d >= 定数` を条件に持つ `BY SOURCE` のある文を、もう 1 度試し、断られた（"Cannot query over table … without a filter over column(s) 'd'"）。

そのため、`INSERT` と `BY SOURCE` の両方があるときと、`BY SOURCE` の条件が `IS NULL`、`IS NOT NULL`、`NOT IN` を部分に含むときは、`ON FALSE` でなければ、前提を残す（`Dml.filters`、`Expr.nullTests`）。要求すると分かっているテーブル（設定、`CREATE TABLE … OPTIONS`）を変えるときは、前提にせずに断る。`INSERT` と `BY SOURCE` の両方がある文で断らないのは、`ON FALSE` で、どの `BY SOURCE` の条件も、`FALSE` か分割の列を絞るものだけである（V の部）。`INSERT` の無い文では、`BY SOURCE` の条件が `IS NULL`、`IS NOT NULL`、その `OR` だけのものを断る（`Command.unfiltered`、`Scope.demandFault?`）。`NOT IN` は、そこでは試していない。`BY SOURCE` だけに絞り込みがある形は、受け付けられた。断らずに前提を残す。独立のレビューが、規則が認めるほかの形も試し、どれも受け付けられた（T の部）。

**作ったのと同じスクリプトの中で変える文（U の部）。** 同じ日に、`CREATE OR REPLACE TABLE … PARTITION BY d OPTIONS (require_partition_filter = TRUE) AS SELECT …` の後の文を、同じスクリプトで 1 回ずつ試した。

| 文 | 答え |
|---|---|
| `MERGE … ON s.k = t.k WHEN MATCHED THEN UPDATE` | 断られた（"Cannot query over table … without a filter over column(s) 'd'"） |
| `UPDATE … SET v = 20 WHERE k = 1` | 断られた（同じ文面） |
| 同じ `MERGE` で `ON s.k = t.k AND t.d > '2000-01-01'` | 受け付けた |
| `MERGE … ON FALSE WHEN MATCHED THEN UPDATE … WHEN NOT MATCHED BY SOURCE AND t.d = '2026-12-05' THEN DELETE` | 受け付けた |

そのため、ノードの設定が要求を書くテーブルを、ノード自身が作った後に変える文も、同じ規則で断る（`Dml.unfiltered`、`Translate.openFault?`）。`DELETE` は試しておらず、`UPDATE` と同じとみなす。

**`ON FALSE`、`FALSE` の条件、`ASSERT` の中の読み取り（V の部）。** 同じ日に、`d` での絞り込みを要求する表を文ごとに作り、1 回ずつ試した。

| 文 | 答え |
|---|---|
| `DELETE FROM t WHERE FALSE` | 受け付けた |
| `DELETE FROM t WHERE b`（`b` は、値が FALSE の BOOL の変数） | 受け付けた |
| `MERGE … ON FALSE WHEN MATCHED THEN UPDATE` | 受け付けた |
| 上に `WHEN NOT MATCHED THEN INSERT` を加えたもの | 受け付けた |
| さらに `WHEN NOT MATCHED BY SOURCE AND t.d = '2026-12-05' THEN DELETE` を加えたもの | 受け付けた |
| `MERGE … ON FALSE WHEN NOT MATCHED THEN INSERT` | 受け付けた |
| 上に `WHEN NOT MATCHED BY SOURCE AND FALSE THEN DELETE` を加えたもの | 受け付けた |
| `ASSERT EXISTS(SELECT 1 FROM t)` | 断られた（"Cannot query over table … without a filter"） |
| `ASSERT (SELECT COUNT(*) FROM t) > 0` | 断られた（同じ文面） |
| `ASSERT 1 IN (SELECT k FROM t)` | 断られた |
| `ASSERT ARRAY_LENGTH(ARRAY(SELECT k FROM t)) > 0` | 断られた |
| `IF EXISTS(SELECT 1 FROM t) THEN …` | 断られた |
| `INSERT INTO log (k) SELECT COUNT(*) FROM t` | 断られた |
| `ASSERT EXISTS(SELECT 1 FROM t WHERE d > '2000-01-01')` | 受け付けた |

独立のレビューが、同じ日に、さらに 22 の文を 1 回ずつ試した。`b` は、`DECLARE b BOOL DEFAULT TRUE` の変数、`open` は `EXISTS(SELECT 1 FROM t)` である。

| 文 | 答え |
|---|---|
| `DELETE FROM t WHERE 1 = 1` | 断られた |
| `DELETE FROM t WHERE 1 = 1 AND k = 2` | 断られた |
| `UPDATE t … WHERE TRUE OR k = 1` | 断られた |
| `ASSERT EXISTS(SELECT 1 FROM t WHERE 1 = 1)` | 断られた |
| `DELETE FROM t WHERE b` | 断られた |
| `DELETE FROM t WHERE b AND k = 2` | 断られた |
| `ASSERT EXISTS(SELECT 1 FROM t WHERE b)` | 断られた |
| `ASSERT IF(open, TRUE, FALSE)` | 断られた |
| `ASSERT CASE WHEN open THEN TRUE ELSE FALSE END` | 断られた |
| `ASSERT IFNULL(open, TRUE)` | 断られた |
| `ASSERT COALESCE(open, TRUE)` | 断られた |
| `SELECT COUNT(*) FROM (SELECT k FROM t)` | 断られた |
| `SELECT COUNT(*) FROM UNNEST([1]) AS u CROSS JOIN t` | 断られた |
| `ASSERT (SELECT MAX(d) FROM t) IS NOT NULL` | 断られた |
| `WITH` の 1 つの名前の中で、`t` を、絞って 1 度、絞らずに 1 度読む問い合わせ | 断られた |
| `MERGE … ON b WHEN MATCHED THEN …` | 断られた |
| `ASSERT NOT EXISTS(SELECT 1 FROM t WHERE FALSE)` | 受け付けた |
| `ASSERT NOT (FALSE AND open)` | 受け付けた |
| `ASSERT TRUE OR open` | 受け付けた |
| `ASSERT IF(TRUE, TRUE, open)` | 受け付けた |
| `MERGE … ON t.k = s.k WHEN MATCHED AND FALSE THEN UPDATE` | 受け付けた |
| `MERGE … ON t.k = s.k WHEN NOT MATCHED BY SOURCE AND FALSE THEN DELETE` | 受け付けた |

`DELETE FROM t WHERE b` は、変数の値が FALSE のとき受け付けられ、TRUE のとき断られた。受け付けるかどうかが値によるので、変数だけの条件は、絞り込みに数えない。

そのため、要求すると分かっているテーブルについては、認める絞り込み（`Expr.prunes`）があるときと、何も読まないと分かる形のときだけ通し、ほかは断る（`Dml.unfiltered`、`Scan.openReads`）。何も読まない形とは、定数 FALSE だけの条件か、FALSE を `AND` でつないだもの（`Expr.isNever`）、`LIMIT 0`、`FALSE AND …`、`TRUE OR …`、`IF` の選ばれない側（`Expr.reached`）である。`CASE`、`COALESCE`、`IFNULL` の、定数の後ろの読み取りは試しておらず、断る。`SET`・`DECLARE`・`WHERE` の中の `EXISTS`・`IN`・`ARRAY`、外側の行の列を使う副問い合わせも試していない。試した形と同じに扱う。
絞り込みはあるが、公式文書が要求を満たすと書いていない所（`WITH`、`GROUP BY`、集合演算、窓関数の外側、`JOIN` の `ON`）にあるときと、`BY SOURCE` だけに絞り込みがあるときは、前提を残し、その文を名指す（`Translate.unsettledText`）。要求するかどうかが分からない入力テーブルについての規則（`Dml.filters`）も、FALSE の条件と、`INSERT` の無い `MERGE` のどの句にも絞り込みがある形を数えるようにした。

同じ独立のレビューが、同じ日に、さらに 19 の文を 1 回ずつ試した。文ごとに、`d` で分割し、絞り込みを要求する表 `t` を作った。`w` は `SELECT k, v, d FROM t` のビュー、`MERGE` のソース `s` は、定数だけの 1 行で、`INSERT` の句は無い。

| 文 | 答え |
|---|---|
| `SELECT … FROM t WHERE TRUE QUALIFY ROW_NUMBER() OVER (PARTITION BY k ORDER BY d DESC) = 1` | 断られた |
| `SELECT k FROM t GROUP BY k HAVING COUNT(DISTINCT d) > 1` | 断られた |
| `SELECT … FROM (SELECT ROW_NUMBER() OVER (ORDER BY d) AS r … FROM t) WHERE r = 1` | 断られた |
| `SELECT … FROM t WHERE IF(d IS NULL, 1, 0) = 1` | 断られた |
| `SELECT … FROM (SELECT EXTRACT(DAY FROM d) AS x … FROM t) WHERE x = 5` | 断られた |
| `SELECT … FROM s LEFT JOIN t ON t.k = s.k WHERE t.d IS NULL` | 断られた |
| `SELECT 1 FROM w` | 断られた |
| `SELECT … FROM w WHERE k = 1` | 断られた |
| `SELECT … FROM w WHERE d = '2026-12-05'` | 受け付けた |
| `MERGE … ON t.k = s.k WHEN MATCHED AND t.d = … THEN UPDATE` | 受け付けた |
| `MERGE … ON t.k = s.k WHEN NOT MATCHED BY SOURCE AND t.d = … THEN DELETE` | 受け付けた |
| `MERGE … ON t.k = s.k AND t.d = … WHEN MATCHED THEN UPDATE` | 受け付けた |
| `SELECT k FROM t LIMIT 0` | 受け付けた |
| `SELECT MAX(k) FROM t LIMIT 0` | 受け付けた |
| `open AND FALSE` | 受け付けた |
| `open OR TRUE` | 受け付けた |
| `DELETE FROM t WHERE k = 1 AND FALSE` | 受け付けた |
| `DELETE FROM t WHERE EXISTS(SELECT 1 FROM t) AND FALSE` | 受け付けた |
| `IF(FALSE, open, TRUE)` | 受け付けた |

そのため、上の段の条件が絞り込みになるのは、分割の列をそのままか、認める関数で変えただけの列（`columnForms`）についてのときだけで、外部結合の行が無いことがある側の列では、ならない（`OpenRead.through`、`OpenRead.joined`）。ビューを読む文は、ビューの問い合わせをそこに書いたのと同じに調べる（`Translate.viewReads`、`Translate.breaksDemand`）。`INSERT` の無い `MERGE` では、`ON` の絞り込みが、ソースによらず足りる（`Dml.filters`）。`GROUPING SETS`、テーブル関数の外側の条件、行が無いことがある側についてのほかの条件は、試していない。断る。

**条件を書く場所（2026-12-28、1 回ずつ）。** 実行したのは別の作業者で、ここには、その報告を書き写した。報告は形だけを挙げ、文そのものは残っていない。架空の 1 行の表を、DATE の列 `d` で分割し、`d` での絞り込みを要求した。条件は、断りのないところでは、表を読む所の外側に書いた `d = 定数` である。

| 表を読む所と条件の間にあるもの | 答え |
|---|---|
| ほかの列での `PARTITION BY` の窓関数 | 受け付けた |
| `PARTITION BY d` の窓関数 | 受け付けた |
| `GROUP BY d` | 受け付けた |
| `UNION ALL` | 受け付けた |
| `UNION DISTINCT` | 受け付けた |
| 2 度読む `WITH`（読む所のそれぞれに条件） | 受け付けた |
| `PIVOT` | 受け付けた |
| `TABLESAMPLE`（100 PERCENT） | 受け付けた |
| `LIMIT 10` | 断られた（"… without a filter over column(s) 'd' that can be used for partition elimination"） |
| 再帰の `WITH`（条件はその外） | 断られた（同じ文面） |
| ほかの列での `GROUP BY`（条件は `MAX(d)` について） | 断られた（同じ文面） |
| 条件なし | 断られた（同じ文面） |

条件をどこにも書かない、次の形も試した。どれも受け付けた：`EXISTS` の中の `LIMIT 0`、`CROSS JOIN`・`LEFT JOIN`・`UNION ALL` の片側の `LIMIT 0`、`EXISTS` の中の `WHERE FALSE`。

そのため、0 行でない `LIMIT` と再帰の外側の条件は、絞り込みに数えずに断る（`Scan.openReads`）。受け付けた形については、公式文書が、要求を満たすとは書いていないので、前提を残す。`FOR SYSTEM_TIME AS OF` で過去の状態を絞らずに読む文は試しておらず、断る。

**マテリアライズドビューと、列の名前（2026-12-28、1 回ずつ）。** 実行したのは別の作業者で、ここには、その報告を書き写した。`t` は、`d` での絞り込みを要求する表である。

| 文 | 答え |
|---|---|
| ``SELECT x AS `$key` FROM (SELECT 1 AS x)`` | 受け付けた |
| `CREATE MATERIALIZED VIEW mv AS SELECT d, k, v FROM t` | 受け付けた |
| `SELECT k FROM mv` | 断られた（"Cannot query over table … without a filter over column(s) 'd' that can be used for partition elimination"） |
| `SELECT k FROM mv WHERE d = DATE '2026-12-05'` | 受け付けた |

そのため、列の名前だけでは、Flowtract が加えた文かどうかは分からない（`Node.keyedIn`）。マテリアライズドビューを読む文は、ビューを読む文と同じに調べる（`Translate.viewReads`）。マテリアライズドビューの更新に絞り込みが要るかどうかは試していないので、マテリアライズドビューそのものについての前提は残す。

**述べていないこと。** 有限回の観測で、証明ではない。

## 根拠の見つからなかった規則の観測（2026-12-28）

[grounds.sql](grounds.sql) は、公式文書に根拠が見つからなかった規則と、それを確かめる文である。答えは [answers.json](answers.json) の `grounds` にある。

- **実行のしかた**: 架空の表だけを使った。E、X、S1〜S3 は 5 回ずつ、ほかは 1 回。実行したのは、BigQuery の開発環境を扱う別の作業者で、ここには、その報告を書き写した。対照（E9、E10）は、実行した回数の報告が無い。対照と X は、実行のときに加えた。
- **答え**: どの答えも、実行の前に書いた、モデルの述べるものだった。失敗したのは、失敗するはずの対照だけだった。

| 部 | 確かめたこと | 答え | Flowtract での扱い |
|---|---|---|---|
| E、X | 結果に要らない組や行の上で、集約や窓関数が計算され、あふれて失敗するか（15 の文。うち X2、X3、X5、X6 で考えられる失敗は、モデルがもともと許すもので、この問いを試していない） | 失敗は無かった | そのような実行のしかたを挙げる文書もソースも無いので、モデルに入れない。失敗を見なかったことは、補助にすぎない。起こらないと述べるページも無いので、外部で確認する前提として報告に挙げる（`Core.uncountedErrors`、`Translate.droppedPremise`） |
| F | 残る SQL の関数が、引数を 1 回だけ計算するか | 1000 行のどれでも、同じ値だった | 断るのをやめた。値の変わる関数についての前提（`Tree.onceNote`）を挙げる |
| O1 | `KEYS.NEW_KEYSET` でも、一度計算した値が同じか | 1000 行のどれでも、同じ値だった | 同じ前提を挙げる |
| O2 | `GROUP BY` の式を SELECT で繰り返すと、計算し直されるか | 繰り返した呼び出しは、計算し直された。`GROUP BY f` と `GROUP BY 1` は、そうではなかった | 解析器の読み方と同じ |
| S1〜S3 | `IF`、`WHILE`、`ASSERT` の条件が、落とす行での失敗で止まらないか | 止まらなかった | 変えない（`Tree.Script.observed`） |
| S4 | 問い合わせから作った表の列の、順序、型、NULL の可否 | モデルのとおり | 変えない |
| Z | JSON を変える 3 つの関数が、`-0.0` を 1 通りに書くか | 2 つの列とも `-0.0` | 変えない |

**述べていないこと。** 有限回の観測で、証明ではない。E と X で試したのは、INT64 の `SUM` だけで、ほかの集約関数、分割かクラスタ化された表、もっと大きい表では試していない。F は、RAND だけである。O1 のほかに、`Tree.drawnNames` の関数は試していない。`RAISE` と `CASE` の条件は試していない。
根拠の無い規則で残るのは、行を変える 1 つの文の中の副問い合わせが、どれもその文の前の表を読むこと（`Tree.Script.assumed`）だけで、確かめる文を書けない。

## 独立レビューの後の追加の観測（2026-12-28）

R1〜R3、R7、R8 の文は [grounds.sql](grounds.sql) の R の部、R4〜R6 は [partition-filter.sql](partition-filter.sql) の R の部、答えは [answers.json](answers.json) の `later` にある。架空の表だけを使い、結果のキャッシュは使わなかった。実行したのは、BigQuery の開発環境を扱う別の作業者で、ここには、その報告を書き写した。
どの答えも、モデルの述べるものだった。

| 番号 | 確かめたこと | 回数 | 答え |
|---|---|---|---|
| R1〜R3 | 一時的な SQL の関数が、引数を 1 回だけ計算するか（STRUCT の 2 か所、副問い合わせの中の 1,000 行、別の関数を通して） | 1 回ずつ | どの行でも同じ値だった |
| R4/R5 | 分割の列の関数を、変数の引数、`IN`、`IN UNNEST`、`BETWEEN` などと組み合わせた条件（6 つ） | 1 回ずつ | どれも受け付けた |
| R6 | C1〜C14 と U4〜U9 を、時間か月で分割したテーブルで（35 の文） | 1 回ずつ | どれも受け付けた |
| R7 | 窓関数の範囲の外の行であふれて失敗するか（2 行） | 5 回 | 失敗は無かった |
| R8a | 配列が空で落ちる行を足したときだけあふれる合計 | 2 行で 5 回、200,000 行で 5 回 | 失敗は無かった |
| R8b | 副問い合わせの値が、一致する行が無いものとして計算され、あふれて失敗するか | 2 行で 5 回、200,000 行で 5 回 | 失敗は無かった |
| 対照 | テーブル全体の `SUM(v)` | 1 回 | あふれて失敗した |

有限回の観測で、証明ではない。R7 と R8 も、INT64 の `SUM` だけである。

## 2 回目の再レビューのための観測（2026-12-28）

架空の値だけを使った。T1〜T3 は、3 行と 200,000 行で 5 回ずつ、U1〜U5 は 1 回ずつ。実行したのは別の作業者で、ここには、その報告を書き写した。文は、報告にあったものだけを書く。答えは [answers.json](answers.json) の `second` にある。

| 番号 | 確かめたこと | 答え |
|---|---|---|
| T1 | 等しい、INT64 の最大の値についての `SUM(DISTINCT v)` が、除いた行も足してあふれるか | 値を返した。あふれなかった |
| T2 | 副問い合わせの値の集約の上に、グループのキーの条件があるとき、失敗するか | 値を返した |
| T3 | `SUM(v HAVING MAX d)` | BigQuery が断る（Unsupported having modifier in the aggregate function sum） |
| U1〜U4 | 再帰の中で、自分自身への参照の上の `MAX`、`ROW_NUMBER() OVER ()`、`SELECT DISTINCT`、`GROUP BY` | どれも BigQuery が断る（unsupported query pattern using WITH RECURSIVE） |
| U5 | 再帰の中の、自分自身への参照と `UNNEST` のコンマ結合 | 受け付けた |

有限回の観測で、証明ではない。

## 期限で行が消えた後の、宣言された外部キー（2026-12-28）

架空の表だけを使った。親 `p(id, day)` は `day` で分割し、主キー `id` を宣言した。子 `c(pid)` には、`p.id` を指す外部キーを宣言し、`p` に在る値の行を 1 つ入れた。その後で、`p` の行を無くした。どの文も 1 回ずつ。実行したのは別の作業者で、ここには、その報告を書き写した。答えは [answers.json](answers.json) の `lost` にある。

| 番号 | `p` の行が無くなった理由 | 文 | 答え |
|---|---|---|---|
| L1 | 分割の期限 | `SELECT COUNT(*) FROM p` | 0 |
| L2 | 分割の期限 | `SELECT c.pid FROM c JOIN p q ON c.pid = q.id` | 1（内部結合なのに、行が残る） |
| L3 | 分割の期限 | L2 の結果を一時テーブルに書く | 1 |
| L4 | 分割の期限 | L2 の出力に `q.day` を加える | 行は無い |
| L5 | `DELETE` | L1、L2 と同じ | 0 と 1 |

期限で行が消えた後も、2 つのキーは残っていた。

**Flowtract での扱い。** 外部キーは、前から在る行について、参照先を誰が作るかによらず、最初の文の前に確かめる（`Tree.Scope.firstChecks`、`Translate.step_keys_first`）。

有限回の観測で、証明ではない。

## スクリプトの意味のための観測（2026-12-28）

架空の名前と値だけを使い、1 回ずつ実行した。実行したのは別の作業者で、ここには、その報告を書き写した。文は、報告にあったものだけを書く。答えは [answers.json](answers.json) の `script` にある。

| 番号 | 確かめたこと | 答え |
|---|---|---|
| V1〜V3 | `DECLARE a, b … DEFAULT` の値が `RAND()`、`GENERATE_UUID()`、`CURRENT_TIMESTAMP()` のとき、2 つの値は同じか | どれも同じだった |
| V4 | 手続きの中の `RETURN`（`SET o = 1; RETURN; SET o = 2;`）が終わらせるもの | 手続きだけ。呼び出した側は続き、`o` は 1 |
| V5 | `@@time_zone` を設定した後の CALL の、本体の中の既定の時間帯 | 呼び出した側のもの |
| V6・V7 | 手続きの中と、`EXECUTE IMMEDIATE` の文字列の中で設定した `@@time_zone` | その後の、呼び出した側の既定の時間帯になった |
| V8 | `EXECUTE IMMEDIATE … INTO` で、INT64 の列を FLOAT64 の変数に入れる | 変換した（9007199254740993 が 9007199254740992 になる） |
| V9 | 同じく、FLOAT64 か NUMERIC を INT64 に、INT64 を STRING に、STRING を DATE に入れる | どれも失敗した（`Value returned by Dynamic SQL has type X which is not assignable to variable v of type Y`） |

**Flowtract での扱い。** 公式文書が述べない所では、書かれたスクリプトの意味（`Script.Reference`）は、文書と矛盾しないどの読み方も許す。観測は、読んだ文が必ず許すべきものを示すだけで、意味を狭める根拠にはしない。V1〜V3 でも、名前ごとに値と時刻が違うことを許す。
手続きの中の `RETURN`（V4）、`SET @@time_zone` の後の CALL（V5）、手続きの中の `SET @@time_zone`（V6）、変数と違う型の列の `INTO`（V8・V9）は、断る。V7 は、文書の「前に設定した時間帯は、すべての日付と時刻の式に及ぶ」に従い、後に残ると読む。

有限回の観測で、証明ではない。

## `ML.DISTANCE` と `VECTOR_SEARCH` の観測（2026-12-28）

架空の値と小さな表だけを使い、1 回ずつ実行した。実行したのは別の作業者で、ここには、その報告を書き写した。文は、報告にあったものだけを書く。答えは [answers.json](answers.json) の `vectors` にある。

| 番号 | 確かめたこと | 答え |
|---|---|---|
| D1 | `ML.DISTANCE`。INT64 の `[最大の値, 1]` と `[最小の値, 2]`、NUMERIC の 9e28 と -9e28、BIGNUMERIC の 5e38 と -5e38 を、`EUCLIDEAN`、`MANHATTAN`、`COSINE` で | どれも値を返した。`COSINE` は 2.0 |
| D2 | `ML.DISTANCE`。長さの違うベクトル、NULL の要素、種類が NULL、`COSINE` で空のベクトルかゼロベクトル | どれも失敗した |
| D3 | `ML.DISTANCE`。空のベクトル 2 つの `EUCLIDEAN` | 0 |
| D4 | `ML.DISTANCE`。ベクトルが NULL | NULL |
| D5 | `ML.DISTANCE`。小文字の `'cosine'`、`STRUCT(key, value)` の配列 | 受け付けた |
| V1 | `VECTOR_SEARCH` の結果の列 | `query`、`base`、`distance` の順 |
| V2 | 検索の表に同じ内容の行が 2 つ、`top_k` は 2 | 4 行。行ごとに 2 行 |
| V3 | `top_k => 0` | 0 行 |
| V4 | `top_k => NULL`。検索の表は 2 行、探される表は 5 行 | 10 行。上限が無い |
| V5 | どちらかの表に、NULL のベクトルか空のベクトル | 失敗した |
| V6 | 探される表を、絞り込みのある副問い合わせで渡す | 受け付けた |
| V7 | `top_k` にスクリプトの変数 | BigQuery が断る（Invalid top_k argument of VECTOR_SEARCH, should be a literal value or query parameter） |

**Flowtract での扱い。** `ML.DISTANCE` のページは、どの型で計算するかも、成功する条件も述べていない。失敗しないとするのは、確かめた大きさまでである（`Core.DistanceKind.bounded`）。D3 と、D5 の小文字は、失敗しうるとしたままにした。
`VECTOR_SEARCH` では、`top_k` が NULL か 0 以下のとき、行数の上限を述べない（`Core.topKOf`）。成功するとは仮定しない。変数の `top_k` は断る。

**述べていないこと。** 有限回の観測で、証明ではない。D1 より大きい要素の数、索引を使う検索、公式のページの述べない引数の組み合わせは、試していない。モデルを使う表関数の設定に変数を書けるかどうかは、文書に無く、実行もしていない。

## 関数の本体に書いた、データセットの無いテーブルの名前（2026-12-28）

BigQuery の開発環境を扱う別の作業者が 4 つの文を 1 回ずつ実行し、ここには、その報告を書き写した。`ds` はデータセットの名前の代わり。どれも、関数を作るときに、"Table … must be qualified with a dataset" という誤りで断られた。

| 文 | 答え |
|---|---|
| `CREATE FUNCTION ds.f1() AS ((WITH t AS (SELECT * FROM t) SELECT COUNT(*) FROM t))`。`ds.t` というテーブルがある | 断られた |
| `CREATE FUNCTION …` で、本体が `(SELECT COUNT(*) FROM nowhere)`。そのような名前のものは無い | 断られた |
| `CREATE FUNCTION …` で、`WITH` の名前を、その `WITH` の届かない所で読む | 断られた |
| 1 つ目の形の `CREATE TABLE FUNCTION` | 断られた |

報告は、2 つ目から 4 つ目の文の全体を書いていないので、形だけを記した。既定のデータセットを設定していたかどうかも、報告に無い。

**Flowtract での扱い。** 残る関数の本体の、`FROM` の 1 語の名前は、`WITH` の名前か引数であり、テーブルではないとする（`formal/Flowtract/GoogleSql/Tree/Script/Body.lean`）。そうでない関数は作れないので、呼び出しも無い。

**述べていないこと。** 有限回の観察で、証明ではない。
## 使われない名前付きの窓と、使われない `WITH` の問い合わせ（2026-12-28）

解析器の答えは、使われない名前付きの窓（`WINDOW w AS (…)`）の中の関数を挙げない。BigQuery も、それを解決しないかを確かめた。架空の値だけを使い、1 回ずつ実行した。報告は 7 つの文を挙げ、書き写した要約から区別できる形は、次の 6 つである。実行したのは別の作業者で、ここには、その報告の要約を書き写した。
文は、報告に全文があったものだけを書く：`SELECT x FROM UNNEST([1]) AS x WINDOW w AS (PARTITION BY no_such_function(x))`。

| 確かめた形 | 答え |
|---|---|
| 使われない窓の中の、無い関数 | 動いた |
| 使われない窓の中の、データセットを書いた無い関数 | 動いた |
| 使われない窓の中の、無い列 | 動いた |
| 使われない窓が、使われる別の窓と並ぶとき | 動いた |
| 使われる窓の中の、無い関数 | BigQuery が断る |
| 使われない `WITH` の問い合わせの中の、無い関数 | BigQuery が断る |

**Flowtract での扱い。** 文の使うものを、解析器の答えから取る（`Translate.step_made_first`）。答えが挙げないものは BigQuery も解決しない、という信頼の根拠の 1 つである。使われない `WITH` の問い合わせの中のものは、答えが挙げるので数える。

有限回の観測で、証明ではない。

## データセットの表関数に渡す引数（2026-12-29）

`t3(n INT64) AS SELECT n AS a` という表関数に、定数でない引数を渡せるかを確かめた。5 つの文を 1 回ずつ実行した。実行したのは別の作業者で、ここには、その報告を書き写した。答えは [answers.json](answers.json) の `tableFunctionArguments`。

| 番号 | 引数 | 答え |
|---|---|---|
| T1 | 変数（`DECLARE v DEFAULT 2` の `t3(v)`） | 2 |
| T2 | 変数を使う式（`t3(v + 1)`） | 3 |
| T3 | 定数だけの式（`t3(1 + 1)`） | 2 |
| T4 | 副問い合わせ（`t3((SELECT MAX(x) FROM UNNEST([1, 5]) AS x))`） | 5 |
| T5 | 計算のたびに変わる値（`t3(CAST(RAND() AS INT64))`） | 動いた |

**Flowtract での扱い。** 契約が、引数の値を最後の入力の表の 1 行として受け取ると述べていれば（`GoogleSql.Tree.byRow`）、どの形も変換する。引数の値は、1 回の呼び出しで 1 つと読む。

**述べていないこと。** 有限回の観測で、証明ではない。本体が引数を何度も使うときに T5 の値が 1 つであることは、この表関数では確かめていない。
