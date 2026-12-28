# 変数に入った NULL の配列を、BigQuery の実機で確かめた記録（2026-12-28）

20 回目の指示の P1-7。配列の変数に NULL の配列を入れたとき、変数が NULL を持つか、空の配列を持つかを、公式文書は述べていない。作り物のデータだけで、下の形を 1 回ずつ実行した。実行したのは、BigQuery の開発環境を扱う別の作業者で、ここには、その報告を書き写した。文は、報告にある形だけを書いた。

| 変数 `b`（`ARRAY<INT64>`）への入れ方 | `b IS NULL` | `ARRAY_LENGTH(b)` | ほかに見たこと |
|---|---|---|---|
| `DEFAULT (SELECT ARRAY_AGG(x) …)`。行が無い | FALSE | 0 | `ARRAY_LENGTH(ARRAY_CONCAT(b, [1]))` は 1、`TO_JSON_STRING(b)` は `[]` |
| `SET b = (SELECT ARRAY_AGG(x) …)`。行が無い | FALSE | 0 | 同上 |
| `EXECUTE IMMEDIATE 'SELECT CAST(NULL AS ARRAY<INT64>)' INTO b` | FALSE | 0 | 同上 |
| `DEFAULT` の無い `DECLARE` | TRUE | NULL | |
| `SET b = NULL` | TRUE | NULL | |
| 行の無い問い合わせの `INTO b` | TRUE | NULL | |
| 1 度も値を入れていない変数を、`USING` の引数にする | TRUE | NULL | |
| 比べたもの: 1 つの問い合わせの中の、同じ `ARRAY_AGG` の副問い合わせ | TRUE | ― | |

**Flowtract での扱い。** 問い合わせの結果から入れたときは空の配列、ほかは NULL、と見えるが、この区別を根拠に、許される結果を狭めてはいない。書かれたスクリプトの意味（`Reference.Stored`）も、読んだ文の意味（`Rests`、`heldValue`）も、NULL の配列を入れた変数は、NULL か空の配列のどちらかを持ち、どちらになるかは入れるたびに決まるとする。2 つの意味は、この点で一致する（`takes_taken`、`settled_array`）。前は、読んだ文が NULL だけを許していたので、行が無いときに 0 を返す `ARRAY_LENGTH` を見落としえた。

**述べていないこと。** 有限回の観測で、証明ではない。STRUCT の中に配列を持つ変数は、読み取りが断るので、試していない。配列の要素の型は、INT64 だけである。
