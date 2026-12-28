# `FOR` が `UNNEST` の行をどの順に取るかを、BigQuery の実機で見た記録（2026-12-29）

**公式文書の述べること。** 手続き言語の頁の `FOR...IN` は、順序は「決まっていない。一番外側に `ORDER BY` か `UNNEST` の配列演算子があるときを除く」と述べ、`UNNEST` のときの順がどれかを書いていない。問い合わせの構文の頁と配列の頁は、`UNNEST` が要素の順序を失わせ、`WITH OFFSET` と `ORDER BY` で戻せると述べる。だから、要素の順であることは、公式文書からは決まらない。

**観測。** `ORDER BY` の無い小さな `FOR` を 4 つ、1 回ずつ実行した。どれも、回は配列の要素の順に進んだ。実行したのは BigQuery の開発環境を扱う別の作業者で、ここには、その報告を書き写した。報告は形だけを書くので、文の全体は残していない。

| `FOR` の行 | 回の順 |
|---|---|
| 3 つの定数 3、1、2 の `UNNEST` | 要素の順 |
| 5 つの文字列の `UNNEST` に `WHERE` を付けたもの | 要素の順 |
| 5 つの文字列の `UNNEST` の `SELECT DISTINCT` | 要素の順 |
| 3 つの STRUCT の `UNNEST` から、項目を 1 つ選んだもの | 要素の順 |

**Flowtract での扱い。** この観測は、何の根拠にもしない。書かれた `FOR` の意味（`World.Listed`、`formal/Flowtract/GoogleSql/Tree/Script/Reference.lean`）は、`ORDER BY` が無ければ、どの順も許す。2 回以上の `FOR` は、`WITH OFFSET AS i ORDER BY i` が無ければ断る（4）。

**述べていないこと。** 有限回の観測で、証明ではない。大きな配列、`GENERATE_ARRAY`、ほかの日の実行では試していない。
