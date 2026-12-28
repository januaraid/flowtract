# スクリプト、オブジェクトの種類、関数の端の値を、BigQuery の実機で確かめた記録（2026-12-28）

20 回目の指示の作業の中で、公式文書だけでは決まらない点を、架空の小さな表で 1 回ずつ試した。文と答えは [scripts-and-objects.json](scripts-and-objects.json) にある（`ds` はデータセットの名前の代わり、`p` はプロジェクトの代わり。FLOAT64 の答えは、`f` とビット列の 10 進数で書いてある）。有限回の観測で、証明ではない。

| 部 | 観察したこと |
|---|---|
| kinds | `DROP VIEW`、`DROP TABLE`、`DROP EXTERNAL TABLE`、`DROP MATERIALIZED VIEW` は、`IF EXISTS` を付けても、別の種類のものが同じ名前にあると失敗した。何も無ければ成功した。モデルとテーブルは、同じ名前を持てなかった（どちらを先に作っても、`OR REPLACE` を付けても失敗した）。ビューとモデルの組は、試していない |
| alter | 列を消して同じ名前で加えると、前の行の値は NULL になった。型を変えて加えても同じ。名前を変えて元に戻すと、値は残った |
| order | `CREATE VIEW` の後に `CREATE TEMP FUNCTION` を書いたスクリプトは、動いた |
| script | 1 つの `DECLARE` が並べた変数は、同じ初期値を持った（`RAND()`、`GENERATE_UUID()` も）。手続きの中の `RETURN` は、手続きだけを終えた。手続きと `EXECUTE IMMEDIATE` の中で変えた時間帯は、外に残った。`EXECUTE IMMEDIATE … INTO` は、INT64 を FLOAT64 の変数に入れ（2^53 を超える値は丸められた）、FLOAT64 と NUMERIC から INT64、INT64 から STRING、STRING から DATE は断った |
| external | `WITH PARTITION COLUMNS` で宣言した列は、表の最後の列になった |
| evaluation | 値の決まらない副問い合わせを読む行のそろい方に、食い違いは見えなかった。公式文書は、評価をやり直すことを許しているので、これは根拠にしない |
| ml | `ML.DISTANCE` の `EUCLIDEAN` と `COSINE` は、途中の積があふれると失敗し、`COSINE` は、長さが 0 になるベクトルで失敗した。`MANHATTAN` は、試したどの値でも失敗しなかった。`ML.BUCKETIZE` は、2^53 を超える INT64 を、FLOAT64 に丸めてから区分に入れた |
