# `ROLLBACK` が一時テーブルと変数をどうするかを、BigQuery の実機で確かめた記録（2026-12-28）

公式文書（docs.cloud.google.com/bigquery/docs/transactions）は、`ROLLBACK` がトランザクションの変更を取り消すと述べるが、一時テーブルと変数を名指しでは述べていない。そこで、架空の 1 行の一時テーブル `w` と、INT64 の変数 `x` だけを使うスクリプトを、1 回ずつ実行した。実行したのは BigQuery の開発環境を扱う別の作業者で、ここには、その報告を書き写した（報告は形だけを書くので、文の全体は残していない）。

| 書いたもの | 後の `w` と `x` |
|---|---|
| `CREATE TEMP TABLE w`（1 行）、`BEGIN TRANSACTION`、`INSERT INTO w …`、`SET x = 5`、`ROLLBACK` | `w` は 1 行。`x` は 5 |
| `BEGIN TRANSACTION` の中で `DELETE FROM w WHERE TRUE`、その後に `ROLLBACK` | `w` は 1 行 |
| `BEGIN TRANSACTION` の中で文が失敗し、`EXCEPTION` のハンドラーで `ROLLBACK` | `w` は 1 行 |

**Flowtract での扱い。** 参照の意味（`RolledBack`、`formal/Flowtract/GoogleSql/Tree/Script/Reference.lean`）は、一時テーブルを含むどのテーブルも、始まりの中身に戻す。これは、公式文書の一般の文を一時テーブルにも当てはめたもので、この観測は、その根拠の一つである。変数については、いまの値と始まりの値の両方を許したままにする。観測では、いまの値が残ったが、文書は述べていない。

**述べていないこと。** 有限回の観測で、証明ではない。手続きの中のトランザクション、`BEGIN` の後に作った一時テーブル、`COMMIT` も `ROLLBACK` も無い終わりは、この 3 つでは試していない。
