# 前までの実行の内容を読むパイプラインの試行と、順序の無い参照の測定

検討の記録であり、製品の一部でも、常設のテストでもない。例はすべて架空で、BigQuery には接続していない。結果の読み方と判断は [docs/earlier-contents-design.md](../../docs/earlier-contents-design.md) にある。

## 中身

- `mk.py`: 架空の Dataform のコンパイル結果を書く関数。Dataform が出力したものではない。
- `cases.py`、`extra.py`: 変換の試行に使った入力を、実行した場所に書く。
- `measure.py k s 出力先 [fixed]`: 順序の無い参照が `k` 個、作る側の文が `s` 個の入力を書く。`fixed` を付けると、見る内容の組を 1 つに固定する。
- `proof.py k s [fixed]`: その入力についての証明を書く。
- `lean/`: 試行に使った入力のスキーマ、要件、証明（`begun`、`beguninc`、`past`）。`lean/measure/`: 測定に使ったスキーマと要件。

## 2026-12-28 の結果

道具は、`82977bea` からビルドした Lean のプログラム 4 つと、公開版 `v0.1.0-dev.6` のコマンド（同じアナライザーを含む）。Linux、4 コア、メモリ 15 GB。

| 入力 | 内容 | `verify` |
|---|---|---|
| `begun` | 読む前に `CREATE TABLE IF NOT EXISTS` を送る。最終テーブルは毎回作り直す | 0（初回の実行を含めて成立） |
| `beguninc` | 同じ。最終テーブルは内容を保つ | 0（初回の実行を含めて成立） |
| `past` | 読む前に作らない | 1（行の性質は証明済み。初回の実行が失敗する反例を確認） |

`measure.py` の 8 つの入力は、すべて 0 で終わった。

## もう一度行うとき

`Day/` に `Inputs.lean`、`Requirements.lean`、`Proofs.lean` を置いた Lean のプロジェクトを作り、`flowtract instruct --task prove` で `Day/Goals.lean` を作ってから、`flowtract verify` を動かす。対象は `demo-shop.mart.final`、定数は `Day.inputs`、`Day.systems`、`Day.evidence`。
