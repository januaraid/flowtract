# 試行: 6 つの dbt モデルと、その証明

架空の店の dbt プロジェクトである。実在のデータ、プロジェクト、資格情報は含まない。製品の例でも、検査でもなく、`wip/d19-widen-trial` だけに置く。

| 場所 | 内容 |
|---|---|
| `dbt/` | dbt プロジェクト |
| `compiled/` | `dbt compile` の 3 つの結果（作成、増分更新、全件更新）。dbt-core 1.12.8 と dbt-bigquery で作った。BigQuery には接続せず、表の有無だけを答える代わりのサーバーを使った |
| `m1_orders/` から `m6_current_customers/` | モデルごとの Lean プロジェクト（入力の宣言、要件、証明目標、証明） |
| `run.sh` | `instruct` と `verify` を順に動かし、終了コードと秒数を印刷する |

- `compiled/` は、CLI の出力そのままではない。`run_results.json` に記録された作業場所の絶対パスを `/work/dbt` に置き換え、`manifest.json`、`run_results.json`、`compiled/` だけを残した。
- `Goals.lean` は `instruct` が作る。作業の説明と作業パッケージは大きいので、置いていない。
- 証明があることは、検証の結果ではない。結果は `verify` の報告だけである。

```
bash trial/dbt-six/run.sh <flowtract の実行ファイル>
```

## 最後の実行（2026-12-27、Linux x86_64）

`wip/d19-int` の `6298bf0a` で、6 つとも動かした。`instruct` も `verify` も終了コード 0。どのモデルも、2 つの命題（`R-01.good` と、Flowtract が加える正常実行）が証明済みで、反例と未証明は無い。
`instruct` が作り直した `Goals.lean` は、`a54978fa` で作ったものとバイト単位で同じで、証明は変えていない。
