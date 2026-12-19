# 開発判断原則

Flowtract を開発するときの判断のよりどころ。過去のオーナーの決定を再利用し、同じことを繰り返し尋ねないために使う。
製品の要件ではない。件数・形式化の状況・検証結果は、製品の要件とは別に数える。

- 正本: [`principles/Principles/Index.lean`](../principles/Principles/Index.lean)（原則と条件）、[`Purposes.lean`](../principles/Principles/Purposes.lean)（目的・目標・手段）、[`Statements.lean`](../principles/Principles/Statements.lean) と [`Structure.lean`](../principles/Principles/Structure.lean)（形式命題）
- 読む場所: 公開カタログのプロジェクト「Flowtract の開発判断原則」（識別子 `principles`）。原則の文は、ここには書き写さない。

原則の番号は、頭の文字がテーマを表す。A 目的への適合、B 形式仕様駆動開発、C 不確実性の取り扱い、D 情報の最小化、E 記述と用語、F 性能と制限、G 自律的な開発と検査。

## 判断に迷ったとき

1. 迷っていることに当てはまる条件を探す。条件の「利用シーン」が、使う場面を示している。
2. 当てはまる条件から答えが 1 つに決まれば、実装者が決めて進める（G-1）。
3. 条件どうしが違う答えを示すとき、新しい製品方針になるとき、保証の範囲が実質的に変わるときは、オーナーに尋ねる。その判断に依存しない作業は続ける。

条件を守れているかは、次のどちらかで確かめる。

| 条件 | 確かめ方 |
|---|---|
| 形式命題がある | Lean が証明を検査する。命題が届かない範囲は、条件の「モデルの限界」と「信頼境界」に書いてある |
| 形式命題が無い | 条件に書いた基準と確かめ方に従い、人か独立レビューが判断する。スクリプトで確かめるものは、その名前が書いてある |

## 判断事項の報告

報告では、判断事項を次の 3 つに分け、実装者が決めたことには根拠にした原則の番号を付ける。

1. **原則から決めたこと** — 例: 「上限を外した（F-1）」。報告するだけで、承認は求めない。
2. **新しい原則の候補** — 今回の判断のうち、次も同じ場面で使えるもの。
3. **オーナーの判断が必要なこと** — 選択肢、それぞれの影響、推奨する案を付ける。

## 原則を足す・変えるとき

原則はオーナーの決定である。実装者は候補として報告し、決定されてから足す。

1. `Index.lean` に条件を足す。1 つの条件には、別々に判断できる要求を 1 つだけ書く。利用シーンを必ず書く。
2. 製品の定義や定理で保証できるなら、`Statements.lean` に命題を書き、証明には製品の定理を使う。申告（「確認した」「レビューを通った」）を仮定に置かない。命題が条件の一部にしか届かないときは、条件を分ける。
3. 保証できないなら、`confirm` に判断の基準と確かめ方を書く。どちらかが空なら、ビルドが通らない（`Structure.lean`）。
4. `bash principles/scripts/verify.sh` を実行する。`formal/` の定理を変えたときも実行する（原則が使う定理が無くなったり弱まったりすれば、ビルドが通らない）。

カタログは次のように作る（`formal/` で `lake build flowtract-model`、リポジトリの直下で `cargo build --release` を済ませておく）。

```
./target/release/flowtract-dev catalog --requirements principles --out out/data/principles \
  --generator formal/.lake/build/bin/flowtract-model
./target/release/flowtract docs-site --catalogs out/data --out out/page
```
