# REQUIRED の列と、守られない制約 — 実際の BigQuery との照合のための文（用意しただけで、実行していない）

開発時の補助的な品質確認のための材料である。製品コードではない。製品は BigQuery に接続しない。

`cases/required.json` に、1 つずつ順に実行する文と、実装者が予想する結果（`expect`）を置く。**この文書を書いた時点では、どの文も実行していない。**
`expect` は予想であって、観測ではない。予想は公式文書の該当箇所と突き合わせていない。予想を置いていない文（`observe`）もある。

何のための文か: Flowtract は、外部入力テーブルの宣言でモードが REQUIRED の列（値のモデルに残る BOOL・INT64 の列）について、「どの行でも NULL でない」を
証明目標と反例の入力の前提にする（`formal/Flowtract/Verify.lean` の `InputRow`）。この前提が BigQuery の REQUIRED の振る舞いに合っているか、
また、ほかのものを REQUIRED と取り違えていないかを、次の点で見る。

| 見ること | 文 |
|---|---|
| REQUIRED の列は、INSERT、SELECT からの書き込み、UPDATE、MERGE のどれでも NULL を受け付けない | `insert-…`、`update-to-null`、`merge-…`、`create-as-select-null`、`rows-unchanged` |
| REQUIRED の列から作ったテーブルの列は NULLABLE である（中間のテーブルに前提を置かない理由） | `ctas`、`ctas-mode`、`ctas-accepts-null` |
| クエリが作る NULL（LEFT JOIN、空の集計、行の無いスカラー副問い合わせ）は、REQUIRED の列でも出る | `left-join`、`aggregate-no-rows`、`scalar-subquery-no-row` |
| PRIMARY KEY NOT ENFORCED は重複を受け付ける（一意性を前提にしない理由） | `pk-…` |
| REQUIRED の列はあとから足せず、緩めることはできる（宣言は、今のテーブルと照らして確かめる） | `add-column-required`、`set-not-null`、`drop-not-null…` |
| STRUCT の中の REQUIRED のフィールド（値のモデルの外。前提にしていない） | `nested-…` |

名前はすべて架空で、`{dataset}` は `<プロジェクト>.<データセット>` に置き換える。終わったら `cleanup` の文で消す。
一致しても、有限個の観測であり、証明ではない。実環境の名前、費用、処理量は、結果にも書かない。
