# 検査の棚卸し

この文書は、このリポジトリの検査が、それぞれ何のためにあるかを述べる。1 行は、同じ性質の検査のまとまりであり、1 件ずつの台帳は作らない。
書き方は実装者のもので、オーナーの承認を受けていない。時間は 2026-12-23 と 24 の実測で、機械と同時に動く仕事によって変わる。

- 取り除いた検査、まとめた検査: [`principles/Principles/Checks/Removed.lean`](../principles/Principles/Checks/Removed.lean)（何を、どの定理または検査が代わりに受け持つか、理由）
- どの検査も、検査の件数の行（`812 checks, …`）を 1 度だけ出し、合格のときに限り、最後の行に `CHECK PASSED` を出す（`scripts/check_sections.py`）。最後の行にこれが無い実行は、失敗したか途中で終わった実行である。検査が 1 件も無い実行は失敗になる。

## 1. 考え方

形式証明が保証するのは、Lean の定義についての性質である。製品は、その定義をコンパイルしてそのまま動かす。定理が届かないのは、次のところである。

| 定理が届かないところ | 理由 |
|---|---|
| 定義に渡る事実 | Lean のカーネルに尋ねて事実を集めるプログラム、`lake`、`git`、ファイルの読み書きは、証明されていない |
| 部品の間の受け渡し | Rust、Lean、WebAssembly、ブラウザーの間のデータの変換 |
| OS のふるまい | ファイル、リンク、プロセス、資源の上限、改行 |
| 公式のツールの出力 | Dataform、dbt、GoogleSQL の解析器が実際に出すもの |
| 命題が意図を表しているか | 独立した具体例だけが、食い違いに気付かせる |

そこで、判定の規則が定理で保証されている検査は、規則の場合分けを数え上げず、接続を通る代表だけを残す。証拠の種類のように、事実を集めるプログラムが種類ごとに別の道を通るものは、代表に減らさず、1 回の実行にまとめる。

## 2. 検証の検査: `scripts/check_verify.py`

要件: REQ-04、05、08、12〜14、16〜20、24〜26、28、30、50、53。38 節。製品の経路の全体（`flowtract verify`、`check`、`instruct`）を、架空の店のプロジェクトで動かす。

| 節 | 確かめること | 関係する定理 | 定理が届かず、この検査だけが見るもの | 全 OS | 判断 |
|---|---|---|---|---|---|
| established、fixture | Dataform と dbt の成果物から成立まで届き、2 回の実行が同じバイト列を出す | `Verify.verified_run`、`Verify.established_every_proposition` | 経路の全体。OS の間で比べる報告を作る | はい | 残す。dbt は 1 回 |
| instruct | 作業パッケージを書き、利用者が変えたファイルを置き換えない | `Effects.writeEffect_keeps_changes`、`Effects.unchanged_generated` | 実際のファイルへの書き込み | はい | 統合（変更の種類は、ファイルごとに 1 つ） |
| cases | 成立してはならない証拠と入力 | `Verify.unaccepted_not_established`、`Verify.established_axioms`、`Verify.no_proposition_not_established`、`Verify.reports_same_items` | 証拠の種類ごとに、カーネルから集める事実 | 証拠 12 種と、ビルドと上限の 3 件 | 統合（証拠 12 種を 1 回の実行で見る）。種類を 1 つ足した |
| output-columns | 列の名前・型・順序の違いが報告に届く | `mem_columnDifferences`、`columnDifferences_nil_iff`、`established_columns` | 解析器の答えにある列の名前と、宣言の対応 | いいえ | 統合 |
| contracts、capacity、ordering | 外部の処理の契約、実行環境の容量の前提、行の順序 | `Verify.verified_run`、`Translate.step_preserved` | 宣言から目標までの受け渡し。独立した具体例 | いいえ | 統合 |
| pipe-syntax、required、shared、display-texts、draft | パイプ構文、REQUIRED の列、共通の定義、表示の文、下書きの検査 | `Verify.outcome_display_irrelevant` | プロジェクトから読んだ宣言が目標に届くこと | いいえ | 残す |
| compiled-replaced、left-over、race、identity、cache、edited | 古い、差し替わった、または途中で変わったコンパイル結果で成立しない | `Verify.uncertified_exit` | ファイル、`lake`、更新の時刻。過去に重い問題があったところ | はい | 残す |
| read-file、package-read-file、packages、git-packages、formal-package、package-places、named-paths、lakefile、layouts | 依存するパッケージの内容が変わったこと、置き場所、リンク | なし（識別を計算する対象を定めるだけ） | `lake`、`git`、ファイルシステム | はい | 残す |
| build-time-code、removal、output-places、users-build、concurrent、interrupted、signals | ビルド中に動くコード、入力を壊さないこと、同時の実行、中断 | `Effects.writeEffect_input` | プロセス、ロック、ファイル | はい | 残す |
| memory、usage、without-toolchain | 資源の上限、誤った使い方、Lean が無い環境 | `Verify.reportJson_exit`（終了コードと理由の一致） | OS による違い | はい | 残す |
| measure | 時間とメモリの実測 | — | — | — | 検査から外し、`--only measure` で動かす |

## 3. 反例、保存した結果、変換、読み取り、診断

| 検査 | 要件 | 確かめること | 関係する定理 | この検査だけが見るもの | 全 OS | 判断 |
|---|---|---|---|---|---|---|
| `check_counterexample.py`（11 場面） | REQ-11、23、25 | 反例の候補が確認されるか断られ、値と原因が報告に届く | `Verify.unconfirmed_not_counterexample`、`Verify.confirmed_printed` | 候補の項を読むプログラム。INT64 の端の値の受け渡し。命題が意図を表すことの具体例 | committed と scene3 | 統合（同じ証拠の再実行と、文章の形式だけの再実行をやめた） |
| `check_saved_results.py`（11 節） | REQ-03、14、43 | 保存、読み戻し、変更に気付くこと、比較の画面のデータ | `Verify.Saved.read_accepted`、`Verify.Saved.consistent_expected`、`Verify.Saved.corresponds_iff`、`Verify.Saved.missing_not_corresponds` | 識別を計算するファイル、改行、リンク、時刻、途中で止まった `docs` | saving、writing、changes、directories、texts-read | 統合（1 つの比較で断られる改変は代表だけ） |
| `check_translate.py`（4 節） | REQ-05、06、07、31、48 | 実際の成果物と SQL から、変換の答えと終了コードが届く | `Translate.step_preserved`、`Proto.decode_faithful`、`Tree.read_determines` | 解析器の実際の答え、公式の成果物との対応、SHA-256 の受け渡し | すべて（例ごとの答えを OS の間で比べる） | 統合（dbt での出力先の検査をやめた） |
| `check_translate_corpus.py` | REQ-07、31 | 239 の文が、一覧にあるときだけ変換される。解析器の答えを 1 か所変えると断られる | `Tree.read_determines` | 解析器の実際のバイト列。範囲の外の文が通らないこと | いいえ（手元だけ） | 残す |
| `check_read.py` | REQ-06、21 | 成果物のファイルの内容が、変わらずに答えへ届く | 読み取りの規則についての定理 | 実際の Dataform と dbt の成果物、JSON の復号 | はい（13〜26 秒） | 残す |
| `check_assess.py` | REQ-52、20 | 診断が `translate` の実際の結果と合い、要約に固有の名前が出ない | 診断の定義についての定理 | 実際の 2 つの操作の一致、通信の有無 | はい | 統合（同じジョブの `translate` の結果を使う） |
| `check_verify_mathlib.py` | REQ-08、13 | Mathlib を使う証明が通る | `Verify.established_axioms` | 外部の大きなパッケージとビルドの経路 | Linux と手元 | 残す（手で始めたときだけ） |

## 4. カタログと画面

| 検査 | 要件 | 確かめること | 関係する定理 | この検査だけが見るもの | 判断 |
|---|---|---|---|---|---|
| `check_catalog.py` | REQ-03、30 | ページの組み立て、部品のハッシュ、2 回の生成が同じ | カタログのデータについての定理 | Rust による HTML の組み立て | 残す |
| `check_viewer.py`（`viewer_*.js`、`viewer_facts.py`） | REQ-45、49、51 | 実際のブラウザーで、文字、印、操作、狭い画面を確かめる | 画面の状態と内容についての定理（`formal/Flowtract/Viewer`） | ブラウザーの描画と操作 | 残す。ブラウザーを同時に動かす（`--jobs`） |
| `check_viewer_module.py` | REQ-22 | WebAssembly の部品が、今の定義から作ったものである。ブラウザーと Lean の答えが同じ | なし（コンパイルと受け渡し） | 部品の古さ。過去に実際に見つけた | 残す |
| `check_generator_work.py` | REQ-28 | カタログの生成が、終わらない定義でも終わる | なし | 実際の時間 | 残す |

## 5. 仕様、実行ファイル、配布物

| 検査 | 確かめること | 定理が届かない理由 | 時間と頻度 | 判断 |
|---|---|---|---|---|
| `formal/scripts/verify.sh commit` | すべての証明、公理、必要な定理の一覧、GoogleSQL の境界、画面の部品の識別 | 証明の検査そのもの | 14 秒（ビルド済み）。コミットの前 | 残す |
| `formal/scripts/verify.sh phase` | 2 つの独立したカーネルでの再検査 | Lean の本体を信頼しすぎないため | 約 12 分。段階の終わり | 残す |
| `principles/scripts/verify.sh` | 開発の原則のビルドと公理 | 同上 | 9〜11 秒 | 残す |
| `cargo test` | Rust のコードだけにある処理（JSON、ハッシュ、上限、解析器の自己検査） | Rust は証明の対象でない | 32〜150 秒 | 残す |
| `check_no_network.py`、`check_no_compiler.py`、`check_no_local_paths.py`、`check_lean_programs.py` | 通信、コンパイラー、作成した機械のパス、Lean の部品が、実行ファイルに入っていない | 実行ファイルの中身は定理の対象でない | 1 秒ほど。ビルドのたび | 残す |
| `release_check.py`、`release_smoke.py` | 配布物の中身と、初めて使う人の手順 | 配布物だけで動くかは、動かさないと分からない | 配布のとき | 残す |

`release_package.py`、`lean_package_tag.py`、`review_projects.py`、`condition_evaluation.py` は、作るための道具であり、検査ではない（`condition_evaluation.py --check` だけは、文書が最新かを確かめる）。

## 6. GitHub Actions

| ワークフロー | 動くとき | 内容 | 判断 |
|---|---|---|---|
| `product.yml` | プッシュ（Linux）、手で（3 つの OS） | 2 章と 3 章の検査と、OS の間の答えの比較 | Linux は全部。Windows と macOS は `--os-only`。比べる答えを 4 つから 11 に増やした |
| `catalog.yml` | プッシュ | 4 章の検査と公開 | 生成と画面の検査を同時に動かす |
| `analyzer.yml`、`analyzer-module.yml` | 解析器に関わる変更 | 解析器のビルドが同じバイト列になる。3 つの OS で同じ答え | 残す |
| `release.yml` | 手で、またはタグ | 5 章の配布物の検査 | 残す |

## 7. 検査が見つけた問題（17 回目の作業の記録から）

| 見つけた手段 | 例 |
|---|---|
| 検査スクリプト | 反例の報告から表と列の情報が消えた（counterexample）。名前の無い識別子（catalog、4 回）。古い画面の部品（viewer の replay）。OS による識別の違い（verify.sh、Mac） |
| 独立レビュー | 反例のエラーの種類の取り違え、契約に頼る結果の見え方、モデルが除いていたエラー、画面の証明の抜け |
| 意図的に壊す確認 | 画面の証明の抜け 5 件 |

`check_verify.py` が製品の誤りを見つけた記録は、残っている範囲には無い。途中で直した失敗は記録に無いので、「見つけなかった」とは言えない。検査の期待値が製品と同じ誤った規則を使っていた例が 1 件あり、これは独立レビューが見つけた。
