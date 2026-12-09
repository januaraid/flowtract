# データパイプライン形式検証 — 構想・文献調査
2026-12-09 / 構想設計案 v0.1

## 目的
Dataform/dbt (BigQuery) の最終テーブルを対象に、承認済みの業務要件を満たすことを入力データ全体について証明し、既存の品質検証工数を減らす。新規性は目的としない。使い捨てPoCではなく、検証可能な小さな正式実装から拡張する。

## 文献と設計判断
以下は公開本文・抄録・公式文書の関連箇所を調査した結果。全実装の再現や全論文の精読、ベンチマークは未実施。
- SeQLean (2026), https://arxiv.org/html/2611.33181v1 : LeanでSQLを定義・証明し、前提候補を削減し反例探索する先例。集合意味論のため一般的な重複SQLにそのまま使えない。§4、付録A.7、B.2を重点参照。
- Guagliardo & Libkin (2017), https://www.pure.ed.ac.uk/ws/portalfiles/portal/46755003/Guagliardo_Libkin_2017_A_Formal_Semantics.pdf : bag semanticsとNULLの数学的基礎。
- Benzaken & Contejean (2019), https://doi.org/10.1145/3293880.3294107 : 集計・相関サブクエリ・拡張関係代数。
- Ricciotti & Cheney (2022), https://doi.org/10.1007/s10817-022-09632-4 : NULL・三値論理を含むCoq形式化。
- QED (2024), https://www.vldb.org/pvldb/vol17/p3602-wang.pdf : 多重集合と制約を含む等価性証明の正規化。
- Translation Validation (1998), https://weizmann.esploro.exlibrisgroup.com/esploro/outputs/conferenceProceeding/Translation-validation/993262143603596 : 変換ごとの検証。変換器の全面証明を待たず証明付き変換を実現する設計候補。
- Aeneas (2022), https://arxiv.org/abs/2206.07185 ; https://github.com/AeneasVerif/aeneas : safe Rustの部分集合をLeanに変換。外部関数モデル、unsafe、並行処理などの限界がある。
- miniF2F-Lean Revisited (2025), https://proceedings.neurips.cc/paper_files/paper/2025/hash/72dad95a24fae750f8ab1cb3dab5e58d-Abstract-Conference.html : 形式命題そのものと自然言語の意味的不一致。
- Lean proof validation, https://lean-lang.org/doc/reference/latest/ValidatingProofs/ : カーネル、依存公理監査。
- GoogleSQL, https://github.com/google/googlesql : Resolved ASTを利用する。BigQueryとの完全一致は保証されない。
- Dataform compilation, https://docs.cloud.google.com/dataform/docs/configure-compilation : コンパイル結果はSQLテキストと依存グラフ。SQL意味検証は別工程。
- dbt compile, https://docs.getdbt.com/reference/commands/compile ; manifest, https://docs.getdbt.com/reference/artifacts/manifest-json : 対象依存ノード全てのcompiled SQLを取得・検査する。
- BigQuery PK/FK, https://docs.cloud.google.com/bigquery/docs/primary-foreign-keys : 制約は非強制、前提として明示し実データで確認。
- BigQuery aggregate, https://docs.cloud.google.com/bigquery/docs/reference/standard-sql/aggregate_functions : NULL、overflow、FLOAT64の非決定性。
- Incremental: https://docs.cloud.google.com/dataform/docs/create-tables ; https://docs.getdbt.com/docs/build/incremental-models : MERGE/append/partition filter/既存状態を別の状態遷移として扱う。

## 要件と保証
R1 承認済み命題は固定し、証明探索AIが変更できない。
R2 最終テーブルの推移的依存関係、SQL、実行モード、スキーマ、環境、バージョンを記録。未解決依存を拒否。
R3 SQL意味論は型、multiset、NULL、三値論理、失敗を区別する。
R4 翻訳の正しさは意味保存として証明する。証明できない境界は明示。
R5 すべての入力Dについて、A(D)なら実行結果が成功かつ要件Pを満たすことを証明する。実行成功を保証しない場合は別命題として明記。
R6 前提は公理にせず引数にする。実行時検査可能なものはSQLへ変換し、同一入力snapshotを検証。SQL生成自体の意味保存も証明する。検査できない前提は手動承認または未充足。
R7 未対応、証明探索失敗、反例、エラーを明確に区分。不明を合格にしない。
R8 証明の依存公理を監査し、sorryAx、無承認公理、未許可native評価を拒否。
R9 HTMLは静的出力。自然言語、Lean命題、量化、前提、反例、未対応と原文との対応を表示。承認対象の正規化命題と依存定義をハッシュで固定。
R10 証拠はSQL、スキーマ、DAG、設定、仕様、証明、ソース検査結果、ツール版のハッシュに紐づける。変更で無効化。
R11 AIは要件草案、説明、証明探索に限定。SQL意味論を勝手に近似しない。機密データ送信は既定で禁止。
R12 release gateは全必須命題の証明、許可された前提の検査、対象実行との一致、残余テスト完了がそろった場合だけ通過。

## 構造
requirement draft -> human review -> approved Lean file
Dataform/dbt CLI -> compiled graph + SQL + catalog -> GoogleSQL resolved AST -> Rust typed IR -> Lean denotation
approved Lean file + denotation -> compositional proof engine -> kernel check + axiom audit -> evidence
assumptions -> verified SQL assertion generator -> same-snapshot data checks
CLI -> JSON evidence + static HTML
Rustは純粋なcoreとI/O shellを分離。coreをAeneasでLean変換して仕様との意味保存を証明。解析器、外部モデル、コンパイラ、BigQuery、実行環境、要件承認は信頼境界。すべてが形式検証済みとは主張しない。

## 形式仕様の骨格（擬似Lean、未コンパイル）
    theorem pipeline_correct (d : Database) (h : Assumptions d) :
      ∃ out, evalWorkflow workflow d = .ok out ∧ Requirement d out := ...
    theorem lower_sound (ast : ResolvedAST) (ir : IR)
      (h : lower ast = .ok ir) :
      ∀ d, evalAST ast d = evalIR ir d := ...
    theorem gate_sound (e : Evidence) :
      gate e = .pass → ValidEvidence e := ...
AST側の意味論をIRと独立に定義しないと意味保存が循環する。

## CLI案（名称仮）
    pipeline-proof spec draft requirements.md
    pipeline-proof spec render requirements.lean --out review.html
    pipeline-proof spec approve requirements.lean
    pipeline-proof verify --adapter dataform --target mart.sales --spec requirements.lean
    pipeline-proof verify --adapter dbt --target mart.sales --spec requirements.lean
    pipeline-proof report evidence.json --out report.html
結果：PROVED / CONDITIONAL / REFUTED / UNKNOWN / UNSUPPORTED / ERROR。証明済みでもデプロイ可能とは限らない。

## 不確実性と対処
| ID | 不確実性 | 設計判断 | 実装時の終了条件 |
|---|---|---|---|
| U01 | SQL方言の一致 | GoogleSQL AST、厳密なサブセット | BigQueryとの差分fixtureと意味論表 |
| U02 | NULL・重複 | multisetと三値論理 | JOIN、集計、空集合などの形式定理 |
| U03 | 型・丸め・overflow | 有限範囲、失敗をモデル化 | 境界値の差分検証 |
| U04 | 依存抽出 | 公式CLI・AST照合 | 隠れ依存/欠落を拒否 |
| U05 | 増分処理 | 状態遷移として扱う | 初期状態・帰納的保存・遅延データ |
| U06 | 要件翻訳の妥当性 | 人間承認、例/反例、空虚性の検査 | 承認ハッシュ、例の適合 |
| U07 | 翻訳器の正しさ | 意味保存定理・翻訳検証 | 独立した再検証 |
| U08 | Rust変換可能性 | pure safe Rust、依存分離 | Aeneas変換成功と定理成立 |
| U09 | 証明探索の成功率 | 再利用補題、分割、制限時間 | 実案件の要件別成績測定 |
| U10 | 前提の妥当性 | 明示仮定・充足可能性・監査 | 同一入力の検査、未検査を拒否 |
| U11 | 証跡改変・古さ | ハッシュ、固定版、再チェック | 改変や古い証拠でpassしない |
| U12 | 機密性 | ローカル既定、AI送信制御 | 機密情報流出防止の確認 |
| U13 | 工数削減 | 既存テストと並行比較 | 実案件で工数・誤判定・カバレッジ測定 |
| U14 | 証明外障害 | IAM、鮮度、費用、実行監視を残す | 残余品質ゲート明文化 |

## 実装順序（使い捨てなし）
1. Leanによる中核要件、信頼境界、状態機械、型付きbag SQL仕様。
2. Rust coreとAeneasによるlowering・gateの検証。独立した意味論に照らした証明。
3. Dataform/dbt adapters、カタログ、DAG抽出、GoogleSQL解析統合。最初はfull refreshの決定的SELECTに限定。
4. WHERE、projection、INNER/LEFT JOIN、GROUP BY、COUNT/SUM、CASE、UNION ALLを厳密に追加。FLOAT64、UDF、動的SQL、増分処理等は未対応表示から始める。各追加は定理と差分試験を必須とする。
5. 要件CLI、レビューHTML、承認と証跡、前提検査SQL。
6. 代表的なSalesOps/BI案件で既存テストと並行運用、要件ごとに置換可否判定。
7. 増分・window・日付/配列等の追加を実案件の頻度に基づき優先。

## 構想フェーズ判定
基本方式は採用提案可能。先行研究から技術的可能性を支持する証拠は得たが、BigQueryとの差分、Aeneas実適用、証明自動化率、工数削減は未実測。全論文精読・既存コード試験なし。構想の方針確定と実装の保証を区別する。未確認条件は正式実装の受入条件に移管し、業務のテスト削減は実測後に行う。
