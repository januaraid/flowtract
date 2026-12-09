# Flowtract 形式仕様レビュー v0.6（第3次独立レビュー対応・技術レビュー完了判定待ち・未承認）
2026-12-09 / 対象: requirements.md v0.4（D01–D07承認済み、本文は無変更）。
第3次独立レビュー対象: `145e4b55b4a5c7f0db9262949c48a05bfba31eb0`。v0.5 以前の本書は `docs/history/` に保存。
形式仕様のレビューゲートで停止。形式仕様レビュービューワー、アーキテクチャ設計、Rust 製品本体は未着手。

## 0. 意思決定記録と承認状況
| 日付 | 事項 | 決定者 | 内容 |
|---|---|---|---|
| 2026-12-09 | I-01 | オーナー | PROVED は承認済み前提下で全許容入力について成立。前提検査はリリースゲート条件（維持）。 |
| 2026-12-09 | 第1次・第2次独立レビュー | オーナー | RV-01〜11、Q-01〜Q-10、I-02〜I-05、N-01〜N-07 の方針（v0.4・v0.5 で反映）。 |
| 2026-12-09 | 第3次独立レビュー | オーナー | RV-08〜11・N-05 の改善を確認、N-02・N-03 の進展を評価。RV-12〜16 を解消後に技術レビュー完了。Q-11・Q-12 は採用推奨案として維持し最終承認時に判断。N-15 は設計フェーズへ。N-16 は snapshot の識別条件を明確化し、実行条件依存の前提は実行コンテキストにも束縛。N-17 は RV-15 で対応。N-18・lean4lean は現方針維持。 |
| 2026-12-09 | 開発順序の変更 | オーナー | 形式仕様の技術的妥当性が独立レビューで確認された後、Rust 製品本体に先立ち**形式仕様レビュービューワー**を先行開発。オーナーがビューワーで理解・承認した時点で形式仕様を確定。今回はレビューゲートで停止。 |
| 2026-12-10 | A01 基準線 v0.6 の暫定登録 | オーナー | 独立レビューの技術承認を受け、対象コミット `881f175b22b90bcc49c9fbb3bbca953fe06d436e` の基準線 v0.6（主題 `49e3bc77…`）を**開発管理上の暫定承認**として登録。 |
| 2026-12-10 | A02 Rust 証明義務の適用除外 110 件 | オーナー | `evidence/f01-approval-subjects.txt` の適用除外 110 件を暫定承認。 |
| 2026-12-10 | A03 適用除外の追記・更新・失効方式 | オーナー | 追記専用台帳で同名の後の行が前の行を置き換え、置き換えた行は改めて承認を要する方式（F0.1）を承認。 |
| 2026-12-10 | A04 ネイティブコンパイルによる検証高速化 | オーナー | 検証工具のネイティブ実行（毎回の phase でインタプリタと出力・終了コードを比較）を承認。 |
| 2026-12-10 | F1 着手 | オーナー | F0・F0.1 の完了条件（311 性質・112 対照試験の維持、`verify.sh phase` exit 0、承認記録と証跡の更新、push）を満たした後、追加の着手承認なしに F1 へ進む。F1 の独立レビューゲートで停止し G0 には着手しない。 |

### 0.1 A01〜A04 の承認範囲（2026-12-10、オーナー指示）
- A01〜A04 は**開発管理上の暫定承認**であり、形式仕様の内容そのものの最終承認ではない。
- 引き続き**承認保留**のもの: ① 311 件の命題と自然言語要件の意味的な整合性、② 形式仕様の要件網羅性、③ Flowtract の製品としての正当性。
- 今後、レビュービューワーを使うオーナーレビューで、既存命題の修正・廃止・追加と適用除外の再評価を行える。その際は承認履歴（追記専用台帳）を維持し、正式な変更手続き（変更記録・後継基準線の登録と承認）を経て基準線を更新する。
- 承認対象は `evidence/f01-approval-subjects.txt` の 111 件（基準線 1 件、適用除外 110 件、整列した一覧の SHA-256 `d86cef743230cbcf942a2b5f92e9dc882a932738e0d9d750a992af82bb6777ab`）に**限定**する。記録前に現行ツリーから主題ダイジェストを再計算し、一覧と完全一致することを確認した（差分 0）。記録先は `formal/baselines/approvals.tsv`（AP-0001〜AP-0111）。
- 承認は主題ダイジェスト単位である。対象の定義・基準線が変われば主題が変わり、その承認は効力を持たない（自動承認しない）。今回の承認を将来の変更への包括的な承認として扱うことは禁止。

- 形式仕様全体・個別要件は内容として**未承認（最終承認は保留）**。要件定義書の変更は `docs/requirements-v0.5-proposal.md` の差分案のみ（本文無変更）。

## 1. 要約
- RV-12〜RV-16 と N-16 を修正。修正前の v0.5 定義（`Regression.V05` に凍結）で問題が起きること、修正後に拒否されること、正常な入力が合格することを `Regression.RV3` で機械検証。RV-01〜11 の回帰（`RV`, `RV2`）は v0.6 の型に合わせた共通 fixture（`Regression.Fixtures`）で全件維持。
- fixture の検査器 `c₀` は**ゴールの意味論に対して健全であることを証明済み**（`c₀_sound`）。そのため回帰例のうち意味論的なもの（RV-02, RV-14, RV-16）は空虚でない。
- 主要な設計変更:
  - **証明対象の決定論的生成**（RV-12）: 証明義務 `Goal` は承認済み仕様と実装版から `genGoal`/`genPresGoal` だけが作る。証明者（AI等）は証明成果物と「証明したと主張するゴール」を提出するのみで、生成ゴールと一致しなければ ERROR。ゴールの意味は固定テンプレート `Goal.denote`（承認済み要件ライブラリの post、保証種別で PartialCorrect / TotalSuccess / Preserves を選択、保存命題の観測射影は保存命題ダイジェストから決定）。
  - **基準版の完全識別**（RV-13）: 基準実装は `VersionIdentity`（コミット・成果物・閉包・設定・意味論版）。基準要件コミットと基準実装の対応を信頼済み登録簿 `baselineOf` で検査し、基準版の閉包・設定も現行版と同じく検査。
  - **DAG 全体の厳密性**（RV-14）: 最小構文の行順序置換不変性、DAG 全体の観測上の決定性・活性、新旧 DAG の厳密性検査 `exactDag` をゲート条件に、実環境への移送 `gate_real_preservation`。多段パイプラインと等価なリファクタリングの等価性を全入力について証明（`twoStage_equiv`）。
  - **実行方式**（RV-15）: 対応は full refresh の `table`/`view`、原子的書き込み、意味論版 `flowtract-sem-0.6` のみ。incremental・operation・非原子的書き込み・他の意味論版は UNSUPPORTED（ゲート不合格）。
  - **差分検証の保証範囲**（RV-16）: 既存要件ごとの未保証理由（基準版証明なし・前提不包含・観測範囲外）を `coverageGaps` で報告し、理由がない場合に限り既存要件が新版で成立することを証明（`coverage_transfer`）。
  - **snapshot と実行コンテキスト**（N-16）: snapshot は読込テーブルごとの版ダイジェストの一覧で、閉包の全ソースを網羅し重複なし。実行条件依存の前提は検査とリリースの実行コンテキスト一致を要求。
- 検証: 禁止トークンなし、警告エラー扱いでビルド成功（58 jobs）、全4,880宣言の公理依存は {propext, Classical.choice, Quot.sound} の範囲で違反0、負対照で5件検出、leanchecker（通常・`--fresh`）exit 0、nanoda 66,138 宣言エラー0、RV 回帰スクリプト exit 0。

## 2. 環境と再現手順
環境は v0.5 から変更なし（elan 4.5.0、Lean 4.36.0 / Lake 5.0.0、leanchecker・nanoda 0.4.17・lean4export 3.1.0、Rust 1.99.1 固定・製品コードなし）。
```
bash formal/scripts/verify.sh daily|commit|phase <tmpdir>  # F0.1 の検証モード（範囲と終了ステータスは completion-plan.md §8.4.3）。phase = 全検査＋承認ゲート（フェーズ移行は exit 0）
bash formal/scripts/check.sh <tmpdir>                 # 互換の入口: verify.sh phase を実行し、その終了コードをそのまま返す（承認待ちは exit 3。exit 0 にしない）。FLOWTRACT_QUICK=1 で daily
bash formal/scripts/gate.sh technical|approved          # 0 合格 / 1 技術検査の失敗 / 3 承認待ち / 2 使い方の誤り（結果は scripts/lib/gate_eval.sh で厳格に評価）
bash formal/scripts/FrozenCheck.sh <tmpdir>             # 凍結コピー V03〜V05 が生成元コミットと宣言ダイジェストで一致し、最小であること
cd formal && lake env lean scripts/RVRegression.lean  # RV-01〜16・N-16 回帰定理と主要定理の文・依存公理
cd formal && lake env lean scripts/AxiomAudit.lean    # 宣言ごとの依存公理
```
負対照: `formal/` で `scripts/NegativeControl.lean.txt` を `NegControl.tmp.lean` に一時コピーし `lake env lean NegControl.tmp.lean`（実行後削除）。

## 3. 変更内容（v0.5 → v0.6）
| モジュール | 変更 |
|---|---|
| Identity | `VersionIdentity`、`ImplIdentity.baseline : Option VersionIdentity`（RV-13）、`Goal`・`GoalKind`・`genGoal`・`genPresGoal`・`genGoal_inj`（RV-12）。証跡は `goal`（主張ゴール）と成果物のみ |
| Obligation（新規） | 共有データモデルと承認済み要件ライブラリのインタフェース `ReqLib`（`ReqDef`: 対象表・出力幅・post、`AssumptionDef`: 述語・実行コンテキスト依存、`PresDef`: 対象表・観測範囲・観測列）、信頼済み elaboration `Elab`、`versionSem`、`Goal.denote`、`denote_weaken`、`presObs`、`Factors` |
| Pipeline | `pipelineNodes` を閉包リスト入力に変更。`Conforms`・`DbEq`・`exactDag`・`stepExact`・`runExact`・`exactDag_run`（活性）・`exactDag_det`（決定性）・`PermInv`・`exactDag_obs_det`・`exactDag_observed`・`dag_preservation_transfer`・`dagSem_mono`・二段パイプライン例 `twoStage_equiv`。`pipelineInterp` は `Goal.denote` に置換 |
| Sql.Exact | `rowResult`・`runRows_eq_filterMap`・`evalSelect_length`・`rowResult_length`・`exact_sem`・`Query.exactB` |
| Delta | `preserves_transfer_restrict_partial/total`（RV-16）、`preservation_without_baseline_proof` |
| Gate | `Interp` を `{E, holdsOn, attested}` に変更（命題の意味は自由パラメータでなくなった）。`Checkers` に `resolve`・`lib`・`catalog`・`config`・`baselineOf`・`factors`、検査器はゴールを受け取る。`observeWith` は主張ゴールと生成ゴールの一致を検査。`versionOk`（閉包＋実行方式）、`typesOk`（型・対象表・前提定義）、`exactOk`、`preservationOk`（基準版登録・基準版検査・保存命題定義・厳密性）、`coverageGaps`、`snapshotOk`、`ctxDep`。`gate_iff`・`releaseGate_iff`（N-05 維持）。`gate_semantic_sound`・`gate_version_sound`・`gate_baseline_sound`・`gate_real_preservation`・`coverage_transfer`・`proved_goal_generated`・`substitution_rejected`・各種拒否定理 |
| TrustBoundary | `coreInterp` を削除（`Goal.denote` に統合）、外部義務の記述を更新 |
| Regression | `V05`（v0.5 凍結コピー）、`Fixtures`（共通 fixture と `c₀_sound`）、`RV3`（RV-12〜16・N-16）、`RV`・`RV2` を新 fixture に移行 |

## 4. 指摘別の対応（RV-12〜RV-16、N-16）
| ID | 修正前（v0.5 で機械検証） | 修正内容 | 修正後の拒否（機械検証） | 正常例 |
|---|---|---|---|---|
| RV-12 | `rv12_before`: ①正常終了保証の義務が部分正当性の証明 `π1` で合格（検査器が保証種別に束縛されていない）②`pipelineInterp` の `preservedModel` は保存命題ダイジェストに依存しない（`"ps"` と `"anything"` で定義的に等しい）。`post`・`requireSuccess` も自由パラメータ | 証明義務を `genGoal`/`genPresGoal` だけで生成し、主張ゴールとの完全一致（種別・対象表・実装版・基準版・命題・観測範囲・前提）を判定条件に。意味は `Goal.denote` の固定テンプレート（post は承認済みライブラリから、種別で PartialCorrect/TotalSuccess を選択、保存は保存命題ダイジェスト→`PresDef`→観測射影、観測範囲の一致も要求）。ゲートで命題定義の対象表・出力幅・前提定義を検査 | `rv12_after`（success 義務に post 証明→ERROR、post ゴールの主張→ERROR、弱い命題 `d1weak` へのすり替え→ERROR・ゲート不合格、他対象表・他実装版・他前提→ERROR、対象表違いの命題・出力幅違いの命題→ゲート不合格）、`rv12_pres_statement`（未知の保存命題・観測範囲不一致は偽）、一般定理 `proved_goal_generated`, `substitution_error`, `substitution_rejected`, `type_mismatch_rejected`, `genGoal_inj` | `rv12_after` 末尾、`proved_goal_generated` の実例、`req₀_passes` |
| RV-13 | `rv13_before`: 成果物・閉包・設定・意味論版が存在しない基準コミット `never-built` で差分検証合格 | 基準版を `VersionIdentity` で完全識別。`baselineOf 基準要件コミット 対象表 = some 基準版` を要求（基準要件版と基準実装版の対応）。基準版にも閉包検査・実行方式検査（`versionOk`）。保存ゴールは基準版を含むため、他基準版の証明は一致しない。基準版の不具合を正しいとみなさない方針は維持（`preservation_without_baseline_proof`） | `rv13_after`（未登録の基準版、成果物読取不能の基準版、他基準版向け保存証明を拒否）、`baseline_mismatch_rejected`, `missing_baseline_rejected`, `gate_baseline_sound` | `rv13_after` 末尾（登録済み基準版で合格） |
| RV-14 | `rv14_before`: 厳密性は自由な Boolean（`exact = true`）で、どちらの DAG の SQL も検査せず合格 | 最小構文の行順序置換不変性（`stepExact_perm`）、DAG 全体の決定性（`exactDag_det`）・活性（`exactDag_run`）・観測上の決定性（`exactDag_obs_det`、任意の行順序不変観測）。新旧 DAG の厳密性検査 `exactDag`（カタログの列数と各ノード出力幅で検査）をゲート条件に。実環境移送 `dag_preservation_transfer`、ゲート接続 `gate_real_preservation` | `rv14_after`（最小構文外のノード（加算）を含む DAG を拒否）、`inexact_rejected` | `rv14_after` 末尾、`rv14_semantic`（二段パイプラインと一段化リファクタリングの等価性を全適合入力で証明、合格要求からの実環境移送） |
| RV-15 | `rv15_before`: incremental ノード、任意の設定・意味論版で合格 | 対応範囲を明示: full refresh の `table`/`view`、原子的書き込み（`ExecConfig.atomicWrites`）、意味論版 `supportedSemantics`、設定の意味論版と実装識別子の意味論版の一致。incremental・MERGE・operation・部分書き込み・他意味論版は UNSUPPORTED（不合格）。`RunDag` は原子的置換の逐次合成 | `rv15_after`（incremental・非原子的・他意味論版を拒否）、`unsupported_kind_rejected`, `unsupported_config_rejected`, `gate_version_sound` | `rv15_after` 末尾 |
| RV-16 | `rv16_before`: v0.5 では差分合格と既存要件の関係が仕様化されていない（差分は合格）。意味論上、基準版証明のない保存は要件を与えない | 既存要件ごとに `coverageGaps`（基準版での証明なし／保存前提が既存要件の前提に含まれない／post が観測範囲に依存しない保証なし）を報告（`Report.coverage`）。理由なしの場合のみ新版で既存要件が成立（`coverage_transfer`、保存前提⊆要件前提、post の観測射影因子化、基準版での成立が条件）。差分合格を全要件充足として報告しない | `rv16_after`（理由の算出: 基準版証明なし・前提不包含・観測範囲外） | `rv16_after`（全条件充足で理由なし）、`rv16_semantic`（既存要件のゴールが新版で成立） |
| N-16 | `n16_before`: snapshot は読込テーブルと無関係な不透明ダイジェスト、実行コンテキスト非束縛 | snapshot = 読込テーブル→版ダイジェストの一覧（重複なし、閉包の全ソースを網羅）。前提定義の `contextDependent` が真なら検査記録のコンテキスト＝リリースのコンテキスト（未知の前提は依存扱い） | `n16_after`（ソース未網羅の snapshot、コンテキスト依存前提 A3 の他コンテキスト検査を拒否）、`incomplete_snapshot_rejected` | `n16_after`（コンテキスト非依存の A1 は他コンテキストでも可、正規の `relΔ` 合格） |

## 5. その他の方針
| 事項 | 対応 |
|---|---|
| Q-11・Q-12 | 採用推奨案として要件改訂案に維持。最終承認時にオーナーが判断 |
| N-15 | 認証方式は設計フェーズへ（外部義務 `attPass/attFail` のまま） |
| N-17 | RV-15 で対応（原子的書き込みを設定で要求、部分書き込みは保証対象外） |
| N-18 | 凍結コピー（V03〜V05、計約3,780行）は回帰専用。ビルド・監査対象 |
| N-05 | `gate_iff`・`releaseGate_iff` を v0.6 の受理条件で再証明（健全・完全） |
| lean4lean | 非ブロッキング、未再実行 |

## 6. トレーサビリティ（REQ-01–44、v0.5 からの変更分）
v0.5（`docs/history/formal-review-v0.5.md` §6）から変わった行のみ。製品実装は全件 not impl。
| ID | Lean宣言 / 受入手段 | 形式仕様 |
|---|---|---|
| REQ-01 | 生成ゴール `genGoal`/`genPresGoal` と `Goal.denote`（自然言語→承認済み Lean ライブラリ→生成ゴールの経路の後半を形式化）。自然言語との対応は受入試験 | external / proven（生成部） |
| REQ-07 | `lowerQ_sound`, `dagLowering_sound`, `exact_sem` | proven（断片・DAG） |
| REQ-08 | `Goal.denote`, `CheckersSound.kernel`, `proved_semantics` | proven（検査器健全性を仮定） |
| REQ-14 | `VersionIdentity`, `Goal`, `Snapshot`, `CheckRecord.context` | proven（連結） |
| REQ-15 | `reusable`（主張ゴール全体の一致） | proven |
| REQ-22 | 生成ゴールと検査器の接続、`substitution_rejected` | proven（参照実装）/ not impl |
| REQ-26 | `gate_version_sound`（閉包・非循環・識別子束縛・実行方式） | proven / draft（materialization は table/view のみ） |
| REQ-29 | `proved_goal_generated`, `substitution_error`（証明探索で命題・前提を変更できない） | proven |
| REQ-31 | `versionOk`（ノード種別・設定・意味論版）、`exactDag`、`lowerQ` | proven |
| REQ-32 | `RunDag`（原子的置換の逐次合成）。incremental・MERGE は UNSUPPORTED | proven（full refresh）/ not impl（増分） |
| REQ-33 | `supportedSemantics` と §8 の対応表 | checked / external |
| REQ-35 | `preservationOk_iff`（基準版登録・基準版検査・保存命題定義・厳密性） | proven |
| REQ-36 | `ImplIdentity.baseline : Option VersionIdentity`, `baselineOf` | proven（登録簿の忠実性は外部） |
| REQ-38 | `gate_real_preservation`, `twoStage_equiv`, `dag_preservation_transfer` | proven（最小構文の DAG） |
| REQ-40 | `coverageGaps`, `coverage_transfer`, `preservation_without_baseline_proof` | proven |
| REQ-41 | `Report.coverage` | checked |

## 7. 未解決事項・新たに発見した問題
- **N-19** 実際の Lean カーネルが検査するのは Lean の定理文であり、`Goal` から Lean 定理文を生成する生成器（決定論的テキスト生成）と、その文が `Goal.denote` に elaboration されることは外部義務（`CheckersSound.kernel` の内容）。生成器の仕様化はビューワー・設計フェーズで扱う。
- **N-20** `gate_real_preservation` は「保存前提を満たす入力がカタログに適合する」ことを仮定に取る。fixture では A1（カタログ適合）を前提として承認・検査している。カタログ適合前提を差分・等価性で自動的に必須化するかは要件判断（改訂案に記載）。
- **N-21** 差分・等価性は現状、新旧 DAG の全ノードが最小構文（列参照・定数・比較・IS NULL・三値論理）の場合のみ合格する。加算等を含む実パイプラインは拡張（値域前提付き加算から）まで UNSUPPORTED。
- **N-22** `Dependency.checkClosure` は incremental の自己参照を構造上受理するが（RV-06）、ゲートは RV-15 により incremental を不合格とする。増分意味論の確立時に解除。
- **N-23** `coverage_transfer` は基準版での証明証跡（同一の承認済み命題）と観測範囲因子化の証明書 `factors`（健全性は外部義務、命題ごとに証明可能）を要する。
- **N-24** 基準版登録簿 `baselineOf`（どの実装版がどの要件版で検証・リリースされたか）の作成主体と真正性は設計事項。
- **N-25** fixture の要件は自明な post（常に真）で、ゲート経由の非自明な要件証明の端から端までの例はまだない（`twoStage_equiv` は直接証明）。ビューワーでの説明用に非自明例が必要。
- 継続: N-04（NOT NULL 以外の前提種別）、N-10（lean4lean・README）、N-15（認証方式）。

## 8. 限界と対応範囲
- 形式化済み SQL: 単一表 SELECT/WHERE、列参照、nullable INT64、検査付き加算、比較・IS NULL・三値論理、bag 意味論、評価順序による失敗の非決定性、未知表・未知列、不透明関数（拒否）、ORDER BY / LIMIT（拒否）。
- 実行方式: full refresh の table / view、原子的書き込み、トポロジカル順の逐次合成。incremental・MERGE・operation・部分書き込みは UNSUPPORTED。
- 厳密性（等価性の実環境移送）: 最小構文の DAG 全体（行順序不変な観測）。
- 未形式化: JOIN、集計、UNION ALL、CASE、DISTINCT、サブクエリ、ウィンドウ、各種型、UDF、動的SQL、増分処理、NOT NULL 以外の前提種別。

## 9. 信頼境界（更新）
- 形式仕様内部（証明済み）: 判定分類、生成ゴールと主張ゴールの一致、ゲートの健全性・完全性・意味的健全性、閉包・実行方式・基準版・要件集合の検査、DAG の lowering 意味保存・厳密性・実環境移送、差分の既存要件カバレッジ、NOT NULL 検査。
- 外部義務（仮定、公理ではない）: `CheckersSound`（Lean カーネル＋監査が `Goal.denote` に対して健全＝定理文生成器と elaboration の忠実性を含む、反例・充足可能性検査器、`resolve`/`lib` が elaboration と一致、`factors` 証明書、データ検査、attestation）、読取器の忠実性（成果物・カタログ・設定・要件リポジトリ・基準版登録簿・ポリシー登録簿）、エンジンのノード単位適合と活性、原子的書き込み、入力のカタログ適合（N-20）、`SnapshotBinding`、ダイジェスト衝突耐性・承認者/発行者の真正性（Q-08, N-15）。

## 10. 証跡（evidence/）
| ファイル | コマンド | 結果 |
|---|---|---|
| check.txt | `bash formal/scripts/verify.sh phase <tmp>`（F0・F0.1 完了時、2026-12-10） | exit 0 = 技術検査はすべて合格・承認 111 件（A01・A02）記録済み。性質 311 件不変、対照 116 件合格（全段の所要時間と範囲を含む。詳細 completion-plan.md §8.5） |
| axiom-audit.txt | `lake env lean scripts/AxiomAudit.lean` | exit 0、宣言4,880（定理1,360、自動生成補題含む）、違反0 |
| axiom-audit-negative-control.txt | 負対照 | exit 1、`sorryAx`・native_decide 補助公理・独自公理を検出 |
| rv-regression.txt | `lake env lean scripts/RVRegression.lean` | exit 0、RV-01〜16・N-16 の前後定理と主要定理の文・依存公理 |
| leanchecker.txt / leanchecker-fresh.txt | `lake env leanchecker [--fresh] Flowtract` | exit 0 |
| nanoda.txt | check.txt の nanoda 部分 | 66,138宣言、型検査エラー0 |
| lean4lean.txt | v0.3 時点 | exit 1（既知課題、非ブロッキング） |
| draft-compile.txt | `lean formal/draft/PipelineSpec.lean` | exit 0 |

代表定理の依存公理（`rv-regression.txt`）: すべて {propext, Classical.choice, Quot.sound} の部分集合。

## 11. 次フェーズ提案
1. 第4次レビューで技術レビュー完了の判定。
2. 判定後、**形式仕様レビュービューワー**の要件整理と設計（オーナーの理解・承認用。自然言語・Lean 命題・生成ゴール・前提・反例・未保証理由の対応表示）。ビューワーでのオーナー承認をもって形式仕様を確定。
3. その後にアーキテクチャ設計（Q-08、N-15、N-19、N-24、Aeneas 適用性 I-03）と Rust 製品本体。
4. 並行して形式化の拡張: 値域前提付き加算など最小構文の拡張（N-21）、非自明な要件の端から端までの例（N-25）、NOT NULL 以外の前提（N-04）、増分意味論（N-22）。
