# Flowtract 形式仕様レビュー v0.5（第2次独立レビュー対応・第3次レビュー待ち・未承認）
2026-12-09 / 対象: requirements.md v0.4（D01–D07承認済み、本文は無変更）。
第2次独立レビュー対象: `9db0b998696db48c262f8b528e216a724189a47a`。v0.4 / v0.3 の本書は `docs/history/` に保存。
第3次形式仕様レビューゲートで停止。アーキテクチャ設計と Rust 製品本体は未着手。

## 0. 意思決定記録と承認状況
| 日付 | 事項 | 決定者 | 内容 |
|---|---|---|---|
| 2026-12-09 | I-01 | オーナー | PROVED は承認済み前提下で全許容入力について成立。前提検査はリリースゲート条件（維持）。 |
| 2026-12-09 | 第1次独立レビュー | オーナー | RV-01〜07 必須修正、Q-01〜Q-10・I-02〜I-05 対応方針（v0.4 で反映）。 |
| 2026-12-09 | 第2次独立レビュー | オーナー | RV-01〜07 対応と基本設計は妥当。形式仕様全体の承認は保留。RV-08〜11 必須修正。N-01: 7分類化で改訂案維持。N-02: RV-09 と合わせ対応。N-03: 差分・等価性は初期リリース必須機能、厳密性を保証できる最小構文と拡張方針を提示。N-04: 前提拡張に合わせ形式化。N-05: 完全性を再証明。N-06・N-07: 現方針維持。lean4lean は非ブロッキング。 |

- 形式仕様全体・個別要件は**未承認**。要件定義書の変更は `docs/requirements-v0.5-proposal.md` の差分案のみ（本文無変更）。

## 1. 要約
- RV-08〜RV-11 を修正。各指摘について、**修正前の v0.4 定義**（`Flowtract.Regression.V04` に凍結）で問題が起きること、**修正後**に拒否されること、**正常な入力が合格する**ことを `Flowtract.Regression.RV2` で機械検証した。RV-01〜07 の回帰（`Regression.RV`）は新しい定義に合わせて fixture を更新し、全件維持。
- N-05: 証明ゲートとリリースゲートについて、定義した受理条件に対する**健全性と完全性**（`gate_iff`, `releaseGate_iff`）を再証明。
- N-02: 実装識別子からパイプライン意味論への写像（`Pipeline.pipelineNodes`, `implSemantics`, `pipelineInterp`）と DAG 合成意味論 `RunDag`、DAG レベルの lowering 意味保存 `dagLowering_sound` を定義・証明。
- N-03: 厳密性を保証できる最小構文（`Sql.Exact`）を定義し、そこではモデルが bag 同値を除いて決定的（`exact_deterministic`）なので、**等価性の実環境移送は適合性と活性だけから導出できる**（`sql_preservation_transfer`）。拡張方針は §5。
- 検証: 禁止トークンなし、警告エラー扱いでビルド成功（50 jobs）、全3,422宣言の公理依存は {propext, Classical.choice, Quot.sound} の範囲で違反0、負対照で5件の違反を検出、leanchecker（通常・`--fresh`）exit 0、nanoda 64,302 宣言エラー0、RV 回帰スクリプト exit 0。

## 2. 環境と再現手順
環境は v0.4 から変更なし（elan 4.5.0、Lean 4.36.0 / Lake 5.0.0、leanchecker・nanoda 0.4.17・lean4export 3.1.0、Rust 1.99.1 固定・製品コードなし）。
```
bash formal/scripts/check.sh <tmpdir>                 # 禁止トークン→build→公理監査→leanchecker --fresh→nanoda
cd formal && lake env lean scripts/RVRegression.lean  # RV-01〜11 回帰定理と主要定理の文・依存公理
cd formal && lake env lean scripts/AxiomAudit.lean    # 宣言ごとの依存公理
```
負対照: `formal/` で `scripts/NegativeControl.lean.txt` を `NegControl.tmp.lean` に一時コピーし `lake env lean NegControl.tmp.lean`（実行後削除）。

## 3. 変更内容（v0.4 → v0.5）
| モジュール | 変更 |
|---|---|
| Identity | `SpecIdentity.baseReqCommit`（RV-10）、`preservationAssumptions`（RV-08）、`allAssumptions` に保存前提を追加。`ImplIdentity.compiledArtifact`（RV-09）。`PreservationEvidence.approvedSat/usedSat`（RV-08） |
| Dependency | `Node.sqlDigest`、`closureIdentity`（検査済み閉包→`ImplIdentity.closure` の形） |
| Repository | 要件項目を `PropSpec`（鍵・文・命題固有前提）で保持、`ReqVersion`（項目とテーブル共通前提）、変更記録は旧/新の項目内容を保持。`checkTransition_iff`、`deltaEntries`、`changed_in_delta`、`delta_in_new` |
| Gate | `Checkers` に `graph`・`reqStore`・`reqLog`・`policy`・`attestation` を追加、`CheckersSound` に `attPass/attFail`。保存義務を通常義務と同じ分類（`presVerdict`）で判定。`closureOk`・`requirementsOk`・`policyOk`。汎用受理パターン `ProvedNoConflict`・`ConfirmedBy`・`SameSet` と各 iff。`gate_iff`・`releaseGate_iff`（N-05）。`gate_closure_sound`・`gate_full_complete`・`gate_delta_complete`。リリースは検証済み attestation（実装・snapshot・実行コンテキストに束縛）と信頼済みポリシー登録簿 |
| Pipeline（新規） | `RunDag`、`dagSem`、`lowerDag`、`runDag_lower`、`dagLowering_sound`、`runDag_mono`、`Resolver`、`pipelineNodes`、`implSemantics`、`pipelineInterp` |
| Sql.Exact（新規） | `Expr.okIn`・`Cond.okIn`・`Query.ExactIn`・`Shaped`、`exact_deterministic`、`bagObs`、`exact_obs_deterministic`、`sql_preservation_transfer` |
| Delta | `ObsExact`、`obsExact_of_conformance`、`preserves_real_of_obsExact`、`obsExact_of_exact` |
| TrustBoundary | `coreInterp` を新 `Interp` に合わせ更新（`presWeaken` も定理で充足）、読取器の忠実性・attestation 真正性を外部義務に追加 |
| Regression | `V04`（v0.4 凍結コピー）、`RV2`（RV-08〜11）、`RV` の fixture 更新 |

## 4. 指摘別の対応（RV-08〜RV-11）
| ID | 修正前（v0.4 で機械検証） | 修正内容 | 修正後の拒否（機械検証） | 正常例 |
|---|---|---|---|---|
| RV-08 | `rv08_before`: 未承認・未検証・矛盾した前提 `A4` に依存する保存証明 `πvac` で delta ゲート合格、その前提をデータで一切検査せずにリリース合格 | 保存命題に承認済み前提 `preservationAssumptions` と使用前提（`Artifact.proof` の used）を管理し、`presVerdict` で通常義務と同じ分類（承認前提の充足可能性必須、矛盾は INVALID_ASSUMPTIONS、承認外は CONDITIONAL）。PROVED 必須・矛盾証跡で不合格。保存前提を `allAssumptions` に含めリリースで検査 | `rv08_after`（承認前提未確認→UNKNOWN・不合格、使用前提矛盾→INVALID・有効な証明と並んでも不合格、承認外前提→CONDITIONAL・不合格）、`rv08_release`（保存前提 A3 の検査欠落で不合格）、一般定理 `invalid_preservation_rejected`, `preservation_assumption_unchecked_rejected`, `gate_semantic_sound`（保存＋保存前提の充足可能性） | `rv01_after_complete`, `rv08_release`（A1〜A3 検査済みで合格） |
| RV-09 | `rv09_before`: どの成果物とも照合していない閉包 `mart.sales ↦ hX` を持つ識別子で合格 | `ImplIdentity.compiledArtifact` から信頼済み読取器で依存グラフを取得し、`checkClosure` 成功と `closureIdentity g order = some impl.closure` をゲート必須条件に | `rv09_after`（閉包不一致・成果物読取不能・非トポロジカル証明書で不合格）、`missing_graph_rejected`, `closure_mismatch_rejected`, `gate_closure_sound`（閉包・非循環・識別子一致） | `rv09_after` 末尾（正しい閉包で合格） |
| RV-10 | `rv10_before`: 要件リポジトリを参照せず、任意の部分集合で合格 | `reqStore`（要件コミット×テーブル）を読み、full: 命題集合＝有効要件集合（集合一致）、delta: 基準要件コミットからの承認済み変更履歴を `checkTransition` で検証し、命題集合＝`deltaEntries`（追加・変更）、equivalence: 要件版不変かつ命題なし。テーブル共通前提もリポジトリと一致必須 | `rv10_after_full`（有効な P2 の除外を拒否、P2 を含めれば合格、承認済み retire 後の版では P1 のみで合格、廃止済み P2 を含めると不一致で不合格）、`rv10_after_delta`（追加された P1 の除外を拒否）、`exclusion_rejected`, `gate_full_complete`, `gate_delta_complete`, `Repository.changed_in_delta` | `rv10_after_full` 2・3項、`rv10_after_delta` 2項 |
| RV-11 | `rv11_before`: 自己申告の `residualChecksPassed = true` と `orgPolicyApproved = true` だけでリリース合格 | 真偽値フィールドを削除。対象テーブルの信頼済み `ReleasePolicy`（必要な残存検査・承認者）に対し、検証済み attestation（`Checkers.attestation`、発行者・対象 `ImplIdentity`・snapshot・実行コンテキスト・署名記録）を要求。失敗・偽造が一つでもあれば不合格。意味は `σ.attested`（外部義務: 真正性と発行者権限） | `rv11_after`（attestation なし・他実装宛・他実行コンテキスト・検証不能署名・失敗と成功の混在・権限なし承認者を拒否）、`unattested_residual_rejected`, `missing_policy_rejected`, `releaseGate_semantic_sound`（残存検査と承認が実装・snapshot・コンテキストに束縛された事実として成立） | `rel₀_passes`, `rv11_after` 末尾、意味論例 |

## 5. その他の対応方針
| 事項 | 対応 |
|---|---|
| N-01 | 7分類（INVALID_ASSUMPTIONS）を維持し、要件改訂案に記載のまま |
| N-02 | RV-09 と合わせ `Pipeline` を新設。`ImplIdentity.closure`（ゲートで検査済みグラフに束縛）→ `Resolver`（コンパイル済みSQLの解決、外部義務）→ ノード列 → `RunDag`（トポロジカル順の逐次実行、失敗・発散で中断、incremental の自己参照は書き込み前の前状態を読む）→ 目標テーブル。`pipelineInterp` で `Interp.holds` をこの意味論の `Correct` と定義（解決不能なら偽＝fail closed）。DAG lowering の意味保存とノード適合→DAG適合（`runDag_mono`）を証明 |
| N-03 | **最小構文**: 列参照（テーブル arity 未満）と定数のみを葉とし、`=`・`<`・`IS NULL`・`AND/OR/NOT`・定数条件、ORDER BY / LIMIT なし、入力表が存在し各行が arity 以上（`Shaped`）。この範囲でモデルは失敗結果を持たず厳密/緩和評価が一致し、bag 同値を除き一意（`exact_deterministic`）。よって bag 観測 `bagObs` の下で、観測上の厳密性は適合性＋活性から導かれ（`obsExact_of_conformance`）、保存は実エンジンへ移送される（`sql_preservation_transfer`）。**追加の厳密性仮定は不要**。**拡張方針**（各段で `exact_deterministic` の再証明を受入条件とする）: (1) 承認済み値域前提で overflow を排除した加算、(2) CASE、(3) UNION ALL、(4) NULL を拒否するキーの INNER JOIN、(5) 値域前提付き COUNT / 整数 SUM、(6) DAG 合成（下流ノードの置換不変性の証明、N-13）。内在的に非決定的な構文（FLOAT64 集計順、ANY_VALUE、ORDER BY なし LIMIT、RAND、CURRENT_TIMESTAMP）は等価性について UNSUPPORTED のまま |
| N-04 | 前提種別の拡張時に形式化（現状 NOT NULL のみ）。方針維持 |
| N-05 | `gate_iff`, `releaseGate_iff`, `gate_complete` で再証明。部品ごとの iff（`closureOk_iff`, `requirementsOk_iff`, `modeReqOk_iff`, `preservationOk_iff`, `policyOk_iff`, `provedNoConflict_iff`, `confirmedBy_iff`, `sameSet_iff`, `checkTransition_iff`, `effectOk_iff`） |
| N-06・N-07 | 現方針維持（閉包証明書は製品が生成、判定は常に現承認前提で再計算） |
| lean4lean | 非ブロッキング、未再実行 |

## 6. トレーサビリティ（REQ-01–44、v0.4 からの変更分）
v0.4（`docs/history/formal-review-v0.4.md` §6）から状態・宣言が変わった行のみ記載。他は v0.4 のとおり。製品実装は全件 not impl。
| ID | Lean宣言 / 受入手段 | 形式仕様 |
|---|---|---|
| REQ-06 | `gate_closure_sound`, `closureOk_iff`, `Dependency.checkClosure_*`, `closureIdentity` | proven（ゲートに接続、CLI成果物の忠実性は外部） |
| REQ-07 | `Sql.lowerQ_sound`, `Pipeline.dagLowering_sound` | proven（断片・DAG合成） |
| REQ-10 | 上記に加え保存前提を `allAssumptions` に含める、`preservation_assumption_unchecked_rejected` | proven（NOT NULL のみ） |
| REQ-14 | `ImplIdentity.compiledArtifact`, `Attestation`, `CheckRecord`, `observeWith` | proven（連結）/ ハッシュ・署名は外部 |
| REQ-16 | `Report`（attestations・両ゲート結果） | draft |
| REQ-17 | `gate_iff`, `releaseGate_iff`, `ciDecision_sound` | proven（健全・完全） |
| REQ-22 | `GateSound`/`ReleaseSound`/`LoweringSound`/`CheckersSound`、参照実装は iff | proven（参照実装）/ not impl（Rust） |
| REQ-24 | `gate_full_complete`, `exclusion_rejected` | proven |
| REQ-26 | `gate_closure_sound`（閉包・非循環・参照一意・識別子束縛） | proven / draft（materialization） |
| REQ-27 | 証明ゲート / リリースゲート、`releaseGate_semantic_sound`（attestation 束縛） | proven |
| REQ-32 | `Pipeline.RunDag`（incremental の前状態参照を含む合成）。増分処理の不変条件・遅延データは未 | proven（合成）/ draft（増分の性質） |
| REQ-34 | `TrustBoundary`、読取器忠実性、`Resolver`、attestation 真正性 | checked |
| REQ-35 | `preservationOk_iff`, `modeReqOk_iff` | proven |
| REQ-36 | `baseReqCommit` と `baselineCommit` の必須化 | proven（Git 取得は製品機能） |
| REQ-37 | `deltaEntries`, `gate_delta_complete` | proven |
| REQ-38 | `presVerdict`, `gate_semantic_sound`（保存前提の充足可能性）, `sql_preservation_transfer` | proven（抽象＋最小SQL断片） |
| REQ-43 | `checkTransition_iff`, `changed_in_delta`, `delta_in_new`, `exclusion_rejected` | proven |
| REQ-44 | `reqCommit`/`baseReqCommit`/`implCommit`/`compiledArtifact` を識別子に固定、`reqStore` で内容を読む | proven（任意パス受付は製品機能） |

## 7. 未解決事項・新たに発見した問題
- **N-11（提案 Q-11）** equivalence モードは「基準要件コミットと対象要件コミットで要件内容が同一、命題なし（保存義務のみ）」とした。要件変更を伴う場合は delta を使う。承認が必要。
- **N-12（提案 Q-12）** delta モードはテーブル共通前提が基準版と同一の場合に限った（共通前提の変更は全要件の意味を変えるため full を要求）。承認が必要。
- **N-13** 厳密性の最小構文は単一クエリ単位。DAG 全体の厳密性には、下流ノードが入力表の置換に対して出力の置換で応じること（置換不変性）の証明が必要（拡張方針 (6)）。それまで多段パイプラインの等価性は各ノード単位の厳密性に依存する。
- **N-14** ゲートの `c.exact`（厳密性証明書）は検査器のまま。最小構文については `sql_preservation_transfer` が健全性の根拠を与えるが、証明書発行器が「閉包の全ノードが最小構文に属する」ことを判定する仕様（`ExactIn` 判定の DAG 版）と `Interp.exact` への接続は未形式化。
- **N-15** attestation の真正性・発行者権限・ポリシー登録簿の忠実性は外部義務（Q-08 の具体方式はアーキテクチャ設計で決定）。`σ.attested` の具体的意味（残存テストが何を検査したか）は未形式化。
- **N-16** データ検査記録は前提と snapshot に束縛し、実装識別子には束縛しない（前提はデータに関する命題で実装に依存しないため）。実行コンテキストへの束縛が必要かは確認事項。
- **N-17** `RunDag` は失敗時に部分書き込みが観測されないと仮定（トランザクション性は外部義務）。BigQuery のスクリプト・複数文の部分実行は未形式化。
- **N-18** `Regression.V03`・`V04` は凍結コピー（計約1,970行）でビルド・監査対象に含む。仕様の一部ではない。
- 既存: N-04（前提種別の拡張）、N-10（lean4lean、README の古い記述）は継続。

## 8. 限界と対応範囲
形式化済み SQL: 単一表 `SELECT … FROM t WHERE …`、列参照、nullable INT64、検査付き加算、比較・`IS NULL`・三値論理、bag 意味論、評価順序による失敗の非決定性、未知表・未知列、不透明関数（拒否）、ORDER BY / LIMIT（拒否）。**DAG 合成**（トポロジカル順、失敗・発散で中断、incremental の前状態参照）。**厳密性最小構文**（§5 N-03）。
未形式化: JOIN、GROUP BY・集計、UNION ALL、CASE、DISTINCT、サブクエリ、ウィンドウ、各種型、SAFE_関数、UDF、動的SQL、複数文、外部表、増分処理の不変条件・MERGE 意味論、DAG 全体の厳密性（N-13）、NOT NULL 以外の前提種別。

## 9. 信頼境界（更新）
- 形式仕様内部（証明済み）: 判定分類、ゲートの健全性・完全性・意味的健全性（検査器健全性を仮定）、依存閉包とゲートの接続、要件集合の完全性、要件遷移、保存の分類と移送、SQL 断片と DAG の lowering 意味保存、最小構文の決定性と等価性移送、NOT NULL 検査。
- 外部義務（仮定として明示、公理ではない）: `CheckersSound`（カーネル・監査器・反例評価器・充足可能性検査器・保存検査器・厳密性表・検査結果読取器・attestation 検証器）、読取器の忠実性（コンパイル済み成果物 `graph`、要件リポジトリ `reqStore`/`reqLog`、ポリシー登録簿 `policy`、SQL 解決 `Resolver`）、`EngineConformance`・`EngineLiveness`（要件充足と最小構文の等価性移送）、`EngineExact`（最小構文外の等価性移送）、`SnapshotBinding`、`RunDag` のトランザクション性、`Interp` の elaboration、ダイジェスト衝突耐性・承認者/発行者の真正性（Q-08）、Rust 実装の `GateSound`/`ReleaseSound` 適合。

## 10. 証跡（evidence/）
| ファイル | コマンド | 結果 |
|---|---|---|
| check.txt | `bash formal/scripts/check.sh <tmp>` | exit 0（禁止トークン none、build 50 jobs、監査違反0、leanchecker --fresh exit 0、nanoda 64,302宣言エラー0） |
| axiom-audit.txt | `lake env lean scripts/AxiomAudit.lean` | exit 0、宣言3,422（定理957、自動生成補題を含む）、違反0 |
| axiom-audit-negative-control.txt | 負対照（§2） | exit 1、`sorryAx`・native_decide 補助公理・独自公理を検出 |
| rv-regression.txt | `lake env lean scripts/RVRegression.lean` | exit 0、RV-01〜11 の前後定理と主要定理の文・依存公理 |
| leanchecker.txt / leanchecker-fresh.txt | `lake env leanchecker [--fresh] Flowtract` | exit 0 |
| nanoda.txt | check.txt の nanoda 部分 | 64,302宣言、型検査エラー0（"Unable to print axioms" は表示器のみ） |
| lean4lean.txt | v0.3 時点 | exit 1（既知課題、非ブロッキング、未再実行） |
| draft-compile.txt | `lean formal/draft/PipelineSpec.lean` | exit 0 |

代表定理の依存公理: `gate_iff`・`releaseGate_iff`・`gate_semantic_sound`・`releaseGate_semantic_sound`・`gate_closure_sound`・`gate_full_complete`・`gate_delta_complete`・`sql_preservation_transfer` [propext, Classical.choice, Quot.sound]、`exact_deterministic`・`dagLowering_sound`・`lowerQ_sound`・`changed_in_delta` [propext, Quot.sound]、`removal_requires_retire` [propext]、`preserves_real_of_exact` なし。

## 11. 次フェーズ提案（第3次レビュー承認後）
1. 第3次レビュー結果と要件改訂案（Q-11・Q-12 を含む）の承認。
2. N-13/N-14: DAG 全体の厳密性（置換不変性）と証明書発行器の仕様、最小構文の拡張 (1)〜(5) と BigQuery 差分試験（合成データのみ）。
3. NOT NULL 以外の前提種別（N-04）、増分処理の不変条件。
4. アーキテクチャ設計（Q-08 の具体方式、attestation 基盤、I-03 Aeneas 適用性検証）。その後に Rust pure core。
