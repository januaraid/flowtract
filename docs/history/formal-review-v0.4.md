# Flowtract 形式仕様レビュー v0.4（第1次独立レビュー対応・再レビュー待ち・未承認）
2026-12-09 / 対象: requirements.md v0.4（D01–D07承認済み、本文は無変更）。
第1次独立レビュー対象: `6ac2b73d88610cabc8d5200346f97d214b488f23`。v0.3 の本書は `docs/history/formal-review-v0.3.md` に保存。
形式仕様の再レビューゲートで停止。アーキテクチャ設計と Rust 製品本体は未着手。

## 0. 意思決定記録と承認状況
| 日付 | 事項 | 決定者 | 内容 |
|---|---|---|---|
| 2026-12-09 | I-01 | オーナー | 形式証明の成立と実データにおける前提条件の充足を独立した判定軸とする。承認済み前提の下で全許容入力について成立すれば PROVED。前提検査はリリースゲート条件（維持）。 |
| 2026-12-09 | 第1次独立レビュー | オーナー（ChatGPTレビュー結果を受領） | 基本設計は維持。RV-01〜RV-07 を必須修正。 |
| 2026-12-09 | Q-01〜Q-10, I-02〜I-05 | オーナー（対応方針） | §5 のとおり。要件全体の最終承認は独立レビュー完了後（Q-09）。 |

- 形式仕様全体・要件定義の個別要件は**未承認**。§5 の対応方針は仕様に反映したが、要件定義書の文言変更は `docs/requirements-v0.5-proposal.md` の**差分案**として提示するのみ（requirements.md は無変更）。

## 1. 要約
- RV-01〜RV-07 をすべて修正。各指摘について、**修正前の v0.3 定義**（`Flowtract.Regression.V03` に凍結コピー）で問題が起きることと、**修正後**に拒否されることを Lean で機械検証した（`Flowtract.Regression.RV` の `rvNN_before` / `rvNN_after`）。
- 主な設計変更:
  - 判定は保存済み成果物（証明項・証拠・反例・検査結果のダイジェスト）から**信頼済み検査器が再計算**する。報告の真偽値は参照しない（RV-02）。検査器の健全性 `CheckersSound` は外部信頼境界として仮定に明示し、`gate_semantic_sound` で「ゲート合格 ⇒ 承認済み前提の下で数学的命題が成立」を証明。
  - 判定に `INVALID_ASSUMPTIONS` を追加（Q-03）。承認済み前提全体と使用前提の充足可能性を分離（RV-03）。CONDITIONAL / UNKNOWN を Q-10 に従い再定義。
  - 差分・等価性モードで保存証明・baseline・観測範囲・保存命題・厳密性証明書を必須化（RV-01, RV-05）。
  - 依存グラフの循環・重複・曖昧参照・自己参照を区別して検査（RV-06）。要件の変更と廃止を厳密化（RV-04）。矛盾証跡で不合格（RV-07）。
- 検証: 禁止トークンなし、警告エラー扱いでビルド成功（42 jobs）、全2,264宣言の公理依存が {propext, Classical.choice, Quot.sound} の範囲（違反0）、負対照で検出確認、leanchecker（通常・`--fresh`）exit 0、nanoda 62,820 宣言エラー0。

## 2. 環境と再現手順
環境は v0.3 から変更なし（elan 4.5.0、Lean 4.36.0 / Lake 5.0.0、leanchecker・nanoda 0.4.17・lean4export 3.1.0 同梱、Rust 1.99.1 固定・製品コードなし）。
```
bash formal/scripts/check.sh <tmpdir>                 # 禁止トークン→build→公理監査→leanchecker --fresh→nanoda
cd formal && lake env lean scripts/RVRegression.lean  # RV-01〜07 回帰定理の文と依存公理
cd formal && lake env lean scripts/AxiomAudit.lean    # 宣言ごとの依存公理
```
負対照: `formal/` で `scripts/NegativeControl.lean.txt` を `NegControl.tmp.lean` に一時コピーし `lake env lean NegControl.tmp.lean`（実行後削除）。

## 3. 変更内容（v0.3 → v0.4）
| モジュール | 変更 |
|---|---|
| Verdict | `Verdict.invalidAssumptions` 追加。`classify` の入力を検査器が算出する `Observation` に変更（文一致・カーネル＋監査・承認内か・承認前提集合の充足可能性・使用前提集合の充足可能性）。`kernelChecked` を判定と別に記録。`ObligationKind`（post / success, Q-07） |
| Identity | `PropSpec`（id・種別・文・命題固有前提）、`SpecIdentity`（テーブル共通前提、保存命題、`WellFormed`: 鍵重複なし・前提ID一意）。証跡は成果物（`Artifact`, `SatArtifact`）を保持し、監査結果などの主張を持たない。`PreservationEvidence` 追加 |
| Gate | `Interp`（意味）・`Checkers`（再実行される検査器）・`CheckersSound`（外部義務）。`observe` で成果物から判定を再計算。証明ゲート `gate`/`GateValid`、リリースゲート `releaseGate`/`ReleaseValid`、CI選択 `ciDecision`（I-05）、報告 `ObligationReport`/`Report`。健全性と意味的健全性を証明 |
| Dependency | ノード種別・別名、一意解決 `resolve`、トポロジカル順の証明書としての閉包 `S`、自己参照は incremental の状態参照のみ。閉包性・非循環性・参照一意性を証明 |
| Repository | 変更記録にテーブル・基底版・旧/新ダイジェスト。`Effect`（add/modify/retire の厳密な効果）、ID一意、全差分の被覆 |
| Delta | `EngineExact`、`preserves_real_of_exact`、`refines_model_of_conformance`、反例 `overapprox_equiv_not_real` |
| Sql.Source / Lowering | `Query.orderBy`/`limit`（既定値は空・なし）。順序依存クエリは意味論を与えず lowering で拒否（I-04 → UNSUPPORTED）。`lowerQ_sound` は維持 |
| Core.Outcome | 変更なし（v0.3 の `correct_of_stronger_assumptions` を `coreInterp` で使用） |
| TrustBoundary | `EngineExact`・`CheckersSound` を外部義務に追加。`coreInterp`（コア契約意味論から `Interp` を構成し、`weaken` を定理で満たす） |
| Regression.V03 / RV | v0.3 の判定・識別子・ゲート・要件遷移・依存検査の凍結コピー（仕様外、回帰専用）と RV-01〜07 の前後比較 |
| 削除 | v0.3 の `Audit` 主張型、`SatStatus`、`ReleaseInputs` 系は Regression.V03 にのみ残る |

## 4. 指摘別の対応（RV-01〜RV-07）
すべて `lake build`（warningAsError）で検査済み。依存公理は `evidence/rv-regression.txt`。

| ID | 修正前の問題（v0.3 で機械検証） | 修正内容 | 修正後の定理・例 |
|---|---|---|---|
| RV-01 | `rv01_before`: delta モードで baseline も保存証明もない要求が `V03.gate` を通過 | delta/equivalence では baseline・承認済み観測範囲・承認済み保存命題・厳密性証明書・検査済み保存証明（反例なし）を必須ゲート条件化（`preservationOk`, `PreservationValid`）。equivalence で命題0件でも保存義務で非空 | `missing_baseline_rejected`, `missing_preservation_rejected`, `missing_preservation_statement_rejected`, `rv01_after`（保存証明なし・baselineなし・保存命題なしで不合格）, `rv01_after_complete`（全条件で合格）, `rv01_equivalence` |
| RV-02 | `rv02_before`: 実在しない証明 `"forged"` と自己申告の監査フラグ `⟨true,true,true,true⟩` で `V03.gate` 通過 | 証跡は成果物のみ保持。`observe` が `Checkers` を成果物に再実行して判定。`Interp` が文ダイジェストの数学的意味、`CheckersSound` が検査器→意味の含意（外部義務）。カーネル健全性は監査通過を条件とする | `proved_semantics`, `gate_semantic_sound`（承認一致・全必須命題が現実装識別子・承認前提で成立・前提充足可能・差分時は保存と厳密性）, `releaseGate_semantic_sound`, `rv02_after`（偽造成果物・監査不合格は不合格/ERROR）, 非空虚例 `c₀_sound`・`req₀_passes`, `coreInterp` |
| RV-03 | `rv03_before`: 使用前提 `[]` の充足可能性だけで、承認前提 `A1, A2` 未確認のまま `V03.classify` が PROVED | 充足可能性を `approvedSat`（承認前提全体＝共通＋命題固有）と `usedSat` に分離。承認前提が未確認→UNKNOWN、どちらかが矛盾→INVALID_ASSUMPTIONS | `approved_unwitnessed_not_accepted`, `contradiction_invalid`, `rv03_after`（未確認=UNKNOWN、矛盾=INVALID_ASSUMPTIONS、ゲート不合格） |
| RV-04 | `rv04_before`: modify 記録で P2 を削除する遷移、効果のない add 記録を含む遷移を `V03.checkTransition` が受理 | 記録はテーブル・基底版に束縛。種別ごとの効果（add: 旧に無く新に有、modify: 旧新で別ダイジェスト、retire: 旧に有り新に無）を厳密に要求。全記録が効果を持ち、全差分が被覆されること。ID一意 | `checkTransition_sound`, `removal_requires_retire`, `foreign_record_rejected`, `ineffective_record_rejected`, `rv04_after` |
| RV-05 | `rv05_before`: equivalence モードが厳密性の条件なしで通過。意味論面の反例 `overapprox_equiv_not_real`: 同一の過大近似モデル・適合するエンジン2つで保存はモデル上成立、実エンジンでは不成立 | 要件充足の移送は適合（実⊆モデル）で足りる（`endToEnd_partial/total`）。等価性の移送は両版の厳密性 `EngineExact` を要求（`preserves_real_of_exact`）。適合のみでは「新エンジンの結果は旧モデルが許容」のみ（`refines_model_of_conformance`）。ゲートは差分/等価性で厳密性証明書 `c.exact` を必須化 | `preserves_real_of_exact`, `refines_model_of_conformance`, `inexact_rejected`, `rv05_after` |
| RV-06 | `rv06_before`: 循環 a⇄b、同名ノード重複で未宣言依存 `secret` を隠蔽、通常テーブルの自己依存、命題ID重複を受理 | ノード名・閉包の重複拒否、参照の一意解決（別名衝突は曖昧として拒否）、トポロジカル順証明書による循環拒否、自己参照は incremental の状態参照のみ（依存辺にしない）、`SpecIdentity.WellFormed` で命題鍵重複・前提ID多義を拒否 | `checkClosure_closed`, `checkClosure_acyclic`, `checkClosure_refs`, `checkClosure_unique_names`, `duplicate_keys_rejected`, `rv06_after`（循環・重複・自己依存・曖昧別名・命題重複を拒否、incremental 自己参照は受理） |
| RV-07 | `rv07_before`: 検査済み証明と検証済み反例が共存する要求、同一前提・同一snapshotで成功と失敗の検査記録が共存するリリースを受理 | 同一義務・同一識別子の証跡に REFUTED / INVALID_ASSUMPTIONS があれば不合格（`noConflict`）。前提検査は該当 snapshot の全記録が成功（失敗・読取不能があれば不合格）。健全な検査器では証明と反例は両立しない | `conflicting_evidence_rejected`, `conflicting_check_rejected`, `conflict_implies_unsound`, `rv07_after`, `rv07_conflict_unsound` |

## 5. 未決事項の対応方針の反映
| 事項 | 方針 | 反映 |
|---|---|---|
| Q-01 | 監査失敗は ERROR | `classify`: カーネル＋監査不合格→ERROR（`mismatch_or_audit_failure_error`） |
| Q-02 | 無効な反例は ERROR、探索失敗は UNKNOWN | `counterexample false`→ERROR、timeout/exhausted→UNKNOWN（`search_failure_unknown`）。反例は承認前提の下で検証 |
| Q-03 | 矛盾前提は INVALID_ASSUMPTIONS | `Verdict.invalidAssumptions`, `contradiction_invalid` |
| Q-04 | 過大近似は許容、保証範囲を明示、等価性には追加条件 | SQL意味論は過大近似のまま（短絡評価・除外行エラー）。要件充足は適合で移送、等価性は `EngineExact` と厳密性証明書を要求（RV-05）。現SQL断片は意図的に過大近似のため、**現時点で厳密性証明書を発行できる構文はない**（§7 N-03） |
| Q-05 | テーブル共通前提と命題固有前提 | `commonAssumptions` と `PropSpec.localAssumptions`、`approvedFor`、`allAssumptions`（リリースで全件確認） |
| Q-06 | 保存証明は独立した必須ゲート条件 | RV-01 |
| Q-07 | 正常終了保証と事後条件保証は別判定 | `ObligationKind`（post / success）、鍵 `(id, kind)` ごとに判定 |
| Q-08 | 真正性・ハッシュ方式はアーキテクチャ設計で決定 | 必要保証として「等しいダイジェスト⇔等しい内容」「Approval は記名オーナーが発行」を外部義務に記載（Identity 冒頭） |
| Q-09 | 要件全体の最終承認は独立レビュー後 | 本稿・差分案とも未承認扱い |
| Q-10 | CONDITIONAL は充足可能な未承認前提に依存する証明。充足可能性未確認は UNKNOWN、カーネル検査済みは別記録 | `classify_conditional_iff`（承認前提・使用前提とも充足可能性証明済みかつ承認外前提使用）、未確認→UNKNOWN、`kernelChecked`・`ObligationReport.kernelChecked` |
| I-02 | D04 優先 | concept R5 は適用しない（変更なし） |
| I-03 | Aeneas 適用性は後続設計で検証 | 対応なし（次フェーズ） |
| I-04 | 順序依存は UNSUPPORTED | `Query.OrderFree`、`lowerQ` が ORDER BY / LIMIT を拒否、`srcSem` は意味を与えない（全結果許容） |
| I-05 | 両ゲートを提供、CI で明示選択 | `GateSelection`, `ciDecision`, `ciDecision_sound`, `Report.selection` |

## 6. トレーサビリティ（REQ-01–44、更新）
状態: **proven**=モデル上の定理として機械検査済み / **checked**=定義のコンパイルと具体例のみ / **draft**=記述のみ / **external**=受入試験・手動確認 / 製品実装は全件 **not impl**（Rust未着手）。

| ID | Lean宣言 / 受入手段 | 形式仕様 |
|---|---|---|
| REQ-01 | 受入試験（原文・命題・定義・量化・前提・例の対応） | external |
| REQ-02 | 受入試験（未決定事項の明示） | external |
| REQ-03 | 受入試験（静的HTML、非信頼出力） | external |
| REQ-04 | `Approval.ValidFor`, `approval_invalid_of_change`, `altered_spec_rejected`, `Lifecycle.*` | proven（真正性は外部, Q-08） |
| REQ-05 | `Request`, `SpecIdentity.target/mode`、CLI仕様未定義 | draft |
| REQ-06 | `Dependency.checkClosure_closed/acyclic/refs` | proven（CLI成果物の忠実性は外部） |
| REQ-07 | `LoweringSound`, `Sql.lowerQ_sound`, 拒否例, `badLower_unsound` | proven（断片のみ） |
| REQ-08 | `Correct`, `Interp.holds`, `CheckersSound.kernel` | checked（証明生成は未定義） |
| REQ-09 | `withinApproved`, `unapproved_assumption_not_proved`, `classify_conditional_iff` | proven |
| REQ-10 | `Assumption.check_sound/complete`, `assumptionConfirmed_sound`, `releaseGate_semantic_sound`, `endToEnd_sql` | proven（NOT NULL のみ） |
| REQ-11 | `PostViolation`, `SuccessViolation`, `classify_refuted_iff`, `CheckersSound.counterexample` | proven |
| REQ-12 | `Verdict`（7分類）, `classify` 系定理 | proven（7分類は要件改訂案） |
| REQ-13 | `classify`（Q-01）, `AxiomAudit.lean`＋負対照 | proven / checked（工具） |
| REQ-14 | `ProofEvidence`, `PreservationEvidence`, `CheckRecord`, `ImplIdentity`, `observe` | proven（RV-02 連結）/ ハッシュは外部 |
| REQ-15 | `reusable_sound`, `closure_change_blocks_reuse`, `semantics_change_blocks_reuse`（判定は常に現承認前提で再計算） | proven |
| REQ-16 | `Report`, `ObligationReport` | draft（JSON/HTMLスキーマ未定義） |
| REQ-17 | `gate_sound`, `releaseGate_sound`, `ciDecision_sound`, 各 `*_rejected` | proven |
| REQ-18 | `check.sh`（AI不要）、`Checkers` の再実行モデル | checked / external |
| REQ-19 | 受入試験（非破壊） | external |
| REQ-20 | 受入試験（外部送信なし） | external |
| REQ-21 | モジュール分離 | draft |
| REQ-22 | 義務 `GateSound`/`ReleaseSound`/`LoweringSound`/`CheckersSound`、参照実装の証明 | proven（参照実装）/ not impl（Rust） |
| REQ-23 | `PartialCorrect`/`TotalSuccess`, `ObligationKind` | proven |
| REQ-24 | `empty_rejected`, `GateValid.nonempty`（差分/等価性は保存義務を含む） | proven |
| REQ-25 | `approved_unwitnessed_not_accepted`, `contradiction_invalid`, `proved_semantics`（承認前提の充足可能性） | proven |
| REQ-26 | `checkClosure_*`（閉包・循環・参照一意・外部ソース境界・自己参照）。materialization は `configuration` 一致のみ | proven / draft（materialization） |
| REQ-27 | 証明ゲートとリリースゲートの分離、`Report` | proven |
| REQ-28 | `search_failure_unknown` | proven |
| REQ-29 | `mismatch_or_audit_failure_error`、`observe` が承認文で再検査 | proven |
| REQ-30 | 受入試験・セキュリティレビュー | external |
| REQ-31 | `lowerQ` の部分性（不透明関数・順序依存を拒否） | checked |
| REQ-32 | 関係意味論・非決定性例、incremental 自己参照の区別。状態遷移意味論は未 | proven（非決定性）/ draft（増分） |
| REQ-33 | 本稿 §8 の対応表 | external |
| REQ-34 | `TrustBoundary`（`EngineConformance`, `EngineExact`, `CheckersSound`）、`FnSem` 不透明 | checked |
| REQ-35 | `Mode`, `FullGuarantee`/`DeltaGuarantee`/`EquivalenceGuarantee`, `preservationOk` | proven |
| REQ-36 | `ImplIdentity.baselineCommit` 必須化（`missing_baseline_rejected`） | proven（Git取得は製品機能） |
| REQ-37 | delta の `propositions` は差分命題のみ | checked |
| REQ-38 | `Preserves`, `preserves_transfer_*`, `preserves_real_of_exact`, `gate_semantic_sound`（差分時） | proven（抽象） |
| REQ-39 | `observationScope`・`preservationStatement` を承認に含め必須化 | proven |
| REQ-40 | `DeltaGuarantee`, `baseline_bug` | proven |
| REQ-41 | `Report.obligations` と `Report.preservation` の分離, `delta_not_full` | proven / checked |
| REQ-42 | `reusable`（保守的） | proven |
| REQ-43 | `Repository.checkTransition_sound`, `removal_requires_retire`, `foreign_record_rejected`, `ineffective_record_rejected` | proven |
| REQ-44 | `reqCommit`/`implCommit` を識別子に固定 | checked |

## 7. 未解決事項・新たに発見した問題
- **N-01** 判定が7分類（INVALID_ASSUMPTIONS 追加）となり REQ-12（6分類）と不一致。要件改訂案で提示。
- **N-02** `Interp` の「文ダイジェスト→数学的命題」の対応は信頼済み elaboration に依存する外部義務。`coreInterp` でコア契約については構成できるが、**実装識別子（コンパイル済み依存閉包）から `srcSem`/`irSem` を組み立てる写像**は未形式化（DAG 合成意味論と同時に要対応）。
- **N-03** 現 SQL 断片の意味論は意図的な過大近似のため、RV-05 の厳密性証明書を発行できる構文が現状ない。したがって**差分・等価性モードは現断片では合格し得ない**（安全側）。厳密性を主張できる構文範囲の定義と BigQuery 差分試験が必要。
- **N-04** `CheckersSound.dataPass/dataFail` は、生成検査クエリの健全性（NOT NULL は証明済み）・`EngineConformance`・`SnapshotBinding` から導かれるべき性質だが、その導出は NOT NULL 以外未形式化。`dataFail` には完全性と実行成功の仮定も必要。
- **N-05** v0.3 ではゲートの健全性と完全性（iff）を証明していたが、v0.4 は**健全性のみ**（`gate_sound`, `releaseGate_sound`）。非空虚性は具体例（`req₀_passes`, `rv01_after_complete`, `rel₀_passes`）で確認。完全性は必要なら再証明する。
- **N-06** 依存閉包のトポロジカル順は製品が生成する証明書。生成できない（循環等）場合は不合格とする運用が前提。
- **N-07** 承認前提の変更時、証跡は再利用されても判定は現承認前提で再計算される（`observe`）。再利用判定 `reusable` 自体は前提集合を比較しない。設計意図として明記するが、レビューで確認を求める。
- **N-08** REQ-24「必須命題集合は空でなく」と、命題0件の equivalence モード（保存義務のみ）との関係を要件文言で明確化する必要（改訂案）。
- **N-09** `Regression.V03` は v0.3 の凍結コピー（約700行）で、ビルド・公理監査の対象に含めた。仕様の一部ではない。
- **N-10** lean4lean の olean 非互換（低優先度の既知課題、今回の完了条件外）。README の「草案未コンパイル」記述も未更新（利用者文書のため変更していない）。
- Q-09 / I-03 / アーキテクチャ設計事項（Q-08 の具体方式）は後続工程。

## 8. 限界と対応範囲
形式化済み SQL: 単一表 `SELECT … FROM t WHERE …`、列参照、nullable INT64、検査付き加算、`=`, `<`, `IS NULL`, `AND/OR/NOT`（三値論理）、bag意味論、評価順序による失敗の非決定性、未知表・未知列、不透明関数（拒否）、ORDER BY / LIMIT（拒否, I-04）。
未形式化: JOIN、GROUP BY・集計、UNION ALL、CASE、DISTINCT、サブクエリ、ウィンドウ、型（FLOAT64・NUMERIC・STRING・日時・ARRAY・STRUCT・JSON）、SAFE_関数、UDF、動的SQL、複数文、外部表、増分処理の状態遷移意味論、DAG 合成意味論、NOT NULL 以外の前提種別、エラー種別の観測、資源制限、厳密性を主張できる構文範囲（N-03）。

## 9. 信頼境界（更新）
- 形式仕様内部（証明済み）: 判定分類、ゲートの健全性と意味的健全性（検査器健全性を仮定）、依存閉包・非循環・参照一意、要件遷移、保存の移送（厳密性を仮定）、SQL断片の lowering 意味保存、NOT NULL 検査の健全性/完全性。
- 外部義務（仮定として明示、公理ではない）: `CheckersSound`（Lean カーネル・監査器・反例評価器・充足可能性検査器・保存検査器・厳密性表・検査結果読取器）、`EngineConformance`（要件充足の移送）、`EngineExact`（等価性の移送）、`EngineLiveness`、`SnapshotBinding`、`Interp` の elaboration、ダイジェスト衝突耐性と承認者真正性（Q-08）、CLI成果物の忠実性、Rust 実装の `GateSound`/`ReleaseSound` 適合。

## 10. 証跡（evidence/）
| ファイル | コマンド | 結果 |
|---|---|---|
| check.txt | `bash formal/scripts/check.sh <tmp>` | exit 0（禁止トークン none、build 42 jobs、監査違反0、leanchecker --fresh exit 0、nanoda 62,820宣言エラー0） |
| axiom-audit.txt | `lake env lean scripts/AxiomAudit.lean` | exit 0、宣言2,264（定理647、自動生成補題を含む）、違反0 |
| axiom-audit-negative-control.txt | 負対照（§2） | exit 1、`sorryAx`・native_decide 補助公理・独自公理を検出 |
| rv-regression.txt | `lake env lean scripts/RVRegression.lean` | exit 0、RV-01〜07 の前後定理と主要定理の文・依存公理 |
| leanchecker.txt / leanchecker-fresh.txt | `lake env leanchecker [--fresh] Flowtract` | exit 0 |
| nanoda.txt | check.txt の nanoda 部分 | 62,820宣言、型検査エラー0（"Unable to print axioms" は表示器のみ） |
| lean4lean.txt | `lake env lean4lean Flowtract`（v0.3 時点） | exit 1（既知課題、未再実行） |
| draft-compile.txt | `lean formal/draft/PipelineSpec.lean` | exit 0 |

代表定理の依存公理: `gate_semantic_sound`・`releaseGate_semantic_sound` [propext, Classical.choice, Quot.sound]、`Sql.lowerQ_sound` [propext, Quot.sound]、`Repository.removal_requires_retire` [propext]、`preserves_real_of_exact` なし。

## 11. 次フェーズ提案（再レビュー承認後）
1. 再レビュー結果と要件改訂案（`docs/requirements-v0.5-proposal.md`）の承認。
2. N-02/N-03: 実装識別子から SQL 意味論への写像、DAG 合成意味論、厳密性を主張できる構文範囲と BigQuery 差分試験。
3. SQL断片の拡張（JOIN、GROUP BY/COUNT/SUM、UNION ALL、CASE）と増分処理の状態遷移意味論。
4. アーキテクチャ設計（Q-08 の具体方式、I-03 Aeneas 適用性検証を含む）。その後に Rust pure core。
