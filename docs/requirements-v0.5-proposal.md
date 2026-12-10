# 要件定義 v0.5 改訂案（差分案・未承認、第3次レビュー反映版）
2026-12-09 / 基準: `docs/requirements.md` v0.4（**本文は変更していない**）。
根拠: オーナー決定 I-01、第1次独立レビュー指摘 RV-01〜RV-07、未決事項の対応方針 Q-01〜Q-10・I-02〜I-05、第2次独立レビュー指摘 RV-08〜RV-11 と N-01〜N-07 の方針（`docs/formal-review.md` §0, §4, §5、第1次分は `docs/history/formal-review-v0.4.md`）。
§1〜§8 は第1次、§9〜§15 は第2次、§16 以降は第3次レビュー反映分。同じ行を複数回置き換える場合は後の節を優先する。
注記（2026-12-09 棚卸し）: §5・§9・§10・§11 の「Lean:」欄の一部の定理名（`missing_preservation_statement_rejected`, `invalid_preservation_rejected`, `preservation_assumption_unchecked_rejected`, `closureOk_iff`, `gate_closure_sound`, `missing_graph_rejected`, `closure_mismatch_rejected`, `exclusion_rejected`）は v0.6 で削除されたままである。`docs/requirements-inventory.md` の G-9 として復元を予定。
本書は承認者の判断材料であり、承認されるまで正本ではない。D01–D07（承認済み）の内容は変更しない。各差分の右側に対応する Lean 宣言を示す。

## 1. 保証の分類（requirements.md 52–55 行）
```diff
-証明済み = 承認済み命題が対象形式モデル上で成立すること。実環境の保証は対象SQLとモデルの対応、入力前提、実行条件、信頼境界に依存する。
-条件付き = 明示された仮定の下での成立。条件を満たす証拠が別途必要。
+証明済み（PROVED） = 承認済み前提（テーブル共通前提と命題固有前提）の下で、承認済み命題が対象形式モデル上の全許容入力について成立し、承認済み前提全体の充足可能性が証明されていること。実データでの前提充足には依存しない（I-01）。実環境の保証は対象SQLとモデルの対応、入力前提、実行条件、信頼境界に依存する。
+条件付き（CONDITIONAL） = 証明は検査済みだが、充足可能性が証明された未承認の前提に依存すること。前提の承認が別途必要（Q-10）。
+不明（UNKNOWN） = 探索失敗・時間切れ、または必要な充足可能性の証拠がないこと。証明がカーネル検査済みである事実は判定とは別に記録する（Q-10）。
+前提不正（INVALID_ASSUMPTIONS） = 承認済み前提全体または証明が使用した前提が矛盾していること（Q-03）。
 反証 = 許容された入力による検証済み反例。探索失敗は反証ではない。
-ゲート = 命題ごとの結果と実行に紐づく証拠、組織の残余品質ポリシーを評価。実装を実行しなくてよいという主張ではない。
+証明ゲート = 必須義務ごとの判定と、実装識別子・承認済み要件に紐づく証跡を評価する。実データの前提検査は評価しない。
+リリースゲート = 証明ゲートに加え、リリース対象実行と同一の snapshot における全承認済み前提の検査成功、残存検査、組織の残余品質ポリシーを評価する（I-01）。いずれも実装を実行しなくてよいという主張ではない。
+判定は保存された成果物（証明項・証拠・反例・検査結果）から信頼済み検査器が再計算する。報告に記載された真偽値は判定の根拠としない。検査器の健全性は信頼境界として明示する（RV-02）。
```
Lean: `Verdict.classify`, `classify_proved_iff`, `classify_conditional_iff`, `kernelChecked`, `Gate.observe`, `gate_semantic_sound`, `releaseGate_semantic_sound`

## 2. 機能要件表
```diff
-| REQ-12 | 判定分類 | PROVED / CONDITIONAL / REFUTED / UNKNOWN / UNSUPPORTED / ERROR を区別 |
+| REQ-12 | 判定分類 | PROVED / CONDITIONAL / REFUTED / UNKNOWN / UNSUPPORTED / INVALID_ASSUMPTIONS / ERROR を区別。正常終了保証と事後条件保証は別々に判定（Q-07）。証明監査失敗・無効な反例は ERROR（Q-01, Q-02） |
-| REQ-17 | CI判定 | 未承認・未証明・未検査・失効証跡を合格扱いしない |
+| REQ-17 | CI判定 | 証明ゲートとリリースゲートを提供し、CIはどちらを用いるかを明示指定する（I-05）。未承認・未証明・失効証跡は両ゲートで、未検査の前提はリリースゲートで合格扱いしない。矛盾する証跡（同一対象の有効な証明と反例、同一前提・同一snapshotの検査成功と失敗）がある場合は合格させない（RV-07） |
```
Lean: `ObligationKind`, `ciDecision_sound`, `conflicting_evidence_rejected`, `conflicting_check_rejected`

## 3. 網羅性・矛盾レビュー追加要求（80–83 行）
```diff
-REQ-24 対象の必須命題集合は空でなく、明示された対象IDに結びつく。空集合の全称命題による合格を拒否する。
+REQ-24 対象の必須義務集合は空でなく、明示された対象IDに結びつく。必須義務は承認済み命題（命題ID・種別の組で一意）と、差分・等価性モードでは保存義務からなる。空集合の全称命題による合格、および命題IDの重複を拒否する（RV-06）。
-REQ-25 前提の充足可能性の証拠を求め、矛盾する前提または未確認の充足可能性を区別する。
+REQ-25 承認済み前提全体の充足可能性と、証明が使用した前提の充足可能性を区別して証拠を求める。承認済み前提全体が未確認なら合格させず（UNKNOWN）、矛盾していれば INVALID_ASSUMPTIONS とする（RV-03）。前提はテーブル共通前提と命題固有前提の両方を扱う（Q-05）。
-REQ-26 最終テーブルまでの依存閉包とSQL参照の整合、外部ソース境界、materializationと実行文脈の一致を確認する。
+REQ-26 最終テーブルまでの依存閉包とSQL参照の整合、外部ソース境界、materializationと実行文脈の一致を確認する。依存グラフの循環、ノードIDの重複、一意に解決できない参照を拒否する。増分処理が自身の前状態を参照する自己参照は状態遷移として扱い、通常のDAG依存と区別する（RV-06）。
 REQ-27 形式証明結果と実データの前提確認結果と組織の品質ゲートを別個に報告する。テストによる代替は形式証明済みにはしない。
```
Lean: `GateValid.nonempty`, `SpecIdentity.WellFormed`, `duplicate_keys_rejected`, `approved_unwitnessed_not_accepted`, `contradiction_invalid`, `SpecIdentity.approvedFor`, `Dependency.checkClosure_acyclic`, `checkClosure_refs`

## 4. 対象範囲の追加受入条件（103–104 行の後に追加）
```diff
 - REQ-32 状態遷移意味論は全量再計算と増分更新を表現する。…（変更なし）
+- REQ-33a 順序依存の処理（ORDER BY に依存する結果、ORDER BY なしの LIMIT 等）は、対応する意味論が確立するまで UNSUPPORTED とする（I-04）。
+- REQ-34a 意味論の過大近似は許容するが、保証範囲を明示する。要件充足の保証は「実エンジンの結果がモデルの許容結果に含まれる」適合条件の下で実環境へ移送する。等価性・保存の保証は、新旧両版についてモデルと実エンジンの結果が一致する厳密性条件を追加で要求し、その証拠がない場合は合格させない（Q-04, RV-05）。
```
Lean: `Sql.lowerQ`（`OrderFree`）, `endToEnd_partial/total`, `Delta.preserves_real_of_exact`, `overapprox_equiv_not_real`, `inexact_rejected`

## 5. v0.4 追加方針の要求表
```diff
-| REQ-35 | 全要件・差分・等価性の3検証方式 | 方式と保証範囲を区別して報告 |
+| REQ-35 | 全要件・差分・等価性の3検証方式 | 方式と保証範囲を区別して報告。差分・等価性モードでは、baseline、承認済み観測範囲、承認済み保存命題、厳密性の証拠、検査済み保存証明を独立した必須ゲート条件とし、いずれかが欠ければ合格させない（RV-01, Q-06） |
-| REQ-43 | 要件の永続管理 | 最終テーブル単位で命題集合と履歴を版管理、無断削除を拒否 |
+| REQ-43 | 要件の永続管理 | 最終テーブル単位で命題集合と履歴を版管理、無断削除を拒否。追加・変更・廃止を区別し、各変更記録は対象テーブルと基底版に束縛され、記録の種別どおりの効果を持つこと。変更記録による削除、対象外・効果のない記録の流用を拒否する（RV-04） |
```
Lean: `preservationOk`, `missing_baseline_rejected`, `missing_preservation_rejected`, `missing_preservation_statement_rejected`, `Repository.checkTransition_sound`, `removal_requires_retire`, `foreign_record_rejected`, `ineffective_record_rejected`

## 6. 新規要求案
```diff
+| REQ-45 | 証跡の矛盾検出 | 同一対象・同一識別子について有効な証明と反例、前提検査の成功と失敗・読取不能が共存する場合は合格させず、矛盾として報告する（RV-07） |
+| REQ-46 | 検査結果と命題の接続 | ゲートは保存された成果物に対し信頼済み検査器を再実行して判定する。検査器ごとに「合格 ⇒ 数学的命題」の健全性を信頼境界として明示し、ゲート合格から承認済み前提下の命題成立を導けること（RV-02） |
```
Lean: `noConflict`, `conflict_implies_unsound`, `Checkers`, `CheckersSound`, `gate_semantic_sound`

## 7. レビュー記録への追記案
```diff
+2026-12-09: I-01 をオーナー決定（PROVED は全許容入力・承認済み前提下の成立、前提検査はリリースゲート条件）。第1次独立レビュー（対象 2d47d36）の指摘 RV-01〜07 と Q-01〜Q-10・I-02〜I-05 の対応方針を受領。要件全体の最終承認は独立レビュー完了後（Q-09）。
```

## 8. 承認時の確認点（第1次分）
- REQ-12 の判定が6分類から7分類になる（N-01）。
- ~~現行の SQL 意味論は過大近似のため、REQ-34a の厳密性証拠を出せる構文が現時点でなく、差分・等価性モードは当面合格しない~~ → 第2次で解消（§12、最小構文）。
- REQ-45・REQ-46 は新規番号。番号体系は承認者が決定する。

## 9. 第2次レビュー反映: 差分・等価性と保存前提（RV-08, N-03）
```diff
-| REQ-35 | 全要件・差分・等価性の3検証方式 | 方式と保証範囲を区別して報告。差分・等価性モードでは、baseline、承認済み観測範囲、承認済み保存命題、厳密性の証拠、検査済み保存証明を独立した必須ゲート条件とし、いずれかが欠ければ合格させない（RV-01, Q-06） |
+| REQ-35 | 全要件・差分・等価性の3検証方式 | 方式と保証範囲を区別して報告。差分・等価性検証は初期リリースの必須機能とする（N-03）。差分・等価性モードでは、baseline、承認済み観測範囲、承認済み保存命題とその承認済み前提、厳密性の証拠、保存証明の PROVED 判定を独立した必須ゲート条件とする。保存証明も通常の命題と同じ判定規則に従い、承認済み保存前提の充足可能性を要求し、矛盾した前提による空虚な保存証明（INVALID_ASSUMPTIONS）や承認外前提に依存する保存証明（CONDITIONAL）では合格させない。保存前提はリリースゲートで実データ検査の対象とする（RV-01, Q-06, RV-08） |
```
Lean: `presVerdict`, `preservationOk_iff`, `invalid_preservation_rejected`, `preservation_assumption_unchecked_rejected`, `SpecIdentity.allAssumptions`

## 10. 第2次レビュー反映: 依存閉包とゲート、実装識別子の意味（RV-09, N-02）
```diff
-REQ-26 最終テーブルまでの依存閉包とSQL参照の整合、外部ソース境界、materializationと実行文脈の一致を確認する。依存グラフの循環、ノードIDの重複、一意に解決できない参照を拒否する。…（§3 の案）
+REQ-26 最終テーブルまでの依存閉包とSQL参照の整合、外部ソース境界、materializationと実行文脈の一致を確認する。依存グラフの循環、ノードIDの重複、一意に解決できない参照を拒否する。増分処理の自己参照は状態遷移として扱う。依存閉包の検査成功は証明ゲートの必須条件とし、検査に用いた依存グラフは実装識別子が指す公式CLI成果物から取得し、検査済み閉包（ノードとコンパイル済みSQLのダイジェスト）が実装識別子の閉包と一致することを要求する。未検証・欠落・不一致の閉包では合格させない（RV-06, RV-09）。
+REQ-26a 実装識別子は、検査済み閉包のコンパイル済みSQLを解決したノード列のトポロジカル順の合成としてパイプライン意味論を一意に定める。解決できない場合は意味論を持たないものとして合格させない。ノード単位の意味保存・適合は合成後も保たれること（N-02）。
```
Lean: `closureOk_iff`, `gate_closure_sound`, `missing_graph_rejected`, `closure_mismatch_rejected`, `Pipeline.pipelineNodes`, `implSemantics`, `pipelineInterp`, `dagLowering_sound`, `runDag_mono`

## 11. 第2次レビュー反映: 要件集合の完全性（RV-10）
```diff
-REQ-24 対象の必須義務集合は空でなく、明示された対象IDに結びつく。…（§3 の案）
+REQ-24 対象の必須義務集合は空でなく、明示された対象IDと要件リポジトリの指定コミットに結びつく。FULL モードでは当該コミットに存在する全有効要件を対象とする。DELTA モードでは基準要件コミットから指定コミットまでの承認済み変更履歴を検証し、追加・変更された要件を履歴から導出して対象とする。EQUIVALENCE モードでは要件内容が基準版と同一であることを要求する（Q-11）。差分の基準版とテーブル共通前提が異なる場合は FULL を要求する（Q-12）。必須義務の恣意的な除外を拒否し、承認済みの廃止記録によって有効集合から外れた要件のみを対象外とする（RV-10）。
-| REQ-43 | 要件の永続管理 | …（§5 の案） |
+| REQ-43 | 要件の永続管理 | 最終テーブル単位で命題集合・テーブル共通前提と履歴を版管理、無断削除を拒否。追加・変更・廃止を区別し、各変更記録は対象テーブルと基底版に束縛され、記録の種別どおりの効果を持つこと。変更記録による削除、対象外・効果のない記録の流用を拒否する。ゲートは指定コミットの有効要件集合と検証対象を照合する（RV-04, RV-10） |
```
Lean: `requirementsOk_iff`, `modeReqOk_iff`, `gate_full_complete`, `gate_delta_complete`, `exclusion_rejected`, `Repository.checkTransition_iff`, `deltaEntries`, `changed_in_delta`, `delta_in_new`

## 12. 第2次レビュー反映: 厳密性の最小構文（N-03）
```diff
-- REQ-34a 意味論の過大近似は許容するが、保証範囲を明示する。…（§4 の案）
+- REQ-34a 意味論の過大近似は許容するが、保証範囲を明示する。要件充足の保証は適合条件（実エンジンの結果がモデルの許容結果に含まれる）の下で実環境へ移送する。等価性・保存の保証は、モデルが観測上決定的な**厳密性最小構文**（列参照・定数、比較、IS NULL、三値論理の AND/OR/NOT、ORDER BY・LIMIT なし、入力表と列の存在）では適合条件と活性から実環境へ移送する。最小構文外では新旧両版の厳密性の証拠を追加で要求し、なければ合格させない（Q-04, RV-05, N-03）。
+- REQ-34b 厳密性最小構文の拡張は、値域前提付き加算、CASE、UNION ALL、NULL拒否キーの INNER JOIN、値域前提付き COUNT・整数 SUM、DAG 合成の順で行い、各拡張で観測上の決定性の証明を受入条件とする。内在的に非決定的な処理（FLOAT64 集計順、ANY_VALUE、ORDER BY なし LIMIT、RAND、現在時刻）は等価性について UNSUPPORTED とする（N-03）。
```
Lean: `Sql.Query.ExactIn`, `exact_deterministic`, `exact_obs_deterministic`, `sql_preservation_transfer`, `Delta.obsExact_of_conformance`, `preserves_real_of_obsExact`

## 13. 第2次レビュー反映: リリースゲートの入力（RV-11）
```diff
-| REQ-17 | CI判定 | 証明ゲートとリリースゲートを提供し、…（§2 の案） |
+| REQ-17 | CI判定 | 証明ゲートとリリースゲートを提供し、CIはどちらを用いるかを明示指定する（I-05）。未承認・未証明・失効証跡は両ゲートで、未検査の前提はリリースゲートで合格扱いしない。矛盾する証跡がある場合は合格させない（RV-07）。リリースゲートは対象テーブルの信頼済みリリースポリシー（必要な残存検査と承認権者）に従い、残存検査結果と組織承認を、真正性が検証され、発行者の権限が確認され、現在の実装識別子・データ snapshot・実行コンテキストに束縛された attestation としてのみ受け付ける。自己申告の真偽値でリリース条件を満たせない（RV-11） |
```
Lean: `Attestation`, `ReleasePolicy`, `policyOk_iff`, `releaseGate_iff`, `releaseGate_semantic_sound`, `unattested_residual_rejected`, `missing_policy_rejected`

## 14. 第2次レビュー反映: ゲートの完全性（N-05）
```diff
+| REQ-46a | ゲートの完全性 | 参照ゲートは定義された受理条件に対して健全かつ完全であること（条件を満たす要求は必ず合格する） |
```
Lean: `gate_iff`, `releaseGate_iff`, `gate_complete`

## 15. 承認時の確認点（第2次分）
- Q-11: EQUIVALENCE は要件内容不変・命題なし（保存義務のみ）とする案。
- Q-12: DELTA はテーブル共通前提が基準版と同一の場合に限る案。
- REQ-26a・REQ-34b・REQ-46a は新規番号案。番号体系は承認者が決定する。
- 多段パイプライン全体の等価性は、DAG 合成の厳密性（拡張 (6)）が証明されるまで各ノード単位の厳密性に依存する（formal-review N-13）。

## 16. 第3次レビュー反映: 証明対象の決定論的生成と AI の役割（RV-12）
```diff
-| REQ-08 | 命題の証明 | 全許容入力に対する証明を生成しカーネルで再確認 |
+| REQ-08 | 命題の証明 | 証明対象（証明義務）は承認済み要件・承認済み前提・保証種別（事後条件／正常終了／保存）・対象テーブル・実装版（差分では基準版と観測範囲も）から決定論的に生成する。承認済み要件の Lean と SQL から得た Lean は共通のデータモデル（入力: 名前付きの行バッグ、出力: 対象テーブルの行バッグ）とインタフェース（要件定義: 対象表・出力幅・事後条件、前提定義、保存命題: 対象表・観測範囲・観測列）を共有する。証明は生成された証明対象に対してのみカーネルで再確認する |
-| REQ-29 | …（承認対象の命題と前提は、証明探索の前後で同一） |
+| REQ-29 | AIは証明探索のみを担当し、証明対象を決定・変更できない。提出された証明が主張する証明対象は生成された証明対象と完全一致（命題・前提・型・対象テーブル・実装識別子・基準版・観測範囲・保証種別）しなければ ERROR とし、異なる命題や弱い命題へのすり替えを合格させない。不足前提は承認候補として別管理する |
```
Lean: `Goal`, `genGoal`, `genPresGoal`, `Goal.denote`, `ReqLib`, `observeWith`, `proved_goal_generated`, `substitution_error`, `substitution_rejected`, `type_mismatch_rejected`, `rv12_after`

## 17. 第3次レビュー反映: 基準版の識別（RV-13）
```diff
-| REQ-36 | Gitの新旧版取得・形式化 | 両コミット・コンパイル設定・依存閉包を固定、未取得を拒否 |
+| REQ-36 | Gitの新旧版取得・形式化 | 現行版と基準版のそれぞれについて、コミット・公式コンパイル成果物・依存閉包・実行設定・意味論版を識別子として固定し、同じ検査（閉包・実行方式）を行う。基準要件版と基準実装版の対応は信頼済みの登録記録で確認し、対応しない基準版、未取得・未検査の基準版、異なる基準版向けの証明・要件・意味論の流用を拒否する。基準版の不具合を正しいとみなさない |
```
Lean: `VersionIdentity`, `ImplIdentity.baseline`, `Checkers.baselineOf`, `gate_baseline_sound`, `baseline_mismatch_rejected`, `rv13_after`

## 18. 第3次レビュー反映: DAG 全体の厳密性（RV-14）
```diff
-- REQ-34a …（§12 の案: 単一クエリの最小構文）
+- REQ-34a 意味論の過大近似は許容するが、保証範囲を明示する。要件充足の保証は適合条件の下で実環境へ移送する。等価性・保存の保証は、新旧 DAG の全ノードが厳密性最小構文に属し（カタログの列数と各ノードの出力幅で検査）、入力がカタログに適合する場合に、ノード単位の適合と活性から実環境へ移送する（行順序に依存しない観測に限る）。この検査に合格しない差分・等価性検証は合格させない（Q-04, RV-05, N-03, RV-14）。
```
Lean: `Pipeline.exactDag`, `exactDag_det`, `exactDag_run`, `exactDag_obs_det`, `dag_preservation_transfer`, `gate_real_preservation`, `twoStage_equiv`, `inexact_rejected`

## 19. 第3次レビュー反映: 実行方式と保証範囲（RV-15, N-17）
```diff
+- REQ-32a 初期の意味論は、full refresh の table / view ノードの、原子的書き込みによる依存順の逐次実行とする。実装識別子の実行設定が示す意味論版と、適用した意味論版の一致を確認する。増分更新、MERGE、operation、部分書き込み、その他未形式化の実行方式は UNSUPPORTED とし、保証対象外として報告する（RV-15）。
```
Lean: `ExecConfig`, `supportedSemantics`, `versionOk`, `supportedKind`, `gate_version_sound`, `unsupported_kind_rejected`, `unsupported_config_rejected`, `Pipeline.RunDag`

## 20. 第3次レビュー反映: 差分検証の保証範囲（RV-16）
```diff
-| REQ-40 | 未整備資産への差分導入 | 旧業務要件の全面再定義不要、保存と正しさを区別 |
+| REQ-40 | 未整備資産への差分導入 | 旧業務要件の全面再定義不要、保存と正しさを区別。差分検証の合格を既存要件全体の充足として扱わない。既存の各要件について、(a) 基準版での証明、(b) 保存前提が当該要件の前提に含まれること、(c) 当該要件の事後条件が承認済み観測範囲のみに依存すること、の3条件がそろう場合に限り新版での成立を保証し、欠ける条件を「保証できない理由」として報告する（RV-16） |
-| REQ-41 | 独立判定 | 追加要件と保存の結果、前提、反例を別々に報告 |
+| REQ-41 | 独立判定 | 追加要件と保存の結果、前提、反例、既存要件ごとの保証可否と理由を別々に報告 |
```
Lean: `coverageGaps`, `coverage_transfer`, `Delta.preserves_transfer_restrict_partial/total`, `preservation_without_baseline_proof`, `Report.coverage`

## 21. 第3次レビュー反映: snapshot と実行コンテキスト（N-16）
```diff
+- REQ-10a 前提検査の対象 snapshot は、依存閉包が読む全ソーステーブルの版をテーブルごとに識別し、重複を含まない。実行条件に依存する前提（承認済み前提定義で指定）は、検査時の実行コンテキストとリリース対象実行のコンテキストの一致を要求する（N-16）。
```
Lean: `Snapshot`, `snapshotOk_iff`, `ctxDep`, `checkRel`, `incomplete_snapshot_rejected`, `n16_after`

## 22. 承認時の確認点（第3次分）
- Q-11・Q-12: 採用推奨案（第3次レビュー方針）。最終承認時にオーナーが判断。
- N-20: 差分・等価性ではカタログ適合前提を必須の承認済み前提とするか。
- REQ-10a・REQ-32a は新規番号案。番号体系は承認者が決定する。
- 開発順序: 技術レビュー完了後、形式仕様レビュービューワーを先行し、オーナー承認で形式仕様を確定（第3次レビュー指示）。

## 23. F1 反映: 接続漏れの解消に伴う文言案（G-1〜G-5, G-8, G-10, N-20。未承認の提案）
形式仕様側は現行の正式なゲート定義（`formal/Flowtract/Gate.lean`）と `Inheritance.lean`・`TestOmission.lean`・`CheckSql.lean` で形式化した。以下は要件文言の改訂**案**であり、承認済み要件を変更するものではない。採否はオーナーが判断する。F1-RV-02・03 を受けて REQ-14a・40a・27a の案を改めた。
```diff
+- REQ-34b（N-20）差分・等価性モードでは、「入力が新旧両版のコンパイル済みカタログに適合する」ことを含意すると認証された前提が、承認済みの保存前提に含まれていなければ合格させない。この前提はデータ前提として、リリース時に対象 snapshot に対して確認する。
+- REQ-14a（G-1, G-8）証明の証拠には来歴（生成・検査に使った工具の版と要件コミット）を記録する。現行版の証拠と保存証明の来歴は検証対象（現行の工具版と要件コミット）と一致しなければならない。基準版の証拠の来歴は、基準または現行の要件コミットでなければならない（工具版は問わない）。来歴が条件を満たさない証拠を含む依頼は、無視せず拒否する。証明の有効性は来歴によらず、生成したゴールに対する検査のやり直しだけで判定する。来歴が一致しない証拠は再利用しない。
+- REQ-04a（G-2, G-3）承認対象は、形式仕様と、必須命題ごとの自然言語原文のダイジェストの対とする。合格には、要件成果物の履歴上で、人間がその対を承認しており、承認後に編集されていないことを要求する。AI・工具による承認操作は承認として扱わない。
+- REQ-40a（G-10）差分・等価性のリリースで既存要件を「引き継ぎ済み」と報告するのは、リリースゲートが合格し、当該要件に保証の欠落がなく、かつ当該要件固有の承認済み前提を同一 snapshot に対して確認できた場合に限る。それ以外は「引き継ぎ不可」とし、理由（リリースゲートの不合格、保証の欠落、未確認の前提）を報告する。
+- REQ-27a（G-5）既存テストの省略判定は、リリースゲートの合格、テスト登録簿で意味が解決でき検証対象のテーブルのテストであること、当該テスト性質を（その要件の承認済み前提のもとで）含意すると認証された必須の事後条件、および（実行失敗でも落ちるテストの場合）同じ要件の成功義務から導出する。意味を解決できないテストは省略しない。証明ゲートの合格だけでは省略しない。
```
Lean: `conformanceOk`, `missing_conformance_rejected`, `gate_real_preservation`（N-20）、`bindingsOk`, `reusable`, `verdict_ignores_binding`, `rebinding_cannot_forge`, `stale_tools_rejected`, `stale_reqCommit_rejected`, `foreign_baseline_evidence_rejected`（G-1, G-8）、`nlOk`, `approvalOk`, `unapproved_rejected`, `edited_after_approval_rejected`, `gate_accepted`（G-2, G-3）、`inheritStatus`, `inherited_sound`, `inherited_requires_release`, `unconfirmed_not_inherited`（G-10）、`testOmittable`, `testOmittable_sound`, `unresolved_test_not_omittable`（G-5）、`CheckSql.checkers_data_sound`（G-4）。

承認時の確認点:
- 番号（REQ-34b, 14a, 04a, 40a, 27a）は仮のもの。番号体系は承認者が決定する。
- N-20 のカタログ適合の認証（`conformance`）、テスト性質の含意の認証（`impliesTest`）、テスト登録簿、証跡保管庫の完全性（来歴の記録）、承認対象ダイジェストの衝突耐性は外部義務（仮定）であり、証拠の形式は F2 以降で定める。

## 24. F2 反映: 要件の命題化とレビュー表示に伴う文言案（未承認の提案）
形式仕様側は `formal/Flowtract/Authoring.lean`・`ReviewModel.lean` と `Gate.lean` の改訂で形式化した。以下は要件文言の改訂**案**であり、承認済み要件を変更するものではない。採否はオーナーが判断する。§23 の REQ-04a の案は、下の案で置き換える。
```diff
+- REQ-01a 自然言語の要件の原文全体を保持し、連続した条項に分ける。条項の文面を順に連結したものは原文全体と一致しなければならない（F2-RV-01）。要件は条項に分け、各条項を、形式化した項目（必須命題・承認済み前提・定義・保存命題）に対応付けるか、理由を付けて形式化の対象外とする。すべての必須命題と承認済み前提は、いずれかの条項に対応付けられていなければならない。対応付けの無い条項、出所の無い命題・前提を含む要件は合格させない。
+- REQ-01b 要件に付けた例（命題を満たす例、満たさない例、承認済み前提の外にある例）は、その主張を機械的に検査する。検査に合格しない例を含む要件は合格させない。
+- REQ-02a 未決事項と曖昧な点は質問として記録する。質問の起票と回答案の提示は誰でも（AI を含む）できるが、決定と取り下げは人間だけが行える。未決の質問が残る要件は合格させない。
+- REQ-03a レビュー表示は、承認対象（形式仕様と命題化の記録）から機械的に導出した情報と、外部から与えられた説明（逆翻訳、差異の指摘、レビュー所見）を区別して示す。説明は導出した情報を変えない。命題、承認済み前提、出所の条項、例、質問とその状態、保証対象外（形式化の対象外とした条項、成功義務の無い要件）を漏れなく示す。古い内容に対して書かれた説明は、そのことが分かるように示す。
+- REQ-04a（改）承認対象は、形式仕様と命題化の記録（条項、対応、対象外とした条項と理由、例、質問の履歴）の対とする。合格には、要件成果物の履歴上で、人間がその対を承認しており、承認後に編集されていないことを要求する。対のどの部分の変更も承認を失効させる。AI・工具による承認操作は承認として扱わない。
+- REQ-11a 反例は、生成した証明対象と承認済み前提に対して検査器が検証したものだけを、命題・前提とともに示す。
```
Lean: `Authoring.Accepted`, `blockers_eq_nil_iff`, `recordOk_iff`, `uncovered_clause_rejected`, `unsourced_proposition_rejected`, `unsourced_assumption_rejected`（REQ-01a）、`failed_example_rejected`, `gate_examples_sound`, `satisfies_nonvacuous`, `violates_nontrivial`（REQ-01b）、`closed_requires_human`, `open_question_rejected`, `question_without_human_decision_rejected`（REQ-02a）、`Review.viewOf_canonical`, `canonicalOf_inj`, `proposition_shown`, `shown_is_proved`, `mem_notGuaranteed_excluded`, `mem_notGuaranteed_success`, `shown_annotation_current`, `mem_stale`（REQ-03a）、`changed_after_approval_rejected`, `approval_binds_subject`, `Review.shown_is_approved`（REQ-04a）、`Review.refutation_sound`, `refutation_complete`（REQ-11a）。

F2-RV-02・03 を受けた補足（提案）: REQ-03a の「古い内容に対して書かれた説明」は、命題本文・前提・出所の条項と文面・例・質問・成功義務・定義のいずれかが変わった説明を指す。正常終了の保証は、同じ命題本文で前提が含まれる成功義務がある場合に限り、事後条件と同じ範囲の保証として示す。

承認時の確認点:
- 番号は仮のもの。番号体系は承認者が決定する。
- 例を命題ごとに必須とするか（現行案は任意。与えた例は検査に合格しなければならない）。
- 説明（逆翻訳など）の有無を合格条件にしないこと（中核機能を AI に依存させない方針による）。

## 25. F3 反映: 報告と対応範囲に伴う文言案（未承認の提案）
承認済み要件は変更していない。以下は F3 の形式化に対応する文言の提案である。
```diff
+- REQ-16a 検証報告は、ゲートと同じ入力から決定論的に生成する。報告の合否は報告に並ぶ条件から読み取り、ゲートの判定に一致しなければならない。
+- REQ-16b 報告は、必須命題ごとの結論（証明済み・未対応・証拠なし・矛盾・証明なし）と、証拠ごとの判定を区別して示す。
+- REQ-16c 形式証明の結果と、実データに対する前提の検査結果（確認済み・違反・検証不能・検査なし）は、別の欄で示す。
+- REQ-16d 外部から与えられた説明は報告に含めず、対象の報告に束縛して並べて表示する。説明は報告とその合否を変えない。
+- REQ-27a 省略を提案されたテストごとに、省略可否と、省略を妨げる理由を示す。省略できないテスト、未確認の前提、残余検査を残存する検査として示す。
+- REQ-31a 対応範囲外のパイプラインについて、該当するノードと、使用可能な項目が無い呼出し（関数と解決後のシグネチャ）を示す。
+- REQ-31b 要件が宣言する対象テーブルの列は、列数だけでなく各列の型まで、コンパイル済みパイプラインの型付けの結果と一致しなければならない。
+- REQ-33b 対応表は、シグネチャ単位の記録と関数単位の要約からなる。関数単位では、形式意味論の定義範囲、公式シグネチャの網羅性の宣言、公式資料との照合状況、製品実装の成熟度、製品実装の正当性証明の成熟度を区別する。網羅性の宣言が照合されていない関数を、完全対応と表示しない（F3-RV-03 で改訂）。
+- REQ-16e 報告は、形式証明の結果、要件の承認状態、要件と実装の整合性、証拠の来歴の妥当性、実データの前提検査結果、証明ゲートの結果、リリースゲートの結果を独立して示す。承認は「証明済み」の成立条件ではない（F3-RV-01）。
+- REQ-11b 形式モデル上の反例、実環境へ移送可能な反例、実データで観測された違反を区別する。移送の健全性定理が無い反例を、実環境で起きるものとして表示しない。反例には対象テーブルを示すが、依存閉包の表示を原因ノードの特定として扱わない。最小性が保証されない反例を最小反例と表示しない（F3-RV-02 で改訂）。
+- REQ-41a 差分・等価性の報告は、保存の義務の結果、引き継いだ既存要件、引き継げなかった既存要件とその理由（リリースゲートの合否、網羅性の欠落、未確認の固有前提）を別々に示す。
```
Lean: `mkReport`, `mkReport_decision`（16a）、`Conclusion`, `conclusion_proved_iff`（16b）、`CheckStatus`, `checkStatus_confirmed_sound`（16c）、`present_report`（16d）、`omissionBlockers_eq_nil_iff`, `mkReport_tests`（27a）、`closure_unsupported_located`, `mem_unsupportedCalls`（31a）、`column_type_mismatch_rejected`（31b）、`Completeness`, `supportTable_not_implemented`（33b）、`refutation_sound`, `refutation_not_minimal`（11b）、`mkReport_inheritance`, `preservationReport_ok`（41a）。

承認時の確認点:
- 番号は仮のもの。番号体系は承認者が決定する。
- REQ-16 の「JSON と HTML で出す」の直列化は F4・ビューワーの範囲とし、ここでは報告の構造と内容だけを定めた。

## 26. 外部 AI 向け作業インターフェース（オーナー合意済みの製品要件、2026-12-10。`requirements.md` への反映は版改訂時）
設計原則: 人間にとっての使いやすさはビューワーで、AI にとっての使いやすさは CLI で担保する。
```diff
+- REQ-AI-01 Flowtract は AI を内部で呼び出さない。外部 AI が Flowtract を正しく操作するための標準インターフェースを CLI で提供する。
+- REQ-AI-02 CLI は、自然言語要件から Lean 命題への変換、Lean 命題から自然言語への逆翻訳、独立レビュー、証明生成の各指示を提供する。
+- REQ-AI-03 CLI は、要件、形式仕様、命題化記録、説明、証明成果物の雛形とスキーマ、使用可能な Lean 定義・型・GoogleSQL 意味論・対応範囲を提供する。
+- REQ-AI-04 CLI は、機械可読な検査結果とエラー情報を提供し、AI が CLI の操作方法を自律的に取得できる。
+- REQ-AI-05 指示とスキーマは、特定の AI 製品・モデル・API に依存せず、現行の形式仕様とツールバージョンに対応し、決定論的に生成する。
+- REQ-AI-06 逆翻訳用の入力は、自然言語原文を含まない形でも生成できる。外部 AI が実際に原文を見ていないことまでは保証しない。
+- REQ-AI-07 AI の生成物は非信頼入力として検査する。AI に人間の承認や未決事項の決定を代行させない。AI 向けの指示や説明は、正式な命題・証明・判定を変更できない。
+- REQ-AI-08 個別製品向けのスキル（Claude Code など）は、標準 CLI インターフェースの薄い補助層に留める。
```
番号は仮のもの。形式化と実装は F4 の作業項目（`completion-plan.md` §20.5）。
