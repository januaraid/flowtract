# Flowtract 全要件の形式化状況 棚卸しと補完方針（技術レビュー用・未承認）
2026-12-09 / 基準コミット `8529857021d136a6b772866ffc8109318aa09ff3`（形式仕様 v0.6）。
対象: `docs/requirements.md` の REQ-01〜44、`docs/requirements-v0.5-proposal.md` の追加・改訂要件、D01〜D07、RV-01〜16 と採用済み方針。
本書は棚卸しと補完**方針**の報告であり、Lean の補完・要件の変更・ビューワー・Rust 製品本体はまだ実施していない。


> **2026-12-10 追記（Lean を唯一の要件正本とする方針変更）**: オーナー決定により、自然言語原文の保持、原文と条項の連結検査、条項と Lean 命題の対応、原文の網羅性検査、除外条項と未決事項の管理を廃止した（D07 改定、REQ-02 廃止）。本書の REQ-01・02・03、D07、G-2、F2 に関する記述のうち命題化の記録（`Authoring.Formalization`、`Accepted`、`Question` ほか）に関する部分は現行仕様に対応しない。現行の対応は `formal/Flowtract/Traceability.lean` と `docs/completion-plan.md` §24 を参照。
>
> **2026-12-10 追記（責任範囲の見直し）**: オーナー決定により、承認管理（REQ-04 の承認、G-3、G-7 の変更記録の承認）、AI による説明の取り込み、Flowtract 独自の変更記録は廃止した。本書の該当箇所（`Lifecycle`, `Approval`, `Change.approver`, `checkTransition`, `Attestation`, `ReleasePolicy`, `Annotation` に関する記述）は当時の棚卸しの記録であり、現行仕様には存在しない。現行の対応は `formal/Flowtract/Traceability.lean` と `docs/completion-plan.md` §22 を参照。

## 0. 判定基準
定義が存在するだけでは完了と判定しない。各要件を次の5段階で判定した。
| 判定 | 意味 |
|---|---|
| **C 完了** | 現行の対応範囲について、要件の形式化可能な性質が型・命題で表され、主要な性質が証明済み。残りは明示された外部義務・Rust 証明義務・受入試験のみ |
| **P 部分** | 一部の性質は証明済みだが、形式化可能な性質に未形式化・未証明・未接続の部分が残る |
| **D 定義のみ** | 型・定義はあるが、要件の性質を表す命題や証明がない、または他の仕様と接続されていない |
| **U 未形式化（形式化可能）** | 形式化可能な性質があるが、まだ Lean 仕様がない |
| **X 形式化対象外** | 本質的に形式化できない（理由と代替保証手段を明記）。部分的に X の場合は形式化可能部分の判定を併記 |

「対応範囲」と「仕様不足」を区別する。SQL 構文の追加（JOIN、集計など）は**将来の対応範囲拡張**であり、現行の対応範囲で fail-closed（UNSUPPORTED）が証明されていれば仕様不足とはしない。一方、要件が現時点で明示的に求める性質（例: REQ-32 の増分更新の表現）が欠けている場合は仕様不足として扱う。

各要件の記載項目: ①要求と受入条件（要約）②Lean 定義・型・命題 ③証明済み定理 ④証明の適用範囲 ⑤未形式化 ⑥未証明 ⑦外部信頼境界・仮定 ⑧Rust 証明義務 ⑨受入試験 ⑩判定。

## 1. 総括
| 区分 | C | P | D | U | X（部分X含む） |
|---|---|---|---|---|---|
| REQ-01〜44（44件） | 15 | 19 | 1 | 9 | 0（REQ-01・03・19・20・30 は一部が X。形式化可能部分で判定） |
| 改訂案の追加・改訂（22件） | 18 | 2 | 1 | 0 | 0（REQ-34b は将来の対応範囲として判定対象外） |
| D01〜D07 | 3 | 4 | 0 | 0 | 0 |

主な結論:
1. 証明ゲートとリリースゲートを中心とする**検証パイプラインの中核**（判定・証明対象生成・閉包・要件集合・差分・厳密性・リリース）は、現行の対応範囲でおおむね完了している。
2. **未完了の大半は中核の外側**にある。具体的には、要件の起草・命題化・レビュー表示（REQ-01〜03）、CLI・アダプター・作用（REQ-05・19〜21・30）、報告（REQ-16・27・33・41）、外部契約（REQ-34）、増分処理（REQ-32）。
3. 棚卸しの過程で、既存仕様内の**接続漏れ・束縛漏れ**を9件発見した（§2）。いずれも形式化可能で、補完の最優先項目とする。

## 2. 新たに発見した接続漏れ・束縛漏れ
| ID | 内容 | 影響する要件 |
|---|---|---|
| G-1 | 工具版 `ImplIdentity.toolVersions` が `VersionIdentity`・`Goal` に含まれない。工具版を変えても証跡の再利用判定（`reusable`＝ゴール一致）が通る | REQ-14, 15, 42 |
| G-2 | 承認対象 `PropSpec` に自然言語原文のダイジェストがない。D07「自然言語と Lean を正本対として保存」が承認に束縛されていない | D07, REQ-01, 04 |
| G-3 | `Lifecycle`（承認・証跡の状態機械、AI による承認不可）が `Approval`・ゲートと未接続 | REQ-04, 29, D07 |
| G-4 | `Assumption.check_sound/complete`（NOT NULL の検査 SQL の健全性）が、ゲートの `CheckersSound.dataPass/dataFail`（外部義務）と未接続 | REQ-10, D03 |
| G-5 | `TestReplacement`（テスト省略条件）がゲート・報告と未接続 | REQ-27, 信頼境界 |
| G-6 | `Report`・`ObligationReport` は構造体の定義のみで、生成関数も、ゲート判定との一致定理もない | REQ-16, 27, 41, 44 |
| G-7 | 要件リポジトリは単一の遷移のみ。版の連鎖（履歴）と、変更記録の承認（`Change.approver` は文字列のみ）の `Approval` への束縛がない | REQ-43 |
| G-8 | 証跡・報告に要件コミット `reqCommit` が束縛されていない（承認 `Approval` 経由のみ） | REQ-44, 14 |
| G-9 | v0.6 の Gate 改訂で、v0.5 にあった一般拒否定理8件が削除されたまま（`altered_spec_rejected`, `closure_mismatch_rejected`, `missing_graph_rejected`, `exclusion_rejected`, `invalid_preservation_rejected`, `missing_preservation_statement_rejected`, `preservation_assumption_unchecked_rejected`, `stale_rejected`）。条件自体は `gate_iff`・`releaseGate_iff` と回帰例で保たれているが、一般定理としては失われた（`closureOk_iff`・`gate_closure_sound` は `versionOk_iff`・`gate_version_sound` に包含） | REQ-04, 06, 24, 35, 10, 15 |

**2026-12-10 追記:** G-9 の一般拒否定理 8 件は `formal/Flowtract/GateRejections.lean` で現行定義の上に復元した。G-1〜G-5・G-8 は F1（中断中）。

## 3. REQ-01〜44
### REQ-01 要件草案を自然言語から Lean へ変換
**F2 反映（2026-12-10、未承認）:** 命題化記録 `Authoring.Formalization` と受理条件 `Accepted`（網羅性、出所のない命題・前提の禁止、例の検査、未決の質問なし）を形式化し、証明ゲートの条件にした（`recordOk_iff`、`blockers_eq_nil_iff`、`uncovered_clause_rejected` ほか）。量化の機械的な表示は未対応（`completion-plan.md` §16.7 U-16-3）。F2-RV-01 を受け、原文全体を承認対象に含め、条項の連結が原文と一致することを受理条件にした（`Accepted.clause_range`、§17.1）。対応表の判定は U → **P**。意味の一致は X のまま。
① 原文・命題・定義・量化・前提・例が対応付く。② 該当なし（生成後の `PropSpec`・`ReqLib`・`Goal.denote` は変換**後**の受け皿）。③ なし。④ —。⑤ 対応付けの**受理条件**: 原文の各条項に対応する命題・前提・定義があること（網羅性）、正例が命題を満たし反例が命題を満たさないこと（例の整合性。Lean で機械検査できる）、量化と前提の明示、空虚性の検査（承認前提の充足可能性。既存の `satDenote` で表現可能）。⑥ 全部。⑦ 原文の意味と命題の一致そのものは人間の判断（形式化不能）。⑧ 受理条件の判定器（Rust）が Lean 仕様を精緻化すること。⑨ 要件責任者による意味の確認、AI 変換の品質評価。⑩ **U（受理条件）+ X（意味の一致）**。

### REQ-02 曖昧さと不足を提示
**F2 反映（2026-12-10、未承認）:** 質問の状態機械（`Authoring.Question`、`closed_requires_human`）と、未決の質問がある要件を拒否する定理（`open_question_rejected`、`question_without_human_decision_rejected`）を形式化した。対応表の判定は U → **P**（曖昧さの検出の完全性は X）。
① 未決定事項を自動確定せず明記。② なし。③ なし。⑤ 未決定事項の状態管理: 状態（未決・回答済・承認者判断済・取り下げ）、遷移権限（AI は起票のみで解決不可）、**未決事項が残る要件は承認不可**という不変条件、未決事項と原文条項・命題の紐付け。⑦ 何が曖昧かの検出の完全性は形式化不能（AI・人間の判断）。⑧ 状態機械の精緻化。⑨ 検出率の評価。⑩ **U**。

### REQ-03 静的 HTML レビュー
**F2 反映（2026-12-10、未承認）:** 表示モデル `Review.View` を形式化した（`viewOf_canonical`、`canonicalOf_inj`、`proposition_shown`、`shown_is_proved`、`shown_is_approved`、`mem_notGuaranteed_excluded` ほか）。差分モードの保証範囲（`coverageGaps`）の表示は F3、HTML エスケープは F4。対応表の判定は U → **P**。描画は X のまま。
① 原文と命題、適用範囲、反例、依存定義を確認可能。② なし。③ なし。⑤ **レビュー表示モデル**: 正本（承認対象の `SpecIdentity`、`ReqLib`、生成ゴール、前提、反例、未保証理由 `coverageGaps`、対応範囲）から決定論的に導出される表示モデルの定義。網羅性（全命題・全前提・全依存定義・全反例・全未決事項・全未保証理由を含む）と正本対応（表示モデルの各項目が正本の同じダイジェストを指す、表示モデルから正本の識別子を復元できる）。⑥ 全部。⑦ HTML の描画結果・可読性は形式化不能（ブラウザ・人間）。⑧ 表示モデル生成器の精緻化と、HTML 生成でのエスケープ（REQ-30）。⑨ 表示の受入試験。⑩ **U（表示モデル）+ X（描画）**。**次工程のビューワーの仕様そのものであり、最優先**。

### REQ-04 承認と固定
① 承認者・対象・版・依存定義を紐付け、変更で承認失効。② `Approval`, `Approval.ValidFor`, `SpecIdentity`, `Lifecycle.*`。③ `approval_invalid_of_change`, `approvalOk_iff`, `unapproved_rejected`, `Lifecycle.edit_invalidates`, `approved_stable`, `no_acceptance_without_human`。④ 依存定義はダイジェスト経由。⑤ `Lifecycle` とゲートの接続（G-3）、自然言語原文の束縛（G-2）、承認対象の改変を拒否する一般定理の復元（G-9）。⑥ 「依存定義の変更で承認が失効する」こと（ダイジェストが依存定義を覆うことは外部義務）。⑦ 承認者の真正性（Q-08）、ダイジェストの衝突耐性。⑧ 承認判定の精緻化。⑨ 署名方式の試験。⑩ **P**。

### REQ-05 CLI 入力
① フレームワーク、プロジェクト、対象テーブル、承認済み仕様を指定可能。② `Request.target`, `SpecIdentity.mode` のみ。③ なし。⑤ **CLI 入力契約**: 引数から構成への全域関数（必須項目の欠落・矛盾・未知の値は明示的エラー、暗黙の既定値で検証範囲を変えない）、構成とゲート入力（`Request`）の対応、モード・ゲート選択（I-05）の明示。⑦ なし（純粋な仕様）。⑧ 引数解析の精緻化。⑨ CLI の受入試験。⑩ **U**。 **F4（§21.2）**: `Cli` で解析・対象の解決・終了コード・自己記述を定義した（`parse_ok_iff`、`resolveTarget_unique`、`exit_zero_iff`）。状況 P（出力の描画は未定義）。

### REQ-06 コンパイル・依存抽出
① 推移的依存と実行設定を取得、未解決や不一致を検出。② `Dependency.Graph`, `closureIdentity`, `versionOk`, `VersionValid`, `ExecConfig`。③ `checkClosure_closed/acyclic/refs/unique_names`, `versionOk_iff`, `gate_version_sound`、回帰例 `rv09_after`。④ 現行のノード種別（table / view）。⑤ 成果物欠落・閉包不一致を拒否する一般定理（G-9、v0.5 にはあった）。⑥ なし。⑦ 公式 CLI 成果物・設定の読取器の忠実性。⑧ `checkClosure`・`closureIdentity`・`versionOk` の精緻化。⑨ Dataform / dbt の実成果物での照合試験。⑩ **C**（G-9 の一般定理復元は F1 で実施）。

### REQ-07 型と SQL 意味保存
① 対応構文の変換が独立した形式意味論と一致、非対応を拒否。② `Sql.Source/IR/Lowering`, `LoweringSound`, `lowerQ`, `Pipeline.lowerDag`。③ `lowerQ_sound`, `dagLowering_sound`, `badLower_unsound`、拒否例。④ 現行の SQL 断片と DAG 合成。⑤ GoogleSQL Resolved AST から本 AST への対応（`Elab.resolve` の内容）。⑥ なし（現行範囲）。⑦ 解決器の忠実性、BigQuery の適合（`EngineConformance`）。⑧ lowering の精緻化、または変換ごとの検証（`ValidatorSound`）。⑨ BigQuery との差分試験。⑩ **C**（構文の拡張は将来の対応範囲）。

### REQ-08 命題の証明
① 全許容入力に対する証明を生成しカーネルで再確認。② `Goal`, `genGoal`, `Goal.denote`, `CheckersSound.kernel`。③ `proved_semantics`, `proved_goal_generated`, `substitution_error`, `denote_weaken`。④ 生成ゴールの意味論的な受理。⑤ **ゴールから Lean 定理文テキストへの生成器**の仕様と、そのテキストが `Goal.denote` に elaboration されることの対応（N-19）。⑥ 同上。⑦ Lean カーネルの正しさ、elaboration の忠実性。⑧ ゴール生成と定理文生成の精緻化。⑨ 生成文の往復試験。⑩ **P**。

### REQ-09 前提の明示
① 未承認の前提を追加して無条件合格にしない。② `withinApproved`, `classify`, `Observation`。③ `unapproved_assumption_not_proved`, `classify_conditional_iff`, `type_mismatch_rejected`（前提定義の存在）。④ 全範囲。⑤ なし。⑥ なし。⑦ 前提の意味は承認済みライブラリ（`ReqLib.assume`）。⑧ 判定の精緻化。⑨ なし。⑩ **C**。

### REQ-10 前提の検査
① 検査可能な前提を SQL に変換し意味保存を保証、同一入力の確認を要求。② `Assumption.*`, `CheckRecord`, `Snapshot`, `ctxDep`, `ReleaseValid.confirmed`。③ `check_sound`, `check_complete`, `checks_establish`, `snapshotOk_iff`, `incomplete_snapshot_rejected`, `conflicting_check_rejected`, `releaseGate_semantic_sound`。④ NOT NULL のみ。⑤ 検査 SQL 生成器の一般仕様（前提述語→検査クエリ、意味保存定理の一般形）、**G-4**（検査 SQL の健全性から `dataPass` を導く接続）。⑥ 同上。⑦ エンジン適合、snapshot の束縛。⑧ 検査 SQL 生成器の精緻化。⑨ 実データでの検査試験。⑩ **P**（前提種別の拡張 N-04 は将来範囲だが、G-4 は現行の仕様不足）。

### REQ-11 反例
**F2 反映（2026-12-10、未承認）:** 検証済みの反例の表示 `Review.refutations`（`refutation_sound`、`refutation_complete`）を加えた。所在と最小性は未定義（U-16-6）。判定は P のまま。
① 許容入力で要件に反することを検証して提示。② `PostViolation`, `SuccessViolation`, `Observation.counterexample`, `CheckersSound.counterexample`。③ `partialCorrect_iff_no_postViolation`, `totalSuccess_iff_no_successViolation`, `classify_refuted_iff`, `conflict_implies_unsound`。④ 反例の検証まで。⑤ 提示（UC05 の「最小限のデータ例と所在」）。反例が承認前提を満たすことと命題に反することの表示モデル、所在（ノード・行）の対応。最小性の定義は任意。⑥ 同上。⑦ 反例評価器の健全性。⑧ 反例検証の精緻化。⑨ 提示の分かりやすさ。⑩ **P**。

### REQ-12 判定分類
① 判定の区別（改訂案で7分類）。② `Verdict`, `classify`。③ `classify_*_iff`, `contradiction_invalid`, `approved_unwitnessed_not_accepted`, `search_failure_unknown`, `mismatch_or_audit_failure_error`。④ 全範囲。⑤ なし。⑥ なし。⑦ なし。⑧ `classify` の精緻化。⑨ なし。⑩ **C**（7分類は改訂案の承認待ち）。

### REQ-13 証明監査
① 不完全な証明・未許可公理を拒否。② `classify`（監査不合格→ERROR）、`CheckersSound.kernel`（監査通過が条件）。③ `mismatch_or_audit_failure_error`。④ 判定規則。⑤ 許可公理集合の仕様（現在はスクリプト側のみ）。⑦ 監査器（`AxiomAudit.lean` と同等の製品機能）の健全性、カーネル。⑧ 監査の精緻化。⑨ 負対照試験（既存）。⑩ **C**（仕様）。

### REQ-14 証跡
① SQL・DAG・型・設定・仕様・証明・前提検査・工具版を結び付ける。② `VersionIdentity`, `Goal`, `ProofEvidence`, `PreservationEvidence`, `CheckRecord`, `Attestation`。③ `reusable_sound`, `closure_change_blocks_reuse`, `semantics_change_blocks_reuse`。④ ゴールに含まれる項目。⑤ **G-1**（工具版）、**G-8**（要件コミット）、証跡一式の完全性の命題（全項目がゴール・報告に現れること）。⑥ 同上。⑦ ダイジェスト。⑧ 証跡生成の精緻化。⑨ 改ざん試験。⑩ **P**。

### REQ-15 再利用
① 依存が一致した証明のみ再利用、無効化漏れを防ぐ。② `reusable`。③ `reusable_sound`, `closure_change_blocks_reuse`, `semantics_change_blocks_reuse`。④ 保守的な全一致。⑤ **G-1**。⑥ —。⑦ —。⑧ 再利用判定の精緻化。⑨ —。⑩ **P**（G-1 解消で C）。

### REQ-16 検証報告
F3（`completion-plan.md` §19）: 報告の構造 `Report` と生成 `mkReport` を定め、報告の合否がゲートの判定に一致すること（`mkReport_decision`）、結論の区別、前提の検査結果の分離を定理にした。状態は P（JSON・HTML への直列化は F4・ビューワー）。G-6 は解消。

① 命題ごとの結果・根拠・前提・限界・残存テストを JSON と HTML で出す。② `Report`, `ObligationReport`（定義のみ）。③ なし。⑤ **G-6**: 報告生成関数（ゲート入力から決定論的に生成）、報告と判定の一致（報告の判定は `evidenceVerdict` の値、`proofGate` の値は `gate` の値）、限界（`coverageGaps`、対応範囲）・残存テストの完全性。⑥ 全部。⑦ JSON・HTML の直列化の忠実性。⑧ 報告生成の精緻化。⑨ 形式の受入試験。⑩ **D**。

### REQ-17 CI 判定
① 未承認・未証明・未検査・失効証跡を合格扱いしない（改訂案で両ゲート・CI 選択）。② `gate`, `releaseGate`, `ciDecision`。③ `gate_iff`, `releaseGate_iff`, `ciDecision_sound`, 各 `*_rejected`。④ 全範囲。⑦ 検査器の健全性。⑧ `GateSound`・`ReleaseSound` の精緻化。⑩ **C**。

### REQ-18 独立再検証
① AI を呼ばずに証明証跡を再検証可能。② `Checkers`（AI 部品を含まない）。③ なし（構造上の事実のみ）。⑤ **AI 独立性の定理**: ゲート判定は保存済み成果物と信頼済み検査器だけの関数であり、証明探索器（AI を含む）の出力は成果物としてしか入らないこと。証明探索器を任意に置き換えても、同じ成果物に対する判定は変わらないこと。⑦ 検査器の健全性。⑧ 再検証コマンドが AI を呼ばないこと（作用モデル、REQ-19 系）。⑨ ネットワーク遮断下での再検証試験。⑩ **P**。

### REQ-19 非破壊
① 既定でプロジェクト・本番データを変更しない。検査 SQL の実行は明示的操作。② なし。③ なし。⑤ **作用モデル**: 各コマンドが発生させる作用（ファイル読み書き、DB 読み書き、ネットワーク送信、プロセス実行）の型と、方針の述語。既定コマンドは書き込み作用を持たないこと、検査実行コマンドだけが読み取りクエリを発行すること、本番への書き込み作用は存在しないこと、を定理として表す。⑦ OS・クラウド権限による実際の強制（形式化不能）。⑧ 製品の各コマンドが作用モデルどおりにしか作用しないこと（I/O シェルの境界で検査）。⑨ 権限を絞った環境での試験、監査ログの確認。⑩ **U（作用の仕様）+ 外部強制**。 **F4（§21.5）**: `Effects` で作用の分類と許可を定義した（`no_write_without_out`、`no_bigquery_write`、`bigquery_explicit`）。状況 P（強制は外部信頼境界、操作ごとの作用列は未定義）。

### REQ-20 機密保護
① 実データ・SQL・スキーマを外部 AI に無断送信しない。② なし。③ なし。⑤ **情報フロー**: データ分類ラベル（実データ・SQL・スキーマ・公開情報）と送信先（ローカル・承認済み外部 AI・その他）、送信作用は「分類が許可された送信先」かつ「明示の同意トークン」がある場合に限ること。AI 無効時は外部送信作用が存在しないこと。⑦ 実際のネットワーク遮断、AI 提供者の扱い。⑧ 送信作用の型付けと同意トークンの検査。⑨ 通信の監視試験。⑩ **U（流れの仕様）+ 外部強制**。 **F4（§21.5）**: Flowtract 自身は外部通信を一切行わない（`no_network`）。分類ラベルによる情報フローは定義していない（送信経路が無いため）。状況 P。

### REQ-21 拡張
① フレームワーク固有連携と SQL 方言・意味論を分離。② `VersionIdentity.compiledArtifact`、`Checkers.graph/catalog/config/resolve`（暗黙のインタフェース）。③ なし。⑤ **アダプター契約**: Dataform / dbt アダプターが生成する正規化成果物（グラフ・コンパイル済み SQL・カタログ・設定）の型と不変条件。コアの判定はこの正規化成果物にのみ依存すること（同じ成果物なら同じ判定。フレームワーク非依存性の定理）。⑦ アダプターの抽出の忠実性。⑧ アダプター出力の不変条件検査。⑨ 各フレームワークの実成果物試験。⑩ **U**。 **F4（§21.3）**: `Adapter` で抽出結果の検査と共通グラフへの変換を定義した（`normalize_ok_iff`、`gate_framework_independent`）。状況 P（カタログと実行設定の契約は未定義）。

### REQ-22 自己検証
① 正しさに関わる変換・判定・前提検査生成を形式仕様と照合。② `GateSound`, `ReleaseSound`, `LoweringSound`, `ValidatorSound`。③ 参照実装の健全性・完全性（`gate_iff` など）。⑤ Rust 証明義務の**全体一覧**の形式化（現在はゲート・lowering のみ）。ゴール生成・閉包検査・要件遷移・厳密性検査・報告生成・検査 SQL 生成の各精緻化命題。⑦ Aeneas などの変換の忠実性（I-03）。⑧ 本書 §8 の一覧。⑨ 参照実装との差分試験。⑩ **P**。

### REQ-23 実行エラー
① 正常終了時の性質と正常終了自体の保証を区別。② `PartialCorrect`, `TotalSuccess`, `ObligationKind`, `GoalKind`。③ `alwaysFail_*`, `partialCorrect_of_noSuccess`, `goalKind_inj`, `rv12_after`（種別のすり替え拒否）。⑩ **C**。

### REQ-24 必須命題集合
① 空でなく対象 ID に結び付く。② `GateValid.nonempty/target`, `RequirementsValid`。③ `empty_rejected`, `gate_full_complete`, `gate_delta_complete`、回帰例 `rv10_after_full`。⑩ **C**（`exclusion_rejected` は G-9 で復元）。

### REQ-25 前提の充足可能性
② `satDenote`, `SatResult`, `classify`。③ `vacuous_of_unsatisfiable`, `approved_unwitnessed_not_accepted`, `contradiction_invalid`, `proved_semantics`（承認前提の充足可能性）。⑦ 充足可能性検査器の健全性。⑩ **C**。

### REQ-26 依存閉包と実行文脈
② `checkClosure`, `versionOk`, `ExecConfig`。③ `gate_version_sound`, `unsupported_kind_rejected`, `unsupported_config_rejected`。④ table / view。⑤ その他の materialization は UNSUPPORTED（現行範囲で fail-closed 済み）。⑩ **C**。

### REQ-27 別個の報告
F3: テストごとの省略可否と理由（`omissionBlockers_eq_nil_iff`）、残存する検査（`Report.remainingTests`・`openAssumptions`・`policy`）を報告に含めた（§19.4）。

① 形式証明・前提確認・組織ゲートを別個に報告。テスト代替を形式証明済みにしない。② 両ゲート、`Report`、`TestReplacement`。③ ゲート分離の定理群、`replacement_sound_partial/total`。⑤ **G-5・G-6**（テスト代替判定と報告の接続、報告の分離が生成関数で保たれること）。⑩ **P**。

### REQ-28 時間制限
① 任意の時間制限、タイムアウトは UNKNOWN、技術的失敗は ERROR。② `Artifact.timeout/toolFailure`, `classify`。③ `search_failure_unknown`。⑤ 工具実行結果（終了コード・タイムアウト・クラッシュ）から `Artifact` への対応付けの仕様。⑦ 時計・プロセス監視。⑨ タイムアウト試験。⑩ **P**。

### REQ-29 命題・前提の同一性
② `genGoal`, `observeWith`（主張ゴールとの一致）。③ `proved_goal_generated`, `substitution_error`, `substitution_rejected`。⑩ **C**。

### REQ-30 非信頼入力
① 証跡の SQL・Lean・HTML を非信頼入力とし、任意コード実行や外部送信を制限。② `CheckersSound`（証跡を検査器で再検査）、監査（`native_decide` などの拒否）。③ ゲート側の定理群（報告の自己申告を参照しない）。⑤ 作用モデル上で、非信頼入力から「実行」「外部送信」「プロジェクト書き込み」作用への流れがないこと。HTML 生成のエスケープ関数の性質（非信頼文字列から実行可能要素が生じない）。非信頼 Lean の elaboration 時の作用（`#eval`・`IO` など）の禁止規則。⑦ Lean elaborator・ブラウザ・OS の隔離。⑨ ファジング、悪性入力試験。⑩ **U（作用・エスケープ）+ 外部強制**。 **F4（§21.5・21.6）**: 検査プログラムはサンドボックス内のみ（`spawn_sandboxed`）、書き込みは出力ディレクトリの単純な名前のみ、HTML エスケープ（`escape_no_markup`、`unescape_escape`）。状況 P。

### REQ-31 対応可否の判定
F3: 分類の全域性と厳密性（`lowerQ_isSome_iff`）、ノード単位・シグネチャ単位の報告（`closure_unsupported_located`）、要件の列型の照合（`column_type_mismatch_rejected`）を加えた（§19.5）。外部依存は F5・G8。

① 構文・型・関数・実行方式・設定・外部依存の組合せで判定し、全入力に成功・明示的非対応・エラーを返す。② `lowerQ`（部分関数）、`exactDag`, `versionOk`, `supportedKind`。③ `lowerQ_sound`、各拒否定理。⑤ **全入力に対する分類関数**（成果物全体→「対応／非対応（理由付き）／エラー」）の全域性と健全性（対応と判定したものは lowering・実行方式・厳密性検査に合格する）。⑩ **P**。
**G0 での進展（2026-12-10、G0-RV-01 対応後）:** 関数の対応可否は、解決済みシグネチャに対するレジストリのエントリで決まる（`Registry.entry`、`lowerE_supported`、`unknown_function_rejected`、`uncovered_signature_rejected`）。型は `Expr.typeOf` が検査する。依存閉包全体の分類 `closureStatus`（対応／解決不能／変換不能／型不整合）を定義し、対応していることを全モードのゲート条件にした（`supportOk_iff`、`unsupported_closure_rejected`）。未対応の判定は UNSUPPORTED（`requirementVerdict_unsupported`）。実行方式・設定・外部依存を含む成果物全体の分類は未対応のまま。

### REQ-32 状態遷移意味論
① 全量再計算と増分更新を表現する。非決定性は許容結果の関係として表現する。② `Semantics`, `RunDag`, `dagSem`。③ 非決定性の各定理、`exactDag_*`。④ full refresh。⑤ **増分更新の状態遷移意味論**（前回の目標状態を入力に含む遷移関係、MERGE・append・パーティション置換の抽象意味）。現行は UNSUPPORTED として fail-closed だが、要件が表現を明示的に求めているため仕様不足と判定する。⑩ **P**。

### REQ-33 対応表
F3: 関数単位の表 `functionTable` と、網羅性の宣言のレビュー状況 `Completeness` を加えた。F3-RV-03 を受け、照合されていない宣言では関数を `full` と表示しないようにした（`unreviewed_not_full`、§20.3）。導出される記録は実装済みと表示されない（`supportTable_not_implemented`、§19.5・§19.7）。

① 各版に実装済み・検証済み意味論の対応表を提供し、未対応を製品全体の対象外と混同しない。② `supportedSemantics` のみ。⑤ **対応範囲報告の正当性**: 対応表を仕様（`lowerQ`・`exactB`・`supportedKind`・前提種別）から導出し、「対応と表示 ⇔ 検証器が受理する構文・方式」であること、非対応は理由と「製品の対象範囲内だが未対応」の区別を伴うこと。⑨ 表の内容確認。⑩ **U**。
**G0 での進展（2026-12-10）:** 関数については、レジストリから導出する**シグネチャ単位**の対応表 `Registry.supportTable` を定義した（`supportTable_complete`: 全エントリの全シグネチャを含む。`FnSpec.level_full_iff`: 関数全体を完全対応と表示できるのは、公式シグネチャをすべて登録した宣言があり全シグネチャが full のときだけ。`not_shown_without_proof`: Lean 証明の裏付けがない項目を対応済みと表示しない）。構文・実行方式・前提種別を含む対応表全体と報告は F3 に残る。状態は U から P。

### REQ-34 外部契約
① 外部処理の契約を使う証明は契約を明示し、根拠のない仮定で無条件合格にしない。② `FnSem`（不透明関数の意味はパラメータ、lowering で拒否）。③ `lowerQ_sound`（全 `FnSem` について成立）。⑤ **外部契約の承認と保証の対応**: UDF・外部表・外部処理の契約を承認済み前提と同格の承認対象として表し（契約の述語が `FnSem` を制約）、契約を使った証明は契約が承認済みでない限り CONDITIONAL、承認済み契約を満たす任意の実装について保証が移送されることを定理にする。契約の実環境での成立は外部義務として報告すること。⑦ 外部処理が契約を満たすこと。⑨ 契約の試験。⑩ **P**（不透明関数の fail-closed は完了、契約機構は未）。
**G0 での変更（2026-12-10）:** 不透明関数の意味のパラメータ `FnSem` は関数レジストリ `Registry` に置き換えた。使用可能なエントリ（対応状況 full）を持たない呼出しは形式的な意味を持たず、変換が拒否し（`lowerE_supported`）、ゲートが全モードで拒否する（`unsupported_call_rejected`）。契約エントリ（`SemanticsKind.contract`）は型として用意したが、契約に基づく証明は未対応（G5）。

### REQ-35 3検証方式
③ `preservationOk_iff`, `modeReqOk_iff`, `gate_semantic_sound`, `gate_real_preservation`。⑤ Q-11・Q-12 は Lean に実装済みだが要件としては未承認。⑩ **C**（承認待ち）。

### REQ-36 新旧版の取得・形式化
③ `gate_baseline_sound`, `baseline_mismatch_rejected`, `missing_baseline_rejected`。⑦ Git 取得、登録簿の忠実性。⑩ **C**。

### REQ-37 差分命題の入力
③ `changed_in_delta`, `delta_in_new`, `gate_delta_complete`。⑩ **C**。

### REQ-38 既存挙動の保存
① 承認済み観測範囲で新旧出力の一致。重複・NULL・型・失敗・**副作用**等を範囲に応じて扱う。② `Preserves`, `presObs`, `Observed`（失敗・発散も観測）。③ `preserves_transfer_*`, `preserves_real_of_*`, `gate_real_preservation`, `twoStage_equiv`。④ 目標テーブルの観測。⑤ **副作用**（目標テーブル以外に書き込まれるテーブルの観測）。現在の観測は目標テーブルのみ。⑩ **P**。

### REQ-39 意図的変更の許容範囲
① 承認済み観測射影・除外理由・版を固定、無断除外不可。② `observationScope`, `PresDef.columns`, `presDefOk`。③ `intentional_change_preserved/_not_full`, `rv12_pres_statement`。⑤ **除外理由**の承認対象化（射影から外した列と理由の対応）。⑩ **P**。

### REQ-40 未整備資産への差分導入
③ `coverageGaps`, `coverage_transfer`, `delta_not_full`, `preservation_without_baseline_proof`。⑩ **C**。

### REQ-41 独立判定
F3: 保存の義務、引き継ぎ、前提の検査、反例を報告の別々の欄にした（`preservationReport_ok`、`mkReport_inheritance`、§19.4）。状態は P。

① 追加要件と保存の結果・前提・反例を別々に報告。② `Report`（定義のみ）。⑤ **G-6**。⑩ **D→P**（判定は分離済み、報告が未）。表では P に計上。

### REQ-42 安全な差分再利用（推奨）
⑤ **G-1**。関連依存だけによる細粒度の再利用は未（保守的な全一致のみ）。⑩ **P**。

### REQ-43 要件の永続管理
③ `checkTransition_iff`, `removal_requires_retire`, `foreign_record_rejected`, `ineffective_record_rejected`。⑤ **G-7**（版の連鎖、変更記録の承認の束縛）。⑩ **P**。

### REQ-44 要件配置の独立
① 任意のローカルパス、実装・要件の両コミットと内容を証跡に固定。② `reqRevision`, `VersionIdentity.revision`, `reqStore`（F4 で改名。Git を前提としない識別子）。⑤ **G-8**。任意パスの受付は CLI（REQ-05）。⑩ **P**。

## 4. 改訂案の追加・改訂要件
| 要件 | 主な Lean | 判定 | 残り |
|---|---|---|---|
| 保証分類の改訂（§1） | `classify` 系 | C | — |
| REQ-08 改訂（§16） | `genGoal`, `Goal.denote` | P | 定理文生成器（N-19） |
| REQ-10a（§21） | `Snapshot`, `ctxDep`, `snapshotOk_iff` | C | — |
| REQ-12 改訂 | `Verdict`（7分類） | C | — |
| REQ-17 改訂（§2・§13） | 両ゲート、attestation | C | — |
| REQ-24 改訂（§3・§11） | `RequirementsValid` | C | — |
| REQ-25 改訂 | `approved_unwitnessed_not_accepted` | C | — |
| REQ-26 改訂（§3・§10） | `gate_version_sound` | C | — |
| REQ-26a（§10） | `pipelineNodes`, `versionSem` | C | 解決器の忠実性は外部 |
| REQ-29 改訂（§16） | `substitution_rejected` | C | — |
| REQ-32a（§19） | `versionOk`, `ExecConfig` | C | — |
| REQ-33a（§4） | `lowerQ`（OrderFree） | C | — |
| REQ-34a（§18） | `exactDag`, `gate_real_preservation` | C | カタログ適合前提（N-20）の要件判断 |
| REQ-34b（§12） | 拡張方針 | — | **将来の対応範囲**（仕様不足ではない） |
| REQ-35 改訂（§9） | `preservationOk_iff` | C | — |
| REQ-36 改訂（§17） | `VersionIdentity`, `baselineOf` | C | — |
| REQ-40 改訂（§20） | `coverage_transfer` | C | — |
| REQ-41 改訂（§20） | `Report.coverage` | D | G-6 |
| REQ-43 改訂（§11） | `checkTransition_iff` | P | G-7 |
| REQ-45（§6） | `ProvedNoConflict`, `conflicting_evidence_rejected`, `conflicting_check_rejected`, `conflict_implies_unsound` | C | — |
| REQ-46（§6） | `CheckersSound`, `gate_semantic_sound` | C | — |
| REQ-46a（§14） | `gate_iff`, `releaseGate_iff` | C | — |
| Q-11・Q-12（§11） | `modeReqOk` | 実装済み・**未承認** | オーナーの最終判断 |

## 5. D01〜D07
| ID | 方針 | Lean | 判定 | 残り |
|---|---|---|---|---|
| D01 | 対象範囲を事前に限定せず、未対応は明示し、近似で合格させない | `lowerQ`・`exactDag`・`versionOk` の fail-closed、拒否定理 | P | 「全入力に明示的分類を返す」分類関数と対応表（REQ-31・33）。事前の非除外は方針（形式化対象外） |
| D02 | 複数命題を独立判定し、必須命題すべての成立をゲート条件に | `ProvedNoConflict`, `GateValid.obligations` | C | — |
| D03 | 前提候補は自動提示・追加は承認必須、検査 SQL を assertion/test としても出力、検査実行は明示コマンド | `withinApproved`（承認外→CONDITIONAL）、`Assumption.checkQuery` | P | assertion/test 出力の正当性（生成された assertion＝検査クエリ）、明示コマンドの作用（REQ-19）、G-4 |
| D04 | 実行成功と事後条件を別に明示 | `ObligationKind`, `GoalKind` | C | — |
| D05 | AI 接続は交換・無効化可能、検証と再確認は AI なしで実行可能 | `Checkers`（AI なし） | P | AI 独立性の定理（REQ-18）、AI 無効時に外部送信作用がないこと（REQ-20） |
| D06 | 証明ゲートと組織のリリース可否を区別 | 両ゲート、`ReleasePolicy`, attestation | C | — |
| D07 | 自然言語と Lean を正本対として保存、判定は承認済み Lean、任意の Lean 実行コードを信頼しない | `Goal.denote`（承認済みライブラリ）、監査 | P | **G-2**（自然言語の束縛）、非信頼 Lean の elaboration 時作用の禁止規則（REQ-30） |

## 6. RV-01〜16
一般定理で機械検証済み（2026-12-10 の方針見直しで、例による回帰 `Regression.RV/RV2/RV3` は廃止し、一般定理に一本化した。現行の対応は `formal/Flowtract/Traceability.lean` の `findings` と `completion-plan.md` §9.3）。要件側の対応は §3・§4 のとおり。
| ID | 一般定理 | 判定 |
|---|---|---|
| RV-01 | `missing_baseline_rejected`, `missing_preservation_rejected`, `preservationOk_iff` | C |
| RV-02 | `proved_semantics`, `gate_semantic_sound`, `c₀_sound`（非空虚性） | C |
| RV-03 | `approved_unwitnessed_not_accepted`, `contradiction_invalid` | C |
| RV-04 | `removal_requires_retire`, `foreign_record_rejected`, `ineffective_record_rejected` | C（G-7 は別件） |
| RV-05 | `overapprox_equiv_not_real`, `preserves_real_of_obsExact`, `inexact_rejected` | C |
| RV-06 | `checkClosure_acyclic/refs/unique_names`, `duplicate_keys_rejected` | C |
| RV-07 | `conflicting_evidence_rejected`, `conflicting_check_rejected`, `conflict_implies_unsound` | C |
| RV-08 | `pres_proved_semantics`, `preservationOk_iff` | C |
| RV-09 | `gate_version_sound`, `versionOk_iff` | C |
| RV-10 | `gate_full_complete`, `gate_delta_complete`, `changed_in_delta` | C |
| RV-11 | `releaseGate_semantic_sound`, `unattested_residual_rejected`, `missing_policy_rejected` | C |
| RV-12 | `proved_goal_generated`, `substitution_rejected`, `type_mismatch_rejected` | C（N-19 は REQ-08 側） |
| RV-13 | `gate_baseline_sound`, `baseline_mismatch_rejected` | C |
| RV-14 | `exactDag_det`, `exactDag_run`, `dag_preservation_transfer`, `gate_real_preservation`, `twoStage_equiv` | C |
| RV-15 | `unsupported_kind_rejected`, `unsupported_config_rejected` | C |
| RV-16 | `coverage_transfer`, `coverageGaps` | C（報告への組み込みは G-6） |

## 7. 採用済み方針
| 方針 | 判定 | 備考 |
|---|---|---|
| I-01, Q-01, Q-02, Q-03, Q-05, Q-06, Q-07, Q-10, I-02, I-04, I-05 | C | 判定・ゲートに反映、定理あり |
| Q-04 | C | RV-05・RV-14 で拡張 |
| Q-08, N-15 | X（設計） | 必要な保証は外部義務として明記 |
| Q-09 | 手続（形式化対象外） | 最終承認の時期 |
| Q-11, Q-12 | 実装済み・未承認 | 最終承認時に判断 |
| I-03 | 設計 | Aeneas の適用性検証 |
| N-16, N-17 | C | RV-15・N-16 対応 |
| 開発順序（ビューワー先行） | 手続 | REQ-03 の表示モデル形式化がビューワーの仕様の前提になる |

## 8. Rust 実装に課す証明義務（現時点の一覧）
各義務は「Rust の関数が Lean の参照定義と同じ値を返す（精緻化）」または「Lean の受理条件に対して健全」の形。Aeneas による変換証明、または参照実装との差分試験で満たす（I-03 で決定）。
| 義務 | Lean の参照 | 状態 |
|---|---|---|
| 証明ゲート・リリースゲート | `gate`, `releaseGate`（`GateSound`, `ReleaseSound`） | 定義済み |
| 判定・観測 | `classify`, `observeWith`, `satResult` | 定義済み |
| 証明対象の生成 | `genGoal`, `genPresGoal` | 定義済み |
| 定理文の生成 | 未定義（N-19） | **補完要** |
| 閉包・実行方式 | `checkClosure`, `closureIdentity`, `versionOk` | 定義済み |
| 要件集合・遷移 | `requirementsOk`, `checkTransition`, `deltaEntries` | 定義済み |
| SQL lowering | `lowerQ`, `lowerDag`（`LoweringSound`/`ValidatorSound`） | 定義済み |
| 厳密性検査 | `exactDag`, `exactOk` | 定義済み |
| 検査 SQL 生成 | `Assumption.checkQuery`（NOT NULL のみ） | 一般化要（REQ-10） |
| 対応可否の分類 | 未定義（REQ-31・33） | **補完要** |
| 報告生成 | 未定義（G-6） | **補完要** |
| CLI 引数解析・アダプター出力・作用 | 未定義（REQ-05・19〜21・30） | **補完要** |
| 承認・未決事項の状態機械 | `Lifecycle`（一部）、未決事項は未定義 | **補完要** |

## 9. 補完方針（技術レビュー対象）
> 注記（2026-12-09）: 本節の補完計画は、GoogleSQL の棚卸しと統合して `docs/completion-plan.md` に移した。以下は棚卸し時点の原案として残す。統合計画では F0（性質維持の検査と Rust 義務カタログ）を新設し、Rust 義務を各段階で同時に定義する。

### 9.1 原則
- 形式化可能な性質は Lean の型・命題で仕様化し、性質が定義から自明でない限り定理を証明する。
- 各補完項目に、Regression モジュールで**正例（合格）と負例（拒否）**を付ける。既存の監査水準（禁止トークン、公理監査、負対照、leanchecker、nanoda、回帰）を維持する。
- 外部へ委ねる部分は `TrustBoundary` に外部義務として追加し、代替保証手段（受入試験・運用統制）を本書に記す。
- 要件の文言は変更しない。新たに必要になる要件文言は改訂案の差分として提示する。

### 9.2 段階と内容（優先順）
| 段階 | 対象 | 新規モジュール案 | 主な定義・定理案 |
|---|---|---|---|
| F1 接続漏れの解消 | G-1〜G-5, G-8, G-9 | 既存モジュールの改訂 | `VersionIdentity` に工具版、`PropSpec` に自然言語原文のダイジェスト、`Lifecycle` 受理状態と `Approval` の対応定理、`Assumption.check_sound` と `CheckersSound.dataPass` の接続（エンジン適合と snapshot 束縛からの導出定理）、テスト省略判定 `replaceable` のゲート入力からの導出、G-9 の一般拒否定理8件の復元 |
| F2 要件起草とレビュー表示 | REQ-01, 02, 03, D07, REQ-11（提示） | `Authoring`, `ReviewModel` | 命題化記録（条項→命題・前提・定義・例）、受理条件 `FormalizationAccepted`（網羅、正例は命題を満たし反例は満たさないことを Lean で検査、空虚でない）、未決事項の状態機械（AI は解決不可、未決が残れば承認不可）、表示モデル `viewOf : 正本 → View`（網羅性・正本対応・識別子の復元）。**ビューワーの仕様となる** |
| F3 報告と対応範囲 | REQ-16, 27, 33, 41, 44, 31, D01 | `ReportSpec`, `Support` | 報告生成 `mkReport` とゲート値・判定値・`coverageGaps`・対応範囲との一致定理、分類関数 `classifySupport`（全域、対応⇒受理、非対応は理由付き）、対応表の導出 |
| F4 インタフェースと作用 | REQ-05, 18, 19, 20, 21, 30, D03, D05 | `Cli`, `Adapter`, `Effects` | CLI 契約（全域解析、暗黙の既定値なし）、アダプター契約（正規化成果物の不変条件、判定のフレームワーク非依存性）、作用モデル（既定コマンドの非破壊、情報フローの許可規則、非信頼入力から実行・送信への流れがないこと、HTML エスケープの性質、AI 独立性: 判定は証明探索器の置き換えで不変） |
| F5 意味論の不足 | REQ-32（増分）, 38（副作用）, 34（外部契約）, 39（除外理由）, 43（G-7）, 28 | `Incremental`, `Contract` ほか | 前状態を入力に含む遷移意味論と full refresh との関係（増分は引き続き UNSUPPORTED のまま意味だけを定義し、ゲート解除は別判断）、書き込まれる全テーブルの観測、外部契約の承認と契約下の保証移送、射影の除外理由の承認、要件版の連鎖、工具結果から `Artifact` への対応 |
| F6 Rust 義務の一覧化 | REQ-22 | `Obligations` | §8 の各義務を Lean の命題（精緻化の形）として列挙し、定理文生成器（N-19）を含める |

### 9.3 形式化しない部分と代替保証
| 対象 | 理由 | 代替保証 |
|---|---|---|
| 自然言語と命題の意味の一致（REQ-01, D07） | 自然言語の意味は形式的でない | 要件責任者の承認、正例・反例の確認、ビューワーでの対応表示 |
| 曖昧さの検出の完全性（REQ-02） | 何が曖昧かは判断事項 | AI・人間のレビュー、検出率の評価 |
| HTML の描画・可読性（REQ-03） | ブラウザと人間の知覚 | 受入試験、アクセシビリティ確認 |
| OS・クラウド権限による作用の強制（REQ-19, 20, 30） | 実行環境の性質 | 最小権限の実行環境、ネットワーク遮断試験、監査ログ |
| 承認者・発行者の真正性、ダイジェストの衝突耐性（Q-08, N-15） | 暗号・運用の性質 | 署名方式の設計とその試験 |
| BigQuery・Dataform・dbt の挙動（`EngineConformance`、成果物の忠実性） | 外部システム | 差分試験、成果物の照合試験 |
| Lean カーネルと elaboration | 信頼の基点 | 独立カーネル（leanchecker、nanoda）、監査 |
| 性能・時間制限の実効性（REQ-28 の時計） | 実行時の性質 | 負荷試験 |

### 9.4 見込みと順序
F1 → F2 → F3 → F4 → F5 → F6 の順を推奨する。F2 はビューワーの仕様を兼ねるため、ビューワー開発の前提になる。F5 の増分意味論と外部契約は規模が大きく、ゲートの対応範囲を広げるかどうかは別判断とする（意味の定義と fail-closed の維持のみを先行）。

## 10. レビューで判断いただきたい点
1. 判定基準（§0）と各判定の妥当性。特に D 判定の REQ-16 と、U 判定の REQ-01/02/03/05/19/20/21/30/33。
2. 接続漏れ G-1〜G-9 の扱い（F1 として最優先で解消してよいか）。
3. 補完の段階と順序（§9.2）。特に F2（要件起草・レビュー表示モデル）をビューワー開発の前提とすること。
4. 形式化しない部分と代替保証（§9.3）の線引き。
5. REQ-32 の増分更新を「要件が明示的に求める仕様不足」と判定し、意味の定義を先行する方針。
