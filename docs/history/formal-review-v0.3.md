# Flowtract 形式仕様レビュー v0.3（独立レビュー待ち・未承認）
2026-12-09 / 対象: requirements.md v0.4、D01–D07承認済み。個別要件・本形式仕様は未承認。

## 0. 意思決定記録と承認状況
| 日付 | 事項 | 決定者 | 内容 |
|---|---|---|---|
| 2026-12-09 | I-01 | オーナー | 形式証明の成立と実データにおける前提条件の充足を独立した判定軸として管理する。承認済み前提の下で全許容入力について命題が成立すれば PROVED。前提条件検査は別途リリースゲートの条件とする。CONDITIONAL の定義もこれに合わせて再整理する。 |

- I-01 以外の判断事項（Q-01〜Q-10、I-02〜I-05）と形式仕様全体は、**独立レビュー完了まで承認保留**。
- I-01 に伴う CONDITIONAL の再定義（§6 Q-10）は本稿の提案であり、承認されていない。
- requirements.md の文言は変更していない。I-01 の反映文案は独立レビュー後に提出する。
本稿は docs/first-task.md の成果報告。Rust製品本体は未着手（形式仕様レビューゲートで停止）。

## 1. 要約
- 開発環境: elan 4.5.0、Lean 4.36.0（Aeneas main の `backends/lean/lean-toolchain` と同一版に固定）、Lake 5.0.0、Rust 1.99.1（`rust-toolchain.toml` で固定、製品コードなし）。ローカルGitを初期化。
- 歴史的草案 `formal/draft/PipelineSpec.lean` は**無変更のまま**コンパイルし exit 0・診断なし（README の「未コンパイル」は本作業時点で解消。README自体は変更していない）。
- 新規 Lake プロジェクト `formal/`（ライブラリ `Flowtract`、17モジュール・約2,550行、名前付き定理103件＋具体例）。Mathlib等の外部依存なし。
- I-01 決定に従い、判定（`classify`）からデータ検査入力を除き、証明ゲートとリリースゲートを分離した（v0.2 からの変更点は §3a）。
- 中核の定理はすべて機械検査済み: SQL断片の lowering 意味保存（NULL・三値論理・bag・INT64 overflow・評価順序の非決定性を含む）、前提検査クエリの健全性/完全性、依存閉包検査の健全性、ゲートの健全性/完全性、証跡再利用の無効化、判定分類、承認状態機械、差分/等価性の保存と性質移送、テスト置換条件、信頼境界を仮定とした end-to-end 定理。
- 監査: `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`等の禁止トークンなし。全1,296宣言の依存公理は {propext, Classical.choice, Quot.sound} の部分集合（違反0）。負対照で `sorryAx`・`native_decide`・独自公理の検出を確認。`leanchecker --fresh`（カーネル再生）exit 0、独立実装の型検査器 nanoda 0.4.17 で 61,580 宣言を検査しエラー0。
- 承認済み方針（D01–D07）は変更していない。解釈が必要な点・矛盾候補は §6 に列挙し、Lean側では「提案」として明記した。

## 2. 環境と再現手順
| 項目 | 値 | 根拠・備考 |
|---|---|---|
| elan | 4.5.0 (36ddaff58 2026-11-30) | 公式 `https://elan.lean-lang.org/elan-init.ps1`（内容確認後に実行、`-NoPrompt $true -DefaultToolchain none`）。ユーザーPATHに `~/.elan/bin` が追加される |
| Lean | 4.36.0 (611c117bf) | `formal/lean-toolchain`。Aeneas main が同版を固定していることを確認（2026-12-09取得） |
| Lake | 5.0.0-src+611c117 | toolchain同梱 |
| 独立検査器 | leanchecker, nanoda_bin 0.4.17, lean4export 3.1.0 | toolchain同梱。lean4lean は olean ヘッダ非互換で実行不可（§7） |
| Rust | 1.99.1 (58cf8f9c3) | 既存インストール。`rust-toolchain.toml` の固定により rustup が同版の名前付きtoolchainを自動追加 |
| Charon/Aeneas | 未導入 | Charon は `nightly-2026-11-25`、Aeneas は Lean 4.36.0 を要求。Windows上のOCamlビルドを含むため本フェーズでは評価のみ（§8） |

再現コマンド（リポジトリ直下、Git Bash）:
```
bash formal/scripts/check.sh            # 禁止トークン走査→lake build→公理監査→leanchecker→nanoda
lean formal/draft/PipelineSpec.lean     # 歴史的草案（無変更）
```
`check.sh` は全段で非0終了を失敗とする。`lakefile.toml` は `warningAsError = true`, `autoImplicit = false`（`sorry` 警告もビルド失敗になる）。

## 3. 歴史的草案からの変更（草案は formal/draft に保存、無変更）
| 草案 | 新仕様 | 理由・意味の変化 |
|---|---|---|
| `Outcome`, `Contract`, `PartialCorrect`, `TotalSuccess`, `Correct`, `Satisfiable` | `Flowtract.Core.Outcome` 同名 | 意味同一。宇宙多相を `Type` に限定。`requireTermination` を `requireSuccess` に改名（TotalSuccess要求の意、D04の用語に合わせた）。弱化なし |
| `Counterexample` | `PostViolation` ＋新規 `SuccessViolation` | v0.1レビューの「失敗・発散による反証は別途」に対応。両者と各正当性の同値を証明 |
| `LoweringSound` | 同定義（`Semantics`略記）＋ `ValidatorSound` | 具体的な断片で証明済み（`Sql.lowerQ_sound`） |
| `CheckSound`（抽象） | `Assumption.check_sound`/`check_complete` | 抽象命題を、生成SQLを原文意味論で解釈する具体定理に置換 |
| `Obligation`（Prop フィールド）、`GateValid`、`GateSound` | `Gate.Request`/`ProofEvidence`/`CheckRecord`、`classify`、`GateValid`、`GateSound` | 非信頼報告のフラグを証拠にしない方針を、信頼済み再検査器の結果＋承認済み Spec からの必須集合導出として具体化。`GateSound` の形は不変 |
| `Identity`（文字列5項目） | `SpecIdentity`/`ImplIdentity`/`Approval` | 承認対象（要件側）と証拠対象（実装・依存閉包・設定・意味論版・工具版）を分離 |
| `ReuseSound` | `reusable` と `reusable_sound` 他 | 全成分一致の保守的基準を維持し、閉包・意味論版変更で再利用不可を証明 |
| `TestReplacementSound` | `ImpliesTest`, `replacement_sound_partial/total` | 「同一実行の前提成立」を定理の仮定として明示 |
| `import Lean` | 削除 | 仕様本体は Lean メタプログラミングに依存しない（監査スクリプトのみ使用） |

## 3a. v0.2 → v0.3 の変更（I-01 決定の反映）
| 箇所 | v0.2 | v0.3 |
|---|---|---|
| PROVED | 証明＋充足可能性証拠＋**同一snapshotでの全前提確認** | 承認済み文に対するカーネル検査済み証明で、使用前提がすべて承認済み前提に含まれ、充足可能性が証明されている。データ・snapshotに依存しない |
| CONDITIONAL | 上記のうち前提確認が未了 | 証明は成立しているが、承認外の前提（承認候補）に依存する、または使用前提の充足可能性が未証明（提案 Q-10） |
| `classify` | 引数に前提確認結果 `confirmed` | 引数は承認済み文・承認済み前提集合・充足可能性状態のみ。`Attempt.proof` が使用前提 `used` を持つ |
| ゲート | 単一ゲートが前提確認を要求 | 証明ゲート `gate`/`GateValid`（snapshot・検査結果を読まない）とリリースゲート `releaseGate`/`ReleaseValid`（証明ゲート ∧ 同一snapshotの前提確認 ∧ 残存検査 ∧ 組織ポリシー）に分離。両者とも健全かつ完全 |
| 削除 | `unconfirmed_not_proved`, `unconfirmed_rejected`, `ReleaseInputs`, `ReleaseReady`, `proofGate_not_release` | `unconfirmed_release_rejected`, `release_requires_proof_gate`, `otherSnapshot_proof_pass_release_fail` 等に置換 |
| 追加 | — | `Core.Outcome.correct_of_stronger_assumptions`（承認済み前提の部分集合で証明できれば承認済み前提で成立。使用前提⊆承認前提をPROVEDとする根拠）、`Core.Examples.zeroBug_*`（承認外前提を足すと成立し、承認前提では不成立の例。CONDITIONAL の根拠）、`classify_conditional_iff`, `unapproved_assumption_not_proved`, `unwitnessed_not_proved`, `unwitnessed_rejected`, `releaseGate_iff`, `releaseGate_sound` |
| `TrustBoundary.endToEnd_sql` | — | 記述のみ変更: リリースゲート条件（同一snapshotの前提確認）の意味論上の根拠として位置付け |

## 4. 形式仕様の構成
| モジュール | 内容 | 主な検査済み定理 |
|---|---|---|
| Core.Outcome / Core.Examples | 結果・契約・部分/全正当性・充足可能性・反例 | `partialCorrect_iff_no_postViolation`, `totalSuccess_iff_no_successViolation`, `vacuous_of_unsatisfiable`, 常時失敗・非決定的不正結果・矛盾前提の例 |
| Sql.Value / Source / IR / Lowering | nullable INT64・三値論理・bag。原文(AST)意味論とIR意味論を別型・別評価器で独立定義 | `lowerQ_sound`（任意の不透明関数解釈について） |
| Sql.Examples | 具体例 | `x = NULL`/`NOT(x = NULL)`は0行、重複保持、順序非観測、overflowは失敗、`FALSE AND err` は成功/失敗の両方許容、非対応関数は lowering 拒否、`IS NULL→= NULL` 変換の非健全性 `badLower_unsound` |
| Assumption | NOT NULL 前提と生成検査クエリ | `check_sound`, `check_complete`, `checks_establish` |
| Dependency | 依存閉包・参照整合・外部ソース境界 | `checkClosure_sound`（到達可能ノードは閉包内か宣言済みソース）＋欠落・隠れ依存・未解決の負例 |
| Verdict | 6判定と分類規則（データ検査に非依存、I-01） | `classify_proved_iff`, `classify_conditional_iff`, `classify_refuted_iff`, `search_failure_unknown`, `altered_statement_not_proved`, `unapproved_assumption_not_proved`, `unwitnessed_not_proved` |
| Identity | 承認・証拠・再利用 | `approval_invalid_of_change`, `reusable_sound`, `closure_change_blocks_reuse`, `semantics_change_blocks_reuse` |
| Gate | 証明ゲートとリリースゲート（I-01、D06） | `gate_iff`, `releaseGate_iff`（いずれも健全かつ完全）, `empty_rejected`, `unapproved_rejected`, `altered_spec_rejected`, `stale_rejected`, `foreign_assumptions_rejected`, `unwitnessed_rejected`, `missing_rejected`, `release_requires_proof_gate`, `unconfirmed_release_rejected`, 合格例 `exRequest_passes`/`exRelease_passes`（非空虚性）、`otherSnapshot_proof_pass_release_fail`（別snapshotの検査では証明ゲート合格・リリース不合格）と不合格例 |
| Lifecycle | 承認・証跡の状態機械 | `edit_invalidates`, `approved_stable`, `no_acceptance_without_human`、到達例 |
| TestReplacement | テスト省略条件 | `replacement_sound_partial/total`、未確認前提・非含意の負例 |
| Delta | 全要件/差分/等価性、観測射影、保存 | `preserves_transfer_partial/total`, `intentional_change_preserved`/`_not_full`, `baseline_bug`, `delta_not_full`, `one_sided_failure_not_preserved`, `refines_not_preserves` |
| Repository | 要件集合の版管理遷移 | `checkTransition_sound`, `silent_deletion_rejected` |
| TrustBoundary | 外部義務を仮定とした連鎖 | `endToEnd_partial`, `endToEnd_total`, `endToEnd_sql` |

「抽象義務」と「証明済み性質」の区別: `LoweringSound`, `GateSound`, `ValidatorSound`, `EngineConformance`, `EngineLiveness` は**義務（定義）**であり、各実装が別途満たす必要がある。証明済みなのは本仕様内の参照実装（`lowerQ`, `gate`, `checkClosure`, `checkTransition`, `classify`, 生成検査クエリ）についてである。

### first-task 指定の具体例
| 例 | Lean | 結論 |
|---|---|---|
| 必須集合が空 | `Gate.empty_rejected`, 不合格例 | すべての健全なゲートで不合格 |
| 矛盾前提 | `Core.Examples.contradictory_vacuous`, `Verdict.unwitnessed_not_proved`, Gate不合格例 | 偽の事後条件も空虚に成立するため、充足可能性証拠を必須化 |
| 常に失敗するパイプライン | `alwaysFail_partial`, `alwaysFail_not_total` | 部分正当性は成立、成功保証は反証 |
| 非決定的な不正結果 | `nondet_has_good_outcome`, `nondet_not_partial`、`Sql.Examples.short_may_*` | 正しい結果が1つあるだけでは不十分 |
| 識別子の改変 | `stale_rejected`, `altered_spec_rejected`, `closure_change_blocks_reuse`、Gate不合格例 | 証拠・承認は失効 |
| 意図的変更 | `intentional_change_preserved` / `_not_full` | 承認済み観測射影でのみ保存、無断除外は不可 |
| 既存不具合 | `baseline_bug`, `delta_not_full` | 保存は正しさではない |

## 5. トレーサビリティ（REQ-01–44）
状態の定義: **proven**=本仕様のモデル上で定理として機械検査済み / **checked**=型・定義がコンパイルされ具体例で非空虚性を確認、一般定理なし / **draft**=記述のみ・形式化不十分 / **external**=形式化対象外、受入試験・手動確認で扱う / **not impl**=製品機能は未実装（Rust未着手のため全要件の製品実装は not impl）。

| ID | Lean宣言 / 受入手段 | 形式仕様 | 製品 |
|---|---|---|---|
| REQ-01 | 受入試験: 原文・命題・定義・量化・前提・例の対応表をレビュー | external | not impl |
| REQ-02 | 受入試験: 未決定事項の列挙（本稿§6を雛形） | external | not impl |
| REQ-03 | 受入試験: 静的HTMLの表示項目。HTMLは非信頼出力（REQ-30） | external | not impl |
| REQ-04 | `Approval.ValidFor`, `approval_invalid_of_change`, `Lifecycle.edit_invalidates`, `no_acceptance_without_human`, `altered_spec_rejected`。承認者真正性は外部 | proven（モデル）/ external（真正性） | not impl |
| REQ-05 | `Request.target`, `SpecIdentity.target/mode`。CLI引数仕様は未定義 | draft | not impl |
| REQ-06 | `Dependency.checkClosure_sound`、`ImplIdentity.configuration`。CLI成果物の忠実性は外部 | proven（閉包）/ external | not impl |
| REQ-07 | `LoweringSound`, `Sql.lowerQ_sound`, 拒否例, `badLower_unsound` | proven（断片のみ） | not impl |
| REQ-08 | `PartialCorrect`, `TotalSuccess`, `Correct`, `Audit`。証明生成は未定義 | checked | not impl |
| REQ-09 | `withinApproved`, `unapproved_assumption_not_proved`（承認外前提はCONDITIONAL）, `foreign_assumptions_rejected`, `zeroBug_*`, `Lifecycle` | proven | not impl |
| REQ-10 | `Assumption.check_sound/complete`, `Gate.confirmed`（同一snapshot、リリースゲート条件）, `unconfirmed_release_rejected`, `endToEnd_sql`。NOT NULLのみ | proven（NOT NULL） | not impl |
| REQ-11 | `PostViolation`, `SuccessViolation`, 同値定理, `classify_refuted_iff`（検証済み反例のみ REFUTED） | proven | not impl |
| REQ-12 | `Verdict`, `classify`, 分類定理（PROVED/データ非依存は I-01 決定、CONDITIONAL は提案 Q-10、他は提案 Q-01–Q-03） | proven（規則は I-01 以外未承認） | not impl |
| REQ-13 | `Audit.ok`, `classify`, `scripts/AxiomAudit.lean`＋負対照, `check.sh` | proven（分類）/ checked（工具） | not impl |
| REQ-14 | `ProofEvidence`, `ImplIdentity`, `CheckRecord`。ハッシュ衝突耐性は外部 | checked | not impl |
| REQ-15 | `reusable_sound`, `closure_change_blocks_reuse`, `semantics_change_blocks_reuse` | proven | not impl |
| REQ-16 | `Gate.Report`（チャネル分離）。JSON/HTMLスキーマ未定義 | draft | not impl |
| REQ-17 | `GateValid`, `gate_iff`, `gate_sound`, `ReleaseValid`, `releaseGate_iff`, `releaseGate_sound`, 各 `*_rejected`（「未検査」はリリースゲートで拒否、I-05） | proven | not impl |
| REQ-18 | 本仕様の再検証はAI不要（`check.sh`, leanchecker, nanoda）。製品側は受入試験 | checked（仕様）/ external | not impl |
| REQ-19 | 受入試験: 既定で書込なし、検査SQLは明示コマンド | external | not impl |
| REQ-20 | 受入試験・運用確認: 外部送信なし | external | not impl |
| REQ-21 | モジュール分離（`Dependency` と `Sql.*` は相互非依存） | draft | not impl |
| REQ-22 | 義務 `LoweringSound`/`GateSound`/`ValidatorSound`、参照実装の証明。Rust実装の照合は未 | proven（参照実装）/ not impl（Rust） | not impl |
| REQ-23 | `PartialCorrect` vs `TotalSuccess`, `alwaysFail_*` | proven | not impl |
| REQ-24 | `empty_rejected`, `GateValid`（`spec.target = target`、必須集合は承認Specから導出） | proven | not impl |
| REQ-25 | `Satisfiable`, `vacuous_of_unsatisfiable`, `SatStatus`, `unwitnessed_not_proved`, `unwitnessed_rejected`, `checks_establish` | proven（分類はQ-03, Q-10） | not impl |
| REQ-26 | `checkClosure_sound`（閉包・SQL参照・外部ソース境界）。materialization・実行文脈は `configuration` ダイジェスト一致のみ | proven（閉包）/ draft（materialization） | not impl |
| REQ-27 | `classify` がデータ検査に非依存（I-01）, `ReleaseValid`, `otherSnapshot_proof_pass_release_fail`, `Report`（verdicts / dataChecks / proofGate / releaseGate を分離）, `TestReplacement` | proven | not impl |
| REQ-28 | `search_failure_unknown`, toolFailure→ERROR。時間制限設定は製品機能 | proven | not impl |
| REQ-29 | `altered_statement_not_proved`, `EvidenceValid.statement`, `Lifecycle` | proven | not impl |
| REQ-30 | 受入試験・セキュリティレビュー。仕様側は禁止トークン走査・公理監査 | external | not impl |
| REQ-31 | `lowerQ` の部分性（非対応→`none`→UNSUPPORTED）。型・実行方式・設定の組合せ判定は未 | checked | not impl |
| REQ-32 | 関係意味論、非決定性例、評価順序例。全量/増分の状態遷移は未形式化 | proven（非決定性）/ draft（増分） | not impl |
| REQ-33 | 本稿§7の対応表（手動）。版ごとの表生成は製品機能 | external | not impl |
| REQ-34 | `TrustBoundary` の明示仮定、`FnSem` を不透明パラメータとして扱う | checked | not impl |
| REQ-35 | `Mode`, `FullGuarantee`, `DeltaGuarantee`, `EquivalenceGuarantee`, `delta_not_full` | proven | not impl |
| REQ-36 | `ImplIdentity.implCommit/baselineCommit`, `SpecIdentity.reqCommit`。Git取得は製品機能 | checked | not impl |
| REQ-37 | `DeltaGuarantee` は差分命題のみを受ける | checked | not impl |
| REQ-38 | `Preserves`, `preserves_transfer_*`, 片側失敗・非決定性例。SQL具体での保存証明は未 | proven（抽象） | not impl |
| REQ-39 | `SpecIdentity.observationScope`（承認に含む）, `intentional_change_*` | proven | not impl |
| REQ-40 | `DeltaGuarantee`（旧要件の全面定義不要）, `baseline_bug` | proven | not impl |
| REQ-41 | `Report.preservation` と `verdicts` の分離, `delta_not_full` | proven / checked（報告） | not impl |
| REQ-42 | `reusable`（保守的全一致）。関連依存のみの細粒度再利用は未 | proven（保守的） | not impl |
| REQ-43 | `Repository.checkTransition_sound`, `silent_deletion_rejected` | proven | not impl |
| REQ-44 | `reqCommit`/`implCommit` を証跡に固定。任意パス受付は製品機能 | checked | not impl |

## 6. 未解決事項・矛盾候補（オーナー判断を要する。仕様側は「提案」として実装）
- **I-01（決定済み、§0）** PROVED は全許容入力・承認済み前提の下での成立。前提検査はリリースゲート条件。v0.1レビュー例「入力前提が未確認なら条件付き証明に留める」は本決定により置き換わる（docs/formal-spec-review-v0.1.md は歴史文書として無変更）。
- **Q-10（I-01 に伴う提案）CONDITIONAL の再定義**: 「承認済み文に対するカーネル検査済み証明であって、(a) 承認外の前提（証明探索中に追加された承認候補等）に依存する、または (b) 使用前提の充足可能性が未証明のもの」。要件の「明示された仮定の下での成立。条件を満たす証拠が別途必要」の「証拠」を、(a) は前提の承認、(b) は充足可能性の証拠と解釈した。代替案: (b) を UNKNOWN とする。承認前提を改変した前提（同IDで別ダイジェスト）は承認外として扱う。
- **I-05（I-01 に伴う確認）** REQ-17「未承認・未証明・未検査・失効証跡を合格扱いしない」の「未検査」は、本仕様ではリリースゲートで拒否し、証明ゲートでは扱わない。CI が判定に使うゲートをどちらとするか（両方を報告する案）の確認が必要。要件文言は変更していない。
- **Q-01** 監査失敗の証明を ERROR とした（REQ-13「拒否」）。UNKNOWN とする案もある。
- **Q-02** 検証に失敗した主張反例を ERROR とした（工具欠陥とみなす）。探索失敗＝UNKNOWN とする案もある。
- **Q-03** 矛盾前提の下の証明を ERROR とした。判定は6分類固定（REQ-12）のため、REQ-25の「区別」は `SatStatus` を別報告することで満たす案。
- **Q-04 評価順序・エラー意味論**: GoogleSQL は評価順序を保証しないと解釈し、(a)短絡評価による成功、(b)除外行の射影式エラーによる失敗、の双方を許容結果に含めた過大近似とした。BigQueryの実挙動（特に WHERE 除外行の SELECT 式評価）の確認が必要。これにより、除外行でエラーを起こし得るクエリには成功保証を証明できない（保守的）。エラー種別は観測しない。
- **Q-05** 前提を表（SpecIdentity）単位で束ねた。命題単位の前提とする必要があるか。
- **Q-06** 差分モードで保存義務を必須命題の1つとして扱うか、別ゲート条件とするか（現状: `Report.preservation` を分離し、ゲートは `spec.propositions` に保存命題を含める前提）。
- **Q-07** `requireSuccess` は承認対象契約の一部とした。全命題で成功保証を既定とするかは未決。
- **Q-08** 承認の真正性（署名方式）とダイジェスト方式は未定義（外部義務）。
- **Q-09** 要件の承認状態: v0.4 は REQ-24–34, 43–44 を未承認/案、REQ-35–41 を「合意済み」かつ「個別文言はレビュー対象」とする。本稿の形式化はいずれも承認済みとはみなさない。
- **I-02** concept R5（成功と要件を一体で証明）は D04（分離）により置換済みと解釈。
- **I-03** concept は「coreをAeneasで変換して意味保存を証明」とするが、CLAUDE.md は適合性評価を要求。本稿は評価未完（§8）。
- **I-04** bag意味論は全順列を許容するため、ORDER BY/LIMIT 依存の要件は現断片で表現不可（非対応として扱う）。

## 7. 限界と対応範囲（GoogleSQL 全体を形式化したとは主張しない）
形式化済み: 単一表 `SELECT 式列 FROM t WHERE 条件`、列参照、nullable INT64 リテラル、検査付き加算（overflow=失敗）、`=`, `<`, `IS NULL`, `AND`/`OR`/`NOT`（Kleene三値論理）、bag意味論（重複保持・順序非観測）、評価順序による失敗の非決定性、未知表・未知列、不透明関数（意味論パラメータ、lowering拒否）。

未形式化（次作業）: JOIN（INNER/LEFT、NULL結合）、GROUP BY と集計（COUNT/SUM の NULL・空集合・overflow）、UNION ALL、CASE、DISTINCT、サブクエリ、ウィンドウ関数、ORDER BY/LIMIT、型（FLOAT64・NUMERIC・STRING・DATE/TIMESTAMP・ARRAY・STRUCT・JSON）と型変換、SAFE_関数、UDF、動的SQL、複数文スクリプト、外部表、**増分処理の状態遷移（MERGE/append/partition、既存状態、遅延データ）**、DAG全体の合成意味論（ノード意味論を閉包に沿って合成）、前提種別（一意性・参照整合性・範囲・鮮度）、エラー種別の観測、資源制限。

工具上の限界: lean4lean は同梱版の olean 読込が "incompatible header" で失敗（exit 1、evidence/lean4lean.txt）。leanchecker の負対照（不正oleanの検出）は未実施。nanoda は "Unable to print axioms"（pretty printer のみ、型検査エラー0）を出力。公理監査の定理数400は自動生成補題を含む。

## 8. 信頼境界
- 形式仕様内部（証明済み）: 上記の意味論、意味保存、検査クエリ、閉包検査、ゲート、分類、再利用、状態機械、保存。
- 接続を検証すべき境界（未実装の義務）: Dataform/dbt コンパイル成果物の忠実性、GoogleSQL Resolved AST から本ASTへの変換、データ取得とsnapshot束縛（`SnapshotBinding`）、Rust→Lean（Aeneas）変換の忠実性、Rust実装の `GateSound` 等への適合。
- 外部信頼・別途保証: Lean カーネル（leanchecker と nanoda で多重化）、BigQuery 実装の `EngineConformance`、可用性/権限/クォータ（`EngineLiveness`）、ハッシュ衝突耐性、承認者の真正性と判断、データの現実世界との一致。
- Aeneas評価（暫定）: Lean版の整合は確認（4.36.0）。Charon は Rust nightly-2026-11-25 を要求し、safe Rust の部分集合・外部関数モデル・trait/クロージャ制約がある。pure core（lowering・gate・分類・閉包検査）を対象候補、I/O shell・解析器・BigQuery接続を対象外とする方針を提案。実ビルドと試行変換は未実施。

## 9. 証跡（evidence/、コミットに含む）
公開前点検（2026-12-09）で、証跡ログ中のローカル絶対パス（OSユーザー名を含む）を除去した。negative control は相対パスで再実行し、lean4lean はリポジトリ根を `<REPO>` に置換した。過去コミット（`b30bedf`, `f98830c`）の同ファイルには元のパスが残る（履歴は書き換えていない）。
| ファイル | コマンド | 結果 |
|---|---|---|
| draft-compile.txt | `lean formal/draft/PipelineSpec.lean` | exit 0、診断なし |
| check.txt | `bash formal/scripts/check.sh <tmp>` | exit 0（禁止トークン none、build成功38 jobs、監査違反0、leanchecker exit 0、nanoda 61,580宣言エラー0） |
| axiom-audit.txt | `lake env lean scripts/AxiomAudit.lean` | exit 0、宣言1,296・違反0、定理ごとの依存公理一覧 |
| axiom-audit-negative-control.txt | `formal/` で `scripts/NegativeControl.lean.txt` を `NegControl.tmp.lean` に一時コピーし `lake env lean NegControl.tmp.lean`（実行後削除） | exit 1、`sorryAx`・native_decide 補助公理・独自公理を検出 |
| leanchecker.txt / leanchecker-fresh.txt | `lake env leanchecker [--fresh] Flowtract` | exit 0（出力なし） |
| nanoda.txt | `nanoda_bin <config>`（許可公理3種） | exit 0 |
| lean4lean.txt | `lake env lean4lean Flowtract` | exit 1（olean非互換）。ローカルの絶対パスを `<REPO>` に置換済み（ファイル先頭に明記） |

代表定理の依存公理: `Sql.lowerQ_sound` [propext, Quot.sound]、`gate_sound`・`releaseGate_sound`・`classify_proved_iff` [propext, Classical.choice, Quot.sound]、`correct_of_stronger_assumptions` []、`Assumption.check_sound` [propext]、`Dependency.checkClosure_sound` [propext, Classical.choice, Quot.sound]、`endToEnd_sql` [propext, Quot.sound]。

## 10. 次フェーズ提案（オーナー承認後）
1. 独立レビュー後、§6 の Q-01–Q-10・I-02–I-05 の決定と、I-01 を含む要件文言への反映（承認者による）。
2. SQL断片の拡張（JOIN、GROUP BY/COUNT/SUM、UNION ALL、CASE）と各追加の意味保存定理・BigQuery差分fixture（テスト用合成データのみ）。Q-04 の実挙動確認を最優先。
3. 増分処理の状態遷移意味論（初期状態・帰納的保存）と DAG 合成意味論。
4. Rust pure core（lowering・gate・classify・閉包検査）の設計と Charon/Aeneas 試行変換、`GateSound`/`LoweringSound` への適合証明または参照実装との差分試験。
5. JSON証跡・HTMLレビュー出力のスキーマ、snapshot束縛方式、承認署名方式の仕様化。
