# 要件体系と形式仕様の再構成（2026-12-12）

オーナーの 2 回の決定（2026-12-12。G1〜G6 の意味的レビューの結果と、再構成案 `be9d2bb` へのレビュー結果）に従って、
要件体系と形式仕様（`formal/Flowtract`）を作り直した記録である。現在の要件は Lean（`Traceability.lean`、`Purposes.lean`）と
カタログにあり、責任範囲の説明は `docs/requirements.md` にある。この文書は、何を変え、何を廃止し、何を維持し、
何が未解決かをまとめる。再構成前の仕様と、以前の再構成案の文面は Git の履歴にある（`be9d2bb` 以前）。

**状態**: オーナーが承認したのは設計方針（責任範囲、目的・目標・手段の構成）である。個々の形式命題が条件を正しく表しているか、
証明が健全かは、最終承認されていない。要件の題名・条件・説明の文と、条件への命題の割り当ては AI が書いた。
独立した AI のレビュー（7 章）は、数学的な保証でも、オーナーの承認でもない。

## 1. 再構成後の要件体系

目的 P: データパイプラインの品質を維持しながら、開発・検証の工数を削減する。

| 目標 | 手段 | 要件 |
|---|---|---|
| G1 要件を、厳密で機械的に検証できる形で定義できる | G1-1 要件を Lean の命題として書く | REQ-01、46、47 |
| G2 人が、要件の妥当性と網羅性を効率的にレビューできる | G2-1 要件体系の全体を俯瞰できるように示す | REQ-03 |
| | G2-2 要件の変更の内容を、2 つの版の比較で示す | REQ-43 |
| | G2-3 個々の形式仕様を、Lean に習熟していなくても理解できる形で示す | REQ-45 |
| G3 SQL とパイプラインが要件を満たすことを、形式的に検証できる | G3-1 検証に必要な入力を、公式のコンパイル成果物から忠実に取り込む | REQ-05、06、21、26 |
| | G3-2 SQL とパイプラインを、意味を保ったまま形式モデルに変換する | REQ-07、32 |
| | G3-3 対応している範囲を定め、検証できないものを誤って受理しない | REQ-31、33、34 |
| | G3-4 形式命題と証明を、作った者に依らず、健全に検査する | REQ-04、08、13、18、23、24、25 |
| | G3-5 証明した定義を、製品でそのまま実行する | REQ-22 |
| G4 形式検証によって、テストの工数を削減できる | G4-2 変更の前後の実装の等価性を証明する | REQ-38、39 |
| | G4-3 形式証明で確かめられた性質と、別に確かめる必要がある条件を、明確にする | REQ-16（G5-1 と同じ要件を参照） |
| G5 証明結果と、その範囲を、取り違えずに把握できる | G5-1 証明結果を明確に報告する | REQ-12、14、16 |
| | G5-2 反例を、理解できる形で示す | REQ-11 |
| | G5-3 CI から、技術的な検証結果を利用できるようにする | REQ-17 |
| G6 実際の業務環境で、安全に使える | G6-1 実行時の安全性を保つ | REQ-19、20、28、30 |

要件は 34 件である（再構成案 `be9d2bb` は 38 件、その前は 42 件）。要件の数を減らすことは目的にしていない。
存続する要件の番号は変えておらず、廃止した番号は使い回していない。

## 2. 再構成案（`be9d2bb`、38 件）からの変更と理由

| 変更 | 理由（オーナーの決定） |
|---|---|
| REQ-09 を REQ-08 に統合 | 「仕様に無い前提を使った証明を証明済みにしない」は、証明目標の検査の一部である |
| REQ-10・REQ-27 を REQ-16 に統合 | 外部で確かめる前提の提示と、証明済みの性質の提示は、報告の責務である。G4-3 からは同じ REQ-16 を参照する |
| REQ-15 と手段 G4-1 を廃止 | 証明の再利用の仕組みを持たない。毎回、現在の証明目標に対してすべての証明を検査する |
| REQ-04 を「検証対象の同一性」、REQ-14 を「検証結果の来歴」として整理 | 版の識別は維持し、版の管理は廃止する。定理の割り当てを分けた（REQ-04 = 証拠を受け付ける条件、REQ-14 = 報告が何についての結果かを特定すること） |
| REQ-39 を G4-2 に置く | 観測範囲は等価性検証の一部である |
| G6-1・G6-2・G6-3 を 1 つの手段 G6-1 に集約 | いずれも実行時の安全性である |
| G4 の目標を「形式検証によって、テストの工数を削減できる」に変更 | 証明の再利用は目標の中心ではなくなった |
| REQ-17 から「ゲート」の呼称と判定の語を除く | 技術的な検証結果の集約は維持し、呼称を廃止する |
| REQ-01・03・43 から、例の検査と保存に関する条件を除く | 具体例は任意の補助情報で、専用の機構を持たない |

42 件の時点から数えた番号の扱いは、`docs/requirements.md` §7 の「廃止・統合した番号」にある。

## 3. 形式仕様から廃止したもの

旧仕様や互換のための機構は残していない。

| 廃止した機構 | 削除した主なもの |
|---|---|
| 検証モード（全要件・差分・等価性の切り替え）、差分検証、既存要件の引き継ぎ、基準版の登録 | `Mode`、`modeReqOk`、`Inheritance.lean` の全体、`coverageGaps`、`coverage_transfer`、`baselineOf`、`baseReqRevision`、`Factors`。定理 `gate_delta_complete`、`gate_full_complete`、`gate_baseline_sound`、`delta_not_full` ほか |
| 要件リポジトリと、登録された要件の版 | `Checkers.reqStore`、`Repository.ReqVersion`、`requirementsOk`、`deltaEntries`。定理 `exclusion_rejected` ほか。2 つの要件集合の比較（追加・変更・削除）は `RequirementDiff.lean` に残した |
| リリースゲートと実データ | `releaseGate`、`ReleaseRequest`、`Snapshot`、`CheckRecord`、`GateSelection`、`ciDecision`、`Interp.holdsOn`、`Checkers.dataCheck`、`CheckSql.lean` と `Assumption.lean` の全体（検査 SQL）、BigQuery の作用、CLI の操作 `release`・`run-checks` |
| テストの省略判定 | `TestOmission.lean`、`TestReplacement.lean` の全体、`Checkers.testDef`・`impliesTest`、`Interp.test` |
| 具体例の管理と検査 | `Authoring.lean` の全体（`Example`、`ExampleKind`、`ExampleDenote`）、`exampleStore`、`exampleCheck`、`examplesOk`、報告と表示モデルの例の欄 |
| 証明の再利用 | `Identity.reusable` とその定理 5 件、`Bundle.lean` の `select` とその定理 8 件 |
| 「ゲート」の呼称 | `gate` → `verify`、`GateValid` → `VerifyValid`、`GateSound` → `VerifySound`。ファイル `Gate.lean` → `Verification.lean`、`GateRejections.lean` → `Rejections.lean`、`Delta.lean` → `Preservation.lean` |
| 証明義務（`Obligations.lean`） | 廃止した機構の義務と、「実行できる定義は Lean のまま実行する」原則により第 2 の実装を持たない定義の義務（旧 `OBL-GATE-*`、`OBL-VERDICT-*`、`OBL-GOAL-*`、`OBL-DAG-*`、`OBL-SQL-*`、`OBL-TYPE-*`、`OBL-EVAL-*`、`OBL-REG-*`、`OBL-REPORT-001`、`OBL-ASSIST-*` ほか）。残るのは `OBL-CLI-001/002/004/005`、`OBL-HTML-001/002`、`OBL-EFFECT-001/002` |

削除したファイル: `Inheritance.lean`、`CheckSql.lean`、`TestOmission.lean`、`TestReplacement.lean`、`Authoring.lean`、
`Assumption.lean`、`Bundle.lean`。仕様の行数は約 14,500 行から約 12,000 行になった。

## 4. 形式仕様の新しい形

- **要件検証**（`Verification.lean`）: 入力された Lean 仕様は、信頼された読取り器が読み、依頼の仕様と一致しなければ成立しない。依頼は、対象、仕様の識別（仕様の本文の識別子、命題、明示された前提、形式化されていない条件の一覧）、
  実装の識別、依存閉包の順序、証拠から成る。成立の条件 `VerifyValid` は、仕様が整っている、対象が一致する、命題が 1 つ以上ある、
  証拠の来歴がこの実行のものである、実装の版が読み取れて閉包と一致する、実行環境（意味論の版・方言・エンジン）が対応している、
  閉包の全体が対応範囲にある、型が合う、すべての命題に検査を通った証明があり矛盾する証拠が無い、である。
- **等価性検証**（`Equivalence.lean`）: 要件検証とは別の依頼 `EquivRequest`（新旧の版を明示）と、別の成立条件 `EquivValid`。
  観測する列が空でないことを条件に加えた。要件の命題は要らない。
- **結果**（`Verdict.lean`、`Report.lean`）: 命題ごとの結果は 証明済み・未証明・反例あり（`Result`）で、未証明には理由
  （仕様に無い前提、前提の矛盾、不明、未対応、エラー、証拠なし、証拠の食い違い）が付く。報告は、命題ごとの結果と依る前提、
  明示された前提（外部で確かめるもの）、形式化されていない条件、反例、識別情報を持つ。等価性の報告は別の型である。
- **終了コード**（`Cli.lean`）: 0 = 成立、1 = 検証は行われたが成立しない、2 = 呼び出し方の誤り、3 = 入力が使えない、
  4 = 未対応、5 = 処理の失敗または上限による中断。操作は describe、instruct、check、verify、equiv、docs、docs-site。
  3 つの軸（フレームワーク・方言・エンジン）は明示し、時間とメモリの上限は有限の既定値を持つオプションである。

### 追加した主な命題

| 内容 | 定理 |
|---|---|
| 利用者向けの結果は内部の判定と食い違わない。技術的な失敗は、証明済みにも反例ありにもならない | `result_proved_iff`、`result_refuted_iff`、`failure_not_decisive`、`failure_row_notProved` |
| 報告の行が証明済みであることの必要十分条件と健全性。反例ありの行の健全性 | `rowResult_proved_iff`、`rowResult_proved_sound`、`rowResult_refuted_iff`、`rowResult_refuted_sound` |
| 形式化されていない条件は、検証の結果も報告のほかの部分も変えない | `verify_ignores_unformalized`、`report_ignores_unformalized` |
| 終了コード 0 は検証の成立と同値。1 になる条件。2・5 になる条件。コードと区分の対応 | `Cli.exit_verify`、`Cli.exit_equiv`、`Cli.exit_verify_one_iff`、`Cli.exit_two_iff`、`Cli.exit_five_iff`、`ExitClass.code_inj`、`Cli.describe_exit_codes` |
| 命題が 1 つも無い仕様は、常に成立しない | `empty_rejected`（モードの条件を外して強めた） |
| 対応していない方言・エンジン、食い違った組合せは処理しない | `unsupported_environment_rejected`、`equiv_unsupported_environment_rejected`、`Cli.combination_checked`、`Cli.combination_exit` |
| 等価性検証の健全性、観測範囲が空なら成立しない、新旧の版の識別、報告 | `equiv_semantic_sound`、`equiv_real_preservation`、`empty_scope_rejected`、`equiv_versions_sound`、`mkEquivReport_established`、`equivReport_identifies`、`equivReport_scope` |
| 上限は有限で正、既定値がある | `Cli.limits_positive`、`Cli.limits_default`、`Cli.limits_given` |

## 5. 維持した保証

オーナーが「弱めてはならない」とした保証と、それを述べている主な定理である。再構成の前後の比較は 7 章の独立レビューで行った。

| 保証 | 主な定理 |
|---|---|
| 公式成果物の忠実な取り込み | `missing_graph_rejected`、`closure_mismatch_rejected`、`Adapter.rejected_artifact_blocks_verification`、`Adapter.dangling_dependency_rejected` |
| 依存閉包の完全性 | `verify_version_sound`、`Dependency` の閉包の定理 |
| SQL とパイプラインの意味の保存 | `lowerQ_sound`、`verify_semantics_lowered`、`TrustBoundary` の定理 |
| 型の整合性 | `verify_columns_typed`、`type_mismatch_rejected`、`column_type_mismatch_rejected` |
| 未対応の処理の拒否 | `unsupported_closure_rejected`、`unlowerable_node_rejected`、`unsupported_call_rejected`、`unsupported_kind_rejected`、`unsupported_config_rejected`、`order_dependent_rejected` |
| 証明目標の忠実な生成、すり替えの拒否 | `proved_goal_generated`、`substitution_error`、`substitution_rejected`、`genGoal_inj` |
| 明示されていない前提の拒否 | `unstated_assumption_not_proved`、`classify_proved_iff` |
| 空虚な証明の拒否 | `contradiction_invalid`、`stated_unwitnessed_not_accepted`、`proved_semantics`（前提の充足可能性を含む） |
| 不正な公理・証明の省略の拒否 | `mismatch_or_audit_failure_error`、`CheckersSound.kernel`（監査を通った証明だけ） |
| 証拠の同一性と来歴 | `verify_covers_read_spec`、`spec_difference_rejected`、`stale_spec_rejected`、`stale_rejected`、`proved_evidence_bound`、`rebinding_cannot_forge`、`report_identifies`、`established_report_bound` |
| 反例の健全性 | `classify_refuted_iff`、`rowResult_refuted_real`、`rowResult_refuted_sound`、`mkReport_refuted_sound`、`conflict_implies_unsound` |
| 検証結果の報告の正確性 | `mkReport_established`、`mkReport_proved_sound`、`verify_eq_conditions` |
| 実行時の安全性 | `Effects.permitted_safe`、`Effects.write_confined` ほか |
| ビューワーの表示の忠実性 | `Catalog.lean`・`Extract.lean`・`Html.lean` の定理（今回は検証結果の表示の型だけを変えた） |

## 6. 形式化されていない条件

34 要件の条件 187 件のうち、形式命題の無い条件は 30 件である（要件の状態は、すべての条件に命題があるもの 15 件、一部のもの 18 件、
命題の無いもの 1 件）。カタログでは、条件ごとに形式命題が無いことを表示し、条件の説明に次の 3 種類のどれかを書いてある。

- **形式命題は未作成**（あとで形式化できる）: 15 件。外部処理を契約のもとで検証すること（REQ-34）、
  増分更新を状態の遷移として表すこと・非決定的な処理を関係として表すこと（REQ-32、2 件）、証明で確かめられた前提と外部で確かめる前提の区別（REQ-16）、
  観測範囲の 1 件（REQ-39）、隔離できないときに処理しないこと（REQ-30）、どの上限で止まったかの報告（REQ-28）、
  最終テーブルごとに 1 つの要件体系と、変更のたびに作り直さないこと（REQ-46、2 件）、方言・エンジンの意味論の分離（REQ-21）、
  型が合わない場合のノードの特定（REQ-31）、反例を仮想の入出力テーブルとして示すこと（REQ-11）、目的のツリーの差分（REQ-43）、
  要件の命題なしで等価性検証を使えること・等価の成立が業務要件の成立を意味しないこと（REQ-38、2 件）。
- **製品の実装の検査に委ねる**（OS や実装が要り、形式モデルの外にある）: 14 件。上限の強制と安全な停止、中断で出力を壊さないこと（REQ-28、2 件）、
  実装が許可された作用の範囲に収まること（REQ-19、REQ-20）、隔離が実際に制限すること（REQ-30）、Lean の定義がそのまま実行されること（REQ-22）、
  監査が実際に検出するもの（REQ-13）、JSON が報告と同じ内容であること（REQ-17）、HTML の生成（REQ-03）、数式・記号・変数の表示（REQ-45、3 件）、
  定義の共有と、履歴を管理しないこと（REQ-46、2 件）。
- **人の判断に委ねる**: 1 件。信頼境界の記述が足りているか（REQ-22）。

件数は Lean の要件一覧から数えたもので、種類の分類は AI が付けた。

## 7. 独立レビューの結果と対応

作成を担当した AI とは別の AI（文脈を共有しない別のエージェント）が、再構成後の形式仕様を、再構成前（`be9d2bb`）との差分、
要件の文と命題の読み合わせ、Lean での小さな反例の作成によってレビューした。**このレビューは数学的な保証ではなく、オーナーの承認でもない。**
文と命題が一致していること、見落としが無いことは、これによって確立されない。

レビューが確かめたと報告したこと:

- 廃止した機構は、定義・定理・説明文に残っていない。SQL の意味論（`Core`、`Sql`、`Pipeline.lean`）の変更は、コメントと import だけである。
- `sorry`、`admit`、`axiom`、`native_decide`、`unsafe` などは無い。主な定理 17 件の公理は `propext`、`Classical.choice`、`Quot.sound` だけである。
- 仕様に無い前提を使った証明と、空虚な証明の拒否は、定義をたどって確かめた範囲で保たれている。
- 成立していない検証が終了コード 0 になる例、誤って成立とされる例は見つからなかった。
- 維持すべき 15 の保証は、14 件が「同じ」または「強まった」、1 件（証拠の同一性と来歴）が「弱まった」（下の R-01）。

指摘は、重大（保証の喪失、誤った「証明済み」）が 0 件、重要が 5 件、軽微が 7 件で、次のとおり対応した。対応後の再レビューは行っていない。

| 指摘 | 内容 | 対応 |
|---|---|---|
| R-01 重要 | 要件リポジトリの廃止で、仕様の識別子がただのラベルになり、命題を省いた依頼や前提を変えた依頼でも成立しえた | 入力された Lean 仕様を読む、信頼された読取り器（`Checkers.spec`、`equivSpec`。保管庫ではない）を加え、読み取った仕様と依頼の仕様の一致を成立の条件にした。`verify_covers_read_spec`、`omitted_proposition_rejected`、`changed_assumptions_rejected`、`spec_difference_rejected` ほか。仕様の忠実な読み取りは信頼境界に明記した |
| R-02 重要 | 実装の同一性・実行環境・型の検査に通らなくても、命題の行が「証明済み」「反例あり」になりえた（再構成前からあった問題） | 行の結果と、下書きの証明の検査に、同じ検査を課した（`propositionGate_none_iff`、`rowResult_proved_iff` ほかを強めた）。反例ありの行が実際に事後条件または正常終了の不成立を意味することを述べた（`rowResult_refuted_real`） |
| R-03 重要 | 観測範囲に範囲外の列番号を指定すると、「何も比べない等価性検証は成立しない」をすり抜けた | 観測する列が新旧両方の対象スキーマにあることを条件に加えた（`out_of_range_scope_rejected`）。新旧で列の型が同じことは求めていない（REQ-39 の課題） |
| R-04 重要 | どの命題にも対応しない証拠が、報告のどこにも現れなかった | 報告に、対応しない証拠の一覧を加えた（`evidence_reported`: 提示された証拠はどれも、命題の行か、この一覧に現れる） |
| R-05 重要 | 指定したフレームワークと、成果物のフレームワークの食い違いを検出しなかった | 組合せの検査に加えた（`framework_mismatch_rejected`、終了コード 3） |
| R-06 軽微 | 終了コードの定理は、作られた報告の値についてのもので、製品が報告を正しく作ることは別である | 製品の結果が仕様の関数で作られることを証明義務にした（`OBL-CLI-006/007`、`outcome_refines`） |
| R-07 軽微 | 形式命題の無い条件の分類の誤り、既にある定理で述べられる条件 | 分類を直し、小さな定理を加えて挙げた（`Cli.compiled_artifacts_named`、`Catalog.display_conditions`） |
| R-08 軽微 | 中身の乏しい定理を、条件を述べるものとして挙げていた | 条件から外した。REQ-38 の「等価の成立は業務要件の成立を意味しない」は、形式命題の無い条件とした。中身の無い `Minimality` は削除した |
| R-09 軽微 | `stale_rejected` の仮定が文より強かった（依頼の証拠の全体について） | 命題ごとの形に強めた |
| R-10 軽微 | 要件の比較が、形式化されていない条件の追加・削除を見ていなかった | 比較のモデルに加えた（`unformalized_change_listed`）。画面には、まだ出していない |
| R-11 軽微 | 古い番号などの残り | 直した |
| R-12 軽微 | 等価性検証が成立する例が、同じパイプラインどうしの比較だった | 異なる 2 つのパイプライン（2 段と、インライン化したもの）の等価性が成立する例を加えた（`Examples/Refactoring.lean`） |

レビューが見ていないと報告したこと: SQL の意味論の内部と証明、`Extract`・`Term`・`Html`・`Reach`・`Table`・`Dependency` の内部、
REQ-07・23・32・33 が挙げる定理の文、生成器と Rust のコード、画面、`docs/requirements.md` と要件一覧の読み合わせ、
適用範囲・対象外・信頼境界の文の約半分、目的とのつながりの妥当性。

## 8. 未解決の事項と、人の判断が必要な事項

設計の判断が要るもの（選択肢は提案であり、決定ではない）。

1. **終了コードの割り当て**: 0〜5 の区分と、成立しない報告を 1・3・4 に振り分ける優先順位（整合性 → 未対応 → 未証明）は、作業者が決めた。
   上限による中断と処理の失敗は同じ 5 である。分けるか。
2. **上限の既定値**: 時間 3600 秒、メモリ 8192 MB は仮の値である。対象は時間とメモリだけである。
3. **下書きの検査と段階的な形式化**: `Assist.DraftOk` は、命題が 1 つも無い下書きを通さない。形式化されていない条件だけの要件の下書きを、
   構造の検査で通すかどうか。
4. **証明と反例が両方ある命題**: 未証明（理由: 証拠の食い違い）とした。反例ありとするか。
5. **証明義務の大幅な削減**: 「実行できる定義は Lean のまま実行する」原則により、Rust の第 2 の実装への義務を除いた。
   検証エンジンを Lean で実行できない部分が出れば、義務を戻す必要がある。エンジンの設計のときに確かめる。
6. **証明で確かめられた前提と、外部で確かめる前提の区別**: 報告は、明示された前提をすべて「外部で確かめるもの」として並べる。
   上流の証明を下流の前提の根拠にするときの「適用できるかの確認」は形式化していない。
7. **外部処理の契約（REQ-34）**: 契約の定義も、契約のもとでの証明目標も無い。外部のデータ、SQL の中の外部関数、外部の処理ステップの
   どれから形式化するか。
8. **増分更新（REQ-32）**: 最初に保証したい性質（1 回の実行の不変条件、全量再計算との一致、冪等性、初回の実行）と段階。
   閉包に増分や外部処理を含む最終テーブルの割合は測っていない。
9. **観測範囲（REQ-39）**: 保存の命題は観測する列の番号だけを持つ。観測範囲の識別子と列の対応は証明の外にあり、
   新旧で列の型が同じことは求めていない。比べない列を明示させるか。
10. **等価性検証の報告**: 等価の成立を「正しい」と読ませないために、報告と画面に何を必ず表示するか。保存の証明に対する反例の扱い。
11. **監査の内容（REQ-13）**: 監査が何を調べるか、許す公理の一覧は、形式仕様に無い（検査器への仮定の側にある）。
12. **アダプタの忠実さ（REQ-06・21）**: 公式の成果物から抽出する処理の忠実さは、どの定理も述べていない。フレームワークの指定と成果物の一致も述べていない。
13. **実行時の安全性（REQ-19・20・28・30）**: 命題は「許可」についてで、実装が従うことは実装の検査である。OS ごとの隔離と上限の方式、
    出力が SQL やスキーマを含みうることの扱い。
14. **REQ-03 の条件**: 成果物と検証結果を載せたときの表示についての条件は、いまの画面に対象が無い（検証エンジンが無いため）。
15. **要件の文の品質**: 直接挙げた定理のうち、説明文が英語だけ、または無いものがある（各要件の課題に記載）。`shape` の分類は AI が付けた。
16. **どの要件からも挙げられていない定理**: 保存の移送（`preserves_transfer_partial` ほか）、観測上の決定性（`exactDag_obs_det` ほか）、
    型の健全性（`Sql.Expr.types_sound` ほか）は、挙げる先の要件を決めていない。数を増やすためには挙げていない。

実測していないもの: 工数の削減率、検証の性能、実際の業務パイプラインでの対応範囲。

## 9. カタログでの確認のしかた

https://januaraid.github.io/flowtract/ の「Flowtract」プロジェクト。

- 再構成後の体系: 「目的と目標」。手段ごとの要件、どの目標にもつながっていない要件が無いこと。
- 再構成前（`be9d2bb`）との差分: 「変更」。追加・削除・変更された要件と、定義・定理の変更。
- 新しい命題と依存: 要件のページの条件ごとの形式命題と、参照している定義。
- 形式化されていない条件: 要件のページの条件に、形式命題が無いことが表示され、検証状況の欄に件数が出る。
- 維持・変更・廃止された保証: 5 章の定理を要件のページでたどる。廃止したものは「変更」の削除の一覧にある。
