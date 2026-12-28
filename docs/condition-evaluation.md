# 条件の再評価の記録

要件の条件 1 件ごとに、E5-C3 の開始時（`0a9373e`）の評価、行ったこと、いまの分類、残ること、挙がっている定理を追えるようにした表である。分類と評価は実装者の判断で、承認されていない。証明済みと書いてあるのは、挙げた定理を Lean が確かめたことだけを意味し、定理が条件の文に忠実であることは、人とレビューの判断である。要件体系をどう変えたかは `docs/requirement-restructuring.md` 7.19 節、レビューは `docs/formal-review.md` の R54 以降にある。

## 読み方と更新のしかた

- **開始時**: `0a9373e` での条件の番号。「無し」は、そのあとに加えた条件。**開始時の評価**の「不足」は、条件の文が命題より広かった、または命題が足りなかったもの。
- **いまの分類**: 「一部を証明済み」は、条件の文の一部だけを定理が述べるもの。「製品の経路は無い」は、その定義を使う操作が製品にまだ無いもの。ほかは、定理が無い条件の、無い理由の種類。「証明が残っている」は、条件の全体についての証明がまだ無いもので、条件が成り立つことを示していない。
- **残ること・命題が無い理由**: `Traceability.lean` に書いた説明の最初の一文。全文はカタログの条件のページにある。
- **定理**: 名前の `Flowtract.` を省いた。＋は、`0a9373e` でその要件に挙がっていなかったもの。
- **更新**: `python scripts/condition_evaluation.py`。番号、条件の文、残ること、定理は、毎回 `Traceability.lean` から作り直す。人が書くのは「開始時」から「いまの分類」までの 4 列で、この表だけに置く。条件の文が変わっても引き継ぎ、引き継げない条件には「要記入」と書き、終了コード 1 で終わる。

## 条件ごとの記録

### REQ-01

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-01 の 1 | 新しい要件の作成は、対象の指定だけで始められる | 1 | 不足（大） | 製品がこの作業パッケージをまだ作らないことを書いた | 証明済み | この材料は、操作 instruct --task formalize が、Lean のプロジェクトと対象を指定されたときに出す（パイプラインは指定できない）。 | `Assist.formalize_package` |
| REQ-01 の 2 | 要件の変更では、現行の要件一式を受け取れる | 2 | 不足（大） | 製品がこの作業パッケージをまだ作らないことを書いた | 証明済み | この材料は、操作 instruct --task amend が出す（パイプラインは指定できない）。 | `Assist.amend_gives_current` |
| REQ-01 の 3 | 要件を書く作業（新規作成、変更、下書きの修正）は、パイプラインとコンパイル成果物の指定を受け付けない | 無し | ― | パイプラインを渡す形を対象外とした決定に合わせ、受け付けないことを証明した | 証明済み |  | ＋`Cli.authoring_takes_no_pipeline` |
| REQ-01 の 4 | 要件が依存する定義は、パッケージに入っているか、不足として報告される | 3 | 不足（小） | 外のパッケージの定義を、名前の一覧で挙げるようにした | 一部を証明済み | 命題が述べるのは、依存の情報を渡された範囲である。 | `Assist.requirement_dependencies` |
| REQ-01 の 5 | 作業パッケージが使えるとされるのは、名指すものすべてに Lean の文が付き、依存が確定しているときだけである | 4 | 覆っている | 利用シーンを書いた | 証明済み |  | `Assist.usable_iff` |
| REQ-01 の 6 | 作成段階の構造検査が問題を報告しないのは、下書きが構造的に健全なとき、かつそのときに限る | 5 | 不足（小） | 検査が問題を挙げないことと、構造に問題が無いことが同じであることを証明した | 証明済み |  | ＋`Verify.draftProblems_nil_iff`、`Assist.draftProblems_nil_iff` |
| REQ-01 の 7 | 形式命題が 1 つも無い下書きも、ほかに構造上の問題が無ければ、構造検査に通る | 6 | 不足（小） | 検査が問題を挙げないことと、構造に問題が無いことが同じであることを証明した | 証明済み |  | ＋`Verify.draft_words_only_ok`、＋`Verify.draftOutcome_zero`、`Assist.draft_without_proposition_ok` |

### REQ-03

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-03 の 1 | 抽出できなかった文は、ページに載せずに診断に挙げ、別の文で埋めない | 2 | 不足（小） | 空の名前の宣言も診断に挙げるようにし、漏れが無いことを証明した | 証明済み | 条件が挙げる文が 1 つも手に入らなければ、その条件は、ページの上では、文を挙げていない条件と同じに見える。 | ＋`Catalog.display_statements`、＋`Catalog.display_diagnostics`、＋`Catalog.diagnostics_complete` |
| REQ-03 の 2 | 要件のどれにもページがあり、そのページは、要件の条件を、書かれたとおりに、同じ順で、すべて持つ | 3 | 不足（大） | 条件の文を直した。定理を加えた。条件を直接述べない定理を外した。C3-5 で、これに含まれる REQ-45 の旧条件 10 を統合した | 証明済み |  | ＋`Catalog.display_general`、＋`Catalog.display_conditions`、＋`Describe.Check.systemItems_conditions` |
| REQ-03 の 3 | 要件体系の命題は、種類と明示された前提とともに、過不足なく表示される | 4 | 不足（大） | 条件の文を直した。定理を加えた。条件を直接述べない定理を外した | 証明済み |  | ＋`Describe.Check.system_shown`、＋`Describe.Check.kindWord_injective` |
| REQ-03 の 4 | 要件の一覧は、プロジェクトの要件を、書かれた順に、1 件も漏らさず、余分も無く持つ | 6 | 不足（大） | ページの並びが索引の要件とちょうど同じであることを証明した | 証明済み |  | ＋`Catalog.display_pages` |
| REQ-03 の 5 | 文が参照する名前はすべて挙げられ、その行き先は、その名前の宣言である。依存先は、どの深さのものも、順にたどって読める | 7 | 不足（小） | 条件の文を直した。定理を加えた。条件を直接述べない定理を外した | 証明済み | 参照をたどるのは、プロジェクトの宣言と、そこから直接参照されるパッケージの宣言までである。 | ＋`Catalog.view_references`、＋`Catalog.view_through`、＋`Catalog.display_reached`、`Catalog.display_complete` |
| REQ-03 の 6 | 抽出した宣言は、どれも、内容か、名前と場所が示され、黙って省かれない | 8 | 覆っている | 利用シーンを書いた | 証明済み | 要件から参照されるかどうかは、コンパイルされた形で決める。 | `Catalog.display_complete`、＋`Catalog.display_reached` |
| REQ-03 の 7 | 要件に挙げた命題は、条件を直接述べる命題か、補助定理かの、どちらか一方に表示される | 9 | 覆っている（限界あり） | 利用シーンを書いた | 証明済み |  | `Catalog.GeneralItem.direct_or_supporting`、`Catalog.GeneralItem.supporting_not_direct` |
| REQ-03 の 8 | 目的のツリーと要件の一覧に構造上の問題が報告されないなら、識別子は一意で、どの目標も根に届き、参照はただ 1 つの要件を指す | 10 | 覆っている | 利用シーンを書いた | 証明済み |  | `Catalog.outline_wellformed` |
| REQ-03 の 9 | 要件の表示は、要件と Lean の宣言だけで決まり、検証の結果にも実装の指定にも左右されない | 11 | 不足（小） | ページの並びが索引の要件とちょうど同じであることを証明した | 証明済み |  | ＋`Catalog.display_pages` |
| REQ-03 の 10 | 保存された検証結果が「記録された識別がすべて一致する」と表示されるのは、比べる識別のすべてが両方にあり、すべて等しいときだけである | 13 | 覆っている | 条件を直接述べない定理を外した。説明を直した | 証明済み |  | `Verify.Saved.corresponds_iff`、`Verify.Saved.needsReverification_iff`、`Verify.Saved.missing_not_corresponds` |
| REQ-03 の 11 | 題名や説明などの表示用の情報だけの変更では再検証を求めず、表示用の情報を比べないことによって、別の対象の結果を現在の対象の結果として示すことも無い | 無し | ― | 新しい条件。14 回目の指示の決定を形式化した | 証明済み | 技術的な説明の初めの文を、仕様の識別と、文、前提、実装の識別のすべてについてまとめて述べる 1 つの命題は無い。 | ＋`Verify.Saved.corresponds_same_object`、＋`Verify.Saved.corresponds_compiled`、＋`Verify.Saved.reading_not_corresponds`、＋`Spec.specificationIdentity_same`、＋`Spec.specificationIdentity_display`、＋`Spec.specificationIdentity_unformalized`、＋`Verify.outcome_formalized`、＋`Verify.Saved.files_differ` |
| REQ-03 の 12 | 保存した結果は、命題ごとに属する条件を記録し、別の条件に移った命題、位置だけが変わった条件、文が変わった条件を見分ける | 無し | ― | 新しい条件。条件の移動・並べ替え・言い換えを見分ける形にした | 証明済み | 条件の位置と文の両方が変わったときは、別の条件に移ったものとして示す（前に条件を加えて文も直した場合と、命題の無かった条件へ移した場合は、見分けられない）。 | ＋`Verify.propositionTexts_place`、＋`Verify.Status.changeOf_moved`、＋`Verify.Status.changeOf_none`、＋`Verify.Status.changeOf_cases`、＋`Spec.specificationTree_arrangement`、＋`Verify.Status.PresentProp.of_withoutDisplay` |
| REQ-03 の 13 | 現在の対象と一致しない保存結果も、記録された要件ごとに、過去の記録として示し、ほかの要件の変更によって失われない | 無し | ― | 新しい条件。14 回目の指示の決定を形式化した | 証明済み | 通常に終わらなかった実行の結果からは作らない。 | ＋`Verify.Status.recordedRequirement_own`、＋`Verify.Status.recordedRequirement_records`、＋`Verify.Status.recordedRequirement_whole` |
| REQ-03 の 14 | 要件と条件の証明状況は、記録された命題の結果から決まった規則で集約し、命題の無い条件がある要件を「証明済み」とは示さない | 14 | 不足（小） | 定理を加えた。説明を直した | 証明済み |  | `Verify.Status.requirementStatus_proved_iff`、`Verify.Status.requirementStatus_provedWithUnformalized_iff`、`Verify.Status.requirementStatus_notProved_iff`、`Verify.Status.requirementStatus_counterexample_iff`、`Verify.Status.requirementStatus_unformalized_iff`、`Verify.Status.breakdown_total`、`Verify.Status.statesOf_incomplete`、`Verify.Status.verdictFor_matches`、＋`Verify.Status.assumptionsMatch_run`、`Verify.Status.statesOf_recorded`、`Verify.Status.requirementState_conditions`、＋`Verify.Status.PresentProp.of_withoutDisplay`、`Verify.Status.premisesUse_recorded` |
| REQ-03 の 15 | 目的・目標・手段には状況を持たせず、下にある条件を状況ごとに 1 度ずつ数えるだけである | 15 | 不足（小） | 条件の文を直した。定理を加えた | 証明済み |  | `Verify.Status.goalBreakdown_total`、`Verify.Status.goalBreakdown_dup`、＋`Verify.Status.goalBreakdown_unknown`、`Verify.Status.presentKnown_corresponds`、`Verify.Status.stateOf_present` |
| REQ-03 の 16 | 概要で「形式化されたすべての条件を証明済み」と示すのは、現在の対象についての成立した検証結果で、すべての命題が証明済みのときだけである | 無し | ― | 新しい条件。14 回目の指示の決定を形式化した | 証明済み | 形式化していない条件が残っていても、この文は示される。 | ＋`Verify.Status.headline_allProved`、＋`Verify.Status.statesOf_whole`、＋`Viewer.headline_sign`、＋`Viewer.headline_there` |
| REQ-03 の 17 | 実行環境について確認することは、報告が挙げる前提のどれも漏らさず、同じことは 1 つにまとめて示される | 無し | ― | 新しい条件。同じ事実を 1 つにまとめても、どの前提も落ちないことを証明した | 証明済み | 項目の文は、もとの前提の文を組み立てているのと同じ一覧（Flowtract.Ask）から書く。 | ＋`Verify.ModelConditions.itemsOf_covers`、＋`Verify.ModelConditions.itemsOf_once`、＋`Verify.Status.targetJson_conditions`、＋`Verify.ModelConditions.Item.textJa_said`、＋`Verify.ModelConditions.reading_known`、＋`Verify.ModelConditions.closure_known`、＋`Verify.reading_listed`、＋`Viewer.environment_there` |
| REQ-03 の 18 | 前提が証明に使われたかどうかは、命題ごとにも概要でも示し、使われていない前提を、外部で確認する前提に混ぜない | 無し | ― | 画面について、使われ方の表示と、使われていない前提を別の表に置くことを、Lean の定義と定理にした | 一部を証明済み | 使われていないことは、その前提が不要であることも、成り立つことも意味しない。 | ＋`Viewer.use_said`、＋`Viewer.uses_differ`、＋`Viewer.unused_apart` |
| REQ-03 の 19 | 通常に終わらなかった保存済みの実行からは証明状況を示さず、終わり方の種類として示す | 16 | 覆っている | 利用シーンを書いた | 証明済み | 保存した結果が現在の対象についてのものかどうか（来歴）を、証明状況とは別の軸に、何を比べたかとともに示すことは、画面の側で行う。 | `Verify.Status.statesOf_anomaly`、`Verify.Status.runKind_normal_iff`、`Verify.Status.runKind_five` |
| REQ-03 の 20 | 保存された検証結果として読むのは、知っている形式と版の、矛盾の無い文書だけである | 17 | 不足（小） | 説明を直した | 証明済み |  | `Verify.Saved.read_accepted`、`Verify.Saved.consistent_expected`、`Verify.Saved.verifyConditions_order` |
| REQ-03 の 21 | `verify` には、保存された検証結果を読む場所を指すオプションが無い | 18 | 覆っている（限界あり） | 利用シーンを書いた | 証明済み | 命題が述べるのは、コマンドラインについての事実だけである。 | `Verify.Saved.no_input_of_verify` |
| REQ-03 の 22 | 比較は、比較対象が与えられたときだけ、与えられた 2 つの集合について行う | 19 | 不足（小） | 定理を加えた。条件を直接述べない定理を外した。説明を直した | 証明済み |  | ＋`Catalog.display_comparison` |
| REQ-03 の 23 | 検証が成立したとき、カタログに表示される命題は、表示される前提のもとで証明された命題である | 20 | 不足（大） | 終了コード 0 と表示される命題を結ぶ定理を加え、述べる範囲を書いた | 一部を証明済み |  | ＋`Verify.shown_is_proved` |
| REQ-03 の 24 | カタログは、AI・サーバー・証明を使わずに、同じ入力から同じ内容の、1 つの自己完結した HTML として生成される | 21 | 未形式化。実装の検査 | 説明を直した。確かめ方を書いた | 実装に依存（機械の検査） | ファイルを作って画面に描く、生成器とブラウザーの動作についての条件である。 | 無し |

### REQ-04

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-04 の 1 | 証明目標は、種類・対象・実装の版・命題の文・前提を決める | 1 | 覆っている | 利用シーンを書いた | 証明済み |  | `genGoal_inj` |
| REQ-04 の 2 | 証明目標は、どの意味論のもとで述べられたかを、機械的に計算したダイジェストで識別し、別の意味論のもとで作られた証拠を、現在の意味論についての証明として数えない | 2 | 不足（小） | 説明を直した | 証明済み | 製品の証拠は、証明目標も、意味論の識別も宣言しない。 | ＋`Verify.established_same_semantics`、`other_semantics_not_proved`、`declaredGoalMismatch_otherSemantics_iff` |
| REQ-04 の 3 | 意味論のダイジェストの対象は、証明目標の意味を定める宣言と、そこから参照をたどって届くすべての宣言の内容であり、対象の外の変更では値が変わらない。対象が違えば値が違うことは、要約関数が衝突しないという仮定のもとでだけ述べる | 3 | 覆っている（限界あり） | 説明を直した | 証明済み |  | `SemanticsDigest.closure_covers`、`SemanticsDigest.closure_stable`、`SemanticsDigest.digest_stable`、`SemanticsDigest.digest_sensitive`、`SemanticsDigest.digest_eq_same_semantics`、`SemanticsDigest.missing_root_no_digest` |
| REQ-04 の 4 | 検証が成立するのは、どの命題についても、今回の実行で生成した証明目標を証明すると今回確かめた定理があるときだけである | 4 | 不足（大） | 検証の成立から、受理された証拠を引く定理を加えた | 証明済み |  | ＋`Verify.established_accepted` |
| REQ-04 の 5 | 別の実装の版についての証拠だけでは、検証は成立しない | 5 | 不足（小） | 検証の成立から、受理された証拠を引く定理を加えた | 証明済み |  | ＋`Verify.unaccepted_not_established`、`stale_rejected` |
| REQ-04 の 6 | 成立する検証に、以前の実装について書いた証明が証拠として残っていても、検証は成立したままである | 6 | 不足（大） | 製品の証拠に合わせて言い換え、余分な証明が成立を妨げないことを証明した | 証明済み | プロジェクトがビルドできることが前提である。 | ＋`Verify.extra_proof_no_harm` |
| REQ-04 の 7 | 仕様のどの命題にも当たらない証拠を 1 つでも含む依頼は、検証が成立しない | 7 | 覆っている | 利用シーンを書いた。C3-5 で、同じ意味の REQ-14 の旧条件 5 を統合した | 証明済み |  | `unmatched_evidence_rejected`、＋`unmatched_nil_iff`、＋`established_no_unmatched`、＋`unmatched_unusable` |
| REQ-04 の 8 | 検証が成立したなら、仕様のどの命題にも、今回の検証の来歴を持ち、今回生成される証明目標を宣言する証拠がある | 8 | 覆っている（限界あり） | 検証の成立から、受理された証拠を引く定理を加えた | 証明済み |  | `proved_evidence_bound`、＋`Verify.established_accepted` |
| REQ-04 の 9 | 検証が成立したなら、検証した仕様の内容は、入力の仕様の本文にあるものと同じである | 9 | 不足（大） | 入力の本文が同じであることに言い換え、カーネルによる確認の定理を挙げた | 証明済み |  | ＋`Verify.verified_systems`、＋`Verify.established_certified`、＋`Spec.systemsTree_injective`、`spec_difference_rejected`、`unread_spec_rejected` |
| REQ-04 の 10 | 証拠の来歴の記録を書き換えても、証明の判定は変わらない | 10 | 文の問題 | 説明を直した | 証明済み |  | `verdict_ignores_binding`、`rebinding_cannot_forge` |

### REQ-05

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-05 の 1 | 受け付けるのは整った入力だけで、受け付けた内容は与えられたとおりである | 1 | 不足（小） | 説明を直した | 一部を証明済み | 操作 docs、docs-site、setup のコマンドラインは、Rust のプログラムが別に読む（REQ-22）。 | `Cli.parse_ok_iff` |
| REQ-05 の 2 | 未知の操作と未知のオプションは拒否する | 2 | 不足（小） | 説明を直した | 一部を証明済み | 操作 docs、docs-site、setup のコマンドラインは、Rust のプログラムが別に読む（REQ-22）。 | `Cli.unknown_operation_rejected`、`Cli.unknown_option_rejected` |
| REQ-05 の 3 | 受け付けた呼び出しでは、1 つのオプションの値は 1 つである | 3 | 不足（小） | 説明を直した | 一部を証明済み | 操作 docs、docs-site、setup のコマンドラインは、Rust のプログラムが別に読む（REQ-22）。 | `Cli.value_unique` |
| REQ-05 の 4 | 検証対象の名前は、ちょうど 1 つのノードを指すときだけ受け付け、あいまいな名前は、すべての候補を示して断る | 4 | 覆っている | 条件の文を直した。定理を加えた | 証明済み |  | `Cli.resolveTarget_unique`、＋`Cli.resolveTarget_refused` |
| REQ-05 の 5 | 要件検証は、Lean のプロジェクト、コンパイル成果物、検証対象の 3 つが指定されたときだけ受け付ける | 5 | 不足（小） | 文を、命題が述べる範囲に合わせた | 証明済み |  | `Cli.compiled_artifacts_named`、＋`Cli.verify_names_artifacts` |

### REQ-06

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-06 の 1 | 抽出した内容は、整合しているときだけ受け付け、補修しない | 1 | 覆っている | 利用シーンを書いた | 証明済み |  | `Adapter.normalize_ok_iff` |
| REQ-06 の 2 | テーブル・ビュー・マテリアライズドビュー・増分更新・操作のノードでコンパイル済み SQL の無いもの（プログラムが作るテーブルを除く）と、行き先の無い依存は拒否する | 2 | 覆っている | 利用シーンを書いた | 証明済み |  | `Adapter.missing_sql_rejected`、`Adapter.dangling_dependency_rejected` |
| REQ-06 の 3 | 依存閉包の検査に通ったなら、閉包は最終テーブルから到達できる上流とちょうど一致し（不足も余分も無い）、循環・曖昧さが無い | 3 | 不足（小） | 定理を加えた。説明を直した | 証明済み |  | `Dependency.checkClosure_closed`、`Dependency.checkClosure_reachable`、`Dependency.checkClosure_acyclic`、`Dependency.checkClosure_refs`、`Dependency.checkClosure_unique_names`、＋`Dependency.checkClosure_disjoint` |
| REQ-06 の 4 | 検証は、成果物の読み取りが答えを届け、その依存閉包が成果物の依存グラフの上で検査に通った変換の上でだけ行われ、成立した結果は、実装の識別に結びついている | 5 | 不足（大） | 文を、命題が述べる範囲に合わせた | 証明済み | 書き込みが不可分であることは、成果物に書かれておらず、読み取らない。 | ＋`Translate.step_closure`、＋`Translate.step_closure_exact`、`verify_version_sound`、＋`Verify.verified_run` |
| REQ-06 の 5 | 検証が成立したなら、閉包のどのノードの処理も、依存グラフでそのノードの依存先として宣言されたテーブルだけを外から読む。自分のテーブルの更新前の状態を読めるのは、前の内容を持ち越すノード（増分更新のノードと、自分のテーブルを持ち越す操作）の更新の処理だけである（自分の書くテーブルを、過去の時点を指定して読むことを除く） | 6 | 不足（大） | 読むテーブルがすべて宣言され、宣言された依存が自分自身でなく前に並ぶことを証明した。読まない依存の宣言は、18 回目の指示に合わせて許した。19 回目の指示の作業で、条件の文を書き直した。20 回目の指示の作業で、条件の文を書き直した | 証明済み | ノードが、自分の書くテーブルを、過去の時点を指定して読むこと（`FOR SYSTEM_TIME AS OF`）だけは、この条件の対象に含めない。 | ＋`Translate.step_reads_declared`、＋`Translate.step_names_written`、＋`Translate.step_dependencies_refused`、`verify_reads_declared`、＋`Verify.delivered_accepted` |
| REQ-06 の 6 | グラフを読めない成果物、閉包の識別子が合わない依頼、欠落または拒否された成果物では、検証が成立しない | 7 | 不足（大） | 定理を加えた。説明を直した | 証明済み |  | ＋`Translate.refused_reading_never_translated`、`missing_graph_rejected`、`closure_mismatch_rejected`、`Adapter.rejected_artifact_blocks_verification` |
| REQ-06 の 7 | 正規化は、読み取ったノードの種別・依存先・意味を定めていない宣言された機能を、落とさず書き換えず、SQL の中の参照は SQL の解析がそのノードのコンパイル済み SQL から見つけたものとし、ノードの識別値を、種別・作成の SQL・増分更新の宣言・意味を定めていない宣言された機能・実行の種類ごとに送る SQL・契約の列を合わせた定義から計算する | 8 | 覆っている | 利用シーンを書いた。19 回目の指示の作業で、条件の文を書き直した | 証明済み | 製品の変換について命題が述べるのは、依存先と、意味を定めていない機能が無いことである。 | `Adapter.normalize_nodes`、＋`Adapter.normalize_keeps`、＋`Translate.step_reads_declared`、＋`Translate.step_closure` |
| REQ-06 の 8 | 増分更新のノードは、増分更新の宣言がコンパイル済みの増分クエリとともにそろっているときだけ受け付け、欠けているものを補わない | 9 | 覆っている | 利用シーンを書いた | 証明済み |  | `Adapter.incrementalProblem_none_iff`、`Adapter.incomplete_incremental_rejected`、`Adapter.normalize_incremental_delivered` |
| REQ-06 の 9 | 読み取りの規則は、作成のクエリ、増分クエリ、全件更新のクエリ、更新の宣言、宣言された依存先を、成果物の JSON の値から決まった規則で読み取り、推測で補わない。モデルやアクションの節の要素は、ふつうの実行で何も作らないものと、入力テーブルとして読むもののほかは、どれも落とさない | 10 | 不足（小） | 説明を直した。19 回目の指示の作業で、条件の文を書き直した。20 回目の指示の作業で、条件の文を書き直した | 証明済み | 渡された変換のノードが、成果物のどれかの要素から読み取ったものであることは、step_entries が述べる。 | ＋`Translate.step_entries`、`Adapter.Dataform.table_read`、`Adapter.Dataform.actions_read`、＋`Adapter.Dataform.step_disabled`、＋`Adapter.Dataform.steps_handed_over`、`Adapter.Dbt.node_read`、＋`Adapter.Dbt.snapshot_read`、`Adapter.Dbt.entries_read`、＋`Adapter.Dbt.dependency_kept`、＋`Adapter.Dbt.ephemeral_problem_unsupported`、＋`Adapter.Dbt.function_problem_unsupported`、＋`Adapter.pointer_taken_unsupported` |
| REQ-06 の 10 | 誤りを報告しているコンパイル結果、--empty を付けた・別のコマンドの・別の実行の・SQL を変えうる引数を付けたコンパイル結果、同じコンパイル結果を 2 つの役割で渡したもの、全件更新の指定の記録が役割に合わないコンパイル結果は、使えないとし、操作 read は「入力が使えない」（終了コード 3）で終わる | 11 | 不足（大） | 説明を直した | 証明済み | dbt の、コンパイル済みのファイルと compiled_code の一致（compiled_path は区切りと「.」だけの区切りを正規化して比べ、「..」は解決しない）、空のコンパイル済みコード、全件更新のコンパイル結果にコードが無い増分更新のモデルの検査は定義（compiledOf、Dbt.malformed）にあり、個別の命題にはしていない。 | `Adapter.Dataform.graph_errors_unusable`、`Adapter.Dbt.run_unusable`、＋`Adapter.Dbt.failed_unusable`、`Adapter.malformed_unusable`、`Adapter.Dbt.wrong_role_unusable` |
| REQ-06 の 11 | 渡された変換のもとになったのは、使えるコンパイル結果だけである。dbt では、どれも役割に合った 1 回の dbt compile の結果で、同じプロジェクトの、同じ設定での、別々の実行のものであり、Dataform では、誤りの報告が無く、名前をプロジェクトから書いた文書である | 無し | ― | 対応範囲を広げるために加えた | 証明済み | 作成の状態のものと増分の状態のものを取り違えても、記録からは分からない。 | ＋`Translate.step_compile_results`、＋`Adapter.delivered_usable`、＋`Adapter.Dbt.read_usable`、＋`Adapter.Dataform.read_usable` |
| REQ-06 の 12 | 宣言された依存を順に並べられたなら循環は無く、循環のある成果物は、読み取りの時点で受け付けない | 12 | 覆っている | 利用シーンを書いた | 証明済み |  | `Adapter.dependencyOrder_sound`、`Adapter.ordered_acyclic`、`Adapter.normalize_acyclic` |
| REQ-06 の 13 | 読み取りの時点での対象の名前の解決は、検証のときと同じ結果を与え、対象の依存閉包（宣言された依存の上）は、検査に通ったものだけを返す | 13 | 覆っている | 利用シーンを書いた | 証明済み |  | `Adapter.resolveTarget_toGraph`、`Adapter.targetClosure_sound` |
| REQ-06 の 14 | 操作 read が終了コード 0 で終わるのは、コマンドラインが確認を通り、成果物が見分けられて読み取られ、読み取りが全面的に受け付けられたときだけである | 14 | 覆っている | 利用シーンを書いた | 証明済み |  | `Adapter.read_exit_zero_iff`、`Adapter.judge_delivered`、`Adapter.read_delivered` |
| REQ-06 の 15 | 対象の依存閉包の外にあって対応しているノードでないもの（フック、テストなど）と、閉包の外のノードがクエリのほかに実行する SQL（操作の SQL を含む）と、閉包の外のテーブルを作るプログラムは、すべて一覧に挙がる | 15 | 覆っている | 変更なし。19 回目の指示の作業で、条件の文を書き直した。20 回目の指示の作業で、条件の文を書き直した | 証明済み | 一覧は、閉包の中のテーブルに「書き込まない」と言えないものの一覧であり、「書き込む」ものの一覧ではない。 | `Adapter.outsideUnanalysed_complete` |
| REQ-06 の 16 | ノードがクエリのまわりで送る SQL は、成果物に書かれた文字列（dbt のフックでは、その中の `{{ this }}`、`ref`、`source` をテーブルの名前に、`target`、`model`、`invocation_id` を値に置き換えたもの）で、書かれた順に、本体の文の前か後に置かれる | 無し | ― | 新しい条件。クエリの前後に送る SQL を読むために加えた（19 回目の指示の作業） | 証明済み | 載らないフックは、空白だけのものと、dbt が実行しないものである。 | ＋`Adapter.Dataform.sends_written`、＋`Translate.step_layout`、＋`Adapter.Dbt.sends_written`、＋`Adapter.Dbt.creation_job_written`、＋`Adapter.Dbt.hooks_kept`、＋`Adapter.jobs_texts`、＋`Translate.step_around`、＋`Translate.step_entries`、＋`Translate.step_passed`、＋`Adapter.hookText_verbatim`、＋`Adapter.hookText_rendered`、＋`Adapter.Dbt.hook_names_dependency`、＋`Adapter.Dbt.unwritable_setting_unsupported`、＋`Adapter.Dbt.repeated_query_unsupported` |
| REQ-06 の 17 | ツールが自分の文にそのまま書き込む設定の文字列は、前後の括弧や引用符を閉じず、新しい文を始めない。そうでなければ、そのノードは対応範囲外になる | 無し | ― | 新しい条件。設定の文字列が、書き込まれた場所を終わらせて別の文を足せる形を断るようにした | 一部を証明済み | 渡された変換の、依存閉包のノードについての命題（step_texts）が述べるのは、Dataform の uniqueKey から additionalOptions までと、dbt の更新の宣言、強制される契約の列の名前と型、OPTIONS に書かれる設定、関数である。 | ＋`GoogleSql.Lex.stands_alone`、＋`Adapter.accepted_texts_alone`、＋`GoogleSql.Lex.alone_values`、＋`Adapter.option_labels_apart`、＋`Adapter.quoted_once`、＋`Adapter.Dataform.written_text_unsupported`、＋`Adapter.Dataform.clause_text_unsupported`、＋`Adapter.Dataform.option_text_unsupported`、＋`Adapter.Dbt.written_text_unsupported`、＋`Adapter.Dbt.option_unsupported`、＋`Adapter.Dbt.contract_text_unsupported`、＋`Adapter.Dbt.constraint_unsupported`、＋`Adapter.quoted_body`、＋`Adapter.Dbt.function_texts_alone`、＋`Adapter.Dbt.function_problem_unsupported`、＋`Adapter.Dbt.grants_plain`、＋`GoogleSql.Tree.grantRefusal_plain`、＋`Adapter.Dbt.supported_kinds`、＋`Adapter.Dataform.supported_kinds`、＋`Translate.step_texts` |
| REQ-06 の 18 | 結果は変えないが、成果物の外の事実に依る設定があれば、そのノードの名前と確認する事実を、警告として挙げる | 無し | ― | 新しい条件。設定を 4 つに分類したことに伴って加えた（19 回目の指示の作業） | 証明済み | dbt についての定理（Dbt.premise_warned）は、対応している種別のノードについてのものである。 | ＋`Adapter.premise_listed`、＋`Adapter.Dataform.premise_warned`、＋`Adapter.Dataform.action_premise_warned`、＋`Adapter.Dataform.filter_reader_warned`、＋`Adapter.Dbt.premise_warned`、＋`Adapter.Dbt.snapshot_warned`、＋`Translate.step_warned` |
| REQ-06 の 19 | 公式文書と、渡された SQL と設定から決まることは、外部で確認する前提にしない | 無し | ― | 対応範囲を広げるために加えた。20 回目の指示の作業で、条件の文を書き直した | 一部を証明済み | 題名の「決まることは、前提にしない」という一般のことには、命題が無い。 | ＋`GoogleSql.Tree.roundingNotes_iff`、＋`GoogleSql.Tree.rounded_once`、＋`GoogleSql.Tree.altered_rounds`、＋`Translate.step_layout`、＋`Translate.Script.Ends.laid`、＋`Translate.step_filter`、＋`Translate.step_open_inputs`、＋`Translate.open_through_view`、＋`Translate.step_flag_warned`、＋`GoogleSql.Tree.Scan.pruned_filter`、＋`GoogleSql.Tree.Expr.prunes_or`、＋`Translate.step_collation`、＋`Translate.step_premises_kept` |
| REQ-06 の 20 | LIKE、COPY、CLONE の元のテーブルをパイプラインのノードが作るなら、新しいテーブルが引き継ぐものを持たないことは変換が確かめ、外部で確認する前提にするのは、パイプラインの外のテーブルについてだけである | 無し | ― | 新しい条件。プロジェクトから分かることを、外部で確かめる前提から外した | 証明済み | 文に書かれた元が調べられることは、宣言については step_copied が述べる。 | ＋`Translate.step_taken`、＋`Translate.step_needs`、＋`Translate.step_copied`、＋`GoogleSql.Tree.item_source`、＋`GoogleSql.Tree.item_borrows`、＋`Translate.taken_sound`、＋`Translate.taken_columns`、＋`Translate.taken_filter`、＋`Translate.needs_sound`、＋`GoogleSql.Tree.altered_taken`、＋`GoogleSql.Tree.created_needs`、＋`GoogleSql.Tree.optioned_needs` |
| REQ-06 の 21 | GRANT と ALTER が、対象を、プロジェクトから分かる種類と違う種類で呼ぶなら、変換は断る | 無し | ― | 新しい条件。種類の合わない GRANT と ALTER を、読み飛ばさずに断るようにした | 証明済み |  | ＋`Translate.step_kinds`、＋`Translate.step_rights`、＋`GoogleSql.Tree.item_object`、＋`GoogleSql.Tree.commands_named`、＋`Translate.kinds_sound` |
| REQ-06 の 22 | 契約が答える呼び出しは、依存閉包の文が定義する、本体を読める関数や、手続きのものではない | 無し | ― | 新しい条件。独立レビューが見つけた、定義のある関数に契約が答える取り違えを、断るようにした | 一部を証明済み | 本体を読めない関数（SQL でない言語など）には、契約を使える。 | ＋`Translate.step_answered`、＋`Translate.contract_apart`、＋`Translate.one_spelling`、＋`GoogleSql.mayName_iff` |
| REQ-06 の 23 | 分割とクラスタ化が変わるために必ず失敗すると分かる CREATE OR REPLACE TABLE と ALTER TABLE は、変換が断る | 無し | ― | 新しい条件。独立レビューが見つけた、必ず失敗する ALTER TABLE を断るようにした | 一部を証明済み | BigQuery が受け付ける文も断ることがある。 | ＋`Translate.step_split`、＋`GoogleSql.Tree.replaced_split`、＋`GoogleSql.Tree.altered_split`、＋`GoogleSql.Tree.first_split`、＋`Translate.step_forms`、＋`GoogleSql.Tree.item_forms`、＋`Adapter.creation_stored`、＋`Translate.step_asked`、＋`Translate.step_replaced` |
| REQ-06 の 24 | 読み取りの規則に渡る JSON の値は、成果物のファイルの内容と一致する | 16 | 未形式化。分ける | 確かめられる 1 つの条件に書き直し、列の名前の部分を分けた | 実装に依存（機械の検査） | ファイルを読んで JSON の値にする処理は、形式仕様の外のプログラムである。 | 無し |
| REQ-06 の 25 | 実行時にコンパイルされるテーブルは、成果物の全体を拒否せずに、通常のテーブルならプログラムが作るテーブルとして、ほかなら対応範囲の外にあるノードとして読み取る。必要なコンパイル結果が与えられていない dbt の増分更新のモデルは、増分更新のノードとして読み取らず、それを依存閉包に含む対象は「入力が使えない」（終了コード 3）で終わる。どちらも、クエリを推測で補わない | 17 | 不足（小） | 依存閉包のノードから終了コード 3 までを、1 つの定理で結んだ | 証明済み |  | ＋`Adapter.Dataform.jit_table_read`、`Adapter.Dataform.jit_unsupported`、＋`Adapter.Dataform.atRun_other`、`Adapter.Dbt.incremental_without_result_missing`、`Adapter.Dbt.incremental_without_refresh_missing`、`Adapter.missing_result_unusable`、＋`Adapter.missing_result_judged` |
| REQ-06 の 26 | 調べた版でない成果物は、構造を解釈できるときに限り、「互換性を仮定しているが、確認していない」という警告とともに読み取り、版を来歴として残す | 18 | 不足（小） | dbt でも、版の番号だけでは断らないことを証明した | 証明済み |  | `Adapter.Dataform.unconfirmed_version_warned`、＋`Adapter.Dataform.version_warning_whole`、＋`Adapter.Dbt.unconfirmed_version_warned`、＋`Adapter.Dbt.version_warning_whole`、＋`Translate.step_version_told` |
| REQ-06 の 27 | 操作 read の終了コード 0 は、読み取りが成功したことを表し、検証が成立したことを表さない。答えは、そのことを最初の文で述べ、外部で確認する前提と警告を挙げる | 19 | 未形式化。いま証明できる | 定理を加えた。説明を直した | 証明済み |  | ＋`Adapter.deliveredMessage_first`、＋`Adapter.readAnswer_never_verifies`、＋`Adapter.noInterference_listed` |
| REQ-06 の 28 | Dataform の成果物は、ツールの版の番号の値だけを理由に拒否しない | 18 | ― | 分けてできた条件 | 証明済み | 数字を 1 つも含まない値は、版が書かれていないものとして扱い、使えないとする。 | ＋`Adapter.Dataform.version_alone_accepted` |
| REQ-06 の 29 | dbt の成果物は、dbt の版の番号の値だけを理由に拒否せず、版の番号を変えて加わる拒否の理由は、規則の知らないキーだけである | 18 | ― | 分けてできた条件。dbt でも、版の番号だけでは断らないことを証明した。19 回目の指示の作業で、条件の文を書き直した | 証明済み | 系列（1.x か、ほかか）が変わるときに読み取りの全体が変わらないことは、知らないキーが無い場合についてだけ述べる。1.x の新しい版が加える設定は、プロジェクトのキーと見分けられず、警告になる。 | ＋`Adapter.Dbt.version_alone_accepted`、＋`Adapter.Dbt.version_changes_only_unknown_keys`、`Adapter.Dbt.custom_key_warned` |
| REQ-06 の 30 | dbt のシードは、スキーマを宣言する入力テーブルとして扱う。宣言が成果物と食い違えば変換を渡さず、行がファイルから読み込まれたものであることを、必ず、外で確認する事実として挙げる | 無し | ― | 対応範囲を広げるために加えた | 証明済み | 食い違いとして調べるのは、宣言にある列である。 | ＋`Adapter.Dbt.seed_read`、＋`Translate.step_seed_declared`、＋`Translate.step_input_warned`、＋`Translate.step_covered_input_warned`、＋`Adapter.Dbt.seed_problem_unsupported`、＋`Adapter.Dbt.snapshot_seed_unsupported` |
| REQ-06 の 31 | Dataform の無効なテーブルは、スキーマを宣言する入力テーブルとして扱い、外で確認する事実を、必ず挙げる。成果物にあるそのクエリは使わない | 無し | ― | 対応範囲を広げるために加えた | 証明済み | 無効なビューと、出力を持つ無効な操作は断る。 | ＋`Adapter.Dataform.resting_read`、＋`Adapter.Dataform.resting_expiry_refused`、＋`Translate.step_input_warned`、＋`Translate.step_covered_input_warned` |
| REQ-06 の 32 | dbt の増分モデルと snapshot の更新の文は、dbt が pre-hook の後に読む、対象のテーブルの列で書く。その列の名前が、作成の後のテーブルのものと違うか、copy_partitions の複製の元の列が対象の列と違えば、変換は断る | 無し | ― | 新しい条件。独立レビューが見つけた誤った受け入れ（pre-hook が列を変える増分モデル）を断るようにした | 証明済み | copy_partitions のほかで比べるのは名前だけで、型と順序は比べない。 | ＋`Translate.step_columns_read`、＋`Translate.step_copy_split`、＋`Adapter.jobs_earlier` |

### REQ-07

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-07 の 1 | 渡された形式モデルについて証明したことは、この実行の SQL の解析木が表すパイプラインの、許されるどの実行でも成り立つ | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業） | 証明済み | エラーの無い実行があることは、この条件は述べない。 | ＋`Translate.step_preserved`、＋`Translate.step_statements`、＋`Translate.step_run`、＋`Translate.step_converts`、＋`GoogleSql.Tree.script_nodes`、＋`Translate.Jobs.reads`、＋`Translate.Jobs.nodes`、＋`GoogleSql.Tree.item_inner`、＋`GoogleSql.Tree.item_written`、＋`Translate.step_calls_mean`、＋`Translate.casts_plain`、＋`Translate.origin_holds`、＋`Translate.named_origin_holds`、＋`GoogleSql.Tree.callDepends_documented`、＋`GoogleSql.Tree.item_inner_called` |
| REQ-07 の 2 | 形式モデルを書かれたとおりに実行して得られる結果は、SQL の解析木の意味でも許される結果である | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業） | 証明済み | 条件を早く評価する実行の結果については述べない。 | ＋`Translate.step_realized` |
| REQ-07 の 3 | SQL の途中の計算が失敗しうるとき、形式モデルも失敗を許す | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業） | 証明済み |  | ＋`GoogleSql.Core.Rel.fault_permitted`、＋`GoogleSql.Core.Rel.combine_errs`、＋`GoogleSql.Core.Closure.Holds.no_fault` |
| REQ-07 の 4 | 意味も契約も無い関数の呼び出しは、変換されない | 2 | 不足（小） | 定理を加えた。説明を直した | 証明済み | step_calls_known の「意味を与える」は、変換が、その呼び出しを、契約なしで、形式モデルの式か集約か窓の計算に直したことである。 | ＋`Translate.step_checked`、＋`Translate.step_contracts`、＋`Translate.step_calls_known` |
| REQ-07 の 5 | SQL ではなくプログラムが作るテーブルは、そのテーブルを相手とする外部契約があるときにだけ変換され、プログラムの中身からは何も結論しない | 無し | ― | 対応範囲を広げるために加えた | 証明済み | 対応するのは、dbt の Python のモデルのうち materialized が table のもの、materialized が dbt 自身のものでない SQL のモデル、Dataform の実行時にコンパイルされる通常のテーブルである。 | ＋`Adapter.Dataform.jit_table_read`、＋`Adapter.Dbt.program_table_read`、＋`Adapter.Dataform.jit_key_unsupported`、＋`Adapter.Dbt.program_key_unsupported`、＋`Adapter.definition_external`、＋`Translate.queryOf_sql`、＋`Translate.queryOf_contract`、＋`Translate.queryOf_missing`、＋`Translate.queryOf_code`、＋`Translate.step_external`、＋`Translate.step_hands` |
| REQ-07 の 6 | 宣言した外部の処理の契約は、その関数の呼び出しにだけ使われ、Flowtract が意味を与えている GoogleSQL の関数や、別の宣言と取り違えられない | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業） | 証明済み | 名前の書き方は、渡された変換の、問い合わせ 1 つで作るどのノードについても step_query_names が、前後に実行する文と増分更新の文については step_names_clear が述べる。 | ＋`Translate.extern_registered`、＋`Translate.tvf_registered`、＋`Translate.context_unique`、＋`Translate.meant_no_contract`、＋`Translate.externs_not_builtin`、＋`GoogleSql.Tree.order_ok`、＋`GoogleSql.Tree.read_names`、＋`Translate.step_query_names`、＋`Translate.step_names_clear` |
| REQ-07 の 7 | スクリプトが作る JavaScript の一時的な関数は、そのノード、名前、本体、型についての契約が宣言されているときだけ受け付けられ、その契約の相手の呼び出しとして扱われる | 無し | ― | 対応範囲を広げるために加えた | 証明済み | 関数の定義に、決定性の指定、OPTIONS、型の無い引数があれば断る。 | ＋`GoogleSql.Tree.coded_accepted`、＋`Translate.code_declared`、＋`Translate.step_coded` |
| REQ-07 の 8 | Flowtract が加える前提は、証明の対象に入るものと過不足なく同じで、どれも、もとになったノードとともに示される | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業） | 証明済み | ここで言う前提は、大きさについてのものである。 | ＋`Translate.Delivered.premises_kinds`、＋`Translate.Delivered.premises_origin`、＋`GoogleSql.Core.Stages.sizes_all` |
| REQ-07 の 9 | 型検査は健全で、変換した形式モデルのどの問い合わせにも、示した列の型が付く | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業） | 証明済み |  | ＋`GoogleSql.Core.Expr.eval_typed`、＋`GoogleSql.Core.Rel.answer_typed`、＋`Translate.step_checked`、＋`Translate.Delivered.Fit.wellTyped`、＋`Verify.run_errors_of_sql` |
| REQ-07 の 10 | 値の意味論が扱わない型の列の中身は、変換が受け付けた文の結果に影響しない | 6 | 覆っている | 変更なし。19 回目の指示の作業で、条件の文を書き直した | 証明済み | 解析器に渡せない型の列（解析器の知らない型、DATE・DATETIME・TIMESTAMP のほかの RANGE、マイクロ秒より細かい TIMESTAMP の項目、それらを含む STRUCT）か、照合順序を持つ列のある表を読む文は、列を使わなくても、変換が断る。 | ＋`Translate.step_preserved`、＋`Translate.unread_irrelevant`、＋`Translate.FullTables.ok`、＋`Translate.step_run` |
| REQ-07 の 11 | 変換したノードの列の名前・型・順序は、解析木の出力の列のものであり、どの列にも、BigQuery の列の名前に使える文字だけの名前があって重複は無い | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業） | 証明済み | 出力を宣言していない操作には、自分の名前のテーブルが無いので、列についての命題は無い。 | ＋`Translate.step_outputs`、＋`Translate.step_columns`、＋`Translate.step_names`、＋`Translate.step_scans_named`、＋`Verify.delivered_typed` |
| REQ-07 の 12 | 解析器の答えのバイト列は、復号した内容の符号化であり、同じ内容に復号される 2 つのバイト列は同じ内容を運ぶ | 9 | 覆っている（限界あり） | 利用シーンを書いた | 証明済み |  | `Proto.decode_faithful` |
| REQ-07 の 13 | 解析器の答えは、書き戻せる規則で読む。受け付けた答えにあったことは、文の中での場所、書き方だけを表す印、既定値の項目を除いて、すべて読み取った木にある | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業）。19 回目の指示の作業で、条件の文を書き直した | 証明済み | 読み取った木から書き戻せるのは、この 3 つの書き直しの後の答えである。 | ＋`GoogleSql.Tree.read_written`、＋`GoogleSql.Tree.read_determines`、＋`GoogleSql.Tree.raw_written`、＋`Translate.step_reads`、＋`Translate.step_items_checked` |
| REQ-07 の 14 | 受け付けた文の中の定数は、どれも、値の読み違えが起こらないと分かっている書き方をしている | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業） | 証明済み | 前後に実行する文と増分更新の文にも同じ検査を行うが、それを述べた定理は無い。 | ＋`GoogleSql.Tree.read_constants`、＋`GoogleSql.Tree.read_struct_constants`、＋`GoogleSql.Tree.read_folded` |
| REQ-07 の 15 | マイクロ秒より細かい INTERVAL を DATE、DATETIME、TIMESTAMP に足すか引く計算は失敗し、INTERVAL を整数で割った結果と INTERVAL の AVG には、マイクロ秒に切り捨てた値と、ナノ秒までの値の、どちらもありうる | 無し | ― | 19 回目の指示の作業で、新しく加えた | 証明済み | 割り算の命題は、割る数が 0 でないときについて、平均の命題は、NULL でない値が 1 つはあり、合計が INTERVAL の範囲を出ないときについて述べる。 | ＋`GoogleSql.Core.IntervalFn.finer_fails`、＋`GoogleSql.Core.TwofoldFact.over_two`、＋`GoogleSql.Core.avgInterval_two` |
| REQ-07 の 16 | 既定のタイムゾーンが UTC であることを確かめる前提が挙がらない文では、TIMESTAMP を扱う関数の呼び出しはどれも、タイムゾーンを書いているか、既定によらない理由が述べてある | 無し | ― | 対応範囲を広げるために加えた | 証明済み | 逆は求めない。 | ＋`GoogleSql.Tree.unnoted`、＋`GoogleSql.Tree.inZone_unnoted`、＋`GoogleSql.Tree.read_unnoted`、＋`GoogleSql.Tree.steps_blank`、＋`GoogleSql.Tree.read_kept`、＋`Translate.step_unnoted`、＋`Translate.step_unnoted_scripts` |
| REQ-07 の 17 | `SET @@time_zone` の後の文は、スクリプトが決めたタイムゾーンで読み、UTC で計算したものを残さない | 無し | ― | 対応範囲を広げるために加えた | 証明済み | 関数を作る文は、呼び出すときのタイムゾーンで読むので、この定理の対象に含まれない。 | ＋`GoogleSql.Tree.read_settled`、＋`Translate.step_settled`、＋`GoogleSql.Tree.read_unzoned`、＋`GoogleSql.Tree.callIn_last`、＋`GoogleSql.Tree.item_zone`、＋`GoogleSql.Tree.raw_written`、＋`GoogleSql.Tree.castIn_zone` |
| REQ-07 の 18 | 既定のタイムゾーンによりうるビューは、`SET @@time_zone` の後の文からは読まれず、ビュー自身のスクリプトがタイムゾーンを決めることも無い | 無し | ― | 対応範囲を広げるために加えた | 証明済み | ビューの値が実際には変わらないときにも、断ることがある。 | ＋`Translate.step_zone_views`、＋`Translate.zoneFault?_none` |
| REQ-07 の 19 | 夏時間などで時計が変わるタイムゾーンでは、2 度ある時刻は先のほうを、飛ばされる時刻は 1 時間後を表す | 無し | ― | 対応範囲を広げるために加えた | 証明済み | 値を正確に述べるのは、時計の進み方が表にある名前についての、1970 年から、名前ごとに決めた年までの時刻だけである。 | ＋`GoogleSql.Core.toUtc_named`、＋`GoogleSql.Core.toUtc_shown` |
| REQ-07 の 20 | 変換の結果を出さずに終わった実行は、出力ファイルを書かない | 12 | ― | 分けてできた条件 | 証明済み |  | ＋`Translate.final_file_only_on_success` |
| REQ-07 の 21 | 資源の上限に達した変換の実行は、終了コード 5 で終わり、標準出力にもファイルにも何も出さない | 12 | ― | 分けてできた条件 | 証明済み |  | ＋`Translate.interruptedFinal_exit` |
| REQ-07 の 22 | 変換の結果を出すのは、成果物の読み取り（read）が対象を受け付け、閉包のどのノードの SQL が読むテーブルも宣言された依存と合うときだけである | 12 | ― | 分けてできた条件 | 証明済み |  | ＋`Translate.step_closure`、＋`Translate.refused_reading_never_translated`、＋`Translate.step_reads_declared`、＋`Translate.step_closure_exact` |
| REQ-07 の 23 | 変換の結果を出すのは、全体が型付けでき、対象が閉包にあって対応している形で、各ノードの文が、成果物から決まる SQL への解析器の答えから作ったものであるときだけである | 12 | ― | 分けてできた条件。19 回目の指示の作業で、条件の文を書き直した | 証明済み | 実行する文の並びが、Dataform や dbt が実際に送るものと同じであることは、述べない。 | ＋`Translate.step_checked`、＋`Translate.step_origin`、＋`Translate.step_view_rows` |
| REQ-07 の 24 | 古い分割の行が期限で消えるテーブルは、読む場所ごとに、期限に達しうる分割の行が欠けていてもよいものとして変換され、期限に達しない分割の行は残り、そのようなテーブルを読みも作りもしないノードの文は変わらない | 無し | ― | 対応範囲を広げるために加えた | 証明済み | 期限に達した分割の行が、いつ消えるかは述べない。 | ＋`GoogleSql.Tree.Fading.scan_ok`、＋`GoogleSql.Tree.Stmt.losses_ev`、＋`GoogleSql.Tree.Dml.losses_ev`、＋`GoogleSql.Tree.Aging.stays_mono`、＋`GoogleSql.Tree.Scan.loseRows_ok`、＋`GoogleSql.Tree.Target.lose_some`、＋`Translate.losing_same`、＋`Translate.Script.commands_same`、＋`Translate.ages_free`、＋`Translate.expiring_full`、＋`Translate.step_ages`、＋`Adapter.Dataform.expiry_carried`、＋`Adapter.Dbt.expiry_carried` |
| REQ-07 の 25 | 期限のあるテーブルを読む計画では、期限に達していない分割の行がすべて読まれることと、どの日の行が期限に達していないかを、作成者が証明に使える | 無し | ― | 対応範囲を広げるために加えた | 証明済み | stays_day は、DATE の列による日ごとの分割で、期限が 10000 日以内のとき、2159-12-31 までの日について述べる。 | ＋`GoogleSql.Tree.Aging.survivors_mem`、＋`GoogleSql.Tree.Aging.survivors_from`、＋`GoogleSql.Tree.Aging.survivors_risks`、＋`GoogleSql.Tree.Aging.stays_day`、＋`GoogleSql.Tree.Aging.stays_before` |
| REQ-07 の 26 | 依存閉包の操作が残すテーブルは、すべてモデルに入る。それを依存先に宣言するノードは操作の後に読み、残す操作は 1 つだけであり、読めない文があれば結果を出さない | 無し | ― | 対応範囲を広げるために加えた | 証明済み | 操作が作って、終わりまでに消すテーブルについて述べる命題は無い。 | ＋`Translate.step_operations`、＋`Translate.step_made_declared`、＋`Translate.step_update_shape`、＋`Translate.step_target_own`、＋`Translate.step_statements`、＋`Translate.step_passed`、＋`GoogleSql.Tree.items_cover`、＋`GoogleSql.Tree.script_tables`、＋`Translate.step_operation_writes`、＋`GoogleSql.Tree.run_touches`、＋`GoogleSql.Tree.touches_outside`、＋`GoogleSql.Tree.tables_last` |
| REQ-07 の 27 | ノードの前後の文が書く、プロジェクトのどのノードも作らないテーブルの内容は、閉包のほかのノードに渡らない。書いたノードが、書いた内容を後の文で読むとするのは、成果物のほかのどの要素も、そのテーブルを書かないときに限る | 無し | ― | 対応範囲を広げるために加えた | 一部を証明済み | 書いたノード自身の後の文がそのテーブルを読んで対象を変えるときは、対象の行はその内容による。 | ＋`Translate.step_beside`、＋`Translate.step_there`、＋`Translate.target_there`、＋`Translate.step_alone`、＋`GoogleSql.Tree.Target.loseRows_isLoss`、＋`Adapter.apart_cases`、＋`Adapter.Writer.writes_named`、＋`Translate.step_said`、＋`Translate.step_steady`、＋`GoogleSql.Tree.onCopies_untouched`、＋`GoogleSql.Tree.Command.copy_ev`、＋`Translate.step_meanwhile`、＋`GoogleSql.Core.Closure.run_aside`、＋`Translate.step_statements`、＋`Translate.step_aside` |
| REQ-07 の 28 | 解析器の答えを使う前の判定と、解析器への最初の依頼は、渡された答えによって変わらない | 12 | ― | 分けてできた条件 | 証明済み | 2 回目以降の依頼が段のあいだで変わらないことは、定理ではない。 | ＋`Translate.fixed_responses`、＋`Translate.step_first` |
| REQ-07 の 29 | 解析器とのやり取りの、残りの回数の上限は、答えが増えるたびに小さくなり、やり取りは必ず終わる | 無し | ― | 新しい条件。解析器とのやり取りが何回にもなることに伴って加えた（19 回目の指示の作業） | 証明済み | 上限が小さくなると述べるのは、渡された答えが増えたときである。 | ＋`Translate.step_need`、＋`Translate.rounds_fall` |
| REQ-07 の 30 | コマンドラインの誤りと、読み取り（read）が断る成果物は、変換も同じ結果で断る | 12 | ― | 1 つだった「断る理由」の条件を、理由ごとに分けて証明した | 証明済み |  | ＋`Translate.step_command_line_first`、＋`Translate.step_reading_refused` |
| REQ-07 の 31 | 解析器、ランタイム、型の表のどれかが、固定したものと違えば、変換は終了コード 5 で断る | 12 | ― | 1 つだった「断る理由」の条件を、理由ごとに分けて証明した | 証明済み |  | ＋`Translate.step_analyzer_refused` |
| REQ-07 の 32 | 依存閉包が読む外部テーブルのスキーマの宣言が 1 つでも欠けていれば、変換は終了コード 3 で断る | 12 | ― | 1 つだった「断る理由」の条件を、理由ごとに分けて証明した | 証明済み |  | ＋`Translate.step_schema_missing_refused` |
| REQ-07 の 33 | 変換の結果を出すのは、どの文も、ビューを通して、同じテーブルを 2 つ以上の時点で読むことが無いときだけである | 無し | ― | 対応範囲を広げるために加えた | 証明済み | 文自身に 2 つの時点が書かれている場合は断らず、BigQuery が受け付けないことを信頼する。 | ＋`Translate.step_moments` |
| REQ-07 の 34 | INFORMATION_SCHEMA のビューや __TABLES__ の行は、読む文ごとに違いうるものとして扱う | 無し | ― | 対応範囲を広げるために加えた | 証明済み |  | ＋`Translate.step_separate`、＋`Translate.step_external`、＋`Translate.Delivered.Separate.covers`、＋`Translate.Delivered.Separate.ev`、＋`Translate.step_steady` |
| REQ-07 の 35 | 論理ビューかマテリアライズドビューの問い合わせの前後に SQL があるとき、変換の結果を出すのは、読んだ文のうちビューの問い合わせのほかに何も残らないときだけであり、そのビューに更新か NULL を許さない列の宣言があれば、終了コード 4 で断る | 12 | ― | 増分更新を断る条件「REQ-07 の 21」に替えて、いま断るものを述べる条件にした（19 回目の指示の作業） | 証明済み | 前後の SQL のために結果を出さないときの終了コードが 4 であることは述べない。 | ＋`Translate.step_view_statements`、＋`Translate.step_view_statements_refused`、＋`Translate.step_silent` |
| REQ-07 の 36 | プロジェクトの操作が定義する関数の呼び出しを本体で置き換えるのは、対象の依存閉包の中で、その関数を定義するノードが 1 つだけのときに限る | 無し | ― | 新しい条件。プロジェクトの操作が定義する関数を、契約なしで使えるようにした | 証明済み | step_lasting が述べるのは、読み取りが、作った関数として覚えたもの（Scope.functions）についてである。 | ＋`Translate.step_functions`、＋`Translate.checkScopes_functions`、＋`Translate.step_called`、＋`Translate.step_items_checked`、＋`GoogleSql.Tree.raw_written`、＋`Translate.step_calls_mean`、＋`Translate.step_lasting`、＋`GoogleSql.Tree.functionOf_listed` |
| REQ-07 の 37 | スクリプトのどの文でも、テーブルと、スクリプトの関数と、契約のある関数の名前は、大文字と小文字まで名前のとおりに書かれていて、大文字と小文字だけが違う別のものと取り違えられない | 無し | ― | 対応範囲を広げるために加えた | 証明済み | 列の名前については述べない。 | ＋`Translate.step_names_clear`、＋`GoogleSql.Tree.firstOnlyCase?_none` |
| REQ-07 の 38 | ツールが文に書き込むテーブルの名前は、BigQuery でも、読み取った名前そのものを表し、違う名前のテーブルと取り違えられない。そうでない名前のノードやソースは、対応範囲外になる | 無し | ― | 対応範囲を広げるために加えた | 証明済み | 列の名前、スキーマの宣言と契約の中の名前、スクリプトの変数の名前も同じ文字の規則で確かめるが、この条件の命題は述べない。 | ＋`Adapter.quoted_denotes`、＋`Adapter.qualified_inj`、＋`Adapter.Dataform.target_denotes`、＋`Adapter.Dbt.relation_denotes`、＋`Adapter.Dataform.relation_written`、＋`Adapter.Dbt.relation_written`、＋`Translate.step_relations`、＋`Translate.step_names_denote`、＋`Adapter.unsure_writer_unsupported`、＋`Schema.mayStandFor_begins` |
| REQ-07 の 39 | ツールの途中のテーブルと Flowtract が加える変数の名前は、プロジェクトのテーブルや、読むテーブルの列の名前と重ならない | 無し | ― | 対応範囲を広げるために加えた | 証明済み | 列の値が STRUCT のとき、その中の項目の名前については述べない。 | ＋`Translate.step_helpers_apart`、＋`Translate.step_items_checked` |
| REQ-07 の 40 | 引数の型を ANY TYPE と書いた関数と、本体に問い合わせのある関数は、呼び出しごとに解析器が展開した本体で読む。引数の計算の失敗は、本体が引数を読まなくても、許される結果から落ちない | 無し | ― | 対応範囲を広げるために加えた | 一部を証明済み | withExpr_arguments は、引数の値の型に値の意味があること、引数の列の番号がどれも違い、行に無いこと、本体の読むものが見えることを仮定する。 | ＋`GoogleSql.Tree.withExpr_arguments`、＋`Translate.readItem_tables` |
| REQ-07 の 41 | 依存閉包の中のマテリアライズドビューは、作成と更新の計算と、読む文に見える問い合わせの結果との両方として変換され、作成と更新の失敗が無いことも正常実行に含まれる。対象のマテリアライズドビューは、読む時点についての前提とともに変換される | 無し | ― | 対応範囲を広げるために加えた | 証明済み | answered_ev は、問い合わせの出力の列の型と、結果の行についての仮定の下で述べる。 | ＋`Translate.step_materialized`、＋`GoogleSql.Core.Stages.kept_never_fails`、＋`Translate.cachedFault?_sound`、＋`Translate.cachedFault?_stale`、＋`Translate.cachedFault?_reading`、＋`Translate.step_cached`、＋`GoogleSql.Tree.Stmt.answered_ev`、＋`Translate.answers_free`、＋`Adapter.Dbt.kept_over_replaced_unsupported`、＋`Translate.step_kept_checked`、＋`Translate.step_kept_current` |
| REQ-07 の 42 | SQL が読むテーブルが、宣言された依存先に無いか、ノード自身であれば、変換は終了コード 3 で断る。依存先に挙げた Dataform のアサーションのビューを読むクエリがあれば、終了コード 4 で断る | 12 | ― | 1 つだった「断る理由」の条件を、理由ごとに分けて証明した | 証明済み | アサーションのビューを読むクエリが依存閉包に 1 つでもあれば、宣言されていないテーブルを読むクエリがほかにあっても、終了コードは 4 である。 | ＋`Translate.step_dependencies_refused`、＋`Translate.step_assertion_refused`、＋`Translate.step_undeclared_refused` |
| REQ-07 の 43 | 解析器が拒否した文があれば、変換は終了コード 4 で断る | 12 | ― | 1 つだった「断る理由」の条件を、理由ごとに分けて証明した | 証明済み | script_rejection_refused は、文を順に読む処理が、対応範囲の外として断ることを述べる。 | ＋`Translate.step_rejection_refused`、＋`Translate.script_rejection_refused` |
| REQ-07 の 44 | スクリプトが呼び出す処理のうち、効果を宣言した契約が 1 つも無いものは、効果が無いとみなさずに断る | 無し | ― | 対応範囲を広げるために加えた | 証明済み | 宣言が 1 つでもあり、ほかの効果が書かれていないことは、見つけられない。 | ＋`GoogleSql.Tree.undeclared_refused`、＋`Translate.step_effects` |
| REQ-07 の 45 | 契約が、処理は行だけを変えると述べるテーブルでは、列、制限、既定の値、分割などの知識が呼び出しの後も残り、新しい行も制限の下で書かれる | 無し | ― | 新しい条件。契約の効果を、どれもテーブルの作り直しと読んでいた誤りを直した | 証明済み |  | ＋`GoogleSql.Tree.item_refilled`、＋`Translate.step_refilled` |
| REQ-07 の 46 | スクリプトのトランザクションは、始まりと終わりが交互に現れ、どれも同じスクリプトの中で終わるときだけ受け付ける | 無し | ― | 対応範囲を広げるために加えた | 証明済み | ROLLBACK は、始まりからそこまでの文が書いたテーブルの行を、始まりの時に控えて元に戻す文として読む。 | ＋`GoogleSql.Tree.transactions_closed`、＋`Translate.step_transactions`、＋`Translate.WrittenItems.rollback`、＋`Translate.step_rollbacks`、＋`Translate.Written.job` |
| REQ-07 の 47 | スクリプトのトランザクションの中の文は、合わせて 1 種類の現在の時刻しか使わず、トランザクションを開くスクリプトは、値が実行の時刻によりうるビューを読まない | 無し | ― | 対応範囲を広げるために加えた | 証明済み | トランザクションの外の文が読むビューも、同じノードのスクリプトがトランザクションを開くなら断る。 | ＋`Translate.step_one_clock`、＋`Translate.step_clock_views`、＋`Translate.clockFault?_none` |
| REQ-07 の 48 | 列の既定の値に書かれた CURRENT_TIMESTAMP の値は、NULL ではない TIMESTAMP の値とだけされ、同じ文の CURRENT_TIMESTAMP と等しいとはされない | 無し | ― | 新しい条件。列の既定の値の時刻を、文の時刻と区別した | 証明済み | 呼び出しを置き換える先が writtenTimestamp などであること（atWriting）は、定義であり、定理では述べない。 | ＋`GoogleSql.Core.FreshFn.written_timestamp`、＋`GoogleSql.Core.FreshFn.written_differs`、＋`GoogleSql.Tree.default_written` |
| REQ-07 の 49 | TO_JSON_STRING の引数の中の FLOAT64 の -0.0 は、呼び出しのたびに、そのまま書かれることも 0 として書かれることもあるとされる | 無し | ― | 新しい条件。同じ引数の TO_JSON_STRING を等しいとしていた誤りを直した | 一部を証明済み | jsonArgument_ev と signless_ev と json_written は、付け加えた 2 つの関数（signedName、zeroName）と、ABS と足し算に答える契約が無いことを仮定に置く。 | ＋`Translate.step_signs`、＋`Translate.signs_free`、＋`GoogleSql.Tree.json_written`、＋`GoogleSql.Tree.jsonArgument_ev`、＋`GoogleSql.Tree.signless_ev` |
| REQ-07 の 50 | 回数を計算して書き並べた繰り返しは、並べた文が失敗しえないなら、その回数を超えて続かず、同じ状態で成功する | 無し | ― | 対応範囲を広げるために加えた | 証明済み | 並べた文が失敗しうるときと、結果の 1 つも無い文に行き着くときの結果については、何も述べない。 | ＋`GoogleSql.Tree.Control.loops_ok`、＋`Translate.step_loops` |
| REQ-07 の 51 | 文字列として実行する文は、スクリプトの変数が見えないものとして解析し、USING が無ければ、文字列を一字も変えない | 無し | ― | 対応範囲を広げるために加えた | 一部を証明済み | call_hides が述べるのは、呼び出しの始まりの時だけである。 | ＋`GoogleSql.Tree.hidden_unseen`、＋`GoogleSql.Tree.visible_seen`、＋`GoogleSql.Tree.call_hides`、＋`GoogleSql.Tree.call_restores`、＋`GoogleSql.Tree.ended_hidden`、＋`GoogleSql.Tree.call_hidden`、＋`GoogleSql.Tree.Dynamic.fill_nil`、＋`GoogleSql.Tree.text_hides` |
| REQ-07 の 52 | 変換が断って終わるときの終了コードは 2 以上であり、成功（0）とも、検証の不成立（1）とも取り違えられない | 12 | ― | 1 つだった「断る理由」の条件を、理由ごとに分けて証明した | 証明済み | 理由の文の内容は、命題で述べない。 | ＋`Translate.step_stopped_exit`、＋`Translate.reading_refused_exit`、＋`Translate.step_exit`、＋`Translate.step_outside` |
| REQ-07 の 53 | 書かれたとおりの実行が失敗する入力では、渡された SQL そのものにもエラーが許される | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業） | 証明済み | 解析木の意味で許されるエラーが、形式モデルで示されたものと同じ種類で、同じ場所にあるとは述べない。 | ＋`Translate.step_failed` |
| REQ-07 の 54 | IF、CASE、RAISE の条件のために Flowtract が書いた文は、書いたとおりの形に読めたことを確かめてあり、条件が決める結果をどれも許す | 無し | ― | 信頼していた書き直しを、検査と証明に置き換えるために加えた | 一部を証明済み | 向きは、求められた結果が許されることだけである。 | ＋`GoogleSql.Tree.item_aimed`、＋`GoogleSql.Tree.Aim.permits`、＋`Translate.truths_declared`、＋`GoogleSql.Tree.when_open`、＋`GoogleSql.Tree.gated_holds`、＋`GoogleSql.Tree.set_shut`、＋`GoogleSql.Tree.written_permits`、＋`Translate.step_branches`、＋`GoogleSql.Tree.jobsRead_unique`、＋`GoogleSql.Tree.Parts.exactly_does`、＋`Translate.step_branches_run` |
| REQ-07 の 55 | 1 つの値か 1 回の問い合わせから複数の変数に値を入れる文は、書き直しても、どの変数にも、その場所の値を許す | 無し | ― | 信頼していた書き直しを、検査と証明に置き換えるために加えた | 一部を証明済み | 向きは、求められた結果が許されることだけである。 | ＋`GoogleSql.Tree.fields_permits`、＋`GoogleSql.Tree.layered_permits`、＋`GoogleSql.Tree.item_into`、＋`GoogleSql.Tree.picks_permits`、＋`GoogleSql.Tree.held_permits`、＋`Translate.step_into` |
| REQ-07 の 56 | 定数の配列か、整数の GENERATE_ARRAY についての FOR は、問い合わせの行の数だけ書き並べてあり、どの回の変数の値も、問い合わせのその場所の行である | 無し | ― | 信頼していた書き直しを、検査と証明に置き換えるために加えた | 一部を証明済み | FOR が、問い合わせの ORDER BY の順に行を取ることは信頼する。 | ＋`GoogleSql.Tree.row_pieces`、＋`GoogleSql.Tree.for_round`、＋`GoogleSql.Tree.unturned_pieces`、＋`GoogleSql.Tree.for_unturned`、＋`Translate.case_generates`、＋`GoogleSql.Tree.rounds_order`、＋`Translate.step_silent` |
| REQ-07 の 57 | スクリプトを書き直した後の文に許される結果とエラーは、書かれた文にも許される | 無し | ― | 新しい条件。条件の文と命題を突き合わせ、まだ述べる命題の無い部分を分けた（20 回目の指示の作業） | 証明が残っている | まだ証明していない。 | 無し |
| REQ-07 の 58 | 書かれたスクリプトに許される結果とエラーは、渡された変換が形式モデルに直した文にも許される | 無し | ― | 新しい条件。条件の文と命題を突き合わせ、まだ述べる命題の無い部分を分けた（20 回目の指示の作業） | 証明と、エラーの意味の定義が残っている | まだ証明していない。 | 無し |
| REQ-07 の 59 | 渡された変換では、期限に達しうる行がどこで消えても、読んだとおりの文の実行の結果が、すべて許される結果に入る。どの行がいつまでに消えうるかは、宣言とノードの設定が述べるとおりである。マテリアライズドビューと、ほかの文も実行するビューは除く | 無し | ― | 新しい条件。期限で消える行が、書き直した文の並び全体を通して正しく扱われることを証明した（20 回目の指示の作業） | 証明済み | step_meanwhile の向きは、読んだとおりの文の実行が、渡した変換に許されることだけである。 | ＋`Translate.step_meanwhile`、＋`Translate.Origin.view_permitted`、＋`Translate.declared_conforms`、＋`GoogleSql.Tree.Script.Free.carry`、＋`GoogleSql.Tree.Script.Free.keeps`、＋`Translate.Given.goes`、＋`Translate.goes_target`、＋`Translate.Script.age_found`、＋`Translate.operationAge_found`、＋`Translate.goes_only` |
| REQ-07 の 60 | 行が文と文の間でだけ消えるとするとき、1 つの文として扱う範囲は、書かれた SQL の文の範囲と同じである | 無し | ― | 新しい条件。59 の条件のうち、まだ述べる命題の無い部分を分けた（20 回目の指示の作業） | 証明が残っている | まだ証明していない。 | 無し |
| REQ-07 の 61 | マテリアライズドビューと、ほかの文も実行するビューを読む文でも、期限に達しうる行の欠けた実行が、すべて許される結果に入る | 無し | ― | 新しい条件。条件の文と命題を突き合わせ、まだ述べる命題の無い部分を分けた（20 回目の指示の作業） | 証明が残っている | まだ証明していない。 | 無し |
| REQ-07 の 62 | 渡された変換で、前後の文が別のテーブルに書くノードの対象の行は、その書き込みが無いときと同じである | 無し | ― | 新しい条件。条件の文と命題を突き合わせ、まだ述べる命題の無い部分を分けた（20 回目の指示の作業） | 証明が残っている | まだ証明していない。 | 無し |
| REQ-07 の 63 | 変換が受け付けた式の WITH では、引数の列の番号がどれも違い、式の行にまだ無く、本体の読む列がどれも見える | 無し | ― | 新しい条件。条件の文と命題を突き合わせ、まだ述べる命題の無い部分を分けた（20 回目の指示の作業） | 証明が残っている | まだ証明していない。 | 無し |
| REQ-07 の 64 | 渡された変換のどのマテリアライズドビューでも、読む文に見える行は、問い合わせに許される結果を保存したものである | 無し | ― | 新しい条件。条件の文と命題を突き合わせ、まだ述べる命題の無い部分を分けた（20 回目の指示の作業） | 証明が残っている | まだ証明していない。 | 無し |
| REQ-07 の 65 | EXECUTE IMMEDIATE で実行する文字列の文からは、その前にスクリプトが宣言したどの変数も見えない | 無し | ― | 新しい条件。条件の文と命題を突き合わせ、まだ述べる命題の無い部分を分けた（20 回目の指示の作業） | 証明が残っている | まだ証明していない。 | 無し |
| REQ-07 の 66 | INTO の複数の変数のために行を控えるテーブルは、問い合わせの行をそのまま持つ | 無し | ― | 新しい条件。条件の文と命題を突き合わせ、まだ述べる命題の無い部分を分けた（20 回目の指示の作業） | 証明が残っている | まだ証明していない。 | 無し |
| REQ-07 の 67 | FOR を書き並べた回は、0 回目から順に、どの行も 1 度ずつである | 無し | ― | 新しい条件。条件の文と命題を突き合わせ、まだ述べる命題の無い部分を分けた（20 回目の指示の作業） | 証明が残っている | まだ証明していない。 | 無し |

### REQ-08

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-08 の 1 | 証明済みと判定されたなら、生成された証明目標が成り立ち、明示された前提は同時に成り立ちうる | 1 | 不足（小） | 成立した検証の前提に、満たす入力があることを、ビューを含めて証明した | 証明済み | 増分更新のテーブルがまだ無い場合について、すべての前提を同時に満たす実行があることは、別には示さない。 | `proved_semantics`、`verify_semantic_sound`、＋`Verify.established_satisfiable`、＋`Verify.row_proved_holds` |
| REQ-08 の 2 | 証明する目標は生成されたものであり、証明する側は選べない | 2 | 不足（小） | 定理を加えた。説明を直した | 証明済み |  | `proved_goal_generated`、`substitution_error`、＋`Verify.unaccepted_not_established` |
| REQ-08 の 3 | ある命題について、生成された目標の証明が 1 つも受け付けられなければ、検証は成立しない | 3 | 不足（小） | 文を、命題が述べる範囲に合わせた | 証明済み |  | ＋`Verify.unaccepted_not_established`、`substitution_rejected` |
| REQ-08 の 4 | 仕様が明示していない前提を使った証明は、証明済みと判定しない | 4 | 覆っている | 変更なし | 証明済み |  | `unstated_assumption_not_proved`、`classify_proved_iff`、`proved_goal_generated`、＋`observeWith_proved`、`Verify.established_goals` |
| REQ-08 の 5 | 検証が成立した（終了コード 0）なら、前提を満たすどの入力についても、変換した SQL の解決済みの文を依存の順に実行して成功したとき、対象は仕様のどの命題の文も満たす | 5 | 文の問題 | 文を、命題が述べる範囲に合わせた | 証明済み | 結論は、件数や合計が INT64 に収まることなど、Flowtract が加えた実行環境の前提のもとでのものである（Setting の sizes。 | `Verify.verified_run`、＋`Verify.verified_post`、`Verify.postGoal_run`、＋`Verify.verified_core`、`Verify.established_goals`、＋`Verify.goals_run`、`Verify.established_accepted`、＋`Verify.Program.toTree_injective`、＋`Verify.Model.program_goals`、`Verify.certPost_iff`、`Verify.certSuccess_iff`、`Verify.certRun_iff`、`Verify.certSat_iff`、＋`Verify.verified_history` |
| REQ-08 の 6 | 入力の内容が、実行の途中で文ごとに変わっても、証明した要件は成り立ち、証明目標の語る入力は、どれも起こりうる変わり方である | 無し | ― | 新しい条件。入力が実行の途中に変わる場合を、証明目標に入れた | 証明済み | 1 つの文の中では、入力の行は変わらないとする。 | ＋`Translate.step_separate`、＋`Translate.Delivered.Separate.ev`、＋`Translate.Delivered.Separate.covers`、＋`Translate.Delivered.Separate.history`、＋`GoogleSql.Tree.nodes_together`、＋`GoogleSql.Tree.tables_together`、＋`GoogleSql.Tree.item_closed`、＋`GoogleSql.Tree.Script.numbers_apart`、＋`Verify.inputs_not_variables`、＋`GoogleSql.Tree.Scope.createOf_not_variable`、＋`GoogleSql.Tree.Scope.varTable_isVariable`、＋`Verify.history_database`、＋`Verify.verified_history` |
| REQ-08 の 7 | 複数の文が読む入力をテーブル名だけで書いた要件は、どの読み取りの内容と解しても成り立つときに限って証明でき、後からノードを加えても、既に書いた名前が別の読み取りを指すようにはならない | 無し | ― | 新しい条件。テーブル名だけの要件が、どの読み取りについても述べることを証明した | 一部を証明済み | 1 つのノードの、同じ入力を読み同じテーブルを書く 2 つの文は、順番で名前を分ける。 | ＋`Verify.plain_names_any`、＋`GoogleSql.Core.Closure.run_sources`、＋`Translate.Delivered.Separate.named_any`、＋`Translate.Delivered.Separate.plain_any`、＋`Translate.namesOf_plain`、＋`Translate.plain_no_reading`、＋`Translate.later_reader`、＋`Verify.verified_history` |
| REQ-08 の 8 | 前提が、複数の文が読む入力を、どの読み取りかを言わずに挙げているか、無い読み取りの名前か、パイプラインに与えられないテーブルを挙げていれば、検証も、証明目標の作成も、証拠の検査も、結果に進まない | 無し | ― | 新しい条件。どの読み取りかを言わない前提を断るようにした | 証明済み | 証明目標の作成（instruct）が、同じ終わり方をすることは、この要件の、命題の無い条件が扱う。 | ＋`Verify.fault_none_names`、＋`Verify.fault_none_given`、＋`Verify.declaredFault_none`、＋`Verify.names_reported` |
| REQ-08 の 9 | 要件の文が、入力でも、宣言されたテーブルでも、実行の前の状態でもない名前のテーブルについて述べていれば、検証は判定に進まず、そのテーブルが無いことを理由に要件が証明されることも無い | 無し | ― | 新しい条件。無いテーブルについて述べる要件を断るようにした | 一部を証明済み | 証明目標の作成（instruct）が、同じ終わり方をすることは、この要件の、命題の無い条件が扱う。 | ＋`Verify.fault_none_looked`、＋`Verify.lookedFault_none`、＋`Verify.Program.unheld_free`、＋`Verify.Program.unheld_not_vacuous`、＋`Verify.names_reported` |
| REQ-08 の 10 | 要件の文が引く、宣言されたテーブルは、SQL のどの文も読まなくても、証明目標の入力になる | 無し | ― | 新しい条件。どの文も読まない、宣言されたテーブルを、証明目標の入力にした | 証明済み | 作成者の前提は、どの文も読まないテーブルについて述べられない（終了コード 3）。 | ＋`Verify.declared_held`、＋`Verify.confirmed_counterexample_realizable`、＋`Verify.unread_printed`、＋`Verify.inputSchema_listed` |
| REQ-08 の 11 | 外部の入力テーブルで REQUIRED と宣言した列が NULL でないことは、どの証明目標でも前提になり、Flowtract が加える | 6 | 不足（小） | 4 種の証明目標のどれにも REQUIRED の前提が入ることを証明した | 証明済み |  | `Verify.inputsConform_iff`、＋`Verify.InputRow.notNull`、＋`Translate.mem_requiredNames`、＋`Verify.input_realizable`、＋`Verify.goals_input_premise` |
| REQ-08 の 12 | STRUCT の中の REQUIRED の項目は、存在する親の STRUCT についてだけ NULL を許さず、親が NULL であることとは区別する | 7 | 不足（小） | 説明を直した | 定義について証明済み（製品の経路は無い） | BigQuery の公式の文書から読み取った規則である。 | `Schema.parent_null_admitted`、`Schema.required_field_null_not_admitted`、`Schema.required_not_null`、`Schema.nullCause_requiredField_not_admitted`、`Schema.nullCause_parent`、＋`Schema.NullAt.not_admitted`、＋`Schema.NullAt.requiredAt`、＋`Verify.InputRow.inside_notNull` |
| REQ-08 の 13 | 検証が成立した（終了コード 0）なら、その実行で変換した SQL の解決済みの文の実行は、前提を満たすどの入力についても正常に終わり、成功した実行の対象は、事後条件のどの命題の文も満たす | 8 | 覆っている | 説明を直した | 証明済み | 複数の文や、テーブルを書き換える文（INSERT、MERGE など）で作るテーブルでは、ここで言う SQL の実行は、文を、順に実行する問い合わせに書き直したものの実行である。 | `Verify.verified_run`、＋`Verify.verified_run_exists`、`Verify.successGoal_iff_runGoal`、`Spec.System.mem_runAssumptions`、`Spec.System.allPropositions_nil`、＋`Verify.verified_history` |
| REQ-08 の 14 | 正常実行は、Flowtract がどの要件体系にも自分で加える要件であり、作成者は外すことも置き換えることもできず、それだけでは検証は成立しない | 無し | ― | 新しい条件。正常実行を共通の要件にした | 証明済み |  | ＋`Spec.System.commonRequirement_added`、＋`Spec.System.allPropositions_requirements`、＋`Verify.no_proposition_not_established`、＋`Verify.reserved_identifier_not_established`、＋`Describe.Check.systemItems_common`、＋`Verify.Status.requirementsBelow_common` |
| REQ-08 の 15 | 検証が成立したなら、モデルの項、要件体系の読み取り、証拠の読み取りは、どれも Lean のカーネルが確かめたものである | 9 | 不足（小） | カーネルが確かめなかったときに 5 で終わり、報告が無いことを証明した | 証明済み |  | `Verify.established_certified`、`Spec.systemsTree_injective`、`Spec.evidenceTree_injective`、＋`Verify.uncertified_exit` |
| REQ-08 の 16 | 証明を提出しても、何を証明するか（仕様・実装・対象）は変わらない | 10 | 不足（小） | 定理を加えた。説明を直した | 証明済み |  | `Assist.proof_keeps_requirement`、＋`Verify.evidence_keeps_question` |
| REQ-08 の 17 | 前提は、自身が宣言したテーブルだけについて述べる | 11 | 覆っている | 利用シーンを書いた | 証明済み |  | ＋`Premise.holds_congr`、`asDenote_congr` |
| REQ-08 の 18 | 検証が成立したなら、作成者の前提はどれも定義されていて、検証対象の正当な入力だけを宣言している | 12 | 覆っている | 利用シーンを書いた | 証明済み |  | `verify_assumptions_scoped`、`verify_assumptions_inputs_only` |
| REQ-08 の 19 | 正当な入力でないテーブルを宣言した前提を持つ仕様の検証は成立せず、ほかに先に終わる事情が無ければ、入力が使えない（終了コード 3）として終わる | 13 | 覆っている（限界あり） | 文を、命題が述べる範囲に合わせた | 証明済み | どの前提のどのテーブルかを挙げる診断の一覧（assumptionScopeViolations）は定義にあるだけで、その内容を述べる命題は挙げていない。 | `assumption_outside_inputs_rejected`、`assumption_scope_unusable` |
| REQ-08 の 20 | 検証が成立したなら、証明目標が置いた外部入力テーブルの宣言は、期限のほかは、プロジェクトがそのテーブルについて書いた宣言と同じである | 無し | ― | 新しい条件。独立レビューが見つけた、宣言の読み取りへの信頼を無くした | 証明済み |  | ＋`Verify.verified_schemas`、＋`Translate.aged_lost`、＋`Verify.deliverable_of_step`、＋`Verify.schemasTree_injective`、＋`Verify.uncertified_exit`、＋`Verify.verified_schemas_all` |
| REQ-08 の 21 | 宣言された主キーと外部キーの確認が通れば、テーブルの行は、そのキーを守る | 無し | ― | 新しい条件。キーを守ることを、外で確認する前提から証明する義務に改めた | 証明済み | 命題が述べるのは、確認の問い合わせ（Rel.keyAsked と Rel.refAsked）が TRUE を返すことの意味である。 | ＋`GoogleSql.Core.key_checked`、＋`GoogleSql.Core.reference_checked`、＋`GoogleSql.Tree.declared_key_asked`、＋`Translate.step_keys`、＋`Translate.step_keys_first`、＋`Translate.step_keys_told` ほか |
| REQ-08 の 22 | プロジェクトの文と設定が宣言するキーは、書かれた形によらず、漏れなく見つける | 無し | ― | 新しい条件。未完了のものを、要求として残した（完了計画 5.17 節） | 形式命題なし | 閉包の外の要素の文から見つける規則に漏れが無いことは、証明していない。 | ― |
| REQ-08 の 23 | 計算した文字列の中にだけ現れるキーも、定数の文に書かれたキーと同じように確かめる | 無し | ― | 新しい条件。未完了のものを、要求として残した（完了計画 5.17 節） | 形式命題なし | 前の実行から在りうるときは、変換を断る（`Translate.lateKey?`）。断ることは、完了ではない。 | ― |
| REQ-08 の 24 | パイプラインの作るテーブルを指す外部キーは、どの読み方でも、読む前に確かめる | 無し | ― | 新しい条件。未完了のものを、要求として残した（完了計画 5.17 節） | 形式命題なし | ビューを通して読むか、どちらかのテーブルを書くノードなどでは、変換を断る（`Translate.strayKey?`）。断ることは、完了ではない。 | ― |
| REQ-08 の 25 | 外部キーの参照先の行が、実行の途中に期限で消えても、検証の結果は BigQuery の結果を覆う | 無し | ― | 新しい条件。未完了のものを、要求として残した（完了計画 5.17 節） | 形式命題なし | キーが守られていることは、条件 28 が述べる。残るのは、BigQuery がキーに頼って返す結果が、モデルの許す結果に入ること。信頼するとはしていない。 | ― |
| REQ-08 の 26 | 宣言されたキーは、宣言のどの形でも、在りうる間のどの文の前でも、守られているか、実行がそこまで進まない | 無し | ― | 新しい条件。未完了のものを、要求として残した（完了計画 5.17 節） | 形式命題なし | `Translate.step_keys_hold` が在ると数えないキーが 4 つある。 | ― |
| REQ-08 の 27 | パイプラインの作るテーブルの外部キーは、参照先が宣言された依存先でなくても、読む前に確かめる | 無し | ― | 新しい条件。未完了のものを、要求として残した（完了計画 5.17 節） | 形式命題なし | 変換を断る（`Translate.hiddenKey?`）。依存を宣言すれば受け付ける。断ることは、完了ではない。 | ― |
| REQ-08 の 28 | 在ると数えるキーのうち、パイプラインの書くテーブルに関わるものは、それに頼りうるどの読み取りの前でも、行が期限で消えた後も、確認が見つけた行について守られているか、在りえないか、実行がそこまで進まない | 無し | ― | 新しい条件。条件 25 のうち、証明した部分を分けた | 証明済み | どの実行にもエラーが許されないことと、確認の読む行に列の値があることは、仮定である（完了計画 5.17 節）。 | ＋`Translate.step_keys_meanwhile`、＋`Translate.step_keys_read` |
| REQ-08 の 29 | パイプラインの書くテーブルのキーは、確認と読み取りの順序がどうであっても、断らずに、読む前に確かめる | 無し | ― | 新しい条件。未完了のものを、要求として残した（完了計画 5.17 節） | 形式命題なし | 確かめたと言えない読み取りは、いまは断る（`Translate.looseKey?`）。断ることは、完了ではない。 | ― |
| REQ-08 の 30 | 検証が成立した（終了コード 0）なら、前提を満たすどの入力についても、入力の内容が文ごとに変わっても、送る文の並びを、依存の順に、書かれたとおりに実行すると、正常に終わり、対象は仕様のどの命題の文も満たす | 無し | ― | 新しい条件。条件の文と命題を突き合わせ、まだ述べる命題の無い部分を分けた（20 回目の指示の作業） | 証明が残っている | 証明してあるのは 2 つの部分である。 | 無し |
| REQ-08 の 31 | 証明目標の作成と作業パッケージの作成は、検証と同じ理由があれば、同じ終了コード 3 で終わり、何も書き出さない | 無し | ― | 新しい条件。条件の文と命題を突き合わせ、まだ述べる命題の無い部分を分けた（20 回目の指示の作業） | モデルの拡張で証明できる | instruct は、検証と同じ判定（Verify.fault）の結果をそのまま返すが、そうしているのは検証器のプログラムのコードで、形式仕様の定義ではない。 | 無し |

### REQ-11

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-11 の 1 | 前提を満たす入力と実行で要件に反するものが無いことと、要件が成り立つことは同じである | 1 | 文の問題 | 文を、命題が述べる範囲に合わせた | 証明済み | ここで言うのは、形式意味論の上に在る入力と実行である。 | `partialCorrect_iff_no_postViolation`、`totalSuccess_iff_no_successViolation` |
| REQ-11 の 2 | 反証と判定するのは、反例が検査に通ったときだけである | 2 | 覆っている | 利用シーンを書いた | 証明済み |  | `classify_refuted_iff`、`unvalidated_counterexample_not_refuted`、`Verify.counterexample_accepted`、`Verify.confirmed_counterexample`、＋`Verify.row_refuted_holds`、＋`observeWith_refuted` |
| REQ-11 の 3 | 表示する反例は、検査器が確認したものであり、形式意味論のもとで目標が偽である | 3 | 不足（小） | 報告に並ぶ反例が、確認された反例とちょうど同じであることを証明した | 証明済み |  | `Review.refutation_sound`、`refuted_semantics`、＋`Verify.mem_confirmedCounterexamples`、`Verify.confirmed_counterexample` |
| REQ-11 の 4 | 検査に通った反例は、その命題に技術的な異常が無ければ、漏れなく表示される | 4 | 不足（小） | 報告に並ぶ反例が、確認された反例とちょうど同じであることを証明した | 一部を証明済み |  | `Review.refutation_complete`、`Review.refutation_sound`、`conflict_reported`、`assumptionConflict_reported`、＋`Verify.confirmed_printed`、＋`Verify.confirmed_printed_anyway`、＋`Verify.confirmed_in_row` |
| REQ-11 の 5 | 反例は形式モデル上のものとして表示し、実環境で再現できるとは表示しない | 5 | 不足（小） | 定理を加えた。説明を直した | 証明済み |  | `Review.refutation_formal_only`、＋`Verify.confirmedJson_facts`、＋`Viewer.counterexample_notice`、＋`Verify.notes_scope` |
| REQ-11 の 6 | 確認済みの反例がある命題を含む検証は、成立せず、終了コード 0 で終わらない | 9 | 覆っている | 定理を加えた。C3-5 で、同じ意味の旧条件 6 を統合した | 証明済み |  | ＋`Verify.confirmed_not_established`、`Verify.counterexample_not_established`、`conflicting_evidence_rejected` |
| REQ-11 の 7 | 反例は、前提を満たす具体的な入力と、形式モデルがその入力に許す実行であり、それがあれば命題の証明目標は成り立たない | 7 | 覆っている | 利用シーンを書いた | 証明済み |  | `Verify.postRefutes_not_goal`、`Verify.runRefutes_not_goal`、`Verify.runRefutes_not_success` |
| REQ-11 の 8 | 反例と判定するのは、今回の実行のモデル・命題の文・その命題に明示された前提のすべて・読み取ったデータについての反例の定理を、カーネルが受理したときだけである | 8 | 覆っている | 利用シーンを書いた | 証明済み |  | `Verify.counterexample_accepted`、`Verify.unconfirmed_not_counterexample`、`Verify.confirmed_counterexample`、`Verify.certPostRefutes_iff`、`Verify.certRunRefutes_iff`、`Verify.Counterexample.toTree_injective` |
| REQ-11 の 9 | 書かれた順の評価で起こると確認された、事後条件への反例の結果は、変換の前の、解析器の答えから読んだ SQL の意味でも許される | 10 | 覆っている | 利用シーンを書いた | 証明済み | 複数の文（INSERT、MERGE などを含む）で作るテーブルと、増分更新のテーブルでは、ここで言う SQL の意味は、文を、順に実行する問い合わせに書き直したものの意味である。 | `Verify.counterexample_run` |
| REQ-11 の 10 | 書かれた順の評価で起こると確認された、エラーを示す反例の入力では、変換の前の、解析器の答えから読んだ SQL の意味でも、エラーになる実行が許される | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業） | 証明済み | 元の SQL の意味で許されるエラーが、反例の示すものと同じ種類で、同じ場所にあることは述べない。 | ＋`Verify.counterexample_run_failed` |
| REQ-11 の 11 | 反例は、SQL を書かれた順に評価して起こるのか、早い評価が許されることに依るのかを、分けて述べる。書かれた順で起こると述べるのは、それを確認したときだけである | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業） | 証明済み | 早い評価に依るかもしれないと述べるのは、書かれた順で起こることを確認していないという意味であり、書かれた順では起こらないことは確認しない（命題の無い条件が扱う）。 | ＋`Verify.postRefutes_written`、＋`Verify.runRefutes_written`、＋`Verify.confirmed_names`、＋`Verify.refutes_names`、＋`GoogleSql.Core.Closure.failures_told`、＋`GoogleSql.Core.Closure.failures_place` |
| REQ-11 の 12 | 確認された反例の入力には、宣言されたすべての入力テーブルと、既に在る増分更新のテーブルを、すべての列とともに持つ完全な入力データベースが、形式モデルの上に存在する | 11 | 覆っている | 利用シーンを書いた。19 回目の指示の作業で、条件の文を書き直した | 証明済み | 要件の文だけが名前を挙げるテーブルに、同じ名前の宣言が 2 つある場合は、1 つにまとめた命題は述べない。 | ＋`Verify.input_realizable`、`Verify.confirmed_counterexample_realizable`、＋`Verify.counterexample_whole_input` |
| REQ-11 の 13 | 増分更新のテーブルを含むパイプラインの反例は、証明目標と同じ入力（更新前のテーブルの状態を含む）と、どの場合の実行かを示し、最終テーブルの行を、残った行、現れた行、無くなった行に分ける。その反例があれば、すべての場合についての証明目標は成り立たない | 12 | 不足（小） | 前の版の条件「REQ-11 の 13」を、文の並びの意味の上で書き直した（19 回目の指示の作業） | 証明済み | 実行の後の内容を述べるのは最終テーブルだけで、上流の増分更新のテーブルの更新後の内容は述べない。 | ＋`Verify.Program.case_data`、＋`Verify.Program.admissible_data`、＋`Verify.Program.matches_of_runs`、＋`GoogleSql.Core.Update.segment_iff`、＋`Verify.Program.postRefutes_change`、＋`Verify.Program.postRefutes_not_goal`、＋`Verify.Program.runRefutes_not_goal` |
| REQ-11 の 14 | 増分更新のテーブルを含むパイプラインの反例の画面は、実行の前の内容を今回の入力と見分けて示し、初回の作成か、更新か、全件更新かを述べる | 無し | ― | 新しい条件。増分更新のテーブルの反例の画面のために加えた（19 回目の指示の作業） | 証明済み | この実行で変わった行の表と、仮定した時刻と関数の値の並びは、命題に無い。 | ＋`Viewer.case_said`、＋`Viewer.cases_differ`、＋`Viewer.before_said` |
| REQ-11 の 15 | 増分更新のテーブルを含むパイプラインの反例は、更新の後のテーブルのどの行が要件の文に反したかを示す | 無し | ― | 新しい条件。前の版の「REQ-11 の 13」の、違反した行を示す部分を分けた（19 回目の指示の作業） | 未着手 | まだ作っていない。 | 無し |
| REQ-11 の 16 | 証明目標が対象にする入力の、宣言された入力テーブルの内容は、どれも反例のデータとして書ける | 13 | 覆っている（限界あり） | 利用シーンを書いた | 証明済み |  | `Verify.admissible_data` |
| REQ-11 の 17 | 実行時エラーの反例が原因を述べるとき、確認される内容は、その原因（ノード、クエリの箇所、行、エラーの種類）を含む | 14 | 覆っている | 利用シーンを書いた | 証明済み | 場所は、ノード、実行計画の中の位置、式の番号、式の中でエラーを起こす呼び出しの位置、行で表す。 | `Verify.runRefutes_cause`、＋`Verify.callOf_fact`、＋`Verify.sourceOf_fact`、＋`Verify.mergeClash_fact`、＋`GoogleSql.Core.Closure.causes_err`、＋`Verify.counterexample_error_placed`、＋`GoogleSql.Core.Closure.causes_all`、`Verify.postRefutes_no_cause`、`Verify.Counterexample.toTree_injective` |
| REQ-11 の 18 | 反例の実行が使う外部の処理の答えと実行の時刻は、結果を左右するかぎり、すべて反例のデータに書かれていて、答えは宣言された契約が許すものである | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業）。19 回目の指示の作業で、条件の文を書き直した | 証明済み |  | ＋`Verify.Counterexample.Presents.answers` |
| REQ-11 の 19 | 具体的な行の上で計算した実行結果は、形式モデルが許す結果である | 15 | 覆っている | 利用シーンを書いた | 証明済み |  | ＋`Verify.Counterexample.presents_of`、＋`Verify.postRefutes_of`、＋`Verify.runRefutes_of`、＋`Verify.Counterexample.world_conforms`、＋`Verify.Counterexample.world_conforms_of_base` |
| REQ-11 の 20 | 検査に通った反例は、仮想の入力テーブル・出力テーブル（または実行時エラー）・成り立たなかった条件として示す | 16 | 不足（小） | 表示を述べていなかった命題を外し、確かめ方を書いた | 実装に依存（機械の検査） | 命題が述べるのは、カタログの画面に、検証結果の挙げる反例と、その入力のすべての行と値と、確認された原因で失敗した呼び出しのオペランドの値があることである。 | ＋`Viewer.counterexample_there`、＋`Viewer.counterexample_input`、＋`Viewer.rows_there`、＋`Viewer.operand_said`、＋`Viewer.assumed_said`、＋`Viewer.early_said`、＋`Viewer.violated_condition`、＋`Viewer.confirmed_heading`、＋`Viewer.cause_said`、＋`Viewer.broken_key_said`、＋`Viewer.unconfirmed_said`、＋`Viewer.marked_there`、＋`Viewer.past_condition`、＋`Viewer.counterexample_output`、＋`Viewer.counterexample_error` |
| REQ-11 の 21 | 早い評価が許されることに依ると述べる反例は、書かれた順の評価では起こらないものである | 無し | ― | 新しい条件。条件の文と命題を突き合わせ、まだ述べる命題の無い部分を分けた（20 回目の指示の作業） | 未着手 | 書かれた順では起こらないことを確かめる証拠が、反例の書き方に無い。 | 無し |
| REQ-11 の 22 | 確認された反例の結果とエラーは、送る文の並びを、依存の順に、書かれたとおりに実行しても許される | 無し | ― | 新しい条件。条件の文と命題を突き合わせ、まだ述べる命題の無い部分を分けた（20 回目の指示の作業） | 証明が残っている | 証明してあるのは 2 つの部分である。 | 無し |

### REQ-12

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-12 の 1 | 結果が「証明済み」になるのは、判定が証明済みのときだけである | 1 | 覆っている | 利用シーンを書いた | 証明済み |  | `result_proved_iff`、`classify_proved_iff` |
| REQ-12 の 2 | 結果が「反例あり」になるのは、判定が反証のときだけである | 2 | 覆っている | 利用シーンを書いた | 証明済み |  | `result_refuted_iff` |
| REQ-12 の 3 | 未証明の結果には必ず理由があり、理由があるのは未証明の結果だけである | 3 | 覆っている | 利用シーンを書いた | 証明済み |  | `reason_some_iff`、`Verdict.reason_of_evidence`、`rowReasons_nil_iff` |
| REQ-12 の 4 | 技術的な失敗、対応範囲外、時間切れ、探索の打ち切りは、証明済みにも反例ありにもならない | 4 | 不足（小） | 検査の失敗が 5 で終わることを証明した | 証明済み |  | `failure_not_decisive`、`search_failure_unknown`、`failure_row_notProved`、＋`Verify.checkFailure_exit` |
| REQ-12 の 5 | 命題の結果が「証明済み」「反例あり」になる条件は、決まっている | 5 | 覆っている | 説明を直した | 証明済み |  | `rowResult_proved_iff`、`rowResult_refuted_iff`、`rowResult_refuted_not_proved` |
| REQ-12 の 6 | 未証明の理由「証拠なし」「証拠の食い違い」「対応範囲外」「入力が使えない」は、決まった場合にだけ挙がる | 6 | 不足（小） | 定理を加えた | 証明済み |  | `rowReasons_noEvidence_iff`、`rowReasons_conflicting_iff`、`rowOutcome_unsupported`、`rowOutcome_unusable`、`rowOutcome_prechecked`、＋`rowReasons_unsupported_iff`、＋`rowReasons_unusable_iff` |
| REQ-12 の 7 | 同じ命題に、検査を通った証明と確認済みの反例の両方があるときは、どちらも優先せず、食い違った証拠を示す | 7 | 不足（小） | 定理を加えた。説明を直した。C3-3 で、製品が受け取らない矛盾の証明についての部分を条件から外し、その定理を関連する定理にした。製品の実行で異常が証明と反例の食い違いだけであることの定理を加えた | 証明済み | 製品の報告は、食い違いだけを集めた一覧を持たない。 | `rowConflict_iff`、`conflict_reported`、`checkedProof_iff`、`checkedProof_ignores_sat`、`checkedProof_verdicts`、`checked_proof_counterexample_failure`、`hasConflict_unsound`、`rowReasons_conflicting_iff`、`hasAnomaly_unsound`、＋`Verify.run_anomaly_iff` |
| REQ-12 の 8 | 「証明済み」「反例あり」とされた命題は、形式モデルの上でそのとおりである | 8 | 覆っている（限界あり） | 利用シーンを書いた | 証明済み |  | ＋`Verify.proved_row_holds`、＋`Verify.confirmed_counterexample`、＋`Verify.verified_run`、`rowResult_proved_sound`、`rowResult_refuted_sound`、`rowResult_refuted_real` |

### REQ-13

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-13 の 1 | カーネルの再確認か監査に通らなかった証明は、エラーと判定し、証明済みにしない | 1 | 文の問題 | 利用シーンを書いた | 証明済み |  | `mismatch_or_audit_failure_error`、`classify_proved_iff` |
| REQ-13 の 2 | 検証が成立したなら、どの命題の証明も、依存する公理として記録されたものが、Lean の標準の 3 つ（propext、Classical.choice、Quot.sound）だけである | 2 | 未形式化。分けて一部を証明できる | 検証の成立から、公理が許したものだけであることを引く定理を加え、記録の完全さを分けた | 証明済み |  | ＋`Verify.established_axioms` |
| REQ-13 の 3 | 証明が依存する公理の記録に、漏れが無い | 2 | ― | 分けてできた条件 | 実装に依存（機械の検査） | 公理を集めるのは、Lean の環境を読む検証器のプログラムである。 | 無し |

### REQ-14

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-14 の 1 | 要件検証の報告は、何についての報告かを特定する | 1 | 覆っている | 利用シーンを書いた | 証明済み |  | `report_identifies`、＋`Verify.report_identity_json`、＋`Verify.report_identity_text`、＋`Verify.saved_identity` |
| REQ-14 の 2 | 成立した報告では、使われた証拠はすべて、報告に書かれた仕様の本文とツールの版に対して作られている | 2 | 不足（小） | 検証の成立から、受理された証拠を引く定理を加えた | 証明済み |  | `established_report_bound`、＋`Verify.established_accepted` |
| REQ-14 の 3 | 提示された証拠は、使われなかったものも含めて、どれも報告に現れる | 3 | 不足（小） | 証拠についての事実が報告に印刷されることを証明し、来歴についての文を外した | 証明済み |  | `attempt_reported`、`evidence_reported`、`unmatched_matches_none`、＋`Verify.evidence_printed`、＋`Verify.reports_same_items` |
| REQ-14 の 4 | 今回の証明目標を証明しなかった証拠も、報告から落とさず、その命題の行に、確かめた事実とともに示す | 4 | 不足（大） | 証拠についての事実が報告に印刷されることを証明し、来歴についての文を外した | 証明済み |  | `evidence_accounted`、＋`Verify.evidence_printed`、＋`Verify.row_evidence_printed`、＋`Verify.row_evidence_told`、＋`Verify.unused_nil` |

### REQ-16

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-16 の 1 | 報告の成否は、検証の成否そのものである | 1 | 覆っている | 利用シーンを書いた | 証明済み |  | `mkReport_established`、`mkReport_failed_nil` |
| REQ-16 の 2 | 成立した報告では、依存閉包は対応範囲内で、仕様の命題の行はすべて「証明済み」である | 2 | 覆っている | 利用シーンを書いた | 証明済み |  | `mkReport_pass` |
| REQ-16 の 3 | 仕様の命題のそれぞれに、ちょうど 1 行があり、ほかの行は無い | 3 | 覆っている | 利用シーンを書いた | 証明済み |  | `mkReport_obligations` |
| REQ-16 の 4 | 「証明済み」の行は証明であり、その行に並ぶ前提が、その命題が依る前提である | 4 | 覆っている（限界あり） | 利用シーンを書いた | 証明済み |  | `mkReport_proved_sound` |
| REQ-16 の 5 | 「反例あり」の行と、報告の反例は、形式モデルの上のものである | 5 | 覆っている（限界あり） | 利用シーンを書いた | 証明済み |  | `mkReport_refuted_sound`、`mkReport_counterexamples` |
| REQ-16 の 6 | 仕様が明示した前提は、すべて、宣言したテーブルと今回の検証での使用の区分とともに報告に挙がる | 6 | 不足（小） | 定理を加えた。説明を直した | 証明済み |  | `mkReport_assumptions`、`mkReport_assumptionRows`、＋`Verify.rowsOnce_same` |
| REQ-16 の 7 | 報告は、外部の入力テーブルのどの列が REQUIRED であることに証明目標が依っているかを、外部で確かめる前提として挙げる | 7 | 未形式化。いま証明できる | REQUIRED の列と入力スキーマが報告に載ることを証明した | 証明済み |  | ＋`Translate.mem_requiredNames`、＋`Verify.inputSchema_listed`、＋`Verify.required_named` |
| REQ-16 の 8 | 検証の条件は、整合性・来歴・証明の 3 つの観点に分けて読める | 9 | 不足（小） | 説明を直した | 証明済み | 製品の報告は、条件を 1 つの一覧で示し、観点は表示しない。 | `mkReport_aspects`、`mkReport_established_aspects` |
| REQ-16 の 9 | 技術的な異常は、対象の命題と食い違った証拠とともに報告に現れ、異常が無ければ現れない | 10 | 不足（小） | 条件の文を直した。定理を加えた | 証明済み | 製品の報告は、異常だけを集めた一覧を持たない。 | `conflict_reported`、`conflicts_nil_iff`、`decided_consistent`、＋`Verify.run_anomaly_iff`、＋`Verify.conflict_printed`、＋`Verify.row_evidence_printed` |
| REQ-16 の 10 | 明示された前提を、今回受理された証明が使ったもの（外部確認が必要）と、今回の証明では未使用のものに分けて示し、使用状況が確定できないときは、そう示す | 11 | 覆っている | 変更なし | 証明済み |  | `assumptionUse_iff`、`mem_assumptionsWith_iff`、`unused_sound_usage` |
| REQ-16 の 11 | 検証が成立したとき、明示された前提はどれも、「外部確認が必要」と「今回の証明では未使用」のちょうど一方に並ぶ | 12 | 覆っている | 利用シーンを書いた | 証明済み |  | `established_assumptions_partition` |
| REQ-16 の 12 | 「使われた」と報告される前提は、受理された証明が証明した証明目標の仮定である | 13 | 覆っている | 利用シーンを書いた | 証明済み |  | `mem_rowUsed_iff`、`rowUsed_checked_goal`、`rowUsed_sub_stated`、`row_used_iff` |
| REQ-16 の 13 | 証明済みの命題は、受理された証明が使う前提だけのもとで成り立ち、上流のテーブルについての定理を使った証明でも同じである | 14 | 覆っている（限界あり） | 利用シーンを書いた | 証明済み |  | `rowUsed_sufficient`、`established_holds_under_confirmed`、`proved_goal_generated` |
| REQ-16 の 14 | 命題の行は、受理された証明が使う前提のそれぞれが、対象テーブルの更新前の状態について作成者が述べたものか、対象テーブルについて Flowtract が置いたものか、対象テーブル以外についてのものかを示す | 15 | 覆っている（限界あり） | 利用シーンを書いた。19 回目の指示の作業で、条件の文を書き直した | 証明済み |  | `row_used_iff`、＋`Premise.about_iff`、＋`Premise.otherInputs_any_prestate`、＋`Premise.preState_created` |
| REQ-16 の 15 | 対象テーブルが増分更新のノードであるとき、命題の行は、受理された証明が、テーブルがまだ無い状態からの実行と、テーブルが既にある実行のそれぞれについて、どこまでに及ぶかを示し、示す範囲は、証明が確立していることを超えない | 16 | 不足（小） | 初期状態と維持の報告が、どの更新前の状態も覆うことを証明した | 証明済み | この範囲は、製品の報告（文と JSON）では命題ごとに書き出す。 | `coverageOf_spec`、`coverage_only_proved`、＋`coverage_creation`、`coverage_every_prestate`、＋`coverage_success_every_prestate`、＋`coverage_success_creation` |
| REQ-16 の 16 | 対象テーブルが増分更新のノードであるとき、報告は、同じ文と種類を持つ命題の行を、初期状態について確立しているものと、テーブルが既にある実行について確立しているものに分けて、それぞれが依る前提とともに並べる | 17 | 覆っている（限界あり） | 利用シーンを書いた。19 回目の指示の作業で、`verify` が増分更新のテーブルを扱うようになり、製品の経路ができた | 証明済み | このまとめは、製品の JSON の報告に書き出す。 | `statementCoverage_reported`、`mem_coveringRows_iff` |
| REQ-16 の 17 | 1 つの文が何度も読みうる外部の入力があれば、検証の報告は、その行が文の中で変わらないことを、入力の名前とともに、外部で確認する前提として挙げる | 無し | ― | 新しい条件。行が文と文の間で変わることはモデルに含まれるので、前提は、1 つの文の中についてだけ残る（19 回目の指示の作業） | 証明済み | 一覧から外れるのは、1 つのテーブルを 1 度だけ読むと分かる場合だけである。 | ＋`Verify.inputsUnchanged_listed` |
| REQ-16 の 18 | 行を次の実行に持ち越すテーブルがあるパイプラインの検証の報告は、行アクセスポリシーやデータマスキングが、実行するアカウントからそのテーブルの行と値を隠していないことを、テーブルの名前とともに、外部で確認する前提として挙げる | 無し | ― | 対応範囲を広げるために加えた | 証明済み | 規則が実際に無いことは、Flowtract の外で確かめる。 | ＋`Verify.rowsVisible_listed` |
| REQ-16 の 19 | SELECT、INSERT、MERGE などのどの文でも、書かれたとおりには 2 度以上参照する外部の入力は、検証の報告の、文の中で行が変わらないことの前提に必ず挙がる | 無し | ― | 新しい条件。条件の文と命題を突き合わせ、まだ述べる命題の無い部分を分けた（20 回目の指示の作業） | 証明済み | 書かれた名前とは、解析器の答えにある名前で、参照されない WITH の中のものも数える。 | ＋`Verify.read_twice_listed`、＋`Verify.written_twice_listed` |
| REQ-16 の 20 | 1 度だけ書かれ、1 つの文の実行の中で何度も評価される外部の入力の参照についても、行が文の中で変わらないことが、外部で確認する前提に挙がる | 無し | ― | 新しい条件。条件の文と命題を突き合わせ、まだ述べる命題の無い部分を分けた（20 回目の指示の作業） | 証明済み | 何度も評価されうるとは、行ごとに計算されうる副問い合わせと、再帰の段の中で読むことである。 | ＋`Verify.read_again_listed` |

### REQ-17

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-17 の 1 | 終了コードが 0 になるのは、要件検証が成立したとき、成果物の検査で問題が無かったとき、答えを返す操作が完了したときだけである | 1 | 覆っている | 定理を加えた | 証明済み |  | `Cli.exit_verify`、`Cli.exit_zero_iff`、＋`Verify.fault_exit`、＋`Verify.outcome_zero`、＋`Verify.outcome_zero_iff` |
| REQ-17 の 2 | 要件検証の終了コードが 1 になるのは、入力が使え、処理が対応範囲内にあり、証拠に矛盾が無く、それでも証明が足りないか、SQL の出力の列が仕様と違うとき、かつそのときに限る | 2 | 覆っている | 終了コード 1 になるちょうどの条件を証明した。20 回目の指示の作業で、条件の文を書き直した | 証明済み |  | `Cli.exit_verify_one_iff`、`exit_notEstablished_iff`、＋`Verify.outcome_one` |
| REQ-17 の 3 | 入力が使え、処理が対応範囲内なら、命題が 1 つも無い仕様の検証は、証拠が無ければ終了コード 1、証拠が添えられていれば終了コード 3 で終わり、それぞれの理由が報告に明示される | 4 | 文の問題 | 文を、命題が述べる範囲に合わせた | 証明済み |  | `empty_spec_no_evidence`、`empty_spec_with_evidence`、`failed_nonempty_iff`、`failed_evidenceMatched_iff`、`Report.exitClass_reason` |
| REQ-17 の 4 | 報告に至った要件検証の終了コードが 5 になるのは、ある命題に、検査を通った証明と確認済みの反例の両方が出されているとき、かつそのときに限る | 5 | 不足（小） | 定理を加えた。説明を直した | 証明済み |  | `Cli.exit_verify_five_iff`、`exit_failure_iff`、`checked_proof_counterexample_failure`、`checkedProof_iff`、`checkedProof_ignores_sat`、`hasConflict_of_proved`、`hasConflict_unsound`、`hasAnomaly_unsound`、`hasAnomaly_precheck`、＋`Verify.run_anomaly_iff`、＋`Verify.run_exit_five_iff` |
| REQ-17 の 5 | 前提を同時に満たす入力があることを証明できないだけの検証は、処理エラー（5）にも成立（0）にもならず、入力が使え、処理が対応範囲内なら、命題が未証明であること（1）として終わる | 6 | 不足（小） | 定理を加えた。説明を直した | 証明済み |  | ＋`stated_unwitnessed_not_accepted`、`Cli.exit_verify_one_iff`、`Cli.exit_verify_five_iff`、＋`Verify.run_anomaly_iff`、`rowReasons_conflicting_iff` |
| REQ-17 の 6 | 呼び出し方の誤り、使えない入力、対応範囲外、処理エラーは、それぞれ決まった、互いに違う 0 以外の終了コードになる | 7 | 覆っている | 利用シーンを書いた | 証明済み |  | `Cli.exit_classes`、`Cli.exit_two_iff`、`Cli.exit_five_iff`、`ExitClass.code_inj` |
| REQ-17 の 7 | 報告を伴う結果の終了の大分類は、報告の条件のうち、決まった順で最初に成り立たないものから決まる | 8 | 不足（小） | 終了コードを決める順の全体を証明した | 証明済み |  | `Report.exitClass_success_iff`、`Report.exitClass_not_usage`、`Report.exitClass_failure_iff`、`Report.exitClass_reason`、＋`exitClass_order` |
| REQ-17 の 8 | 失敗したビルドは、資源の上限への到達が特定できれば、どの OS でも処理エラー（5）で、特定できなければ、使えない入力（3）で終わる | 9 | 未形式化。分けて一部を証明できる | 上限が原因と特定できたときの区分を、どの OS でも 5 にした | 証明済み | 特定できることは OS によって違う。 | ＋`Cli.buildOutcome_exit`、＋`Cli.buildOutcome_none_iff` |
| REQ-17 の 9 | 証明の検査そのものが失敗したか、実行のデータをカーネルが確かめなかった検証は、処理エラー（5）で終わり、命題の結果を持つ報告を作らない | 無し | ― | カーネルが確かめなかったときに 5 で終わり、報告が無いことを証明した | 証明済み |  | ＋`Verify.checkFailure_exit`、＋`Verify.uncertified_exit`、＋`Verify.reportJson_no_result` |
| REQ-17 の 10 | 起動したプログラムの異常終了と、資源の上限や信号による中断も、処理エラー（5）で終わり、証拠や命題の結果として現れない | 9 | 未形式化。分けて一部を証明できる | 命題で述べられる部分を条件 9・10・14 に分けた | 実装に依存（機械の検査） | プログラムの終わり方を見て結果を決めるのは、製品のシェルと OS である。 | 無し |
| REQ-17 の 11 | 形式命題の無い条件が残っていることは、検証の成否を変えない | 10 | 覆っている | 利用シーンを書いた | 証明済み |  | `verify_ignores_unformalized` |
| REQ-17 の 12 | 起こりうる終了コードは、意味とともに自己記述に載る | 11 | 不足（大） | この操作がまだ製品に無いことを書いた | 証明済み |  | `Cli.describe_exit_codes` |
| REQ-17 の 13 | JSON の報告は、どの終わり方でも、終了コードとその理由を持ち、報告に至らなかった検証では、命題の結果を 1 つも持たない | 12 | ― | 分けてできた条件 | 証明済み |  | ＋`Verify.reportJson_exit`、＋`Verify.reportJson_no_result` |
| REQ-17 の 14 | 文の報告と JSON の報告は、同じ実行について、同じ内容を述べる | 12 | ― | 分けてできた条件 | 証明済み | 項目の 1 つ 1 つについて、文と JSON が同じことを述べることを命題にしているのは、命題の識別子と結果（result_forms_agree）、証明されていない理由の文（reasons_printed）、形式命題の無い条件とその理由（unformalized_printed）、出力の列の食い違い（columns_printed）である。 | ＋`Verify.reports_same_items`、＋`Verify.reports_same_premises`、＋`Verify.trust_titles_printed`、＋`Verify.result_forms_agree`、＋`Verify.warnings_in_text`、＋`Verify.one_batch_said`、＋`Translate.render_warns`、＋`Verify.reasons_printed`、＋`Verify.unformalized_printed`、＋`Verify.columns_printed` |
| REQ-17 の 15 | 処理の失敗と中断という結果の終了コードは 5 であり、その報告は、命題の結果を 1 つも持たない | 無し | ― | 新しい条件。条件の文と命題を突き合わせ、定理のある部分を分けた（20 回目の指示の作業） | 証明済み | プログラムの終わり方を見て、どの結果にするかを決めるところは、命題の無い条件が扱う。 | `Cli.exit_classes`、＋`Verify.reportJson_no_result` |

### REQ-18

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-18 の 1 | 検査が問題を報告しないのは、受け入れられる成果物だけである | 1 | 不足（小） | 検査が問題を挙げないことの意味を、ちょうどの条件で証明した | 証明済み | 証明の検査は、証拠の一覧の全体を調べる。 | `Assist.diagnose_nil_iff`、＋`Verify.proofOutcome_zero`、＋`Verify.draftProblems_nil_iff` |
| REQ-18 の 2 | 検査の終了コードが 0 になるのは、受け入れられる成果物のとき、かつそのときに限る | 2 | 不足（小） | 検査が問題を挙げないことの意味を、ちょうどの条件で証明した | 証明済み |  | ＋`Verify.proofOutcome_zero`、＋`Verify.draftOutcome_zero`、`Assist.exit_check` |
| REQ-18 の 3 | 検査で受け入れられた証明は、検証が数える証拠である | 3 | 覆っている | 利用シーンを書いた | 証明済み |  | `Assist.accepted_proof_counts`、`Assist.accepted_proof_row` |
| REQ-18 の 4 | 証明を書くための材料を、作業パッケージとして受け取れる | 4 | 不足（小） | 修正用のパッケージを製品がまだ作らないことを書いた | 証明済み | 修正の作業パッケージを製品が出すのは、要件の下書きについてだけである（instruct --task repair --artifact requirement）。 | `Assist.prove_package`、`Assist.repair_package`、＋`Assist.usable_iff`、＋`Verify.package_texts`、＋`Verify.package_printed` |

### REQ-19

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-19 の 1 | 出力先を指定しない限り、ビルド領域の外の利用者のファイルへの書き込みは許可されない（--apply yes を付けた upgrade が、指定されたプロジェクトの lakefile.toml と lean-toolchain を書き換え、形式パッケージのコンパイル済みのモジュールを置くことを除く） | 1 | 覆っている（限界あり） | ビルド領域の外の、利用者のファイルについての文に絞った。20 回目の指示の作業で、条件の文を書き直した | 証明済み |  | `Effects.no_write_without_out`、`Effects.save_only_verify`、＋`Effects.amend_only_upgrade_apply` |
| REQ-19 の 2 | ビルド領域の外の利用者のファイルへの書き込みが許可されるのは、呼び出しが指定した出力先か保存先の中の、単純な名前のファイルだけである（--apply yes を付けた upgrade が、指定されたプロジェクトの lakefile.toml と lean-toolchain を書き換え、形式パッケージのコンパイル済みのモジュールを置くことを除く） | 2 | 不足（小） | ビルド領域の外の、利用者のファイルについての文に絞った | 証明済み |  | `Effects.write_confined`、＋`Effects.safePath_stays` |
| REQ-19 の 3 | 読み取る場所として名指したディレクトリそのものには、ビルド領域の外の利用者のファイルを書き込まない（--apply yes を付けた upgrade が、指定されたプロジェクトの lakefile.toml と lean-toolchain を書き換え、形式パッケージのコンパイル済みのモジュールを置くことを除く） | 3 | 不足（小） | ビルド領域の外の、利用者のファイルについての文に絞った。20 回目の指示の作業で、条件の文を書き直した | 証明済み |  | `Effects.inputs_not_written`、＋`Effects.amend_only_upgrade_apply` |
| REQ-19 の 4 | 実行が入力として読むファイルは、生成したまま変更されていないものを除き、どのオプションを付けても、作り替えない | 無し | ― | 新しい条件。入力ファイルの保護を形式化した | 証明済み |  | ＋`Effects.outputs_keep_inputs`、＋`Effects.writeEffect_input` |
| REQ-19 の 5 | カタログを作る操作は、読むファイルも、以前のカタログの記録に無い既存のファイルも、削除せず、作り替えない | 無し | ― | 新しい条件。入力ファイルの保護を形式化した | 証明済み | 調べたあとに OS がファイルの削除や移動を拒んだ場合や、書き直しの途中で強制終了した場合は、以前のカタログの一部が失われることがある。 | ＋`Effects.catalog_keeps_inputs` |
| REQ-19 の 6 | 生成したまま変更されていないファイルとビルド領域のロックのファイルを除き、既存のファイルは、明示のオプションなしに置き換えない | 4 | 覆っている（限界あり） | ビルド領域の外の、利用者のファイルについての文に絞った | 証明済み |  | `Effects.no_overwrite_unless_explicit` |
| REQ-19 の 7 | 明示のオプションなしに置き換えるのは、生成したまま誰も変更していないファイルだけである | 5 | 覆っている（限界あり） | 説明を直した | 証明済み | 人が、変更した内容のハッシュ値を自分で 1 行目に書いた場合は、変更されていないファイルと区別できない。 | `Effects.writeEffect_keeps_changes`、`Effects.unchanged_generated`、`Effects.generated_unchanged`、`Effects.generated_unchanged_of_hash` |
| REQ-19 の 8 | ビルド領域への作用は、プロジェクトをビルドする操作が、指定されたプロジェクトの中で行うものに限る | 6 | 覆っている | 利用シーンを書いた | 証明済み | 以前の実行がコンパイルしたモジュールを使い直さないこと、写しが一時点の内容であることは、製品の実装（シェルのコード）の振る舞いで、定理の内容ではない（信頼境界の記述と、製品の実装の検査に委ねる）。 | `Effects.area_confined`、`Effects.area_only_when_building` |
| REQ-19 の 9 | 既にあるもののうち削除が許可されるのは、ビルド領域のビルド用ディレクトリと、明示のオプションでカタログを書き直すときの、以前のカタログのファイルと、setup が自分の置き場所と作業用ディレクトリから消すものだけである | 7 | 不足（大） | 決まっている例外を、文に加えた。20 回目の指示の作業で、条件の文を書き直した | 証明済み | 以前のカタログのファイルに人が手を入れていても、書き直せば失われる。 | ＋`Effects.removal_only`、`Effects.removal_confined`、＋`Effects.recordedFiles_generated`、＋`Provision.foreign_kept` |
| REQ-19 の 10 | describe・check・read は、どのオプションを付けても、ビルド領域の外の利用者のファイルを作らず、置き換えない | 8 | 不足（小） | ビルド領域の外の、利用者のファイルについての文に絞った | 証明済み |  | `Effects.answer_operations_write_nothing` |
| REQ-19 の 11 | init は既にあるファイルを置き換えず、書くファイルか lakefile.lean・lake-manifest.json の一つでも既にあれば何も書かない。upgrade は --apply yes が無ければ何も書かず、付けたときも、内容を変えるのは、lakefile.toml の形式パッケージの要求の rev と subDir の行と、lean-toolchain だけで、変えない行はバイトのまま残す（形式パッケージのコンパイル済みのモジュールを置くことは、次の条件が述べる） | 無し | ― | 新しい条件。init と upgrade（E6）が書くファイルを述べた | 証明済み | init が書くのは新しいプロジェクトのひな形であり、その内容が利用者のパイプラインに合っていることは述べていない。 | ＋`Setup.init_writes_nothing_over`、＋`Setup.init_all_or_nothing`、＋`Setup.upgrade_without_apply_writes_nothing`、＋`Setup.upgrade_files_named`、＋`Setup.upgrade_edits_named`、＋`Setup.upgrade_lakefile_keeps`、＋`Setup.upgrade_steps_complete`、＋`Setup.textOf_linesOf`、＋`Effects.amend_only_upgrade_apply` |
| REQ-19 の 12 | init と --apply yes を付けた upgrade は、リリースに入っている形式パッケージのコンパイル済みのモジュールを、何も無い場所にだけ置く。以前のリリースのためにコンパイルされたものは、置き換えも削除もせず、使われていない名前に移す | 無し | ― | 新しい条件。コンパイル済みのモジュールをリリースに入れることに伴って加えた（20 回目の指示の作業） | 証明済み | 置いただけでは、何も検証したことにならない。 | ＋`Setup.placement_keeps`、＋`Setup.init_places_fresh`、＋`Setup.upgrade_places_keeping`、＋`Setup.upgrade_without_apply_writes_nothing`、＋`Effects.place_only_init_upgrade`、＋`Setup.placed_permitted` |
| REQ-19 の 13 | 出力先や出力ファイルの場所が入力かどうかは、リンク、短い名前、大文字小文字の違いをたどった、実際の場所で見分ける | 無し | ― | 新しい条件。実際のファイルシステムで確かめる部分 | 実装に依存（機械の検査） | パスが実際にどの場所を指すかは、OS のファイルシステムが決める。 | 無し |
| REQ-19 の 14 | 製品の実装は、許可された作用だけを行う | 9 | 未形式化。実装の検査 | 説明を直した。確かめ方を書いた | 実装に依存（機械の検査） | 形式仕様は、許可する作用を決めている。 | 無し |

### REQ-20

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-20 の 1 | 外部との通信は、どの呼び出しでも許可されない | 1 | 覆っている（限界あり） | 利用シーンを書いた | 証明済み |  | `Effects.no_network` |
| REQ-20 の 2 | 許可された作用だけから成る実行には、外部との通信が含まれない | 2 | 覆っている（限界あり） | 利用シーンを書いた | 証明済み | 実装の義務 OBL-EFFECT-002 は未証明で、製品の実装については何も確立していない。 | `Effects.permitted_safe`、`Obligations.effects_bounded_safe` |
| REQ-20 の 3 | 製品の実装そのものは、実際に外部と通信しない | 3 | 未形式化。実装の検査 | 固定したパッケージを取り寄せないようにし、検査の範囲を書いた | 実装に依存（機械の検査） | 実行ファイルの動作についての条件で、形式仕様の規則（通信を許可しない）とプログラムとの対応は証明していない。 | 無し |

### REQ-21

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-21 の 1 | 変換の結果の内容が同じなら、証明目標は、フレームワークに依らず同じである | 1 | 不足（小） | 変換の結果が同じなら、証明目標と終わり方が同じであることを、製品が動かす定義について証明した | 証明済み | 宣言の識別値が違う場合は、この要件の、命題の無い条件が扱う。 | ＋`Verify.goals_same_content`、`Adapter.normalize_neutral` |
| REQ-21 の 2 | 変換の結果の内容が同じなら、検証の終了コードと、命題ごとの結果と理由は、フレームワークに依らない | 2 | 不足（大） | 変換の結果が同じなら、証明目標と終わり方が同じであることを、製品が動かす定義について証明した | 証明済み | 宣言の識別値が違う場合は、この要件の、命題の無い条件が扱う。 | ＋`Verify.outcome_same_content` |
| REQ-21 の 3 | 要件検証の呼び出しは、フレームワーク・SQL 方言・実行エンジンの 3 つを、すべて明示している | 3 | 覆っている | 利用シーンを書いた | 証明済み |  | `Cli.verify_names_combination` |
| REQ-21 の 4 | 対応している組合せは、既知のフレームワークと、形式意味論のある SQL 方言・実行エンジンの組だけである | 4 | 覆っている（限界あり） | 利用シーンを書いた | 証明済み |  | `Cli.supported_combination` |
| REQ-21 の 5 | 対応していない組合せと、コンパイル済みの成果物・実行設定と食い違った組合せは、推測で処理しない | 5 | 不足（小） | 方言とエンジンの組の検査を、変換の手順について証明した | 証明済み |  | ＋`Translate.step_combination_checked`、`Cli.combination_checked`、`Cli.framework_mismatch_rejected`、`Cli.combination_exit`、`Adapter.declared_framework_checked` |
| REQ-21 の 6 | 操作 read が答えを届けるのは、明示された枠組み・方言・エンジンが、成果物から見分けた枠組みと、成果物に書かれた実行先に一致するときだけである | 6 | 文の問題 | 説明を直した | 証明済み |  | `Adapter.judge_delivered` |
| REQ-21 の 7 | 実行設定が対応していない SQL 方言または実行エンジンを示す実装の検証は、成立しない | 7 | 覆っている（限界あり） | 利用シーンを書いた | 証明済み |  | `unsupported_environment_rejected` |
| REQ-21 の 8 | GoogleSQL の意味論と、GoogleSQL の解析器の答えからの変換は、独立した領域にまとまっており、方言に依らない部分を読み込まない | 8 | 未形式化。人の判断か大きな拡張 | オーナーの決定（C3-4）に合わせて条件を書き直した。GoogleSQL の意味論を独立した領域に分け、境界を機械の検査にした。19 回目の指示の作業で、条件の文を書き直した | 実装に依存（機械の検査） | モジュールが何を読み込むかは Lean の命題として述べられないので、形式命題は無く、機械的な検査で確かめる。 | 無し |
| REQ-21 の 9 | 使う入力の宣言が同じなら、プロジェクト全体のスキーマの宣言が違っても、検証の終了コードと、命題ごとの結果と理由は同じである | 無し | ― | 新しい条件。条件の文と命題を突き合わせ、まだ述べる命題の無い部分を分けた（20 回目の指示の作業） | 証明が残っている | スキーマの宣言の全体の識別値は、Flowtract が加える前提の名前と、検証の版の識別に入っている。 | 無し |

### REQ-22

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-22 の 1 | 形式仕様の実行できる定義は、Lean の定義そのものを実行する。別に書いた実装を使うのは、Lean のプログラムを動かす前か、動かさない操作で必要になる、ここに挙げたものだけである | 1 | 未形式化。実装の検査 | 別に書いた実装のすべてと、その理由を挙げた | 実装に依存（コードのレビュー） | 製品のプログラムの作り方についての条件であり、形式仕様の中からは述べられない。 | 無し |
| REQ-22 の 2 | 形式仕様の定義を速くするための実装は、定義と等しいことが証明されている | 2 | 不足（小） | 置き換えた 3 つの実装を挙げ、証明の無いカタログ側の 1 つを書いた | 証明済み | カタログを作るプログラム（formal/Generator）は、形式仕様の定義の外にある。 | `Reach.reach_eq_impl`、＋`Translate.renderJson_eq_fast`、＋`Verify.Saved.feeds_eq_fast`、＋`GoogleSql.Tree.Stages.conv_eq_by`、＋`Translate.Delivered.premises_eq_by`、＋`GoogleSql.Core.nameEq_run`、＋`GoogleSql.Core.Stages.clocked_eq_by`、＋`GoogleSql.Core.Stages.sizes_run`、＋`GoogleSql.Core.Stages.typed_run`、＋`Translate.oneMoment_eq_by` |
| REQ-22 の 3 | 参照定義と一致する実装は、参照定義について証明した性質を受け継ぐ | 3 | 覆っている（限界あり） | 利用シーンを書いた | 証明済み |  | `Obligations.parse_refines`、`Obligations.exit_code_refines`、`Obligations.limits_refines`、`Obligations.effects_bounded_safe` |
| REQ-22 の 4 | Lean のまま実行するときに残る信頼境界を明示する | 4 | 未形式化。人の判断 | 説明を直した。確かめ方を書いた | 人の判断 | 信頼しているものの挙げ方に漏れが無いことは、形式仕様の外にあるものについての判断なので、人が確かめる。 | 無し |

### REQ-23

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-23 の 1 | 事後条件の性質は、失敗について何も述べない | 1 | 覆っている（限界あり） | 定理を加えた。説明を直した | 証明済み |  | ＋`partialCorrect_only_success`、`partialCorrect_of_noSuccess`、＋`Verify.postGoal_partial` |
| REQ-23 の 2 | 事後条件の義務と正常終了の義務は、別の証明目標になる | 2 | 不足（小） | 定理を加えた。説明を直した | 証明済み |  | `genGoal_inj`、`proved_goal_generated`、`substitution_error`、＋`Verify.expected_kind` |

### REQ-24

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-24 の 1 | 命題が 1 つも無い仕様の要件検証は、成立せず、終了コード 0 で終わらない | 1 | 覆っている | 利用シーンを書いた。C3-5 で、これに含まれる REQ-17 の旧条件 3 を統合した | 証明済み |  | `empty_rejected`、`failed_nonempty_iff`、`empty_spec_no_evidence`、`empty_spec_with_evidence`、＋`Cli.exit_verify`、＋`Verify.no_proposition_not_established` |
| REQ-24 の 2 | 検証の証明の条件が成り立つのは、仕様のすべての命題が証明済みと報告されるとき、かつそのときに限る | 2 | 覆っている | 利用シーンを書いた | 証明済み |  | `obligations_all_proved` |
| REQ-24 の 3 | 検証が成立したなら、入力の仕様の本文から読み取った命題は、すべて証明済みである | 3 | 不足（小） | 定理を加えた。説明を直した | 証明済み |  | `verify_covers_read_spec`、`omitted_proposition_rejected`、`changed_assumptions_rejected`、＋`Verify.established_every_proposition`、＋`Spec.System.identity_keys` |
| REQ-24 の 4 | 同じ識別子と種類の命題が 2 つある仕様の検証は、成立しない | 4 | 覆っている | 利用シーンを書いた | 証明済み |  | `duplicate_keys_rejected` |

### REQ-25

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-25 の 1 | 明示された前提の充足可能性が確認されていなければ、証明済みにも条件つきにも判定しない | 1 | 覆っている | 変更なし | 証明済み |  | `stated_unwitnessed_not_accepted`、`classify_proved_iff`、`classify_conditional_iff` |
| REQ-25 の 2 | 前提が互いに矛盾することの証明は、証拠として受け付けない。前提を同時に満たす入力があることを証明できなかった命題は未証明とし、前提が矛盾すると示されたとは報告しない | 2 | 不足（小） | C3-3 で、矛盾の証明を証拠として受け付けず、証明できなかったことを矛盾と報告しない条件に書き直し、報告の理由についての定理を加えた。前提の矛盾を判定する定義の定理は関連する定理にした | 証明済み |  | ＋`Verify.run_no_invalid`、＋`Verify.run_reasons_no_contradiction` |
| REQ-25 の 3 | 仕様に明示されていない前提を使う証拠は、正しい証明による検証の成立を妨げず、検証の仕組みの異常にも数えない | 無し | — | C3-3 で、旧条件 2 にあった、明示されていない前提を使う証拠についての部分を、独立した条件にした | 証明済み | 足した証拠についての問いにカーネルが答えを返さなければ（資源の上限に達したときなど）、実行は終了コード 5 で終わり、検証は成立しない（run_one_more_unstated の前半）。 | `unstated_evidence_no_effect`、`unstated_evidence_no_anomaly`、＋`Verify.run_one_more_unstated` |
| REQ-25 の 4 | 検証が成立したなら、どの命題でも、明示された前提を同時に満たす入力が存在する | 4 | 不足（小） | 成立した検証の前提に、満たす入力があることを、ビューを含めて証明した | 証明済み | 増分更新のテーブルがまだ無い場合や、一部だけが在る場合については、前提をすべて満たす入力があることを、別には述べない。 | ＋`Verify.established_satisfiable`、`proved_semantics`、＋`Viewer.rows_said` |

### REQ-26

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-26 の 1 | 検証が成立したなら、依存閉包は、最終テーブルから到達できる上流とちょうど一致する（不足も余分も無い） | 1 | 不足（大） | 定理を加えた。説明を直した | 証明済み | ここでの上流は、読み取りが依存として挙げるものである。 | ＋`Translate.step_closure_exact`、`verify_version_sound`、`Dependency.checkClosure_reachable` |
| REQ-26 の 2 | コンパイル成果物に情報が欠けていることを理由に、内部の依存を外部の入力に置き換えない | 2 | 不足（大） | 読むテーブルがすべて宣言され、宣言された依存が自分自身でなく前に並ぶことを証明した。読まない依存の宣言は、18 回目の指示に合わせて許した | 証明済み |  | ＋`Translate.step_reads_declared`、＋`Adapter.judge_delivered`、`Adapter.dangling_dependency_rejected`、`verify_reads_declared` |
| REQ-26 の 3 | 宣言された依存先のうち、SQL が読まないものは、断る理由にならず、依存閉包に含まれ、検証の報告に名前が挙がる | 無し | ― | 読まない依存の宣言を許す決定（18 回目の指示）に合わせて加えた | 証明済み | Dataform のアサーションへの依存は、アサーションが形式モデルに無いので、依存閉包に含めず、順序だけの依存として別に挙げる。 | ＋`Dependency.unread_dependency_accepted`、＋`Translate.step_reads_declared`、＋`Translate.step_inputs_read`、＋`Verify.inputs_legitimate`、＋`Verify.readings_legitimate`、＋`Verify.unread_reported`、＋`Verify.reports_same_items`、＋`GoogleSql.Core.Closure.good_view` |
| REQ-26 の 4 | SQL が読まない依存先の宣言を加えても、その依存先の処理が対応範囲にある限り、変換の全体がそれを理由に断ることは無い | 無し | ― | 新しい条件。条件の文と命題を突き合わせ、まだ述べる命題の無い部分を分けた（20 回目の指示の作業） | 証明が残っている | 命題が述べるのは、依存閉包の検査（unread_dependency_accepted）についてだけである。 | 無し |

### REQ-28

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-28 の 1 | 上限を持つどの操作にも、有限で正の、時間の上限とメモリの上限が決まる | 1 | 不足（小） | 上限や例外の無い操作を断り、述べる範囲に合わせた | 一部を証明済み | カタログを組み立てる操作 docs-site は、Lean のプログラムを起動せず、上限のオプションを持たず、どの上限も適用しない。 | `Cli.limits_positive` |
| REQ-28 の 2 | 上限を指定しなければ既定の上限が適用され、コマンドラインのオプションで指定すれば、その値が適用される | 2 | 不足（小） | 既定の値を、オプションごとに証明した | 証明済み |  | `Cli.limits_default`、`Cli.limits_given`、`Cli.parse_ok_iff` |
| REQ-28 の 3 | プログラムを起動する操作は、どれも時間とメモリの上限のオプションを受け付ける | 3 | 覆っている | 利用シーンを書いた | 証明済み |  | `Effects.limits_cover_programs`、＋`Effects.limits_cover_starts` |
| REQ-28 の 4 | 中断の結果は、成功にも、要件の不成立にもならず、時間切れを申告した証拠は、証明済みにも反例にもならない | 4 | 覆っている | 利用シーンを書いた | 証明済み |  | `Cli.exit_classes`、`ExitClass.code_inj`、`failure_not_decisive` |
| REQ-28 の 5 | 途中で止まった実行が行ったことは、すべて許可の範囲内である | 5 | 覆っている（限界あり） | 説明を直した | 証明済み | これは、作用の規則の上での、作用の列についての性質である。 | `Effects.permitted_prefix` |
| REQ-28 の 6 | 時間の上限はどの OS でも、メモリの上限は Windows と Linux でだけ、Lean の内部の制限に依らず、外部プロセスや OS の仕組みで課される | 6 | 未形式化。実装の検査 | 上限の仕組みの違いを、OS ごとに書いた | 実装に依存（機械の検査） | 上限を課すのは、製品のシェルと OS の仕組みである。 | 無し |
| REQ-28 の 7 | 中断された検証は、どの上限で中断されたかとともに報告される | 7 | 未形式化。いま証明できる | 定理を加えた。説明を直した | 証明済み | 人が読む文の言い回しについての命題は無い。 | ＋`Verify.interrupted_names_limit`、＋`Verify.endJson_exit`、＋`Verify.endJson_not_established`、＋`Verify.reportJson_exit` |
| REQ-28 の 8 | 中断によって、書きかけの出力や既存の成果物が、壊れた状態で残らない | 8 | 未形式化。実装の検査 | 説明を直した。確かめ方を書いた | 実装に依存（機械の検査） | ファイルをどの順に書き、どこで止まりうるかは、シェルと OS の動作である。 | 無し |

### REQ-30

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-30 の 1 | 起動が許されるのは、その操作に決められたプログラムだけである | 1 | 覆っている | 説明を直した | 証明済み |  | `Effects.spawn_bound`、＋`Effects.start_bound` |
| REQ-30 の 2 | ビルド領域の外の利用者のファイルへの書き込みが許されるのは、呼び出しが指定した出力ディレクトリか保存先のディレクトリの中の、単純な名前のファイルだけである（upgrade に --apply yes を付けたときの、プロジェクトの lakefile.toml と lean-toolchain を除く） | 2 | 不足（小） | 上限や例外の無い操作を断り、述べる範囲に合わせた。20 回目の指示の作業で、条件の文を書き直した | 証明済み |  | `Effects.write_confined`、`Effects.safeName_no_separator`、＋`Effects.hand_over_confined`、＋`Effects.amend_only_upgrade_apply` |
| REQ-30 の 3 | 読み取りが許されるのは、呼び出しが指定した場所と、指定されたプロジェクトと、そのマニフェストが挙げるパッケージのディレクトリだけである | 3 | 不足（大） | 決まっている例外を、文に加えた。20 回目の指示の作業で、条件の文を書き直した | 証明済み | マニフェスト（lake-manifest.json）を読むのは製品のプログラムで、その読み取りがビルドツールと同じであることは、命題に無い。 | ＋`Effects.reading_confined`、`Effects.read_confined` |
| REQ-30 の 4 | カタログのページは、外部から来た文字列を、マークアップやスクリプトとして解釈される位置に置かない | 4 | 未形式化。実装の検査 | 説明を直した。確かめ方を書いた。要素、属性、リンクの種類を閉じた一覧にし、そのことを証明した | 一部を証明済み | 命題が述べるのは、ページの要素の種類と属性が決まった一覧の中のものであり、リンクの行き先がいつもカタログの中であることである。 | ＋`Viewer.no_active_element`、＋`Viewer.links_inside` |
| REQ-30 の 5 | 利用者の Lean コードを処理する操作があること、その副作用を制限しないこと、隔離された環境の用意が利用者の責任であることを、コマンドラインの自己記述と利用案内に明示する | 5 | 未形式化。人の判断 | 説明を直した。確かめ方を書いた | 人の判断 | 命題が述べるのは、操作 describe の答えに、決めてある注記がすべてそのまま載ることである。 | ＋`SelfDescription.notes_told`、＋`SelfDescription.notes_printed` |

### REQ-31

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-31 の 1 | SQL が変換されるのは、どの句・関数・引数の型にも、定めた意味か、宣言された契約があるときだけである | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業） | 証明済み |  | ＋`Translate.step_run`、＋`Translate.step_checked`、＋`Translate.step_contracted`、＋`Translate.step_contracts`、＋`Translate.step_preserved`、＋`Translate.step_realized`、＋`Translate.step_failed` |
| REQ-31 の 2 | 依存閉包が対応範囲に無い依頼は、どんな証拠があっても、検証が成立しない | 2 | 不足（小） | 対応範囲の判定を、依存閉包の全体について証明した | 証明済み |  | ＋`Translate.step_closure`、＋`Translate.step_checked`、＋`Translate.step_contracted`、＋`Verify.established_deliverable`、`unsupported_closure_rejected` |
| REQ-31 の 3 | 更新方式に意味が定められていない増分更新のノードが依存閉包に 1 つでもあれば、どんな証拠があっても、検証は成立しない | 3 | 覆っている（限界あり） | 定理を加えた。説明を直した | 証明済み | キーを読み取れない宣言（文字列でも文字列の一覧でもないもの）と、パーティションの宣言の無い置き換えも「その他」になり、そのときの理由は方式の名前ではない。 | ＋`Translate.step_closure`、`Adapter.mapped_other_rejected` |
| REQ-31 の 4 | 実行設定または依存閉包が対応範囲に無いとき、証拠への判定は「対応範囲外」である | 4 | 覆っている | 利用シーンを書いた | 証明済み |  | `requirementVerdict_unsupported`、＋`Translate.step_outside` |
| REQ-31 の 5 | ノードの定義を解決できないこと、または意味を定めていない更新や機能のために閉包が対応範囲に無いときは、原因のノードが理由つきで報告される | 5 | 不足（大） | 範囲外の理由が、漏れなく挙がることを証明した。19 回目の指示の作業で、条件の文を書き直した | 証明済み | SQL の原因で変換が断るとき、挙げるのは最初に断ったノードだけである。 | ＋`Adapter.closureUnsupported_complete`、＋`nodeSupport_iff`、`closure_supported_nodes`、`closure_unsupported_located`、＋`Translate.step_outside` |
| REQ-31 の 6 | 要件が宣言する列の数と型が、対象テーブルのスキーマと違えば、検証は成立しない | 6 | 覆っている | 利用シーンを書いた | 証明済み |  | `column_type_mismatch_rejected`、`verify_columns_typed` |
| REQ-31 の 7 | 依存閉包に、table・view・materialized view・incremental・operation 以外の種類のノードが 1 つでもあれば、検証は成立しない | 7 | 不足（小） | 表・ビュー・増分更新のどれでもない種類と、グラフに無い名前のすべてに広げた | 証明済み |  | `unsupported_kind_rejected`、`other_kind_unsupported`、＋`Translate.step_closure` |
| REQ-31 の 8 | 書き込みが不可分でない設定、または、実行中のツールのものと違う意味論のダイジェストを持つ実装の識別では、検証は成立しない | 8 | 不足（小） | 説明を直した | 証明済み | 書き込みが不可分であるかどうかは、成果物に書かれておらず、Flowtract は確かめない。 | `unsupported_config_rejected` |
| REQ-31 の 9 | 成果物が、依存閉包のノードについて、形式的な意味を定めていない機能を宣言していれば、検証は成立せず、そのノードと機能が報告される | 9 | 不足（大） | 対応範囲の判定を、依存閉包の全体について証明した | 証明済み |  | ＋`Translate.step_closure`、＋`Adapter.closureUnsupported_complete`、`declared_unsupported_kind`、`Adapter.declared_unsupported_rejected`、`declared_unsupported_located` |
| REQ-31 の 10 | フレームワークの設定は、どれもちょうど一つの扱い（影響しない・結果に影響する・成否や順序や対象に影響する・対応しない）に分類され、その理由を持つ | 無し | ― | 新しい条件。設定を 4 つに分類するために加えた（19 回目の指示の作業） | 証明済み |  | ＋`Adapter.one_class`、＋`Adapter.Dataform.settings_classified`、＋`Adapter.Dbt.settings_classified`、＋`Adapter.setting_shown`、＋`Adapter.Dataform.settings_answered`、＋`Adapter.Dbt.settings_answered`、＋`Adapter.Dataform.written_shown`、＋`Adapter.Dbt.written_shown` |
| REQ-31 の 11 | 読み取りの規則は、対応している種別のノードと、その中の、規則が読むオブジェクトのすべてのキーを分類し、使われている「意味を定めていない機能」のキーと、知らないキー（dbt 1.x のモデルの設定と列の記述に直接書かれたものを除く）を、そのノードが対応範囲の外にある理由として挙げる。例外のキーは、名前を挙げた警告とともに受け入れる | 10 | 不足（小） | 入れ子の設定の、知らないキーと使われている機能のすべてに広げた。19 回目の指示の作業で、条件の文を書き直した | 証明済み |  | ＋`Translate.step_entries`、`Adapter.classify_unknown`、`Adapter.classify_feature`、`Adapter.classify_nil`、`Adapter.classifyAt_unknown`、`Adapter.Dataform.table_unknown_or_feature_unsupported`、`Adapter.Dataform.table_nested_unsupported`、`Adapter.Dbt.model_unknown_or_feature_unsupported`、`Adapter.Dbt.model_nested_unsupported`、`Adapter.supportedKind_iff_unsupported_nil`、`Adapter.unsupported_node_rejected`、＋`Adapter.Dataform.table_nested_key_unsupported`、＋`Adapter.Dbt.model_nested_key_unsupported`、＋`Adapter.Dbt.custom_key_unsupported`、＋`Adapter.Dbt.custom_key_warned`、＋`Adapter.Dbt.unread_nowhere`、＋`Adapter.Dataform.declaration_unsupported`、＋`Adapter.Dataform.schema_policy_unsupported`、＋`Adapter.Dbt.snapshot_unclassified_key`、＋`Adapter.Dbt.snapshot_unread_unsupported`、＋`Adapter.Dbt.snapshot_outside_hook`、＋`Adapter.Dbt.snapshot_warned` |
| REQ-31 の 12 | 組み込み以外のパッケージのマクロがあることだけを理由に、dbt の成果物を拒否しない | 11 | 不足（小） | 条件の文を直した。定理を加えた。条件を直接述べない定理を外した | 証明済み | 宣言された方式やマテリアライゼーションが対応していないときの拒否は、ほかの条件が扱う。 | ＋`Adapter.Dbt.added_macro_only_warns`、＋`Adapter.Dbt.added_macro_same_judgement` |
| REQ-31 の 13 | 組み込みのマクロに取って代わりうる名前のマクロは、警告として必ず挙げる | 11 | 不足（小） | 条件の文を直した。確かめ方を書いた | 証明済み | 命題は、当たるマクロのどれにも、その識別名と、そのマクロについて確かめることの文を持つ警告があることを述べる。 | `Adapter.Dbt.macro_replacement_warned` |
| REQ-31 の 14 | 前提を書いても、対応していない SQL の機能は検証できるようにならない | 12 | 覆っている | 変更なし | 証明済み |  | `unsupported_kind_rejected`、`unsupported_closure_rejected` |
| REQ-31 の 15 | 型が合わないために対応範囲に無い閉包でも、原因のノードが報告される | 13 | 不足（小） | 説明を直した | 証明済み | 原因のノードより後のノードについては何も述べない。 | `closure_illTyped_located`、＋`GoogleSql.Core.Stages.typed_iff_culprit`、＋`GoogleSql.Core.Stages.culprit_spec` |
| REQ-31 の 16 | 依存閉包の外の処理が閉包のテーブルに書き込みうることだけを理由に、対象を対応範囲外にしない。閉包の外からの干渉が無いことは、外部で確認する前提として報告に挙げる | 14 | 未形式化。いま証明できる | 閉包の外のノードが、結果を変えないことを証明した | 証明済み |  | ＋`Adapter.outside_never_rejects`、＋`Adapter.closureUnsupported_congr`、＋`Translate.step_noInterference_listed`、＋`Verify.reading_listed` |
| REQ-31 の 17 | 製品の実行で、変換と型の検査が食い違って終わるときも、終わりの文が、原因のノードの名前を挙げる | 無し | ― | 新しい条件。条件の文と命題を突き合わせ、まだ述べる命題の無い部分を分けた（20 回目の指示の作業） | 未着手 | まだ実現していない。 | 無し |

### REQ-32

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-32 の 1 | 結果が 1 つに決まらない SQL では、許される結果のどれか 1 つでも要件に反すれば、証明目標は成り立たない | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業） | 証明済み | 結果が、行の順序を除いて 1 つに決まることを一般に証明しているのは、次の条件が述べる形の SQL だけである。 | ＋`Verify.goals_iff`、＋`GoogleSql.Core.Cases.Dedup.status_not_determined`、＋`GoogleSql.Core.Cases.Dedup.one_latest`、＋`Translate.step_preserved`、＋`Translate.step_statements` |
| REQ-32 の 2 | 結果がエンジンの選択によらない形のパイプラインでは、正常実行が証明されていて、使う関数の依るもの（実行する利用者、エンジンの版など）が同じなら、同じ時刻の同じ入力に対する実行の結果は、行の順序を除いて 1 つに決まる | 無し | ― | 作り直した基礎モデルで失われていた、結果が決まる範囲の定理を戻した（18 回目の指示の作業）。19 回目の指示の作業で、条件の文を書き直した。20 回目の指示の作業で、条件の文を書き直した | 証明済み | 仕様が値を定めきっていない組み込み関数を使う SQL については、その関数の値も 2 回の実行で同じであることを仮定する（run_unique）。 | ＋`Verify.run_unique`、＋`Verify.run_unique_sameTime`、＋`Verify.run_unique_sameFunctions`、＋`Verify.run_unique_anytime`、＋`Verify.run_unique_sameDay`、＋`GoogleSql.Core.Closure.fixed_run` |
| REQ-32 の 3 | 失敗しない形のパイプラインは、宣言どおりの型の入力に対して、作成者の前提が無くても必ず成功する | 無し | ― | 作り直した基礎モデルで失われていた、結果が決まる範囲の定理を戻した（18 回目の指示の作業） | 証明済み | この形でない SQL が失敗するとは限らない。 | ＋`Verify.runGoal_total`、＋`Verify.satShown_total`、＋`GoogleSql.Core.Closure.total_run` |
| REQ-32 の 4 | WHERE や結合の条件が落とす行の上の計算も、先に行われて失敗しうるものとして扱う | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業） | 証明済み | 実際の BigQuery が、許される失敗のすべてを起こすわけではない。 | ＋`GoogleSql.Core.Cases.EarlyFailures.shares_refuted`、＋`GoogleSql.Core.Cases.EarlyFailures.running_refuted`、＋`GoogleSql.Core.Cases.EarlyFailures.positive_refuted`、＋`GoogleSql.Core.Cases.EarlyFailures.outside_refuted`、＋`GoogleSql.Core.Rel.fault_permitted`、＋`GoogleSql.Core.Rel.combine_errs`、＋`GoogleSql.Core.Rel.passes_reach`、＋`GoogleSql.Core.Holds.no_fault`、＋`GoogleSql.Core.Closure.Holds.no_fault` |
| REQ-32 の 5 | AND・OR の片方の項が失敗するとき、もう片方の値にかかわらず失敗を許し、もう片方が結果を決める値か NULL なら、その値も許される結果とする | 2 | 未形式化。分けて一部を証明できる | AND と OR の条件に絞り、一般の文を条件 20 に分けた | 証明済み |  | ＋`GoogleSql.Core.EDen.conn_errs_nil`、＋`GoogleSql.Core.EDen.conn_decided`、＋`GoogleSql.Core.EDen.conn_null`、＋`GoogleSql.Core.EDen.conn_fails` |
| REQ-32 の 6 | 増分更新のノードの意味は、コードが許す実行のすべてである: テーブルがまだ無ければ作成の処理、既にあれば更新の処理、全件更新が許されていればどちらの場合も全件更新の処理でもよく、ある実行が全件更新かどうかは入力に含めない | 3 | 覆っている（限界あり） | 説明を直した。19 回目の指示の作業で、`verify` が増分更新のテーブルを扱うようになり、製品の経路ができた | 証明済み | 既にあるテーブルの列や設定が、期待するものと違うときの挙動は、形式モデルは表さない。 | ＋`GoogleSql.Core.Update.segment_iff`、＋`GoogleSql.Core.Stages.state_not_written`、＋`GoogleSql.Core.Stages.state_kept`、＋`Verify.Program.matches_of_runs`、＋`Verify.runs_iff` |
| REQ-32 の 7 | 更新方式「追加」の INSERT 文が成功するなら、最終状態は、更新前の行と増分クエリの結果の行を合わせたものである | 4 | 覆っている | 利用シーンを書いた。19 回目の指示の作業で、条件の文を書き直した | 証明済み | dbt のキーの無い追加は、常に成り立たない条件の MERGE 文として送られる。 | ＋`GoogleSql.Tree.insert_appends`、＋`GoogleSql.Tree.change_writes`、＋`GoogleSql.Tree.one_statement` |
| REQ-32 の 8 | 更新方式「キーによる更新と追加」の MERGE 文は、既にある 1 行に結果の 2 行以上が対応すれば成功せず、成功したなら、対応した行を更新し、対応の無い結果の行を追加し、対応の無い既にある行を残す | 5 | 覆っている（限界あり） | 利用シーンを書いた。19 回目の指示の作業で、条件の文を書き直した | 証明済み | 更新の後のテーブルの行数が INT64 に収まらないときは、文は成功しない（merge_err）。 | ＋`GoogleSql.Tree.merge_upserts`、＋`GoogleSql.Tree.merge_ok`、＋`GoogleSql.Tree.merge_err`、＋`GoogleSql.Tree.change_writes`、＋`GoogleSql.Tree.one_statement` |
| REQ-32 の 9 | 増分クエリが自分のテーブルを読むことは、更新前の状態への参照であって依存ではなく、増分更新のノードの増分クエリの中だけで認める | 6 | 覆っている | 利用シーンを書いた。C3-5 で、同じ意味の REQ-06 の旧条件 4 を統合した | 証明済み |  | `Dependency.self_reference_only_incremental`、`Dependency.self_reference_nonincremental_rejected`、`Dependency.creation_self_reference_rejected`、`Dependency.dependency_cycle_rejected`、＋`Dependency.checkClosure_incremental_declared` |
| REQ-32 の 10 | 成果物が宣言する更新（方式の名前とキー）から形式モデルの更新への対応づけは、形式仕様の定義であり、知らない方式や正確に決められないキーを、近い方式に読み替えない | 7 | 不足（小） | 定理を加えた。説明を直した | 証明済み |  | `Adapter.dataformUpdate_merge`、`Adapter.dataformUpdate_append`、`Adapter.dataformUpdate_unknown`、`Adapter.dbtUpdate_merge`、`Adapter.dbtUpdate_append`、`Adapter.dbtUpdate_unknown`、＋`Adapter.Dbt.other_strategy_not_table`、`Adapter.dbtUpdate_text_key`、＋`Adapter.DeclaredUpdate.settled_plain`、＋`Adapter.DeclaredUpdate.settled_unknown`、`Adapter.mapped_other_rejected`、＋`Translate.step_closure` |
| REQ-32 の 11 | dbt の copy_partitions のモデルは、クエリの行の属するパーティションをまとめて置き換える文として扱い、そう書けない宣言は対応範囲外とする | 無し | ― | 新しい条件。dbt の copy_partitions に対応した | 一部を証明済み | Flowtract が書く文がその置き換えになっていることは、成功する実行について、`step_replaces` と `copies_run` が述べる。`step_copies_read` は、文が決まった形に読め、その分割が対象のテーブルの分割と同じことを述べる。文を書き加えるノード（警告 `statements_added`）の並び全体については、述べない。dbt がこの文と複製のジョブを送ることは、信頼の境界である。 | ＋`Adapter.dbtStatement_copied`、＋`Adapter.copyAll_replaces`、＋`GoogleSql.Tree.merge_copies`、＋`GoogleSql.Tree.copies_run`、＋`Translate.step_copies_read`、＋`Translate.OfJobs.copies`、＋`Translate.step_replaces`、＋`Translate.step_scope_columns`、＋`Translate.script_names_columns` |
| REQ-32 の 12 | dbt の microbatch のモデルは、成果物に無い期間の条件を本文から組み立て、どの期間のバッチについても検証し、組み立てられなければ対応範囲外とする | 無し | ― | 対応範囲を広げるために加えた | 一部を証明済み | 期間の変数を作る宣言の文が、宣言した大きさのどの期間も作ることは、`step_spans` が述べる。dbt がこの期間を計算することは、信頼の境界である。 | ＋`Adapter.batchCode_written`、＋`Adapter.HookPiece.batched_value`、＋`Adapter.Dbt.batch_text_derived`、＋`Adapter.Dbt.batchedQuery_other`、＋`Translate.every_hour_reached`、＋`Translate.step_spans` |
| REQ-32 の 13 | 生成される証明目標が入力に課す条件は、明示された前提だけであり、更新前の状態についても同じである | 8 | 不足（小） | 定理を加えた。説明を直した | 証明済み | 既にあるテーブルが期待する列を持つことを含め、前提が実際に成り立つことは、外部で確かめる。 | `goal_covers_every_prestate`、`success_goal_covers_every_prestate`、＋`Verify.premises_iff`、＋`Verify.runs_iff`、＋`Verify.goal_post_iff`、＋`Verify.goal_success_iff` |
| REQ-32 の 14 | 初回の作成で成り立ち、更新で保たれる性質は、何回実行した後にも成り立つ | 9 | 覆っている（限界あり） | 前の版の条件「REQ-32 の 12」を、文の並びの意味の上で書き直した（19 回目の指示の作業） | 証明済み | 毎回の入力がほかの前提を満たすことと、テーブルがパイプラインの外から書き換えられないことは、証明されない。 | ＋`Verify.Program.after_every_run`、＋`Verify.Program.after_every_run_parts`、＋`Verify.Program.postGoal_parts`、＋`Verify.Program.runGoal_parts`、＋`Verify.Halves.creation_alone_insufficient`、＋`Verify.Halves.preservation_alone_insufficient` |
| REQ-32 の 15 | 全件更新の処理が作成の処理と同じなら、全件更新の実行は、テーブルが無いときの作成の実行と同じ処理になる | 10 | 覆っている（限界あり） | 前の版の条件「REQ-32 の 13」を、文の並びの意味の上で書き直した（19 回目の指示の作業） | 証明済み | 2 つの処理が違うとき、goals_without_refresh は、複数の文が読む入力の、文ごとの読み取りの名前が内容と対応していること（NamedBy）を仮定に持つ。 | ＋`GoogleSql.Core.Update.refresh_same`、＋`Verify.Program.goals_without_refresh`、＋`Verify.Program.refresh_covered`、＋`GoogleSql.Core.Segment.Refines.of_answer` |
| REQ-32 の 16 | 増分更新のノードの既にあるテーブルに期待するスキーマは、作成のクエリの出力から導出し、利用者に別に宣言させない。実際のテーブルがそれに合うことは外部で確認する事項として、どのテーブルがどのスキーマを持つべきかを報告に示し、導出できないときは「提供できない」とする | 11 | 不足（小） | 定理を加えた。説明を直した | 証明済み | 既にあるテーブルの列の数と型がこのとおりであることは、証明目標の仮定に入り、前提の一覧に載る。 | ＋`Pipeline.expectedTables_complete`、＋`closureExpectedTables_complete`、＋`GoogleSql.Core.Stages.same_columns`、＋`Verify.expected_schema_of_run` |
| REQ-32 の 17 | 既にあるテーブルについてのスキーマの前提は、テーブルの形だけを述べ、証明すべき出力の性質を持ち込まない | 12 | 覆っている（限界あり） | 利用シーンを書いた | 証明済み |  | ＋`Verify.statePremise_shape_only` |
| REQ-32 の 18 | 型の付いたパイプラインの 1 回の実行が成功したとき、入力が宣言された列の型に合い、既にあるテーブルが期待する列の型に合っていれば、更新前の状態を持つどのテーブルも、その実行（初回の作成、全件更新、増分実行のどれでも）の後、同じ列の型に合っている | 13 | 覆っている（限界あり） | 利用シーンを書いた。19 回目の指示の作業で、`verify` が増分更新のテーブルを扱うようになり、製品の経路ができた | 証明済み | この命題が述べるのは 1 回の実行である。 | ＋`GoogleSql.Core.Stages.keeps_schema` |
| REQ-32 の 19 | 作成・増分実行・全件更新のどの処理も、既にあるテーブルに期待する列と、型・数・順序が同じ列のテーブルを作る | 14 | 未形式化。モデルの拡張が要る | 前の版の条件「REQ-32 の 17」を、文の並びの意味の上で書き直した（19 回目の指示の作業） | 証明済み | ツールが列の違いを調べない設定では、増分クエリが出力していて、更新の文が使わない列があることは、知らせない。 | ＋`GoogleSql.Core.Stages.same_columns`、＋`Translate.step_outputs` |
| REQ-32 の 20 | CREATE OR REPLACE TABLE … AS SELECT の文の後のテーブルは、問い合わせの結果を書き込んだものである。増分更新のテーブルでは、まだ無ければ作成の処理が、全件更新が許されていれば全件更新の処理も、実行されうる | 15 | 覆っている（限界あり） | 利用シーンを書いた。19 回目の指示の作業で、条件の文を書き直した | 証明済み | script_nodes と one_statement は、翻訳が書き加える関数（ROW_NUMBER など）が GoogleSQL の意味を持つことと、更新前の内容が列の型のテーブルに保存された値であることを仮定する。 | ＋`GoogleSql.Tree.replace_writes`、＋`GoogleSql.Tree.one_statement`、＋`GoogleSql.Tree.script_nodes`、＋`GoogleSql.Core.Update.segment_iff` |
| REQ-32 の 21 | INSERT の文の後のテーブルの行は、更新前の行に、問い合わせの結果の行を加えたものである | 16 | 覆っている（限界あり） | 前の版の条件「REQ-32 の 19」の、INSERT の部分を、文の並びの意味の上で書き直した（19 回目の指示の作業） | 証明済み | 挿入だけの MERGE については、次の条件が述べる。 | ＋`GoogleSql.Tree.insert_appends`、＋`GoogleSql.Tree.change_writes`、＋`GoogleSql.Tree.one_statement`、＋`GoogleSql.Tree.script_nodes`、＋`Translate.step_statements` |
| REQ-32 の 22 | 挿入だけの MERGE の文の後のテーブルの行は、更新前の行に、問い合わせの結果の行を加えたものである | 16 | 覆っている（限界あり） | 前の版の条件「REQ-32 の 19」の、挿入だけの MERGE の部分を分け、文の並びの意味の上で書き直した（19 回目の指示の作業） | 証明済み | script_nodes と one_statement の仮定は、INSERT の文と同じである。 | ＋`GoogleSql.Tree.merge_appends`、＋`GoogleSql.Tree.is_no`、＋`GoogleSql.Tree.change_writes`、＋`GoogleSql.Tree.one_statement`、＋`GoogleSql.Tree.script_nodes` |
| REQ-32 の 23 | 対応する行を更新し、対応の無い行を加える MERGE の文の後のテーブルは、対応する行を新しい値に替え、対応しない既にある行を残し、対応の無い結果の行を加えたものである | 17 | 覆っている（限界あり） | 前の版の条件「REQ-32 の 20」を、文の並びの意味の上で書き直した（19 回目の指示の作業） | 証明済み | script_nodes と one_statement は、翻訳が書き加える関数（ROW_NUMBER など）が GoogleSQL の意味を持つことと、更新前の内容が列の型のテーブルに保存された値であることを仮定する。 | ＋`GoogleSql.Tree.merge_upserts`、＋`GoogleSql.Tree.merge_err`、＋`GoogleSql.Tree.merge_by_key`、＋`GoogleSql.Tree.null_key_no_match`、＋`GoogleSql.Tree.null_key_unmatched`、＋`GoogleSql.Tree.merge_row_count`、＋`GoogleSql.Tree.change_writes`、＋`GoogleSql.Tree.one_statement`、＋`GoogleSql.Tree.script_nodes`、＋`Translate.step_statements` |
| REQ-32 の 24 | キーの列の等しさだけで対応させる MERGE は、更新前のテーブルにも増分クエリの結果にもキーの重複が無ければ、キーの一意性を保つ | 無し | ― | 新しい条件。キーの一意性が保たれることを述べるために加えた（19 回目の指示の作業） | 証明済み | 対応の条件に、キーの比較のほかの条件（Dataform の updatePartitionFilter、dbt の incremental_predicates など）があるときは、この命題は当てはまらない。 | ＋`GoogleSql.Tree.merge_keeps_key`、＋`GoogleSql.Tree.on_keys`、＋`GoogleSql.Tree.equal_meant` |
| REQ-32 の 25 | 増分更新のノードに許される結果は、テーブルの有無と全件更新の宣言から決まる、作成・増分実行・全件更新のどれかの文の並びに許される結果である | 18 | 覆っている | 前の版の条件「REQ-32 の 21」を、文の並びの意味の上で書き直した（19 回目の指示の作業） | 証明済み | script_nodes と one_statement は、翻訳が書き加える関数（ROW_NUMBER など）が GoogleSQL の意味を持つことと、更新前の内容が列の型のテーブルに保存された値であることを仮定する。 | ＋`GoogleSql.Tree.script_nodes`、＋`Translate.step_statements`、＋`GoogleSql.Core.Update.segment_iff`、＋`Translate.step_origin`、＋`Translate.step_converts`、＋`Translate.step_preserved`、＋`Translate.Jobs.reads`、＋`Translate.Jobs.nodes` |
| REQ-32 の 26 | 作成・増分実行・全件更新のどの場合も、更新の後のテーブルの列は、読み取った出力の列と、名前・型・順序まで同じである | 14 | ― | 命題の無かった条件「REQ-32 の 22」に、製品の経路についての命題を付けた（19 回目の指示の作業） | 証明済み |  | ＋`Translate.step_outputs`、＋`Translate.step_update_shape`、＋`Translate.step_update_start`、＋`Translate.step_defaults`、＋`Verify.verified_output_columns` |
| REQ-32 の 27 | 結果が 1 つに決まらない処理を、許される結果の関係として表す | 2 | ― | 分けてできた条件 | 型の形で決まる | どの処理にどの結果を許したかは、処理ごとの条件と、意味論の定義のレビューで確かめる。 | ＋`Verify.goals_iff`、＋`Translate.step_preserved`、＋`Translate.step_realized`、＋`Translate.step_failed`、＋`GoogleSql.Core.Cases.Dedup.status_not_determined` |
| REQ-32 の 28 | 誰がいつ実行するかで変わりうる関数の値は、ノードごとに違ってよいものとして扱い、同じだとみなした証明は受け付けない | 無し | ― | 対応範囲を広げるために加えた | 証明済み |  | ＋`GoogleSql.Core.RunWorld.own_free`、＋`GoogleSql.Core.RunWorld.shared`、＋`GoogleSql.Core.BuiltinFn.lasting_iff` |
| REQ-32 の 29 | 関数が失敗しないとみなす根拠を関数ごとに記録し、根拠の無い関数は、どの引数でも失敗しうるとする | 無し | ― | 対応範囲を広げるために加えた | 証明済み | 根拠が正しいことや、十分であることは、証明していない。 | ＋`GoogleSql.Core.Fn.grounded`、＋`GoogleSql.Core.BuiltinFn.grounded`、＋`GoogleSql.Core.AggFn.grounded`、＋`GoogleSql.Core.PosFn.grounded` |
| REQ-32 の 30 | NULL の引数に NULL を返すことと、NULL でない引数に NULL を返さないことは、関数ごとに根拠を記録したときだけ述べる | 無し | ― | 対応範囲を広げるために加えた | 証明済み | 根拠が正しいことや、十分であることは、証明していない。 | ＋`GoogleSql.Core.BuiltinFn.nulls_grounded` |
| REQ-32 の 31 | 深い JSON や長い LIKE のパターンによる失敗は、短いデータと、JSON を含まない型の値では、前提を加えずに除ける | 無し | ― | 対応範囲を広げるために加えた | 証明済み | LIKE について、モデルは、1,000 文字を超えるパターンのすべてで失敗を許す。 | ＋`GoogleSql.Core.deepText_short`、＋`GoogleSql.Core.deepText_brackets`、＋`GoogleSql.Core.tooDeep_typed`、＋`GoogleSql.Core.JsonFact.valueDeep_typed`、＋`GoogleSql.Core.JsonFact.changeDeep_one`、＋`GoogleSql.Core.TextFact.like_succeeds` |
| REQ-32 の 32 | テーブルを読むビューを後で読むときには、外部の関数が実行のときと違う結果を返してよいものとして扱う | 無し | ― | 対応範囲を広げるために加えた | 証明済み | 対象がほかのノードの上流にあるビューであるときは、読むノードの実行の一部であり、約束は及ぶ。 | ＋`GoogleSql.Core.RunWorld.reading_free`、＋`Translate.Delivered.reader_contracts` |
| REQ-32 の 33 | 引数のほかにも依る、値を定めきっていない組み込み関数を使うパイプラインでも、結果がエンジンの選択によらない形で、その関数の依るもの（実行する利用者、エンジンの版など）も同じなら、同じ時刻の同じ入力に対する実行の結果は、行の順序を除いて 1 つに決まる | 無し | ― | 新しい条件。条件の文と命題を突き合わせ、まだ述べる命題の無い部分を分けた（20 回目の指示の作業） | モデルの拡張で証明できる | 命題（run_unique）は、その関数の値が 2 回の実行で同じであることを仮定する。 | 無し |
| REQ-32 の 34 | パーティションを 1 つずつ複製で置き換える更新が途中で止まっても、作成者の前提が、混ざった内容でも成り立ち、ほかの文がテーブルを変えないなら、次の実行は証明の対象であり、パーティション 1 つずつについての性質は保たれる | 無し | ― | 新しい条件。copy_partitions の途中の状態を扱うようにした（20 回目の指示の作業） | 証明済み | いくつかのパーティションにまたがる性質は、崩れることがある。パイプラインの外から読む人に見えるものは、保証しない。述べるのは対象のテーブルについてで、上流のテーブルの更新が止まったときの内容は仮定である。 | ＋`Adapter.copyAll_part`、＋`Adapter.copyAll_partly`、＋`Adapter.partly_iff`、＋`GoogleSql.Tree.merge_copies`、＋`GoogleSql.Tree.copies_run`、＋`Translate.step_copies_read`、＋`Translate.step_reads_declared`、＋`Adapter.Dbt.source_of_node_unsupported`、＋`Verify.Program.left_fits`、＋`Verify.stopped_admissible`、＋`Verify.Program.after_stopped_runs`、＋`Verify.Program.after_partial_copies`、＋`Adapter.partly_repeats_key` |

### REQ-33

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-33 の 1 | 変換が読まない種類の問い合わせの部分を、読む部分として示さない。変換が読んだ部分の種類は、どれも、読む種類の一覧にある | 無し | ― | 示す範囲と変換が読む範囲とのつながりを証明した（18 回目の指示の作業） | 証明済み | parts_shown の前半（読む部分に挙がる言葉）は、一覧の作り方を述べ直したものである。 | ＋`SelfDescription.read_listed`、＋`SelfDescription.parts_shown` |
| REQ-33 の 2 | 一覧に載る関数は、変換が意味を引く表にある関数と、過不足なく同じである | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業） | 証明済み | 一覧にある関数の呼び出しでも、引数の型や書き方によっては、変換が理由を挙げて断る。 | ＋`SelfDescription.meantName_iff`、＋`SelfDescription.supported_iff` |
| REQ-33 の 3 | 対応している関数の一覧は、形式仕様に置いてカタログで示し、検証報告ごとには載せない。対象が対応範囲外のときは、一覧の代わりに、断ったときに箇所と理由を示す（REQ-31） | 2 | 不足（大） | C3-2 で、対応表を報告ごとに載せる条件から、表を仕様とカタログに置き、範囲外は断ったときに箇所と理由を示す条件に書き直した。mkReport_support は関連する定理にした | 実装に依存（機械の検査） | この条件が加えるのは、一覧をどこに置くかの決まりである。 | 無し |
| REQ-33 の 4 | 関数が一覧にあることを、その関数のすべての引数の型や使い方への対応とは示さない | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業） | 人の判断 | 表示の文言についての決まりであり、命題では述べない。 | 無し |
| REQ-33 の 5 | 一覧にある関数の呼び出しを変換が受け付けたなら、その意味を保って形式モデルに移すことは、証明されている | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業） | 証明済み | 変数、制御文、EXECUTE IMMEDIATE、CALL などを文の並びに書き直すところが、書かれたスクリプトの意味を保つことは、この条件の命題には含まれず、REQ-07 の条件「書かれたスクリプトに許される結果とエラーは、渡された変換が形式モデルに直した文にも許される」が扱う。 | ＋`Translate.step_preserved`、＋`Translate.step_statements` |
| REQ-33 の 6 | 関数ごとの表には、変換が受け付け、SQL に書ける、引数と結果の型の組が、過不足なく載る | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業） | 証明済み | 表が調べるのは、引数が 4 つまでの呼び出しである。 | ＋`GoogleSql.Tree.supportTable_iff`、＋`GoogleSql.Tree.call_converted_iff`、＋`GoogleSql.Tree.aggregate_converted_iff`、＋`GoogleSql.Tree.window_converted_iff`、＋`GoogleSql.Tree.fresh_converted_iff`、＋`Viewer.functions_there` |
| REQ-33 の 7 | 対象が対応範囲外のとき、変換は、1 つ以上の理由を挙げて終了コード 4 で終わり、どの理由も、依存閉包のノードか、宣言されたスキーマ・契約の文書か、成果物の全体か、処理しない組合せを名指す | 無し | ― | 新しい条件。条件の文と命題を突き合わせ、定理のある部分を分けた（20 回目の指示の作業） | 証明済み | 入力そのものにも使えない理由があるときは、終了コード 3 で先に終わる。 | ＋`Translate.step_outside`、＋`Translate.reading_outside`、＋`Translate.done_in_range` |
| REQ-33 の 8 | 「読む部分」として示すどの種類にも、変換が実際に読む書き方がある | 無し | ― | 新しい条件。条件の文と命題を突き合わせ、まだ述べる命題の無い部分を分けた（20 回目の指示の作業） | 証明が残っている | 命題が述べるのは、どの種類にも読む規則があること（parts_shown）までである。 | 無し |
| REQ-33 の 9 | 引数の型によって意味の変わる関数（FORMAT、TO_JSON など）の呼び出しと、DISTINCT のほかの修飾がある集約の呼び出しについても、表の型の組と、変換が受け付ける型の組が、過不足なく一致する | 無し | ― | 新しい条件。条件の文と命題を突き合わせ、まだ述べる命題の無い部分を分けた（20 回目の指示の作業） | 証明が残っている | 表は変換そのものを実行して作るが、型の組と変換の結果を同値として述べる命題は、引数の型ごとに別の読み方をする関数と、修飾のある集約には、まだ無い。 | 無し |

### REQ-43

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-43 の 1 | どちらの集合の要件も、両方に同じ内容であるか、追加・削除・変更のいずれかに挙がる | 1 | 不足（大） | 追加・削除・変更の一覧に、漏れも余分も無いことを証明した | 証明済み |  | ＋`Catalog.requirementDelta_covers`、＋`Catalog.requirementDelta_sound` |
| REQ-43 の 2 | 最終テーブルの要件がまるごと無くなっても、その要件は、すべて削除として挙がる | 2 | 不足（大） | 追加・削除・変更の一覧に、漏れも余分も無いことを証明した | 証明済み |  | ＋`Catalog.requirementDelta_target`、＋`Viewer.removed_there` |
| REQ-43 の 3 | 両方の集合にある要件は、題名など、ほかに何が変わっていても、文・前提・それらの依存先の違いが漏れなく示される | 3 | 不足（大） | 両方にあるどの要件についても、ほかに何が変わっていても違いが示されることを証明した | 証明済み | 違うのが要件自身の文か前提と、Lean の配布物の宣言だけである要件は、変更としてだけ挙げる。 | ＋`Catalog.common_compared`、＋`Catalog.unread_named`、＋`Describe.Check.systemItems_premises` |
| REQ-43 の 4 | 宣言した入力スキーマの違いは、テーブルごとに漏れなく 1 度だけ示し、前の宣言が変わっていれば前提の変更として知らせる | 無し | ― | 新しい条件。スキーマの変更を前提の変更として示す | 証明済み | どの最終テーブルが、どの入力テーブルを読むかは、カタログでは分からない。 | ＋`Schema.compare_tables`、＋`Schema.deltaBy_iff`、＋`Schema.premiseChanged_iff`、＋`Schema.compare_unread`、＋`Schema.compare_once` |
| REQ-43 の 5 | 命題の置く前提が変われば、その命題と、加わった前提・外れた前提が、前提の変更として名指される | 無し | ― | 新しい条件。命題ごとの前提の増減を名指す | 証明済み | 命題は、識別子と種類で対応づける。 | ＋`Catalog.premise_change_named` |
| REQ-43 の 6 | 依存の情報を取得できないものは「影響未確認」とし、「変更なし」としない | 4 | 覆っている | 利用シーンを書いた | 証明済み |  | `Catalog.impact_unconfirmed`、`Catalog.unaffected_same_dependencies` |
| REQ-43 の 7 | 要件は、最終テーブルと識別子が同じものどうしだけを対応づけ、候補が複数あるときは、先に現れたものを選ばない | 5 | 不足（大） | 追加・削除・変更の一覧に、漏れも余分も無いことを証明した | 証明済み |  | ＋`Catalog.requirementDelta_sound`、＋`Catalog.requirementDelta_paired` |
| REQ-43 の 8 | 要件の題名・分類・目的と対象の文・条件の文・注記・命題の割り当て・前提の違いは、変更の種類として名指される | 6 | 不足（小） | 条件の文を直した。条件を直接述べない定理を外した | 証明済み |  | `Catalog.itemChanges_nil`、＋`Catalog.itemChanges_named` |
| REQ-43 の 9 | 変更された要件の条件は、形式命題の有無にかかわらず、追加・削除・変更が条件ごとに漏れなく示される | 7 | 覆っている | 定理を加えた。説明を直した | 証明済み |  | `Catalog.conditionDelta_covers`、`Catalog.conditionDelta_sound`、`Catalog.conditionDelta_paired`、＋`Describe.roleChanges_iff`、`Catalog.partChanges_nil`、＋`Catalog.partChanges_named`、`Catalog.conditionsRearranged_iff` |
| REQ-43 の 10 | 保証に関わる変更は、人向けの文だけの変更と分け、失われた条件や形式命題を名指して、要件ごとに 1 度だけ示す | 無し | ― | 新しい条件。まとまりの分け方に漏れも重なりも無いこと、出力の列と入力テーブルの宣言も同じときに限り文だけの変更とすることを証明した。並べ方と見出しは画面の動作で、命題では述べない | 証明済み | 条件は題名で対応づけるので、題名だけを書き換えた条件は、条件の削除と追加として「保証に関わる変更」に入る。 | ＋`Catalog.reviewList_covers`、＋`Catalog.reviewList_groups`、＋`Catalog.substance_nil`、＋`Catalog.targetChanges_nil`、＋`Catalog.formalization_loss_named`、＋`Catalog.lost_condition_listed`、＋`Catalog.reviewList_once` |
| REQ-43 の 11 | 目的・目標・手段とのつながりの変更も、比較に示される | 9 | 覆っている（限界あり） | 利用シーンを書いた | 証明済み |  | `Catalog.goalDelta_covers`、`Catalog.goalDelta_sound`、`Catalog.goalDelta_paired`、`Catalog.purposeChanges_nil`、＋`Catalog.purposeChanges_named` |

### REQ-45

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-45 の 1 | 表示する論理構造は、元の項をちょうど表す | 1 | 覆っている | 利用シーンを書いた | 証明済み |  | `Catalog.toTm_ofTm`、`Catalog.ofTm_injective` |
| REQ-45 の 2 | Lean の文は書かれたとおりに表示され、表示する構造と完全形は、宣言の型と本体をちょうど表す | 2 | 覆っている | 製品が作る表示についての定理に置き換えた。C3-5 で、同じ意味の REQ-03 の旧条件 1 を統合した | 証明済み |  | `Catalog.declView_faithful` |
| REQ-45 の 3 | 内容まで示す宣言には、読みやすい表示のほかに、省略の無い完全形があり、完全形は項を決める | 3 | 覆っている | 条件を直接述べない定理を外した。説明を直した | 証明済み |  | `Catalog.declView_complete` |
| REQ-45 の 4 | 索引に挙げた要件は、どれもページを持ち、抽出できた文のそれぞれに表示がある | 4 | 覆っている（限界あり） | 利用シーンを書いた | 証明済み |  | `Catalog.display_general` |
| REQ-45 の 5 | ドキュメントコメント（意味の説明や具体例を含む）は、書かれたとおりに示し、書かれていなければ無いと示す | 5 | 不足（小） | 製品が作る表示についての定理に置き換えた | 証明済み |  | `Catalog.declView_faithful` |
| REQ-45 の 6 | 畳んだ表が検査に通るのは、すべての入力が覆われ、当てはまる行がどれも元の表と同じ結果を与えるとき、かつそのときに限る | 6 | 覆っている（限界あり） | 利用シーンを書いた | 証明済み |  | `Table.agrees_iff` |
| REQ-45 の 7 | 数学記法の式は、表示モデルを項に読み戻し、元の項と一致したときだけ示す | 7 | 未形式化。モデルの拡張が要る | 説明を直した。確かめ方を書いた。C3-6 で、正式リリースまでに必ず行う作業として、工程、要るもの、完了の条件を書いた | モデルの拡張で証明できる | 照合は生成のたびに行うが、読み戻す処理は生成器のプログラムで、形式仕様の定義ではない。 | 無し |
| REQ-45 の 8 | 記号の説明は、変換の規則ごとに 1 つの、固定の項目である | 8 | 未形式化。実装の検査 | 記号の表を形式仕様に移し、規則の重なりが無いことを証明した | 証明済み |  | ＋`Notation.rules_unique`、＋`Notation.rules_told_apart`、＋`Notation.entries_sound` |
| REQ-45 の 9 | 変数は型と有効範囲とともに示し、参照している定義は、その場で開ける | 9 | 未形式化。ブラウザーの検査 | 説明を直した。確かめ方を書いた | 実装に依存（機械の検査） | 説明をその場で開けることと、同じ変数に印が付くことは、REQ-51 の条件が命題とともに述べる。 | 無し |
| REQ-45 の 10 | 人に見せる説明は、役割ごとに分けて書け、どの役割に書いた内容も落ちない | 11 | 覆っている | 利用シーンを書いた | 証明済み |  | `Describe.OverviewText.sections_inj`、`Describe.OutlineText.sections_inj`、`Describe.RequirementText.sections_inj`、`Describe.ConditionText.sections_inj` |
| REQ-45 の 11 | 利用シーンは条件に付き、誰が、どの状況で、何をしようとしているかを示す | 12 | 覆っている（限界あり） | 変更なし | 証明済み |  | `Catalog.display_conditions` |
| REQ-45 の 12 | 題名、目的、条件の文、説明の有無と内容と書き方は、検証の判定も終了コードも変えない | 13 | 覆っている（限界あり） | 利用シーンを書いた | 証明済み |  | `Verify.outcome_display_irrelevant`、`Verify.outcome_of_systemTree`、`Spec.systemTree_eq_iff` |
| REQ-45 の 13 | 形式命題ごとに人向けの題名を付けられ、題名は命題の見出しとして、書かれたとおりに示す | 無し | ― | 新しい条件。命題ごとの題名と、人向けの言葉についてのもの | 実装に依存（機械の検査） | ドキュメントコメントから題名を取り出す処理と、画面への描画についての条件で、どちらも形式仕様の外のプログラムである。 | 無し |
| REQ-45 の 14 | 形式命題の題名と、定義・変数の人向けの言葉は、検証の判定も終了コードも変えない | 無し | ― | 新しい条件。命題ごとの題名と、人向けの言葉についてのもの | 型の形で決まる | 検証の入力を表す型に、題名も言葉も無いので、命題にしても定義の形の言い換えにしかならない。 | 無し |
| REQ-45 の 15 | 前提と結論、参照する定義は、命題から機械的に求め、説明には書かせない | 14 | 文の問題 | 製品が作る表示についての定理に置き換えた | 証明済み |  | `Catalog.declView_faithful` |

### REQ-46

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-46 の 1 | 検証は、対象の最終テーブル（またはビュー）の、ただ 1 つの要件体系の全体について行い、一部の命題だけでは成立しない | 1 | 不足（小） | 対象ごとの要件体系を選ぶ規則を形式仕様に移し、1 つに決まることを証明した | 証明済み |  | `verify_covers_read_spec`、`omitted_proposition_rejected`、`type_mismatch_rejected`、＋`Verify.systemFor_unique`、＋`Verify.draftSetProblems_nil_iff`、＋`Verify.established_every_proposition`、＋`Verify.evidenceFor_left_out`、＋`Verify.evidenceFor_kept` |
| REQ-46 の 2 | 検証は、現在入力された仕様だけを使い、変更の案件ごとの要件体系も、以前の版の要件も求めない | 2 | 未形式化。型の形で決まる | 説明を直した。確かめ方を書いた | 型の形で決まる | 依頼の型が、仕様を 1 つと実装の版を 1 つしか持たないことによる。 | 無し |
| REQ-46 の 3 | 複数の最終テーブルの要件体系が、共通の定義と前提を参照できる | 3 | 未形式化。実装の検査 | 説明を直した。確かめ方を書いた | 実装に依存（機械の検査） | 共有の仕組みは Lean のモジュールと定義であり、Flowtract の定義ではない。 | 無し |
| REQ-46 の 4 | 要件体系の履歴・変更・承認を、Flowtract は管理しない | 4 | 未形式化。範囲の宣言 | 説明を直した。確かめ方を書いた | 型の形で決まる | 製品が持たない機能についての条件である。 | 無し |

### REQ-47

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-47 の 1 | 形式命題の無い条件があっても、形式化済みの条件の検証の成否は変わらない | 1 | 覆っている | 変更なし | 証明済み |  | `verify_ignores_unformalized`、＋`Verify.outcome_formalized` |
| REQ-47 の 2 | 形式命題の無い条件は、報告で、形式化されていない条件の一覧にだけ現れる | 2 | 不足（小） | 命題の無い条件の一覧が、ちょうど全部であることを証明した。C3-5 で、同じ意味の REQ-16 の旧条件 8 を統合した | 証明済み |  | `report_ignores_unformalized`、＋`Verify.mem_unformalizedConditions` |
| REQ-47 の 3 | 形式命題の無い条件は、カタログの表示モデルから落ちない | 3 | 不足（小） | 定理を加えた。条件を直接述べない定理を外した。説明を直した | 証明済み |  | `Catalog.display_conditions`、＋`Describe.Check.systemItems_conditions` |

### REQ-48

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-48 の 1 | Windows・macOS・Linux のそれぞれで、その OS のまま利用できる | 1 | 未形式化。環境の検査 | 命題が無い理由と、確かめ方を書いた | 環境と実装に依存（機械の検査） | 配布物と、それを動かす OS についての条件である。 | 無し |
| REQ-48 の 2 | 利用者に、WSL や Docker の導入を求めない | 2 | 未形式化。環境の検査 | 命題が無い理由と、確かめ方を書いた | 環境と実装に依存（機械の検査） | 利用者の環境に何が要るかについての条件であり、形式仕様の定義の間の関係ではない。 | 無し |
| REQ-48 の 3 | 利用者に、C++ などのビルド環境の構築を求めない | 3 | 未形式化。環境の検査 | 命題が無い理由と、確かめ方を書いた | 環境と実装に依存（機械の検査） | 利用者の環境に何が要るかについての条件であり、形式仕様の定義の間の関係ではない。 | 無し |
| REQ-48 の 4 | 可能な限り、管理者権限なしで導入できる | 4 | 未形式化。人の判断 | 命題が無い理由と、確かめ方を書いた | 人の判断 | 導入の手順を、利用者の計算機で行えるかどうかについての条件であり、形式仕様の定義の間の関係ではない。 | 無し |
| REQ-48 の 5 | OS によって、SQL の解釈と検証結果が変わらない | 5 | 未形式化。分ける。実装の検査 | 命題が無い理由と、確かめ方を書いた | 環境と実装に依存（機械の検査） | 判定を決める定義は OS を入力に持たないので、定義の側で述べることは残っていない。 | 無し |
| REQ-48 の 6 | 検証のときに、外部のサービスへの接続を求めない | 6 | 未形式化。実装の検査 | 命題が無い理由と、確かめ方を書いた | 環境と実装に依存（機械の検査） | 実行ファイルと、それが起動するプログラムの通信についての条件である。 | 無し |
| REQ-48 の 7 | 製品は、使う Lean のツールチェーンを自分で見つけ、利用者に検索パスの設定を求めない | 無し | ― | 新しい条件。ツールチェーンを製品が自分で見つけるようにした | 環境と実装に依存（機械の検査） | 利用者の計算機でファイルを探し、プログラムを起動する処理についての条件であり、形式仕様の定義の間の関係ではない。 | 無し |

### REQ-49

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-49 の 1 | 読み下しは、表示する文字列だけから、ただ 1 つの構造として読み戻せたときにだけ示す | 1 | 覆っている | 変更なし | 証明済み | 命題が述べるのは、読み戻す定義の答えについてである。 | `Reading.read_sound`、`Reading.read_unique` |
| REQ-49 の 2 | 示す 2 つの読み下しが同じ文字列なら、論理の構造も同じである | 2 | 覆っている | 利用シーンを書いた | 証明済み |  | `Reading.same_text` |
| REQ-49 の 3 | 画面に渡す断片は、つなぐと、読み戻しを確かめた文字列にちょうど等しい | 3 | 覆っている | 利用シーンを書いた | 証明済み |  | `Reading.segments_text` |
| REQ-49 の 4 | 作者が書く型板は、示すべき引数をちょうど 1 回ずつ使い、ほかの名前を使わない | 4 | 覆っている | 利用シーンを書いた | 証明済み |  | `Reading.check_places` |
| REQ-49 の 5 | 文字列から読み戻して組み立て直した Lean の項が、元の命題に対応したときにだけ示す | 5 | 覆っている（限界あり） | 利用シーンを書いた | 証明済み | 命題が述べるのは、照合の定義の答えについてである。 | `Reading.check_sound`、`Reading.readback_sound`、`Reading.corresponds_gapfree` |
| REQ-49 の 6 | 対応する 2 つの項は、書かれる部分がすべて一致し、同じ文字列の読み下しに対応する 2 つの命題は、書かれない証明を除き、書かれる部分がすべて一致する | 6 | 覆っている（限界あり） | 利用シーンを書いた。20 回目の指示の作業で、条件の文を書き直した | 証明済み |  | `Reading.written_eq`、`Reading.written_resolved`、`Reading.corresponds_determined` |
| REQ-49 の 7 | 一部を Lean の原文で示すのは、その文字から元の命題のその部分が読み戻せるときだけで、そうできなければ命題全体を原文で示す | 7 | 不足（小） | 説明を直した | 一部を証明済み | 読み下しを作れない命題を原文で示すことは、読み下しを作るプログラムの動きで、命題は述べていない。 | `Reading.check_sound`、`Reading.corresponds_determined` |
| REQ-49 の 8 | 行の列を位置の代わりに名前で示すのは、その名前がテーブルの宣言から元の位置に 1 つに戻るときだけである | 無し | ― | 新しい条件。列の名前で示せる場合を形式化した | 証明済み | 最終テーブルの列の名前は、要件の文が明示したものである。 | ＋`Reading.posOf_nameAt`、＋`Reading.nameAt_inj`、＋`Reading.nameAt_declared`、＋`Reading.columnsFor_agree` |
| REQ-49 の 9 | 命題の守るべきことと分けて示すのは、対象テーブル名と出力の列の一覧、前提が読むテーブルの一覧だけである。対象テーブル名と出力の列は証明目標の内容を変えず、前提が読むテーブルの名前は見出しに残る | 無し | ― | 新しい条件。分けて示すものが証明目標を変えないことを証明した。19 回目の指示の作業で、条件の文を書き直した | 証明済み |  | ＋`Reading.technical_fields`、＋`Reading.goal_without_identification`、＋`Reading.folded_fields`、＋`Verify.program_goal_without_identification` |
| REQ-49 の 10 | 利用シーンの書かれていない条件は、品質検査が、その場所とともに必ず挙げる | 無し | ― | 新しい条件 | 証明済み |  | ＋`Reading.Quality.noScene_listed` |
| REQ-49 の 11 | 読み下し、構造の表、数式、Lean の原文は、同じ部分に同じ場所を持つ | 8 | 未形式化。モデルの拡張が要る | 説明を直した。確かめ方を書いた。C3-6 で、正式リリースまでに必ず行う作業として、工程、要るもの、完了の条件を書いた | モデルの拡張で証明できる | 場所を付けて照合するのは生成器のプログラムである。 | 無し |
| REQ-49 の 12 | 品質検査は、題名の無い命題、言葉の無い名前が残った読み下し、示せなかった読み下しを、どれも場所とともに挙げる | 無し | ― | 新しい条件 | 証明済み |  | ＋`Reading.Quality.issue_listed`、＋`Reading.Quality.noTitle_listed`、＋`Reading.Quality.notFound_listed`、＋`Reading.Quality.bareName_listed`、＋`Reading.Quality.fallback_listed` |
| REQ-49 の 13 | 品質検査が「意図して原文のまま」と扱うのは、作者が理由とともに宣言した名前と、短い数学の変数だけである | 無し | ― | 新しい条件 | 証明済み |  | ＋`Reading.Quality.kept_grounds` |
| REQ-49 の 14 | 読み下しを作れないことと、品質検査の結果は、検証の判定も終了コードも変えない | 9 | 未形式化。型の形で決まる | 条件の文を直した。確かめ方を書いた | 型の形で決まる | 検証の入力を表す型に、読み下しも品質検査の結果も無い。 | 無し |
| REQ-49 の 15 | 画面は、渡された断片の文字を、変えず、落とさず、足さずに描く | 10 | 未形式化。ブラウザーの検査 | 説明を直した。確かめ方を書いた | 実装に依存（機械の検査） | 命題が述べるのは、形式仕様の定義が作るページの要素の文字についてである。 | ＋`Viewer.reading_characters` |

### REQ-50

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-50 の 1 | 検証が成立した（終了コード 0）なら、SQL の最終テーブルの出力の列は、どの命題の文が述べる列とも、名前・型・順序のすべてが一致する | 無し | ― | 新しい要件。出力の列の名前・型・順序を仕様に入れた | 証明済み | 複数の文を実行するノードと増分更新のノードで命題が述べるのは、文を問い合わせに直した後の列である。 | ＋`Verify.verified_output_columns`、＋`Verify.verified_columns_agree`、＋`established_columns`、＋`verify_columns_stated` |
| REQ-50 の 2 | 出力の列が 1 つでも違えば、型が同じで名前だけの違いでも、どんな証明があっても検証は成立せず、違う列をすべて、位置と両方の名前・型とともに挙げる | 無し | ― | 新しい要件。出力の列の名前・型・順序を仕様に入れた | 証明済み |  | ＋`output_columns_mismatch_rejected`、＋`output_columns_reason`、＋`columns_differences_listed`、＋`mem_columnDifferences`、＋`exchanged_columns_differ`、＋`rowReasons_outputColumns_iff`、＋`outputColumns_hide_no_counterexample`、＋`Assist.accepted_proof_not_called_missing`、＋`Assist.evidence_problem_named`、＋`Verify.Status.headline_abnormal`、＋`typesDiffer_false_iff`、＋`Verify.columns_printed` |
| REQ-50 の 3 | 仕様の不備が無いと判定した要件体系では、どの要件の文も同じ出力の列を述べ、列は 1 つ以上あり、名前は空でなく、大文字と小文字の違いを除いて重複しない | 無し | ― | 新しい要件。出力の列の名前・型・順序を仕様に入れた | 証明済み |  | ＋`Spec.problems_nil_columns`、＋`Verify.fault_none_columns`、＋`Verify.fault_none_statements`、＋`columnFaults_nil` |
| REQ-50 の 4 | 2 つの版の要件の比較は、ある検証対象の出力の列が違えば、名前だけの違いでも、その対象を違う列とともに挙げる | 無し | ― | 新しい要件。出力の列の名前・型・順序を仕様に入れた | 証明済み | columnChanges_listed が述べるのは、それぞれの版の、その名前の最初の検証対象についてである。 | ＋`Catalog.columnChanges_listed`、＋`mem_columnDifferences` |
| REQ-50 の 5 | 仕様が述べる出力の列は、検証の結果が無くても、要件カタログと作業パッケージに示す | 無し | ― | 新しい要件。出力の列の名前・型・順序を仕様に入れた | 実装に依存（機械の検査） | カタログの生成器が、仕様から読み取った列をカタログのデータに書くところは、Lean の環境を読むプログラムのコードであり、形式仕様の定義の間の関係ではない。 | 無し |
| REQ-50 の 6 | カタログのデータにある出力の列は、検証の結果が無くても、結果のファイルを使えない検証対象を除いて、概要に名前と型が見え、作業パッケージの文書には、仕様が述べる列がそのまま書かれる | 無し | ― | 新しい条件。条件の文と命題を突き合わせ、定理のある部分を分けた（20 回目の指示の作業） | 証明済み | 検証結果のファイルを使えない検証対象は、使えないファイルの一覧に挙がり、概要に列は出ない。 | ＋`Viewer.columns_there`、＋`Verify.package_printed` |
| REQ-50 の 7 | 検証が成立した（終了コード 0）なら、書かれた文の並びを実行した後に残る最終テーブルの列は、仕様の述べる列と、名前・型・順序のすべてが一致する | 無し | ― | 新しい条件。条件の文と命題を突き合わせ、まだ述べる命題の無い部分を分けた（20 回目の指示の作業） | 証明が残っている | 命題（verified_output_columns）が述べるのは、文を問い合わせに直した後の、ノードの列である。 | 無し |

### REQ-51

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-51 の 1 | 横の一覧の幅を、ポインターでもキーボードでも変えられる | 無し | ― | 失われていた機能を直し、要件にした。画面を Lean の定義に移し、定理の列の命題が述べる範囲を証明した（操作の提供と効果の全部ではない） | 一部を証明済み | 幅には下限と上限がある。 | ＋`Viewer.edge_there`、＋`Viewer.edge_drag`、＋`Viewer.edge_key`、＋`Viewer.side_limits` |
| REQ-51 の 2 | 変えた一覧の幅は、画面を移っても変わらず、選んでいる要件も失われない | 無し | ― | 失われていた機能を直し、要件にした。画面を Lean の定義に移し、定理の列の命題が述べる範囲を証明した（操作の提供と効果の全部ではない） | 一部を証明済み | ブラウザーが保存を許さないときは、ページを閉じるまでの間だけ保たれる。 | ＋`Viewer.moving_keeps` |
| REQ-51 の 3 | プロジェクトの中のどの画面からも、横の一覧で、ほかの主な画面とすべての要件へ直接移れる | 無し | ― | 前からある画面の機能を、要件にした。画面を Lean の定義に移し、定理の列の命題が述べる範囲を証明した（操作の提供と効果の全部ではない） | 一部を証明済み | プロジェクトを選ぶ画面には、要件は並ばない。 | ＋`Viewer.navigation_there`、＋`Viewer.requirements_numbered` |
| REQ-51 の 4 | 目的ツリーは、段ごとにも枝ごとにも開閉でき、要件のページから戻ったときに、開いた枝と位置が元のままである | 無し | ― | 前からある画面の機能を、要件にした。画面を Lean の定義に移し、定理の列の命題が述べる範囲を証明した（操作の提供と効果の全部ではない） | 一部を証明済み | 開いた枝は、同じタブを使っている間だけ保たれ、ページを読み込み直しても残る。 | ＋`Viewer.levels_there`、＋`Viewer.level_opens`、＋`Viewer.heading_turns`、＋`Viewer.tree_children`、＋`Viewer.goal_counts`、＋`Viewer.requirement_counts`、＋`Viewer.tree_condition`、＋`Viewer.moving_keeps`、＋`Viewer.reload_keeps`、＋`Viewer.back_restores` |
| REQ-51 の 5 | 要件のページは、結論になる文と状況を先に示し、構造・数式・Lean の原文・技術的な説明は、読む人が開いたときに示す | 無し | ― | 前からある画面の機能を、要件にした。画面を Lean の定義に移し、定理の列の命題が述べる範囲を証明した（操作の提供と効果の全部ではない） | 一部を証明済み | ページの中の順序と、閉じた塊が閉じて見えることは、命題に無く、ブラウザーで確かめる。 | ＋`Viewer.own_title`、＋`Viewer.conditions_there`、＋`Viewer.reasons_there`、＋`Viewer.reasons_a_step_away`、＋`Viewer.unformalized_there`、＋`Viewer.proposition_there`、＋`Viewer.normal_said`、＋`Viewer.unproved_why` |
| REQ-51 の 6 | 畳んで示したものは、どれもその場で開いて、省かずに読める | 無し | ― | 前からある画面の機能を、要件にした。画面を Lean の定義に移し、定理の列の命題が述べる範囲を証明した（操作の提供と効果の全部ではない） | 一部を証明済み | 読み下しの行のうち、外側の入れ子ごと畳まれている行は、外側から順に開く。 | ＋`Viewer.heading_turns`、＋`Viewer.blocks_turn`、＋`Viewer.all_open`、＋`Viewer.propositions_open`、＋`Viewer.hidden_opens` |
| REQ-51 の 7 | ブラウザーの「戻る」で、前の画面が、読んでいた位置と、開いていた内容のままに戻る | 無し | ― | 前からある画面の機能を、要件にした。画面を Lean の定義に移し、定理の列の命題が述べる範囲を証明した（操作の提供と効果の全部ではない） | 一部を証明済み | 開いていた用語の説明、選んでいた変数の印、表を横に動かした位置は戻らない。 | ＋`Viewer.back_restores`、＋`Viewer.rest_remembers` |
| REQ-51 の 8 | 要件と条件には、それぞれを指す安定したアドレスがあり、開くとその要件または条件が表示される | 無し | ― | 前からある画面の機能を、要件にした。画面を Lean の定義に移し、定理の列の命題が述べる範囲を証明した（操作の提供と効果の全部ではない） | 一部を証明済み | 画面の中のリンクは、この形を使わない。 | ＋`Viewer.address_leads`、＋`Viewer.address_shows`、＋`Viewer.condition_named`、＋`Viewer.aim_reached` |
| REQ-51 の 9 | 証明の状況の印はどの画面でも同じで、差分の印は記号か言葉で示し、どちらも、色が分からなくても区別できる | 無し | ― | 前からある画面の機能を、要件にした。画面を Lean の定義に移し、定理の列の命題が述べる範囲を証明した（操作の提供と効果の全部ではない） | 一部を証明済み | 差分の記号と言葉の対応は、横の一覧には書かれていない。 | ＋`Viewer.sign_named`、＋`Viewer.signs_differ`、＋`Viewer.contract_sign`、＋`Viewer.shown_as_present`、＋`Viewer.states_present`、＋`Viewer.states_own`、＋`Viewer.requirement_state`、＋`Viewer.proposition_state` |
| REQ-51 の 10 | 狭い画面でも、横にはみ出さずに要件を読め、一覧は、呼び出したときだけ本文の上に開く | 無し | ― | 前からある画面の機能を、要件にした。画面を Lean の定義に移し、定理の列の命題が述べる範囲を証明した（操作の提供と効果の全部ではない） | 一部を証明済み | 差分やデータの幅の広い表は、その表の中だけで横に動かして読む。 | ＋`Viewer.frame_there`、＋`Viewer.drawer_turns` |
| REQ-51 の 11 | 変数を選ぶと、同じ変数の出現だけに印が付き、別の束縛による同じ名前の変数には付かない | 無し | ― | 前からある画面の機能を、要件にした。画面を Lean の定義に移し、定理の列の命題が述べる範囲を証明した（操作の提供と効果の全部ではない） | 一部を証明済み | 命題は読み下しと構造の表の部分についてである。 | ＋`Viewer.variable_there`、＋`Viewer.pick_turns`、＋`Viewer.variable_marked` |
| REQ-51 の 12 | 命題の一部分を選ぶと、開いているほかの表示（読み下し、構造の表、数式、Lean の標準の表記）でも、対応する部分に同時に印が付く | 無し | ― | 前からある画面の機能を、要件にした。画面を Lean の定義に移し、定理の列の命題が述べる範囲を証明した（操作の提供と効果の全部ではない） | 一部を証明済み | 同じ部分がほかの表示に無いときは、それを含む最も小さい部分に印が付き、それも無い表示（行の上の部分を載せない構造の表など）には付かない。 | ＋`Viewer.stick_turns`、＋`Viewer.same_place_marked` |
| REQ-51 の 13 | 用語と記号と定義の一覧があり、読んでいる文の中の語句からも、その一覧の画面からも、意味を調べられる | 無し | ― | 前からある画面の機能を、要件にした。画面を Lean の定義に移し、定理の列の命題が述べる範囲を証明した（操作の提供と効果の全部ではない） | 一部を証明済み | 閉じるボタンと戻るボタンがあると述べるのは、説明を開いている間についてだけである。 | ＋`Viewer.term_there`、＋`Viewer.term_stays`、＋`Viewer.panel_there`、＋`Viewer.term_returns`、＋`Viewer.frame_there` |
| REQ-51 の 14 | 読み下しは、キーボードだけでも、部分から部分へ移り、語句の説明を開いて、元の語へ戻れる | 無し | ― | 前からある画面の機能を、要件にした。画面を Lean の定義に移し、定理の列の命題が述べる範囲を証明した（操作の提供と効果の全部ではない） | 一部を証明済み | キーボードの選択が実際にその部分へ移り、閉じたあとに元の語へ戻ることは、ブラウザーが行う。 | ＋`Viewer.keys_lead`、＋`Viewer.keys_step`、＋`Viewer.keys_inside`、＋`Viewer.escape_ends` |
| REQ-51 の 15 | 変更された命題と定義の Lean の原文を、比較対象と現在とで左右に並べて、または 1 列で、違う部分に印を付けて読める | 無し | ― | 前からある画面の機能を、要件にした。画面を Lean の定義に移し、定理の列の命題が述べる範囲を証明した（操作の提供と効果の全部ではない） | 一部を証明済み | 違いを求めるのは Rust のプログラムで、文字列として比べる。 | ＋`Viewer.forms_there`、＋`Viewer.rows_whole`、＋`Viewer.changes_marked` |
| REQ-51 の 16 | 複数のプロジェクトのカタログを 1 つのページにまとめて、プロジェクトの間を移れる | 無し | ― | 前からある画面の機能を、要件にした。画面を Lean の定義に移し、定理の列の命題が述べる範囲を証明した（操作の提供と効果の全部ではない） | 一部を証明済み | カタログの内容がまとめても変わらないことは、scripts/check_catalog.py が確かめる。 | ＋`Viewer.projects_there`、＋`Viewer.frame_there` |
| REQ-51 の 17 | 原文の違いが 2 か所以上あるとき、次の違いと前の違いへ、順に移れる | 無し | ― | 書き換えで失われていた機能を戻し、要件にした。定理の列の命題が述べる範囲を証明した（操作の提供と効果の全部ではない） | 一部を証明済み | 違いが 1 か所のときは、操作を示さない。 | ＋`Viewer.changes_there`、＋`Viewer.changes_cycle`、＋`Viewer.change_reached` |
| REQ-51 の 18 | 画面に出ているものは、いつも、その時点の状態から形式仕様の定義が作ったページで、出ている操作はどれも選べる | 無し | ― | 画面の内容と操作を Lean の定義に移し、要件にした。画面が状態に従うことと、出ている操作がどれも選べることを証明した | 一部を証明済み | 差し替えの指示を、ブラウザーの画面に正しく当てることは、短いプログラムの動作であり、命題に無い。 | ＋`Viewer.screen_follows`、＋`Viewer.screen_whole`、＋`Viewer.operation_runs`、＋`Viewer.waiting_ends`、＋`Viewer.parts_taken`、＋`Viewer.reason_said`、＋`Viewer.window_title` |
| REQ-51 の 19 | 画面のプログラムが途中で止まったときは、古い内容を残さず、表示を終えたことだけを示す | 無し | ― | 計算か画面の差し替えが失敗したら、ページ全体を短い文に置き換えるようにし、失敗を起こす検査（scripts/viewer_broken.js）を加えた | 実装に依存（機械の検査） | 計算が途中で止まることは、形式仕様の定義の外で起きる。 | 無し |

### REQ-55

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-55 の 1 | 差分では、命題の読み下しの新旧を並べ、加わった所・消えた所・変わった所が、文の中で分かる | 無し | ― | 変わった命題の前と後の読み下しを、違う所に印を付けて並べる。比べ方と、印の付け方を証明した（19 回目の指示による先行の作業） | 一部を証明済み | 比較は、読み下しの行と、その中の区切りを単位とする。 | ＋`Viewer.readings_beside`、＋`Viewer.row_whole`、＋`Viewer.differences_marked`、＋`Viewer.marks_least`、＋`Viewer.level_said`、＋`Viewer.coarse_said`、＋`Viewer.same_unmarked`、＋`Viewer.changed_compared` |
| REQ-55 の 2 | 差分では、読み下しの言い回しだけの変更と、形式命題の変更を区別する | 無し | ― | 命題が同じで読み下しだけが違うものを、別の印と見出しで示す。読み下しを作れなかったときは、比べていないと書く（同上） | 一部を証明済み | 命題が同じであることは、Lean の項の識別で決める。 | ＋`Viewer.words_only`、＋`Viewer.reworded_same`、＋`Viewer.words_counted`、＋`Viewer.reworded_said`、＋`Viewer.reread_said`、＋`Viewer.unsettled_said`、＋`Viewer.oneSided_said`、＋`Viewer.unmade_said` |
| REQ-55 の 3 | 読み下しに現れない形式命題の変更も、変更があったことと、原文で確かめることを示す | 無し | ― | 読み下しの同じ変更は、現れないと述べ、読み下しの無い変更は、比べていないことと理由を述べ、原文の違いを開いて示す。違いが現れているときも、ほかにあり得ると述べる（同上） | 一部を証明済み | 読み下しに違いが 1 つでも現れていれば、ほかに現れない違いがあるかは、判定しない。 | ＋`Viewer.told_differ`、＋`Viewer.told_same`、＋`Viewer.told_uncompared`、＋`Viewer.unseen_said`、＋`Viewer.changed_compared`、＋`Viewer.declaration_told` |
| REQ-55 の 4 | 目的ツリーの目標と手段にも、要件体系で定義された識別子が、題名より控えめに示される | 無し | ― | 目標と手段の行に、定義の識別子を出す（同上） | 一部を証明済み | 目的の行には出さない。 | ＋`Viewer.goal_identifier`、＋`Viewer.tree_children` |
| REQ-55 の 5 | 広い画面で、横の一覧を畳み、また開ける | 無し | ― | 左上のボタンで、横の一覧を畳み、また開く。設定は保たれる（同上） | 一部を証明済み | 畳んでいる間、一覧と、幅を変える境目が見えず、本文に使える幅が広がるのは、配置の指定によるもので、命題に無い。 | ＋`Viewer.fold_there`、＋`Viewer.fold_turns`、＋`Viewer.fold_stays`、＋`Viewer.fold_position` |
| REQ-55 の 6 | 長いページには、そのページの中の目次があり、項目の場所へ直接移れる | 無し | ― | 節の見出しが 4 つ以上あるページの上端に、目次を付ける（同上） | 一部を証明済み | 目次が付くのは、見えている節の見出しが 4 つ以上あるページである。 | ＋`Viewer.toc_there`、＋`Viewer.toc_entries`、＋`Viewer.headings_whole`、＋`Viewer.toc_leads` |
| REQ-55 の 7 | 比較する相手があるときは、変わった要件だけに絞って見られ、絞っていることが分かる | 無し | ― | 要件一覧を、差分の印のある要件だけに絞る操作を加えた。削除された要件と、印の無い文だけの違いは、件数と差分への道を書く（同上） | 証明済み | 絞るのは要件一覧のページで、横の一覧は絞らない。 | ＋`Viewer.marked_judged`、＋`Viewer.only_marked`、＋`Viewer.only_turns` |
| REQ-55 の 8 | カタログを作ったときの Lean の版を、詳細な情報として見られる | 無し | ― | 概要の詳細に、カタログを作った Lean の版を出す（同上） | 証明済み | 版は、カタログを作ったプログラムが記録した文字である。 | ＋`Viewer.made_with` |

### REQ-56

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-56 の 1 | 項目定義書に示す内容は、形式仕様から作られ、手作業で別に管理するものが無い | 無し | ― | 後の工程の要求として登録した（20 回目の指示） | 未着手（第 21 回以降の工程） | まだ作っていない。 | 無し |
| REQ-56 の 2 | 項目の表を、表計算ソフトに近い操作で読める | 無し | ― | 後の工程の要求として登録した（20 回目の指示） | 未着手（第 21 回以降の工程） | まだ作っていない。 | 無し |
| REQ-56 の 3 | 項目から、それに関わる要件と、証明の状況へ進める | 無し | ― | 後の工程の要求として登録した（20 回目の指示） | 未着手（第 21 回以降の工程） | まだ作っていない。 | 無し |

### REQ-52

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-52 の 1 | 「範囲内」と診断した対象は、translate が実際に変換を渡す対象である。成果物に欠陥があるときは、欠陥のあるノードを除いた成果物についてそう言える | 無し | ― | 適用可能性の診断（`assess`）のために加えた（17 回目の指示の作業） | 証明済み | 成果物に欠陥のあるノードがあるときは、それらを除いた成果物の変換についての保証になる。 | ＋`Assess.result_inRange_translates`、＋`Assess.attempt_eq` |
| REQ-52 の 2 | 妨げが 1 つでもある対象は「範囲内」にならず、テーブルやビューを作るノードに見つけた妨げの区分は、どれも表示される | 無し | ― | 適用可能性の診断（`assess`）のために加えた（17 回目の指示の作業） | 証明済み | テストとアサーションはテーブルを作らず、解析もしない。 | ＋`Assess.inRange_iff`、＋`Assess.obstacle_class_listed`、＋`Assess.below_listed`、＋`Assess.blocked_not_inRange`、＋`Assess.classes_shown` |
| REQ-52 の 3 | 「範囲内」の対象が外部契約か、Flowtract の生成する前提に頼るか、条件に守られない式を持つか、テーブルを読む論理ビューであるか、実行の前からあるテーブルの列、既定のタイムゾーン、テーブルの過去の時点の内容、入力テーブルが絞り込みを要求しないこと、そのほか文について外で確かめることに頼るか、宣言されたキーを守ることの証明が要るときは、上流だけに理由がある場合も含めて、そのことが対象ごとの診断に必ず示され、最終テーブルについては集計にも示される | 無し | ― | 適用可能性の診断（`assess`）のために加えた（17 回目の指示の作業）。19 回目の指示の作業で、条件の文を書き直した | 証明済み | 条件に守られない式の印と、データによる上限の印は、失敗が実際に起きることを意味しない。 | ＋`Assess.contract_marked`、＋`Assess.marks_shown`、＋`Assess.marks_summarised` |
| REQ-52 の 4 | 「範囲内」のテーブルについて translate が外で確かめることとして述べる前提は、1 つ残らず診断にも示され、最終テーブルの一部だけについてのものは、何についてのものかが集計にも示される | 無し | ― | 19 回目の指示の作業で加えた | 証明済み | 述べるのは、変換が渡された対象の、translate の一覧にある前提についてである。 | ＋`Assess.premise_told`、＋`Assess.premise_printed`、＋`Assess.contract_marked`、＋`Assess.table_premise_shown`、＋`Assess.premises_summarised` |
| REQ-52 の 5 | 変換が解析済みの文を断る理由は、その文の診断が挙げる妨げの中に必ずあり、全体を調べられなかった文は、そうと示される | 無し | ― | 適用可能性の診断（`assess`）のために加えた（17 回目の指示の作業） | 証明済み | 命題が述べるのは、解析された 1 つの文の診断についてである。 | ＋`Assess.analysed_reasons`、＋`Assess.unexamined_undetermined` |
| REQ-52 の 6 | 渡された診断には、診断の対象にしたノードがすべて現れ、どのノードの妨げも、最終テーブルを妨げないものを含めて、1 つ残らず載る | 無し | ― | 適用可能性の診断（`assess`）のために加えた（17 回目の指示の作業） | 証明済み |  | ＋`Assess.every_node_reported`、＋`Assess.joinSent_keeps`、＋`Assess.obstacle_shown` |
| REQ-52 の 7 | 集計には、決まった語彙と件数のほかは何も入らない | 無し | ― | 適用可能性の診断（`assess`）のために加えた（17 回目の指示の作業） | 証明済み | 件数と、使っている機能の種類は載る。 | ＋`Assess.toJson_fixed`、＋`Assess.lines_fixed`、＋`Assess.deliver_summary` |
| REQ-52 の 8 | 有無だけの集計には、件数が 1 つも入らない | 無し | ― | 適用可能性の診断（`assess`）のために加えた（17 回目の指示の作業） | 証明済み |  | ＋`Assess.presence_countFree` |
| REQ-52 の 9 | 診断を渡した実行は、範囲外のものがあっても終了コード 0 で終わり、ファイルを書かず、何も検証していないと述べる | 無し | ― | 適用可能性の診断（`assess`）のために加えた（17 回目の指示の作業） | 証明済み | --project を指定したときは、診断を始める前に、スキーマの宣言をそのプロジェクトのビルド領域でビルドする（REQ-19）。 | ＋`Assess.deliver_exit`、＋`Assess.unverified_said` |
| REQ-52 の 10 | 診断は、外部と通信しない | 無し | ― | 適用可能性の診断（`assess`）のために加えた（17 回目の指示の作業） | 実装に依存（機械の検査） | 通信をしないことは、製品のシェルと、起動するプログラムの作りについての条件である。 | 無し |
| REQ-52 の 11 | 成果物の一部のノードに欠陥があっても、診断は止まらない。欠陥があるか、欠陥のあるノードに依存するノードだけをそうと示し、残りのノードを診断する | 無し | ― | 適用可能性の診断（`assess`）のために加えた（17 回目の指示の作業） | 証明済み | 何を欠陥とするかは、read の規則と同じである。 | ＋`Assess.split_blame`、＋`Assess.split_sound`、＋`Assess.blamed_not_inRange`、＋`Assess.split_complete`、＋`Assess.defective_not_inRange`、＋`Assess.defects_announced` |
| REQ-52 の 12 | 診断の初めに、最終テーブルが、範囲内、契約があれば範囲内、情報が足りない、判定できない、範囲外、成果物の欠陥のどれか 1 つに分けて数えられ、どれも抜けも重なりもせず、範囲内のうち外部契約に頼るものの数も示される | 無し | ― | 診断の初めに全体を示し、ヘルプを入口にするために加えた（18 回目の指示の作業） | 証明済み | 数は業務での大切さを表さない。 | ＋`Assess.standingCount_total`、＋`Assess.standing_within`、＋`Assess.missing_information_counted`、＋`Assess.needs_definition`、＋`Assess.mem_withinUnderContract`、＋`Assess.counts_shown` |
| REQ-52 の 13 | 外部契約があれば除ける妨げは、どのノードのものも 1 つ残らず挙げられ、公開されている名前の関数に契約を求めるのは、その契約を宣言できるときだけである | 無し | ― | 対応範囲を広げるために加えた | 証明済み | 命題が述べるのは、妨げがすべて挙がること、出力がどれも省かないこと、公開されている名前の関数を「追加の定義が必要」と区分するのは、その名前の契約を宣言できるときだけであることである。 | ＋`Assess.contract_need_listed`、＋`Assess.contract_need_shown`、＋`Assess.Feature.additional_declarable`、＋`Assess.beyondContract_counted` |
| REQ-52 の 14 | クエリが読むのに列の分からない外部の入力テーブルは、すべて名前を挙げて示され、メタデータを取得して診断し直す手順につながる | 無し | ― | 診断の初めに全体を示し、ヘルプを入口にするために加えた（18 回目の指示の作業） | 証明済み | 問い合わせの文には、英数字と _ と - だけの名前を入れる。 | ＋`Assess.read_without_schema`、＋`Assess.missing_schema_asked`、＋`Assess.missing_schema_shown` |
| REQ-52 の 15 | BigQuery か dbt 自身が受け付けないと規則で分かっているものは、Flowtract が対応していないものと区別され、受け付けない相手と根拠が示される | 無し | ― | 新しい条件。BigQuery と dbt が受け付けないものを、対応範囲外と区別した | 一部を証明済み | 命題が述べるのは、設定の規則に当たるもの、テーブルの列にできないもの、文法に無い集合演算に印が付いて出力に書かれることと、解析の答えの無い文には印を付けないことである。 | ＋`Assess.refused_marked`、＋`Assess.column_refused`、＋`Assess.refusal_shown`、＋`Assess.refusal_grounded` |
| REQ-52 の 16 | コマンドのヘルプだけで、Dataform と dbt のどちらについても、必要な入力、コンパイルから診断までの手順、利用者の許しの要る行為が分かる | 無し | ― | 診断の初めに全体を示し、ヘルプを入口にするために加えた（18 回目の指示の作業） | 証明済み | 命題が述べるのは、オプション、手順、許しの要る行為が、ヘルプの出力に欠けずに載ることである。 | ＋`Help.options_listed`、＋`Help.operations_listed`、＋`Help.assess_help_complete`、＋`Help.table_lookup` |
| REQ-52 の 17 | クエリが読む、依存先に宣言されていないテーブルは、1 つ残らず、何であるかを分けて示される。自分のテーブルを読むクエリが「テーブルの無い実行では必ず失敗する」と述べるのは、先に動きうる文がすべて成果物から読めて、どれもそのテーブルを作らないときだけである | 無し | ― | 宣言の無い読み取りの原因を分けて示すために加えた（20 回目の指示の作業） | 証明済み | 作る文は SQL の字面から探す。クエリの前後の文が読むテーブルについては命題が無い。宣言の無い読み取りを挙げることは、渡される結果の、調べたノードについて述べる。 | ＋`Assess.undeclared_told`、＋`Assess.undeclared_reported`、＋`Assess.absentFails_only` |
| REQ-52 の 18 | 妨げには、利用者のプロジェクト、渡されていない情報、外部契約、Flowtract のどれの限界によるかが、どこまで確かかとともに示される。ほかの妨げの結果にすぎないものには、もとの妨げのあるノードが示される | 無し | ― | 原因と直す人を示し、同じ妨げを重ねて数えないために加えた（20 回目の指示の作業） | 証明済み | どの種類の妨げをどの限界とするかの割り当ては、人が書いた表である。 | ＋`Assess.confirmed_seen`、＋`Assess.result_grounded` |
| REQ-52 の 19 | 列が SQL からまだ分からないプロジェクトのテーブルに、渡されたメタデータの列を仮に使ってその先を調べたノードには、そうしたことが妨げとして必ず挙がり、それによって範囲内になるテーブルは無い | 無し | ― | 解析できない上流の先にある妨げも見えるようにするために加えた（20 回目の指示の作業） | 証明済み | 仮の列で見つかった妨げが、実際の列でもあることは述べていない。 | ＋`Assess.assumed_told`、＋`Assess.assumed_reported`、＋`Assess.early_reported`、`Assess.below_listed`、`Assess.inRange_iff` |

### REQ-53

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-53 の 1 | 証明目標は、契約に従う外部の処理のどの振る舞いについても述べる。契約が許す振る舞いのうち、都合のよいものだけを選ぶことはできない | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業） | 証明済み |  | ＋`Verify.goals_input_premise`、＋`GoogleSql.Core.RunWorld.every_answer`、＋`Verify.goals_iff`、＋`GoogleSql.Core.World.Conforms.answer` |
| REQ-53 の 2 | 契約が失敗を許す呼び出しを、結果が必要とするか、先に行われうるなら、正常実行は証明できない | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業） | 証明済み | 失敗を行ごとの状態の列で返す関数は、その列を持つ結果として契約に書ける。 | ＋`GoogleSql.Core.permitted_failure`、＋`GoogleSql.Core.permitted_failure_early` |
| REQ-53 の 3 | 契約に書いていない性質は使えない。例えば、同じ引数に同じ結果が返ることは、書いたときにだけ使える | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業） | 証明済み |  | ＋`GoogleSql.Core.RunWorld.every_answer`、＋`GoogleSql.Core.Cases.Undeclared.agree_refuted`、＋`GoogleSql.Core.Cases.Undeclared.agree` |
| REQ-53 の 4 | 許される結果の無い契約や、同じ処理についての 2 つの契約から、検証が成立することは無い | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業） | 証明済み |  | ＋`Verify.established_satisfiable`、＋`GoogleSql.Core.Cases.Premises.impossible_not_established`、＋`Verify.established_one_contract`、＋`GoogleSql.Core.Cases.Premises.two_not_established` |
| REQ-53 の 5 | 検証の報告は、宣言されたどの契約と、Flowtract が加えたどの容量の前提も、出どころとともに、変換が読み飛ばした文が成功するというどの前提も、外部で確認する前提として挙げる | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業）。19 回目の指示の作業で、条件の文を書き直した | 証明済み | 証明が契約を論理的に必要とするかどうかは判定しない。 | ＋`Verify.declared_listed`、＋`Verify.reports_same_premises`、＋`Verify.contracts_sentence` |
| REQ-53 の 6 | 読み飛ばした文の成功は正常実行の保証に含まれないことを、正常実行の結果のところで、文とノードを挙げて示す。その文が失敗したスクリプトは、成功した実行に数えない | 無し | ― | 対応範囲を広げるために加えた | 証明済み | 失敗した実行の後のテーブルについては、何も保証しない。 | ＋`Verify.passed_beside_run`、＋`GoogleSql.Tree.passOver_noted`、＋`GoogleSql.Tree.commands_passed`、＋`GoogleSql.Tree.cutItems_cover`、＋`GoogleSql.Tree.key_once`、＋`Translate.references_fit`、＋`GoogleSql.Tree.shortly_whole`、＋`GoogleSql.Tree.item_passed`、＋`Translate.step_passed`、＋`Translate.step_silent`、＋`Translate.step_rights`、＋`GoogleSql.Tree.commands_granted`、＋`GoogleSql.Tree.grantRefusal_allowed`、＋`GoogleSql.Tree.Script.Passing.done_exact`、＋`GoogleSql.Tree.Script.Passing.failed_prefix` |
| REQ-53 の 7 | 画面は、契約に頼る証明済みを無条件の証明済みと違う印と言葉で示し、契約の名前を添え、外部で確認する前提を出どころとともに並べる | 無し | ― | 契約に頼る証明済みの印と件数、契約の名前を添える文、契約の一覧、前提の出どころを、状況のデータと画面の Lean の定義と定理にした | 一部を証明済み | 印が述べるのは、証明目標が契約を前提に含むことで、証明が契約を論理的に必要とすることではない。 | ＋`Viewer.never_unconditional`、＋`Verify.Status.requirementState_contracts`、＋`Viewer.contracts_carried`、＋`Viewer.contract_sign`、＋`Viewer.contract_headline`、＋`Verify.headline_names`、＋`Viewer.contract_counts`、＋`Verify.Status.goalBreakdown_contracts`、＋`Viewer.contracts_said`、＋`Viewer.premise_there`、＋`Viewer.row_drawn`、＋`Viewer.unknown_kind_said`、＋`Viewer.stated_there`、＋`Viewer.reading_there`、＋`Viewer.moment_said`、＋`Viewer.passed_said`、＋`Viewer.origins_differ` |
| REQ-53 の 8 | 契約が変われば、保存した検証結果は、現在の対象と一致するとは示されない | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業） | 証明済み | 識別値は、契約の宣言を JSON に書いた文字列の SHA-256 である。 | ＋`Translate.contracts_text_injective`、＋`Verify.Saved.corresponds_iff` |
| REQ-53 の 9 | 実行環境について Flowtract が自分から加える前提は、使っている操作に必要な、容量と実行の時点についての、決まった種類のものだけである | 無し | ― | 新しい基礎モデルに合わせて、加えたか書き直した（17 回目の指示の作業）。19 回目の指示の作業で、条件の文を書き直した | 証明済み | このほかに、宣言された入力テーブルのスキーマと、増分更新のテーブルについては、更新の前にあるテーブルの列の形（期待するスキーマ）も、証明目標の前提に加わる。 | ＋`Verify.goals_input_premise`、＋`GoogleSql.Core.Closure.sizes_enough`、＋`GoogleSql.Core.Closure.sizeFits_of_not_mem`、＋`Verify.Program.run_anytime`、＋`GoogleSql.Core.Stages.order_sound` |
| REQ-53 の 10 | 要件の文と前提は、最終テーブルを作る文を始める時点を基準にして書ける。検証が成立すれば、その時点についての文が実行の結果で成り立つ | 無し | ― | 対応範囲を広げるために加えた | 証明済み | 名指しできる時点は、最終テーブルを作る文のもの 1 つである。 | ＋`Verify.verified_run`、＋`Verify.Program.run_anytime` |
| REQ-53 の 11 | 宣言した契約が比較対象と違えば、強くなった場合も弱くなった場合も、前提の変更として知らせ、違いのある契約を挙げる | 無し | ― | 画面の再レビュー（R97）の指摘を受けて、条件と命題を加えた（17 回目の指示の作業） | 証明済み | 契約が強くなったか弱くなったかは判定しない。 | ＋`DeclaredContracts.premiseChanged_iff`、＋`DeclaredContracts.compare_contracts`、＋`Viewer.contract_change_said`、＋`Viewer.premise_warned`、＋`Viewer.premises_counted` |
| REQ-53 の 12 | 検証結果の無い検証対象があるときも、プロジェクトの宣言したどの契約も、概要に処理の名前とともに示す | 無し | ― | 画面の再レビュー（R97）の指摘を受けて、条件と命題を加えた（17 回目の指示の作業） | 証明済み | どの検証対象が、どの契約に頼るかは、検証結果があるときだけ示す。 | ＋`Viewer.contracts_declared` |
| REQ-53 の 13 | 契約についての前提は、契約に書く場所の無い照合順序と、表関数の結果に、契約の挙げた列（行ごとなら入力の列も）のほかの列が無いことと、定数の引数の値を見ないことと、同じ結果の約束が求めることを述べる。計算のたびに新しい値を作る組み込み関数と、同じ結果を約束しない契約については、値の扱いを述べる | 無し | ― | 関数の契約の見直し（19 回目の指示の作業）で、条件と命題を加えた | 証明済み | 命題が述べるのは、前提の文が作られることで、実際の関数がそのとおりであることではない。 | ＋`Translate.contractAsks_told`、＋`GoogleSql.Tree.onceNotes_told`、＋`GoogleSql.Tree.item_claims`、＋`Translate.step_claims`、＋`Verify.declared_listed` |
| REQ-53 の 14 | 式の中で呼ぶ関数について、引数を契約の型に変換して渡すことは、関数がその型を宣言しているという前提として示す。1 つの引数に、間で変換がありうる別々の型を書いた契約が 2 つ以上ある関数に、変換したかもしれない引数を渡す文は、断る | 無し | ― | 関数の契約の見直し（19 回目の指示の作業）で、条件と命題を加えた | 証明済み | 関数の宣言そのものは調べない。 | ＋`Translate.contractAsks_told`、＋`GoogleSql.Tree.several_told`、＋`GoogleSql.Tree.unconverted_ok`、＋`Translate.step_claims` |

### REQ-54

| 番号 | 条件 | 開始時 | 開始時の評価 | 行ったこと | いまの分類 | 残ること・命題が無い理由 | 定理 |
|---|---|---|---|---|---|---|---|
| REQ-54 の 1 | 使えるツールチェーンが無ければ用意し、行えないのは、手段が無いか、setup のものではないものが妨げるときに限る | 無し | ― | 導入の操作 `setup` のために加えた（18 回目の指示の作業） | 証明済み |  | ＋`Provision.setup_ready`、＋`Provision.refused_only` |
| REQ-54 の 2 | 使えるツールチェーンが既にあれば、何も取得せず、何も変えない。2 回目の setup も同じである | 無し | ― | 導入の操作 `setup` のために加えた（18 回目の指示の作業） | 証明済み |  | ＋`Provision.nothing_when_ready`、＋`Provision.setup_twice` |
| REQ-54 の 3 | 既定のツールチェーン、ほかの版、シェルの起動ファイル、利用者のプロジェクトは、途中で止まった場合も含めて、変わらない | 無し | ― | 導入の操作 `setup` のために加えた（18 回目の指示の作業） | 証明済み | elan が、頼まれた版のほかには何も変えないことは、elan の働きであり、モデルの前提である。 | ＋`Provision.others_kept`、＋`Provision.writes_confined`、＋`Effects.setup_effects` |
| REQ-54 の 4 | 書庫から用意するときは、このリリースが決めた SHA-256 と一致した書庫だけを展開する | 無し | ― | 導入の操作 `setup` のために加えた（18 回目の指示の作業） | 証明済み | elan に取得させるときは、elan のやり方に従い、Flowtract は SHA-256 を照合しない。 | ＋`Provision.checked_before_unpacked`、＋`Provision.wrong_archive_not_unpacked` |
| REQ-54 の 5 | 途中で止まっても、不完全なツールチェーンを使う場所に残さず、もう一度行えば用意できる（使う場所が elan の置き場所のとき、残さないことは、この要件の最後の条件が述べる） | 無し | ― | 導入の操作 `setup` のために加えた（18 回目の指示の作業）。20 回目の指示の作業で、条件の文を書き直した | 証明済み |  | ＋`Provision.never_incomplete`、＋`Provision.interrupted_recovers` |
| REQ-54 の 6 | ツールチェーンの取得を始めるのは setup だけで、手順を見るだけの指定（--plan yes）では始めない | 無し | ― | 導入の操作 `setup` のために加えた（18 回目の指示の作業） | 証明済み | 利用者のプロジェクトが別の版の Lean を指定しているとき、PATH の lake が elan のものなら、起動された elan がその版を取得することがある。 | ＋`Effects.provision_only_setup` |
| REQ-54 の 7 | 目的を果たせなければ、成功と区別できる終了コードと、原因と、直し方を示す | 無し | ― | 導入の操作 `setup` のために加えた（18 回目の指示の作業） | 証明済み |  | ＋`Provision.failure_explained`、＋`Provision.refusal_explained`、＋`Provision.plan_nil_iff` |
| REQ-54 の 8 | シェルが引く表は、どの事実の組についても、仕様の判断と同じである | 無し | ― | 導入の操作 `setup` のために加えた（18 回目の指示の作業） | 証明済み | 実行ファイルに組み込んだ表のファイルが、この表と同じであることは、形式仕様のビルドのときに比べる。 | ＋`Provision.rows_index` |
| REQ-54 の 9 | 何かをする前に、どこから何を取得し、どこに何を書くかを示す | 無し | ― | 導入の操作 `setup` のために加えた（18 回目の指示の作業） | 実装に依存（機械の検査） | 手順ごとの文は仕様の定義（Provision.Step.text）だが、それを先に表示するのはシェルのプログラムである。 | 無し |
| REQ-54 の 10 | setup は Lean が無くても動き、ほかの操作は、setup が用意したツールチェーンを設定なしで見つける | 無し | ― | 導入の操作 `setup` のために加えた（18 回目の指示の作業） | 実装に依存（機械の検査） | プログラムの起動と、ファイルを探す処理についての条件である。 | 無し |
| REQ-54 の 11 | setup が消すのは、setup が作ったものだけである | 無し | ― | 独立レビューの指摘（利用者のディレクトリを消しうる）を受けて、条件と命題を加えた（18 回目の指示の作業） | 証明済み | setup が作ったかどうかは、setup が置く印のファイルで見分ける。 | ＋`Provision.foreign_kept` |
| REQ-54 の 12 | elan に取得させたときも、途中で止まって、不完全なツールチェーンを、使う場所である elan の置き場所に残さない | 無し | ― | 新しい条件。条件の文と命題を突き合わせ、まだ述べる命題の無い部分を分けた（20 回目の指示の作業） | 環境に依存（elan の働き） | elan の置き場所に何をどの順に書くかは、elan の働きによる。 | 無し |

## 除いた条件

「番号」は `0a9373e` のもの、「内容のある所」はいまの番号。初めの 3 件は C3-5 で承認された。残りは、C3-5 で示された基準（同じ意味のもの、またはほかの条件に完全に含まれ別に管理する意味の無いものだけを統合し、同じ定理や実装を参照していることだけを理由に統合しない）で実装者が統合したもの、または C3-3 で製品の機能でなくなったもので、承認されていない。

| 番号 | 除いた理由 | 内容のある所 |
|---|---|---|
| REQ-03 の 5 | 正常実行が必ず要るので、正常終了の保証が無い事後条件は、成立した検証に残らない | REQ-08 の 8、9 |
| REQ-03 の 12 | 保存した結果と現在の対象の比較の条件が、より詳しく述べる | REQ-03 の 11、14 |
| REQ-43 の 8 | 命題の無い条件も、ほかの条件と同じく比較する | REQ-43 の 1、9 |
| REQ-03 の 1 | 同じ意味（Lean の文がそのまま示され、表示の構造が元の項をちょうど表す）の条件が REQ-45 にある | REQ-45 の 2 |
| REQ-06 の 4 | 同じ意味（自己参照は増分クエリの更新前の状態に限り、循環は検査に通らない）。定理も同じ | REQ-32 の 9 |
| REQ-11 の 6 | 同じ意味（反例のある命題を含む検証は成立しない）の、製品の経路についての条件（開始時の REQ-11 の 9）がある | REQ-11 の 6 |
| REQ-14 の 5 | 同じ意味（どの命題にも当たらない証拠がある検証は成立しない） | REQ-04 の 7 |
| REQ-16 の 8 | 同じ意味（命題の無い条件は、形式化されていない条件の一覧にだけ現れる） | REQ-47 の 2 |
| REQ-17 の 3 | 「成立しない」は「終了コードが 0 でない」と同じであり（`Cli.exit_verify`）、完全に含まれる | REQ-24 の 1 |
| REQ-25 の 3 | 前提の矛盾が示された証拠は、製品が受け取らないので、製品の実行では起こらない（C3-3）。定理は REQ-25 の関連する定理に残した | REQ-25 の 2 |
| REQ-45 の 10 | 命題の無い条件も表示されることは、すべての条件が表示されること（REQ-03）に完全に含まれる | REQ-03 の 2 |
