import Flowtract.GateRejections
import Flowtract.Delta
import Flowtract.Repository
import Flowtract.Assumption
import Flowtract.Catalog
import Flowtract.TestReplacement
import Flowtract.TrustBoundary
import Flowtract.Pipeline
import Flowtract.Sql.Exact
import Flowtract.Sql.CoreFns
import Flowtract.Core.Examples
import Flowtract.Sql.Examples
import Flowtract.Examples.Fixtures
import Flowtract.Examples.EndToEnd
import Flowtract.ReviewModel
import Flowtract.Examples.Review
import Flowtract.Examples.Report
import Flowtract.Obligations
import Flowtract.Effects
import Flowtract.Examples.Interface
import Flowtract.Extract
import Flowtract.Table

/-!
# Flowtract.Traceability — requirements and the theorems that establish them

The list of **required theorems** of the current specification, by requirement
(`docs/requirements.md` v0.4, REQ-01 .. REQ-45). Every name is resolved when this file is
compiled, so a renamed or deleted theorem breaks the build; `scripts/Audit.lean`
additionally checks that each one is a theorem using allowed axioms only, and prints the
table.

`status` is the formalization status of the requirement (`Status`): complete for the
current scope, partly, definitions only, not formalized yet. A complete requirement has
at least one theorem. The status says nothing about whether the requirement is the right
one, and nothing about the product implementation.

An entry written by the convention of `docs/lean-spec-conventions.md` names the
**guarantees** of the requirement, each with the propositions that state it directly;
the remaining `theorems` are supporting ones. It also carries, in the author's words,
purpose, subject, scope, what is not guaranteed and the trust boundaries. These texts
explain the propositions; they are not a second source of truth, and their agreement
with the propositions is judged by review, not by proof. `shape` and `issues` record
the inventory of 2026-12-10 (`docs/requirement-structure-inventory.md`).
-/

namespace Flowtract.Traceability

/-- 形式化の状況。要件のうち、どこまでが形式仕様の定理として述べられているかを表す。
**証明が通っていること、製品の実装が終わっていること、要件が意味として妥当であることの
いずれも表さない。** -/
inductive Status where
  /-- 現在の対象範囲について形式化済み: 要件に対応する定理が形式仕様にある。製品の実装の完了も、要件の妥当性も意味しない。 -/
  | complete
  /-- 一部だけ形式化済み: 要件の一部が定理として述べられており、残りは定義だけか、まだ形式化していない。 -/
  | partly
  /-- 定義だけがある: 定理はまだ無い。 -/
  | definitionsOnly
  /-- まだ形式化していない（形式化は可能）。 -/
  | notFormalized
  deriving DecidableEq, Repr

/-- The code of a status in the audit report. -/
def Status.code : Status → String
  | .complete => "C"
  | .partly => "P"
  | .definitionsOnly => "D"
  | .notFormalized => "U"

/-- 要件と形式命題の対応のしかた（棚卸しによる分類）。形式化の状況とは別の観点である。
2026-12-10 の棚卸しで実装者（AI）が付けた一次判定であり、独立レビューと人の判断を
経ていない。 -/
inductive Shape where
  /-- A: 要件を直接表現する形式命題がある。 -/
  | direct
  /-- B: 複数の形式命題によって要件が表現されている。 -/
  | several
  /-- C: 関連する定義・定理はあるが、要件そのものを表現する形式命題が明確でない。 -/
  | unclear
  /-- D: 要件の形式化が不足している。 -/
  | insufficient
  /-- 未分類。 -/
  | unassessed
  deriving DecidableEq, Repr

/-- 要件を構成する保証の 1 つ。題名と説明は作者が書いた文で、`statements` はその保証を
直接述べる命題である。 -/
structure Guarantee where
  title : String
  about : String := ""
  statements : List Lean.Name

structure Entry where
  id : String
  /-- A short title; it is searched and shown in the requirement catalog. -/
  title : String
  /-- 形式化の状況 -/
  status : Status
  category : String := ""
  /-- What the requirement is for, in the author's words. -/
  purpose : String := ""
  /-- What the requirement is about. -/
  subject : String := ""
  /-- The guarantees of the requirement, each with the propositions that state it
  directly. Empty: the entry does not yet tell them from the supporting theorems. -/
  guarantees : List Guarantee := []
  /-- 適用範囲 -/
  scope : List String := []
  /-- 保証対象外 -/
  limits : List String := []
  /-- 外部信頼境界 -/
  trust : List String := []
  /-- 要件と形式命題の対応（棚卸しによる分類） -/
  shape : Shape := .unassessed
  /-- 形式仕様上の課題 -/
  issues : List String := []
  /-- The other theorems given for the requirement: supporting and related ones. If
  there are no `guarantees`, all its theorems. -/
  theorems : List Lean.Name

/-- All required theorems of an entry: those of its guarantees and the others. -/
def Entry.all (e : Entry) : List Lean.Name :=
  e.guarantees.flatMap (·.statements) ++ e.theorems

def requirements : List Entry := [
  { id := "REQ-01",
    title := "外部の AI と人が、要件を Lean の命題として作成・変更するための材料を受け取り、下書きを機械的に検査できる",
    status := .partly,
    category := "要件の記述と閲覧",
    shape := .several,
    issues := ["「自然言語の要件文と対話の履歴を保存しない」ことは命題として述べていない（保存する構造が形式仕様に無いことによる）。", "「生成・検査が要件の正本を書き換えない」ことは REQ-19 の作用の定理に依っており、この要件の命題としては述べていない。"],
    purpose := "要件を書くのは外部の AI と人であり、Flowtract はそのための材料を機械可読な形で渡し、できあがった下書きを機械的に検査する。要件の正本は Lean の形式仕様だけで、Flowtract は自然言語の要件文を受け取らない。",
    subject := "外部 AI に渡す作業パッケージ（新規作成・変更）、下書きの構造検査、要件に添える例の検査。",
    guarantees := [
      { title := "新しい要件の作成は、対象の指定だけで始められる", about := "既存の要件・証明・パイプラインが無くても、作業パッケージを作れる。", statements := [``Flowtract.Assist.formalize_package] },
      { title := "要件の変更では、現行の要件一式を受け取れる", about := "現行の仕様と例、命題と前提の Lean の文、参照する定義を作業パッケージに含める。", statements := [``Flowtract.Assist.amend_gives_current] },
      { title := "依存する定義は、パッケージに入っているか、不足として報告される", about := "依存の情報を取得できないものを「依存なし」として扱わない。", statements := [``Flowtract.Assist.requirement_dependencies] },
      { title := "作成段階の構造検査は、構造的に健全な下書きだけを問題なしとする", about := "この検査は、確定済みの要件との一致も、証明も必要としない。", statements := [``Flowtract.Assist.draftProblems_nil_iff] },
      { title := "例がある場合は検査され、検査に通った例は主張どおりのものである", about := "例（正例・反例・前提外）は任意である。", statements := [``Flowtract.checked_examples_sound, ``Flowtract.failed_example_reported] },
      { title := "例の検査結果は、証明ゲートの判定を左右しない", about := "例の結果は、証明結果とは別の項目として報告する。", statements := [``Flowtract.gate_ignores_examples] }],
    scope := ["作業の種類は、要件の新規作成、要件の変更、証明の作成、証明の修正の 4 つである。この要件が扱うのは前の 2 つである。"],
    limits := ["外部 AI が書いた命題が、利用者の意図した要件を正しく表していること。", "要件に不足が無いこと（要件そのものの網羅性）。", "docstring などの説明文と Lean 命題の意味が一致していること。"],
    trust := ["外部 AI の出力は非信頼の入力として扱う。", "Lean のエラボレータ（命題の型と構造の検査）。"],
    theorems := [``Flowtract.Authoring.rejected_eq_nil_iff, ``Flowtract.examplesOk_iff, ``Flowtract.Authoring.satisfies_nonvacuous, ``Flowtract.Authoring.violates_nontrivial, ``Flowtract.Authoring.outOfScope_outside, ``Flowtract.examples_not_stored_reported, ``Flowtract.gate_iff, ``Flowtract.Assist.package_current, ``Flowtract.Assist.directives_common, ``Flowtract.Assist.gate_draft_ok, ``Flowtract.Assist.usable_iff] },
  { id := "REQ-03",
    title := "プロジェクトの要件の全体を、Lean に書かれたとおりに、漏れも推測もないカタログとして読める",
    status := .partly,
    category := "要件の記述と閲覧",
    shape := .several,
    issues := ["HTML の生成、自己完結であること、決定論的であること、サーバーと AI を要しないことは、命題として述べていない（証明の外にあり、生成物の機械検査で確かめている）。", "証明結果・データ検査結果の表示は業務要件の成果物についての命題で、Flowtract 自身のカタログでは「実施していない」と表示される。実データによる前提検査の結果の表示を直接述べる命題は、この要件には挙がっていない。", "要件差分の内容（追加・変更・削除、影響の可能性）を述べる命題は、この要件には挙がっていない。挙がっているのは、基準があるときだけ比較することと、補助定理 2 件である（差分は REQ-43 の側にある）。", "カタログのモデルは 2 つある（要件成果物を表示するモデルと、抽出した宣言を表示するモデル）。2 つの関係を述べる命題は、この要件には挙がっていない。", "definition_listed は依存の探索が成功した場合だけを述べる。探索できなかった場合の表示は docstring に書かれているが、この命題の結論には入っていない。", "resolve_sound は、解決された参照が一意であることだけを述べる。曖昧な参照が曖昧として表示されることは、この命題では述べていない。", "outline_wellformed（目的のツリーと要件の一覧の構造）は、要件文に無い事柄についての定理である。", "docstring の無い命題がある（isChain_cons、reach_covers）。"],
    purpose := "要件が正しいか、足りているかを判断するのは人である。そのためには、プロジェクトの要件の全体を、書かれたとおりに、漏れなく読めなければならない。表示が命題を変えたり、一部を落としたり、無い情報を推測で埋めたりすれば、人は実際とは違う要件をレビューすることになる。そこで、カタログは Lean の内容だけから機械的に作り、無いものは無いと表示する。",
    subject := "要件成果物（形式仕様と例）、Lean の文とその依存、保管された検証報告、比較の基準から作るカタログの表示モデル。",
    guarantees := [
      { title := "Lean の文は書かれたとおりに表示され、表示する構造は元の項をちょうど表す", about := "ライブラリに項目がある文について、原文、docstring（無ければ無し）、種別がそのまま表示され、論理構造とシグネチャから元の項と型を復元できる。", statements := [``Flowtract.Catalog.statementView_faithful] },
      { title := "ライブラリに項目が無い文は、取得できないと表示し、推測しない", about := "原文、docstring、構造、シグネチャ、完全形はすべて「無し」、参照は空になる。", statements := [``Flowtract.Catalog.statementView_unavailable] },
      { title := "要件成果物ごとにページがあり、そのページは成果物をそのまま載せる", about := "ページは仕様と例の全体、分類、結果を持つ。成果物の Lean の文は、どれもそのページにある。", statements := [``Flowtract.Catalog.page_of_artifact, ``Flowtract.Catalog.statement_on_page] },
      { title := "必須の命題は、文と明示された前提つきで、過不足なく表示される", about := "必須の命題はどれも、その文と、その命題に明示された前提だけを添えて表示される。表示される命題は必須の命題だけである。明示された前提の一覧は、仕様の前提の全体と等しい。", statements := [``Flowtract.Review.proposition_shown, ``Flowtract.Review.shown_proposition, ``Flowtract.Review.assumptions_shown] },
      { title := "正常終了の義務で覆われていない事後条件は、その旨が挙げられる", about := "挙げられるのは、同じ文・同じ前提の正常終了の義務が無い事後条件であり、それ以外は挙げられない（同値）。", statements := [``Flowtract.Review.mem_notGuaranteed_success] },
      { title := "命題は、その命題に付けられた例のすべてとともに表示される", about := "表示される例は、与えられた例のうち、その命題を指すものと一致する（同値）。", statements := [``Flowtract.Review.mem_propView_examples] },
      { title := "プロジェクト全体の一覧に漏れが無い", about := "プロジェクトのどの要件成果物についても、命題、明示された前提、覆われていない正常終了の義務が、全体の一覧に入っている。", statements := [``Flowtract.Catalog.lists_complete] },
      { title := "文が参照する名前はすべて挙げられ、解決するのは一意なときだけである", about := "参照は解決できてもできなくても一覧に載る。解決された参照は、その文の依存の中でその名前を持つただ 1 つの定義を指す。依存を探索できたときは、どの深さの依存先も定義の一覧に載る。", statements := [``Flowtract.Catalog.mem_references, ``Flowtract.Catalog.resolve_sound, ``Flowtract.Catalog.definition_listed] },
      { title := "要件の表示は、検証報告にも実装の指定にも左右されない", about := "報告と実装を与えても与えなくても、ページの分類・要件の表示・Lean の文は同じである。報告が無ければ、どのページの結果も空（未実施）である。", statements := [``Flowtract.Catalog.catalog_without_results] },
      { title := "結果を「この要件とこの実装のもの」と表示するのは、対応が確認できたときだけである", about := "その報告は与えられた報告の 1 つで、最終テーブルと要件の版が成果物のものと一致し、実装の識別がカタログ生成時に指定されたものと一致する。実装を指定しなければ、どの結果もそう表示されない。", statements := [``Flowtract.Catalog.current_identified, ``Flowtract.Catalog.no_current_without_implementation] },
      { title := "比較は、基準が与えられたときだけ、与えられた 2 つの集合について行う", about := "基準が無ければ差分は無い。基準を与えても、ページは変わらない。", statements := [``Flowtract.Catalog.catalog_without_baseline] },
      { title := "ゲートを通過したとき、表示される命題と前提は、証明された命題と前提である", about := "検査器が健全で、判定関数がゲートの条件を満たすという仮定のもとで、表示される命題は必須の命題であり、表示される文と前提についての証明目標が成り立ち、その前提は充足可能である。", statements := [``Flowtract.Review.shown_is_proved] },
      { title := "抽出した宣言は、すべて表示される", about := "どの宣言も、属するモジュールの中か、どのモジュールにも属さないものの中に表示される。", statements := [``Flowtract.Catalog.display_complete] },
      { title := "要件に挙げた命題は、直接の命題か補助定理のどちらか一方に表示される", about := "どの命題もどちらかに表示され、補助定理として表示されるものは直接の命題ではない。", statements := [``Flowtract.Catalog.GeneralItem.direct_or_supporting, ``Flowtract.Catalog.GeneralItem.supporting_not_direct] }],
    scope := ["カタログの表示モデル（何を、どの項目に載せるか）に限る。モデルから HTML への描画は対象でない。", "要件成果物、ライブラリの項目、依存の情報、検証報告、比較の基準は、与えられたものとして扱う。"],
    limits := ["表示される要件が、業務上妥当であること、足りていること。", "作者が書いた題名・目的・docstring が、Lean の命題と同じ意味であること。", "HTML が表示モデルのとおりに描画されること、生成が決定論的であること。", "保管された検証報告の内容が正しいこと（カタログは報告を表示するだけで、検証し直さない）。", "構造の違いが意味の違いであること、または違いが無ければ意味が同じであること。"],
    trust := ["Lean の環境から宣言・原文・依存を読み取る処理。", "コンパイルされた Lean コードの実行、表示モデルの直列化、HTML への描画。", "識別子（ダイジェスト）が内容を一意に表すこと。", "shown_is_proved については、検査器の健全性（証明検査器、反例・充足可能性の検査）。"],
    theorems := [``Flowtract.Catalog.outline_wellformed, ``Flowtract.Catalog.declChangeKinds_nil, ``Flowtract.Catalog.conclusionChange_nil, ``Flowtract.Catalog.conclusionUnconfirmed_only_shifted, ``Flowtract.Table.agrees_iff, ``Flowtract.Table.applies_values, ``Flowtract.Table.agrees_self, ``Flowtract.Catalog.isChain_cons, ``Flowtract.Review.canonicalOf_inj, ``Flowtract.Review.status_ready_iff, ``Flowtract.gate_ignores_examples, ``Flowtract.Catalog.toTm_ofTm, ``Flowtract.Catalog.ofTm_injective, ``Flowtract.Catalog.close_telescope, ``Flowtract.Reach.reach_covers, ``Flowtract.Catalog.Tm.tokens_injective, ``Flowtract.Catalog.Tm.tokens_prefix, ``Flowtract.Catalog.toTm_mkApp, ``Flowtract.Catalog.report_shown, ``Flowtract.Catalog.conclusion_from_report, ``Flowtract.Catalog.check_from_report, ``Flowtract.Catalog.declView_references, ``Flowtract.Catalog.display_diagnostics, ``Flowtract.Catalog.diagnostics_complete, ``Flowtract.Catalog.projectOf_library, ``Flowtract.Catalog.projectOf_deps, ``Flowtract.Catalog.projectOf_general, ``Flowtract.Catalog.nameTable_get, ``Flowtract.Catalog.tableOf_get, ``Flowtract.Catalog.mem_users, ``Flowtract.Reach.reach_eq_impl, ``Flowtract.Review.success_covered_sound, ``Flowtract.Review.successCovered_iff, ``Flowtract.Review.mem_successObligations, ``Flowtract.Examples.ReviewExample.propositions_shown, ``Flowtract.Examples.ReviewExample.not_guaranteed_shown, ``Flowtract.Examples.ReviewExample.status_shown, ``Flowtract.Examples.ReviewExample.requirement_constrains_output, ``Flowtract.Examples.ReviewExample.structure_shown, ``Flowtract.Examples.ReviewExample.parts_shown, ``Flowtract.Examples.ReviewExample.complete_shown, ``Flowtract.Examples.ReviewExample.doc_shown, ``Flowtract.Examples.ReviewExample.dependencies_shown, ``Flowtract.Examples.ReviewExample.dependencies_unavailable, ``Flowtract.Examples.ReviewExample.without_results, ``Flowtract.Examples.ReviewExample.with_report] },
  { id := "REQ-04",
    title := "要件・実装・証拠を識別し、今回の実行のものでない証拠や例を受け付けない",
    status := .partly,
    category := "証跡と再利用",
    shape := .several,
    issues := ["「承認者・承認状態・承認履歴・失効を扱わない」ことは命題ではない（該当する構造が形式仕様に無いことによる）。", "要件文は「保存されたものと一致しない要件・例は受け付けない」と述べるが、挙がっている命題が述べるのは、一致しない例が例の検査に通らないことだけである。証明ゲートは例に依存しない（gate_ignores_examples）ので、ゲートがその依頼を拒否することは述べていない。", "保存されたものと一致しない要件（形式仕様）を受け付けないことを直接述べる命題は、この要件には挙がっていない。", "実装と前提の識別、検証結果（報告）の束縛を直接述べる命題は、この要件には挙がっていない（実装・ツールの版の束縛は REQ-14・REQ-15 の定理にある）。", "stale_reqRevision_rejected と proved_evidence_bound は、判定関数がゲートの条件（GateSound）を満たすことを仮定に持つ。"],
    purpose := "証明は、特定の要件、特定の実装、特定の版についてのものである。別の版に対して作られた証拠を今回の結果として受け付けたり、例を黙って差し替えられたりすると、検証していないものが合格になる。そこで、要件成果物・実装・証拠を識別し、証拠が今回の実行のものであることを確かめる。",
    subject := "検証の依頼（要件、例、実装、証拠）と、証拠が持つ束縛（要件の版、実装とツールの版）との照合。",
    guarantees := [
      { title := "別の要件の版に対して作られた証拠を含む依頼は、ゲートを通らない", about := "依頼の証拠のうち 1 つでも、束縛されている要件の版が依頼の要件の版と違えば、通過しない。", statements := [``Flowtract.stale_reqRevision_rejected] },
      { title := "通過したなら、必須の命題ごとに、今回の実行に束縛された証拠がある", about := "その証拠の束縛は、今回の要件と実装から生成される束縛と一致し、証拠が宣言する目標は、明示された前提だけを使って生成された目標である。", statements := [``Flowtract.proved_evidence_bound] },
      { title := "その要件の版に保存された例と一致しない例は、例の検査に通らない", about := "例を省いたり差し替えたりすると、例の検査が失敗として報告される。", statements := [``Flowtract.examples_not_stored_reported] }],
    scope := ["証明の証拠と例についての照合に限る。前提のデータ検査の記録は REQ-10、再利用の条件は REQ-15 で扱う。"],
    limits := ["束縛された証明そのものの正しさ（証明検査器が確認する）。", "保存されている要件と例が、利用者の意図したものであること。", "例が一致しないときに証明ゲートが不合格になること（例の検査結果は、ゲートとは別に報告される）。", "だれが承認したか、承認が有効かどうか（Flowtract は扱わない）。"],
    trust := ["識別子（ダイジェスト）が内容を一意に表すこと（SHA-256 の衝突耐性）。", "例の保管場所が、要件の版ごとに保存された例を正しく返すこと。"],
    theorems := [``Flowtract.Review.canonicalOf_inj, ``Flowtract.Catalog.page_of_artifact] },
  { id := "REQ-05",
    title := "コマンドラインの入力は、整ったものだけを与えられたとおりに受け付け、曖昧な入力を推測で補わない",
    status := .partly,
    category := "入力と対応範囲",
    shape := .several,
    issues := ["マニフェスト flowtract.toml の読み取りは形式化していない。", "「フレームワーク、プロジェクト、対象テーブル、仕様を指定できる」ことは、操作とオプションの定義にあるだけで、命題としては述べていない。", "必須のオプションの欠落と、受け付けない値の拒否は、parse_ok_iff の「整った入力」の定義に含まれており、個別の命題にはなっていない。", "resolveTarget_unique の docstring は「曖昧な名前はすべての候補とともに報告する」と書くが、命題が述べるのは、受け付けるのは候補がちょうど 1 つのときに限るということだけである。", "describe_complete（コマンドラインの自己記述）は、要件文には無い事柄についての定理である（外部 AI 向けの作業インターフェースに関係する）。", "「要件の新規作成では対象だけでよい」は、この要件の命題ではなく、REQ-01 の命題（formalize_package）が述べている。"],
    purpose := "入力が曖昧なときにツールが推測で補うと、利用者が意図したものとは別の対象を検証して、合格と報告するおそれがある。そこで、コマンドラインの入力は、整っているものだけを与えられたとおりに受け付け、未知・重複・欠落・曖昧な入力は拒否する。",
    subject := "コマンドラインの操作とオプションの解釈、および検証対象の名前の解決。",
    guarantees := [
      { title := "受け付けるのは整った入力だけで、受け付けた内容は与えられたとおりである", about := "操作の語が操作の名前であり、どのオプションの名前もオプションの名前であり、呼び出しが整っている（その操作のオプションだけ、重複なし、必須のものがそろい、値が受け付けられる）とき、かつそのときに限り、受け付ける。", statements := [``Flowtract.Cli.parse_ok_iff] },
      { title := "未知の操作と未知のオプションは拒否する", about := "未知のオプションは、どの位置にあっても拒否する。", statements := [``Flowtract.Cli.unknown_operation_rejected, ``Flowtract.Cli.unknown_option_rejected] },
      { title := "受け付けた呼び出しでは、1 つのオプションの値は 1 つである", about := "同じオプションが 2 回あるときに、後のものを採るという扱いをしない。", statements := [``Flowtract.Cli.value_unique] },
      { title := "検証対象の名前は、ちょうど 1 つのノードを指すときだけ受け付ける", about := "候補が無い名前と、候補が複数ある名前は受け付けない。優先順位で 1 つを選ぶことをしない。", statements := [``Flowtract.Cli.resolveTarget_unique] }],
    scope := ["コマンドラインの操作の語とオプションの列の解釈、依存グラフの中での対象の名前の解決に限る。", "操作は describe、instruct、check、verify、release、docs、run-checks の 7 つである。"],
    limits := ["マニフェスト flowtract.toml の内容の検査。", "指定されたパスやファイルが実在し、読めること。", "利用者が指定した対象が、意図したテーブルであること。"],
    trust := ["シェルと OS が渡す引数を、操作の語とオプションの列に分ける処理。", "依存グラフが、コンパイル済みの成果物を正しく表していること（REQ-06）。"],
    theorems := [``Flowtract.Cli.describe_complete, ``Flowtract.Obligations.parse_refines, ``Flowtract.Examples.Interface.verify_accepted, ``Flowtract.Examples.Interface.defects_rejected] },
  { id := "REQ-06",
    title := "検証対象の SQL と依存関係を、公式 CLI のコンパイル済み成果物から、欠落や不一致を補修せずに取り込む",
    status := .complete,
    category := "入力と対応範囲",
    shape := .several,
    issues := ["実行設定は、設定の識別子から読んだ内容が対応する意味論の版と原子的な書き込みを示すこと、としてだけ扱う。実行設定のそれ以外の内容を述べる命題は無い。", "公式の成果物から抽出結果（Extraction）を作る処理は形式化していない。形式仕様が述べるのは、抽出結果を受け取ったあとの検査である。", "要件文の「検出」は、形式仕様では「受け付けない・通さない」として述べている。何が未解決・不一致だったかを報告することは、この要件の命題では述べていない。", "docstring の無い命題がある（checkClosure_unique_names、versionOk_iff）。レビュー指摘の番号から始まる docstring がある（checkClosure_acyclic、checkClosure_refs、gate_version_sound）。", "ゲートについての命題のうち rejected_artifact_blocks_gate 以外は、判定関数がゲートの条件（GateSound）を満たすことを仮定に持つ。"],
    purpose := "最終テーブルの内容は、それが依存するすべてのテーブルと SQL で決まる。依存の一部が欠けていたり、別の版のものだったりすると、証明は実際のパイプラインとは別のものについての証明になる。そこで、フレームワークの公式 CLI が出力したコンパイル済みの成果物から依存を取り込み、欠落・未解決・不一致があれば補修せずに拒否する。",
    subject := "コンパイル済みの成果物から抽出した内容、それを共通の依存グラフにする正規化、最終テーブルからの依存閉包の検査、ゲートでの照合。",
    guarantees := [
      { title := "抽出した内容は、整合しているときだけ受け付け、補修しない", about := "受け付けるのは整合している場合に限り、そのときのグラフは抽出した内容そのものから作ったグラフである（同値）。", statements := [``Flowtract.Adapter.normalize_ok_iff] },
      { title := "コンパイル済み SQL の無いノードと、行き先の無い依存は拒否する", about := "宣言された依存が、ノードでもソースでもないときは受け付けない。", statements := [``Flowtract.Adapter.missing_sql_rejected, ``Flowtract.Adapter.dangling_dependency_rejected] },
      { title := "依存閉包の検査に通ったなら、推移的な依存に漏れ・循環・曖昧さが無い", about := "最終テーブルから到達できるノードは、すべて閉包かソースに含まれ、循環の上に無い。閉包の各ノードの SQL の参照はちょうど 1 つの対象に解決され、宣言された依存に含まれる（自己参照は増分更新の状態としてだけ許す）。ノードの名前は重複しない。", statements := [``Flowtract.Dependency.checkClosure_closed, ``Flowtract.Dependency.checkClosure_acyclic, ``Flowtract.Dependency.checkClosure_refs, ``Flowtract.Dependency.checkClosure_unique_names] },
      { title := "ゲートを通過したなら、現行の版のグラフが読まれ、閉包が検査され、識別子に結びついている", about := "あわせて、実行設定が対応する意味論の版と原子的な書き込みを示し、閉包のどのノードも対応している種類である。", statements := [``Flowtract.gate_version_sound] },
      { title := "グラフを読めない成果物、閉包の識別子が合わない依頼、欠落または拒否された成果物は、ゲートを通らない", about := "", statements := [``Flowtract.missing_graph_rejected, ``Flowtract.closure_mismatch_rejected, ``Flowtract.Adapter.rejected_artifact_blocks_gate] }],
    scope := ["フレームワークの公式 CLI が出力したコンパイル済みの成果物から抽出した内容を入力とする。Flowtract はプロジェクトのソースを読まず、コンパイラを実行しない。", "抽出のあとの処理（正規化、閉包の検査、ゲートでの照合）に限る。"],
    limits := ["アダプタが成果物を忠実に抽出すること（抽出結果が成果物の内容と一致すること）。", "コンパイル済みの成果物が、フレームワークが実際に実行する内容と一致すること。", "SQL の中の参照を見つける処理が、すべての参照を見つけること。", "実行設定の内容が、実際の実行環境の設定と一致すること。"],
    trust := ["フレームワーク（Dataform・dbt）の公式 CLI と、その成果物の形式。", "フレームワークごとのアダプタによる抽出（成果物の形式に照らしたレビューと適合テストで確かめる）。", "コンパイル済み SQL の構文解析と名前解決。", "識別子（ダイジェスト）が内容を一意に表すこと。"],
    theorems := [``Flowtract.versionOk_iff, ``Flowtract.Adapter.normalize_nodes, ``Flowtract.Examples.Interface.extraction_accepted] },
  { id := "REQ-07",
    title := "SQL を証明の対象である中間表現に変換しても、SQL の意味と型が変わらない",
    status := .complete,
    category := "SQL の意味論",
    shape := .several,
    issues := ["一部の命題は節の暗黙の変数（env、g、r、s）に依っており、文だけでは何についての主張か読み取りにくい。"],
    purpose := "証明の対象は、SQL そのものではなく、SQL を変換した中間表現である。変換が意味を変えていれば、証明は実際のパイプラインについて何も保証しない。そこで、変換が SQL の形式意味論を保存することを証明し、対応していない構文は変換せずに拒否する。",
    subject := "SQL の式・クエリ・パイプライン（DAG）から中間表現への変換、および式の型検査。",
    guarantees := [
      { title := "変換は意味を保存する", about := "変換に成功したクエリとパイプラインは、どの入力に対しても、変換の前後で許される結果が同じである。", statements := [``Flowtract.Sql.lowerQ_sound, ``Flowtract.Pipeline.dagLowering_sound] },
      { title := "対応していない呼び出しは変換されない", about := "近似や推測で置き換えず、変換を失敗させる。", statements := [``Flowtract.Sql.lowerE_supported] },
      { title := "型検査は健全で、変換は型を保つ", about := "", statements := [``Flowtract.Sql.Expr.type_sound, ``Flowtract.Sql.lowerE_typeOf] },
      { title := "ゲートが扱う意味論は、変換された依存閉包の意味論である", about := "", statements := [``Flowtract.gate_semantics_lowered] }],
    scope := ["形式化済みの構文と、関数レジストリに登録された関数・シグネチャに限る。", "順序に依存するクエリ（ORDER BY・LIMIT）と増分更新は、未対応として拒否する。"],
    limits := ["SQL の形式意味論が、GoogleSQL の実際の仕様を正しく記述していること。", "BigQuery の実際の実行が、形式意味論のとおりであること。"],
    trust := ["BigQuery のエンジンが形式意味論に適合すること（TrustBoundary.EngineConformance）。", "コンパイル済み SQL の構文解析と名前解決。"],
    theorems := [``Flowtract.Sql.lowerE_iff, ``Flowtract.Sql.Expr.type_progress, ``Flowtract.Sql.Expr.exact_sem, ``Flowtract.Sql.lowerQ_fails, ``Flowtract.Sql.Examples.badLower_unsound, ``Flowtract.Pipeline.stepExact_schema, ``Flowtract.Sql.Registry.apply_typed, ``Flowtract.Sql.Registry.apply_total, ``Flowtract.Sql.core_consistent, ``Flowtract.Sql.core_includesCore, ``Flowtract.Sql.conn_sem, ``Flowtract.Sql.Registry.apply_eager, ``Flowtract.Sql.Registry.apply_form, ``Flowtract.Sql.SigSpec.exactFn_spec, ``Flowtract.Sql.lowerCore_fails, ``Flowtract.Sql.exact_sem, ``Flowtract.Sql.success_of_rowFun, ``Flowtract.Sql.safe_no_caught_error, ``Flowtract.Sql.safe_uncaught_remains, ``Flowtract.Sql.safe_success, ``Flowtract.Sql.safe_arg_error, ``Flowtract.Sql.safe_abs_min] },
  { id := "REQ-08",
    title := "証明する目標は要件から機械的に生成し、その目標が成り立つときだけ証明済みと判定する",
    status := .partly,
    category := "証明と判定",
    shape := .unclear,
    issues := ["「証明を生成する」「カーネルで再確認する」という動作そのものは命題になっていない。あるのは、PROVED という判定が何を意味するかについての命題である。", "カーネルによる再確認は、検査器の結果（真偽）として現れるだけである。その結果が正しいことは、proved_semantics の仮定（検査器の健全性）であり、証明されていない。", "「すべての許容入力に対して」という内容は、生成される証明目標の意味（denote）の定義に含まれており、この要件に挙がる命題の文からは直接読み取れない。", "docstring がレビュー指摘の番号から始まる（proved_semantics、proved_goal_generated、substitution_error）。"],
    purpose := "テストは、試した入力についてしか何も言えない。前提を満たすすべての入力について要件が成り立つことを確かめるには、証明が要る。ただし、証明する人や AI が、証明しやすい別の命題にすり替えられるなら、合格は意味を持たない。そこで、何を証明するかは Flowtract が要件から生成し、PROVED はその目標が成り立つことだけを意味するものとする。",
    subject := "必須の命題ごとに生成する証明目標と、証拠に対する PROVED の判定。",
    guarantees := [
      { title := "PROVED と判定されたなら、生成された証明目標が成り立ち、明示された前提は充足可能である", about := "検査器が健全であるという仮定のもとで成り立つ。目標は、その命題に明示された前提のもとで生成されたものである。", statements := [``Flowtract.proved_semantics] },
      { title := "証明する目標は生成されたものであり、証明する側は選べない", about := "PROVED なら、証拠が宣言する目標は、明示された前提の一部を使って生成された目標と一致する。宣言した目標が生成された目標と少しでも違う証明は ERROR になる。", statements := [``Flowtract.proved_goal_generated, ``Flowtract.substitution_error] }],
    scope := ["証明の証拠に対する判定の意味に限る。証明の探索と生成は外部（人と外部 AI）の作業である。", "対象は、形式意味論を持つ依存閉包についての証明目標である。"],
    limits := ["証明が見つかること（見つからなければ UNKNOWN になる）。", "要件の命題が、業務上の意図を正しく表していること。", "形式意味論が、BigQuery の実際の実行と一致すること。", "前提が、実際のデータで成り立つこと（REQ-10 で検査する）。"],
    trust := ["Lean のカーネルと、独立した証明検査器（検査器の健全性は仮定である）。", "公理の監査（許可された公理だけに依ることの確認）。", "充足可能性の証人の検査。"],
    theorems := [``Flowtract.denote_weaken, ``Flowtract.observeWith_proved, ``Flowtract.genGoal_inj, ``Flowtract.Examples.EndToEnd.pipeline_correct, ``Flowtract.Examples.EndToEnd.c_sound, ``Flowtract.Examples.EndToEnd.real_run_correct] },
  { id := "REQ-09",
    title := "仕様に明示されていない前提を使った証明を、証明済みと判定しない",
    status := .complete,
    category := "証明と判定",
    shape := .direct,
    issues := ["unstated_assumption_not_proved は判定の分類（classify）についての命題で、「明示された前提だけを使ったか」を真偽の値として受け取る。その値が実際の前提の集合から計算されることは、定義（observeWith、withinStated）によっており、この要件の命題としては述べていない。", "type_mismatch_rejected（命題の定義が対象テーブルの列と合わなければ拒否する）は、前提の明示とは別の事柄についての定理である。", "classify_conditional_iff に docstring が無い。"],
    purpose := "証明は「前提が成り立つなら」という条件つきの結論である。仕様に書かれていない前提を証明が勝手に使い、それでも無条件の合格と表示されると、利用者は、知らない条件に依存した結果を信頼することになる。そこで、仕様が明示していない前提を使った証明は、PROVED にしない。",
    subject := "証明が使った前提と、仕様が明示した前提との関係による判定。",
    guarantees := [
      { title := "仕様が明示していない前提を使った証明は、PROVED にならない", about := "ほかの検査の結果（命題の一致、カーネルと監査、充足可能性）がどうであっても、PROVED にはならない。", statements := [``Flowtract.unstated_assumption_not_proved] }],
    scope := ["証明の証拠に対する判定に限る。"],
    limits := ["明示された前提が、業務上妥当であること。", "明示された前提が、実際のデータで成り立つこと（REQ-10 で検査する）。", "明示されていない前提を使った証明が、利用者に分かる形で報告されること（この要件の命題は判定だけを述べる）。"],
    trust := ["証明が使った前提の集合を、証拠から正しく取り出すこと。", "前提の識別子（ダイジェスト）が、前提の定義を一意に表すこと。"],
    theorems := [``Flowtract.classify_conditional_iff, ``Flowtract.type_mismatch_rejected, ``Flowtract.Examples.EndToEnd.assumption_needed] },
  { id := "REQ-10",
    title := "証明が依る前提が実際のデータで成り立つことを、前提と同じ意味の検査クエリで確かめられる",
    status := .partly,
    category := "前提のデータ検査",
    shape := .several,
    issues := ["検査できる前提の形は、現時点では列の NOT NULL だけである。"],
    purpose := "証明は「前提が成り立つなら」という条件つきの保証である。前提が実際のデータで成り立つかどうかは、証明からは分からない。そこで、前提を検査クエリに変換して実データで確かめ、その検査クエリが前提と同じ意味であることを証明する。",
    subject := "明示された前提から生成する検査クエリ、検査の記録、リリース判定。",
    guarantees := [
      { title := "検査クエリは、前提と同じ意味である", about := "検査が合格なら前提は成り立ち、前提が成り立つなら検査は合格する。", statements := [``Flowtract.Assumption.check_sound, ``Flowtract.Assumption.check_complete] },
      { title := "リリース判定を通過したなら、すべての前提がその snapshot で確認されている", about := "実行文脈に依存する前提は、同じ文脈で確認されている。", statements := [``Flowtract.releaseGate_semantic_sound] },
      { title := "検査の記録が無い・不合格・snapshot が不完全な場合は、リリース判定を通さない", about := "", statements := [``Flowtract.preservation_assumption_unchecked_rejected, ``Flowtract.conflicting_check_rejected, ``Flowtract.incomplete_snapshot_rejected] },
      { title := "通過後は、事後条件が snapshot 上のすべての成功出力で成り立つ", about := "証明と前提の検査をつないだ、連鎖の終点である。", statements := [``Flowtract.CheckSql.release_post_on_snapshot] }],
    scope := ["検査できる前提の形は、現時点では列の NOT NULL だけである。"],
    limits := ["検査した snapshot が、本番の入力を代表していること。", "検査のあとでデータが変わっていないこと（同一の入力であることは snapshot の識別子で確認する）。", "前提そのものが業務上妥当であること。"],
    trust := ["BigQuery が検査クエリを形式意味論のとおりに実行すること。", "snapshot の識別子が、検査したデータを一意に表すこと。"],
    theorems := [``Flowtract.Assumption.checks_establish, ``Flowtract.snapshotOk_iff, ``Flowtract.CheckSql.dataPass, ``Flowtract.CheckSql.dataFail, ``Flowtract.CheckSql.checkers_data_sound, ``Flowtract.Assumption.check_result_empty] },
  { id := "REQ-11",
    title := "要件が成り立たないとき、検査器が確認した反例だけを、形式モデル上の反例として示す",
    status := .partly,
    category := "証明と判定",
    shape := .several,
    issues := ["反例の探索は形式化していない。あるのは、検証済みの反例の意味と表示についての命題である。", "docstring の無い命題が 4 件ある（partialCorrect_iff_no_postViolation、totalSuccess_iff_no_successViolation、classify_refuted_iff、conflict_implies_unsound）。", "反例の抽象的な定義（許容入力で事後条件に反する成功結果がある）と、表示される反例（生成された目標が形式意味論で偽である）をつなぐ命題は、この要件には挙がっていない。", "表示する反例の中身（具体的な入力と結果）が何であるかを述べる命題は無い。命題が述べるのは、検査器が確認したことと、目標が偽であることである。", "refutation_sound は、検査器が健全であることを仮定に持つ。"],
    purpose := "要件が成り立たないときに「証明できなかった」としか分からなければ、直すべきものが SQL なのか、要件なのか、前提なのかが分からない。一方、確かめていない反例を示すと、正しい実装を誤りと報告することになる。そこで、反例として示すのは検査器が確認したものだけとし、それが形式モデル上の反例であることを明示する。",
    subject := "証拠として出された反例の検証、REFUTED の判定、反例の表示。",
    guarantees := [
      { title := "反例が無いことと、要件が成り立つことは同じである", about := "事後条件の反例は、前提を満たす入力に対する成功結果で事後条件に反するもの。正常終了の反例は、前提を満たす入力で、失敗しうる、終わらないことがある、または成功結果が無いもの。", statements := [``Flowtract.partialCorrect_iff_no_postViolation, ``Flowtract.totalSuccess_iff_no_successViolation] },
      { title := "REFUTED と判定するのは、反例が検証に通ったときだけである", about := "検証に通らなかった反例、探索の失敗、時間切れは REFUTED にならない（同値）。", statements := [``Flowtract.classify_refuted_iff] },
      { title := "表示する反例は、検査器が確認したものであり、形式意味論のもとで目標が偽である", about := "検査器が健全であるという仮定のもとで、表示される命題・前提・対象・依存閉包は検証した版のものであり、その依存閉包は形式意味論を持ち、明示された前提のもとで生成された目標は成り立たない。", statements := [``Flowtract.Review.refutation_sound] },
      { title := "検証に通った反例は、漏れなく表示される", about := "必須の命題について REFUTED と判定された証拠があれば、その命題の反例が表示される。", statements := [``Flowtract.Review.refutation_complete] },
      { title := "反例は形式モデル上のものとして表示し、最小であるとも、実環境で再現できるとも表示しない", about := "", statements := [``Flowtract.Review.refutation_formal_only, ``Flowtract.Review.refutation_not_minimal] }],
    scope := ["証拠として出された反例の検証と表示に限る。反例を探すのは外部の作業である。", "形式意味論を持つ依存閉包についての反例に限る。"],
    limits := ["反例が存在するときに、それが見つかること。", "反例が、実際のデータや実環境で起こること。", "反例が最小であること、原因を示していること。", "反例が無いと報告されていないことが、要件が成り立つことを意味すること（探索の失敗は UNKNOWN である）。"],
    trust := ["反例の検査器（確認された反例のもとで目標が偽であること。健全性は仮定である）。", "形式意味論が BigQuery の実際の実行と一致すること。"],
    theorems := [``Flowtract.conflict_implies_unsound, ``Flowtract.Review.requirementVerdict_refuted, ``Flowtract.conflicting_evidence_rejected] },
  { id := "REQ-12",
    title := "検証の結果を、証明済み・条件つき・前提不正・反証・不明・対象外・エラーに区別して判定する",
    status := .complete,
    category := "証明と判定",
    shape := .unclear,
    issues := ["判定が互いに区別されること（どの判定がどの場合にだけ出るか）を、判定の全体について述べた命題は挙がっていない。挙がっているのは個別の場合についての定理だけである。PROVED・CONDITIONAL・REFUTED の必要十分条件の定理は形式仕様にあるが、この要件には挙がっていない。UNSUPPORTED についての定理は挙がっていない。", "要件文は 6 つの判定を挙げるが、形式仕様の判定は 7 つである（INVALID_ASSUMPTIONS: 前提が矛盾している）。要件文と形式仕様が合っていない。", "docstring が番号だけの命題がある（search_failure_unknown、mismatch_or_audit_failure_error）。", "判定は「検査器が確かめたこと」（Observation）から決まる。その内容が証拠から正しく計算されることは、この要件の命題では述べていない。"],
    purpose := "「証明できた」「条件つきで証明できた」「反例がある」「分からない」「対応していない」「道具が失敗した」は、利用者が次にすべきことがそれぞれ違う。これらを取り違えると、分からないものを合格として扱ったり、道具の失敗を要件違反として扱ったりする。そこで、判定を別々の値として区別し、それぞれが出る場合を定める。",
    subject := "検査器が 1 つの証拠について確かめたことから、判定を決める規則。",
    guarantees := [
      { title := "前提が矛盾している証明は、PROVED ではなく INVALID_ASSUMPTIONS と判定する", about := "命題が一致し、カーネルと監査に通った証明について、明示された前提の集合か、証明が使った前提の集合が矛盾していると示されたとき。", statements := [``Flowtract.contradiction_invalid] },
      { title := "明示された前提が充足可能と確認されていなければ、PROVED にも CONDITIONAL にもしない", about := "証明が使った前提の集合が充足可能と確認されていても同じである。", statements := [``Flowtract.stated_unwitnessed_not_accepted] },
      { title := "時間切れと探索の打ち切りは UNKNOWN と判定する", about := "探索の失敗を、反例があることとして扱わない。", statements := [``Flowtract.search_failure_unknown] },
      { title := "命題が一致しない証明、カーネルの再確認か監査に通らない証明は ERROR と判定する", about := "", statements := [``Flowtract.mismatch_or_audit_failure_error] }],
    scope := ["1 つの証拠に対する判定の規則に限る。命題ごと・依頼ごとの結果の集約は、ゲートと報告（REQ-16・REQ-17）の側にある。"],
    limits := ["検査器が確かめた内容そのものの正しさ。", "判定が、利用者に取り違えなく表示されること（報告は REQ-16 の側にある）。", "UNKNOWN の原因（時間切れ、探索の打ち切り、充足可能性の未確認）の区別。"],
    trust := ["証明検査器、公理の監査、反例の検査器、充足可能性の検査器の結果。"],
    theorems := [] },
  { id := "REQ-13",
    title := "不完全な証明と、許可されていない公理に依る証明を、証明済みと判定しない",
    status := .complete,
    category := "証明と判定",
    shape := .unclear,
    issues := ["定理は 1 件だけである。その定理が述べるのは「監査に通らなかったという結果を受け取ったら ERROR と判定する」ことであり、監査が何を調べるか（不完全な証明、未許可の公理）は形式化していない。", "カーネルの再確認と監査の結果は、1 つの真偽の値にまとめて扱っており、どちらが失敗したかは判定の上で区別しない。", "許可する公理の一覧は、形式仕様の命題には現れない。", "この定理の docstring は番号（REQ-29 / Q-01）だけで、この要件を挙げていない。", "形式化状況は「形式化済み」だが、要件の中心（不完全な証明と未許可の公理を見つけること）は外部の検査に依っている。"],
    purpose := "Lean では、証明を途中で省略したり、勝手な公理を足したりしても、見かけの上では定理が通る。そのような証明を受け付けると、何も証明されていないのに PROVED になる。そこで、証明を独立に検査し、不完全な証明と、許可されていない公理に依る証明を拒否する。",
    subject := "証明の証拠に対する、カーネルの再確認と公理の監査の結果の扱い。",
    guarantees := [
      { title := "カーネルの再確認か監査に通らなかった証明は、ERROR と判定する", about := "ほかの条件（前提の範囲、充足可能性）がどうであっても ERROR になる。同じ命題は、命題が一致しない証明が ERROR になることもあわせて述べている。", statements := [``Flowtract.mismatch_or_audit_failure_error] }],
    scope := ["監査の結果を受け取ったあとの判定に限る。"],
    limits := ["監査が、不完全な証明と未許可の公理を実際に見つけること。", "許可された公理の一覧が妥当であること。", "証明検査器そのものに誤りが無いこと。"],
    trust := ["Lean のカーネルと、独立した証明検査器。", "公理の依存を調べる監査の処理と、許可する公理の一覧。"],
    theorems := [] },
  { id := "REQ-14",
    title := "検証結果を、それを得た要件の版・実装・ツールの版に結びつけ、今回の実行と結びつきが違う証拠では合格させない",
    status := .partly,
    category := "証跡と再利用",
    shape := .several,
    issues := ["型・設定との結びつきは、実装の識別子（証明目標に含まれる版の識別）に含まれるという形で扱っており、個別の命題にはなっていない。", "前提のデータ検査の記録（前提・snapshot・実行文脈との結びつき）についての命題は、この要件には挙がっていない（REQ-10 の側にある）。", "保存証明（差分・等価性）の証拠の束縛、基準の版の証拠の束縛、束縛の書き換えでは合格を作れないことを述べる定理（stale_preservation_rejected、foreign_baseline_evidence_rejected、rebinding_cannot_forge など）は、補助定理として挙げているだけで、条件にはしていない。", "別の版の実装についての拒否（stale_rejected）は、「ある必須命題があり、提示された証拠のすべてが別の版の実装を宣言している」場合だけを述べる。ツールの版・要件の版についての拒否（証拠が 1 つでも違えば拒否）と形がそろっていない。", "再利用についての 4 つの定理は REQ-15 と共有しており、この要件の直接の命題ではない。"],
    purpose := "証明の結果は、どの SQL・どの依存関係・どの要件の版・どのツールで得たものかが分からなければ、使えない。対象が変わったあとの古い証拠や、別の対象についての証拠がそのまま合格に使われると、誤った合格になる。そこで、証拠と報告を、要件の版・実装の識別・ツールの版に結びつけ、結びつきが今回の実行と違う証拠を持つ依頼を合格させない。",
    subject := "証明の証拠が宣言する証明目標と束縛（ツールの版・要件の版）、および検証報告に書かれる識別情報。",
    guarantees := [
      { title := "合格した依頼では、どの必須命題にも、今回の実行の束縛を持ち、今回生成される証明目標を宣言する証拠がある", about := "健全なゲートが合格としたとき、その証拠が使う前提は、命題に明示された前提に含まれる。証明目標と束縛は、証明を作る側が選べない。", statements := [``Flowtract.proved_evidence_bound] },
      { title := "別のツールの版、または別の要件の版で作られた証拠を 1 つでも持つ依頼は、合格しない", about := "黙って無視するのではなく、依頼全体を合格させない。健全なゲートすべてについて述べる。", statements := [``Flowtract.stale_tools_rejected, ``Flowtract.stale_reqRevision_rejected] },
      { title := "証拠がすべて別の版の実装についてのものであれば、合格しない", about := "必須命題があり、提示された証拠のどれもが今回の実装の版と違う版を宣言しているとき、健全なゲートは合格としない。", statements := [``Flowtract.stale_rejected] },
      { title := "報告は、何についての報告かを特定する", about := "対象、要件の版、実装の識別（リビジョン、コンパイル済み成果物、依存閉包、設定、意味論の版、ツールの版）、snapshot、実行文脈が、依頼のものと一致する。", statements := [``Flowtract.Bundle.report_identifies] },
      { title := "証明ゲートが合格の報告では、使われた証拠はすべて、報告に書かれた要件の版とツールの版で作られている", about := "", statements := [``Flowtract.Bundle.passing_report_bound] }],
    scope := ["証明の証拠（現在の版についてのもの）と検証報告に限る。", "結びつきは識別子（ダイジェスト）と版の記録の一致として扱う。SQL・依存関係・設定・意味論の版は、証明目標に含まれる実装の版の識別にまとめられている。", "要件の版は識別子としてだけ扱う。要件がどこに置かれているか、識別子がどのように作られるかには依らない。"],
    limits := ["証拠に記録された束縛が、実際にそのツール・その要件の版で作られたことを示すものではない。束縛は記録の一致を見るだけで、証明が有効かどうかは検査器の再実行で決まる。", "識別子が指す内容（SQL、要件、成果物）そのものの正しさ。", "報告や証拠の保管・改ざん防止・履歴の管理。"],
    trust := ["識別子（ダイジェスト）が内容を一意に表すこと（SHA-256 の衝突耐性）。", "ツールの版の記録が、実際に使われたツールを正しく表していること。", "要件の版の識別子の計算（ファイルの読み取りを含む。証明の外にある）。", "コンパイル済み成果物から依存閉包と設定を読み取る処理（フレームワークの CLI とアダプター）。"],
    theorems := [``Flowtract.reusable_sound, ``Flowtract.closure_change_blocks_reuse, ``Flowtract.semantics_change_blocks_reuse, ``Flowtract.Bundle.select_sound, ``Flowtract.bindingsOk_iff, ``Flowtract.verdict_ignores_binding, ``Flowtract.presVerdict_ignores_binding, ``Flowtract.rebinding_cannot_forge, ``Flowtract.stale_preservation_rejected, ``Flowtract.baseline_binding_of_baseline_revision, ``Flowtract.foreign_baseline_evidence_rejected, ``Flowtract.Examples.baseline_evidence_usable, ``Flowtract.attempt_reported] },
  { id := "REQ-15",
    title := "命題・証明目標・束縛がすべて今回の実行と一致する場合に限り、既存の証明を再利用できる",
    status := .partly,
    category := "証跡と再利用",
    shape := .several,
    issues := ["保存の証明の証拠（PreservationEvidence）と基準の版の証拠の再利用の基準は、形式仕様に無い。再利用の基準（reusable）は、命題ごとの証明の証拠だけを対象にしている。", "前提の同一性は、証明目標が前提を含むことによっており、個別の命題にはなっていない。", "「影響を確認できない証明は再利用しない」は、再利用の基準が一致の判定だけであること（reusable_sound）によっている。影響の有無を調べて再利用を広げる仕組みは形式仕様に無く、それを直接述べる命題も無い。", "Bundle の定理（other_…_not_selected）は英語の docstring である。"],
    purpose := "証明には時間がかかるので、変わっていない部分の証明は再利用したい。差分検証では特にそうである。しかし、対象が少しでも変わった証明を再利用すると、誤った合格になる。上流のテーブルの SQL、意味論の版、ツールの版、要件の版が変わっているのに古い証拠を使う場合も同じである。そこで、再利用するのは、命題・証明目標・束縛のすべてが今回の実行と一致する証拠だけとする。",
    subject := "保管されている証明の証拠と、今回の実行が生成する証明目標（最終テーブルまでの依存閉包の識別子を含む）および束縛との照合。",
    guarantees := [
      { title := "再利用するのは、命題・証明目標・束縛がすべて一致する証拠だけである", about := "証明目標は、実装の版の識別子（推移的な依存を含む依存閉包）、命題の文、前提を含む。束縛は要件の版とツールの版である。保管場所から選ばれる証拠も同じ条件を満たす。再利用してよいかどうかは一致の判定だけで決まる。変更の影響を受けないはずだという推定では再利用しない。影響を確認できない証明は再利用しない。", statements := [``Flowtract.reusable_sound, ``Flowtract.Bundle.select_sound] },
      { title := "何か 1 つでも違えば、再利用しない", about := "依存閉包、意味論の版、ツールの版、要件の版のそれぞれについて述べる。依存閉包の違いは、最終テーブルまでのどのノードの変更も含む。", statements := [``Flowtract.closure_change_blocks_reuse, ``Flowtract.semantics_change_blocks_reuse, ``Flowtract.tool_change_blocks_reuse, ``Flowtract.reqRevision_change_blocks_reuse] },
      { title := "一致する証拠は、漏れなく選ばれる", about := "", statements := [``Flowtract.Bundle.select_complete] }],
    scope := ["命題ごとの証明の証拠の再利用に限る。前提のデータ検査の結果は、snapshot ごとに確認する（REQ-10）。", "全要件・差分・等価性のどの検証方式でも、再利用の基準は同じである。差分検証に固有の基準は無い。"],
    limits := ["再利用する証明そのものの正しさ（ゲートは与えられた証拠を毎回検査器で確認する）。", "保存の証明の証拠の再利用。", "変更の影響を受けない命題を見つけて、証明の探索を省くこと（どれを再利用できるかは一致の判定だけで決まる）。"],
    trust := ["識別子（ダイジェスト）が内容を一意に表すこと（SHA-256 の衝突耐性）。", "依存閉包の識別子が、公式のコンパイル済み成果物から正しく計算されていること。"],
    theorems := [``Flowtract.Bundle.select_append, ``Flowtract.Bundle.other_closure_not_selected, ``Flowtract.Bundle.other_version_not_selected, ``Flowtract.Bundle.other_revision_not_selected, ``Flowtract.Bundle.other_tools_not_selected, ``Flowtract.Bundle.select_bindings] },
  { id := "REQ-16",
    title := "何が証明され、何が証明されておらず、どの前提に依り、どの検査が残るかを、ゲートの判定と食い違わない報告で把握できる",
    status := .partly,
    category := "報告と CI 判定",
    shape := .several,
    issues := ["機械可読形式（JSON）への出力そのものは形式化していない。あるのは報告の内容（構造体）についての命題である。exit_format_independent は定義から直ちに成り立つ弱い命題で、出力形式ごとの内容が同じであることは述べていない。", "具体例についての定理（Examples）が、要件の定理と同じ並びに挙がっている。ここでは補助定理に分けた。", "「限界」の報告のうち、正常終了が示されていない事後条件の一覧（notGuaranteed）、対応状況の表（mkReport_support）、既存要件の引き継ぎ（mkReport_inheritance）についての定理は、この要件には挙がっていない。", "未確認の前提の一覧（Report.openAssumptions）は定義だけで、それについての命題は無い（前提ごとの行が漏れないことは mkReport_assumptions が述べる）。", "「形式証明で代替できない検査」の報告は、省略を提案されたテストのうち省略できないものの一覧としてだけ述べている。提案されていない検査については何も述べていない。", "結論「証拠なし」「矛盾」は片方向（そう報告されたなら…）だけを述べ、結論「証明されていない」（notProved）を特徴づける命題は無い。前提の検査状況「確認できない」「検査なし」についての命題も無い。", "docstring の無い命題がある（mkReport_proofGate、mkReport_releaseGate、conclusion_unsupported_iff、Examples の proved_but_not_released と not_attempted）。"],
    purpose := "ゲートの合否だけでは、何が証明され、何が証明されておらず、どの前提に依っていて、どの検査が残っているのかが分からない。報告がゲートの判定と食い違ったり、証明の結果とデータ検査の結果が混ざったりすると、読み手は結果を取り違える。そこで、命題ごとの結果・根拠・前提・残る検査を、ゲートの判定と同じ内容で、項目を分けて報告する。",
    subject := "証明ゲートまたはリリース判定についての検証報告（mkReport）の内容。",
    guarantees := [
      { title := "報告の判定は、ゲートの判定そのものである", about := "報告に並ぶ条件から読み取った合否は、選んだゲート（証明ゲートまたはリリース判定）の合否と等しい。証明ゲートの判定とリリース判定は、報告の別々の項目であり、それぞれのゲートの判定と等しい。", statements := [``Flowtract.mkReport_decision, ``Flowtract.mkReport_proofGate, ``Flowtract.mkReport_releaseGate] },
      { title := "失敗した条件が 1 つも無いのは、証明ゲートが合格のときだけである", about := "証明ゲートが合格の報告では、失敗した条件が無く、依存閉包は対応範囲内で、必須命題の行はすべて「証明済み」である。", statements := [``Flowtract.mkReport_failed_nil, ``Flowtract.mkReport_pass] },
      { title := "必須命題のそれぞれに、ちょうど 1 行がある", about := "行は必須命題と同じ順に並び、どの必須命題の行も報告に含まれる。", statements := [``Flowtract.mkReport_obligations] },
      { title := "命題ごとの結論は、決まった条件のときにだけ付く", about := "「証明済み」は、依存閉包が対応範囲内で、受け入れられた証明があり、反例も前提の矛盾も無いとき、かつそのときに限る。「未対応」は、依存閉包が対応範囲外のとき、かつそのときに限る。「証拠なし」と報告されたなら証拠は 1 つも提示されておらず、「矛盾」と報告されたなら、受け入れられた証明と、反例または前提の矛盾の両方がある。", statements := [``Flowtract.conclusion_proved_iff, ``Flowtract.conclusion_unsupported_iff, ``Flowtract.conclusion_noEvidence, ``Flowtract.conclusion_conflicting] },
      { title := "「証明済み」と報告された行は、証明である", about := "検査器が健全なとき、その行は必須命題のどれかの行で、文と前提はその命題のものであり、生成された証明目標は明示された前提のもとで成り立ち、その前提は充足可能である。", statements := [``Flowtract.mkReport_proved_sound] },
      { title := "提示された証拠は、どれも、その命題の行に判定つきで報告される", about := "判定はゲートが使うものと同じで、証拠の成果物、束縛、束縛が今回の実行のものかどうかが一緒に示される。", statements := [``Flowtract.attempt_reported] },
      { title := "明示された前提のそれぞれに行があり、「確認済み」「違反」は snapshot の上の事実である", about := "前提のデータ検査の結果は、証明の結果とは別の項目として報告される。明示された前提は、すべて、データ検査の行に現れる。検査器が健全なとき、「確認済み」の前提はリリースの snapshot の上で成り立ち（実行文脈に依存する前提は、リリースと同じ文脈で）、「違反」の前提は、検査した文脈で成り立たない。テストの省略や証明ゲートの合格によって、前提の行が消えることはない。", statements := [``Flowtract.mkReport_assumptions, ``Flowtract.checkStatus_confirmed_sound, ``Flowtract.checkStatus_violated_sound] },
      { title := "省略を提案されたテストは、どれも、省略できるか残すかが報告される", about := "「省略できる」と報告されるのは、省略の判定（REQ-27）が認め、妨げる理由が 1 つも無いものだけである。残すテストの一覧は、提案されたテストのうち省略できないもの全部である。", statements := [``Flowtract.mkReport_tests] },
      { title := "証明ゲートの条件は、整合性・来歴・証明の 3 つの観点に分けて読める", about := "各観点はゲートの条件の対応する部分と等しく、証明ゲートが合格なのは 3 つの観点がすべて成り立つとき、かつそのときに限る。命題が証明済みであるだけでは合格にならない。", statements := [``Flowtract.mkReport_aspects, ``Flowtract.mkReport_proofGate_aspects] },
      { title := "報告の反例は形式モデルの上のもので、実データで見つかった違反とは別に示される", about := "反例はどれも「形式モデル上」「最小であることは示していない」と記される。実データでの違反の一覧は、明示された前提のうち、データ検査が違反としたもの全部である。", statements := [``Flowtract.mkReport_counterexamples] },
      { title := "例の状態が「却下なし・保存されたもの」と示されるのは、例の検査が通ったときだけである", about := "例の検査が通ったとき、かつそのときに限る。", statements := [``Flowtract.mkReport_examples] }],
    scope := ["1 つの依頼（対象、要件の版、実装、snapshot、実行文脈）についての 1 つの報告。", "形式証明の結果、前提のデータ検査の結果、ゲートの判定を、別々の項目として報告することを含む。テストを省略可能とする条件そのものは REQ-27 が扱う。", "テストの報告は、利用者が省略を提案したテストに限る。", "報告の内容を定める関数についての命題であり、ファイルや画面への出力は含まない。"],
    limits := ["報告の内容が JSON などの出力に正しく書き出されること。", "「証明済み」が、要件そのものの妥当性や、実環境での成立を意味すること（形式モデルと検査器の健全性に依る）。", "反例が最小であること、反例が実データで起きること。", "検査した snapshot が本番の入力を代表していること。", "報告されていない検査が不要であること。"],
    trust := ["検査器（証明検査器、反例の検査、充足可能性の検査、データ検査の結果の確認）が健全であること（CheckersSound）。", "BigQuery が検査クエリを形式意味論のとおりに実行すること。", "報告の直列化と表示（JSON、テキスト、HTML）。"],
    theorems := [``Flowtract.Obligations.report_refines_decision, ``Flowtract.Examples.ReportExample.released_obligations, ``Flowtract.Examples.ReportExample.proved_but_not_released, ``Flowtract.Examples.ReportExample.not_attempted, ``Flowtract.Cli.exit_zero_iff, ``Flowtract.Cli.exit_format_independent, ``Flowtract.Assist.diagnose_nil_iff, ``Flowtract.gate_eq_conditions, ``Flowtract.releaseGate_eq_conditions, ``Flowtract.conclusion_proved_sound, ``Flowtract.obligations_all_proved, ``Flowtract.checkStatus_confirmed_iff, ``Flowtract.assumptionsConfirmed_iff, ``Flowtract.mkReport_examples_independent, ``Flowtract.Examples.ReportExample.examples_reported_apart, ``Flowtract.Examples.ReportExample.released_aspects] },
  { id := "REQ-17",
    title := "合格条件がすべて成り立つときだけ合格とし、CI が終了コードだけで判定できるように、終了コードをその判定と一致させる",
    status := .complete,
    category := "報告と CI 判定",
    shape := .several,
    issues := ["「合格は、要件の妥当性・レビュー済みであること・組織のリリース承認を意味しない」は命題ではなく、表示上の約束である。", "「未証明・未検査・失効した証跡・保存された記録と一致しない要件を合格させない」は、合格条件（GateValid、ReleaseValid）の項目として述べている。場合ごとの拒否の定理は他の要件（REQ-10、REQ-14、REQ-24 など）に挙がっており、この要件には挙がっていない。読み手は合格条件の定義を読む必要がある。", "合格条件は検査器の判定を使って述べている。証明目標が実際に成り立つことを述べる定理（gate_semantic_sound、releaseGate_semantic_sound）は、この要件には挙がっていない。", "gate_iff の docstring はレビュー指摘の番号だけである。releaseGate_iff と ciDecision_sound には docstring が無い。", "ciDecision_sound は片方向（合格なら合格条件が成り立つ）だけを述べる。"],
    purpose := "CI は、終了コードだけを見て、変更を通すか止めるかを決める。証明されていない命題、確認されていない前提、古い証拠、保存された要件と一致しない要件が合格として通ると、検証の意味がなくなる。そこで、ゲートが合格とする条件を定め、合格はその条件がすべて成り立つときだけとし、終了コードをゲートの判定と一致させる。",
    subject := "証明ゲートとリリース判定の合否、CI が選ぶゲートの判定、コマンドの終了コード。",
    guarantees := [
      { title := "証明ゲートが合格とするのは、合格条件がすべて成り立つとき、かつそのときに限る", about := "合格条件は、要件の構造、対象の一致、全要件検証では必須命題が空でないこと、証拠の束縛、依存閉包の検査、対応範囲、保存された要件との一致、型、必須命題がすべて証明済みで矛盾が無いこと、保存証明、カタログへの適合である。", statements := [``Flowtract.gate_iff] },
      { title := "リリース判定が合格とするのは、証明ゲートの合格条件に加えて、snapshot が完全で、明示された前提がすべて確認されているとき、かつそのときに限る", about := "", statements := [``Flowtract.releaseGate_iff] },
      { title := "CI の判定が合格なら、選んだゲートの合格条件が成り立つ", about := "証明ゲートを選んだなら証明ゲートの条件、リリース判定を選んだならリリース判定の条件である。", statements := [``Flowtract.ciDecision_sound] },
      { title := "ゲートを判定したときの終了コードが 0 になるのは、選んだゲートが合格のとき、かつそのときに限る", about := "", statements := [``Flowtract.Cli.exit_decide] },
      { title := "使い方の誤りと入力の不備は、ゲートの不合格とは別の終了コードになり、0 にはならない", about := "使い方の誤りは 2、入力の不備は 3、ゲートを判定した場合は 0 か 1 である。", statements := [``Flowtract.Cli.exit_classes] }],
    scope := ["証明ゲートとリリース判定の 2 つ。どちらで判定するかは呼び出しで選ぶ。", "ゲートは技術的な条件だけを判定する。"],
    limits := ["合格が、要件の妥当性、レビュー済みであること、組織としてのリリース承認を意味すること。", "要件に不足が無いこと（要件そのものの網羅性）。", "合格条件が成り立つことから、実環境でパイプラインが要件を満たすこと（検査器の健全性、形式意味論と実際のエンジンの対応、前提の成立に依る）。", "CI の側が終了コードを正しく扱うこと。"],
    trust := ["検査器（証明検査器、監査、データ検査の結果の確認）の判定。", "保存されている要件（要件の版ごとの命題）を読み出す処理。", "CI 基盤が、終了コードによって後続の処理を止めること。"],
    theorems := [``Flowtract.Examples.gates_satisfiable, ``Flowtract.Examples.EndToEnd.gate_passes, ``Flowtract.Examples.EndToEnd.release_passes] },
  { id := "REQ-18",
    title := "外部の AI や人が作った成果物を、AI を使わずに、成果物の内容だけで決定的に検査できる",
    status := .partly,
    category := "安全性と運用",
    shape := .unclear,
    issues := ["「AI を呼ばずに証明の証跡を再検証できる」ことを直接述べる命題が無い。no_network は「BigQuery 以外との通信はどの操作にも許可されない」ことを述べるだけで、再検証ができることは述べていない。", "外部 AI が証明を書くために取得できる内容（Lean の定義の本体、SQL から変換した Lean コード、生成した証明目標、使えるライブラリ、修正対象の成果物）と、「ダイジェストだけでは提供とみなさない」ことについての定理は、この要件には挙がっていない（作業パッケージの定理は REQ-01 の側にある）。", "ここで直接の命題として挙げたのは、成果物の検査（要件の下書き、証明、保存証明）についての 2 件だけである。", "保管された証跡を、作成時と独立した検査器で再確認する手順（独立したカーネルでの再生など）は形式化していない。"],
    purpose := "証明は外部の AI や人が書くので、書いた者を信頼せずに、誰でも結果を確かめ直せなければならない。確かめ直すのに AI が要るのでは、AI を使えない環境で検証できず、結果が AI に左右される。そこで、証明の検査は AI を呼ばずに決定的に行い、受け入れるかどうかは成果物の内容だけで決める。あわせて、外部の AI が証明を書くのに必要な内容を渡す。",
    subject := "外部の AI や人が作った成果物（要件の下書き、証明、差分・等価性の保存証明）の検査と、その結果の終了コード。",
    guarantees := [
      { title := "検査が問題なしとするのは、受け入れられる成果物だけである", about := "要件の下書きは構造が健全であること。証明は、今回の実行の束縛を持ち、仕様のある命題についてのもので、その命題の判定が「証明済み」であること。保存証明は、今回の実行の束縛を持ち、生成された保存の証明目標について「証明済み」であること。誰が作ったかには依らない。パイプラインを指定していない場合、証明と保存証明は受け入れられない。", statements := [``Flowtract.Assist.diagnose_nil_iff] },
      { title := "検査の終了コードが 0 になるのは、受け入れられる成果物のとき、かつそのときに限る", about := "ツールが出力したメッセージは、合否を左右しない。", statements := [``Flowtract.Assist.exit_check] }],
    scope := ["成果物の種類は、要件の下書き、証明、保存証明の 3 つ。", "この要件に挙がっている命題が扱うのは、成果物の検査の合否だけである。"],
    limits := ["検査で受け入れられた証明があれば、ゲートが合格すること（ゲートには、依存閉包の対応可否など、ほかの条件がある）。", "外部 AI に渡す内容が、証明を書くのに十分であること。", "証明の検査が、別の環境で同じ結果になること（同じ検査器と同じ入力であることに依る）。"],
    trust := ["Lean のエラボレータと証明検査器（カーネル、公理の監査）。", "実装が、許可された作用の範囲内でだけ動くこと（外部への通信をしないことの実際の強制は、OS と隔離の仕組みに依る）。"],
    theorems := [``Flowtract.Effects.no_network, ``Flowtract.Assist.prove_package, ``Flowtract.Assist.repair_package, ``Flowtract.Assist.proofProblems_nil_iff, ``Flowtract.Assist.preservationProblems_nil_iff, ``Flowtract.Assist.accepted_proof_counts] },
  { id := "REQ-19",
    title := "検証は、明示された出力先以外に書き込まず、BigQuery 上のものを変更しない",
    status := .partly,
    category := "安全性と運用",
    shape := .several,
    issues := ["命題が述べるのは「許可」（allowed）の内容であり、実装が許可の範囲内でしか動かないことは、実装の証明義務（EFFECT_002。未証明）と、OS・BigQuery の権限による強制に依る。", "「既存のファイルは明示の指定なしに上書きしない」（no_overwrite_unless_explicit）、「入力へ書かない」（inputs_not_written）、「答えるだけの操作は何も書かない」（answer_operations_write_nothing）の定理は形式仕様にあるが、この要件には挙がっていない。", "検査クエリが読み取り専用であることは、クエリの型（Query）が読み取りだけを表すことに依っており、命題としては述べていない。", "出力先と入力のディレクトリが別であることは、名前（文字列）の比較で扱っている。入れ子のディレクトリ、シンボリックリンク、大文字小文字の違い、デバイス名は扱っていない。", "bigquery_stated は snapshot と実行文脈への束縛を結論に含まない（bigquery_bound が述べる）。"],
    purpose := "検証ツールが、利用者のプロジェクト、要件の正本、BigQuery 上のデータを書き換えてしまうと、業務環境で安心して使えない。とくに、検証のために実行するクエリが、意図しない変更や、意図しないデータの読み取りになってはならない。そこで、操作ごとに許される作用を定め、書き込みは明示された出力先だけ、BigQuery へは明示的な操作による読み取り専用の検査クエリだけとする。",
    subject := "コマンドの各操作に許される、外部への作用（ファイルの読み書き、BigQuery への問い合わせ）。",
    guarantees := [
      { title := "出力先を指定しない限り、ファイルへの書き込みは許可されない", about := "ファイルの作成も置き換えも許可されない。", statements := [``Flowtract.Effects.no_write_without_out] },
      { title := "許可される書き込みは、呼び出しが指定した出力先の、単純な名前のファイルだけである", about := "単純な名前とは、英数字と「-」「_」「.」だけから成り、空でなく、「.」「..」でもない名前である。", statements := [``Flowtract.Effects.write_confined] },
      { title := "BigQuery 上のものを変更する作用は、どの呼び出しでも許可されない", about := "データ、テーブル、ビュー、ルーチン、設定の変更を指す。", statements := [``Flowtract.Effects.no_bigquery_write] },
      { title := "BigQuery に触れる作用が許可されるのは、検査を実行する操作（run-checks）だけである", about := "それ以外の操作では、問い合わせも変更も許可されない。", statements := [``Flowtract.Effects.no_bigquery_unless_run_checks] },
      { title := "許可される問い合わせは、前提・生成された検査クエリ・snapshot・実行文脈に束縛されている", about := "問い合わせは、仕様が明示する前提についてのもので、その前提から生成された検査クエリそのものであり、呼び出しが指定した snapshot と実行文脈で実行される。", statements := [``Flowtract.Effects.bigquery_bound, ``Flowtract.Effects.bigquery_stated] }],
    scope := ["操作は describe、instruct、check、verify、release、docs、run-checks の 7 つ。", "作用は、ファイルの読み取り・作成・置き換え、BigQuery 以外との通信、BigQuery の検査クエリ、BigQuery の変更、外部プログラムの実行として表したものに限る。"],
    limits := ["実装が、実際に許可の範囲内でしか動かないこと。", "指定された出力先が、入力のディレクトリと物理的に別の場所であること。", "BigQuery に送られるクエリが、生成されたクエリと同じであり、指定した snapshot を読むこと。", "検査クエリの実行にかかる費用や負荷。", "外部プログラム（Lean のエラボレータ、証明検査器）が行う書き込み（隔離の定理はこの要件には挙がっていない）。"],
    trust := ["OS のファイルシステムとパスの解釈（シンボリックリンク、デバイス名、大文字小文字）。", "BigQuery の権限設定（使う認証情報が書き込みできないこと）。", "BigQuery が、送られたクエリを読み取り専用として実行すること。", "実装が許可の定義に従うこと（未証明の証明義務）。"],
    theorems := [``Flowtract.Obligations.effects_bounded_safe, ``Flowtract.Effects.no_overwrite_unless_explicit, ``Flowtract.Effects.inputs_not_written, ``Flowtract.Effects.answer_operations_write_nothing, ``Flowtract.Examples.Interface.checks_explicit] },
  { id := "REQ-20",
    title := "検証の対象である SQL・スキーマ・データを、BigQuery 以外の外部に送信しない",
    status := .partly,
    category := "安全性と運用",
    shape := .several,
    issues := ["「AI を呼ばない」ことは、「BigQuery 以外と通信しない」ことの一部として述べており、独立した命題ではない。", "命題が述べるのは「許可」（allowed）の内容である。実装が許可の範囲内でしか動かないことは、実装の証明義務（EFFECT_002。未証明）と、OS・隔離の仕組みによる強制に依る。", "外部プログラム（Lean のエラボレータ、証明検査器）を隔離の中でだけ実行するという定理（spawn_sandboxed）は、この要件には挙がっていない。非信頼の Lean コードによる外部送信を防ぐ条件は、REQ-30 の側にある。", "BigQuery へ送る内容（検査クエリの文面には、テーブル名・列名が含まれる）は、通信として許可されている。何を送ってよいかを述べる命題は、検査クエリへの束縛（REQ-19）だけである。", "認証情報の扱いは形式化していない。"],
    purpose := "検証の対象は、会社の SQL、スキーマ、実データであり、外部に出てはならない。検証ツールが AI や外部のサービスを呼ぶと、これらが利用者の知らないうちに送信されるおそれがある。そこで、Flowtract は AI を呼ばず、BigQuery 以外との通信を、どの操作にも許可しない。",
    subject := "コマンドの各操作に許される作用のうち、外部との通信。",
    guarantees := [
      { title := "BigQuery 以外との通信は、どの呼び出しでも許可されない", about := "操作やオプションに依らない。AI の呼び出しも、この通信に含まれる。", statements := [``Flowtract.Effects.no_network] },
      { title := "許可された作用だけから成る実行には、外部との通信も、BigQuery の変更も含まれない", about := "実行したすべての作用が許可されていること（実装の義務）が前提である。", statements := [``Flowtract.Effects.permitted_safe] }],
    scope := ["Flowtract 自身が行う作用に限る。", "BigQuery への検査クエリの送信は、通信として許可されている（REQ-19 の束縛のもとで）。"],
    limits := ["実装が、実際に通信を行わないこと（許可の定義に従うことは、実装の義務である）。", "Flowtract が起動する外部プログラムが通信しないこと（隔離の仕組みに依る）。", "出力先に書いた報告やカタログが、その後に外部へ共有されないこと。", "Flowtract を使う外部の AI や利用者が、渡された内容を外部へ送らないこと。", "BigQuery の側でのデータの扱い。"],
    trust := ["OS と隔離の仕組み（サンドボックス）が、ネットワークへのアクセスを実際に遮断すること。", "実装が許可の定義に従うこと（未証明の証明義務）。", "BigQuery との通信路と、BigQuery の権限設定。"],
    theorems := [``Flowtract.Obligations.effects_bounded_safe] },
  { id := "REQ-21",
    title := "フレームワークごとの違いを成果物の読み取りに閉じ込め、その後の検証がフレームワークに依らない",
    status := .partly,
    category := "入力と対応範囲",
    shape := .several,
    issues := ["SQL 方言・意味論の分離を述べる命題が無い（フレームワークからの独立だけがある）。", "normalize_neutral は、変換の定義が抽出の内容だけを引数に取ることから直ちに成り立つ命題である。", "独立を述べているのは証明ゲートについてだけで、リリース判定・報告・カタログについては述べていない。", "アダプターがフレームワークの成果物から内容を忠実に取り出すことは、どの定理も述べていない。"],
    purpose := "Dataform と dbt では、コンパイル済み成果物の形式が違う。フレームワークごとの違いが検証の本体に入り込むと、フレームワークを追加・変更するたびに検証の正しさを確かめ直さなければならない。そこで、フレームワークに固有の処理を成果物の読み取り（アダプター）に閉じ込め、それより後ろはフレームワークに依らない共通の依存グラフだけを扱う。",
    subject := "フレームワークの公式のコンパイル済み成果物から取り出した内容（抽出）を、共通の依存グラフに変換する処理と、その後の証明ゲート。",
    guarantees := [
      { title := "共通の依存グラフへの変換は、フレームワークの種類を読まない", about := "抽出の内容（ノードとソース）が同じなら、フレームワークと、成果物を書いた CLI の名前・版が違っても、変換の結果は同じである。", statements := [``Flowtract.Adapter.normalize_neutral] },
      { title := "変換のあとの証明ゲートの判定は、フレームワークに依らない", about := "成果物の保管場所が 2 つあり、どの識別子についても抽出の内容が同じなら、どの依頼についても証明ゲートの判定は同じである。", statements := [``Flowtract.Adapter.gate_framework_independent] }],
    scope := ["抽出より後ろの処理（共通の依存グラフへの変換と証明ゲート）に限る。", "フレームワークは Dataform と dbt を想定するが、命題はフレームワークの種類を特定しない。"],
    limits := ["アダプターが、公式の成果物の内容を忠実に取り出すこと。", "成果物が、フレームワークが実際に実行する内容を表していること。", "新しいフレームワークや SQL 方言を、既存の検証を変えずに追加できること。", "SQL 方言と意味論が、フレームワークから分離されていること。"],
    trust := ["フレームワークの公式 CLI が書く成果物の形式と内容。", "フレームワークごとのアダプター（公式の成果物形式に対するレビューと適合テストで確かめる）。"],
    theorems := [] },
  { id := "REQ-22",
    title := "形式仕様の実行できる定義を製品でそのまま実行し、形式仕様と食い違いうる第 2 の実装を作らない",
    status := .partly,
    category := "安全性と運用",
    shape := .insufficient,
    issues := ["条件はどれも製品の構成についてのもので、形式命題が無い。そのため、直接の命題は挙げていない。", "gate_iff は、形式仕様の中の参照ゲート（Lean の定義）と合格条件の一致を述べる補助定理で、製品の実装についての命題ではない。gate_refines_sound は、参照ゲートとすべての入力で同じ値を返す実装が、ゲートの健全性を受け継ぐことを述べる（Rust で実装した場合の証明義務の帰結）。", "Obligations.lean の証明義務はすべて未証明である。検証エンジンの関数（ゲート、判定、報告など）について、Lean のまま実行するものと Rust で実装するものの仕分けは済んでいない。", "検査器（Checkers）の結果を Lean の関数へ値として渡す境界は、形式仕様に現れていない。"],
    purpose := "形式仕様でどれだけ証明しても、製品が形式仕様と違う動きをすれば、証明は製品について何も言わない。同じ計算を形式仕様とは別にもう一度実装すると、2 つが食い違う余地が生まれる。そこで、形式仕様の実行できる定義は、Lean の定義そのものを製品で実行し、食い違いうる第 2 の実装を作らない。Lean で実行しない部分（コマンドライン、入出力、プロセス制御、隔離、データの受け渡し、描画）は Rust が担い、そこに残る信頼境界を明示する。",
    subject := "製品が実行する計算のうち、結果の正しさに関わるもの（表示モデルの構築、SQL の変換、判定、前提の検査クエリの生成、報告の内容）と、それを囲む Rust の入出力層。",
    guarantees := [
      { title := "形式仕様の実行できる定義は、Lean の定義そのものを実行する", about := "同じ関数を別の言語でもう一度実装しない。Rust で実装するのは、Lean の定義が計算できないか、測定した性能が実用にならない場合だけで、その理由を記録する。製品の構成についての条件であり、形式命題は無い。", statements := [] },
      { title := "Rust で実装した参照定義は、形式仕様と一致することが証明されるまで、未了として報告する", about := "証明義務の一覧は Obligations.lean にあり、監査が未了のものを報告する。テストやレビューでは了としない。形式命題は無い。", statements := [] },
      { title := "Lean のまま実行するときに残る信頼境界を明示する", about := "コンパイルされた Lean コードの実行、Lean の環境の読み取り、直列化、描画、外部入力の忠実性、Rust の入出力層（下の「外部信頼境界」）。形式命題は無い。", statements := [] }],
    scope := ["カタログの表示モデル（Catalog.ofTm、statementView、catalog、diff、display、Reach.reach、Review.canonicalOf、Table.agrees）は、Lean の定義のまま実行する。", "検証エンジンの関数を Lean のまま実行するかどうかは、エンジンの設計時に決める。Obligations.lean の証明義務は、この原則を採る前に書いたものである。"],
    limits := ["Lean のコンパイラと実行環境が、定義のとおりに計算すること。", "Rust の入出力層（コマンドライン、ファイルの読み書き、プロセス制御、隔離、HTML の組み立て）が正しいこと。", "外部から受け取る入力（コンパイル済み成果物、検査器の結果、Lean の環境）が、実際のものに忠実であること。", "Rust で実装した関数が形式仕様と一致すること（証明義務が証明されるまで）。"],
    trust := ["コンパイルされた Lean コードの実行（Lean のコンパイラと実行環境）。", "Lean の環境の読み取り（宣言・原文・依存の抽出）。", "Lean から Rust へのデータの受け渡し（直列化）。", "描画（HTML の組み立てと、ブラウザでの表示）。", "外部入力の忠実性（フレームワークの CLI が出す成果物、BigQuery の結果、検査器の結果の取り込み）。", "Rust の入出力層。Rust で実装した部分を証明する場合は、Rust から Lean への翻訳（Charon・Aeneas）とビルド。"],
    theorems := [``Flowtract.gate_iff, ``Flowtract.Obligations.gate_refines_sound] },
  { id := "REQ-23",
    title := "パイプラインの正常終了と、正常終了したときに出力が満たすべき条件を、別々の要件として定義できる",
    status := .complete,
    category := "証明と判定",
    shape := .several,
    issues := ["goalKind_inj に docstring が無い。中心になる定義（PartialCorrect、TotalSuccess、Correct）にも docstring が無い。", "partialCorrect_of_noSuccess は、区別が要る理由を示す 1 つの場合（一度も正常終了しない実行）についての命題である。「事後条件の証明は正常終了を示さない」「正常終了の証明を事後条件の証明として使えない」を一般的に述べる命題は、この要件には挙がっていない。", "goalKind_inj は義務の種類の対応が 1 対 1 であることだけを述べる。証明目標全体が種類ごとに異なること（genGoal_inj）や、報告・カタログで 2 つを分けて示すこと（正常終了が示されていない事後条件の一覧）の定理は、この要件には挙がっていない。", "SQL の実行時エラー（ゼロ除算、型の範囲外など）が「失敗」として扱われることは、SQL の意味論の側にあり、この要件の命題としては述べていない。"],
    purpose := "「正常に終了したら結果はこうなっている」ことと、「必ず正常に終了する」ことは、別の事柄である。前者だけを証明したのに後者も成り立つと受け取ると、実行エラーで止まるパイプラインを合格と見誤る。そこで、事後条件（正常終了したときの性質）と正常終了そのものを、別の種類の義務として扱う。",
    subject := "パイプラインの実行結果（正常終了・失敗・停止しない）についての 2 種類の性質と、それぞれの証明義務の種類。",
    guarantees := [
      { title := "事後条件の性質は、失敗について何も述べない", about := "どの入力でも一度も正常終了しない実行は、どんな事後条件についても、事後条件の性質（部分正当性）を満たす。したがって、正常終了が反証されても、事後条件が反証されたことにはならない。", statements := [``Flowtract.partialCorrect_of_noSuccess] },
      { title := "事後条件の義務と正常終了の義務は、別の種類の証明目標になる", about := "義務の種類から証明目標の種類への対応は 1 対 1 で、2 つが同じ種類の証明目標になることはない。", statements := [``Flowtract.goalKind_inj] }],
    scope := ["実行結果を、正常終了・失敗・停止しない、の 3 つに分ける形式モデルの上での性質。", "必須命題の義務の種類は、事後条件と正常終了の 2 つ。"],
    limits := ["事後条件が証明された命題について、パイプラインが正常終了すること。", "形式モデルの「失敗」が、BigQuery の実際の実行エラーをすべて含んでいること。", "リソース不足、クォータ、権限など、形式意味論の外にある原因による実行の失敗。"],
    trust := ["BigQuery のエンジンが形式意味論に適合すること（TrustBoundary.EngineConformance）。", "正常終了を実環境に持ち込むには、エンジンが許容入力で実際に結果を返すこと（TrustBoundary.EngineLiveness）。"],
    theorems := [] },
  { id := "REQ-24",
    title := "検証する命題が 1 つも無い依頼と、保存された要件の命題を検証から外した依頼を、合格させない",
    status := .complete,
    category := "証明と判定",
    shape := .several,
    issues := ["題名の後半「対象に結びつく」（要件の対象と依頼の対象の一致、命題が対象テーブルの列と型に合うこと）を述べる定理は、この要件には挙がっていない。合格条件（GateValid）の項目 target・types としてはある。", "docstring の無い命題が 4 件ある（empty_rejected、gate_full_complete、gate_delta_complete、requirementsOk_iff）。", "空の集合を拒否するのは全要件検証だけである。差分検証では必須命題が空でもよく、等価性検証では空でなければならない。その場合に空虚な合格にならないことは、保存証明の義務に依っており、この要件の命題としては述べていない。", "gate_full_complete は「保存されている命題が必須命題に含まれる」方向だけを述べる。逆の方向（必須命題に余分なものが無い）は合格条件にはあるが、挙がっている定理の結論には現れない。"],
    purpose := "「すべての必須命題が証明された」という合格は、必須命題が 1 つも無ければ、何も証明せずに成り立ってしまう。また、検証する命題の集合から一部を外しておけば、外した要件は検証されないまま合格になる。そこで、必須命題が空の依頼を合格させず、保存されている要件の命題がすべて必須命題に入っていることを合格の条件とする。",
    subject := "依頼が挙げる必須命題の集合と、その要件の版・対象について保存されている要件の命題との関係。",
    guarantees := [
      { title := "全要件検証で、必須命題が 1 つも無い依頼は合格しない", about := "健全なゲートすべてについて述べる。", statements := [``Flowtract.empty_rejected] },
      { title := "全要件検証で合格したなら、保存されている要件の命題は、すべて必須命題に入っている", about := "保存されている命題を 1 つでも必須命題から外した依頼は、合格しない。", statements := [``Flowtract.gate_full_complete, ``Flowtract.exclusion_rejected] },
      { title := "差分検証で合格したなら、現在の要件の命題のうち基準の版に無いものは、すべて必須命題に入っている", about := "基準の要件の版が指定され、現在と基準の両方の要件が保存されていることも結論に含まれる。", statements := [``Flowtract.gate_delta_complete] }],
    scope := ["全要件検証と差分検証。等価性検証では、必須命題は空である（保存の証明だけを求める）。", "「保存されている要件」は、要件の版と対象ごとに、検査器が読み出す命題の一覧である。", "与えられた要件の集合に対する検証の漏れを扱う。"],
    limits := ["要件そのものに不足が無いこと（必要な要件が書かれているか）。これは人がカタログと外部の AI を使って判断する。", "必須命題のそれぞれが、意味のある内容であること（前提が矛盾していて空虚に成り立つ場合は REQ-25 が扱う）。", "保存されている要件が、要件リポジトリの内容と一致していること。"],
    trust := ["要件の版と対象から、保存されている要件の命題を読み出す処理（Checkers.reqStore）。", "識別子（ダイジェスト）が内容を一意に表すこと。"],
    theorems := [``Flowtract.requirementsOk_iff, ``Flowtract.duplicate_keys_rejected] },
  { id := "REQ-25",
    title := "前提が互いに矛盾していて中身の無い証明を、証明済みと判定しない",
    status := .complete,
    category := "証明と判定",
    shape := .several,
    issues := ["充足可能性が未確認（証拠が無い、または検査に通らない）の場合に判定が UNKNOWN になることは、名前のある定理としては挙がっていない（Verdict.lean に名前の無い example が 1 件あるだけである）。挙がっている定理が述べるのは「PROVED にも CONDITIONAL にもならない」ことまでである。", "contradiction_invalid は、命題が一致し、証明検査と監査に通った証明についてだけ述べる。それ以外の証明は、矛盾の有無より先に ERROR になる（定義 classify による）。", "証明が実際に使った前提の集合だけに充足可能性の証拠が無い場合の扱いは、REQ-09 の classify_conditional_iff の側にあり、ここには挙がっていない。", "直接の命題の docstring は英語で、レビュー指摘の番号（Q-03、RV-03、RV-02、RV-12）から始まっている。"],
    purpose := "前提が互いに矛盾していると、その前提を満たす入力が 1 つも無いので、どんなパイプラインについても、どんな命題でも証明できてしまう。そのような中身の無い証明を合格にすると、何も確かめていないのに検証済みと表示される。そこで、明示された前提を同時に満たす入力が存在することの証拠を求め、証拠が無い場合と、矛盾が示された場合を、証明済みとは別の判定にする。",
    subject := "明示された前提の集合と、証明が実際に使った前提の集合の充足可能性の検査結果、およびそれによる判定の分類。",
    guarantees := [
      { title := "明示された前提の充足可能性の証拠が無ければ、PROVED にも CONDITIONAL にも判定しない", about := "証明が実際に使った前提の集合に充足可能性の証拠があっても、明示された前提の集合に証拠が無ければ同じである。", statements := [``Flowtract.stated_unwitnessed_not_accepted] },
      { title := "前提の矛盾が示されたら、INVALID_ASSUMPTIONS と判定する", about := "命題が一致し、証明検査と監査に通った証明について、明示された前提の集合か、使った前提の集合のどちらかに矛盾が示された場合である。", statements := [``Flowtract.contradiction_invalid] },
      { title := "PROVED と判定されたなら、生成された証明目標は真であり、明示された前提を同時に満たす入力が存在する", about := "検査器（証明検査器、監査、充足可能性の証拠の検査器）が健全であるという仮定のもとで述べる。", statements := [``Flowtract.proved_semantics] }],
    scope := ["証明の証拠 1 件ごとの判定（classify、evidenceVerdict）に適用する。", "充足可能性は、前提をすべて満たす入力が少なくとも 1 つ存在することである（Satisfiable、satDenote）。"],
    limits := ["前提が業務上妥当であること。", "前提が実際のデータで成り立つこと（データ検査は REQ-10）。", "充足可能性の証拠が示す入力が、現実にありそうな入力であること。存在を示すだけである。"],
    trust := ["充足可能性の証拠と矛盾の証拠を検査する検査器が健全であること（CheckersSound の satWitness、satRefutation）。", "証明検査器と監査が健全であること（CheckersSound の kernel）。"],
    theorems := [``Flowtract.vacuous_of_unsatisfiable] },
  { id := "REQ-26",
    title := "最終テーブルから到達できる上流のすべてを検証の対象に含め、形式化していない実行方式や設定を含む依頼を合格させない",
    status := .complete,
    category := "入力と対応範囲",
    shape := .unclear,
    issues := ["外部ソースの境界、materialization の種類、実行設定は、gate_version_sound の結論の一部として 1 つの長い連言に含まれており、それぞれを単独で述べる命題は無い。", "要件文の「SQL 参照の整合」に当たる定理（Dependency.checkClosure_refs）は REQ-06 に挙がっており、ここには挙がっていない。", "要件文の「実行文脈の一致」を述べる命題は、ここには無い。挙がっている定理が述べるのは、意味論の版が対応している版であることと、書き込みが原子的であることだけである。", "外部ソースは「閉包に含めなくてよいノード」として現れるだけで、外部ソースの内容やスキーマについての条件は、ここでは述べていない。", "3 つの定理はいずれも「健全なゲート（GateSound）ならば」という形である。実際のゲートが健全であること（gate_isSound）は、ここには挙がっていない。", "docstring は英語で、レビュー指摘の番号（RV-09、RV-15）から始まっている。"],
    purpose := "最終テーブルの内容は、それを直接作る SQL だけでなく、上流のすべてのテーブルとビューの SQL、および実行のしかたで決まる。上流の一部を見落としたり、対応していない実行方式のノードが混ざったりしたまま証明すると、証明は実際のパイプラインについて何も述べていないことになる。そこで、最終テーブルから到達できる範囲がすべて検証の対象に入っていること、および実行方式と設定が形式化済みの範囲にあることを、合格の条件にする。",
    subject := "コンパイル済みの依存グラフのうち、検証対象の最終テーブルから到達できる範囲（依存閉包）と、その各ノードの種類、および実行設定。",
    guarantees := [
      { title := "ゲートを通過したなら、最終テーブルから到達できるノードは、すべて依存閉包に含まれるか、外部ソースである", about := "あわせて、コンパイル済みのグラフと実行設定が読み取られていること、到達できる範囲に循環が無いこと、閉包が実装の識別子に束縛された閉包と一致すること、意味論の版が対応している版であること、書き込みが原子的であること、閉包のすべてのノードが対応している種類であることを述べる。健全なゲートについての命題である。", statements := [``Flowtract.gate_version_sound] },
      { title := "依存閉包に、table・view 以外の種類のノードが 1 つでもあれば、ゲートを通さない", about := "増分更新（incremental）や operation のノード、およびグラフに見つからないノードが該当する。", statements := [``Flowtract.unsupported_kind_rejected] },
      { title := "書き込みが原子的でない設定、または対応していない意味論の版は、ゲートを通さない", about := "", statements := [``Flowtract.unsupported_config_rejected] }],
    scope := ["対応している実行方式は、全量再計算の table と view、原子的な書き込みである。それ以外は拒否する。", "検証中の版についての命題である。差分検証・等価性検証の基準となる版についての同じ条件は、ここに挙がっている定理は述べていない。"],
    limits := ["コンパイル済みのグラフが、実際のプロジェクトの依存関係を正しく表していること。", "実行設定の記載が、実際の実行のしかたと一致していること。", "外部ソースの中身が、前提としたとおりであること（前提として明示し、データ検査で確かめる。REQ-09、REQ-10）。"],
    trust := ["フレームワークの公式 CLI が出力するコンパイル済み成果物と、その読み取り（Checkers の graph、config）。", "識別子（ダイジェスト）が内容を一意に表すこと。"],
    theorems := [] },
  { id := "REQ-27",
    title := "形式証明と前提の確認によって成立が保証された性質に限り、対応するテストを省略できる（テストの合格は証明として扱わない）",
    status := .partly,
    category := "証明と判定",
    shape := .several,
    issues := ["差分・等価性の検証方式では、省略の判定（testOmittable）は依頼の必須命題だけを見る。差分検証の必須命題は追加・変更された命題だけで、等価性検証では空である。したがって、引き継いだ（変更の無い）要件を根拠にテストを省略可能とすることはない。等価性検証では、どのテストも省略可能にならない。安全側の制限であり、引き継ぎの健全性（inherited_sound、REQ-40）とはつながっていない。", "testOmittable_sound の結論は、各前提が snapshot の上で「ある実行文脈で」成り立つことまでである。実行文脈に依存する前提がリリースと同じ文脈で確認されていること（releaseGate_semantic_sound が述べる）は、この命題の結論には現れない。", "「テストの合格は判定の入力にならない」は、証拠の種類にテストの結果が無く、検証の依頼にテスト結果の欄が無いという定義の形によっている。これを直接述べる命題は無い。挙げた命題が述べるのは、証明済みと判定・報告される条件と、報告の判定がテストの一覧に依らないことである。", "「含意が確かめられていなければ省略可能としない」だけを述べる名前のついた命題は無い。omissionBlockers_eq_nil_iff（必要十分）と testOmittable_sound の結論が同じ内容を含む。", "定理が述べるのは形式意味論の上の出力である。実際の BigQuery の実行への移行（エンジンの適合）は、この要件の命題の結論には無い。", "replacement_sound_partial、replacement_sound_total、no_omission_without_release などの docstring は英語で短く、前提と結論の説明が無い。"],
    purpose := "この製品の中心の目的は、品質を下げずに、テストの作成と実行にかかる工数を減らすことである。既存のテストが確かめている性質が、形式証明と前提の確認によって既に保証されているなら、そのテストは省略できる。しかし、証明があるというだけでテストを外すと、前提が実際のデータで成り立っていない場合や、テストが証明とは別のこと（別のテーブル、実行の失敗）を見ている場合に、見つけられたはずの不具合を見逃す。逆に、テストが通ったことを証明の代わりに数えると、証明していないものが証明済みになる。そこで、2 つの性質を分けて定める。(1) テストの合格を形式証明として扱わない。(2) テストを省略可能とするのは、形式証明によって正当化される場合に限る。",
    subject := "省略を提案された既存のテスト（登録された意味、対象テーブル、実行の失敗時の扱い）を省略可能とする判定（testOmittable）と、証明済みという判定・報告の根拠。",
    guarantees := [
      { title := "(1) 証明済み（PROVED）と判定するのは、検査を通った証明の証拠があるときだけである", about := "判定が PROVED になるのは、観測が、宣言した目標が生成された証明目標と一致し、カーネルの再確認と監査に通り、使った前提が明示された前提の範囲内で、明示された前提の充足可能性が確認され、使った前提が矛盾していない証明であるとき、かつそのときに限る。テストの合格は、この条件のどこにも現れない。", statements := [``Flowtract.classify_proved_iff] },
      { title := "(1) 報告で「証明済み」とされた行は証明であり、報告の判定は、提案されたテストの一覧に依らない", about := "検査器が健全なとき、「証明済み」の行の証明目標は、明示された前提のもとで成り立つ。報告の判定は、どのテストの一覧を与えても、選んだゲートの判定と等しい。", statements := [``Flowtract.mkReport_proved_sound, ``Flowtract.mkReport_decision] },
      { title := "(2) リリース判定を通過していなければ、テストを省略可能としない", about := "証明があること（証明ゲートの通過）だけでは、省略を認めない。明示された前提のすべてが、リリースの snapshot の上で確認されていなければならない。", statements := [``Flowtract.no_omission_without_release] },
      { title := "(2) 意味が登録されていないテストは、省略可能としない", about := "テストが何を確かめるか（性質、対象テーブル、実行の失敗でも不合格になるか）は登録から得る。呼び出し側の申告では決めない。", statements := [``Flowtract.unresolved_test_not_omittable] },
      { title := "(2) 検証の対象とは別のテーブルについてのテストは、省略可能としない", about := "登録された対象テーブルが、依頼の対象テーブルと一致しなければならない。", statements := [``Flowtract.foreign_test_not_omittable] },
      { title := "(2) 実行の失敗でも不合格になるテストは、事後条件の証明だけでは省略可能としない", about := "同じ要件の、正常終了についての命題が、必須の命題に含まれていなければならない。", statements := [``Flowtract.no_omission_without_success] },
      { title := "(2) 省略可能と判定するのは、省略を妨げる理由が 1 つも無いとき、かつそのときに限る", about := "妨げる理由は 5 つである: リリース判定を通過していない、テストの意味が登録されていない、別のテーブルのテストである、テストが指す要件の必須の事後条件が、その命題に明示された前提のもとでテストの性質を含意すると確かめられていない、実行の失敗でも不合格になるテストなのに正常終了の命題が必須でない。", statements := [``Flowtract.omissionBlockers_eq_nil_iff] },
      { title := "(2) 省略可能と判定されたテストの性質は、確認済みの前提を満たす入力に対する、すべての成功出力で成り立つ", about := "検査器が健全であるという仮定のもとで述べる。テストの意味が登録されていて対象テーブルのテストであること、テストが指す要件の必須命題があり、その命題に明示された前提を満たす入力に対して、依頼の実装の版の形式意味論が許すすべての成功出力でテストの性質が成り立つこと、その前提が充足可能で、それぞれリリースの snapshot の上で成り立つことを含む。実行の失敗でも不合格になるテストについては、正常終了の命題の前提も満たす入力に対して、すべての結果でテストが合格することを含む。", statements := [``Flowtract.testOmittable_sound] }],
    scope := ["省略を提案されたテストについての判定である。Flowtract はテストを削除も実行もしない。判定の報告（省略できるテストと残すテスト）は REQ-16 が扱う。", "テストが依る前提: テストが指す要件の命題に明示された前提（共通の前提と、その命題の前提）。それ以外の入力については何も述べない。", "正常終了の条件: 実行の失敗でも不合格になるテストは、同じ要件の正常終了の命題が必須であるときだけ省略可能とする。そうでないテストについて述べるのは、成功した出力だけである。", "対象の実装と観測範囲: 依頼の実装の版（最終テーブルまでの依存閉包を含む）の形式意味論の出力と、依頼の対象テーブル。テストの性質は、登録された意味である。", "根拠にするのは、その依頼の必須命題だけである。差分・等価性の検証で引き継いだ要件は、省略の根拠にしない。", "証明が存在するだけでは省略を認めない。リリース判定の通過（証明と、すべての明示された前提のデータ検査）が要る。"],
    limits := ["省略可能と表示されたテストを実際に外すかどうかの決定（Flowtract の外で決める）。", "検査した snapshot が、本番の入力を代表していること。", "登録されたテストの意味が、実際のテストの実装（dbt・Dataform のテスト）と一致していること。", "実際のエンジンが形式意味論のとおりに動くこと。", "工数がどれだけ減るか（測定していない仮説である）。", "合格が、組織としてのリリースの承認を意味すること（意味しない）。"],
    trust := ["テストの意味の登録（Checkers の testDef）と、事後条件がテストの性質を含意することを認める検査器（Checkers の impliesTest）が健全であること。", "証明検査器、充足可能性の証拠の検査器、データ検査が健全であること（CheckersSound）。", "BigQuery が検査クエリを形式意味論のとおりに実行すること。"],
    theorems := [``Flowtract.replacement_sound_partial, ``Flowtract.replacement_sound_total, ``Flowtract.mkReport_tests, ``Flowtract.Examples.EndToEnd.test_holds] },
  { id := "REQ-28",
    title := "証明や反例の探索が時間内に終わらなかったとき、成り立つとも成り立たないとも判定せず、不明と判定する",
    status := .partly,
    category := "証明と判定",
    shape := .unclear,
    issues := ["時間制限を設定できることは形式化していない。", "「技術的な失敗は ERROR とする」ことを述べる定理は、ここには挙がっていない（判定の定義 classify では、ツールの失敗は ERROR である）。", "探索が時間内に終わること、終わらない場合に必ず打ち切られることは、命題になっていない。形式仕様は、探索の結果として「タイムアウト」「探索の打ち切り」という観測が渡された後の判定だけを述べる。", "反例探索のタイムアウトと証明探索のタイムアウトを区別していない。", "定理は 1 件だけで、定義からただちに従う（定義の言い換えである）。", "docstring はレビュー指摘の番号（Q-02 / REQ-28）だけで、説明になっていない。"],
    purpose := "証明や反例の探索は、いつ終わるか分からない。時間切れを「証明できなかった＝要件が誤っている」や「問題なし」と読み替えると、判定が誤る。そこで、時間内に結論が出なかった場合は、成り立つとも成り立たないとも言わず、不明（UNKNOWN）と判定する。",
    subject := "証明探索・反例探索が、結論を出さずに終わった場合（タイムアウト、探索の打ち切り）の判定。",
    guarantees := [
      { title := "探索のタイムアウトと探索の打ち切りは、UNKNOWN と判定する", about := "PROVED、REFUTED、ERROR のいずれにもしない。", statements := [``Flowtract.search_failure_unknown] }],
    scope := ["探索が結論を出さずに終わったという観測に対する、判定の分類に限る。"],
    limits := ["時間制限を設定できること、設定した時間で実際に打ち切られること。", "UNKNOWN になった命題が、時間を延ばせば証明できること、あるいはできないこと。"],
    trust := ["探索を行う外部のツールと、その打ち切り（プロセスの制御）。", "タイムアウトと技術的な失敗を、観測として正しく区別して渡すこと（製品の I/O 側）。"],
    theorems := [] },
  { id := "REQ-29",
    title := "証明する側が命題を弱めたり前提を足したりした証明を、元の要件の証明として受け付けない",
    status := .complete,
    category := "証明と判定",
    shape := .several,
    issues := ["要件文の「不足前提は承認候補として別管理する」は、承認機能を持たないという現在の方針と合っていない（要件文の見直しが要る）。", "要件文の「承認対象」に当たる概念は形式仕様に無い。命題が比べるのは、証明が申告する目標と、現在の要件と実装の識別子から機械的に生成した目標である。", "「証明探索の前後」という時間の前後は、モデルに無い。探索の後に残った証拠が、生成された目標と一致するかどうかだけを述べる。", "substitution_rejected は、その命題に対応する証拠のすべてが、どの前提の部分集合についても生成された目標と違う場合について述べる。", "docstring は英語で、レビュー指摘の番号（RV-12）から始まっている。"],
    purpose := "証明の探索は外部の AI やツールが行うので、証明しやすいように命題を弱めたり、前提を足したりした証明が返ってくることがある。それを元の要件の証明として受け取ると、要件は確かめられていないのに合格になる。そこで、証明の対象は、要件から機械的に生成した証明目標そのものでなければならないとし、違う目標の証明はエラーにする。",
    subject := "証明の証拠が申告する証明目標と、要件・実装の識別子・前提から機械的に生成される証明目標との一致。",
    guarantees := [
      { title := "PROVED と判定された証拠の目標は、生成された証明目標そのものであり、使った前提はすべて明示された前提である", about := "何を証明したことにするかを、証明を作る側は選べない。", statements := [``Flowtract.proved_goal_generated] },
      { title := "申告された目標が生成された目標と少しでも違う証明は、ERROR と判定する", about := "命題の文、種類、対象、版、前提のどれが違っても同じである。弱い命題への差し替えを含む。", statements := [``Flowtract.substitution_error] },
      { title := "必須の命題について、生成された目標の証拠が 1 つも無ければ、ゲートを通さない", about := "健全なゲートについての命題である。", statements := [``Flowtract.substitution_rejected] }],
    scope := ["証明の証拠（事後条件と正常終了の命題）に適用する。保存証明の証拠についての同じ条件は、ここに挙がっている定理は述べていない。"],
    limits := ["生成された証明目標が、利用者の意図した要件を正しく表していること。", "明示されていない前提を使った証明の扱い（REQ-09）。", "不足している前提を見つけて提案すること（Flowtract の外で、人と外部 AI が行う）。"],
    trust := ["証明検査器が、申告された目標に対して証明を検査すること（CheckersSound の kernel）。", "識別子（ダイジェスト）が内容を一意に表すこと。"],
    theorems := [``Flowtract.Assist.proof_keeps_requirement] },
  { id := "REQ-30",
    title := "外部から来た SQL・Lean・証拠と、それから作る HTML を信頼せず、実行・読み書き・埋め込みを安全な範囲に限る",
    status := .partly,
    category := "安全性と運用",
    shape := .several,
    issues := ["隔離（サンドボックス）の実際の強制は外部の信頼境界で、製品ではまだ実装していない。", "ここにある命題は、許可の規則（allowed）が何を許すかを述べる。製品の実装が、許可された作用だけを行うことは、ここに挙がっている定理は述べていない（Rust の証明義務の側にある）。", "要件文の「外部送信を制限する」に当たる定理（Effects.no_network）は REQ-18 と REQ-20 に挙がっており、ここには挙がっていない。", "HTML については、文字列のエスケープの性質だけを述べる。出力する HTML のすべての可変部分がエスケープを通ることは、命題になっていない（HTML の組み立ては証明の外にある）。", "SQL を非信頼入力として扱うこと（たとえば、受け取った SQL をそのまま実行しないこと）を直接述べる命題は、ここには無い。", "docstring は英語である。"],
    purpose := "検証に使う SQL、Lean のコード、証拠、そこから作る HTML は、外部の AI や第三者が作ったものでありうる。それを信頼して処理すると、検証の途中で任意のプログラムが動いたり、利用者のファイルが書き換えられたり、報告の HTML に仕込まれたスクリプトが閲覧者のブラウザで動いたりする。そこで、プログラムの実行は隔離の中に限り、読み書きの場所を限り、HTML に埋め込む文字列は必ず無害な形にする。",
    subject := "CLI の 1 回の呼び出しに許される作用（プログラムの実行、ファイルの読み書き）と、HTML に埋め込む文字列のエスケープ。",
    guarantees := [
      { title := "プログラムの実行が許されるのは、サンドボックスの中だけである", about := "証明検査器とエラボレータが該当する。カタログのために命題の構造を取り出すだけの場合も同じである。", statements := [``Flowtract.Effects.spawn_sandboxed] },
      { title := "書き込みが許されるのは、呼び出しが指定した出力ディレクトリの中の、単純な名前のファイルだけである", about := "単純な名前は、パスの区切り文字（/ と \\）とコロンを含まない。", statements := [``Flowtract.Effects.write_confined, ``Flowtract.Effects.safeName_no_separator] },
      { title := "読み取りが許されるのは、その操作が読むものとして呼び出しが指定したディレクトリだけである", about := "", statements := [``Flowtract.Effects.read_confined] },
      { title := "エスケープした文字列は、HTML のタグや属性の区切りになる文字を含まず、元の文字列に戻せる", about := "含まないのは、不等号 2 種と引用符 2 種である。元に戻せるので、表示は内容を変えない。", statements := [``Flowtract.Html.escape_no_markup, ``Flowtract.Html.unescape_escape] }],
    scope := ["CLI の呼び出しに許される作用の規則と、HTML の文字列のエスケープに限る。", "BigQuery への作用と外部への通信は、REQ-19 と REQ-20 が扱う。"],
    limits := ["サンドボックスが実際に隔離を強制すること。", "製品の実装が、許可の規則のとおりに動くこと。", "非信頼の入力の内容が正しいこと。内容の正しさは、証明検査と各種の検査が別に確かめる。"],
    trust := ["OS やコンテナによる隔離の強制、ファイルシステムの権限。", "HTML の組み立て（Rust）と、ブラウザによる HTML の解釈。", "コンパイルされた Lean のコードの実行。"],
    theorems := [``Flowtract.Html.escape_injective, ``Flowtract.Assist.diagnose_nil_iff, ``Flowtract.Assist.destination_safe, ``Flowtract.Effects.spawn_bound, ``Flowtract.Html.place_some_iff, ``Flowtract.Html.place_safe, ``Flowtract.Obligations.escape_refines, ``Flowtract.Examples.Interface.markup_escaped] },
  { id := "REQ-31",
    title := "SQL を検証できるかどうかを関数・引数の型・句の組合せで判定し、対応していないものは場所と理由を示して拒否する",
    status := .partly,
    category := "入力と対応範囲",
    shape := .several,
    issues := ["具体例についての定理（Examples）が、要件の定理と同じ並びに混ざっている。", "要件文が挙げる組合せのうち、実行方式と設定についての定理（unsupported_kind_rejected、unsupported_config_rejected）は REQ-26 に挙がっており、ここには挙がっていない。外部依存についての命題は無い。", "「すべての入力に対し、成功か、明示的な非対応・エラーを返す」ことを 1 つの命題として述べたものは無い。クエリの変換とノードの分類について、それぞれ述べている。", "依存閉包が「型が合わない」ために対応範囲に無い場合、どのノードが原因かを報告することは、closure_unsupported_located は述べていない（述べているのは、SQL を解決できない場合と、変換できない場合だけである）。", "ゲートについての定理は「健全なゲート（GateSound）ならば」という形である。", "docstring は、lowerQ_sound と lowerE_supported を除いて英語である。"],
    purpose := "SQL が検証できるかどうかは、構文だけでは決まらない。同じ関数でも、引数の型の組合せによって意味が形式化されていないことがあり、ORDER BY や LIMIT のように順序に依存する句があると結果が 1 つに決まらない。対応していないものを、近い意味で置き換えて証明すると、誤った合格になる。そこで、対応しているかどうかを、関数・引数の型・句の組合せで判定し、対応していないものは、場所と理由を示して拒否する。",
    subject := "依存閉包の各ノードの SQL が対応範囲にあるかどうかの判定、その報告、および要件が宣言する列と対象テーブルのスキーマの一致。",
    guarantees := [
      { title := "クエリを変換できるのは、順序に依存する句が無く、すべての関数呼び出しに使用可能な定義がある場合、ちょうどその場合である", about := "関数呼び出しは、関数、SAFE. の有無、解決されたシグネチャの組で判定する。どのクエリも、変換できるか、この 2 つの条件のどちらかを満たさないかのどちらかである。", statements := [``Flowtract.Sql.lowerQ_isSome_iff] },
      { title := "依存閉包が対応範囲に無い要求は、どの検証方式でも、どんな証拠があっても、ゲートを通さない", about := "閉包のどこかのノードに、順序に依存するクエリ、または使用可能な定義の無い関数呼び出しがある場合を含む。", statements := [``Flowtract.unsupported_closure_rejected, ``Flowtract.order_dependent_rejected, ``Flowtract.unsupported_call_rejected] },
      { title := "依存閉包が対応範囲に無いとき、要件の判定は UNSUPPORTED である", about := "PROVED にも、UNKNOWN（証明が見つからなかった）にもしない。", statements := [``Flowtract.requirementVerdict_unsupported] },
      { title := "ノードを対応済みと報告するのは、その SQL を解決でき、変換できる場合、ちょうどその場合である。対応範囲に無い閉包では、原因のノードが理由つきで報告される", about := "理由は、SQL を解決できない、順序に依存する、使用可能な定義の無い呼び出しがある（その呼び出しの一覧つき）のいずれかである。", statements := [``Flowtract.nodeSupport_supported_iff, ``Flowtract.closure_supported_nodes, ``Flowtract.closure_unsupported_located, ``Flowtract.mem_unsupportedCalls] },
      { title := "要件が宣言する列の数と型が、対象テーブルのスキーマと違えば、ゲートを通さない", about := "通過したなら、すべての必須の命題が、対象テーブルの列をちょうどそのとおりに宣言している。", statements := [``Flowtract.column_type_mismatch_rejected, ``Flowtract.gate_columns_typed] }],
    scope := ["形式化済みの構文と、関数レジストリに登録された関数・シグネチャに限る。", "順序に依存するクエリ（ORDER BY・LIMIT）は、未対応として拒否する。"],
    limits := ["関数レジストリの定義が、GoogleSQL の実際の仕様を正しく記述していること。", "対応範囲に無いと判定されたものが、将来も対応できないこと（製品全体の対象外という意味ではない）。", "対応範囲にあるクエリについての要件が証明できること。"],
    trust := ["コンパイル済み SQL の構文解析と名前解決（Checkers の resolve）。", "テーブルのスキーマの取得（Checkers の catalog）。"],
    theorems := [``Flowtract.Sql.lowerQ_sound, ``Flowtract.Sql.lowerE_supported, ``Flowtract.Sql.Examples.unknown_function_rejected, ``Flowtract.Sql.Examples.uncovered_signature_rejected, ``Flowtract.Sql.Expr.supported_iff, ``Flowtract.Sql.lowerE_of_supported, ``Flowtract.nodeSupport_unresolved_iff, ``Flowtract.closureStatus_supported_iff, ``Flowtract.gate_closure_supported, ``Flowtract.requirementVerdict_supported, ``Flowtract.unlowerable_node_rejected, ``Flowtract.unsupported_baseline_rejected, ``Flowtract.reqTypeOk_iff, ``Flowtract.Sql.only?_eq_some, ``Flowtract.Sql.only?_perm, ``Flowtract.Sql.FnSpec.resolve_unique, ``Flowtract.Sql.FnSpec.resolve_conflict, ``Flowtract.Sql.FnSpec.resolve_perm, ``Flowtract.Sql.Registry.find_perm, ``Flowtract.Sql.Registry.entry_perm, ``Flowtract.Sql.Registry.entry_reorder_sigs, ``Flowtract.Sql.Registry.apply_perm, ``Flowtract.Sql.Registry.apply_reorder_sigs, ``Flowtract.Sql.Examples.conflicting_signatures_rejected] },
  { id := "REQ-32",
    title := "パイプラインの実行を、テーブルの状態の遷移として、結果が 1 つに決まらない処理も含めて表せる",
    status := .partly,
    category := "SQL の意味論",
    shape := .unclear,
    issues := ["挙がっている定理の中に、要件（状態遷移の意味論が全量再計算と増分更新を表現できること、非決定的な処理を許される結果の関係として表すこと）を直接述べる命題は無い。そのため、条件の一覧を空にしてある。", "増分更新は未対応として拒否しており（REQ-26）、状態遷移の意味論としては形式化していない。", "「正常終了時の要件は、許されるすべての成功結果について成り立たなければならない」は、定理ではなく、部分正当性の定義（PartialCorrect）の形として表れている。「正常終了は別の要件とする」は REQ-23 の側にある。", "exactDag_run と exactDag_det は、厳密に扱える範囲（exact fragment）のパイプラインの全量再計算について、必ず成功すること、行の順序を除いて結果が 1 つに決まることを述べる。モデルの性質であり、要件の文には対応する文が無い。", "exactDag_run と exactDag_det は節の暗黙の変数（env、および関数レジストリが整合しているという仮定 hg）に依っており、文だけでは前提が読み取りにくい。", "FnSem.deterministic_unique（決定的と分類された関数は、実行文脈に依らず結果が 1 つである）には docstring が無い。", "conn_absorbs_error は具体例についての定理である（AND・OR の片方の項が結果を決め、もう片方が失敗する場合、決まった値とエラーの両方が許される結果である）。非決定性を関係として表していることの例であり、一般的な命題ではない。"],
    purpose := "パイプラインの実行は、テーブルの状態を別の状態に変える。全量再計算では結果は入力だけで決まるが、増分更新では前回の状態にも依存する。また、SQL には、評価の順序などによって結果が 1 つに決まらない処理がある。これらを正しく表せない意味論の上で証明しても、実際の実行については何も言えない。",
    subject := "パイプライン（DAG）の実行の形式意味論。とくに、全量再計算の実行と、結果が 1 つに決まらない処理の表し方。",
    guarantees := [],
    scope := ["形式化しているのは、全量再計算（table・view）のパイプラインの意味論である。", "増分更新のノードは、未対応として拒否する（REQ-26 の unsupported_kind_rejected）。"],
    limits := ["増分更新のパイプラインについての、いかなる性質。", "形式意味論が、BigQuery の実際の実行を正しく記述していること。", "厳密に扱える範囲の外のパイプラインが、必ず成功すること、結果が 1 つに決まること。"],
    trust := ["BigQuery のエンジンが形式意味論に適合すること（TrustBoundary.EngineConformance）。", "書き込みが原子的であること（実行設定の記載による。REQ-26）。"],
    theorems := [``Flowtract.Pipeline.exactDag_run, ``Flowtract.Pipeline.exactDag_det, ``Flowtract.Sql.FnSem.deterministic_unique, ``Flowtract.Sql.Examples.conn_absorbs_error, ``Flowtract.Sql.exact_deterministic] },
  { id := "REQ-33",
    title := "関数とシグネチャごとの対応状況を、段階を分けた表として示し、根拠の無い「対応済み」を表示しない",
    status := .partly,
    category := "入力と対応範囲",
    shape := .several,
    issues := ["製品実装の対応状況は記録が無く、すべて未実装と表示される。関数レジストリから作る表では、「製品が対応済み」と表示される項目は 1 つも無い（supportTable_not_implemented）。", "要件文の「各版に」に当たる、版と対応表の結びつきを述べる命題は、ここには無い。命題が述べるのは、ある 1 つの関数レジストリの対応表である。", "対応表が載せるのは、関数とシグネチャだけである。構文、ノードの種類、実行設定の対応状況は、表になっていない。", "「未対応を、製品全体の対象外と混同しない」ことは、命題ではなく、表示上の約束である。", "シグネチャの一覧が完全であるという宣言のレビューは、レビューの記録の名前が書かれていることだけを見る。レビューの内容は確かめない。", "docstring は英語である。"],
    purpose := "ある関数が対応済みと表示されていても、それが「意味を形式的に定義した」だけなのか、「変換が証明されている」のか、「製品の実装が証明されている」のかで、信頼できる範囲は違う。また、関数の一部の引数の型だけに対応している場合に、関数全体が対応済みと読まれると、利用者は検証できないものを検証できると思い込む。そこで、関数とシグネチャごとの対応状況を、段階を分けた表として提供し、根拠の無い「対応済み」「完全対応」を表示しない。",
    subject := "関数レジストリから作る対応表（シグネチャごとの記録と、関数ごとの要約）と、その検証報告への掲載。",
    guarantees := [
      { title := "対応表は、登録されたすべての関数の、すべてのシグネチャの項目を載せる", about := "", statements := [``Flowtract.Sql.Registry.supportTable_complete] },
      { title := "検証報告の対応表は、関数レジストリの対応表そのものである", about := "シグネチャごとに 1 件、関数ごとに 1 行である。製品の実装を示す項目は 1 つも無く、関数が完全対応と表示されるのは、完全性のレビューの記録がある場合だけである。", statements := [``Flowtract.mkReport_support] },
      { title := "関数を完全対応と表示するのは、シグネチャの一覧が完全であると宣言され、その宣言がレビューされ、すべてのシグネチャに完全な意味論がある場合、ちょうどその場合である", about := "レビュー済みと表示するのは、完全であるという宣言と、レビューの記録の両方がある場合、ちょうどその場合である。", statements := [``Flowtract.Sql.FnSpec.level_full_iff, ``Flowtract.Sql.FnSpec.completeness_reviewed_iff] },
      { title := "実装が形式的に証明されていないものは、製品が対応済みとは表示しない", about := "テストやレビューだけで確かめた実装は、対応済みと表示しない。関数レジストリから作る表は、実装を記録しないので、対応済みと表示される項目を持たない。", statements := [``Flowtract.Sql.SupportRecord.not_shown_without_proof, ``Flowtract.Sql.Registry.supportTable_not_implemented] }],
    scope := ["関数と、そのシグネチャの対応状況に限る。", "表が区別するのは、形式的な意味の定義の有無、変換の証明の有無、製品の実装の有無、実装の確かめ方である。"],
    limits := ["登録されたシグネチャの一覧が、公式のリファレンスに対して本当に完全であること（レビューの記録があることだけを見る）。", "形式的な意味の定義が、GoogleSQL の実際の仕様を正しく記述していること。", "表に無い関数が、製品全体の対象外であること（未対応であって、対象外という意味ではない）。"],
    trust := ["公式のリファレンスと照らした、完全性のレビュー（人が行い、記録の名前だけが表に載る）。", "関数レジストリの内容と、製品の配布物に含まれるレジストリが同じであること。"],
    theorems := [``Flowtract.Sql.SigSpec.support_full, ``Flowtract.Sql.FnSpec.incomplete_not_full, ``Flowtract.Sql.FnSpec.unreviewed_not_full, ``Flowtract.Sql.Registry.functionTable_full, ``Flowtract.Sql.Registry.functionTable_not_implemented, ``Flowtract.Examples.ReportExample.released_support] },
  { id := "REQ-34",
    title := "中身を見られない外部の処理について、動作の仮定（契約）を明示させ、明示されていない仮定のもとでは合格させない",
    status := .partly,
    category := "入力と対応範囲",
    shape := .unclear,
    issues := ["外部処理の契約という概念を直接表す定義・命題が無い。そのため、条件の一覧を空にしてある。", "挙がっている定理が述べるのは、関数レジストリに使用可能な定義の無い呼び出しは変換されず、対応範囲に無い依存閉包はゲートを通らない、ということである。つまり現在の形式仕様は、契約を使う証明を扱わず、意味の分からない処理を一律に拒否している。", "要件文の「契約を明示する」「根拠のない仮定で無条件に合格させない」に当たる、契約の明示と、その根拠の確認を述べる命題は無い。", "4 件の定理は、いずれも他の要件（REQ-07、REQ-31）と共有する定理で、この要件に固有の命題は無い。", "supportOk_iff には docstring が無い。"],
    purpose := "パイプラインには、UDF や外部の関数のように、Flowtract が中身を見られない処理が含まれることがある。そのような処理について「こう動くはずだ」という仮定を黙って置いて証明すると、仮定が誤っていても合格になる。そこで、外部の処理の動作を仮定して証明する場合は、その仮定（契約）を明示させ、根拠の無い仮定だけで合格にしない。",
    subject := "形式的な意味の定義を持たない処理（外部処理）を含むパイプラインの扱い。",
    guarantees := [],
    scope := ["現在の形式仕様では、関数レジストリに使用可能な定義の無い呼び出しを含むパイプラインは、対応範囲に無いものとして拒否する。外部処理の契約を使った証明は、扱っていない。"],
    limits := ["外部処理の契約を明示して証明する方法。", "外部処理が、契約のとおりに動くこと。", "関数レジストリに登録された関数の定義が、実際の動作と一致すること。"],
    trust := ["関数レジストリの内容（どの関数に形式的な意味の定義があるか）。", "コンパイル済み SQL の構文解析と名前解決。"],
    theorems := [``Flowtract.Sql.lowerQ_sound, ``Flowtract.Sql.lowerE_supported, ``Flowtract.supportOk_iff, ``Flowtract.unsupported_closure_rejected] },
  { id := "REQ-35",
    title := "全要件・差分・等価性の検証方式ごとに、何を検証しなければ合格できないかが決まっている",
    status := .complete,
    category := "差分検証と等価性検証",
    shape := .several,
    issues := ["要件文の「方式と保証範囲を区別して報告する」ことは、この要件の命題としては述べていない（報告の項目についての定理は REQ-16・REQ-41 の側にある）。ここにあるのは、方式ごとのゲートの条件と、通過したときに成り立つことである。", "docstring の無い命題が 3 件ある（preservationOk_iff、modeReqOk_iff、missing_preservation_rejected）。", "差分検証では、基準の版と現在の版で共通の前提が同じであることを条件にしている（ModeReq）。共通の前提を変える変更は差分検証を通らないが、このことを独立した命題としては述べていない。", "gate_real_preservation は REQ-38 と共有する定理である。"],
    purpose := "すべての要件を毎回証明し直すと、変更のたびに大きな工数がかかる。そこで、全要件を検証する方式のほかに、変更された命題だけを検証する方式（差分）と、挙動が変わらないことだけを検証する方式（等価性）を設ける。方式を取り違えると、検証していない命題まで検証済みと誤解されるので、方式ごとに、何を検証しなければ通過できないかを定める。",
    subject := "検証の要求が指定する方式（全要件・差分・等価性）と、方式ごとに証明ゲートが求める命題の集合および保存の証明。",
    guarantees := [
      { title := "方式ごとに、検証する命題の集合が決まっている", about := "全要件では現在の要件の集合と同じ、差分では基準の版に対して追加・変更された命題の集合と同じ（共通の前提は基準と同じ）、等価性では基準の要件が現在の要件と同じで命題は空である。この条件と検査関数の結果が一致することを述べる。", statements := [``Flowtract.modeReqOk_iff] },
      { title := "差分・等価性では、保存の証明に必要なものがそろっていなければ通過させない", about := "保存の命題が指定されていない要求、保存の証拠が 1 つも無い要求、反証された保存の証拠や前提が矛盾すると示された保存の証拠を含む要求は、健全なゲートを通過しない。", statements := [``Flowtract.missing_preservation_statement_rejected, ``Flowtract.missing_preservation_rejected, ``Flowtract.invalid_preservation_rejected] },
      { title := "ゲートを通過したなら、求められた命題の証明目標が成り立ち、差分・等価性では保存の証明目標も成り立つ", about := "検査器が健全であるという仮定のもとで、各命題について生成された証明目標が明示された前提のもとで成り立ち、前提は充足可能である。全要件以外の方式では、特定された基準の版・観測範囲・保存の命題について生成された保存の証明目標も成り立つ。", statements := [``Flowtract.gate_semantic_sound] }],
    scope := ["方式は、全要件、差分、等価性の 3 つである。", "差分と等価性では、基準となる版、観測範囲、保存の命題の指定が必要で、欠けていれば通過させない。"],
    limits := ["どの方式を使うべきかという判断。", "差分検証で検証の対象にならなかった既存の要件が、新しい版でも成り立つこと（引き継ぎの条件は REQ-40）。", "要件そのものが業務上妥当であること。", "証明目標は形式意味論についてのものであり、実際の実行への移行は REQ-38 の条件による。"],
    trust := ["検査器の健全性（証明検査器、反例の検査、充足可能性の検査。CheckersSound として仮定する）。", "製品のゲートの実装が、形式仕様のゲートの条件を満たすこと（GateSound として仮定する）。"],
    theorems := [``Flowtract.preservationOk_iff, ``Flowtract.gate_real_preservation, ``Flowtract.pres_proved_semantics] },
  { id := "REQ-36",
    title := "差分・等価性の検証で比べる古い版は、基準の要件の版に対して登録された版に限る",
    status := .complete,
    category := "差分検証と等価性検証",
    shape := .several,
    issues := ["要件文は Git を挙げるが、Flowtract は Git に依存しない。形式仕様が述べるのは、基準となる版の識別と登録である（要件文の見直しが要る）。", "新旧の版を取得すること、両方の版をコンパイルして形式化することは、命題になっていない。命題が述べるのは、与えられた基準の版が、登録された版と一致し、検査済みであることである。", "missing_baseline_rejected に docstring が無い。", "基準の版を登録する表（baselineOf）の内容が正しいことは、検査器への入力として与えられており、形式仕様の中では確かめていない。"],
    purpose := "差分検証と等価性検証は、古い版と新しい版を比べる。比べる相手である古い版を取り違えると、保存の証明は意味を持たない。そこで、基準となる版は、基準の要件の版に対して登録された版と一致するものに限り、基準が無い要求や一致しない要求は通過させない。",
    subject := "差分・等価性の検証の要求に含まれる基準の版（古い実装の版）と、基準の要件の版に対して登録されている版との照合。",
    guarantees := [
      { title := "ゲートを通過した要求の基準の版は、基準の要件の版に対して登録された版である", about := "全要件以外の方式でゲートを通過したなら、基準の要件の版と基準の版が指定されており、基準の版は登録された版と一致し、それ自体が検査済みの版（依存閉包・設定・対応範囲の条件を満たす版）である。", statements := [``Flowtract.gate_baseline_sound] },
      { title := "基準の版が無い要求、登録された版と一致しない要求は通過させない", about := "全要件以外の方式について述べる。別の基準の版を混ぜることを認めない。", statements := [``Flowtract.missing_baseline_rejected, ``Flowtract.baseline_mismatch_rejected] }],
    scope := ["差分検証と等価性検証に限る。全要件の検証は基準の版を必要としない。"],
    limits := ["登録されている基準の版が、実際に過去にリリースされた版であること。", "過去の版のソースを取り出すこと、コンパイルすること（Flowtract の外で行う）。", "基準の版が要件を満たしていること（保存は正しさではない。REQ-40）。"],
    trust := ["過去の版の取り出し（Git など、Flowtract の外）。", "基準の版の登録の内容（どの要件の版に対してどの実装の版が対応するか）。", "識別子（ダイジェスト）が内容を一意に表すこと。", "フレームワークの公式 CLI によるコンパイルの結果。"],
    theorems := [] },
  { id := "REQ-37",
    title := "差分検証の対象となる命題は、新旧の要件の集合から機械的に決まり、追加・変更された命題を検証から外せない",
    status := .complete,
    category := "差分検証と等価性検証",
    shape := .several,
    issues := ["gate_delta_complete に docstring が無い。", "削除された要件は差分の集合に現れない。削除は比較（REQ-43）で示され、削除が正しいかどうかは Flowtract の外で判断する。この要件の命題は削除について何も述べていない。", "「追加・変更された命題だけを入力すれば差分検証ができる」という利用者の側の手順（入力のしかた）は命題になっていない。命題が述べるのは、差分の集合の定義と、ゲートがその集合の検証を求めることである。"],
    purpose := "変更のたびに全要件を検証し直さずに済むよう、追加・変更された命題だけを検証の対象にできるようにする。ただし、対象を利用者や AI が自由に選べると、変更された命題が検証から漏れる。そこで、差分の集合は新旧の要件の集合から機械的に決まるものとし、ゲートはその全部の検証を求める。",
    subject := "基準の要件の集合と現在の要件の集合から決まる差分の集合（追加・変更された命題）と、差分検証で証明ゲートが求める命題の集合。",
    guarantees := [
      { title := "差分の集合は、新しい集合にあって古い集合にそのままの形では無い命題の全部であり、それ以外を含まない", about := "追加された命題と内容が変わった命題はすべて差分の集合に入る。差分の集合の命題はどれも新しい集合にあり、古い集合と同じ内容の命題は入らない。", statements := [``Flowtract.Repository.changed_in_delta, ``Flowtract.Repository.delta_in_new] },
      { title := "差分検証でゲートを通過したなら、追加・変更された命題はすべて検証の対象に入っている", about := "基準の要件の版が指定され、現在の要件の集合と基準の要件の集合が登録されており、現在の集合にあって基準の集合に無い命題は、どれも要求の命題に含まれる。", statements := [``Flowtract.gate_delta_complete] }],
    scope := ["差分検証（delta）に限る。", "命題の同一性は、命題の内容全体（識別子・種類・文・前提）の一致で判定する。"],
    limits := ["変更されていない命題が新しい版でも成り立つこと（保存の証明と引き継ぎの条件による。REQ-38、REQ-40）。", "要件の削除が正しいこと。", "追加・変更された命題が、変更の意図を正しく表していること。"],
    trust := ["要件の集合の登録の内容（要件の版と最終テーブルに対して、どの命題が有効か）。", "製品のゲートの実装が、形式仕様のゲートの条件を満たすこと（GateSound として仮定する）。"],
    theorems := [] },
  { id := "REQ-38",
    title := "変えていないはずの挙動について、新旧の版の出力が、明示された観測範囲で一致することを証明できる",
    status := .partly,
    category := "差分検証と等価性検証",
    shape := .several,
    issues := ["重複・NULL・型・失敗・副作用の扱いは観測範囲の定義に含まれており、個別の命題にはなっていない。", "missing_conformance_rejected が述べるのは、現在の版のカタログへの適合についてだけである。基準の版のカタログへの適合を含意する前提が無い場合の拒否は、ゲートの条件（ConformanceValid）には含まれるが、この要件の定理としては挙がっていない。", "要件文の「同一の開始状態・文脈」は、入力（データベース）と解釈の環境として扱っており、状態と文脈を個別に述べる命題は無い。", "twoStage_equiv は具体例についての定理である。"],
    purpose := "リファクタリングや一部の変更のあとで、変えていないはずの挙動が変わっていないことを確かめたい。既存の要件をすべて書き直して証明し直すのは工数が大きいので、古い版と新しい版の出力が、明示された観測範囲で一致することを証明する。この証明は形式意味論の上のものなので、実際の実行について言えるための条件もあわせて定める。",
    subject := "差分・等価性の検証における、基準の版と現在の版のパイプラインの出力の、明示された観測範囲での一致（保存）。",
    guarantees := [
      { title := "ゲートを通過したなら、形式意味論に適合する実際の実行どうしでも、観測範囲で新旧の出力が一致する", about := "全要件以外の方式で、検査器が健全であるという仮定のもとで述べる。古い版と新しい版の実際の実行が、それぞれのパイプラインの形式意味論が許す結果だけを返し、保存の前提を満たすすべての入力に対して何らかの結果を返すなら、保存の前提を満たす入力について、観測される結果は新旧で一致する。入力がカタログに適合することは仮定ではなく、明示され認定された保存の前提から導かれる。一致を述べる観測の定義は、要求が指定したものである: 要求が指定した保存の命題（preservationStatement）の定義であり、その対象は要求の対象テーブル、その観測範囲は要求が指定した観測範囲（observationScope）である。このことも結論に含まれる。", statements := [``Flowtract.gate_real_preservation] },
      { title := "入力がカタログに適合することを含意すると認定された前提が無ければ、通過させない", about := "全要件以外の方式で、保存の前提のどれも、現在の版のカタログへの適合を含意すると認定されていない要求は、健全なゲートを通過しない。", statements := [``Flowtract.missing_conformance_rejected] }],
    scope := ["差分検証と等価性検証に限る。", "新旧のパイプラインがともに、結果が厳密に決まる範囲（exact fragment）にある場合に限る。それ以外は通過させない。", "一致を求めるのは、仕様に明示された観測範囲と、保存の前提を満たす入力についてである。"],
    limits := ["観測範囲の外の列や性質が変わっていないこと。", "保存の前提を満たさない入力に対する挙動。", "古い版の挙動が正しいこと（保存は正しさではない。REQ-40）。", "実際のエンジンが形式意味論に適合し、結果を返すこと（定理の仮定であり、証明されるものではない）。", "保存の前提が実際のデータで成り立つこと（リリース判定のデータ検査による。REQ-10）。"],
    trust := ["BigQuery のエンジンが、ノードごとの形式意味論に適合し、許容される入力に対して結果を返すこと。", "検査器の健全性（CheckersSound として仮定する）。前提がカタログへの適合を含意するという認定を含む。", "コンパイル済み SQL の構文解析と名前解決、カタログ（テーブルのスキーマ）の読み取り。", "観測範囲の識別子はラベルである。実際に観測する列は、保存の命題の定義の側にある。識別子と定義の対応（保存の命題の定義を与えるライブラリの内容）は、証明の外にある。"],
    theorems := [``Flowtract.Pipeline.twoStage_equiv, ``Flowtract.Pipeline.dag_preservation_transfer, ``Flowtract.Sql.sql_preservation_transfer, ``Flowtract.conformanceOk_iff, ``Flowtract.exactOk_iff, ``Flowtract.inexact_rejected, ``Flowtract.overapprox_equiv_not_real, ``Flowtract.preserves_real_of_exact] },
  { id := "REQ-39",
    title := "意図して挙動を変えるときは、新旧を比べる範囲を仕様に明示し、明示した範囲についてだけ一致を求める",
    status := .partly,
    category := "差分検証と等価性検証",
    shape := .unclear,
    issues := ["定理は具体例についての 2 件だけで、一般的な命題（除外は明示されたものに限る）が無い。このため、この要件の条件を直接述べる命題は挙げていない。", "観測範囲が指定されていなければ通過させないこと、保存の命題がその観測範囲のものであることは、ゲートの保存の条件（preservationOk_iff、REQ-35）に含まれているが、この要件の定理としては挙がっていない。", "要件文の「除外理由」と「版」を仕様に明示して固定することは、形式化していない。観測範囲は識別子（ダイジェスト）として扱うだけで、除外理由を表す構造は無い。", "「無断で除外できない」こと（観測範囲を変えれば識別子が変わり、以前の証拠は使えないこと）を直接述べる命題が、この要件には無い。"],
    purpose := "意図して挙動を変える変更では、変えた部分は新旧で一致しない。変えた部分を比較から外せなければ保存の証明は使えないが、外す範囲を黙って広げられると、意図しない変化を見逃す。そこで、比較する範囲（観測範囲）を仕様に明示し、明示した範囲についてだけ一致を求める。",
    subject := "保存の証明で新旧の出力を比べるときの観測範囲（どの列・どの性質を比べ、何を除外するか）。",
    guarantees := [],
    scope := ["差分検証と等価性検証の、保存の証明に限る。"],
    limits := ["除外した範囲の変更が、意図したとおりのものであること（追加・変更の命題として別に証明する。REQ-37）。", "観測範囲の選び方が業務上妥当であること。"],
    trust := ["観測範囲の識別子（ダイジェスト）が内容を一意に表すこと。"],
    theorems := [``Flowtract.intentional_change_preserved, ``Flowtract.intentional_change_not_full] },
  { id := "REQ-40",
    title := "要件が書かれていない既存のパイプラインでも、変更分の命題と保存の証明だけで差分検証を始められる",
    status := .complete,
    category := "差分検証と等価性検証",
    shape := .several,
    issues := ["「保存は正しさではない」ことは、具体例についての定理（preservation_without_baseline_proof、delta_not_full）で示しており、一般的な命題にはなっていない。", "「古い業務要件を全面的に書き直さなくてよい」ことを直接述べる命題は無い。差分検証が追加・変更された命題だけを求めること（REQ-37）によっている。", "coverage_transfer と inherited_sound は英語の docstring だけで、直接の命題としての説明（1 文目に言い切る形）になっていない。"],
    purpose := "要件が書かれていない既存のパイプラインに、全要件を定義し直してからでないと使えないのでは、導入できない。そこで、変更分の命題と保存の証明だけで差分検証を始められるようにする。ただし、挙動が保存されていても、もとの挙動が正しいとは限らない。既存の要件を成り立つものとして扱うのは、基準の版で証明されているなどの条件を満たす場合に限る。",
    subject := "差分・等価性の検証で、検証の対象に入っていない既存の要件を、新しい版でも成り立つものとして扱ってよい条件。",
    guarantees := [
      { title := "欠落の無い既存の要件は、新しい版でも成り立つ", about := "差分・等価性の方式でゲートを通過し、検査器が健全であるという仮定のもとで述べる。既存の要件が基準の版で証明されており、その前提が保存の前提をすべて含み、その命題が保存の観測範囲だけに依るなら、その要件について生成された証明目標は新しい版で成り立つ。", statements := [``Flowtract.coverage_transfer] },
      { title := "「引き継ぎ」とされた要件は、新しい版で成り立ち、その前提はリリースの snapshot で確認されている", about := "検査器が健全であるという仮定のもとで、引き継ぎとされた要件の証明目標は自身の前提のもとで成り立ち、前提は充足可能で、どの前提もリリースの snapshot で成り立つ（文脈に依存する前提は、リリースの文脈で成り立つ）。", statements := [``Flowtract.inherited_sound] },
      { title := "自身の前提が確認されていない既存の要件は、引き継ぎとしない", about := "欠落が無くても、前提の 1 つに合格した検査の記録が無ければ、引き継ぎとはしない。", statements := [``Flowtract.unconfirmed_not_inherited] },
      { title := "全要件の検証では、何も引き継がない", about := "全要件の検証では、有効な要件はすべて検証の対象である。", statements := [``Flowtract.full_inherits_nothing] }],
    scope := ["差分検証と等価性検証に限る。", "引き継ぎの対象は、現在の要件の集合にあって、今回の検証の対象に入っていない要件である。"],
    limits := ["基準の版で証明されていない既存の要件が、新しい版で成り立つこと（基準の版の不具合を正しいものとはみなさない）。", "要件が書かれていない挙動が正しいこと。保存の証明が述べるのは、観測範囲で挙動が変わっていないことだけである。", "既存の要件そのものが業務上妥当であること、要件に不足が無いこと。"],
    trust := ["検査器の健全性（CheckersSound として仮定する）。命題が観測範囲だけに依るという認定と、データ検査の結果を含む。", "基準の版の証拠が、基準の版を検証したときのものであること（証拠の束縛による）。", "BigQuery がデータ検査のクエリを形式意味論のとおりに実行すること。"],
    theorems := [``Flowtract.delta_not_full, ``Flowtract.preservation_without_baseline_proof, ``Flowtract.inherited_requires_release, ``Flowtract.no_inheritance_without_release] },
  { id := "REQ-41",
    title := "差分検証の結果を、追加・変更された命題の証明、既存の挙動の保存、既存の要件の扱いに分けて報告する",
    status := .partly,
    category := "報告と CI 判定",
    shape := .several,
    issues := ["追加・変更された命題の結果と保存の結果が、報告の別々の項目であること（一方の結果が他方の表示を変えないこと）を直接述べる命題は、この要件には無い。", "保存の証明に対する反例の表示は命題になっていない。refutation_sound が述べるのは、検証の対象の命題に対する反例だけである。保存の証拠については、判定の一覧が報告されるだけである。", "保存の前提を報告に載せることは、報告の構造（PreservationRow.assumptions）の定義によっており、命題としては述べていない。", "inherited_sound と unconfirmed_not_inherited は REQ-40 と、refutation_sound は REQ-11 と共有する定理である。"],
    purpose := "差分検証の結果には、追加・変更された命題の証明、既存の挙動の保存、検証の対象に入っていない既存の要件の扱いという、別々のものが含まれる。これらをまとめて 1 つの合否にすると、何が確かめられ、何が確かめられていないのかが分からなくなる。そこで、それぞれを別に判定して報告し、既存の要件は 1 つも報告から落とさない。",
    subject := "検証報告のうち、保存の結果、既存の要件の引き継ぎの可否、反例の表示。",
    guarantees := [
      { title := "報告される保存の結果は、ゲートが使う保存の条件と同じである", about := "報告の保存の項目が成立と表示されることと、ゲートの保存の条件が成り立つことは一致する。", statements := [``Flowtract.preservationReport_ok] },
      { title := "対応していない範囲の依存閉包については、保存の判定として「未対応」だけを報告する", about := "依存閉包が形式化された範囲の外にあるとき、保存の証拠の判定はすべて UNSUPPORTED と報告される。", statements := [``Flowtract.preservation_unsupported] },
      { title := "検証の対象に入っていない既存の要件は、漏れなく、引き継ぎの可否とともに報告される", about := "現在の要件の集合にあって要求の命題に含まれない要件は、どれも引き継ぎの報告に現れる。報告の引き継ぎの項目は、引き継ぎの判定が計算したものそのものである。", statements := [``Flowtract.inheritanceReport_complete, ``Flowtract.mkReport_inheritance] },
      { title := "「引き継ぎ」と報告されるのは、新しい版で成り立ち、前提が確認された要件だけである", about := "検査器が健全であるという仮定のもとで述べる。自身の前提に未確認のものがある要件は、引き継ぎと報告されない。", statements := [``Flowtract.inherited_sound, ``Flowtract.unconfirmed_not_inherited] },
      { title := "表示する反例は、検査器が確認したものだけである", about := "検査器が健全であるという仮定のもとで、表示される反例は検証の対象の命題についてのもので、その証明目標は明示された前提のもとで、形式意味論の上で成り立たない。実際の実行については何も述べない。", statements := [``Flowtract.Review.refutation_sound] }],
    scope := ["差分検証と等価性検証の報告に限る。全要件の検証では、保存の項目は「不要」と報告される。"],
    limits := ["引き継ぎできないと報告された既存の要件が、成り立たないこと（確かめられていないことを表すだけである）。", "反例が実際のデータや実際の実行で起きること。", "合格が、要件の妥当性や組織としてのリリースの承認を意味すること。"],
    trust := ["検査器の健全性（CheckersSound として仮定する）。", "報告の機械可読形式への出力と、その表示（証明の外にある）。"],
    theorems := [] },
  { id := "REQ-43",
    title := "利用者が指定した 2 つの要件の集合を比べ、追加・変更・削除された命題を漏れなく示す",
    status := .partly,
    category := "要件の記述と閲覧",
    shape := .several,
    issues := ["「履歴を持たない」ことは命題ではない（過去の版を保存する構造が形式仕様に無いことによる）。"],
    purpose := "要件が変わったとき、何が追加され、何が変わり、何が消えたかを、人が見落とさずに確認できるようにする。Flowtract は履歴を持たず、利用者が指定した 2 つの要件の集合を比べる。",
    subject := "2 つの要件成果物の集合の比較（最終テーブルごと、およびテーブルに紐づかない要件）。",
    guarantees := [
      { title := "新しい集合の命題は、すべて分類される", about := "変更なし、追加、変更のいずれかである。", statements := [``Flowtract.Repository.new_classified] },
      { title := "古い集合の命題は、比較から消えない", about := "残っているか、削除として挙がる。削除が正しいかどうかは、Flowtract の外で判断する。", statements := [``Flowtract.Repository.old_classified, ``Flowtract.Catalog.removed_listed] },
      { title := "どの一覧にも挙がらない命題は、文も前提も依存も同じである", about := "", statements := [``Flowtract.Catalog.unlisted_unaffected] },
      { title := "最終テーブルの対応づけで、曖昧なものを先頭一致で決めない", about := "", statements := [``Flowtract.Catalog.diff_covers_new, ``Flowtract.Catalog.diff_covers_removed] }],
    scope := ["比較するのは、利用者が指定した 2 つの集合である。2 つ目を指定しなければ、比較は行わない。"],
    limits := ["依存の変化を検出しても、それは意味が異なることの証明ではない。", "要件の削除や変更が正しいこと。", "依存の情報を取得できないものは「影響未確認」であり、「変更なし」ではない。"],
    trust := ["識別子（ダイジェスト）が内容を一意に表すこと。", "過去の版の取り出し（Git など、Flowtract の外）。"],
    theorems := [``Flowtract.Catalog.itemChanges_nil, ``Flowtract.Catalog.itemDelta_covers, ``Flowtract.Repository.mem_removed_iff, ``Flowtract.Repository.mem_delta_iff, ``Flowtract.Repository.changed_in_delta, ``Flowtract.Repository.delta_in_new, ``Flowtract.gate_delta_complete, ``Flowtract.Catalog.change_empty_iff, ``Flowtract.Catalog.general_unlisted_unaffected, ``Flowtract.Catalog.impact_unconfirmed, ``Flowtract.Catalog.unaffected_same_dependencies, ``Flowtract.Catalog.uniqueArtifact_sound, ``Flowtract.Catalog.declChanges_complete, ``Flowtract.Catalog.textChanges_same_content, ``Flowtract.Catalog.depsOf_none, ``Flowtract.Examples.ReviewExample.comparison_shown] },
  { id := "REQ-45",
    title := "Lean に習熟していない人でも、命題が何を述べているかを、その場で必要な知識を得ながらレビューできる",
    status := .partly,
    category := "要件の記述と閲覧",
    shape := .several,
    issues := ["下の条件のうち後ろの 4 つ（数学記法の照合、記号の説明、変数と参照定義、説明文の出所）には形式命題が無い。生成器と描画の動作であり、生成物の機械検査と人のレビューで確かめる。", "数学記法の規則の表（Generator/Math.lean）は、形式仕様（Flowtract の名前空間）の外にある。規則が網羅的であること、記号の説明が規則ごとにちょうど 1 つであることを述べる命題は無い。", "形式命題のある条件は、要件カタログ（REQ-03）と同じ表示モデルについての定理に依っている。", "畳んだ表を、検査に通ったときだけ示すこと、表の入力の列挙が完全であることは、生成器の動作と生成時のカーネル検査によっており、一般の定理ではない。", "この要件の条件の文は、独立したレビューと人の判断を経ていない。"],
    purpose := "要件が正しいか、足りているかを判断するのは人であり、その人が Lean に習熟しているとは限らない。Lean の表記を読めないために、命題が何を述べているかを確かめられなければ、レビューは、形式化した者を信じることに置き換わってしまう。そこで、命題を、言葉で書かれた条件、標準的な数学の記法、記号の読み方と意味、参照している定義とともに示し、読み手がその場で必要な知識を得られるようにする。表示するものはすべて Lean の内容から機械的に導き、推測で補わない。",
    subject := "要件カタログのうち、命題の構造の表示、数学記法による式、記号の説明、変数と参照定義の表示、表。",
    guarantees := [
      { title := "表示する論理構造は、元の項をちょうど表す", about := "表示する構造から元の項を復元できる。異なる文が同じ構造で表示されることはない。構造に分けられない部分も、落とされずに残る（復元できることによる）。", statements := [``Flowtract.Catalog.toTm_ofTm, ``Flowtract.Catalog.ofTm_injective] },
      { title := "宣言は、その型と本体をちょうど表す構造で表示される", about := "参照している定義をその場で開いたときに示す内容も、この表示である。", statements := [``Flowtract.Catalog.declView_faithful] },
      { title := "読みやすい表示のほかに、省略の無い完全形があり、完全形は項を決める", about := "同じ完全形で表示される 2 つの文は同じ項を持ち、同じ完全形で表示される 2 つの宣言は同じ型と同じ本体を持つ。", statements := [``Flowtract.Catalog.statementView_complete, ``Flowtract.Catalog.declView_complete] },
      { title := "索引に挙げた要件は、どれもページを持ち、抽出できた文のそれぞれに表示がある", about := "抽出できなかった文は、欠けているものとして一覧に挙がる（diagnostics_complete、REQ-03）。", statements := [``Flowtract.Catalog.display_general] },
      { title := "畳んだ表が検査に通るのは、すべての入力が覆われ、当てはまる行がどれも元の表と同じ結果を与えるとき、かつそのときに限る", about := "検査に通らない表を示さないことは生成器の動作で、この命題の文には現れない。", statements := [``Flowtract.Table.agrees_iff] },
      { title := "数学記法の式は、表示モデルを項に読み戻し、元の項と一致したときだけ示す", about := "生成のたびに行う実行時の照合であり（Generator/Math.lean）、定理ではない。規則が当てはまらない部分は Lean の表記のまま残し、似ているだけの記号に置き換えない。形式命題は無い。", statements := [] },
      { title := "記号の説明は、変換の規則ごとに 1 つの、固定の項目である", about := "記号、読み方、意味は人が書いた固定の文である。同じ記号でも型が違えば別の規則であり、別の項目になる。式の下には、その式が使う記号だけを示す。形式命題は無い。", statements := [] },
      { title := "変数は型と有効範囲とともに示し、参照している定義は、その場で開ける", about := "ページを行き来しなくても読める。形式命題は無い。", statements := [] },
      { title := "意味や例の説明文は、Lean のドキュメントコメントに書かれたものだけを示し、推測で作らない", about := "書かれていないものは「未記載」とし、型と参照を示す。形式命題は無い。", statements := [] }],
    scope := ["Flowtract が生成する要件カタログの表示に限る。", "形式命題のある条件は、表示モデル（Lean の定義）についてのものである。式・記号の説明・変数と定義の表示は、生成器（formal/Generator）とブラウザの描画の動作である。"],
    limits := ["読み手が実際に理解できること。人が判断することであり、証明されることはない。", "説明文（記号の読み方と意味、作者が書いた題名・目的・条件の文）の言い回しが適切であること、命題と同じ意味であること。機械的には検査しない。", "ブラウザでの描画が表示モデルのとおりであること（証明の外にある）。", "数学記法の照合が及ばない部分: 規則が表示しない引数（暗黙の引数、インスタンス）は運ぶだけで、組み立て直してはいない。葉の文字列は Lean の表示器の出力である。"],
    trust := ["生成器（formal/Generator）の実行: 数学記法への変換と読み戻しの照合、表の入力の列挙とカーネル検査。", "Lean の表示器（葉の表記）。", "記号の説明を書いた人。", "コンパイルされた Lean コードの実行、表示モデルの直列化、ブラウザでの描画（MathML を含む）。"],
    theorems := [``Flowtract.Catalog.statementView_faithful, ``Flowtract.Catalog.GeneralItem.direct_or_supporting] }]

end Flowtract.Traceability
