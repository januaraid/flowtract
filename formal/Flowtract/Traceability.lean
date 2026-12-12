import Flowtract.Rejections
import Flowtract.Preservation
import Flowtract.RequirementDiff
import Flowtract.Catalog
import Flowtract.TrustBoundary
import Flowtract.Pipeline
import Flowtract.Sql.Exact
import Flowtract.Sql.CoreFns
import Flowtract.Core.Examples
import Flowtract.Sql.Examples
import Flowtract.Examples.Fixtures
import Flowtract.Examples.EndToEnd
import Flowtract.Examples.Refactoring
import Flowtract.ReviewModel
import Flowtract.Examples.Review
import Flowtract.Examples.Report
import Flowtract.Obligations
import Flowtract.Effects
import Flowtract.Examples.Interface
import Flowtract.Extract
import Flowtract.Table

/-!
# Flowtract.Traceability — requirements, their conditions and the propositions that state them

The requirement system of Flowtract after the owner's decisions of 2026-12-12
(`docs/requirements.md` v0.5 describes it for readers; this file is the source of truth).
The owner approved the **design direction**: the scope of responsibility and the structure
of purposes, goals and means (`Flowtract.Purposes`). The owner did **not** approve the
fidelity of the individual propositions to the conditions written in words, nor the
soundness of the proofs: the semantic review of the individual requirements is pending.
An independent AI review of a formalization is not a mathematical guarantee.

Every requirement names its **conditions** (field `guarantees`; "conditions to satisfy"),
each with the propositions that state it directly. A condition that no proposition states
has no statements and is shown as not formalized; its text says which kind it is: no
formal proposition written yet (「形式命題は未作成。」), left to the inspection of the
product implementation (「製品の実装の検査に委ねる。」), or left to human judgement
(「人の判断に委ねる。」). A stated proposition is not a guaranteed one: that a theorem is
listed means Lean checked a relation between definitions of the specification, not that
the requirement is right, and nothing about the product implementation.

Every name is resolved when this file is compiled, so a renamed or deleted theorem breaks
the build; `scripts/Audit.lean` additionally checks that each one is a theorem using
allowed axioms only, and prints the table.

`status` is the formalization status of the requirement (`Status`): complete if every
condition has propositions, partly if some have, not formalized if none has. A complete
requirement has at least one theorem. The status says nothing about whether the
requirement is the right one, whether the conditions are the right ones or all of them,
and nothing about the product implementation.

Purpose, subject, scope, what is not guaranteed and the trust boundaries are written in
the author's words (`docs/lean-spec-conventions.md`). These texts explain the
propositions; they are not a second source of truth, and their agreement with the
propositions is judged by review, not by proof. `theorems` are supporting and related
theorems. `shape` is the author's classification of how conditions and propositions
correspond, and `issues` are the open points of the formalization of that requirement.

Numbers that no longer appear (REQ-02, 09, 10, 15, 27, 29, 35, 36, 37, 40, 41, 42, 44) were
abolished or merged and are not reused (`docs/requirements.md` §7).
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
  /-- まだ形式化していない（形式化は可能）。 -/
  | notFormalized
  deriving DecidableEq, Repr

/-- The code of a status in the audit report. -/
def Status.code : Status → String
  | .complete => "C"
  | .partly => "P"
  | .notFormalized => "U"

/-- 要件と形式命題の対応のしかた（棚卸しによる分類）。形式化の状況とは別の観点である。
2026-12-12 の要件体系の再構成のときに実装者（AI）が付けた一次判定であり、独立レビューと
人の判断を経ていない。 -/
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
    status := .complete,
    category := "要件の記述と閲覧",
    shape := .several,
    issues := ["作成段階の構造検査（DraftOk）は、命題が 1 つ以上あることを求める。形式命題の無い条件だけを書いた段階の下書きは、問題ありと報告される。段階的な形式化（REQ-47）の出発点としてこれでよいかは、決まっていない。"],
    purpose := "要件を書くのは外部の AI と人であり、Flowtract は AI を呼ばない。Flowtract が受け持つのは、そのための材料を機械可読な形で渡すことと、できあがった下書きを機械的に検査することである。材料が足りなければ、書き手は推測で補うことになり、依存の情報が取得できないことを「依存なし」と読めば、誤った定義の上に要件を書くことになる。",
    subject := "外部の AI に渡す作業パッケージ（要件の新規作成と変更）と、要件の下書きの構造検査。",
    guarantees := [
      { title := "新しい要件の作成は、対象の指定だけで始められる", about := "既存の要件・証明・パイプラインが無くても、作業パッケージを作れる。パッケージは、対象と、定義ライブラリ（本体つき）を含む。", statements := [``Flowtract.Assist.formalize_package] },
      { title := "要件の変更では、現行の要件一式を受け取れる", about := "現行の仕様、その対象、すべての命題と前提の Lean の文、参照する定義を、作業パッケージに含める。", statements := [``Flowtract.Assist.amend_gives_current] },
      { title := "要件が依存する定義は、パッケージに入っているか、不足として報告される", about := "依存の情報を取得できないものを「依存なし」として扱わない。", statements := [``Flowtract.Assist.requirement_dependencies] },
      { title := "作業パッケージが使えるとされるのは、名指すものすべてに Lean の文が付き、依存が確定しているときだけである", about := "識別子（ダイジェスト）だけを渡しても、内容を渡したことにはならない。", statements := [``Flowtract.Assist.usable_iff] },
      { title := "作成段階の構造検査が問題を報告しないのは、下書きが構造的に健全なとき、かつそのときに限る", about := "構造的に健全とは、仕様が整っていて、対象が指定のものと一致し、命題が 1 つ以上あり、明示された前提と命題の文がどれも定義されていることである。この検査は、パイプラインも証明も必要としない。", statements := [``Flowtract.Assist.draftProblems_nil_iff] }],
    scope := ["作業の種類は、要件の新規作成、要件の変更、証明の作成、成果物の修正の 4 つである。この要件が扱うのは前の 2 つで、証明のための材料は REQ-18 が扱う。", "要件の正本は Lean の形式仕様だけである。Flowtract は、自然言語の要件文も対話の履歴も受け取らず、保存しない（受け取る構造が形式仕様に無いことによるもので、命題ではない）。", "具体例は、Lean のドキュメントコメントに任意で書く説明である。Flowtract は例を検査も管理もしない（表示は REQ-45）。"],
    limits := ["外部の AI が書いた命題が、利用者の意図した要件を正しく表していること。", "要件に不足が無いこと（要件そのものの網羅性）。", "題名・目的・条件の文などの説明と、Lean の命題の意味が一致していること。", "渡した材料が、要件を書くのに十分であること。"],
    trust := ["外部の AI の出力は、非信頼の入力として扱う。", "Lean のエラボレータ（命題の型と構造の検査）。", "依存の情報と Lean の文を、Lean の環境から読み取る処理。"],
    theorems := [``Flowtract.Assist.package_current, ``Flowtract.Assist.directives_common, ``Flowtract.Assist.verified_draft_ok] },
  { id := "REQ-03",
    title := "プロジェクトの要件の全体を、Lean に書かれたとおりに、漏れも推測もないカタログとして読める",
    status := .partly,
    category := "要件の記述と閲覧",
    shape := .several,
    issues := ["カタログのモデルは 2 つある（仕様の識別情報から作る表示と、抽出した宣言から作る表示）。2 つの関係を述べる命題は無い。", "definition_listed は、依存の探索が成功した場合だけを述べる。探索できなかった場合の表示は、この命題の結論に入っていない。", "resolve_sound は、解決された参照が一意であることだけを述べる。曖昧な参照が曖昧として表示されることは述べていない。", "説明文の無い命題がある（isChain_cons、reach_covers）。"],
    purpose := "要件が正しいか、足りているかを判断するのは人である。そのためには、プロジェクトの要件の全体を、書かれたとおりに、漏れなく読めなければならない。表示が命題を変えたり、一部を落としたり、無い情報を推測で埋めたりすれば、人は実際とは違う要件をレビューすることになる。そこで、カタログは Lean の内容だけから機械的に作り、無いものは無いと表示する。",
    subject := "Lean の仕様（命題・前提・定義とその依存）、目的のツリー、与えられた検証報告から作る、カタログの表示モデル。",
    guarantees := [
      { title := "Lean の文は書かれたとおりに表示され、表示する構造は元の項をちょうど表す", about := "ライブラリに項目がある文について、原文、ドキュメントコメント（無ければ無し）、種別がそのまま表示され、論理構造とシグネチャから元の項と型を復元できる。", statements := [``Flowtract.Catalog.statementView_faithful] },
      { title := "ライブラリに項目が無い文は、取得できないと表示し、推測しない", about := "原文、ドキュメントコメント、構造、シグネチャ、完全形はすべて「無し」、参照は空になる。", statements := [``Flowtract.Catalog.statementView_unavailable] },
      { title := "最終テーブルの仕様ごとにページがあり、そのページは仕様をそのまま載せる", about := "ページは仕様の全体、分類、与えられた結果を持つ。仕様の Lean の文は、どれもそのページにある。", statements := [``Flowtract.Catalog.page_of_artifact, ``Flowtract.Catalog.statement_on_page] },
      { title := "仕様の命題は、文と明示された前提つきで、過不足なく表示される", about := "仕様の命題はどれも、その文と、その命題に明示された前提だけを添えて表示される。表示される命題は仕様の命題だけである。表示される前提の一覧は、仕様の前提の全体と等しい。", statements := [``Flowtract.Review.proposition_shown, ``Flowtract.Review.shown_proposition, ``Flowtract.Review.assumptions_shown] },
      { title := "正常終了の義務で覆われていない事後条件は、その旨が挙げられる", about := "挙げられるのは、同じ文・同じ前提の正常終了の義務が無い事後条件であり、それ以外は挙げられない（同値）。", statements := [``Flowtract.Review.mem_notGuaranteed_success] },
      { title := "プロジェクト全体の一覧に漏れが無い", about := "プロジェクトのどの仕様についても、命題、明示された前提、覆われていない正常終了の義務が、全体の一覧に入っている。", statements := [``Flowtract.Catalog.lists_complete] },
      { title := "文が参照する名前はすべて挙げられ、解決するのは一意なときだけである", about := "参照は解決できてもできなくても一覧に載る。解決された参照は、その文の依存の中でその名前を持つただ 1 つの定義を指す。依存を探索できたときは、どの深さの依存先も定義の一覧に載る。", statements := [``Flowtract.Catalog.mem_references, ``Flowtract.Catalog.resolve_sound, ``Flowtract.Catalog.definition_listed] },
      { title := "抽出した宣言は、すべて表示される", about := "どの宣言も、属するモジュールの中か、どのモジュールにも属さないものの中に表示される。", statements := [``Flowtract.Catalog.display_complete] },
      { title := "要件に挙げた命題は、条件を直接述べる命題か、補助定理かの、どちらか一方に表示される", about := "どの命題もどちらかに表示され、補助定理として表示されるものは、条件を直接述べる命題ではない。", statements := [``Flowtract.Catalog.GeneralItem.direct_or_supporting, ``Flowtract.Catalog.GeneralItem.supporting_not_direct] },
      { title := "目的のツリーと要件の一覧に構造上の問題が報告されないなら、識別子は一意で、どの目標も根に届き、参照はただ 1 つの要件を指す", about := "構造上の問題は報告するだけで、検証の成否の条件にはしない。目的と要件のつながりが妥当かどうかは、この命題は述べない。", statements := [``Flowtract.Catalog.outline_wellformed] },
      { title := "要件の表示は、検証報告にも実装の指定にも左右されない", about := "報告と実装を与えても与えなくても、ページの分類・要件の表示・Lean の文は同じである。報告が無ければ、どのページの結果も空（検証結果は提供されていない）である。", statements := [``Flowtract.Catalog.catalog_without_results] },
      { title := "結果を「この要件とこの実装のもの」と表示するのは、対応が確認できたときだけである", about := "その報告は与えられた報告の 1 つで、最終テーブルと仕様の本文の識別子が仕様のものと一致し、実装の識別がカタログ生成時に指定されたものと一致する。実装を指定しなければ、どの結果もそう表示されない。", statements := [``Flowtract.Catalog.current_identified, ``Flowtract.Catalog.no_current_without_implementation] },
      { title := "比較は、比較対象が与えられたときだけ、与えられた 2 つの集合について行う", about := "比較対象が無ければ差分は無い。比較対象を与えても、ページは変わらない。差分の内容は REQ-43 が扱う。", statements := [``Flowtract.Catalog.catalog_without_baseline] },
      { title := "検証が成立したとき、表示される命題と前提は、証明された命題と前提である", about := "検査器が健全で、検証の実装が成立の条件を満たすという仮定のもとで、表示される命題は仕様の命題であり、表示される文と前提についての証明目標が成り立ち、その前提は同時に成り立ちうる。", statements := [``Flowtract.Review.shown_is_proved] },
      { title := "カタログは、AI・サーバー・証明を使わずに、同じ入力から同じ内容の、1 つの自己完結した HTML として生成される", about := "生成器と描画の動作である。製品の実装の検査に委ねる。", statements := [] }],
    scope := ["カタログの表示モデル（何を、どの項目に載せるか）に限る。モデルから HTML への描画は、形式命題の対象でない。", "仕様、ライブラリの項目、依存の情報、検証報告、比較対象は、与えられたものとして扱う。カタログは、実装を指定しなくても生成できる。"],
    limits := ["表示される要件が、業務上妥当であること、足りていること。", "作者が書いた題名・目的・条件の文・ドキュメントコメントが、Lean の命題と同じ意味であること。", "HTML が表示モデルのとおりに描画されること。", "与えられた検証報告の内容が正しいこと（カタログは報告を表示するだけで、検証し直さない）。", "命題が証明されていることが、目的が達成されたこと、要件が足りていることを意味すること。"],
    trust := ["Lean の環境から宣言・原文・依存を読み取る処理。", "コンパイルされた Lean コードの実行、表示モデルの直列化、HTML への描画。", "識別子（ダイジェスト）が内容を一意に表すこと。", "shown_is_proved については、検査器の健全性（証明検査器、反例と充足可能性の検査）。"],
    theorems := [``Flowtract.Catalog.declChangeKinds_nil, ``Flowtract.Catalog.conclusionChange_nil, ``Flowtract.Catalog.conclusionUnconfirmed_only_shifted, ``Flowtract.Table.agrees_iff, ``Flowtract.Table.applies_values, ``Flowtract.Table.agrees_self, ``Flowtract.Catalog.isChain_cons, ``Flowtract.Review.canonicalOf_inj, ``Flowtract.Catalog.toTm_ofTm, ``Flowtract.Catalog.ofTm_injective, ``Flowtract.Catalog.close_telescope, ``Flowtract.Reach.reach_covers, ``Flowtract.Catalog.Tm.tokens_injective, ``Flowtract.Catalog.Tm.tokens_prefix, ``Flowtract.Catalog.toTm_mkApp, ``Flowtract.Catalog.report_shown, ``Flowtract.Catalog.conclusion_from_report, ``Flowtract.Catalog.declView_references, ``Flowtract.Catalog.display_diagnostics, ``Flowtract.Catalog.diagnostics_complete, ``Flowtract.Catalog.projectOf_library, ``Flowtract.Catalog.projectOf_deps, ``Flowtract.Catalog.projectOf_general, ``Flowtract.Catalog.nameTable_get, ``Flowtract.Catalog.tableOf_get, ``Flowtract.Catalog.mem_users, ``Flowtract.Reach.reach_eq_impl, ``Flowtract.Review.success_covered_sound, ``Flowtract.Review.successCovered_iff, ``Flowtract.Review.mem_successObligations, ``Flowtract.Examples.ReviewExample.propositions_shown, ``Flowtract.Examples.ReviewExample.not_guaranteed_shown, ``Flowtract.Examples.ReviewExample.structure_shown, ``Flowtract.Examples.ReviewExample.parts_shown, ``Flowtract.Examples.ReviewExample.complete_shown, ``Flowtract.Examples.ReviewExample.doc_shown, ``Flowtract.Examples.ReviewExample.dependencies_shown, ``Flowtract.Examples.ReviewExample.dependencies_unavailable, ``Flowtract.Examples.ReviewExample.without_results, ``Flowtract.Examples.ReviewExample.with_report] },
  { id := "REQ-04",
    title := "何を検証するか（仕様・実装・証明目標）を識別し、別の仕様や別の実装について作られた証拠を、検査せずに受け付けない",
    status := .complete,
    category := "証跡と来歴",
    shape := .several,
    issues := ["別の実装の版についての証拠は、今回の版についての証拠と一緒に出されたとき、数えられないだけで、依頼は成立しうる。仕様の本文とツールの版の場合（証拠が 1 つでも違えば成立しない）とは、扱いが違う。等価性検証の other_versions_rejected は、保存の証拠のすべてが別の版の組を宣言している場合を述べる（保存の証拠はどれも同じ 1 つの命題についてのものである）。", "識別子（ダイジェスト）を、仕様の本文やコンパイル成果物から計算する処理は、形式化していない。"],
    purpose := "証明は、特定の仕様、特定の実装についてのものである。別の仕様や別の実装に対して作られた証拠を、今回の結果として受け付けると、検証していないものが証明済みになる。以前の検証の結果を持ち越す場合も同じである。そこで、検証する仕様・実装・証明目標を識別し、証拠が今回の検証のものであることを確かめる。証拠に書かれた記録を信じるのではなく、毎回、今回生成した証明目標に対して検査する。",
    subject := "検証の依頼（仕様、実装、証拠）と、証拠が宣言する証明目標および来歴の記録（仕様の本文の識別子、ツールの版）との照合。",
    guarantees := [
      { title := "証明目標は、種類・対象・実装の版・命題の文・前提を決める", about := "2 つの証明目標が同じなら、これらはすべて同じである。どれか 1 つでも違えば、別の証明目標である。", statements := [``Flowtract.genGoal_inj] },
      { title := "別の仕様の本文、または別のツールの版に対して作られた証拠を 1 つでも含む依頼は、検証が成立しない", about := "黙って無視するのではなく、依頼の全体を成立させない。等価性検証の保存の証拠についても同じである。", statements := [``Flowtract.stale_spec_rejected, ``Flowtract.stale_tools_rejected, ``Flowtract.stale_preservation_rejected] },
      { title := "別の実装の版についての証拠だけでは、検証は成立しない", about := "ある命題について、その命題に出された証拠のどれもが、今回の実装の版と違う版についての証明目標を宣言しているなら、成立しない（ほかの命題への証拠が今回の版のものであっても同じである）。等価性検証では、新旧の版の組について同じである。以前の検証の結果は持ち越せない。", statements := [``Flowtract.stale_rejected, ``Flowtract.other_versions_rejected] },
      { title := "検証が成立したなら、仕様のどの命題にも、今回の検証の来歴を持ち、今回生成される証明目標を宣言する証拠がある", about := "その証拠が使う前提は、命題に明示された前提に含まれる。証明目標も来歴も、証明を作る側は選べない。", statements := [``Flowtract.proved_evidence_bound] },
      { title := "依頼の仕様の内容が、入力の仕様の本文から読み取ったものと違えば、検証は成立しない", about := "仕様の本文の識別子と対象から読み取った内容（命題、明示された前提、形式命題の無い条件）と、依頼の仕様が一致しなければならない。読み取れない場合も成立しない。同じ識別子を名乗りながら、命題を減らした仕様や前提を変えた仕様では成立しない（REQ-24）。等価性検証の仕様についても同じである。読み取りが本文を忠実に読むことは、信頼境界である。", statements := [``Flowtract.spec_difference_rejected, ``Flowtract.unread_spec_rejected, ``Flowtract.equiv_spec_difference_rejected] },
      { title := "証拠の来歴の記録を書き換えても、証明の判定は変わらない", about := "成立は、記録ではなく、生成した証明目標に対する検査で決まる。記録を書き換えるだけでは、証明されていない命題を成立させられない。", statements := [``Flowtract.verdict_ignores_binding, ``Flowtract.presVerdict_ignores_binding, ``Flowtract.rebinding_cannot_forge] }],
    scope := ["証明の証拠と、等価性検証の保存の証拠についての照合に限る。", "仕様と実装は、識別子（ダイジェスト）と版の記録で識別する。版は識別するだけで、登録も管理もしない。", "実装の識別に含まれるコンパイル成果物・依存閉包・実行設定が、実際に読み取ったものと一致することは、REQ-06 と REQ-26 が扱う。検証結果の側の来歴は、REQ-14 が扱う。"],
    limits := ["来歴の合う証明そのものの正しさ（証明検査器が確認する。REQ-08、REQ-13）。", "入力として与えられた仕様が、利用者の意図したものであること。", "だれが承認したか、承認が有効かどうか（Flowtract は扱わない）。"],
    trust := ["識別子（ダイジェスト）が内容を一意に表すこと（SHA-256 の衝突耐性）。", "仕様の本文とコンパイル成果物から、識別子を計算する処理。", "仕様の本文から、命題・明示された前提・形式命題の無い条件を読み取る処理（Checkers.spec、Checkers.equivSpec）。", "ツールの版の記録が、実際に使われたツールを正しく表していること。"],
    theorems := [``Flowtract.bindingsOk_iff] },
  { id := "REQ-05",
    title := "コマンドラインの入力は、整ったものだけを与えられたとおりに受け付け、曖昧な入力を推測で補わない",
    status := .complete,
    category := "入力と対応範囲",
    shape := .several,
    issues := ["必須のオプションの欠落と、受け付けない値の拒否は、parse_ok_iff の「整った呼び出し」の定義（WellFormed）に含まれており、個別の命題にはなっていない。", "resolveTarget_unique の説明文は「曖昧な名前はすべての候補とともに報告する」と書くが、命題が述べるのは、受け付けるのは候補がちょうど 1 つのときに限るということだけである。", "describe_complete（コマンドラインの自己記述）は、外部の AI 向けの作業インターフェースに関係する補助定理である。"],
    purpose := "入力が曖昧なときにツールが推測で補うと、利用者が意図したものとは別の対象を検証して、成立と報告するおそれがある。そこで、コマンドラインの入力は、整っているものだけを与えられたとおりに受け付け、未知・重複・欠落・曖昧な入力は拒否する。Flowtract は Git を操作しないので、検証する版の選択、ソースの取得、コンパイルは利用者か CI が行い、その結果のコンパイル成果物を明示的に指定する。",
    subject := "コマンドラインの操作とオプションの解釈、および検証対象の名前の解決。",
    guarantees := [
      { title := "受け付けるのは整った入力だけで、受け付けた内容は与えられたとおりである", about := "操作の語が操作の名前であり、どのオプションの名前もオプションの名前であり、呼び出しが整っている（その操作のオプションだけ、重複なし、必須のものがそろい、値が受け付けられる）とき、かつそのときに限り、受け付ける。", statements := [``Flowtract.Cli.parse_ok_iff] },
      { title := "未知の操作と未知のオプションは拒否する", about := "未知のオプションは、どの位置にあっても拒否する。", statements := [``Flowtract.Cli.unknown_operation_rejected, ``Flowtract.Cli.unknown_option_rejected] },
      { title := "受け付けた呼び出しでは、1 つのオプションの値は 1 つである", about := "同じオプションが 2 回あるときに、後のものを採るという扱いをしない。", statements := [``Flowtract.Cli.value_unique] },
      { title := "検証対象の名前は、ちょうど 1 つのノードを指すときだけ受け付ける", about := "候補が無い名前と、候補が複数ある名前は受け付けない。優先順位で 1 つを選ぶことをしない。", statements := [``Flowtract.Cli.resolveTarget_unique] },
      { title := "要件検証は現行のコンパイル成果物だけを受け取り、等価性検証は新旧のコンパイル成果物を明示的に受け取る", about := "受け付けた要件検証の呼び出しは project を持ち、old-project も new-project も持たない。受け付けた等価性検証の呼び出しは old-project と new-project を持ち、project を持たない。", statements := [``Flowtract.Cli.compiled_artifacts_named] }],
    scope := ["コマンドラインの操作の語とオプションの列の解釈、依存グラフの中での対象の名前の解決に限る。", "操作は describe、instruct、check、verify、equiv、docs、docs-site の 7 つである。", "フレームワーク・SQL 方言・実行エンジンの指定は REQ-21、資源の上限の指定は REQ-28 が扱う。"],
    limits := ["指定されたパスやファイルが実在し、読めること。", "利用者が指定した対象が、意図したテーブルであること。", "利用者が指定したコンパイル成果物が、意図した版のものであること（版の選択とコンパイルは、Flowtract の外で行う）。"],
    trust := ["シェルと OS が渡す引数を、操作の語とオプションの列に分ける処理。", "依存グラフが、コンパイル済みの成果物を正しく表していること（REQ-06）。"],
    theorems := [``Flowtract.Cli.describe_complete, ``Flowtract.Obligations.parse_refines, ``Flowtract.Examples.Interface.verify_accepted, ``Flowtract.Examples.Interface.defects_rejected] },
  { id := "REQ-06",
    title := "検証対象の SQL と依存関係を、公式 CLI のコンパイル済み成果物から、欠落や不一致を補修せずに取り込む",
    status := .complete,
    category := "入力と対応範囲",
    shape := .several,
    issues := ["公式の成果物から抽出結果（Extraction）を作る処理は形式化していない。形式仕様が述べるのは、抽出結果を受け取ったあとの検査である。", "何が未解決・不一致だったかを報告することは、この要件の命題では述べていない（述べているのは、受け付けないことである）。", "実行設定は、意味論の版・書き込みが不可分であること・SQL 方言・実行エンジンとしてだけ扱う。実行設定のそれ以外の内容を述べる命題は無い。", "検証の成立についての命題は、rejected_artifact_blocks_verification を除いて、「検証の実装が成立の条件を満たすなら」（VerifySound）という形である。参照定義がこれを満たすことは verify_isSound が述べる（REQ-08 の補助定理）。"],
    purpose := "最終テーブルの内容は、それが依存するすべてのテーブルと SQL で決まる。依存の一部が欠けていたり、別の版のものだったりすると、証明は実際のパイプラインとは別のものについての証明になる。そこで、フレームワークの公式 CLI が出力したコンパイル済みの成果物から依存を取り込み、欠落・未解決・不一致があれば補修せずに拒否する。",
    subject := "コンパイル済みの成果物から抽出した内容、それを共通の依存グラフにする正規化、最終テーブルからの依存閉包の検査、検証での照合。",
    guarantees := [
      { title := "抽出した内容は、整合しているときだけ受け付け、補修しない", about := "受け付けるのは整合している場合に限り、そのときのグラフは抽出した内容そのものから作ったグラフである（同値）。", statements := [``Flowtract.Adapter.normalize_ok_iff] },
      { title := "コンパイル済み SQL の無いノードと、行き先の無い依存は拒否する", about := "宣言された依存が、ノードでもソースでもないときは受け付けない。", statements := [``Flowtract.Adapter.missing_sql_rejected, ``Flowtract.Adapter.dangling_dependency_rejected] },
      { title := "依存閉包の検査に通ったなら、推移的な依存に漏れ・循環・曖昧さが無い", about := "最終テーブルから到達できるノードは、すべて閉包かソースに含まれ、循環の上に無い。閉包の各ノードの SQL の参照はちょうど 1 つの対象に解決され、宣言された依存に含まれる（自己参照は増分更新の状態としてだけ許す）。ノードの名前は重複しない。", statements := [``Flowtract.Dependency.checkClosure_closed, ``Flowtract.Dependency.checkClosure_acyclic, ``Flowtract.Dependency.checkClosure_refs, ``Flowtract.Dependency.checkClosure_unique_names] },
      { title := "検証が成立したなら、その実装のコンパイル済みのグラフと実行設定が読まれ、閉包が検査され、実装の識別に結びついている", about := "あわせて、実行設定が対応している意味論の版・不可分な書き込み・対応している SQL 方言と実行エンジンを示し、閉包のどのノードも対応している種類である。", statements := [``Flowtract.verify_version_sound] },
      { title := "グラフを読めない成果物、閉包の識別子が合わない依頼、欠落または拒否された成果物では、検証が成立しない", about := "", statements := [``Flowtract.missing_graph_rejected, ``Flowtract.closure_mismatch_rejected, ``Flowtract.Adapter.rejected_artifact_blocks_verification] }],
    scope := ["フレームワークの公式 CLI が出力したコンパイル済みの成果物から抽出した内容を入力とする。Flowtract はプロジェクトのソースを読まず、コンパイラを実行しない。", "抽出のあとの処理（正規化、閉包の検査、検証での照合）に限る。"],
    limits := ["アダプターが成果物を忠実に抽出すること（抽出結果が成果物の内容と一致すること）。", "コンパイル済みの成果物が、フレームワークが実際に実行する内容と一致すること。", "SQL の中の参照を見つける処理が、すべての参照を見つけること。", "実行設定の内容が、実際の実行環境の設定と一致すること。"],
    trust := ["フレームワーク（Dataform・dbt）の公式 CLI と、その成果物の形式。", "フレームワークごとのアダプターによる抽出（成果物の形式に照らしたレビューと適合テストで確かめる）。", "コンパイル済み SQL の構文解析と名前解決。", "識別子（ダイジェスト）が内容を一意に表すこと。"],
    theorems := [``Flowtract.versionOk_iff, ``Flowtract.Adapter.normalize_nodes, ``Flowtract.Examples.Interface.extraction_accepted] },
  { id := "REQ-07",
    title := "SQL を証明の対象である中間表現に変換しても、SQL の意味と型が変わらない",
    status := .complete,
    category := "SQL の意味論",
    shape := .several,
    issues := ["一部の命題は節の暗黙の変数（env、g、r、s）に依っており、文だけでは何についての主張か読み取りにくい。"],
    purpose := "証明の対象は、SQL そのものではなく、SQL を変換した中間表現である。変換が意味を変えていれば、証明は実際のパイプラインについて何も言わない。そこで、変換が SQL の形式意味論を保存することを証明し、対応していない構文は変換せずに拒否する。",
    subject := "SQL の式・クエリ・パイプライン（DAG）から中間表現への変換、および式の型検査。",
    guarantees := [
      { title := "変換は意味を保存する", about := "変換に成功したクエリとパイプラインは、どの入力に対しても、変換の前後で許される結果が同じである。", statements := [``Flowtract.Sql.lowerQ_sound, ``Flowtract.Pipeline.dagLowering_sound] },
      { title := "対応していない呼び出しは変換されない", about := "近似や推測で置き換えず、変換を失敗させる。", statements := [``Flowtract.Sql.lowerE_supported] },
      { title := "型検査は健全で、変換は型を保つ", about := "", statements := [``Flowtract.Sql.Expr.type_sound, ``Flowtract.Sql.lowerE_typeOf] },
      { title := "検証が扱う意味論は、変換された依存閉包の意味論である", about := "検査器が健全で、検証が成立したとき、証明目標が対象とする実装の意味論は、依存閉包の SQL の意味論であり、その閉包は変換でき、変換の前後で意味論は一致する。", statements := [``Flowtract.verify_semantics_lowered] }],
    scope := ["形式化済みの構文と、関数レジストリに登録された関数・シグネチャに限る。", "順序に依存するクエリ（ORDER BY・LIMIT）と増分更新は、未対応として拒否する（REQ-31）。"],
    limits := ["SQL の形式意味論が、GoogleSQL の実際の仕様を正しく記述していること。", "BigQuery の実際の実行が、形式意味論のとおりであること。"],
    trust := ["BigQuery のエンジンが形式意味論に適合すること（TrustBoundary.EngineConformance）。", "コンパイル済み SQL の構文解析と名前解決。"],
    theorems := [``Flowtract.Sql.lowerE_iff, ``Flowtract.Sql.Expr.type_progress, ``Flowtract.Sql.Expr.exact_sem, ``Flowtract.Sql.lowerQ_fails, ``Flowtract.Sql.Examples.badLower_unsound, ``Flowtract.Pipeline.stepExact_schema, ``Flowtract.Sql.Registry.apply_typed, ``Flowtract.Sql.Registry.apply_total, ``Flowtract.Sql.core_consistent, ``Flowtract.Sql.core_includesCore, ``Flowtract.Sql.conn_sem, ``Flowtract.Sql.Registry.apply_eager, ``Flowtract.Sql.Registry.apply_form, ``Flowtract.Sql.SigSpec.exactFn_spec, ``Flowtract.Sql.lowerCore_fails, ``Flowtract.Sql.exact_sem, ``Flowtract.Sql.success_of_rowFun, ``Flowtract.Sql.safe_no_caught_error, ``Flowtract.Sql.safe_uncaught_remains, ``Flowtract.Sql.safe_success, ``Flowtract.Sql.safe_arg_error, ``Flowtract.Sql.safe_abs_min, ``Flowtract.endToEnd_partial, ``Flowtract.endToEnd_total] },
  { id := "REQ-08",
    title := "証明する目標は要件から機械的に生成し、命題を弱めた証明や、仕様に明示されていない前提を使った証明ではなく、その目標の証明だけを証明済みと判定する",
    status := .complete,
    category := "証明と判定",
    shape := .several,
    issues := ["カーネルによる再確認は、検査器の結果（真偽）として現れるだけである。その結果が正しいことは、検査器の健全性という仮定（CheckersSound）であり、証明されていない。", "「すべての許容入力に対して」という内容は、生成される証明目標の意味（Goal.denote）の定義に含まれており、ここに挙がる命題の文からは直接には読み取れない。", "unstated_assumption_not_proved は判定の分類についての命題で、「明示された前提だけを使ったか」を真偽の値として受け取る。その値が実際の前提の集合から計算されることは、定義（observeWith、withinStated）によっている。"],
    purpose := "テストは、試した入力についてしか何も言えない。前提を満たすすべての入力について要件が成り立つことを確かめるには、証明が要る。ただし、証明を書く人や AI が、証明しやすい別の命題にすり替えたり、仕様に無い前提を足したりできるなら、証明済みという結果は意味を持たない。そこで、何を証明するかは Flowtract が要件から生成し、証明済みは、仕様に明示された前提のもとでその目標が成り立つことだけを意味するものとする。",
    subject := "仕様の命題ごとに生成する証明目標と、証拠に対する「証明済み」の判定。",
    guarantees := [
      { title := "証明済みと判定されたなら、生成された証明目標が成り立ち、明示された前提は同時に成り立ちうる", about := "検査器が健全であるという仮定のもとで成り立つ。目標は、その命題に明示された前提のもとで生成されたものである。検証が成立した依頼では、仕様のどの命題についてもこれが成り立つ。", statements := [``Flowtract.proved_semantics, ``Flowtract.verify_semantic_sound] },
      { title := "証明する目標は生成されたものであり、証明する側は選べない", about := "証明済みなら、証拠が宣言する目標は、明示された前提の一部を使って生成された目標と一致する。宣言した目標が生成された目標と少しでも違う証明（たとえば命題を弱めた証明）は、エラーと判定される。", statements := [``Flowtract.proved_goal_generated, ``Flowtract.substitution_error] },
      { title := "ある命題について、生成された目標を宣言する証拠が 1 つも無ければ、検証は成立しない", about := "", statements := [``Flowtract.substitution_rejected] },
      { title := "仕様が明示していない前提を使った証明は、証明済みと判定しない", about := "ほかの検査の結果（命題の一致、カーネルと監査、充足可能性）がどうであっても、証明済みにはならない。前提の追加は、仕様の変更として行う。", statements := [``Flowtract.unstated_assumption_not_proved] },
      { title := "証明を提出しても、何を証明するか（仕様・実装・対象）は変わらない", about := "要件検証でも等価性検証でも同じである。", statements := [``Flowtract.Assist.proof_keeps_requirement] }],
    scope := ["証明の証拠に対する判定の意味に限る。証明の探索と作成は外部（人と外部の AI）の作業である。", "対象は、形式意味論を持つ依存閉包についての証明目標である。", "検証のたびに、すべての証明を、今回生成した証明目標に対して検査する。過去の検証結果は引き継がない。"],
    limits := ["証明が見つかること（見つからなければ未証明になる）。", "要件の命題が、業務上の意図を正しく表していること。", "形式意味論が、BigQuery の実際の実行と一致すること。", "明示された前提が、実際のデータで成り立つこと（外部で確かめる。報告は REQ-16）。"],
    trust := ["Lean のカーネルと、独立した証明検査器（検査器の健全性は仮定である）。", "公理の監査（許可された公理だけに依ることの確認）。", "充足可能性の証人の検査。"],
    theorems := [``Flowtract.verify_isSound, ``Flowtract.classify_conditional_iff, ``Flowtract.type_mismatch_rejected, ``Flowtract.denote_weaken, ``Flowtract.correct_of_stronger_assumptions, ``Flowtract.observeWith_proved, ``Flowtract.Examples.EndToEnd.pipeline_correct, ``Flowtract.Examples.EndToEnd.c_sound, ``Flowtract.Examples.EndToEnd.real_run_correct, ``Flowtract.Examples.EndToEnd.assumption_needed] },
  { id := "REQ-11",
    title := "要件が成り立たないとき、検査器が確認した反例だけを、形式モデル上の反例として示す",
    status := .partly,
    category := "証明と判定",
    shape := .several,
    issues := ["表示する反例の中身（具体的な入力と結果）が何であるかを述べる命題は無い。現行の形式仕様は、反例を、検査器が確認した証人の識別子として持つだけである。", "説明文の無い命題がある（conflict_implies_unsound、conflicting_evidence_rejected）。"],
    purpose := "要件が成り立たないときに「証明できなかった」としか分からなければ、直すべきものが SQL なのか、要件なのか、前提なのかが分からない。一方、確かめていない反例を示すと、正しい実装を誤りと報告することになる。そこで、反例として示すのは検査器が確認したものだけとし、それが形式モデル上の反例であって、実データで見つかった違反ではないことを明示する。",
    subject := "証拠として出された反例の検査、「反証」の判定、反例の表示。",
    guarantees := [
      { title := "反例が無いことと、要件が成り立つことは同じである", about := "事後条件の反例は、前提を満たす入力に対する成功結果で事後条件に反するもの。正常終了の反例は、前提を満たす入力で、失敗しうる、終わらないことがある、または成功結果が無いもの。", statements := [``Flowtract.partialCorrect_iff_no_postViolation, ``Flowtract.totalSuccess_iff_no_successViolation] },
      { title := "反証と判定するのは、反例が検査に通ったときだけである", about := "検査に通らなかった反例は、反例ありとして示されない。探索の失敗と時間切れも、反証にならない（REQ-12）。", statements := [``Flowtract.classify_refuted_iff, ``Flowtract.unvalidated_counterexample_not_refuted] },
      { title := "表示する反例は、検査器が確認したものであり、形式意味論のもとで目標が偽である", about := "検査器が健全であるという仮定のもとで、表示される命題・前提・対象・依存閉包は検証した実装のものであり、実装の版は検査済みで、依存閉包は対応範囲内にあって形式意味論を持ち、命題の文は対象テーブルに合い、明示された前提のもとで生成された目標は成り立たない。そのとき、検証した版のパイプラインの形式意味論のもとで、事後条件の命題なら部分正当性が、正常終了の命題なら正常終了が、成り立たない。文が定義されていないだけ、版が検査されていないだけでは、反例にならない。", statements := [``Flowtract.Review.refutation_sound, ``Flowtract.refuted_semantics] },
      { title := "検査に通った反例は、漏れなく表示される", about := "仕様の命題について反証と判定された証拠があれば、その命題の反例が表示される。", statements := [``Flowtract.Review.refutation_complete] },
      { title := "反例は形式モデル上のものとして表示し、実環境で再現できるとは表示しない", about := "反例の表示は、最小であるかどうかを表す項目を持たない（定義の形による）。", statements := [``Flowtract.Review.refutation_formal_only] },
      { title := "確認済みの反例がある命題を含む依頼は、検証が成立しない", about := "同じ命題は、前提の矛盾が示された証拠がある場合もあわせて述べている（REQ-25）。", statements := [``Flowtract.conflicting_evidence_rejected] },
      { title := "検査に通った反例は、可能な限り、仮想の入力テーブル・出力テーブル・成り立たなかった条件として示す", about := "反例を作るのは外部の AI か人で、Flowtract は検査する。原因の分析や解釈は行わない。形式命題は未作成。", statements := [] }],
    scope := ["証拠として出された反例の検査と表示に限る。反例を探すのは外部の作業である。", "形式意味論を持つ依存閉包についての反例に限る。"],
    limits := ["反例が存在するときに、それが見つかること。", "反例が、実際のデータや実環境で起こること。", "反例が最小であること、原因を示していること。", "反例が示されていないことが、要件が成り立つことを意味すること（探索の失敗は未証明である）。"],
    trust := ["反例の検査器（確認された反例のもとで目標が偽であること。健全性は仮定である）。", "形式意味論が BigQuery の実際の実行と一致すること。"],
    theorems := [``Flowtract.conflict_implies_unsound, ``Flowtract.Review.requirementVerdict_refuted, ``Flowtract.observeWith_refuted] },
  { id := "REQ-12",
    title := "形式化された条件ごとの結果を、証明済み・未証明・反例ありのいずれかとして示し、未証明の理由と処理の失敗を、反例と取り違えない形で別に示す",
    status := .complete,
    category := "証明と判定",
    shape := .several,
    issues := ["結果と理由は「検査器が確かめたこと」（Observation）から決まる。その内容が証拠から正しく計算されることは、定義（observeWith）によっており、この要件の命題では述べていない。", "未証明の理由「不明」は、時間切れ、探索の打ち切り、充足可能性の未確認を区別しない。理由「エラー」は、証明目標の不一致、検査や監査の失敗、確認できない反例、ツールの失敗を区別しない。"],
    purpose := "「証明できた」「反例がある」「どちらとも言えない」は、利用者が次にすべきことがそれぞれ違う。前提つきの証明を無条件の証明として示したり、道具の失敗や時間切れを要件違反として示したりすると、利用者は結果を取り違える。そこで、利用者に示す結果を証明済み・未証明・反例ありの 3 つとし、未証明には必ず理由を付け、技術的な失敗が証明済みにも反例ありにもならないようにする。",
    subject := "検査器が 1 つの証拠について確かめたことから決まる判定と結果、および命題ごとの結果と未証明の理由。",
    guarantees := [
      { title := "結果が「証明済み」になるのは、判定が証明済みのときだけである", about := "判定が証明済みになるのは、宣言した目標が生成された証明目標と一致し、カーネルの再確認と監査に通り、使った前提が明示された前提の範囲内で、明示された前提の充足可能性が確認され、使った前提が矛盾していない証明のとき、かつそのときに限る。仕様に無い前提を使った条件つきの証明は、証明済みとして示されない。", statements := [``Flowtract.result_proved_iff, ``Flowtract.classify_proved_iff] },
      { title := "結果が「反例あり」になるのは、判定が反証のときだけである", about := "反証と判定される場合は REQ-11 が扱う。", statements := [``Flowtract.result_refuted_iff] },
      { title := "未証明の結果には必ず理由があり、理由があるのは未証明の結果だけである", about := "証拠 1 件への判定から決まる理由は、明示されていない前提の使用、前提の矛盾、不明、対応範囲外、エラーのいずれかである。「証拠なし」と「証拠の食い違い」は、命題に出された証拠の全体から決まる。「入力が使えない」は、証拠を見る前の検査（実装の識別、命題の文と対象テーブルの対応）から決まる。", statements := [``Flowtract.reason_some_iff, ``Flowtract.Verdict.reason_of_evidence, ``Flowtract.rowReasons_nil_iff] },
      { title := "技術的な失敗、対応範囲外、時間切れ、探索の打ち切りは、証明済みにも反例ありにもならない", about := "結果は必ず未証明である。命題に出された証拠がどれもそのいずれかである場合（証拠が 1 件も無い場合を含む）も、その命題の結果は未証明である。", statements := [``Flowtract.failure_not_decisive, ``Flowtract.search_failure_unknown, ``Flowtract.failure_row_notProved] },
      { title := "命題の結果が「証明済み」「反例あり」になる条件は、決まっている", about := "証明済みは、実装の版が検査済みで（識別が整合し、実行設定が対応範囲内）、依存閉包が対応範囲内で、命題の文が対象テーブルに対して定義され列の型が合い、検査を通った証明があり、確認済みの反例も前提の矛盾も無いとき、かつそのときに限る。反例ありは、同じ 3 つのことが成り立ち、確認済みの反例があり、検査を通った証明が無いとき、かつそのときに限る。版が検査済みでない、または文が対象に合わない命題は、証拠が何であっても、証明済みにも反例ありにもならない。", statements := [``Flowtract.rowResult_proved_iff, ``Flowtract.rowResult_refuted_iff] },
      { title := "未証明の理由「証拠なし」「証拠の食い違い」「対応範囲外」「入力が使えない」は、決まった場合にだけ挙がる", about := "証拠なしは、命題の検証が形式意味論の中で行え（版が検査済み、依存閉包が対応範囲内、文が対象に合う）、その命題への証拠が 1 件も出されていないとき。証拠の食い違いは、同じく検証が行え、検査を通った証明と、確認済みの反例または前提の矛盾の両方が出されているとき（いずれも同値）。実装の識別は使えるが、実行設定または依存閉包が対応範囲外なら、どの命題も未証明で、理由は対応範囲外だけである。実装の識別が使えないなら、どの命題も未証明で、理由は「入力が使えない」だけである。証拠を見る前の検査で理由が決まった命題の行は、その理由だけを持つ。", statements := [``Flowtract.rowReasons_noEvidence_iff, ``Flowtract.rowReasons_conflicting_iff, ``Flowtract.rowOutcome_unsupported, ``Flowtract.rowOutcome_unusable, ``Flowtract.rowOutcome_gated] },
      { title := "「証明済み」「反例あり」とされた命題は、形式モデルの上でそのとおりである", about := "検査器が健全であるという仮定のもとで述べる。証明済みなら、生成された証明目標は明示された前提のもとで成り立ち、その前提は同時に成り立ちうる。反例ありなら、生成された証明目標は明示された前提のもとで偽であり、命題の文は対象テーブルについて定義され、検証した版のパイプラインの形式意味論のもとで、事後条件の命題なら部分正当性が、正常終了の命題なら正常終了が、成り立たない。どちらの場合も、実装の版は検査済みで、依存閉包は対応範囲内にある。実データについては何も述べない。", statements := [``Flowtract.rowResult_proved_sound, ``Flowtract.rowResult_refuted_sound, ``Flowtract.rowResult_refuted_real] }],
    scope := ["証拠 1 件への判定と、命題ごとの結果・理由に限る。報告の全体は REQ-16、終了コードは REQ-17 が扱う。", "内部の判定は 7 種類（証明済み、条件つき、前提の矛盾、反証、不明、対応範囲外、エラー）で、利用者に示す結果はそれを 3 つにまとめたものである。", "総合評価や成熟度の評価は出さない（報告のモデルにその項目が無いことによるもので、命題ではない）。"],
    limits := ["検査器が確かめた内容そのものの正しさ。", "結果が、利用者に取り違えなく表示されること（画面と出力は証明の外にある）。", "未証明の命題が、時間を延ばせば証明できること、あるいはできないこと。"],
    trust := ["証明検査器、公理の監査、反例の検査器、充足可能性の検査器の結果。"],
    theorems := [``Flowtract.provedNoConflict_hasVerdict] },
  { id := "REQ-13",
    title := "不完全な証明と、許可されていない公理に依る証明を、証明済みと判定しない",
    status := .partly,
    category := "証明と判定",
    shape := .unclear,
    issues := ["形式命題が述べるのは「カーネルの再確認か監査に通らなかったという結果を受け取ったら、証明済みにしない」ことである。監査が何を調べるか（不完全な証明、許可されていない公理）は形式化していない。", "カーネルの再確認と監査の結果は、判定の分類では 1 つの真偽の値にまとめて扱っており、どちらが失敗したかは区別しない。", "許可する公理の一覧は、形式仕様の命題には現れない。"],
    purpose := "Lean では、証明を途中で省略したり、勝手な公理を足したりしても、見かけの上では定理が通る。そのような証明を受け付けると、何も証明されていないのに証明済みになる。そこで、証明を独立に検査し、不完全な証明と、許可されていない公理に依る証明を、証明済みにしない。",
    subject := "証明の証拠に対する、カーネルの再確認と公理の監査の結果の扱い。",
    guarantees := [
      { title := "カーネルの再確認か監査に通らなかった証明は、エラーと判定し、証明済みにしない", about := "ほかの条件（前提の範囲、充足可能性）がどうであっても、エラーになる。証明済みになるのは、再確認と監査に通った証明だけである。1 つ目の命題は、宣言した目標が一致しない証明がエラーになることもあわせて述べている。", statements := [``Flowtract.mismatch_or_audit_failure_error, ``Flowtract.classify_proved_iff] },
      { title := "監査は、不完全な証明（省略を含む証明）と、許可されていない公理への依存を見つける", about := "監査の中身は形式仕様に現れず、検査器の結果として受け取る。製品の実装の検査に委ねる。", statements := [] }],
    scope := ["形式命題のある条件は、監査の結果を受け取ったあとの判定に限る。"],
    limits := ["許可された公理の一覧が妥当であること。", "証明検査器そのものに誤りが無いこと。"],
    trust := ["Lean のカーネルと、独立した証明検査器。", "公理の依存を調べる監査の処理と、許可する公理の一覧。"],
    theorems := [] },
  { id := "REQ-14",
    title := "検証結果は、実際に検証した仕様・実装・ツールの版に結びつき、報告は、何についての結果かを特定する情報を持つ",
    status := .complete,
    category := "証跡と来歴",
    shape := .several,
    issues := ["実行設定・意味論の版・依存閉包は、実装の識別（ImplIdentity）の項目として報告に入る。項目ごとの命題にはなっていない。", "報告の保管、改ざんの防止、履歴の管理は、Flowtract の責務でない。"],
    purpose := "検証の結果は、どの仕様の本文、どの SQL と依存関係、どの実行設定、どのツールで得たものかが分からなければ、使えない。別の対象についての結果と取り違えられると、検証していないものが検証済みとして扱われる。そこで、報告に、検証した対象を特定する情報を持たせ、成立した報告が依った証拠が、報告に書かれた仕様とツールのものであるようにする。",
    subject := "検証報告（要件検証と等価性検証）に書かれる識別情報と、報告される証拠の来歴。",
    guarantees := [
      { title := "要件検証の報告は、何についての報告かを特定する", about := "対象、仕様の本文の識別子、実装の識別の全体（リビジョン、コンパイル済み成果物、依存閉包、実行設定、意味論の版、ツールの版）が、依頼のものと一致する。", statements := [``Flowtract.report_identifies] },
      { title := "成立した報告では、使われた証拠はすべて、報告に書かれた仕様の本文とツールの版に対して作られている", about := "", statements := [``Flowtract.established_report_bound] },
      { title := "提示された証拠は、どれも、来歴が今回の検証のものかどうかとともに報告される", about := "仕様の命題に当たる証拠は、証拠の成果物、来歴の記録、検証の報告が使うのと同じ判定とともに、その命題の行に示される。仕様のどの命題にも当たらない証拠は、どの命題にも当たらなかった証拠の一覧に、成果物と来歴の記録とともに挙がる。提示された証拠が、報告から黙って消えることはない。", statements := [``Flowtract.attempt_reported, ``Flowtract.evidence_reported, ``Flowtract.unmatched_matches_none] },
      { title := "等価性検証の報告は、何と何を比べたかを特定する", about := "対象、仕様の本文の識別子、新旧の版の識別情報の全体、ツールの版、保存の命題、観測範囲、明示された前提が、依頼のものと一致する。", statements := [``Flowtract.equivReport_identifies] }],
    scope := ["検証報告に限る。証拠を受け付けるかどうかの照合は REQ-04 が扱う。", "結びつきは、識別子（ダイジェスト）と版の記録の一致として扱う。版は識別するだけで、登録も管理もしない。", "カタログが、与えられた報告を何についてのものとして表示するかは、REQ-03 が扱う。"],
    limits := ["識別子が指す内容（SQL、仕様、成果物）そのものの正しさ。", "報告と証拠の保管、改ざんの防止、履歴の管理。", "報告に書かれたツールの版で、実際に検査が行われたこと。"],
    trust := ["識別子（ダイジェスト）が内容を一意に表すこと（SHA-256 の衝突耐性）。", "ツールの版の記録が、実際に使われたツールを正しく表していること。", "仕様の本文の識別子の計算（ファイルの読み取りを含む。証明の外にある）。", "コンパイル済み成果物から依存閉包と実行設定を読み取る処理（フレームワークの CLI とアダプター）。"],
    theorems := [] },
  { id := "REQ-16",
    title := "何が証明され、何が証明されておらず、何に反例があり、どの条件が形式化されておらず、どの前提に依るかを、検証の成否と食い違わない報告で把握できる",
    status := .partly,
    category := "報告と CI",
    shape := .several,
    issues := ["現行の報告は、仕様が明示した前提を、すべて「外部で確かめるべき前提」として挙げる。形式証明によって成立が確かめられた前提（たとえば上流の証明から導かれるもの）を区別する項目は無い。", "機械可読な出力（JSON）への書き出しは形式化していない。あるのは報告の内容（構造体）についての命題である（REQ-17）。", "正常終了が示されていない事後条件の一覧（notGuaranteed）を報告が持つことは、定義にあるだけで、この要件の命題には挙がっていない（一覧の中身は REQ-03 の mem_notGuaranteed_success が述べる）。"],
    purpose := "成否だけでは、何が証明され、何が証明されておらず、何に反例があり、どの条件が形式化されておらず、どの前提に依っているのかが分からない。証明済みの性質と、形式化されていない条件や外部で確かめるべき前提が混ざると、読み手は結果を取り違える。そこで、命題ごとの結果と前提を、検証の成否と同じ内容で、項目を分けて報告する。どのテストを減らせるかは利用者と外部の AI が判断し、Flowtract は、その判断の根拠になる情報を示すところまでを受け持つ。",
    subject := "要件検証の報告（mkReport）と等価性検証の報告（mkEquivReport）の内容。",
    guarantees := [
      { title := "報告の成否は、検証の成否そのものである", about := "失敗した条件が 1 つも無いのは、検証が成立したとき、かつそのときに限る。等価性検証の報告についても、成否は等価性検証の成否と等しい。", statements := [``Flowtract.mkReport_established, ``Flowtract.mkReport_failed_nil, ``Flowtract.mkEquivReport_established] },
      { title := "成立した報告では、依存閉包は対応範囲内で、仕様の命題の行はすべて「証明済み」である", about := "", statements := [``Flowtract.mkReport_pass] },
      { title := "仕様の命題のそれぞれに、ちょうど 1 行があり、ほかの行は無い", about := "行は仕様の命題と同じ順に並ぶ。仕様の命題でないものが、証明済みとして報告されることはない。", statements := [``Flowtract.mkReport_obligations] },
      { title := "「証明済み」の行は証明であり、その行に並ぶ前提が、その命題が依る前提である", about := "検査器が健全であるという仮定のもとで、その行は仕様の命題のどれかの行で、文と前提はその命題のものであり、生成された証明目標はその前提のもとで成り立ち、その前提は同時に成り立ちうる。前提つきの証明を、無条件の成立として示さない。", statements := [``Flowtract.mkReport_proved_sound] },
      { title := "「反例あり」の行と、報告の反例は、形式モデルの上のものである", about := "検査器が健全であるという仮定のもとで、反例ありの行の証明目標は、行に並ぶ前提のもとで偽である。報告の反例はどれも「形式モデル上」と記される。", statements := [``Flowtract.mkReport_refuted_sound, ``Flowtract.mkReport_counterexamples] },
      { title := "仕様が明示した前提は、すべて報告に挙がる", about := "検証が成立しても、前提は報告から消えない。前提が実データで成り立つかどうかは、Flowtract の外で確かめる。報告は、確かめた結果を扱わない。", statements := [``Flowtract.mkReport_assumptions] },
      { title := "形式命題の無い条件は、形式化されていない条件の一覧にだけ現れる", about := "依頼の仕様は、入力の仕様の本文から読み取ったものと、この一覧も含めて一致しなければならない（REQ-04）。その一致が同じように成り立つ（または成り立たない）なら、この一覧だけが違う 2 つの依頼の報告は、一覧を除いて同じである。形式化されていない条件について何かを主張する行は無い。", statements := [``Flowtract.report_ignores_unformalized] },
      { title := "検証の条件は、整合性・来歴・証明の 3 つの観点に分けて読める", about := "各観点は検証の条件の対応する部分と等しく、検証が成立するのは 3 つの観点がすべて成り立つとき、かつそのときに限る。命題が証明済みであるだけでは成立しない。", statements := [``Flowtract.mkReport_aspects, ``Flowtract.mkReport_established_aspects] },
      { title := "形式証明によって成立が確かめられた前提と、外部で確かめる必要がある前提を、区別して示す", about := "現行の報告は、明示された前提のすべてを、外部で確かめるべきものとして挙げる。形式命題は未作成。", statements := [] }],
    scope := ["1 つの依頼についての 1 つの報告。命題ごとの結果と未証明の理由が決まる条件は REQ-12、報告が何についてのものかを特定する情報は REQ-14、等価性検証の報告の観測範囲は REQ-39 が扱う。", "報告の内容を定める関数についての命題であり、ファイルや画面への出力は含まない。", "既存のテストの一覧、テストと命題の対応づけ、テストを省いてよいかどうかの判定は、報告に含まれない（Flowtract は扱わない）。実データでの確認の結果も含まれない。"],
    limits := ["報告の内容が、JSON などの出力に正しく書き出されること。", "「証明済み」が、要件そのものの妥当性や、実環境での成立を意味すること（形式モデル、検査器の健全性、前提の成立に依る）。", "反例が最小であること、反例が実データで起きること。", "明示された前提が、実際のデータで成り立つこと。", "形式化されていない条件が成り立つこと、業務条件に不足が無いこと。"],
    trust := ["検査器（証明検査器、反例の検査、充足可能性の検査）が健全であること（CheckersSound）。", "報告の直列化と表示（JSON、テキスト、HTML）。"],
    theorems := [``Flowtract.verify_eq_conditions, ``Flowtract.equivalent_eq_conditions, ``Flowtract.versionOk_split, ``Flowtract.Examples.ReportExample.not_attempted] },
  { id := "REQ-17",
    title := "検証の技術的な結果を、CI が取り違えなく使えるように、終了コードと機械可読な結果で返し、リリースしてよいかどうかは判定しない",
    status := .partly,
    category := "報告と CI",
    shape := .several,
    issues := ["ツールの失敗と、資源の上限による中断は、同じ終了コード（5）である。2 つは結果の種類としては区別されるが、終了コードでは区別されない。", "機械可読な出力（JSON）の内容とスキーマは形式化していない。", "操作の実行から結果（Outcome）が決まる過程のうち、形式化しているのは、要件検証と等価性検証が判定に至った場合と、組合せの検査（REQ-21）である。入力の読み取りの失敗などが、どの結果になるかは、定義の説明にあるだけである。"],
    purpose := "リリースしてよいかどうかは、組織ごとに違う業務上の判断であり、Flowtract は判定しない。Flowtract は、技術的な証明検査の結果を、終了コードと機械可読な結果で返す。どの結果を許容するかは、利用者が CI の側で決める。そのためには、検証が成立したこと、証明が足りないこと、入力の不備、対応範囲外、処理の失敗が、終了コードで取り違えなく区別できなければならない。",
    subject := "コマンドの結果の種類、終了の大分類、終了コード、機械可読な結果。",
    guarantees := [
      { title := "終了コードが 0 になるのは、検証が成立したとき、かつそのときに限る", about := "要件検証では、仕様の命題がすべて証明済みで、入力と証拠の整合も確かめられたとき。等価性検証では、等価性検証が成立したとき。終了コード 0 は、成立した検証、問題の無い成果物の検査、答えを返す操作の完了だけを表す。exit_zero_iff は結果の値についての命題である。製品が返す結果が、検査器と依頼から計算した報告によるものであることは、実装の証明義務（OBL-CLI-006、OBL-CLI-007）であり、それが果たされたときの帰結を Obligations.outcome_refines が述べる。", statements := [``Flowtract.Cli.exit_verify, ``Flowtract.Cli.exit_equiv, ``Flowtract.Cli.exit_zero_iff] },
      { title := "要件検証の終了コードが 1 になるのは、入力が使え、処理が対応範囲内にあり、それでも証明が足りないとき、かつそのときに限る", about := "依頼の仕様が入力の本文から読み取ったものと一致し、実装の識別と来歴の照合に通り、処理が対応範囲内にあったうえで、仕様に命題が 1 つも無いか、結果が証明済みでない命題（未証明または反例あり）がある。入力の不備や対応範囲外が、証明の不足として報告されることはない。", statements := [``Flowtract.Cli.exit_verify_one_iff, ``Flowtract.exit_notEstablished_iff] },
      { title := "呼び出し方の誤り、使えない入力、対応範囲外、処理の失敗と中断は、それぞれ決まった、互いに違う 0 以外の終了コードになる", about := "順に 2、3、4、5 である。終了コード 2 は呼び出し方の誤りだけを、5 はツールの失敗と資源の上限による中断だけを表す。終了の大分類が違えば、終了コードも違う。", statements := [``Flowtract.Cli.exit_classes, ``Flowtract.Cli.exit_two_iff, ``Flowtract.Cli.exit_five_iff, ``Flowtract.ExitClass.code_inj] },
      { title := "報告を伴う結果の終了の大分類は、報告から決まる", about := "大分類が「成功」になるのは、報告が成立しているとき、かつそのときに限る。報告が、呼び出し方の誤りや処理の失敗の大分類を持つことはない。", statements := [``Flowtract.Report.exitClass_success_iff, ``Flowtract.Report.exitClass_decided, ``Flowtract.EquivReport.exitClass_success_iff, ``Flowtract.EquivReport.exitClass_decided] },
      { title := "形式命題の無い条件が残っていることは、検証の成否を変えない", about := "依頼の仕様は、入力の本文から読み取ったものと、形式命題の無い条件の一覧も含めて一致しなければならない。その一致が同じように成り立つなら、一覧が違っても検証の成否は同じである。外部で確かめるべき前提が残っていることも、検証の成否に関わらない（検証は、実データでの確認の結果を入力に持たない。これは定義の形による）。", statements := [``Flowtract.verify_ignores_unformalized] },
      { title := "起こりうる終了コードは、意味とともに自己記述に載る", about := "同じ終了コードが、2 つの意味で載ることはない。終了コードは結果（Outcome）だけから決まり、出力形式を引数に取らない（定義の形による）。", statements := [``Flowtract.Cli.describe_exit_codes] },
      { title := "機械可読な結果（JSON）は、報告と同じ内容を持つ", about := "出力の書き出しは証明の外にある。製品の実装の検査に委ねる。", statements := [] }],
    scope := ["要件検証と等価性検証の技術的な結果に限る。リリースの可否を判定する操作も、その結果も持たない。", "終了コードは 0（成功）、1（成立しない）、2（呼び出し方の誤り）、3（入力が使えない）、4（対応範囲外）、5（処理の失敗と中断）である。"],
    limits := ["成立が、要件の妥当性、レビュー済みであること、組織としてのリリース承認を意味すること。", "要件に不足が無いこと（要件そのものの網羅性）。", "成立から、実環境でパイプラインが要件を満たすこと（検査器の健全性、形式意味論と実際のエンジンの対応、前提の成立に依る）。", "CI の側が終了コードを正しく扱うこと。"],
    trust := ["検査器（証明検査器、監査）の判定。", "終了コードと出力を OS と CI 基盤に渡す処理（Rust の入出力層）。"],
    theorems := [``Flowtract.verify_iff, ``Flowtract.Obligations.exit_code_refines, ``Flowtract.Obligations.outcome_refines, ``Flowtract.Cli.exit_format_independent, ``Flowtract.equiv_exit_notEstablished_iff, ``Flowtract.Examples.verifications_satisfiable, ``Flowtract.Examples.EndToEnd.verify_passes] },
  { id := "REQ-18",
    title := "外部の AI や人が作った成果物を、AI を使わずに、成果物の内容だけで決定的に検査できる",
    status := .complete,
    category := "安全性と運用",
    shape := .several,
    issues := ["検査が決定的であること（同じ入力に同じ結果）は、検査が純粋な関数として定義されていることによっており、命題としては述べていない。", "保管された証拠を、作成時と独立した検査器で再確認する手順（独立したカーネルでの再生など）は形式化していない。", "説明文の無い命題がある（proofProblems_nil_iff、preservationProblems_nil_iff）。"],
    purpose := "証明は外部の AI や人が書くので、書いた者を信頼せずに、誰でも結果を確かめ直せなければならない。確かめ直すのに AI が要るのでは、AI を使えない環境で検証できず、結果が AI に左右される。そこで、成果物の検査は AI を呼ばずに行い、受け入れるかどうかは成果物の内容だけで決める。あわせて、外部の AI が証明を書くのに必要な材料を渡す。",
    subject := "外部の AI や人が作った成果物（要件の下書き、証明、等価性検証の保存の証明）の検査と、その終了コード、および証明のための作業パッケージ。",
    guarantees := [
      { title := "検査が問題を報告しないのは、受け入れられる成果物だけである", about := "要件の下書きは構造が健全であること。証明は、今回の検証の来歴を持ち、仕様の命題についてのもので、その命題について、検証の報告が使う判定が証明済みであること。保存の証明は、今回の検証の来歴を持ち、生成された保存の証明目標について証明済みであること。誰が作ったかには依らない。", statements := [``Flowtract.Assist.diagnose_nil_iff] },
      { title := "検査の終了コードが 0 になるのは、受け入れられる成果物のとき、かつそのときに限る", about := "ツールが出力したメッセージは、合否を左右しない。", statements := [``Flowtract.Assist.exit_check] },
      { title := "検査で受け入れられた証明は、検証が数える証拠である", about := "今回の検証の来歴を持ち、仕様のある命題について、実装の版が検査済みで、依存閉包が対応範囲内にあり、命題の文が対象テーブルに合い、判定が証明済みである。その証明を依頼の証拠に含めれば、その命題の行は証明済みになるか、確認済みの反例または前提の矛盾との食い違いが報告される。", statements := [``Flowtract.Assist.accepted_proof_counts, ``Flowtract.Assist.accepted_proof_row] },
      { title := "証明を書くための材料を、作業パッケージとして受け取れる", about := "命題の証明では、仕様の命題ごとの証明目標と、依存閉包のすべてのノード。保存の証明では、生成された保存の証明目標と、新旧の閉包のすべてのノード、および仕様の文が依存する定義（取得できなければ不足として報告する）。修正では、成果物と、その検査が報告した内容。", statements := [``Flowtract.Assist.prove_package, ``Flowtract.Assist.preserve_package, ``Flowtract.Assist.repair_package] }],
    scope := ["成果物の種類は、要件の下書き、証明、保存の証明の 3 つ。", "検査は AI を呼ばない。外部との通信は、どの操作にも許可されない（REQ-20）。"],
    limits := ["検査で受け入れられた証明があれば、検証が成立すること（検証には、ほかの命題の証明など、ほかの条件がある）。", "外部の AI に渡す材料が、証明を書くのに十分であること。", "証明の検査が、別の環境で同じ結果になること（同じ検査器と同じ入力であることに依る）。"],
    trust := ["Lean のエラボレータと証明検査器（カーネル、公理の監査）。", "実装が、許可された作用の範囲内でだけ動くこと（外部への通信をしないことの実際の強制は、OS と隔離の仕組みに依る）。"],
    theorems := [``Flowtract.Effects.no_network, ``Flowtract.Assist.proofProblems_nil_iff, ``Flowtract.Assist.preservationProblems_nil_iff] },
  { id := "REQ-19",
    title := "検証は、利用者が明示した出力先以外のファイルを作らず、書き換えず、入力へ書き込まない",
    status := .partly,
    category := "安全性と運用",
    shape := .several,
    issues := ["命題が述べるのは「許可」（allowed）の内容である。実装が許可の範囲内でしか動かないことは、実装の証明義務（EFFECT_002。未証明）と、OS の権限による強制に依る。", "出力先と入力のディレクトリが別であることは、名前（文字列）の比較で扱っている。入れ子のディレクトリ、シンボリックリンク、大文字小文字の違い、デバイス名は扱っていない。"],
    purpose := "検証ツールが、利用者のプロジェクトや要件の正本を書き換えてしまうと、業務環境で安心して使えない。そこで、操作ごとに許される作用を定め、ファイルの書き込みは、利用者が明示した出力先だけに限る。",
    subject := "コマンドの各操作に許される、ファイルの読み書き。",
    guarantees := [
      { title := "出力先を指定しない限り、ファイルへの書き込みは許可されない", about := "ファイルの作成も置き換えも許可されない。", statements := [``Flowtract.Effects.no_write_without_out] },
      { title := "許可される書き込みは、呼び出しが指定した出力先の、単純な名前のファイルだけである", about := "単純な名前とは、英数字と「-」「_」「.」だけから成り、空でなく、「.」「..」でもない名前である。", statements := [``Flowtract.Effects.write_confined] },
      { title := "入力には書き込まない", about := "その操作が読み取るディレクトリ（仕様、プロジェクト、比較対象、与えられた結果、検査する成果物）では、ファイルの作成も置き換えも許可されない。", statements := [``Flowtract.Effects.inputs_not_written] },
      { title := "既存のファイルは、明示のオプションなしに置き換えない", about := "", statements := [``Flowtract.Effects.no_overwrite_unless_explicit] },
      { title := "答えるだけの操作は、何も書かない", about := "describe、instruct、check は、どんなオプションを与えても、ファイルを作らず、置き換えない。", statements := [``Flowtract.Effects.answer_operations_write_nothing] },
      { title := "製品の実装は、許可された作用だけを行う", about := "実装の証明義務（EFFECT_002）と、OS の権限による強制に依る。製品の実装の検査に委ねる。", statements := [] }],
    scope := ["操作は describe、instruct、check、verify、equiv、docs、docs-site の 7 つである。", "作用は、ファイルの読み取り・作成・置き換え、外部との通信、外部プログラムの起動として表したものに限る。"],
    limits := ["指定された出力先が、入力のディレクトリと物理的に別の場所であること。", "外部プログラム（Lean のエラボレータ、証明検査器）が行う書き込み（隔離は REQ-30 が扱う）。"],
    trust := ["OS のファイルシステムとパスの解釈（シンボリックリンク、デバイス名、大文字小文字）。", "実装が許可の定義に従うこと（未証明の証明義務）。"],
    theorems := [``Flowtract.Effects.writable_iff, ``Flowtract.Effects.write_writable] },
  { id := "REQ-20",
    title := "検証は、外部との通信も、実データへのアクセスも行わない",
    status := .partly,
    category := "安全性と運用",
    shape := .several,
    issues := ["「AI を呼ばない」「データベースに接続しない」は、「外部との通信はどの呼び出しでも許可されない」ことの一部として述べており、独立した命題ではない。", "命題が述べるのは「許可」（allowed）の内容である。実装が許可の範囲内でしか動かないことは、実装の証明義務（EFFECT_002。未証明）と、OS・隔離の仕組みによる強制に依る。"],
    purpose := "検証の対象は、会社の SQL とスキーマであり、外部に出てはならない。検証ツールが AI や外部のサービスを呼ぶと、これらが利用者の知らないうちに送信されるおそれがある。また、形式検証に要るのは、形式仕様、コンパイル成果物、意味論の定義、証明成果物であり、実データは要らない。そこで、Flowtract は AI を呼ばず、外部と通信せず、データベースにも接続しない。",
    subject := "コマンドの各操作に許される作用のうち、外部との通信。",
    guarantees := [
      { title := "外部との通信は、どの呼び出しでも許可されない", about := "データベース、実行エンジン、AI のサービス、そのほかのどの宛先についても同じである。", statements := [``Flowtract.Effects.no_network] },
      { title := "許可された作用だけから成る実行には、外部との通信が含まれない", about := "作用が許可の範囲に収まる実装は、どんな入力に対しても、外部と通信しない。実行したすべての作用が許可されていること（実装の義務）が前提である。", statements := [``Flowtract.Effects.permitted_safe, ``Flowtract.Obligations.effects_bounded_safe] },
      { title := "製品の実装と、それが起動する外部プログラムは、実際に外部と通信しない", about := "実装の証明義務（EFFECT_002）と、OS・隔離の仕組みによる遮断に依る。製品の実装の検査に委ねる。", statements := [] }],
    scope := ["Flowtract 自身が行う作用に限る。", "データベースへの接続、検査用の SQL の実行、データベースの資格情報を受け取るオプションは、操作とオプションの定義に無い（定義の形によるもので、命題ではない）。"],
    limits := ["出力先に書いた報告やカタログが、その後に外部へ共有されないこと。", "Flowtract を使う外部の AI や利用者が、渡された内容を外部へ送らないこと。", "明示された前提が、実際のデータで成り立つこと（外部の仕組みで確かめる。Flowtract はその結果を取得も管理もしない）。"],
    trust := ["OS と隔離の仕組み（サンドボックス）が、ネットワークへのアクセスを実際に遮断すること。", "実装が許可の定義に従うこと（未証明の証明義務）。"],
    theorems := [] },
  { id := "REQ-21",
    title := "フレームワーク・SQL 方言・実行エンジンの違いを、それぞれの読み取りと意味論に閉じ込め、対応していない組合せと食い違った組合せを推測で処理しない",
    status := .partly,
    category := "入力と対応範囲",
    shape := .several,
    issues := ["形式意味論は、GoogleSQL・BigQuery のものが 1 つあるだけである。SQL 方言・実行エンジンごとの意味論を、共通の仕組みから分ける構造は、形式仕様に無い。", "normalize_neutral は、変換の定義が抽出の内容だけを引数に取ることから直ちに成り立つ命題である。", "アダプターがフレームワークの成果物から内容を忠実に取り出すことは、どの命題も述べていない。", "combination_checked、framework_mismatch_rejected、combination_exit は、組合せの検査（combinationOutcome）についての命題である。製品がこの検査を、処理の前に必ず行うことは、実装の側にある。"],
    purpose := "検証の仕組みの大部分は、フレームワーク（dbt・Dataform）、SQL 方言（GoogleSQL）、実行エンジン（BigQuery）のどれにも依らない。違いを成果物の読み取りと個別の意味論に閉じ込めておけば、共通の部分についての証明は、どの組合せにもそのまま当てはまる。一方、対応していない組合せや食い違った組合せを推測で処理すると、実際とは別の意味論のもとで証明することになる。",
    subject := "フレームワークごとの成果物の読み取り、SQL 方言と実行エンジンの指定、それらの組合せの検査。",
    guarantees := [
      { title := "共通の依存グラフへの変換は、フレームワークの種類を読まない", about := "抽出の内容（ノードとソース）が同じなら、フレームワークと、成果物を書いた CLI の名前・版が違っても、変換の結果は同じである。", statements := [``Flowtract.Adapter.normalize_neutral] },
      { title := "変換のあとの検証の結果は、フレームワークに依らない", about := "成果物の保管場所が 2 つあり、どの識別子についても抽出の内容が同じなら、どの要件検証も、どの等価性検証も、結果は同じである。", statements := [``Flowtract.Adapter.verification_framework_independent] },
      { title := "要件検証と等価性検証の呼び出しは、フレームワーク・SQL 方言・実行エンジンの 3 つを、すべて明示している", about := "整っている呼び出しなら、組合せが必ず決まる。", statements := [``Flowtract.Cli.verify_names_combination] },
      { title := "対応している組合せは、既知のフレームワークと、形式意味論のある SQL 方言・実行エンジンの組だけである", about := "", statements := [``Flowtract.Cli.supported_combination] },
      { title := "対応していない組合せと、コンパイル済みの成果物・実行設定と食い違った組合せは、推測で処理しない", about := "処理に進むのは、明示された組合せが対応しており、読み取ったどの成果物のフレームワークも明示されたものであり、どの実行設定の方言とエンジンも明示されたものと一致するときだけである。そうでなければ、対応範囲外（終了コード 4）か、入力が使えない（終了コード 3）として終わる。明示されたフレームワークと違うフレームワークの成果物は、入力が使えないとして終わる。", statements := [``Flowtract.Cli.combination_checked, ``Flowtract.Cli.framework_mismatch_rejected, ``Flowtract.Cli.combination_exit, ``Flowtract.Adapter.declared_framework_checked] },
      { title := "実行設定が対応していない SQL 方言または実行エンジンを示す実装の検証は、成立しない", about := "要件検証でも、等価性検証の新旧どちらの版でも同じである。", statements := [``Flowtract.unsupported_environment_rejected, ``Flowtract.equiv_unsupported_environment_rejected] },
      { title := "SQL 方言と実行エンジンごとの意味論は、共通の検証の仕組みから分かれている", about := "現行の形式仕様には、GoogleSQL・BigQuery の意味論が 1 つあるだけで、分ける構造は無い。形式命題は未作成。", statements := [] }],
    scope := ["初期の対象は、GoogleSQL・BigQuery・dbt・Dataform である。この要件は対象の拡大を求めない。"],
    limits := ["アダプターが、公式の成果物の内容を忠実に取り出すこと。", "成果物が、フレームワークが実際に実行する内容を表していること。", "新しいフレームワークや SQL 方言を、既存の検証を変えずに追加できること。", "コンパイル済みの実行設定に書かれた方言とエンジンが、実際の実行環境のものであること。"],
    trust := ["フレームワークの公式 CLI が書く成果物の形式と内容。", "フレームワークごとのアダプター（公式の成果物形式に対するレビューと適合テストで確かめる）。"],
    theorems := [``Flowtract.Examples.Interface.combination_not_guessed] },
  { id := "REQ-22",
    title := "形式仕様の実行できる定義を製品でそのまま実行し、形式仕様と食い違いうる第 2 の実装を作らない",
    status := .partly,
    category := "安全性と運用",
    shape := .insufficient,
    issues := ["Obligations.lean の証明義務は、すべて未証明である（製品の実装が無い）。検証エンジンの関数について、Lean のまま実行するものと Rust で実装するものの仕分けは済んでいない。", "検査器（Checkers）の結果を Lean の関数へ値として渡す境界は、形式仕様に現れていない。"],
    purpose := "形式仕様でどれだけ証明しても、製品が形式仕様と違う動きをすれば、証明は製品について何も言わない。同じ計算を形式仕様とは別にもう一度実装すると、2 つが食い違う余地が生まれる。そこで、形式仕様の実行できる定義は、Lean の定義そのものを製品で実行し、食い違いうる第 2 の実装を作らない。Lean で実行しない部分（コマンドライン、入出力、プロセス制御、隔離、データの受け渡し、描画）は Rust が担い、そこに残る信頼境界を明示する。",
    subject := "製品が実行する計算のうち、結果の正しさに関わるもの（表示モデルの構築、SQL の変換、判定、報告の内容）と、それを囲む Rust の入出力層。",
    guarantees := [
      { title := "形式仕様の実行できる定義は、Lean の定義そのものを実行する", about := "同じ関数を別の言語でもう一度実装しない。Rust で実装するのは、Lean の定義が計算できないか、測定した性能が実用にならない場合だけで、その理由を記録する。製品の構成についての条件である。製品の実装の検査に委ねる。", statements := [] },
      { title := "定義を速くするための実装は、定義と等しいことが証明されている", about := "依存の探索（Reach.reach）は、証明で等しいと示した実装としてコンパイルされる。", statements := [``Flowtract.Reach.reach_eq_impl] },
      { title := "参照定義と一致する実装は、参照定義について証明した性質を受け継ぐ", about := "Rust で実装する場合の証明義務（Obligations.lean）について述べる。一致そのものは、実装ごとに証明する義務であり、証明されるまでは未了として報告する。", statements := [``Flowtract.Obligations.parse_refines, ``Flowtract.Obligations.exit_code_refines, ``Flowtract.Obligations.limits_refines, ``Flowtract.Obligations.escape_refines, ``Flowtract.Obligations.effects_bounded_safe] },
      { title := "Lean のまま実行するときに残る信頼境界を明示する", about := "コンパイルされた Lean コードの実行、Lean の環境の読み取り、直列化、描画、外部入力の忠実性、Rust の入出力層（下の「外部信頼境界」）。境界の挙げ方に漏れが無いかは、人の判断に委ねる。", statements := [] }],
    scope := ["カタログの表示モデル（Catalog.ofTm、statementView、catalog、diff、display、Reach.reach、Review.canonicalOf、Table.agrees）は、Lean の定義のまま実行する。", "検証エンジンの関数を Lean のまま実行するかどうかは、エンジンの設計時に決める。"],
    limits := ["Lean のコンパイラと実行環境が、定義のとおりに計算すること。", "Rust の入出力層（コマンドライン、ファイルの読み書き、プロセス制御、隔離、HTML の組み立て）が正しいこと。", "外部から受け取る入力（コンパイル済み成果物、検査器の結果、Lean の環境）が、実際のものに忠実であること。", "Rust で実装した関数が形式仕様と一致すること（証明義務が証明されるまで）。"],
    trust := ["コンパイルされた Lean コードの実行（Lean のコンパイラと実行環境）。", "Lean の環境の読み取り（宣言・原文・依存の抽出）。", "Lean から Rust へのデータの受け渡し（直列化）。", "描画（HTML の組み立てと、ブラウザでの表示）。", "外部入力の忠実性（フレームワークの CLI が出す成果物、検査器の結果の取り込み）。", "Rust の入出力層。Rust で実装した部分を証明する場合は、Rust から Lean への翻訳（Charon・Aeneas）とビルド。"],
    theorems := [``Flowtract.Obligations.ids_unique] },
  { id := "REQ-23",
    title := "パイプラインの正常終了と、正常終了したときに出力が満たすべき条件を、別々の要件として定義できる",
    status := .complete,
    category := "証明と判定",
    shape := .several,
    issues := ["partialCorrect_of_noSuccess は、区別が要る理由を示す 1 つの場合（一度も正常終了しない実行）についての命題である。「事後条件の証明は正常終了を示さない」「正常終了の証明を事後条件の証明として使えない」を一般的に述べる命題は、挙がっていない。", "SQL の実行時エラー（ゼロ除算、型の範囲外など）が「失敗」として扱われることは、SQL の意味論の側にあり、この要件の命題としては述べていない。", "中心になる定義（PartialCorrect、TotalSuccess、Correct）の説明文が足りない。"],
    purpose := "「正常に終了したら結果はこうなっている」ことと、「必ず正常に終了する」ことは、別の事柄である。前者だけを証明したのに後者も成り立つと受け取ると、実行エラーで止まるパイプラインを見逃す。そこで、事後条件（正常終了したときの性質）と正常終了そのものを、別の種類の義務として扱う。",
    subject := "パイプラインの実行結果（正常終了・失敗・停止しない）についての 2 種類の性質と、それぞれの証明目標の種類。",
    guarantees := [
      { title := "事後条件の性質は、失敗について何も述べない", about := "どの入力でも一度も正常終了しない実行は、どんな事後条件についても、事後条件の性質（部分正当性）を満たす。したがって、正常終了が反証されても、事後条件が反証されたことにはならない。", statements := [``Flowtract.partialCorrect_of_noSuccess] },
      { title := "事後条件の義務と正常終了の義務は、別の種類の証明目標になる", about := "義務の種類から証明目標の種類への対応は 1 対 1 で、2 つが同じ種類の証明目標になることはない。", statements := [``Flowtract.goalKind_inj] }],
    scope := ["実行結果を、正常終了・失敗・停止しない、の 3 つに分ける形式モデルの上での性質。", "仕様の命題の義務の種類は、事後条件と正常終了の 2 つ。正常終了の義務で覆われていない事後条件の表示は、REQ-03 が扱う。"],
    limits := ["事後条件が証明された命題について、パイプラインが正常終了すること。", "形式モデルの「失敗」が、BigQuery の実際の実行エラーをすべて含んでいること。", "リソース不足、クォータ、権限など、形式意味論の外にある原因による実行の失敗。"],
    trust := ["BigQuery のエンジンが形式意味論に適合すること（TrustBoundary.EngineConformance）。", "正常終了を実環境に持ち込むには、エンジンが許容入力で実際に結果を返すこと（TrustBoundary.EngineLiveness）。"],
    theorems := [] },
  { id := "REQ-24",
    title := "仕様にある形式化済みの条件をすべて検証の対象とし、検証する命題が 1 つも無い要件検証を、成立と報告しない",
    status := .complete,
    category := "証明と判定",
    shape := .several,
    issues := ["仕様の本文から命題を読み取る処理（Checkers.spec）が、本文に書かれた命題をすべて返すことは、信頼する読み取りの側にあり、命題ではない。", "説明文の無い命題がある（duplicate_keys_rejected）。"],
    purpose := "「すべての命題が証明された」という成立は、命題が 1 つも無ければ、何も証明せずに成り立ってしまう。また、検証する命題の集合から一部を外しておければ、外した条件は検証されないまま成立になる。そこで、命題が 1 つも無い仕様の検証を成立させず、仕様の命題のすべてが証明済みであることを、成立の条件とする。",
    subject := "依頼の仕様が挙げる命題の集合と、検証の成立の関係。",
    guarantees := [
      { title := "命題が 1 つも無い仕様の要件検証は、成立しない", about := "形式化された条件が 1 つでもあれば対象になるので、一部だけを形式化した段階での利用は妨げない。等価性検証は、要件の命題が無くても行える（REQ-38）。", statements := [``Flowtract.empty_rejected] },
      { title := "検証の証明の条件が成り立つのは、仕様のすべての命題が証明済みと報告されるとき、かつそのときに限る", about := "実装の版が検査済みで、依存閉包が対応範囲内にあり、仕様のどの命題の文も対象テーブルに合うときについて述べる。未証明または反例ありの命題が 1 つでもあれば、検証は成立しない。", statements := [``Flowtract.obligations_all_proved] },
      { title := "検証が成立したなら、入力の仕様の本文から読み取った命題は、すべて証明済みである", about := "依頼の仕様は、読み取った仕様そのものである。読み取った命題を 1 つでも欠く依頼、命題を足した依頼、明示された前提を変えた依頼は、同じ識別子を名乗っていても成立しない。一部の命題だけを検証の対象から外すことはできない。", statements := [``Flowtract.verify_covers_read_spec, ``Flowtract.omitted_proposition_rejected, ``Flowtract.changed_assumptions_rejected] },
      { title := "同じ識別子と種類の命題が 2 つある仕様の検証は、成立しない", about := "要件の識別子は、仕様の中で取り違えなく命題を指す。", statements := [``Flowtract.duplicate_keys_rejected] }],
    scope := ["通常の要件検証に限る。", "与えられた仕様に対する検証の漏れを扱う。形式命題の無い条件は検証の対象でなく、それについては何も主張しない（REQ-47）。"],
    limits := ["要件そのものに不足が無いこと（必要な条件が書かれているか）。これは人がカタログと外部の AI を使って判断する。", "命題のそれぞれが、意味のある内容であること（前提が矛盾していて空虚に成り立つ場合は REQ-25 が扱う）。"],
    trust := ["仕様の本文から、命題の一覧を読み取る処理。", "識別子（ダイジェスト）が内容を一意に表すこと。"],
    theorems := [] },
  { id := "REQ-25",
    title := "前提が互いに矛盾していて中身の無い証明を、証明済みと判定しない",
    status := .complete,
    category := "証明と判定",
    shape := .several,
    issues := ["充足可能性が未確認（証人が無い、または検査に通らない）の場合の理由が「不明」になることは、名前のある定理としては挙がっていない。挙がっている定理が述べるのは、証明済みにも条件つきにもならないことまでである。", "contradiction_invalid は、命題が一致し、証明検査と監査に通った証明についてだけ述べる。それ以外の証明は、矛盾の有無より先にエラーになる（定義 classify による）。"],
    purpose := "前提が互いに矛盾していると、その前提を満たす入力が 1 つも無いので、どんなパイプラインについても、どんな命題でも証明できてしまう。そのような中身の無い証明を証明済みにすると、何も確かめていないのに検証済みと表示される。そこで、明示された前提を同時に満たす入力が存在することの証人を求め、証人が無い場合と、矛盾が示された場合を、証明済みにしない。",
    subject := "明示された前提の集合と、証明が実際に使った前提の集合の充足可能性の検査結果、およびそれによる判定。",
    guarantees := [
      { title := "明示された前提の充足可能性が確認されていなければ、証明済みにも条件つきにも判定しない", about := "証明が実際に使った前提の集合の充足可能性が確認されていても、明示された前提の集合について確認されていなければ同じである。", statements := [``Flowtract.stated_unwitnessed_not_accepted] },
      { title := "前提の矛盾が示されたら、前提の矛盾と判定する", about := "命題が一致し、証明検査と監査に通った証明について、明示された前提の集合か、使った前提の集合のどちらかに矛盾が示された場合である。結果は未証明になる。", statements := [``Flowtract.contradiction_invalid] },
      { title := "前提の矛盾が示された証拠がある命題を含む依頼は、検証が成立しない", about := "同じ命題は、確認済みの反例がある場合もあわせて述べている（REQ-11）。", statements := [``Flowtract.conflicting_evidence_rejected] },
      { title := "証明済みと判定されたなら、明示された前提を同時に満たす入力が存在する", about := "検査器（証明検査器、監査、充足可能性の証人の検査器）が健全であるという仮定のもとで述べる。同じ命題は、生成された証明目標が成り立つこともあわせて述べている（REQ-08）。", statements := [``Flowtract.proved_semantics] }],
    scope := ["証明の証拠 1 件ごとの判定と、それによる検証の成否に適用する。等価性検証の保存の証拠については REQ-38 が扱う。", "充足可能性は、前提をすべて満たす入力が少なくとも 1 つ存在することである（Satisfiable、satDenote）。"],
    limits := ["前提が業務上妥当であること。", "前提が実際のデータで成り立つこと（外部で確かめる。報告は REQ-16）。", "充足可能性の証人が示す入力が、現実にありそうな入力であること。存在を示すだけである。"],
    trust := ["充足可能性の証人と矛盾の証拠を検査する検査器が健全であること（CheckersSound）。", "証明検査器と監査が健全であること。"],
    theorems := [``Flowtract.vacuous_of_unsatisfiable] },
  { id := "REQ-26",
    title := "最終テーブルから到達できる上流のすべてを、形式化の進み具合に依らず、検証の対象に含める",
    status := .complete,
    category := "入力と対応範囲",
    shape := .several,
    issues := ["verify_version_sound の結論は 1 つの長い連言で、到達できるノードが閉包に含まれることのほかに、実行設定やノードの種類についての内容も含む。", "外部ソースは「閉包に含めなくてよいノード」として現れるだけである。外部ソースの内容やスキーマについての条件は、仕様に前提として明示する（REQ-34）。", "同じプロジェクトの上流が、独立した要件体系を持つ最終テーブルであっても閉包から除かないことは、閉包がコンパイル成果物の依存だけから決まり、利用者が検証の境界を指定する入力が無いことによっている。これを直接述べる命題は無い。"],
    purpose := "最終テーブルの内容は、それが依存する上流のすべてで決まる。上流の一部を検証から外すと、外した部分の誤りが最終テーブルに現れても、証明済みになる。要件の形式化が一部だけの段階でも、検証の対象となるコードは依存閉包の全体である。",
    subject := "最終テーブルからの依存閉包と、検証の対象の範囲。",
    guarantees := [
      { title := "検証が成立したなら、最終テーブルから到達できるノードは、すべて依存閉包に含まれるか、外部ソースである", about := "仕様にいくつの命題があっても同じである。あわせて、コンパイル済みのグラフと実行設定が読み取られていること、到達できる範囲に循環が無いこと、閉包が実装の識別に結びついた閉包と一致することを述べる。", statements := [``Flowtract.verify_version_sound] },
      { title := "コンパイル成果物に情報が欠けていることを理由に、内部の依存を外部の入力に置き換えない", about := "宣言された依存が、ノードでもソースでもないときは、抽出した内容を受け付けない。", statements := [``Flowtract.Adapter.dangling_dependency_rejected] }],
    scope := ["検証の対象の範囲に限る。対応していない処理の拒否は REQ-31 が扱う。", "同じパイプラインプロジェクトの上流は、公式のコンパイル成果物に基づいて、到達できるものをすべて含める。別のプロジェクトの上流は外部の入力テーブルとして扱い、それに求める性質は仕様に前提として明示する（REQ-34）。", "上流の証明の登録、証明結果の継承、利用者による検証境界の設定は無い。"],
    limits := ["コンパイル済みのグラフが、実際のプロジェクトの依存関係を正しく表していること。", "外部ソースの中身が、前提としたとおりであること（前提として明示し、外部で確かめる）。"],
    trust := ["フレームワークの公式 CLI が出力するコンパイル済み成果物と、その読み取り。", "識別子（ダイジェスト）が内容を一意に表すこと。"],
    theorems := [] },
  { id := "REQ-28",
    title := "検証は、有限の時間と計算資源の上限のもとで動き、上限を超えたら、証明済みとせず、入力と既存の成果物を壊さずに、理由を報告して終わる",
    status := .partly,
    category := "安全性と運用",
    shape := .several,
    issues := ["上限の既定値（時間 3600 秒、メモリ 8192 メガバイト）は暫定で、製品の実装と性能の測定の段階で決める。", "上限の対象は時間とメモリの 2 つである。それ以外の計算資源（ディスク、プロセス数など）の上限は、定義に無い。", "中断の結果は、上限の種類（時間かメモリか）を持つ。それが利用者への報告に現れることを述べる命題は無い。"],
    purpose := "証明の検査は、いつ終わるか分からず、計算資源を使い尽くすことがある。業務の環境で安全に使うには、上限のもとで動き、上限を超えたら安全に終わらなければならない。そのとき、中断を「証明できた」や「要件が誤っている」と読み替えると、結果が誤る。",
    subject := "検証の時間と計算資源の上限、その指定、上限を超えたときの終わり方。",
    guarantees := [
      { title := "どの呼び出しにも、有限で正の、時間の上限とメモリの上限が適用される", about := "「無制限」になることはない。", statements := [``Flowtract.Cli.limits_positive] },
      { title := "上限を指定しなければ既定の上限が適用され、コマンドラインのオプションで指定すれば、その値が適用される", about := "数として読めない値や 0 を指定した入力は、呼び出し方の誤りとして拒否される。専用の設定ファイルは読まない。", statements := [``Flowtract.Cli.limits_default, ``Flowtract.Cli.limits_given] },
      { title := "プログラムを起動する操作は、どれも時間とメモリの上限のオプションを受け付ける", about := "証明の検査や Lean の解釈を行う操作に、上限を指定できないものは無い。", statements := [``Flowtract.Effects.limits_cover_programs] },
      { title := "中断された実行は、成功にも証明済みにもならない", about := "資源の上限による中断は、ツールの失敗と同じ終了コード（5）で終わり、報告を伴わない。証拠が時間切れや探索の打ち切りを示す命題の結果は、未証明である。", statements := [``Flowtract.Cli.exit_five_iff, ``Flowtract.failure_not_decisive] },
      { title := "途中で止まった実行が行ったことは、すべて許可の範囲内である", about := "最後まで実行したときの作用の列が許可されたものなら、その前半のどの部分も許可されたものである。したがって、中断された実行も、入力には書き込まず、明示のオプションなしに既存のファイルを置き換えない（REQ-19）。", statements := [``Flowtract.Effects.permitted_prefix] },
      { title := "上限は、Lean の内部の制限だけに依らず、外部プロセスや OS の仕組みで実際に課される", about := "OS ごとの方式は、製品の実装の段階で決める。製品の実装の検査に委ねる。", statements := [] },
      { title := "中断された検証は、どの上限で中断されたかとともに報告される", about := "中断の結果は、上限の種類（時間かメモリか）を持つ（定義の形による）。報告に現れることを述べる命題は無い。形式命題は未作成。", statements := [] },
      { title := "中断によって、書きかけの出力や既存の成果物が、壊れた状態で残らない", about := "安全な停止と、出力の書き込みのしかたに依る。製品の実装の検査に委ねる。", statements := [] }],
    scope := ["上限の指定と適用、中断したときの結果と終了コード、許可される作用に限る。"],
    limits := ["上限の既定値が適切であること。", "未証明になった命題が、上限を延ばせば証明できること、あるいはできないこと。"],
    trust := ["OS とプロセスの制御（上限の強制、外部プログラムの停止）。", "時間切れと技術的な失敗を、正しく区別して結果にすること（製品の入出力層）。"],
    theorems := [``Flowtract.Obligations.limits_refines, ``Flowtract.Cli.exit_classes] },
  { id := "REQ-30",
    title := "外部から来た SQL・Lean・証拠と、それから作る HTML を信頼せず、実行・読み書き・埋め込みを安全な範囲に限る",
    status := .partly,
    category := "安全性と運用",
    shape := .several,
    issues := ["隔離を強制できない環境を表す結果（isolationUnavailable。対応範囲外として終わる）は定義にあるが、そのような環境で処理しないことを述べる命題は無い。", "ここにある命題は、許可の規則（allowed）が何を許すかを述べる。製品の実装が、許可された作用だけを行うことは、実装の証明義務の側にある。", "HTML については、文字列のエスケープと、埋め込む位置の規則だけを述べる。出力する HTML のすべての可変部分がこの規則を通ることは、命題になっていない（HTML の組み立ては証明の外にある）。", "SQL を非信頼の入力として扱うこと（受け取った SQL を実行しないこと）は、SQL を実行する作用が定義に無いことによっており、命題ではない。"],
    purpose := "検証に使う SQL、Lean のコード、証拠、そこから作る HTML は、外部の AI や第三者が作ったものでありうる。それを信頼して処理すると、検証の途中で任意のプログラムが動いたり、利用者のファイルが書き換えられたり、カタログの HTML に仕込まれたスクリプトが閲覧者のブラウザで動いたりする。そこで、プログラムの実行は隔離の中に限り、読み書きの場所を限り、HTML に埋め込む文字列は必ず無害な形にする。",
    subject := "コマンドの 1 回の呼び出しに許される作用（プログラムの起動、ファイルの読み書き）と、HTML に埋め込む文字列のエスケープ。",
    guarantees := [
      { title := "プログラムの起動が許されるのは、隔離された環境の中だけである", about := "証明検査器とエラボレータが該当する。カタログのために命題の構造を取り出すだけの場合も同じである。", statements := [``Flowtract.Effects.spawn_sandboxed] },
      { title := "書き込みが許されるのは、呼び出しが指定した出力ディレクトリの中の、単純な名前のファイルだけである", about := "単純な名前は、パスの区切り文字（スラッシュと逆スラッシュ）とコロンを含まない。", statements := [``Flowtract.Effects.write_confined, ``Flowtract.Effects.safeName_no_separator] },
      { title := "読み取りが許されるのは、その操作が読むものとして呼び出しが指定したディレクトリだけである", about := "", statements := [``Flowtract.Effects.read_confined] },
      { title := "エスケープした文字列は、HTML のタグや属性の区切りになる文字を含まず、元の文字列に戻せる", about := "含まないのは、不等号 2 種と引用符 2 種である。元に戻せるので、表示は内容を変えない。非信頼の文字列を置くのは、要素の内容と、引用符で囲んだ属性値の 2 つの位置だけで、必ずエスケープする。", statements := [``Flowtract.Html.escape_no_markup, ``Flowtract.Html.unescape_escape, ``Flowtract.Html.place_some_iff] },
      { title := "隔離を強制できない環境では、非信頼の Lean のコードと証明成果物を処理しない", about := "そのような環境を表す結果は定義にあり、対応範囲外として終わる。処理しないことを述べる命題は無い。形式命題は未作成。", statements := [] },
      { title := "隔離の仕組みは、起動したプログラムのファイルと通信へのアクセスを、実際に制限する", about := "OS やコンテナの仕組みに依る。製品の実装の検査に委ねる。", statements := [] }],
    scope := ["コマンドの呼び出しに許される作用の規則と、HTML の文字列のエスケープに限る。", "ファイルの変更は REQ-19、外部との通信と実データへのアクセスは REQ-20 が扱う。"],
    limits := ["製品の実装が、許可の規則のとおりに動くこと。", "非信頼の入力の内容が正しいこと。内容の正しさは、証明検査と各種の検査が別に確かめる。", "ブラウザが HTML を解釈するときの安全性のうち、エスケープで扱えないもの（スクリプトの中、URL など。そこには非信頼の文字列を置かない）。"],
    trust := ["OS やコンテナによる隔離の強制、ファイルシステムの権限。", "HTML の組み立て（Rust）と、ブラウザによる HTML の解釈。", "コンパイルされた Lean のコードの実行。"],
    theorems := [``Flowtract.Html.escape_injective, ``Flowtract.Html.place_safe, ``Flowtract.Assist.destination_safe, ``Flowtract.Effects.spawn_bound, ``Flowtract.Obligations.escape_refines] },
  { id := "REQ-31",
    title := "SQL とパイプラインを検証できるかどうかを、関数・引数の型・句・ノードの種類・実行設定で判定し、対応していないものは場所と理由を示して拒否する",
    status := .partly,
    category := "入力と対応範囲",
    shape := .several,
    issues := ["依存閉包が「型が合わない」ために対応範囲に無い場合、どのノードが原因かを報告することは、closure_unsupported_located は述べていない（述べているのは、SQL を解決できない場合と、変換できない場合だけである）。", "「すべての入力に対し、成功か、明示的な非対応・エラーを返す」ことを 1 つの命題として述べたものは無い。クエリの変換とノードの分類について、それぞれ述べている。", "検証の成立についての命題は、「検証の実装が成立の条件を満たすなら」（VerifySound、EquivSound）という形である。", "具体例についての定理（Examples）が、補助定理に混ざっている。"],
    purpose := "SQL が検証できるかどうかは、構文だけでは決まらない。同じ関数でも、引数の型の組合せによって意味が形式化されていないことがあり、ORDER BY や LIMIT のように順序に依存する句があると結果が 1 つに決まらない。対応していないものを、近い意味で置き換えて証明すると、誤った証明済みになる。そこで、対応しているかどうかを、関数・引数の型・句・ノードの種類・実行設定で判定し、対応していないものは、場所と理由を示して拒否する。事前に製品の対象外とはせず、未対応であることを明示する。",
    subject := "依存閉包の各ノードの SQL が対応範囲にあるかどうかの判定、その報告、および要件が宣言する列と対象テーブルのスキーマの一致。",
    guarantees := [
      { title := "クエリを変換できるのは、順序に依存する句が無く、すべての関数呼び出しに使用可能な定義がある場合、ちょうどその場合である", about := "関数呼び出しは、関数、SAFE. の有無、解決されたシグネチャの組で判定する。どのクエリも、変換できるか、この 2 つの条件のどちらかを満たさないかのどちらかである。", statements := [``Flowtract.Sql.lowerQ_isSome_iff] },
      { title := "依存閉包が対応範囲に無い依頼は、どんな証拠があっても、検証が成立しない", about := "閉包のどこかのノードに、順序に依存するクエリ、または使用可能な定義の無い関数呼び出しがある場合を含む。等価性検証では、新旧どちらの閉包についても同じである。", statements := [``Flowtract.unsupported_closure_rejected, ``Flowtract.order_dependent_rejected, ``Flowtract.unsupported_call_rejected, ``Flowtract.unsupported_new_rejected, ``Flowtract.unsupported_old_rejected] },
      { title := "実行設定または依存閉包が対応範囲に無いとき、証拠への判定は「対応範囲外」である", about := "実装の識別が使えるときについて述べる。証明済みにも、不明（証明が見つからなかった）にもしない。命題の結果は未証明で、理由は対応範囲外になる（REQ-12）。", statements := [``Flowtract.requirementVerdict_unsupported] },
      { title := "ノードを対応済みと報告するのは、その SQL を解決でき、変換できる場合、ちょうどその場合である。対応範囲に無い閉包では、原因のノードが理由つきで報告される", about := "理由は、SQL を解決できない、順序に依存する、使用可能な定義の無い呼び出しがある（その呼び出しの一覧つき）のいずれかである。", statements := [``Flowtract.nodeSupport_supported_iff, ``Flowtract.closure_supported_nodes, ``Flowtract.closure_unsupported_located, ``Flowtract.mem_unsupportedCalls] },
      { title := "要件が宣言する列の数と型が、対象テーブルのスキーマと違えば、検証は成立しない", about := "成立したなら、仕様のすべての命題が、対象テーブルの列をちょうどそのとおりに宣言している。", statements := [``Flowtract.column_type_mismatch_rejected, ``Flowtract.verify_columns_typed] },
      { title := "依存閉包に、table・view 以外の種類のノードが 1 つでもあれば、検証は成立しない", about := "増分更新（incremental）や operation のノード、およびグラフに見つからないノードが該当する。", statements := [``Flowtract.unsupported_kind_rejected] },
      { title := "書き込みが不可分でない設定、または対応していない意味論の版では、検証は成立しない", about := "対応していない SQL 方言と実行エンジンの拒否は REQ-21 が扱う。", statements := [``Flowtract.unsupported_config_rejected] },
      { title := "型が合わないために対応範囲に無い閉包でも、原因のノードが報告される", about := "現行の命題が場所を述べるのは、SQL を解決できない場合と、変換できない場合だけである。形式命題は未作成。", statements := [] }],
    scope := ["形式化済みの構文と、関数レジストリに登録された関数・シグネチャに限る。", "順序に依存するクエリ（ORDER BY・LIMIT）と増分更新は、未対応として拒否する。製品全体の対象外という意味ではない。", "対応範囲外で終わった実行の終了コード（4）は REQ-17 が扱う。"],
    limits := ["関数レジストリの定義が、GoogleSQL の実際の仕様を正しく記述していること。", "対応範囲に無いと判定されたものが、将来も対応できないこと。", "対応範囲にあるクエリについての要件が証明できること。"],
    trust := ["コンパイル済み SQL の構文解析と名前解決（Checkers の resolve）。", "テーブルのスキーマの取得（Checkers の catalog）。"],
    theorems := [``Flowtract.Sql.lowerQ_sound, ``Flowtract.Sql.lowerE_supported, ``Flowtract.Sql.Examples.unknown_function_rejected, ``Flowtract.Sql.Examples.uncovered_signature_rejected, ``Flowtract.Sql.Expr.supported_iff, ``Flowtract.Sql.lowerE_of_supported, ``Flowtract.nodeSupport_unresolved_iff, ``Flowtract.closureStatus_supported_iff, ``Flowtract.verify_closure_supported, ``Flowtract.requirementVerdict_checked, ``Flowtract.requirementVerdict_decisive, ``Flowtract.propositionGate_none_iff, ``Flowtract.unlowerable_node_rejected, ``Flowtract.reqTypeOk_iff, ``Flowtract.Sql.only?_eq_some, ``Flowtract.Sql.only?_perm, ``Flowtract.Sql.FnSpec.resolve_unique, ``Flowtract.Sql.FnSpec.resolve_conflict, ``Flowtract.Sql.FnSpec.resolve_perm, ``Flowtract.Sql.Registry.find_perm, ``Flowtract.Sql.Registry.entry_perm, ``Flowtract.Sql.Registry.entry_reorder_sigs, ``Flowtract.Sql.Registry.apply_perm, ``Flowtract.Sql.Registry.apply_reorder_sigs, ``Flowtract.Sql.Examples.conflicting_signatures_rejected] },
  { id := "REQ-32",
    title := "パイプラインの実行を、テーブルの状態の遷移として、結果が 1 つに決まらない処理も含めて表せる",
    status := .partly,
    category := "SQL の意味論",
    shape := .unclear,
    issues := ["「許される結果の関係として表す」ことは、意味論の定義の形（Semantics、dagSem）であり、命題ではない。", "増分更新は未対応として拒否しており（REQ-31）、状態遷移の意味論としては形式化していない。", "exactDag_run と exactDag_det は節の暗黙の変数（env と、関数レジストリが整合しているという仮定）に依っており、文だけでは前提が読み取りにくい。", "FnSem.deterministic_unique には説明文が無い。"],
    purpose := "パイプラインの実行は、テーブルの状態を別の状態に変える。全量再計算では結果は入力だけで決まるが、増分更新では前回の状態にも依存する。また、SQL には、評価の順序などによって結果が 1 つに決まらない処理がある。これらを正しく表せない意味論の上で証明しても、実際の実行については何も言えない。",
    subject := "パイプライン（DAG）の実行の形式意味論。とくに、全量再計算の実行と、結果が 1 つに決まらない処理の表し方。",
    guarantees := [
      { title := "結果が厳密に決まる範囲のパイプラインは、適合する入力に対して必ず正常終了し、行の順序を除いて結果が 1 つに決まる", about := "全量再計算（table・view）のパイプラインについての、形式意味論の性質である。関数レジストリが整合していることが前提である。決定的と分類された関数は、実行文脈に依らず結果が 1 つである。", statements := [``Flowtract.Pipeline.exactDag_run, ``Flowtract.Pipeline.exactDag_det, ``Flowtract.Sql.exact_deterministic, ``Flowtract.Sql.FnSem.deterministic_unique] },
      { title := "結果が 1 つに決まらない処理を、許される結果の関係として表す", about := "意味論の定義の形によっている。補助定理 conn_absorbs_error は、AND・OR の片方の項が結果を決め、もう片方が失敗する場合に、決まった値とエラーの両方が許される結果であることの例である。一般的な命題は無い。形式命題は未作成。", statements := [] },
      { title := "増分更新を、前回の状態に依存する状態遷移として表す", about := "現行の形式仕様は、増分更新のノードを未対応として拒否する。形式命題は未作成。", statements := [] }],
    scope := ["形式化しているのは、全量再計算（table・view）のパイプラインの意味論である。", "増分更新のノードは、未対応として拒否する（REQ-31）。"],
    limits := ["増分更新のパイプラインについての、いかなる性質。", "形式意味論が、BigQuery の実際の実行を正しく記述していること。", "結果が厳密に決まる範囲の外のパイプラインが、必ず成功すること、結果が 1 つに決まること。"],
    trust := ["BigQuery のエンジンが形式意味論に適合すること（TrustBoundary.EngineConformance）。", "書き込みが不可分であること（実行設定の記載による。REQ-31）。"],
    theorems := [``Flowtract.Sql.Examples.conn_absorbs_error] },
  { id := "REQ-33",
    title := "関数とシグネチャごとの対応状況を、段階を分けた表として示し、根拠の無い「対応済み」を表示しない",
    status := .complete,
    category := "入力と対応範囲",
    shape := .several,
    issues := ["製品実装の対応状況は記録が無く、すべて未実装と表示される。関数レジストリから作る表では、「製品が対応済み」と表示される項目は 1 つも無い（supportTable_not_implemented）。", "対応表が載せるのは、関数とシグネチャだけである。構文、ノードの種類、実行設定の対応状況は、表になっていない（依存閉包のノードごとの対応状況は REQ-31）。", "シグネチャの一覧が完全であるという宣言のレビューは、レビューの記録の名前が書かれていることだけを見る。レビューの内容は確かめない。"],
    purpose := "ある関数が対応済みと表示されていても、それが「意味を形式的に定義した」だけなのか、「変換が証明されている」のか、「製品の実装が証明されている」のかで、信頼できる範囲は違う。また、関数の一部の引数の型だけに対応している場合に、関数全体が対応済みと読まれると、利用者は検証できないものを検証できると思い込む。そこで、関数とシグネチャごとの対応状況を、段階を分けた表として示し、根拠の無い「対応済み」「完全対応」を表示しない。",
    subject := "関数レジストリから作る対応表（シグネチャごとの記録と、関数ごとの要約）と、その検証報告への掲載。",
    guarantees := [
      { title := "対応表は、登録されたすべての関数の、すべてのシグネチャの項目を載せる", about := "", statements := [``Flowtract.Sql.Registry.supportTable_complete] },
      { title := "検証報告の対応表は、関数レジストリの対応表そのものである", about := "シグネチャごとに 1 件、関数ごとに 1 行である。製品の実装を示す項目は 1 つも無く、関数が完全対応と表示されるのは、完全性のレビューの記録がある場合だけである。", statements := [``Flowtract.mkReport_support] },
      { title := "関数を完全対応と表示するのは、シグネチャの一覧が完全であると宣言され、その宣言がレビューされ、すべてのシグネチャに完全な意味論がある場合、ちょうどその場合である", about := "レビュー済みと表示するのは、完全であるという宣言と、レビューの記録の両方がある場合、ちょうどその場合である。", statements := [``Flowtract.Sql.FnSpec.level_full_iff, ``Flowtract.Sql.FnSpec.completeness_reviewed_iff] },
      { title := "実装が形式的に証明されていないものは、製品が対応済みとは表示しない", about := "テストやレビューだけで確かめた実装は、対応済みと表示しない。関数レジストリから作る表は、実装を記録しないので、対応済みと表示される項目を持たない。", statements := [``Flowtract.Sql.SupportRecord.not_shown_without_proof, ``Flowtract.Sql.Registry.supportTable_not_implemented] }],
    scope := ["関数と、そのシグネチャの対応状況に限る。", "表が区別するのは、形式的な意味の定義の有無、変換の証明の有無、製品の実装の有無、実装の確かめ方である。"],
    limits := ["登録されたシグネチャの一覧が、公式のリファレンスに対して本当に完全であること（レビューの記録があることだけを見る）。", "形式的な意味の定義が、GoogleSQL の実際の仕様を正しく記述していること。", "表に無い関数が、製品全体の対象外であること（未対応であって、対象外という意味ではない）。"],
    trust := ["公式のリファレンスと照らした、完全性のレビュー（人が行い、記録の名前だけが表に載る）。", "関数レジストリの内容と、製品の配布物に含まれるレジストリが同じであること。"],
    theorems := [``Flowtract.Sql.SigSpec.support_full, ``Flowtract.Sql.FnSpec.incomplete_not_full, ``Flowtract.Sql.FnSpec.unreviewed_not_full, ``Flowtract.Sql.Registry.functionTable_full, ``Flowtract.Sql.Registry.functionTable_not_implemented, ``Flowtract.Examples.ReportExample.established_support] },
  { id := "REQ-34",
    title := "外部の処理と外部のテーブルを、Lean に明示した契約のもとで検証でき、証明で確かめられない契約は、外部で確かめるべき前提として報告される",
    status := .partly,
    category := "入力と対応範囲",
    shape := .insufficient,
    issues := ["外部の処理（UDF、外部の関数など）の契約を表す定義と、契約を前提とする証明目標は、形式仕様に無い。現行の形式仕様は、関数レジストリに使用可能な定義の無い呼び出しと、table・view 以外の種類のノードを、一律に対応範囲外として拒否する。", "外部のテーブルは、依存グラフのソース（閉包に含めないノード）として扱い、それに求める性質は、仕様の前提として書く。ソースのスキーマを契約として書く専用の構造は無い（スキーマは、コンパイル成果物から読み取ったカタログによる）。", "形式命題のある条件は、どれも他の要件（REQ-08、REQ-16、REQ-31）と共有する命題による。この要件に固有の命題は無い。"],
    purpose := "実務のパイプラインには、UDF や外部の関数、Flowtract が中身を見られない外部のテーブルが含まれる。これらを含むだけで検証できないのでは、使える場面が限られる。一方、「こう動くはずだ」という仮定を黙って置いて証明すると、仮定が誤っていても証明済みになる。そこで、外部の処理とテーブルについての仮定は、利用者が契約として Lean に明示し、証明で確かめられない契約は、外部で確かめるべき前提として報告する。宣言された契約が成り立つことを、Flowtract は確かめない。",
    subject := "外部のテーブルと外部の処理についての契約（スキーマと性質、入力、出力の条件、入出力の関係）と、契約に依る証明の扱い。",
    guarantees := [
      { title := "仕様に明示した前提（外部のテーブルに求める性質を含む）は、すべて報告に挙がる", about := "証明済みの命題は、その前提のもとで成り立つものとして示される。前提が実データで成り立つかどうかは、報告は述べない（外部で確かめる）。", statements := [``Flowtract.mkReport_assumptions] },
      { title := "仕様に明示していない前提に依る証明は、証明済みにならない", about := "外部のテーブルや処理についての仮定を、証明の中で黙って置くことはできない。", statements := [``Flowtract.unstated_assumption_not_proved] },
      { title := "意味論が定まっていない未対応の処理を含む依存閉包は、どんな証拠があっても、検証が成立しない", about := "table・view 以外の種類のノードと、対応範囲に無い閉包について述べる。未対応の処理を、契約で置き換えて受け付ける入口は無い。", statements := [``Flowtract.unsupported_kind_rejected, ``Flowtract.unsupported_closure_rejected] },
      { title := "外部の処理を、入力・出力の条件・入出力の関係を述べた契約のもとで検証できる", about := "契約を表す構造と、契約を前提とする証明目標は、形式仕様に無い。形式命題は未作成。", statements := [] }],
    scope := ["形式命題のある条件は、仕様に明示した前提の扱いと、未対応の処理の拒否に限る。外部の処理の契約を使った証明は、まだ扱っていない。", "同じパイプラインプロジェクトの上流は、外部の入力ではなく、依存閉包に含める（REQ-26）。"],
    limits := ["外部の処理とテーブルが、契約のとおりであること（外部で確かめる）。", "契約の内容が業務上妥当であること。", "関数レジストリに登録された関数の定義が、実際の動作と一致すること。"],
    trust := ["関数レジストリの内容（どの関数に形式的な意味の定義があるか）。", "コンパイル済み SQL の構文解析と名前解決。", "外部のテーブルのスキーマを、コンパイル成果物から読み取る処理。"],
    theorems := [] },
  { id := "REQ-38",
    title := "新旧の実装の出力が、同じ入力と明示された前提のもとで、明示された観測範囲で一致することを、新旧の公式コンパイル成果物から証明できる",
    status := .partly,
    category := "等価性検証",
    shape := .several,
    issues := ["重複・NULL・型・失敗の扱いは、保存（Preserves）と観測（presObs）の定義に含まれており、個別の命題にはなっていない（Preservation.lean に、片側だけの失敗は保存でないことなどの例の定理がある）。", "「同じ入力」は、同じ入力データベースと同じ解釈の環境として扱っている。開始状態と実行文脈を個別に述べる命題は無い。", "要件の命題が無くても等価性検証を行えることは、等価性検証の依頼が要件の命題を入力に持たないという定義の形によっており、命題ではない。", "twoStage_equiv と Examples.Refactoring.refactoring_equivalent は具体例についての定理である（後者は、2 段のパイプラインとそれを 1 段にまとめたものという、異なる 2 つのパイプラインについて、等価性検証が成立する例）。"],
    purpose := "SQL のリファクタリングや性能の改善では、挙動を変えていないことを確かめたい。形式仕様がまだ整っていない既存のパイプラインでも、変更の前後で出力が変わらないことは確かめたい。そこで、通常の要件検証とは別の補助の検証として、新旧の実装の出力が、同じ入力と明示された前提のもとで、明示された観測範囲で一致することを証明できるようにする。等価であることは、業務要件が正しいことを意味しない。",
    subject := "等価性検証における、旧い実装と新しい実装のパイプラインの出力の、明示された観測範囲での一致（保存）。",
    guarantees := [
      { title := "等価性検証が成立したなら、生成された保存の証明目標は、明示された前提のもとで成り立つ", about := "検査器が健全であるという仮定のもとで述べる。証明目標は、依頼が指定した旧い版、新しい版、観測範囲、保存の命題から生成されたものであり、明示された前提は同時に成り立ちうる。", statements := [``Flowtract.equiv_semantic_sound, ``Flowtract.pres_proved_semantics] },
      { title := "成立したなら、形式意味論に適合する実際の実行どうしでも、観測範囲で新旧の出力が一致する", about := "検査器が健全であるという仮定のもとで述べる。旧い版と新しい版の実際の実行が、それぞれのパイプラインの形式意味論が許す結果だけを返し、明示された前提を満たすすべての入力に対して何らかの結果を返すなら、その前提を満たす入力について、観測される結果は新旧で一致する。入力がカタログに適合することは仮定ではなく、明示され確認された前提から導かれる。観測する列は、新旧どちらの対象テーブルのスキーマにもある。", statements := [``Flowtract.equiv_real_preservation] },
      { title := "比べる新旧の実装は、依頼が明示した 2 つの版であり、どちらも検査済みで、実行設定が対応範囲内にある", about := "比べる版を選び、コンパイルするのは、人か CI である。Flowtract は版を登録も管理もしない。別の版の組についての証拠の扱いは REQ-04 が扱う。", statements := [``Flowtract.equiv_versions_sound] },
      { title := "入力が新旧両方のカタログに適合することを含意すると確認された前提が無ければ、成立しない", about := "新しい版のカタログについても、旧い版のカタログについても、明示された前提のどれかが、適合を含意すると確認されていなければならない。", statements := [``Flowtract.missing_conformance_rejected] },
      { title := "保存の証明に必要なものがそろっていなければ、成立しない", about := "保存の証拠が 1 つも無い依頼、反証された保存の証拠や、前提の矛盾が示された保存の証拠を含む依頼は、成立しない。", statements := [``Flowtract.missing_preservation_rejected, ``Flowtract.invalid_preservation_rejected] },
      { title := "新旧どちらかのパイプラインが、結果が厳密に決まる範囲の外にあれば、成立しない", about := "", statements := [``Flowtract.inexact_rejected] },
      { title := "等価性の成立は、業務要件の成立を意味しない", about := "要件検証と等価性検証は別の検証目的であり、必要なら両方を実行する。等価性検証の依頼と報告は、要件の命題を持たない（定義の形による）。補助定理 equivalence_is_not_correctness は、保存が成り立っても要件が成り立たない小さな例（旧い実装の誤りも保存される）であり、製品の検証についての命題ではない。形式命題は未作成。", statements := [] },
      { title := "要件の命題が 1 つも無いパイプラインでも、等価性検証を行える", about := "等価性検証の依頼は、要件の命題を入力に持たない（定義の形による）。形式仕様が整っていないパイプラインへの段階的な導入は、特別な検証方式ではない。形式命題は未作成。", statements := [] }],
    scope := ["等価性検証に限る。通常の要件検証とは別の操作（equiv）である。", "新旧のパイプラインがともに、結果が厳密に決まる範囲（exact fragment）にある場合に限る。", "一致を求めるのは、仕様に明示された観測範囲と、明示された前提を満たす入力についてである（観測範囲は REQ-39）。"],
    limits := ["観測範囲の外の列や性質が変わっていないこと。", "明示された前提を満たさない入力に対する挙動。", "旧い版の挙動が正しいこと（保存は正しさではない）。", "実際のエンジンが形式意味論に適合し、結果を返すこと（定理の仮定であり、証明されるものではない）。", "明示された前提が実際のデータで成り立つこと（外部で確かめる）。"],
    trust := ["BigQuery のエンジンが、ノードごとの形式意味論に適合し、許容される入力に対して結果を返すこと。", "検査器の健全性（CheckersSound として仮定する）。前提がカタログへの適合を含意するという確認を含む。", "コンパイル済み SQL の構文解析と名前解決、カタログ（テーブルのスキーマ）の読み取り。", "利用者が指定した 2 つのコンパイル成果物が、比べたい版のものであること。"],
    theorems := [``Flowtract.equivalent_iff, ``Flowtract.equivalent_isSound, ``Flowtract.conformanceOk_iff, ``Flowtract.exactOk_iff, ``Flowtract.presDefOk_iff, ``Flowtract.preserves_real_of_exact, ``Flowtract.overapprox_equiv_not_real, ``Flowtract.Pipeline.dag_preservation_transfer, ``Flowtract.Sql.sql_preservation_transfer, ``Flowtract.Pipeline.twoStage_equiv, ``Flowtract.Examples.Refactoring.refactoring_equivalent, ``Flowtract.equivalence_is_not_correctness] },
  { id := "REQ-39",
    title := "新旧を比べる観測範囲を明示し、何も比べない等価性検証を成立とせず、比べていない範囲について等価を主張しない",
    status := .partly,
    category := "等価性検証",
    shape := .several,
    issues := ["観測範囲は識別子（ダイジェスト）として扱う。実際に観測する列は、保存の命題の定義の側にあり、識別子と定義の対応（定義を与えるライブラリの内容）は、証明の外にある。", "空の観測範囲の判定は、観測する列が 1 つも無いことである。列のほかの観測のしかた（性質だけを比べるなど）は、定義に無い。", "除外の理由を仕様に書く構造は無い。", "観測する列の型が新旧で同じであることは、成立の条件にしていない。求めるのは、列の番号が新旧どちらの対象テーブルのスキーマにもあることだけである。"],
    purpose := "等価性は、何を比べたかによって意味が変わる。比べる範囲（観測範囲）を黙って狭められると、意図しない変化を見逃す。何も比べなければ、どんな変更も等価になる。そこで、比べる範囲を仕様に明示し、明示した範囲についてだけ一致を求め、比べていない範囲については何も主張しない。",
    subject := "保存の証明で新旧の出力を比べるときの観測範囲（どの列を比べ、何を除外するか）。",
    guarantees := [
      { title := "成立した等価性検証が一致を述べるのは、依頼が指定した対象テーブルと観測範囲についての、保存の命題の定義が観測する列である", about := "報告には、その観測する列が並び、1 つ以上あり、どれも新旧両方の対象テーブルのスキーマにある列である。", statements := [``Flowtract.equiv_real_preservation, ``Flowtract.equivReport_scope] },
      { title := "観測する列が、新旧どちらかの対象テーブルに無い等価性検証は、成立しない", about := "新旧どちらかの版の対象テーブルのスキーマが分からない場合も、成立しない。存在しない列だけを観測して、何も比べないまま成立することはない。", statements := [``Flowtract.out_of_range_scope_rejected, ``Flowtract.unknown_target_schema_rejected] },
      { title := "何も観測しない等価性検証は、成立しない", about := "保存の命題の定義が、観測する列を 1 つも持たなければ、依頼は受け入れられない。", statements := [``Flowtract.empty_scope_rejected] },
      { title := "比べていない範囲については、等価であるとも、等価でないとも報告しない", about := "報告が持つのは、観測する列と、その範囲での成否だけである。補助定理（intentional_change_preserved、intentional_change_not_full）は、範囲を限った保存が成り立ち、全体の保存は成り立たない例である。一般的な命題は無い。形式命題は未作成。", statements := [] }],
    scope := ["等価性検証の、保存の証明に限る。"],
    limits := ["観測範囲の選び方が業務上妥当であること。", "除外した範囲の挙動が、意図したとおりであること。"],
    trust := ["観測範囲の識別子（ダイジェスト）が内容を一意に表すこと。", "保存の命題の定義を与えるライブラリの内容（識別子と、観測する列の対応）。"],
    theorems := [``Flowtract.scopeOk_iff, ``Flowtract.scopeRangeOk_iff, ``Flowtract.intentional_change_preserved, ``Flowtract.intentional_change_not_full] },
  { id := "REQ-43",
    title := "利用者が指定した 2 つの要件の集合を比べ、追加・変更・削除された命題を漏れなく示す",
    status := .partly,
    category := "要件の記述と閲覧",
    shape := .several,
    issues := ["目的のツリー（目的・目標・手段）の違いは、比較の結果に追加と削除として入る（定義 diff による）が、それを直接述べる命題は無い。", "「履歴を持たない」ことは命題ではない（過去の版を保存する構造が形式仕様に無いことによる）。"],
    purpose := "要件が変わったとき、何が追加され、何が変わり、何が消えたかを、人が見落とさずに確認できるようにする。Flowtract は履歴を持たず、利用者が指定した 2 つの要件の集合を比べる。構造の違いを示すのであって、意味が同じか違うかを判定するのではない。",
    subject := "2 つの要件の集合の比較（最終テーブルごと、およびテーブルに紐づかない要件）。",
    guarantees := [
      { title := "新しい集合の命題は、すべて分類される", about := "変更なし、追加、変更のいずれかである。", statements := [``Flowtract.RequirementDiff.new_classified] },
      { title := "古い集合の命題は、比較から消えない", about := "残っているか、削除として挙がる。削除が正しいかどうかは、Flowtract の外で判断する。", statements := [``Flowtract.RequirementDiff.old_classified, ``Flowtract.Catalog.removed_listed] },
      { title := "どの一覧にも挙がらない命題は、文も前提も依存も同じである", about := "追加・変更・影響の可能性あり・影響未確認のどれにも挙がらない命題について述べる。", statements := [``Flowtract.Catalog.unlisted_unaffected] },
      { title := "依存の情報を取得できないものは「影響未確認」とし、「変更なし」としない", about := "「影響なし」とするのは、推移的な依存が両方の集合で同じであると確かめられたときだけである。", statements := [``Flowtract.Catalog.impact_unconfirmed, ``Flowtract.Catalog.unaffected_same_dependencies] },
      { title := "最終テーブルの対応づけで、曖昧なものを先頭一致で決めない", about := "新しい集合の最終テーブルは、新規であるか、古い集合のただ 1 つの仕様と比較されるか、曖昧なものとして挙がる。要件が無くなった最終テーブルも、すべて挙がる。", statements := [``Flowtract.Catalog.diff_covers_new, ``Flowtract.Catalog.diff_covers_removed] },
      { title := "要件の題名・分類・目的と対象の文・条件の文・注記・命題の割り当ての違いは、変更の種類として名指される", about := "同じ識別子の 2 つの要件について、変更の種類が 1 つも挙がらなければ、2 つは同じである。比較に挙がる要件は、追加か、変更（古い側と対にして）として残る。", statements := [``Flowtract.Catalog.itemChanges_nil, ``Flowtract.Catalog.itemDelta_covers] },
      { title := "形式命題の無い条件の追加と削除も、最終テーブルごとの違いに示される", about := "新しい集合にだけある条件は追加に、古い集合にだけある条件は削除に、ちょうどそれだけが挙がる。", statements := [``Flowtract.Catalog.unformalized_change_listed] },
      { title := "目的・目標・手段とのつながりの変更も、比較に示される", about := "比較の結果は、目的のツリーの項目の追加と削除を持つ（定義の形による）。それを直接述べる命題は無い。形式命題は未作成。", statements := [] }],
    scope := ["比較するのは、利用者が指定した 2 つの集合である。2 つ目を指定しなければ、比較は行わない（REQ-03）。", "要件の比較の表示であり、検証の方式ではない。比較の結果は、検証の対象も成否も変えない。"],
    limits := ["依存の変化を検出しても、それは意味が異なることの証明ではない。違いが挙がらないことも、意味が同じであることの証明ではない。", "要件の削除や変更が正しいこと。"],
    trust := ["識別子（ダイジェスト）が内容を一意に表すこと。", "過去の版の取り出し（Git など、Flowtract の外）。"],
    theorems := [``Flowtract.RequirementDiff.mem_removed_iff, ``Flowtract.Catalog.change_empty_iff, ``Flowtract.Catalog.general_unlisted_unaffected, ``Flowtract.Catalog.uniqueArtifact_sound, ``Flowtract.Catalog.declChanges_complete, ``Flowtract.Catalog.textChanges_same_content, ``Flowtract.Catalog.depsOf_none, ``Flowtract.Examples.ReviewExample.comparison_shown] },
  { id := "REQ-45",
    title := "Lean に習熟していない人でも、命題が何を述べているかを、その場で必要な知識を得ながらレビューできる",
    status := .partly,
    category := "要件の記述と閲覧",
    shape := .several,
    issues := ["数学記法の規則の表（Generator/Math.lean）は、形式仕様（Flowtract の名前空間）の外にある。規則が網羅的であること、記号の説明が規則ごとにちょうど 1 つであることを述べる命題は無い。", "形式命題のある条件は、要件カタログ（REQ-03）と同じ表示モデルについての定理に依っている。", "畳んだ表を、検査に通ったときだけ示すこと、表の入力の列挙が完全であることは、生成器の動作と生成時のカーネル検査によっており、一般の定理ではない。", "ドキュメントコメントの中の「意味」「例」「変数」の段落を取り出す処理は、生成器の動作であり、形式命題は無い。"],
    purpose := "要件が正しいか、足りているかを判断するのは人であり、その人が Lean に習熟しているとは限らない。Lean の表記を読めないために、命題が何を述べているかを確かめられなければ、レビューは、形式化した者を信じることに置き換わってしまう。そこで、命題を、言葉で書かれた条件、標準的な数学の記法、記号の読み方と意味、参照している定義とともに示し、読み手がその場で必要な知識を得られるようにする。表示するものはすべて Lean の内容から機械的に導き、推測で補わない。",
    subject := "要件カタログのうち、命題の構造の表示、数学記法による式、記号の説明、変数と参照定義の表示、作者が書いた説明と具体例の表示、表。",
    guarantees := [
      { title := "表示する論理構造は、元の項をちょうど表す", about := "表示する構造から元の項を復元できる。異なる文が同じ構造で表示されることはない。構造に分けられない部分も、落とされずに残る（復元できることによる）。", statements := [``Flowtract.Catalog.toTm_ofTm, ``Flowtract.Catalog.ofTm_injective] },
      { title := "宣言は、その型と本体をちょうど表す構造で表示される", about := "参照している定義をその場で開いたときに示す内容も、この表示である。", statements := [``Flowtract.Catalog.declView_faithful] },
      { title := "読みやすい表示のほかに、省略の無い完全形があり、完全形は項を決める", about := "同じ完全形で表示される 2 つの文は同じ項を持ち、同じ完全形で表示される 2 つの宣言は同じ型と同じ本体を持つ。", statements := [``Flowtract.Catalog.statementView_complete, ``Flowtract.Catalog.declView_complete] },
      { title := "索引に挙げた要件は、どれもページを持ち、抽出できた文のそれぞれに表示がある", about := "抽出できなかった文は、欠けているものとして一覧に挙がる（diagnostics_complete、REQ-03）。", statements := [``Flowtract.Catalog.display_general] },
      { title := "ドキュメントコメント（意味の説明や具体例を含む）は、書かれたとおりに示し、書かれていなければ無いと示す", about := "具体例は任意の説明で、検査も管理もしない。説明や例を、名前や型から推測で作らない。段落に分けて示す処理は生成器の動作で、この命題の文には現れない。", statements := [``Flowtract.Catalog.statementView_faithful, ``Flowtract.Catalog.statementView_unavailable] },
      { title := "畳んだ表が検査に通るのは、すべての入力が覆われ、当てはまる行がどれも元の表と同じ結果を与えるとき、かつそのときに限る", about := "検査に通らない表を示さないことは生成器の動作で、この命題の文には現れない。", statements := [``Flowtract.Table.agrees_iff] },
      { title := "数学記法の式は、表示モデルを項に読み戻し、元の項と一致したときだけ示す", about := "生成のたびに行う実行時の照合であり（Generator/Math.lean）、定理ではない。規則が当てはまらない部分は Lean の表記のまま残し、似ているだけの記号に置き換えない。製品の実装の検査に委ねる。", statements := [] },
      { title := "記号の説明は、変換の規則ごとに 1 つの、固定の項目である", about := "記号、読み方、意味は人が書いた固定の文である。同じ記号でも型が違えば別の規則であり、別の項目になる。式の下には、その式が使う記号だけを示す。生成器の動作である。製品の実装の検査に委ねる。", statements := [] },
      { title := "変数は型と有効範囲とともに示し、参照している定義は、その場で開ける", about := "ページを行き来しなくても読める。生成器と描画の動作である。製品の実装の検査に委ねる。", statements := [] },
      { title := "形式命題の無い条件は、表示モデルから落ちない", about := "索引の要件の条件は、命題を挙げていないものも含めて、題名と説明を書かれたとおりに、同じ順で表示モデルに持つ。命題を挙げていない条件は、文の無い条件として残る。それを「形式命題は未作成」として通常の表示に示すことは描画の動作で、この命題の文には現れない。", statements := [``Flowtract.Catalog.display_conditions] }],
    scope := ["Flowtract が生成する要件カタログの表示に限る。", "形式命題のある条件は、表示モデル（Lean の定義）についてのものである。式・記号の説明・変数と定義の表示は、生成器（formal/Generator）とブラウザの描画の動作である。"],
    limits := ["読み手が実際に理解できること。人が判断することであり、証明されることはない。", "説明文（記号の読み方と意味、作者が書いた題名・目的・条件の文、具体例）の言い回しが適切であること、命題と同じ意味であること。機械的には検査しない。", "ブラウザでの描画が表示モデルのとおりであること（証明の外にある）。", "数学記法の照合が及ばない部分: 規則が表示しない引数（暗黙の引数、インスタンス）は運ぶだけで、組み立て直してはいない。葉の文字列は Lean の表示器の出力である。"],
    trust := ["生成器（formal/Generator）の実行: 数学記法への変換と読み戻しの照合、表の入力の列挙とカーネル検査。", "Lean の表示器（葉の表記）。", "記号の説明を書いた人。", "コンパイルされた Lean コードの実行、表示モデルの直列化、ブラウザでの描画（MathML を含む）。"],
    theorems := [``Flowtract.Catalog.GeneralItem.direct_or_supporting] },
  { id := "REQ-46",
    title := "最終テーブルごとに 1 つの要件体系を持ち、変更のたびに作り直さずに更新でき、複数の最終テーブルから共通の定義と前提を参照できる",
    status := .notFormalized,
    category := "要件の記述と閲覧",
    shape := .insufficient,
    issues := ["形式仕様では、検証の依頼は 1 つの最終テーブルの 1 つの仕様を対象とし（検証の成立の条件に、仕様の対象と依頼の対象の一致がある）、カタログは最終テーブルごとにページを持つ。これらとこの要件の条件との対応を述べる命題は無い。", "同じ最終テーブルについて仕様が 2 つ与えられた場合の扱いは、比較での対応づけ（REQ-43）にあるだけである。"],
    purpose := "データパイプラインは、最終アウトプットのテーブルまたはビューを生成するための処理群である。要件は、変更の案件ごとではなく、その最終テーブルが満たすべきこととして 1 つにまとまっていなければ、いま何が求められているのかが分からなくなる。変更は要件体系を更新するきっかけであって、要件の管理の単位でも、検証の単位でもない。",
    subject := "最終テーブル（またはビュー）と要件体系の対応、要件体系どうしでの定義と前提の共有。",
    guarantees := [
      { title := "要件体系は最終テーブル（またはビュー）ごとに 1 つで、複数の目的・目標・手段・要件・条件・形式命題を持てる", about := "物理的に 1 つの Lean ファイルに集めることは求めない。形式命題は未作成。", statements := [] },
      { title := "検証は、現在入力された仕様だけを使い、変更の案件ごとの要件体系も、以前の版の要件も求めない", about := "変更は、既存の要件体系の更新として行う。要件検証の依頼は、仕様を 1 つと実装の版を 1 つだけ持ち、以前の版の要件も、要件の版の登録も入力に持たない（定義の形による）。これを述べる命題は無い。形式命題は未作成。", statements := [] },
      { title := "複数の最終テーブルの要件体系が、共通の定義と前提を参照できる", about := "Lean が備える定義とモジュールの仕組みを使い、Flowtract 独自の管理の仕組みを重ねて作らない。製品の実装の検査に委ねる。", statements := [] },
      { title := "要件体系の履歴・変更・承認を、Flowtract は管理しない", about := "履歴は Git などの外部の仕組みに委ねる。製品の実装の検査に委ねる。", statements := [] }],
    scope := ["要件体系の単位と、定義の共有に限る。"],
    limits := ["要件体系に、必要な業務条件がすべて書かれていること（人がレビューで判断する）。", "要件体系の分け方が、業務上適切であること。"],
    trust := ["Lean のモジュールと定義の参照の仕組み。"],
    theorems := [] },
  { id := "REQ-47",
    title := "形式命題のまだ無い条件を要件に書け、その条件は、形式化されていないものとして、証明済みの条件と取り違えなく扱われる",
    status := .complete,
    category := "要件の記述と閲覧",
    shape := .several,
    issues := ["仕様の識別情報は、形式命題の無い条件を、条件を見分ける名前の一覧として持つ。その一覧が、Lean に書かれた条件のうち命題の無いものと一致することは、読み取りの処理に依っており、命題ではない。", "カタログの側の表示（形式命題の無い条件を、その旨とともに示す）は、生成器と描画の動作である（REQ-45）。"],
    purpose := "既存のパイプラインに、最初からすべての業務条件を形式化して臨むことはできない。5 つの条件のうち 2 つだけを形式化した段階でも使い始められなければ、導入が進まない。そのとき、形式化していない条件まで確かめられたように見えてはならない。逆に、形式化していない条件が残っていることを理由に、形式化した条件の証明の成功が否定されてもならない。段階的な導入は、検証方式の違いではなく、形式仕様の成熟度の違いとして扱う。",
    subject := "要件に書かれた条件のうち、対応する形式命題を持たないものの扱い。",
    guarantees := [
      { title := "形式命題の無い条件があっても、形式化済みの条件の検証の成否は変わらない", about := "依頼の仕様は、入力の本文から読み取ったものと、この一覧も含めて一致しなければならない。その一致が同じように成り立つなら、仕様の「形式命題の無い条件」の一覧だけが違う 2 つの依頼について、検証の成否は同じである。", statements := [``Flowtract.verify_ignores_unformalized] },
      { title := "形式命題の無い条件は、報告で、形式化されていない条件の一覧にだけ現れる", about := "条件の成否、命題ごとの行、終了の大分類のどれも変わらず、形式化されていない条件について何かを主張する行は無い。", statements := [``Flowtract.report_ignores_unformalized] },
      { title := "形式命題の無い条件は、カタログの表示モデルから落ちない", about := "最終テーブルのページは、仕様の全体を、形式命題の無い条件の一覧も含めて持つ。索引の要件の条件は、命題を挙げていないものも含めて、題名と説明を書かれたとおりに持つ。それを「形式化されていない」として画面に示すことは描画の動作で、これらの命題の文には現れない（REQ-45）。", statements := [``Flowtract.Catalog.page_of_artifact, ``Flowtract.Catalog.display_conditions] }],
    scope := ["形式化された条件はすべて検証する（REQ-24）。検証の対象となるコードは、形式化の進み具合に依らず、依存閉包の全体である（REQ-26）。", "総合評価や成熟度の評価は出さない。"],
    limits := ["要件に書かれていない業務条件があるかどうか（Flowtract には判定できない。人がレビューで判断する）。", "条件の文と、対応づけられた形式命題の意味が一致していること。", "形式化されていない条件が成り立つこと。"],
    trust := ["Lean の仕様から、命題の一覧と、形式命題の無い条件の一覧を読み取る処理。"],
    theorems := [] }]

end Flowtract.Traceability
