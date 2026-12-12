import Flowtract.Rejections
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
import Flowtract.ReviewModel
import Flowtract.Examples.Review
import Flowtract.Examples.Report
import Flowtract.Examples.Incremental
import Flowtract.Obligations
import Flowtract.Effects
import Flowtract.Examples.Interface
import Flowtract.Extract
import Flowtract.SemanticsDigest
import Flowtract.Table

/-!
# Flowtract.Traceability — requirements, their conditions and the propositions that state them

The requirement system of Flowtract after the owner's decisions of 2026-12-12
(`docs/requirements.md` v0.6 describes it for readers; this file is the source of truth).
The scope of responsibility and the structure of purposes, goals and means
(`Flowtract.Purposes`) follow the owner's design decisions. Whether the individual
propositions are faithful to the conditions written in words is a matter of semantic
review, which is not finished; an independent AI review of a formalization is not a
mathematical guarantee, and a checked proof says nothing about it.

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

Numbers that no longer appear (REQ-02, 09, 10, 15, 27, 29, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44) were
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
    purpose := "要件を書くのは外部の AI と人であり、Flowtract は AI を呼ばない。Flowtract が受け持つのは、そのための材料を機械可読な形で渡すことと、できあがった下書きを機械的に検査することである。材料が足りなければ、書き手は推測で補うことになり、依存の情報が取得できないことを「依存なし」と読めば、誤った定義の上に要件を書くことになる。",
    subject := "外部の AI に渡す作業パッケージ（要件の新規作成と変更）と、要件の下書きの構造検査。",
    guarantees := [
      { title := "新しい要件の作成は、対象の指定だけで始められる", about := "既存の要件・証明・パイプラインが無くても、作業パッケージを作れる。パッケージは、対象と、定義ライブラリの定義のそれぞれ（識別子と、手に入る場合はその Lean の文）を含む。どの定義にも文が付いていることは、この命題は述べない（パッケージが使えるとされる条件が、別に扱う）。", statements := [``Flowtract.Assist.formalize_package] },
      { title := "要件の変更では、現行の要件一式を受け取れる", about := "現行の仕様、その対象、すべての命題と前提の Lean の文、参照する定義を、作業パッケージに含める。", statements := [``Flowtract.Assist.amend_gives_current] },
      { title := "要件が依存する定義は、パッケージに入っているか、不足として報告される", about := "依存の情報を取得できないものを「依存なし」として扱わない。", statements := [``Flowtract.Assist.requirement_dependencies] },
      { title := "作業パッケージが使えるとされるのは、名指すものすべてに Lean の文が付き、依存が確定しているときだけである", about := "識別子（ダイジェスト）だけを渡しても、内容を渡したことにはならない。", statements := [``Flowtract.Assist.usable_iff] },
      { title := "作成段階の構造検査が問題を報告しないのは、下書きが構造的に健全なとき、かつそのときに限る", about := "構造的に健全とは、仕様が整っていて、対象が指定のものと一致し、明示された前提と命題の文がどれも定義されていることである。この検査は、パイプラインも証明も必要としない。", statements := [``Flowtract.Assist.draftProblems_nil_iff] },
      { title := "形式命題が 1 つも無い下書きも、ほかに構造上の問題が無ければ、構造検査に通る", about := "命題も前提もまだ無く、条件が言葉だけで書かれた下書きには、構造上の問題が報告されない。要件の構造が正しいこと、条件が形式化されていること、形式化された条件が証明されていることは、別のことである。命題が 1 つも無い仕様の検証は成立しない（REQ-24）。", statements := [``Flowtract.Assist.draft_without_proposition_ok] }],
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
      { title := "目的のツリーと要件の一覧に構造上の問題が報告されないなら、識別子は一意で、どの目標も根に届き、参照はただ 1 つの要件を指す", about := "構造上の問題は報告するだけで、検証の成否の条件にはしない（検証の成立の条件が、目的のツリーを入力に持たないことによる。定義の形によるもので、この命題は述べない）。目的と要件のつながりが妥当かどうかも、この命題は述べない。", statements := [``Flowtract.Catalog.outline_wellformed] },
      { title := "要件の表示は、検証報告にも実装の指定にも左右されない", about := "報告と実装を与えても与えなくても、ページの分類・要件の表示・Lean の文は同じである。報告が無ければ、どのページの結果も空（検証結果は提供されていない）である。", statements := [``Flowtract.Catalog.catalog_without_results] },
      { title := "結果を「この要件とこの実装のもの」と表示するのは、対応が確認できたときだけである", about := "その報告は与えられた報告の 1 つで、最終テーブルと仕様の本文の識別子が仕様のものと一致し、実装の識別がカタログ生成時に指定されたものと一致する。実装を指定しなければ、どの結果もそう表示されない。", statements := [``Flowtract.Catalog.current_identified, ``Flowtract.Catalog.no_current_without_implementation] },
      { title := "比較は、比較対象が与えられたときだけ、与えられた 2 つの集合について行う", about := "比較対象が無ければ差分は無い。比較対象を与えても、ページは変わらない。差分の内容は REQ-43 が扱う。", statements := [``Flowtract.Catalog.catalog_without_baseline] },
      { title := "検証が成立したとき、表示される命題と前提は、証明された命題と前提である", about := "検査器が健全で、検証の実装が成立の条件を満たすという仮定のもとで、表示される命題は仕様の命題であり、表示される文と前提についての証明目標が成り立ち、その前提は同時に成り立ちうる。", statements := [``Flowtract.Review.shown_is_proved] },
      { title := "カタログは、AI・サーバー・証明を使わずに、同じ入力から同じ内容の、1 つの自己完結した HTML として生成される", about := "生成器と描画の動作である。製品の実装の検査に委ねる。", statements := [] }],
    scope := ["カタログの表示モデル（何を、どの項目に載せるか）に限る。モデルから HTML への描画は、形式命題の対象でない。", "仕様、ライブラリの項目、依存の情報、検証報告、比較対象は、与えられたものとして扱う。カタログは、実装を指定しなくても生成できる。"],
    limits := ["表示される要件が、業務上妥当であること、足りていること。", "作者が書いた題名・目的・条件の文・ドキュメントコメントが、Lean の命題と同じ意味であること。", "HTML が表示モデルのとおりに描画されること。", "与えられた検証報告の内容が正しいこと（カタログは報告を表示するだけで、検証し直さない）。", "報告の命題の行が「証明済み」であることが、その報告の検証が成立していることを意味すること。行は、その報告の検証の条件の成否とあわせて読む（来歴の照合に通らなかった報告でも、行は「証明済み」でありうる）。カタログが行を命題に結びつけるのは、行のキーと文の識別子が、その命題のものと一致するときだけであり、報告の条件の成否は、結びつけの条件にしていない。", "命題が証明されていることが、目的が達成されたこと、要件が足りていることを意味すること。"],
    trust := ["Lean の環境から宣言・原文・依存を読み取る処理。", "コンパイルされた Lean コードの実行、表示モデルの直列化、HTML への描画。", "識別子（ダイジェスト）が内容を一意に表すこと。", "shown_is_proved については、検査器の健全性（証明検査器、反例と充足可能性の検査）。"],
    theorems := [``Flowtract.Catalog.declChangeKinds_nil, ``Flowtract.Catalog.conclusionChange_nil, ``Flowtract.Catalog.conclusionUnconfirmed_only_shifted, ``Flowtract.Table.agrees_iff, ``Flowtract.Table.applies_values, ``Flowtract.Table.agrees_self, ``Flowtract.Catalog.isChain_cons, ``Flowtract.Review.canonicalOf_inj, ``Flowtract.Catalog.toTm_ofTm, ``Flowtract.Catalog.ofTm_injective, ``Flowtract.Catalog.close_telescope, ``Flowtract.Reach.reach_covers, ``Flowtract.Catalog.Tm.tokens_injective, ``Flowtract.Catalog.Tm.tokens_prefix, ``Flowtract.Catalog.toTm_mkApp, ``Flowtract.Catalog.report_shown, ``Flowtract.Catalog.conclusion_from_report, ``Flowtract.Catalog.declView_references, ``Flowtract.Catalog.display_diagnostics, ``Flowtract.Catalog.diagnostics_complete, ``Flowtract.Catalog.projectOf_library, ``Flowtract.Catalog.projectOf_deps, ``Flowtract.Catalog.projectOf_general, ``Flowtract.Catalog.nameTable_get, ``Flowtract.Catalog.tableOf_get, ``Flowtract.Catalog.mem_users, ``Flowtract.Reach.reach_eq_impl, ``Flowtract.Review.success_covered_sound, ``Flowtract.Review.successCovered_iff, ``Flowtract.Review.mem_successObligations, ``Flowtract.Examples.ReviewExample.propositions_shown, ``Flowtract.Examples.ReviewExample.not_guaranteed_shown, ``Flowtract.Examples.ReviewExample.structure_shown, ``Flowtract.Examples.ReviewExample.parts_shown, ``Flowtract.Examples.ReviewExample.complete_shown, ``Flowtract.Examples.ReviewExample.doc_shown, ``Flowtract.Examples.ReviewExample.dependencies_shown, ``Flowtract.Examples.ReviewExample.dependencies_unavailable, ``Flowtract.Examples.ReviewExample.without_results, ``Flowtract.Examples.ReviewExample.with_report] },
  { id := "REQ-04",
    title := "何を検証するか（仕様・実装・証明目標）を識別し、別の仕様や別の実装について作られた証拠を、検査せずに受け付けない",
    status := .complete,
    category := "証跡と来歴",
    shape := .several,
    issues := ["識別子（ダイジェスト）を、仕様の本文やコンパイル成果物から計算する処理は、形式化していない。", "意味論のダイジェストを実際の Lean の環境から計算する処理（宣言の読み取りと要約関数）は、形式仕様の外にあり、検証エンジンとともに実装する（未実装）。形式仕様が定めるのは、読み取った宣言の一覧からダイジェストの対象範囲と値を決める関数（SemanticsDigest.closure、digest）と、その性質である。検査器の一式が持つ値（Checkers.semantics）がこの関数の値であることは、信頼境界である。", "意味論のダイジェストについての命題のうち、「変われば値が変わる」「同じ値なら内容が同じ」は、要約関数がその 2 つの入力で衝突しないという仮定を明示した形で述べている。衝突しないことは証明していない。この 2 つの命題の内容は、その仮定にほぼ尽きる。", "ダイジェストの対象の外に、意図して置いている宣言がある: 証明目標の生成（genGoal）と、受理の判定（verify、classify、証拠の判定、前提の範囲や型の検査など）。証明目標は毎回生成し直し、証拠が宣言する目標と照合するので、これらの変更は、古い証拠を現在の目標の証明として数えることにつながらない。", "SQL から形式モデルへの変換（ノードの定義の解決。Elab.resolve、Checkers.resolve）は、今の出発点のどれからも届かない: 証明目標の意味（Goal.denote）は、変換の結果を引数として受け取るだけである。したがって、変換が変わると、同じ SQL についての証明目標の意味は変わるが、ダイジェストは変わらない（そのとき証拠の来歴で変わりうるのは、利用者向けの識別であるツールの版だけである）。変換は今は信頼境界（読み取りの忠実さ）であり、Lean の定義ではない。変換を Lean の定義として実装するとき（E2）には、その定義を出発点の一覧に加える必要がある。E2 の前提事項として残す。今は、見せかけの出発点は加えていない。"],
    purpose := "証明は、特定の仕様、特定の実装についてのものである。別の仕様や別の実装に対して作られた証拠を、今回の結果として受け付けると、検証していないものが証明済みになる。以前の検証の結果を持ち越す場合も同じである。そこで、検証する仕様・実装・証明目標を識別し、証拠が今回の検証のものであることを確かめる。証拠に書かれた記録を信じるのではなく、毎回、今回生成した証明目標に対して検査する。",
    subject := "検証の依頼（仕様、実装、証拠）と、証拠が宣言する証明目標および来歴の記録（仕様の本文の識別子、ツールの版）との照合。",
    guarantees := [
      { title := "証明目標は、種類・対象・実装の版・命題の文・前提を決める", about := "2 つの証明目標が同じなら、これらはすべて同じである。どれか 1 つでも違えば、別の証明目標である。実装の版は、意味論のダイジェストを含む。", statements := [``Flowtract.genGoal_inj] },
      { title := "証明目標は、どの意味論のもとで述べられたかを、機械的に計算したダイジェストで識別し、別の意味論のもとで作られた証拠を、現在の意味論についての証明として数えない", about := "手で付ける意味論の版名は無い。宣言する証明目標の意味論のダイジェストが、検証している実装の版のものと違う証拠は、検査器の答えが何であっても「証明済み」にならない。証明と反例については、そのような証拠の「使われなかった理由」は「別の意味論」であり、理由が「別の意味論」になるのは、ダイジェストが違うとき、ちょうどそのときである。実装の識別が、実行中のツールのものと違うダイジェストを持つ依頼では、検証は成立しない（REQ-31 の条件。終了の大分類は対応範囲外）。Flowtract 本体のバージョンは、ツールの版の一覧の 1 項目で、利用者向けの識別情報である。証拠の来歴と報告には入るが、証明目標には入らない。", statements := [``Flowtract.other_semantics_not_proved, ``Flowtract.declaredGoalMismatch_otherSemantics_iff] },
      { title := "意味論のダイジェストの対象は、証明目標の意味を定める宣言と、そこから参照をたどって届くすべての宣言の内容であり、対象の外の変更では値が変わらない。対象が違えば値が違うことは、要約関数が衝突しないという仮定のもとでだけ述べる", about := "出発点の宣言は一覧として明示する（SemanticsDigest.roots: 証明目標の意味、前提の充足可能性の意味、依存閉包が対応範囲にあるかの判定、対象テーブルのスキーマ、関数レジストリ）。対象範囲は、出発点をすべて含み、参照について閉じている（各項目の参照先は、その宣言の実際の参照先である）。別の環境で、出発点が同じ内容識別子に解決され、範囲の中の宣言の参照先が同じなら、ほかの宣言がどう違っても、範囲もダイジェストも同じである（意図した設計: 意味論に関わらない変更で識別は変わらない）。一方の環境の範囲にある宣言の内容識別子が、他方の範囲に無ければ、要約関数がその 2 つの範囲で衝突しない限り、ダイジェストは違う。ダイジェストが同じなら、衝突が無い限り、同じ出発点の下の依存グラフが同じである。「衝突しない」は仮定として命題に書いてあり、証明していない。この 2 つの命題が述べるのは、「範囲が違い、要約関数がその 2 つの範囲で衝突しなければ、値が違う」ことだけである。意味論に影響する変更が識別値に反映されることの実質は、命題にではなく、信頼境界にある: 宣言の内容識別子がその内容を表すこと、要約関数、出発点の選択。出発点から届かない宣言の変更は、値を変えない: 証明目標の生成と受理の判定（毎回やり直して照合するので、意図して対象の外に置く）、および、SQL から形式モデルへの変換（どの出発点からも届かない。下の未解決事項）。出発点の宣言が環境に無ければ、ダイジェストは無い（既定の値で代えない）。宣言の内容識別子は、名前・種類・型・本体・構成要素から計算した値で、説明文と原文の書き方は含まない。Lean 本体と Std の宣言は、名前・型・配布物の識別で識別し、それ以上たどらない。定理の証明は対象に含まない。走査は、カタログと作業パッケージが使うのと同じ定義（Reach.reach）である。版の一覧も、履歴も、互換性の表も持たない。", statements := [``Flowtract.SemanticsDigest.closure_covers, ``Flowtract.SemanticsDigest.closure_stable, ``Flowtract.SemanticsDigest.digest_stable, ``Flowtract.SemanticsDigest.digest_sensitive, ``Flowtract.SemanticsDigest.digest_eq_same_semantics, ``Flowtract.SemanticsDigest.missing_root_no_digest] },
      { title := "別の仕様の本文、または別のツールの版に対して作られた証拠を 1 つでも含む依頼は、検証が成立しない", about := "黙って無視するのではなく、依頼の全体を成立させない。", statements := [``Flowtract.stale_spec_rejected, ``Flowtract.stale_tools_rejected] },
      { title := "別の実装の版についての証拠だけでは、検証は成立しない", about := "ある命題について、その命題に出された証拠のどれもが、今回の実装の版と違う版についての証明目標を宣言しているなら、成立しない（ほかの命題への証拠が今回の版のものであっても同じである）。以前の検証の結果は持ち越せない。", statements := [``Flowtract.stale_rejected] },
      { title := "別の実装の版についての証拠は、現在の実装の証明として数えず、使われなかった証拠として理由とともに報告し、検証の成立は妨げない", about := "仕様の命題に当たるが、宣言する証明目標が、現在の仕様と実装の版から今回生成した証明目標と違う証拠（別の実装の版についての証明や反例など）の判定は「エラー」であり、証明済みにも、反証にも、証拠の矛盾を作る証明にもならない。そのような証拠は、報告の「使われなかった証拠」の一覧に、理由（別の意味論、別の実装の版、または別の証明目標）と、宣言された証明目標とともに並ぶ。依頼に添えられた証拠は、どれも、どの命題にも当たらない証拠の一覧、命題の行、使われなかった証拠の一覧のどれかに現れる。来歴が今回の検証のものであるそのような証拠を足しても、検証が成立するかどうかは変わらない。したがって、現在の実装に対する有効な証明がそろっていれば、別の実装の版についての証拠が添えられていても、検証は成立する（オーナーの決定、2026-12-12）。仕様の本文とツールの版が違う証拠（来歴の違い）の扱いは、上の別の条件のとおりで、これとは違う。", statements := [``Flowtract.unused_error, ``Flowtract.unused_sound, ``Flowtract.unused_listed, ``Flowtract.evidence_accounted, ``Flowtract.unused_evidence_no_effect, ``Flowtract.substitution_error] },
      { title := "仕様のどの命題にも当たらない証拠を 1 つでも含む依頼は、検証が成立しない", about := "今回の仕様との対応を確かめられない証拠を、黙って無視しない。依頼の全体を成立させない。成立の条件は、どの証拠も仕様のどれかの命題に当たることを含む。そのような証拠は、報告に診断として挙がる（REQ-14）。終了の大分類は REQ-17 が扱う。", statements := [``Flowtract.unmatched_evidence_rejected] },
      { title := "検証が成立したなら、仕様のどの命題にも、今回の検証の来歴を持ち、今回生成される証明目標を宣言する証拠がある", about := "その証拠が使う前提は、命題に明示された前提に含まれる。証明目標も来歴も、証明を作る側は選べない。", statements := [``Flowtract.proved_evidence_bound] },
      { title := "依頼の仕様の内容が、入力の仕様の本文から読み取ったものと違えば、検証は成立しない", about := "仕様の本文の識別子と対象から読み取った内容（命題、明示された前提、形式命題の無い条件）と、依頼の仕様が一致しなければならない。読み取れない場合も成立しない。同じ識別子を名乗りながら、命題を減らした仕様や前提を変えた仕様では成立しない（REQ-24）。読み取りが本文を忠実に読むことは、信頼境界である。", statements := [``Flowtract.spec_difference_rejected, ``Flowtract.unread_spec_rejected] },
      { title := "証拠の来歴の記録を書き換えても、証明の判定は変わらない", about := "成立は、記録ではなく、生成した証明目標に対する検査で決まる。記録を書き換えるだけでは、証明されていない命題を成立させられない。", statements := [``Flowtract.verdict_ignores_binding, ``Flowtract.rebinding_cannot_forge] }],
    scope := ["証明の証拠についての照合と、意味論のダイジェストの定義に限る。", "仕様と実装は、識別子（ダイジェスト）と版の記録で識別する。版は識別するだけで、登録も管理もしない。意味論は、手で付ける版名ではなく、内容から計算したダイジェストで識別する。", "実装の識別に含まれるコンパイル成果物・依存閉包・実行設定が、実際に読み取ったものと一致することは、REQ-06 と REQ-26 が扱う。検証結果の側の来歴は、REQ-14 が扱う。"],
    limits := ["来歴の合う証明そのものの正しさ（証明検査器が確認する。REQ-08、REQ-13）。", "入力として与えられた仕様が、利用者の意図したものであること。", "だれが承認したか、承認が有効かどうか（Flowtract は扱わない）。"],
    trust := ["識別子（ダイジェスト）が内容を一意に表すこと（SHA-256 の衝突耐性）。", "仕様の本文とコンパイル成果物から、識別子を計算する処理。", "仕様の本文から、命題・明示された前提・形式命題の無い条件を読み取る処理（Checkers.spec）。", "ツールの版の記録が、実際に使われたツールを正しく表していること。", "意味論のダイジェストの計算: Lean の環境から宣言を読み取る処理（読み取った宣言が環境の内容と一致すること）、宣言の内容識別子が 1 つの内容を表すこと、Lean の配布物の識別が 1 つのライブラリの内容を表すこと、要約関数、そして検査器の一式が持つ値が、実行中のツール自身の環境についての計算結果であること。"],
    theorems := [``Flowtract.bindingsOk_iff, ``Flowtract.evidenceMatchedOk_iff, ``Flowtract.SemanticsDigest.reach_congr, ``Flowtract.Examples.Incremental.other_semantics_not_counted] },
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
      { title := "要件検証は、現行のコンパイル成果物のあるプロジェクトを明示的に受け取る", about := "受け付けた要件検証の呼び出しは project を持つ。Flowtract が版を選んだり、場所を推測したりすることは無い。", statements := [``Flowtract.Cli.compiled_artifacts_named] }],
    scope := ["コマンドラインの操作の語とオプションの列の解釈、依存グラフの中での対象の名前の解決に限る。", "操作は describe、instruct、check、verify、docs、docs-site の 6 つである。", "フレームワーク・SQL 方言・実行エンジンの指定は REQ-21、資源の上限の指定は REQ-28 が扱う。"],
    limits := ["指定されたパスやファイルが実在し、読めること。", "利用者が指定した対象が、意図したテーブルであること。", "利用者が指定したコンパイル成果物が、意図した版のものであること（版の選択とコンパイルは、Flowtract の外で行う）。"],
    trust := ["シェルと OS が渡す引数を、操作の語とオプションの列に分ける処理。", "依存グラフが、コンパイル済みの成果物を正しく表していること（REQ-06）。"],
    theorems := [``Flowtract.Cli.describe_complete, ``Flowtract.Obligations.parse_refines, ``Flowtract.Examples.Interface.verify_accepted, ``Flowtract.Examples.Interface.defects_rejected] },
  { id := "REQ-06",
    title := "検証対象の SQL と依存関係を、公式 CLI のコンパイル済み成果物から、欠落や不一致を補修せずに取り込む",
    status := .partly,
    category := "入力と対応範囲",
    shape := .several,
    issues := ["公式の成果物から抽出結果（Extraction）を作る処理は形式化していない。形式仕様が述べるのは、抽出結果を受け取ったあとの検査である。", "何が未解決・不一致だったかを報告することは、この要件の命題では述べていない（述べているのは、受け付けないことである）。", "実行設定は、書き込みが不可分であること・SQL 方言・実行エンジンとしてだけ扱う。実行設定のそれ以外の内容を述べる命題は無い。", "検証の成立についての命題は、rejected_artifact_blocks_verification を除いて、「検証の実装が成立の条件を満たすなら」（VerifySound）という形である。参照定義がこれを満たすことは verify_isSound が述べる（REQ-08 の補助定理）。", "増分更新のノードについて、形式仕様は、ノードのコンパイル済みの定義（作成のクエリ、増分クエリ、更新方式とキー、全件更新の指定）が 1 つの識別値で特定され、解決済みの定義がそれらを持つものとして扱う。抽出結果（RawNode）は、増分更新のノードについて、増分更新の宣言（RawIncremental: コンパイル済みの増分クエリ、宣言された方式の名前、宣言されたキーの列名、全件更新の指定）を個別の項目として持つ。宣言された方式の名前とキーの列名が、形式モデルのどの更新方式とキーの位置に当たるかは、ノードの定義を解決するとき（Checkers の resolve）に決まり、信頼境界である。成果物から抽出結果を読み取る処理は検証エンジンとともに作るもので、まだ無い。", "依存グラフが記録した増分クエリの中の参照（incrementalRefs）と、解決済みの増分クエリの照合は、一方向である。解決済みの増分クエリが自分のテーブルを読むなら、依存グラフにその参照の記録が要る。逆に、依存グラフが自己参照を記録していて、解決済みの増分クエリが自分のテーブルを読まない場合（参照の記録が空の場合を含む）は、受け付ける。意味は解決済みの定義だけから決まり、読むテーブルは宣言された依存先なので、これによる誤りは見つかっていないが、2 つの読み取りが一致することまでは確かめていない。", "「キーによる更新と追加」のキーの一覧に同じ列が重複していても受け付ける（意味は、重複の無い一覧と同じである）。"],
    purpose := "最終テーブルの内容は、それが依存するすべてのテーブルと SQL で決まる。依存の一部が欠けていたり、別の版のものだったりすると、証明は実際のパイプラインとは別のものについての証明になる。そこで、フレームワークの公式 CLI が出力したコンパイル済みの成果物から依存を取り込み、欠落・未解決・不一致があれば補修せずに拒否する。",
    subject := "コンパイル済みの成果物から抽出した内容、それを共通の依存グラフにする正規化、最終テーブルからの依存閉包の検査、検証での照合。",
    guarantees := [
      { title := "抽出した内容は、整合しているときだけ受け付け、補修しない", about := "受け付けるのは整合している場合に限り、そのときのグラフは抽出した内容そのものから作ったグラフである（同値）。", statements := [``Flowtract.Adapter.normalize_ok_iff] },
      { title := "コンパイル済み SQL の無いノードと、行き先の無い依存は拒否する", about := "宣言された依存が、ノードでもソースでもないときは受け付けない。", statements := [``Flowtract.Adapter.missing_sql_rejected, ``Flowtract.Adapter.dangling_dependency_rejected] },
      { title := "依存閉包の検査に通ったなら、閉包は最終テーブルから到達できる上流とちょうど一致し（不足も余分も無い）、循環・曖昧さが無い", about := "最終テーブルから到達できるノードは、すべて閉包かソースに含まれ、循環の上に無い。逆に、閉包のどのノードも、最終テーブルから依存をたどって到達できる（最終テーブルが依存していないノードを閉包に加えることはできない）。閉包の各ノードについて、どのノードも自分自身を依存として宣言せず、テーブルを作るクエリの中の参照は、ちょうど 1 つの対象に解決され、そのノード自身ではなく、宣言された依存に含まれる。増分クエリを持つノードの種別は増分更新であり、増分クエリの中の参照は、ちょうど 1 つの対象に解決され、宣言された依存に含まれるか、そのノード自身である（そのノード自身への参照は、自分のテーブルの更新前の状態への参照であり、依存ではない）。ノードの名前は重複しない。", statements := [``Flowtract.Dependency.checkClosure_closed, ``Flowtract.Dependency.checkClosure_reachable, ``Flowtract.Dependency.checkClosure_acyclic, ``Flowtract.Dependency.checkClosure_refs, ``Flowtract.Dependency.checkClosure_unique_names] },
      { title := "ノードが自分自身を参照してよいのは、増分更新のノードの増分クエリの中だけであり、それ以外の自己参照と循環は、依存閉包の検査に通らない", about := "検査に通ったなら、閉包のノードの SQL の参照がそのノード自身に解決されるとき、そのノードの種別は増分更新で、その参照はテーブルを作るクエリの中には無く、増分クエリの中にある。増分更新でないノードの自己参照、テーブルを作るクエリの中の自己参照（ノードの種別が何であっても）、宣言された依存をたどって自分に戻るノード（2 つ以上のノードをまたぐ循環を含む。増分更新のノードどうしが互いを読む場合も循環である）が一覧にあれば、検査に通らない。検査に通ったなら、増分クエリを持つことと、種別が増分更新であることは一致する。", statements := [``Flowtract.Dependency.self_reference_only_incremental, ``Flowtract.Dependency.self_reference_nonincremental_rejected, ``Flowtract.Dependency.creation_self_reference_rejected, ``Flowtract.Dependency.dependency_cycle_rejected, ``Flowtract.Dependency.checkClosure_incremental_declared] },
      { title := "検証が成立したなら、その実装のコンパイル済みのグラフと実行設定が読まれ、閉包が検査され、実装の識別に結びついている", about := "閉包は、最終テーブルから到達できるノードをすべて含み（ソースを除く）、到達できないノードを含まない。あわせて、実装の識別に記録された意味論のダイジェストが、実行中のツールが自分の意味論について計算したもの（Checkers.semantics）と同じであり、実行設定が不可分な書き込み・対応している SQL 方言と実行エンジンを示し、閉包のどのノードも対応している種類で、意味を定めていない機能の宣言を持たない。", statements := [``Flowtract.verify_version_sound] },
      { title := "検証が成立したなら、閉包のどのノードの解決済みのクエリも、依存グラフでそのノードの依存先として宣言されたテーブルを読む。増分更新のノードの増分クエリだけは、自分のテーブルの更新前の状態も読める", about := "ノードの意味は解決済みの定義から決まり、依存閉包は依存グラフから決まる。この 2 つを照合する。テーブルを作るクエリが読むテーブルは、そのノードの宣言された依存先の名前そのものであり、そのノード自身ではなく、宣言されたソースか、閉包の並びでより前にあるノードである。増分実行のための宣言が無いノードの種別は増分更新ではない。増分実行のための宣言があるノードの種別は増分更新で、更新方式はキーの無い「キーによる更新と追加」ではなく、増分クエリが読むテーブルは、そのノード自身（依存グラフが増分クエリの中の自分自身への参照を記録している）か、宣言された依存先（宣言されたソースか、より前にあるノード）である。依存グラフに現れないテーブルや、宣言されていない上流を読むクエリがあれば、検証は成立しない。そのときの終了の分類が「入力が使えない」になることは、この照合が実装の識別の条件（identityOk）に入っているという定義の形によるもので、この命題は述べない。", statements := [``Flowtract.verify_reads_declared] },
      { title := "グラフを読めない成果物、閉包の識別子が合わない依頼、欠落または拒否された成果物では、検証が成立しない", about := "", statements := [``Flowtract.missing_graph_rejected, ``Flowtract.closure_mismatch_rejected, ``Flowtract.Adapter.rejected_artifact_blocks_verification] },
      { title := "正規化は、読み取ったノードの種別・依存先・SQL の中の参照・増分クエリの中の参照・意味を定めていない宣言された機能を、落とさず書き換えず、ノードの識別値を、作成の SQL と増分更新の宣言を合わせた定義から計算する", about := "受け付けたグラフのどのノードも、読み取ったノードの一つであり、これらの項目はそのままである。識別値が定義の内容を一意に表すことは、要約関数の性質（信頼境界）である。", statements := [``Flowtract.Adapter.normalize_nodes] },
      { title := "増分更新のノードは、増分更新の宣言（コンパイル済みの増分クエリ、宣言された方式、宣言されたキー、全件更新の指定）がそろっているときだけ受け付け、欠けているものを既定値で補わない", about := "抽出結果は、増分更新のノードについて、作成のクエリのコンパイル済み SQL のほかに、増分更新の宣言（RawIncremental）を持つ: コンパイル済みの増分クエリ（成果物に無ければ「なし」）、宣言された方式の名前（宣言が無ければ「なし」。書かれたまま持ち、既定の方式を書き込まない）、宣言されたキーの列名、全件更新の指定（設定が渡されていなければ「なし」）。種別が増分更新なのに宣言が無い、増分クエリが無い、全件更新の指定が無い、のいずれかのノード、および増分更新でないのに宣言が付いたノードを含む抽出結果は、受け付けられない（入力が使えない）。受け付けたグラフの増分更新のノードには、2 つのクエリと全件更新の指定が必ずそろっており、ノードの識別値はそのすべて（方式とキーを含む）から計算されている。増分更新でないノードには宣言が無い。dbt のコンパイル済み SQL は 2 つのクエリの一方だけを含むので、その成果物だけから読み取った抽出結果は、無い側が「なし」になり、受け付けられない。宣言された方式とキーが、形式モデルのどの更新方式（追加、キーによる更新と追加、その他）に当たるかは、ノードの定義を解決するとき（Checkers の resolve）に決まり、ここでは決めない。 このうち、受け付けの検査が通る条件を述べる命題（incrementalProblem_none_iff）は、検査の定義の言い換えである。保証の中身は、宣言が欠けた抽出結果が受け付けられないことと、受け付けたグラフに宣言がそろって運ばれていることの 2 つの命題にある。", statements := [``Flowtract.Adapter.incrementalProblem_none_iff, ``Flowtract.Adapter.incomplete_incremental_rejected, ``Flowtract.Adapter.normalize_incremental_delivered] },
      { title := "増分更新のノードについて、アダプターは、作成のクエリ、増分クエリ、更新方式とそのキー、全件更新の指定を、成果物と実行設定に書かれたとおりに渡す", about := "抽出結果がこれらの項目を持つこと、欠けていれば受け付けないことは、上の条件が述べる。ここで言うのは、抽出結果の内容が、実際の成果物と実行設定に書かれた内容と一致すること（アダプターの忠実さ）であり、形式仕様の定理にはならない。成果物から読み取る処理は検証エンジンとともに作るもので、まだ無い。Dataform のコンパイル結果は 2 つのクエリを両方持つが、dbt のコンパイル済み SQL は、対象のテーブルの有無に応じてどちらか一方だけを含む。dbt で両方をどう得るかは決まっていない（E1 で実際の成果物で確かめる）。得られないものを推測で補うことはしない。成果物が宣言している、意味を定めていない機能（パーティションの置換、追加の述語、更新列の限定、スキーマ変更の扱い、前後処理など）を、読み飛ばさずに挙げることも、アダプターの責任である（挙げられたあとの扱いは REQ-31）。増分クエリの出力の列は、対象テーブルの列の並びに合わせて渡す: 形式モデルは、増分クエリの結果の列を位置で対象テーブルの列に当てるが、Dataform・dbt が生成する INSERT・MERGE は列名で当てる。型の検査が見るのは列の型の並びだけなので、同じ型の列の順序が違っていても検査は通る。並びを合わせることはアダプターの責任である。製品の実装の検査に委ねる。", statements := [] }],
    scope := ["フレームワークの公式 CLI が出力したコンパイル済みの成果物から抽出した内容を入力とする。Flowtract はプロジェクトのソースを読まず、コンパイラを実行しない。", "抽出のあとの処理（正規化、閉包の検査、検証での照合）に限る。"],
    limits := ["アダプターが成果物を忠実に抽出すること（抽出結果が成果物の内容と一致すること）。", "コンパイル済みの成果物が、フレームワークが実際に実行する内容と一致すること。", "SQL の中の参照を見つける処理が、すべての参照を見つけること。照合するのは、解決済みのクエリが読むテーブルが、宣言された依存先であることまでである。解決済みのクエリそのものが、コンパイル済み SQL を正しく表していることは、信頼境界である。", "抽出が「ソース」として宣言したものが、実際にパイプラインの外から与えられる入力であること。ソースとして宣言されたものは、宣言のとおり外部の入力として扱う。", "アダプターが、知らない種類のノードを、table・view・incremental・operation のどれかに当てはめず、「その他」（成果物に書かれた種別の名前つき）として渡すこと。前後処理（pre/post operations、hooks）の有無を含め、成果物からの種別の読み取りはアダプターの側にある。", "実行設定の内容が、実際の実行環境の設定と一致すること。", "増分更新のノードについて、抽出した更新方式・キー・2 つのクエリ・全件更新の指定が、実際の実行で使われるものと一致すること。", "増分更新のノードについて、アダプターが渡した増分クエリの出力の列の並びが、対象テーブルの列の並びと同じであること。形式モデルは列を位置で対応づけ、Dataform・dbt は列名で対応づける。型の検査は列の型の並びしか見ない。"],
    trust := ["フレームワーク（Dataform・dbt）の公式 CLI と、その成果物の形式。", "フレームワークごとのアダプターによる抽出（成果物の形式に照らしたレビューと適合テストで確かめる）。", "コンパイル済み SQL の構文解析と名前解決。依存グラフの読み取りとは別の読み取りであり、両者の一致のうち形式仕様の中で照合するのは、クエリが読むテーブルと宣言された依存先の対応だけである。", "識別子（ダイジェスト）が内容を一意に表すこと。"],
    theorems := [``Flowtract.versionOk_iff, ``Flowtract.Adapter.find_by_name, ``Flowtract.Examples.Interface.incremental_declaration_required, ``Flowtract.Examples.Interface.extraction_accepted] },
  { id := "REQ-07",
    title := "SQL を証明の対象である中間表現に変換しても、SQL の意味と型が変わらない",
    status := .complete,
    category := "SQL の意味論",
    shape := .several,
    issues := ["一部の命題は節の暗黙の変数（env、g、r、s）に依っており、文だけでは何についての主張か読み取りにくい。", "証明目標（Goal.denote）は、実行文脈（現在時刻、タイムゾーン、利用者、パラメータ）を 1 つに固定している。入力のデータベースについては「どの入力でも」と述べるが、実行文脈についてはそう述べず、前提で実行文脈を制約する手段も無い。実行文脈に依存する関数は、まだ関数レジストリに登録していない。登録する前に、証明目標を実行文脈についても「どの文脈でも」と述べる形にするか、実行文脈についての前提を明示できるようにする必要がある。"],
    purpose := "証明の対象は、SQL そのものではなく、SQL を変換した中間表現である。変換が意味を変えていれば、証明は実際のパイプラインについて何も言わない。そこで、変換が SQL の形式意味論を保存することを証明し、対応していない構文は変換せずに拒否する。",
    subject := "SQL の式・クエリ・パイプライン（DAG）から中間表現への変換、および式の型検査。",
    guarantees := [
      { title := "変換は意味を保存する", about := "変換に成功したクエリとパイプラインは、どの入力に対しても、変換の前後で許される結果が同じである。", statements := [``Flowtract.Sql.lowerQ_sound, ``Flowtract.Pipeline.dagLowering_sound] },
      { title := "対応していない呼び出しは変換されない", about := "近似や推測で置き換えず、変換を失敗させる。", statements := [``Flowtract.Sql.lowerE_supported] },
      { title := "型検査は健全で、変換は型を保つ", about := "", statements := [``Flowtract.Sql.Expr.type_sound, ``Flowtract.Sql.lowerE_typeOf] },
      { title := "検証が扱う意味論は、変換された依存閉包の意味論である", about := "検査器が健全で、検証が成立したとき、証明目標が対象とする実装の意味論は、依存閉包の SQL の意味論であり、その閉包は変換でき、変換の前後で意味論は一致する。", statements := [``Flowtract.verify_semantics_lowered] }],
    scope := ["形式化済みの構文と、関数レジストリに登録された関数・シグネチャに限る。", "順序に依存するクエリ（ORDER BY・LIMIT）と、意味を定めていない更新方式の増分更新は、未対応として拒否する（REQ-31）。"],
    limits := ["SQL の形式意味論が、GoogleSQL の実際の仕様を正しく記述していること。", "BigQuery の実際の実行が、形式意味論のとおりであること。"],
    trust := ["BigQuery のエンジンが形式意味論に適合すること（TrustBoundary.EngineConformance）。", "コンパイル済み SQL の構文解析と名前解決。"],
    theorems := [``Flowtract.Sql.lowerE_iff, ``Flowtract.Sql.Expr.type_progress, ``Flowtract.Sql.Expr.exact_sem, ``Flowtract.Sql.lowerQ_fails, ``Flowtract.Sql.Examples.badLower_unsound, ``Flowtract.Pipeline.stepExact_schema, ``Flowtract.Sql.Registry.apply_typed, ``Flowtract.Sql.Registry.apply_total, ``Flowtract.Sql.core_consistent, ``Flowtract.Sql.core_includesCore, ``Flowtract.Sql.conn_sem, ``Flowtract.Sql.Registry.apply_eager, ``Flowtract.Sql.Registry.apply_form, ``Flowtract.Sql.SigSpec.exactFn_spec, ``Flowtract.Sql.lowerCore_fails, ``Flowtract.Sql.exact_sem, ``Flowtract.Sql.success_of_rowFun, ``Flowtract.Sql.safe_no_caught_error, ``Flowtract.Sql.safe_uncaught_remains, ``Flowtract.Sql.safe_success, ``Flowtract.Sql.safe_arg_error, ``Flowtract.Sql.safe_abs_min, ``Flowtract.endToEnd_partial, ``Flowtract.endToEnd_total] },
  { id := "REQ-08",
    title := "証明する目標は要件から機械的に生成し、命題を弱めた証明や、仕様に明示されていない前提を使った証明ではなく、その目標の証明だけを証明済みと判定する",
    status := .complete,
    category := "証明と判定",
    shape := .several,
    issues := ["カーネルによる再確認は、検査器の結果（真偽）として現れるだけである。その結果が正しいことは、検査器の健全性という仮定（CheckersSound）であり、証明されていない。", "「すべての許容入力に対して」という内容は、生成される証明目標の意味（Goal.denote）の定義に含まれており、ここに挙がる命題の文からは直接には読み取れない。", "unstated_assumption_not_proved は判定の分類についての命題で、「明示された前提だけを使ったか」を真偽の値として受け取る。その値が実際の前提の集合から計算されることは、定義（observeWith、withinStated）によっている。", "proof_keeps_requirement は、定義（証拠を出す操作 withEvidence が、依頼の証拠だけを置き換えること）の言い換えであり、定義の内容を超えることは述べていない。", "正当な入力の線引き（宣言されたソースと、依存閉包の増分更新のノードの更新前の状態に限り、全件置換のノードが作るテーブルは含めない）は、オーナーの決定の文言を形式化するときに実装者が定めたものである。上流の全件置換のテーブルの性質は、前提としては書けず、証明の中で上流の SQL から導く。上流の増分更新のノードの更新前の状態は、正当な入力に含めている。", "正当な入力の照合は、テーブルの名前で行う。前提の述語が読むテーブルは、宣言したテーブルに制限された入力から読むので、宣言していないテーブルは「存在しない」と見える。宣言していないテーブルの内容に依ることはできないが、宣言を書き忘れた前提は、意図と違う意味になる（人が確かめる）。", "診断の一覧 assumptionScopeViolations の内容（挙がるのは正当な入力でない宣言だけで、漏れが無いこと）を述べる命題は無い。"],
    purpose := "テストは、試した入力についてしか何も言えない。前提を満たすすべての入力について要件が成り立つことを確かめるには、証明が要る。ただし、証明を書く人や AI が、証明しやすい別の命題にすり替えたり、仕様に無い前提を足したりできるなら、証明済みという結果は意味を持たない。そこで、何を証明するかは Flowtract が要件から生成し、証明済みは、仕様に明示された前提のもとでその目標が成り立つことだけを意味するものとする。",
    subject := "仕様の命題ごとに生成する証明目標と、証拠に対する「証明済み」の判定。",
    guarantees := [
      { title := "証明済みと判定されたなら、生成された証明目標が成り立ち、明示された前提は同時に成り立ちうる", about := "検査器が健全であるという仮定のもとで成り立つ。目標は、その命題に明示された前提のもとで生成されたものである。検証が成立した依頼では、仕様のどの命題についてもこれが成り立つ。", statements := [``Flowtract.proved_semantics, ``Flowtract.verify_semantic_sound] },
      { title := "証明する目標は生成されたものであり、証明する側は選べない", about := "証明済みなら、証拠が宣言する目標は、明示された前提の一部を使って生成された目標と一致する。宣言した目標が生成された目標と少しでも違う証明（たとえば命題を弱めた証明）は、エラーと判定される。", statements := [``Flowtract.proved_goal_generated, ``Flowtract.substitution_error] },
      { title := "ある命題について、生成された目標を宣言する証拠が 1 つも無ければ、検証は成立しない", about := "", statements := [``Flowtract.substitution_rejected] },
      { title := "仕様が明示していない前提を使った証明は、証明済みと判定しない", about := "ほかの検査の結果（命題の一致、カーネルと監査、充足可能性）がどうであっても、証明済みにはならない。前提の追加は、仕様の変更として行う。", statements := [``Flowtract.unstated_assumption_not_proved] },
      { title := "証明を提出しても、何を証明するか（仕様・実装・対象）は変わらない", about := "証拠を出しても、依頼の仕様・実装の識別・対象はそのままである。", statements := [``Flowtract.Assist.proof_keeps_requirement] },
      { title := "前提は、自身が宣言したテーブルだけについて述べる", about := "前提の定義は、内容を読むテーブルと、存在しないと述べるテーブルを宣言する。前提の成否は、宣言したテーブルの内容と、存在しないと宣言したテーブルが存在しないことだけで決まる（前提の述語には、入力データベースを宣言したテーブルだけに制限したものが渡される。定義の形による）。宣言したテーブルのどれについても一致する 2 つの入力データベースでは、前提の成否は同じであり、明示された前提の一覧についても同じである。前提の Lean の定義が、書いた人の意図したテーブルを宣言していることは、人が確かめる。", statements := [``Flowtract.AssumptionDef.holds_congr, ``Flowtract.asDenote_congr] },
      { title := "検証が成立したなら、明示された前提はどれも定義されていて、検証対象の正当な入力だけを宣言している", about := "正当な入力とは、(1) 宣言されたソースで、依存閉包のノードが依存先として宣言し、その SQL が参照し、対象テーブルから到達できるもの、(2) 依存閉包の増分更新のノードのテーブル（その更新前の状態）のどちらかである。閉包のノードが毎回作り直すテーブル（全件置換のノードの結果）や、閉包が読まないテーブルは、正当な入力ではない。そのとき、命題に明示された前提の成否は、正当な入力のすべてで一致する 2 つの入力データベースで同じである（検査器が健全であるという仮定のうち、要件ライブラリの一致を使う）。前提と実装の意味論には、同じ入力データベースが与えられる（証明目標の雛形 Goal.denote の定義の形による）。", statements := [``Flowtract.verify_assumptions_scoped, ``Flowtract.verify_assumptions_inputs_only] },
      { title := "正当な入力でないテーブルを宣言した前提を持つ仕様の検証は成立せず、入力が使えない（終了コード 3）として終わる", about := "検証の条件のうち、型についての条件（TypesValid）の一部である。終了の大分類が「入力が使えない」になるのは、技術的な異常が無く、実装の版が検査済みで、処理が対応範囲内にあるときである（それらが成り立たなければ、先に並ぶ条件の分類で終わる。REQ-17）。未証明の命題がほかにあっても、未証明としては報告されない。どの前提のどのテーブルかを挙げる診断の一覧（assumptionScopeViolations）は定義にあるだけで、その内容を述べる命題は挙げていない。", statements := [``Flowtract.assumption_outside_inputs_rejected, ``Flowtract.assumption_scope_unusable] }],
    scope := ["証明の証拠に対する判定の意味に限る。証明の探索と作成は外部（人と外部の AI）の作業である。証明の手法は制限せず、最終的な証明を検査する。", "外部のテーブル、外部の関数、外部の処理に求める性質は、種類ごとの仕組みを設けず、すべて Lean に明示した前提として書く。Flowtract は、前提を証明目標に組み込み、その前提のもとで要件が成り立つことを検査し、明示されていない前提の追加を退け、外部で確かめる必要のある前提を報告する（報告は REQ-16）。", "対象は、形式意味論を持つ依存閉包についての証明目標である。", "証明目標は、カタログのスキーマに合わない行や、存在しないテーブルを含む、すべての入力データベースについて述べる。入力がカタログのスキーマに適合することが要るなら、利用者が前提として明示し、その前提は外部で確かめるものとして報告される（REQ-16）。", "検証のたびに、すべての証明を、今回生成した証明目標に対して検査する。過去の検証結果は引き継がない。", "証明目標の入力データベースは、ノードのテーブルの更新前の状態を含む（REQ-32）。更新前の状態についての仮定も、ほかの前提と同じく、仕様に明示した前提として書く。明示されていなければ、証明に使えない。前提は、対象とするテーブルを宣言する。"],
    limits := ["証明が見つかること（見つからなければ未証明になる）。", "要件の命題が、業務上の意図を正しく表していること。", "形式意味論が、BigQuery の実際の実行と一致すること。", "明示された前提が、実際のデータで成り立つこと（外部で確かめる。報告は REQ-16）。"],
    trust := ["Lean のカーネルと、独立した証明検査器（検査器の健全性は仮定である）。", "公理の監査（許可された公理だけに依ることの確認。REQ-13）。", "充足可能性の証人の検査。"],
    theorems := [``Flowtract.verify_isSound, ``Flowtract.classify_conditional_iff, ``Flowtract.type_mismatch_rejected, ``Flowtract.denote_weaken, ``Flowtract.correct_of_stronger_assumptions, ``Flowtract.observeWith_proved, ``Flowtract.Examples.EndToEnd.pipeline_correct, ``Flowtract.Examples.EndToEnd.c_sound, ``Flowtract.Examples.EndToEnd.real_run_correct, ``Flowtract.Examples.EndToEnd.assumption_needed, ``Flowtract.legitimateInput_iff, ``Flowtract.assumptionsScopedOk_iff, ``Flowtract.typesOk_iff, ``Flowtract.Examples.Incremental.assumption_outside_inputs_unusable] },
  { id := "REQ-11",
    title := "要件が成り立たないとき、検査器が確認した反例だけを、形式モデル上の反例として示す",
    status := .partly,
    category := "証明と判定",
    shape := .several,
    issues := ["表示する反例の中身（具体的な入力と結果）が何であるかを述べる命題は無い。現行の形式仕様は、反例を、検査器が確認した証人の識別子として持つだけである。", "説明文の無い命題がある（conflict_implies_unsound、conflicting_evidence_rejected）。", "refutation_formal_only は、定義（反例の表示を作る refutationOf が、範囲に「形式モデル上」を書き込むこと）の言い換えであり、定義の内容を超えることは述べていない。"],
    purpose := "要件が成り立たないときに「証明できなかった」としか分からなければ、直すべきものが SQL なのか、要件なのか、前提なのかが分からない。一方、確かめていない反例を示すと、正しい実装を誤りと報告することになる。そこで、反例として示すのは検査器が確認したものだけとし、それが形式モデル上の反例であって、実データで見つかった違反ではないことを明示する。",
    subject := "証拠として出された反例の検査、「反証」の判定、反例の表示。",
    guarantees := [
      { title := "反例が無いことと、要件が成り立つことは同じである", about := "事後条件の反例は、前提を満たす入力に対する成功結果で事後条件に反するもの。正常終了の反例は、前提を満たす入力で、失敗しうる、終わらないことがある、または成功結果が無いもの。", statements := [``Flowtract.partialCorrect_iff_no_postViolation, ``Flowtract.totalSuccess_iff_no_successViolation] },
      { title := "反証と判定するのは、反例が検査に通ったときだけである", about := "検査に通らなかった反例は、反例ありとして示されない。探索の失敗と時間切れも、反証にならない（REQ-12）。", statements := [``Flowtract.classify_refuted_iff, ``Flowtract.unvalidated_counterexample_not_refuted] },
      { title := "表示する反例は、検査器が確認したものであり、形式意味論のもとで目標が偽である", about := "検査器が健全であるという仮定のもとで、表示される命題・前提・対象・依存閉包は検証した実装のものであり、実装の版は検査済みで、依存閉包は対応範囲内にあって形式意味論を持ち、命題の文は対象テーブルに合い、明示された前提のもとで生成された目標は成り立たない。そのとき、検証した版のパイプラインの形式意味論のもとで、事後条件の命題なら部分正当性が、正常終了の命題なら正常終了が、成り立たない。文が定義されていないだけ、版が検査されていないだけでは、反例にならない。表示される反例の命題には、検証の仕組みの技術的な異常（検査と監査を通り明示された前提だけを使う証明と、確認済みの反例の両方があること、または、その命題の証拠が、同じ前提の集合についての充足可能性の証人と矛盾の証明の食い違いに加わっていること）が無い。", statements := [``Flowtract.Review.refutation_sound, ``Flowtract.refuted_semantics] },
      { title := "検査に通った反例は、その命題に技術的な異常が無ければ、漏れなく表示される", about := "仕様の命題について反証と判定された証拠があり、その命題に技術的な異常が無ければ、その命題の反例が表示される。技術的な異常とは、証拠の矛盾（検査と監査を通り明示された前提だけを使う証明と、確認済みの反例の両方。証明に充足可能性の証人があるかどうかは問わない）、または、その命題の証拠が、同じ前提の集合についての充足可能性の証人と矛盾の証明の食い違いに加わっていること（食い違いの相手は、ほかの命題の証拠でもよい。数える証人と矛盾の証明の範囲は REQ-12）である。技術的な異常がある命題の反例は、反例としては表示しない。どの証拠も優先せず、食い違った証拠（証明と反例、または証人と矛盾の証明）を、報告の診断に示す（REQ-12）。出された証拠は、判定とともに命題の行に残る。", statements := [``Flowtract.Review.refutation_complete, ``Flowtract.Review.refutation_sound, ``Flowtract.conflict_reported, ``Flowtract.assumptionConflict_reported] },
      { title := "反例は形式モデル上のものとして表示し、実環境で再現できるとは表示しない", about := "反例の表示は、最小であるかどうかを表す項目を持たない（定義の形による）。", statements := [``Flowtract.Review.refutation_formal_only] },
      { title := "確認済みの反例がある命題を含む依頼は、検証が成立しない", about := "同じ命題は、前提の矛盾が示された証拠がある場合もあわせて述べている（REQ-25）。同じ命題に、検査を通った証明もある場合は、反例を優先せず、検証の仕組みの異常として扱う（REQ-12、REQ-17）。", statements := [``Flowtract.conflicting_evidence_rejected] },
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
    issues := ["結果と理由は「検査器が確かめたこと」（Observation）から決まる。その内容が証拠から正しく計算されることは、定義（observeWith）によっており、この要件の命題では述べていない。", "未証明の理由「不明」は、時間切れ、探索の打ち切り、充足可能性の未確認を区別しない。理由「エラー」は、証明目標の不一致、検査や監査の失敗、確認できない反例、証拠を作った側が申告したツールの失敗を区別しない。"],
    purpose := "「証明できた」「反例がある」「どちらとも言えない」は、利用者が次にすべきことがそれぞれ違う。前提つきの証明を無条件の証明として示したり、道具の失敗や時間切れを要件違反として示したりすると、利用者は結果を取り違える。そこで、利用者に示す結果を証明済み・未証明・反例ありの 3 つとし、未証明には必ず理由を付け、技術的な失敗が証明済みにも反例ありにもならないようにする。",
    subject := "検査器が 1 つの証拠について確かめたことから決まる判定と結果、および命題ごとの結果と未証明の理由。",
    guarantees := [
      { title := "結果が「証明済み」になるのは、判定が証明済みのときだけである", about := "判定が証明済みになるのは、宣言した目標が生成された証明目標と一致し、カーネルの再確認と監査に通り、使った前提が明示された前提の範囲内で、明示された前提の充足可能性が確認され、使った前提が矛盾していない証明のとき、かつそのときに限る。仕様に無い前提を使った条件つきの証明は、証明済みとして示されない。", statements := [``Flowtract.result_proved_iff, ``Flowtract.classify_proved_iff] },
      { title := "結果が「反例あり」になるのは、判定が反証のときだけである", about := "反証と判定される場合は REQ-11 が扱う。", statements := [``Flowtract.result_refuted_iff] },
      { title := "未証明の結果には必ず理由があり、理由があるのは未証明の結果だけである", about := "証拠 1 件への判定から決まる理由は、明示されていない前提の使用、前提の矛盾、不明、対応範囲外、エラーのいずれかである（対応範囲外とエラーのうちツールの失敗は、証拠を作った側の申告による）。「証拠なし」と「証拠の食い違い」は、命題に出された証拠の全体から決まる。「入力が使えない」は、証拠を見る前の検査（実装の識別、命題の文と対象テーブルの対応）から決まる。", statements := [``Flowtract.reason_some_iff, ``Flowtract.Verdict.reason_of_evidence, ``Flowtract.rowReasons_nil_iff] },
      { title := "技術的な失敗、対応範囲外、時間切れ、探索の打ち切りは、証明済みにも反例ありにもならない", about := "結果は必ず未証明である。命題に出された証拠がどれもそのいずれかである場合（証拠が 1 件も無い場合を含む）も、その命題の結果は未証明である。ここで言う技術的な失敗、対応範囲外、時間切れ、探索の打ち切りは、証拠を作った側が、自分の探索について証拠の成果物として申告したものである。Flowtract 自身の検査の失敗と中断は、証拠にも命題の結果にもならず、処理エラーとして終わる（REQ-17）。", statements := [``Flowtract.failure_not_decisive, ``Flowtract.search_failure_unknown, ``Flowtract.failure_row_notProved] },
      { title := "命題の結果が「証明済み」「反例あり」になる条件は、決まっている", about := "証明済みは、実装の版が検査済みで（識別が整合し、実行設定が対応範囲内）、依存閉包が対応範囲内で、命題の文が対象テーブルに対して定義され列の型が合い、検査を通った証明があり、確認済みの反例も前提の矛盾も無く、その命題の証拠が前提の充足可能性についての食い違い（同じ前提の集合についての有効な証人と有効な矛盾の証明。相手はほかの命題の証拠でもよい）に加わっていないとき、かつそのときに限る。反例ありは、同じ 3 つのことが成り立ち、確認済みの反例があり、検査と監査を通り明示された前提だけを使う証明が無く、その命題の証拠が前提の充足可能性についての食い違いに加わっていないとき、かつそのときに限る（充足可能性の証人の無い証明や、明示された前提の矛盾が示された証明でも、検査と監査を通り明示された前提だけを使うものがあれば、反例ありにはならない。そのとき判定が証明済みの証拠も無い）。版が検査済みでない、または文が対象に合わない命題は、証拠が何であっても、証明済みにも反例ありにもならない。", statements := [``Flowtract.rowResult_proved_iff, ``Flowtract.rowResult_refuted_iff, ``Flowtract.rowResult_refuted_not_proved] },
      { title := "未証明の理由「証拠なし」「証拠の食い違い」「対応範囲外」「入力が使えない」は、決まった場合にだけ挙がる", about := "証拠なしは、命題の検証が形式意味論の中で行え（版が検査済み、依存閉包が対応範囲内、文が対象に合う）、その命題への証拠が 1 件も出されていないとき。証拠の食い違いは、その命題に検証の仕組みの技術的な異常があるとき、すなわち、証拠の矛盾があるとき（同じく検証が行え、検査と監査を通り明示された前提だけを使う証明と、確認済みの反例の両方が出されている）、または、同じく検証が行え、その命題の証拠が、前提の充足可能性についての食い違いに加わっているとき（その証拠が持つ有効な充足可能性の証人か有効な矛盾の証明と同じ前提の集合について、逆の答えも依頼の証拠のどこかで有効と判定されている。相手はほかの命題の証拠でもよい。数える証人と矛盾の証明は、検査と監査を通り、明示された前提だけを使う証明に添えられたものだけである）。証拠なしも、証拠の食い違いも、「かつそのときに限る」である。判定が証明済みの証明と、前提の矛盾が示された証拠の両方が同じ命題に出されているだけでは、その矛盾の集合と同じ集合についての有効な証人がどこにも無い限り、証拠の食い違いは挙がらず、理由は「前提の矛盾」である。その矛盾の証明が、仕様に無い前提を使う証明に添えられたものである場合は、同じ集合についての有効な証人があっても、同じである（数えない。REQ-17 の未解決事項）。実装の識別は使えるが、実行設定または依存閉包が対応範囲外なら、どの命題も未証明で、理由は対応範囲外だけである。実装の識別が使えないなら、どの命題も未証明で、理由は「入力が使えない」だけである。証拠を見る前の検査で理由が決まった命題の行は、その理由だけを持つ。", statements := [``Flowtract.rowReasons_noEvidence_iff, ``Flowtract.rowReasons_conflicting_iff, ``Flowtract.rowOutcome_unsupported, ``Flowtract.rowOutcome_unusable, ``Flowtract.rowOutcome_prechecked] },
      { title := "同じ命題に検査を通った証明と確認済みの反例の両方があるとき、および同じ前提の集合について充足可能性の証人と矛盾の証明の両方が有効と判定されたとき（検査と監査を通り、明示された前提だけを使う証明に添えられたものに限る）、どちらも優先せず、食い違った証拠を診断として示す", about := "ここで言う検査を通った証明は、宣言した証明目標が今回生成した証明目標と一致し、証明検査と監査を通り、明示された前提だけを使う証明である。充足可能性の証人が添えられているかどうか、明示された前提の矛盾が示されているかどうかは問わない（オーナーの決定、2026-12-12）。判定「証明済み」には、これまでどおり充足可能性の確認が要る。同じ前提の集合について、充足可能性の証人が有効と判定された証拠と、矛盾の証明が有効と判定された証拠の両方が依頼の証拠の中にあるときも、同じく技術的な異常として扱う（オーナーの決定、2026-12-12）。証人と矛盾の証明は、同じ命題の証拠に添えられていても、同じ前提の集合を持つ別々の命題の証拠に添えられていてもよく、明示された前提の集合についてのものでも、証明が使った前提の集合についてのものでもよい。同じ集合とは、並び順と重複を除いて同じ前提の識別からなることである。ここで数える証人と矛盾の証明は、今回生成した証明目標について証明検査と監査を通り、明示された前提だけを使う証明に添えられ、その命題の検査が形式化された意味論の中で行えるものに限る（判定がエラーになる証拠、たとえば別の証明目標を宣言した証拠に添えられたものは、異常を作ることも隠すこともない）。したがって、数える前提の集合は、その証拠が出された命題に明示された前提の範囲内のもの（命題に明示された集合、または明示された前提だけを使う証明が使った集合）だけである。仕様に無い前提を使う証明に添えられた証人や矛盾の証明は、その証明が使った集合についてのものも、命題に明示された集合についてのものも、数えない: そのような証明を依頼に足しても、どの命題についても、2 つの異常のどちらの有無も変わらない（実装者の判断。仕様に無い前提を含む集合を数えるかは REQ-17 の未解決事項）。証明と反例の異常ではその命題の結果が、証人と矛盾の証明の異常では食い違いに加わる証拠を持つ命題それぞれの結果が、証明済みにも反例ありにもならず、未証明で、理由は証拠の食い違いだけである。理由「証拠の食い違い」が挙がるのは、その命題にこの 2 つの異常のどちらかがあるとき、かつそのときに限る。依頼の全体に証人と矛盾の証明の異常があるのは、ある命題の証拠が食い違いに加わっているとき、かつそのときに限る。結果が証明済みと報告される命題に明示された前提の集合について、ここで数える矛盾の証明（明示された前提だけを使う証明に添えられたもの）が有効と判定された証拠は、依頼のどこにも無い。これは同じ集合（並び順と重複を除いて同じ）についてだけ述べており、その集合の真部分集合の矛盾については述べない（REQ-17 の未解決事項）。同じ前提の集合を明示しているだけで、食い違いに加わる証拠を持たない命題の結果は、変えない。前提の矛盾だけが示されていて、同じ集合についての有効な証人がどこにも無い場合は、異常ではなく、理由は「前提の矛盾」である。示された矛盾の証明が、仕様に無い前提を使う証明に添えられた、命題に明示された集合についてのものである場合も、同じ集合についての有効な証人の有無にかかわらず、異常ではなく、理由は「前提の矛盾」である（REQ-17 の未解決事項）。ある集合の証人と、その真部分集合の矛盾の証明が並ぶ場合も、同じ集合ではないので、異常には数えない（REQ-17 の未解決事項）。証明と反例の矛盾について命題の行から読み取る診断は、その命題について検査器の答えが矛盾しているとき、かつそのときに限ってあり、対象の命題（識別、文、明示された前提）と、そのような証明の証拠のすべて、反証の証拠のすべてを持つ。前提の充足可能性についての診断は、前提の集合ごとにあり、その前提の集合と、依頼の証拠のうちその集合の証人が有効と判定されたもののすべて、矛盾の証明が有効と判定されたもののすべてを、それぞれが出された命題の識別とともに持つ（別々の命題の証拠でもよい）。証人と矛盾の証明の両方が有効と判定された前提の集合には、その集合（並び順と重複を除いて同じもの）についての診断が必ずあり、食い違いに加わる証拠を持つ命題には、その命題の証拠を持つ診断が必ずある。検査器が健全ならこれらの矛盾は起こらないので、検証の仕組みの技術的な異常として扱う（終了コードは REQ-17）。仕様に無い前提を使う証明は、ここで言う証明に当たらないので、確認済みの反例と並んでも矛盾にはならず、結果は反例ありである。", statements := [``Flowtract.rowConflict_iff, ``Flowtract.conflict_reported, ``Flowtract.checkedProof_iff, ``Flowtract.checkedProof_ignores_sat, ``Flowtract.checkedProof_verdicts, ``Flowtract.checked_proof_counterexample_failure, ``Flowtract.hasConflict_unsound, ``Flowtract.rowReasons_conflicting_iff, ``Flowtract.assumptionConflict_reported, ``Flowtract.witness_contradiction_failure, ``Flowtract.satConflict_iff, ``Flowtract.proved_row_no_contradiction, ``Flowtract.satOf_accepted, ``Flowtract.carriesSat_within, ``Flowtract.unstated_carries_nothing, ``Flowtract.unstated_evidence_no_anomaly, ``Flowtract.hasSatConflict_cons_inert, ``Flowtract.satConflict_unsound, ``Flowtract.hasSatConflict_unsound, ``Flowtract.hasAnomaly_unsound] },
      { title := "「証明済み」「反例あり」とされた命題は、形式モデルの上でそのとおりである", about := "検査器が健全であるという仮定のもとで述べる。証明済みなら、生成された証明目標は明示された前提のもとで成り立ち、その前提は同時に成り立ちうる。反例ありなら、生成された証明目標は明示された前提のもとで偽であり、命題の文は対象テーブルについて定義され、検証した版のパイプラインの形式意味論のもとで、事後条件の命題なら部分正当性が、正常終了の命題なら正常終了が、成り立たない。どちらの場合も、実装の版は検査済みで、依存閉包は対応範囲内にある。実データについては何も述べない。", statements := [``Flowtract.rowResult_proved_sound, ``Flowtract.rowResult_refuted_sound, ``Flowtract.rowResult_refuted_real] }],
    scope := ["証拠 1 件への判定と、命題ごとの結果・理由に限る。報告の全体は REQ-16、終了コードは REQ-17 が扱う。", "内部の判定は 7 種類（証明済み、条件つき、前提の矛盾、反証、不明、対応範囲外、エラー）で、利用者に示す結果はそれを 3 つにまとめたものである。", "総合評価や成熟度の評価は出さない（報告のモデルにその項目が無いことによるもので、命題ではない）。"],
    limits := ["検査器が確かめた内容そのものの正しさ。", "結果が、利用者に取り違えなく表示されること（画面と出力は証明の外にある）。", "未証明の命題が、時間を延ばせば証明できること、あるいはできないこと。"],
    trust := ["証明検査器、公理の監査、反例の検査器、充足可能性の検査器の結果。"],
    theorems := [``Flowtract.provedNoConflict_hasVerdict, ``Flowtract.attempt_decisive_iff, ``Flowtract.evidenceConsistentOk_iff, ``Flowtract.evidenceConsistentOk_false_iff, ``Flowtract.hasConflict_unsound] },
  { id := "REQ-13",
    title := "不完全な証明と、許可されていない公理に依る証明を、証明済みと判定しない",
    status := .partly,
    category := "証明と判定",
    shape := .unclear,
    issues := ["形式命題が述べるのは「カーネルの再確認か監査に通らなかったという結果を受け取ったら、証明済みにしない」ことである。監査が何を調べるか（不完全な証明、許可されていない公理）は形式化していない。", "カーネルの再確認と監査の結果は、判定の分類では 1 つの真偽の値にまとめて扱っており、どちらが失敗したかは区別しない。", "許可する公理の一覧は、形式仕様の命題には現れない。形式モデルでは、監査は結果を受け取る検査器（Checkers.audit）である。Flowtract 自身の形式仕様の監査では、一覧は formal/scripts/Audit.lean にある。"],
    purpose := "Lean では、証明を途中で省略したり、勝手な公理を足したりしても、見かけの上では定理が通る。そのような証明を受け付けると、何も証明されていないのに証明済みになる。そこで、証明を独立に検査し、不完全な証明と、許可されていない公理に依る証明を、証明済みにしない。",
    subject := "証明の証拠に対する、カーネルの再確認と公理の監査の結果の扱い。",
    guarantees := [
      { title := "カーネルの再確認か監査に通らなかった証明は、エラーと判定し、証明済みにしない", about := "ほかの条件（前提の範囲、充足可能性）がどうであっても、エラーになる。証明済みになるのは、再確認と監査に通った証明だけである。1 つ目の命題は、宣言した目標が一致しない証明がエラーになることもあわせて述べている。", statements := [``Flowtract.mismatch_or_audit_failure_error, ``Flowtract.classify_proved_iff] },
      { title := "監査は、不完全な証明（省略を含む証明）と、許可されていない公理への依存を見つける。許可する公理は、Lean の標準の 3 つ（propext、Classical.choice、Quot.sound）だけである", about := "証明の省略を表す公理、プロジェクトや利用者が足した公理、コンパイルされたコードの計算結果を信頼する公理に依る証明は通さない。監査の中身は形式仕様に現れず、検査器の結果として受け取る。製品の実装の検査に委ねる。", statements := [] }],
    scope := ["形式命題のある条件は、監査の結果を受け取ったあとの判定に限る。", "証明の見つけ方（外部の AI の手法、戦術、自動化）は制限しない。検査するのは、最終的な証明である。"],
    limits := ["許可する公理を Lean の標準の 3 つとすることが妥当であること（古典論理を使う証明を受け付ける）。", "証明検査器そのものに誤りが無いこと。"],
    trust := ["Lean のカーネルと、独立した証明検査器。", "公理の依存を調べる監査の処理と、許可する公理の一覧。"],
    theorems := [] },
  { id := "REQ-14",
    title := "検証結果は、実際に検証した仕様・実装・ツールの版に結びつき、報告は、何についての結果かを特定する情報を持つ",
    status := .complete,
    category := "証跡と来歴",
    shape := .several,
    issues := ["実行設定・意味論のダイジェスト・依存閉包は、実装の識別（ImplIdentity）の項目として報告に入る。項目ごとの命題にはなっていない。", "報告の保管、改ざんの防止、履歴の管理は、Flowtract の責務でない。"],
    purpose := "検証の結果は、どの仕様の本文、どの SQL と依存関係、どの実行設定、どのツールで得たものかが分からなければ、使えない。別の対象についての結果と取り違えられると、検証していないものが検証済みとして扱われる。そこで、報告に、検証した対象を特定する情報を持たせ、成立した報告が依った証拠が、報告に書かれた仕様とツールのものであるようにする。",
    subject := "検証報告に書かれる識別情報と、報告される証拠の来歴。",
    guarantees := [
      { title := "要件検証の報告は、何についての報告かを特定する", about := "対象、仕様の本文の識別子、実装の識別の全体（リビジョン、コンパイル済み成果物、依存閉包、実行設定、意味論のダイジェスト、ツールの版）が、依頼のものと一致する。ツールの版の一覧は、利用者向けの識別情報である Flowtract 本体のバージョンを含む。", statements := [``Flowtract.report_identifies] },
      { title := "成立した報告では、使われた証拠はすべて、報告に書かれた仕様の本文とツールの版に対して作られている", about := "", statements := [``Flowtract.established_report_bound] },
      { title := "提示された証拠は、どれも、来歴が今回の検証のものかどうかとともに報告される", about := "仕様の命題に当たる証拠は、証拠の成果物、来歴の記録、検証の報告が使うのと同じ判定とともに、その命題の行に示される。仕様のどの命題にも当たらない証拠は、どの命題にも当たらなかった証拠の一覧に、成果物と来歴の記録とともに挙がる。提示された証拠が、報告から黙って消えることはない。", statements := [``Flowtract.attempt_reported, ``Flowtract.evidence_reported, ``Flowtract.unmatched_matches_none] },
      { title := "使われなかった証拠（宣言する証明目標が今回生成したものと違う証拠）は、理由とともに報告に並ぶ", about := "一覧に並ぶのは、仕様の命題に当たり、宣言する証明目標が、現在の仕様と実装の版から今回生成した証明目標と違う証拠だけであり、そのような証拠はすべて並ぶ。理由（別の意味論、別の実装の版、または別の証明目標）、宣言された証明目標、来歴、証拠そのものが示される。その証拠の判定は「エラー」で、現在の実装についての証明としても反例としても数えられていない（REQ-04）。", statements := [``Flowtract.unused_sound, ``Flowtract.unused_listed, ``Flowtract.mkReport_unused, ``Flowtract.evidence_accounted] },
      { title := "どの命題にも当たらなかった証拠がある報告は、成立していない", about := "この一覧が空であるのは、どの証拠も仕様のどれかの命題に当たるとき、かつそのときに限る。成立した報告では、一覧は空である。一覧が空でない報告は、証拠の矛盾が無ければ、入力が使えないものとして終わる（終了コード 3。REQ-17）。一覧は、どの証拠が当たらなかったかを示す診断である。", statements := [``Flowtract.unmatched_nil_iff, ``Flowtract.established_no_unmatched, ``Flowtract.unmatched_unusable] }],
    scope := ["検証報告に限る。証拠を受け付けるかどうかの照合は REQ-04 が扱う。", "結びつきは、識別子（ダイジェスト）と版の記録の一致として扱う。版は識別するだけで、登録も管理もしない。", "カタログが、与えられた報告を何についてのものとして表示するかは、REQ-03 が扱う。"],
    limits := ["識別子が指す内容（SQL、仕様、成果物）そのものの正しさ。", "報告と証拠の保管、改ざんの防止、履歴の管理。", "報告に書かれたツールの版で、実際に検査が行われたこと。", "命題の行が「証明済み」であることが、その報告の検証が成立していることを意味すること。行の結果は、来歴の照合や仕様の読み取りの条件を見ずに決まるので、成立していない報告でも、行は「証明済み」でありうる。行は、報告の検証の条件の成否とあわせて読む。"],
    trust := ["識別子（ダイジェスト）が内容を一意に表すこと（SHA-256 の衝突耐性）。", "ツールの版の記録が、実際に使われたツールを正しく表していること。", "仕様の本文の識別子の計算（ファイルの読み取りを含む。証明の外にある）。", "コンパイル済み成果物から依存閉包と実行設定を読み取る処理（フレームワークの CLI とアダプター）。"],
    theorems := [] },
  { id := "REQ-16",
    title := "何が証明され、何が証明されておらず、何に反例があり、どの条件が形式化されておらず、どの前提に依るかを、検証の成否と食い違わない報告で把握できる",
    status := .complete,
    category := "報告と CI",
    shape := .several,
    issues := ["報告が「使われた」と言うのは、受理された証明が証明した証明目標の仮定に入っている前提のことであり、証明が論理的に必要とする前提の上界である。仮定に入っているが証明には要らない前提は、未使用とは報告されず、「外部確認が必要」に並ぶ。証明が申告する前提の一覧を最小にするかどうか、検証エンジンが証明からその一覧をどう作るかは、検証エンジンの実装で決める事項で、形式仕様は定めていない。", "命題に受理された証明が複数あるとき、その命題の「使われた前提」は、それらの証明が使う前提の合併である。1 つの証明だけで足りる場合でも、別の受理された証明が使う前提は「外部確認が必要」に並ぶ。", "前提の区分（初期状態、更新前の状態、ほかの入力）は、依頼の対象テーブルを宣言に含むかどうかだけで決まる。上流の増分更新のノードの更新前の状態についての前提は「ほかの入力」に入る。「更新前の状態」に区分された前提が何を仮定しているか（保存しようとする性質そのものかどうか）は、機械的には読み取らない。初期状態についての証明と保存についての証明が同じ性質についてのものであること、両方がそろっていることを、報告は判定しない。", "上流の定理の仮定と、下流の仕様に明示された前提との対応を、定理の文として直接述べる命題は無い。形式仕様は Lean の証明項の中身を表さず、述べているのは、受理された証明の証明目標の仮定が、申告された前提の一覧そのものであることと、検査器が健全ならその目標が成り立つことである。", "技術的な失敗は、命題の行の未証明の理由（REQ-12）、成り立たなかった検証の条件、証拠の矛盾の診断、終了の大分類（REQ-17）として現れる。「技術的な失敗」という 1 つの項目は無い。", "機械可読な出力（JSON）への書き出しは形式化していない。あるのは報告の内容（構造体）についての命題である（REQ-17）。", "正常終了が示されていない事後条件の一覧（notGuaranteed）を報告が持つことは、定義にあるだけで、この要件の命題には挙がっていない（一覧の中身は REQ-03 の mem_notGuaranteed_success が述べる）。", "mkReport_assumptions は、定義（報告を作る mkReport が、仕様の前提の一覧をそのまま入れること）の言い換えであり、定義の内容を超えることは述べていない。", "報告のノードの行は、対応済みの増分更新のノードについて、更新方式と全件更新の指定を示さない（行にあるのは名前、定義の識別値、対応状況だけである）。全件更新が指定されたノードの検証が、全件更新での実行についてだけのものであることは、報告の行からは読み取れない（REQ-32）。"],
    purpose := "成否だけでは、何が証明され、何が証明されておらず、何に反例があり、どの条件が形式化されておらず、どの前提に依っているのかが分からない。証明済みの性質と、形式化されていない条件や外部で確かめるべき前提が混ざると、読み手は結果を取り違える。そこで、命題ごとの結果と前提を、検証の成否と同じ内容で、項目を分けて報告する。どのテストを減らせるかは利用者と外部の AI が判断し、Flowtract は、その判断の根拠になる情報を示すところまでを受け持つ。",
    subject := "要件検証の報告（mkReport）の内容。",
    guarantees := [
      { title := "報告の成否は、検証の成否そのものである", about := "失敗した条件が 1 つも無いのは、検証が成立したとき、かつそのときに限る。", statements := [``Flowtract.mkReport_established, ``Flowtract.mkReport_failed_nil] },
      { title := "成立した報告では、依存閉包は対応範囲内で、仕様の命題の行はすべて「証明済み」である", about := "", statements := [``Flowtract.mkReport_pass] },
      { title := "仕様の命題のそれぞれに、ちょうど 1 行があり、ほかの行は無い", about := "行は仕様の命題と同じ順に並ぶ。仕様の命題でないものが、証明済みとして報告されることはない。", statements := [``Flowtract.mkReport_obligations] },
      { title := "「証明済み」の行は証明であり、その行に並ぶ前提が、その命題が依る前提である", about := "検査器が健全であるという仮定のもとで、その行は仕様の命題のどれかの行で、文と前提はその命題のものであり、生成された証明目標はその前提のもとで成り立ち、その前提は同時に成り立ちうる。前提つきの証明を、無条件の成立として示さない。", statements := [``Flowtract.mkReport_proved_sound] },
      { title := "「反例あり」の行と、報告の反例は、形式モデルの上のものである", about := "検査器が健全であるという仮定のもとで、反例ありの行の証明目標は、行に並ぶ前提のもとで偽である。報告の反例はどれも「形式モデル上」と記される。", statements := [``Flowtract.mkReport_refuted_sound, ``Flowtract.mkReport_counterexamples] },
      { title := "仕様が明示した前提は、すべて、宣言したテーブルと今回の検証での使用の区分とともに報告に挙がる", about := "検証が成立しても、前提は報告から消えない。前提の行は、仕様が明示した前提と同じ並びで、前提が宣言したテーブル、対象テーブルに対して何についての前提か（宣言から決まる）、使用の区分を持つ。前提が実データで成り立つかどうかは、Flowtract の外で確かめる。報告は、確かめた結果を扱わない。 報告の前提の一覧が仕様の前提の一覧そのものであること（mkReport_assumptions）は、報告の定義の言い換えである。行の内容は、もう 1 つの命題が述べる。", statements := [``Flowtract.mkReport_assumptions, ``Flowtract.mkReport_assumptionRows] },
      { title := "形式命題の無い条件は、形式化されていない条件の一覧にだけ現れる", about := "依頼の仕様は、入力の仕様の本文から読み取ったものと、この一覧も含めて一致しなければならない（REQ-04）。その一致が同じように成り立つ（または成り立たない）なら、この一覧だけが違う 2 つの依頼の報告は、一覧を除いて同じである。形式化されていない条件について何かを主張する行は無い。", statements := [``Flowtract.report_ignores_unformalized] },
      { title := "検証の条件は、整合性・来歴・証明の 3 つの観点に分けて読める", about := "各観点は検証の条件の対応する部分と等しく、検証が成立するのは 3 つの観点がすべて成り立つとき、かつそのときに限る。命題が証明済みであるだけでは成立しない。", statements := [``Flowtract.mkReport_aspects, ``Flowtract.mkReport_established_aspects] },
      { title := "技術的な異常は、対象の命題と食い違った証拠とともに、診断として報告に現れ、異常が無ければ診断は無い", about := "同じ命題に、検査と監査を通り明示された前提だけを使う証明（充足可能性の証人の有無は問わない）と、確認済みの反例の両方があるとき、報告から読み取る診断の一覧に、その命題と、食い違った証拠がある。同じ前提の集合について、充足可能性の証人と矛盾の証明の両方が依頼の証拠のどこかで有効と判定されているとき（別々の命題の証拠でもよい。数えるのは、検査と監査を通り、明示された前提だけを使う証明に添えられたものだけである）、もう 1 つの診断の一覧に、その前提の集合（並び順と重複を除いて同じもの）と、食い違った証拠のすべてが、それぞれが出された命題の識別とともにある。それぞれの一覧にあるのは、そのような矛盾についてのものだけである。終了の大分類が「処理エラー」でない報告には、どちらの異常も無く、2 つの診断の一覧は空であり、その逆も成り立つ。異常が、ほかの大分類の陰に隠れることはない。", statements := [``Flowtract.conflict_reported, ``Flowtract.conflicts_nil_iff, ``Flowtract.assumptionConflict_reported, ``Flowtract.assumptionConflicts_nil_iff, ``Flowtract.decided_consistent] },
      { title := "明示された前提を、今回受理された証明が使ったもの（外部確認が必要）と、今回の証明では未使用のものに分けて示し、使用状況が確定できないときは、そう示す", about := "使用の区分は 3 つで、「証明によって不要になった」ことを表す区分は無い。「外部確認が必要」は、どれかの命題の受理された証明がその前提を使うとき。「今回の証明では未使用」は、どの命題の受理された証明もその前提を使わず、かつ検証が成立しているとき（そのとき、どの命題の結果も証明済みである）。それ以外は「使用状況が確定していない」。検証が成立していなければ、どの前提も未使用とは報告されない。「未使用」は、その前提が成り立つことが示されたという意味ではなく、要件の見直しに使える補助情報である。 ある区分の前提の一覧に入る条件（mem_assumptionsWith_iff）は、一覧の定義の言い換えである。区分が決まる条件は assumptionUse_iff が、未使用と報告されることの意味は unused_sound_usage が述べる。", statements := [``Flowtract.assumptionUse_iff, ``Flowtract.mem_assumptionsWith_iff, ``Flowtract.unused_sound_usage] },
      { title := "検証が成立したとき、明示された前提はどれも、「外部確認が必要」と「今回の証明では未使用」のちょうど一方に並ぶ", about := "そのとき「使用状況が確定していない」前提は無い。未使用の前提があっても、検証は成立している（検証の条件は、前提の使用の区分を入力に持たない。定義の形による）。", statements := [``Flowtract.established_assumptions_partition] },
      { title := "「使われた」と報告される前提は、受理された証明が証明した証明目標の仮定である", about := "受理された証明が使う前提のそれぞれについて、その命題に出された証明で、次を満たすものがある: その前提を使うと申告し、宣言した証明目標は、申告した前提の一覧から今回生成した証明目標であり、その目標についてカーネルの検査と依存の監査を通っている。その目標の仮定は、申告した前提の一覧そのもので、どれも命題に明示された前提である。命題の行に並ぶのは、そのような前提と、宣言から決まる区分である。仮定に入っていることは、証明が論理的にその前提を必要とすることまでは意味しない（上界である）。 行に並ぶ項目が何であるか（row_used_iff）は、行の定義の言い換えである。保証の中身は、ほかの 3 つの命題にある。", statements := [``Flowtract.mem_rowUsed_iff, ``Flowtract.rowUsed_checked_goal, ``Flowtract.rowUsed_sub_stated, ``Flowtract.row_used_iff] },
      { title := "証明済みの命題は、受理された証明が使う前提だけのもとで成り立ち、上流のテーブルについての定理を使った証明でも同じである", about := "検査器が健全であるという仮定のもとで述べる。証明済みの命題の証明目標は、受理された証明が使う前提の一覧だけを仮定にしても成り立つ。検証が成立したときは、仕様のどの命題の証明目標も、報告の「外部確認が必要」の前提だけを仮定にして成り立つ。証明がどう書かれたか（上流の SQL から直接導いたか、上流のテーブルについての定理を Lean の通常の参照で使ったか）には依らない: 上流の定理が外部の前提に依るなら、その前提は、今回の証明目標の仮定に入っていなければ証明の中で使えず、入っていれば「外部確認が必要」に並ぶ。上流の証明が存在するというだけで、前提が未使用と報告されることはない（未使用と報告されるのは、今回受理された証明の証明目標の仮定に無い前提だけである）。「今回の証明では未使用」の前提は、この結果には要らない。未使用の前提が成り立つことが示されたわけではない。", statements := [``Flowtract.rowUsed_sufficient, ``Flowtract.established_holds_under_confirmed, ``Flowtract.proved_goal_generated] },
      { title := "命題の行は、受理された証明が使う前提のそれぞれが、対象テーブルの初期状態、更新前の状態、ほかの入力のどれについてのものかを示す", about := "区分は前提の宣言から決まる: 対象テーブルを存在しないと宣言した前提は「初期状態」、対象テーブルの内容を読むと宣言し、存在しないとは宣言していない前提は「更新前の状態」、対象テーブルを宣言していない前提は「ほかの入力」である。検査器が健全であるという仮定のもとで、使う前提がどれも「ほかの入力」である証明の前提の成否は、対象テーブルの更新前の状態をどう差し替えても（テーブルが無い場合を含む）変わらないので、その証明はどの更新前の状態にも及ぶ。「初期状態」の前提を使う証明の前提を満たす入力では、対象テーブルは存在しない（その証明は、テーブルがまだ無い状態からの実行だけについての証明である）。「更新前の状態」の前提を使う証明は、更新前の状態がその前提を満たす実行に限った証明である。保存についての証明はこの形であり、それだけでは過去のすべての実行についての証明にならない（REQ-32）。 行に並ぶ項目が何であるか（row_used_iff）と、区分が宣言からどう決まるか（AssumptionDef.about_iff）は、定義の言い換えである。区分は宣言だけから決まり、前提の条件の中身は読まない。保証の中身は、区分が証明の及ぶ範囲について何を意味するかを述べる 2 つの命題（row_covers_every_prestate、row_initial_state_only）にある。", statements := [``Flowtract.row_used_iff, ``Flowtract.AssumptionDef.about_iff, ``Flowtract.row_covers_every_prestate, ``Flowtract.row_initial_state_only] }],
    scope := ["1 つの依頼についての 1 つの報告。命題ごとの結果と未証明の理由が決まる条件は REQ-12、報告が何についてのものかを特定する情報は REQ-14 が扱う。", "報告の内容を定める関数についての命題であり、ファイルや画面への出力は含まない。", "報告が区別して示すのは、証明済みの条件、未証明の条件、反例のある条件、形式化されていない条件、外部確認が必要な前提、今回の証明では未使用の前提、使用状況が確定していない前提、技術的な失敗である。検証結果が提供されていない場合の表示は、カタログが扱う（REQ-03）。", "既存のテストの一覧、テストと命題の対応づけ、テストを省いてよいかどうかの判定は、報告に含まれない（Flowtract は扱わない）。実データでの確認の結果も含まれない。"],
    limits := ["報告の内容が、JSON などの出力に正しく書き出されること。", "「証明済み」が、要件そのものの妥当性や、実環境での成立を意味すること（形式モデル、検査器の健全性、前提の成立に依る）。", "反例が最小であること、反例が実データで起きること。", "明示された前提が、実際のデータで成り立つこと。", "「今回の証明では未使用」の前提が成り立つこと、または不要であること（別の証明は使うかもしれない）。", "「外部確認が必要」の前提のどれもが、証明に論理的に必要であること（仮定に入っていることの報告である）。", "形式化されていない条件が成り立つこと、業務条件に不足が無いこと。"],
    trust := ["検査器（証明検査器、反例の検査、充足可能性の検査）が健全であること（CheckersSound）。", "報告の直列化と表示（JSON、テキスト、HTML）。"],
    theorems := [``Flowtract.verify_eq_conditions, ``Flowtract.obligationsOk_evidenceConsistent, ``Flowtract.versionOk_split, ``Flowtract.Examples.ReportExample.not_attempted, ``Flowtract.requirementVerdict_invalid_precheck, ``Flowtract.AssumptionDef.initialState_absent, ``Flowtract.AssumptionDef.otherInputs_any_prestate, ``Flowtract.asDenote_initialState, ``Flowtract.asDenote_any_prestate, ``Flowtract.Examples.Incremental.stated_prestate_assumption_listed, ``Flowtract.Examples.Incremental.usage_undetermined_without_proof, ``Flowtract.Examples.ReportExample.established_assumptions] },
  { id := "REQ-17",
    title := "検証の技術的な結果を、CI が取り違えなく使えるように、終了コードと機械可読な結果で返し、リリースしてよいかどうかは判定しない",
    status := .partly,
    category := "報告と CI",
    shape := .several,
    issues := ["機械可読な出力（JSON）の内容とスキーマは形式化していない。", "操作の実行から結果（Outcome）が決まる過程のうち、形式化しているのは、要件検証が報告に至った場合と、組合せの検査（REQ-21）である。入力の読み取りの失敗などが、どの結果になるかは、定義の説明にあるだけである。", "ある前提の集合に充足可能性の証人があり、その真部分集合に矛盾の証明があって、その部分集合そのものについての有効な証人がどこにも無い場合は、終了コード 1（理由は前提の矛盾）である。一部が矛盾すれば全体も矛盾するので、これも検査器が健全なら起こらず、論理的には同じ種類の異常であるが、オーナーの決定の文言（同じ前提の集合についての証人と矛盾の証明）に当たらないので、処理エラー（5）にはしていない。この場合も 5 にするかは、決まっていない（オーナーの判断事項）。この扱いの帰結として、明示された前提の集合が、矛盾と判定された集合を真に含む命題は、「証明済み」と示されうる: その矛盾の証明が、ほかの命題の証拠に添えられたもの（その命題に明示された集合についてのもの、またはその証拠の証明が使った集合についてのもの）である場合で、検証の全体は終了コード 1 で終わる。矛盾と判定された集合のもとで証明済みと示される命題は無い、という命題（proved_row_no_contradiction）は、同じ集合（並び順と重複を除いて同じ）についてだけ述べている。同じ命題の証拠の中に、明示された前提だけを使う証明の使った集合の矛盾の証明がある場合は、その証拠の判定が「前提の矛盾」になるので、その命題は証明済みにならない。5 にするかどうかとあわせて、この表示をどうするかもオーナーの判断事項である。同じ集合についての異常は、証人と矛盾の証明がどの命題の証拠に添えられていても、明示された前提についてのものでも証明が使った前提についてのものでも、5 である。", "前提の充足可能性についての異常があるとき、結果が未証明（理由: 証拠の食い違い）になるのは、食い違いに加わる証拠を自分で持つ命題である。同じ前提の集合を明示しているだけの命題の結果は変えない（証明済みになりうる命題は必ずその集合の証人を持つので、矛盾と判定された集合のもとで証明済みと示される命題は無い）。検証の全体は 5 で終わる。この印の付け方は実装者の判断である。", "検証の成立の条件（VerifyValid の証明の項目）は、どの命題にも証明済みの証拠があり、反証も前提の矛盾も無いこと、だけである。前提の充足可能性についての食い違いが無いことは、別の条件として加えていない: 異常に数える矛盾の証明を持つ証拠の判定は必ず「前提の矛盾」なので、この項目から従う（obligations_no_satConflict）。", "前提の充足可能性についての異常に数える証人と矛盾の証明は、今回生成した証明目標について証明検査と監査を通り、明示された前提だけを使う証明に添えられたものに限る。それ以外の証拠に添えられた証人や矛盾の証明は、検査器の答えが食い違っていても、異常に数えない（使われない証拠は結果を変えない、という扱いに合わせている）。", "仕様に無い前提を含む集合についての食い違いは、異常に数えていない（実装者の判断。オーナーの判断事項）。数える前提の集合は、明示された前提の範囲内のもの（命題に明示された集合、明示された前提だけを使う証明が使った集合）だけである。仕様に無い前提を使う証明に添えられた証人や矛盾の証明は、その証明が使った集合（仕様に無い前提を含む）についてのものも、命題に明示された集合についてのものも、数えない。オーナーの決定の文言（同じ前提条件集合）は、明示された集合に限っていない。一方、数えることにすると、仕様に無い前提についての証拠がほかの正しい証明を「証拠の食い違い」にすることはない、という今回の決定より前からある保証（REQ-25）を弱めることになる。弱めずに問う: 仕様に無い前提を含む集合についての証人と矛盾の証明の食い違いも、処理エラー（5）にするか。あわせて問う: 仕様に無い前提を使う証明に、命題に明示された前提の集合の矛盾の証明が添えられて有効と判定された場合、その証拠の判定は従前どおり「前提の矛盾」で、その命題は未証明（ほかに問題が無ければ終了コード 1）になるが、異常には数えないので、同じ集合についての有効な証人が依頼のどこかにあっても 5 にはならず、同じ前提の集合を明示するほかの命題は証明済みと示されうる。これを 5 にするか。"],
    purpose := "リリースしてよいかどうかは、組織ごとに違う業務上の判断であり、Flowtract は判定しない。Flowtract は、技術的な証明検査の結果を、終了コードと機械可読な結果で返す。どの結果を許容するかは、利用者が CI の側で決める。そのためには、検証が成立したこと、証明が足りないこと、呼び出し方の誤り、入力の不備、対応範囲外、処理エラーが、終了コードで取り違えなく区別できなければならない。",
    subject := "コマンドの結果の種類、終了の大分類、終了コード、機械可読な結果。",
    guarantees := [
      { title := "終了コードが 0 になるのは、要件検証が成立したとき、成果物の検査で問題が無かったとき、答えを返す操作が完了したときだけである", about := "要件検証の終了コードが 0 になるのは、検証が成立したとき、かつそのときに限る。すなわち、仕様に命題が 1 つ以上あり、そのすべてが証明済みで、入力と証拠の整合も確かめられたとき。終了コード 0 を「形式検証が成立した」と読めるのは、要件検証の操作についてだけである。成果物の検査（check）の 0 は、検査した成果物に問題が見つからなかったことを表し、命題が証明されたことを表さない。exit_zero_iff は結果の値についての命題である。製品が返す結果が、検査器と依頼から計算した報告によるものであることは、実装の証明義務（OBL-CLI-006）であり、それが果たされたときの帰結を Obligations.outcome_refines が述べる。", statements := [``Flowtract.Cli.exit_verify, ``Flowtract.Cli.exit_zero_iff] },
      { title := "要件検証の終了コードが 1 になるのは、入力が使え、処理が対応範囲内にあり、証拠に矛盾が無く、それでも証明が足りないとき、かつそのときに限る", about := "どの命題にも、検査を通った証明と確認済みの反例の両方が出されていることが無く、依頼の証拠のどこにも、同じ前提の集合について充足可能性の証人と矛盾の証明の両方が有効と判定されていることが無く（数えるのは、検査と監査を通り、明示された前提だけを使う証明に添えられたものだけである。どの命題の証拠も食い違いに加わっていないことと同じである）、依頼の仕様が入力の本文から読み取ったものと一致し、実装の識別と来歴の照合に通り、どの証拠も仕様のどれかの命題に当たり、処理が対応範囲内にあり、命題の文が対象テーブルに合い、明示された前提がどれも定義されて正当な入力だけを宣言している（REQ-08）うえで、仕様に命題が 1 つも無いか、結果が証明済みでない命題（未証明または反例あり）がある。入力の不備、対応範囲外、証拠の矛盾が、証明の不足として報告されることはない。", statements := [``Flowtract.Cli.exit_verify_one_iff, ``Flowtract.exit_notEstablished_iff, ``Flowtract.satConflict_iff] },
      { title := "検証する命題が 1 つも無い仕様の検証は、終了コード 0 にならない", about := "命題が 1 つも無い仕様の検証は成立しないので、終了コードは 0 でない。入力が使え、処理が対応範囲内にあるなら、終了コードは 1 である（上の条件による）。1 に割り当てる理由: 入力は使え、処理は対応範囲内にあり、何も失敗していないので、3・4・5 には当たらず、証明された命題が無いので成功でもない。そのとき報告で成り立たない条件は「命題が 1 つ以上ある」であり、未証明の命題があるという理由とは区別できる。", statements := [``Flowtract.empty_rejected, ``Flowtract.Cli.exit_verify, ``Flowtract.Cli.exit_verify_one_iff] },
      { title := "命題が 1 つも無い仕様の検証は、証拠が無ければ終了コード 1、証拠が添えられていれば終了コード 3 で終わり、それぞれの理由が報告に明示される", about := "オーナーの決定（2026-12-12）による。命題も証拠も無い検証は、入力が使え、処理が対応範囲内にあれば、終了の大分類が「成立しない」（1）で、理由（最初に成り立たない条件）は「命題が 1 つ以上ある」、すなわち検証する形式命題が無いことである。成り立たない条件に「証拠と命題の対応」は挙がらない。命題が無いのに証拠が添えられている検証は、「入力が使えない」（3）で終わり、成り立たない条件に「証拠と命題の対応」と「命題が 1 つ以上ある」の両方が挙がり、添えられた証拠はすべて、どの命題にも当たらない証拠の一覧に並ぶ。成り立たない条件に「命題が 1 つ以上ある」が挙がるのは、仕様に命題が無いとき、かつそのときに限る。「証拠と命題の対応」が挙がるのは、どの命題にも当たらない証拠の一覧が空でないとき、かつそのときに限る。終了の大分類は、理由である条件に付く分類である。", statements := [``Flowtract.empty_spec_no_evidence, ``Flowtract.empty_spec_with_evidence, ``Flowtract.failed_nonempty_iff, ``Flowtract.failed_evidenceMatched_iff, ``Flowtract.Report.exitClass_reason] },
      { title := "報告に至った要件検証の終了コードが 5 になるのは、ある命題に、検査を通った証明と確認済みの反例の両方が出されているか、同じ前提の集合について充足可能性の証人と矛盾の証明の両方が有効と判定されている（検査と監査を通り、明示された前提だけを使う証明に添えられたものに限る）とき、かつそのときに限る", about := "異常は 2 種類ある。(1) 同じ命題に、検査を通った証明と確認済みの反例の両方が出されている。(2) 同じ前提の集合について、充足可能性の証人と矛盾の証明の両方が、依頼の証拠の中で有効と判定されている（オーナーの決定、2026-12-12）。証人と矛盾の証明は、同じ命題の証拠に添えられていても、同じ前提の集合を持つ別々の命題の証拠に添えられていてもよく、明示された前提の集合についてのものでも、証明が使った前提の集合についてのものでもよい。同じ集合とは、並び順と重複を除いて同じ前提の識別からなることである。ある集合の証人と、その真部分集合の矛盾の証明が並ぶ場合は、同じ集合ではないので (2) に当たらない（未解決事項）。(2) で数える証人と矛盾の証明は、今回生成した証明目標について証明検査と監査を通り、明示された前提だけを使う証明に添えられたものである。したがって、(2) が数える前提の集合は、明示された前提の範囲内のものだけであり、仕様に無い前提を使う証明に添えられたものは数えない（実装者の判断。未解決事項）。命題ごとの条件（その命題の証拠が食い違いに加わっている）で述べた命題と、依頼の全体についての (2) とは、同じことである。同じ前提の集合が、同時に成り立ちうると確認され、かつ矛盾すると確認されることは、検査器が健全なら起こらない。食い違いに加わる証拠を持つ命題の結果は未証明で、理由は証拠の食い違いだけであり、前提の集合と食い違った証拠は、それぞれが出された命題の識別とともに、診断として報告に現れる。(1) で言う検査を通った証明は、宣言した証明目標が現在の仕様と実装から今回生成した証明目標と一致し、証明検査と監査を通り、明示された前提だけを使う証明である。充足可能性の証人が別にあるかどうかは、この異常の判定を変えない。明示された前提の矛盾が示された証明であっても同じである（オーナーの決定、2026-12-12）。通常の証明成立（判定「証明済み」）に要る充足可能性の検査は、変わらない（REQ-25）。同じ形式モデル、同じ命題、同じ明示された前提について、証明と反例の両方が検査を通ることは、検査器が健全なら起こらない。検証の仕組みの技術的な異常として扱い、どちらの証拠も優先しない。ほかの条件が同時に成り立たなくても（来歴の照合に通らない証拠、どの命題にも当たらない証拠、未証明の命題がほかにあっても）、入力の不備（3）や命題の不成立（1）としては報告せず、5 で終わる。ここで言う検査を通った証明と確認済みの反例は、実装の版が検査済みで、依存閉包が対応範囲内にあり、命題の文が対象テーブルに合う命題についてのものである。それらが成り立たない命題では、どの証拠も有効と数えないので、どちらの異常にもならない（対応範囲外の設定のもとでは、対応範囲外の 4 で終わる）。食い違った証拠と対象の命題は、診断として報告に現れる（REQ-12、REQ-16）。終了コード 5 で終わった報告は、全体として技術的な失敗の報告である: 異常があるとき検査器は健全でないので、「証明済み」の行が証明されていることを述べる命題（検査器の健全性を仮定する）の前提が成り立たず、その報告のどの行も、「証明済み」や「反例あり」と示された行を含めて、依拠してよい結果ではない。", statements := [``Flowtract.Cli.exit_verify_five_iff, ``Flowtract.exit_failure_iff, ``Flowtract.checked_proof_counterexample_failure, ``Flowtract.checkedProof_iff, ``Flowtract.checkedProof_ignores_sat, ``Flowtract.hasConflict_of_proved, ``Flowtract.hasConflict_unsound, ``Flowtract.witness_contradiction_failure, ``Flowtract.satConflict_iff, ``Flowtract.satConflict_unsound, ``Flowtract.hasSatConflict_unsound, ``Flowtract.hasAnomaly_unsound, ``Flowtract.hasAnomaly_precheck] },
      { title := "明示された前提の矛盾だけが示された検証は、処理エラー（5）ではなく、命題が未証明であること（1）として終わる", about := "オーナーの決定（2026-12-12）による。どの命題にも確認済みの反例が出されておらず、依頼の証拠のどこにも、同じ前提の集合について有効と判定された充足可能性の証人と矛盾の証明の両方（数えるのは、検査と監査を通り、明示された前提だけを使う証明に添えられたものだけ）があることが無い検証は、前提の矛盾を示す証拠が出されていても、終了の大分類は「処理エラー」にならず、「成功」にもならない。前提の矛盾を示す証拠が出された命題の結果は未証明である。入力が使え、処理が対応範囲内にあれば、終了の大分類は「成立しない」（1）である。同じ前提の集合について、有効な証人と有効な矛盾の証明がともに、検査と監査を通り明示された前提だけを使う証明に添えられて、依頼の証拠のどこかに出されている場合は、処理エラー（5）である（上の条件）。矛盾の証明が、仕様に無い前提を使う証明に添えられたものである場合は、命題に明示された集合についてのものであっても数えないので、同じ集合についての有効な証人が依頼のどこかにあっても、処理エラー（5）にはならず、1 で終わる（実装者の判断。未解決事項）。未証明の理由は、5 の場合は「証拠の食い違い」、1 の場合は「前提の矛盾」で、名前が違う。なお、明示されていない前提を使った証明に、使った前提の矛盾が示されていても、明示された前提が同時に成り立ちうると確認されているときには、その証拠は前提の矛盾とは判定されない（REQ-25）。その使った前提の集合と同じ集合についての有効な証人がほかにあっても、処理エラー（5）にはならない: 仕様に無い前提を使う証明に添えられた証人や矛盾の証明は、異常に数えない（REQ-25）。", statements := [``Flowtract.assumption_contradiction_not_conflict, ``Flowtract.rowReasons_conflicting_iff] },
      { title := "呼び出し方の誤り、使えない入力、対応範囲外、処理エラーは、それぞれ決まった、互いに違う 0 以外の終了コードになる", about := "順に 2、3、4、5 である。終了コード 2 は呼び出し方の誤りだけを表す。終了コードが 5 であるなら、その結果は、Flowtract 自身の処理の失敗、資源の上限による中断、技術的な異常（最初に成り立たない条件が「証拠に矛盾が無い」）を見つけた検証のいずれかである（述べているのはこの向きだけで、処理の失敗が必ず 5 になることは、下の別の条件が扱う）。終了の大分類が違えば、終了コードも違う。", statements := [``Flowtract.Cli.exit_classes, ``Flowtract.Cli.exit_two_iff, ``Flowtract.Cli.exit_five_iff, ``Flowtract.ExitClass.code_inj] },
      { title := "報告を伴う結果の終了の大分類は、報告の条件のうち、決まった順で最初に成り立たないものから決まる", about := "順は、証拠に矛盾が無いこと（5）、入力が使えるかの条件（3。仕様が整っていること、対象の一致、仕様の読み取りとの一致、来歴の照合、証拠と命題の対応、実装の識別）、対応範囲の条件（4。実行設定、依存閉包）、命題の文と対象テーブルの型の整合、および明示された前提が定義されていて正当な入力だけを宣言していること（3）、証明についての条件（1。命題が 1 つ以上あること、どの命題も証明済みであること）である。大分類が「成功」になるのは、報告が成立しているとき、かつそのときに限る。報告が、呼び出し方の誤りの大分類を持つことはない。処理エラーの大分類を持つのは、最初に成り立たない条件が「証拠に矛盾が無い」であるとき、かつそのときに限る。呼び出し方の誤り（2）は何も実行せず、Flowtract 自身の処理の失敗と中断（5）は報告を伴わずに終わる。挙げた命題が述べるのは、成功になる場合、処理エラーになる場合、呼び出し方の誤りにならないことである。そのあいだの順（3、4、3、1）は、条件の並び（verifyConditions）と、条件ごとの分類（VerifyCondition.exitClass）の定義の形による。", statements := [``Flowtract.Report.exitClass_success_iff, ``Flowtract.Report.exitClass_not_usage, ``Flowtract.Report.exitClass_failure_iff] },
      { title := "Flowtract 自身の検査の失敗と中断は、必ず処理エラー（5）で終わり、証拠や命題の結果として現れない", about := "証拠の成果物にある「ツールの失敗」「対応範囲外」「時間切れ」「探索の打ち切り」は、証拠を作った側が、自分の探索について申告したものであり、その命題は未証明になる（ほかに問題が無ければ、終了コードは 1）。これに対し、Flowtract 自身の検査器の異常終了、入出力のエラー、資源の上限による中断は、結果（Outcome）の「失敗」「中断」として終わる。形式仕様の検査器の答えは真偽だけで、失敗を表せない（定義の形による）。検査器の失敗を「検査に通らなかった」として命題の結果にしないことは、製品の側で守る。製品の実装の検査に委ねる。", statements := [] },
      { title := "形式命題の無い条件が残っていることは、検証の成否を変えない", about := "依頼の仕様は、入力の本文から読み取ったものと、形式命題の無い条件の一覧も含めて一致しなければならない。その一致が同じように成り立つなら、一覧が違っても検証の成否は同じである。外部で確かめるべき前提が残っていることも、検証の成否に関わらない（検証は、実データでの確認の結果を入力に持たない。これは定義の形による）。", statements := [``Flowtract.verify_ignores_unformalized] },
      { title := "起こりうる終了コードは、意味とともに自己記述に載る", about := "同じ終了コードが、2 つの意味で載ることはない。終了コードは結果（Outcome）だけから決まり、出力形式を引数に取らない（定義の形による）。", statements := [``Flowtract.Cli.describe_exit_codes] },
      { title := "機械可読な結果（JSON）は、報告と同じ内容を持ち、終了コードの詳しい理由を含む", about := "出力の書き出しは証明の外にある。製品の実装の検査に委ねる。", statements := [] }],
    scope := ["要件検証の技術的な結果に限る。リリースの可否を判定する操作も、その結果も持たない。", "終了コードは 0（形式検証が成立）、1（未証明の命題または反例がある。検証する命題が無い場合を含む）、2（呼び出し方の誤り）、3（入力が不正または使えない）、4（対応していない機能を含む）、5（Flowtract 自身の処理エラー、中断、資源の上限の超過、証拠の矛盾、前提の充足可能性についての矛盾）である。"],
    limits := ["成立が、要件の妥当性、レビュー済みであること、組織としてのリリース承認を意味すること。", "要件に不足が無いこと（要件そのものの網羅性）。", "成立から、実環境でパイプラインが要件を満たすこと（検査器の健全性、形式意味論と実際のエンジンの対応、前提の成立に依る）。", "CI の側が終了コードを正しく扱うこと。"],
    trust := ["検査器（証明検査器、監査、反例の検査器）の判定。", "終了コードと出力を OS と CI 基盤に渡す処理（Rust の入出力層）。"],
    theorems := [``Flowtract.verify_iff, ``Flowtract.exitClass_single_split, ``Flowtract.inputConditions_iff, ``Flowtract.decided_consistent, ``Flowtract.unmatched_unusable, ``Flowtract.Obligations.exit_code_refines, ``Flowtract.Obligations.outcome_refines, ``Flowtract.Cli.exit_format_independent, ``Flowtract.Examples.verification_satisfiable, ``Flowtract.Examples.EndToEnd.verify_passes, ``Flowtract.assumption_scope_unusable, ``Flowtract.statedSatOf_checked, ``Flowtract.usedSatOf_checked, ``Flowtract.carriesSat_checked, ``Flowtract.hasSatConflict_intro, ``Flowtract.hasSatConflict_of_proved, ``Flowtract.sameAssumptions_iff, ``Flowtract.satDenote_congr, ``Flowtract.assumptionConflictsOf_spec, ``Flowtract.attemptRow_carriesSat_iff, ``Flowtract.mem_satEvidence_iff, ``Flowtract.distinctAssumptionSets_covers] },
  { id := "REQ-18",
    title := "外部の AI や人が作った成果物を、AI を使わずに、成果物の内容だけで決定的に検査できる",
    status := .complete,
    category := "安全性と運用",
    shape := .several,
    issues := ["検査が決定的であること（同じ入力に同じ結果）は、検査が純粋な関数として定義されていることによっており、命題としては述べていない。", "保管された証拠を、作成時と独立した検査器で再確認する手順（独立したカーネルでの再生など）は形式化していない。", "説明文の無い命題がある（proofProblems_nil_iff）。"],
    purpose := "証明は外部の AI や人が書くので、書いた者を信頼せずに、誰でも結果を確かめ直せなければならない。確かめ直すのに AI が要るのでは、AI を使えない環境で検証できず、結果が AI に左右される。そこで、成果物の検査は AI を呼ばずに行い、受け入れるかどうかは成果物の内容だけで決める。あわせて、外部の AI が証明を書くのに必要な材料を渡す。",
    subject := "外部の AI や人が作った成果物（要件の下書き、証明）の検査と、その終了コード、および証明のための作業パッケージ。",
    guarantees := [
      { title := "検査が問題を報告しないのは、受け入れられる成果物だけである", about := "要件の下書きは構造が健全であること。証明は、今回の検証の来歴を持ち、仕様の命題についてのもので、その命題について、検証の報告が使う判定が証明済みであること。誰が作ったかには依らない。", statements := [``Flowtract.Assist.diagnose_nil_iff] },
      { title := "検査の終了コードが 0 になるのは、受け入れられる成果物のとき、かつそのときに限る", about := "ツールが出力したメッセージは、合否を左右しない。", statements := [``Flowtract.Assist.exit_check] },
      { title := "検査で受け入れられた証明は、検証が数える証拠である", about := "今回の検証の来歴を持ち、仕様のある命題について、実装の版が検査済みで、依存閉包が対応範囲内にあり、命題の文が対象テーブルに合い、判定が証明済みである。その証明を依頼の証拠に含めれば、その命題の行は証明済みになるか、未証明の理由として「証拠の食い違い」（確認済みの反例がある、またはその命題の証拠が同じ前提の集合についての証人と矛盾の証明の食い違いに加わっている）か「前提の矛盾」（前提の矛盾を示す証拠があり、技術的な異常は無い）のどちらかだけが報告される。", statements := [``Flowtract.Assist.accepted_proof_counts, ``Flowtract.Assist.accepted_proof_row] },
      { title := "証明を書くための材料を、作業パッケージとして受け取れる", about := "命題の証明では、仕様の命題ごとの証明目標と、依存閉包のすべてのノード。修正では、成果物と、その検査が報告した内容。", statements := [``Flowtract.Assist.prove_package, ``Flowtract.Assist.repair_package] }],
    scope := ["成果物の種類は、要件の下書きと証明の 2 つ。", "検査は AI を呼ばない。外部との通信は、どの操作にも許可されない（REQ-20）。"],
    limits := ["検査で受け入れられた証明があれば、検証が成立すること（検証には、ほかの命題の証明など、ほかの条件がある）。", "外部の AI に渡す材料が、証明を書くのに十分であること。", "証明の検査が、別の環境で同じ結果になること（同じ検査器と同じ入力であることに依る）。"],
    trust := ["Lean のエラボレータと証明検査器（カーネル、公理の監査）。", "実装が、許可された作用の範囲内でだけ動くこと（Flowtract 自身についての規則である）。"],
    theorems := [``Flowtract.Effects.no_network, ``Flowtract.Assist.proofProblems_nil_iff] },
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
    scope := ["操作は describe、instruct、check、verify、docs、docs-site の 6 つである。", "作用は、ファイルの読み取り・作成・置き換え、外部との通信、外部プログラムの起動として表したものに限る。"],
    limits := ["指定された出力先が、入力のディレクトリと物理的に別の場所であること。", "Flowtract が起動する Lean（エラボレータ、証明検査器）が、利用者の Lean コードを処理する中で行う書き込み（Flowtract は制限しない。信頼できないコードのための隔離された環境の用意は、利用者または所属組織の責任である。REQ-30）。"],
    trust := ["OS のファイルシステムとパスの解釈（シンボリックリンク、デバイス名、大文字小文字）。", "実装が許可の定義に従うこと（未証明の証明義務）。"],
    theorems := [``Flowtract.Effects.writable_iff, ``Flowtract.Effects.write_writable] },
  { id := "REQ-20",
    title := "検証は、外部との通信も、実データへのアクセスも行わない",
    status := .partly,
    category := "安全性と運用",
    shape := .several,
    issues := ["「AI を呼ばない」「データベースに接続しない」は、「外部との通信はどの呼び出しでも許可されない」ことの一部として述べており、独立した命題ではない。", "命題が述べるのは「許可」（allowed）の内容である。実装が許可の範囲内でしか動かないことは、実装の証明義務（EFFECT_002。未証明）に依る。", "利用者の Lean コード（仕様、証明）を Lean が処理する中で起こる通信は、許可の規則の対象でない。Flowtract はそれを制限しない（REQ-30）。"],
    purpose := "検証の対象は、会社の SQL とスキーマであり、外部に出てはならない。検証ツールが AI や外部のサービスを呼ぶと、これらが利用者の知らないうちに送信されるおそれがある。また、形式検証に要るのは、形式仕様、コンパイル成果物、意味論の定義、証明成果物であり、実データは要らない。そこで、Flowtract は AI を呼ばず、外部と通信せず、データベースにも接続しない。",
    subject := "コマンドの各操作に許される作用のうち、外部との通信。",
    guarantees := [
      { title := "外部との通信は、どの呼び出しでも許可されない", about := "データベース、実行エンジン、AI のサービス、そのほかのどの宛先についても同じである。", statements := [``Flowtract.Effects.no_network] },
      { title := "許可された作用だけから成る実行には、外部との通信が含まれない", about := "作用が許可の範囲に収まる実装は、どんな入力に対しても、外部と通信しない。実行したすべての作用が許可されていること（実装の義務）が前提である。", statements := [``Flowtract.Effects.permitted_safe, ``Flowtract.Obligations.effects_bounded_safe] },
      { title := "製品の実装そのものは、実際に外部と通信しない", about := "実装の証明義務（EFFECT_002）に依る。Flowtract が起動する Lean が、利用者の Lean コードを処理する中で行う通信は、ここに含まれない（Flowtract は制限しない。REQ-30）。製品の実装の検査に委ねる。", statements := [] }],
    scope := ["Flowtract 自身が行う作用に限る。", "データベースへの接続、検査用の SQL の実行、データベースの資格情報を受け取るオプションは、操作とオプションの定義に無い（定義の形によるもので、命題ではない）。"],
    limits := ["出力先に書いた報告やカタログが、その後に外部へ共有されないこと。", "Flowtract を使う外部の AI や利用者が、渡された内容を外部へ送らないこと。", "明示された前提が、実際のデータで成り立つこと（外部の仕組みで確かめる。Flowtract はその結果を取得も管理もしない）。"],
    trust := ["利用者の Lean コードが外部と通信しないこと（信頼できるコードだけを処理するか、利用者が用意した隔離された環境で実行する）。", "実装が許可の定義に従うこと（未証明の証明義務）。"],
    theorems := [] },
  { id := "REQ-21",
    title := "フレームワーク・SQL 方言・実行エンジンの違いを、それぞれの読み取りと意味論に閉じ込め、対応していない組合せと食い違った組合せを推測で処理しない",
    status := .partly,
    category := "入力と対応範囲",
    shape := .several,
    issues := ["形式意味論は、GoogleSQL・BigQuery のものが 1 つあるだけである。SQL 方言・実行エンジンごとの意味論を、共通の仕組みから分ける構造は、形式仕様に無い。", "normalize_neutral は、定義（変換が、抽出の内容だけを引数に取ること）の言い換えであり、定義の内容を超えることは述べていない。", "verification_framework_independent は、定義（依存グラフの読み取り graphReader が、抽出の内容だけを使うこと）の言い換えであり、定義の内容を超えることは述べていない。", "アダプターがフレームワークの成果物から内容を忠実に取り出すことは、どの命題も述べていない。", "combination_checked、framework_mismatch_rejected、combination_exit は、組合せの検査（combinationOutcome）についての命題である。製品がこの検査を、処理の前に必ず行うことは、実装の側にある。"],
    purpose := "検証の仕組みの大部分は、フレームワーク（dbt・Dataform）、SQL 方言（GoogleSQL）、実行エンジン（BigQuery）のどれにも依らない。違いを成果物の読み取りと個別の意味論に閉じ込めておけば、共通の部分についての証明は、どの組合せにもそのまま当てはまる。一方、対応していない組合せや食い違った組合せを推測で処理すると、実際とは別の意味論のもとで証明することになる。",
    subject := "フレームワークごとの成果物の読み取り、SQL 方言と実行エンジンの指定、それらの組合せの検査。",
    guarantees := [
      { title := "共通の依存グラフへの変換は、フレームワークの種類を読まない", about := "抽出の内容（ノードとソース）が同じなら、フレームワークと、成果物を書いた CLI の名前・版が違っても、変換の結果は同じである。", statements := [``Flowtract.Adapter.normalize_neutral] },
      { title := "変換のあとの検証の結果は、フレームワークに依らない", about := "成果物の保管場所が 2 つあり、どの識別子についても抽出の内容が同じなら、どの要件検証も、結果は同じである。", statements := [``Flowtract.Adapter.verification_framework_independent] },
      { title := "要件検証の呼び出しは、フレームワーク・SQL 方言・実行エンジンの 3 つを、すべて明示している", about := "整っている呼び出しなら、組合せが必ず決まる。", statements := [``Flowtract.Cli.verify_names_combination] },
      { title := "対応している組合せは、既知のフレームワークと、形式意味論のある SQL 方言・実行エンジンの組だけである", about := "", statements := [``Flowtract.Cli.supported_combination] },
      { title := "対応していない組合せと、コンパイル済みの成果物・実行設定と食い違った組合せは、推測で処理しない", about := "処理に進むのは、明示された組合せが対応しており、読み取った成果物のフレームワークが明示されたものであり、実行設定の方言とエンジンが明示されたものと一致するときだけである。そうでなければ、対応範囲外（終了コード 4）か、入力が使えない（終了コード 3）として終わる。明示されたフレームワークと違うフレームワークの成果物は、入力が使えないとして終わる。", statements := [``Flowtract.Cli.combination_checked, ``Flowtract.Cli.framework_mismatch_rejected, ``Flowtract.Cli.combination_exit, ``Flowtract.Adapter.declared_framework_checked] },
      { title := "実行設定が対応していない SQL 方言または実行エンジンを示す実装の検証は、成立しない", about := "", statements := [``Flowtract.unsupported_environment_rejected] },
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
    purpose := "形式仕様でどれだけ証明しても、製品が形式仕様と違う動きをすれば、証明は製品について何も言わない。同じ計算を形式仕様とは別にもう一度実装すると、2 つが食い違う余地が生まれる。そこで、形式仕様の実行できる定義は、Lean の定義そのものを製品で実行し、食い違いうる第 2 の実装を作らない。Lean で実行しない部分（コマンドライン、入出力、プロセス制御、データの受け渡し、描画）は Rust が担い、そこに残る信頼境界を明示する。",
    subject := "製品が実行する計算のうち、結果の正しさに関わるもの（表示モデルの構築、SQL の変換、判定、報告の内容）と、それを囲む Rust の入出力層。",
    guarantees := [
      { title := "形式仕様の実行できる定義は、Lean の定義そのものを実行する", about := "同じ関数を別の言語でもう一度実装しない。Rust で実装するのは、Lean の定義が計算できないか、測定した性能が実用にならない場合だけで、その理由を記録する。製品の構成についての条件である。製品の実装の検査に委ねる。", statements := [] },
      { title := "定義を速くするための実装は、定義と等しいことが証明されている", about := "依存の探索（Reach.reach）は、証明で等しいと示した実装としてコンパイルされる。", statements := [``Flowtract.Reach.reach_eq_impl] },
      { title := "参照定義と一致する実装は、参照定義について証明した性質を受け継ぐ", about := "Rust で実装する場合の証明義務（Obligations.lean）について述べる。一致そのものは、実装ごとに証明する義務であり、証明されるまでは未了として報告する。", statements := [``Flowtract.Obligations.parse_refines, ``Flowtract.Obligations.exit_code_refines, ``Flowtract.Obligations.limits_refines, ``Flowtract.Obligations.effects_bounded_safe] },
      { title := "Lean のまま実行するときに残る信頼境界を明示する", about := "コンパイルされた Lean コードの実行、Lean の環境の読み取り、直列化、描画、外部入力の忠実性、Rust の入出力層（下の「外部信頼境界」）。境界の挙げ方に漏れが無いかは、人の判断に委ねる。", statements := [] }],
    scope := ["カタログの表示モデル（Catalog.ofTm、statementView、catalog、diff、display、Reach.reach、Review.canonicalOf、Table.agrees）は、Lean の定義のまま実行する。", "検証エンジンの関数を Lean のまま実行するかどうかは、エンジンの設計時に決める。"],
    limits := ["Lean のコンパイラと実行環境が、定義のとおりに計算すること。", "Rust の入出力層（コマンドライン、ファイルの読み書き、プロセス制御、HTML の組み立て）が正しいこと。", "外部から受け取る入力（コンパイル済み成果物、検査器の結果、Lean の環境）が、実際のものに忠実であること。", "Rust で実装した関数が形式仕様と一致すること（証明義務が証明されるまで）。"],
    trust := ["コンパイルされた Lean コードの実行（Lean のコンパイラと実行環境）。", "Lean の環境の読み取り（宣言・原文・依存の抽出）。", "Lean から Rust へのデータの受け渡し（直列化）。", "描画（HTML の組み立てと、ブラウザでの表示）。", "外部入力の忠実性（フレームワークの CLI が出す成果物、検査器の結果の取り込み）。", "Rust の入出力層。Rust で実装した部分を証明する場合は、Rust から Lean への翻訳（Charon・Aeneas）とビルド。"],
    theorems := [``Flowtract.Obligations.ids_unique] },
  { id := "REQ-23",
    title := "パイプラインの正常終了と、正常終了したときに出力が満たすべき条件を、別々の要件として定義できる",
    status := .complete,
    category := "証明と判定",
    shape := .several,
    issues := ["genGoal_inj は、証明目標の定義の形（義務の種類を項目に持つ組であること）から直ちに成り立つ命題である。別の種類の義務の証明を使えないことは、証明済みと判定された証拠の申告する目標が、生成された目標と一致すること（proved_goal_generated、substitution_error）によっている。", "partialCorrect_of_noSuccess は、区別が要る理由を示す 1 つの場合（一度も正常終了しない実行）についての命題である。「事後条件の証明は正常終了を示さない」「正常終了の証明を事後条件の証明として使えない」を一般的に述べる命題は、挙がっていない。", "SQL の実行時エラー（ゼロ除算、型の範囲外など）が「失敗」として扱われることは、SQL の意味論の側にあり、この要件の命題としては述べていない。", "中心になる定義のうち、Correct には説明文が無い（PartialCorrect と TotalSuccess にはある）。"],
    purpose := "「正常に終了したら結果はこうなっている」ことと、「必ず正常に終了する」ことは、別の事柄である。前者だけを証明したのに後者も成り立つと受け取ると、実行エラーで止まるパイプラインを見逃す。そこで、事後条件（正常終了したときの性質）と正常終了そのものを、別の種類の義務として扱う。",
    subject := "パイプラインの実行結果（正常終了・失敗・停止しない）についての 2 種類の性質と、それぞれの証明目標の種類。",
    guarantees := [
      { title := "事後条件の性質は、失敗について何も述べない", about := "どの入力でも一度も正常終了しない実行は、どんな事後条件についても、事後条件の性質（部分正当性）を満たす。したがって、正常終了が反証されても、事後条件が反証されたことにはならない。", statements := [``Flowtract.partialCorrect_of_noSuccess] },
      { title := "事後条件の義務と正常終了の義務は、別の証明目標になる", about := "証明目標は義務の種類を含む。2 つの証明目標が同じなら、義務の種類も同じである（同じ命題は、対象・実装の版・文・前提が同じであることもあわせて述べている。REQ-04）。証明済みと判定されるのは、証拠の申告する目標が、その命題から生成された目標と一致するときだけであり、一致しない証明はエラーと判定される（同じ命題は REQ-08 にも挙がっている）。したがって、事後条件の目標についての証明が正常終了の命題の証明済みの証拠になることは無く、その逆も無い。", statements := [``Flowtract.genGoal_inj, ``Flowtract.proved_goal_generated, ``Flowtract.substitution_error] }],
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
      { title := "命題が 1 つも無い仕様の要件検証は、成立しない", about := "形式化された条件が 1 つでもあれば対象になるので、一部だけを形式化した段階での利用は妨げない。要件の構造が正しいこと（下書きの構造検査。REQ-01）、条件が形式化されていること、形式化された条件が証明されていることは、別のことである。構造検査に通っても、検証する命題が無ければ、検証は成立しない。そのとき、報告の成り立たない条件に「命題が 1 つ以上ある」が挙がり、検証する形式命題が無いことが理由として明示される（終了コードは REQ-17: 証拠が無ければ 1、証拠が添えられていれば 3）。", statements := [``Flowtract.empty_rejected, ``Flowtract.failed_nonempty_iff, ``Flowtract.empty_spec_no_evidence, ``Flowtract.empty_spec_with_evidence] },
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
      { title := "明示された前提の矛盾、または明示された前提だけを使った証明が使った前提の矛盾が示されたら、前提の矛盾と判定する", about := "命題が一致し、証明検査と監査に通った証明について、明示された前提の集合に矛盾が示された場合と、明示された前提だけを使った証明で、使った前提の集合に矛盾が示された場合であり、前提の矛盾と判定するのはこの 2 つの場合に限る。結果は未証明になる。明示されていない前提を使った証明は、明示された前提が同時に成り立ちうると確認されているときには、使った前提の矛盾が示されていても、前提の矛盾とは判定せず、条件つき（未証明。理由は明示されていない前提の使用）と判定する。そのとき、仕様に無い前提についての証拠が、同じ命題の別の正しい証明を「証拠の食い違い」にすることはない（食い違いになる場合は REQ-12）。より一般に、仕様の命題に対応し、来歴が今回の実行のもので、対応するどの命題についても明示されていない前提を使う証明であり、判定が「前提の矛盾」でない証拠を依頼に足しても、終了の大分類、検証が成立するかどうか、仕様のどの命題についても技術的な異常の有無と示す結果（証明済み、未証明、反例あり）は、変わらない。その証拠に添えられた充足可能性の証人や、証明が使った集合の矛盾の証明が有効と判定されていても同じである（足した証拠に対応する命題の、未証明の理由の一覧は変わりうる）。判定が「前提の矛盾」である場合も含めて、明示されていない前提を使う証明と、それに添えられた証人・矛盾の証明は、検証の仕組みの技術的な異常（REQ-12、REQ-17）には数えない。明示された前提の矛盾も示されている証明は、明示されていない前提を使っていても、前提の矛盾と判定する（上の 1 つ目の場合）。その命題は未証明になる。", statements := [``Flowtract.contradiction_invalid, ``Flowtract.classify_invalidAssumptions_iff, ``Flowtract.unstated_contradiction_conditional, ``Flowtract.unstated_evidence_no_effect, ``Flowtract.unstated_evidence_no_anomaly] },
      { title := "前提の矛盾が示された証拠がある命題を含む依頼は、検証が成立しない", about := "同じ命題は、確認済みの反例がある場合もあわせて述べている（REQ-11）。明示された前提の矛盾だけが示された検証は、仕様の前提についての結果であり、処理エラーではない: 確認済みの反例が無く、同じ前提の集合についての有効な充足可能性の証人も無ければ、終了の大分類は「処理エラー」（5）にならず、入力が使え、処理が対応範囲内にあれば「成立しない」（1）である（オーナーの決定、2026-12-12。終了コードは REQ-17）。同じ前提の集合について、充足可能性の証人と矛盾の証明の両方が有効と判定された場合は（どの命題の証拠に添えられていても。数えるのは、明示された前提だけを使う証明に添えられたものである）、検査器の答えの矛盾であり、処理エラー（5）である。明示された前提の矛盾が示された証明が、確認済みの反例と並んだ場合は、証明が検査と監査を通り明示された前提だけを使っていれば、証拠の矛盾（5）である（REQ-12）。 明示された前提の矛盾が示された証明の判定が「前提の矛盾」であること（statedSat_contradictory_invalid）は、判定の定義の言い換えである。", statements := [``Flowtract.conflicting_evidence_rejected, ``Flowtract.assumption_contradiction_not_conflict, ``Flowtract.witness_contradiction_failure, ``Flowtract.statedSat_contradictory_invalid] },
      { title := "証明済みと判定されたなら、明示された前提を同時に満たす入力が存在する", about := "検査器（証明検査器、監査、充足可能性の証人の検査器）が健全であるという仮定のもとで述べる。同じ命題は、生成された証明目標が成り立つこともあわせて述べている（REQ-08）。", statements := [``Flowtract.proved_semantics] }],
    scope := ["証明の証拠 1 件ごとの判定と、それによる検証の成否に適用する。", "充足可能性は、前提をすべて満たす入力が少なくとも 1 つ存在することである（Satisfiable、satDenote）。"],
    limits := ["前提が業務上妥当であること。", "前提が実際のデータで成り立つこと（外部で確かめる。報告は REQ-16）。", "充足可能性の証人が示す入力が、現実にありそうな入力であること。存在を示すだけである。", "前提を満たす入力でパイプラインが正常終了しうること。前提が充足可能でも、その前提のもとで正常終了する実行が 1 つも無ければ、事後条件は中身なく成り立ち、証明済みになる。正常終了は、別の種類の義務として定義して証明する（REQ-23）。"],
    trust := ["充足可能性の証人と矛盾の証拠を検査する検査器が健全であること（CheckersSound）。", "証明検査器と監査が健全であること。"],
    theorems := [``Flowtract.vacuous_of_unsatisfiable] },
  { id := "REQ-26",
    title := "最終テーブルから到達できる上流のすべてを、形式化の進み具合に依らず、検証の対象に含める",
    status := .complete,
    category := "入力と対応範囲",
    shape := .several,
    issues := ["verify_version_sound の結論は 1 つの長い連言で、到達できるノードが閉包に含まれることと、閉包のノードが到達できることのほかに、実行設定やノードの種類についての内容も含む。", "クエリと依存グラフの照合は、「クエリが読むテーブルは、宣言された依存先である」という向きだけである。宣言された依存先のうち、解決済みのクエリが読まないものがあっても、そのノードは閉包に含まれる。", "外部ソースは「閉包に含めなくてよいノード」として現れるだけである。外部ソースの内容やスキーマについての条件は、仕様に前提として明示する（REQ-08）。", "同じプロジェクトの上流が、独立した要件体系を持つ最終テーブルであっても閉包から除かないことは、閉包がコンパイル成果物の依存だけから決まり、利用者が検証の境界を指定する入力が無いことによっている。これを直接述べる命題は無い。"],
    purpose := "最終テーブルの内容は、それが依存する上流のすべてで決まる。上流の一部を検証から外すと、外した部分の誤りが最終テーブルに現れても、証明済みになる。逆に、最終テーブルが依存していないノードを検証の対象に加えると、そのノードが失敗する入力では実行の全体が失敗することになり、事後条件が中身なく成り立ってしまう。そこで、検証の対象は、到達できる上流とちょうど一致させる（不足も余分も無い）。要件の形式化が一部だけの段階でも、検証の対象となるコードは依存閉包の全体である。",
    subject := "最終テーブルからの依存閉包と、検証の対象の範囲。",
    guarantees := [
      { title := "検証が成立したなら、依存閉包は、最終テーブルから到達できる上流とちょうど一致する（不足も余分も無い）", about := "最終テーブルから到達できるノードは、すべて依存閉包に含まれるか、外部ソースである。逆に、依存閉包のどのノードも、最終テーブルから依存をたどって到達できる。仕様にいくつの命題があっても同じである。あわせて、コンパイル済みのグラフと実行設定が読み取られていること、到達できる範囲に循環が無いこと、閉包が実装の識別に結びついた閉包と一致することを述べる。", statements := [``Flowtract.verify_version_sound, ``Flowtract.Dependency.checkClosure_reachable] },
      { title := "コンパイル成果物に情報が欠けていることを理由に、内部の依存を外部の入力に置き換えない", about := "宣言された依存が、ノードでもソースでもないときは、抽出した内容を受け付けない。検証が成立したなら、依存閉包のどのノードについても、テーブルを作るクエリが読むテーブルは、依存グラフでそのノードの依存先として宣言された名前であり、そのノード自身ではなく、宣言されたソースか、閉包の並びでより前にあるノードである。増分更新のノードの増分クエリが読むテーブルは、同じく宣言された依存先であるか、そのノード自身である（自分のテーブルの更新前の状態で、入力の一部であり、上流ではない）。依存グラフに現れないテーブルを読むクエリを持つ実装の検証は成立しない。", statements := [``Flowtract.Adapter.dangling_dependency_rejected, ``Flowtract.verify_reads_declared] }],
    scope := ["検証の対象の範囲に限る。対応していない処理の拒否は REQ-31 が扱う。", "同じパイプラインプロジェクトの上流は、公式のコンパイル成果物に基づいて、到達できるものをすべて含める。別のプロジェクトの上流は外部の入力テーブルとして扱い、それに求める性質は仕様に前提として明示する（REQ-08）。確かめられていない前提は、外部で確かめるものとして報告される（REQ-16）。", "上流の証明の登録、証明結果の継承、利用者による検証境界の設定は無い。", "増分更新のノードのテーブルの更新前の状態は、上流ではなく、入力の一部である（REQ-32）。それについて要るものは、仕様に前提として明示する。"],
    limits := ["コンパイル済みのグラフが、実際のプロジェクトの依存関係を正しく表していること。", "抽出が「ソース」として宣言したものが、実際に別のプロジェクトから与えられる入力であること。命題が述べるのは、クエリが読むテーブルが、宣言されたソースか閉包のノードであることまでで、ソースとして宣言されたものは、宣言のとおり外部の入力として扱う。", "解決済みのクエリが、コンパイル済み SQL を正しく表していること（SQL の解決は信頼境界である）。", "外部ソースの中身が、前提としたとおりであること（前提として明示し、外部で確かめる）。"],
    trust := ["フレームワークの公式 CLI が出力するコンパイル済み成果物と、その読み取り。", "識別子（ダイジェスト）が内容を一意に表すこと。"],
    theorems := [] },
  { id := "REQ-28",
    title := "検証は、有限の時間と計算資源の上限のもとで動き、上限を超えたら、証明済みとせず、入力と既存の成果物を壊さずに、理由を報告して終わる",
    status := .partly,
    category := "安全性と運用",
    shape := .several,
    issues := ["上限の対象は時間とメモリの 2 つである。それ以外の計算資源（ディスク、プロセス数など）の上限は、定義に無い。", "中断の結果は、上限の種類（時間かメモリか）を持つ。それが利用者への報告に現れることを述べる命題は無い。"],
    purpose := "証明の検査は、いつ終わるか分からず、計算資源を使い尽くすことがある。業務の環境で安全に使うには、上限のもとで動き、上限を超えたら安全に終わらなければならない。そのとき、中断を「証明できた」や「要件が誤っている」と読み替えると、結果が誤る。",
    subject := "検証の時間と計算資源の上限、その指定、上限を超えたときの終わり方。",
    guarantees := [
      { title := "どの呼び出しにも、有限で正の、時間の上限とメモリの上限が適用される", about := "「無制限」になることはない。", statements := [``Flowtract.Cli.limits_positive] },
      { title := "上限を指定しなければ既定の上限が適用され、コマンドラインのオプションで指定すれば、その値が適用される", about := "受け付けた呼び出しで指定された上限は、正の数として読め、その値がそのまま適用される。受け付けるのは整った呼び出しだけなので、数として読めない値や 0 を指定した入力は、受け付けられない（呼び出し方の誤りになる）。上限は、呼び出しのオプションと既定の値だけから決まり、専用の設定ファイルを読む入力は無い（定義の形による）。", statements := [``Flowtract.Cli.limits_default, ``Flowtract.Cli.limits_given, ``Flowtract.Cli.parse_ok_iff] },
      { title := "プログラムを起動する操作は、どれも時間とメモリの上限のオプションを受け付ける", about := "証明の検査や Lean の解釈を行う操作に、上限を指定できないものは無い。", statements := [``Flowtract.Effects.limits_cover_programs] },
      { title := "中断の結果は、成功にも、要件の不成立にもならず、時間切れを申告した証拠は、証明済みにも反例にもならない", about := "資源の上限による中断という結果（Outcome の「中断」）は、処理エラーの終了コード（5）で終わり、報告を伴わない。終了コード 5 は、成立（0）とも、未証明または反例あり（1）とも違う。これとは別に、証拠を作った側が、自分の探索の時間切れや打ち切りを申告した証拠では、その命題の結果は未証明であり、反例ありではない。Flowtract の実行が実際に上限を超えたときに、結果が「中断」になることは、下の別の条件が扱う。", statements := [``Flowtract.Cli.exit_classes, ``Flowtract.ExitClass.code_inj, ``Flowtract.failure_not_decisive] },
      { title := "途中で止まった実行が行ったことは、すべて許可の範囲内である", about := "最後まで実行したときの作用の列が許可されたものなら、その前半のどの部分も許可されたものである。したがって、中断された実行も、入力には書き込まず、明示のオプションなしに既存のファイルを置き換えない（REQ-19）。", statements := [``Flowtract.Effects.permitted_prefix] },
      { title := "上限は、Lean の内部の制限だけに依らず、外部プロセスや OS の仕組みで実際に課される", about := "資源の制限と安全な停止が実際に働くこと、上限を超えた実行が必ず「中断」の結果（終了コード 5）で終わり、証明の検査の失敗（未証明）として扱われないことは、製品の実装のときに確かめる。製品の実装の検査に委ねる。", statements := [] },
      { title := "中断された検証は、どの上限で中断されたかとともに報告される", about := "中断の結果は、上限の種類（時間かメモリか）を持つ（定義の形による）。報告に現れることを述べる命題は無い。形式命題は未作成。", statements := [] },
      { title := "中断によって、書きかけの出力や既存の成果物が、壊れた状態で残らない", about := "安全な停止と、出力の書き込みのしかたに依る。製品の実装の検査に委ねる。", statements := [] }],
    scope := ["上限の指定と適用、中断したときの結果と終了コード、許可される作用に限る。", "既定の上限は、時間 3600 秒、メモリ 8192 メガバイトである。暫定の値で、実際のパイプラインで計測したあとに調整する。コマンドラインのオプションで変更できる。"],
    limits := ["上限の既定値が適切であること。", "未証明になった命題が、上限を延ばせば証明できること、あるいはできないこと。"],
    trust := ["OS とプロセスの制御（上限の強制、外部プログラムの停止）。", "時間切れと技術的な失敗を、正しく区別して結果にすること（製品の入出力層）。"],
    theorems := [``Flowtract.Obligations.limits_refines, ``Flowtract.Cli.exit_five_iff] },
  { id := "REQ-30",
    title := "Flowtract 自身は、操作ごとに決まったプログラムだけを起動し、指定された場所だけを読み書きし、受け取った SQL を実行せず、外部から来た文字列を、カタログのページでマークアップやスクリプトとして働かない形でだけ扱う",
    status := .partly,
    category := "安全性と運用",
    shape := .several,
    issues := ["ここにある命題は、許可の規則（allowed）が何を許すかを述べる。製品の実装が、許可された作用だけを行うことは、実装の証明義務の側にある。", "カタログのページでの非信頼の文字列の扱い（埋め込みの形、表示のしかた、ポリシー）を述べる命題は無い。形式仕様は、ページの組み立てのモデルを持たない。", "spawn_bound は、定義（許可の規則 allowed の、プログラムの起動の場合）の言い換えであり、定義の内容を超えることは述べていない。", "受け取った SQL を実行しないことは、SQL を実行する作用が定義に無いことによっており、命題ではない。"],
    purpose := "検証に使う SQL、Lean のコード、証拠、そこから作る HTML は、外部の AI や第三者が作ったものでありうる。Flowtract 自身が、それらに言われるままに読み書きしたり、SQL を実行したり、文字列をそのまま HTML に埋め込んだりすれば、利用者のファイルが書き換えられたり、カタログに仕込まれたスクリプトが閲覧者のブラウザで動いたりする。そこで、Flowtract 自身が行うことを、決まったプログラムの起動、指定された場所の読み書き、無害な形での埋め込みに限る。一方、仕様と証明は Lean のコードであり、Lean がそれを処理するときに、そのコードは動く。Flowtract はその副作用を制限するとは主張せず、OS の隔離の仕組みを動作の条件にもしない。信頼できないコードを扱うための隔離された環境を用意するのは、利用者または所属組織の責任である。隔離の有無は、証明の論理的な健全性とは別の事柄であり、証明の検査と監査（REQ-08、REQ-13）は、どの環境でも弱めない。",
    subject := "コマンドの 1 回の呼び出しで Flowtract 自身に許される作用（プログラムの起動、ファイルの読み書き）と、カタログのページでの非信頼の文字列の扱い。",
    guarantees := [
      { title := "起動が許されるのは、その操作に決められたプログラムだけである", about := "Lean の解釈プログラム、証明検査プログラム、カタログの表示モデルの生成プログラムが該当する。許可は、その操作のプログラムの一覧に入っていることと同じである。受け取った入力が、起動するプログラムを選ぶことはない。", statements := [``Flowtract.Effects.spawn_bound] },
      { title := "書き込みが許されるのは、呼び出しが指定した出力ディレクトリの中の、単純な名前のファイルだけである", about := "単純な名前は、パスの区切り文字（スラッシュと逆スラッシュ）とコロンを含まない。", statements := [``Flowtract.Effects.write_confined, ``Flowtract.Effects.safeName_no_separator] },
      { title := "読み取りが許されるのは、その操作が読むものとして呼び出しが指定したディレクトリだけである", about := "", statements := [``Flowtract.Effects.read_confined] },
      { title := "カタログのページは、外部から来た文字列を、マークアップやスクリプトとして解釈される位置に置かない", about := "製品は、カタログのデータ（非信頼の文字列を含む）を、gzip で圧縮して Base64 にし、実行されない種類の script 要素の中に置く。表示するときは、ページにある 1 つのスクリプトが、データを展開し、テキストノードとして、または DOM の API で設定する属性の値として文書に入れる（属性の値がページ内のリンクの断片になるときは、URL 用に符号化する）。マークアップやスクリプトとして解釈される形での代入はしない。データの部分の名前は、決まった文字だけからなるものに限って、属性の値に置く。ページは、コンテンツセキュリティポリシーで、そのスクリプトとスタイル以外のものの読み込みと実行、外部との通信を禁じる。スクリプトの本文にある外部のアドレスの形の文字列は、MathML の名前空間の名前 1 つだけで、これは要素を作るときの識別子であり、読み込まれない。現在の検査（scripts/check_catalog.py）が確かめるのは、次のことである: ポリシーの内容。データの部分以外の script 要素が、決まったスクリプト 1 つだけであること。決まったスタイルの要素があること（ほかの style 要素が無いことは数えていない。ポリシーは、決まったスタイル以外を適用させない）。読み込み先を指す属性（src、href、action、srcdoc）が、組み立てたページに無いこと。データの部分が Base64 の文字だけで、展開するとカタログのデータと一致すること。スクリプトとスタイルの本文に、マークアップの代入、コードの評価、通信、外部のアドレスに当たる語が無いこと（MathML の名前空間の名前 1 件を除く）。この検査は、生成したページと本文の語の検索によるもので、証明ではない。製品の実装の検査に委ねる。", statements := [] },
      { title := "利用者の Lean コードを処理する操作があること、その副作用を制限しないこと、隔離された環境の用意が利用者の責任であることを、コマンドラインの自己記述と利用案内に明示する", about := "自己記述の注記（Cli.usageNotes）に書いてある。注記の文がこのことを取り違えなく伝えているかどうかは、命題ではない。人の判断に委ねる。", statements := [] }],
    scope := ["Flowtract 自身に許される作用の規則と、カタログのページでの非信頼の文字列の扱いに限る。", "利用者の Lean コード（仕様、証明）を Lean が処理する中で起こる副作用は、対象でない。OS の隔離の仕組み（サンドボックス、コンテナ、仮想マシン）は、動作の条件にしない。", "ファイルの変更は REQ-19、外部との通信と実データへのアクセスは REQ-20、資源の上限は REQ-28 が扱う。"],
    limits := ["利用者の Lean コードが、ファイル・ネットワーク・プロセスに対して何もしないこと（Flowtract は制限しない）。", "製品の実装が、許可の規則のとおりに動くこと。", "非信頼の入力の内容が正しいこと。内容の正しさは、証明検査と各種の検査が別に確かめる。", "カタログのページが、どんな入力に対しても、非信頼の文字列をマークアップやスクリプトとして働かせないこと（確かめているのは、生成したページと本文の語の検索によってであり、証明ではない）。"],
    trust := ["利用者が、信頼できる Lean コードだけを処理するか、自分で用意した隔離された環境で実行すること。", "OS のファイルシステムの権限。", "カタログのページの組み立て（Rust）と、ページの中のスクリプト。", "ブラウザが、HTML とコンテンツセキュリティポリシーを、仕様のとおりに解釈すること。", "コンパイルされた Lean のコードの実行。"],
    theorems := [``Flowtract.Assist.destination_safe] },
  { id := "REQ-31",
    title := "SQL とパイプラインを検証できるかどうかを、関数・引数の型・句・ノードの種類・実行設定で判定し、対応していないものは場所と理由を示して拒否する",
    status := .complete,
    category := "入力と対応範囲",
    shape := .several,
    issues := ["型が合わない依存閉包について報告されるのは、依存の順で最初に型付けに失敗するノードだけである。それより後のノードは型付けを行っておらず、型が合うとも合わないとも述べない。作成のクエリに型が付かない理由の内訳（読むテーブルがカタログに無い、WHERE の条件が BOOL でない、SELECT の式に型が付かない）は、区別して報告しない。", "型が合わない依存閉包の終了の大分類は「対応範囲外」（終了コード 4）のままである。増分クエリの列の不一致やキーが列でないことを「入力が使えない」（3）とするかは決まっていない（docs/requirement-restructuring.md 7 章）。", "ノードの種別が対応していないこと（operation、その他の種別）は、検証が成立しないことと終了の大分類は述べているが、報告のノードの行に種別を示す項目は無い。意味を定めていない宣言された機能は、ノードの行に並ぶ。", "「すべての入力に対し、成功か、明示的な非対応・エラーを返す」ことを 1 つの命題として述べたものは無い。クエリの変換とノードの分類について、それぞれ述べている。", "検証の成立についての命題は、「検証の実装が成立の条件を満たすなら」（VerifySound）という形である。", "具体例についての定理（Examples）が、補助定理に混ざっている。", "増分更新の宣言の不整合（増分クエリが自分のテーブルを読むのに依存グラフにその参照が無い、キーの無い「キーによる更新と追加」、種別が増分更新でないノードの増分クエリ、増分クエリの無い増分更新のノード）は、対応範囲外（終了コード 4）ではなく、入力が使えない（3）として拒否される。定義と依存の照合（readsDeclared）と依存閉包の検査が実装の識別の条件に入っているという定義の形によるもので、終了の分類そのものを述べる命題は無い（例: Examples.Incremental.inconsistent_declaration_unusable）。「キーによる更新と追加」のキーがテーブルの列でない場合は、「型が合わない」として対応範囲外（4）になる。"],
    purpose := "SQL が検証できるかどうかは、構文だけでは決まらない。同じ関数でも、引数の型の組合せによって意味が形式化されていないことがあり、ORDER BY や LIMIT のように順序に依存する句があると結果が 1 つに決まらない。対応していないものを、近い意味で置き換えて証明すると、誤った証明済みになる。そこで、対応しているかどうかを、関数・引数の型・句・ノードの種類・実行設定で判定し、対応していないものは、場所と理由を示して拒否する。事前に製品の対象外とはせず、未対応であることを明示する。",
    subject := "依存閉包の各ノードの SQL と更新方式が対応範囲にあるかどうかの判定、その報告、および要件が宣言する列と対象テーブルのスキーマの一致。",
    guarantees := [
      { title := "クエリを変換できるのは、順序に依存する句が無く、すべての関数呼び出しに使用可能な定義がある場合、ちょうどその場合である", about := "関数呼び出しは、関数、SAFE. の有無、解決されたシグネチャの組で判定する。どのクエリも、変換できるか、この 2 つの条件のどちらかを満たさないかのどちらかである。", statements := [``Flowtract.Sql.lowerQ_isSome_iff] },
      { title := "依存閉包が対応範囲に無い依頼は、どんな証拠があっても、検証が成立しない", about := "閉包のどこかのノードのどれかのクエリ（テーブルを作るクエリ、または増分クエリ）に、順序に依存するクエリ、または使用可能な定義の無い関数呼び出しがある場合を含む。", statements := [``Flowtract.unsupported_closure_rejected, ``Flowtract.order_dependent_rejected, ``Flowtract.unsupported_call_rejected] },
      { title := "更新方式に意味が定められていない増分更新のノードが依存閉包に 1 つでもあれば、どんな証拠があっても、検証は成立しない", about := "意味を定めている更新方式は「追加」と「キーによる更新と追加」だけである（REQ-32）。それ以外（パーティションの置換、microbatch、delete+insert、述語つきや更新列を限定した MERGE、スキーマ変更の扱いなど）は、成果物に書かれた方式の名前を持つ「その他」として扱い、依存閉包の状態は「更新方式が対応範囲外」になる。近い方式に読み替えて受け付けることはしない。", statements := [``Flowtract.unsupported_update_rejected, ``Flowtract.closureStatus_unsupportedUpdate] },
      { title := "実行設定または依存閉包が対応範囲に無いとき、証拠への判定は「対応範囲外」である", about := "実装の識別が使えるときについて述べる。証明済みにも、不明（証明が見つからなかった）にもしない。命題の結果は未証明で、理由は対応範囲外になる（REQ-12）。", statements := [``Flowtract.requirementVerdict_unsupported] },
      { title := "ノードを対応済みと報告するのは、その定義を解決でき、更新方式に意味が定められており、どのクエリも変換できる場合、ちょうどその場合である。対応範囲に無い閉包では、原因のノードが理由つきで報告される", about := "理由は、定義を解決できない、更新方式に意味が定められていない（成果物に書かれた方式の名前つき）、順序に依存する、使用可能な定義の無い呼び出しがある（その呼び出しの一覧つき）のいずれかである。", statements := [``Flowtract.nodeSupport_supported_iff, ``Flowtract.closure_supported_nodes, ``Flowtract.closure_unsupported_located, ``Flowtract.mem_unsupportedCalls, ``Flowtract.nodeSupport_unsupportedUpdate_iff] },
      { title := "要件が宣言する列の数と型が、対象テーブルのスキーマと違えば、検証は成立しない", about := "成立したなら、仕様のすべての命題が、対象テーブルの列をちょうどそのとおりに宣言している。", statements := [``Flowtract.column_type_mismatch_rejected, ``Flowtract.verify_columns_typed] },
      { title := "依存閉包に、table・view・incremental 以外の種類のノードが 1 つでもあれば、検証は成立しない", about := "operation のノード、アダプターが知らない種類（「その他」。成果物に書かれた種別の名前を持つ）のノード、およびグラフに見つからないノードが該当する。「その他」の種類は、種別の名前が何であっても、対応している種類にならない。", statements := [``Flowtract.unsupported_kind_rejected, ``Flowtract.other_kind_unsupported] },
      { title := "書き込みが不可分でない設定、または、実行中のツールのものと違う意味論のダイジェストを持つ実装の識別では、検証は成立しない", about := "意味論のダイジェストは証明目標の一部であり、ツールが持たない意味論のもとでの証明目標を、そのツールが検査して成立とすることはない（REQ-04）。終了の大分類は対応範囲外である。対応していない SQL 方言と実行エンジンの拒否は REQ-21 が扱う。", statements := [``Flowtract.unsupported_config_rejected] },
      { title := "成果物が、依存閉包のノードについて、形式的な意味を定めていない機能を宣言していれば、検証は成立せず、そのノードと機能が報告される", about := "意味を定めていない機能（パーティションの置換、MERGE の追加の述語、更新列の限定、無視以外のスキーマ変更の扱い、クエリの前後に実行する文など）の宣言は、抽出結果から依存グラフへそのまま運ばれる（REQ-06）。そのような宣言を持つノードは、種別が何であっても、対応しているノードにならない。成果物の置き場から読み取った抽出結果が、閉包のノードについてそのような宣言を持つなら、仕様と証拠が何であっても、検証は成立しない。報告のそのノードの行には、宣言された機能の名前と内容が並ぶ。宣言を読み飛ばして受け付けることも、近い機能に読み替えて受け付けることもない。アダプターが宣言を実際に挙げることは、アダプターの忠実さ（REQ-06 の信頼境界）である。 宣言を持つノードが対応しているノードにならないこと（declared_unsupported_kind）は、ノードの対応の判定の定義の言い換えである。保証の中身は、検証が成立しないことと、ノードと機能が報告に現れることの 2 つの命題にある。", statements := [``Flowtract.declared_unsupported_kind, ``Flowtract.Adapter.declared_unsupported_rejected, ``Flowtract.declared_unsupported_located] },
      { title := "前提を書いても、対応していない SQL の機能は検証できるようにならない", about := "検証が成立するかどうかの対応範囲の条件は、依存閉包のノードの種類・更新方式と SQL だけで決まり、仕様に明示した前提に依らない。対応範囲に無い閉包は、仕様と証拠が何であっても成立しない。外部の関数の呼び出しなどを形式モデルに変換できるかどうかは、SQL の意味論の対応範囲の問題であり、前提の扱い（REQ-08）とは別である。意味の定まっていない処理を、前提で置き換えて受け付ける入口は無い。", statements := [``Flowtract.unsupported_kind_rejected, ``Flowtract.unsupported_closure_rejected] },
      { title := "型が合わないために対応範囲に無い閉包でも、原因のノードが報告される", about := "依存閉包の状態が「型が合わない」であるのは、依存の順で最初に型付けに失敗するノードがあるとき、ちょうどそのときである。そのとき、報告のノードの行に、そのノードの名前の行があって理由を持ち、理由を持つ行はその名前の行だけである。解決したノードの並びは「前のノード・原因のノード・後のノード」に分けられ、前のノードは、コンパイル成果物のカタログから始めてすべて型が付き、原因のノードは、前のノードの出力の列を加えたカタログのもとで、その理由で型が付かない。理由は 3 つで、作成のクエリに型が付かない、増分クエリの出力の列が作成のクエリの出力の列と違う（増分クエリに型が付かない場合を含む）、「キーによる更新と追加」のキーが列の位置でない（そのキーつき。増分クエリの列は合っている）である。原因を探す走査は、型の検査（typeDag）と同じ順・同じカタログの更新で行い、型の検査が失敗することと、原因のノードが見つかることは同値である。原因のノードより後のノードについては何も述べない。", statements := [``Flowtract.closure_illTyped_located, ``Flowtract.Pipeline.typeDag_none_iff_culprit, ``Flowtract.Pipeline.typeCulprit_spec, ``Flowtract.Pipeline.typeNode_ok_iff, ``Flowtract.Pipeline.incrementalFault_spec] }],
    scope := ["形式化済みの構文と、関数レジストリに登録された関数・シグネチャに限る。", "順序に依存するクエリ（ORDER BY・LIMIT）と、更新方式が「追加」「キーによる更新と追加」のどちらでもない増分更新は、未対応として拒否する。製品全体の対象外という意味ではない。", "対応範囲外で終わった実行の終了コード（4）は REQ-17 が扱う。"],
    limits := ["関数レジストリの定義が、GoogleSQL の実際の仕様を正しく記述していること。", "アダプターが、知らない種類のノード（dbt の seed・snapshot、Dataform の assertion など）や、前後処理を持つノードを、table・view に当てはめずに渡すこと。種類の判定は、アダプターが渡した種別に対して行う。", "対応範囲に無いと判定されたものが、将来も対応できないこと。", "対応範囲にあるクエリについての要件が証明できること。"],
    trust := ["コンパイル済み SQL の構文解析と名前解決（Checkers の resolve）。", "テーブルのスキーマの取得（Checkers の catalog）。"],
    theorems := [``Flowtract.Sql.lowerQ_sound, ``Flowtract.Sql.lowerE_supported, ``Flowtract.Sql.Examples.unknown_function_rejected, ``Flowtract.Sql.Examples.uncovered_signature_rejected, ``Flowtract.Sql.Expr.supported_iff, ``Flowtract.Sql.lowerE_of_supported, ``Flowtract.nodeSupport_unresolved_iff, ``Flowtract.closureStatus_supported_iff, ``Flowtract.verify_closure_supported, ``Flowtract.requirementVerdict_checked, ``Flowtract.requirementVerdict_decisive, ``Flowtract.propositionPrecheck_none_iff, ``Flowtract.unlowerable_node_rejected, ``Flowtract.reqTypeOk_iff, ``Flowtract.Sql.only?_eq_some, ``Flowtract.Sql.only?_perm, ``Flowtract.Sql.FnSpec.resolve_unique, ``Flowtract.Sql.FnSpec.resolve_conflict, ``Flowtract.Sql.FnSpec.resolve_perm, ``Flowtract.Sql.Registry.find_perm, ``Flowtract.Sql.Registry.entry_perm, ``Flowtract.Sql.Registry.entry_reorder_sigs, ``Flowtract.Sql.Registry.apply_perm, ``Flowtract.Sql.Registry.apply_reorder_sigs, ``Flowtract.Sql.Examples.conflicting_signatures_rejected, ``Flowtract.Examples.Incremental.unsupported_method_rejected, ``Flowtract.Examples.Incremental.inconsistent_declaration_unusable, ``Flowtract.Examples.Incremental.merge_key_out_of_range] },
  { id := "REQ-32",
    title := "パイプラインの実行を、更新前のテーブルの状態を入力に含む状態の遷移として、結果が 1 つに決まらない処理も含めて表す",
    status := .partly,
    category := "SQL の意味論",
    shape := .several,
    issues := ["「許される結果の関係として表す」ことは、意味論の定義の形（Semantics、dagSem）であり、命題ではない。", "増分更新の形式モデルは形式仕様の中にあるだけである。実際の Dataform・dbt の成果物から、更新方式、キー、2 つのクエリ、全件更新の指定を読み取る処理と、製品の機能は、検証エンジンとともに作るもので、まだ無い。この形式モデルを実際の成果物や BigQuery の実行と突き合わせたことは無い。", "キーに NULL を含む行が何とも一致しないこと（MERGE の一致条件が NULL になった行を不一致として扱うこと）と、INSERT が重複を調べずに行を足すことは、公式の資料の逐語的な記述としては確かめられていない（JOIN の条件などからの類推である）。CREATE OR REPLACE TABLE … AS が不可分であることも同じである。形式モデルはそのように定めており、実際の挙動との一致は信頼境界である。", "更新前のテーブルの列が、テーブルを作るクエリの列と違う場合（スキーマの変更）は表していない。型の検査は、増分クエリの列の型の並びが、テーブルを作るクエリの列の型の並びと同じであることまでを見る（列の名前は見ない）。証明目標はすべての入力データベースについて述べるので、列の違う更新前の状態も入力に含まれるが、そのときの実際の実行（エラーになる、列が足される、など）を形式モデルは表さない。", "報告は、受理された証明が使う前提を、対象テーブルの初期状態、更新前の状態、ほかの入力に分けて示す（REQ-16）。区分は前提の宣言（対象テーブルを存在しないと宣言したか、内容を読むと宣言したか）から決まり、前提の中身は読まない。初期状態についての証明が保存の証明の前提を成り立たせるという関係（invariant_after_runs）を、報告は表さない: 2 つの証明が同じ性質についてのものであること、両方がそろっていることは、判定しない。全件更新での作成の実行は、更新前の状態に依らないので、初期状態の前提が無くても、どの更新前の状態にも及ぶ証明として報告されうる。", "形式モデルは、増分クエリの結果の列を、位置で対象テーブルの列に当てる（「追加」は行をそのまま足し、キーは列の位置である）。Dataform・dbt が生成する INSERT・MERGE は、列名で当てる。作成のクエリと増分クエリで、同じ型の列の順序が違うと、型の検査は通り、形式モデルと実際の実行が食い違う。アダプターが、増分クエリの出力を対象テーブルの列の並びに合わせて渡すことが前提であり（REQ-06）、信頼境界である。", "報告は、対応済みの増分更新のノードについて、更新方式と全件更新の指定を示さない（REQ-16）。全件更新が指定されたノードでは、増分クエリと更新方式は意味に現れず、その検証は全件更新での実行についてだけのものである。全件更新は実行時の指定でもあるので、どちらの実行を検証したかが報告の読み手に見えない。報告に出すかどうかは、検証エンジンの段階で決める事項である。", "検証の水準の例（Examples.Incremental の world）が受理する命題の事後条件は、自明（常に真）である。自明でない事後条件（キーの一意性の維持）は、ノードの意味とパイプライン全体の意味についての一般的な定理として挙げているが、増分クエリの結果にキーの一致する 2 行が無いことは仮定として置いており、SQL の意味論から導いてはいない。実際の SQL の意味論のもとで、自明でない命題を証明目標（Goal.denote）として証明し、検査器の例で受理する増分更新の例は無い。", "対象のノードが見る自分のテーブルが入力のデータベースのものであることは述べているが（dagSem_target_prestate、verify_target_prestate）、そのときのほかのテーブル（上流のノードの結果）が入力とどう違うかを、対象の要件の文と結びつける命題は無い。要件の文の中の上流のテーブルは、入力のデータベースのもの（上流のテーブルの更新前の状態）である。", "実行の列（Runs）は 1 つの対象テーブルの状態だけを次の実行に引き継ぐ。上流の増分更新のノードの状態が実行をまたいで引き継がれることは表さず、毎回の入力は、明示された条件を満たす任意の入力として扱う（成り立つ範囲を狭めない向きの近似である）。", "exactDag_run と exactDag_det は節の暗黙の変数（env と、関数レジストリが整合しているという仮定）に依っており、文だけでは前提が読み取りにくい。この 2 つは全件置換のノードだけのパイプラインについての命題で、増分更新について、必ず成功することや結果が 1 つに決まることを述べる命題は無い。", "FnSem.deterministic_unique には説明文が無い。", "FnSem.deterministic_unique は、「決定的」という分類の定義の形（意味が実行文脈を引数に取らない関数であること）から直ちに成り立つ命題である。"],
    purpose := "パイプラインの実行は、テーブルの状態を別の状態に変える。全件置換では結果は入力だけで決まるが、増分更新では更新前のテーブルの状態にも依存する。増分更新のために別の検証方式は設けず、更新前の状態を入力の一部とする形式モデルとして扱う。Flowtract が受け持つのは、増分更新を行うコードの意味を正確に形式化し、利用者の定めた要件を満たすことを検証することである。また、SQL には、評価の順序などによって結果が 1 つに決まらない処理がある。これらを正しく表せない意味論の上で証明しても、実際の実行については何も言えない。",
    subject := "パイプライン（DAG）の実行の形式意味論。全件置換のノードの実行、増分更新のノードの実行（更新前の状態、テーブルを作るクエリと増分クエリ、宣言された更新方式）、実行をまたぐ性質に要る証明、結果が 1 つに決まらない処理の表し方。",
    guarantees := [
      { title := "結果が厳密に決まる範囲のパイプラインは、適合する入力に対して必ず正常終了し、行の順序を除いて結果が 1 つに決まる", about := "全件置換（table・view）のノードだけからなるパイプラインについての、形式意味論の性質である。関数レジストリが整合していることが前提である。決定的と分類された関数は、実行文脈に依らず結果が 1 つである。", statements := [``Flowtract.Pipeline.exactDag_run, ``Flowtract.Pipeline.exactDag_det, ``Flowtract.Sql.exact_deterministic, ``Flowtract.Sql.FnSem.deterministic_unique] },
      { title := "結果が 1 つに決まらない処理を、許される結果の関係として表す", about := "意味論の定義の形によっている。補助定理 conn_absorbs_error は、AND・OR の片方の項が結果を決め、もう片方が失敗する場合に、決まった値とエラーの両方が許される結果であることの例である。一般的な命題は無い。形式命題は未作成。", statements := [] },
      { title := "増分更新のノードの実行後のテーブルは、テーブルがまだ無いか全件更新が指定されていれば、テーブルを作るクエリの結果であり、そうでなければ、増分クエリの結果を宣言された更新方式で更新前の状態に適用したものである", about := "更新前の状態は入力のデータベースの一部で、通常の入力テーブルとも、実行後の状態とも別のものである。「テーブルがまだ無い」と「テーブルがあって 0 行」は別の状態として区別する。どちらの実行になるかは、与えられた更新前の状態と、宣言された全件更新の指定だけで決まる。テーブルを作るクエリは、自分のテーブルを存在しないものとした入力で評価され、その結果は、自分のテーブルの更新前の状態に依らない（上流の増分更新のノードのテーブルの状態には依りうる）。増分クエリは、更新前の状態を含む入力で評価される。パイプライン全体の実行でも、ノードの名前が重複しなければ、対象のノードが見る自分のテーブルは、入力のデータベースのもの（更新前の状態）のままであり、パイプラインの結果である対象テーブルは、そのノードの実行の結果である。検証が成立したときは、ノードの名前は重複せず、対象テーブルのノードが閉包にあるので、要件の文が入力のデータベースの対象テーブルとして述べる更新前の状態は、対象のノードの意味が使う更新前の状態と同じものである。専用の検証方式は無く、要件は、ほかのノードと同じく、入力（更新前の状態を含む）と結果（実行後の最終状態）についての命題として書き、同じ証明目標と同じ検査で確かめる。全件更新をいつ行うかは Flowtract が決めることではなく、宣言された実行設定として入力に含まれる。", statements := [``Flowtract.Pipeline.nodeSem_creation, ``Flowtract.Pipeline.nodeSem_incremental, ``Flowtract.Pipeline.fullRefresh_ignores_prestate, ``Flowtract.Pipeline.runDag_frame, ``Flowtract.Pipeline.runDag_node_prestate, ``Flowtract.Pipeline.dagSem_target_prestate, ``Flowtract.verify_target_prestate] },
      { title := "更新方式「追加」の適用は、増分クエリが成功したなら必ず成功し、最終状態は、更新前の行と増分クエリの結果の行を合わせたものである", about := "ここで言う成功は、増分クエリの結果を更新前の状態に適用する段階のものである。増分クエリそのものが失敗すれば、ノードの実行は失敗する（ノードの実行が必ず成功するとは述べない）。多重集合としての和であり（順序を除く）、重複は調べない。更新前の行はすべて最終状態に残る。dbt（BigQuery）では unique_key の無い merge、Dataform では uniqueKey の無い増分テーブルに当たるものとして定めている。", statements := [``Flowtract.Pipeline.updated_append_iff, ``Flowtract.Pipeline.append_keeps_prestate_rows] },
      { title := "更新方式「キーによる更新と追加」は、既にある 1 行に増分クエリの結果の 2 行以上が一致すれば失敗し、そうでなければ成功して、一致した行を結果の行で置き換え、一致しない結果の行を追加し、一致しない既にある行を残す", about := "一致は、キーの列すべてで、両方の値が NULL でなく等しいことである。既にある 1 行に結果の 2 行以上が一致するときは、失敗だけが許される（実行時エラー）。そうでないときは成功し、最終状態は mergeRows の行である（順序を除く）。キーの列のどれかで NULL でない値を持たない結果の行は、どの行とも一致しない。どの既にある行とも一致しない結果の行は、最終状態に含まれる（同じキーの結果の行が複数あっても、既にある行と一致しなければすべて追加されるので、キーが重複しないことを MERGE だけからは言えない）。どの結果の行とも一致しない既にある行は、最終状態に含まれる。結果の行と一致する既にある行については、キーが一致する結果の行が最終状態に含まれる。最終状態の行数は、既にある行の数に、どの既にある行とも一致しない結果の行の数を足したものである（既にある行は、置き換えられても残っても 1 行のままで、元の行と新しい行の両方が残ることはない）。結果の行と一致する既にある行は、同じ内容の行が結果に無ければ、最終状態に残らない。置き換えについて命題が述べるのはここまでであり、最終状態の行が多重集合として何であるかは、mergeRows の定義による。更新前のテーブルの中にも、増分クエリの結果の中にも、キーが一致する 2 行が無ければ、最終状態の中にも無い（キーの一意性の維持。どちらの仮定も要り、更新前の状態についての仮定は、仕様に明示した前提として書く）。dbt（BigQuery）では unique_key つきの merge（更新列の限定、述語、スキーマ変更の扱いの無いもの）、Dataform では uniqueKey つきの増分テーブル（絞り込みの無いもの）に当たるものとして定めている。", statements := [``Flowtract.Pipeline.updated_merge_conflict, ``Flowtract.Pipeline.updated_merge_ok, ``Flowtract.Pipeline.matchesKey_null, ``Flowtract.Pipeline.merge_inserts_unmatched, ``Flowtract.Pipeline.merge_keeps_unmatched, ``Flowtract.Pipeline.merge_replaces_matched, ``Flowtract.Pipeline.merge_row_count, ``Flowtract.Pipeline.merge_removes_replaced, ``Flowtract.Pipeline.merge_preserves_key_uniqueness] },
      { title := "増分クエリが自分のテーブルを読むことは、更新前の状態への参照であって依存ではなく、増分更新のノードの増分クエリの中だけで認める", about := "依存閉包の検査に通ったなら、ノードの自分自身への参照は、増分更新のノードの増分クエリの中にだけある。増分更新でないノードの自己参照、テーブルを作るクエリの中の自己参照、2 つ以上のノードをまたぐ循環は、検査に通らない。検証が成立したときに、解決済みの増分クエリが読むテーブルが、自分自身か宣言された依存先であることは、REQ-06 の verify_reads_declared が述べる。", statements := [``Flowtract.Dependency.self_reference_only_incremental, ``Flowtract.Dependency.self_reference_nonincremental_rejected, ``Flowtract.Dependency.creation_self_reference_rejected, ``Flowtract.Dependency.dependency_cycle_rejected] },
      { title := "生成される証明目標が入力に課す条件は、明示された前提だけであり、更新前の状態についても同じである", about := "事後条件の命題の証明目標が成り立つことは、どの入力と、対象テーブルのどの更新前の状態（テーブルが無い場合を含む）についても、明示された前提を満たし実行が成功したなら結果が要件の条件を満たすこと、と同じである。正常終了の命題の証明目標が成り立つことは、どの入力と、対象テーブルのどの更新前の状態についても、明示された前提を満たすなら、成功する実行があり、許される結果がどれも成功であること、と同じである。更新前の状態について何かを仮定した証明は、その仮定が仕様に明示されているときだけ証明済みになる（REQ-08 の unstated_assumption_not_proved）。明示された前提は、更新前の状態についてのものも、ほかの前提と同じ一覧に報告される。報告は、受理された証明が使う前提のそれぞれが、対象テーブルの初期状態、更新前の状態、ほかの入力のどれについてのものかを、前提の宣言から示す（REQ-16）。", statements := [``Flowtract.goal_covers_every_prestate, ``Flowtract.success_goal_covers_every_prestate] },
      { title := "実行のたびに成り立つ性質は、初期状態についての証明と、保存についての証明の両方があって初めて言える", about := "テーブルがまだ無い入力での実行の結果が性質を満たすこと（初期状態）と、更新前の状態が性質を満たす入力での実行の結果も性質を満たすこと（保存）の両方が成り立てば、テーブルが無い状態から始まるどの実行の列の後でも、テーブルは性質を満たす。どちらか片方だけでは足りないことを、反例で示す。保存についての証明は、「更新前の状態が性質を満たす」という明示された前提のもとでの証明であり、過去のすべての実行についての証明ではない。その前提が実際に成り立つことは、初期状態についての証明と合わせて示すか、外部で確かめる。報告で「更新前の状態」の前提を使うと示された証明は、この形の証明であり、報告はそれを、すべての実行についての証明としては示さない（REQ-16）。実行の列は定理の中の数学的な対象であり、Flowtract は実行の履歴を保存も管理もしない。", statements := [``Flowtract.Pipeline.invariant_after_runs, ``Flowtract.Pipeline.preservation_alone_insufficient, ``Flowtract.Pipeline.initial_alone_insufficient] }],
    scope := ["形式化しているのは、全件置換（table・view）のノードと、更新方式が「追加」または「キーによる更新と追加」の増分更新のノードからなるパイプラインの意味論である。形式仕様の中の形式モデルであり、実際の成果物の読み取りと製品の機能は、検証エンジンとともに作る。", "それ以外の更新方式（パーティションの置換 insert_overwrite、microbatch、delete+insert、述語つきの MERGE、更新する列を限定した MERGE、NULL を一致とみなすキー、スキーマ変更の扱い）には意味を定めず、未対応として拒否する（REQ-31）。生成される文が複数の文やジョブになり、不可分であることや管理されたサービスでの挙動を、公式の資料で確かめられていないためである。", "全件更新を行うかどうかは、宣言された実行設定として入力に含まれる。いつ全件更新に切り替えるかは運用の判断で、Flowtract は決めない。", "冪等性、全件更新の結果との一致、遅れて届くデータへの対応、更新の対象でない行の保存は、一律の必須要件としない。必要なら、利用者が個別の業務要件として書く。", "Dataform や dbt の実行の頻度、再実行、障害からの復旧、全件更新への切り替えなど、実環境での運用は、Flowtract の責任の範囲の外である。"],
    limits := ["更新前のテーブルが、明示された前提を実際に満たすこと。更新前の状態についての前提のもとでの証明は、過去のすべての実行についての証明ではない。", "増分更新を含むパイプラインが、必ず成功すること、結果が 1 つに決まること。", "Dataform・dbt が生成する文（INSERT、MERGE、CREATE OR REPLACE TABLE … AS）が、BigQuery で形式モデルのとおりに動くこと。", "更新前のテーブルの列が、テーブルを作るクエリの列と同じであること。", "増分クエリの出力の列の並びが、対象テーブルの列の並びと同じであること（形式モデルは位置で、Dataform・dbt は列名で列を対応づける。並びを合わせるのはアダプターで、型の検査は型の並びしか見ない。REQ-06）。", "形式意味論が、BigQuery の実際の実行を正しく記述していること。", "結果が厳密に決まる範囲の外のパイプラインが、必ず成功すること、結果が 1 つに決まること。"],
    trust := ["BigQuery のエンジンが形式意味論に適合すること（TrustBoundary.EngineConformance）。", "書き込みが不可分であること（実行設定の記載による。REQ-31）。", "実際の実行が始まるときのテーブルの状態が、証明目標が述べる入力の 1 つであること、および成果物から読み取った更新方式・キー・全件更新の指定が、実際の実行のものであること。"],
    theorems := [``Flowtract.Sql.Examples.conn_absorbs_error, ``Flowtract.Pipeline.dagLowering_sound, ``Flowtract.verify_semantics_lowered, ``Flowtract.Examples.Incremental.first_run_creates, ``Flowtract.Examples.Incremental.empty_table_is_updated, ``Flowtract.Examples.Incremental.absent_differs_from_empty, ``Flowtract.Examples.Incremental.full_refresh_recreates, ``Flowtract.Examples.Incremental.append_adds_rows, ``Flowtract.Examples.Incremental.merge_updates_and_inserts, ``Flowtract.Examples.Incremental.merge_outcome, ``Flowtract.Examples.Incremental.merge_duplicate_source_fails, ``Flowtract.Examples.Incremental.merge_duplicate_new_keys_inserted, ``Flowtract.Examples.Incremental.merge_null_key_inserted, ``Flowtract.Examples.Incremental.append_preserves_existing_rows, ``Flowtract.Examples.Incremental.merge_node_preserves_key_uniqueness, ``Flowtract.Examples.Incremental.merge_pipeline_preserves_key_uniqueness, ``Flowtract.Examples.Incremental.merge_needs_unique_source, ``Flowtract.Examples.Incremental.world_sound, ``Flowtract.Examples.Incremental.append_accepted, ``Flowtract.Examples.Incremental.merge_accepted, ``Flowtract.Examples.Incremental.unstated_prestate_assumption_rejected, ``Flowtract.Examples.Incremental.stated_prestate_assumption_listed, ``Flowtract.Examples.Incremental.incremental_verification_satisfiable] },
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
  { id := "REQ-43",
    title := "利用者が指定した 2 つの要件の集合を比べ、追加・変更・削除された命題と条件を漏れなく示す",
    status := .complete,
    category := "要件の記述と閲覧",
    shape := .several,
    issues := ["RequirementDiff.new_classified は、分類の定義の形（古い集合に含まれるかどうか、同じキーの命題があるかどうかの場合分け）から直ちに成り立つ命題である。", "ある要件を挙げている項目（目的・目標・手段）の一覧が変わったことを要件ごとに示す定義（Catalog.linkChanges）について、直接述べる命題は無い。この定義が件数を確かめるのは古い方だけで、新しい方に同じキーの要件が複数あれば、そのそれぞれが古い方の 1 件と対応づけられる。つながりの変更そのものは、項目の変更（挙げている要件の違い）として挙がる。", "「履歴を持たない」ことは命題ではない（過去の版を保存する構造が形式仕様に無いことによる）。"],
    purpose := "要件が変わったとき、何が追加され、何が変わり、何が消えたかを、人が見落とさずに確認できるようにする。Flowtract は履歴を持たず、利用者が指定した 2 つの要件の集合を比べる。構造の違いを示すのであって、意味が同じか違うかを判定するのではない。",
    subject := "2 つの要件の集合の比較（最終テーブルごと、およびテーブルに紐づかない要件）。",
    guarantees := [
      { title := "新しい集合の命題は、すべて分類される", about := "変更なし、追加、変更のいずれかである。", statements := [``Flowtract.RequirementDiff.new_classified] },
      { title := "古い集合の命題は、比較から消えない", about := "残っているか、削除として挙がる。削除が正しいかどうかは、Flowtract の外で判断する。", statements := [``Flowtract.RequirementDiff.old_classified, ``Flowtract.Catalog.removed_listed] },
      { title := "どの一覧にも挙がらない命題は、文も前提も依存も同じである", about := "追加・変更・影響の可能性あり・影響未確認のどれにも挙がらない命題について述べる。", statements := [``Flowtract.Catalog.unlisted_unaffected] },
      { title := "依存の情報を取得できないものは「影響未確認」とし、「変更なし」としない", about := "「影響なし」とするのは、推移的な依存が両方の集合で同じであると確かめられたときだけである。", statements := [``Flowtract.Catalog.impact_unconfirmed, ``Flowtract.Catalog.unaffected_same_dependencies] },
      { title := "最終テーブルの対応づけで、曖昧なものを先頭一致で決めない", about := "新しい集合の最終テーブルは、新規であるか、古い集合のただ 1 つの仕様と比較されるか、曖昧なものとして挙がる。要件が無くなった最終テーブルも、すべて挙がる。", statements := [``Flowtract.Catalog.diff_covers_new, ``Flowtract.Catalog.diff_covers_removed] },
      { title := "要件の題名・分類・目的と対象の文・条件の文・注記・命題の割り当ての違いは、変更の種類として名指される", about := "同じ識別子の 2 つの要件について、変更の種類が 1 つも挙がらなければ、2 つは同じである。比較に挙がる要件は、追加か、変更（古い側と対にして）として残る。", statements := [``Flowtract.Catalog.itemChanges_nil, ``Flowtract.Catalog.itemDelta_covers] },
      { title := "変更された要件の条件は、形式命題の有無にかかわらず、追加・削除・変更が条件ごとに漏れなく示される", about := "条件は題名だけで対応づける。両方に同じ内容である条件は挙げない。題名が同じで違いのある条件がそれぞれちょうど 1 件なら変更として、説明文の違い、挙げている形式命題の違い、形式命題が付いたこと、形式命題が無くなったことを種類として名指す。変更として対にすることのうち、命題（conditionDelta_paired）が述べるのは、どちらの要件でもその題名の条件が 1 件だけで、内容が違う場合である。同じ題名の条件がほかにもあり、違いのあるものだけを数えると 1 件ずつになる場合に対にすることは、定義の形による。題名が書き換えられた条件は、削除と追加として挙がる（どれがどれを引き継いだかを推測しない）。挙がるのは実際に違う条件だけで、変更として挙がる組には違いの種類が必ず挙がる。条件の並び順と、同じ内容の条件の数の違いは、条件ごとの違いには挙げない。条件の一覧が違うのに条件ごとの違いが 1 つも挙がらないのは、両方が同じ条件を持ち、並び順か数だけが違うときに限る。", statements := [``Flowtract.Catalog.conditionDelta_covers, ``Flowtract.Catalog.conditionDelta_sound, ``Flowtract.Catalog.conditionDelta_paired, ``Flowtract.Catalog.partChanges_nil, ``Flowtract.Catalog.conditionsRearranged_iff] },
      { title := "形式命題の無い条件の追加と削除も、最終テーブルごとの違いに示される", about := "新しい集合にだけある条件は追加に、古い集合にだけある条件は削除に、ちょうどそれだけが挙がる。", statements := [``Flowtract.Catalog.unformalized_change_listed] },
      { title := "目的・目標・手段とのつながりの変更も、比較に示される", about := "目的のツリーの項目（目的・目標・手段）は、識別子だけで対応づける。両方に同じ内容である項目は挙げない。識別子が同じで違いのある項目がそれぞれちょうど 1 件なら変更として、種別、題名、説明文、親の項目、挙げている要件、関わる検証対象の違いを種類として名指す。そうでなければ追加・削除として挙がる。変更として対にすることのうち、命題（goalDelta_paired）が述べるのは、どちらの構成でもその識別子の項目が 1 件だけで、内容が違う場合である。同じ識別子の項目がほかにもある場合の扱いは、定義の形による。項目が挙げている要件の一覧は項目の内容の一部なので、要件とのつながりの変更は、項目の追加・削除・変更のいずれかとして漏れなく挙がる。挙がるのは実際に違う項目だけで、変更として挙がる組には違いの種類が必ず挙がる。", statements := [``Flowtract.Catalog.goalDelta_covers, ``Flowtract.Catalog.goalDelta_sound, ``Flowtract.Catalog.goalDelta_paired, ``Flowtract.Catalog.purposeChanges_nil] }],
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
    status := .partly,
    category := "要件の記述と閲覧",
    shape := .insufficient,
    issues := ["「要件体系が複数の目的・目標・手段・要件・条件・形式命題を持てる」ことは、仕様の識別情報とカタログのデータの形（一覧であること）によっており、命題にはしていない。最初の条件に挙げた命題が述べるのは、検証とカタログが最終テーブルを単位にしていることである。", "「検証は現在入力された仕様だけを使う」ことは、検証の依頼が仕様を 1 つと実装の版を 1 つだけ持ち、以前の版の要件を入力に持たないという定義の形による。命題にすると定義の言い換えになるので、形式命題は作っていない。", "同じ最終テーブルについて仕様が 2 つ与えられた場合、カタログは先に現れたものを採らない（uniqueArtifact_sound）。検証は、1 回に 1 つの仕様の本文と 1 つの対象を入力とする。"],
    purpose := "データパイプラインは、最終アウトプットのテーブルまたはビューを生成するための処理群である。要件は、変更の案件ごとではなく、その最終テーブルが満たすべきこととして 1 つにまとまっていなければ、いま何が求められているのかが分からなくなる。変更は要件体系を更新するきっかけであって、要件の管理の単位でも、検証の単位でもない。",
    subject := "最終テーブル（またはビュー）と要件体系の対応、要件体系どうしでの定義と前提の共有。",
    guarantees := [
      { title := "要件体系は最終テーブル（またはビュー）ごとに 1 つで、複数の目的・目標・手段・要件・条件・形式命題を持てる", about := "挙げた命題が述べるのは、検証とカタログが最終テーブルを単位にしていることである。(1) 検証が成立したなら、依頼の仕様は、入力の仕様の本文からその対象について読み取った内容の全体であり、その命題のすべてに、検査を通った証明がある（一部の命題だけ、変更の案件に関わる命題だけの検証は成立しない。命題を省いた依頼は成立しない）。(2) 仕様の命題の文が、別のテーブルについて定義されていれば（または定義が無い、列が対象のスキーマと違う）、検証は成立しない。(3) カタログが最終テーブルの要件成果物を 1 つに決めるのは、そのテーブルを対象とする成果物がちょうど 1 つのときだけであり、2 つ以上あるときに先に現れたものを採ることはない。「複数の目的・目標・手段・要件・条件・形式命題を持てる」ことは、データの形（一覧）によっており、命題にはしていない。物理的に 1 つの Lean ファイルに集めることは求めない。", statements := [``Flowtract.verify_covers_read_spec, ``Flowtract.omitted_proposition_rejected, ``Flowtract.type_mismatch_rejected, ``Flowtract.Catalog.uniqueArtifact_sound] },
      { title := "検証は、現在入力された仕様だけを使い、変更の案件ごとの要件体系も、以前の版の要件も求めない", about := "変更は、既存の要件体系の更新として行う。要件検証の依頼は、仕様を 1 つと実装の版を 1 つだけ持ち、以前の版の要件も、要件の版の登録も入力に持たない。これは依頼の定義の形によることで、命題として述べると定義の言い換えになるため、命題は作っていない（定義を変えて以前の版を入力に加えれば、この条件は破れるが、それを検出する命題は無い。検出するのは、定義の変更に対するレビューである）。形式命題は未作成。", statements := [] },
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
    purpose := "既存のパイプラインに、最初からすべての業務条件を形式化して臨むことはできない。5 つの条件のうち 2 つだけを形式化した段階でも使い始められなければ、導入が進まない。そのとき、形式化していない条件まで確かめられたように見えてはならない。逆に、形式化していない条件が残っていることを理由に、形式化した条件の証明の成功が否定されてもならない。段階的な導入は、検証方式の違いではなく、形式仕様の成熟度の違いとして扱う。要件の構造が正しいこと、条件が形式化されていること、形式化された条件が証明されていることは、別のことであり、取り違えない。",
    subject := "要件に書かれた条件のうち、対応する形式命題を持たないものの扱い。",
    guarantees := [
      { title := "形式命題の無い条件があっても、形式化済みの条件の検証の成否は変わらない", about := "依頼の仕様は、入力の本文から読み取ったものと、この一覧も含めて一致しなければならない。その一致が同じように成り立つなら、仕様の「形式命題の無い条件」の一覧だけが違う 2 つの依頼について、検証の成否は同じである。", statements := [``Flowtract.verify_ignores_unformalized] },
      { title := "形式命題の無い条件は、報告で、形式化されていない条件の一覧にだけ現れる", about := "条件の成否、命題ごとの行、終了の大分類のどれも変わらず、形式化されていない条件について何かを主張する行は無い。", statements := [``Flowtract.report_ignores_unformalized] },
      { title := "形式命題の無い条件は、カタログの表示モデルから落ちない", about := "最終テーブルのページは、仕様の全体を、形式命題の無い条件の一覧も含めて持つ。索引の要件の条件は、命題を挙げていないものも含めて、題名と説明を書かれたとおりに持つ。それを「形式化されていない」として画面に示すことは描画の動作で、これらの命題の文には現れない（REQ-45）。", statements := [``Flowtract.Catalog.page_of_artifact, ``Flowtract.Catalog.display_conditions] }],
    scope := ["形式命題が 1 つも無い下書きも、構造検査には通りうる（REQ-01）。形式命題が 1 つも無い仕様の検証は成立しない（REQ-24）。命題が 1 つ以上あり、そのすべてが証明済みなら、形式化されていない条件が残っていても、検証は成立する。", "形式化された条件はすべて検証する（REQ-24）。検証の対象となるコードは、形式化の進み具合に依らず、依存閉包の全体である（REQ-26）。", "総合評価や成熟度の評価は出さない。"],
    limits := ["要件に書かれていない業務条件があるかどうか（Flowtract には判定できない。人がレビューで判断する）。", "条件の文と、対応づけられた形式命題の意味が一致していること。", "形式化されていない条件が成り立つこと。"],
    trust := ["Lean の仕様から、命題の一覧と、形式命題の無い条件の一覧を読み取る処理。"],
    theorems := [] }]

end Flowtract.Traceability
