import Flowtract.Whole.Slice
import Flowtract.Whole.Occurs
import Flowtract.Translate.AnswerSays

/-!
# Flowtract.Whole.Independent — the claim without the reading of Flowtract in its trust

`one_table_verified` has a parameter `Says`: what an answer of the analyzer says. Here it is `saidBy`, the relation `Tree.AnswerSays`, which is written in the official names of nodes, fields and enum values and mentions no rule of the reader. It has the two properties that are asked of such a relation:
the reading finds only what it says (`readAs_saidBy`), and it says one query of one answer (`saidBy_settled`). So the hypothesis about the reading is gone (`one_table_established`), and what is trusted of the analyzer (`Spoken`) can be judged against its documentation.

What `AnswerSays` leaves out of the comparison is listed with its grounds (`Tree.leftOut`, `Tree.besideQuery`), and what the reader writes into a tree besides (the body beside a grouping, for example) is stated by `Tree.Stmt.Written`.
-/

namespace Flowtract.Whole

open Translate (StepInput FullTables)
open Verify (Input Case outcome FactsHold printedPremises)
open Proto (Msg)
open GoogleSql.Tree (Stmt)

/-- 意味: 答えが、公式の名前で、問い合わせを言うこと（`Tree.AnswerSays`）。`cs` は、どの関数が同じ引数に違う値を返しうるかを決めるためだけに使う。 -/
def saidBy (cs : List Translate.ContractDecl) : Saying := fun blind text m q => GoogleSql.Tree.AnswerSays (Translate.treeDecls [] cs).env.varies blind text m q

/-- 題名: 解析器の 1 つの答えが公式の名前で言う問い合わせは、1 つだけである

変数:
* `cs` — プロジェクトの契約 -/
theorem saidBy_settled (cs : List Translate.ContractDecl) : Saying.Settled (saidBy cs) := fun _ _ _ _ _ h h' => by cases GoogleSql.Tree.answer_unique h h'; exact .refl _

/-- 題名: Flowtract が答えから読む問い合わせは、その答えが公式の名前で言うものである

変数:
* `cs` — プロジェクトの契約
* `blind` — テーブルの、値の意味を持たない列の位置
* `text` — 解析した文
* `m` — 解析器の答え
* `q` — 読んだ問い合わせ -/
theorem readAs_saidBy {cs : List Translate.ContractDecl} (blind : String → List Nat) (text : String) (m : Msg) (q : Stmt) (h : readAs cs blind text m q) : saidBy cs blind text m q := GoogleSql.Tree.stated_says h

/-- 題名: 今回の答えの並びの中の、対象のための文への答えが言う問い合わせは、その文を尋ねた要求への答えが、公式の名前で言うものである

変数:
* `sha`、`i` — 変換の段の引数
* `cs` — プロジェクトの契約
* `T` — テーブルの名前
* `before` — 同じジョブの中で前に送る文字列
* `text` — 解析した文
* `blind` — テーブルの、値の意味を持たない列の位置
* `m` — 解析器の答え
* `q` — 答えの言う問い合わせ -/
theorem heard_answer {sha : ByteArray → String} {i : StepInput} {cs : List Translate.ContractDecl} {T text : String} {before : List String} {blind : String → List Nat} {m : Msg} {q : Stmt}
    (h : Heard sha i cs ⟨T, .query⟩ before text blind ⟨none, [(text, m)]⟩) (hq : saidBy cs blind text m q) :
    ∃ ds ts, Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Translate.Asked sha i T ts blind ∧ Translate.AnswerFor (Translate.treeDecls [] cs).env.varies blind ds i.responses cs ts T text q := by
  obtain ⟨-, h1, h2, -, h3, resp, p, h4, h5, h6⟩ | _ := h
  exact ⟨_, _, h1, h2, _, resp, p, m, h3, h4, h5, (Translate.request_entry h3).2 ▸ h6, hq⟩

/-- **If the verification is established, every run ends and leaves a table that meets every formalized requirement**, and nothing is supposed of the reading of an answer. The hypotheses are those of `one_table_verified` without `hsays`, with their classes there.

題名: 1 つの問い合わせから作り直すテーブルの検証が成立するなら、解析器の答えが公式の名前で言うとおりに BigQuery が文を受け取る限り、前提の成り立つどの実行も最後まで進み、対象のテーブルは、形式化したどの業務要件も満たす

変数:
* `i`、`L`、`r` — 検証の入力、Lean の環境にある命題と前提の値、報告
* `sha`、`si`、`format`、`toFile`、`cs` — 変換の段の引数と、プロジェクトの契約
* `Writes` — 解析器の答えが述べる、スクリプトの働き。スクリプトを送らないこの場合には、何も求めない
* `speech` — BigQuery が文字列をどの働きと受け取るか
* `S` — 1 回の実行と、その周り
* `c` — 実行の場合。大きさについての前提だけが使う -/
theorem one_table_established {sha : ByteArray → String} {U : Type} {i : Input} {L : Verify.Project} {r : Report} {c : Case} {S : Setup U} {si : StepInput} {format : Cli.Format} {toFile : Bool} {cs : List Translate.ContractDecl} {Writes : Scripting} {speech : Speech}
    (hstep : Translate.step sha si = .done format toFile i.translation) (hcs : Translate.contractsOf sha si = .ok cs)
    (hshape : L.toReqLib.shape = (Verify.libOf i.consts).toReqLib.shape) (hf : FactsHold i L) (h0 : Cli.exitCode (outcome i) = 0)
    (hone : i.translation.nodes.map (·.name) = [i.translation.target]) (hv : ∀ n ∈ i.translation.nodes, n.versions = []) (hx : Adapter.expirationPremise ∉ i.translation.readingPremises)
    (hq : ∀ rep, si.reading.report = some rep → ∀ raw ∈ rep.reading.extraction.content.nodes, raw.name = i.translation.target → Translate.queryOnly raw = true)
    (htarget : S.target = i.translation.target) (hsent : Sent si speech i.translation.target S.nodes)
    (hspoken : Spoken sha si cs (saidBy cs) Writes speech i.translation.target) (hl : Lawful cs S.look S.nodes S.site S.nature)
    (hh : Happens cs S.site S.look S.nodes (said (printedPremises i r)) S.nature S.record)
    (hm : ∀ p ∈ printedPremises i r, S.Means i L.contracts c p) (hn : S.Names (i.translation.inputs ++ i.unread) [] []) (hu : S.Timed Setup.wholly) (hbehind : S.Behind)
    (ha : ∀ a ∈ i.stated, ∀ d : AssumptionDef, L.assume a = some d.toPremise → @d.holds S.moment S.tables.kept) :
    S.record.Ended S.target ∧ ∃ x columns, S.house (.table S.target) = some (some x) ∧ x.shown = some columns ∧
      (∃ out, S.site.Finds S.house S.read S.target out) ∧ ∀ out, S.site.Finds S.house S.read S.target out → ∃ t, out = .ok (t.map GoogleSql.Tree.store) ∧
        ∀ p ∈ i.spec.propositions, p.kind = .post → ∃ rd, L.req p.statement = some rd ∧ columns.Are rd.columns ∧ @rd.post S.moment S.tables.kept t :=
  one_table_verified hstep hcs hshape hf h0 hone hv hx hq htarget hsent readAs_saidBy hspoken hl hh hm hn hu hbehind ha

end Flowtract.Whole
