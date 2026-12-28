import Flowtract.Whole.Said
import Flowtract.Whole.Answered

/-!
# Flowtract.Whole.Slice — an established verification, from the bytes of the artifact to the rows in the warehouse, for one table of one query

The whole claim (`docs/whole-run-design.md`) for the smallest pipeline: a Dataform table that one query makes anew from external inputs. Between the two ends: the entry of the artifact, the text the tool sends, the meaning BigQuery gives it, the run, the
printed premises and the propositions as the author wrote them are connected by one theorem. One link is open, the meaning of the analyzer's answer (`hsays`).

Every hypothesis is named at `one_table_verified` with its class.
-/

namespace Flowtract.Whole

open Translate (StepInput FullTables)
open Verify (Input Case outcome FactsHold printedPremises)

variable {sha : ByteArray → String} {U : Type}

theorem Same.shown {q q' : GoogleSql.Tree.Stmt} (h : Same q q') : q.shown = q'.shown := h.columns

/-- **If the verification is established, every run ends and leaves a table that meets every formalized requirement.**

The classes of the hypotheses:

* translation, read from the output of Flowtract: `hstep` (the translation is the one of the verification), `hcs`, `h0` (the exit code), and what restricts this theorem to the smallest pipeline — `hone` (one node in the closure), `hv` (no earlier state of a table is read), `hx` (no
  row of the closure expires by a declaration), `hq` (the node sends only its query)
* facts of the Lean kernel, stated with the verification: `hshape`, `hf`
* trust in outside products: `hsent` (what the official tool sends), `hspoken` (what the analyzer's answers say is what BigQuery does), `hl` (the surroundings of a run)
* **open**: `hsays`, that the reading of Flowtract finds in an answer only what the answer says. `Says` has to become a relation that can be judged without this reading. Until then the only choice known is `readAs`, with which `hsays` is trivial, and `hspoken` trusts the reading of Flowtract besides the analyzer. A relation that says two different
  queries of one answer would make `hspoken` contradictory and this theorem empty: it has to come with a proof of `Saying.Settled` (for `readAs`: `readAs_settled`), from which `spoken_some` follows
* premises the report prints, to be confirmed outside: `hh`, `hm`. `hh` lets anything happen in a run in which something departed that a printed sentence rules out
* what the names and the stated assumptions of the author stand for: `hn`, `hu`, `ha`. In this pipeline one statement stands, so no reading has a name of its own and no name speaks of the state before the run
* which table is meant: `htarget`, the target of `S` is the table that the verification is about
* when the reader looks: `hbehind`, after the run

The conclusion has the form that the general claim needs: under the name of the target stands something with columns, a reader finds something there, and whatever is found is a table that meets the requirements. It speaks of what is found and not of the statement that made it, so it can be said of an update, too. Of a view with a function without a fixed value two readers can find different rows. Here the target is a table, and `one_verified` says that there is one content only.

**Not covered: a run in which the dataset of the table does not exist.** The tool then wraps the statement in a block that makes the dataset first; `Sent` does not describe this, so such a run does not satisfy `hsent`. No printed sentence says so.

Not among them: that the statement succeeds, that a row has a property, that the table is there, or that some result exists. The first run into a dataset that exists, a run over a table or a view of an earlier run and a full refresh are all runs in this sense.

題名: 1 つの問い合わせから作り直すテーブルの検証が成立するなら、前提の成り立つどの実行も最後まで進み、対象のテーブルは、形式化したどの業務要件も満たす

変数:
* `i`、`L`、`r` — 検証の入力、Lean の環境にある命題と前提の値、報告
* `sha`、`si`、`format`、`toFile`、`cs` — 変換の段の引数と、プロジェクトの契約
* `speech` — BigQuery が文字列をどの働きと受け取るか
* `Says`、`Writes` — 解析器の答えが述べる問い合わせと、スクリプトの場所に書かれたもの。`Writes` は、ここでは何も決めない
* `S` — 1 回の実行と、その周り
* `c` — 実行の場合。大きさについての前提だけが使う -/
theorem one_table_verified {i : Input} {L : Verify.Project} {r : Report} {c : Case} {S : Setup U} {si : StepInput} {format : Cli.Format} {toFile : Bool} {cs : List Translate.ContractDecl} {speech : Speech}
    (hstep : Translate.step sha si = .done format toFile i.translation) (hcs : Translate.contractsOf sha si = .ok cs)
    (hshape : L.toReqLib.shape = (Verify.libOf i.consts).toReqLib.shape) (hf : FactsHold i L) (h0 : Cli.exitCode (outcome i) = 0)
    (hone : i.translation.nodes.map (·.name) = [i.translation.target]) (hv : ∀ n ∈ i.translation.nodes, n.versions = []) (hx : Adapter.expirationPremise ∉ i.translation.readingPremises)
    (hq : ∀ rep, si.reading.report = some rep → ∀ raw ∈ rep.reading.extraction.content.nodes, raw.name = i.translation.target → Translate.queryOnly raw = true)
    (htarget : S.target = i.translation.target) (hsent : Sent si speech i.translation.target S.nodes)
    {Says : Saying} (hsays : ∀ blind text m q, readAs cs blind text m q → Says blind text m q) {Writes : Scripting} (hspoken : Spoken sha si cs Says Writes speech i.translation.target) (hl : Lawful cs S.look S.nodes S.site S.nature)
    (hh : Happens cs S.site S.look S.nodes (said (printedPremises i r)) S.nature S.record)
    (hm : ∀ p ∈ printedPremises i r, S.Means i L.contracts c p) (hn : S.Names (i.translation.inputs ++ i.unread) [] []) (hu : S.Timed Setup.wholly) (hbehind : S.Behind)
    (ha : ∀ a ∈ i.stated, ∀ d : AssumptionDef, L.assume a = some d.toPremise → @d.holds S.moment S.tables.kept) :
    S.record.Ended S.target ∧ ∃ x columns, S.house (.table S.target) = some (some x) ∧ x.shown = some columns ∧
      (∃ out, S.site.Finds S.house S.read S.target out) ∧ ∀ out, S.site.Finds S.house S.read S.target out → ∃ t, out = .ok (t.map GoogleSql.Tree.store) ∧
        ∀ p ∈ i.spec.propositions, p.kind = .post → ∃ rd, L.req p.statement = some rd ∧ columns.Are rd.columns ∧ @rd.post S.moment S.tables.kept t := by
  obtain ⟨j, hc, t, ht, sql, hp, -, hnodes⟩ := hsent
  obtain ⟨cs', q, blind, m, h1, h2, h3, h4, ⟨h5, h5'⟩, -, h6, ⟨h8, h9⟩, h7⟩ := answered_one hstep hc ht hp hone hv hx hq
  cases Except.ok.inj (hcs.symm.trans h1)
  have hh2 := h2 _ (Dataform.ahead_drops (object := S.look.object i.translation.target))
  obtain ⟨q', he, hsp⟩ : ∃ q', Same q q' ∧ speech.acts ⟨i.translation.target, .query⟩ (Dataform.ahead i.translation.target (S.look.object i.translation.target)) (Dataform.creating i.translation.target sql) = some [.code (.tables [.create i.translation.target .replace false q'])] := by
    obtain ⟨as, h, e⟩ := hspoken.heard _ _ _ _ _ _ hh2 (.table (hsays _ _ _ _ h3))
    match as, h with
    | [_], ⟨.refl, _⟩ => exact ⟨q, .refl q, e⟩
    | [_], ⟨.create h, _⟩ => exact ⟨_, h, e⟩
  have hs := Dataform.node_sends hspoken hsp
  have hnode : OneNode i.translation S.look (Dataform.node speech i.translation.target sql) (Dataform.creating i.translation.target sql) m q q' :=
    { makes := hs.only
      written := Dataform.node_written hspoken (hspoken.resolved _ _ _ _ _ _ hh2 (.table (hsays _ _ _ _ h3)))
      same := he
      trees := h5
      kinds := h5'
      noted := h4
      inputs := fun m hm => ⟨(h7 m hm).1, (h7 m hm).2.2⟩ }
  rw [hnodes] at hl hh
  have hfound : S.site.start (.table i.translation.target) ≠ some (some .other) := (hm _ (names_printed (.inl rfl) h8)).2.1 rfl _ h9
  obtain ⟨hrun, -, -⟩ := ordinary hstep hcs (fun p hp => (hm p hp).1) hnode hh
  obtain ⟨g1, t, g2, g3, g4⟩ := one_verified (n := Dataform.node speech i.translation.target sql) hstep hcs hshape hf h0 h5 rfl h6 (fun m hm => ⟨(h7 m hm).1, (h7 m hm).2.1⟩) hp.lasts rfl he hs hnodes hu hbehind hl hfound hrun
    (fun p hp => (hm p hp).2) hn ha
  rw [htarget]
  refine ⟨g1, _, _, g2, rfl, ⟨_, (g3 _).2 rfl⟩, fun out hout => ⟨t, (g3 out).1 hout, fun p hp hk => ?_⟩⟩
  obtain ⟨rd, g5, g6, g7⟩ := g4 p hp hk
  exact ⟨rd, g5, he.shown ▸ g6, g7⟩

end Flowtract.Whole
