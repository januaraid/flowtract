import Flowtract.Whole.OneVerified
import Flowtract.Translate.FormsSound

/-!
# Flowtract.Whole.Said — the printed premises rule out every departure that concerns the run

`Whole.Happens` lets anything happen in a run in which something departed from an ordinary run. Here it is shown for the list that is really printed (`Verify.printedPremises`) that its premises, taken together, leave none of these departures: a run that satisfies them is a run as `IsRun` describes it.
-/

namespace Flowtract.Whole

open Translate (StepInput Delivered)
open Verify (Case PrintedPremise Input printedPremises saidByKind)

/-- 意味: 前提の一覧 `ps` のうち、文だけで述べるもの（読み取りの前提の文と、文の成功についての文）。 -/
def said (ps : List PrintedPremise) : List String := ps.filterMap fun | .reading t _ | .statementSuccess _ t => some t | _ => none

variable {U : Type} {S : Setup U} {i : Input} {r : Report} {all : List GoogleSql.Core.Contract} {c : Case}

/-- Every premise of the reading that is told is printed, in one form or another, and excludes what its text excludes. -/
theorem reading_printed {t : String} (ht : t ∈ i.translation.toldPremises) : ∃ p ∈ printedPremises i r, ∀ d : Departure, (∀ k, d ≠ .again k) → d.Sentence t → Excludes p d := by
  by_cases hk : t ∈ saidByKind r
  · obtain ⟨p, hp, e⟩ := List.mem_filterMap.1 hk
    refine ⟨.premise p, by
      simp only [printedPremises, List.mem_append]
      exact .inl (.inl (.inl (.inl (.inl (.inl (List.mem_map_of_mem (List.mem_append_left _ hp))))))), fun d _ hd => ?_⟩
    cases p <;> first | (cases Option.some.inj e; exact hd) | cases e
  · exact ⟨.reading t (i.translation.concerning t), by
      simp only [printedPremises, List.mem_append]
      exact .inl (.inr (List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, by simpa using hk⟩, rfl⟩)), fun d hd h => ⟨h, hd⟩⟩

-- a long text is one term per character
set_option maxRecDepth 4000 in
/-- What the reading says of the names of some nodes is printed with these nodes. -/
theorem names_printed {t : String} (h : t ∈ [Adapter.plainObjectsPremise, Adapter.viewOverViewPremise, Adapter.incrementalOverPremise, Adapter.snapshotOverPremise, Adapter.materializedOverPremise]) (ht : t ∈ i.translation.readingPremises) : .reading t (i.translation.concerning t) ∈ printedPremises i r := by
  have ht := i.translation.toldPremises_mem ht (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> exact Ask.full_ne rfl)
  have hk : t ∉ saidByKind r := fun hk => by
    obtain ⟨p, -, e⟩ := List.mem_filterMap.1 hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    cases p <;> cases e <;> (rcases h with h | h | h | h | h <;> exact absurd h (Ask.full_ne rfl))
  simp only [printedPremises, List.mem_append]
  exact .inl (.inr (List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, by simpa using hk⟩, rfl⟩))

set_option maxRecDepth 4000 in
/-- **What stands under a name is asked wherever the tool looks before it writes.** For every delivered translation, of any shape: the names of the nodes stand beside the sentence.

A node that stands for a content in the model only (`Adapter.pastName`, `Adapter.seenName`) sends nothing, so nothing is asked of its name.

題名: ツールが名前に在るものを見てから作るどの実際のノードについても、在ってよいものを述べる文が、ノードの名前とともに報告に載る -/
theorem objects_printed {sha : ByteArray → String} {si : StepInput} {format toFile} (h : Translate.step sha si = .done format toFile i.translation) :
    ∃ rep, si.reading.report = some rep ∧ ∀ n ∈ i.translation.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ (Adapter.isPastName n.name = false → Adapter.isSeenName n.name = false →
      (rep.reading.extraction.framework ≠ .dbt → raw.standsByName = true → ∃ ns, .reading Adapter.plainObjectsPremise ns ∈ printedPremises i r ∧ n.name ∈ ns) ∧
      (rep.reading.extraction.framework = .dbt → raw.kind = .view → ∃ ns, .reading Adapter.viewOverViewPremise ns ∈ printedPremises i r ∧ n.name ∈ ns) ∧
      (rep.reading.extraction.framework = .dbt → raw.updates = true → ∃ ns, .reading Adapter.incrementalOverPremise ns ∈ printedPremises i r ∧ n.name ∈ ns) ∧
      (rep.reading.extraction.framework = .dbt → raw.isSnapshot = true → ∃ ns, .reading Adapter.snapshotOverPremise ns ∈ printedPremises i r ∧ n.name ∈ ns) ∧
      (rep.reading.extraction.framework = .dbt → raw.kind = .materializedView → ∃ ns, .reading Adapter.materializedOverPremise ns ∈ printedPremises i r ∧ n.name ∈ ns)) := by
  obtain ⟨rep, _, _, h1, -, -, -, h2, -⟩ := Translate.step_premises_kept h
  refine ⟨rep, h1, fun n hn => ?_⟩
  obtain ⟨raw, a1, a2, a3, -⟩ := h2 n hn
  have told : ∀ p, p ∈ [Adapter.plainObjectsPremise, Adapter.viewOverViewPremise, Adapter.incrementalOverPremise, Adapter.snapshotOverPremise, Adapter.materializedOverPremise] →
      p ∈ Adapter.outsidePremises rep.reading → raw.concerned p = true → ∃ ns, .reading p ns ∈ printedPremises i r ∧ n.name ∈ ns := fun p hm hp hc =>
    ⟨_, names_printed hm (a3 p hp hc).1, a2 ▸ (a3 p hp hc).2⟩
  refine ⟨raw, a1, a2, fun z1 z2 => ⟨fun hf hs => ?_, fun hf hs => ?_, fun hf hs => ?_, fun hf hs => ?_, fun hf hs => ?_⟩⟩
  · exact told Adapter.plainObjectsPremise (by simp only [List.mem_cons, true_or]) (by simp only [Adapter.outsidePremises, ite_eq_right hf, List.mem_append, List.mem_cons, true_or, or_true]) (by simp only [Adapter.RawNode.concerned, a2, z1, z2, hs, beq_self_eq_true, Bool.not_false, Bool.and_self, Bool.or_true, Bool.true_or])
  · exact told Adapter.viewOverViewPremise (by simp only [List.mem_cons, true_or, or_true]) (by simp only [Adapter.outsidePremises, ite_eq_left hf, List.mem_append, List.mem_cons, true_or, or_true]) (by simp only [Adapter.RawNode.concerned, a2, z1, z2, hs, beq_self_eq_true, Bool.not_false, Bool.and_self, Bool.or_true, Bool.true_or])
  · exact told Adapter.incrementalOverPremise (by simp only [List.mem_cons, true_or, or_true]) (by simp only [Adapter.outsidePremises, ite_eq_left hf, List.mem_append, List.mem_cons, true_or, or_true]) (by simp only [Adapter.RawNode.concerned, a2, z1, z2, hs, beq_self_eq_true, Bool.not_false, Bool.and_self, Bool.or_true, Bool.true_or])
  · exact told Adapter.snapshotOverPremise (by simp only [List.mem_cons, true_or, or_true]) (by simp only [Adapter.outsidePremises, ite_eq_left hf, List.mem_append, List.mem_cons, true_or, or_true]) (by simp only [Adapter.RawNode.concerned, a2, z1, z2, hs, beq_self_eq_true, Bool.not_false, Bool.and_self, Bool.or_true, Bool.true_or])
  · exact told Adapter.materializedOverPremise (by simp only [List.mem_cons, true_or, or_true]) (by simp only [Adapter.outsidePremises, ite_eq_left hf, List.mem_append, List.mem_cons, true_or, or_true]) (by simp only [Adapter.RawNode.concerned, a2, z1, z2, hs, beq_self_eq_true, Bool.not_false, Bool.and_self, Bool.or_true])

theorem statement_printed {n t : String} (h : (n, t) ∈ i.translation.statementPremises) : .statementSuccess n t ∈ printedPremises i r :=
  List.mem_append_right _ (List.mem_map.2 ⟨_, h, rfl⟩)

theorem said_printed {t : String} (ht : t ∈ said (printedPremises i r)) : ∃ p ∈ printedPremises i r, Excludes p (.told t) := by
  obtain ⟨p, hp, e⟩ := List.mem_filterMap.1 ht
  cases p <;> first | cases e | skip
  · exact ⟨_, hp, by simp [Departure.Sentence, Departure.Sentence.sentences], nofun⟩
  · exact ⟨_, hp, by simp [Departure.Sentence, Departure.Sentence.sentences], nofun⟩

-- a long text is one term per character
set_option maxRecDepth 4000 in
/-- What the reading always asks to confirm, whatever the project is. -/
theorem always_read {sha : ByteArray → String} {si : StepInput} {format toFile} {d : Delivered} (h : Translate.step sha si = .done format toFile d) :
    (∀ t ∈ [Adapter.unmodifiedPremise, Adapter.noInterferencePremise, Adapter.standardStatementsPremise, Adapter.completeRunPremise], t ∈ d.readingPremises) ∧
      (Adapter.expirationPremise ∈ d.readingPremises ∨ Adapter.undeclaredExpirationPremise ∈ d.readingPremises) := by
  obtain ⟨rep, _, _, -, -, -, h1, -⟩ := Translate.step_premises_kept h
  have hx : Adapter.expirationPremise ∉ Adapter.nodePremises := Adapter.expiration_general
  constructor
  · intro t ht
    have hl : t ∈ Adapter.outsidePremises rep.reading := by
      simp only [Adapter.outsidePremises, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      rcases ht with h | h | h | h <;> simp [h]
    rcases h1 t hl with h2 | ⟨h2, -⟩ | ⟨h2, -⟩
    · exact h2
    · simp only [Adapter.nodePremises, List.mem_cons, List.not_mem_nil, or_false] at ht h2
      rcases ht with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h | h | h | h | h | h <;> exact absurd h (Ask.full_ne rfl)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> exact absurd h2 (Ask.full_ne rfl)
  · rcases h1 _ (Adapter.expiration_listed _) with h2 | ⟨h2, -⟩ | ⟨-, h2⟩
    · exact .inl h2
    · exact absurd h2 hx
    · exact .inr h2

/-! ## What concerns a run is printed -/

theorem Node.Only.unique {look : Look} {n : Node} {a b : Act} (h : n.Only look a) (h' : n.Only look b) : a = b := by
  obtain ⟨js, hj⟩ := (n.sends look).path_some
  obtain ⟨as, h1, h2⟩ := h js hj
  obtain ⟨as', h3, h4⟩ := h' js hj
  cases h1.symm.trans h3
  exact List.singleton_inj.1 (h2.symm.trans h4)

theorem Node.Makes.no_view {look : Look} {n : Node} {q : GoogleSql.Tree.Stmt} (h : n.Makes look q) (q' : GoogleSql.Tree.Stmt) : ¬ n.Shows look q' := fun h' => by cases Node.Only.unique h h'

/-- **What the translation knows of the one node it was made from**, and how this node of the translation and the node the tool runs belong together.

意味: 変換 `d` が、ただ 1 つのノード `n` のものであること。ツールの送る文は `text`、BigQuery の受け取る問い合わせは `q'`、変換の木は `q`、`m` は、`text` を BigQuery がどう解くかを正しく述べる答え。

* `makes` — 送る文は、消す文のほかには、自分のテーブルを `q'` から作り直す 1 つだけである
* `written` — 送るどの文字列も、解く名前も値も無いか、`text` であって、`m` がそれを正しく述べる
* `same` — `q'` は `q` と同じ問い合わせである
* `trees`、`kinds` — 変換は `q` 1 つから成り、ビューを作らない
* `noted` — `m` が実行環境に求めることは、どれも前提にある
* `inputs` — `q` の挙げるテーブルは、どれも入力として宣言されている -/
structure OneNode (d : Delivered) (look : Look) (n : Node) (text : String) (m : Proto.Msg) (q q' : GoogleSql.Tree.Stmt) : Prop where
  makes : n.Makes look q'
  written : ∀ js, (n.sends look).Path js → ∀ ls ∈ js, ∀ l ∈ ls, l.resolves [] ∨ l.resolves [(text, m)]
  same : Same q q'
  trees : d.trees = [(n.name, .single false q)]
  kinds : ∀ x ∈ d.nodes, x.kind = Adapter.kindName .table
  noted : ∀ t ∈ GoogleSql.Tree.environmentNotes text (GoogleSql.Tree.createdQuery m),
    (t ∈ GoogleSql.Tree.environmentPremises → t ∈ d.readingPremises) ∧ (GoogleSql.Tree.toConfirm t = true → (n.name, t) ∈ d.statementPremises)
  inputs : ∀ m ∈ q.scan.mentions, m ∈ d.inputs.map (·.table) ∧ GoogleSql.Tree.current m = m

theorem OneNode.has {d : Delivered} {look : Look} {n : Node} {text m q q'} (h : OneNode d look n text m q q') {P : String → Proto.Msg → Prop} (hp : P text (GoogleSql.Tree.createdQuery m)) : n.Written look P := by
  intro js hj ls hls l hl
  rcases h.written js hj ls hls l hl with h1 | h1
  · exact ⟨_, h1, nofun⟩
  · exact ⟨_, h1, fun x hx => by cases List.mem_singleton.1 hx; exact hp⟩

/-- 意味: ノードが 1 つなら、その文の書き方を、ビューの無い表で読めばよいこと。 -/
theorem OneNode.forms {d : Delivered} {look : Look} {n : Node} {text m q q'} (h : OneNode d look n text m q q') {cs : List Translate.ContractDecl} {P : String → Prop} {Q : GoogleSql.Tree.WrittenForm → Prop}
    (hq : Q (q'.form cs fun _ => none)) : FormsHold cs look [n] P Q := by
  refine ⟨fun _ => none, ⟨fun x hx q0 h0 => ?_, fun _ _ => rfl⟩, fun x hx _ => ?_⟩
  · cases List.mem_singleton.1 hx; exact absurd h0 (h.makes.no_view q0)
  · cases List.mem_singleton.1 hx; exact ⟨q', .inl h.makes, hq⟩

theorem OneNode.form_written {d : Delivered} {look : Look} {n : Node} {text m q q'} (h : OneNode d look n text m q q') (cs : List Translate.ContractDecl) :
    (n.name, q.form cs fun _ => none) ∈ Translate.writtenForms cs [] d.trees := by
  rw [h.trees]
  simp [Translate.writtenForms, Translate.formsOf, GoogleSql.Tree.Stage.written]

-- a long text is one term per character
set_option maxRecDepth 4000 in
theorem keyPremise_confirmed : GoogleSql.Tree.toConfirm GoogleSql.Tree.keyPremise = true := by
  have h : GoogleSql.Tree.keyPremise.toList.head? = some 'W' := Ask.full_head
  exact GoogleSql.Tree.letter_toConfirm h rfl

-- a long text is one term per character
set_option maxRecDepth 4000 in
/-- **Where a departure has a say in the run, a printed premise excludes it.**

This is what a premise that is left out of the report breaks: the default time zone, the default rounding, the keys, the default collation, errors of dropped rows, rows computed several times, the inputs, and every sentence that is always printed.

題名: 外れることがあれば結果の変わりうる実行では、それが起きないと述べる前提が、報告に必ず載る

変数:
* `sha`、`si`、`format`、`toFile`、`cs` — 変換の段の引数と、プロジェクトの契約
* `i`、`r` — 検証の入力と報告
* `look`、`n` — ツールが実行の前に見たものと、実行するただ 1 つのノード
* `text`、`m`、`q`、`q'` — `OneNode` のもの
* `d` — 外れること -/
theorem concerned_printed {sha : ByteArray → String} {si : StepInput} {format toFile} (hstep : Translate.step sha si = .done format toFile i.translation) {cs : List Translate.ContractDecl}
    (hcs : Translate.contractsOf sha si = .ok cs) {look : Look} {n : Node} {text : String} {m : Proto.Msg} {q q' : GoogleSql.Tree.Stmt} (hn : OneNode i.translation look n text m q q')
    {d : Departure} (h : d.Concerns cs look [n] (said (printedPremises i r))) : ∃ p ∈ printedPremises i r, Excludes p d := by
  obtain ⟨h1, h2⟩ := always_read hstep
  have read : ∀ t ∈ i.translation.readingPremises, t ≠ GoogleSql.Tree.stampPremise → (∀ k, d ≠ .again k) → d.Sentence t → ∃ p ∈ printedPremises i r, Excludes p d := fun t ht hn hd hs =>
    let ⟨p, a, b⟩ := reading_printed (r := r) (i.translation.toldPremises_mem ht hn); ⟨p, a, b d hd hs⟩
  have one : ∀ {P : Node → Prop}, (∃ x ∈ [n], P x) → P n := by
    rintro P ⟨x, hx, h⟩; cases List.mem_singleton.1 hx; exact h
  obtain ⟨hdrop, hagain⟩ := Translate.step_written_forms hstep hcs (hn.form_written cs)
  cases d with
  | others => exact read _ (h1 Adapter.noInterferencePremise (by simp)) (Ask.full_ne rfl) nofun (by simp [Departure.Sentence, Departure.Sentence.sentences])
  | artifact => exact read _ (h1 Adapter.unmodifiedPremise (by simp)) (Ask.full_ne rfl) nofun (by simp [Departure.Sentence, Departure.Sentence.sentences])
  | statements => exact read _ (h1 Adapter.standardStatementsPremise (by simp)) (Ask.full_ne rfl) nofun (by simp [Departure.Sentence, Departure.Sentence.sentences])
  | resent | scratch => exact absurd (.inl ⟨_, hn.makes⟩) (one h)
  | partly | failure => exact read _ (h1 Adapter.completeRunPremise (by simp)) (Ask.full_ne rfl) nofun (by simp [Departure.Sentence, Departure.Sentence.sentences])
  | invalid => exact ⟨.sqlValidity, by simp [printedPremises], by simp [Excludes, Departure.Sentence, Departure.Sentence.sentences]⟩
  | aged =>
    rcases h2 with h2 | h2
    · exact read _ h2 (Ask.full_ne rfl) nofun (by simp [Departure.Sentence, Departure.Sentence.sentences])
    · exact read _ h2 (Ask.full_ne rfl) nofun (by simp [Departure.Sentence, Departure.Sentence.sentences])
  | hidden => exact absurd ⟨q', hn.makes⟩ (one h)
  | zone =>
    have told : ∀ t ∈ GoogleSql.Tree.zonePremises, t ∈ GoogleSql.Tree.environmentNotes text (GoogleSql.Tree.createdQuery m) → ∃ p ∈ printedPremises i r, Excludes p .zone := by
      intro t ht e
      have hs : ∀ t ∈ GoogleSql.Tree.zonePremises, Departure.zone.Sentence t := fun _ h => h
      have hz : t ∈ GoogleSql.Tree.environmentPremises := by
        rcases List.mem_cons.1 ht with rfl | ht
        · exact .head _
        · cases List.mem_singleton.1 ht; exact .tail _ (.head _)
      obtain ⟨u, hu, hu'⟩ : ∃ u ∈ i.translation.toldPremises, u ∈ GoogleSql.Tree.zonePremises :=
        (i.translation.toldPremises_all ((hn.noted _ e).1 hz)).elim (fun h => ⟨_, h, ht⟩) fun h => ⟨_, h.2, .head _⟩
      let ⟨p, a, b⟩ := reading_printed (r := r) hu
      exact ⟨p, a, b _ nofun (hs u hu')⟩
    by_cases e : GoogleSql.Tree.zonePremise ∈ GoogleSql.Tree.environmentNotes text (GoogleSql.Tree.createdQuery m)
    · exact told _ (.head _) e
    by_cases e' : GoogleSql.Tree.stampPremise ∈ GoogleSql.Tree.environmentNotes text (GoogleSql.Tree.createdQuery m)
    · exact told _ (.tail _ (.head _)) e'
    · exact absurd (hn.has (P := ZoneFree) (zoneFree_of e e')) (one h)
  | datetime =>
    by_cases e : GoogleSql.Tree.datetimePremise ∈ GoogleSql.Tree.environmentNotes text (GoogleSql.Tree.createdQuery m)
    · exact read _ ((hn.noted _ e).1 (by simp [GoogleSql.Tree.environmentPremises])) (Ask.full_ne_next rfl) nofun (by simp [Departure.Sentence, Departure.Sentence.sentences])
    · exact absurd (hn.has (P := fun sql m => GoogleSql.Tree.writesDatetime sql m = false) (datetime_of e)) (one h)
  | keys =>
    by_cases e : GoogleSql.Tree.keyPremise ∈ GoogleSql.Tree.environmentNotes text (GoogleSql.Tree.createdQuery m)
    · exact ⟨_, statement_printed ((hn.noted _ e).2 keyPremise_confirmed), by simp [Departure.Sentence, Departure.Sentence.sentences], nofun⟩
    · exact absurd (hn.has (P := fun _ m => ∀ c ∈ GoogleSql.Tree.callsOf m, GoogleSql.Tree.usesKey c = false) (keys_of e)) (one h)
  | collated =>
    by_cases e : ∀ c ∈ q'.output, ∀ t, c.2.type.sql? = some t → t.hasText = false
    · exact absurd (.inr ⟨q', hn.makes, e⟩) (one h)
    · simp only [Classical.not_forall] at e
      obtain ⟨c, hc, t, h3, h4⟩ := e
      obtain ⟨c', hc', h5⟩ := List.mem_map.1 (show (c.1, c.2.type) ∈ q.output.map fun c => (c.1, c.2.type) by rw [hn.same.columns]; exact List.mem_map.2 ⟨c, hc, rfl⟩)
      obtain ⟨x, hx, h6⟩ := List.mem_map.1 (show (n.name, _) ∈ i.translation.nodes.map _ from hn.trees ▸ List.mem_singleton.2 rfl)
      refine read _ (Translate.step_collation hstep x hx (by rw [hn.kinds x hx]; decide +kernel) ⟨true, false⟩ ⟨x.name, false, q, none⟩ ?_ c' hc' t ?_ (by simpa using h4)) (Ask.full_ne rfl) nofun (by simp [Departure.Sentence, Departure.Sentence.sentences])
      · rw [show x.source = .single false q from congrArg (·.2) h6]; simp [GoogleSql.Tree.Stage.nodes]
      · rw [show c'.2.type = c.2.type from congrArg (·.2) h5]; exact h3
  | dropped =>
    cases e : (q.form cs fun _ => none).folds with
    | true => exact read _ (hdrop e) (Ask.full_ne rfl) nofun (by simp [Departure.Sentence, Departure.Sentence.sentences])
    | false => exact absurd (hn.forms (Q := (·.folds = false)) ((hn.same.form _).1.symm.trans e)) h
  | again k =>
    cases e : (q.form cs fun _ => none).again with
    | false => exact absurd (hn.forms (Q := (·.again = false)) ((hn.same.form _).2.symm.trans e)) h
    | true =>
      obtain ⟨ps, h3⟩ := hagain e
      by_cases hk : k = n.name
      · exact ⟨_, statement_printed h3, ⟨ps, rfl⟩, fun k' e' => (Departure.again.inj e').symm.trans hk⟩
      · refine absurd ⟨fun _ => none, ⟨fun x hx q0 h0 => ?_, fun _ _ => rfl⟩, fun x hx e' => ?_⟩ h
        · cases List.mem_singleton.1 hx; exact absurd h0 (hn.makes.no_view q0)
        · cases List.mem_singleton.1 hx; exact absurd e'.symm hk
  | input t =>
    by_cases e : t ∈ i.translation.inputs.map (·.table)
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 e
      refine ⟨.premise (.inputSchema u), ?_, rfl⟩
      unfold printedPremises
      simp only [List.mem_append, List.mem_map]
      exact .inl (.inl (.inl (.inl (.inl (.inl ⟨_, .inr ⟨u, .inl hu, rfl⟩, rfl⟩)))))
    · refine absurd ⟨q', .inl hn.makes, fun x hx h3 => e ?_⟩ (one h)
      obtain ⟨h4, h5⟩ := hn.inputs x ((hn.same.mentions x).2 hx)
      rw [← h3, h5]; exact h4
  | standing t => exact absurd ⟨q', hn.makes⟩ (one h).2
  | told t => exact said_printed h

/-- **A run that satisfies the printed premises is an ordinary run**, for a pipeline of one node that makes its table anew.

題名: 報告に載る前提がどれも成り立つ実行は、ツールが送る文のとおりの実行である -/
theorem ordinary {sha : ByteArray → String} {si : StepInput} {format toFile} (hstep : Translate.step sha si = .done format toFile i.translation) {cs : List Translate.ContractDecl}
    (hcs : Translate.contractsOf sha si = .ok cs) (hm : ∀ p ∈ printedPremises i r, S.Without p) {n : Node} {text : String} {m : Proto.Msg} {q q' : GoogleSql.Tree.Stmt} (hn : OneNode i.translation S.look n text m q q')
    (h : Happens cs S.site S.look [n] (said (printedPremises i r)) S.nature S.record) :
    IsRun S.site S.look [n] S.record ∧ ¬ S.nature.departs .failure ∧ ∀ d, S.nature.departs d → ¬ d.Concerns cs S.look [n] (said (printedPremises i r)) := by
  have key : ∀ d, S.nature.departs d → ¬ d.Concerns cs S.look [n] (said (printedPremises i r)) := fun d hd hc =>
    let ⟨p, hp, he⟩ := concerned_printed hstep hcs hn hc
    hm p hp d he hd
  exact ⟨h.resolve_right fun ⟨d, hd, hc⟩ => key d hd hc, fun hd => key _ hd trivial, key⟩

end Flowtract.Whole
