import Flowtract.Whole.Sent
import Flowtract.Adapter.PlainSent

/-!
# Flowtract.Whole.Answered — the query Flowtract verified is the one the analyzer answered about the text the tool sends

For a plain Dataform table the text of `Whole.Dataform.texts` is written from the entry of the artifact alone. Here it is shown that the text Flowtract handed to the analyzer is the same one, and that the delivered translation is that answer and nothing else.
-/

namespace Flowtract.Whole

open Adapter (Json)
open Translate (StepInput Delivered)
open GoogleSql.Tree (Stmt)

theorem Dataform.names_target {o : Json} {T : String} (h : Dataform.Names o T) : Adapter.Dataform.targetName o = some T := by
  obtain ⟨d, s, n, h1, h2, h3, rfl⟩ := h
  simp only [Adapter.Dataform.targetName, h1, h2, h3, Adapter.qualified]

/-- What Flowtract reads from a plain entry. -/
theorem Dataform.Plain.read {t : Json} {T sql : String} (h : Dataform.Plain t T sql) :
    Adapter.Dataform.isJit t = false ∧ Adapter.Dataform.kindOf t = .table ∧ Adapter.Dataform.nameOf t = T ∧ (∀ j, Adapter.Dataform.isResting j t = false) ∧
      (Adapter.Dataform.tableNode t).clauses = "" ∧ (Adapter.Dataform.tableNode t).options = [] ∧ (Adapter.Dataform.tableNode t).expires = .never := by
  have h1 : Adapter.Dataform.isJit t = false := by
    unfold Adapter.Dataform.isJit
    rw [h.compiled.1]
    simpa using h.compiled.2
  have h2 : Adapter.Dataform.kindOf t = .table := by
    unfold Adapter.Dataform.kindOf
    simp only [h1, h.type, h.enumType, Bool.false_eq_true, ite_false]
    rfl
  have h3 : Adapter.Dataform.bigqueryOf t = .obj [] := by unfold Adapter.Dataform.bigqueryOf; rw [h.bare.2.2]; rfl
  refine ⟨h1, h2, ?_, fun j => ?_, ?_, ?_, ?_⟩
  · obtain ⟨o, h4, h5⟩ := h.target
    unfold Adapter.Dataform.nameOf
    rw [h4, Option.bind_some, names_target h5]; rfl
  · have : ((t.get? "disabled").bind Json.bool? == some true) = false := by simpa using h.enabled
    unfold Adapter.Dataform.isResting Adapter.Dataform.restingTable
    rw [this]; rfl
  · show Adapter.Dataform.clausesOf t = ""
    unfold Adapter.Dataform.clausesOf
    rw [h2, h3]; rfl
  · show (if Adapter.Dataform.kindOf t = .view then [] else Adapter.Dataform.writtenOptions t) = []
    unfold Adapter.Dataform.writtenOptions Adapter.Dataform.partitioned
    rw [h2, h3]; rfl
  · show (if Adapter.Dataform.kindOf t = .view then Schema.Expiry.never else Adapter.Dataform.expiryOf t) = .never
    unfold Adapter.Dataform.expiryOf Adapter.Dataform.expirationDays Adapter.Dataform.partitioned
    rw [h2, h3]; rfl

/-- **From the entry of the artifact to the query that was verified.** What is asked of the translation besides that it was delivered can be read from it: its one node is `T`; it names no earlier state of a table; no row of the closure expires by a declaration; the node sends only its query.

題名: 通常のテーブル 1 つの変換は、成果物の要素から書いた文への、解析器の答えそのものである -/
theorem answered_one {sha : ByteArray → String} {si : StepInput} {format toFile} {d : Delivered} (hstep : Translate.step sha si = .done format toFile d) {j t : Json} {T sql : String}
    (hc : Dataform.Compiled si.read j) (ht : t ∈ Dataform.section j "tables") (hp : Dataform.Plain t T sql) (hone : d.nodes.map (·.name) = [T]) (hv : ∀ n ∈ d.nodes, n.versions = [])
    (hx : Adapter.expirationPremise ∉ d.readingPremises)
    (hq : ∀ rep, si.reading.report = some rep → ∀ raw ∈ rep.reading.extraction.content.nodes, raw.name = T → Translate.queryOnly raw = true) :
    ∃ cs q blind m, Translate.contractsOf sha si = .ok cs ∧ (∀ before, (∀ b ∈ before, b = dropping T) → Heard sha si cs T before (Dataform.creating T sql) blind [(Dataform.creating T sql, m)]) ∧ readAs cs blind (Dataform.creating T sql) m q ∧
      (∀ t ∈ GoogleSql.Tree.environmentNotes (Dataform.creating T sql) (GoogleSql.Tree.createdQuery m),
        (t ∈ GoogleSql.Tree.environmentPremises → t ∈ d.readingPremises) ∧ (GoogleSql.Tree.toConfirm t = true → (T, t) ∈ d.statementPremises)) ∧
      (d.trees = [(T, .single false q)] ∧ ∀ n ∈ d.nodes, n.kind = Adapter.kindName .table) ∧ d.target = T ∧ q.asRead = false ∧
      (Adapter.plainObjectsPremise ∈ d.readingPremises ∧ T ∈ d.concerning Adapter.plainObjectsPremise) ∧ ∀ m ∈ q.scan.mentions, m ∈ d.inputs.map (·.table) ∧ m ≠ T ∧ GoogleSql.Tree.current m = m := by
  obtain ⟨n, hn, rfl⟩ : ∃ n, d.nodes = [n] ∧ n.name = T := by
    match h : d.nodes, hone with
    | [n], h1 => exact ⟨n, rfl, by simpa using h1⟩
  have hm : n ∈ d.nodes := hn ▸ List.mem_singleton.2 rfl
  have trees : d.trees = [(n.name, n.source)] := by unfold Delivered.trees; rw [hn]; rfl
  have first : d.trees.before n.name = [] := by rw [trees]; unfold GoogleSql.Tree.Stages.before; simp
  -- the target is the one node
  have target : d.target = n.name := by
    obtain ⟨f, _, _, hf, -, -, -, h1, -, h3, -⟩ := Translate.run_facts (Translate.step_done hstep)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hcl, -⟩ := Adapter.delivered_target _ _ _ hf.delivered hf.report hf.target
    have := (Adapter.targetClosure_sound _ _ _ hcl).2.1
    rw [← h3, hn, ← h1] at this
    exact List.mem_singleton.1 this
  obtain ⟨rep, ds, cs, h1, h2, h3, h4, h5⟩ := Translate.node_facts hstep
  obtain ⟨raw, r1, snap, s1, r2, -, r6, -, -, sq, ts, r3, ⟨r4, -⟩, -, -, -, -, -, -, -, r7, -, -, -, -, r9, r10⟩ := h5 n hm
  have hq' := hq rep h2 raw r1 r2
  -- the node is the entry
  obtain ⟨a, f, a1, a2, a3, a4, a5⟩ := hc
  obtain ⟨inv, rep', -, -, b1, b2, b3, -⟩ := Adapter.read_delivered _ ((Adapter.read_exit_zero_iff _).2 h1)
  cases Option.some.inj (h2.symm.trans b1)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hp.read
  obtain ⟨hfw, raw', c1, c2⟩ := Adapter.Dataform.table_written b2 (j := j) (t := t) a1 a2 a3 a4 ht (p4 j) (by unfold Adapter.Dataform.isJitTable; rw [p1]; rfl) p2
  obtain ⟨-, -, hcons, -⟩ := Adapter.judge_delivered inv rep.reading b3
  have e : raw' = raw := by
    have u := Adapter.find_by_name _ hcons.unique
    have := (u raw' c1).symm.trans ((congrArg (fun x => List.find? (fun m : Adapter.RawNode => m.name == x) _) ((c2.name.trans p3).trans r2.symm)).trans (u raw r1))
    exact Option.some.inj this
  subst e
  have k1 : raw'.kind = .table := c2.kind.trans p2
  have k2 : raw'.compiledSql = some sql := c2.sql.trans hp.query
  have k3 : raw'.external = none := c2.external
  have k4 : raw'.wholeText sql = Dataform.creating n.name sql :=
    Adapter.RawNode.wholeText_plain c2.contract c2.compared (c2.clauses.trans p5) (c2.options.trans p6) c2.wrapped (c2.relation.trans (congrArg Adapter.backquoted p3)) sql
  have k5 : Translate.queryOf cs raw' = .ok sql := by unfold Translate.queryOf; rw [k3, k2]
  cases Except.ok.inj (r3.symm.trans k5)
  have k6 : snap = false := by
    cases e : snap with
    | false => rfl
    | true => have := (s1 e).2.1; rw [k1] at this; rcases this with h | h <;> exact absurd h (by decide)
  subst k6
  have k7 : Translate.loses raw' ts = false := by
    unfold Translate.loses
    rw [c2.expires.trans p7]
    cases e : ts.any (·.expires.loses) with
    | false => rfl
    | true => exact absurd (r7 e) hx
  rw [first] at r4 r9 r10
  obtain ⟨blind, notes, q1, ⟨r, m, stmt, q2, q3, q4, q5, q6⟩, q7⟩ := r10 hq'
  obtain ⟨q0, q6⟩ := q6 rfl
  have h8 : n.source = .single false stmt := by
    rw [q6, k1, Translate.losing_same k7]
    show Translate.stageOf false _ (Translate.reading [] _ _) = _
    rw [Translate.reading_nil]; rfl
  have h9 := r9 rfl hq' rfl k7 stmt h8
  have none : n.versions = [] := hv n hm
  obtain ⟨_, _, -, -, h10⟩ := Translate.step_reads_declared hstep
  obtain ⟨_, -, -, -, h11, h16⟩ := h10 n hm
  rw [r2, k4] at q2
  rw [k4] at q4 q5
  refine ⟨cs, stmt, blind, m, h4, fun before hb => .query hb h3 q1 (fun t ht => ?_) q2 q3, q4, fun t ht => q7 t (q5 ht), ⟨by rw [trees, h8], fun k hk => ?_⟩, target, ?_, ?_, fun m hm' => ?_⟩
  · obtain ⟨u, h12, h13⟩ := r4 t ht
    unfold Translate.foundTable at h12
    split at h12
    · rename_i v hv
      split at h12
      · cases h12
      · cases Option.some.inj h12
        exact ⟨_, (List.mem_filter.1 (List.mem_of_find?_eq_some hv)).1, by simpa using List.find?_some hv, h13⟩
    · cases h12
  · rw [hn] at hk; cases List.mem_singleton.1 hk; rw [r6, k1]
  · exact GoogleSql.Tree.read_stored q4
  · obtain ⟨rep', _, _, e1, -, -, -, e2, -⟩ := Translate.step_premises_kept hstep
    cases Option.some.inj (h2.symm.trans e1)
    obtain ⟨raw, d1, d2, d3, -⟩ := e2 n hm
    have e : raw = raw' := by
      have u := Adapter.find_by_name _ hcons.unique
      exact Option.some.inj ((u raw d1).symm.trans ((congrArg (fun x => List.find? (fun m : Adapter.RawNode => m.name == x) _) (d2.trans r2.symm)).trans (u raw' r1)))
    have hs : raw.standsByName = true := by rw [e]; unfold Adapter.RawNode.standsByName; rw [k1]; rfl
    exact r2 ▸ e ▸ d3 Adapter.plainObjectsPremise (by simp [Adapter.outsidePremises, hfw]) (by simp only [Adapter.RawNode.concerned, d2, hp.real.1, hp.real.2, hs, beq_self_eq_true, Bool.and_self, Bool.or_true, Bool.true_or, Bool.not_false])
  · obtain ⟨h12, h13⟩ := h9 m hm'
    have e : GoogleSql.Tree.current m = m := by
      by_cases e : GoogleSql.Tree.current m = m
      · exact e
      · have := h13 e; rw [none] at this; cases this
    rw [e] at h12
    obtain ⟨h17, h14⟩ := h11 m h12
    rcases h14 with h14 | ⟨h14, h15⟩ | ⟨x, hx', h14, -⟩
    · exact ⟨h14, (h16 m h17).1, e⟩
    · rw [hn] at h15; simp at h15
    · rw [hn] at hx'
      cases List.mem_singleton.1 hx'
      rw [h8] at h14; cases h14

end Flowtract.Whole
