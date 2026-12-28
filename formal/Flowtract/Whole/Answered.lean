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
    ∃ ds cs ts q, Proto.Descriptors.ofFileDescriptorSet si.descriptor = .ok ds ∧ Translate.contractsOf sha si = .ok cs ∧ (∀ t ∈ ts, ∃ u ∈ si.declared, u.table = t.table ∧ t = { u with expires := t.expires }) ∧
      Translate.Answers ds si.responses cs (Translate.treeDecls [] cs).env ts T ("create or replace table `" ++ T ++ "` as " ++ sql) q ∧
      d.trees = [(T, .single false q)] ∧ d.target = T ∧ q.asRead = false ∧ ∀ m ∈ q.scan.mentions, m ∈ d.inputs.map (·.table) ∧ m ≠ T := by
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
  obtain ⟨raw, r1, snap, s1, r2, -, -, -, -, sq, ts, r3, ⟨r4, fades, r8⟩, -, -, -, -, -, -, -, r7, -, -, -, -, r9⟩ := h5 n hm
  have hq' := hq rep h2 raw r1 r2
  -- the node is the entry
  obtain ⟨a, f, a1, a2, a3, a4, a5⟩ := hc
  obtain ⟨inv, rep', -, -, b1, b2, b3, -⟩ := Adapter.read_delivered _ ((Adapter.read_exit_zero_iff _).2 h1)
  cases Option.some.inj (h2.symm.trans b1)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hp.read
  obtain ⟨raw', c1, c2⟩ := Adapter.Dataform.table_written b2 (j := j) (t := t) a1 a2 a3 a4 ht (p4 j) (by unfold Adapter.Dataform.isJitTable; rw [p1]; rfl) p2
  obtain ⟨-, -, hcons, -⟩ := Adapter.judge_delivered inv rep.reading b3
  have e : raw' = raw := by
    have u := Adapter.find_by_name _ hcons.unique
    have := (u raw' c1).symm.trans ((congrArg (fun x => List.find? (fun m : Adapter.RawNode => m.name == x) _) ((c2.name.trans p3).trans r2.symm)).trans (u raw r1))
    exact Option.some.inj this
  subst e
  have k1 : raw'.kind = .table := c2.kind.trans p2
  have k2 : raw'.compiledSql = some sql := c2.sql.trans hp.query
  have k3 : raw'.external = none := c2.external
  have k4 : raw'.wholeText sql = "create or replace table `" ++ n.name ++ "` as " ++ sql :=
    Adapter.RawNode.wholeText_plain c2.contract c2.compared (c2.clauses.trans p5) (c2.options.trans p6) c2.wrapped (c2.relation.trans (congrArg Adapter.backquoted p3)) sql
  have k5 : Translate.queryOf cs raw' = .ok sql := by unfold Translate.queryOf; rw [k3, k2]
  cases Except.ok.inj (r3.symm.trans k5)
  have k6 : snap = false := by
    cases e : snap with
    | false => rfl
    | true => have := (s1 e).2.1; rw [k1] at this; cases this
  subst k6
  have k7 : Translate.loses raw' ts = false := by
    unfold Translate.loses
    rw [c2.expires.trans p7]
    cases e : ts.any (·.expires.loses) with
    | false => rfl
    | true => exact absurd (r7 e) hx
  rw [first] at r4 r8 r9
  generalize hsrc : n.source = src at r8
  cases r8 with
  | view h => rw [hq'] at h; cases h
  | script h => rw [hq'] at h; cases h
  | only h => rw [hq'] at h; cases h
  | operation h => rw [hq'] at h; cases h
  | keeps h => rw [hq'] at h; cases h
  | update h => rw [show raw'.incremental = none from c2.incremental.trans (by unfold Adapter.Dataform.tableNode; simp only [p2]; rfl)] at h; cases h
  | @query stmt q0 _ h7 =>
    have h8 : n.source = .single false stmt := by
      rw [hsrc, k1, Translate.losing_same k7]
      show Translate.stageOf false _ (Translate.reading [] _ _) = _
      rw [Translate.reading_nil]; rfl
    have h9 := r9 rfl hq' rfl k7 stmt h8
    have none : n.versions = [] := hv n hm
    obtain ⟨_, _, -, -, h10⟩ := Translate.step_reads_declared hstep
    obtain ⟨_, -, -, -, h11, h16⟩ := h10 n hm
    refine ⟨ds, cs, ts, stmt, h3, h4, fun t ht => ?_, ?_, by rw [trees, h8], target, ?_, fun m hm' => ?_⟩
    · obtain ⟨u, h12, h13⟩ := r4 t ht
      unfold Translate.foundTable at h12
      split at h12
      · rename_i v hv
        split at h12
        · cases h12
        · cases Option.some.inj h12
          exact ⟨_, List.mem_of_find?_eq_some hv, by simpa using List.find?_some hv, h13⟩
      · cases h12
    · rw [← k4]
      have := h7
      rw [show n.name = raw'.name from r2.symm]
      exact this
    · obtain ⟨r, resp, payload, m, blind, -, -, -, -, h12, -⟩ := h7
      exact GoogleSql.Tree.read_stored h12
    · obtain ⟨h12, h13⟩ := h9 m hm'
      have e : GoogleSql.Tree.current m = m := by
        by_cases e : GoogleSql.Tree.current m = m
        · exact e
        · have := h13 e; rw [none] at this; cases this
      rw [e] at h12
      obtain ⟨h17, h14⟩ := h11 m h12
      rcases h14 with h14 | ⟨h14, h15⟩ | ⟨x, hx', h14, -⟩
      · exact ⟨h14, (h16 m h17).1⟩
      · rw [hn] at h15; simp at h15
      · rw [hn] at hx'
        cases List.mem_singleton.1 hx'
        rw [h8] at h14; cases h14

end Flowtract.Whole
