import Flowtract.Adapter.Settled
import Flowtract.Adapter.Sent
import Flowtract.Adapter.HookTexts

/-!
# Flowtract.Adapter.PlainSent — the settings of a table reach the node as the entry of the artifact states them

What is read from an entry of a Dataform compile result passes through several steps that add to it what the rest of the artifact says (functions, other tables, keys). None of them changes what the statement that makes the table is written from. So a node of a table entry has the
text `create or replace table … as …` that follows from the entry alone.
-/

namespace Flowtract.Adapter

/-- 意味: テーブルを作る文を書くもとになる項目と、クエリの出所が、2 つのノードで同じであること。 -/
structure RawNode.WrittenAs (n m : RawNode) : Prop where
  name : n.name = m.name
  kind : n.kind = m.kind
  sql : n.compiledSql = m.compiledSql
  incremental : n.incremental = m.incremental
  external : n.external = m.external
  relation : n.relation = m.relation
  clauses : n.clauses = m.clauses
  options : n.options = m.options
  contract : n.contract = m.contract
  compared : n.compared = m.compared
  wrapped : n.wrapped = m.wrapped
  expires : n.expires = m.expires

theorem RawNode.WrittenAs.trans {a b c : RawNode} (h : a.WrittenAs b) (h' : b.WrittenAs c) : a.WrittenAs c :=
  ⟨h.name.trans h'.name, h.kind.trans h'.kind, h.sql.trans h'.sql, h.incremental.trans h'.incremental, h.external.trans h'.external, h.relation.trans h'.relation, h.clauses.trans h'.clauses, h.options.trans h'.options,
    h.contract.trans h'.contract, h.compared.trans h'.compared, h.wrapped.trans h'.wrapped, h.expires.trans h'.expires⟩

theorem linkFunctions_written {nodes : List RawNode} {n : RawNode} (hn : n ∈ nodes) (hk : n.kind = .table) : ∃ m ∈ linkFunctions nodes, m.WrittenAs n := by
  unfold linkFunctions
  dsimp only
  split
  · exact ⟨n, hn, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · refine ⟨_, List.mem_map_of_mem hn, ?_⟩
    have h : (n.kind == Dependency.NodeKind.operation && n.defines.contains n.name) = false := by rw [hk]; rfl
    simp only [h, Bool.false_eq_true, ite_false]
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem besideNodes_written {files sources : List String} {writers : List Writer} {nodes : List RawNode} {n : RawNode} (hn : n ∈ nodes) (hk : n.kind = .table) :
    ∃ m ∈ besideNodes files sources writers nodes, m.WrittenAs n := by
  unfold besideNodes
  dsimp only
  split
  · exact ⟨n, hn, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · have same : ∀ (deps : List String) {m : RawNode}, m.kind = .table → m ∈ m.apart deps := fun deps m h => by
      unfold RawNode.apart
      rw [ite_eq_left (by rw [h]; rfl)]
      exact List.mem_singleton.2 rfl
    refine ⟨_, List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hn, same _ hk⟩, ?_⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem past_written {sources : List String} {writers : List Writer} {declared : List Schema.Table} {nodes : List RawNode} {n : RawNode} (hn : n ∈ nodes) :
    ∃ m ∈ pastNodes sources writers declared nodes, m.WrittenAs n := by
  unfold pastNodes
  split
  · exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem hn)), ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · exact ⟨n, hn, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem drawn_written {sources : List String} {writers : List Writer} {declared : List Schema.Table} {nodes0 nodes : List RawNode} {n : RawNode} (hn : n ∈ nodes) :
    ∃ m ∈ drawnNodes sources writers declared nodes0 nodes, m.WrittenAs n := by
  unfold drawnNodes
  dsimp only
  split
  · split
    · exact ⟨n, hn, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · obtain ⟨x, hx, e⟩ : ∃ x ∈ judged writers nodes0 (nodes.map fun n => (n, n.drawnReads (Order.of nodes0 sources) nodes0 declared)), x.1 = n := by
        have h : n ∈ (judged writers nodes0 (nodes.map fun n => (n, n.drawnReads (Order.of nodes0 sources) nodes0 declared))).map (·.1) := by
          rw [judged_nodes, List.map_map]; exact List.mem_map.2 ⟨n, hn, rfl⟩
        exact List.mem_map.1 h
      subst e
      exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hx)), ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · exact ⟨n, hn, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem linked_written {r : Reading} (declared : List Schema.Table) {n : RawNode} (hn : n ∈ r.extraction.content.nodes) (hk : n.kind = .table) :
    ∃ m ∈ (r.linked declared).extraction.content.nodes, m.WrittenAs n := by
  obtain ⟨a, ha, ea⟩ := past_written (sources := r.extraction.content.sources) (writers := senders r.writers) (declared := declared)
    (nodes := impliedNodes r.extraction.content.sources r.extraction.content.nodes) (List.mem_map_of_mem hn)
  obtain ⟨b, hb, eb⟩ := drawn_written (sources := r.extraction.content.sources) (writers := senders r.writers) (declared := declared)
    (nodes0 := impliedNodes r.extraction.content.sources r.extraction.content.nodes) ha
  have e0 : b.WrittenAs n := (eb.trans ea).trans (b := n.completed _) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨m1, h1, e1⟩ := linkFunctions_written hb (e0.kind.trans hk)
  have e1 := e1.trans e0
  obtain ⟨m2, h2, e2⟩ := besideNodes_written (files := r.fileTables.map (·.name)) (sources := r.extraction.content.sources) (writers := r.writers) h1 (e1.kind.trans hk)
  exact ⟨_, List.mem_map_of_mem h2, .trans (b := m2) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (e2.trans e1)⟩

/-- 題名: Dataform の通常のテーブルを作る文は、その要素に書かれた設定だけから書かれる

変数:
* `i` — シェルが渡した成果物
* `a`、`f` — `compiled` として渡された成果物と、その 1 つのファイル
* `j` — その文書
* `t` — `tables` の要素
* `r` — 読み取ったもの -/
theorem Dataform.table_written {i : ReadInput} {wi wf : Bool} {r : Reading} (h : recognise i wi wf = .ok r) {a : ArtifactIn} {f} {j t : Json} (ha : i.artifacts.find? (·.option == "compiled") = some a)
    (hk : a.kind = "file") (hf : a.files = [f]) (hj : f.json = some j) (ht : t ∈ entries j "tables") (hr : isResting j t = false) (hp : isJitTable t = false) (hT : kindOf t = .table) :
    r.extraction.framework = .dataform ∧ ∃ n ∈ r.extraction.content.nodes, n.WrittenAs (tableNode t) := by
  unfold recognise at h
  simp only [ha, hk, hf, hj] at h
  rw [ite_eq_left (by decide)] at h
  split at h
  · cases Except.ok.inj h
    have h0 : ∃ m ∈ (Dataform.read j).extraction.content.nodes, m.WrittenAs (tableNode t) := by
      refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.2 ⟨ht, by simp [hr]⟩)))), ?_⟩
      rw [atRun_other j t _ hp]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨m, hm, e⟩ := h0
    obtain ⟨n, hn, e'⟩ := linked_written _ hm (e.kind.trans hT)
    exact ⟨rfl, n, hn, e'.trans e⟩
  · cases h

/-- What is written for a node with no setting at all. -/
theorem RawNode.wholeText_plain {n : RawNode} (hc : n.contract = []) (hd : n.compared = []) (hl : n.clauses = "") (ho : n.options = []) (hw : n.wrapped = false) {T : String} (hr : n.relation = backquoted T) (q : String) :
    n.wholeText q = "create or replace table `" ++ T ++ "` as " ++ q := by
  have hne : (n.relation == "") = false := by
    rw [hr, beq_eq_false_iff_ne]
    intro e
    have := congrArg String.toList e
    simp [backquoted] at this
  unfold RawNode.wholeText RawNode.textWith RawNode.comparison contractOptions contractColumns
  rw [hne]
  simp only [hc, hd, hl, ho, hw, hr, List.isEmpty_nil, ite_true, Bool.false_eq_true, ite_false, List.append_nil, optionsText, backquoted]
  apply String.toList_inj.1
  simp

end Flowtract.Adapter
