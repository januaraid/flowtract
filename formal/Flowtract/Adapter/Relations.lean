import Flowtract.Adapter.Settled

/-!
# Flowtract.Adapter.Relations — the name of the table in the statements of a node that was read

`Dataform.relation_written` and `Dbt.relation_written` say what the rules that make a node of an entry write. Between them and the reading stand the steps that link functions,
split a view from the statements around it and add reasons; here is what holds of every node of a reading that is not refused.
-/

namespace Flowtract.Adapter

/-- 意味: 送る文にテーブルの名前として書く文字列が、ノード `n` の名前を表すこと。名前を逆引用符で囲んだものか（Dataform）、名前の 3 つの部分のそれぞれを逆引用符で囲み点でつないだもので、
どの部分も、BigQuery でその部分そのものを表す（dbt）。テーブルを書く文を持たない操作には、その文字列が無い。 -/
def RawNode.RelationNames (n : RawNode) : Prop :=
  (n.kind = .operation ∧ n.relation = "") ∨ n.relation = backquoted n.name ∨
    ∃ d s t, n.name = qualified d s t ∧ n.relation = Dbt.quotedRelation (d, s, t) ∧
      (GoogleSql.Lex.lex n.relation.toList).map (·.denotes?) = [some d, none, some s, none, some t]

theorem RawNode.RelationNames.of_eq {a b : RawNode} (h : b.RelationNames) (h1 : a.name = b.name) (h2 : a.kind = b.kind) (h3 : a.relation = b.relation) : a.RelationNames := by
  unfold RawNode.RelationNames; rw [h1, h2, h3]; exact h

theorem Dataform.nodes_relation {j : Json} {n : RawNode} (hn : n ∈ Dataform.nodes j) (hu : n.unsupported = []) : n.RelationNames := by
  unfold Dataform.nodes at hn
  dsimp only at hn
  rcases List.mem_append.1 hn with hn | hn
  · rcases List.mem_append.1 hn with hn | hn
    · rcases List.mem_append.1 hn with hn | hn
      · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hn
        exact .inr (.inl rfl)
      · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hn
        by_cases ho : (a.get? "hasOutput").bind Json.bool? = some true
        · exact .inr (.inl ((Dataform.relation_written a a).2 ho))
        · exact .inl ⟨rfl, ite_eq_right ho⟩
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hn
      exact absurd hu (other_unsupported rfl)
  · obtain ⟨s, -, hn⟩ := List.mem_flatMap.1 hn
    obtain ⟨a, -, hn⟩ := List.mem_flatMap.1 hn
    obtain ⟨n0, h0, rfl⟩ := List.mem_map.1 hn
    obtain ⟨name, -, rfl⟩ := List.mem_map.1 h0
    exact absurd hu (other_unsupported rfl)

theorem Dbt.named_relation {n : RawNode} {e : Json} (h : Dbt.relationOk "alias" e = true) (h1 : n.name = Dbt.nameOf "alias" e) (h2 : n.relation = Dbt.relationOf e) : n.RelationNames := by
  obtain ⟨d, s, t, r, -, hr, rfl, hn, -, hl⟩ := Dbt.relation_denotes h
  have : n.relation = Dbt.quotedRelation (d, s, t) := by rw [h2, Dbt.relationOf, hr]; rfl
  exact .inr (.inr ⟨d, s, t, h1.trans hn, this, by rw [this]; exact hl⟩)

theorem Dbt.nodes_relation {m : Json} {inc fr r : Option Json} {n : RawNode} (hn : n ∈ Dbt.nodes m inc fr r) (hu : n.unsupported = []) : n.RelationNames := by
  unfold Dbt.nodes at hn
  dsimp only at hn
  rcases List.mem_append.1 hn with hn | hn
  · obtain ⟨kv, -, rfl⟩ := List.mem_map.1 hn
    have e1 : (Dbt.entryNode (Dbt.contextOf m r) inc fr kv.2).name = Dbt.nameOf "alias" kv.2 := by
      unfold Dbt.entryNode Dbt.snapshotNode; split
      · split <;> rfl
      · rfl
    have e2 : (Dbt.entryNode (Dbt.contextOf m r) inc fr kv.2).relation = Dbt.relationOf kv.2 := by
      unfold Dbt.entryNode Dbt.snapshotNode; split
      · split <;> rfl
      · rfl
    refine Dbt.named_relation (e := kv.2) ?_ e1 e2
    cases hp : Dbt.isProgramTable kv.2 with
    | true =>
      have h0 : Dbt.programReasons (Dbt.contextOf m r) inc fr kv.2 = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
        have := Dbt.programAt_reasons (Dbt.contextOf m r) inc fr kv.2 (Dbt.entryNode (Dbt.contextOf m r) inc fr kv.2) hp x hx
        rw [hu] at this; cases this
      cases hk' : Dbt.relationOk "alias" kv.2 with
      | true => rfl
      | false =>
        unfold Dbt.programReasons at h0
        simp only [hk', List.append_eq_nil_iff, ite_false, Bool.false_eq_true, reduceCtorEq, false_and, and_false] at h0
    | false =>
      rw [Dbt.programAt_other _ _ _ _ _ hp] at hu
      have hk : supportedNodeKind (Dbt.entryNode (Dbt.contextOf m r) inc fr kv.2).kind = true := by
        cases e : supportedNodeKind (Dbt.entryNode (Dbt.contextOf m r) inc fr kv.2).kind with
        | true => rfl
        | false => simp [RawNode.unsupported, e] at hu
      have hd : (Dbt.entryNode (Dbt.contextOf m r) inc fr kv.2).declaredUnsupported = [] := by
        simp only [RawNode.unsupported, List.append_eq_nil_iff] at hu; exact hu.1.2
      unfold Dbt.entryNode at hd hk
      cases hk' : Dbt.relationOk "alias" kv.2 with
      | true => rfl
      | false =>
      split at hd <;> rename_i hs
      · have h0 : Dbt.snapshotUnsupported (Dbt.contextOf m r) inc fr kv.2 = [] := by
          unfold Dbt.snapshotNode at hd; split at hd <;> exact hd
        unfold Dbt.snapshotUnsupported at h0
        simp only [hk', List.append_eq_nil_iff, ite_false, Bool.false_eq_true, reduceCtorEq, false_and, and_false] at h0
      · rw [ite_eq_right hs] at hk
        have hk : supportedNodeKind (Dbt.nodeKind inc fr kv.2) = true := hk
        unfold Dbt.modelNode at hd
        dsimp only at hd
        rw [ite_eq_left hk] at hd
        simp only [hk', List.append_eq_nil_iff, ite_false, Bool.false_eq_true, reduceCtorEq, false_and, and_false] at hd
  · obtain ⟨sec, -, hn⟩ := List.mem_flatMap.1 hn
    obtain ⟨kv, -, rfl⟩ := List.mem_map.1 hn
    unfold Dbt.auxNode at hu ⊢
    dsimp only at hu ⊢
    split at hu
    · rename_i hs
      rw [ite_eq_left hs]
      cases hf : Dbt.functionProblems kv.2 with
      | nil => exact .inl ⟨by simp, rfl⟩
      | cons x xs => exact absurd hu (other_unsupported (s := sec) (by simp [hf]))
    · exact absurd hu (other_unsupported rfl)

theorem linkFunctions_relation {nodes : List RawNode} (hs : ∀ n ∈ nodes, n.unsupported = [] → n.RelationNames) {n : RawNode} (hn : n ∈ linkFunctions nodes) (h : n.unsupported = []) :
    n.RelationNames := by
  unfold linkFunctions at hn
  dsimp only at hn
  split at hn
  · exact hs n hn h
  · obtain ⟨n0, h0, rfl⟩ := List.mem_map.1 hn
    have blank : ∀ {m : RawNode}, (m.kind == .operation && m.defines.contains m.name) = true → ∀ a : RawNode, a.kind = m.kind → a.relation = "" → a.RelationNames := fun hc a h1 h2 => by
      simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact .inl ⟨h1.trans hc.1, h2⟩
    revert h
    split <;> rename_i hc <;> split <;> intro h
    · exact blank hc _ rfl rfl
    · exact blank hc _ rfl rfl
    · exact hs n0 h0 h
    · exact (hs n0 h0 (withReasons_nil (n := n0) h)).of_eq rfl rfl rfl

theorem apart_relation {deps : List String} {m n : RawNode} (hm : m.RelationNames) (h : n ∈ m.apart deps) : n.RelationNames := by
  unfold RawNode.apart at h
  split at h
  · cases List.mem_singleton.1 h; exact hm
  · rcases List.mem_cons.1 h with rfl | h
    · exact .inr (.inl rfl)
    · cases List.mem_singleton.1 h; exact hm.of_eq rfl rfl rfl

theorem besideNodes_relation {files sources : List String} {writers : List Writer} {nodes : List RawNode} (hs : ∀ n ∈ nodes, n.unsupported = [] → n.RelationNames) {n : RawNode}
    (hn : n ∈ besideNodes files sources writers nodes) (h : n.unsupported = []) : n.RelationNames := by
  unfold besideNodes at hn
  dsimp only at hn
  split at hn
  · exact hs n hn h
  · obtain ⟨x, hx, hn⟩ := List.mem_flatMap.1 hn
    obtain ⟨n0, h0, rfl⟩ := List.mem_map.1 hx
    have hu := apart_unsupported hn h
    refine apart_relation ?_ hn
    exact (hs n0 h0 hu).of_eq rfl rfl rfl

theorem past_relation {sources : List String} {writers : List Writer} {declared : List Schema.Table} {nodes : List RawNode}
    (hs : ∀ n ∈ nodes, n.unsupported = [] → n.RelationNames) {n : RawNode} (hn : n ∈ pastNodes sources writers declared (impliedNodes sources nodes)) (h : n.unsupported = []) :
    n.RelationNames := by
  have base : ∀ n ∈ impliedNodes sources nodes, n.unsupported = [] → n.RelationNames := fun n hn h => by
    obtain ⟨n0, h0, _, _, _, rfl⟩ := implied_from hn
    exact (hs n0 h0 h).of_eq rfl rfl rfl
  rcases pastNodes_from hn with ⟨n0, h0, rs, rfl⟩ | h0 | ⟨t, -, -, _, _, _, rfl⟩
  · exact (base n0 h0 (withPast_nil h)).of_eq rfl rfl rfl
  · exact base n h0 h
  · exact .inr (.inl rfl)

theorem drawn_relation {sources : List String} {writers : List Writer} {declared : List Schema.Table} {nodes0 nodes : List RawNode} (hs : ∀ n ∈ nodes, n.unsupported = [] → n.RelationNames) {n : RawNode}
    (hn : n ∈ drawnNodes sources writers declared nodes0 nodes) (h : n.unsupported = []) : n.RelationNames := by
  rcases drawnNodes_from hn with ⟨n0, h0, rs, rfl⟩ | h0 | ⟨t, -, -, ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, -, rfl⟩⟩
  · exact (hs n0 h0 (withDrawn_nil h)).of_eq rfl rfl rfl
  · exact hs n h0 h
  · exact .inr (.inl rfl)
  · exact .inr (.inl rfl)

theorem linked_relation {r : Reading} {declared : List Schema.Table} (hs : ∀ n ∈ r.extraction.content.nodes, n.unsupported = [] → n.RelationNames) {n : RawNode} (hn : n ∈ (r.linked declared).extraction.content.nodes)
    (h : n.unsupported = []) : n.RelationNames := by
  obtain ⟨n1, h1, rfl⟩ := List.mem_map.1 (show n ∈ r.linkedNodes declared from hn)
  exact (besideNodes_relation (fun _ => linkFunctions_relation fun _ => drawn_relation fun _ => past_relation hs) h1 (withReasons_nil h)).of_eq rfl rfl rfl

theorem settled_relation {i : ReadInput} {wi wf : Bool} {r : Reading} (h : recognise i wi wf = .ok r) {n : RawNode} (hn : n ∈ r.extraction.content.nodes)
    (hu : n.unsupported = []) : n.RelationNames := by
  unfold recognise at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h; exact linked_relation (fun _ => Dataform.nodes_relation) hn hu
        · cases h
    · cases h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h
        · cases h; exact linked_relation (fun _ => Dbt.nodes_relation) hn hu
    · cases h

end Flowtract.Adapter
