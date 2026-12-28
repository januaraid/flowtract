import Flowtract.Adapter.Makers
import Flowtract.Adapter.Settled
import Flowtract.Adapter.Usable

/-!
# Flowtract.Adapter.HookTexts — a hook of the project is judged by the text of each kind of run

dbt renders an `on-run-start` hook anew for every run, and a hook can ask for the flag of the run or the state of the warehouse. So each compile result has a text of its own, and what a
hook makes in one kind of run says nothing about another. Everything else of a hook is the same in the compile results, or the artifact is unusable (`Dbt.pairProblems`).
-/

namespace Flowtract.Adapter

open Flowtract.Dependency

/-- 意味: ノード `n` が、`n0` と同じ文を送ると言えるだけ同じこと。 -/
def RawNode.SendsAs (n n0 : RawNode) : Prop := n.origin = n0.origin ∧ n.runs = n0.runs ∧ n.compiledSql = n0.compiledSql ∧ n.incremental = n0.incremental ∧ n.defined = n0.defined

theorem RawNode.SendsAs.texts {n n0 : RawNode} (h : n.SendsAs n0) (path : RunPath) : n.textsOn path = n0.textsOn path := by
  obtain ⟨-, h1, h2, h3, -⟩ := h
  simp only [RawNode.textsOn, RawNode.writtenOn, RawNode.updateHeader, RawNode.conditions, h1, h2, h3]

theorem linkFunctions_other {nodes : List RawNode} {n : RawNode} (hn : n ∈ nodes) {s : String} (hk : n.kind = .other s) : n ∈ linkFunctions nodes := by
  unfold linkFunctions
  dsimp only
  split
  · exact hn
  · exact List.mem_map.2 ⟨n, hn, by simp [hk, supportedNodeKind]⟩

theorem besideNodes_other {files sources : List String} {writers : List Writer} {nodes : List RawNode} {n : RawNode} (hn : n ∈ nodes) {s : String} (hk : n.kind = .other s) :
    ∃ k ∈ besideNodes files sources writers nodes, k.SendsAs n := by
  unfold besideNodes
  dsimp only
  split
  · exact ⟨n, hn, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨?w, List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hn, ?h⟩, ?_⟩
    case h => rw [RawNode.apart, ite_eq_left (by simp [hk, NodeKind.computed])]; exact List.mem_singleton_self _
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 意味: 対応していない種別のノードは、読み取りの残りの段を通っても、送る文が変わらない。 -/
theorem implied_kept {sources : List String} {nodes : List RawNode} {n : RawNode} (hn : n ∈ nodes) : ∃ k ∈ impliedNodes sources nodes, k.SendsAs n ∧ k.kind = n.kind ∧ k.name = n.name :=
  ⟨_, List.mem_map_of_mem hn, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem judged_nodes (writers : List Writer) (nodes0 : List RawNode) (xs : List (RawNode × List (String × Schema.Table))) : (judged writers nodes0 xs).map (·.1) = xs.map (·.1) := by
  unfold judged; rw [List.map_map]; rfl

theorem past_kept {sources : List String} {writers : List Writer} {declared : List Schema.Table} {nodes : List RawNode} {n : RawNode} (hn : n ∈ nodes) :
    ∃ k ∈ pastNodes sources writers declared nodes, k.SendsAs n ∧ k.kind = n.kind ∧ k.name = n.name := by
  unfold pastNodes
  split
  · exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem hn)), ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · exact ⟨n, hn, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem drawn_kept {sources : List String} {writers : List Writer} {declared : List Schema.Table} {nodes0 nodes : List RawNode} {n : RawNode} (hn : n ∈ nodes) :
    ∃ k ∈ drawnNodes sources writers declared nodes0 nodes, k.SendsAs n ∧ k.kind = n.kind ∧ k.name = n.name := by
  unfold drawnNodes
  dsimp only
  split
  · split
    · exact ⟨n, hn, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    · obtain ⟨x, hx, e⟩ : ∃ x ∈ judged writers nodes0 (nodes.map fun n => (n, n.drawnReads (Order.of nodes0 sources) nodes0 declared)), x.1 = n := by
        have h : n ∈ (judged writers nodes0 (nodes.map fun n => (n, n.drawnReads (Order.of nodes0 sources) nodes0 declared))).map (·.1) := by
          rw [judged_nodes, List.map_map]; exact List.mem_map.2 ⟨n, hn, rfl⟩
        exact List.mem_map.1 h
      subst e
      exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hx)), ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · exact ⟨n, hn, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem RawNode.SendsAs.trans {a b c : RawNode} (h : a.SendsAs b) (g : b.SendsAs c) : a.SendsAs c :=
  ⟨h.1.trans g.1, h.2.1.trans g.2.1, h.2.2.1.trans g.2.2.1, h.2.2.2.1.trans g.2.2.2.1, h.2.2.2.2.trans g.2.2.2.2⟩

theorem staged_kept {r : Reading} {declared : List Schema.Table} {n : RawNode} (hn : n ∈ r.extraction.content.nodes) :
    ∃ k ∈ r.staged declared, k.SendsAs n ∧ k.kind = n.kind ∧ k.name = n.name := by
  obtain ⟨a, h1, e1, e2, e3⟩ := implied_kept (sources := r.extraction.content.sources) hn
  obtain ⟨b, h2, f1, f2, f3⟩ := past_kept (sources := r.extraction.content.sources) (writers := senders r.writers) (declared := declared) h1
  obtain ⟨c, h3, g1, g2, g3⟩ := drawn_kept (sources := r.extraction.content.sources) (writers := senders r.writers) (declared := declared)
    (nodes0 := impliedNodes r.extraction.content.sources r.extraction.content.nodes) h2
  exact ⟨c, h3, g1.trans (f1.trans e1), g2.trans (f2.trans e2), g3.trans (f3.trans e3)⟩

theorem linkedNodes_other {r : Reading} {declared : List Schema.Table} {n : RawNode} (hn : n ∈ r.extraction.content.nodes) {s : String} (hk : n.kind = .other s) :
    ∃ k ∈ r.linkedNodes declared, k.SendsAs n := by
  obtain ⟨n', hn', e, hk', -⟩ := staged_kept (declared := declared) hn
  have hk' := hk'.trans hk
  obtain ⟨k, hm, h⟩ := besideNodes_other (files := r.fileTables.map (·.name)) (sources := r.extraction.content.sources) (writers := r.writers) (linkFunctions_other hn' hk') hk'
  exact ⟨_, List.mem_map_of_mem hm, h.trans e⟩

theorem Dbt.operation_kind {e : Json} (h : Dbt.isOperation e = true) : ∃ s, Dbt.kindOf e = .other s := by
  have h : e.getStr? "resource_type" = some "operation" := by simpa [Dbt.isOperation] using h
  exact ⟨_, by simp [Dbt.kindOf, h]; rfl⟩

theorem Dbt.hook_node (c : Dbt.Compiled) (i f : Option Dbt.Compiled) {m : Json} (hm : c.manifest = some m) {kv : String × Json} (hkv : kv ∈ Dbt.entries m "nodes")
    (ho : Dbt.isOperation kv.2 = true) :
    Dbt.modelNode (Dbt.contextOf m c.runResults) (i.bind (·.manifest)) (f.bind (·.manifest)) kv.2 ∈ (Dbt.read c i f).extraction.content.nodes ∧
      ∃ s, (Dbt.modelNode (Dbt.contextOf m c.runResults) (i.bind (·.manifest)) (f.bind (·.manifest)) kv.2).kind = .other s := by
  have hr : kv.2.getStr? "resource_type" = some "operation" := by simpa [Dbt.isOperation] using ho
  obtain ⟨s, hs⟩ := Dbt.operation_kind ho
  generalize hi : i.bind (·.manifest) = inc
  generalize hf : f.bind (·.manifest) = fr
  have hp : Dbt.isProgramTable kv.2 = false := by simp [Dbt.isProgramTable, hr]
  have hn : Dbt.isSnapshot kv.2 = false := by simp [Dbt.isSnapshot, hr]
  have hd : Dbt.isSeed kv.2 = false := by simp [Dbt.isSeed, hr]
  have hk : Dbt.nodeKind inc fr kv.2 = .other s := by simp [Dbt.nodeKind, hs]
  refine ⟨?_, s, hk⟩
  have : Dbt.programAt (Dbt.contextOf m c.runResults) inc fr kv.2 (Dbt.entryNode (Dbt.contextOf m c.runResults) inc fr kv.2) ∈ Dbt.nodes m inc fr c.runResults :=
    List.mem_append_left _ (List.mem_map.2 ⟨kv, List.mem_filter.2 ⟨hkv, by simp [hd]⟩, rfl⟩)
  simpa [Dbt.read, hm, hi, hf, Dbt.programAt, hp, Dbt.entryNode, hn] using this

/-- 題名: dbt の `on-run-start` と `on-run-end` のフックから読み取ったノードが、ある種類の実行で送る文字列は、その種類の実行のコンパイル結果にあるコードである

渡されていないコンパイル結果については、作成の状態のコードである（`Dbt.renderingFor`）。

変数:
* `c` — 作成の状態のコンパイル結果
* `i`、`f` — 増分の状態のものと、全件更新のもの（あれば）
* `declared` — 宣言されたスキーマ
* `m` — 作成の状態のマニフェスト
* `kv` — `nodes` の要素。例: `on-run-start` のフック -/
theorem Dbt.hook_texts (c : Dbt.Compiled) (i f : Option Dbt.Compiled) (declared : List Schema.Table) {m : Json} (hm : c.manifest = some m) {kv : String × Json} (hkv : kv ∈ Dbt.entries m "nodes")
    (ho : Dbt.isOperation kv.2 = true) :
    ∃ n ∈ ((Dbt.read c i f).linkedNodes declared), n.origin = Dbt.nameOf "alias" kv.2 ∧ n.defined = [] ∧
      ∀ path, n.textsOn path = ((Dbt.renderingFor (i.bind (·.manifest)) (f.bind (·.manifest)) kv.2 path).bind (·.getStr? "compiled_code")).toList := by
  obtain ⟨mem, s, hk'⟩ := Dbt.hook_node c i f hm hkv ho
  obtain ⟨s', hs⟩ := Dbt.operation_kind ho
  generalize i.bind (·.manifest) = inc at *
  generalize f.bind (·.manifest) = fr at *
  have hk : Dbt.nodeKind inc fr kv.2 = .other s := hk'
  have hb : Dbt.microbatch kv.2 = false := by simp [Dbt.microbatch, hs]
  obtain ⟨n, h1, h2⟩ := linkedNodes_other mem hk
  refine ⟨n, h1, h2.1, h2.2.2.2.2, fun path => (h2.texts path).trans ?_⟩
  have hq : (Dbt.modelNode (Dbt.contextOf m c.runResults) inc fr kv.2).compiledSql = kv.2.getStr? "compiled_code" := by
    simp only [Dbt.modelNode, hk]
    cases kv.2.getStr? "compiled_code" <;> simp [Dbt.batchedQuery, hb, Dbt.sentQuery]
  have hu : (Dbt.modelNode (Dbt.contextOf m c.runResults) inc fr kv.2).incremental = none := by simp [Dbt.modelNode, hk]
  have he : (Dbt.modelNode (Dbt.contextOf m c.runResults) inc fr kv.2).runs = Dbt.operationRuns inc fr kv.2 := by simp [Dbt.modelNode, hk, supportedNodeKind, ho]
  have hw : ∀ p, (Dbt.modelNode (Dbt.contextOf m c.runResults) inc fr kv.2).writtenOn p = (kv.2.getStr? "compiled_code").toList := fun p => by
    cases p <;> simp [RawNode.writtenOn, hu, hq]
  have hh : (Dbt.modelNode (Dbt.contextOf m c.runResults) inc fr kv.2).updateHeader = [] := by simp [RawNode.updateHeader, hu]
  have hj : (Dbt.operationRuns inc fr kv.2).on path = if (Dbt.renderingFor inc fr kv.2 path).bind (·.getStr? "compiled_code") = kv.2.getStr? "compiled_code" then [[.main]]
      else [((Dbt.renderingFor inc fr kv.2 path).bind (·.getStr? "compiled_code")).toList.map (.sql .operation)] := by cases path <;> rfl
  generalize Dbt.modelNode (Dbt.contextOf m c.runResults) inc fr kv.2 = k at he hw hh
  by_cases e : (Dbt.renderingFor inc fr kv.2 path).bind (·.getStr? "compiled_code") = kv.2.getStr? "compiled_code"
  · rw [ite_eq_left e] at hj
    rw [e]
    unfold RawNode.textsOn
    rw [he, hj]
    cases path <;> simp [hw, hh]
  · rw [ite_eq_right e] at hj
    unfold RawNode.textsOn
    rw [he, hj]
    generalize (Dbt.renderingFor inc fr kv.2 path).bind (·.getStr? "compiled_code") = q
    cases q <;> simp

/-- **What a hook is relied on to make, it makes by the text of every kind of run.** `Translate.step_makers` says `Provides` of the nodes of the reading, which for dbt are the ones named here
(`recognise`).

題名: dbt の `on-run-start` のフックが、使うものを先に作ると数えられるのは、作成、全件更新、増分更新のそれぞれのコンパイル結果にあるフックのコードが、どれもそれを作るときだけである

ビューは、ここでは述べない（読むビューは、依存閉包のノードである）。述べていないこと: 渡されていないコンパイル結果のコードが、作成の状態のものと同じこと。これは、外部で確認する（`hookUnseen`）。

変数:
* `c` — 作成の状態のコンパイル結果
* `i`、`f` — 増分の状態のものと、全件更新のもの（あれば）
* `declared` — 宣言されたスキーマ
* `m` — 作成の状態のマニフェスト
* `kv` — `nodes` の要素。例: `on-run-start` のフック
* `x` — そのフックである作り手
* `o` — 作るもの。例: 関数 `p.ds.fn1`
* `path` — 実行の種類
* `e` — その種類の実行のために展開した要素
* `s` — そのコード -/
theorem Dbt.hook_makes (c : Dbt.Compiled) (i f : Option Dbt.Compiled) (declared : List Schema.Table) {m : Json} (hm : c.manifest = some m) {kv : String × Json} (hkv : kv ∈ Dbt.entries m "nodes")
    (ho : Dbt.isOperation kv.2 = true) {x : Maker} (hx : x.entry.name = Dbt.nameOf "alias" kv.2) {o : Made} (hv : ∀ v, o ≠ .view v) (h : Provides ((Dbt.read c i f).linkedNodes declared) x o) :
    ∀ path, ∃ e s, Dbt.renderingFor (i.bind (·.manifest)) (f.bind (·.manifest)) kv.2 path = some e ∧ e.getStr? "compiled_code" = some s ∧ Settled o (sentStatements [s]) := by
  obtain ⟨n, h1, h2, h3, h4⟩ := Dbt.hook_texts c i f declared hm hkv ho
  intro path
  have hl : n.Leaves o := by
    rcases h with ⟨v, h⟩ | ⟨-, h⟩ | ⟨-, h, -⟩
    · exact absurd h (hv v)
    · exact h n h1 (h2.trans hx.symm)
    · exact absurd (h2.trans hx.symm) (h n h1)
  rcases hl with ⟨_, h5, -⟩ | h5
  · rw [h3] at h5; cases h5
  · have h6 := h5 path
    rw [RawNode.sends, h4 path] at h6
    cases hq : (Dbt.renderingFor (i.bind (·.manifest)) (f.bind (·.manifest)) kv.2 path).bind (·.getStr? "compiled_code") with
    | none =>
      rw [hq] at h6
      obtain ⟨c, g, d, h7, -⟩ := h6
      simp [sentStatements] at h7
    | some s =>
      rw [hq] at h6
      obtain ⟨e, h7, h8⟩ := Option.bind_eq_some_iff.1 hq
      exact ⟨e, s, h7, h8, h6⟩

/-- 題名: 増分の状態か全件更新のコンパイル結果が渡されていなければ、読み取りの 1 つの警告が、`on-run-start` と `on-run-end` のフックのすべてを挙げる

変数:
* `c` — 作成の状態のコンパイル結果
* `i`、`f` — 増分の状態のものと、全件更新のもの（あれば）
* `m` — 作成の状態のマニフェスト
* `kv` — `nodes` の要素。例: `on-run-start` のフック -/
theorem Dbt.hook_warned (c : Dbt.Compiled) (i f : Option Dbt.Compiled) {m : Json} (hm : c.manifest = some m) {kv : String × Json} (hkv : kv ∈ Dbt.entries m "nodes")
    (ho : Dbt.isOperation kv.2 = true) (hn : (i.bind (·.manifest)).isNone = true ∨ (f.bind (·.manifest)).isNone = true) :
    Dbt.nameOf "alias" kv.2 ∈ Dbt.projectHooks m ∧ Dbt.hookUnseen (i.bind (·.manifest)) (f.bind (·.manifest)) (Dbt.projectHooks m) ∈ (Dbt.read c i f).warnings := by
  have hin : Dbt.nameOf "alias" kv.2 ∈ Dbt.projectHooks m := List.mem_map.2 ⟨kv, List.mem_filter.2 ⟨hkv, ho⟩, rfl⟩
  refine ⟨hin, List.mem_append_right _ ?_⟩
  simp only [hm, Option.getD_some]
  unfold Dbt.hookTextWarnings
  have he : (Dbt.projectHooks m).isEmpty = false := by
    cases hs : Dbt.projectHooks m with
    | nil => rw [hs] at hin; cases hin
    | cons _ _ => rfl
  rw [ite_eq_right (by rw [he]; rcases hn with e | e <;> simp [Option.isNone_iff_eq_none.1 e])]
  exact List.mem_singleton_self _

/-! ## No node of the closure is a hook -/

theorem flatMap_names {g : RawNode → List RawNode} (h : ∀ n, [n.name].Sublist ((g n).map (·.name))) : ∀ nodes : List RawNode, (nodes.map (·.name)).Sublist ((nodes.flatMap g).map (·.name))
  | [] => .refl _
  | n :: l => by rw [List.map_cons, List.flatMap_cons, List.map_append]; exact (h n).append (flatMap_names h l)

theorem apart_names {ds : List String} {n : RawNode} {v : String} (h : n.name = v) : [v].Sublist ((RawNode.apart ds n).map (·.name)) := by
  subst h
  refine List.singleton_sublist.2 ?_
  unfold RawNode.apart
  split <;> simp

theorem besideNodes_names (files sources : List String) (writers : List Writer) (nodes : List RawNode) :
    (nodes.map (·.name)).Sublist ((besideNodes files sources writers nodes).map (·.name)) := by
  unfold besideNodes
  dsimp only
  split
  · exact .refl _
  · rw [List.flatMap_map]
    refine flatMap_names ?_ nodes
    exact fun n => apart_names rfl

/-- 意味: 読み取りの残りの段は、ノードの名前を減らさない。 -/
theorem linkedNodes_names (r : Reading) (declared : List Schema.Table) : ((r.staged declared).map (·.name)).Sublist ((r.linkedNodes declared).map (·.name)) := by
  have h := besideNodes_names (r.fileTables.map (·.name)) r.extraction.content.sources r.writers (linkFunctions (r.staged declared))
  have e : (linkFunctions (r.staged declared)).map (·.name) = (r.staged declared).map (·.name) := by
    simpa [List.map_map, Function.comp_def] using congrArg (List.map (·.1)) (linkFunctions_same (r.staged declared))
  rw [e] at h
  have e2 : (r.linkedNodes declared).map (·.name) = (besideNodes (r.fileTables.map (·.name)) r.extraction.content.sources r.writers (linkFunctions (r.staged declared))).map (·.name) := by
    unfold Reading.linkedNodes; rw [List.map_map]; rfl
  rw [e2]; exact h

/-- 意味: 名前に重複の無い読み取りでは、対応範囲外の理由の無いノードは、フックから来ていない。 -/
theorem Dbt.hook_apart (c : Dbt.Compiled) (i f : Option Dbt.Compiled) (declared : List Schema.Table) {m : Json} (hm : c.manifest = some m) {kv : String × Json} (hkv : kv ∈ Dbt.entries m "nodes")
    (ho : Dbt.isOperation kv.2 = true) (hu : (((Dbt.read c i f).linkedNodes declared).map (·.name)).Nodup) {n : RawNode} (hn : n ∈ ((Dbt.read c i f).linkedNodes declared)) (h : n.unsupported = []) :
    n.origin ≠ Dbt.nameOf "alias" kv.2 := by
  intro e
  obtain ⟨n0, h0, h1, h2⟩ := linked_staged (r := Dbt.read c i f) (fun _ hn => Dbt.nodes_plain hn) hn h
  obtain ⟨hk, s, hs⟩ := Dbt.hook_node c i f hm hkv ho
  obtain ⟨k, hk, -, hs', hkn⟩ := staged_kept (declared := declared) hk
  have hs := hs'.trans hs
  have hu := (linkedNodes_names _ _).nodup hu
  have h3 := find_by_name _ hu n0 h0
  rw [← h2.2.1, e] at h3
  have := Option.some.inj ((hkn ▸ find_by_name _ hu _ hk).symm.trans h3)
  exact other_unsupported (this ▸ hs) h1

end Flowtract.Adapter
