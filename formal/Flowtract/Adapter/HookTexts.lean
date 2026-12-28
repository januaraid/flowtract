import Flowtract.Adapter.Makers
import Flowtract.Adapter.Settled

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
theorem linkedNodes_other {r : Reading} {n : RawNode} (hn : n ∈ r.extraction.content.nodes) {s : String} (hk : n.kind = .other s) : ∃ k ∈ r.linkedNodes, k.SendsAs n := by
  obtain ⟨k, hm, h⟩ := besideNodes_other (files := r.fileTables.map (·.name)) (sources := r.extraction.content.sources) (writers := r.writers) (linkFunctions_other hn hk) hk
  exact ⟨_, List.mem_map_of_mem hm, h⟩

theorem Dbt.operation_kind {e : Json} (h : Dbt.isOperation e = true) : ∃ s, Dbt.kindOf e = .other s := by
  have h : e.getStr? "resource_type" = some "operation" := by simpa [Dbt.isOperation] using h
  exact ⟨_, by simp [Dbt.kindOf, h]; rfl⟩

/-- 題名: dbt の `on-run-start` と `on-run-end` のフックから読み取ったノードが、ある種類の実行で送る文字列は、その種類の実行のコンパイル結果にあるコードである

渡されていないコンパイル結果については、作成の状態のコードである（`Dbt.renderingFor`）。

変数:
* `c` — 作成の状態のコンパイル結果
* `i`、`f` — 増分の状態のものと、全件更新のもの（あれば）
* `m` — 作成の状態のマニフェスト
* `kv` — `nodes` の要素。例: `on-run-start` のフック -/
theorem Dbt.hook_texts (c : Dbt.Compiled) (i f : Option Dbt.Compiled) {m : Json} (hm : c.manifest = some m) {kv : String × Json} (hkv : kv ∈ Dbt.entries m "nodes")
    (ho : Dbt.isOperation kv.2 = true) :
    ∃ n ∈ (Dbt.read c i f).linkedNodes, n.origin = Dbt.nameOf "alias" kv.2 ∧ n.defined = [] ∧
      ∀ path, n.textsOn path = ((Dbt.renderingFor (i.bind (·.manifest)) (f.bind (·.manifest)) kv.2 path).bind (·.getStr? "compiled_code")).toList := by
  have hr : kv.2.getStr? "resource_type" = some "operation" := by simpa [Dbt.isOperation] using ho
  obtain ⟨s, hs⟩ := Dbt.operation_kind ho
  generalize hi : i.bind (·.manifest) = inc
  generalize hf : f.bind (·.manifest) = fr
  have hp : Dbt.isProgramTable kv.2 = false := by simp [Dbt.isProgramTable, hr]
  have hn : Dbt.isSnapshot kv.2 = false := by simp [Dbt.isSnapshot, hr]
  have hd : Dbt.isSeed kv.2 = false := by simp [Dbt.isSeed, hr]
  have hk : Dbt.nodeKind inc fr kv.2 = .other s := by simp [Dbt.nodeKind, hs]
  have hb : Dbt.microbatch kv.2 = false := by simp [Dbt.microbatch, hs]
  have mem : Dbt.modelNode (Dbt.contextOf m c.runResults) inc fr kv.2 ∈ (Dbt.read c i f).extraction.content.nodes := by
    have : Dbt.programAt (Dbt.contextOf m c.runResults) inc fr kv.2 (Dbt.entryNode (Dbt.contextOf m c.runResults) inc fr kv.2) ∈ Dbt.nodes m inc fr c.runResults :=
      List.mem_append_left _ (List.mem_map.2 ⟨kv, List.mem_filter.2 ⟨hkv, by simp [hd]⟩, rfl⟩)
    simpa [Dbt.read, hm, hi, hf, Dbt.programAt, hp, Dbt.entryNode, hn] using this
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

ビューは、ここでは述べない（読むビューは、依存閉包のノードである）。述べていないこと: 渡されていないコンパイル結果のコードが、作成の状態のものと同じこと。これは、外部で確認する（`makerPremise`）。

変数:
* `c` — 作成の状態のコンパイル結果
* `i`、`f` — 増分の状態のものと、全件更新のもの（あれば）
* `m` — 作成の状態のマニフェスト
* `kv` — `nodes` の要素。例: `on-run-start` のフック
* `x` — そのフックである作り手
* `o` — 作るもの。例: 関数 `p.ds.fn1`
* `path` — 実行の種類
* `e` — その種類の実行のために展開した要素
* `s` — そのコード -/
theorem Dbt.hook_makes (c : Dbt.Compiled) (i f : Option Dbt.Compiled) {m : Json} (hm : c.manifest = some m) {kv : String × Json} (hkv : kv ∈ Dbt.entries m "nodes")
    (ho : Dbt.isOperation kv.2 = true) {x : Maker} (hx : x.entry.name = Dbt.nameOf "alias" kv.2) {o : Made} (hv : ∀ v, o ≠ .view v) (h : Provides (Dbt.read c i f).linkedNodes x o) :
    ∀ path, ∃ e s, Dbt.renderingFor (i.bind (·.manifest)) (f.bind (·.manifest)) kv.2 path = some e ∧ e.getStr? "compiled_code" = some s ∧ Settled o (sentStatements [s]) := by
  obtain ⟨n, h1, h2, h3, h4⟩ := Dbt.hook_texts c i f hm hkv ho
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

end Flowtract.Adapter
