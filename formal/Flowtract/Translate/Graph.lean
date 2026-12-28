import Flowtract.Translate.StepSound

/-!
# Flowtract.Translate.Graph — a delivered closure passes the check of the closure

A verification builds a dependency graph from the translation it is given (`Delivered.graph`) and checks the closure on it once more
(`Dependency.checkClosure`). `step_graph` says that this check refuses nothing the conversion delivers. The check stays: what a run
of `verify` holds is handed over between processes, and the theorem speaks about a translation that the step delivered.
-/

namespace Flowtract.Translate

open Flowtract.Dependency
open Flowtract.GoogleSql (Tree.unique_of_nodup)

namespace Delivered

variable {d : Delivered}

private theorem names_eq : d.graph.nodes.map (·.name) = d.nodes.map (·.name) := by simp [graph, graphNode, Function.comp_def]

theorem graph_find (hnd : (d.nodes.map (·.name)).Nodup) {n : CoreNode} (hn : n ∈ d.nodes) : d.graph.find? n.name = some (d.graphNode n) := by
  simp only [Graph.find?, graph, List.find?_map, Function.comp_def]
  cases hf : d.nodes.find? fun m => (d.graphNode m).name == n.name with
  | none => exact absurd (List.find?_eq_none.1 hf n hn) (by simp [graphNode])
  | some m =>
    rw [Tree.unique_of_nodup hnd (List.mem_of_find?_eq_some hf) hn (by simpa [graphNode] using List.find?_some hf)]; rfl

/-- 補助定理: 入力テーブルとノードの名前がすべて異なるなら、そのどれを指す参照も、1 つに決まる。 -/
theorem graph_resolve (hnd : (d.nodes.map (·.name) ++ d.inputs.map (·.table)).Nodup) {t : String}
    (ht : t ∈ d.nodes.map (·.name) ++ d.inputs.map (·.table)) : d.graph.resolve t = some t := by
  have h : d.graph.candidates t = (d.nodes.map (·.name) ++ d.inputs.map (·.table)).filter (· == t) := by
    simp [Graph.candidates, graph, graphNode, List.filter_append, List.filter_map, Function.comp_def]
  rw [Graph.resolve, h, List.filter_beq, hnd.count, ite_eq_left ht]; rfl

/-- 補助定理: 操作が残すテーブルを作るのは、その操作である。 -/
theorem maker_left (ho : d.Ordered) {m : CoreNode} (hm : m ∈ d.nodes) {t : String} (ht : t ∈ (m.source.others m.name).map (·.1)) :
    d.maker t = m.name := by
  unfold maker
  cases hf : d.nodes.find? fun n => ((n.source.others n.name).map (·.1)).contains t with
  | none => exact absurd (List.find?_eq_none.1 hf m hm) (by simpa using ht)
  | some x => exact (ho m hm t ht).2.2.1 x (List.mem_of_find?_eq_some hf) (by simpa using List.find?_some hf)

/-- 補助定理: 操作が残すのでない名前は、そのまま。 -/
theorem maker_same {t : String} (h : ∀ m ∈ d.nodes, t ∉ (m.source.others m.name).map (·.1)) : d.maker t = t := by
  unfold maker
  rw [List.find?_eq_none.2 fun m hm => by simpa using h m hm]; rfl

theorem maker_input (ho : d.Ordered) {t : String} (ht : t ∈ d.inputs.map (·.table)) : d.maker t = t := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  exact maker_same fun m hm hw => ((ho m hm _ hw).2.2.2.2 u hu).1 rfl

theorem maker_node (ho : d.Ordered) {t : String} (ht : t ∈ d.nodes.map (·.name)) : d.maker t = t := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  exact maker_same fun m hm hw => (ho m hm _ hw).1 u hu rfl

end Delivered

section
variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d)
include h

/-- The names of the closure and of its inputs are all different. -/
theorem step_names_apart : (d.nodes.map (·.name) ++ d.inputs.map (·.table)).Nodup := by
  obtain ⟨h1, h2⟩ := step_apart h
  refine List.nodup_append.2 ⟨h1, step_inputs h, ?_⟩
  rintro a ha b hb rfl
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hb
  exact h2 t ht ha

/-- Every node of the closure is the target, or a declared dependency of a node of the closure; and a node that another one declares stands before it. -/
theorem step_needed : (∀ n ∈ d.nodes, n.name = d.target ∨ ∃ m ∈ d.nodes, n.name ∈ m.dependencies) ∧
    ∀ n ∈ d.nodes, ∀ t ∈ n.dependencies, t ∈ d.nodes.map (·.name) → (d.nodes.map (·.name)).idxOf t < (d.nodes.map (·.name)).idxOf n.name := by
  obtain ⟨f, ds, me, hf, hds, hm, hc, h1, h2, h3, hck, -, hn⟩ := run_facts (step_done h)
  obtain ⟨-, -, -, -, -, -, -, -, hcons, -, hcl, -⟩ := Adapter.delivered_target _ _ _ hf.delivered hf.report hf.target
  obtain ⟨-, -, c3, c4⟩ := Adapter.targetClosure_sound _ _ _ hcl
  have deps : ∀ n ∈ d.nodes, f.static.content.depsOf n.name = n.dependencies := by
    intro n hn'
    obtain ⟨x, hx, e, _, -, ⟨_, -, -, hN⟩, e1, -, -, -, e8, -⟩ := hn n hn'
    obtain ⟨m1, -, -⟩ := hf.nodes (x.node, x.sql) (hm ▸ List.mem_map.2 ⟨x, hx, rfl⟩)
    have hfind := Adapter.find_by_name _ hcons.unique x.node m1
    rw [e8, e1, hN.raw]
    show (Option.map _ (f.static.content.nodes.find? _)).getD [] = _
    rw [show f.static.content.nodes.find? (·.name == x.node.name) = some x.node from hfind]; rfl
  rw [h3]
  refine ⟨fun n hn' => ?_, fun n hn' t ht hC => ?_⟩
  · rcases c4 n.name (h3 ▸ List.mem_map_of_mem hn') with e | ⟨m, hmC, hd⟩
    · exact .inl (e.trans h1.symm)
    · rw [← h3] at hmC
      obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hmC
      exact .inr ⟨m', hm', deps m' hm' ▸ hd⟩
  · rcases (c3 _ (h3 ▸ List.mem_map_of_mem hn')).2 t (deps n hn' ▸ ht) with h5 | h5
    · exact h5.2
    · exact absurd (c3 t hC).1 h5.2

/-- 題名: 渡された変換の依存グラフの上で、対象の依存閉包の検査は必ず通る

検証は、渡された変換から依存グラフを作り直し、閉包の検査（`checkClosure`）をもう一度行う。変換が渡したものを、この検査が断ることは無い。操作が
自分の名前のほかに残すテーブルを読む閉包と、実行の前の内容を持ち越すノードのある閉包も、同じである。

述べていないこと: 変換のほかで作られたり、変えられたりした結果が、検査に通ること。そのような結果のために、検証はこの検査を行う。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_graph : checkClosure d.graph d.target (d.nodes.map (·.name)) = true := by
  have hck := step_checked h
  have ho := hck.ordered
  have hap := step_names_apart h
  obtain ⟨hnd, hin, hdis⟩ := List.nodup_append.1 hap
  obtain ⟨_, _, -, -, hdecl⟩ := step_reads_declared h
  have find := fun {n} (hn : n ∈ d.nodes) => Delivered.graph_find hnd hn
  -- where the graph puts a name that the node declares
  have self : ∀ {t : String}, t ∈ d.nodes.map (·.name) ++ d.inputs.map (·.table) → d.graph.resolve t = some t := Delivered.graph_resolve hap
  have dep : ∀ {n : CoreNode} {t : String}, t ∈ n.dependencies → d.maker t ≠ n.name → d.maker t ∈ d.nodes.map (·.name) ++ d.inputs.map (·.table) →
      d.maker t ∈ (d.graphNode n).declaredDeps := by
    intro n t h1 h2 h3
    refine List.mem_append_left _ (List.mem_filter.2 ⟨List.mem_map_of_mem h1, ?_⟩)
    simpa [h2, Or.comm] using List.mem_append.1 h3
  have reads : ∀ n ∈ d.nodes, ∀ t ∈ n.reads, d.graph.resolve (d.maker t) = some (d.maker t) ∧ d.maker t ≠ n.name ∧
      d.maker t ∈ (d.graphNode n).declaredDeps := by
    intro n hn t ht
    obtain ⟨raw, -, -, hd, hr, -⟩ := hdecl n hn
    obtain ⟨h1, h2⟩ := hr t ht
    have key : d.maker t ≠ n.name ∧ d.maker t ∈ d.nodes.map (·.name) ++ d.inputs.map (·.table) := by
      rcases h2 with h2 | ⟨h2, h3⟩ | ⟨m, hm, h2, h3⟩
      · rw [Delivered.maker_input ho h2]
        exact ⟨fun e => hdis _ (List.mem_map_of_mem hn) _ h2 e.symm, List.mem_append_right _ h2⟩
      · rw [Delivered.maker_node ho h2]
        exact ⟨fun e => by rw [e] at h3; exact Nat.lt_irrefl _ h3, List.mem_append_left _ h2⟩
      · rw [Delivered.maker_left ho hm h2]
        exact ⟨fun e => by rw [e] at h3; exact Nat.lt_irrefl _ h3, List.mem_append_left _ (List.mem_map_of_mem hm)⟩
    exact ⟨self key.2, key.1, dep (hd ▸ h1) key.1 key.2⟩
  -- a version of a table at an earlier time is an input
  have past : ∀ n ∈ d.nodes, ∀ t ∈ d.versionsOf n, d.graph.resolve t = some t ∧ t ≠ n.name ∧ t ∈ (d.graphNode n).declaredDeps ∧ t ∈ d.inputs.map (·.table) := by
    intro n hn t ht
    have hi : t ∈ d.inputs.map (·.table) := by simpa using (List.mem_filter.1 ht).2
    exact ⟨self (List.mem_append_right _ hi), fun e => hdis _ (List.mem_map_of_mem hn) _ hi e.symm, List.mem_append_right _ ht, hi⟩
  apply facts_checkClosure
  refine ⟨?_, hck.target, ?_, ?_, by rw [Delivered.names_eq]; exact hnd, hnd⟩
  · intro x hx
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
    refine ((step_needed h).1 n hn).imp id fun ⟨m, hm, hd⟩ => ⟨m.name, List.mem_map_of_mem hm, _, find hm, ?_⟩
    have e := Delivered.maker_node ho (List.mem_map_of_mem (f := (·.name)) hn)
    obtain ⟨raw, -, -, hd', -, hr⟩ := hdecl m hm
    have := dep hd (by rw [e]; exact (hr _ (hd' ▸ hd)).1) (by rw [e]; exact List.mem_append_left _ (List.mem_map_of_mem hn))
    rwa [e] at this
  · rintro s hs nd hn e
    obtain ⟨n, hn', rfl⟩ : ∃ n ∈ d.nodes, d.graphNode n = nd := List.mem_map.1 hn
    exact hdis _ (List.mem_map_of_mem hn') _ hs e
  · intro x hx
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
    refine ⟨_, find hn, ?_, ?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
        exact ⟨_, reads n hn t ht⟩
      · obtain ⟨h1, h2, h3, -⟩ := past n hn r hr
        exact ⟨_, h1, h2, h3⟩
    · intro e hk
      simp only [Delivered.graphNode] at e hk
      rw [ite_eq_left hk] at e; cases e
    · intro refs e
      simp only [Delivered.graphNode] at e
      split at e
      · rename_i hk
        cases e
        refine ⟨hk, fun r hr => ?_⟩
        rcases List.mem_append.1 hr with hr | hr
        · rcases List.mem_append.1 hr with hr | hr
          case inr =>
            obtain ⟨h1, -, h2, -⟩ := past n hn r hr
            exact ⟨_, h1, fun _ => h2⟩
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
          obtain ⟨h1, -, h2⟩ := reads n hn t ht
          exact ⟨_, h1, fun _ => h2⟩
        · obtain rfl : r = n.name := by simpa using (List.mem_filter.1 hr).2
          exact ⟨_, self (List.mem_append_left _ (List.mem_map_of_mem hn)), fun h => absurd rfl h⟩
      · cases e
    · intro t ht
      rcases List.mem_append.1 ht with ht | ht
      case inr => exact .inl (past n hn t ht).2.2.2
      obtain ⟨ht, hq⟩ := List.mem_filter.1 ht
      obtain ⟨t, ht', rfl⟩ := List.mem_map.1 ht
      replace ht := ht'
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, List.contains_iff_mem] at hq
      have before := (step_needed h).2
      by_cases hl : ∃ m ∈ d.nodes, t ∈ (m.source.others m.name).map (·.1)
      · obtain ⟨m, hm, hl⟩ := hl
        have e := Delivered.maker_left ho hm hl
        rw [e] at hq ⊢
        obtain ⟨-, hb⟩ := waits_before (names := d.nodes.map (·.name)) (List.mem_map_of_mem hm)
          (by rintro y hy; obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy; exact List.mem_map_of_mem hz)
          (by rintro y hy a ha; obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy; exact before z hz a ha) ((step_operations h m hm t hl).2.1 n hn ht)
        exact .inr ⟨List.mem_map_of_mem hm, hb.resolve_left hq.1⟩
      · rw [Delivered.maker_same fun m hm hw => hl ⟨m, hm, hw⟩] at hq ⊢
        exact hq.2.imp id fun h2 => ⟨h2, before n hn t ht h2⟩

end

end Flowtract.Translate
