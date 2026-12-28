import Flowtract.Assess.Run

/-!
# Flowtract.Assess.Blame — a node with a defect, and every node that depends on one, is always set apart

`split_blame` says that no sound node is blamed. Here is the converse, and what follows for the tables: none of them is within the range.
-/

namespace Flowtract.Assess

open Flowtract.Adapter (Content RawNode)

/-- 意味: 並びが、ノードを 1 つずつ、宣言された依存先がすべて前にあるか外部の入力であるときにだけ足して、できたものであること。 -/
private inductive Built (s : Content) : List String → Prop
  | nil : Built s []
  | snoc {acc : List String} (n : RawNode) (h : Built s acc) (hn : n ∈ s.nodes) (hnew : n.name ∉ acc)
      (hd : ∀ d ∈ n.declaredDeps, d ∈ acc ∨ s.external d = true) : Built s (acc ++ [n.name])

private theorem pass_built (s : Content) : ∀ (l : List RawNode) (acc : List String), (∀ n ∈ l, n ∈ s.nodes) → Built s acc →
    Built s (l.foldl (fun acc n => if !acc.contains n.name && n.declaredDeps.all (fun d => acc.contains d || s.external d)
      then acc ++ [n.name] else acc) acc)
  | [], _, _, h => h
  | n :: l, acc, hl, h => by
    rw [List.foldl_cons]
    refine pass_built s l _ (fun m hm => hl m (List.mem_cons_of_mem _ hm)) ?_
    split
    · rename_i hc
      rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, List.all_eq_true] at hc
      refine .snoc n h (hl n List.mem_cons_self) hc.1 fun d hd => ?_
      have := hc.2 d hd
      rwa [Bool.or_eq_true, List.contains_iff_mem] at this
    · exact h

private theorem loop_built (s : Content) : ∀ (fuel : Nat) (acc : List String), Built s acc → Built s (Adapter.orderLoop s fuel acc)
  | 0, _, h => h
  | fuel + 1, acc, h => by
    unfold Adapter.orderLoop
    dsimp only
    split
    · exact h
    · exact loop_built s fuel _ (pass_built s s.nodes acc (fun _ h => h) h)

/-- What is placed is not blamed: `s` is the part of `e` without the nodes that have a defect of their own. -/
private theorem placed_sound {e s : Content} {found : List (String × Defect)} 
    (hf : ∀ n ∈ s.nodes, ∀ d, (n.name, d) ∉ found) (hu : ∀ n ∈ s.nodes, ∀ m ∈ e.nodes, m.name = n.name → m = n)
    (hx : ∀ d ∈ e.names, s.external d = false) {acc : List String} (h : Built s acc) :
    ∀ x ∈ acc, ¬ Blamed e found x ∧ ∀ y, Relation.TransGen (DependsOn e) x y → y ∈ acc := by
  induction h with
  | nil => intro x hx; cases hx
  | @snoc acc n _ hn hnew hd ih =>
    have step : ∀ d, DependsOn e n.name d → d ∈ acc := by
      rintro d ⟨hde, m, hm, hname, hdm⟩
      rw [hu n hn m hm hname] at hdm
      exact (hd d hdm).resolve_right (by rw [hx d hde]; exact Bool.false_ne_true)
    have far : ∀ y, Relation.TransGen (DependsOn e) n.name y → y ∈ acc := by
      intro y hy
      induction hy with
      | single h => exact step _ h
      | tail _ h2 ih2 => exact (ih _ ih2).2 _ (.single h2)
    intro x hxm
    rcases List.mem_append.1 hxm with hxm | hxm
    · exact ⟨(ih x hxm).1, fun y hy => List.mem_append_left _ ((ih x hxm).2 y hy)⟩
    · rw [List.mem_singleton.1 hxm]
      refine ⟨fun hb => ?_, fun y hy => List.mem_append_left _ (far y hy)⟩
      cases hb with
      | own d h => exact hf n hn d h
      | cycle h => exact hnew (far _ h)
      | dependent h hd' => exact (ih _ (step _ h)).1 hd'

private theorem unique_of_count {e : Content} {n m : RawNode} (hn : n ∈ e.nodes) (hm : m ∈ e.nodes) (he : m.name = n.name)
    (h : e.names.count n.name ≤ 1) : m = n := by
  have : ∀ l : List RawNode, n ∈ l → m ∈ l → (l.map (·.name)).count n.name ≤ 1 → m = n := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons a l ih =>
      intro h1 h2 h3
      rw [List.map_cons, List.count_cons] at h3
      rcases List.mem_cons.1 h1 with rfl | h4 <;> rcases List.mem_cons.1 h2 with rfl | h5
      · rfl
      · have := List.count_pos_iff.2 (he ▸ List.mem_map_of_mem (f := (·.name)) h5 : n.name ∈ l.map (·.name))
        simp only [beq_self_eq_true, ite_true] at h3; omega
      · have := List.count_pos_iff.2 (List.mem_map_of_mem (f := (·.name)) h4 : n.name ∈ l.map (·.name))
        simp only [he, beq_self_eq_true, ite_true] at h3; omega
      · exact ih h4 h5 (by omega)
  exact this _ hn hm h

/-- 題名: 欠陥のあるノードも、循環の上にあるノードも、そのようなノードに依存するノードも、診断するノードには決して残らない

変数:
* `e` — 読み取った内容
* `x` — ノードの名前 -/
theorem split_sound (e : Content) (x : String) (h : x ∈ (split e).healthy.names) : ¬ Blamed e (foundIn e) x := by
  have dup : ∀ n ∈ e.nodes, (∀ d, (n.name, d) ∉ foundIn e) → e.names.count n.name ≤ 1 := by
    intro n hn hd
    refine Nat.not_lt.1 fun hc => hd (.duplicateNode, (Adapter.AdapterError.duplicateNode n.name).describe) ?_
    refine List.mem_append_left _ (List.mem_filterMap.2 ⟨.duplicateNode n.name, ?_, rfl⟩)
    unfold Adapter.problems
    simp only [List.mem_append]
    refine .inl (.inl (.inl (.inl (.inr (List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_map_of_mem hn, by simpa using hc⟩))))))
  unfold split at h
  split at h
  · rename_i hf hp
    have hc := (Adapter.problems_eq_nil_iff e).1 hp
    have ho : x ∈ Adapter.orderCandidate e := by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 h
      obtain ⟨S, hS⟩ := Option.isSome_iff_exists.1 (show (Adapter.dependencyOrder e).isSome = true by
        by_cases hd : (Adapter.dependencyOrder e).isSome = true
        · exact hd
        · simp [Adapter.problems, hd] at hp)
      have hmem := (Adapter.dependencyOrder_sound e S hS).1 n hn
      unfold Adapter.dependencyOrder at hS
      split at hS
      · cases hS; exact hmem
      · cases hS
    refine (placed_sound (fun n _ d hd => by rw [hf] at hd; cases hd)
      (fun n hn m hm he => unique_of_count hn hm he (List.nodup_iff_count.1 hc.unique _)) (fun d hd => ?_) (loop_built e _ _ .nil) x ho).1
    unfold Adapter.Content.external
    rw [List.contains_iff_mem.2 hd]; simp
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 h
    unfold healthyPart at hn
    dsimp only at hn
    obtain ⟨-, hp⟩ := List.mem_filter.1 hn
    rw [Lookup.setOf_contains, List.contains_iff_mem] at hp
    have hf : ∀ n ∈ e.nodes.filter (fun n => !(defectsOf (foundIn e)).contains n.name), ∀ d, (n.name, d) ∉ foundIn e := by
      intro n hn d hd
      have := (List.mem_filter.1 hn).2
      rw [(defectsOf_contains (foundIn e) n.name).2 ⟨d, hd⟩] at this
      cases this
    refine (placed_sound hf
      (fun n hn m hm he => unique_of_count (List.mem_filter.1 hn).1 hm he (dup n (List.mem_filter.1 hn).1 (hf n hn))) (fun d hd => ?_)
      (loop_built _ _ _ .nil) n.name hp).1
    unfold Adapter.Content.external
    rw [Bool.and_eq_false_iff]
    refine .inl ?_
    rw [← Bool.not_eq_true, List.contains_iff_mem]
    intro hm
    have := (List.mem_filter.1 hm).2
    rw [Lookup.setOf_contains, List.contains_iff_mem.2 hd] at this
    cases this

/-- 題名: 欠陥のあるテーブルも、欠陥のあるノードに依存するテーブルも、循環の上にあるテーブルも、「範囲内」と診断されることは無い

変数:
* `b` — 診断の始まりで決まったもの
* `asked`、`pool` — 解析器への要求の識別値と、その答え
* `s` — ノードの診断がそろった状態
* `t` — 結果の中の対象 -/
theorem blamed_not_inRange {sha : ByteArray → String} (b : Base sha) (asked : Std.HashMap String String) (pool : Pool) (s : State)
    (t : TargetReport) (ht : t ∈ (result b asked pool s).targets) (hb : Blamed b.content (foundIn b.content) t.name) : .inRange ∉ t.classes := by
  intro h
  obtain ⟨n, _, rfl⟩ := List.mem_map.1 ht
  simp only [Thunk.get] at h hb
  obtain ⟨C, _, _, _, hC, _⟩ := inRange_translates b (b.once pool) asked pool s.done _ n h
  have hname : (judgeOne b (b.once pool) asked pool s.done (isFinal s.done b.content.nodes n.name) n).name = n.name := by
    unfold judgeOne; rw [hC]
  rw [hname] at hb
  rw [b.shared_eq] at hC
  have hC' : Adapter.targetClosure b.healthy.extraction.content n.name = some C := by rw [← targetClosure_eq]; exact hC
  obtain ⟨_, h1, h2, _⟩ := Adapter.targetClosure_sound _ _ _ hC'
  have hm := (h2 _ h1).1
  refine split_sound b.content n.name ?_ hb
  rw [b.healthy_eq] at hm
  unfold withoutDefects at hm
  dsimp only at hm
  split at hm
  · rename_i he
    obtain ⟨m, hmn, hn⟩ := List.mem_map.1 hm
    have := (split_complete b.content m hmn).resolve_right fun hd => by
      unfold Base.content at hd
      rw [List.isEmpty_iff.1 he] at hd; cases hd
    rwa [hn] at this
  · exact hm

end Flowtract.Assess
