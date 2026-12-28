import Flowtract.Translate.StepSound

/-!
# Flowtract.Translate.GoalNodes — every node of a delivered translation is among the nodes of the goals

The nodes of the goals are those of the translation, with the readings of a shared input kept apart. Keeping them apart makes copies of a view and never drops a node.
-/

namespace Flowtract.Translate

variable {sha : ByteArray → String} {i : StepInput}

theorem splitFor_ne_nil (rs : GoogleSql.Tree.Readers) (σ : String → String) (t n : String) (st : GoogleSql.Tree.Stage) : st.splitFor rs σ t n ≠ [] := by
  have : st.split rs n ≠ [] := by
    cases st with
    | single v s => cases v <;> exact List.cons_ne_nil _ _
    | _ => exact List.cons_ne_nil _ _
  unfold GoogleSql.Tree.Stage.splitFor
  split
  · simpa using this
  · exact this

theorem goalNodes_kept (d : Delivered) (rs : GoogleSql.Tree.Readers) {L : List GoogleSql.Tree.Converted} (hl : L.length = (d.trees.splitFor rs d.target).length) :
    ∀ n ∈ d.nodes, ∃ m ∈ d.goalNodes rs L, m.definitionDigest = n.definitionDigest := by
  intro n hn
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (splitFor_ne_nil rs (d.trees.readerNames rs d.target) d.target n.name n.source)
  have hx : (n, e) ∈ d.nodes.flatMap fun n => (n.source.splitFor rs (d.trees.readerNames rs d.target) d.target n.name).map fun e => (n, e) :=
    List.mem_flatMap.2 ⟨n, hn, List.mem_map_of_mem (f := fun e => (n, e)) he⟩
  have hlen := congrArg List.length (goalNodes_trees d rs)
  rw [List.length_map] at hlen
  obtain ⟨k, hk, hk'⟩ := List.mem_iff_getElem.1 hx
  have hkL : k < L.length := by omega
  refine ⟨_, List.mem_iff_getElem.2 ⟨k, by unfold Delivered.goalNodes; rw [List.length_zipWith]; omega, rfl⟩, ?_⟩
  simp only [Delivered.goalNodes, List.getElem_zipWith, hk']

theorem separated_kept {cs : List ContractDecl} {d d' : Delivered} (h : separated cs d = .ok d') (h0 : d.apart = none) :
    ∀ n ∈ d'.nodes, ∃ m ∈ d'.goal.nodes, m.definitionDigest = n.definitionDigest := by
  unfold separated at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i rs hrs
    split at h
    · split at h
      · cases h
        intro n hn
        exact ⟨n, by unfold Delivered.goal; dsimp only; rw [h0]; exact hn, rfl⟩
      · cases h
    · split at h
      · exact absurd h stopReasons_ne
      · rename_i L hL
        split at h
        · cases h
          have hs := congrArg List.length (GoogleSql.Tree.stagesConv_shape (GoogleSql.Tree.Stages.conv_ok hL).2.2.2)
          simp only [List.length_map] at hs
          exact goalNodes_kept d rs hs
        · cases h

/-- 題名: 渡された変換のどのノードも、証明目標のノードの中に、同じ定義のものがある

読み取りの名前を分けるときも、ビューの写しが加わるだけで、ノードは失われない。

変数:
* `sha` — バイト列の SHA-256 を求める関数
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `n` — 変換のノード。例: `stg.orders`
* `m` — 証明目標のノード -/
theorem step_nodes_kept {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∀ n ∈ d.nodes, ∃ m ∈ d.goal.nodes, m.definitionDigest = n.definitionDigest := by
  have h := step_done h
  unfold run at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i d' hfin
            cases h
            unfold finished at hfin
            split at hfin
            · exact absurd hfin stopNeed_ne
            · split at hfin
              · cases hfin
              · split at hfin
                · cases hfin
                split at hfin
                · exact absurd hfin stopReasons_ne
                · split at hfin
                  · cases hfin
                  split at hfin
                  · cases hfin
                  dsimp only at hfin
                  split at hfin
                  case isFalse => cases hfin
                  obtain ⟨d0, hb, rfl⟩ := noticed_ok hfin
                  rw [goal_told]
                  exact separated_kept (spanned_ok (besided_ok hb).1).1 rfl

end Flowtract.Translate
