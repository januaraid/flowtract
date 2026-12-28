import Flowtract.Viewer.Results

/-!
# Flowtract.Viewer.ColumnsShown — the output columns of a target on the overview

They stand there with and without a result: the block does not look at one.
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)

/-- The row of a column in the table of output columns: its position, name, type and, where the columns say it, whether it can be NULL. -/
def columnLine (cs : List (String × String × String)) (x : String × String × String) (i : Nat) : Node :=
  el .tr ([el .td [toString (i + 1)], el .td [code x.1], el .td [x.2.1]] ++ when (cs.any fun c => c.2.2 != "") [el .td [nullWord x.2.2]])

theorem columnLine_there (cs : List (String × String × String)) (cap : String) {x : String × String × String} {i : Nat} (hx : cs[i]? = some x) :
    Has (columnsTable cs cap) (columnLine cs x i) := by
  unfold columnsTable
  exact has_el (.head _) (has_el (k := columnLine cs x i) (List.mem_append_right _ (List.mem_map.2 ⟨(x, i), List.mem_zipIdx_iff_getElem?.2 hx, rfl⟩)) has_self)

/-- 題名: 概要の「出力の列」を開くと、その検証対象の、カタログのデータにあるどの列の名前と型も見える。検証結果があっても無くても同じである

結果のファイルを使えないときは、その検証対象は、使えないファイルの一覧に挙がるので、除く。

変数:
* `c` — ページを作る内容
* `name` — 検証対象の名前。例: `mart.valid_orders`
* `title` — 検証対象の題名
* `x` — 列。名前、型、NULL の扱い
* `i` — 列の位置 -/
theorem columns_there (c : Ctx) (name title : String) (h : (name, title) ∈ (J.l c.P.cat "targets").map fun t => (J.s t "name", J.s t "title"))
    (hl : ((J.l (J.get c.P.cat "status") "unusable").any (J.s · "target" == name)) = false) (ho : c.kept ("f:cols|" ++ name) = true)
    {x : String × String × String} (hx : x ∈ cols (J.get (targetOf c.P name) "columns")) :
    let cs := cols (J.get (targetOf c.P name) "columns")
    Has c.projectPage (columnsTable cs name) ∧
      ∃ i, cs[i]? = some x ∧ Has (columnsTable cs name) (columnLine cs x i) ∧ Says (columnLine cs x i) x.1 ∧ Says (columnLine cs x i) x.2.1 := by
  have hne : (cols (J.get (targetOf c.P name) "columns")).isEmpty = false := by
    cases hc : cols (J.get (targetOf c.P name) "columns") with
    | nil => rw [hc] at hx; cases hx
    | cons => rfl
  have block : ∀ y, Has (columnsTable (cols (J.get (targetOf c.P name) "columns")) name) y → ∃ k ∈ c.outputColumns name, Has k y := fun y hy => by
    unfold Ctx.outputColumns; dsimp only
    refine ⟨_, List.mem_append_right _ (by simp only [when, hne, Bool.not_false, ite_true]; exact .head _), ?_⟩
    unfold Ctx.kfold
    exact block_body (show c.kept ("f:" ++ ("cols|" ++ name)) = true by rw [← String.append_assoc]; exact ho) (.head _) hy
  have page : ∀ y, (∃ k ∈ c.outputColumns name, Has k y) → Has c.projectPage y := by
    rintro y ⟨k, hk, hy⟩
    unfold Ctx.projectPage; dsimp only
    by_cases hr : (J.some? (resultFor c.P name) && c.P.targetStatus.contains name) = true
    · refine has_el (k := c.targetBlock name title c.premiseRows.1) ?_ ?_
      · iterate 7 refine List.mem_append_left _ ?_
        exact List.mem_append_right _ (List.mem_map.mpr ⟨(name, title), List.mem_filter.mpr ⟨List.mem_append_left _ h, hr⟩, rfl⟩)
      · unfold Ctx.targetBlock; dsimp only
        exact has_el (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hk))) hy
    · have hb : (name, title) ∈ ((((J.l c.P.cat "targets").map fun t => (J.s t "name", J.s t "title")) ++
          (((c.P.results ++ J.l (J.get c.P.cat "status") "unusable").map (J.s · "target")).filter fun t => t != "" &&
            !((J.l c.P.cat "targets").map fun t => (J.s t "name", J.s t "title")).any (·.1 == t)).eraseDups.map (·, "")).filter fun n =>
              !(J.some? (resultFor c.P n.1) && c.P.targetStatus.contains n.1) && !(J.l (J.get c.P.cat "status") "unusable").any (J.s · "target" == n.1)) :=
        List.mem_filter.2 ⟨List.mem_append_left _ h, by simp only [Bool.not_eq_true] at hr; simp only [hr, hl]; rfl⟩
      let line := fun n : String × String => el .li (when (n.2 != "") [tn (n.2 ++ " ")] ++ code n.1 :: c.outputColumns n.1)
      have h1 : Has (line (name, title)) y := has_el (List.mem_append_right _ (.tail _ hk)) hy
      have h2 := has_el (t := .ul) (cls := "plain") (as := []) (on := {}) (List.mem_map_of_mem (f := line) hb) h1
      have h3 := has_el (t := .section) (kids := [sect ["検証結果のない検証対象"], _]) (cls := "otr") (as := []) (on := {}) (.tail _ (.head _)) h2
      refine has_el ?_ h3
      iterate 5 refine List.mem_append_left _ ?_
      refine List.mem_append_right _ ?_
      have hne2 := List.isEmpty_eq_false_iff.2 (List.ne_nil_of_mem hb)
      simp only [when]
      rw [ite_eq_left (by rw [hne2]; rfl)]
      exact .head _
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
  exact ⟨page _ (block _ (by unfold columnsTable; exact has_self)), i, hi, columnLine_there _ name hi,
    has_el (.tail _ (.head _)) (has_el (.head _) (has_el (.head _) (has_text _))), has_el (.tail _ (.tail _ (.head _))) (has_el (.head _) (has_text _))⟩

end Flowtract.Viewer
