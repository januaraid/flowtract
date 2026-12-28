import Flowtract.Translate.Readings
import Flowtract.Translate.Delivered
import Flowtract.GoogleSql.Core.Beside

/-!
# The check of the tables written beside the pipeline

A statement around the query of a node may write a table that is no node, such as a log (`Adapter.RawNode.beside`). The conversion refuses the script if another node reads
that table by name (`besideFault?`). Here the same is asked of the pipeline of the goals, of every name the table has there: `Delivered.besideNames`. It is what
`Core.Stages.aside_run` needs to know of the nodes that do not write the table.
-/

namespace Flowtract.Translate

/-- 意味: 証明目標のパイプラインで、テーブル `w` を指す名前のすべて。`w` とその写し、`w` を指す入力の読み取りの名前、どれかのノードの文が作る `w` とその写しの版。 -/
def Delivered.besideNames (d : Delivered) (w : String) : List String :=
  w :: GoogleSql.Tree.copyName w :: ((d.goal.inputs.map (·.table)).filter (inputNamed d.readings · == w) ++
    d.goal.nodes.flatMap fun n => versionsLeft n.name n.source w ++ versionsLeft n.name n.source (GoogleSql.Tree.copyName w))

/-- 意味: 前後の文が書くほかのテーブルのどれについても、対象の名前がそのテーブルの名前（`besideNames`）でなく、それを書かないどのノードも、証明目標のパイプラインで、
そのどの名前も読まないこと。`beside` は、ノードの名前と、その前後の文が書くほかのテーブルの一覧。 -/
def Delivered.keepsBeside (beside : List (String × List String)) (d : Delivered) : Bool :=
  beside.all fun e => e.2.all fun w =>
    let ws := d.besideNames w
    !ws.contains (d.goal.stages.final d.target) && d.goal.nodes.all fun n => (beside.any fun m => m.1 == n.name && m.2.contains w) || n.stage.keepsOut ws

theorem Delivered.keepsBeside_ok {beside : List (String × List String)} {d : Delivered} (h : d.keepsBeside beside = true) {n w : String} {ws : List String}
    (hn : (n, ws) ∈ beside) (hw : w ∈ ws) : d.goal.stages.final d.target ∉ d.besideNames w ∧
      ∀ m ∈ d.goal.nodes, (∃ vs, (m.name, vs) ∈ beside ∧ w ∈ vs) ∨ m.stage.keepsOut (d.besideNames w) = true := by
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h _ hn) _ hw
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.contains_iff_mem] at h1
  refine ⟨by simpa using h1.1, fun m hm => (h1.2 m hm).imp_left ?_⟩
  rintro ⟨⟨a, vs⟩, h2, h3, h4⟩
  exact ⟨vs, h3 ▸ h2, h4⟩

end Flowtract.Translate
