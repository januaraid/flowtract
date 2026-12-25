import Flowtract.GoogleSql.Tree.Stages
import Flowtract.GoogleSql.Tree.Script.Rename

/-!
# Flowtract.GoogleSql.Tree.Script.Apart — the inside of a script stays inside

A script becomes several nodes, and only the last content of its table is meant for the nodes after it. `Stages.apart` is the
check that no statement reads what belongs to the inside of another node. The conversion knows no such name when it converts a
statement, and gives no node the name of the working table of a recursion, so the check refuses nothing it accepts; it is here because the comparison of a pipeline with its statements
(`Script.Runs`) needs it as a fact.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: ノードの処理の、どの場合の文も並べたもの。 -/
def Stage.every (n : String) : Stage → List Node
  | .single v s => [⟨n, v, s⟩]
  | .cached s => [⟨Core.refreshOf n, false, s⟩, ⟨n, true, s⟩]
  | .script s _ => s
  | .update c u r => c ++ u ++ r.getD []

/-- 意味: 名前 `m` が、どれかのノードの処理の途中のものであること。 -/
def Stages.hides (es : Stages) (m : String) : Bool := es.any fun x => (x.2.made x.1).contains m && x.2.own? x.1 != some m

/-- 意味: どの文も、ほかのノードの処理の途中のものを読まず、再帰の作業テーブルの名前を持つ途中のものが無いこと。 -/
def Stages.apart (es : Stages) : Bool :=
  !es.hides Core.workName && es.all fun x => (x.2.every x.1).all fun y => y.stmt.scan.only fun m => !es.hides m || (x.2.names x.1).contains m

/-- The statements of a case are among all statements. -/
theorem Stage.nodes_every (n : String) (b : Core.Branch) (x : Stage) : ∀ y ∈ x.nodes n b, y ∈ x.every n := by
  cases x with
  | single => exact fun _ h => h
  | cached => exact fun _ h => h
  | script => exact fun _ h => h
  | update c u r =>
    intro y hy
    simp only [Stage.nodes] at hy
    simp only [Stage.every, List.mem_append]
    cases r <;> cases h1 : b.present <;> cases h2 : b.refresh <;> simp_all

end Flowtract.GoogleSql.Tree
