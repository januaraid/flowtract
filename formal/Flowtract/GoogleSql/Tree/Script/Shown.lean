import Flowtract.GoogleSql.Tree.Stages
import Flowtract.GoogleSql.Tree.Script.Rename

/-!
# Flowtract.GoogleSql.Tree.Script.Shown — do the views of earlier nodes show a table that a script writes

BigQuery evaluates a logical view when it is read. A script that writes a table and then reads a view over that table finds what it wrote, while the model gives the reader the content that the view had before the script.
`viewsApart` is the check that this cannot happen: no view of the nodes that stand before names a table that the script writes, by its own name or by the name of its content after an update (`Core.after`).
`ReferenceViews` proves what it is for.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 名前 `k` が、テーブル `w` の名前か、更新した後の `w` の内容の名前（`Core.after`）であること。 -/
def shows (k w : String) : Bool := k == w || k == Core.after w

/-- 意味: 名前 `k` が、テーブル `ws` のどれも指さないこと。 -/
def unshown (ws : List String) (k : String) : Bool := !ws.any (shows k)

/-- 意味: 処理が置くビューの問い合わせ。どの場合のものも含む。 -/
def Stage.views : Stage → List Stmt
  | .single v s => if v then [s] else []
  | .cached s => [s]
  | .script ns _ => (ns.filter (·.isView)).map (·.stmt)
  | .update c u r w => ((everyCase c u r w).filter (·.isView)).map (·.stmt)

/-- **No view of the nodes `es` shows a table of `ws`.**

意味: 処理 `es` の置くどのビューの問い合わせも、テーブル `ws` のどれも、その名前でも、更新した後の名前でも、読まないこと。再帰の作業テーブルの名前も、`ws` のものではない。 -/
def viewsApart (es : Stages) (ws : List String) : Bool := es.all fun e => e.2.views.all fun s => s.scan.only (unshown ws) && unshown ws Core.workName

theorem Stage.nodes_views {n : String} {b : Core.Branch} {s : Stage} : ∀ y ∈ s.nodes n b, y.isView = true → y.stmt ∈ s.views := by
  intro y hy hv
  cases s with
  | single v s =>
    cases List.mem_singleton.1 hy
    simp only at hv
    simp [Stage.views, hv]
  | cached s =>
    simp only [Stage.nodes, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · cases hv
    · exact List.mem_singleton_self _
  | script ns _ => exact List.mem_map_of_mem (List.mem_filter.2 ⟨hy, hv⟩)
  | update c u r w =>
    refine List.mem_map_of_mem (List.mem_filter.2 ⟨?_, hv⟩)
    simp only [Stage.nodes] at hy
    simp only [everyCase, List.mem_append]
    split at hy
    · cases r with
      | none => dsimp only [Option.elim] at hy; split at hy <;> simp [hy]
      | some r =>
        dsimp only [Option.elim] at hy
        split at hy
        · cases w <;> simp_all
        · simp [hy]
    · split at hy <;> simp [hy]

end Flowtract.GoogleSql.Tree
