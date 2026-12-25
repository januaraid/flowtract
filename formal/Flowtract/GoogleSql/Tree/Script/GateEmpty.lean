import Flowtract.GoogleSql.Tree.Mean
import Flowtract.GoogleSql.Tree.Script.GateShut

/-!
# Flowtract.GoogleSql.Tree.Script.GateEmpty — aggregates over no rows

A source of a statement that is not run has no rows, but an aggregate without GROUP BY makes a row out of none. `startsAgg` computes the function
on no rows and accepts it only if it has a value; `startsAgg_value` says that the meaning the pipeline has permits that value. So
`Flag.Closed.starts` holds for the functions the reader accepts, and a function without a value there is refused.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 外部の処理の答えを 1 つも持たない世界。外部の処理を呼ばない計算は、どの世界でも同じである。 -/
def noWorld : Core.World := ⟨{ Core.Clock.sample with fns := Core.Fns.plain }, fun _ _ _ => .error .external⟩

/-- 意味: 集約関数が、外部の処理でなく、行の無いときに、エラーでない値を持つこと。計算して確かめる。 -/
def _root_.Flowtract.GoogleSql.Core.AggFn.starts (a : Core.AggFn) : Bool := !a.external && (a.run noWorld (.top "") (default : Core.Shuffle Core.Row).still []).ok

/-- 意味: 呼び出された関数が、意味を定めた集約関数で、行の無いときに、エラーでない値を持つこと。 -/
def startsAgg (f : Fn) (t : Ty) : Bool := (t.sql?.bind (aggOf f.name)).any (·.starts)

/-- 題名: 行の無いときに値を持つと計算で確かめた集約関数には、行の無いとき、エラーでない値が許される

変数:
* `D` — 宣言
* `w` — 世界
* `node` — ノードの名前
* `f` — 関数
* `t` — 結果の型 -/
theorem startsAgg_value {D : Decls} {w : Core.World} {node : String} {f : Fn} {t : Ty} (hD : D.extern? f.name f.sig = none) (h : startsAgg f t = true) :
    ∃ v, (meaning D w node).agg f t [] (.ok v) := by
  obtain ⟨a, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  simp only [Core.AggFn.starts, Bool.and_eq_true, Bool.not_eq_true'] at h2
  refine ⟨(a.run w (.top node) (default : Core.Shuffle Core.Row).still []).val, .top node, default, rfl, ?_⟩
  simp only [hD]
  refine ⟨a, h1, .inr ⟨?_, rfl⟩⟩
  rw [Core.AggFn.run_world (w' := noWorld) (s' := .top "") h2.1]
  exact h2.2

theorem startsAgg_known {f : Fn} {t : Ty} (h : startsAgg f t = true) : hasMeaning f.name = true := by
  obtain ⟨a, h1, _⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨s, -, h1⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨g, hg, -⟩ := Option.bind_eq_some_iff.1 h1
  simp [hasMeaning, isAgg, hg]

end Flowtract.GoogleSql.Tree
