import Flowtract.GoogleSql.Tree.WrittenForm
import Flowtract.GoogleSql.Tree.Mean
import Flowtract.GoogleSql.Core.Dropped

/-!
# Flowtract.GoogleSql.Tree.NeverFails — a function that the report takes for one that cannot fail has no failure in the meaning

`WrittenForm.folds` leaves out the aggregates and window functions of which `Fn.aggFails` and `Fn.placeFails` say that they cannot fail. Here this is proved of the meaning of the statements as they are written (`Tree.meaning`), so nothing about these two lists is trusted beyond the meaning of the functions themselves.
What remains is a number or a length that is too large for the engine (`Err.size`): a premise of its own names those.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err World SizeOnly)

theorem among_eq {f : Fn} {ns : List String} (h : f.among ns = true) : ∃ n ∈ ns, f.name = "GoogleSQL:" ++ n := by
  obtain ⟨n, hn, e⟩ := List.any_eq_true.1 h
  exact ⟨n, hn, by simpa using e⟩

theorem extremeOf_never {m : Bool} {t : Core.SqlType} {a : Core.AggFn} (h : extremeOf m t = some a) : a.mayFail = false := by
  unfold extremeOf at h
  split at h
  · cases h; rfl
  · cases h; cases m <;> rfl

/-- 意味: 失敗しうるとしない集約関数の、中核での関数は、どれも失敗しうるものではない。 -/
theorem aggOf_never {f : Fn} (h : f.aggFails = false) {t : Core.SqlType} {a : Core.AggFn} (ha : aggOf f.name t = some a) : a.mayFail = false := by
  obtain ⟨n, hn, e⟩ := among_eq (by simpa [Fn.aggFails] using h)
  rw [e] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (change some _ = some a at ha; cases ha; rfl)
    | exact extremeOf_never ha
    | exact nomatch ha

/-- 題名: 失敗しうるとしない集約関数は、書かれた文の意味で、型の合うどの行の並びの上でも失敗しない。残るのは、数や長さが大きすぎることだけである

変数:
* `D`、`w`、`node` — 宣言と契約、その世界、ノード
* `f` — 集約関数。例: COUNT
* `t` — 結果の型
* `rows`、`ts` — 引数の行の並びと、その列の型
* `e` — 起きたエラー -/
theorem agg_never {D : Core.Decls} {E : Decls} {w : World} {node : String} (hw : w.Conforms D.contracts) {f : Fn} (h : f.aggFails = false) (hc : E.extern? f.name f.sig = none) {t : Ty} {rows : List Core.Row} {ts : List Core.SqlType}
    (ha : ∀ a, t.sql?.bind (aggOf f.name) = some a → ∃ u, a.type? D ts = some u) (hr : ∀ r ∈ rows, r.Typed ts) {e : Err} (he : (meaning E w node).agg f t rows (.error e)) : ∃ k, e = .size k := by
  obtain ⟨s, sh, -, he⟩ := he
  rw [hc] at he
  obtain ⟨a, h1, he⟩ := he
  obtain ⟨u, h2⟩ := ha a h1
  obtain ⟨t', -, h3⟩ := Option.bind_eq_some_iff.1 h1
  rcases he with ⟨x, hx, h4⟩ | ⟨-, h4⟩
  · cases h4
    exact Core.AggFn.Safe.errs hw h2 s sh.still hr (Core.AggFn.safe_of (aggOf_never h h3) rows) _ hx
  · cases h4

/-- 題名: 失敗しうるとしない、位置で決まる窓関数は、書かれた文の意味で、どの行でも失敗しない。残るのは、行の番号が大きすぎることだけである

変数:
* `D`、`w`、`node` — 宣言と契約、その世界、ノード
* `f` — 窓関数。例: RANK
* `t`、`nulls` — 結果の型と、NULL の扱いの指定
* `s` — 窓関数が 1 つの行について見るもの
* `n` — 呼び出しに書かれた引数の数
* `e` — 起きたエラー -/
theorem place_never {E : Decls} {w : World} {node : String} {f : Fn} {n : Nat} (hp : f.placed = true) (h : f.placeFails n = false) {t : Ty} {nulls : String} {s : Core.Spot} (hs : ((s.rows[s.row]?).getD []).length ≤ n)
    {e : Err} (he : (meaning E w node).pos f t nulls s (.error e)) : ∃ k, e = .size k := by
  obtain ⟨-, p, v, h1, he⟩ := he
  obtain ⟨t', -, h3⟩ := Option.bind_eq_some_iff.1 h1
  have fits : p.fits ((s.rows[s.row]?).getD []) = true := by
    simp only [Fn.placeFails, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le] at h
    have hn : f.among ["rank", "dense_rank", "percent_rank", "cume_dist", "row_number", "first_value", "last_value"] = true ∨ (f.among ["lag", "lead"] = true ∧ n < 2) := by
      unfold Fn.placed Fn.rankSettled at hp
      simp only [Fn.among, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.or_eq_false_iff] at hp h ⊢
      grind
    rcases hn with hn | ⟨hn, hl⟩
    · obtain ⟨m, hm, e'⟩ := among_eq hn
      rw [e'] at h3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        obtain ⟨g, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
        cases h4
        first
          | (unfold posNames.plain at h5; split at h5 <;> cases h5; rfl)
          | (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h5; rfl)
    · obtain ⟨m, hm, e'⟩ := among_eq hn
      rw [e'] at h3
      have h0 : ((s.rows[s.row]?).getD [])[1]? = none := List.getElem?_eq_none (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      all_goals
        obtain ⟨g, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
        cases h4
        unfold posNames.plain at h5
        split at h5 <;> cases h5
        simp only [Core.PosFn.fits, h0]
  rcases he with ⟨x, hx, h4⟩ | ⟨-, h4⟩
  · cases h4
    rcases Core.PosFn.run_errs hx with ⟨-, h5⟩ | ⟨rfl, -⟩
    · rw [fits] at h5; cases h5
    · exact ⟨_, rfl⟩
  · cases h4

end Flowtract.GoogleSql.Tree
