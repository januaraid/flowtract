import Flowtract.GoogleSql.Core.Several
import Flowtract.GoogleSql.Core.Keeps

/-!
# Flowtract.GoogleSql.Core.AggRows — one row of a GROUP BY, and a SUM from bounds

What a proof about an aggregation needs again and again: where a row of a GROUP BY comes from (`Rel.agg_mem`), that a SUM cannot overflow because
its values and their number are bounded (`SumFits.of_bounds`), and how the values it adds pass a select list (`Rel.project_adds`, `Expr.col_cell`).
-/

namespace Flowtract.GoogleSql.Core

/-- 題名: GROUP BY の行は、行のあるグループの行であり、グループの行はどれも入力の行で、キーが同じである

**One row of a GROUP BY**: its group `g` has a row, all rows of `g` are rows below with the key `k`, and no aggregate of the group has an error. -/
theorem Rel.agg_mem {w : World} {db : Database} {ch : Choice} {s : Site} {keys : List Expr} {aggs : List AggCall} {q : Rel}
    (h : ((Rel.agg keys aggs q).den w db ch s (Row.full [])).errs = []) (hk : keys ≠ []) {row : Row}
    (hr : row ∈ ((Rel.agg keys aggs q).den w db ch s (Row.full [])).rows) :
    ∃ (i : Nat) (g : List Row) (k : Row), g ≠ [] ∧ (∀ x ∈ g, x ∈ (q.den w db (ch.kid 0) (s.at 0) (Row.full [])).rows ∧ rowOf (exprsOf w.env (Row.full []) keys) x = k) ∧
      (∀ d ∈ (aggSpec w aggs ch s (Row.full [])).kept i g, d.errs = []) ∧
      row = k ++ ((aggSpec w aggs ch s (Row.full [])).kept i g).map (·.val) := by
  obtain ⟨-, h1, h2⟩ := Rel.agg_rows (o := []) h
  rw [h2] at hr
  obtain ⟨⟨⟨k, g⟩, i⟩, hx, rfl⟩ := List.mem_map.1 hr
  have hg := List.fst_mem_of_mem_zipIdx hx
  have hne : (exprsOf w.env (Row.full []) keys).isEmpty = false := by
    cases keys with
    | nil => exact absurd rfl hk
    | cons => rfl
  simp only [Den.keptGroups, hne, Bool.false_eq_true, ↓reduceIte, Den.groups, List.mem_map, Prod.mk.injEq] at hg
  obtain ⟨k', hk', rfl, rfl⟩ := hg
  obtain ⟨r, hr, e⟩ := Den.mem_keysOf.1 hk'
  exact ⟨i, _, _, List.ne_nil_of_mem (Den.mem_groupOf.2 ⟨hr, e⟩), fun x hx => Den.mem_groupOf.1 hx, h1 _ hx, rfl⟩

/-- 題名: 足す値がどれも `-b` から `b` までで、個数が `n` 以下なら、`n * b` が INT64 に収まるとき、SUM は桁あふれしない

NULL は 0 と数える（`intOf`）。 -/
theorem SumFits.of_bounds {vs : List Value} {b n : Nat} (hl : vs.length ≤ n) (hb : n * b ≤ 9223372036854775807)
    (h : ∀ v ∈ vs, -(b : Int) ≤ intOf v ∧ intOf v ≤ b) : SumFits vs := by
  have : ∀ vs : List Value, (∀ v ∈ vs, -(b : Int) ≤ intOf v ∧ intOf v ≤ b) →
      0 ≤ posSum vs ∧ posSum vs ≤ (vs.length * b : Nat) ∧ negSum vs ≤ 0 ∧ -((vs.length * b : Nat) : Int) ≤ negSum vs := by
    intro vs
    induction vs with
    | nil => intro _; simp [posSum, negSum]
    | cons v vs ih =>
      intro h
      have h1 := h v List.mem_cons_self
      have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp only [posSum, negSum, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Int.natCast_add] at h2 ⊢
      omega
  have h1 := this vs h
  have h2 : ((vs.length * b : Nat) : Int) ≤ 9223372036854775807 := Int.ofNat_le.2 (Nat.le_trans (Nat.mul_le_mul_right b hl) hb)
  simp only [SumFits, InInt64, int64Min, int64Max]
  omega

private theorem filterMap_eq {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self, filterMap_eq fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- 題名: 選択リストの上で足される値は、その下で足される値の並びにあり、そこにある回数より多くは現れない

What is added up above a select list are values the expression of the list gives below it, each at most as often as there (`Den.Adds`). `f` reads the columns of the list. -/
theorem Rel.project_adds {w : World} {db : Database} {ch : Choice} {s : Site} {out : Cells} {f g : CellFn} {vs : List Value} {es : List Expr} {q : Rel}
    (h : (q.den w db (ch.kid 0) (s.at 0) out).Adds g vs) (hf : ∀ c, (f (cellsOf (exprsOf w.env out es) c)).cell = (g c).cell) :
    ((Rel.project es q).den w db ch s out).Adds f vs := by
  simp only [Rel.den, Den.project, Den.Adds]
  generalize q.den w db (ch.kid 0) (s.at 0) out = d₀ at h ⊢
  have full : ∀ r ∈ (d₀.settle (d₀.ready (exprsOf w.env out es)) (ch.here.part 1)).rows,
      Row.full (rowOf (exprsOf w.env out es) r) = cellsOf (exprsOf w.env out es) r.full := by
    intro r hr
    rw [Den.settle_rows] at hr
    split at hr
    · rename_i hd
      simp only [Den.ready, Bool.and_eq_true, List.all_eq_true, rowOk] at hd
      simp only [Row.full, rowOf, cellsOf, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      have := hd.2 r hr x hx
      simp only [Row.full] at this
      simp [EDen.cell, this]
    · cases hr
  have h := h.settle (d₀.ready (exprsOf w.env out es)) (ch.here.part 1)
  generalize d₀.settle _ _ = d at h full ⊢
  refine (Below.of_perm (.of_eq ?_)).trans h
  simp only [List.map_map, List.filterMap_append, List.filterMap_map]
  congr 1
  · refine filterMap_eq fun r hr => ?_
    simp only [Function.comp_apply, full r hr, hf]
  · exact filterMap_eq fun c _ => by simp only [Function.comp_apply, hf]

/-- 題名: 選択リストがそのまま渡す列の値は、下の列の値である

`Rel.project_adds` for a column that the select list passes on. -/
theorem Expr.col_cell {env : Env} {o c : Cells} {es : List Expr} {i j : Nat} (h : es[i]? = some (.col j)) :
    ((Expr.col i).eval env o (cellsOf (exprsOf env o es) c)).cell = ((Expr.col j).eval env o c).cell := by
  simp only [Expr.eval, cellsOf, exprsOf, List.map_map, cellAt, List.getElem?_map, h, Option.map_some, Function.comp_apply]
  generalize c[j]? = x
  rcases x with _ | _ | v <;> rfl

end Flowtract.GoogleSql.Core
