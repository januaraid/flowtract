import Flowtract.GoogleSql.Core.Groups
import Flowtract.GoogleSql.Core.Check

/-!
# Flowtract.GoogleSql.Core.Ntile — the number that NTILE gives needs no premise

`PosFn.value` writes the smaller of the bucket and of the number of buckets, so that the value has its type without a premise. Here it is proved that this changes no
result: wherever a window function is computed, its row is one of the partition (`Den.window_congr`), and there the bucket is not greater (`WinFn.ntile_run`).
-/

namespace Flowtract.GoogleSql.Core

/-- 題名: NTILE が返す番号は、行のある所では、組の番号そのものである

**The bound that the definition of the value has changes no result.**

変数:
* `s` — 区画の並べた行と、行の位置
* `v` — エンジンの選ぶ値。NTILE は使わない -/
theorem PosFn.ntile_value {s : Spot} (v : Value) (hf : PosFn.fits .ntile ((s.rows[s.row]?).getD []) = true) (hr : s.row < s.rows.length) :
    PosFn.value v s .ntile = some (.int (PosFn.bucket s.rows.length (intOf (s.cell s.row 0)).toNat s.row)) := by
  have hk : 0 < (intOf (s.cell s.row 0)).toNat := by
    unfold Spot.cell
    unfold PosFn.fits at hf
    dsimp only at hf
    split at hf
    · rename_i k h
      rw [h]
      have := of_decide_eq_true hf
      show 0 < k.toNat
      omega
    · cases hf
  show some (Datum.int (min _ _)) = _
  have := PosFn.bucket_le hk hr
  congr 2
  omega

/-- 題名: ウィンドウの中のどの行でも、NTILE の結果は、組の番号そのものか、引数を受け付けないエラーである

変数:
* `w`、`s`、`ord` — 世界、場所、エンジンの選択
* `args`、`fr`、`dirs` — 引数の数、枠、並べる向き
* `rows`、`i` — 区画の並べた行と、行の位置 -/
theorem WinFn.ntile_run {w : World} {s : Site} {ord : Shuffle Row} {args : Nat} {fr : Option Frame} {dirs : List Dir} {rows : List Row} {i : Nat} (hi : i < rows.length) :
    WinFn.run w s ord rows i (.pos .ntile args fr dirs) =
      if PosFn.fits .ntile (((winArgs args rows)[i]?).getD []) then
        .pure (some (.int (PosFn.bucket rows.length (intOf ((((winArgs args rows)[i]?).getD [])[0]?.getD none)).toNat i)))
      else ⟨none, false, [.argument]⟩ := by
  have hl : (winArgs args rows).length = rows.length := by simp [winArgs]
  show PosFn.run .ntile _ _ = _
  unfold PosFn.run
  by_cases h : PosFn.fits .ntile (((winArgs args rows)[i]?).getD []) = true
  · rw [ite_eq_left h]
    refine (ite_eq_left h).trans ?_
    show EDen.pure (PosFn.value _ (spotOf (winArgs args rows) dirs (winKey args rows) fr i) .ntile) = _
    rw [PosFn.ntile_value _ h (show i < (winArgs args rows).length by rwa [hl])]
    show EDen.pure (some (.int (PosFn.bucket (winArgs args rows).length _ i))) = _
    rw [hl]; rfl
  · rw [ite_eq_right h]; exact ite_eq_right h

/-- 題名: ウィンドウ関数は、区画の中にある行についてだけ計算される

**Two functions that agree on every row of a partition give the same window.** So what `WinFn.ntile_run` says of the rows there are, it says of every result.

変数:
* `keys`、`order`、`dirs`、`args` — 区画の列、並べる列、その向き、引数
* `run`、`run'` — 区画の番号と行と位置から、値を計算する 2 つの方法
* `sh`、`sh'`、`part`、`place` — エンジンの選択
* `d` — 入力 -/
theorem Den.window_congr {keys order : List CellFn} {dirs : List Dir} {args : List CellFn} {run run' : Nat → List Row → Nat → EDen}
    {sh : Nat → Shuffle Row} {sh' : Nat → Shuffle Cells} {part : Nat → Part} {place : Nat → Nat} {d : Den} (h : ∀ j rows i, i < rows.length → run j rows i = run' j rows i) :
    Den.window keys order dirs args run sh sh' part place d = Den.window keys order dirs args run' sh sh' part place d := by
  have same : ∀ {α β : Type} [DecidableEq β] {p : α → β} {o : α → Row} {ds : List Dir} {s : Nat → Shuffle α} {f f' : Nat → List α → Nat → EDen} {n : Nat → Nat} {rows : List α},
      (∀ j g i, i < g.length → f j g i = f' j g i) → Den.windowOf p o ds s f n rows = Den.windowOf p o ds s f' n rows := by
    intro α β _ p o ds s f f' n rows hf
    unfold Den.windowOf
    have : ∀ x : (β × List α) × Nat, ((Den.sorted o ds (s x.2) x.1.2).zipIdx.map fun y => (y.1, f (n x.2) (Den.sorted o ds (s x.2) x.1.2) y.2)) =
        (Den.sorted o ds (s x.2) x.1.2).zipIdx.map fun y => (y.1, f' (n x.2) (Den.sorted o ds (s x.2) x.1.2) y.2) := fun x =>
      List.map_congr_left fun y hy => by
        obtain ⟨a, i⟩ := y
        rw [hf _ _ _ (List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 hy)).1]
    simp only [this]
  unfold Den.window
  simp only [same (f := fun j g i => run j (g.map (rowOf args)) i) (f' := fun j g i => run' j (g.map (rowOf args)) i) fun j g i hi => h j _ i (by rwa [List.length_map]),
    same (f := fun j g i => Den.onCellRows args (run j · i) g) (f' := fun j g i => Den.onCellRows args (run' j · i) g) fun j g i hi => by
      unfold Den.onCellRows
      split
      · rename_i rows hr; exact h j rows i (by rw [fullRows_length hr, List.length_map]; exact hi)
      · rfl]

end Flowtract.GoogleSql.Core
