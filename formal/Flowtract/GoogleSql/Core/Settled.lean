import Flowtract.GoogleSql.Core.Recur
import Flowtract.GoogleSql.Core.Keeps

/-!
# Flowtract.GoogleSql.Core.Settled — the rows of a query and no others

What a statement writes to a table with limits (NOT NULL, a length, a precision) is checked on the rows it writes. In a plan the check stands above
`Rel.settled`, a recursion that adds no row: the expressions above it meet the rows of the query and never a row that a condition drops.
-/

namespace Flowtract.GoogleSql.Core

variable {w : World} {db : Database} {q : Rel} {cs : List Expr} {ch : Choice} {s : Site} {out : Cells}

/-- 意味: 問い合わせ `q` の結果の行だけを、上の式に渡すもの。行を足さない再帰で、`cs` はその列ごとの NULL。
繰り返しの条件は、計画の中の形（`Closure.Steps.table` に渡す形）で書く。 -/
abbrev Rel.settled (q : Rel) (cs : List Expr) : Rel :=
  .recur false q (.filter (.conn false [.lit .bool (some (.bool false))]) (.project cs (.values [] [[]])))

/-- 意味: 式が、どれも定数であること。 -/
def Expr.allLit (cs : List Expr) : Bool := cs.all fun | .lit .. => true | _ => false

theorem Rel.settled_step (h : Expr.allLit cs = true) {db : Database} {ch : Choice} {s : Site} :
    let d := (Rel.filter (.conn false [.lit .bool (some (.bool false))]) (.project cs (.values [] [[]]))).den w db ch s out
    d.rows = [] ∧ d.ok = true ∧ d.errs = [] := by
  have hl : ∀ c, ∀ f ∈ exprsOf w.env out cs, (f c).ok = true ∧ (f c).errs = [] := fun c f hf => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hf
    have h1 := List.all_eq_true.1 h e he
    cases e <;> first | exact ⟨rfl, rfl⟩ | cases h1
  have h2 : (∀ f ∈ exprsOf w.env out cs, (f []).ok = true) = True := eq_true fun f hf => (hl [] f hf).1
  have h3 : ∀ c, Expr.eval w.env out c (.conn false [.lit .bool (some (.bool false))]) = .pure (some (.bool false)) := fun _ => rfl
  simp [Rel.den, Den.filter, Den.project, Den.settle, Den.ready, Den.reach, rowOk, h2, h3, EDen.pure, errsOn, Row.full, Value.isTrue]
  exact fun f hf => (hl [] f hf).2

/-- 意味: 実行計画の演算が、行を足さない再帰（`Rel.settled` の形）であること。SQL の再帰は、自分の行を読むので、この形にならない。 -/
def Rel.isSettled : Rel → Bool
  | .recur _ _ (.filter _ (.project _ (.values [] _))) => true
  | _ => false

/-- 題名: 結果の行だけを渡す形は、元の問い合わせと同じ行を渡し、同じエラーを持ち、ほかの行を上の式に渡さない

意味: 上の式が計算される行（`reach`）は、結果の行だけである。条件が落とす行は、含まれない。 -/
theorem Rel.settled_den (h : Expr.allLit cs = true) : let d := (q.settled cs).den w db ch s out
    let b := q.den w db (ch.kid 0) (s.at 0) out
    d.ok = b.ok ∧ d.errs = b.errs ∧ d.rows = (if b.ok then b.rows else []) ∧ d.reach = d.rows.map Row.full := by
  intro d b
  have step : ∀ (i : Nat) (t : List Row), let d := (Rel.filter (.conn false [.lit .bool (some (.bool false))]) (.project cs (.values [] [[]]))).roundOf w db ch s out i t
    d.rows = [] ∧ d.ok = true ∧ d.errs = [] := fun i t => Rel.settled_step h
  have hd : d = Den.recur false b (Rel.roundOf w db (.filter (.conn false [.lit .bool (some (.bool false))]) (.project cs (.values [] [[]]))) ch s out) := Rel.den_recur
  have rounds : ∀ new, Den.rounds false (Rel.roundOf w db (.filter (.conn false [.lit .bool (some (.bool false))]) (.project cs (.values [] [[]]))) ch s out) iterationLimit 0 new new = ⟨new, true, [], [], []⟩ := fun new => by
    unfold iterationLimit
    rw [Den.rounds]
    split
    · rfl
    · obtain ⟨h1, h2, h3⟩ := step 0 new
      simp [Den.turn, h1, h2, h3, Den.after, Den.fresh, Den.rounds, Den.limitErrs]
  rw [hd]
  unfold Den.recur Den.turn
  cases hb : b.ok <;> simp [rounds, Den.after, Den.fresh, Den.reach]

/-- 題名: 結果の行だけを渡す形に残る危険は、元の問い合わせの危険だけである -/
theorem Rel.settled_risks {D : Decls} (h : Expr.allLit cs = true) (hq : q.Risks D w db (ch.kid 0) (s.at 0) out) : (q.settled cs).Risks D w db ch s out := by
  refine Rel.recur_risks (L := fun i _ => i = 0) (n := 0) (by decide) hq (fun _ _ => rfl) (fun i t _ _ => ⟨Rel.quiet_risks _ ?_ _ _ _, ?_⟩) fun _ _ h => Nat.le_of_eq h
  · have h1 : cs.all (·.static) = true := List.all_eq_true.2 fun e he => by
      have h2 := List.all_eq_true.1 h e he
      cases e <;> first | rfl | cases h2
    simp only [Rel.quiet, h1, Bool.and_true]; rfl
  · rw [(Rel.settled_step h).1]; nofun

/-! ## The check of what is written -/

/-- 意味: 文が書く行の検査。問い合わせ `q`（`n` 列）の結果の行ごとに、式 `bad` が TRUE ならエラー、そうでなければ行の `os` の位置の列を渡す。
`m` はエラーの文。 -/
abbrev Rel.checked (n : Nat) (bad : Expr) (m : String) (os : List Nat) (q : Rel) (cs : List Expr) : Rel :=
  .project (os.map .col) (.project ((List.range n).map .col ++ [.col n, .ite (.col n) (.call (.builtin (.other .raise)) [.lit .string (some (.str m))]) (.lit .int64 none)])
    (.project ((List.range n).map .col ++ [bad]) (q.settled cs)))

theorem rowOf_picks {env : Env} {out : Cells} {r : Row} {is : List Nat} (h : ∀ i ∈ is, i < r.length) :
    rowOf (exprsOf env out (is.map .col)) r = is.map fun i => r[i]?.getD none := by
  simp only [rowOf, exprsOf, List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have h2 := h i hi
  have h1 : r[i]? = some r[i] := List.getElem?_eq_getElem h2
  simp [Expr.eval, cellAt_full h1, EDen.pure, h1]

theorem range_getD {r : Row} : (List.range r.length).map (fun i => r[i]?.getD none) = r := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < r.length
  · simp [h]
  · simp [Nat.not_lt.1 h]

variable {o : Row} {n : Nat} {bad : Expr} {m : String} {os : List Nat}

theorem Rel.checked_row {env : Env} {r : Row} (hr : r.length = n) :
    rowOf (exprsOf env out ((List.range n).map .col ++ [bad])) r = r ++ [(bad.eval env out r.full).val] := by
  subst hr
  rw [rowOf_append, rowOf_picks (by simp), range_getD]; rfl

/-- 題名: 書く行のどれも制約に反しなければ、書く行の検査は失敗しない

意味: 示すことは、問い合わせの結果の行についてだけである。条件が落とす行については、何も示さなくてよい。

変数:
* `h`: 列ごとの NULL が定数であること。`by decide` で示す。
* `hb`: 検査の式が、失敗しえない形であること。`by decide` で示す。
* `hq`: 問い合わせそのものに残る危険について。
* `hr`: 問い合わせの結果の行が `n` 列で、検査の式が FALSE であること。 -/
theorem Rel.checked_risks {D : Decls} (h : Expr.allLit cs = true) (hb : bad.static = true) (hq : q.Risks D w db (((ch.kid 0).kid 0).kid 0 |>.kid 0) ((((s.at 0).at 0).at 0).at 0) o.full)
    (hr : ∀ r ∈ (q.den w db (((ch.kid 0).kid 0).kid 0 |>.kid 0) ((((s.at 0).at 0).at 0).at 0) o.full).rows, r.length = n ∧ (bad.eval w.env o.full r.full).val = some (.bool false)) :
    (Rel.checked n bad m os q cs).Risks D w db ch s o.full := by
  have hcols : ∀ is : List Nat, (is.map Expr.col).all (·.static) = true := fun is => by simp [Expr.static]
  refine ⟨⟨⟨Rel.settled_risks h hq, exprsSafe_static (by simp only [List.all_append, hcols, List.all_cons, hb, List.all_nil]; rfl)⟩, ?_⟩, exprsSafe_static (hcols os)⟩
  intro e he hs c hc
  have he' : e = .ite (.col n) (.call (.builtin (.other .raise)) [.lit .string (some (.str m))]) (.lit .int64 none) := by
    rcases List.mem_append.1 he with he | he
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 he; cases hs
    · rcases List.mem_cons.1 he with rfl | he
      · cases hs
      · exact List.mem_singleton.1 he
  subst he'
  obtain ⟨x, hx, rfl⟩ := Rel.project_reach hc
  obtain ⟨-, -, h5, h6⟩ := Rel.settled_den (w := w) (db := db) (q := q) (ch := ((ch.kid 0).kid 0).kid 0) (s := ((s.at 0).at 0).at 0) (out := o.full) h
  rw [h6] at hx
  obtain ⟨r, hy, rfl⟩ := List.mem_map.1 hx
  have hx' : r ∈ (q.den w db (((ch.kid 0).kid 0).kid 0 |>.kid 0) ((((s.at 0).at 0).at 0).at 0) o.full).rows := by
    rw [h5] at hy
    split at hy
    · exact hy
    · cases hy
  obtain ⟨-, h7⟩ := hr r hx'
  have h8 : (cellsOf (exprsOf w.env o.full ((List.range n).map .col ++ [bad])) r.full)[n]? = some (bad.eval w.env o.full r.full).cell := by
    simp [cellsOf, exprsOf]
  simp only [Expr.eval, cellAt, h8, EDen.cell]
  cases hk : (bad.eval w.env o.full r.full).ok with
  | false => simp [EDen.absent, EDen.ite, SizeOnly]
  | true =>
    simp only [ite_true, EDen.pure, EDen.ite, Bool.not_true, h7, Bool.false_eq_true, ite_false]
    simp [Value.isBoolish, Value.isTrue, SizeOnly]

/-- 題名: 書く行の検査は、エラーが無ければ、問い合わせの結果の行を、選んだ列だけにして渡す -/
theorem Rel.checked_rows (h : Expr.allLit cs = true) (hr : ∀ r ∈ (q.den w db (((ch.kid 0).kid 0).kid 0 |>.kid 0) ((((s.at 0).at 0).at 0).at 0) o.full).rows, r.length = n)
    (ho : ∀ i ∈ os, i < n) (he : ((Rel.checked n bad m os q cs).den w db ch s o.full).errs = []) :
    (q.den w db (((ch.kid 0).kid 0).kid 0 |>.kid 0) ((((s.at 0).at 0).at 0).at 0) o.full).errs = [] ∧
      ((Rel.checked n bad m os q cs).den w db ch s o.full).rows =
        (q.den w db (((ch.kid 0).kid 0).kid 0 |>.kid 0) ((((s.at 0).at 0).at 0).at 0) o.full).rows.map fun r => os.map fun i => r[i]?.getD none := by
  obtain ⟨h1, e1⟩ := Rel.project_rows he
  obtain ⟨h2, e2⟩ := Rel.project_rows h1
  obtain ⟨h3, e3⟩ := Rel.project_rows h2
  obtain ⟨-, h4, h5, -⟩ := Rel.settled_den (w := w) (db := db) (q := q) (ch := ((ch.kid 0).kid 0).kid 0) (s := ((s.at 0).at 0).at 0) (out := o.full) h
  rw [h4] at h3
  refine ⟨h3, ?_⟩
  rw [e1, e2, e3, h5, q.den_good _ _ _ _ _ h3, ite_eq_left rfl, List.map_map, List.map_map]
  refine List.map_congr_left fun r hm => ?_
  have hl := hr r hm
  simp only [Function.comp]
  rw [Rel.checked_row hl, show ((List.range n).map Expr.col ++ [Expr.col n, .ite (.col n) (.call (.builtin (.other .raise)) [.lit .string (some (.str m))]) (.lit .int64 none)]) =
    (List.range (n + 1)).map Expr.col ++ [.ite (.col n) (.call (.builtin (.other .raise)) [.lit .string (some (.str m))]) (.lit .int64 none)] by simp [List.range_succ],
    Rel.checked_row (by simp [hl]), rowOf_picks fun i hi => by simp [hl]; have := ho i hi; omega]
  refine List.map_congr_left fun i hi => ?_
  have := ho i hi
  rw [List.append_assoc, List.getElem?_append_left (by omega)]

end Flowtract.GoogleSql.Core
