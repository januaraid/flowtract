import GModel.Lemmas
import GModel.Moments

/-!
# Two holes of the model, and the price of closing them by `GModel.Moments`

An independent review found both holes. In each the same content written with a comma join and
WHERE may fail in the model, and the form below may not: `Verified` holds, although the
reference `Rel.EarlyFault` has a failure. **So "verified" in this prototype does not exclude
every failure of that reference.** That BigQuery chooses such a plan is not known.
-/

namespace Cases.Holes

open GModel

def i (n : Int) : Val := .int n
def div100 (e : Expr) : Expr := .call .div [.lit (i 100), e]
def eq (a b : Expr) : Expr := .call .eq [a, b]
def w0 : World := ⟨0, fun _ _ => .error .raised⟩
def two (a b : Table) : Database := fun n => if n = "t" then some a else if n = "u" then some b else none

theorem same_bag (out : Table) : ∀ s t : Table, s.Perm t → s.Perm out → t.Perm out :=
  fun _ _ h h' => h.symm.trans h'

theorem no_late {keys args needs : List RowFn} {aggs : List (Nat → List Row → EDen)} {ch : Choice} {p : List Nat}
    {d : Den} (h : d.drop = []) :
    Den.agg keys args needs aggs (ch.late p) d = Den.agg keys args needs aggs (fun _ => []) d := by
  simp [Den.agg, h]

/-- A window over one row, nothing dropped: no choice is left. -/
theorem window_one {part order args : List RowFn} {dirs : List Dir} {need : RowFn} {f : List Row → Nat → EDen}
    {ch : Choice} {p p' : List Nat} {d : Den} (h : d.drop = []) {r : Row} (hr : d.rows = [r]) :
    Den.window part order dirs args need (ch.order p) f (ch.late p') d =
      Den.window part order dirs args need id f (fun _ => []) d := by
  have hl : ch.late p' [] = [] := List.sublist_nil.1 (ch.late_sub p' [])
  have ho : ch.order p [r] = [r] := List.perm_singleton.1 (ch.perm p _)
  have hk : Den.windowOf part order dirs (ch.order p) f [r] = Den.windowOf part order dirs id f [r] := by
    simp [Den.windowOf, Den.keysOf, Den.groupOf, List.eraseDups_cons, ho]
  simp only [Den.window, h, hr, hl, hk, Den.windowOf_nil]

/-! ## 1. Aggregates and windows over what a join condition drops -/

/-- `SELECT t.k, DIV(100, SUM(t.y)) FROM t JOIN u ON t.k = u.k GROUP BY t.k` -/
def joined : Rel := .project [.col 0, div100 (.col 1)] (.agg [.col 0] [.sum (.col 1)]
  (.join .inner 2 1 (eq (.col 0) (.col 2)) (.table "t") (.table "u")))
/-- The same with `FROM t, u WHERE t.k = u.k`. -/
def joinedWhere : Rel := .project [.col 0, div100 (.col 1)] (.agg [.col 0] [.sum (.col 1)]
  (.filter (eq (.col 0) (.col 2)) (.join .inner 2 1 (.lit (.bool true)) (.table "t") (.table "u"))))
/-- The sum of the key 1 is 0, and 1 has no partner in `u`. -/
def noPartner : Database := two [[i 1, i 0], [i 2, i 5]] [[i 2]]

theorem join_verified : Verified w0 joined noPartner (·.Perm [[i 2, i 20]]) := by
  refine Rel.verified (same_bag _) fun ch => ?_
  simp only [Rel.run, joined, Rel.den]
  rw [no_late rfl]
  exact ⟨rfl, .refl _⟩
theorem join_where_refuted (post : Table → Prop) : ¬ Verified w0 joinedWhere noPartner post :=
  Rel.fails .id (by decide)
/-- The plan: aggregate `t` before the join. -/
theorem join_fault (ch : Choice) : joined.EarlyFault w0 ch noPartner [] [] := by
  refine .one rfl (.one rfl (.left (.table (t := [[i 1, i 0], [i 2, i 5]]) rfl _ _) (.table (t := [[i 2]]) rfl _ _) (.apart (.refl _)))) ?_
  simp only [Rel.on, Rel.den]
  rw [no_late rfl]
  exact fun h => nomatch (show [Err.divByZero] = [] from h)

/-- `SELECT *, SUM(t.y) OVER (PARTITION BY t.k) FROM t JOIN u ON t.k = u.k`: the same hole at a
window. The sum of the key 1 is too large. -/
def over (q : Rel) : Rel := .window [.col 0] [(.col 1, ⟨false⟩)] (.sumRows (.col 1)) q
def windowed : Rel := over (.join .inner 2 1 (eq (.col 0) (.col 2)) (.table "t") (.table "u"))
def windowedWhere : Rel :=
  over (.filter (eq (.col 0) (.col 2)) (.join .inner 2 1 (.lit (.bool true)) (.table "t") (.table "u")))
def tooLarge : Database := two [[i 1, i int64Max], [i 1, i int64Max], [i 2, i 5]] [[i 2]]

theorem window_verified : Verified w0 windowed tooLarge (·.Perm [[i 2, i 5, i 2, i 5]]) := by
  refine Rel.verified (same_bag _) fun ch => ?_
  simp only [Rel.run, windowed, over, Rel.den]
  rw [window_one (r := [i 2, i 5, i 2]) rfl rfl]
  exact ⟨rfl, .refl _⟩
theorem window_where_refuted (post : Table → Prop) : ¬ Verified w0 windowedWhere tooLarge post :=
  Rel.fails .id (by decide)
theorem window_fault : windowed.EarlyFault w0 .id tooLarge [] [] :=
  .one rfl (.left (.table (t := [[i 1, i int64Max], [i 1, i int64Max], [i 2, i 5]]) rfl _ _) (.table (t := [[i 2]]) rfl _ _) (.apart (.refl _))) (by decide)

/-! ## 2. A row that a subquery drops, met by an expression outside -/

/-- `SELECT DIV(100, (SELECT u.x FROM u WHERE u.k = t.k AND NOT u.x = 0)) FROM t` -/
def outside : Rel := .project [div100 (.col 1)] (.apply .scalar (.lit (.bool true))
  (.project [.col 2] (.filter (.and (eq (.col 1) (.col 0)) (.call .not [eq (.col 2) (.lit (i 0))])) (.table "u")))
  (.table "t"))
def zeroInside : Database := two [[i 1]] [[i 1, i 0], [i 1, i 5]]

theorem sub_verified : Verified w0 outside zeroInside (·.Perm [[i 20]]) := by
  refine Rel.verified (same_bag _) fun ch => ?_
  exact ⟨rfl, .refl _⟩
theorem sub_fault (ch : Choice) : outside.EarlyFault w0 ch zeroInside [] [] := by
  refine .one rfl (.element (t := [[i 1]]) (r := [i 1]) (i := 0) (x := [i 0]) (.table rfl _ _) (by decide)
    (.one rfl (.filter (.table (t := [[i 1, i 0], [i 1, i 5]]) rfl _ _) (.apart (.refl _)))) (.head _)) ?_
  exact fun h => nomatch (show [Err.divByZero] = [] from h)

/-! ## The price: failures of queries every reader takes for safe -/

/-- `SELECT (SELECT u.x FROM u WHERE u.k = t.k) FROM t`, with `u.k` unique. -/
def lookup : Rel := .apply .scalar (.lit (.bool true))
  (.project [.col 2] (.filter (eq (.col 1) (.col 0)) (.table "u"))) (.table "t")
def unique : Database := two [[i 1]] [[i 1, i 7], [i 2, i 8]]
/-- Computed before its condition, the subquery has two rows. So a unique key would not be
enough to verify a lookup. -/
theorem lookup_fault (ch : Choice) : lookup.EarlyFault w0 ch unique [] [] :=
  .value (t := [[i 1]]) (r := [i 1]) (i := 0) (.table rfl _ _) (by decide)
    (.one rfl (.filter (.table (t := [[i 1, i 7], [i 2, i 8]]) rfl _ _) (.mixed (.refl _)))) fun h => nomatch (show [Err.manyRows] = [] from h)
theorem lookup_verified : Verified w0 lookup unique (·.Perm [[i 1, i 7]]) :=
  Rel.verified (same_bag _) fun _ => ⟨rfl, .refl _⟩

/-- `SELECT t.k, SUM(t.y) FROM t JOIN u ON t.k = u.k GROUP BY t.k`, with `u.k` unique. -/
def dimension : Rel := .agg [.col 0] [.sum (.col 1)]
  (.join .inner 2 1 (eq (.col 0) (.col 2)) (.table "t") (.table "u"))
/-- 2^62 fits, twice it does not. -/
def half : Database := two [[i 1, i 4611686018427387904]] [[i 1], [i 2]]
theorem dimension_verified : Verified w0 dimension half (·.Perm [[i 1, i 4611686018427387904]]) := by
  refine Rel.verified (same_bag _) fun ch => ?_
  simp only [Rel.run, dimension, Rel.den]
  rw [no_late rfl]
  exact ⟨rfl, .refl _⟩
/-- Summed before the condition of the join, the amount is there once per row of `u`. So a
premise about the sums of `t` would not be enough. -/
theorem dimension_fault : dimension.EarlyFault w0 .id half [] [] :=
  .one rfl (.pairs (a := [[i 1, i 4611686018427387904]]) (b := [[i 1], [i 2]]) (.table rfl _ _) (.table rfl _ _)
    (.mixed (.refl _))) (by decide)

/-- `SELECT DIV(100, SUM(y)) FROM t WHERE y > 0`: kept and dropped rows in one sum. For
these rows the model has no failure, because it computes the dropped rows apart; with a dropped
0 it has one too (`zero_alone`). -/
def positive : Rel := .project [div100 (.col 0)] (.agg [] [.sum (.col 0)]
  (.filter (.call .lt [.lit (i 0), .col 0]) (.table "t")))
def mixed : Database := two [[i 5], [i (-5)]] []
theorem mixed_fault (ch : Choice) : positive.EarlyFault w0 ch mixed [] [] := by
  refine .one rfl (.one rfl (.filter (.table (t := [[i 5], [i (-5)]]) rfl _ _) (.mixed (.refl _)))) ?_
  simp only [Rel.on, Rel.den]
  rw [no_late rfl]
  exact fun h => nomatch (show [Err.divByZero] = [] from h)
example : (positive.run w0 .id mixed).errs = [] ∧ (positive.run w0 .id mixed).rows = [[i 20]] := by decide

/-- 7 is kept; of the dropped 0 and -5 only the 0 is summed early. -/
def zeroDropped : Database := two [[i 7], [i 0], [i (-5)]] []
def onlyFirst : Choice := { Choice.id with late := fun _ l => l.take 1, late_sub := fun _ l => List.take_sublist 1 l }
theorem zero_alone : (positive.run w0 onlyFirst zeroDropped).errs ≠ [] ∧
    positive.EarlyFault w0 .id zeroDropped [] [] :=
  ⟨by decide, .one rfl (.one rfl (.filter (.table (t := [[i 7], [i 0], [i (-5)]]) rfl _ _)
    (.apart (s := [[i 0]]) (by decide)))) (by decide)⟩

end Cases.Holes
