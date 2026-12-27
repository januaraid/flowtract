import Flowtract.GoogleSql.Core.Lemmas

/-!
# Flowtract.GoogleSql.Core.Cases.EarlyFailures — which failures of dropped rows are permitted

An engine may compute an expression, a sum, a window or a subquery before a condition has
dropped the rows. `Core.Early` states this in general; here are the queries that decided the
meaning.

**Refuted**, since a dropped row can cause the error — with the condition in ON and in WHERE
alike: `DIV(100, SUM(x))` and a window sum over a join, `DIV(100, SUM(x))` over WHERE, a
division by the value of a subquery that drops the 0, a sum over three tables that is too large in another order of the joins.

**Proved**, since a reader takes them for safe and no plan is known in which they fail: the
lookup by a unique key in a scalar subquery (`lookup`), and the sum over a join with a
dimension, `Core.Cases.SalesByRegion`.
-/

namespace Flowtract.GoogleSql.Core.Cases.EarlyFailures

def i (n : Int) : Value := Value.int n
def world : World := ⟨⟨.ofDay 0 (by decide), .plain⟩, fun _ _ _ => .error .external⟩
def two (a b : Table) : Database := fun n => if n = "t" then some a else if n = "u" then some b else none
def eq (a b : Expr) : Expr := .call .eq [a, b]
def div100 (e : Expr) : Expr := .call .div [.lit .int64 (i 100), e]

/-! ## A condition of a join, written in ON or in WHERE -/

/-- `t(k, y) JOIN u(k) ON t.k = u.k`. -/
def onKey : Rel := .join .inner 2 1 (eq (.col 0) (.col 2)) (.scan "t") (.scan "u")
/-- `FROM t, u WHERE t.k = u.k`. -/
def whereKey : Rel :=
  .filter (eq (.col 0) (.col 2)) (.join .inner 2 1 (.lit .bool (some (.bool true))) (.scan "t") (.scan "u"))

/-- `SELECT k, DIV(100, SUM(y)) … GROUP BY k`. -/
def shares (q : Rel) : Rel := .project [.col 0, div100 (.col 1)] (.agg [.col 0] [⟨.sum, [.col 1]⟩] q)
/-- The sum of the key 1 is 0, and 1 has no partner in `u`. -/
def noPartner : Database := two [[i 1, i 0], [i 2, i 5]] [[i 2]]

/-- 題名: 結合の相手が無いキーについても、合計によるゼロ除算が起こりうる

**The sum before the join meets the 0**, whichever way the condition is written. -/
theorem shares_refuted (post : Table → Prop) :
    ¬ Holds world (shares onKey) noPartner post ∧ ¬ Holds world (shares whereKey) noPartner post :=
  ⟨Rel.fails .plain (by decide), Rel.fails .plain (by decide)⟩

/-- `SELECT *, SUM(y) OVER (PARTITION BY k) …`. -/
def running (q : Rel) : Rel := .window [.col 0] [] (.whole .sum) [.col 1] q
/-- The sum of the key 1 is too large, and 1 has no partner. -/
def tooLarge : Database := two [[i 1, i int64Max], [i 1, i int64Max], [i 2, i 5]] [[i 2]]

/-- 題名: 結合の相手が無いキーについても、ウィンドウ関数の合計の桁あふれが起こりうる -/
theorem running_refuted (post : Table → Prop) :
    ¬ Holds world (running onKey) tooLarge post ∧ ¬ Holds world (running whereKey) tooLarge post :=
  ⟨Rel.fails .plain (by decide), Rel.fails .plain (by decide)⟩

/-! ## A sum over three tables -/

/-- `SELECT SUM(u.x) FROM t JOIN u ON t.k = u.k JOIN v ON u.j = v.j`: `u` has the columns `k`, `j` and `x`. -/
def three : Rel := .agg [] [⟨.sum, [.col 3]⟩] (.join .inner 4 1 (eq (.col 2) (.col 4))
  (.join .inner 1 3 (eq (.col 0) (.col 1)) (.scan "t") (.scan "u")) (.scan "v"))
/-- One row of `u`, which finds nothing in `t` and two rows in `v`. The result has no row to add up. -/
def otherOrder : Database := fun n => if n = "t" then some [[i 1]] else if n = "u" then some [[i 2, i 5, i int64Max]] else if n = "v" then
  some [[i 5], [i 5]] else none

/-- 題名: 結合をほかの順にすると合計が桁あふれする入力では、書いた順では桁あふれしなくても、失敗が起こりうる

**The joins are made in an order of the engine's choice**: with `u` and `v` joined and added up first, the sum is too large. -/
theorem three_refuted (post : Table → Prop) : ¬ Holds world three otherOrder post :=
  Rel.fails (.node {} fun _ => .node { joined := true } fun _ => .plain) (by decide)

/-! ## A sum over WHERE -/

/-- `SELECT DIV(100, SUM(k)) FROM t WHERE k > 0`. -/
def positive : Rel := .project [div100 (.col 0)]
  (.agg [] [⟨.sum, [.col 0]⟩] (.filter (.call .lt [.lit .int64 (i 0), .col 0]) (.scan "t")))
/-- 7 is kept, 0 is dropped. The result is 14; the sum of the dropped rows alone is 0. -/
def zeroDropped : Database := two [[i 7], [i 0]] []

/-- 題名: 合計の前に WHERE で落とす行の値によって、合計でのゼロ除算が起こりうる -/
theorem positive_refuted (post : Table → Prop) : ¬ Holds world positive zeroDropped post :=
  Rel.fails .plain (by decide)
example : (positive.run world zeroDropped .plain).rows = [[i 14]] := by decide

/-! ## A row that a subquery drops, met by an expression outside -/

/-- `SELECT DIV(100, (SELECT u.x FROM u WHERE u.k = t.k AND u.x <> 0)) FROM t`. -/
def outside : Rel := .project [div100 (.col 1)] (.apply .scalar 1
  (.project [.col 1] (.filter (.conn false [eq (.col 0) (.outer 0), .call .not [eq (.col 1) (.lit .int64 (i 0))]])
    (.scan "u"))) (.scan "t"))
def zeroInside : Database := two [[i 1]] [[i 1, i 0], [i 1, i 5]]

/-- 題名: サブクエリの条件で落とす行でも、その値によるゼロ除算が起こりうる -/
theorem outside_refuted (post : Table → Prop) : ¬ Holds world outside zeroInside post :=
  Rel.fails .plain (by decide)

/-! ## A lookup by a unique key -/

/-- `SELECT t.k, (SELECT u.x FROM u WHERE u.k = t.k) FROM t`. -/
abbrev lookup : Rel := .apply .scalar 1
  (.project [.col 1] (.filter (.conn false [.call .eq [.col 0, .outer 0]]) (.scan "u"))) (.scan "t")
def nodes : Closure := [("looked_up", .table lookup [.int64, .int64])]
def decls : Decls := { tables := fun n => if n = "t" then some [.int64] else if n = "u" then some [.int64, .int64] else none }

def KeyUnique (_ : RunWorld) (db : Database) : Prop := ∀ u, db "u" = some u → (u.map (·[0]?)).Nodup

/-- 題名: 各行の値は、同じキーを持つ `u` の行の値である -/
def Found (_ : RunWorld) (db : Database) (out : Table) : Prop :=
  ∃ u, db "u" = some u ∧ ∀ r ∈ out, ∀ b ∈ u, b[0]? ≠ some none → b[0]? = r[0]? → r[1]? = b[1]?

theorem on_iff {env : Env} {a c d : Value} (ha : a.HasType .int64) (hc : c.HasType .int64) :
    ((Expr.conn false [.call .eq [.col 0, .outer 0]]).eval env (Row.full [a]) (Row.full [c, d])).val.isTrue = true ↔
      c ≠ none ∧ c = a := by
  rcases Value.int_cases ha with rfl | ⟨i, rfl, -⟩ <;> rcases Value.int_cases hc with rfl | ⟨j, rfl, -⟩ <;>
    simp [Expr.eval, Expr.evalList, cellAt, Row.full, EDen.call, EDen.ofRes, EDen.pure, Fn.app, cmp, strict2, eqD, EDen.conn,
      EDen.is, Value.isBoolish, Value.isTrue]
  by_cases h : j = i
  · simp [h]
  · simp [h]

/-- **A unique key is enough**: more than one row counts among the rows the subquery keeps. -/
theorem lookup_found : Closure.Goal decls (fun _ => []) nodes "looked_up" KeyUnique Found := by
  refine Closure.Goal.single (ts := [.int64, .int64]) (plan := lookup) (by decide) rfl fun E db hE hf _ hp ch => ?_
  obtain ⟨t, ht, htt⟩ := hf.typed "t" _ rfl
  obtain ⟨u, hu, htu⟩ := hf.typed "u" _ rfl
  have hk := hp u hu
  -- the rows of the subquery for an outer row
  have sub : ∀ (ch : Choice) (s : Site) (r : Row),
      let d := (Rel.filter (.conn false [.call .eq [.col 0, .outer 0]]) (.scan "u")).den (E.at "looked_up") db ch s r.full
      d.errs = [] → r.Typed [.int64] → d.rows.length ≤ 1 ∧ ∀ b ∈ u, b[0]? ≠ some none → b[0]? = r[0]? → b ∈ d.rows := by
    intro ch s r d he hr
    have hs := fun p => Rel.scan_rows (w := E.at "looked_up") (ch := ch.kid 0) (s := p) (out := r.full) hu
    have h1 := (Rel.filter_rows he).2
    simp only [d, h1]
    match r, hr with
    | [a], hr =>
      simp only [Row.Typed, Datum.FieldsHaveType, Datum.optHasType_iff] at hr
      have hon : ∀ b ∈ u, ((Expr.conn false [.call .eq [.col 0, .outer 0]]).eval (E.at "looked_up").env (Row.full [a])
          b.full).val.isTrue = true ↔ b[0]? ≠ some none ∧ b[0]? = some a := fun b hb => by
        match b, htu b hb with
        | [c, d], h =>
          simp only [Row.Typed, Datum.FieldsHaveType, Datum.optHasType_iff] at h
          refine (on_iff (d := d) hr.1 h.1).trans ?_
          simp
      constructor
      · have hs := hs (s.under (Expr.conn false [.call .eq [.col 0, .outer 0]]).drops)
        have hn := ((hs.map (·[0]?)).nodup_iff.2 hk)
        generalize (Rel.den (E.at "looked_up") db (.scan "u") (ch.kid 0) _ (Row.full [a])).rows = rows at hs hn ⊢
        have h2 : ((rows.filter fun b => ((Expr.conn false [.call .eq [.col 0, .outer 0]]).eval (E.at "looked_up").env
            (Row.full [a]) b.full).val.isTrue).map (·[0]?)).Nodup := (List.filter_sublist.map _).nodup hn
        have h3 : ∀ b ∈ rows.filter fun b => ((Expr.conn false [.call .eq [.col 0, .outer 0]]).eval (E.at "looked_up").env
            (Row.full [a]) b.full).val.isTrue, b[0]? = some a := fun b hb =>
          ((hon b (hs.mem_iff.1 (List.mem_filter.1 hb).1)).1 (List.mem_filter.1 hb).2).2
        generalize rows.filter _ = kept at h2 h3 ⊢
        match kept with
        | [] | [_] => simp
        | x :: y :: l =>
          exact absurd (List.mem_cons.2 (.inl ((h3 x (by simp)).trans (h3 y (by simp)).symm))) (List.nodup_cons.1 h2).1
      · exact fun b hb h4 h5 => List.mem_filter.2 ⟨(hs _).mem_iff.2 hb, (hon b hb).2 ⟨h4, h5⟩⟩
  have clean : ∀ (ch : Choice) (s : Site) (r : Row), r.Typed [.int64] →
      ((Rel.project [.col 1] (.filter (.conn false [.call .eq [.col 0, .outer 0]]) (.scan "u"))).den (E.at "looked_up") db ch s
        r.full).errs = [] := fun ch s r hr =>
    Rel.sub_errs (hE "looked_up") hf (os := [.int64]) (ts := [.int64]) (by decide) rfl hr
      ⟨⟨trivial, exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩
  constructor
  · refine ⟨trivial, ⟨⟨trivial, exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩, nofun, fun i c hc =>
      ⟨⟨⟨trivial, exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩, fun _ _ _ => ?_⟩⟩
    obtain ⟨r, hr, rfl⟩ := Rel.scan_reach ht hc
    obtain ⟨he, h1⟩ := Rel.project_rows (clean _ _ r (htt r hr))
    rw [h1, List.length_map]
    exact (sub _ _ _ he (htt r hr)).1
  · intro he out hout
    obtain ⟨-, hsub, h1⟩ := Rel.apply_rows (o := []) he
    refine ⟨u, hu, fun r hr b hb hn hkey => ?_⟩
    have hr := hout.mem_iff.2 hr
    rw [h1] at hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    have hx' := (Rel.scan_rows ht).mem_iff.1 (List.fst_mem_of_mem_zipIdx hx)
    have hsub := hsub x hx
    obtain ⟨x, j⟩ := x
    match x, htt x hx' with
    | [a], hty =>
      have hc := clean (ch.kid (j + 1 + 1)) ((Site.at (.top "looked_up") 1).at (j + 1)) [a] hty
      obtain ⟨he, h2⟩ := Rel.project_rows hc
      obtain ⟨h3, h4⟩ := sub _ _ _ he hty
      have h4 := h4 b hb hn hkey
      have hok := Rel.den_good _ _ _ _ _ [a] hc
      change (([a] : Row) ++ [(Den.subVal .scalar (Rel.den (E.at "looked_up") db (.project [.col 1]
        (.filter (.conn false [.call .eq [.col 0, .outer 0]]) (.scan "u"))) (ch.kid (j + 1 + 1))
        ((Site.at (.top "looked_up") 1).at (j + 1)) (Row.full [a]))).val])[1]? = _
      generalize Rel.den _ _ (.filter _ _) _ _ _ = d at h2 h3 h4
      generalize Rel.den _ _ (.project [.col 1] _) _ _ _ = d' at h2 hok ⊢
      match hd : d.rows, h3, h4 with
      | [b'], _, h4 =>
        obtain rfl := List.mem_singleton.1 h4
        match b, htu b hb with
        | [c, v], _ =>
          rw [hd] at h2
          simp [Den.subVal, hok, h2, rowOf, exprsOf, Expr.eval, cellAt, Row.full, EDen.pure]

end Flowtract.GoogleSql.Core.Cases.EarlyFailures
