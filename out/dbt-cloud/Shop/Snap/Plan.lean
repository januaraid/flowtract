import Shop.Snap.Rows
import Shop.Snap.Goals
import Flowtract.GoogleSql.Core.Keeps

/-!
# Shop.Snap.Plan — the rows dbt stages for a snapshot

The query that fills the temporary table is a union of three parts: the orders that are new or changed (`insert`), the open records of
changed orders (`update`), the open records without an order (`delete`). `staged` says of it what `Staged` asks for.
-/

namespace Shop.Snap.ProofAux

open Flowtract Flowtract.GoogleSql.Core

abbrev nul : Expr → Expr := fun e => .call .isNull [e]
abbrev non : Expr → Expr := fun e => .call .not [e]
abbrev eq' (a b : Nat) : Expr := .call .eq [.col a, .col b]
abbrev lit (s : String) : Expr := .lit .string (some (.str s))
/-- `a` and `b` are distinct, as dbt writes it. -/
abbrev changed (a b : Nat) : Expr :=
  .conn true [non (eq' a b), .conn true [.conn false [nul (.col a), non (nul (.col b))], .conn false [non (nul (.col a)), nul (.col b)]]]
abbrev idOf (n u : Nat) : Expr :=
  .call (.lib (.text .toHex)) [.call (.lib (.hash .md5)) [.call .concat [.call .concat [
    .ifNull (.call (.lib (.cast .intToString)) [.col n]) (lit ""), lit "|"], .ifNull (.call (.lib (.cast .timestampToString)) [.col u]) (lit "")]]]
/-- NULLIF(t, t) and what dbt adds: always NULL. -/
abbrev noEnd (u : Nat) : Expr := .ifNull (.ite (eq' u u) (.lit .timestamp none) (.col u)) (.lit .timestamp none)

abbrev rawT := "flowtract-fixture.raw.orders"
abbrev histT := "flowtract-fixture.mart.orders_check"
abbrev tmpT := "flowtract-fixture.mart.orders_check@after@0/flowtract-fixture.mart.orders_check__dbt_tmp"

abbrev query : Rel := .project [.col 0, .col 2, .col 5] (.scan rawT)
abbrev openPart : Rel := .project [.col 0, .col 1, .col 2, .col 3, .col 4, .col 5, .col 6, .col 0] (.filter (.conn false [nul (.col 6)]) (.scan histT))
abbrev insSel1 : List Expr := [lit "insert", .col 3, .col 1, .col 5, .col 3, .col 5, .col 5, .col 6, .col 7]
abbrev insJoin : Rel := .join .left 8 8 (eq' 15 3)
  (.project [.col 0, .col 1, .col 2, .col 0, .col 2, .col 2, noEnd 2, idOf 0 2] query) openPart
abbrev insCond : Expr := .conn false [.conn true [nul (.col 15), .conn false [non (nul (.col 15)), changed 9 1]]]
abbrev insPart : Rel :=
  .project [.col 0, .col 1, .col 2, .col 3, .col 1, .col 3, .col 3, .col 7, .col 8]
    (.project [.col 0, .col 4, .col 2, .col 6, .col 4, .col 6, .col 6, .col 7, .col 8] (.project insSel1 (.filter insCond insJoin)))
abbrev updJoin : Rel := .join .inner 7 8 (.conn false [eq' 14 3, changed 8 1])
  (.project [.col 0, .col 1, .col 2, .col 0, .col 2, .col 2, .col 2] query) openPart
abbrev updPart : Rel :=
  .project [.col 0, .col 1, .col 2, .col 3, .col 1, .col 3, .col 3, .col 3, .col 8]
    (.project [.col 0, .col 4, .col 2, .col 7, .col 4, .col 7, .col 7, .col 7, .col 8]
      (.project [lit "update", .col 3, .col 1, .col 6, .col 3, .col 6, .col 6, .col 6, .col 10] updJoin))
abbrev delJoin : Rel := .join .left 8 4 (eq' 7 11) openPart (.project [.col 0, .col 1, .col 2, .col 0] query)
abbrev delPart : Rel :=
  .project [.col 0, .col 1, .col 2, .col 3, .col 1, .col 5, .col 6, .col 7, .col 8]
    (.project [.col 0, .col 4, .col 2, .col 3, .col 4, .col 5, .col 6, .col 7, .col 8]
      (.project [lit "delete", .col 11, .col 9, .col 10, .col 11, .call .now [], .call .now [], .call .now [], .col 3]
        (.filter (.conn false [nul (.col 11)]) delJoin)))
/-- The staging query, with its conditions in place. -/
abbrev staging : Rel := .union insPart (.union updPart delPart)

section
variable {w : World} {db : Database} {ch : Choice} {s : Site} {orders old : Table}

abbrev leftRow (n u : Int) (m : Value) : Row := [int n, m, at' u, int n, at' u, at' u, none, str (recordId n u)]
abbrev openRow (n u : Int) (m s f : Value) : Row := [int n, m, s, str (recordId n u), at' u, f, none, int n]

/-- What is selected from the orders. `f` is the row made of one. -/
theorem order_rows (K : Known orders old) (hO : db rawT = some orders) {es : List Expr} (f : Int → Int → Value → Row)
    (hf : ∀ n u m, rowOf (exprsOf w.env (Row.full []) es) [int n, m, at' u] = f n u m ∧ (f n u m)[0]? = some (int n))
    (h : ((Rel.project es query).den w db ch s (Row.full [])).errs = []) :
    (∀ b, b ∈ ((Rel.project es query).den w db ch s (Row.full [])).rows ↔
      ∃ n u m c x d, [int n, c, m, x, d, at' u] ∈ orders ∧ Dated u ∧ Amount m ∧ b = f n u m) ∧
    (((Rel.project es query).den w db ch s (Row.full [])).rows.map (·[0]?)).Nodup := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) h
  obtain ⟨-, r2⟩ := Rel.project_rows (o := []) h1
  have hp := Rel.scan_rows (w := w) (ch := (ch.kid 0).kid 0) (s := (s.at 0).at 0) (out := Row.full []) hO
  rw [r1, r2]
  constructor
  · intro b
    constructor
    · intro h
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hr
      have ho := hp.mem_iff.1 ho
      obtain ⟨n, u, m, c, x, d, rfl, hu, hm⟩ := K.rows o ho
      exact ⟨n, u, m, c, x, d, ho, hu, hm, (hf n u m).1⟩
    · rintro ⟨n, u, m, c, x, d, ho, -, -, rfl⟩
      exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, hp.mem_iff.2 ho, rfl⟩, (hf n u m).1⟩
  · rw [List.map_map, List.map_map]
    refine ((List.Perm.of_eq (List.map_congr_left (g := (·[0]?)) fun o ho => ?_)).trans (hp.map _)).nodup_iff.2 K.ids
    obtain ⟨n, u, m, c, x, d, rfl, -⟩ := K.rows o (hp.mem_iff.1 ho)
    exact (congrArg (·[0]?) (hf n u m).1).trans (hf n u m).2

/-- The open records, as the three parts join them. -/
theorem open_rows (K : Known orders old) (hT : db histT = some old) (h : (openPart.den w db ch s (Row.full [])).errs = []) :
    (∀ b, b ∈ (openPart.den w db ch s (Row.full [])).rows ↔
      ∃ n u m s f, [int n, m, s, str (recordId n u), at' u, f, none] ∈ old ∧ Dated u ∧ Amount m ∧ b = openRow n u m s f) ∧
    ((openPart.den w db ch s (Row.full [])).rows.map (·[7]?)).Nodup ∧ ((openPart.den w db ch s (Row.full [])).rows.map (·[3]?)).Nodup := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) h
  obtain ⟨-, r2⟩ := Rel.filter_rows (o := []) h1
  have hp := Rel.scan_rows (w := w) (ch := (ch.kid 0).kid 0) (s := s.at 0) (out := Row.full []) hT
  have hp : (((Rel.scan histT).den w db ((ch.kid 0).kid 0) (s.at 0) (Row.full [])).rows.filter fun r =>
      ((Expr.conn false [nul (.col 6)]).eval w.env (Row.full []) r.full).val.isTrue).Perm (old.filter isOpen) :=
    (hp.filter _).trans (.of_eq (List.filter_congr fun r hr => by
      obtain ⟨n, u, m, s, f, v, rfl, -, -, hv⟩ := K.records r hr
      rcases hv with rfl | ⟨t, rfl⟩ <;> rfl))
  rw [r1, r2]
  have form : ∀ {r}, r ∈ old.filter isOpen → ∃ n u m s f, r = [int n, m, s, str (recordId n u), at' u, f, none] ∧ r ∈ old ∧ Dated u ∧ Amount m := by
    intro r hr
    obtain ⟨hr, ho⟩ := List.mem_filter.1 hr
    obtain ⟨n, u, m, s, f, v, rfl, hu, hm, -⟩ := K.records r hr
    obtain rfl := open_iff.1 ho
    exact ⟨n, u, m, s, f, rfl, hr, hu, hm⟩
  refine ⟨fun b => ⟨fun h => ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
    obtain ⟨n, u, m, s, f, rfl, hr, hu, hm⟩ := form (hp.mem_iff.1 hr)
    exact ⟨n, u, m, s, f, hr, hu, hm, rfl⟩
  · rintro ⟨n, u, m, s, f, hr, -, -, rfl⟩
    exact List.mem_map.2 ⟨_, hp.mem_iff.2 (List.mem_filter.2 ⟨hr, rfl⟩), rfl⟩
  · rw [List.map_map]
    refine ((List.Perm.of_eq (List.map_congr_left (g := (·[0]?)) fun r hr => ?_)).trans (hp.map _)).nodup_iff.2 K.opens
    obtain ⟨n, u, m, s, f, rfl, -⟩ := form (hp.mem_iff.1 hr); rfl
  · rw [List.map_map]
    refine ((List.Perm.of_eq (List.map_congr_left (g := (·[3]?)) fun r hr => ?_)).trans (hp.map _)).nodup_iff.2 ((List.filter_sublist.map _).nodup K.scds)
    obtain ⟨n, u, m, s, f, rfl, -⟩ := form (hp.mem_iff.1 hr); rfl

theorem equal_int {env : Env} (a b : Int) : Fn.app env .eq [int a, int b] = .ok (some (.bool (decide (a = b)))) := by
  by_cases h : a = b <;> simp [Fn.app, cmp, strict2, eqD, h]

/-- The conditions that ask for a change are true exactly of distinct amounts. -/
theorem changed_iff {env : Env} {out : Cells} {i j : Nat} {r : Row} {a b : Value} (ha : Amount a) (hb : Amount b)
    (hi : r[i]? = some a) (hj : r[j]? = some b) :
    (changed i j).eval env out r.full = .pure (some (.bool (decide (a ≠ b)))) ∨
      (a = b ∧ (changed i j).eval env out r.full = .pure none) := by
  have ei := cellAt_full hi
  have ej := cellAt_full hj
  rcases ha with rfl | ⟨a, rfl⟩ <;> rcases hb with rfl | ⟨b, rfl⟩ <;>
    simp only [Expr.eval, Expr.evalList, ei, ej]
  · exact .inr ⟨trivial, rfl⟩
  · exact .inl rfl
  · exact .inl rfl
  · refine .inl ?_
    simp only [EDen.pure, EDen.call, EDen.ofRes, List.all_cons, List.all_nil, Bool.and_self, ↓reduceIte, List.map_cons, List.map_nil, equal_int]
    by_cases h : a = b
    · subst h; simp; rfl
    · simp only [h, decide_false, ne_eq, Option.some.injEq, Datum.int.injEq, not_false_eq_true, decide_true]; rfl

theorem eq_eval {env : Env} {out : Cells} {i j : Nat} {r : Row} {a b : Int} (hi : r[i]? = some (int a)) (hj : r[j]? = some (int b)) :
    (eq' i j).eval env out r.full = .pure (some (.bool (decide (a = b)))) := by
  simp only [Expr.eval, Expr.evalList, cellAt_full hi, cellAt_full hj, EDen.pure, EDen.call, EDen.ofRes, List.all_cons, List.all_nil, Bool.and_self,
    ↓reduceIte, List.map_cons, List.map_nil, equal_int]
  rfl

theorem eq_eval_ts {env : Env} {out : Cells} {i : Nat} {r : Row} {a : Int} (hi : r[i]? = some (at' a)) :
    (eq' i i).eval env out r.full = .pure (some (.bool true)) := by
  simp only [Expr.eval, Expr.evalList, cellAt_full hi, EDen.pure, EDen.call, EDen.ofRes, List.all_cons, List.all_nil, Bool.and_self,
    ↓reduceIte, List.map_cons, List.map_nil, show Fn.app env .eq [at' a, at' a] = .ok (some (.bool (decide (a = a)))) from rfl, decide_true]
  rfl

theorem ins_iff {env : Env} {n u n' u' : Int} {m m' s f : Value} (hm : Amount m) (hm' : Amount m') :
    (insCond.eval env (Row.full []) (Row.full (leftRow n u m ++ openRow n' u' m' s f))).val.isTrue = true ↔ m' ≠ m := by
  have h := changed_iff (env := env) (out := Row.full []) (i := 9) (j := 1) (r := leftRow n u m ++ openRow n' u' m' s f) hm' hm rfl rfl
  have e : insCond.eval env (Row.full []) (Row.full (leftRow n u m ++ openRow n' u' m' s f)) =
    .conn false [.conn true [.pure (some (.bool false)), .conn false [.pure (some (.bool true)),
      (changed 9 1).eval env (Row.full []) (Row.full (leftRow n u m ++ openRow n' u' m' s f))]]] := rfl
  rw [e]
  rcases h with h | ⟨rfl, h⟩ <;> rw [h]
  · by_cases g : m' = m <;> simp only [g, ne_eq, not_true_eq_false, not_false_eq_true, decide_true, decide_false, iff_true, iff_false] <;>
      first | rfl | (intro h; cases h)
  · exact ⟨fun h => (by cases h), fun h => absurd rfl h⟩

abbrev leftUpd (n u : Int) (m : Value) : Row := [int n, m, at' u, int n, at' u, at' u, at' u]

theorem upd_iff {env : Env} {n u n' u' : Int} {m m' s f : Value} (hm : Amount m) (hm' : Amount m') :
    ((Expr.conn false [eq' 14 3, changed 8 1]).eval env (Row.full []) (Row.full (leftUpd n u m ++ openRow n' u' m' s f))).val.isTrue = true ↔
      n' = n ∧ m' ≠ m := by
  have h := changed_iff (env := env) (out := Row.full []) (i := 8) (j := 1) (r := leftUpd n u m ++ openRow n' u' m' s f) hm' hm rfl rfl
  have g := eq_eval (env := env) (out := Row.full []) (i := 14) (j := 3) (r := leftUpd n u m ++ openRow n' u' m' s f) (a := n') (b := n) rfl rfl
  have e : (Expr.conn false [eq' 14 3, changed 8 1]).eval env (Row.full []) (Row.full (leftUpd n u m ++ openRow n' u' m' s f)) =
    .conn false [(eq' 14 3).eval env (Row.full []) (Row.full (leftUpd n u m ++ openRow n' u' m' s f)),
      (changed 8 1).eval env (Row.full []) (Row.full (leftUpd n u m ++ openRow n' u' m' s f))] := rfl
  rw [e, g]
  rcases h with h | ⟨rfl, h⟩ <;> rw [h] <;> by_cases k : n' = n
  · by_cases g : m' = m <;> simp only [k, g, ne_eq, not_true_eq_false, not_false_eq_true, decide_true, decide_false, and_true, and_false, iff_true,
      iff_false] <;> first | rfl | (intro h; cases h)
  · by_cases g : m' = m <;> simp only [k, g, ne_eq, not_true_eq_false, not_false_eq_true, decide_true, decide_false, false_and, iff_false] <;>
      (intro h; cases h)
  · simp only [k, ne_eq, not_true_eq_false, decide_true, and_false, iff_false]; intro h; cases h
  · simp only [k, ne_eq, decide_false, false_and, iff_false]; intro h; cases h

theorem eq_iff {env : Env} {out : Cells} {i j : Nat} {r : Row} {a b : Int} (hi : r[i]? = some (int a)) (hj : r[j]? = some (int b)) :
    ((eq' i j).eval env out r.full).val.isTrue = true ↔ a = b := by
  rw [eq_eval hi hj]; by_cases h : a = b <;> simp [h, EDen.pure, Value.isTrue]

/-- An open record. -/
def Open (old : Table) (n u : Int) (m s f : Value) : Prop := [int n, m, s, str (recordId n u), at' u, f, none] ∈ old
def Order (orders : Table) (n u : Int) (m : Value) : Prop := ∃ c x d, [int n, c, m, x, d, at' u] ∈ orders

theorem open_one (K : Known orders old) {n u u' : Int} {m m' s s' f f' : Value} (h : Open old n u m s f) (h' : Open old n u' m' s' f') :
    m = m' := by
  have := eq_of_key K.opens (List.mem_filter.2 ⟨h, rfl⟩) (List.mem_filter.2 ⟨h', rfl⟩) rfl
  simp only [List.cons.injEq] at this
  exact this.2.1

theorem ins_row {env : Env} (n u : Int) (m : Value) :
    rowOf (exprsOf env (Row.full []) [.col 0, .col 1, .col 2, .col 0, .col 2, .col 2, noEnd 2, idOf 0 2]) [int n, m, at' u] = leftRow n u m ∧
      (leftRow n u m)[0]? = some (int n) := by
  refine ⟨?_, rfl⟩
  have h := eq_eval_ts (env := env) (out := Row.full []) (i := 2) (r := [int n, m, at' u]) rfl
  have e : (noEnd 2).eval env (Row.full []) (Row.full [int n, m, at' u]) = .ifNull (.ite ((eq' 2 2).eval env (Row.full [])
    (Row.full [int n, m, at' u])) (.pure none) (.pure (at' u))) (.pure none) := rfl
  rw [h] at e
  have g : rowOf (exprsOf env (Row.full []) [.col 0, .col 1, .col 2, .col 0, .col 2, .col 2, noEnd 2, idOf 0 2]) [int n, m, at' u] =
    [int n, m, at' u, int n, at' u, at' u, ((noEnd 2).eval env (Row.full []) (Row.full [int n, m, at' u])).val, str (recordId n u)] := rfl
  rw [g, e]
  rfl

theorem ins_facts (K : Known orders old) (hO : db rawT = some orders) (hT : db histT = some old)
    (h : (insPart.den w db ch s (Row.full [])).errs = []) :
    (∀ b ∈ (insPart.den w db ch s (Row.full [])).rows, ∃ n u m, Order orders n u m ∧ Dated u ∧ b = insRow n u m ∧
      ∀ u' m' s f, Open old n u' m' s f → m' ≠ m) ∧ ((insPart.den w db ch s (Row.full [])).rows.map (·[1]?)).Nodup := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) h
  obtain ⟨h2, r2⟩ := Rel.project_rows (o := []) h1
  obtain ⟨h3, r3⟩ := Rel.project_rows (o := []) h2
  obtain ⟨h4, r4⟩ := Rel.filter_rows (o := []) h3
  obtain ⟨h5, h6, r5⟩ := Rel.left_rows (o := []) h4
  obtain ⟨L, hL⟩ := order_rows K hO leftRow ins_row h5
  obtain ⟨R, hR, -⟩ := open_rows K hT h6
  constructor
  · intro b hb
    rw [r1, r2, r3, r4, r5] at hb
    simp only [List.map_map] at hb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
    obtain ⟨hr, hc⟩ := List.mem_filter.1 hr
    obtain ⟨a, ha, hr⟩ := Den.mem_join.1 hr
    obtain ⟨n, u, m, c, x, d, ho, hu, hm, rfl⟩ := (L a).1 ha
    refine ⟨n, u, m, ⟨c, x, d, ho⟩, hu, ?_⟩
    rcases hr with ⟨b', hb', hon, rfl⟩ | ⟨-, hno, rfl⟩
    · obtain ⟨n', u', m', s, f, ho', -, hm', rfl⟩ := (R b').1 hb'
      have hne := (ins_iff hm hm').1 hc
      obtain rfl := (eq_iff (i := 15) (j := 3) (a := n') (b := n) rfl rfl).1 hon
      exact ⟨rfl, fun u₂ m₂ s₂ f₂ h₂ => open_one K h₂ ho' ▸ hne⟩
    · refine ⟨rfl, fun u₂ m₂ s₂ f₂ h₂ => ?_⟩
      obtain ⟨n', u', m', s, f, v, e, hu', hm', -⟩ := K.records _ h₂
      simp only [List.cons.injEq, Option.some.injEq, Datum.int.injEq, Datum.timestamp.injEq] at e
      obtain ⟨rfl, rfl, rfl, -, rfl, -⟩ := e
      have := hno _ ((R _).2 ⟨_, _, _, _, _, h₂, hu', hm', rfl⟩)
      rw [(eq_iff (i := 15) (j := 3) (a := n) (b := n) rfl rfl).2 rfl] at this
      cases this
  · refine Den.Keeps.nodup (xs := _) (.project <| .project <| .project <| .filter <| .join rfl (.of_perm (.of_eq (List.map_congr_left (g := (·[0]?))
      fun a ha => ?_))) (fun a ha b => ?_) fun a ha => ?_) hL
    · obtain ⟨n, u, m, c, x, d, -, -, -, rfl⟩ := (L a).1 ha; rfl
    · obtain ⟨n, u, m, c, x, d, -, -, -, rfl⟩ := (L a).1 ha; rfl
    · obtain ⟨n, u, m, c, x, d, -, -, -, rfl⟩ := (L a).1 ha
      refine Den.matched_one (c := some (int n)) hR fun b hb hon => ?_
      obtain ⟨n', u', m', s, f, -, -, -, rfl⟩ := (R b).1 hb
      obtain rfl := (eq_iff (i := 15) (j := 3) (a := n') (b := n) rfl rfl).1 hon
      rfl

abbrev updRow (n u : Int) (m : Value) (u' : Int) : Row :=
  [str "update", int n, m, at' u, int n, at' u, at' u, at' u, str (recordId n u')]

theorem upd_facts (K : Known orders old) (hO : db rawT = some orders) (hT : db histT = some old)
    (h : (updPart.den w db ch s (Row.full [])).errs = []) :
    (∀ b, b ∈ (updPart.den w db ch s (Row.full [])).rows ↔ ∃ n u m u' m' s f, Order orders n u m ∧ Dated u ∧ Open old n u' m' s f ∧ m' ≠ m ∧
      b = updRow n u m u') ∧ ((updPart.den w db ch s (Row.full [])).rows.map (·[1]?)).Nodup := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) h
  obtain ⟨h2, r2⟩ := Rel.project_rows (o := []) h1
  obtain ⟨h3, r3⟩ := Rel.project_rows (o := []) h2
  obtain ⟨h5, h6, r5⟩ := Rel.join_rows (o := []) h3
  obtain ⟨L, hL⟩ := order_rows K hO leftUpd (fun n u m => ⟨rfl, rfl⟩) h5
  obtain ⟨R, hR, -⟩ := open_rows K hT h6
  constructor
  · intro b
    rw [r1, r2, r3, r5]
    simp only [List.map_map]
    constructor
    · intro hb
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
      obtain ⟨a, ha, hr⟩ := List.mem_flatMap.1 hr
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hr
      obtain ⟨hin, hon⟩ := List.mem_filter.1 hb'
      obtain ⟨n, u, m, c, x, d, ho, hu, hm, rfl⟩ := (L a).1 ha
      obtain ⟨n', u', m', s, f, ho', -, hm', rfl⟩ := (R b').1 hin
      obtain ⟨rfl, hne⟩ := (upd_iff hm hm').1 hon
      exact ⟨n', u, m, u', m', s, f, ⟨c, x, d, ho⟩, hu, ho', hne, rfl⟩
    · rintro ⟨n, u, m, u', m', s, f, ⟨c, x, d, ho⟩, hu, ho', hne, rfl⟩
      obtain ⟨n₁, u₁, m₁, c₁, x₁, d₁, e, -, hm⟩ := K.rows _ ho
      simp only [List.cons.injEq, Option.some.injEq, Datum.int.injEq, Datum.timestamp.injEq] at e
      obtain ⟨rfl, -, rfl, -, -, rfl, -⟩ := e
      obtain ⟨n₁, u₁, m₁, s₁, f₁, v₁, e, hu', hm', -⟩ := K.records _ ho'
      simp only [List.cons.injEq, Option.some.injEq, Datum.int.injEq, Datum.timestamp.injEq] at e
      obtain ⟨-, rfl, -, -, rfl, -⟩ := e
      refine List.mem_map.2 ⟨leftUpd n u m ++ openRow n u' m' s f, List.mem_flatMap.2 ⟨_, (L _).2 ⟨n, u, m, c, x, d, ho, hu, hm, rfl⟩,
        List.mem_map.2 ⟨_, List.mem_filter.2 ⟨(R _).2 ⟨n, u', m', s, f, ho', hu', hm', rfl⟩, (upd_iff hm hm').2 ⟨rfl, hne⟩⟩, rfl⟩⟩, rfl⟩
  · refine Den.Keeps.nodup (xs := _) (.project <| .project <| .project <| .join rfl (.of_perm (.of_eq (List.map_congr_left (g := (·[0]?))
      fun a ha => ?_))) (fun a ha b => ?_) fun a ha => ?_) hL
    · obtain ⟨n, u, m, c, x, d, -, -, -, rfl⟩ := (L a).1 ha; rfl
    · obtain ⟨n, u, m, c, x, d, -, -, -, rfl⟩ := (L a).1 ha; rfl
    · obtain ⟨n, u, m, c, x, d, -, -, hm, rfl⟩ := (L a).1 ha
      refine Den.matched_one (c := some (int n)) hR fun b hb hon => ?_
      obtain ⟨n', u', m', s, f, -, -, hm', rfl⟩ := (R b).1 hb
      obtain ⟨rfl, -⟩ := (upd_iff hm hm').1 hon
      rfl

theorem del_facts (K : Known orders old) (hO : db rawT = some orders) (hT : db histT = some old)
    (h : (delPart.den w db ch s (Row.full [])).errs = []) :
    (∀ b ∈ (delPart.den w db ch s (Row.full [])).rows, ∃ n u m s f, Open old n u m s f ∧ (∀ u' m', ¬ Order orders n u' m') ∧
      ∃ t, b = [str "delete", none, none, none, none, at' t, at' t, at' t, str (recordId n u)]) ∧
    ((delPart.den w db ch s (Row.full [])).rows.map (·[8]?)).Nodup := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) h
  obtain ⟨h2, r2⟩ := Rel.project_rows (o := []) h1
  obtain ⟨h3, r3⟩ := Rel.project_rows (o := []) h2
  obtain ⟨h4, r4⟩ := Rel.filter_rows (o := []) h3
  obtain ⟨h5, h6, r5⟩ := Rel.left_rows (o := []) h4
  obtain ⟨L, -, hL⟩ := open_rows K hT h5
  obtain ⟨R, hR⟩ := order_rows K hO (fun n u m => [int n, m, at' u, int n]) (fun n u m => ⟨rfl, rfl⟩) h6
  constructor
  · intro b hb
    rw [r1, r2, r3, r4, r5] at hb
    simp only [List.map_map] at hb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
    obtain ⟨hr, hc⟩ := List.mem_filter.1 hr
    obtain ⟨a, ha, hr⟩ := Den.mem_join.1 hr
    obtain ⟨n, u, m, s, f, ho, -, -, rfl⟩ := (L a).1 ha
    rcases hr with ⟨b', hb', hon, rfl⟩ | ⟨-, hno, rfl⟩
    · obtain ⟨n', u', m', c, x, d, -, -, -, rfl⟩ := (R b').1 hb'
      cases hc
    · refine ⟨n, u, m, s, f, ho, ?_, _, rfl⟩
      rintro u' m' ⟨c, x, d, ho'⟩
      obtain ⟨n₁, u₁, m₁, c₁, x₁, d₁, e, hu, hm⟩ := K.rows _ ho'
      simp only [List.cons.injEq, Option.some.injEq, Datum.int.injEq, Datum.timestamp.injEq] at e
      obtain ⟨rfl, -, rfl, -, -, rfl, -⟩ := e
      have := hno _ ((R _).2 ⟨n, _, _, _, _, _, ho', hu, hm, rfl⟩)
      rw [(eq_iff (i := 7) (j := 11) (a := n) (b := n) rfl rfl).2 rfl] at this
      cases this
  · refine Den.Keeps.nodup (xs := _) (.project <| .project <| .project <| .filter <| .join rfl (.of_perm (.of_eq (List.map_congr_left (g := (·[3]?))
      fun a ha => ?_))) (fun a ha b => ?_) fun a ha => ?_) hL
    · obtain ⟨n, u, m, s, f, -, -, -, rfl⟩ := (L a).1 ha; rfl
    · obtain ⟨n, u, m, s, f, -, -, -, rfl⟩ := (L a).1 ha; rfl
    · obtain ⟨n, u, m, s, f, -, -, -, rfl⟩ := (L a).1 ha
      refine Den.matched_one (c := some (int n)) hR fun b hb hon => ?_
      obtain ⟨n', u', m', c, x, d, -, -, -, rfl⟩ := (R b).1 hb
      obtain rfl := (eq_iff (i := 7) (j := 11) (a := n) (b := n') rfl rfl).1 hon
      rfl

theorem occurs_of_order {n u : Int} {m : Value} (h : Order orders n u m) (hu : Dated u) : Occurs orders old n u :=
  let ⟨_, _, _, h⟩ := h; occurs_order h hu
theorem occurs_of_open (K : Known orders old) {n u : Int} {m s f : Value} (h : Open old n u m s f) : Occurs orders old n u := by
  obtain ⟨n₁, u₁, m₁, s₁, f₁, v₁, e, hu, -⟩ := K.records _ h
  simp only [List.cons.injEq, Option.some.injEq, Datum.int.injEq, Datum.timestamp.injEq] at e
  obtain ⟨-, -, -, -, rfl, -⟩ := e
  exact occurs_record h hu

theorem staged (K : Known orders old) (hO : db rawT = some orders) (hT : db histT = some old)
    (h : (staging.den w db ch s (Row.full [])).errs = []) : Staged orders old (staging.den w db ch s (Row.full [])).rows := by
  obtain ⟨h1, h2, r1⟩ := Rel.union_rows (o := []) h
  obtain ⟨h3, h4, r2⟩ := Rel.union_rows (o := []) h2
  obtain ⟨I, hI⟩ := ins_facts K hO hT h1
  obtain ⟨U, hU⟩ := upd_facts K hO hT h3
  obtain ⟨D, hD⟩ := del_facts K hO hT h4
  rw [r1, r2]
  generalize (insPart.den w db _ _ (Row.full [])).rows = is at I hI ⊢
  generalize (updPart.den w db _ _ (Row.full [])).rows = us at U hU ⊢
  generalize (delPart.den w db _ _ (Row.full [])).rows = ds at D hD ⊢
  refine ⟨fun b hb => ?_, ?_, ?_, fun n u m hb a ha ho hn => ?_⟩
  · rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨n, u, m, ⟨c, x, d, h⟩, hu, rfl, -⟩ := I b hb
      exact .inl ⟨n, u, m, c, x, d, h, hu, rfl⟩
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨n, u, m, u', m', s, f, -, -, h, -, rfl⟩ := (U b).1 hb
      exact .inr ⟨_, h, rfl, _, rfl, _, _, _, _, _, _, _, _, .inl rfl, rfl⟩
    · obtain ⟨n, u, m, s, f, h, -, t, rfl⟩ := D b hb
      exact .inr ⟨_, h, rfl, _, rfl, _, _, _, _, _, _, _, _, .inr rfl, rfl⟩
  · rw [List.map_append, List.map_append]
    refine List.nodup_append.2 ⟨List.pairwise_map.2 ((List.pairwise_map.1 hI).imp_of_mem fun {a b} ha hb hne e => hne ?_),
      List.nodup_append.2 ⟨List.pairwise_map.2 ((List.pairwise_map.1 hU).imp_of_mem fun {a b} ha hb hne e => hne ?_), hD, ?_⟩, ?_⟩
    · rintro x hx y hy rfl
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      obtain ⟨b, hb, e⟩ := List.mem_map.1 hy
      obtain ⟨n, u, m, u₁, m₁, s, f, ho, -, h, -, rfl⟩ := (U a).1 ha
      obtain ⟨n', u', m', s', f', h', hno, t, rfl⟩ := D b hb
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Datum.str.injEq] at e
      exact hno _ _ ((K.id_inj (occurs_of_open K h') (occurs_of_open K h) e).1 ▸ ho)
    · rintro x hx y hy rfl
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      obtain ⟨n, u, m, ho, hu, rfl, hne⟩ := I a ha
      rcases List.mem_append.1 hy with hy | hy <;> obtain ⟨b, hb, e⟩ := List.mem_map.1 hy
      · obtain ⟨n', u', m', u₂, m₂, s', f', -, -, h', -, rfl⟩ := (U b).1 hb
        simp only [insRow, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Datum.str.injEq] at e
        obtain ⟨rfl, rfl⟩ := K.id_inj (occurs_of_open K h') (occurs_of_order ho hu) e
        obtain ⟨c, x, d, ho⟩ := ho
        have := K.dated _ ho _ h' rfl rfl rfl
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at this
        exact hne _ _ _ _ h' this.symm
      · obtain ⟨n', u', m', s', f', h', hno, t, rfl⟩ := D b hb
        simp only [insRow, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Datum.str.injEq] at e
        exact hno _ _ ((K.id_inj (occurs_of_open K h') (occurs_of_order ho hu) e).1 ▸ ho)
    · obtain ⟨n, u, m, h, hu, rfl, -⟩ := I a ha
      obtain ⟨n', u', m', h', hu', rfl, -⟩ := I b hb
      simp only [insRow, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Datum.str.injEq] at e ⊢
      rw [(K.id_inj (occurs_of_order h hu) (occurs_of_order h' hu') e).1]
    · obtain ⟨n, u, m, u₁, m₁, s, f, -, -, h, -, rfl⟩ := (U a).1 ha
      obtain ⟨n', u', m', u₂, m₂, s', f', -, -, h', -, rfl⟩ := (U b).1 hb
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Datum.str.injEq] at e ⊢
      rw [(K.id_inj (occurs_of_open K h) (occurs_of_open K h') e).1]
  · have hu : us.filter (fun b => decide (b[0]? = some (str "insert"))) = [] := List.filter_eq_nil_iff.2 fun b hb => by
      obtain ⟨n, u, m, u₁, m₁, s, f, -, -, -, -, rfl⟩ := (U b).1 hb; simp
    have hd : ds.filter (fun b => decide (b[0]? = some (str "insert"))) = [] := List.filter_eq_nil_iff.2 fun b hb => by
      obtain ⟨n', u', m', s', f', h', hno, t, rfl⟩ := D b hb; simp
    rw [List.filter_append, List.filter_append, hu, hd, List.append_nil, List.append_nil]
    exact (List.filter_sublist.map _).nodup hI
  · have hb : insRow n u m ∈ is := by
      rcases List.mem_append.1 hb with hb | hb
      · exact hb
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨n, u, m, u₁, m₁, s, f, -, -, -, -, e⟩ := (U _).1 hb; simp [insRow] at e
      · obtain ⟨n', u', m', s', f', h', hno, t, e⟩ := D _ hb; simp [insRow] at e
    obtain ⟨n₁, u₁, m₁, h, hu, e, hne⟩ := I _ hb
    simp only [insRow, List.cons.injEq, Option.some.injEq, Datum.int.injEq, Datum.timestamp.injEq] at e
    obtain ⟨-, rfl, rfl, rfl, -⟩ := e
    obtain ⟨n', u', m', s, f, v, rfl, -⟩ := K.records a ha
    obtain rfl := open_iff.1 ho
    simp only [List.getElem?_cons_zero, Option.some.injEq, Datum.int.injEq] at hn
    subst hn
    exact ⟨_, rfl, _, List.mem_append_right _ (List.mem_append_left _ ((U _).2 ⟨_, _, _, _, _, _, _, h, hu, ha, hne _ _ _ _ ha, rfl⟩)),
      _, _, _, _, _, _, _, _, .inl rfl, rfl⟩

end

end Shop.Snap.ProofAux
