import Flowtract.GoogleSql.Core.Merge.Rows
import Flowtract.GoogleSql.Core.Several

/-!
# Flowtract.GoogleSql.Core.Drawn — one of two whole contents

`Rel.drawn a b n` gives the rows of the table `a` or those of the table `b`, one of the two as a whole, and nothing says which. It is no new operator: a LIMIT without an order takes one of two numbers, and the join
keeps the contents with this number. A goal is about every choice of the engine, so it is about both contents. It stands for what a statement finds in a table that another node may write before or after it
(`Flowtract.Adapter.Drawn`).
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 0 か 1 の、どちらか 1 つを持つ 1 行。どちらかは、決まっていない。 -/
def Rel.either : Rel := .limit [] ⟨0, 1⟩ (.project [.col 0] (.unnest (.lit (.array .int64) (some (.arr [some (.int 0), some (.int 1)]))) false (.values [] [[]])))

/-- 意味: 位置 `k` から始まる `n` 個の列。 -/
def columnsFrom (k n : Nat) : List Expr := (List.range' k n).map .col

/-- 意味: 列が `n` 個のテーブル `t` の行の、前に、番号 `i` の列を足したもの。 -/
def Rel.numbered (i : Int) (n : Nat) (t : String) : Rel := .project (.lit .int64 (some (.int i)) :: columnsFrom 0 n) (.scan t)

/-- 意味: 列が `n` 個のテーブル `a` と `b` の、どちらか 1 つの行の全体。どちらかは、決まっていない。 -/
def Rel.drawn (a b : String) (n : Nat) : Rel :=
  .project (columnsFrom 2 n) (.join .inner 1 (n + 1) (.call .eq [.col 1, .col 0]) .either (.union (.numbered 0 n a) (.numbered 1 n b)))

/-- 意味: `es` が、位置 `k` から始まる列を、順に並べたものであること。 -/
def countsFrom : Nat → List Expr → Bool
  | _, [] => true
  | k, .col i :: es => i == k && countsFrom (k + 1) es
  | _, _ :: _ => false

theorem countsFrom_eq : ∀ {es : List Expr} {k : Nat}, countsFrom k es = true → es = columnsFrom k es.length := by
  intro es
  induction es with
  | nil => exact fun _ => rfl
  | cons e es ih =>
    intro k h
    cases e <;> simp only [countsFrom, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    obtain ⟨rfl, h⟩ := h
    simp only [columnsFrom, List.length_cons, List.range'_succ, List.map_cons]
    exact congrArg (List.cons _) (ih h)

/-- 意味: 問い合わせが `Rel.drawn` の形であるときの、2 つのテーブルの名前。そうでなければ「なし」。 -/
def Rel.drawn? (n : Nat) : Rel → Option (String × String)
  | .project es (.join .inner 1 r (.call .eq [.col 1, .col 0])
      (.limit [] ⟨0, 1⟩ (.project [.col 0] (.unnest (.lit (.array .int64) (some (.arr [some (.int 0), some (.int 1)]))) false (.values [] [[]]))))
      (.union (.project (.lit .int64 (some (.int 0)) :: xs) (.scan a)) (.project (.lit .int64 (some (.int 1)) :: ys) (.scan b)))) =>
    if countsFrom 2 es && countsFrom 0 xs && countsFrom 0 ys && es.length == n && xs.length == n && ys.length == n && r == n + 1 then some (a, b) else none
  | _ => none

theorem Rel.drawn?_eq {n : Nat} {q : Rel} {a b : String} (h : q.drawn? n = some (a, b)) : q = .drawn a b n := by
  unfold Rel.drawn? at h
  split at h
  · split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩, h4⟩, h5⟩, rfl⟩ := hc
      rw [countsFrom_eq h1, countsFrom_eq h2, countsFrom_eq h3, h4, h5]
      simp [Rel.drawn, Rel.numbered, Rel.either, columnsFrom]
    · cases h
  · cases h

section
variable {w : World} {db : Database} {ch : Choice} {s : Site} {out : Cells}

/-- The number `i` as a row. -/
abbrev numberRow (i : Int) : Row := [some (.int i)]

theorem either_inner {ch : Choice} {s : Site} : Rel.den w db (.project [.col 0] (.unnest (.lit (.array .int64) (some (.arr [some (.int 0), some (.int 1)]))) false (.values [] [[]]))) ch s out =
    ⟨[numberRow 0, numberRow 1], true, [], [], [[none]]⟩ := by
  simp [Rel.den, Den.project, Den.unnest, Den.ready, Den.settle, Den.reach, rowOk, rowOf, cellsOf, EDen.cell, exprsOf, errsOn, Expr.eval, Den.unnestRow, Den.leftRows, Den.elems, absent, cellAt, EDen.pure, EDen.absent]

theorem two_perm {α : Type} {a b : α} {l : List α} (h : l.Perm [a, b]) : l = [a, b] ∨ l = [b, a] := by
  match l, h.length_eq with
  | [x, y], _ =>
    have hx : x ∈ [a, b] := h.subset List.mem_cons_self
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inl (by rw [List.perm_singleton.1 ((List.perm_cons _).1 h)])
    · exact .inr (by rw [List.perm_singleton.1 ((List.perm_cons _).1 (h.trans (List.Perm.swap _ _ _)))])

/-- One of the two numbers, and rows that hold a number or nothing. -/
theorem either_den : ∃ i : Int, (i = 0 ∨ i = 1) ∧ (Rel.either.den w db ch s out).rows = [numberRow i] ∧ (Rel.either.den w db ch s out).ok = true ∧
    (Rel.either.den w db ch s out).errs = [] ∧ ∀ c ∈ (Rel.either.den w db ch s out).reach, c = [none] ∨ ∃ j, c = (numberRow j).full := by
  have hr : Den.ready (exprsOf w.env out []) (⟨[numberRow 0, numberRow 1], true, [], [], [[none]]⟩ : Den) = true := by simp [Den.ready, rowOk, exprsOf]
  unfold Rel.either Rel.den
  rw [either_inner]
  unfold Den.limit
  simp only [List.map_nil, hr, Den.settle, ↓reduceIte]
  have hp : (Den.sorted (rowOf (exprsOf w.env out [])) [] (ch.here.order 0) [numberRow 0, numberRow 1]).Perm [numberRow 0, numberRow 1] := Den.sorted_perm _ _ _ _
  have he : errsOn (exprsOf w.env out []) (Den.reach ⟨[numberRow 0, numberRow 1], true, [], [], [[none]]⟩) = [] := by simp [errsOn, exprsOf]
  have key : ∀ (i j : Int), Den.sorted (rowOf (exprsOf w.env out [])) [] (ch.here.order 0) [numberRow 0, numberRow 1] = [numberRow i, numberRow j] → (i = 0 ∨ i = 1) → 
      ∃ i : Int, (i = 0 ∨ i = 1) ∧ Span.cut ⟨0, 1⟩ (Den.sorted (rowOf (exprsOf w.env out [])) [] (ch.here.order 0) [numberRow 0, numberRow 1]) = [numberRow i] ∧ True ∧
        ([] ++ errsOn (exprsOf w.env out []) (Den.reach ⟨[numberRow 0, numberRow 1], true, [], [], [[none]]⟩) = []) ∧
        ∀ c ∈ (Den.reach ⟨Span.cut ⟨0, 1⟩ (Den.sorted (rowOf (exprsOf w.env out [])) [] (ch.here.order 0) [numberRow 0, numberRow 1]), true, 
          [] ++ errsOn (exprsOf w.env out []) (Den.reach ⟨[numberRow 0, numberRow 1], true, [], [], [[none]]⟩),
          (ch.here.part 0).run (List.map Row.full (Span.rest ⟨0, 1⟩ (Den.sorted (rowOf (exprsOf w.env out [])) [] (ch.here.order 0) [numberRow 0, numberRow 1])) ++ []),
          List.map Row.full (Span.rest ⟨0, 1⟩ (Den.sorted (rowOf (exprsOf w.env out [])) [] (ch.here.order 0) [numberRow 0, numberRow 1])) ++ [] ++ [[none]]⟩), c = [none] ∨ ∃ j, c = (numberRow j).full := by
    intro i j e hi
    refine ⟨i, hi, by rw [e]; rfl, trivial, he, ?_⟩
    rw [e]
    intro c hc
    simp only [Den.reach, List.mem_append, List.mem_map] at hc
    rcases hc with (⟨r, hr, rfl⟩ | hc) | hc
    · exact .inr ⟨i, by simp [Span.cut] at hr; rw [hr]⟩
    · have := ((ch.here.part 0).sub _).subset hc
      simp [Span.rest] at this
      exact .inr ⟨j, this⟩
    · simp [Span.rest] at hc
      rcases hc with rfl | rfl
      · exact .inr ⟨j, rfl⟩
      · exact .inl rfl
  rcases two_perm hp with e | e
  · exact key 0 1 e (.inl rfl)
  · exact key 1 0 e (.inr rfl)

theorem columnsFrom_row {env : Env} {r x : Row} {k : Nat} (hk : x.length = k) :
    rowOf (exprsOf env out (columnsFrom k r.length)) (x ++ r) = r ∧ rowOk (exprsOf env out (columnsFrom k r.length)) (x ++ r) = true := by
  have h : ∀ i, i < r.length → cellAt (Row.full (x ++ r)) (k + i) = .pure (r[i]?.getD none) := fun i hi => by
    apply cellAt_full
    rw [List.getElem?_append_right (by omega), show k + i - x.length = i by omega, List.getElem?_eq_getElem hi]; rfl
  refine ⟨?_, ?_⟩
  · apply List.ext_getElem? 
    intro i
    simp only [rowOf, exprsOf, columnsFrom, List.map_map, List.getElem?_map, Expr.eval, Function.comp_def]
    by_cases hi : i < r.length
    · rw [List.getElem?_range' hi, List.getElem?_eq_getElem hi]
      simp only [Option.map_some, Nat.one_mul, h i hi, EDen.pure, List.getElem?_eq_getElem hi, Option.getD_some]
    · rw [List.getElem?_eq_none (by simpa using hi), List.getElem?_eq_none (by omega)]; rfl
  · simp only [rowOk, exprsOf, columnsFrom, List.all_eq_true, List.mem_map, List.mem_range'_1]
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    have := h (j - k) (by omega)
    rw [show k + (j - k) = j by omega] at this
    simp only [Expr.eval, this, EDen.pure]

theorem numbered_den {i : Int} {n : Nat} {t : String} {T : Table} (h : db t = some T) (hn : ∀ r ∈ T, r.length = n) :
    ∃ T' : Table, T'.Perm T ∧ (Rel.numbered i n t).den w db ch s out = ⟨T'.map (numberRow i ++ ·), true, [], [], []⟩ := by
  obtain ⟨T', hp, he⟩ := Rel.scan_den (w := w) (ch := ch.kid 0) (s := s.at 0) (out := out) h
  refine ⟨T', hp, ?_⟩
  have key : ∀ r ∈ T', rowOf (exprsOf w.env out (.lit .int64 (some (.int i)) :: columnsFrom 0 n)) r = numberRow i ++ r ∧
      rowOk (exprsOf w.env out (.lit .int64 (some (.int i)) :: columnsFrom 0 n)) r = true := by
    intro r hr
    obtain ⟨h1, h2⟩ := columnsFrom_row (env := w.env) (out := out) (r := r) (x := []) (k := 0) rfl
    rw [hn r (hp.subset hr), List.nil_append] at h1 h2
    exact ⟨congrArg (some (Datum.int i) :: ·) h1, by simpa [rowOk, exprsOf, Expr.eval, EDen.pure] using h2⟩
  have hr : Den.ready (exprsOf w.env out (.lit .int64 (some (.int i)) :: columnsFrom 0 n)) ⟨T', true, [], [], []⟩ = true := by
    simp only [Den.ready, Bool.true_and, List.all_eq_true]; exact fun r hr => (key r hr).2
  have hcols : ∀ r ∈ T', ∀ e ∈ columnsFrom 0 n, (e.eval w.env out r.full).errs = [] := by
    intro r hr e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    have : j < r.length := by have := hn r (hp.subset hr); have := List.mem_range'_1.1 hj; omega
    simp only [Expr.eval, cellAt_full (List.getElem?_eq_getElem this), EDen.pure]
  unfold Rel.numbered Rel.den
  rw [he]
  unfold Den.project
  simp only [hr, Den.settle, ↓reduceIte, List.map_nil, List.nil_append, Den.reach, List.append_nil, Den.mk.injEq, true_and, and_true]
  refine ⟨List.map_congr_left fun r hr => (key r hr).1, ?_⟩
  simp only [errsOn, exprsOf, List.flatMap_eq_nil_iff, List.mem_map]
  rintro _ ⟨r, hr, rfl⟩ _ ⟨e, he, rfl⟩
  rcases List.mem_cons.1 he with rfl | he
  · rfl
  · exact hcols r hr e he

/-- The condition of the join, as it stands after every condition is at its place. -/
abbrev sameNumber : Expr := .conn false [.call .eq [.col 1, .col 0]]

theorem same_number {env : Env} {i j : Int} {r : Row} : sameNumber.eval env out (Row.full (numberRow i ++ (numberRow j ++ r))) = ⟨some (.bool (decide (j = i))), true, []⟩ := by
  have h : Fn.app env .eq [some (.int j), some (.int i)] = .ok (some (.bool (decide (j = i)))) := rfl
  simp only [Expr.eval, Expr.evalList, cellAt, Row.full, List.cons_append, List.nil_append, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, EDen.pure,
    EDen.call, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.all_cons, List.all_nil, Bool.and_true, List.map_cons, List.map_nil, h, EDen.ofRes, ↓reduceIte]
  cases decide (j = i) <;> simp [EDen.conn, EDen.is, Value.isBoolish]

/-- A cell of the column with the number: it holds a number, or it is not there yet. -/
def Numbered (c : Cell) : Prop := c = none ∨ ∃ i, c = some (some (.int i))

theorem number_errs {env : Env} {a b : Cell} {c : Cells} (ha : Numbered a) (hb : Numbered b) : (sameNumber.eval env out (a :: b :: c)).errs = [] := by
  rcases ha with rfl | ⟨i, rfl⟩ <;> rcases hb with rfl | ⟨j, rfl⟩
  case inr.inr => 
    have h : Fn.app env .eq [some (.int j), some (.int i)] = .ok (some (.bool (decide (j = i)))) := rfl
    simp only [Expr.eval, Expr.evalList, cellAt, List.getElem?_cons_succ, List.getElem?_cons_zero, EDen.pure,
      EDen.call, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.all_cons, List.all_nil, Bool.and_true, List.map_cons, List.map_nil, h, EDen.ofRes, ↓reduceIte]
    cases decide (j = i) <;> simp [EDen.conn, EDen.is, Value.isBoolish]
  all_goals simp [Expr.eval, Expr.evalList, cellAt, EDen.pure, EDen.absent, EDen.call, EDen.ofRes, EDen.conn, EDen.is, Value.isBoolish]

/-- `Rel.drawn` with every condition at its place. -/
abbrev Rel.drawnPlan (a b : String) (n : Nat) : Rel :=
  .project (columnsFrom 2 n) (.join .inner 1 (n + 1) sameNumber .either (.union (.numbered 0 n a) (.numbered 1 n b)))

theorem Rel.drawn_push {a b : String} {n : Nat} : (Rel.drawn a b n).push [] = Rel.drawnPlan a b n := rfl

variable {a b : String} {A B : Table} {n : Nat} {o : Row}

/-- **One of the two contents as a whole, and no error.** -/
theorem drawn_den (ha : db a = some A) (hb : db b = some B) (hA : ∀ r ∈ A, r.length = n) (hB : ∀ r ∈ B, r.length = n) :
    ((Rel.drawnPlan a b n).den w db ch s o.full).ok = true ∧ ((Rel.drawnPlan a b n).den w db ch s o.full).errs = [] ∧
      ∃ i : Int, (Rel.either.den w db ((ch.kid 0).kid 0) ((s.at 0).left .inner) o.full).rows = [numberRow i] ∧
        ((i = 0 ∧ ((Rel.drawnPlan a b n).den w db ch s o.full).rows.Perm A) ∨ (i = 1 ∧ ((Rel.drawnPlan a b n).den w db ch s o.full).rows.Perm B)) := by
  obtain ⟨i, hi, e1, -, e3, e4⟩ := either_den (w := w) (db := db) (ch := (ch.kid 0).kid 0) (s := (s.at 0).left .inner) (out := o.full)
  obtain ⟨A', pA, eA⟩ := numbered_den (w := w) (ch := ((ch.kid 0).kid 1).kid 0) (s := ((s.at 0).right .inner).at 0) (out := o.full) (i := 0) ha hA
  obtain ⟨B', pB, eB⟩ := numbered_den (w := w) (ch := ((ch.kid 0).kid 1).kid 1) (s := ((s.at 0).right .inner).at 1) (out := o.full) (i := 1) hb hB
  have hu : (Rel.union (.numbered 0 n a) (.numbered 1 n b)).den w db ((ch.kid 0).kid 1) ((s.at 0).right .inner) o.full =
      ⟨A'.map (numberRow 0 ++ ·) ++ B'.map (numberRow 1 ++ ·), true, [], [], []⟩ := by
    rw [Rel.den, eA, eB]; rfl
  have right : ∀ c ∈ ((Rel.union (.numbered 0 n a) (.numbered 1 n b)).den w db ((ch.kid 0).kid 1) ((s.at 0).right .inner) o.full).reach,
      ∃ j : Int, ∃ r : Row, r.length = n ∧ c = some (some (.int j)) :: r.full := by
    intro c hc
    rw [hu] at hc
    simp only [Den.reach, List.append_nil, List.map_append, List.map_map, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · exact ⟨0, r, hA r (pA.subset hr), rfl⟩
    · exact ⟨1, r, hB r (pB.subset hr), rfl⟩
  have left : ∀ c ∈ (Rel.either.den w db ((ch.kid 0).kid 0) ((s.at 0).left .inner) o.full).reach, ∃ x, Numbered x ∧ c = [x] := by
    intro c hc
    rcases e4 c hc with rfl | ⟨j, rfl⟩
    · exact ⟨_, .inl rfl, rfl⟩
    · exact ⟨_, .inr ⟨j, rfl⟩, rfl⟩
  have joinErrs : ((Rel.join .inner 1 (n + 1) sameNumber .either (.union (.numbered 0 n a) (.numbered 1 n b))).den w db (ch.kid 0) (s.at 0) o.full).errs = [] := by
    unfold Rel.den Den.join
    simp only [List.append_eq_nil_iff]
    refine ⟨⟨e3, by rw [hu]⟩, errsOn_nil.2 fun c hc f hf => ?_⟩
    cases List.mem_singleton.1 hf
    simp only [Den.onCells, Den.besideL, Den.besideR, Den.pairs, List.mem_append, List.mem_flatMap, List.mem_map] at hc
    rcases hc with (⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨y, hy, rfl⟩
    · obtain ⟨x, h1, rfl⟩ := left x hx
      obtain ⟨j, r, -, rfl⟩ := right y hy
      exact number_errs h1 (.inr ⟨j, rfl⟩)
    · obtain ⟨x, h1, rfl⟩ := left x hx
      exact number_errs h1 (.inl rfl)
    · obtain ⟨j, r, -, rfl⟩ := right y hy
      exact number_errs (.inl rfl) (.inr ⟨j, rfl⟩)
  have wide : ∀ c ∈ ((Rel.join .inner 1 (n + 1) sameNumber .either (.union (.numbered 0 n a) (.numbered 1 n b))).den w db (ch.kid 0) (s.at 0) o.full).reach, c.length = 2 + n := by
    intro c hc
    rcases Rel.join_reach hc with ⟨x, hx, h⟩ | ⟨y, hy, h⟩
    · obtain ⟨x, -, rfl⟩ := left x hx
      rcases h with ⟨y, hy, rfl⟩ | rfl | h
      · obtain ⟨j, r, hr, rfl⟩ := right y hy
        simp [hr]; omega
      · simp [absent]; omega
      · cases h.1
    · obtain ⟨j, r, hr, rfl⟩ := right y hy
      rcases h with rfl | h
      · simp [absent, hr]; omega
      · cases h.1
  have errs : ((Rel.drawnPlan a b n).den w db ch s o.full).errs = [] := by
    unfold Rel.drawnPlan Rel.den Den.project
    simp only [Den.settle_errs, List.append_eq_nil_iff]
    refine ⟨joinErrs, errsOn_nil.2 fun c hc f hf => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hf
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    have hl := wide c hc
    have := List.mem_range'_1.1 hj
    have hlt : j < c.length := by omega
    simp only [Expr.eval, cellAt, List.getElem?_eq_getElem hlt]
    cases c[j] <;> rfl
  have ok := Rel.den_good w db (Rel.drawnPlan a b n) ch s o errs
  refine ⟨ok, errs, i, e1, ?_⟩
  obtain ⟨-, -, hj⟩ := Rel.join_rows joinErrs
  have hp := (Rel.project_ok ok).2.1
  rw [hj, e1, hu] at hp
  have pick : ∀ (j : Int) (T : Table), (∀ r ∈ T, r.length = n) →
      ((T.map (numberRow j ++ ·)).filter fun b => (sameNumber.eval w.env o.full (Row.full (numberRow i ++ b))).val.isTrue) = if j = i then T.map (numberRow j ++ ·) else [] := by
    intro j T _
    split
    · rename_i e
      refine List.filter_eq_self.2 fun x hx => ?_
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
      rw [same_number, decide_eq_true e]; rfl
    · rename_i e
      refine List.filter_eq_nil_iff.2 fun x hx => ?_
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
      rw [same_number, decide_eq_false e]; simp [Value.isTrue]
  have drop : ∀ (j : Int) (T : Table), (∀ r ∈ T, r.length = n) →
      ((T.map (numberRow j ++ ·)).map (numberRow i ++ ·)).map (rowOf (exprsOf w.env o.full (columnsFrom 2 n))) = T := by
    intro j T hT
    rw [List.map_map, List.map_map]
    refine (List.map_congr_left fun r hr => ?_).trans (List.map_id T)
    have := (columnsFrom_row (env := w.env) (out := o.full) (r := r) (x := numberRow i ++ numberRow j) (k := 2) rfl).1
    rw [hT r hr] at this
    simpa using this
  have lA : ∀ r ∈ A', r.length = n := fun r hr => hA r (pA.subset hr)
  have lB : ∀ r ∈ B', r.length = n := fun r hr => hB r (pB.subset hr)
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Den.matched, List.filter_append, pick 0 A' lA, pick 1 B' lB] at hp
  rcases hi with rfl | rfl
  · refine .inl ⟨rfl, ?_⟩
    simp only [↓reduceIte, show ((1 : Int) = 0) = False from by simp, List.append_nil] at hp
    rw [hp, drop 0 A' lA]; exact pA
  · refine .inr ⟨rfl, ?_⟩
    simp only [↓reduceIte, show ((0 : Int) = 1) = False from by simp, List.nil_append] at hp
    rw [hp, drop 1 B' lB]; exact pB

/-- The choice that takes the first of the two numbers, or the second. -/
def takeOne (second : Bool) : Choice :=
  .node {} fun _ => .node {} fun _ => .node { order := fun _ => if second then ⟨List.reverse, List.reverse_perm, fun _ => none, fun _ => (⟨id, fun _ => .refl _⟩, fun _ => none)⟩ else default } fun _ => .plain

theorem takeOne_rows {second : Bool} : (Rel.either.den w db (((takeOne second).kid 0).kid 0) s out).rows = [numberRow (if second then 1 else 0)] := by
  unfold Rel.either Rel.den
  rw [either_inner]
  have hr : Den.ready (exprsOf w.env out []) (⟨[numberRow 0, numberRow 1], true, [], [], [[none]]⟩ : Den) = true := by simp [Den.ready, rowOk, exprsOf]
  unfold Den.limit
  simp only [List.map_nil, hr, Den.settle, ↓reduceIte]
  cases second <;> rfl

/-- 意味: まだ無いかもしれないテーブルを表す問い合わせ（`Adapter.maybeMissingQuery`）の条件。選んだ番号が 0 なら失敗し、1 なら真。`m` はエラーの文。 -/
def Expr.perhaps (m : String) : Expr :=
  .ite (.call .eq [.col 0, .lit .int64 (some (.int 0))]) (.call (.builtin (.typed (.mk (.raiseAs .bool) [.string]))) [.lit .string (some (.str m))]) (.lit .bool (some (.bool true)))

/-- 意味: 列が `n` 個のテーブル `t` の行の全体か、エラーの文 `m` での失敗。どちらかは、決まっていない。どの条件も、あるべき所に置いてある。 -/
abbrev Rel.perhapsPlan (m t : String) (n : Nat) : Rel :=
  .project (columnsFrom 1 n) (.join .inner 1 n (.conn false []) (.filter (.conn false [.perhaps m]) .either) (.scan t))

section
variable {t m : String} {T : Table} {n : Nat} {o : Row}

/-- **What an inner join gives that ends**: the matching pairs, and both sides ended as well. -/
theorem Rel.join_ok {wl wr : Nat} {on : Expr} {l r : Rel} (h : ((Rel.join .inner wl wr on l r).den w db ch s o.full).ok = true) :
    (l.den w db (ch.kid 0) (s.left .inner) o.full).ok = true ∧ (r.den w db (ch.kid 1) (s.right .inner) o.full).ok = true ∧
      ((Rel.join .inner wl wr on l r).den w db ch s o.full).rows = (l.den w db (ch.kid 0) (s.left .inner) o.full).rows.flatMap fun a =>
        (Den.matched (on.eval w.env o.full) a (r.den w db (ch.kid 1) (s.right .inner) o.full).rows).map (a ++ ·) := by
  simp only [Rel.den] at h ⊢
  revert h
  generalize l.den w db (ch.kid 0) (s.left .inner) o.full = x
  generalize r.den w db (ch.kid 1) (s.right .inner) o.full = y
  intro h
  unfold Den.join at h ⊢
  dsimp only at h ⊢
  rw [h]
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, by simp [Den.settle, Den.leftRows, JoinKind.outerLeft, JoinKind.outerRight]⟩

/-- **What a filter gives that ends**: the condition has a value on every row, and the rows on which it is TRUE stay. -/
theorem Rel.filter_ok {p : Expr} {q : Rel} (h : ((Rel.filter p q).den w db ch s o.full).ok = true) :
    (∀ r ∈ (q.den w db (ch.kid 0) (s.under p.drops) o.full).rows, (p.eval w.env o.full r.full).ok = true) ∧
      ((Rel.filter p q).den w db ch s o.full).rows = (q.den w db (ch.kid 0) (s.under p.drops) o.full).rows.filter fun r => (p.eval w.env o.full r.full).val.isTrue := by
  simp only [Rel.den] at h ⊢
  revert h
  generalize q.den w db (ch.kid 0) (s.under p.drops) o.full = x
  intro h
  unfold Den.filter at h ⊢
  dsimp only at h ⊢
  cases hr : Den.ready [p.eval w.env o.full] x with
  | false => rw [hr] at h; cases h
  | true =>
    refine ⟨fun r hx => ?_, rfl⟩
    simp only [Den.ready, Bool.and_eq_true, List.all_eq_true] at hr
    simpa [rowOk] using hr.2 r hx

/-- **A first run that ends finds what this run makes.** For a proof about the runs that end (`Closure.OkSteps`).

題名: まだ無いかもしれないテーブルを表す問い合わせが成功したなら、その結果は、この実行がテーブルに作った行の全体である

変数:
* `w`、`db`、`ch`、`s`、`o` — 時刻など、テーブルの内容、エンジンの選択、場所、外側の行
* `m` — エラーの文
* `t`、`T` — テーブルの名前と、この実行が作った行
* `n` — 列の数 -/
theorem perhaps_rows (h : db t = some T) (hT : ∀ r ∈ T, r.length = n) (ok : ((Rel.perhapsPlan m t n).den w db ch s o.full).ok = true) :
    ((Rel.perhapsPlan m t n).den w db ch s o.full).rows.Perm T := by
  obtain ⟨h1, h2, -⟩ := Rel.project_ok ok
  obtain ⟨T', hp, he⟩ := Rel.scan_den (w := w) (ch := (ch.kid 0).kid 1) (s := (s.at 0).right .inner) (out := o.full) h
  obtain ⟨i, hi, e1, -⟩ := either_den (w := w) (db := db) (ch := ((ch.kid 0).kid 0).kid 0) (s := ((s.at 0).left .inner).under (Expr.conn false [.perhaps m]).drops) (out := o.full)
  obtain ⟨h3, -, h4⟩ := Rel.join_ok h1
  obtain ⟨h5, h6⟩ := Rel.filter_ok h3
  rw [e1] at h5 h6
  have one : numberRow i = numberRow 1 := by
    rcases hi with rfl | rfl
    · have := h5 _ List.mem_cons_self
      cases this
    · rfl
  rw [one] at h6
  have left : ([numberRow 1].filter fun r => ((Expr.conn false [.perhaps m]).eval w.env o.full r.full).val.isTrue) = [numberRow 1] := rfl
  have all : ∀ x : Row, ((Expr.conn false []).eval w.env o.full x.full).val.isTrue = true := fun _ => rfl
  rw [h2, h4, h6, left, he]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Den.matched, all, List.filter_eq_self.2 (fun _ _ => rfl), List.map_map]
  refine (List.Perm.of_eq ((List.map_congr_left fun r hr => ?_).trans (List.map_id T'))).trans hp
  have := (columnsFrom_row (env := w.env) (out := o.full) (r := r) (x := numberRow 1) (k := 1) rfl).1
  rw [hT r (hp.subset hr)] at this
  exact this

end

/-- **Exactly the two contents are permitted, each as a whole.**

題名: どちらか一方の内容を表す問い合わせの結果は、2 つのテーブルのどちらかの行の全体に限られ、どちらも起こり、失敗はしない

変数:
* `w` — 契約の相手と、実行のときの環境
* `db` — テーブルの内容
* `a`、`b` — 2 つのテーブルの名前
* `A`、`B` — その内容
* `n` — 列の数
* `node` — 問い合わせを実行するノードの名前
* `x` — 実行の結果 -/
theorem drawn_sem {node : String} (ha : db a = some A) (hb : db b = some B) (hA : ∀ r ∈ A, r.length = n) (hB : ∀ r ∈ B, r.length = n) (x : Outcome) :
    (Rel.drawn a b n).Sem w db node x ↔ ∃ t, x = .success t ∧ (t.Perm A ∨ t.Perm B) := by
  have key := fun ch => drawn_den (w := w) (ch := ch) (s := .top node) (o := []) ha hb hA hB
  cases x with
  | failure =>
    refine ⟨fun ⟨ch, h⟩ => absurd (key ch).2.1 h, fun ⟨t, h, _⟩ => nomatch h⟩
  | success t =>
    constructor
    · rintro ⟨ch, -, h⟩
      obtain ⟨-, -, i, -, h1 | h1⟩ := key ch
      · exact ⟨t, rfl, .inl (h.symm.trans h1.2)⟩
      · exact ⟨t, rfl, .inr (h.symm.trans h1.2)⟩
    · rintro ⟨t, h, h1⟩
      cases h
      rcases h1 with h1 | h1
      · obtain ⟨ok, -, i, e, h2⟩ := key (takeOne false)
        rw [takeOne_rows] at e
        have e : (0 : Int) = i := by simpa using e
        rcases h2 with h2 | h2
        · exact ⟨takeOne false, ok, h2.2.trans h1.symm⟩
        · omega
      · obtain ⟨ok, -, i, e, h2⟩ := key (takeOne true)
        rw [takeOne_rows] at e
        have e : (1 : Int) = i := by simpa using e
        rcases h2 with h2 | h2
        · omega
        · exact ⟨takeOne true, ok, h2.2.trans h1.symm⟩

end

end Flowtract.GoogleSql.Core
