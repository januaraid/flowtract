import Flowtract.GoogleSql.Core.Merge.Asserts
import Flowtract.GoogleSql.Core.Merge.Variable

/-!
# Flowtract.GoogleSql.Core.Merge.Loop — variables that a script reads, changes and loops on

A loop of a script (`WHILE`, `LOOP`, `REPEAT`, `FOR`) is delivered statement by statement: every turn has its statements, and before a turn, and after the
last one, stands a statement that fails unless the condition is what the unrolling took it to be. A variable is a table with one row and one column, and `SET`
writes the next such table. The lemmas say of each of these statements what a proof needs, so that a turn takes a few lines:

* `Rel.Reads db q vs` — `q` is the row of the variables an expression reads, any number of them, and `vs` are their values: `.one h` where the expression
  reads a variable at one place only; else `.next .none h` for one variable (`i < 6 - i`) and `.next (.next .none h₁) h₂` for two (`i < n`), in the order of
  the columns.
* An expression that reads variables at two or more places is a subquery of its own in the plan. So there are two forms of each statement: `Rel.checked e V`
  and `Rel.checkedRow e q` check a condition, `Rel.next e q` and `Rel.nextRow e q` are `SET x = e`. The second is the one for two or more places.
* `Rel.checked_risks`, `Rel.checkedRow_risks`: the check does not fail where the condition is TRUE for the values. `Rel.next_risks`, `Rel.nextRow_risks`:
  SET does not fail; `Rel.next_rows`, `Rel.nextRow_rows`: the new value.
* `Rel.value_risks`, `Rel.value_rows`: the same for one of several values, as `SET (a, b) = (a + a, b + a)` computes them: each value is added to the row
  of those before it, and all of them read the variables as they were before the statement.
* `Rel.variable_rows` — the rows of a statement that reads a variable: each input row with the value beside it.

A query is evaluated on rows that "do not exist yet", so an expression over the variables is also met without some of the values: the cell `none`.
`metCells vs` lists these rows, the full one included. `met_cells` goes through them where the values are written out.

Not covered: a condition with a subquery on a table of the user, and variables beside the rows of a table where a condition or a join above can drop them.
-/

namespace Flowtract.GoogleSql.Core

variable {w : World} {db : Database} {V : String} {v : Value} {vs : List Value} {q : Rel} {ch : Choice} {s : Site}

/-! ## The variables an expression reads -/

/-- The value of the variable `V`, as a query without a table reads it. -/
abbrev Rel.variable (V : String) : Rel := .apply .scalar 0 (.scan V) (.values [] [[]])

/-- 意味: `q` が、変数の値 `vs` を 1 行に並べたものであること。変数を 1 つだけ読む式と、2 つ以上読む式の、入力の形である。

例: `WHILE i < n` の条件は、`i` と `n` の値を並べた 1 行の上で計算される。 -/
inductive Rel.Reads (db : Database) : Rel → List Value → Prop
  | one {V : String} {v : Value} : db V = some [[v]] → Rel.Reads db (.variable V) [v]
  | none : Rel.Reads db (.values [] [[]]) []
  | next {q : Rel} {vs : List Value} {V : String} {v : Value} : Rel.Reads db q vs → db V = some [[v]] →
      Rel.Reads db (.project ((List.range (vs.length + 1)).map .col) (.apply .scalar vs.length (.scan V) q)) (vs ++ [v])

/-- 意味: 変数の値 `vs` を並べた行の上で計算する式が出会う行。どの値も、有るか、まだ無いかのどちらかである。 -/
def metCells : List Value → List Cells
  | [] => [[]]
  | v :: vs => (metCells vs).flatMap fun c => [some v :: c, none :: c]

private theorem met_cons {v : Value} {x : Cell} {c : Cells} : x :: c ∈ metCells (v :: vs) ↔ (x = none ∨ x = some v) ∧ c ∈ metCells vs := by
  simp only [metCells, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq]
  constructor
  · rintro ⟨c', h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨.inr rfl, h⟩
    · exact ⟨.inl rfl, h⟩
  · rintro ⟨rfl | rfl, h⟩
    · exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, .inl ⟨rfl, rfl⟩⟩

private theorem met_snoc {x : Cell} (hx : x = none ∨ x = some v) : ∀ {vs : List Value} {c : Cells}, c ∈ metCells vs → c ++ [x] ∈ metCells (vs ++ [v])
  | [], c, h => by
    obtain rfl := List.mem_singleton.1 h
    exact met_cons.2 ⟨hx, List.mem_singleton.2 rfl⟩
  | u :: us, [], h => by simp [metCells] at h
  | u :: us, y :: c, h => by
    obtain ⟨h1, h2⟩ := met_cons.1 h
    exact met_cons.2 ⟨h1, met_snoc hx h2⟩

private theorem met_absent : ∀ vs : List Value, absent vs.length ∈ metCells vs
  | [] => List.mem_singleton.2 rfl
  | _ :: vs => met_cons.2 ⟨.inl rfl, met_absent vs⟩

private theorem met_length : ∀ {vs : List Value} {c : Cells}, c ∈ metCells vs → c.length = vs.length
  | [], c, h => by obtain rfl := List.mem_singleton.1 h; rfl
  | _ :: _, [], h => by simp [metCells] at h
  | _ :: vs, _ :: c, h => congrArg (· + 1) (met_length (met_cons.1 h).2)

private theorem cells_same {env : Env} {out c : Cells} {n : Nat} (h : c.length = n) : cellsOf (exprsOf env out ((List.range n).map .col)) c = c := by
  subst h
  refine List.ext_getElem (by simp [cellsOf, exprsOf]) fun i _ h => ?_
  simp only [cellsOf, exprsOf, List.map_map, List.getElem_map, List.getElem_range, Function.comp, Expr.eval, cellAt, List.getElem?_eq_getElem h]
  cases c[i] <;> rfl

private theorem row_same {env : Env} {out : Cells} {r : Row} {n : Nat} (h : r.length = n) : rowOf (exprsOf env out ((List.range n).map .col)) r = r := by
  subst h
  refine List.ext_getElem (by simp [rowOf, exprsOf]) fun i _ h => ?_
  simp [rowOf, exprsOf, Expr.eval, cellAt, Row.full, List.getElem?_eq_getElem h, EDen.pure]

private theorem col_static (n : Nat) : ((List.range n).map Expr.col).all (·.static) = true := by simp [Expr.static]

/-- 題名: 変数の値を並べた行の上で計算する式が出会うのは、どの値も、有るか、まだ無いかの行だけである -/
theorem Rel.Reads.reach (h : Rel.Reads db q vs) : ∀ {ch : Choice} {s : Site} {out c : Cells}, s.above = false →
    c ∈ (q.den w db ch s out).reach → c ∈ metCells vs := by
  have nil : ∀ {ch : Choice} {s : Site} {out y : Cells}, y ∈ ((Rel.values [] [[]]).den w db ch s out).reach → y = [] := by
    intro ch s out y hy
    simp only [Rel.den, Den.reach, List.map_cons, List.map_nil, List.append_nil, List.mem_singleton] at hy
    exact hy
  induction h with
  | none => intro ch s out c _ hc; rw [nil hc]; exact List.mem_singleton.2 rfl
  | one hV =>
    intro ch s out c hs hc
    obtain ⟨y, x, hy, hx, rfl⟩ := Rel.variable_quiet_reach hV hs hc
    obtain rfl : y = [] := hy.elim nil id
    exact met_cons.2 ⟨hx, List.mem_singleton.2 rfl⟩
  | @next q vs V v _ hV ih =>
    intro ch s out c hs hc
    obtain ⟨c', h', rfl⟩ := Rel.project_reach hc
    obtain ⟨y, x, hy, hx, rfl⟩ := Rel.variable_quiet_reach hV (by simpa using hs) h'
    have hm : y ∈ metCells _ := hy.elim (ih (by simpa using hs)) (fun e => e ▸ met_absent _)
    rw [cells_same (by rw [List.length_append, met_length hm]; rfl)]
    exact met_snoc hx hm

/-- 題名: 変数の値を並べた行は、結果があれば、ちょうど 1 行である -/
theorem Rel.Reads.rows_of_ok (h : Rel.Reads db q vs) : ∀ {ch : Choice} {s : Site} {out : Cells}, (q.den w db ch s out).ok = true →
    (q.den w db ch s out).rows = [vs] := by
  have step : ∀ {q : Rel} {vs : List Value} {V : String} {v : Value} {n : Nat} {ch : Choice} {s : Site} {out : Cells}, db V = some [[v]] →
      ((q.den w db (ch.kid 0) (s.at 0) out).ok = true → (q.den w db (ch.kid 0) (s.at 0) out).rows = [vs]) →
      ((Rel.apply .scalar n (.scan V) q).den w db ch s out).ok = true → ((Rel.apply .scalar n (.scan V) q).den w db ch s out).rows = [vs ++ [v]] := by
    intro q vs V v n ch s out hV ih ho
    obtain ⟨h1, -, h2⟩ := Den.append_ok (one := fun i c => Den.subVal .scalar ((Rel.scan V).den w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c))
      (more := fun i c => Den.subMore .scalar ((Rel.scan V).den w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c) ++
        subGone w .scalar (.scan V) (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c)
      (part := ch.here.part) (place := ch.here.place) (d := q.den w db (ch.kid 0) (s.at 0) out) ho
    refine (show ((Rel.apply .scalar n (.scan V) q).den w db ch s out).rows = _ from h2).trans ?_
    rw [ih h1]
    simp only [Rel.scan_one hV]
    rfl
  induction h with
  | none => intro ch s out _; rfl
  | one hV => intro ch s out ho; exact step (q := .values [] [[]]) (vs := []) hV (fun _ => rfl) ho
  | next _ hV ih =>
    intro ch s out ho
    obtain ⟨h1, h2⟩ := Den.project_ok (show (Den.project _ _ _).ok = true from ho)
    refine (show ((Rel.project _ _).den w db ch s out).rows = _ from h2).trans ?_
    rw [step hV ih h1]
    exact congrArg (fun r => [r]) (row_same (by rw [List.length_append]; rfl))

private theorem Rel.Reads.still (h : Rel.Reads db q vs) : q.drops = false ∧ q.dropsIn = false := by
  have : q.drops = false := by induction h <;> simp_all [Rel.drops]
  cases h <;> simp_all [Rel.drops, Rel.dropsIn]

/-- 題名: 変数の値を並べることは、失敗しない -/
theorem Rel.Reads.risks {D : Decls} (h : Rel.Reads db q vs) : ∀ {ch : Choice} {s : Site} {c : Cells}, q.Risks D w db ch s c := by
  induction h with
  | none => intro ch s c; trivial
  | one hV => intro ch s c; exact Rel.variable_risks hV trivial
  | next _ hV ih => intro ch s c; exact ⟨Rel.variable_risks hV ih, exprsSafe_static (col_static _)⟩

/-- 題名: 変数を読む式が評価されるのは、上に行を落とす条件や結合が無ければ、変数の値についてか、まだ値の無い行についてだけである -/
theorem Rel.variable_alone_reach {out c : Cells} (hV : db V = some [[v]]) (hs : s.above = false)
    (hc : c ∈ ((Rel.variable V).den w db ch s out).reach) : c = [none] ∨ c = [some v] := by
  have := (Rel.Reads.one hV).reach hs hc
  simp only [metCells, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at this
  exact this.symm

/-! ## The statement that checks a condition -/

/-- The check of a condition that `q` has computed, TRUE or not: a scalar subquery with two rows unless it is TRUE. -/
abbrev Rel.checks (q : Rel) : Rel :=
  .project [.col 2] (.project [.col 0, .col 1, .col 2] (.apply .scalar 2 .twoRows
    (.project [.col 0, .ite (.col 0) (.lit .bool (some (.bool false))) (.lit .bool (some (.bool true)))] q)))

/-- **The value of `e` as a subquery of its own**: the form of an expression that reads variables at two or more places, be it one variable or several.
`q` puts the variables beside each other. -/
abbrev Rel.ownRow (e : Expr) (q : Rel) : Rel := .project [.col 0] (.apply .scalar 0 (.project [e] q) (.values [] [[]]))

/-- The statement that checks the condition `e`, which reads the one variable `V` at one place. -/
abbrev Rel.checked (e : Expr) (V : String) : Rel := .checks (.project [e] (.variable V))

/-- The statement that checks the condition `e`, which reads variables at two or more places; `q` puts them beside each other. -/
abbrev Rel.checkedRow (e : Expr) (q : Rel) : Rel := .checks (.ownRow e q)

/-- 題名: 条件を確かめる文は、条件の値が、どこでも TRUE か、まだ無いかなら、失敗しない -/
theorem Rel.checks_risks {D : Decls} {c : Cells} (hs : s.above = false) (hq : ∀ {ch : Choice} {s : Site}, s.above = false → q.Risks D w db ch s c)
    (h : ∀ {ch : Choice} {s : Site}, s.above = false → ∀ x ∈ (q.den w db ch s c).reach, x = [some (some (.bool true))] ∨ x = [none]) :
    (Rel.checks q).Risks D w db ch s c := by
  refine ⟨⟨⟨⟨hq (by simpa using hs), exprsSafe_static (by decide)⟩, Rel.quiet_risks _ (by decide) _ _ _, fun _ _ hw => absurd hw (by decide),
    fun i c hc => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun _ _ _ => ?_⟩⟩, exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩
  obtain ⟨c₁, h1, rfl⟩ := Rel.project_reach hc
  have cell := h (by simpa using hs) _ h1
  have e : ∀ ch s, ((Rel.twoRows).den w db ch s (cellsOf (exprsOf w.env c [.col 0, .ite (.col 0) (.lit .bool (some (.bool false)))
      (.lit .bool (some (.bool true)))]) c₁)).rows = [] := by
    intro ch s
    simp only [Rel.den, Den.filter]
    refine List.filter_eq_nil_iff.2 fun r _ => ?_
    rcases cell with rfl | rfl <;> exact Bool.false_ne_true
  exact Nat.le_trans (Nat.le_of_eq (congrArg List.length (e _ _))) (Nat.zero_le _)

/-- 題名: 変数を 2 か所以上で読む式の値を行に足すことは、`metCells` のどの行についても式が失敗しなければ、失敗しない

例: `SET (a, b) = (a + a, b + a)` の計画は、1 行に `a + a` の値を足し、その行に `b + a` の値を足す。

変数:
* `hs` — 上に、行を落としうる条件や結合が無いこと。ノードの計画そのものについては `rfl`
* `hq` — 式が読む変数とその値
* `h` — 式が `metCells` のどの行についても失敗しないこと。具体的な値なら `fun _ => by met_cells`
* `hb` — 値を足す前の行 `b` の計算が、失敗しないこと -/
theorem Rel.value_risks {D : Decls} {e : Expr} {n : Nat} {b : Rel} {c : Cells} (hs : s.above = false) (hq : Rel.Reads db q vs)
    (h : ∀ o, ∀ x ∈ metCells vs, (e.eval w.env o x).errs = []) (hb : b.Risks D w db (ch.kid 0) (s.at 0) c) :
    (Rel.apply .scalar n (.project [e] q) b).Risks D w db ch s c := by
  have few : ∀ {ch : Choice} {s : Site} {o : Cells}, ((Rel.project [e] q).den w db ch s o).ok = true → ((Rel.project [e] q).den w db ch s o).rows.length ≤ 1 := by
    intro ch s o hk
    obtain ⟨k1, k2⟩ := Den.project_ok (show (Den.project _ _ _).ok = true from hk)
    have k2 : ((Rel.project [e] q).den w db ch s o).rows = _ := k2
    rw [k2, hq.rows_of_ok k1]; exact Nat.le_refl 1
  have risk : ∀ {ch : Choice} {s : Site} {o : Cells}, s.above = false → (Rel.project [e] q).Risks D w db ch s o := by
    intro ch s o hs
    refine ⟨hq.risks, fun x hx _ c' hc => ?_⟩
    obtain rfl := List.mem_singleton.1 hx
    rw [h _ _ (hq.reach (by simpa using hs) hc)]; exact nofun
  exact ⟨hb, risk (by simpa using hs), fun _ _ _ h => few h, fun _ _ _ => ⟨risk (by simpa using hs), fun _ _ h => few h⟩⟩

/-- 題名: 変数を 2 か所以上で読む式の値を求めることは、`metCells` のどの行についても式が失敗しなければ、失敗しない -/
theorem Rel.ownRow_risks {D : Decls} {e : Expr} {c : Cells} (hs : s.above = false) (hq : Rel.Reads db q vs)
    (h : ∀ o, ∀ x ∈ metCells vs, (e.eval w.env o x).errs = []) : (Rel.ownRow e q).Risks D w db ch s c :=
  ⟨Rel.value_risks (by simpa using hs) hq h trivial, exprsSafe_static (by decide)⟩

private theorem own_val {e : Expr} (hq : Rel.Reads db q vs) {r : Row} (h : (Den.subVal .scalar ((Rel.project [e] q).den w db ch s r.full)).errs = []) :
    (Den.subVal .scalar ((Rel.project [e] q).den w db ch s r.full)).val = (e.eval w.env r.full (Row.full vs)).val := by
  have good := (Rel.project [e] q).den_good w db ch s r
  cases hk : ((Rel.project [e] q).den w db ch s r.full).ok
  · simp only [Den.subVal, hk, Bool.not_false, ↓reduceIte] at h
    rw [good h] at hk; cases hk
  · obtain ⟨k1, k2⟩ := Den.project_ok (show (Den.project _ _ _).ok = true from hk)
    have k2 : ((Rel.project [e] q).den w db ch s r.full).rows = _ := k2
    rw [hq.rows_of_ok k1] at k2
    simp only [Den.subVal, hk, k2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, rowOf, exprsOf, List.headD_cons]

/-- 題名: 変数を 2 か所以上で読む式の値を行に足すと、どの行にも、変数の値について式が求めた値が付く -/
theorem Rel.value_rows {e : Expr} {n : Nat} {b : Rel} {o : Row} (hq : Rel.Reads db q vs) (h : ((Rel.apply .scalar n (.project [e] q) b).den w db ch s o.full).errs = []) :
    (b.den w db (ch.kid 0) (s.at 0) o.full).errs = [] ∧ ((Rel.apply .scalar n (.project [e] q) b).den w db ch s o.full).rows =
      (b.den w db (ch.kid 0) (s.at 0) o.full).rows.map fun (r : Row) => r ++ [(e.eval w.env r.full (Row.full vs)).val] := by
  obtain ⟨h1, h2, r⟩ := Rel.apply_rows h
  refine ⟨h1, r.trans ?_⟩
  refine (List.map_congr_left fun x hx => congrArg (fun a => x.1 ++ [a]) (own_val hq (h2 x hx))).trans ?_
  generalize (b.den w db (ch.kid 0) (s.at 0) o.full).rows = l
  conv => rhs; rw [← List.zipIdx_map_fst 0 l, List.map_map]
  rfl

/-- 題名: 変数を 2 か所以上で読む式の値は、結果があれば、変数の値について式が求めた値の 1 行である -/
theorem Rel.ownRow_rows {e : Expr} (hq : Rel.Reads db q vs) (h : ((Rel.ownRow e q).den w db ch s (Row.full [])).errs = []) :
    ((Rel.ownRow e q).den w db ch s (Row.full [])).rows = [[(e.eval w.env (Row.full []) (Row.full vs)).val]] := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) h
  exact r1.trans (congrArg _ (Rel.value_rows (o := []) hq h1).2)

/-- `metCells` row by row, for values that are written out: closes `∀ x ∈ metCells vs, …` where every row computes. -/
macro "met_cells" : tactic => `(tactic| (
  simp only [metCells, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.forall_mem_cons]
  repeat' apply And.intro
  all_goals first | exact rfl | exact .inl rfl | exact .inr rfl | exact nofun))

/-- 題名: 変数を 1 か所で読むループの条件を確かめる文は、変数の値について条件が TRUE なら失敗しない

変数:
* `hs` — 上に、行を落としうる条件や結合が無いこと。ノードの計画そのものについては `rfl`
* `h1` — 変数の値について、条件が TRUE であること。具体的な値なら `rfl`
* `h0` — `metCells` のどの行（値がある行と、まだ無い行）についても、条件の計算が失敗せず、値が TRUE か、まだ無いこと。具体的な値なら `by met_cells` -/
theorem Rel.checked_risks {D : Decls} {e : Expr} {c : Cells} (hs : s.above = false) (hV : db V = some [[v]])
    (h1 : (e.eval w.env c [some v]).cell = some (some (.bool true)))
    (h0 : ∀ x ∈ metCells [v], (e.eval w.env c x).errs = [] ∧ ((e.eval w.env c x).cell = some (some (.bool true)) ∨ (e.eval w.env c x).cell = none)) :
    (Rel.checked e V).Risks D w db ch s c := by
  refine Rel.checks_risks hs (fun hs => ⟨(Rel.Reads.one hV).risks, fun x hx _ c' hc => ?_⟩) fun hs x hx => ?_
  · obtain rfl := List.mem_singleton.1 hx
    rw [(h0 _ ((Rel.Reads.one hV).reach (by simpa using hs) hc)).1]; exact nofun
  · obtain ⟨y, hy, rfl⟩ := Rel.project_reach hx
    exact (h0 _ ((Rel.Reads.one hV).reach (by simpa using hs) hy)).2.imp (congrArg fun a => [a]) (congrArg fun a => [a])

/-- 題名: 変数を 2 か所以上で読むループの条件を確かめる文は、変数の値について条件が TRUE なら失敗しない

変数:
* `hs` — 上に、行を落としうる条件や結合が無いこと。ノードの計画そのものについては `rfl`
* `hq` — 変数とその値。例: `.next (.next .none hi) hn`。1 つの変数を 2 か所で読むなら `.next .none hi`
* `h1` — 変数の値について、条件が TRUE であること。具体的な値なら `fun _ => rfl`
* `h0` — `metCells` のどの行（値がすべてある行と、一部がまだ無い行）についても、条件の計算が失敗せず、値が TRUE か、まだ無いこと。具体的な値なら
  `fun _ => by met_cells` -/
theorem Rel.checkedRow_risks {D : Decls} {e : Expr} {c : Cells} (hs : s.above = false) (hq : Rel.Reads db q vs)
    (h1 : ∀ o, (e.eval w.env o (Row.full vs)).cell = some (some (.bool true)))
    (h0 : ∀ o, ∀ x ∈ metCells vs, (e.eval w.env o x).errs = [] ∧ ((e.eval w.env o x).cell = some (some (.bool true)) ∨ (e.eval w.env o x).cell = none)) :
    (Rel.checkedRow e q).Risks D w db ch s c := by
  have one : ∀ {ch : Choice} {s : Site} {o : Cells}, (Den.subVal .scalar ((Rel.project [e] q).den w db ch s o)).ok = true →
      (Den.subVal .scalar ((Rel.project [e] q).den w db ch s o)).val = some (.bool true) := by
    intro ch s o ho
    cases hk : ((Rel.project [e] q).den w db ch s o).ok
    · simp [Den.subVal, hk] at ho
    · obtain ⟨k1, k2⟩ := Den.project_ok (show (Den.project _ _ _).ok = true from hk)
      have k2 : ((Rel.project [e] q).den w db ch s o).rows = _ := k2
      rw [hq.rows_of_ok k1] at k2
      have hv := h1 o
      unfold EDen.cell at hv
      split at hv
      · simp only [Den.subVal, hk, k2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, rowOf, exprsOf, List.headD_cons]
        exact Option.some.inj hv
      · cases hv
  have more : ∀ {ch : Choice} {s : Site} {o : Cells} {x : Cell}, s.above = false → x ∈ Den.subMore .scalar ((Rel.project [e] q).den w db ch s o) →
      x = some (some (.bool true)) ∨ x = none := by
    intro ch s o x hs hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨z, hz, rfl⟩ := Rel.project_reach hy
    exact (h0 o z (hq.reach (by simpa using hs) hz)).2
  have still : (Rel.project [e] q).dropsIn = false := hq.still.2
  refine Rel.checks_risks hs (fun hs => Rel.ownRow_risks hs hq fun o x hx => (h0 o x hx).1) fun {ch s} hs x hx => ?_
  obtain ⟨y, hy, rfl⟩ := Rel.project_reach hx
  have hs' : (s.at 0).above = false := by simpa using hs
  simp only [Rel.den, Den.apply] at hy
  have core := fun c => Den.append_reach (P := fun x : Cell => x = some (some (.bool true)) ∨ x = none) (c := c)
    (one := fun i c => Den.subVal .scalar ((Rel.project [e] q).den w db ((ch.kid 0).kid (i + 1 + 1)) (((s.at 0).at 1).at (i + 1)) c))
    (more := fun i c => Den.subMore .scalar ((Rel.project [e] q).den w db ((ch.kid 0).kid (i + 1 + 1)) (((s.at 0).at 1).at (i + 1)) c) ++
      subGone w .scalar (.project [e] q) ((ch.kid 0).kid (i + 1 + 1)) (((s.at 0).at 1).at (i + 1)) c)
    (part := (ch.kid 0).here.part) (place := (ch.kid 0).here.place) (d := ⟨[[]], true, [], [], []⟩)
    (fun i x => by
      unfold EDen.cell; split
      · exact .inl (congrArg some (one ‹_›))
      · exact .inr rfl)
    (fun i x a ha => by
      rcases List.mem_append.1 ha with ha | ha
      · exact more (by simpa using hs) ha
      · simp [subGone, hs, still] at ha) (.inr rfl)
  have fin : ∀ a : Cell, (a = some (some (.bool true)) ∨ a = none) → cellsOf (exprsOf w.env c [.col 0]) [a] = [some (some (.bool true))] ∨
      cellsOf (exprsOf w.env c [.col 0]) [a] = [none] := by
    rintro a (rfl | rfl)
    · exact .inl rfl
    · exact .inr rfl
  have core : ∀ y ∈ _, cellsOf (exprsOf w.env c [.col 0]) y = [some (some (.bool true))] ∨ cellsOf (exprsOf w.env c [.col 0]) y = [none] := fun y h => by
    obtain ⟨x, hx, a, ha, rfl⟩ := core y h
    obtain rfl : x = [] := by simpa [Den.reach, Row.full] using hx
    exact fin a ha
  rcases Den.mem_reach.1 hy with h | h | h
  · exact core _ (Den.mem_reach.2 (.inl h))
  · exact core _ (Den.mem_reach.2 (.inr (.inl h)))
  · rcases List.mem_append.1 h with h | h
    · exact core _ (Den.mem_reach.2 (.inr (.inr h)))
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
      exact fin a (more (by simpa using hs) ha)

/-! ## The statement that changes a variable -/

/-- `SET x = e`, where `e` reads the variables of `q` at one place only (`q` is `Rel.variable V`). -/
abbrev Rel.next (e : Expr) (q : Rel) : Rel := .project [.col 0] (.project [e] q)

/-- `SET x = e`, where `e` reads variables at two or more places (`SET s = s + i`, `SET i = i + i`); `q` puts them beside each other. -/
abbrev Rel.nextRow (e : Expr) (q : Rel) : Rel := .project [.col 0] (.ownRow e q)

/-- 題名: 変数を変える文は、変数の値と、一部の値がまだ無い行について式が失敗しなければ、失敗しない

変数:
* `hs` — 上に、行を落としうる条件や結合が無いこと。ノードの計画そのものについては `rfl`
* `hq` — 式が読む変数とその値。1 つなら `.one hV`
* `h` — 式が、`metCells` のどの行についても失敗しないこと -/
theorem Rel.next_risks {D : Decls} {e : Expr} {c : Cells} (hs : s.above = false) (hq : Rel.Reads db q vs)
    (h : ∀ x ∈ metCells vs, (e.eval w.env c x).errs = []) : (Rel.next e q).Risks D w db ch s c := by
  refine ⟨⟨hq.risks, fun x hx _ c' hc => ?_⟩, exprsSafe_static (by decide)⟩
  obtain rfl := List.mem_singleton.1 hx
  rw [h _ (hq.reach (by simpa using hs) hc)]; exact nofun

/-- 題名: 変数を変えた後の値は、変える前の値について式が求めた値である -/
theorem Rel.next_rows {e : Expr} (hq : Rel.Reads db q vs) (h : ((Rel.next e q).den w db ch s (Row.full [])).errs = []) :
    ((Rel.next e q).den w db ch s (Row.full [])).rows = [[(e.eval w.env (Row.full []) (Row.full vs)).val]] := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) h
  obtain ⟨h2, r2⟩ := Rel.project_rows (o := []) h1
  rw [r1, r2, hq.rows_of_ok (q.den_good w db _ _ [] h2)]
  rfl

/-- 題名: 変数を 2 か所以上で読む式で変数を変える文は、`metCells` のどの行についても式が失敗しなければ、失敗しない

変数:
* `hs` — 上に、行を落としうる条件や結合が無いこと。ノードの計画そのものについては `rfl`
* `hq` — 式が読む変数とその値。`SET s = s + i` なら `.next (.next .none hs) hi`、`SET i = i + i` なら `.next .none hi`
* `h` — 式が、`metCells` のどの行（値がすべてある行と、一部がまだ無い行）についても失敗しないこと。具体的な値なら `fun _ => by met_cells` -/
theorem Rel.nextRow_risks {D : Decls} {e : Expr} {c : Cells} (hs : s.above = false) (hq : Rel.Reads db q vs)
    (h : ∀ o, ∀ x ∈ metCells vs, (e.eval w.env o x).errs = []) : (Rel.nextRow e q).Risks D w db ch s c :=
  ⟨Rel.ownRow_risks (by simpa using hs) hq h, exprsSafe_static (by decide)⟩

/-- 題名: 変数を 2 か所以上で読む式で変数を変えた後の値は、変える前の値について式が求めた値である -/
theorem Rel.nextRow_rows {e : Expr} (hq : Rel.Reads db q vs) (h : ((Rel.nextRow e q).den w db ch s (Row.full [])).errs = []) :
    ((Rel.nextRow e q).den w db ch s (Row.full [])).rows = [[(e.eval w.env (Row.full []) (Row.full vs)).val]] := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) h
  rw [r1, Rel.ownRow_rows hq h1]
  rfl

end Flowtract.GoogleSql.Core
