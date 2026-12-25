import Flowtract.GoogleSql.Core.Merge.Asserts

/-!
# Flowtract.GoogleSql.Core.Merge.Loop — variables that a script reads, changes and loops on

A loop of a script (`WHILE`, `LOOP`, `REPEAT`, `FOR`) is delivered statement by statement: every turn has its statements, and before a turn, and after the
last one, stands a statement that fails unless the condition is what the unrolling took it to be. A variable is a table with one row and one column, and `SET`
writes the next such table. The lemmas say of each of these statements what a proof needs, so that a turn takes a few lines:

* `Rel.checked` — the statement that checks a condition on the variable. `Rel.checked_risks`: it does not fail where the condition is TRUE for the value.
* `Rel.next` — `SET V = e`, where `e` reads `V`. `Rel.next_risks`, `Rel.next_rows`: the new value.
* `Rel.beside_variable` — the rows of a statement that reads the variable: each input row with the value beside it.
* `Rel.variable_one` — the subquery that reads a variable has one row.

A query is evaluated on rows that "do not exist yet", so an expression over the variable is also met without a value: the cell `none`.
-/

namespace Flowtract.GoogleSql.Core

variable {w : World} {db : Database} {V : String} {v : Value}

/-- The value of the variable `V`, as a query without a table reads it. -/
abbrev Rel.variable (V : String) : Rel := .apply .scalar 0 (.scan V) (.values [] [[]])

/-- 題名: 変数を読むサブクエリの行は、1 つだけである -/
theorem Rel.variable_one (hV : db V = some [[v]]) {ch : Choice} {s : Site} {c : Cells} : ((Rel.scan V).den w db ch s c).rows.length ≤ 1 := by
  rw [(Rel.scan_rows hV).length_eq]; exact Nat.le_refl 1

/-- 題名: 変数を読む式が評価されるのは、変数の値についてか、まだ値の無い行についてだけである -/
theorem Rel.variable_alone_reach {ch : Choice} {s : Site} {out c : Cells} {v : Value} (hV : db V = some [[v]]) (hs : s.above = false)
    (hc : c ∈ ((Rel.variable V).den w db ch s out).reach) : c = [none] ∨ c = [some v] := by
  have value : ∀ ch s o, ∀ x ∈ Den.subMore .scalar ((Rel.scan V).den w db ch s o), x = some v := fun ch s o x hx => by
    have e := List.perm_singleton.1 (Rel.scan_rows (w := w) (ch := ch) (s := s) (out := o) hV)
    simp only [Rel.den, hV] at e
    simpa [Den.subMore, Den.reach, Rel.den, hV, e, Row.full] using hx
  have main : ∀ c ∈ (Den.append (fun i c => Den.subVal .scalar ((Rel.scan V).den w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c))
      (fun i c => Den.subMore .scalar ((Rel.scan V).den w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c) ++
        subGone w .scalar (.scan V) (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c) ch.here.part ch.here.place ⟨[[]], true, [], [], []⟩).reach,
      c = [none] ∨ c = [some v] := fun c hc => by
    refine Den.append_single (v := v) (fun i c ho => ?_) (fun i c x hx => ?_) hc
    · have e := List.perm_singleton.1 (Rel.scan_rows (w := w) (ch := ch.kid (i + 1 + 1)) (s := (s.at 1).at (i + 1)) (out := c) hV)
      have ok : ((Rel.scan V).den w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c).ok = true := by simp [Rel.den, hV]
      simp only [Den.subVal, ok, e]
      rfl
    · rcases List.mem_append.1 hx with h | h
      · exact value _ _ _ x h
      · simp [subGone, hs, Site.at, Rel.drops, Rel.dropsIn] at h
  rcases Den.mem_reach.1 hc with h | h | h
  · exact main c (Den.mem_reach.2 (.inl h))
  · exact main c (Den.mem_reach.2 (.inr (.inl h)))
  · rcases List.mem_append.1 (show c ∈ _ ++ _ from h) with h | h
    · exact main c (Den.mem_reach.2 (.inr (.inr h)))
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      rw [value _ _ _ x hx]; exact .inr rfl

/-- The statement that checks the condition `e` on the variable `V`: a scalar subquery with two rows unless `e` is TRUE. -/
abbrev Rel.checked (e : Expr) (V : String) : Rel :=
  .project [.col 2] (.project [.col 0, .col 1, .col 2] (.apply .scalar 2 .twoRows
    (.project [.col 0, .ite (.col 0) (.lit .bool (some (.bool false))) (.lit .bool (some (.bool true)))] (.project [e] (.variable V)))))

/-- 題名: ループの条件を確かめる文は、変数の値について条件が TRUE なら失敗しない

変数:
* `h1` — 変数の値について、条件が TRUE であること。具体的な値なら `rfl`
* `h0` — 値の無い行について、条件が TRUE か、値を持たないこと。`.inl rfl` か `.inr rfl` -/
theorem Rel.checked_risks {D : Decls} {e : Expr} {ch : Choice} {s : Site} {c : Cells} (hs : s.above = false) (hV : db V = some [[v]]) (st : e.static = true)
    (h1 : (e.eval w.env c [some v]).cell = some (some (.bool true)))
    (h0 : (e.eval w.env c [none]).cell = some (some (.bool true)) ∨ (e.eval w.env c [none]).cell = none) : (Rel.checked e V).Risks D w db ch s c := by
  refine ⟨⟨⟨⟨⟨⟨trivial, trivial, fun _ _ _ _ => Rel.variable_one hV, fun _ _ _ => ⟨trivial, fun _ _ _ => Rel.variable_one hV⟩⟩, exprsSafe_static (by simp [st])⟩, exprsSafe_static (by decide)⟩,
    Rel.quiet_risks _ (by decide) _ _ _, fun _ _ hw => absurd hw (by decide), fun i c hc => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun _ _ _ => ?_⟩⟩,
    exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩
  obtain ⟨c₁, h1', rfl⟩ := Rel.project_reach hc
  obtain ⟨c₂, h2, rfl⟩ := Rel.project_reach h1'
  have h2 := Rel.variable_alone_reach hV (by simpa [Site.at] using hs) h2
  have cell : (e.eval w.env c c₂).cell = some (some (.bool true)) ∨ (e.eval w.env c c₂).cell = none := by
    rcases h2 with rfl | rfl
    · exact h0
    · exact .inl h1
  have e : ∀ ch s, ((Rel.twoRows).den w db ch s (cellsOf (exprsOf w.env c [.col 0, .ite (.col 0) (.lit .bool (some (.bool false)))
      (.lit .bool (some (.bool true)))]) (cellsOf (exprsOf w.env c [e]) c₂))).rows = [] := by
    intro ch s
    simp only [Rel.den, Den.filter]
    refine List.filter_eq_nil_iff.2 fun r _ => ?_
    simp only [cellsOf, exprsOf, List.map_cons, List.map_nil]
    rcases cell with h | h <;> rw [h] <;> exact Bool.false_ne_true
  exact Nat.le_trans (Nat.le_of_eq (congrArg List.length (e _ _))) (Nat.zero_le _)

/-- `SET V = e`, where `e` reads `V`. -/
abbrev Rel.next (e : Expr) (V : String) : Rel := .project [.col 0] (.project [e] (.variable V))

/-- 題名: 変数を変える文は、変数の値と、値の無い行について式が失敗しなければ、失敗しない -/
theorem Rel.next_risks {D : Decls} {e : Expr} {ch : Choice} {s : Site} {c : Cells} (hs : s.above = false) (hV : db V = some [[v]])
    (h1 : (e.eval w.env c [some v]).errs = []) (h0 : (e.eval w.env c [none]).errs = []) : (Rel.next e V).Risks D w db ch s c := by
  refine ⟨⟨⟨trivial, trivial, fun _ _ _ _ => variable_one hV, fun _ _ _ => ⟨trivial, fun _ _ _ => variable_one hV⟩⟩, fun x hx _ c' hc => ?_⟩, exprsSafe_static (by decide)⟩
  obtain rfl := List.mem_singleton.1 hx
  rcases variable_alone_reach hV (by simpa [Site.at] using hs) hc with rfl | rfl
  · rw [h0]; exact nofun
  · rw [h1]; exact nofun

/-- 題名: 変数を読む文では、入力のどの行にも、変数の値が 1 つ付く -/
theorem Rel.beside_variable {n : Nat} {q : Rel} {ch : Choice} {s : Site} (hV : db V = some [[v]])
    (h : ((Rel.apply .scalar n (.scan V) q).den w db ch s (Row.full [])).errs = []) :
    (q.den w db (ch.kid 0) (s.at 0) (Row.full [])).errs = [] ∧
    ((Rel.apply .scalar n (.scan V) q).den w db ch s (Row.full [])).rows = (q.den w db (ch.kid 0) (s.at 0) (Row.full [])).rows.map (· ++ [v]) := by
  obtain ⟨h0, h1, h2⟩ := Rel.apply_rows (o := []) h
  refine ⟨h0, ?_⟩
  rw [h2]
  conv => rhs; rw [← List.zipIdx_map_fst 0 (q.den w db (ch.kid 0) (s.at 0) (Row.full [])).rows, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  have hx := h1 x hx
  have e := List.perm_singleton.1 (Rel.scan_rows (w := w) (ch := ch.kid (x.2 + 1 + 1)) (s := (s.at 1).at (x.2 + 1)) (out := x.1.full) hV)
  have ok : ((Rel.scan V).den w db (ch.kid (x.2 + 1 + 1)) ((s.at 1).at (x.2 + 1)) x.1.full).ok = true := by simp [Rel.den, hV]
  simp only [Den.subVal, ok, e]
  rfl

/-- 題名: 変数を変えた後の値は、変える前の値について式が求めた値である -/
theorem Rel.next_rows {e : Expr} {ch : Choice} {s : Site} (hV : db V = some [[v]])
    (h : ((Rel.next e V).den w db ch s (Row.full [])).errs = []) :
    ((Rel.next e V).den w db ch s (Row.full [])).rows = [[(e.eval w.env (Row.full []) [some v]).val]] := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) h
  obtain ⟨h2, r2⟩ := Rel.project_rows (o := []) h1
  obtain ⟨-, r3⟩ := Rel.beside_variable hV h2
  rw [r1, r2, r3]
  rfl

end Flowtract.GoogleSql.Core
