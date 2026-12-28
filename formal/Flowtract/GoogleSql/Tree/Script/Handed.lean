import Flowtract.GoogleSql.Tree.Script.Replace
import Flowtract.GoogleSql.Tree.Script.Notes

/-!
# Flowtract.GoogleSql.Tree.Script.Handed — a default value taken over by LIKE, COPY or CLONE is not used in silence

The pages of LIKE, COPY and CLONE do not say that the new table takes over the default values of its source. The model takes it that it does (observed once for each of them, 2026-12-28). A statement
that writes such a default value would write NULL if it were not so, so the premise is printed for exactly the table and the columns.

* `inherited_lends`, `alter_lends`: the table made from the source, also after an ALTER, still knows which default values it took over.
* `commands_lent`, `item_lent`: a statement that uses one of them leaves `lentNote`; `Translate.step_lent` carries it to the premises of a delivered translation.
* `inherited_digits`: the only limits that change a value, a precision and a scale, are named when the table is made. A length and NOT NULL refuse values and change none (`Limit.rounded_same`), so a model
  that has them where BigQuery does not has more errors, and an established verification has excluded them.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

/-- 意味: 文 `r` が、テーブル `t` の既定の値を使う列の名前。INSERT が値を与えない列と、DEFAULT と書かれた列。 -/
def RawStmt.defaulted (t : Target) : RawStmt → List String
  | .insert _ _ cols _ _ rows _ => leftToDefault t cols rows
  | .update _ _ _ items _ => assignedDefault items
  | .merge _ _ _ _ clauses => clauses.flatMap fun (_, _, action, cols, row, items) => if action = "INSERT" then leftToDefault t cols row.toList else assignedDefault items
  | _ => []

/-- 意味: 文 `r` が行を書くテーブル。INSERT、UPDATE、MERGE のほかでは「なし」。 -/
def RawStmt.wrote : RawStmt → Option RawTarget
  | .insert t .. | .update t .. | .merge t .. => some t
  | _ => none

theorem relies_lent (s : Scope) (x : ScopeTable) (cols : List String) (h : x.lent cols ≠ []) : lentNote x.name ((x.handed.map (·.1)).getD "") (x.lent cols) ∈ (s.relies x cols).notes := by
  have e : (x.lent cols).isEmpty = false := by simpa using h
  simp [Scope.relies, e]

theorem mem_lent {x : ScopeTable} {cols : List String} {c : String} : c ∈ x.lent cols ↔
    ∃ source ws w v, x.handed = some (source, ws) ∧ c ∈ cols ∧ ((x.cols.map (·.1)).zip x.defaults).lookup c = some (.expr w v) ∧ w ∈ ws := by
  unfold ScopeTable.lent
  split
  · rename_i h; simp [h]
  · rename_i source ws h
    rw [List.mem_filter, h]
    constructor
    · rintro ⟨hc, h1⟩
      split at h1
      · rename_i w v hl; exact ⟨_, _, _, _, rfl, hc, hl, of_decide_eq_true h1⟩
      · cases h1
    · rintro ⟨_, _, w, v, e, hc, hl, hw⟩
      cases e
      exact ⟨hc, by rw [hl]; exact decide_eq_true hw⟩

/-- **The table made with LIKE, COPY or CLONE knows which default values it took over**: all that are expressions. -/
theorem inherited_lends {s : Scope} {what name source : String} {cols : List (String × Ty)} {os : List RawOption} {r : ScopeTable × Scope} (h : s.inherited what name source cols os = .ok r)
    {used : List String} {c : String} {w : Kept} {v : Expr} (hc : c ∈ used) (hl : ((r.1.cols.map (·.1)).zip r.1.defaults).lookup c = some (.expr w v)) :
    c ∈ r.1.lent used ∧ r.1.handed.map (·.1) = some source := by
  unfold Scope.inherited at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · rename_i t ht
    split at h
    · cases h
      have e : t.name = source := by simpa using List.find?_some ht
      have hw : w ∈ t.defaults.filterMap (fun | .expr w _ => some w | _ => none) := by
        obtain ⟨y, hy, he⟩ : ∃ y ∈ (t.cols.map (·.1)).zip t.defaults, y.2 = .expr w v := by
          obtain ⟨l1, l2, h1, -⟩ := List.lookup_eq_some_iff.1 hl
          exact ⟨_, h1 ▸ List.mem_append_right _ List.mem_cons_self, rfl⟩
        exact List.mem_filterMap.2 ⟨_, (List.of_mem_zip hy).2, by rw [he]⟩
      have hh : ∃ ws, t.hands = some (t.name, ws) ∧ w ∈ ws := by
        unfold ScopeTable.hands
        split
        · rename_i h0; exact absurd (h0 ▸ hw : w ∈ []) nofun
        · exact ⟨_, rfl, hw⟩
      obtain ⟨ws, h1, h2⟩ := hh
      exact ⟨mem_lent.2 ⟨_, ws, w, v, h1, hc, hl, h2⟩, by rw [← e]; show t.hands.map _ = _; rw [h1]; rfl⟩
    · cases h
  · split at h
    · cases h
    split at h
    · cases h
    · cases h
      exfalso
      obtain ⟨l1, l2, h1, -⟩ := List.lookup_eq_some_iff.1 hl
      have := (List.of_mem_zip (h1 ▸ List.mem_append_right l1 (List.mem_cons_self (l := l2)))).2
      simp at this

/-- An ALTER keeps what is known of the default values that were taken over. -/
theorem alter_lends {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} {r : List Command × Scope}
    (h : s.alterOf place name quiet actions = .ok r) {t : ScopeTable} (ht : s.table? name = some t) : (r.2.table? name).bind (·.handed) = t.handed := by
  unfold Scope.alterOf at h
  simp only [ht] at h
  obtain ⟨keys, -, h⟩ := bind_ok.1 h
  split at h
  · cases h
  obtain ⟨⟨cs, seen⟩, -, h⟩ := bind_ok.1 h
  dsimp only at h
  split at h
  · cases h
  injection h with h
  subst h
  have e : t.name = name := by simpa using List.find?_some ht
  subst e
  have key : ∀ {o : Option ScopeTable} {x : ScopeTable}, o = some x → x.handed = t.handed → o.bind (·.handed) = t.handed := fun h h' => h ▸ h'
  exact key (Scope.withTable_table? s _) rfl

/-- A statement that uses a default value that was taken over leaves the premise. -/
theorem commands_lent {s : Scope} {place : Option String} {joined : List (Col × String)} {r : RawStmt} {y : List Command × Scope} (h : r.commands s place joined = .ok y)
    {t : RawTarget} (ht : r.wrote = some t) : ∃ z x, s.targetOf t = .ok (z, x) ∧ (x.lent (r.defaulted z) ≠ [] → ∃ cs, (∀ c, c ∈ cs ↔ c ∈ x.lent (r.defaulted z)) ∧
      lentNote x.name ((x.handed.map (·.1)).getD "") cs ∈ y.2.notes) := by
  cases r <;> cases ht
  · rename_i mode cols src out rows _
    dsimp only [RawStmt.commands] at h
    obtain ⟨⟨z, x⟩, h1, h⟩ := bind_ok.1 h
    refine ⟨z, x, h1, fun hl => ⟨_, fun _ => Iff.rfl, ?_⟩⟩
    obtain ⟨-, h⟩ := refuse_passed h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok.1 h; cases h; exact relies_lent s x _ hl
    · obtain ⟨_, -, h⟩ := bind_ok.1 h; cases h; exact relies_lent s x _ hl
    · cases h
  · rename_i _ cond items source
    dsimp only [RawStmt.commands] at h
    obtain ⟨⟨z, x⟩, h1, h⟩ := bind_ok.1 h
    refine ⟨z, x, h1, fun hl => ⟨_, fun _ => Iff.rfl, ?_⟩⟩
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h <;> (cases h; exact relies_lent s x _ hl)
  · rename_i target source on clauses
    dsimp only [RawStmt.commands] at h
    obtain ⟨⟨z, x⟩, h1, h⟩ := bind_ok.1 h
    have same : ∀ c, c ∈ x.lent (RawStmt.defaulted z (.merge t target source on clauses)).eraseDups ↔ c ∈ x.lent (RawStmt.defaulted z (.merge t target source on clauses)) := fun c => by
      simp only [mem_lent, List.mem_eraseDups]
    simp only [RawStmt.defaulted] at same ⊢
    refine ⟨z, x, h1, fun hl => ⟨_, same, ?_⟩⟩
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    cases h
    refine relies_lent s x _ fun e => hl (List.eq_nil_iff_forall_not_mem.2 fun c hc => ?_)
    have := (same c).2 hc
    exact absurd (e ▸ this : c ∈ []) nofun

/-- The rows that a contract gives are written by an INSERT, and what it uses is named too. -/
theorem refilled_noted {s : Scope} {columns : List String} {r : RawStmt} {q : V (List Command × Scope)} {x : List Command × Scope} (h : s.refilled columns r q = .ok x) :
    ∃ y, q = .ok y ∧ x.2.notes = y.2.notes := by
  unfold Scope.refilled at h
  split at h
  · split at h
    · cases h
    · obtain ⟨y, h1, h⟩ := bind_ok.1 h
      refine ⟨y, h1, ?_⟩
      split at h
      · split at h
        · split at h <;> cases h
          rfl
        · cases h
      · cases h
  · cases h

/-- **No statement of a script uses a taken-over default value without the premise.**

題名: スクリプトの文が、LIKE、COPY、CLONE で引き継いだ既定の値を使うなら、引き継ぐことを外で確認する前提に、そのテーブルと、ちょうどその列の名前が挙がる

変数:
* `env`、`s` — ノードのすべての文に同じものと、文の前に見えるもの
* `it`、`m` — 文と、解析器の答え
* `r`、`vars` — 読み取った文と、ソースの行に値を足す変数
* `t` — 文が行を書くテーブル。例: `INSERT INTO w (id)` の `w`
* `y` — 文のすることと、次の文の前に見えるもの
* `z`、`x` — そのテーブルの列と、分かっていること
* `cs` — 前提に挙がる列 -/
theorem item_lent {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {y : List Command × Scope} {r : RawStmt} {vars : List (Col × String)}
    (h : it.read env s m = .ok y) (hk : (∃ ddl, it.kind = .statement ddl) ∨ ∃ columns, it.kind = .refill columns) (hraw : it.raw env s m = .ok (r, vars)) {t : RawTarget} (ht : r.wrote = some t) :
    ∃ z x, s.targetOf t = .ok (z, x) ∧ (x.lent (r.defaulted z) ≠ [] → ∃ cs, (∀ c, c ∈ cs ↔ c ∈ x.lent (r.defaulted z)) ∧ lentNote x.name ((x.handed.map (·.1)).getD "") cs ∈ y.2.notes) := by
  obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, hn, -, rfl⟩ := read_passed h
  have h1 := p.steps
  unfold Script.Item.steps at h1
  replace hn := fun n => @hn n
  rw [unzoned_noted] at hn
  rcases hk with ⟨ddl, hk⟩ | ⟨columns, hk⟩ <;> rw [hk] at h1 <;> dsimp only at h1
  · obtain ⟨⟨r', vars'⟩, e, h1⟩ := bind_ok.1 h1
    cases hraw.symm.trans e
    obtain ⟨⟨cs, s'⟩, h3, h1⟩ := bind_ok.1 h1
    obtain ⟨ks, h4, h1⟩ := bind_ok.1 h1
    obtain ⟨-, hz2⟩ := Prod.ext_iff.1 (Except.ok.inj h1)
    dsimp only at hz2
    have e1 : (r.coded env s.target).told it.guesses = r := by cases r <;> cases ht <;> rfl
    rw [e1] at h3
    obtain ⟨z', x, h5, h6⟩ := commands_lent h3 ht
    refine ⟨z', x, h5, fun hl => ?_⟩
    obtain ⟨cs', h7, h8⟩ := h6 hl
    exact ⟨cs', h7, hn _ (hz2 ▸ h8)⟩
  · obtain ⟨⟨r', vars'⟩, e, h1⟩ := bind_ok.1 h1
    cases hraw.symm.trans e
    obtain ⟨⟨cs, s'⟩, h3, h1⟩ := bind_ok.1 h1
    obtain ⟨-, hz2⟩ := Prod.ext_iff.1 (Except.ok.inj h1)
    dsimp only at hz2
    obtain ⟨y', h4, h7⟩ := refilled_noted h3
    obtain ⟨z', x, h5, h6⟩ := commands_lent h4 ht
    refine ⟨z', x, h5, fun hl => ?_⟩
    obtain ⟨cs', h8, h9⟩ := h6 hl
    exact ⟨cs', h8, hn _ (by rw [← hz2, h7]; exact h9)⟩

/-- A length and NOT NULL change no value that is written. -/
theorem Limit.rounded_same {l : Limit} (hd : l.digits = none) (hi : l.inside = none) (t : Ty) (e : Expr) : l.rounded t e = e := by simp [Limit.rounded, hd, hi]

/-- The columns whose limit can round a value are named when the table is made. -/
theorem inherited_digits {s : Scope} {what name source : String} {cols : List (String × Ty)} {os : List RawOption} {r : ScopeTable × Scope} (h : s.inherited what name source cols os = .ok r)
    {c : String × Limit} (hc : c ∈ (r.1.cols.map (·.1)).zip r.1.limits) (hr : c.2.rounds = true) :
    ∃ n ∈ r.2.notes, digitsNotes name source ((r.1.cols.map (·.1)).zip r.1.limits) = [n] := by
  have one : ∃ n, digitsNotes name source ((r.1.cols.map (·.1)).zip r.1.limits) = [n] := by
    unfold digitsNotes
    dsimp only
    rw [ite_eq_right]
    · exact ⟨_, rfl⟩
    · have : c.1 ∈ ((((r.1.cols.map (·.1)).zip r.1.limits).filter (·.2.rounds)).map (·.1)) := List.mem_map_of_mem (List.mem_filter.2 ⟨hc, hr⟩)
      intro e
      rw [List.isEmpty_iff.1 e] at this
      cases this
  obtain ⟨n, hn⟩ := one
  refine ⟨n, ?_, hn⟩
  unfold Scope.inherited at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · split at h
    · cases h
      have hn' : n ∈ digitsNotes name source _ := hn ▸ List.mem_singleton.2 rfl
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hn'))
    · cases h
  · split at h
    · cases h
    split at h
    · cases h
    · cases h
      have := (List.of_mem_zip hc).2
      simp only [List.mem_map] at this
      obtain ⟨_, -, e⟩ := this
      rw [← e] at hr
      cases hr

end Flowtract.GoogleSql.Tree
