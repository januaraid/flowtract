import Flowtract.GoogleSql.Tree.Script.Read

/-!
# Flowtract.GoogleSql.Tree.Script.Notes — what a script has to confirm outside is never dropped

Reading a statement adds to the notes of the scope (`Scope.notes`) and takes none away: `item_noted`. So a note is still there after the last statement,
whichever statement it came from; `Translate.Noted` carries it on to the premises of a delivered translation.

A statement that gives no command is not silent: it defines a function, or a note names it (`item_silent`).
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

/-- 意味: `x` が読めたなら、その後に見えるものの並び `p` に、`l` がすべて残っていること。`p` は、記録（`Scope.notes`）か、読み飛ばした文の対象の種類（`Scope.kinds`）。 -/
def LeavesAll {α γ : Type} (p : Scope → List γ) (l : List γ) (x : V (α × Scope)) : Prop := ∀ r, x = .ok r → l ⊆ p r.2

/-- 意味: `x` が読めたなら、その後に見えるものにも、記録 `l` がすべて残っていること。 -/
abbrev Retains {α : Type} (l : List String) (x : V (α × Scope)) : Prop := LeavesAll Scope.notes l x

variable {α β γ : Type} {p : Scope → List γ} {l : List γ}

theorem retains_ok {a : α} {s : Scope} (h : l ⊆ p s) : LeavesAll p l (.ok (a, s) : V (α × Scope)) := fun _ e => by cases e; exact h

theorem retains_refuse {r : ReadRefusal} : LeavesAll p l (refuse r : V (α × Scope)) := nofun

theorem retains_notCovered {a b c : String} : LeavesAll p l (notCovered a b c : V (α × Scope)) := nofun

theorem retains_bind {x : V β} {f : β → V (α × Scope)} (h : ∀ b, x = .ok b → LeavesAll p l (f b)) : LeavesAll p l (x >>= f) := fun r e =>
  let ⟨b, h1, h2⟩ := bind_ok.1 e
  h b h1 r h2

theorem retains_refused {r : ReadRefusal} {f : β → V (α × Scope)} : LeavesAll p l (refuse r >>= f) := nofun

theorem retains_uncovered {a b c : String} {f : β → V (α × Scope)} : LeavesAll p l (notCovered a b c >>= f) := nofun

theorem retains_ite {c : Prop} [Decidable c] {x y : V (α × Scope)} (hx : LeavesAll p l x) (hy : LeavesAll p l y) : LeavesAll p l (if c then x else y) := by
  split <;> assumption

theorem relies_noted (s : Scope) (x : ScopeTable) (cols : List String) : s.notes ⊆ (s.relies x cols).notes := by
  unfold Scope.relies
  split
  · exact fun _ h => h
  · exact List.subset_append_left _ _

theorem relies_kinds (s : Scope) (x : ScopeTable) (cols : List String) : s.kinds ⊆ (s.relies x cols).kinds := by
  unfold Scope.relies
  split <;> exact fun _ h => h

/-- Reads through the steps of a `do` block up to the scopes it gives. -/
macro "retains" : tactic => `(tactic| repeat' first
  | with_reducible exact retains_notCovered
  | with_reducible exact retains_refuse
  | with_reducible exact retains_uncovered
  | with_reducible exact retains_refused
  | with_reducible exact retains_ok (relies_noted _ _ _)
  | with_reducible exact retains_ok (relies_kinds _ _ _)
  | with_reducible refine retains_ok ?_
  | exact fun _ h => h
  | exact List.subset_append_left _ _
  | with_reducible refine retains_ite ?_ ?_
  | with_reducible refine retains_bind fun _ _ => ?_
  | split)

/-- For a step that gives a scope itself. -/
theorem retains_next {x : V (β × Scope)} {f : β × Scope → V (α × Scope)} (h : LeavesAll p l x) (hf : ∀ b, l ⊆ p b.2 → LeavesAll p l (f b)) : LeavesAll p l (x >>= f) :=
  retains_bind fun b e => hf b (h b e)

theorem LeavesAll.mono {l' : List γ} {x : V (α × Scope)} (h : l ⊆ l') (hx : LeavesAll p l' x) : LeavesAll p l x := fun r e _ ht => hx r e (h ht)

theorem retains_withReasons {rs : List ReadRefusal} {x : V (α × Scope)} (h : LeavesAll p l x) : LeavesAll p l (withReasons rs x) := fun r e => h r (withReasons_ok.1 e).2

theorem fades_noted (s : Scope) (n : String) (os : List RawOption) : (s.fades n os).notes = s.notes := by
  unfold Scope.fades; split <;> rfl

theorem unzoned_noted (s : Scope) : s.unzoned.notes = s.notes := by unfold Scope.unzoned; split <;> rfl

theorem inherited_noted {s : Scope} {what name source : String} {cols : List (String × Ty)} {os : List RawOption} :
    Retains s.notes (s.inherited what name source cols os) := by
  unfold Scope.inherited
  dsimp only
  split
  · exact retains_notCovered
  · split
    · split
      · refine retains_ok fun t h => ?_
        simp only [List.mem_append]
        exact .inl (.inl (.inl (.inl (relies_noted s _ _ h))))
      · exact retains_refuse
    · split
      · exact retains_notCovered
      · split
        · exact retains_notCovered
        · exact retains_ok (List.Subset.refl _)

theorem passOver_retains {s : Scope} {what name : String} {notes : List String} {kind : String} {quiet : Bool} :
    Retains s.notes (s.passOver what name notes kind quiet) := fun r h => by
  rw [(passOver_noted (s' := r.2) (cs := r.1) h).2]
  exact List.subset_append_left _ _

theorem setOptions_notes {s s' : Scope} {place : Option String} {view : Bool} {name : String} {actions : List RawAction} {quiet : Bool} {cs : List Command}
    (h : s.setOptions place view name actions quiet = .ok (cs, s')) :
    s'.notes = s.notes ++ optionNotes (quiet && !view && s.lacks name) place (if view then "ALTER VIEW" else "ALTER TABLE") name actions := by
  unfold Scope.setOptions at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, h⟩ := bind_ok.1 (withReasons_ok.1 h).2
    rw [(passOver_noted h).2, fades_noted]; rfl

theorem setOptions_noted {s : Scope} {place : Option String} {view : Bool} {name : String} {actions : List RawAction} {quiet : Bool} :
    Retains s.notes (s.setOptions place view name actions quiet) := fun r h => by
  rw [setOptions_notes (s' := r.2) (cs := r.1) h]
  exact List.subset_append_left _ _

theorem alterOf_noted {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} : Retains s.notes (s.alterOf place name quiet actions) := by
  unfold Scope.alterOf
  split
  · split
    · exact retains_ok (List.subset_append_left _ _)
    · exact retains_notCovered
  · dsimp only
    retains

theorem functionOf_noted {s : Scope} {f : RawFunction} : Retains s.notes (s.functionOf f) := by
  unfold Scope.functionOf
  dsimp only
  retains
  all_goals first
    | exact retains_ok (List.subset_append_left _ _)
    | exact retains_ok fun _ h => h

/-- The scope of a CREATE TABLE before its columns are looked at. -/
theorem began_noted (s : Scope) (n : String) (os : List RawOption) : s.notes ⊆ (s.began n os).notes := by
  unfold Scope.began
  dsimp only
  split
  · rw [fades_noted]; exact List.subset_append_left _ _
  · rw [fades_noted]; exact fun _ h => h

theorem createOf_noted {s : Scope} {c : RawTable} : Retains s.notes (s.createOf c) := by
  unfold Scope.createOf
  dsimp only
  repeat' first
    | with_reducible exact retains_notCovered
    | with_reducible exact retains_refuse
    | with_reducible exact retains_uncovered
    | with_reducible exact retains_refused
    | with_reducible exact LeavesAll.mono (began_noted s _ _) inherited_noted
    | with_reducible refine retains_ok ?_
    | assumption
    | exact fun _ h => began_noted s _ _ h
    | exact fun _ h => List.mem_append_left _ (began_noted s _ _ h)
    | with_reducible refine retains_ite ?_ ?_
    | with_reducible refine retains_next ?_ fun _ _ => ?_
    | with_reducible refine retains_bind fun _ _ => ?_
    | split

theorem commands_noted {s : Scope} {place : Option String} {joined : List (Col × String)} {r : RawStmt} : Retains s.notes (r.commands s place joined) := by
  unfold RawStmt.commands
  split
  case h_7 =>
    intro r h
    split at h
    · exact fun t ht => passOver_retains _ h ht
    split at h
    · obtain ⟨-, -, _, e, -⟩ := Scope.beginOf_ok h; rw [e]; exact fun t ht => List.mem_append_left _ ht
    obtain ⟨b, h1, rfl⟩ := map_ok.1 h
    exact fun t ht => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (createOf_noted b h1 ht))))
  case h_8 => exact functionOf_noted
  case h_11 => exact retains_notCovered
  case h_12 =>
    dsimp only
    retains
    all_goals exact passOver_retains
  case h_13 =>
    split
    · exact setOptions_noted
    · split
      · exact retains_notCovered
      · split
        · exact retains_notCovered
        · intro r h
          obtain ⟨b, h1, rfl⟩ := map_ok.1 h
          exact fun t ht => List.mem_append_left _ (alterOf_noted b h1 ht)
  case h_14 => exact setOptions_noted
  case h_15 =>
    split
    · exact retains_notCovered
    · exact passOver_retains
  case h_16 => unstored
  case h_17 => unstored
  case h_18 => unstored
  case h_9 =>
    dsimp only
    split
    · unstored
    · retains
  case h_3 =>
    refine retains_bind fun _ _ => retains_bind fun _ _ => ?_
    dsimp only
    retains
  all_goals retains

/-! ## A statement without a command is named -/

/-- 意味: `x` が読めたなら、実行する文が 1 つはあること。 -/
def Acts {β α : Type} (x : V (List β × α)) : Prop := ∀ r, x = .ok r → r.1 ≠ []

theorem acts_ok {β α : Type} {cs : List β} {a : α} (h : cs ≠ []) : Acts (.ok (cs, a)) := fun _ e => by cases e; exact h

theorem acts_last {β α : Type} {cs : List β} {c : β} {a : α} : Acts (.ok (cs ++ [c], a)) :=
  acts_ok (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))

theorem acts_bind {β α γ : Type} {x : V γ} {f : γ → V (List β × α)} (h : ∀ b, Acts (f b)) : Acts (x >>= f) := fun r e =>
  let ⟨b, _, h2⟩ := bind_ok.1 e
  h b r h2

theorem acts_ite {β α : Type} {c : Prop} [Decidable c] {x y : V (List β × α)} (hx : Acts x) (hy : Acts y) : Acts (if c then x else y) := by
  split <;> assumption

theorem acts_refuse {β α : Type} {r : ReadRefusal} : Acts (refuse r : V (List β × α)) := nofun

theorem acts_notCovered {β α : Type} {a b c : String} : Acts (notCovered a b c : V (List β × α)) := nofun

theorem acts_refused {β α γ : Type} {r : ReadRefusal} {f : γ → V (List β × α)} : Acts (refuse r >>= f) := nofun

theorem acts_uncovered {β α γ : Type} {a b c : String} {f : γ → V (List β × α)} : Acts (notCovered a b c >>= f) := nofun

theorem changed_acts {t : Target} {d : Dml} {s : Scope} : Acts (.ok (t.changed d, s)) := acts_last

macro "acts" : tactic => `(tactic| repeat' first
  | with_reducible exact acts_notCovered
  | with_reducible exact acts_refuse
  | with_reducible exact acts_uncovered
  | with_reducible exact acts_refused
  | with_reducible exact acts_last
  | with_reducible exact changed_acts
  | with_reducible exact acts_ok (List.cons_ne_nil _ _)
  | with_reducible exact acts_ok (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
  | with_reducible refine acts_ite ?_ ?_
  | with_reducible refine acts_bind fun _ => ?_
  | split)

theorem createOf_acts {s : Scope} {c : RawTable} : Acts (s.createOf c) := by
  unfold Scope.createOf
  dsimp only
  acts

theorem alterOf_silent {s s' : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction}
    (h : s.alterOf place name quiet actions = .ok ([], s')) : s.idleNote place name actions ∈ s'.notes := by
  unfold Scope.alterOf at h
  split at h
  · split at h
    · cases h; exact List.mem_append_right _ (List.mem_cons_self ..)
    · cases h
  · obtain ⟨_, -, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨_, -, h⟩ := bind_ok.1 h
      split at h
      · cases h
      · split at h
        · cases h; exact List.mem_append_right _ (List.mem_cons_self ..)
        · cases h

/-- **What is passed over is said**, statement by statement: the note is made from what this statement says.

題名: 読めた文についての前提（その文か、その一部を読み飛ばすことについてのもの）は、すべて記録に加わっている

変数:
* `s` — 文の前に見えるもの
* `place` — 文の場所。前提の文が何かを省くときに書く
* `joined` — ソースの行に値を足す変数のテーブル
* `st` — 読んだ文。例: `GRANT …`
* `cs` — 文がすること
* `s'` — 文の後に見えるもの -/
theorem commands_passed {s s' : Scope} {place : Option String} {joined : List (Col × String)} {st : RawStmt} {cs : List Command} (h : st.commands s place joined = .ok (cs, s')) :
    ∀ t ∈ st.passedNotes s place, t ∈ s'.notes := by
  intro t ht
  unfold RawStmt.commands at h
  split at h
  case h_7 =>
    unfold RawStmt.passedNotes at ht
    split at h
    · rename_i hi
      dsimp only at ht
      rw [ite_eq_left hi] at ht
      exact (passOver_noted h).2 ▸ List.mem_append_right _ ht
    rename_i hi
    dsimp only at ht
    rw [ite_eq_right hi] at ht
    split at h
    · rename_i ho
      rw [ite_eq_left ho] at ht
      obtain ⟨-, -, _, e, -⟩ := Scope.beginOf_ok h
      simp only at e; rw [e]; exact List.mem_append_right _ ht
    rename_i ho
    rw [ite_eq_right ho] at ht
    obtain ⟨b, -, h2⟩ := map_ok.1 h
    cases h2
    exact List.mem_append_left _ (List.mem_append_right _ ht)
  case h_12 =>
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · exact (passOver_noted h).2 ▸ List.mem_append_right _ ht
  case h_13 view path actions quiet =>
    split at h
    · rename_i ha
      simp only [RawStmt.passedNotes, ha, Bool.true_or, ite_true] at ht
      rw [setOptions_notes h]
      exact List.mem_append_right _ ht
    · split at h
      · cases h
      · split at h
        · cases h
        · obtain ⟨b, -, h2⟩ := map_ok.1 h
          cases h2
          exact List.mem_append_right _ ht
  case h_14 => rw [setOptions_notes h]; exact List.mem_append_right _ ht
  case h_15 =>
    split at h
    · cases h
    · exact (passOver_noted h).2 ▸ List.mem_append_right _ ht
  case h_9 =>
    simp only [RawStmt.passedNotes] at ht
    split at ht
    · rename_i hc
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hc
      dsimp only at h
      rw [hk] at h
      have ⟨e, _⟩ := dropObject_ok h
      cases e
      exact List.mem_append_right _ (by simp only [RawStmt.passedNotes, hc, ite_true]; exact ht)
    · cases ht
  case h_16 => cases filesOf_ok h; exact List.mem_append_right _ ht
  case h_17 => cases modelOf_ok h; exact List.mem_append_right _ ht
  case h_18 => cases asideOf_ok h; exact List.mem_append_right _ ht
  all_goals cases ht

theorem optionNotes_some {gone : Bool} {place : Option String} {kind name : String} {actions : List RawAction} : optionNotes gone place kind name actions ≠ [] := by
  unfold optionNotes
  dsimp only
  intro h
  split at h
  · cases h
  simp only [List.append_eq_nil_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h
  split at h1
  · rename_i hc
    split at h2
    · rename_i hf
      split at h3
      · rename_i hg; simp [hf, hg] at hc
      · cases h3
    · cases h2
  · cases h1

/-- **A statement that gives no command defines a function, or notes name it.**

題名: 読めたのに実行する文を何も残さない文は、関数の定義か、その文が言うことと対象を挙げる前提が、少なくとも 1 つあり、すべて記録に加わっている文である

変数:
* `s` — 文の前に見えるもの
* `joined` — ソースの行に値を足す変数のテーブル
* `st` — 読んだ文。例: `GRANT …`
* `s'` — 文の後に見えるもの -/
theorem commands_silent {s s' : Scope} {place : Option String} {joined : List (Col × String)} {st : RawStmt} (h : st.commands s place joined = .ok ([], s')) :
    (∃ f, st = .function f) ∨ (st.silentNotes s place ≠ [] ∧ ∀ t ∈ st.silentNotes s place, t ∈ s'.notes) := by
  have no {x : V (List Command × Scope)} (a : Acts x) (e : x = .ok ([], s')) : False := a _ e rfl
  have hp := commands_passed h
  unfold RawStmt.commands at h
  split at h
  case h_7 c =>
    split at h
    · rename_i hi
      exact .inr ⟨by simp only [RawStmt.silentNotes, RawStmt.passedNotes, hi, ite_true]; exact List.cons_ne_nil _ _, by simpa [RawStmt.silentNotes] using hp⟩
    rename_i hi
    split at h
    · rename_i ho
      exact .inr ⟨by simp only [RawStmt.silentNotes, RawStmt.passedNotes, hi, ho, ite_true, Bool.false_eq_true, ite_false]; exact List.cons_ne_nil _ _, by simpa [RawStmt.silentNotes] using hp⟩
    obtain ⟨b, h1, h2⟩ := map_ok.1 h
    exact absurd (congrArg Prod.fst h2) (createOf_acts b h1)
  case h_8 => exact .inl ⟨_, rfl⟩
  case h_11 => cases h
  case h_12 => exact .inr ⟨List.cons_ne_nil _ _, hp⟩
  case h_13 view path actions quiet =>
    refine .inr ?_
    split at h
    · rename_i ha
      simp only [RawStmt.silentNotes, ha, ite_true, List.nil_append]
      exact ⟨by simp only [RawStmt.passedNotes, ha, Bool.true_or, ite_true]; exact optionNotes_some, hp⟩
    · rename_i ha
      split at h
      · cases h
      · split at h
        · cases h
        obtain ⟨⟨b1, b2⟩, h1, h2⟩ := map_ok.1 h
        cases h2
        simp only [RawStmt.silentNotes, ha]
        refine ⟨List.cons_ne_nil _ _, fun t ht => ?_⟩
        rcases List.mem_cons.1 ht with rfl | ht
        · exact List.mem_append_left _ (alterOf_silent h1)
        · exact hp t ht
  case h_14 => exact .inr ⟨optionNotes_some, hp⟩
  case h_15 =>
    split at h
    · cases h
    · exact .inr ⟨List.cons_ne_nil _ _, hp⟩
  case h_9 =>
    dsimp only at h
    split at h
    · rename_i hc
      exact .inr ⟨by simp only [RawStmt.silentNotes, RawStmt.passedNotes, hc, Option.isSome_some, ite_true, List.nil_append]; exact List.cons_ne_nil _ _, hp⟩
    · exact (no (by acts) h).elim
  case h_16 => exact .inr ⟨List.cons_ne_nil _ _, hp⟩
  case h_17 => exact .inr ⟨List.cons_ne_nil _ _, hp⟩
  case h_18 => exact .inr ⟨List.cons_ne_nil _ _, hp⟩
  all_goals
    refine (no ?_ h).elim
    try dsimp only
    acts

theorem await_ok {s s' : Scope} {k n : Nat} {q : Stmt} (h : s.await k n q = .ok s') :
    ∃ rs r, q.rounds = some rs ∧ rs.length = n ∧ (rs[k]? = r ∧ (n ≠ 0 → r.isSome = true)) ∧ s' = { s with awaited := r, notes := s.notes ++ if n = 0 then [unturnedNote] else [] } := by
  unfold Scope.await at h
  split at h
  · cases h
  · rename_i rs h1
    split at h
    · cases h
    · rename_i h2
      split at h
      · cases h
      · rename_i h3
        cases h
        refine ⟨rs, _, h1, by simpa using h2, ⟨rfl, fun hn => ?_⟩, rfl⟩
        cases h4 : rs[k]? with
        | none => exact absurd ⟨hn, h4⟩ h3
        | some _ => rfl

/-- 意味: `s'` が、`s` から、注意が増えうることと、変数、タイムゾーン、列の既定の値、手続き、待っている行の変わりうることのほかは、変わっていないこと。 -/
structure Scope.Beside (s s' : Scope) : Prop where
  notes : s.notes ⊆ s'.notes
  kinds : s'.kinds = s.kinds
  copied : s'.copied = s.copied
  replaced : s'.replaced = s.replaced
  told : s'.told = s.told
  objects : s'.objects = s.objects
  target : s'.target = s.target
  ended : s'.ended = s.ended

theorem unzoned_beside (s : Scope) : s.Beside s.unzoned ∧ s.unzoned.within = s.within := by
  unfold Scope.unzoned; split <;> exact ⟨⟨fun _ h => h, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem inZone_beside (s : Scope) (z : ZoneSet) : s.Beside (s.inZone z) ∧ (s.inZone z).within = s.within := by
  obtain ⟨⟨h1, h2, h3, h4, h6, h7, h8, h9⟩, h5⟩ := unzoned_beside { s with zone := some z, tables := s.tables.map fun t => { t with defaults := t.defaults.map Default.beforeZone } }
  exact ⟨⟨h1, h2, h3, h4, h6, h7, h8, h9⟩, h5⟩

theorem setOf_beside {s : Scope} {declared : Bool} {names : List String} {q : Stmt} {x : List Original × Scope} (h : s.setOf declared names q = .ok x) :
    s.Beside x.2 ∧ x.2.within = s.within := by
  unfold Scope.setOf at h
  dsimp only at h
  obtain ⟨_, h⟩ := refuse_passed h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  split at h
  · cases h
  obtain ⟨_, h⟩ := refuse_passed h
  split at h
  · cases h
  cases h
  dsimp only
  split <;> exact ⟨⟨fun _ h => h, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- **Whatever kind of item is read, it leaves what `RawStmt.commands` leaves, or nothing that a later check of a table looks at has changed.** What is proved of `RawStmt.commands` is
carried over to every statement of a script by this one theorem, so that a new kind of item is one more case here and nowhere else.

意味: 文がすること（`Script.Item.steps`）を読んだ後に見えるものは、行かテーブルを変える文を読んだ後のものか、`Scope.Beside` のとおり、前とほとんど変わらないものである。 -/
theorem steps_from {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {read : Msg → V (RawStmt × List (Col × String))} {x : List Original × Scope} (h : it.steps env s m read = .ok x) :
    (∃ (r : RawStmt) (joined : List (Col × String)) (y : List Command × Scope), r.commands s it.place joined = .ok y ∧ x.2 = y.2 ∧ ∃ ddl, it.kind = .statement ddl) ∨
      (s.Beside x.2 ∧ ((∀ b u, it.kind ≠ .transaction b u) → x.2.within = s.within)) := by
  have same : s.Beside s := ⟨fun _ h => h, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have set {declared names q} (h : s.setOf declared names q = .ok x) : s.Beside x.2 ∧ ((∀ b u, it.kind ≠ .transaction b u) → x.2.within = s.within) :=
    (setOf_beside h).imp_right fun h _ => h
  unfold Script.Item.steps at h
  dsimp only at h
  split at h
  · split at h
    · exact .inr (set h)
    · cases h
  · cases h
    dsimp only
    split
    · exact .inr ⟨⟨List.subset_append_left _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩
    · exact .inr ⟨same, fun _ => rfl⟩
  · cases h; exact .inr ⟨⟨List.subset_append_left _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩
  · cases h; exact .inr ⟨⟨List.subset_append_left _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, h1, h⟩ := bind_ok.1 h
    cases h
    obtain ⟨_, _, _, _, _, rfl⟩ := await_ok h1
    exact .inr ⟨⟨List.subset_append_left _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩
  · rename_i hk
    refine .inr ⟨?_, fun hn => absurd hk (hn _ _)⟩
    split at h <;>
      (obtain ⟨_, _, h⟩ := bind_ok.1 h
       cases h
       exact ⟨List.subset_append_left _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · cases h; exact .inr ((inZone_beside _ _).imp_right fun h _ => h)
  · cases h
  · rename_i hk
    obtain ⟨⟨r, joined⟩, _, h⟩ := bind_ok.1 h
    obtain ⟨y, h1, h⟩ := bind_ok.1 h
    exact .inl ⟨_, _, y, h1, by obtain ⟨_, -, h⟩ := bind_ok.1 h; cases h; exact ⟨rfl, _, hk⟩⟩
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact .inr (set h)
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact .inr (set h)
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact .inr (set h)
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    split at h
    · cases h
    split at h
    · exact .inr (set h)
    · cases h
  · obtain ⟨⟨r, joined⟩, _, h⟩ := bind_ok.1 h
    obtain ⟨_, h1, h⟩ := bind_ok.1 h
    obtain ⟨_, _, _, hn, e⟩ := refilled_from h1
    cases h
    dsimp only
    rw [e]
    exact .inr ⟨⟨hn, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    split at h
    · cases h; exact .inr ⟨same, fun _ => rfl⟩
    · cases h

theorem steps_noted {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {read : Msg → V (RawStmt × List (Col × String))} : Retains s.notes (it.steps env s m read) := fun _ h => by
  obtain ⟨_, _, y, h1, h2, -⟩ | ⟨h1, _⟩ := steps_from h
  · rw [h2]; exact commands_noted y h1
  · exact h1.notes

/-! ## The kinds of objects that statements name -/

theorem unzoned_kinds (s : Scope) : s.unzoned.kinds = s.kinds := by unfold Scope.unzoned; split <;> rfl

theorem fades_kinds (s : Scope) (n : String) (os : List RawOption) : (s.fades n os).kinds = s.kinds := by
  unfold Scope.fades; split <;> rfl

theorem inherited_kinds {s : Scope} {what name source : String} {cols : List (String × Ty)} {os : List RawOption} :
    LeavesAll Scope.kinds s.kinds (s.inherited what name source cols os) := by
  unfold Scope.inherited
  dsimp only
  split
  · exact retains_notCovered
  · split
    · split
      · exact retains_ok (relies_kinds s _ _)
      · exact retains_refuse
    · split
      · exact retains_notCovered
      · split
        · exact retains_notCovered
        · exact retains_ok (List.Subset.refl _)

theorem passOver_kinds {s s' : Scope} {what name : String} {notes : List String} {kind : String} {quiet : Bool} {cs : List Command}
    (h : s.passOver what name notes kind quiet = .ok (cs, s')) : s'.kinds = s.kinds ++ [(name, kind)] := by
  unfold Scope.passOver at h
  repeat' first
    | (cases h; exact rfl)
    | (cases h; done)
    | split at h

theorem setOptions_kinds {s s' : Scope} {place : Option String} {view : Bool} {name : String} {actions : List RawAction} {quiet : Bool} {cs : List Command}
    (h : s.setOptions place view name actions quiet = .ok (cs, s')) : s'.kinds = s.kinds ++ [(name, if view then "VIEW" else "TABLE")] := by
  unfold Scope.setOptions at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, h⟩ := bind_ok.1 (withReasons_ok.1 h).2
    rw [passOver_kinds h, fades_kinds]; rfl

theorem setOptions_kept {s : Scope} {place : Option String} {view : Bool} {name : String} {actions : List RawAction} {quiet : Bool} :
    LeavesAll Scope.kinds s.kinds (s.setOptions place view name actions quiet) := fun r h => by
  rw [setOptions_kinds (s' := r.2) (cs := r.1) h]
  exact List.subset_append_left _ _

theorem alterOf_kinds {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} :
    LeavesAll Scope.kinds s.kinds (s.alterOf place name quiet actions) := by
  unfold Scope.alterOf
  split
  · split
    · exact retains_ok (List.subset_append_left _ _)
    · exact retains_notCovered
  · dsimp only
    retains

theorem functionOf_kinds {s : Scope} {f : RawFunction} : LeavesAll Scope.kinds s.kinds (s.functionOf f) := by
  unfold Scope.functionOf
  dsimp only
  retains
  all_goals exact retains_ok fun _ h => h

theorem began_kinds (s : Scope) (n : String) (os : List RawOption) : s.kinds ⊆ (s.began n os).kinds := by
  unfold Scope.began
  dsimp only
  split <;> (rw [fades_kinds]; exact fun _ h => h)

theorem createOf_kinds {s : Scope} {c : RawTable} : LeavesAll Scope.kinds s.kinds (s.createOf c) := by
  unfold Scope.createOf
  dsimp only
  repeat' first
    | with_reducible exact retains_notCovered
    | with_reducible exact retains_refuse
    | with_reducible exact retains_uncovered
    | with_reducible exact retains_refused
    | with_reducible exact LeavesAll.mono (began_kinds s _ _) inherited_kinds
    | with_reducible refine retains_ok ?_
    | assumption
    | exact fun _ h => began_kinds s _ _ h
    | with_reducible refine retains_ite ?_ ?_
    | with_reducible refine retains_next ?_ fun _ _ => ?_
    | with_reducible refine retains_bind fun _ _ => ?_
    | split

theorem commands_kinds {s : Scope} {place : Option String} {joined : List (Col × String)} {r : RawStmt} : LeavesAll Scope.kinds s.kinds (r.commands s place joined) := by
  unfold RawStmt.commands
  split
  case h_7 =>
    intro r h
    split at h
    · exact passOver_kinds (s' := r.2) (cs := r.1) h ▸ List.subset_append_left _ _
    split at h
    · obtain ⟨-, -, _, e, -⟩ := Scope.beginOf_ok h; rw [e]; exact List.subset_append_left _ _
    obtain ⟨b, h1, rfl⟩ := map_ok.1 h
    exact fun _ hx => List.mem_append_left _ (createOf_kinds b h1 hx)
  case h_8 => exact functionOf_kinds
  case h_11 => exact retains_notCovered
  case h_12 =>
    dsimp only
    retains
    all_goals exact fun r h => passOver_kinds (s' := r.2) (cs := r.1) h ▸ List.subset_append_left _ _
  case h_13 =>
    split
    · exact setOptions_kept
    · split
      · exact retains_notCovered
      · split
        · exact retains_notCovered
        · intro r h
          obtain ⟨b, h1, rfl⟩ := map_ok.1 h
          exact alterOf_kinds b h1
  case h_14 => exact setOptions_kept
  case h_15 =>
    split
    · exact retains_notCovered
    · exact fun r h => passOver_kinds (s' := r.2) (cs := r.1) h ▸ List.subset_append_left _ _
  case h_16 => unstored
  case h_17 => unstored
  case h_18 => unstored
  case h_9 =>
    dsimp only
    split
    · unstored
    · retains
  case h_3 =>
    refine retains_bind fun _ _ => retains_bind fun _ _ => ?_
    dsimp only
    retains
  all_goals retains

/-- CREATE TABLE is not here: `commands_creates` speaks of it. The text from which a view with other SQL beside it is read says TABLE too (`Translate.viewStep`), so its own name is left out there.

意味: GRANT、ALTER、索引の文、消す文と、ビュー、外部テーブル、モデルを作るか書き出す文の、対象の名前と、文に書かれた種類。CREATE TABLE と、ほかの文では「なし」。 -/
def RawStmt.object? : RawStmt → Option (String × String)
  | .create c => if c.view then some (c.name, "VIEW") else none
  | .drop object _ path _ => some (pathName path, object)
  | .unstored (.files c) => some (pathName c.1.2.1, "EXTERNAL TABLE")
  | .unstored (.model c) => some (pathName c.1.2.1, "MODEL")
  | .access false (_, object, path, _) => some (pathName path, (" ".intercalate object).map Char.toUpper)
  | .alter view (path, _, _) => some (pathName path, if view then "VIEW" else "TABLE")
  | .options path _ _ => some (pathName path, "TABLE")
  | .index x => some (pathName x.table, "TABLE")
  | .aside x => x.object?
  | _ => none

theorem rowless_said {object : String} {k : ObjectKind} (h : rowless.lookup object = some k) : k.said = object := by
  simp only [rowless, List.lookup] at h
  repeat' split at h
  all_goals cases h
  all_goals rename_i e; exact (beq_iff_eq.1 e).symm

theorem commands_object {s s' : Scope} {place : Option String} {joined : List (Col × String)} {st : RawStmt} {cs : List Command} (h : st.commands s place joined = .ok (cs, s'))
    {x : String × String} (hx : st.object? = some x) : x ∈ s'.kinds := by
  unfold RawStmt.commands at h
  split at h
  case h_7 =>
    simp only [RawStmt.object?] at hx
    split at hx
    · rename_i hv
      cases hx
      replace h := (RawStmt.create_view (joined := joined) hv).symm.trans h
      obtain ⟨_, -, h2⟩ := map_ok.1 h
      cases h2
      exact List.mem_append_right _ (by rw [ite_eq_left hv]; exact List.mem_cons_self ..)
    · cases hx
  case h_18 =>
    rw [show s' = _ from congrArg Prod.snd (asideOf_ok h)]
    exact List.mem_append_right _ (Option.mem_toList.2 hx)
  case h_9 object _ _ _ =>
    cases hx
    dsimp only at h
    split at h
    · rename_i k hk
      have e := (dropObject_ok h).1
      rw [show s' = _ from congrArg Prod.snd e, ← rowless_said hk]
      exact List.mem_append_right _ (List.mem_cons_self ..)
    repeat' split at h
    all_goals first | (cases h; done) | skip
    all_goals
      obtain ⟨_, -, h⟩ := bind_ok.1 h
      cases h
      have e : object = "TABLE" := Classical.not_not.1 (by assumption)
      rw [e]
      exact List.mem_append_right _ (List.mem_cons_self ..)
  case h_16 =>
    cases hx
    rw [show s' = _ from congrArg Prod.snd (filesOf_ok h)]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  case h_17 =>
    cases hx
    rw [show s' = _ from congrArg Prod.snd (modelOf_ok h)]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  case h_12 =>
    cases hx
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · exact passOver_kinds h ▸ List.mem_append_right _ (List.mem_cons_self ..)
  case h_13 view path actions quiet =>
    cases hx
    split at h
    · exact setOptions_kinds h ▸ List.mem_append_right _ (List.mem_cons_self ..)
    · split at h
      · cases h
      · rename_i hv
        split at h
        · cases h
        obtain ⟨⟨b1, b2⟩, h1, h2⟩ := map_ok.1 h
        cases h2
        simp only [Bool.not_eq_true] at hv
        subst hv
        unfold Scope.alterOf at h1
        split at h1
        · split at h1
          · cases h1; exact List.mem_append_right _ (List.mem_cons_self ..)
          · cases h1
        · dsimp only at h1
          obtain ⟨_, -, h1⟩ := bind_ok.1 h1
          split at h1
          · obtain ⟨_, h1, -⟩ := bind_ok.1 h1; cases h1
          obtain ⟨_, -, h1⟩ := bind_ok.1 h1
          split at h1
          · obtain ⟨_, h1, -⟩ := bind_ok.1 h1; cases h1
          cases h1
          exact List.mem_append_right _ (List.mem_cons_self ..)
  case h_14 =>
    cases hx
    exact setOptions_kinds h ▸ List.mem_append_right _ (List.mem_cons_self ..)
  case h_15 =>
    cases hx
    split at h
    · cases h
    · exact passOver_kinds h ▸ List.mem_append_right _ (List.mem_cons_self ..)
  all_goals cases hx

/-- CREATE TABLE of another name than the own one of the node. -/
theorem commands_creates {s s' : Scope} {place : Option String} {joined : List (Col × String)} {c : RawTable} {cs : List Command} (h : (RawStmt.create c).commands s place joined = .ok (cs, s'))
    (hv : c.view = false) (hn : c.name ≠ s.target) : (c.name, "TABLE") ∈ s'.kinds := by
  dsimp only [RawStmt.commands] at h
  split at h
  · exact passOver_kinds h ▸ List.mem_append_right _ (List.mem_cons_self ..)
  split at h
  · obtain ⟨-, -, _, e, -⟩ := Scope.beginOf_ok h
    simp only at e; rw [e]; exact List.mem_append_right _ (List.mem_cons_self ..)
  obtain ⟨_, -, h2⟩ := map_ok.1 h
  cases h2
  exact List.mem_append_right _ (by rw [ite_eq_right (by simp [hv])]; exact List.mem_cons_self ..)

theorem steps_kinds {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {read : Msg → V (RawStmt × List (Col × String))} : LeavesAll Scope.kinds s.kinds (it.steps env s m read) := fun _ h => by
  obtain ⟨_, _, y, h1, h2, -⟩ | ⟨h1, _⟩ := steps_from h
  · rw [h2]; exact commands_kinds y h1
  · exact fun _ hk => h1.kinds ▸ hk

theorem item_passes {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) :
    ∃ x, it.steps env s m (it.raw env s) = .ok x ∧ x.2.notes ⊆ r.2.notes ∧ x.2.kinds ⊆ r.2.kinds := by
  obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, hn, -, rfl⟩ := read_passed h
  refine ⟨(raw, z.2), p.steps, fun t ht => ?_, fun t ht => ?_⟩
  · exact hn (by rw [unzoned_noted]; exact ht)
  · dsimp only
    rw [unzoned_kinds]
    exact ht

/-- What a statement notes, and what was noted before it, is there after it.

意味: 読めた文 `it` の後に見えるものには、文がすることを読んだとき（`Script.Item.steps`）の記録がすべて残り、その記録には、文の前の記録がすべて残っている。 -/
theorem item_steps {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) :
    ∃ x, it.steps env s m (it.raw env s) = .ok x ∧ s.notes ⊆ x.2.notes ∧ x.2.notes ⊆ r.2.notes :=
  let ⟨x, h1, h2, _⟩ := item_passes h
  ⟨x, h1, steps_noted x h1, h2⟩

theorem item_kinds {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) : s.kinds ⊆ r.2.kinds :=
  let ⟨x, h1, _, h2⟩ := item_passes h
  fun _ ht => h2 (steps_kinds x h1 ht)

/-- What reading the statement `st` itself gave is there after the statement. -/
theorem item_after {env : Env} {s s' : Scope} {it : Script.Item} {ddl : Bool} {m : Msg} {r : List Command × Scope} {st : RawStmt} {joined : List (Col × String)}
    {cs : List Command} (h : it.read env s m = .ok r) (hk : it.kind = .statement ddl) (hr : it.raw env s m = .ok (st, joined))
    (hc : (st.coded env s.target).commands s it.place joined = .ok (cs, s')) : s'.notes ⊆ r.2.notes ∧ s'.kinds ⊆ r.2.kinds := by
  obtain ⟨x, h1, h2, h3⟩ := item_passes h
  unfold Script.Item.steps at h1
  simp only [hk] at h1
  obtain ⟨a, e1, h1⟩ := bind_ok.1 h1
  cases hr.symm.trans e1
  obtain ⟨b, e2, h1⟩ := bind_ok.1 h1
  obtain ⟨cs', e2, -⟩ := told_commands e2
  obtain rfl : s' = b.2 := congrArg Prod.snd (Except.ok.inj (hc.symm.trans e2))
  have e : x.2 = b.2 := by obtain ⟨_, -, h1⟩ := bind_ok.1 h1; cases h1; rfl
  exact e ▸ ⟨h2, h3⟩

/-- 題名: 読み終えた文が、GRANT、ALTER、CREATE、DROP のように対象の種類を書くものなら、対象の名前と、その種類が残っている

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `ddl` — テーブルを作るか消す文かどうか
* `m` — 解析器の答え
* `r` — 読んだ結果
* `st` — 読んだ文。例: `GRANT …`
* `joined` — ソースの行に値を足す変数のテーブル
* `x` — 対象の名前と、文に書かれた種類。例: `p.d.t` と `VIEW` -/
theorem item_object {env : Env} {s : Scope} {it : Script.Item} {ddl : Bool} {m : Msg} {r : List Command × Scope} {st : RawStmt} {joined : List (Col × String)}
    (h : it.read env s m = .ok r) (hk : it.kind = .statement ddl) (hr : it.raw env s m = .ok (st, joined)) {x : String × String} (hx : st.object? = some x) :
    x ∈ r.2.kinds := by
  obtain ⟨y, h1, -, -⟩ := item_passes h
  unfold Script.Item.steps at h1
  simp only [hk] at h1
  obtain ⟨a, e1, h1⟩ := bind_ok.1 h1
  cases hr.symm.trans e1
  obtain ⟨⟨cs, s'⟩, e2, -⟩ := bind_ok.1 h1
  obtain ⟨cs, e2, -⟩ := told_commands e2
  have hs : st.coded env s.target = st := coded_same fun f e => by subst e; cases hx
  exact (item_after h hk hr e2).2 (commands_object (hs ▸ e2 : st.commands s it.place joined = _) hx)

/-- 題名: 読み終えた文が、ノード自身のものでない名前のテーブルを作るなら、その名前が、テーブルとして残っている

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `ddl` — テーブルを作るか消す文かどうか
* `m` — 解析器の答え
* `r` — 読んだ結果
* `c` — 読んだ文。例: `CREATE OR REPLACE TABLE p.d.log …`
* `joined` — ソースの行に値を足す変数のテーブル -/
theorem item_creates {env : Env} {s : Scope} {it : Script.Item} {ddl : Bool} {m : Msg} {r : List Command × Scope} {c : RawTable} {joined : List (Col × String)}
    (h : it.read env s m = .ok r) (hk : it.kind = .statement ddl) (hr : it.raw env s m = .ok (.create c, joined)) (hv : c.view = false) (hn : c.name ≠ s.target) :
    (c.name, "TABLE") ∈ r.2.kinds := by
  obtain ⟨y, h1, -, -⟩ := item_passes h
  unfold Script.Item.steps at h1
  simp only [hk] at h1
  obtain ⟨a, e1, h1⟩ := bind_ok.1 h1
  cases hr.symm.trans e1
  obtain ⟨⟨cs, s'⟩, e2, -⟩ := bind_ok.1 h1
  obtain ⟨cs, e2, -⟩ := told_commands e2
  exact (item_after h hk hr e2).2 (commands_creates e2 hv hn)

/-! ## The name of the node stays -/

/-- A list of one, so that the lemmas about `LeavesAll` serve for an equation. -/
private abbrev ofTarget (s : Scope) : List String := [s.target]

private theorem fades_target (s : Scope) (n : String) (os : List RawOption) : (s.fades n os).target = s.target := by unfold Scope.fades; split <;> rfl

private theorem relies_target (s : Scope) (x : ScopeTable) (cols : List String) : ofTarget s ⊆ ofTarget (s.relies x cols) := by
  unfold Scope.relies
  split <;> exact fun _ h => h

private theorem inherited_target {s : Scope} {what name source : String} {cols : List (String × Ty)} {os : List RawOption} :
    LeavesAll ofTarget (ofTarget s) (s.inherited what name source cols os) := by
  unfold Scope.inherited
  dsimp only
  split
  · exact retains_notCovered
  · split
    · split
      · exact retains_ok (relies_target s _ _)
      · exact retains_refuse
    · split
      · exact retains_notCovered
      · split
        · exact retains_notCovered
        · exact retains_ok (List.Subset.refl _)

private theorem passOver_target {s : Scope} {what name : String} {notes : List String} {kind : String} {quiet : Bool} :
    LeavesAll ofTarget (ofTarget s) (s.passOver what name notes kind quiet) := fun r h => by
  unfold Scope.passOver at h
  repeat' first
    | (cases h; exact fun _ h => h)
    | (cases h; done)
    | split at h

private theorem setOptions_target {s : Scope} {place : Option String} {view : Bool} {name : String} {actions : List RawAction} {quiet : Bool} :
    LeavesAll ofTarget (ofTarget s) (s.setOptions place view name actions quiet) := fun r h => by
  unfold Scope.setOptions at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, h⟩ := bind_ok.1 (withReasons_ok.1 h).2
    have := passOver_target r h
    simpa only [ofTarget, fades_target, Scope.needing] using this

private theorem alterOf_target {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} :
    LeavesAll ofTarget (ofTarget s) (s.alterOf place name quiet actions) := by
  unfold Scope.alterOf
  split
  · split
    · exact retains_ok fun _ h => h
    · exact retains_notCovered
  · dsimp only
    retains

private theorem functionOf_target {s : Scope} {f : RawFunction} : LeavesAll ofTarget (ofTarget s) (s.functionOf f) := by
  unfold Scope.functionOf
  dsimp only
  retains
  all_goals exact retains_ok fun _ h => h

private theorem began_target (s : Scope) (n : String) (os : List RawOption) : ofTarget s ⊆ ofTarget (s.began n os) := by
  unfold Scope.began
  dsimp only
  split <;> (simp only [ofTarget, fades_target]; exact fun _ h => h)

private theorem createOf_target {s : Scope} {c : RawTable} : LeavesAll ofTarget (ofTarget s) (s.createOf c) := by
  unfold Scope.createOf
  dsimp only
  repeat' first
    | with_reducible exact retains_notCovered
    | with_reducible exact retains_refuse
    | with_reducible exact retains_uncovered
    | with_reducible exact retains_refused
    | with_reducible exact LeavesAll.mono (began_target s _ _) inherited_target
    | with_reducible refine retains_ok ?_
    | assumption
    | exact fun _ h => began_target s _ _ h
    | with_reducible refine retains_ite ?_ ?_
    | with_reducible refine retains_next ?_ fun _ _ => ?_
    | with_reducible refine retains_bind fun _ _ => ?_
    | split

private theorem commands_target {s : Scope} {place : Option String} {joined : List (Col × String)} {st : RawStmt} :
    LeavesAll ofTarget (ofTarget s) (st.commands s place joined) := by
  cases st with
  | create c =>
    intro r h
    dsimp only [RawStmt.commands] at h
    split at h
    · exact fun _ hx => passOver_target (s := { s with copied := s.copied ++ c.source?.toList }) r h hx
    split at h
    · obtain ⟨-, -, _, e, -⟩ := Scope.beginOf_ok h
      rw [e]; exact fun _ h => h
    obtain ⟨b, h1, rfl⟩ := map_ok.1 h
    exact createOf_target b h1
  | function f => exact functionOf_target
  | drop object quiet path mode =>
    intro r h
    dsimp only [RawStmt.commands] at h
    split at h
    · rw [(dropObject_ok h).1]; exact fun _ h => h
    · repeat' split at h
      all_goals first | (cases h; done) | (cases h; exact fun _ h => h) | (obtain ⟨_, -, h⟩ := bind_ok.1 h; cases h; exact fun _ h => h)
  | access revoke g =>
    cases revoke
    · dsimp only [RawStmt.commands]
      retains
      all_goals exact passOver_target
    · exact retains_notCovered
  | alter view a =>
    obtain ⟨path, actions, quiet⟩ := a
    dsimp only [RawStmt.commands]
    split
    · exact setOptions_target
    split
    · exact retains_notCovered
    split
    · exact retains_notCovered
    · intro r h
      obtain ⟨b, h1, rfl⟩ := map_ok.1 h
      exact alterOf_target b h1
  | options path os quiet => exact setOptions_target
  | index x =>
    dsimp only [RawStmt.commands]
    split
    · exact retains_notCovered
    · exact passOver_target
  | unstored x =>
    intro r h
    cases x with
    | files c => rw [filesOf_ok h]; exact fun _ h => h
    | model c => rw [modelOf_ok h]; exact fun _ h => h
  | aside x => intro r h; rw [asideOf_ok h]; exact fun _ h => h
  | insert | update =>
    dsimp only [RawStmt.commands]
    refine retains_bind fun _ _ => ?_
    try dsimp only
    retains
    all_goals first | exact relies_target _ _ _ | exact retains_ok (relies_target ..)
  | _ =>
    dsimp only [RawStmt.commands]
    retains
    all_goals first | exact relies_target _ _ _ | exact fun _ h => h

/-- 題名: スクリプトの文を 1 つ読んでも、ノード自身のテーブルの名前は、替わらない

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `r` — 読んだ結果 -/
theorem item_target {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) : r.2.target = s.target := by
  obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  refine (unzoned_beside z.2).1.target.trans ?_
  obtain ⟨_, _, y, h1, h2, -⟩ | ⟨h1, _⟩ := steps_from p.steps
  · dsimp only at h2
    rw [h2]
    exact (List.mem_singleton.1 (commands_target y h1 List.mem_cons_self)).symm
  · exact h1.target

/-- 題名: スクリプトの文を 1 つ読んでも、それまでに記録した、外部で確認することは、どれも失われない

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `r` — 読んだ結果 -/
theorem item_noted {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) :
    ∀ t ∈ s.notes, t ∈ r.2.notes := fun _ ht =>
  let ⟨_, _, h1, h2⟩ := item_steps h
  h2 (h1 ht)

/-- 題名: 文を実行する並びに直すときに加わった記録は、文を読み終えた後にも残っている

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `ddl` — テーブルを作るか消す文かどうか
* `m` — 解析器の答え
* `r` — 読んだ結果
* `st` — 読んだ文。例: `GRANT …`
* `joined` — ソースの行に値を足す変数のテーブル
* `cs` — 直した並び
* `s'` — 直した後に見えるもの -/
theorem item_passed {env : Env} {s s' : Scope} {it : Script.Item} {ddl : Bool} {m : Msg} {r : List Command × Scope} {st : RawStmt} {joined : List (Col × String)}
    {cs : List Command} (h : it.read env s m = .ok r) (hk : it.kind = .statement ddl) (hr : it.raw env s m = .ok (st, joined))
    (hc : (st.coded env s.target).commands s it.place joined = .ok (cs, s')) : ∀ t ∈ s'.notes, t ∈ r.2.notes :=
  fun _ ht => (item_after h hk hr hc).1 ht

theorem item_steps_silent {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) (h0 : r.1 = []) :
    ∃ x, it.steps env s m (it.raw env s) = .ok ([], x) := by
  obtain ⟨os, ds, raw, ws, ⟨bs, x⟩, p, _, _, _, _, _, hn, -, rfl⟩ := read_passed h
  cases List.map_eq_nil_iff.1 h0
  cases behind_nil p.behind
  exact ⟨x, p.steps⟩

/-- **A statement of a script that gives no command defines a function, or is named among what has to be confirmed outside.**

題名: 読み終えたスクリプトの文についての前提は、すべて記録に残っており、実行する文を何も残さない文には、関数の定義を除き、その文が言うことと対象を挙げる前提がある

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `ddl` — テーブルを作るか消す文かどうか
* `m` — 解析器の答え
* `r` — 読んだ結果 -/
theorem item_silent {env : Env} {s : Scope} {it : Script.Item} {ddl : Bool} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r)
    (hk : it.kind = .statement ddl) : ∃ st joined, it.raw env s m = .ok (st, joined) ∧ (∀ t ∈ st.passedNotes s it.place, t ∈ r.2.notes) ∧
      (r.1 = [] → (∃ f, st = .function f) ∨ (st.silentNotes s it.place ≠ [] ∧ ∀ t ∈ st.silentNotes s it.place, t ∈ r.2.notes)) := by
  obtain ⟨x, h1, -, -⟩ := item_steps h
  unfold Script.Item.steps at h1
  simp only [hk] at h1
  obtain ⟨⟨st, joined⟩, e1, h1⟩ := bind_ok.1 h1
  obtain ⟨⟨cs, s'⟩, e2, -⟩ := bind_ok.1 h1
  obtain ⟨cs, e2, -⟩ := told_commands e2
  refine ⟨st, joined, e1, fun t ht => item_passed h hk e1 e2 t (commands_passed e2 t ((coded_notes env s.target st s it.place).1 ▸ ht)), fun h0 => ?_⟩
  clear h1
  obtain ⟨x, h1⟩ := item_steps_silent h h0
  unfold Script.Item.steps at h1
  simp only [hk] at h1
  obtain ⟨⟨st', joined'⟩, e1', h1⟩ := bind_ok.1 h1
  cases e1.symm.trans e1'
  obtain ⟨⟨cs', s2⟩, e2', h1⟩ := bind_ok.1 h1
  obtain ⟨cs'', e2', h0'⟩ := told_commands e2'
  cases e2.symm.trans e2'
  obtain ⟨_, -, h1⟩ := bind_ok.1 h1
  have e : cs = [] := h0' (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.map_eq_nil_iff.1 (congrArg Prod.fst (Except.ok.inj h1)))).1).2
  subst e
  have hs := commands_silent e2
  rw [(coded_notes env s.target st s it.place).2] at hs
  exact (hs.imp_left coded_function).imp id fun ⟨h1, h2⟩ => ⟨h1, fun t ht => item_passed h hk e1 e2 t (h2 t ht)⟩

/-- A part that is not read is said to be there. -/
theorem item_unread {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) (hk : it.kind = .passed true) :
    skippedNote ∈ r.2.notes := by
  obtain ⟨x, h1, -, h2⟩ := item_steps h
  unfold Script.Item.steps at h1
  simp only [hk] at h1
  cases h1
  exact h2 (List.mem_append_right _ (List.mem_cons_self ..))

/-- That the statements of a FOR that does not turn were not read is said. -/
theorem item_unturned {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} {k : Nat} (h : it.read env s m = .ok r) (hk : it.kind = .listed k 0) :
    unturnedNote ∈ r.2.notes := by
  obtain ⟨x, h1, -, h2⟩ := item_steps h
  unfold Script.Item.steps at h1
  simp only [hk] at h1
  obtain ⟨_, _, h1⟩ := bind_ok.1 h1
  obtain ⟨_, _, h1⟩ := bind_ok.1 h1
  obtain ⟨_, h3, h1⟩ := bind_ok.1 h1
  cases h1
  obtain ⟨_, _, _, _, _, rfl⟩ := await_ok h3
  exact h2 (List.mem_append_right _ (List.mem_cons_self ..))

/-- What a statement without an answer of its own asks to confirm is said. -/
theorem item_note {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} {n : String} {ps as ts : List String} (h : it.read env s m = .ok r)
    (hk : it.kind = .noted n ps as ts) : n ∈ r.2.notes := by
  obtain ⟨x, h1, -, h2⟩ := item_steps h
  unfold Script.Item.steps at h1
  simp only [hk] at h1
  cases h1
  exact h2 (List.mem_append_right _ (List.mem_cons_self ..))

theorem item_transaction {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} {b : Bool} {u : Option (List String)} (h : it.read env s m = .ok r)
    (hk : it.kind = .transaction b u) : transactionNote ∈ r.2.notes := by
  obtain ⟨x, h1, -, h2⟩ := item_steps h
  unfold Script.Item.steps at h1
  simp only [hk] at h1
  split at h1 <;>
    (obtain ⟨_, -, h1⟩ := bind_ok.1 h1
     cases h1
     exact h2 (List.mem_append_right _ (List.mem_cons_self ..)))

/-! ## Such a note is a premise of the node -/

/-- A note that begins with another letter than the premises about the whole environment and the record of `underZone`. -/
theorem first_toConfirm {t : String} {c : Char} (h : t.toList.head? = some c) (h1 : zonePremise.toList.head? ≠ some c) (h2 : datetimePremise.toList.head? ≠ some c) (h4 : stampPremise.toList.head? ≠ some c)
    (h3 : underZoneMark.toList.head?.any (· != c) = true) : toConfirm t = true := by
  have e1 : environmentPremises.contains t = false := by
    simp only [environmentPremises, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_false_iff_not, not_or]
    exact ⟨fun e => h1 (e ▸ h), fun e => h4 (e ▸ h), fun e => h2 (e ▸ h)⟩
  have e2 : isUnderZone t = false := by
    unfold isUnderZone
    generalize underZoneMark.toList = l at h3
    generalize t.toList = k at h
    cases l with
    | nil => cases h3
    | cons a l =>
      cases k with
      | nil => cases h
      | cons b k =>
        cases h
        simp only [List.head?_cons, Option.any_some, bne_iff_ne] at h3
        simp [List.isPrefixOf, h3]
  unfold toConfirm
  rw [e1, e2]
  exact Bool.or_true _

-- a long text is one term per character
set_option maxRecDepth 4000 in
/-- `first_toConfirm` with the first letters of the other texts filled in. -/
theorem letter_toConfirm {t : String} {c : Char} (h : t.toList.head? = some c) (hc : (c != 'N' && c != 'r') = true) : toConfirm t = true := by
  have hz : zonePremise.toList.head? = some 'N' := Ask.full_head
  have hd : datetimePremise.toList.head? = some 'N' := Ask.full_head
  have hs : stampPremise.toList.head? = some 'N' := Ask.full_head
  have hm : underZoneMark.toList.head? = some 'r' := head_text
  simp only [Bool.and_eq_true, bne_iff_ne] at hc
  refine first_toConfirm h ?_ ?_ ?_ ?_
  · rw [hz]; exact fun e => hc.1 (Option.some.inj e).symm
  · rw [hd]; exact fun e => hc.1 (Option.some.inj e).symm
  · rw [hs]; exact fun e => hc.1 (Option.some.inj e).symm
  · rw [hm]; simpa using fun e : 'r' = c => hc.2 e.symm

theorem on_toConfirm (t : String) : toConfirm ("On " ++ t) = true :=
  letter_toConfirm (c := 'O') (by rw [String.toList_append]; rfl) rfl

-- a long text is one term per character
set_option maxRecDepth 4000 in
theorem transaction_toConfirm : toConfirm transactionNote = true :=
  letter_toConfirm (c := 'A') head_text rfl

theorem optionNotes_toConfirm {gone : Bool} {place : Option String} {kind name : String} {actions : List RawAction} : ∀ t ∈ optionNotes gone place kind name actions, toConfirm t = true := by
  intro t ht
  unfold optionNotes historyNotes at ht
  dsimp only at ht
  split at ht
  · cases List.mem_singleton.1 ht; unfold toConfirm; rw [absentNote_isPassed, Bool.true_or]
  simp only [List.mem_append] at ht
  rcases ht with ((ht | ht) | ht) | ht | ht
  case inr.inr =>
    unfold constraintNotes at ht
    · obtain ⟨a, -, ht⟩ := List.mem_filterMap.1 ht
      split at ht
      · cases ht; refine letter_toConfirm (c := 'A') ?_ rfl; simp only [String.toList_append, List.append_assoc]; rfl
      · cases ht
  all_goals
    split at ht
    all_goals first
      | cases ht; done
      | (cases List.mem_singleton.1 ht
         first
           | (unfold passedNote; simp only [String.append_assoc]; exact on_toConfirm _)
           | (unfold fadeNote; simp only [String.append_assoc]; exact on_toConfirm _)
           | (unfold historyNote; simp only [String.append_assoc]; exact on_toConfirm _))

theorem RawObject.note_toConfirm (x : RawObject) : toConfirm x.note = true := by
  have key : ∃ t, x.note = "On " ++ t := by
    cases x with
    | files c =>
      unfold RawObject.note filesNote
      exact ⟨_, by simp only [String.append_assoc]; rfl⟩
    | model c =>
      unfold RawObject.note modelNote
      exact ⟨_, by simp only [String.append_assoc]; rfl⟩
  obtain ⟨t, h⟩ := key
  rw [h]; exact on_toConfirm t

theorem Scope.objectNote_toConfirm (s : Scope) (x : RawObject) : toConfirm (s.objectNote x) = true := by
  have stay (what : String) : toConfirm (stayNote what x.name) = true := by
    obtain ⟨t, h⟩ : ∃ t, stayNote what x.name = "On " ++ t := by unfold stayNote; exact ⟨_, by simp only [String.append_assoc]; rfl⟩
    rw [h]; exact on_toConfirm t
  unfold Scope.objectNote
  split
  split
  · exact stay _
  · exact RawObject.note_toConfirm x

theorem RawAside.note_toConfirm (target : String) (x : RawAside) : toConfirm (x.note target) = true := by
  have passed (w n e : String) : toConfirm (passedNote w n e) = true := by unfold toConfirm; rw [passedNote_isPassed, Bool.true_or]
  cases x <;> (unfold RawAside.note; exact passed _ _ _)

/-- 補助定理: 読み飛ばす文についての前提は、どれも、ノードの名前とともに挙げるものである。 -/
theorem silentNotes_toConfirm {s : Scope} {place : Option String} {st : RawStmt} : ∀ t ∈ st.silentNotes s place, toConfirm t = true := by
  have passed (w n e : String) : toConfirm (passedNote w n e) = true := by unfold toConfirm; rw [passedNote_isPassed, Bool.true_or]
  intro t ht
  rcases List.mem_append.1 ht with ht | ht
  · split at ht
    · split at ht
      · cases ht
      · cases List.mem_singleton.1 ht
        unfold Scope.idleNote
        split
        · unfold toConfirm; rw [absentNote_isPassed, Bool.true_or]
        · exact passed ..
    · cases ht
  · unfold RawStmt.passedNotes at ht
    split at ht
    · rcases List.mem_cons.1 ht with rfl | ht
      · exact passed ..
      · unfold rolesNotes at ht
        split at ht
        · cases ht
        · cases List.mem_singleton.1 ht
          simp only [String.append_assoc]
          rw [show "On the roles [" = "On " ++ "the roles [" from rfl]
          simp only [String.append_assoc]
          exact on_toConfirm _
    · split at ht
      · exact optionNotes_toConfirm t ht
      · cases ht
    · exact optionNotes_toConfirm t ht
    · split at ht
      · cases List.mem_singleton.1 ht
        unfold idleText
        rw [show "On the table " = "On " ++ "the table " from rfl]
        simp only [String.append_assoc]
        exact on_toConfirm _
      rename_i c _ _
      have more : t = openText c.name ∨ t ∈ describedNotes place c := by
        split at ht
        · exact List.mem_cons.1 ht
        · exact .inr ht
      rcases more with rfl | ht
      · unfold openText
        rw [show "On the table " = "On " ++ "the table " from rfl]
        simp only [String.append_assoc]
        exact on_toConfirm _
      unfold describedNotes historyNotes at ht
      dsimp only at ht
      rcases List.mem_append.1 ht with ht | ht
      · obtain rfl := List.mem_singleton.1 (List.mem_ite_nil_left.1 ht).2
        exact passed ..
      · obtain rfl := List.mem_singleton.1 (List.mem_ite_nil_right.1 (List.mem_ite_nil_left.1 ht).2).2
        unfold historyNote; simp only [String.append_assoc]; exact on_toConfirm _
    · cases List.mem_singleton.1 ht
      exact passed ..
    · cases List.mem_singleton.1 ht
      exact Scope.objectNote_toConfirm _ _
    · cases List.mem_singleton.1 ht
      exact RawAside.note_toConfirm _ _
    · split at ht
      · cases List.mem_singleton.1 ht
        simp only [droppedNote, String.append_assoc]; exact on_toConfirm _
      · cases ht
    · cases ht

/-- 題名: キーを加える文が受け付けられるのは、キーの列が、どれもテーブルに 1 度だけある、キーにできる型の列のときだけで、IF NOT EXISTS と書かれていなければ、さらに、そのキーがまだ無いと同じスクリプトの前の文から分かるときだけである

前の実行から残るテーブルでは、1 回目に成功した文が、2 回目には失敗する。そのような文は断る。

述べていないこと: 文が成功すること。BigQuery が、CREATE OR REPLACE TABLE の後に前のキーを残さないこと。

変数:
* `name` — テーブルの名前
* `cols` — テーブルの列の、名前と型。例: `order_id` INT64
* `known` — 文から見えるテーブルの列
* `ks` — 文の前に、キーについて分かっていること
* `ks'` — 文の後に、キーについて分かっていること
* `q` — IF NOT EXISTS と書かれているかどうか
* `k` — 書かれたキー。例: `PRIMARY KEY (order_id) NOT ENFORCED`
* `t` — 文に書かれたテーブル -/
theorem key_once {name : String} {cols : List (String × Option Core.SqlType)} {known : String → Option (List (String × Option Core.SqlType))} {ks ks' : List (String × KeyFact)} {q : Option Bool}
    {k : RawKey} {t : Option RawLike} (h : keyStep name cols known ks (.addKey q k t) = .ok ks') :
    k.plain = true ∧ keyColumnFault? cols k.columns = none ∧ (q ≠ some true → knowsKeys name ks = true ∨ ∃ key, hasKey? name key ks = some false) := by
  have key {ks ks' k a b} (hq : q ≠ some true) (h : keyStep.step name q ks k a b = .ok ks') : hasKey? name k ks = some false := by
    have hq : q.getD false = false := by cases q with | none => rfl | some b => cases b with | false => rfl | true => exact absurd rfl hq
    unfold keyStep.step at h
    rw [hq, Bool.false_and, Bool.false_or] at h
    split at h
    · rename_i h1; cases h1
    · split at h
      · rename_i h1; exact of_decide_eq_true h1
      · cases h
  unfold keyStep at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hp
    refine ⟨by simpa using hp, ?_⟩
    split at h
    · split at h
      · cases h
      · exact ⟨‹_›, fun hq => .inr ⟨_, key hq h⟩⟩
    · split at h
      · cases h
      · rename_i hf
        refine ⟨(Option.or_eq_none_iff.1 hf).1, fun hq => ?_⟩
        split at h
        · split at h
          · exact .inl ‹_›
          · obtain ⟨x, hx, -⟩ := bind_ok.1 h; cases hx
        · obtain ⟨x, hx, -⟩ := bind_ok.1 h
          exact .inr ⟨_, key hq hx⟩

end Flowtract.GoogleSql.Tree
