import Flowtract.GoogleSql.Tree.Script.Read

/-!
# Flowtract.GoogleSql.Tree.Script.Notes — what a script has to confirm outside is never dropped

Reading a statement adds to the notes of the scope (`Scope.notes`) and takes none away: `item_noted`. So a note is still there after the last statement,
whichever statement it came from; `Translate.Noted` carries it on to the premises of a delivered translation.

A statement that gives no command is not silent: it defines a function, or a note names it (`item_silent`).
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

/-- 意味: `x` が読めたなら、その後に見えるものにも、記録 `l` がすべて残っていること。 -/
def Retains {α : Type} (l : List String) (x : V (α × Scope)) : Prop := ∀ r, x = .ok r → l ⊆ r.2.notes

variable {α β : Type} {l : List String}

theorem retains_ok {a : α} {s : Scope} (h : l ⊆ s.notes) : Retains l (.ok (a, s) : V (α × Scope)) := fun _ e => by cases e; exact h

theorem retains_refuse {r : ReadRefusal} : Retains l (refuse r : V (α × Scope)) := nofun

theorem retains_notCovered {a b c : String} : Retains l (notCovered a b c : V (α × Scope)) := nofun

theorem retains_bind {x : V β} {f : β → V (α × Scope)} (h : ∀ b, x = .ok b → Retains l (f b)) : Retains l (x >>= f) := fun r e =>
  let ⟨b, h1, h2⟩ := bind_ok.1 e
  h b h1 r h2

theorem retains_refused {r : ReadRefusal} {f : β → V (α × Scope)} : Retains l (refuse r >>= f) := nofun

theorem retains_uncovered {a b c : String} {f : β → V (α × Scope)} : Retains l (notCovered a b c >>= f) := nofun

theorem retains_ite {c : Prop} [Decidable c] {x y : V (α × Scope)} (hx : Retains l x) (hy : Retains l y) : Retains l (if c then x else y) := by
  split <;> assumption

theorem relies_noted (s : Scope) (x : ScopeTable) (cols : List String) : s.notes ⊆ (s.relies x cols).notes := by
  unfold Scope.relies
  split
  · exact fun _ h => h
  · exact List.subset_append_left _ _

/-- Reads through the steps of a `do` block up to the scopes it gives. -/
macro "retains" : tactic => `(tactic| repeat' first
  | with_reducible exact retains_notCovered
  | with_reducible exact retains_refuse
  | with_reducible exact retains_uncovered
  | with_reducible exact retains_refused
  | with_reducible exact retains_ok (relies_noted _ _ _)
  | with_reducible refine retains_ok ?_
  | exact fun _ h => h
  | exact List.subset_append_left _ _
  | with_reducible refine retains_ite ?_ ?_
  | with_reducible refine retains_bind fun _ _ => ?_
  | split)

/-- For a step that gives a scope itself. -/
theorem retains_next {x : V (β × Scope)} {f : β × Scope → V (α × Scope)} (h : Retains l x) (hf : ∀ b, l ⊆ b.2.notes → Retains l (f b)) : Retains l (x >>= f) :=
  retains_bind fun b e => hf b (h b e)

theorem Retains.mono {l' : List String} {x : V (α × Scope)} (h : l ⊆ l') (hx : Retains l' x) : Retains l x := fun r e _ ht => hx r e (h ht)

theorem retains_withReasons {rs : List ReadRefusal} {x : V (α × Scope)} (h : Retains l x) : Retains l (withReasons rs x) := fun r e => h r (withReasons_ok.1 e).2

theorem fades_noted (s : Scope) (n : String) (os : List RawOption) : (s.fades n os).notes = s.notes := by
  unfold Scope.fades; split <;> rfl

theorem unzoned_noted (s : Scope) : s.unzoned.notes = s.notes := by unfold Scope.unzoned; split <;> rfl

theorem inherited_noted {s : Scope} {what name source : String} {cols : List (String × Ty)} : Retains s.notes (s.inherited what name source cols) := by
  unfold Scope.inherited
  split
  · exact retains_notCovered
  · split
    · split
      · refine retains_ok fun t h => ?_
        simp only [List.mem_append]
        exact .inl (.inl (.inl (relies_noted s _ _ h)))
      · exact retains_refuse
    · split
      · exact retains_notCovered
      · split
        · exact retains_notCovered
        · exact retains_ok (List.subset_append_left _ _)

theorem passOver_retains {s : Scope} {what name effect : String} {table quiet : Bool} : Retains s.notes (s.passOver what name effect table quiet) := fun r h => by
  rw [(passOver_noted (s' := r.2) (cs := r.1) h).2]
  exact List.subset_append_left _ _

theorem setOptions_noted {s : Scope} {view : Bool} {name : String} {os : List RawOption} {quiet : Bool} : Retains s.notes (s.setOptions view name os quiet) := by
  unfold Scope.setOptions
  dsimp only
  split
  · exact retains_notCovered
  · refine retains_withReasons ?_
    rw [← fades_noted s name os]
    exact passOver_retains

theorem alterOf_noted {s : Scope} {name : String} {quiet : Bool} {actions : List RawAction} : Retains s.notes (s.alterOf name quiet actions) := by
  unfold Scope.alterOf
  split
  · split
    · exact retains_ok (List.subset_append_left _ _)
    · exact retains_notCovered
  · dsimp only
    retains

theorem setOf_noted {s : Scope} {declared : Bool} {names : List String} {q : Stmt} : Retains s.notes (s.setOf declared names q) := by
  unfold Scope.setOf
  dsimp only
  retains

theorem functionOf_noted {s : Scope} {f : RawFunction} : Retains s.notes (s.functionOf f) := by
  unfold Scope.functionOf
  dsimp only
  retains
  all_goals exact retains_ok (List.subset_append_left _ _)

theorem holdZone_noted {s : Scope} {q : Stmt} : Retains s.notes (s.holdZone q) := by
  unfold Scope.holdZone
  dsimp only
  split
  · split
    · exact retains_notCovered
    · refine retains_ok ?_
      unfold Scope.inZone
      rw [unzoned_noted]
      exact fun _ h => h
  · exact retains_refuse

/-- The scope of a CREATE TABLE before its columns are looked at. -/
theorem begun_noted (s : Scope) (n : String) (os : List RawOption) :
    s.notes ⊆ (if demandsFilter os then { s.fades n os with notes := (s.fades n os).notes ++ [filterNote n] } else s.fades n os).notes := by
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
    | with_reducible exact Retains.mono (begun_noted s _ _) inherited_noted
    | with_reducible refine retains_ok ?_
    | assumption
    | exact fun _ h => begun_noted s _ _ h
    | exact fun _ h => List.mem_append_left _ (begun_noted s _ _ h)
    | with_reducible refine retains_ite ?_ ?_
    | with_reducible refine retains_next ?_ fun _ _ => ?_
    | with_reducible refine retains_bind fun _ _ => ?_
    | split

theorem commands_noted {s : Scope} {joined : List (Col × String)} {r : RawStmt} : Retains s.notes (r.commands s joined) := by
  unfold RawStmt.commands
  split
  case h_7 =>
    intro r h
    obtain ⟨b, h1, rfl⟩ := map_ok.1 h
    exact fun t ht => List.mem_append_left _ (List.mem_append_left _ (createOf_noted b h1 ht))
  case h_8 => exact functionOf_noted
  case h_11 => exact retains_notCovered
  case h_12 =>
    dsimp only
    retains
    all_goals exact passOver_retains
  case h_13 =>
    split
    · exact retains_withReasons setOptions_noted
    · exact retains_ite retains_notCovered alterOf_noted
  case h_14 => exact setOptions_noted
  case h_3 =>
    refine retains_bind fun _ _ => retains_bind fun _ _ => ?_
    dsimp only
    retains
  all_goals retains

/-- The condition of a branch is written into the commands; what follows sees the same. -/
theorem retains_gate {s s' : Scope} {gate : Option String} {cs : List Command} {ns : List String} (hn : ns ⊆ s'.notes) :
    Retains ns (match gate with
      | some n => do .ok (← s.branch n cs, s')
      | none => .ok (cs.map Original.other, s') : V (List Original × Scope)) := by
  split
  · exact retains_bind fun _ _ => retains_ok hn
  · exact retains_ok hn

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

/-- 意味: 権限か設定か列を変える文の対象の名前。ほかの文では「なし」。 -/
def RawStmt.subject : RawStmt → Option String
  | .access _ (_, _, path, _) => some (pathName path)
  | .alter _ (path, _, _) => some (pathName path)
  | .options path _ _ => some (pathName path)
  | _ => none

/-- 意味: 前の記録の後に、対象 `name` を挙げる、読み飛ばした文についての前提が加わっていること。 -/
def NamedIn (s s' : Scope) (name : String) : Prop := ∃ what effect rest, s'.notes = s.notes ++ passedNote what name effect :: rest

theorem passOver_named {s s' : Scope} {what name effect : String} {table quiet : Bool} {cs : List Command}
    (h : s.passOver what name effect table quiet = .ok (cs, s')) : NamedIn s s' name := ⟨what, effect, [], (passOver_noted h).2⟩

theorem setOptions_named {s s' : Scope} {view : Bool} {name : String} {os : List RawOption} {quiet : Bool} {cs : List Command}
    (h : s.setOptions view name os quiet = .ok (cs, s')) : NamedIn s s' name := by
  unfold Scope.setOptions at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨what, effect, rest, e⟩ := passOver_named (withReasons_ok.1 h).2
    exact ⟨what, effect, rest, by rw [e, fades_noted]⟩

theorem alterOf_named {s s' : Scope} {name : String} {quiet : Bool} {actions : List RawAction}
    (h : s.alterOf name quiet actions = .ok ([], s')) : NamedIn s s' name := by
  unfold Scope.alterOf at h
  split at h
  · split at h
    · cases h; exact ⟨_, _, [], rfl⟩
    · cases h
  · dsimp only at h
    split at h
    · cases h
    · obtain ⟨_, -, h⟩ := bind_ok.1 h
      split at h
      · cases h
      · split at h
        · cases h; exact ⟨_, _, _, rfl⟩
        · cases h

/-- **A statement that gives no command defines a function, or a note names it.**

題名: 読めたのに実行する文を何も残さない文は、関数の定義か、その対象を挙げる前提を加えた文である

変数:
* `s` — 文の前に見えるもの
* `joined` — ソースに結合する変数のテーブル
* `st` — 読んだ文。例: `GRANT …`
* `s'` — 文の後に見えるもの -/
theorem commands_silent {s s' : Scope} {joined : List (Col × String)} {st : RawStmt} (h : st.commands s joined = .ok ([], s')) :
    (∃ f, st = .function f) ∨ ∃ name, st.subject = some name ∧ NamedIn s s' name := by
  have no {x : V (List Command × Scope)} (a : Acts x) (e : x = .ok ([], s')) : False := a _ e rfl
  unfold RawStmt.commands at h
  split at h
  case h_7 =>
    obtain ⟨b, h1, h2⟩ := map_ok.1 h
    exact absurd (congrArg Prod.fst h2) (createOf_acts b h1)
  case h_8 => exact .inl ⟨_, rfl⟩
  case h_11 => cases h
  case h_12 =>
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · exact .inr ⟨_, rfl, passOver_named h⟩
  case h_13 =>
    split at h
    · exact .inr ⟨_, rfl, setOptions_named (withReasons_ok.1 h).2⟩
    · split at h
      · cases h
      · exact .inr ⟨_, rfl, alterOf_named h⟩
  case h_14 => exact .inr ⟨_, rfl, setOptions_named h⟩
  all_goals
    refine (no ?_ h).elim
    try dsimp only
    acts

theorem steps_noted {s : Scope} {it : Script.Item} {m : Msg} {read : Msg → V (RawStmt × List (Col × String))} : Retains s.notes (it.steps s m read) := by
  unfold Script.Item.steps
  dsimp only
  split
  · split
    · exact setOf_noted
    · exact retains_refuse
  · refine retains_ok ?_
    split
    · exact List.subset_append_left _ _
    · exact fun _ h => h
  · exact retains_ok (List.subset_append_left _ _)
  · exact retains_ok (List.subset_append_left _ _)
  · refine retains_ok ?_
    unfold Scope.inZone
    rw [unzoned_noted]
    exact fun _ h => h
  · exact retains_bind fun _ _ => retains_bind fun _ _ => holdZone_noted
  · exact retains_bind fun _ _ => retains_next commands_noted fun _ h => retains_gate h
  · exact retains_bind fun _ _ => retains_bind fun _ _ => setOf_noted
  · exact retains_bind fun _ _ => retains_bind fun _ _ => setOf_noted
  · exact retains_bind fun _ _ => retains_bind fun _ _ => retains_bind fun _ _ => setOf_noted

/-- What a statement notes, and what was noted before it, is there after it.

意味: 読めた文 `it` の後に見えるものには、文がすることを読んだとき（`Script.Item.steps`）の記録がすべて残り、その記録には、文の前の記録がすべて残っている。 -/
theorem item_steps {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) :
    ∃ x, it.steps s m (it.raw env s) = .ok x ∧ s.notes ⊆ x.2.notes ∧ x.2.notes ⊆ r.2.notes := by
  unfold Script.Item.read at h
  replace h := (withReasons_ok.1 h).2
  split at h
  · cases h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · obtain ⟨y, h1, h2⟩ := bind_ok.1 h
        split at h2
        · cases h2
        · cases h2
          obtain ⟨z, h3, h4⟩ := bind_ok.1 h1
          obtain ⟨os, -, h6⟩ := bind_ok.1 h4
          obtain ⟨bs, -, h6⟩ := bind_ok.1 h6
          dsimp only at h6
          have e : y.2 = z.2 := by
            cases h7 : s.rewritten z.2 os.2 os.1 bs.flatten with
            | false => rw [h7] at h6; cases h6
            | true => rw [h7] at h6; cases h6; rfl
          refine ⟨z, h3, steps_noted z h3, fun t ht => ?_⟩
          simp only [List.mem_append]
          rw [e, unzoned_noted]
          exact .inl (.inl (.inl (.inl ht)))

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
* `joined` — ソースに結合する変数のテーブル
* `cs` — 直した並び
* `s'` — 直した後に見えるもの -/
theorem item_passed {env : Env} {s s' : Scope} {it : Script.Item} {ddl : Bool} {m : Msg} {r : List Command × Scope} {st : RawStmt} {joined : List (Col × String)}
    {cs : List Command} (h : it.read env s m = .ok r) (hk : it.kind = .statement ddl) (hr : it.raw env s m = .ok (st, joined))
    (hc : st.commands s joined = .ok (cs, s')) : ∀ t ∈ s'.notes, t ∈ r.2.notes := by
  obtain ⟨x, h1, -, h2⟩ := item_steps h
  unfold Script.Item.steps at h1
  simp only [hk] at h1
  obtain ⟨a, e1, h1⟩ := bind_ok.1 h1
  cases hr.symm.trans e1
  obtain ⟨b, e2, h1⟩ := bind_ok.1 h1
  cases hc.symm.trans e2
  have e : x.2 = s' := by
    split at h1
    · obtain ⟨_, -, h1⟩ := bind_ok.1 h1; cases h1; rfl
    · cases h1; rfl
  exact fun t ht => h2 (e ▸ ht)

theorem gated_acts {o : Original} {os : List Original} (h : o.gated = .ok os) : os ≠ [] := by
  unfold Original.gated at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · cases h; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  · cases h; exact List.cons_ne_nil _ _

theorem gated_silent {os : List Original} {bs : List (List Original)} (h : os.mapM Original.gated = .ok bs) (h0 : bs.flatten = []) : os = [] := by
  cases os with
  | nil => rfl
  | cons o os =>
    rw [List.mapM_cons] at h
    obtain ⟨b, h1, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    cases h
    exact absurd (List.append_eq_nil_iff.1 h0).1 (gated_acts h1)

theorem item_steps_silent {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) (h0 : r.1 = []) :
    ∃ x, it.steps s m (it.raw env s) = .ok ([], x) := by
  unfold Script.Item.read at h
  replace h := (withReasons_ok.1 h).2
  split at h
  · cases h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · obtain ⟨y, h1, h2⟩ := bind_ok.1 h
        split at h2
        · cases h2
        · cases h2
          obtain ⟨⟨os, x⟩, h3, h4⟩ := bind_ok.1 h1
          obtain ⟨_, -, h6⟩ := bind_ok.1 h4
          obtain ⟨bs, h5, h6⟩ := bind_ok.1 h6
          dsimp only at h6
          split at h6
          · cases h6
          · cases h6
            cases gated_silent h5 (List.map_eq_nil_iff.1 h0)
            exact ⟨x, h3⟩

/-- **A statement of a script that gives no command defines a function, or is named among what has to be confirmed outside.**

題名: 読み終えたスクリプトの文のうち、実行する文を何も残さないものは、関数の定義か、その対象を挙げる前提が記録に残っているものである

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `ddl` — テーブルを作るか消す文かどうか
* `m` — 解析器の答え
* `r` — 読んだ結果 -/
theorem item_silent {env : Env} {s : Scope} {it : Script.Item} {ddl : Bool} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r)
    (hk : it.kind = .statement ddl) (h0 : r.1 = []) : ∃ st joined, it.raw env s m = .ok (st, joined) ∧
      ((∃ f, st = .function f) ∨ ∃ what name effect, st.subject = some name ∧ passedNote what name effect ∈ r.2.notes) := by
  obtain ⟨x, h1⟩ := item_steps_silent h h0
  unfold Script.Item.steps at h1
  simp only [hk] at h1
  obtain ⟨⟨st, joined⟩, e1, h1⟩ := bind_ok.1 h1
  obtain ⟨⟨cs, s'⟩, e2, h1⟩ := bind_ok.1 h1
  refine ⟨st, joined, e1, ?_⟩
  have e : cs = [] := by
    split at h1
    · obtain ⟨os, hb, h1⟩ := bind_ok.1 h1
      cases h1
      unfold Scope.branch at hb
      split at hb
      · split at hb <;> cases hb
      · cases hb
    · exact List.map_eq_nil_iff.1 (congrArg Prod.fst (Except.ok.inj h1))
  subst e
  refine (commands_silent e2).imp id fun ⟨name, hs, what, effect, rest, hn⟩ => ⟨what, name, effect, hs, ?_⟩
  exact item_passed h hk e1 e2 _ (hn ▸ List.mem_append_right _ (List.mem_cons_self ..))

/-- A part that is not read is said to be there. -/
theorem item_unread {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) (hk : it.kind = .passed true) :
    skippedNote ∈ r.2.notes := by
  obtain ⟨x, h1, -, h2⟩ := item_steps h
  unfold Script.Item.steps at h1
  simp only [hk] at h1
  cases h1
  exact h2 (List.mem_append_right _ (List.mem_cons_self ..))

/-- The descriptions and labels of a CREATE TABLE are said to be there. -/
theorem item_described {env : Env} {s : Scope} {it : Script.Item} {ddl : Bool} {m : Msg} {r : List Command × Scope} {c : RawTable} {joined : List (Col × String)}
    (h : it.read env s m = .ok r) (hk : it.kind = .statement ddl) (hr : it.raw env s m = .ok (.create c, joined)) : describedNotes c ⊆ r.2.notes := by
  obtain ⟨x, h1, -, -⟩ := item_steps h
  unfold Script.Item.steps at h1
  simp only [hk] at h1
  obtain ⟨a, e1, h1⟩ := bind_ok.1 h1
  cases hr.symm.trans e1
  obtain ⟨⟨cs, s'⟩, e2, -⟩ := bind_ok.1 h1
  have e3 := e2
  obtain ⟨b, -, e3⟩ := map_ok.1 e3
  cases e3
  exact fun t ht => item_passed h hk hr e2 t (List.mem_append_right _ ht)

end Flowtract.GoogleSql.Tree
