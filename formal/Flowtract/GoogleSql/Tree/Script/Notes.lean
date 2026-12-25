import Flowtract.GoogleSql.Tree.Script.Read

/-!
# Flowtract.GoogleSql.Tree.Script.Notes — what a script has to confirm outside is never dropped

Reading a statement adds to the notes of the scope (`Scope.notes`) and takes none away: `item_noted`. So a note is still there after the last statement,
whichever statement it came from; `Translate.Noted` carries it on to the premises of a delivered translation.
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
    · exact setOptions_noted
    · exact retains_ite retains_notCovered alterOf_noted
  case h_14 => exact setOptions_noted
  case h_3 =>
    refine retains_bind fun _ _ => retains_bind fun _ _ => ?_
    dsimp only
    retains
  all_goals retains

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
  · refine retains_ok ?_
    unfold Scope.inZone
    rw [unzoned_noted]
    exact fun _ h => h
  · exact retains_bind fun _ _ => retains_bind fun _ _ => holdZone_noted
  · exact retains_bind fun _ _ => retains_next commands_noted fun _ h => retains_ok h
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
          have e : y.2 = z.2 := by
            cases h7 : s.rewritten z.2 os z.1 with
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
  cases h1
  exact fun t ht => h2 ht

end Flowtract.GoogleSql.Tree
