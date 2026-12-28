import Flowtract.GoogleSql.Tree.Script.Notes
import Flowtract.GoogleSql.Tree.Script.Objects

/-!
# Flowtract.GoogleSql.Tree.Script.Models — no model that a statement speaks of is lost

What is recorded of the models of a script says which names hold a model (`Translate.step_kinds`) and what is there after it (`Translate.step_models_there`). Both are worth what the list is worth. This file shows that the list
is complete for the statements that were read: what a statement makes, drops, changes or exports as a model (`RawStmt.models`) is recorded, and no later statement of the script takes the record away
(`item_told`, `item_models`). `Translate.step_models_told` carries it to the delivered translation.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

theorem fades_told (s : Scope) (n : String) (os : List RawOption) : (s.fades n os).told = s.told := by
  unfold Scope.fades; split <;> rfl

theorem relies_told (s : Scope) (x : ScopeTable) (cols : List String) : s.told ⊆ (s.relies x cols).told := by
  unfold Scope.relies
  split <;> exact fun _ h => h

theorem inherited_told {s : Scope} {what name source : String} {cols : List (String × Ty)} {os : List RawOption} :
    LeavesAll Scope.told s.told (s.inherited what name source cols os) := by
  unfold Scope.inherited
  dsimp only
  split
  · exact retains_notCovered
  · split
    · split
      · exact retains_ok (relies_told s _ _)
      · exact retains_refuse
    · split
      · exact retains_notCovered
      · split
        · exact retains_notCovered
        · exact retains_ok (List.Subset.refl _)

theorem passOver_told {s : Scope} {what name : String} {notes : List String} {kind : String} {quiet : Bool} {r : List Command × Scope}
    (h : s.passOver what name notes kind quiet = .ok r) : r.2.told = s.told := by
  unfold Scope.passOver at h
  repeat' first
    | (cases h; exact rfl)
    | (cases h; done)
    | split at h

theorem setOptions_told {s : Scope} {place : Option String} {view : Bool} {name : String} {actions : List RawAction} {quiet : Bool} :
    LeavesAll Scope.told s.told (s.setOptions place view name actions quiet) := fun r h => by
  unfold Scope.setOptions at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, h⟩ := bind_ok.1 (withReasons_ok.1 h).2
    rw [passOver_told h, fades_told]
    exact fun _ h => h

theorem alterOf_told {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} :
    LeavesAll Scope.told s.told (s.alterOf place name quiet actions) := by
  unfold Scope.alterOf
  split
  · split
    · exact retains_ok fun _ h => h
    · exact retains_notCovered
  · dsimp only
    retains

theorem functionOf_told {s : Scope} {f : RawFunction} : LeavesAll Scope.told s.told (s.functionOf f) := by
  unfold Scope.functionOf
  dsimp only
  retains
  all_goals exact retains_ok fun _ h => h

theorem began_told (s : Scope) (n : String) (os : List RawOption) : s.told ⊆ (s.began n os).told := by
  unfold Scope.began
  dsimp only
  split <;> exact fun _ h => (fades_told s n os).symm ▸ h

theorem createOf_told {s : Scope} {c : RawTable} : LeavesAll Scope.told s.told (s.createOf c) := by
  unfold Scope.createOf
  dsimp only
  repeat' first
    | with_reducible exact retains_notCovered
    | with_reducible exact retains_refuse
    | with_reducible exact retains_uncovered
    | with_reducible exact retains_refused
    | with_reducible exact LeavesAll.mono (began_told s _ _) inherited_told
    | with_reducible refine retains_ok ?_
    | assumption
    | exact fun _ h => began_told s _ _ h
    | with_reducible refine retains_ite ?_ ?_
    | with_reducible refine retains_next ?_ fun _ _ => ?_
    | with_reducible refine retains_bind fun _ _ => ?_
    | split

theorem mem_told {s : Scope} {x : Bool × String} : x ∈ s.told ↔ (x.1 = true ∧ ∃ o ∈ s.objects, o.kind.said = "MODEL" ∧ o.name = x.2) ∨ (x.1 = false ∧ x.2 ∈ s.altered) := by
  obtain ⟨b, n⟩ := x
  unfold Scope.told
  cases b <;> simp [and_assoc]

/-- Records that are only added to keep what was told. -/
theorem told_of {s r : Scope} (h1 : s.objects ⊆ r.objects) (h2 : s.altered ⊆ r.altered) : s.told ⊆ r.told := fun x hx => by
  rcases mem_told.1 hx with ⟨h, o, ho, e⟩ | ⟨h, ha⟩
  · exact mem_told.2 (.inl ⟨h, o, h1 ho, e⟩)
  · exact mem_told.2 (.inr ⟨h, h2 ha⟩)

theorem make_adds (s : Scope) (o : ScopeObject) (mode : String) : s.objects ⊆ s.make o mode := by
  unfold Scope.make
  split
  · exact fun _ h => h
  · exact List.subset_cons_self _ _

theorem commands_told_kept {s : Scope} {place : Option String} {joined : List (Col × String)} {r : RawStmt} : LeavesAll Scope.told s.told (r.commands s place joined) := by
  unfold RawStmt.commands
  split
  case h_7 c =>
    intro r h
    split at h
    · exact fun x hx => (passOver_told (s := { s with copied := s.copied ++ c.source?.toList }) h).symm ▸ hx
    split at h
    · obtain ⟨-, -, _, e, -⟩ := Scope.beginOf_ok h
      rw [e]; exact fun _ h => h
    obtain ⟨b, h1, rfl⟩ := map_ok.1 h
    refine told_of ?_ fun a ha => ?_
    · dsimp only [Scope.shown]
      split
      · exact make_adds ..
      · exact fun _ h => h
    · rcases mem_told.1 (createOf_told b h1 (mem_told.2 (.inr ⟨rfl, ha⟩) : (false, a) ∈ s.told)) with ⟨e, -⟩ | ⟨-, h⟩
      · cases e
      · exact h
  case h_8 => exact functionOf_told
  case h_11 => exact retains_notCovered
  case h_12 =>
    dsimp only
    retains
    all_goals exact fun r h => passOver_told h ▸ fun _ h => h
  case h_13 =>
    split
    · exact setOptions_told
    · split
      · exact retains_notCovered
      · split
        · exact retains_notCovered
        · intro r h
          obtain ⟨b, h1, rfl⟩ := map_ok.1 h
          exact alterOf_told b h1
  case h_14 => exact setOptions_told
  case h_15 =>
    split
    · exact retains_notCovered
    · exact fun r h => passOver_told h ▸ fun _ h => h
  case h_16 => exact fun r h => filesOf_ok h ▸ told_of (make_adds ..) fun _ h => h
  case h_17 => exact fun r h => modelOf_ok h ▸ told_of (make_adds ..) fun _ h => h
  case h_18 x =>
    refine fun r h => asideOf_ok h ▸ told_of ?_ (List.subset_append_left _ _)
    dsimp only
    unfold Scope.besides
    split
    · exact make_adds ..
    · exact fun _ h => h
  case h_9 =>
    dsimp only
    split
    · exact fun r h => (dropObject_ok h).1 ▸ told_of (List.subset_cons_self _ _) fun _ h => h
    · retains
  case h_3 =>
    refine retains_bind fun _ _ => retains_bind fun _ _ => ?_
    dsimp only
    retains
    all_goals exact relies_told _ _ _
  all_goals
    retains
    all_goals exact relies_told _ _ _

/-- What one statement says of models is recorded after it. -/
theorem commands_models {s : Scope} {place : Option String} {joined : List (Col × String)} {st : RawStmt} {r : List Command × Scope} (h : st.commands s place joined = .ok r) :
    st.models ⊆ r.2.told := by
  intro x hx
  unfold RawStmt.models at hx
  split at hx
  · rename_i c
    obtain rfl := List.mem_singleton.1 hx
    obtain ⟨hf, -⟩ := Script.modelOf_made h
    have hr : r.2.objects = s.make { name := pathName c.1.2.1, kind := .model } c.1.2.2.2 := by rw [modelOf_ok h]
    refine mem_told.2 (.inl ⟨rfl, ?_⟩)
    rw [hr]
    unfold Scope.make
    split
    · rename_i hc
      obtain ⟨-, hc⟩ := Bool.and_eq_true_iff.1 hc
      obtain ⟨o, ho, -⟩ := (Option.any_eq_true _ _).1 hc
      unfold Scope.makeFault? at hf
      simp only [ho] at hf
      split at hf
      · cases hf
      split at hf
      · cases hf
      · rename_i hs
        have hn := List.find?_some ho
        simp only [Bool.and_eq_true, beq_iff_eq] at hn
        exact ⟨o, List.mem_of_find?_eq_some ho, Classical.byContradiction hs, hn.1⟩
    · exact ⟨_, List.mem_cons_self .., rfl, rfl⟩
  · rename_i object quiet path mode
    split at hx
    · rename_i ho
      subst ho
      obtain rfl := List.mem_singleton.1 hx
      dsimp only [RawStmt.commands] at h
      rw [show rowless.lookup "MODEL" = some .model from rfl] at h
      have hr := (dropObject_ok h).1
      exact mem_told.2 (.inl ⟨rfl, by rw [hr]; exact ⟨_, List.mem_cons_self .., rfl, rfl⟩⟩)
    · cases hx
  · rename_i a
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
    exact mem_told.2 (.inr ⟨rfl, by rw [asideOf_ok h]; exact List.mem_append_right _ hn⟩)
  · cases hx

theorem unzoned_told (s : Scope) : s.unzoned.told = s.told := by unfold Scope.unzoned; split <;> rfl

theorem steps_told {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {read : Msg → V (RawStmt × List (Col × String))} : LeavesAll Scope.told s.told (it.steps env s m read) := fun _ h => by
  obtain ⟨_, _, y, h1, h2, -⟩ | ⟨h1, _⟩ := steps_from h
  · rw [h2]; exact commands_told_kept y h1
  · exact fun _ hk => h1.told ▸ hk

theorem passes_told {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) :
    ∃ x, it.steps env s m (it.raw env s) = .ok x ∧ x.2.told ⊆ r.2.told := by
  obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, hn, -, rfl⟩ := read_passed h
  refine ⟨(raw, z.2), p.steps, fun t ht => ?_⟩
  have := (unzoned_told z.2).symm ▸ ht
  exact this

/-- 題名: スクリプトの文を 1 つ読んでも、それまでに記録した、作るか消すモデルと、変えるか書き出すモデルは、どれも失われない

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `r` — 読んだ結果 -/
theorem item_told {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) : s.told ⊆ r.2.told :=
  let ⟨x, h1, h2⟩ := passes_told h
  fun _ ht => h2 (steps_told x h1 ht)

/-- 題名: 読み終えた文が、モデルを作るか消すか、変えるか書き出すなら、その名前が、文の後の記録にある

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `ddl` — テーブルを作るか消す文かどうか
* `m` — 解析器の答え
* `r` — 読んだ結果
* `st` — 読んだ文。例: `CREATE MODEL …`
* `joined` — ソースの行に値を足す変数のテーブル -/
theorem item_models {env : Env} {s : Scope} {it : Script.Item} {ddl : Bool} {m : Msg} {r : List Command × Scope} {st : RawStmt} {joined : List (Col × String)}
    (h : it.read env s m = .ok r) (hk : it.kind = .statement ddl) (hr : it.raw env s m = .ok (st, joined)) : st.models ⊆ r.2.told := by
  intro y hy
  obtain ⟨x, h1, h2⟩ := passes_told h
  unfold Script.Item.steps at h1
  simp only [hk] at h1
  obtain ⟨a, e1, h1⟩ := bind_ok.1 h1
  cases hr.symm.trans e1
  obtain ⟨b, e2, h1⟩ := bind_ok.1 h1
  obtain ⟨cs, e2, -⟩ := told_commands e2
  dsimp only at e2
  have hs : st.coded env s.target = st := coded_same fun f e => by subst e; cases hy
  have e : x.2 = b.2 := by obtain ⟨_, -, h1⟩ := bind_ok.1 h1; cases h1; rfl
  rw [hs] at e2
  exact h2 (e ▸ commands_models e2 hy)

end Flowtract.GoogleSql.Tree
