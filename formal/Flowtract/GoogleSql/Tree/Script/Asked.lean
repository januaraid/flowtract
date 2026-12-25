import Flowtract.GoogleSql.Tree.Script.Notes
import Flowtract.GoogleSql.Tree.Script.Replace

/-!
# Flowtract.GoogleSql.Tree.Script.Asked — what a statement asks of an earlier table stays known

`first_split` says what one CREATE OR REPLACE TABLE leaves in `Scope.replaced`. Reading the statements after it takes nothing away (`item_kept`), so it is still there after
the last one, where `Translate.splitFault?` compares it with the tables that are left. `Translate.step_asked` takes this to the scripts of a delivered translation.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

theorem relies_recalled (s : Scope) (x : ScopeTable) (cols : List String) : (s.relies x cols).replaced = s.replaced := by
  unfold Scope.relies; split <;> rfl

theorem fades_recalled (s : Scope) (n : String) (os : List RawOption) : (s.fades n os).replaced = s.replaced := by
  unfold Scope.fades; split <;> rfl

theorem unzoned_recalled (s : Scope) : s.unzoned.replaced = s.replaced := by unfold Scope.unzoned; split <;> rfl

theorem unzoned_form (s : Scope) (n : String) : (s.unzoned.table? n).map (·.form) = (s.table? n).map (·.form) := by
  unfold Scope.unzoned Scope.table?
  split
  · rfl
  · dsimp only
    rw [List.find?_map, Option.map_map]
    rfl

theorem recalled_of {a b : List (String × Option SplitForm)} (h : b = a) : a ⊆ b := h ▸ fun _ h => h

theorem passOver_recalled {s : Scope} {what name : String} {notes : List String} {kind : String} {quiet : Bool} :
    LeavesAll Scope.replaced s.replaced (s.passOver what name notes kind quiet) := by
  unfold Scope.passOver
  retains

theorem setOptions_recalled {s : Scope} {place : Option String} {view : Bool} {name : String} {actions : List RawAction} {quiet : Bool} :
    LeavesAll Scope.replaced s.replaced (s.setOptions place view name actions quiet) := by
  unfold Scope.setOptions
  dsimp only
  split
  · exact retains_notCovered
  · refine fun r h => retains_bind (fun _ _ => ?_) r (withReasons_ok.1 h).2
    intro r h
    exact fades_recalled s name _ ▸ passOver_recalled r h

theorem alterOf_recalled {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} :
    LeavesAll Scope.replaced s.replaced (s.alterOf place name quiet actions) := by
  unfold Scope.alterOf
  split
  · retains
  · dsimp only
    retains

theorem setOf_recalled {s : Scope} {declared : Bool} {names : List String} {q : Stmt} : LeavesAll Scope.replaced s.replaced (s.setOf declared names q) := by
  unfold Scope.setOf
  dsimp only
  retains

theorem functionOf_recalled {s : Scope} {f : RawFunction} : LeavesAll Scope.replaced s.replaced (s.functionOf f) := by
  unfold Scope.functionOf
  dsimp only
  retains
  all_goals exact retains_ok fun _ h => h

theorem holdZone_recalled {s : Scope} {q : Stmt} : LeavesAll Scope.replaced s.replaced (s.holdZone q) := by
  unfold Scope.holdZone
  dsimp only
  split
  · split
    · exact retains_notCovered
    · refine retains_ok ?_
      unfold Scope.inZone
      rw [unzoned_recalled]
      exact fun _ h => h
  · exact retains_refuse

theorem made_recalled {s s0 : Scope} {c : Prop} [Decidable c] {asks temp : Bool} {n : String} {w : Option SplitForm} {t : ScopeTable} (h : s0.replaced ⊆ s.replaced) :
    s0.replaced ⊆ (if c then s else (s.replacing asks temp n w).withTable t).replaced := by
  split
  · exact h
  · exact fun _ hx => List.mem_append_left _ (h hx)

theorem createOf_recalled {s : Scope} {c : RawTable} : LeavesAll Scope.replaced s.replaced (s.createOf c) := by
  have began (n : String) (os : List RawOption) : s.replaced ⊆ (s.began n os).replaced := recalled_of (Scope.began_scope s n os).2.2
  have taken {n : String} {os os' : List RawOption} {what name source : String} {cols : List (String × Ty)} :
      LeavesAll Scope.replaced s.replaced ((s.began n os').inherited what name source cols os) := fun r h => by
    rw [(Scope.inherited_scope h).2.2]; exact began n os'
  unfold Scope.createOf
  dsimp only
  repeat' first
    | with_reducible exact retains_notCovered
    | with_reducible exact retains_refuse
    | with_reducible exact retains_uncovered
    | with_reducible exact retains_refused
    | with_reducible exact taken
    | with_reducible refine retains_ok ?_
    | with_reducible refine made_recalled ?_
    | assumption
    | exact began _ _
    | with_reducible refine retains_ite ?_ ?_
    | with_reducible refine retains_next ?_ fun _ _ => ?_
    | with_reducible refine retains_bind fun _ _ => ?_
    | split

theorem commands_recalled {s : Scope} {place : Option String} {joined : List (Col × String)} {r : RawStmt} : LeavesAll Scope.replaced s.replaced (r.commands s place joined) := by
  unfold RawStmt.commands
  split
  case h_7 =>
    intro r h
    obtain ⟨b, h1, rfl⟩ := map_ok.1 h
    exact createOf_recalled b h1
  case h_8 => exact functionOf_recalled
  case h_11 => exact retains_notCovered
  case h_12 =>
    dsimp only
    retains
    all_goals exact passOver_recalled
  case h_13 =>
    split
    · exact setOptions_recalled
    · split
      · exact retains_notCovered
      · intro r h
        obtain ⟨b, h1, rfl⟩ := map_ok.1 h
        exact alterOf_recalled b h1
  case h_14 => exact setOptions_recalled
  all_goals
    retains
    all_goals first
      | exact recalled_of (relies_recalled s _ _)
      | (dsimp only; split <;> exact retains_ok (recalled_of (relies_recalled s _ _)))

theorem steps_recalled {s : Scope} {it : Script.Item} {m : Msg} {read : Msg → V (RawStmt × List (Col × String))} : LeavesAll Scope.replaced s.replaced (it.steps s m read) := by
  unfold Script.Item.steps
  dsimp only
  split
  · split
    · exact setOf_recalled
    · exact retains_refuse
  · refine retains_ok ?_
    split <;> exact fun _ h => h
  · exact retains_ok fun _ h => h
  · split <;> exact retains_bind fun _ _ => retains_ok fun _ h => h
  · refine retains_ok ?_
    unfold Scope.inZone
    rw [unzoned_recalled]
    exact fun _ h => h
  · exact retains_bind fun _ _ => retains_bind fun _ _ => holdZone_recalled
  · exact retains_bind fun _ _ => retains_next commands_recalled fun _ h => retains_gate h
  · exact retains_bind fun _ _ => retains_bind fun _ _ => setOf_recalled
  · exact retains_bind fun _ _ => retains_bind fun _ _ => setOf_recalled
  · exact retains_bind fun _ _ => retains_bind fun _ _ => retains_bind fun _ _ => setOf_recalled
  · exact retains_bind fun _ _ => retains_bind fun _ _ => retains_ite setOf_recalled retains_notCovered

/-- What is seen after a statement is what its steps leave, as far as the tables and what is asked of them go. -/
theorem item_leaves {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) :
    ∃ x, it.steps s m (it.raw env s) = .ok x ∧ r.2.replaced = x.2.replaced ∧
      ∀ n, (r.2.table? n).map (·.form) = (x.2.table? n).map (·.form) := by
  unfold Script.Item.read at h
  replace h := (withReasons_ok.1 h).2
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨y, h1, h2⟩ := bind_ok.1 h
  split at h2
  · cases h2
  cases h2
  unfold Script.Item.effect at h1
  obtain ⟨z, h3, h4⟩ := bind_ok.1 h1
  obtain ⟨os, -, h6⟩ := bind_ok.1 h4
  dsimp only at h6
  have e : y.2 = z.2 := by
    repeat (split at h6; · cases h6)
    cases h6; rfl
  exact ⟨z, h3, by rw [← e]; exact unzoned_recalled y.2, fun n => by rw [← e]; exact unzoned_form y.2 n⟩

theorem item_kept {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) : s.replaced ⊆ r.2.replaced := by
  obtain ⟨x, h1, h2, -⟩ := item_leaves h
  rw [h2]; exact steps_recalled x h1

/-- 意味: `c` が、スクリプトがまだ作っても消してもいないテーブルを、始まるときの分割とクラスタ化が同じでなければ失敗する形で置き換える文であること。CLONE でも一時テーブルでもない
CREATE OR REPLACE TABLE である。`s` は、文の前に見えるもの。 -/
def Scope.Meets (s : Scope) (c : RawTable) : Prop :=
  c.mode = "CREATE_OR_REPLACE" ∧ c.2.1.1 = none ∧ createTemp c.1.1.2.2.1 = .ok false ∧ s.table? c.name = none ∧ c.name ∉ s.dropped

/-- `first_split`, for the statement as the script reads it. -/
theorem item_asked {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r)
    {ddl : Bool} (hk : it.kind = .statement ddl) {c : RawTable} {joined : List (Col × String)} (hr : it.raw env s m = .ok (.create c, joined)) (hc : s.Meets c) :
    ∃ t, r.2.table? c.name = some t ∧ (c.name, t.form) ∈ r.2.replaced := by
  obtain ⟨x, h1, h2, h3⟩ := item_leaves h
  suffices hx : ∃ t, x.2.table? c.name = some t ∧ (c.name, t.form) ∈ x.2.replaced by
    obtain ⟨t, h4, h5⟩ := hx
    obtain ⟨t', h6, h7⟩ := Option.map_eq_some_iff.1 ((h3 c.name).trans (by rw [h4]; rfl))
    exact ⟨t', h6, by rw [h2, h7]; exact h5⟩
  unfold Script.Item.steps at h1
  rw [hk] at h1
  dsimp only at h1
  rw [hr] at h1
  obtain ⟨a, h0, h1⟩ := bind_ok.1 h1
  cases h0
  obtain ⟨y, h4, h5⟩ := bind_ok.1 h1
  obtain ⟨z, h6, rfl⟩ := map_ok.1 h4
  have hz := first_split h6 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
  split at h5
  · obtain ⟨_, -, h7⟩ := bind_ok.1 h5
    cases h7; exact hz
  · cases h5; exact hz

end Flowtract.GoogleSql.Tree
