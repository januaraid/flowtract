import Flowtract.GoogleSql.Tree.Script.Notes
import Flowtract.GoogleSql.Tree.Script.Replace

/-!
# Flowtract.GoogleSql.Tree.Script.Asked — what a statement asks of an earlier table stays known

`first_split` says what one CREATE OR REPLACE TABLE leaves in `Scope.replaced`. Reading the statements after it takes nothing away (`item_kept`), so it is still there after
the last one, where `Translate.splitFault?` compares it with the tables that are left. `Translate.step_asked` takes this to the scripts of a delivered translation.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

/-- 意味: `x` が読めたなら、その後に見えるものにも、置き換えるテーブルに求めること `l` がすべて残っていること。 -/
def Recalls {α : Type} (l : List (String × Option SplitForm)) (x : V (α × Scope)) : Prop := ∀ r, x = .ok r → l ⊆ r.2.replaced

variable {α β : Type} {l : List (String × Option SplitForm)}

theorem recalls_ok {a : α} {s : Scope} (h : l ⊆ s.replaced) : Recalls l (.ok (a, s) : V (α × Scope)) := fun _ e => by cases e; exact h

theorem recalls_of {a b : List (String × Option SplitForm)} (h : b = a) : a ⊆ b := h ▸ fun _ h => h

theorem recalls_refuse {r : ReadRefusal} : Recalls l (refuse r : V (α × Scope)) := nofun

theorem recalls_notCovered {a b c : String} : Recalls l (notCovered a b c : V (α × Scope)) := nofun

theorem recalls_bind {x : V β} {f : β → V (α × Scope)} (h : ∀ b, x = .ok b → Recalls l (f b)) : Recalls l (x >>= f) := fun r e =>
  let ⟨b, h1, h2⟩ := bind_ok.1 e
  h b h1 r h2

theorem recalls_refused {r : ReadRefusal} {f : β → V (α × Scope)} : Recalls l (refuse r >>= f) := nofun

theorem recalls_uncovered {a b c : String} {f : β → V (α × Scope)} : Recalls l (notCovered a b c >>= f) := nofun

theorem recalls_ite {c : Prop} [Decidable c] {x y : V (α × Scope)} (hx : Recalls l x) (hy : Recalls l y) : Recalls l (if c then x else y) := by
  split <;> assumption

theorem recalls_next {x : V (β × Scope)} {f : β × Scope → V (α × Scope)} (h : Recalls l x) (hf : ∀ b, l ⊆ b.2.replaced → Recalls l (f b)) : Recalls l (x >>= f) :=
  recalls_bind fun b e => hf b (h b e)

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

/-- Reads through the steps of a `do` block up to the scopes it gives. -/
macro "recalls" : tactic => `(tactic| repeat' first
  | with_reducible exact recalls_notCovered
  | with_reducible exact recalls_refuse
  | with_reducible exact recalls_uncovered
  | with_reducible exact recalls_refused
  | with_reducible refine recalls_ok ?_
  | assumption
  | exact fun _ h => h
  | with_reducible refine recalls_ite ?_ ?_
  | with_reducible refine recalls_bind fun _ _ => ?_
  | split)

theorem passOver_recalled {s : Scope} {what name : String} {notes : List String} {kind : String} {quiet : Bool} :
    Recalls s.replaced (s.passOver what name notes kind quiet) := by
  unfold Scope.passOver
  recalls

theorem setOptions_recalled {s : Scope} {place : Option String} {view : Bool} {name : String} {actions : List RawAction} {quiet : Bool} :
    Recalls s.replaced (s.setOptions place view name actions quiet) := by
  unfold Scope.setOptions
  dsimp only
  split
  · exact recalls_notCovered
  · refine fun r h => recalls_bind (fun _ _ => ?_) r (withReasons_ok.1 h).2
    intro r h
    exact fades_recalled s name _ ▸ passOver_recalled r h

theorem alterOf_recalled {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} :
    Recalls s.replaced (s.alterOf place name quiet actions) := by
  unfold Scope.alterOf
  split
  · recalls
  · dsimp only
    recalls

theorem setOf_recalled {s : Scope} {declared : Bool} {names : List String} {q : Stmt} : Recalls s.replaced (s.setOf declared names q) := by
  unfold Scope.setOf
  dsimp only
  recalls

theorem functionOf_recalled {s : Scope} {f : RawFunction} : Recalls s.replaced (s.functionOf f) := by
  unfold Scope.functionOf
  dsimp only
  recalls
  all_goals exact recalls_ok fun _ h => h

theorem holdZone_recalled {s : Scope} {q : Stmt} : Recalls s.replaced (s.holdZone q) := by
  unfold Scope.holdZone
  dsimp only
  split
  · split
    · exact recalls_notCovered
    · refine recalls_ok ?_
      unfold Scope.inZone
      rw [unzoned_recalled]
      exact fun _ h => h
  · exact recalls_refuse

theorem made_recalled {s s0 : Scope} {c : Prop} [Decidable c] {asks temp : Bool} {n : String} {w : Option SplitForm} {t : ScopeTable} (h : s0.replaced ⊆ s.replaced) :
    s0.replaced ⊆ (if c then s else (s.replacing asks temp n w).withTable t).replaced := by
  split
  · exact h
  · exact fun _ hx => List.mem_append_left _ (h hx)

theorem createOf_recalled {s : Scope} {c : RawTable} : Recalls s.replaced (s.createOf c) := by
  have began (n : String) (os : List RawOption) : s.replaced ⊆ (s.began n os).replaced := recalls_of (Scope.began_scope s n os).2.2
  have taken {n : String} {os os' : List RawOption} {what name source : String} {cols : List (String × Ty)} :
      Recalls s.replaced ((s.began n os').inherited what name source cols os) := fun r h => by
    rw [(Scope.inherited_scope h).2.2]; exact began n os'
  unfold Scope.createOf
  dsimp only
  repeat' first
    | with_reducible exact recalls_notCovered
    | with_reducible exact recalls_refuse
    | with_reducible exact recalls_uncovered
    | with_reducible exact recalls_refused
    | with_reducible exact taken
    | with_reducible refine recalls_ok ?_
    | with_reducible refine made_recalled ?_
    | assumption
    | exact began _ _
    | with_reducible refine recalls_ite ?_ ?_
    | with_reducible refine recalls_next ?_ fun _ _ => ?_
    | with_reducible refine recalls_bind fun _ _ => ?_
    | split

theorem commands_recalled {s : Scope} {place : Option String} {joined : List (Col × String)} {r : RawStmt} : Recalls s.replaced (r.commands s place joined) := by
  unfold RawStmt.commands
  split
  case h_7 =>
    intro r h
    obtain ⟨b, h1, rfl⟩ := map_ok.1 h
    exact createOf_recalled b h1
  case h_8 => exact functionOf_recalled
  case h_11 => exact recalls_notCovered
  case h_12 =>
    dsimp only
    recalls
    all_goals exact passOver_recalled
  case h_13 =>
    split
    · exact setOptions_recalled
    · split
      · exact recalls_notCovered
      · intro r h
        obtain ⟨b, h1, rfl⟩ := map_ok.1 h
        exact alterOf_recalled b h1
  case h_14 => exact setOptions_recalled
  all_goals
    recalls
    all_goals first
      | exact recalls_of (relies_recalled s _ _)
      | (dsimp only; split <;> exact recalls_ok (recalls_of (relies_recalled s _ _)))

theorem steps_recalled {s : Scope} {it : Script.Item} {m : Msg} {read : Msg → V (RawStmt × List (Col × String))} : Recalls s.replaced (it.steps s m read) := by
  unfold Script.Item.steps
  dsimp only
  split
  · split
    · exact setOf_recalled
    · exact recalls_refuse
  · refine recalls_ok ?_
    split <;> exact fun _ h => h
  · exact recalls_ok fun _ h => h
  · split <;> exact recalls_bind fun _ _ => recalls_ok fun _ h => h
  · refine recalls_ok ?_
    unfold Scope.inZone
    rw [unzoned_recalled]
    exact fun _ h => h
  · exact recalls_bind fun _ _ => recalls_bind fun _ _ => holdZone_recalled
  · refine recalls_bind fun _ _ => recalls_next commands_recalled fun _ h => ?_
    split
    · exact recalls_bind fun _ _ => recalls_ok h
    · exact recalls_ok h
  · exact recalls_bind fun _ _ => recalls_bind fun _ _ => setOf_recalled
  · exact recalls_bind fun _ _ => recalls_bind fun _ _ => setOf_recalled
  · exact recalls_bind fun _ _ => recalls_bind fun _ _ => recalls_bind fun _ _ => setOf_recalled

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
