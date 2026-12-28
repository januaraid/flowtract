import Flowtract.GoogleSql.Tree.Script.Columns
import Flowtract.GoogleSql.Tree.Script.NodeColumns
import Flowtract.GoogleSql.Tree.Script.Undone

/-!
# Flowtract.GoogleSql.Tree.Script.VariableNames — a statement gives values to tables of variables only

`item_sets`: every table to which a statement that is read gives the value of a variable has the name of such a table (`ofVariable`), which no table of a project has.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

private theorem relies_vars (s : Scope) (x : ScopeTable) (cols : List String) : (s.relies x cols).vars = s.vars := by unfold Scope.relies; split <;> rfl

private theorem inherited_vars {s : Scope} {what name source : String} {cols : List (String × Ty)} {os : List RawOption} :
    Yields (fun y => y.2.vars = s.vars) (s.inherited what name source cols os) := by
  intro r h
  unfold Scope.inherited at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · split at h
    · cases h; exact relies_vars ..
    · cases h
  · split at h
    · cases h
    split at h
    · cases h
    · cases h; rfl

private theorem passOver_vars {s : Scope} {what name : String} {notes : List String} {kind : String} {quiet : Bool} : Yields (fun y => y.2.vars = s.vars) (s.passOver what name notes kind quiet) := by
  intro r h
  unfold Scope.passOver at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)

private theorem setOptions_vars {s : Scope} {place : Option String} {view : Bool} {name : String} {actions : List RawAction} {quiet : Bool} :
    Yields (fun y => y.2.vars = s.vars) (s.setOptions place view name actions quiet) := by
  intro r h
  unfold Scope.setOptions at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨keys, -, h⟩ := bind_ok.1 (withReasons_ok.1 h).2
    exact (passOver_vars r h).trans (by unfold Scope.fades; split <;> rfl)

private theorem alterOf_vars {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} : Yields (fun y => y.2.vars = s.vars) (s.alterOf place name quiet actions) := by
  intro r h
  unfold Scope.alterOf at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · obtain ⟨keys, -, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h
    · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
    obtain ⟨⟨cs, moved⟩, -, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h
    · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
    cases h; rfl

private theorem createOf_vars {s : Scope} {c : RawTable} : Yields (fun y => y.2.vars = s.vars) (s.createOf c) := by
  obtain ⟨⟨⟨x0, path, scope, mode⟩, options, written, x3, x1, like, x2⟩, ⟨clone, copy⟩, part, clus, query⟩ := c
  unfold Scope.createOf
  dsimp only
  generalize RawTable.laidAfter _ = laid
  generalize RawTable.splitAfter _ = split
  have h1 : (s.began (pathName path) options).vars = s.vars := by
    unfold Scope.began Scope.fades; dsimp only
    split <;> split <;> rfl
  generalize s.began (pathName path) options = s1 at h1 ⊢
  have key : ∀ (cs : List Command) (y : ScopeTable × Scope) (a : Scope) (t : ScopeTable) (b : Prop) [Decidable b], y.2.vars = s1.vars → a.vars = y.2.vars →
      ((cs, if b then y.2 else a.withTable t) : List Command × Scope).2.vars = s.vars := by
    intro cs y a t b _ e1 e2
    dsimp only
    split
    · exact e1.trans h1
    · exact (show (a.withTable t).vars = s1.vars from e2.trans e1).trans h1
  refine yields_bind fun src hsrc => yields_bind fun temp ht => yields_bind fun mode' hmode => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  refine yields_bind fun _ _ => yields_bind fun written1 _ => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  split
  · exact yields_bind nofun
  split
  · refine yields_ite (fun _ => nofun) fun _ => yields_ite (fun _ => nofun) fun _ => ?_
    split
    · refine yields_ite (fun _ => nofun) fun _ => yields_bind fun y hy => yields_bind fun u _ => yields_ok ?_
      exact key _ y _ _ _ (inherited_vars y hy) rfl
    · nofun
  · refine yields_bind fun y hy => ?_
    have hy : y.2.vars = s1.vars := by
      revert y
      cases src with
      | none => exact yields_ok rfl
      | some source =>
        intro y hy
        dsimp only at hy
        by_cases a1 : (written1.any (· ≠ {}) || ((if (some source).isSome then written.filter fun d => !Schema.reservedName d.1 else written).any fun d => d.2.2.2.2.2.isSome)) = true
        · rw [ite_eq_left a1] at hy; cases hy
        rw [ite_eq_right a1] at hy
        by_cases a2 : (temp && (Analyzer.nameParts? source).isSome) = true
        · rw [ite_eq_left a2] at hy; cases hy
        rw [ite_eq_right a2] at hy
        exact inherited_vars y hy
    refine yields_bind fun u _ => ?_
    split
    · exact yields_ok (key _ y _ _ _ hy rfl)
    · refine yields_ite (fun _ => nofun) fun _ => yields_ite (fun _ => yields_ok (key _ y _ _ _ hy rfl)) fun _ => ?_
      exact yields_ite (fun _ => nofun) fun _ => yields_ite (fun _ => nofun) fun _ => yields_ok (key _ y _ _ _ hy rfl)


/-! ## No other statement gives a variable a value -/

/-- 意味: 文の並びのどれも、変数に値を入れないこと。 -/
private def Setless (cs : List Command) : Prop := ∀ c ∈ cs, c.valued = []

private theorem setless_nil : Setless [] := nofun

private theorem setless_cons {c : Command} {cs : List Command} (h : c.valued = []) (hs : Setless cs) : Setless (c :: cs) := fun d hd => (List.mem_cons.1 hd).elim (· ▸ h) (hs d)

private theorem setless_append {a b : List Command} (ha : Setless a) (hb : Setless b) : Setless (a ++ b) := fun c hc => (List.mem_append.1 hc).elim (ha c) (hb c)

private theorem setless_idle {cs : List Command} (h : ∀ c ∈ cs, c.idle = true) : Setless cs := fun c hc => idle_sets (h c hc)

private theorem setless_drop {b : Prop} [Decidable b] {n : String} {q : Bool} : Setless (if b then [Command.drop n q] else []) := by
  split
  · exact setless_cons rfl setless_nil
  · exact setless_nil

private theorem passOver_setless {s : Scope} {what name : String} {notes : List String} {kind : String} {quiet : Bool} : Yields (fun y => Setless y.1) (s.passOver what name notes kind quiet) := by
  intro r h
  unfold Scope.passOver at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact setless_nil)

private theorem setOptions_setless {s : Scope} {place : Option String} {view : Bool} {name : String} {actions : List RawAction} {quiet : Bool} :
    Yields (fun y => Setless y.1) (s.setOptions place view name actions quiet) := by
  intro r h
  unfold Scope.setOptions at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨keys, -, h⟩ := bind_ok.1 (withReasons_ok.1 h).2
    exact passOver_setless r h

private theorem alterOf_setless {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} : Yields (fun y => Setless y.1) (s.alterOf place name quiet actions) := by
  intro r h
  unfold Scope.alterOf at h
  split at h
  · split at h
    · cases h; exact setless_nil
    · cases h
  · obtain ⟨keys, -, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h
    · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
    obtain ⟨⟨cs, moved⟩, -, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h
    · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
    cases h
    dsimp only
    repeat' split
    all_goals first
      | exact setless_nil
      | exact setless_cons rfl setless_nil
      | exact setless_cons rfl (setless_cons rfl setless_nil)

private theorem createOf_setless {s : Scope} {c : RawTable} : Yields (fun y => Setless y.1) (s.createOf c) := by
  obtain ⟨⟨⟨x0, path, scope, mode⟩, options, written, x3, x1, like, x2⟩, ⟨clone, copy⟩, part, clus, query⟩ := c
  unfold Scope.createOf
  dsimp only
  generalize RawTable.laidAfter _ = laid
  generalize RawTable.splitAfter _ = split
  have key : ∀ {b : Prop} [Decidable b] {n : String} {cs : List Command} {a : Scope}, Setless cs → Setless ((if b then [Command.drop n true] else []) ++ cs, a).1 := fun h => setless_append setless_drop h
  refine yields_bind fun src hsrc => yields_bind fun temp ht => yields_bind fun mode' hmode => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  refine yields_bind fun _ _ => yields_bind fun written1 _ => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  split
  · exact yields_bind nofun
  split
  · refine yields_ite (fun _ => nofun) fun _ => yields_ite (fun _ => nofun) fun _ => ?_
    split
    · refine yields_ite (fun _ => nofun) fun _ => yields_bind fun y hy => yields_bind fun u _ => yields_ok ?_
      exact key (setless_cons rfl setless_nil)
    · nofun
  · refine yields_bind fun y hy => yields_bind fun u _ => ?_
    split
    · exact yields_ok (key (setless_cons rfl setless_nil))
    · refine yields_ite (fun _ => nofun) fun _ => yields_ite (fun _ => yields_ok (key (setless_cons rfl setless_nil))) fun _ => ?_
      exact yields_ite (fun _ => nofun) fun _ => yields_ite (fun _ => nofun) fun _ => yields_ok (key (setless_cons rfl (setless_cons rfl setless_nil)))

private theorem functionOf_vars {s : Scope} {f : RawFunction} : Yields (fun y => y.2.vars = s.vars) (s.functionOf f) := by
  intro r h
  have h2 : LeavesAll (fun s => [s.vars]) [s.vars] (s.functionOf f) := by
    unfold Scope.functionOf
    dsimp only
    retains
    all_goals exact retains_ok fun _ h => h
  exact (List.mem_singleton.1 (h2 r h List.mem_cons_self)).symm

/-- 意味: 読んだ文 `x` が、変数を変えず、変数に値も入れないこと。 -/
private def Unvaried (s : Scope) (x : List Command × Scope) : Prop := x.2.vars = s.vars ∧ Setless x.1

private theorem dropObject_unvaried {s : Scope} {kind : ObjectKind} {name : String} {quiet : Bool} {notes : List String} : Yields (Unvaried s) (s.dropObject kind name quiet notes) := by
  intro r h
  obtain ⟨rfl, h2⟩ := dropObject_ok h
  exact ⟨rfl, setless_nil⟩

private theorem filesOf_unvaried {s : Scope} {c : RawFiles} : Yields (Unvaried s) (s.filesOf c) := by
  intro r h
  unfold Scope.filesOf at h
  dsimp only at h
  split at h
  · cases h
  replace h := (withReasons_ok.1 h).2
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact ⟨rfl, setless_nil⟩)

private theorem modelOf_unvaried {s : Scope} {c : RawModel} : Yields (Unvaried s) (s.modelOf c) := by
  intro r h
  unfold Scope.modelOf at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  cases h
  refine ⟨rfl, setless_idle fun x hx => ?_⟩
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; rfl

private theorem asideOf_unvaried {s : Scope} {x : RawAside} : Yields (Unvaried s) (s.asideOf x) := by
  intro r h
  rw [asideOf_ok h]
  refine ⟨rfl, setless_idle fun c hc => ?_⟩
  revert hc
  unfold RawAside.queries
  split <;> simp <;> (try rintro rfl; rfl)

private theorem commands_plain {s : Scope} {place : Option String} {joined : List (Col × String)} {st : RawStmt} : Yields (Unvaried s) (st.commands s place joined) := by
  have one : ∀ {c : Command}, c.valued = [] → Setless [c] := fun h => setless_cons h setless_nil
  intro r h
  unfold RawStmt.commands at h
  split at h
  · cases h; exact ⟨rfl, one rfl⟩
  · obtain ⟨y, h0, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h
    · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
    split at h
    · obtain ⟨row, h1, h⟩ := bind_ok.1 h
      cases h; exact ⟨relies_vars .., one rfl⟩
    · obtain ⟨new, h1, h⟩ := bind_ok.1 h
      cases h; exact ⟨relies_vars .., one rfl⟩
    · cases h
  · obtain ⟨y, h0, h⟩ := bind_ok.1 h
    obtain ⟨sets, h1, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h <;>
    · cases h; exact ⟨relies_vars .., setless_append (setless_idle (beside_idle _ _)) (one rfl)⟩
  · obtain ⟨y, h0, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h <;>
    · cases h; exact ⟨rfl, one rfl⟩
  · obtain ⟨y, h0, h⟩ := bind_ok.1 h
    obtain ⟨cs, h1, h⟩ := bind_ok.1 h
    cases h; exact ⟨relies_vars .., setless_append (setless_idle (beside_idle _ _)) (one rfl)⟩
  · obtain ⟨y, h0, h⟩ := bind_ok.1 h
    cases h; exact ⟨rfl, one rfl⟩
  · obtain ⟨y, h1, rfl⟩ := map_ok.1 h
    exact ⟨createOf_vars y h1, createOf_setless y h1⟩
  · exact ⟨functionOf_vars r h, functionOf_nil r h ▸ setless_nil⟩
  · dsimp only at h
    split at h
    · exact dropObject_unvaried r h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    · cases h
      exact ⟨rfl, setless_append setless_drop (one rfl)⟩
  · cases h; exact ⟨rfl, one rfl⟩
  · cases h
  · dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    · exact ⟨passOver_vars r h, passOver_setless r h⟩
  · split at h
    · exact ⟨setOptions_vars r h, setOptions_setless r h⟩
    split at h
    · cases h
    · split at h
      · cases h
      obtain ⟨y, h1, rfl⟩ := map_ok.1 h
      exact ⟨alterOf_vars y h1, alterOf_setless y h1⟩
  · exact ⟨setOptions_vars r h, setOptions_setless r h⟩
  · split at h
    · cases h
    · exact ⟨passOver_vars r h, passOver_setless r h⟩
  · exact filesOf_unvaried r h
  · exact modelOf_unvaried r h
  · exact asideOf_unvaried r h

/-! ## The tables of the variables -/

/-- 意味: どの変数の値も、変数の名前（`ofVariable`）のテーブルに持つこと。 -/
def Scope.Held (s : Scope) : Prop := ∀ v ∈ s.vars, ofVariable v.table = true

/-- 意味: 文の並びが値を入れるどのテーブルも、変数のものであること。 -/
def SetsVariables (cs : List Command) : Prop := ∀ c ∈ cs, ∀ n ∈ c.valued, ofVariable n = true

private theorem setless_variables {cs : List Command} (h : Setless cs) : SetsVariables cs := fun c hc n hn => by rw [h c hc] at hn; cases hn

theorem varTable_variable (s : Scope) (n : String) : ofVariable (s.varTable n) = true := by
  unfold ofVariable Scope.varTable
  simp only [String.toList_append]
  rfl

private theorem tableOf_variable {s : Scope} (h : s.Held) (n : String) (t : Ty) : ofVariable (s.tableOf n t) = true := by
  unfold Scope.tableOf
  dsimp only
  split
  · rename_i v hv
    exact h v (List.mem_filter.1 (List.mem_of_find?_eq_some hv)).1
  · exact varTable_variable ..

private theorem setOf_variables {s : Scope} (hs : s.Held) {declared : Bool} {names : List String} {q : Stmt} :
    Yields (fun x => x.2.Held ∧ SetsVariables (x.1.map Original.command)) (s.setOf declared names q) := by
  intro x h
  unfold Scope.setOf at h
  dsimp only at h
  split at h
  · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
  obtain ⟨types, -, h⟩ := bind_ok.1 h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  have new : ∀ v ∈ (names.zip types).map (fun (n, t) => (⟨n, t, s.tableOf n t⟩ : ScopeVar)), ofVariable v.table = true := fun v hv => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hv
    exact tableOf_variable hs _ _
  refine ⟨?_, fun c hc n hn => ?_⟩
  · split
    · intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · exact new v hv
      · exact hs v (List.mem_filter.1 hv).1
    · exact hs
  · dsimp only at hc
    split at hc
    · obtain ⟨_, hm, rfl⟩ := List.mem_map.1 hc
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
      cases List.mem_singleton.1 (show n ∈ [y.1.table] from hn)
      exact new y.1 (List.of_mem_zip hy).1
    cases List.mem_singleton.1 hc
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (show n ∈ ((names.zip types).map (fun (n, t) => (⟨n, t, s.tableOf n t⟩ : ScopeVar))).map (fun v : ScopeVar => v.table) from hn)
    exact new v hv

private theorem refilled_plain {s : Scope} {columns : List String} {r : RawStmt} {cs : V (List Command × Scope)} (hc : Yields (Unvaried s) cs) : Yields (Unvaried s) (s.refilled columns r cs) := by
  intro z h
  unfold Scope.refilled at h
  split at h
  · split at h
    · cases h
    obtain ⟨y, h1, h⟩ := bind_ok.1 h
    have := hc y h1
    split at h
    · split at h
      · split at h
        · cases h; exact ⟨this.1, setless_cons rfl (setless_cons rfl setless_nil)⟩
        · cases h
      · cases h
    · cases h
  · cases h

private theorem unzoned_held {s : Scope} (h : s.Held) : s.unzoned.Held := fun v hv => h v (Scope.unzoned_vars s ▸ hv)

private theorem inZone_held {s : Scope} (h : s.Held) (z : ZoneSet) : (s.inZone z).Held := by unfold Scope.inZone; exact unzoned_held h

private theorem steps_variables {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {read : Msg → V (RawStmt × List (Col × String))} (hs : s.Held) :
    Yields (fun x => x.2.Held ∧ SetsVariables (x.1.map Original.command)) (it.steps env s m read) := by
  have plain : ∀ {a b : List Command} {y : List Command × Scope} {s' : Scope}, Unvaried s y → (∀ c ∈ a, c.idle = true) → (∀ c ∈ b, c.idle = true) → s'.vars = y.2.vars →
      s'.Held ∧ SetsVariables (((a ++ y.1 ++ b).map Original.other).map Original.command) := fun h ha hb e => by
    rw [commandsOf_other]
    exact ⟨fun v hv => hs v (h.1 ▸ e ▸ hv), setless_variables (setless_append (setless_append (setless_idle ha) h.2) (setless_idle hb))⟩
  intro x h
  unfold Script.Item.steps at h
  dsimp only at h
  split at h
  · split at h
    · exact setOf_variables hs x h
    · cases h
  · cases h
    exact ⟨by dsimp only; split <;> exact hs, nofun⟩
  · cases h; exact ⟨hs, nofun⟩
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, h1, h⟩ := bind_ok.1 h
    cases h
    obtain ⟨_, _, _, _, _, rfl⟩ := await_ok h1
    exact ⟨hs, nofun⟩
  · split at h
    · cases h; exact ⟨hs, nofun⟩
    · obtain ⟨os, h1, h⟩ := bind_ok.1 h
      obtain ⟨ss, h2, rfl⟩ := map_ok.1 h1
      cases h
      refine ⟨hs, setless_variables fun c hc => ?_⟩
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hc
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 ho
      rfl
    · obtain ⟨os, h1, h⟩ := bind_ok.1 h
      obtain ⟨bs, h2, e⟩ := map_ok.1 h1
      unfold Scope.backs at h2
      split at h2
      · cases h2
        cases h
        subst e
        refine ⟨hs, setless_variables fun c hc => ?_⟩
        obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hc
        rcases List.mem_append.1 ho with ho | ho
        · obtain ⟨y, -, rfl⟩ := List.mem_map.1 ho; rfl
        · obtain ⟨y, h3, rfl⟩ := List.mem_map.1 ho
          obtain ⟨q, rfl⟩ := keyChecks_asks h3
          rfl
      · cases h2
    · cases h
  · cases h; exact ⟨inZone_held hs _, nofun⟩
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    unfold Scope.holdZone at h
    dsimp only at h
    split at h
    · split at h
      · cases h
      · cases h
        refine ⟨inZone_held (fun v hv => ?_) _, fun c hc n hn => ?_⟩
        · rcases List.mem_cons.1 hv with rfl | hv
          · exact varTable_variable ..
          · exact hs v (List.mem_filter.1 hv).1
        · cases List.mem_singleton.1 hc
          cases List.mem_singleton.1 (show n ∈ [s.varTable zoneVariable] from hn)
          exact varTable_variable ..
    · cases h
  · obtain ⟨⟨r, joined⟩, _, h⟩ := bind_ok.1 h
    obtain ⟨y, h1, h⟩ := bind_ok.1 h
    obtain ⟨cs, h2, h⟩ := bind_ok.1 h
    cases h
    exact plain (commands_plain y h1) (checks_idle cs h2) keyChecks_idle rfl
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact setOf_variables hs x h
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact setOf_variables hs x h
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact setOf_variables hs x h
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    split at h
    · cases h
    split at h
    · exact setOf_variables hs x h
    · cases h
  · obtain ⟨⟨r, joined⟩, _, h⟩ := bind_ok.1 h
    obtain ⟨y, h1, h⟩ := bind_ok.1 h
    cases h
    exact plain (a := []) (refilled_plain commands_plain y h1) nofun keyChecks_idle rfl
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    split at h
    · cases h; exact ⟨hs, nofun⟩
    · cases h

theorem under_sets {f : String} (o : Original) : (o.under f).command.valued = o.command.valued := by cases o <;> rfl

private theorem behind_variables {s : Scope} {it : Script.Item} {os ws : List Original} (h : it.behind s os = .ok ws) (hs : SetsVariables (os.map Original.command)) :
    SetsVariables (ws.map Original.command) := by
  have under : ∀ (f : String), SetsVariables ((os.map (·.under f)).map Original.command) := fun f c hc n hn => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hc
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hu
    rw [under_sets] at hn
    exact hs _ (List.mem_map_of_mem ho) n hn
  unfold Script.Item.behind at h
  split at h
  · cases h; exact hs
  split at h
  · cases h
  rename_i v _
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
    intro c hc n hn
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hc
    obtain ⟨u, hu, ho⟩ := List.mem_flatMap.1 ho
    have hu' := hs _ (List.mem_map_of_mem hu)
    cases u with
    | set a =>
      dsimp only at ho
      unfold Scope.declaresUnder at ho
      repeat' split at ho
      all_goals (simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; first | (subst ho; exact hu' n hn) | (rcases ho with rfl | rfl <;> exact hu' n hn))
    | setIf f a => cases List.mem_singleton.1 ho; exact hu' n (under_sets (.setIf f a) ▸ hn)
    | other c => cases List.mem_singleton.1 ho; exact hu' n (under_sets (.other c) ▸ hn)
  · cases h; exact under _

/-- **A statement gives values to tables of variables only.** -/
theorem item_sets {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} (h : it.read env s m = .ok x) (hs : s.Held) : x.2.Held ∧ SetsVariables x.1 := by
  obtain ⟨os, ds, raw, ws, z, h3, within, undoing, notes, folded, templates, -, -, rfl⟩ := read_passed h
  have h1 := steps_variables hs _ h3.steps
  exact ⟨fun v hv => unzoned_held h1.1 v hv, behind_variables h3.behind h1.2⟩

end Flowtract.GoogleSql.Tree
