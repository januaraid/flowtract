import Flowtract.GoogleSql.Tree.Script.Notes
import Flowtract.GoogleSql.Tree.Script.Replace

/-!
# Flowtract.GoogleSql.Tree.Script.Coded — every CREATE statement of a function is kept with its text

An external contract about a function that stays is compared with the statement that makes the function (`Translate.contract_defined`), and what its body reads with what the
pipeline writes (`Translate.contract_reads`). Both look at `Scope.codes`. Here it is proved that reading a statement that makes a function puts the function there, with the
statement as it was written and the names in its body (`item_made`), and that reading the later statements takes nothing away (`item_logged`).
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

/-- 意味: スクリプトがそれまでに作った関数の名前（左）と、関数を作った文の記録（右）を、1 つに並べたもの。 -/
def Scope.log (s : Scope) : List (String ⊕ (String × String × Option BodyNames)) := s.functions.map .inl ++ s.codes.map .inr

theorem log_of {s s' : Scope} (h1 : s'.functions = s.functions) (h2 : s'.codes = s.codes) : s.log ⊆ s'.log := by
  unfold Scope.log; rw [h1, h2]; exact fun _ h => h

theorem unzoned_made (s : Scope) : s.unzoned.functions = s.functions ∧ s.unzoned.codes = s.codes := by unfold Scope.unzoned; split <;> exact ⟨rfl, rfl⟩

theorem fades_made (s : Scope) (n : String) (os : List RawOption) : (s.fades n os).functions = s.functions ∧ (s.fades n os).codes = s.codes := by
  unfold Scope.fades; split <;> exact ⟨rfl, rfl⟩

theorem relies_made (s : Scope) (x : ScopeTable) (cols : List String) : (s.relies x cols).functions = s.functions ∧ (s.relies x cols).codes = s.codes := by
  unfold Scope.relies; split <;> exact ⟨rfl, rfl⟩

theorem inherited_log {s : Scope} {what name source : String} {cols : List (String × Ty)} {os : List RawOption} : LeavesAll Scope.log s.log (s.inherited what name source cols os) := by
  unfold Scope.inherited
  dsimp only
  split
  · exact retains_notCovered
  · split
    · split
      · exact retains_ok (log_of (relies_made s _ _).1 (relies_made s _ _).2)
      · exact retains_refuse
    · split
      · exact retains_notCovered
      · split
        · exact retains_notCovered
        · exact retains_ok (List.Subset.refl _)

theorem passOver_log {s : Scope} {what name : String} {notes : List String} {kind : String} {quiet : Bool} : LeavesAll Scope.log s.log (s.passOver what name notes kind quiet) := by
  unfold Scope.passOver
  retains

theorem setOptions_log {s : Scope} {place : Option String} {view : Bool} {name : String} {actions : List RawAction} {quiet : Bool} :
    LeavesAll Scope.log s.log (s.setOptions place view name actions quiet) := by
  unfold Scope.setOptions
  dsimp only
  split
  · exact retains_notCovered
  · refine fun r h => retains_bind (fun _ _ => ?_) r (withReasons_ok.1 h).2
    intro r h
    have k := passOver_log r h
    exact fun _ hx => k (log_of (fades_made _ _ _).1 (fades_made _ _ _).2 hx)

theorem alterOf_log {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} : LeavesAll Scope.log s.log (s.alterOf place name quiet actions) := by
  unfold Scope.alterOf
  split
  · retains
  · dsimp only
    retains

theorem began_made (s : Scope) (n : String) (os : List RawOption) : s.log ⊆ (s.began n os).log := by
  unfold Scope.began
  dsimp only
  split <;> exact log_of (fades_made _ _ _).1 (fades_made _ _ _).2

theorem createOf_log {s : Scope} {c : RawTable} : LeavesAll Scope.log s.log (s.createOf c) := by
  unfold Scope.createOf
  dsimp only
  repeat' first
    | with_reducible exact retains_notCovered
    | with_reducible exact retains_refuse
    | with_reducible exact retains_uncovered
    | with_reducible exact retains_refused
    | with_reducible exact LeavesAll.mono (began_made s _ _) inherited_log
    | with_reducible refine retains_ok ?_
    | assumption
    | exact fun _ h => began_made s _ _ h
    | with_reducible refine retains_ite ?_ ?_
    | with_reducible refine retains_next ?_ fun _ _ => ?_
    | with_reducible refine retains_bind fun _ _ => ?_
    | split

/-- A statement that makes a function puts exactly its name before those of the functions made before it. -/
theorem functionOf_made {s : Scope} {f : RawFunction} {x : List Command × Scope} (h : s.functionOf f = .ok x) : x.2.functions = pathName f.1.2.1 :: s.functions ∧ x.2.codes = s.codes := by
  have hr : ∀ {α : Type} {r : ReadRefusal} {k : α → V (List Command × Scope)}, Yields (fun x => x.2.functions = pathName f.1.2.1 :: s.functions ∧ x.2.codes = s.codes) ((refuse r : V α) >>= k) :=
    fun _ h => by cases h
  have key : Yields (fun x => x.2.functions = pathName f.1.2.1 :: s.functions ∧ x.2.codes = s.codes) (s.functionOf f) := by
    unfold Scope.functionOf notCovered
    dsimp only
    repeat' first
      | with_reducible refine yields_ite (fun _ => ?_) fun _ => ?_
      | with_reducible exact hr
      | with_reducible refine yields_bind fun _ _ => ?_
      | split
    all_goals
      intro y hy
      cases hy
    all_goals exact ⟨rfl, rfl⟩
  exact key x h

theorem functionOf_log {s : Scope} {f : RawFunction} : LeavesAll Scope.log s.log (s.functionOf f) := fun x h => by
  obtain ⟨h1, h2⟩ := functionOf_made h
  unfold Scope.log; rw [h1, h2]
  exact fun _ hx => List.mem_cons_of_mem _ hx

theorem commands_log {s : Scope} {place : Option String} {joined : List (Col × String)} {r : RawStmt} : LeavesAll Scope.log s.log (r.commands s place joined) := by
  unfold RawStmt.commands
  split
  case h_7 =>
    intro r h
    obtain ⟨b, h1, rfl⟩ := map_ok.1 h
    exact createOf_log b h1
  case h_8 => exact functionOf_log
  case h_11 => exact retains_notCovered
  case h_12 =>
    dsimp only
    retains
    all_goals exact passOver_log
  case h_13 =>
    split
    · exact setOptions_log
    · split
      · exact retains_notCovered
      · split
        · exact retains_notCovered
        · intro r h
          obtain ⟨b, h1, rfl⟩ := map_ok.1 h
          exact alterOf_log b h1
  case h_14 => exact setOptions_log
  all_goals
    retains
    all_goals first
      | exact log_of (relies_made s _ _).1 (relies_made s _ _).2
      | (dsimp only; split <;> exact retains_ok (log_of (relies_made s _ _).1 (relies_made s _ _).2))

theorem inZone_log (s : Scope) (z : ZoneSet) : s.log ⊆ (s.inZone z).log := by
  unfold Scope.inZone; exact log_of (unzoned_made _).1 (unzoned_made _).2

theorem setOf_log {s : Scope} {declared : Bool} {names : List String} {q : Stmt} {x : List Original × Scope} (h : s.setOf declared names q = .ok x) : s.log ⊆ x.2.log := by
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
  split <;> exact fun _ h => h

theorem holdZone_log {s : Scope} {q : Stmt} {x : List Original × Scope} (h : s.holdZone q = .ok x) : s.log ⊆ x.2.log := by
  unfold Scope.holdZone at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · cases h; exact fun _ hx => inZone_log _ _ hx
  · cases h

/-- 意味: 文 `it` が作る関数の名前。`r` は、文の答えを読んだもの。関数を作らない文では「なし」。 -/
def Script.Item.makes? (it : Script.Item) (r : V (RawStmt × List (Col × String))) : Option String :=
  match it.kind, r with
  | .tableFunction name, _ => some name
  | .statement _, .ok (.function f, _) => some (pathName f.1.2.1)
  | _, _ => none

theorem coded_path {env : Env} {f : RawFunction} {n : String} {g : Bool} : ∃ f', ((RawStmt.function f).coded env n).told g = .function f' ∧ f'.1.2.1 = f.1.2.1 := by
  unfold RawStmt.coded
  dsimp only
  split
  · split <;> exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩

/-- What a statement makes is put before the names of the functions, and nothing leaves the names or the kept statements. -/
theorem steps_log {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {read : Msg → V (RawStmt × List (Col × String))} {x : List Original × Scope} (h : it.steps env s m read = .ok x) :
    s.log ⊆ x.2.log ∧ ∀ n, it.makes? (read m) = some n → x.2.functions = n :: s.functions := by
  have same {y : Scope} (h1 : y.functions = s.functions) (h2 : y.codes = s.codes) : s.log ⊆ y.log := log_of h1 h2
  unfold Script.Item.steps at h
  unfold Script.Item.makes?
  dsimp only at h
  split at h <;> rename_i hk <;> simp only [hk]
  · split at h
    · exact ⟨setOf_log h, nofun⟩
    · cases h
  · cases h
    dsimp only
    split <;> exact ⟨same rfl rfl, nofun⟩
  · cases h; exact ⟨same rfl rfl, nofun⟩
  · cases h
    exact ⟨fun _ hx => List.mem_cons_of_mem _ hx, fun _ hn => by cases hn; rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, h1, h⟩ := bind_ok.1 h
    cases h
    obtain ⟨_, _, _, _, _, rfl⟩ := await_ok h1
    exact ⟨same rfl rfl, nofun⟩
  · refine ⟨?_, nofun⟩
    split at h <;>
      (obtain ⟨_, _, h⟩ := bind_ok.1 h
       cases h
       exact same rfl rfl)
  · cases h; exact ⟨inZone_log _ _, nofun⟩
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact ⟨holdZone_log h, nofun⟩
  · obtain ⟨⟨r, joined⟩, h0, h⟩ := bind_ok.1 h
    obtain ⟨y, h1, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    cases h
    refine ⟨commands_log y h1, fun n hn => ?_⟩
    rw [h0] at hn
    cases r with
    | function f =>
      cases hn
      obtain ⟨f', e, h2⟩ := coded_path (env := env) (f := f) (n := s.target) (g := it.guesses)
      dsimp only at h1
      rw [e] at h1
      rw [← h2]
      exact (functionOf_made h1).1
    | _ => cases hn
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact ⟨setOf_log h, nofun⟩
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact ⟨setOf_log h, nofun⟩
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact ⟨setOf_log h, nofun⟩
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    split at h
    · cases h
    · split at h
      · exact ⟨setOf_log h, nofun⟩
      · cases h
  · obtain ⟨⟨r, joined⟩, _, h⟩ := bind_ok.1 h
    obtain ⟨_, h1, h⟩ := bind_ok.1 h
    obtain ⟨_, _, _, hn, e⟩ := refilled_from h1
    cases h
    refine ⟨?_, nofun⟩
    dsimp only
    rw [e]
    exact same rfl rfl
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    split at h
    · cases h; exact ⟨same rfl rfl, nofun⟩
    · cases h

/-- 題名: 関数を作る文を読んだ後には、その関数の名前と、書かれたままの文と、本体に書かれた名前が残り、それまでの文が残したものも、すべて残っている

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `r` — 文がすることと、次の文の前に見えるもの
* `n` — 作る関数の名前 -/
theorem item_made {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) :
    s.log ⊆ r.2.log ∧ ∀ n, it.makes? (it.raw env s m) = some n → n ∈ r.2.functions ∧ (n, it.whole, it.body) ∈ r.2.codes := by
  unfold Script.Item.read at h
  replace h := (withReasons_ok.1 h).2
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨y, h1, h2⟩ := bind_ok.1 h
  obtain ⟨os, ds, raw, ws, z, p, rfl⟩ := effect_passed h1
  split at h2
  · cases h2
  cases h2
  obtain ⟨k1, k2⟩ := steps_log p.steps
  obtain ⟨u1, u2⟩ := unzoned_made z.2
  refine ⟨fun x hx => ?_, fun n hn => ?_⟩
  · have := k1 hx
    unfold Scope.log at this ⊢
    dsimp only at this ⊢
    rw [u1, u2]
    simp only [List.map_append, List.mem_append] at this ⊢
    exact this.imp_right .inr
  · have := k2 n hn
    dsimp only at this ⊢
    rw [u1, this]
    refine ⟨.head _, List.mem_append_left _ ?_⟩
    simp

end Flowtract.GoogleSql.Tree
