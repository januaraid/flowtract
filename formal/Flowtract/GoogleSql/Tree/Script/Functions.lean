import Flowtract.GoogleSql.Tree.Script.Notes

/-!
# Flowtract.GoogleSql.Tree.Script.Functions — where the functions of a script come from

A call of a function of the scope is replaced by its body (`Scope.readable`, `raw_written`). `item_functions` says where such a function can come from: a statement of the
script that creates it, and nothing else. `Translate.step_called` takes this to the scripts of a delivered translation.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

/-- 意味: `x` が読めたなら、その後に見える関数は、どれも `l` にあること。 -/
def Draws {α : Type} (l : List (ScopeFun ⊕ ScopeTemplate)) (x : V (α × Scope)) : Prop := ∀ r, x = .ok r → r.2.readables ⊆ l

variable {α β : Type} {l : List (ScopeFun ⊕ ScopeTemplate)}

theorem functions_of {a b : List (ScopeFun ⊕ ScopeTemplate)} (h : a = b) : a ⊆ b := h ▸ fun _ h => h

theorem draws_ok {a : α} {s : Scope} (h : s.readables ⊆ l) : Draws l (.ok (a, s) : V (α × Scope)) := fun _ e => by cases e; exact h

theorem Draws.mono {l' : List (ScopeFun ⊕ ScopeTemplate)} {x : V (α × Scope)} (h : l' ⊆ l) (hx : Draws l' x) : Draws l x := fun r e _ hg => h (hx r e hg)

theorem draws_refuse {r : ReadRefusal} : Draws l (refuse r : V (α × Scope)) := nofun

theorem draws_notCovered {a b c : String} : Draws l (notCovered a b c : V (α × Scope)) := nofun

theorem draws_bind {x : V β} {f : β → V (α × Scope)} (h : ∀ b, x = .ok b → Draws l (f b)) : Draws l (x >>= f) := fun r e =>
  let ⟨b, h1, h2⟩ := bind_ok.1 e
  h b h1 r h2

theorem draws_refused {r : ReadRefusal} {f : β → V (α × Scope)} : Draws l (refuse r >>= f) := nofun

theorem draws_uncovered {a b c : String} {f : β → V (α × Scope)} : Draws l (notCovered a b c >>= f) := nofun

theorem draws_ite {c : Prop} [Decidable c] {x y : V (α × Scope)} (hx : Draws l x) (hy : Draws l y) : Draws l (if c then x else y) := by
  split <;> assumption

theorem draws_next {x : V (β × Scope)} {f : β × Scope → V (α × Scope)} (h : Draws l x) (hf : ∀ b, b.2.readables ⊆ l → Draws l (f b)) : Draws l (x >>= f) :=
  draws_bind fun b e => hf b (h b e)

theorem draws_withReasons {rs : List ReadRefusal} {x : V (α × Scope)} (h : Draws l x) : Draws l (withReasons rs x) := fun r e => h r (withReasons_ok.1 e).2

theorem relies_functions (s : Scope) (x : ScopeTable) (cols : List String) : (s.relies x cols).readables = s.readables := by
  unfold Scope.relies; split <;> rfl

theorem fades_functions (s : Scope) (n : String) (os : List RawOption) : (s.fades n os).readables = s.readables := by
  unfold Scope.fades; split <;> rfl

theorem unzoned_functions (s : Scope) : s.unzoned.readables = s.readables := by unfold Scope.unzoned; split <;> rfl

/-- Reads through the steps of a `do` block up to the scopes it gives. -/
macro "draws" : tactic => `(tactic| repeat' first
  | with_reducible exact draws_notCovered
  | with_reducible exact draws_refuse
  | with_reducible exact draws_uncovered
  | with_reducible exact draws_refused
  | with_reducible refine draws_ok ?_
  | assumption
  | exact fun _ h => h
  | with_reducible refine draws_ite ?_ ?_
  | with_reducible refine draws_bind fun _ _ => ?_
  | split)

theorem passOver_functions {s : Scope} {what name : String} {notes : List String} {kind : String} {quiet : Bool} :
    Draws s.readables (s.passOver what name notes kind quiet) := by
  unfold Scope.passOver
  draws

theorem inherited_functions {s : Scope} {what name source : String} {cols : List (String × Ty)} {os : List RawOption} :
    Draws s.readables (s.inherited what name source cols os) := by
  unfold Scope.inherited
  dsimp only
  draws
  all_goals exact functions_of (relies_functions s _ _)

theorem setOptions_functions {s : Scope} {place : Option String} {view : Bool} {name : String} {actions : List RawAction} {quiet : Bool} :
    Draws s.readables (s.setOptions place view name actions quiet) := by
  unfold Scope.setOptions
  dsimp only
  split
  · exact draws_notCovered
  · refine draws_withReasons (draws_bind fun _ _ => ?_)
    intro r h
    have k := passOver_functions r h
    rw [fades_functions] at k
    exact k

theorem alterOf_functions {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} : Draws s.readables (s.alterOf place name quiet actions) := by
  unfold Scope.alterOf
  split
  · draws
  · dsimp only
    draws

theorem setOf_functions {s : Scope} {declared : Bool} {names : List String} {q : Stmt} : Draws s.readables (s.setOf declared names q) := by
  unfold Scope.setOf
  dsimp only
  draws

theorem holdZone_functions {s : Scope} {q : Stmt} : Draws s.readables (s.holdZone q) := by
  unfold Scope.holdZone
  dsimp only
  split
  · split
    · exact draws_notCovered
    · refine draws_ok ?_
      unfold Scope.inZone
      rw [unzoned_functions]
      exact fun _ h => h
  · exact draws_refuse

theorem begun_functions (s : Scope) (n : String) (os : List RawOption) :
    (if demandsFilter os then { s.fades n os with notes := (s.fades n os).notes ++ [filterNote n] } else s.fades n os).readables = s.readables := by
  split <;> exact fades_functions s n os

theorem createOf_functions {s : Scope} {c : RawTable} : Draws s.readables (s.createOf c) := by
  unfold Scope.createOf
  dsimp only
  repeat' first
    | with_reducible exact draws_notCovered
    | with_reducible exact draws_refuse
    | with_reducible exact draws_uncovered
    | with_reducible exact draws_refused
    | with_reducible exact Draws.mono (functions_of (begun_functions s _ _)) inherited_functions
    | with_reducible refine draws_ok ?_
    | assumption
    | exact functions_of (begun_functions s _ _)
    | with_reducible refine draws_ite ?_ ?_
    | with_reducible refine draws_next ?_ fun _ _ => ?_
    | with_reducible refine draws_bind fun _ _ => ?_
    | split

/-- 意味: スクリプトの関数 `g` が、CREATE FUNCTION の文の写し `f` の言うとおりのものであること。名前、引数の名前の並び、結果の型、本体が、文にあるものである。本体は、解析器が型を決めた
関数では式で、解析器が本体を展開する関数では、答えの述べる文字列である。後者の結果の型は、書かれているときだけある。 -/
def Defines (f : RawFunction) (g : ScopeFun ⊕ ScopeTemplate) : Prop :=
  let ((_, path, _), stated, type, names, _, _, _, code, body, _) := f
  match g with
  | .inl g => g.name = pathName path ∧ g.type = type ∧ (∃ types, g.params = names.zip types) ∧ ∃ e, body = some e ∧ g.body = e.msg
  | .inr g => g.name = pathName path ∧ g.type = (if stated = some true then some type else none) ∧ (∃ types, g.params = names.zip types) ∧ code = some g.code

/-- 意味: `x` が読めたなら、その後に見える関数は、どれも `l` にあるか、`P` を満たすこと。 -/
def Gains {α : Type} (l : List (ScopeFun ⊕ ScopeTemplate)) (P : ScopeFun ⊕ ScopeTemplate → Prop) (x : V (α × Scope)) : Prop := ∀ r, x = .ok r → ∀ g ∈ r.2.readables, g ∈ l ∨ P g

theorem Draws.gains {x : V (α × Scope)} {P : ScopeFun ⊕ ScopeTemplate → Prop} (h : Draws l x) : Gains l P x := fun r e _ hg => .inl (h r e hg)

theorem gains_bind {x : V β} {P : ScopeFun ⊕ ScopeTemplate → Prop} {f : β → V (α × Scope)} (h : ∀ b, x = .ok b → Gains l P (f b)) : Gains l P (x >>= f) := fun r e =>
  let ⟨b, h1, h2⟩ := bind_ok.1 e
  h b h1 r h2

theorem gains_ite {P : ScopeFun ⊕ ScopeTemplate → Prop} {c : Prop} [Decidable c] {x y : V (α × Scope)} (hx : Gains l P x) (hy : Gains l P y) : Gains l P (if c then x else y) := by
  split <;> assumption

theorem mem_readables {s : Scope} {x : ScopeFun ⊕ ScopeTemplate} : x ∈ s.readables ↔ (∃ g ∈ s.funs, .inl g = x) ∨ ∃ g ∈ s.templates, .inr g = x := by
  unfold Scope.readables; rw [List.mem_append, List.mem_map, List.mem_map]

theorem functionOf_functions {s : Scope} {f : RawFunction} : Gains s.readables (Defines f) (s.functionOf f) := by
  have kept : ∀ {n : String} {g : ScopeFun}, g ∈ s.funs.filter (fun g => !sameName g.name n) → .inl g ∈ s.readables := fun h =>
    mem_readables.2 (.inl ⟨_, (List.mem_filter.1 h).1, rfl⟩)
  have stays : ∀ {g : ScopeTemplate}, g ∈ s.templates → .inr g ∈ s.readables := fun h => mem_readables.2 (.inr ⟨_, h, rfl⟩)
  unfold Scope.functionOf
  dsimp only
  repeat' first
    | with_reducible exact Draws.gains draws_notCovered
    | with_reducible exact Draws.gains draws_refuse
    | with_reducible exact Draws.gains draws_uncovered
    | with_reducible exact Draws.gains draws_refused
    | with_reducible refine gains_ite ?_ ?_
    | with_reducible refine gains_bind fun _ _ => ?_
    | split
  all_goals
    intro r e g hg
    cases e
    rcases mem_readables.1 hg with ⟨g, hx, rfl⟩ | ⟨g, hx, rfl⟩
    all_goals first
    | exact .inl (kept hx)
    | exact .inl (stays hx)
    | rcases List.mem_cons.1 hx with rfl | hx
      · first
        | exact .inr ⟨rfl, rfl, ⟨_, rfl⟩, _, by assumption, rfl⟩
        | exact .inr (by obtain ⟨a, b, c, d⟩ := template?_some (by assumption); exact ⟨a, c, b, d⟩)
      · first
        | exact .inl (kept hx)
        | exact .inl (stays (List.mem_filter.1 hx).1)

theorem commands_functions {s : Scope} {place : Option String} {joined : List (Col × String)} {r : RawStmt} :
    Gains s.readables (fun g => ∃ f, r = .function f ∧ Defines f g) (r.commands s place joined) := by
  have rest (h : ∀ f, r ≠ .function f) : Draws s.readables (r.commands s place joined) := by
    unfold RawStmt.commands
    split
    case h_7 c =>
      intro r h
      split at h
      · exact passOver_functions (s := { s with copied := s.copied ++ c.source?.toList }) _ h
      split at h
      · obtain ⟨-, -, _, e, -⟩ := Scope.beginOf_ok h; rw [e]; exact fun _ hx => hx
      obtain ⟨b, h1, rfl⟩ := map_ok.1 h
      exact createOf_functions b h1
    case h_8 => exact absurd rfl (h _)
    case h_11 => exact draws_notCovered
    case h_12 =>
      dsimp only
      draws
      all_goals exact passOver_functions
    case h_13 =>
      split
      · exact setOptions_functions
      · split
        · exact draws_notCovered
        · split
          · exact draws_notCovered
          · intro r h
            obtain ⟨b, h1, rfl⟩ := map_ok.1 h
            exact alterOf_functions b h1
    case h_14 => exact setOptions_functions
    all_goals
      draws
      all_goals first
        | exact functions_of (relies_functions s _ _)
        | (dsimp only; split <;> exact draws_ok (functions_of (relies_functions s _ _)))
  cases r with
  | function f => exact fun r h g hg => (functionOf_functions r h g hg).imp id fun h => ⟨f, rfl, h⟩
  | _ => exact Draws.gains (rest nofun)

theorem nextJob_functions (s : Scope) : s.nextJob.readables ⊆ s.readables := fun _ h =>
  mem_readables.2 ((mem_readables.1 h).imp (fun ⟨g, hg, e⟩ => ⟨g, (List.mem_filter.1 hg).1, e⟩) fun ⟨g, hg, e⟩ => ⟨g, (List.mem_filter.1 hg).1, e⟩)

/-- **A function that a script can call was made by a statement of the script.**

題名: 文を読んだ後にスクリプトから呼べる関数は、その前から呼べたものか、その文が作る関数で、名前、引数の名前、結果の型、本体は、その文にあるものである

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文。例: `CREATE TEMP FUNCTION f(x INT64) AS (x + 1)`
* `m` — 解析器の答え
* `r` — 読んだ結果
* `g` — 関数 -/
theorem item_functions {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) :
    ∀ g ∈ r.2.readables, g ∈ s.readables ∨ ∃ st f joined, it.raw env s m = .ok (st, joined) ∧ st.coded env s.target = .function f ∧ Defines f g := by
  obtain ⟨x, h1, he⟩ : ∃ x, it.steps env s m (it.raw env s) = .ok x ∧ r.2.readables ⊆ x.2.readables := by
    obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, -, ht, rfl⟩ := read_passed h
    refine ⟨(raw, z.2), p.steps, unzoned_functions z.2 ▸ fun g hg => ?_⟩
    exact mem_readables.2 ((mem_readables.1 hg).imp id fun ⟨g, hg, e⟩ => ⟨g, ht hg, e⟩)
  suffices hs : Gains s.readables (fun g => ∃ st f joined, it.raw env s m = .ok (st, joined) ∧ st.coded env s.target = .function f ∧ Defines f g) (it.steps env s m (it.raw env s)) from fun g hg => hs x h1 g (he hg)
  unfold Script.Item.steps
  dsimp only
  split
  · split
    · exact setOf_functions.gains
    · exact draws_refuse.gains
  · refine (draws_ok ?_).gains
    split <;> exact fun _ h => h
  · exact (draws_ok fun _ h => h).gains
  · refine (draws_bind fun _ _ => draws_bind fun _ _ => draws_bind fun _ e => draws_ok ?_).gains
    obtain ⟨_, _, _, _, _, rfl⟩ := await_ok e
    exact fun _ h => h
  · split <;> exact gains_bind fun _ _ => (draws_ok fun _ h => h).gains
  · refine (draws_ok ?_).gains
    unfold Scope.inZone
    rw [unzoned_functions]
    exact fun _ h => h
  · exact (draws_bind fun _ _ => draws_bind fun _ _ => holdZone_functions).gains
  · refine gains_bind fun a ha => gains_bind fun b hb => ?_
    obtain ⟨cs, hb, -⟩ := told_commands hb
    have hc : ∀ g ∈ b.2.readables, g ∈ s.readables ∨ ∃ st f joined, it.raw env s m = .ok (st, joined) ∧ st.coded env s.target = .function f ∧ Defines f g := fun g hg =>
      (commands_functions (cs, b.2) hb g hg).imp id fun ⟨f, e, hd⟩ => ⟨a.1, f, a.2, ha, e, hd⟩
    exact gains_bind fun _ _ r e => by cases e; exact hc
  · exact (draws_bind fun _ _ => draws_bind fun _ _ => draws_bind fun _ _ => setOf_functions).gains
  · exact (draws_bind fun _ _ => draws_bind fun _ _ => draws_bind fun _ _ => setOf_functions).gains
  · exact (draws_bind fun _ _ => draws_bind fun _ _ => draws_bind fun _ _ => draws_bind fun _ _ => setOf_functions).gains
  · refine (draws_bind fun _ _ => draws_bind fun _ _ => ?_).gains
    split
    · exact draws_refuse
    split
    · exact setOf_functions
    · exact draws_notCovered
  · refine gains_bind fun a ha => gains_bind fun b hb => ?_
    obtain ⟨_, _, _, -, e⟩ := refilled_from hb
    exact fun _ e1 g hg => by cases e1; rw [e] at hg; exact .inl hg
  · refine (draws_bind fun _ _ => draws_bind fun _ _ => ?_).gains
    split
    · exact draws_ok fun _ h => h
    · exact draws_refuse

end Flowtract.GoogleSql.Tree
