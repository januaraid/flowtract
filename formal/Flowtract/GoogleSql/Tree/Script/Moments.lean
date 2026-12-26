import Flowtract.GoogleSql.Tree.Script.Functions

/-!
# Flowtract.GoogleSql.Tree.Script.Moments — the statements of a transaction use one clock

In a transaction some functions give the time at which it began and others the time at which the statement begins (`NowKind`). `Scope.within` holds the kinds that the statements
since BEGIN TRANSACTION have used. Only a statement that begins or ends a transaction opens or closes this list (`item_moments`), so that what `Script.Item.read` refuses
is a second kind anywhere in the transaction. `Translate.step_one_clock` takes this to the scripts of a delivered translation.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

/-- 意味: `x` が読めたなら、その後に見えるものでも、トランザクションについて分かっていることは `w` であること。 -/
def Stays {α : Type} (w : Option (List NowKind)) (x : V (α × Scope)) : Prop := ∀ r, x = .ok r → r.2.within = w

variable {α β : Type} {w : Option (List NowKind)}

theorem stays_ok {a : α} {s : Scope} (h : s.within = w) : Stays w (.ok (a, s) : V (α × Scope)) := fun _ e => by cases e; exact h

theorem stays_pure {a : α} {s : Scope} (h : s.within = w) : Stays w (pure (a, s) : V (α × Scope)) := stays_ok h

theorem stays_refuse {r : ReadRefusal} : Stays w (refuse r : V (α × Scope)) := nofun

theorem stays_notCovered {a b c : String} : Stays w (notCovered a b c : V (α × Scope)) := nofun

theorem stays_bind {x : V β} {f : β → V (α × Scope)} (h : ∀ b, x = .ok b → Stays w (f b)) : Stays w (x >>= f) := fun r e =>
  let ⟨b, h1, h2⟩ := bind_ok.1 e
  h b h1 r h2

theorem stays_refused {r : ReadRefusal} {f : β → V (α × Scope)} : Stays w (refuse r >>= f) := nofun

theorem stays_uncovered {a b c : String} {f : β → V (α × Scope)} : Stays w (notCovered a b c >>= f) := nofun

theorem stays_ite {c : Prop} [Decidable c] {x y : V (α × Scope)} (hx : Stays w x) (hy : Stays w y) : Stays w (if c then x else y) := by
  split <;> assumption

theorem stays_next {x : V (β × Scope)} {f : β × Scope → V (α × Scope)} (h : Stays w x) (hf : ∀ b, b.2.within = w → Stays w (f b)) : Stays w (x >>= f) :=
  stays_bind fun b e => hf b (h b e)

theorem relies_within (s : Scope) (x : ScopeTable) (cols : List String) : (s.relies x cols).within = s.within := by
  unfold Scope.relies; split <;> rfl

theorem fades_within (s : Scope) (n : String) (os : List RawOption) : (s.fades n os).within = s.within := by
  unfold Scope.fades; split <;> rfl

theorem unzoned_within (s : Scope) : s.unzoned.within = s.within := by unfold Scope.unzoned; split <;> rfl

/-- Reads through the steps of a `do` block up to the scopes it gives. -/
macro "stays" : tactic => `(tactic| repeat' first
  | with_reducible exact stays_notCovered
  | with_reducible exact stays_refuse
  | with_reducible exact stays_uncovered
  | with_reducible exact stays_refused
  | with_reducible refine stays_ok ?_
  | with_reducible exact stays_pure rfl
  | assumption
  | rfl
  | with_reducible refine stays_ite ?_ ?_
  | with_reducible refine stays_bind fun _ _ => ?_
  | split)

theorem passOver_within {s : Scope} {what name : String} {notes : List String} {kind : String} {quiet : Bool} :
    Stays s.within (s.passOver what name notes kind quiet) := by
  unfold Scope.passOver
  stays

theorem inherited_within {s : Scope} {what name source : String} {cols : List (String × Ty)} {os : List RawOption} :
    Stays s.within (s.inherited what name source cols os) := by
  unfold Scope.inherited
  dsimp only
  stays
  all_goals exact relies_within s _ _

theorem setOptions_within {s : Scope} {place : Option String} {view : Bool} {name : String} {actions : List RawAction} {quiet : Bool} :
    Stays s.within (s.setOptions place view name actions quiet) := by
  unfold Scope.setOptions
  dsimp only
  split
  · exact stays_notCovered
  · intro r h
    obtain ⟨_, -, h⟩ := bind_ok.1 (withReasons_ok.1 h).2
    exact fades_within s name _ ▸ passOver_within r h

theorem alterOf_within {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} :
    Stays s.within (s.alterOf place name quiet actions) := by
  unfold Scope.alterOf
  split
  · stays
  · dsimp only
    stays

theorem setOf_within {s : Scope} {declared : Bool} {names : List String} {q : Stmt} : Stays s.within (s.setOf declared names q) := by
  unfold Scope.setOf
  dsimp only
  stays

theorem holdZone_within {s : Scope} {q : Stmt} : Stays s.within (s.holdZone q) := by
  unfold Scope.holdZone
  dsimp only
  split
  · split
    · exact stays_notCovered
    · refine stays_ok ?_
      unfold Scope.inZone
      rw [unzoned_within]
  · exact stays_refuse

theorem begun_within (s : Scope) (n : String) (os : List RawOption) :
    (if demandsFilter os then { s.fades n os with notes := (s.fades n os).notes ++ [filterNote n] } else s.fades n os).within = s.within := by
  split <;> exact fades_within s n os

theorem createOf_within {s : Scope} {c : RawTable} : Stays s.within (s.createOf c) := by
  unfold Scope.createOf
  dsimp only
  repeat' first
    | with_reducible exact stays_notCovered
    | with_reducible exact stays_refuse
    | with_reducible exact stays_uncovered
    | with_reducible exact stays_refused
    | with_reducible exact begun_within s _ _ ▸ inherited_within
    | with_reducible refine stays_ok ?_
    | assumption
    | exact begun_within s _ _
    | with_reducible refine stays_ite ?_ ?_
    | with_reducible refine stays_next ?_ fun _ _ => ?_
    | with_reducible refine stays_bind fun _ _ => ?_
    | split

theorem functionOf_within {s : Scope} {f : RawFunction} : Stays s.within (s.functionOf f) := by
  unfold Scope.functionOf
  dsimp only
  stays

theorem commands_within {s : Scope} {place : Option String} {joined : List (Col × String)} {r : RawStmt} : Stays s.within (r.commands s place joined) := by
  unfold RawStmt.commands
  split
  case h_7 =>
    intro r h
    obtain ⟨b, h1, rfl⟩ := map_ok.1 h
    exact createOf_within b h1
  case h_8 => exact functionOf_within
  case h_11 => exact stays_notCovered
  case h_12 =>
    dsimp only
    stays
    all_goals exact passOver_within
  case h_13 =>
    split
    · exact setOptions_within
    · split
      · exact stays_notCovered
      · intro r h
        obtain ⟨b, h1, rfl⟩ := map_ok.1 h
        exact alterOf_within b h1
  case h_14 => exact setOptions_within
  all_goals
    stays
    all_goals first
      | exact relies_within s _ _
      | (dsimp only; split <;> exact stays_ok (relies_within s _ _))

theorem await_within {s : Scope} {k n : Nat} {q : Stmt} {x : Scope} (h : s.await k n q = .ok x) : x.within = s.within := by
  unfold Scope.await at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h <;> cases h
      rfl

theorem steps_within {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {read : Msg → V (RawStmt × List (Col × String))} (hk : ∀ b u, it.kind ≠ .transaction b u) :
    Stays s.within (it.steps env s m read) := by
  unfold Script.Item.steps
  dsimp only
  split
  · split
    · exact setOf_within
    · exact stays_refuse
  · refine stays_ok ?_
    split <;> rfl
  · exact stays_ok rfl
  · exact stays_bind fun _ _ => stays_bind fun _ _ => stays_bind fun _ hx => stays_ok (await_within hx)
  · rename_i h; exact absurd h (hk _ _)
  · refine stays_ok ?_
    unfold Scope.inZone
    rw [unzoned_within]
  · exact stays_bind fun _ _ => stays_bind fun _ _ => holdZone_within
  · refine stays_bind fun a _ => stays_bind fun b hb => ?_
    split
    · exact stays_bind fun _ _ r e => by cases e; exact commands_within b hb
    · intro r e; cases e; exact commands_within b hb
  · exact stays_bind fun _ _ => stays_bind fun _ _ => setOf_within
  · exact stays_bind fun _ _ => stays_bind fun _ _ => setOf_within
  · exact stays_bind fun _ _ => stays_bind fun _ _ => stays_bind fun _ _ => setOf_within
  · refine stays_bind fun _ _ => stays_bind fun _ _ => ?_
    split
    · exact setOf_within
    · exact stays_notCovered

private theorem single {l : List NowKind} (h : l.length ≤ 1) : ∀ a ∈ l, ∀ b ∈ l, a = b := by
  match l with
  | [] => exact nofun
  | [c] => exact fun a ha b hb => (List.mem_singleton.1 ha).trans (List.mem_singleton.1 hb).symm
  | _ :: _ :: _ => simp at h

/-- What `Script.Item.read` leaves of the transaction, from what the steps of the statement leave. -/
private theorem read_steps {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) :
    (s.momentsAfter m).any (·.length > 1) = false ∧
      ∃ x, it.steps env s m (it.raw env s) = .ok x ∧ r.2.within = x.2.within.map fun _ => (s.momentsAfter m).getD [] := by
  unfold Script.Item.read at h
  replace h := (withReasons_ok.1 h).2
  split at h
  · cases h
  split at h
  · cases h
  rename_i hm
  split at h
  · cases h
  obtain ⟨y, h1, h2⟩ := bind_ok.1 h
  obtain ⟨os, ds, z, p, rfl⟩ := effect_passed h1
  split at h2
  · cases h2
  cases h2
  exact ⟨by simpa using hm, z, p.steps, by rw [← unzoned_within z.2]⟩

/-- 意味: 文の答え `m` が使う、現在の時刻の種類。文から呼ぶ、スクリプトの関数の本体の中のものも入る。 -/
def Scope.clocks (s : Scope) (m : Msg) : List NowKind := nowKinds (inlined s.funs m)

/-- **In a transaction, a statement that was read uses no clock but the one the transaction has used so far**, and what it uses is remembered.

題名: トランザクションの中の読めた文は、それまでの文と合わせて 1 種類の現在の時刻しか使わず、それまでの文とその文が使った種類は、トランザクションを終える文まで残る

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `r` — 読んだ結果
* `l` — それまでの文が使った、現在の時刻の種類 -/
theorem item_moments {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) {l : List NowKind}
    (hl : s.within = some l) :
    (∀ a ∈ l ++ s.clocks m, ∀ b ∈ l ++ s.clocks m, a = b) ∧
      ((∀ b u, it.kind ≠ .transaction b u) → ∃ l', r.2.within = some l' ∧ (∀ a ∈ l', ∀ b ∈ l', a = b) ∧ ∀ a ∈ l ++ s.clocks m, a ∈ l') := by
  obtain ⟨h1, x, h2, h3⟩ := read_steps h
  have hm : s.momentsAfter m = some (l ++ s.clocks m).eraseDups := by unfold Scope.momentsAfter Scope.clocks; rw [hl]; rfl
  rw [hm] at h1 h3
  have h1 : (l ++ s.clocks m).eraseDups.length ≤ 1 := by simpa using h1
  have one := single h1
  exact ⟨fun a ha b hb => one a (List.mem_eraseDups.2 ha) b (List.mem_eraseDups.2 hb),
    fun hk => ⟨_, by rw [h3, steps_within hk x h2, hl]; rfl, one, fun a ha => List.mem_eraseDups.2 ha⟩⟩

/-- 題名: トランザクションを始める文の後は、トランザクションの中で、それまでに使った現在の時刻は、多くても 1 種類である

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文。例: `BEGIN TRANSACTION`
* `m` — 解析器の答え
* `r` — 読んだ結果
* `u` — `ROLLBACK` で終わるなら、元に戻すテーブル -/
theorem item_begins {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) {u : Option (List String)} (hk : it.kind = .transaction true u) :
    ∃ l, r.2.within = some l ∧ ∀ a ∈ l, ∀ b ∈ l, a = b := by
  obtain ⟨h1, x, h2, h3⟩ := read_steps h
  unfold Script.Item.steps at h2
  rw [hk] at h2
  have hw : x.2.within = some [] := by
    dsimp only at h2
    split at h2 <;> obtain ⟨_, -, h2⟩ := bind_ok.1 h2 <;> cases h2 <;> rfl
  rw [hw] at h3
  refine ⟨_, h3, single ?_⟩
  cases hm : s.momentsAfter m with
  | none => exact Nat.zero_le _
  | some l => rw [hm] at h1; simpa using h1

end Flowtract.GoogleSql.Tree
