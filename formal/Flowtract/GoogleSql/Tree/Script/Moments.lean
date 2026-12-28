import Flowtract.GoogleSql.Tree.Script.Functions

/-!
# Flowtract.GoogleSql.Tree.Script.Moments — the statements of a transaction use one clock

In a transaction some functions give the time at which it began and others the time at which the statement begins (`NowKind`). `Scope.within` holds the kinds that the statements
since BEGIN TRANSACTION have used. Only a statement that begins or ends a transaction opens or closes this list (`item_moments`), so that what `Script.Item.read` refuses
is a second kind anywhere in the transaction. `Translate.step_one_clock` takes this to the scripts of a delivered translation.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

/-- 意味: 文の前に見えるもののうち、トランザクションと既定のタイムゾーンについて分かっていることと、パイプラインのテーブルの名前。初めの 2 つは、それを決める文だけが変え、名前は、どの文も変えない。 -/
def Scope.standing (s : Scope) : Option (List NowKind) × Option ZoneSet × String × List String := (s.within, s.zone, s.target, s.ended)

/-- 意味: `x` が読めたなら、その後に見えるものでも、`Scope.standing` は `w` であること。 -/
def Stays {α : Type} (w : Option (List NowKind) × Option ZoneSet × String × List String) (x : V (α × Scope)) : Prop := ∀ r, x = .ok r → r.2.standing = w

variable {α β : Type} {w : Option (List NowKind) × Option ZoneSet × String × List String}

theorem stays_ok {a : α} {s : Scope} (h : s.standing = w) : Stays w (.ok (a, s) : V (α × Scope)) := fun _ e => by cases e; exact h

theorem stays_pure {a : α} {s : Scope} (h : s.standing = w) : Stays w (pure (a, s) : V (α × Scope)) := stays_ok h

theorem stays_refuse {r : ReadRefusal} : Stays w (refuse r : V (α × Scope)) := nofun

theorem stays_notCovered {a b c : String} : Stays w (notCovered a b c : V (α × Scope)) := nofun

theorem stays_bind {x : V β} {f : β → V (α × Scope)} (h : ∀ b, x = .ok b → Stays w (f b)) : Stays w (x >>= f) := fun r e =>
  let ⟨b, h1, h2⟩ := bind_ok.1 e
  h b h1 r h2

theorem stays_refused {r : ReadRefusal} {f : β → V (α × Scope)} : Stays w (refuse r >>= f) := nofun

theorem stays_uncovered {a b c : String} {f : β → V (α × Scope)} : Stays w (notCovered a b c >>= f) := nofun

theorem stays_ite {c : Prop} [Decidable c] {x y : V (α × Scope)} (hx : Stays w x) (hy : Stays w y) : Stays w (if c then x else y) := by
  split <;> assumption

theorem stays_next {x : V (β × Scope)} {f : β × Scope → V (α × Scope)} (h : Stays w x) (hf : ∀ b, b.2.standing = w → Stays w (f b)) : Stays w (x >>= f) :=
  stays_bind fun b e => hf b (h b e)

theorem relies_standing (s : Scope) (x : ScopeTable) (cols : List String) : (s.relies x cols).standing = s.standing := by
  unfold Scope.relies; split <;> rfl

theorem fades_standing (s : Scope) (n : String) (os : List RawOption) : (s.fades n os).standing = s.standing := by
  unfold Scope.fades; split <;> rfl

theorem unzoned_standing (s : Scope) : s.unzoned.standing = s.standing := by unfold Scope.unzoned; split <;> rfl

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

theorem passOver_standing {s : Scope} {what name : String} {notes : List String} {kind : String} {quiet : Bool} :
    Stays s.standing (s.passOver what name notes kind quiet) := by
  unfold Scope.passOver
  stays

theorem inherited_standing {s : Scope} {what name source : String} {cols : List (String × Ty)} {os : List RawOption} :
    Stays s.standing (s.inherited what name source cols os) := by
  unfold Scope.inherited
  dsimp only
  stays
  all_goals exact relies_standing s _ _

theorem setOptions_standing {s : Scope} {place : Option String} {view : Bool} {name : String} {actions : List RawAction} {quiet : Bool} :
    Stays s.standing (s.setOptions place view name actions quiet) := by
  unfold Scope.setOptions
  dsimp only
  split
  · exact stays_notCovered
  · intro r h
    obtain ⟨_, -, h⟩ := bind_ok.1 (withReasons_ok.1 h).2
    have k := passOver_standing r h
    rw [fades_standing] at k
    exact k

theorem alterOf_standing {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} :
    Stays s.standing (s.alterOf place name quiet actions) := by
  unfold Scope.alterOf
  split
  · stays
  · dsimp only
    stays

theorem begun_standing (s : Scope) (n : String) (os : List RawOption) :
    (if demandsFilter os then { s.fades n os with notes := (s.fades n os).notes ++ [filterNote n] } else s.fades n os).standing = s.standing := by
  split <;> exact fades_standing s n os

theorem createOf_standing {s : Scope} {c : RawTable} : Stays s.standing (s.createOf c) := by
  unfold Scope.createOf
  dsimp only
  repeat' first
    | with_reducible exact stays_notCovered
    | with_reducible exact stays_refuse
    | with_reducible exact stays_uncovered
    | with_reducible exact stays_refused
    | with_reducible exact begun_standing s _ _ ▸ inherited_standing
    | with_reducible refine stays_ok ?_
    | assumption
    | exact begun_standing s _ _
    | with_reducible refine stays_ite ?_ ?_
    | with_reducible refine stays_next ?_ fun _ _ => ?_
    | with_reducible refine stays_bind fun _ _ => ?_
    | split

theorem functionOf_standing {s : Scope} {f : RawFunction} : Stays s.standing (s.functionOf f) := by
  unfold Scope.functionOf
  dsimp only
  stays

theorem commands_standing {s : Scope} {place : Option String} {joined : List (Col × String)} {r : RawStmt} : Stays s.standing (r.commands s place joined) := by
  unfold RawStmt.commands
  split
  case h_7 c =>
    intro r h
    split at h
    · exact passOver_standing (s := { s with copied := s.copied ++ c.source?.toList }) _ h
    split at h
    · obtain ⟨-, -, _, e, -⟩ := Scope.beginOf_ok h; rw [e]; rfl
    obtain ⟨b, h1, rfl⟩ := map_ok.1 h
    exact createOf_standing b h1
  case h_8 => exact functionOf_standing
  case h_11 => exact stays_notCovered
  case h_12 =>
    dsimp only
    stays
    all_goals exact passOver_standing
  case h_13 =>
    split
    · exact setOptions_standing
    · split
      · exact stays_notCovered
      · split
        · exact stays_notCovered
        · intro r h
          obtain ⟨b, h1, rfl⟩ := map_ok.1 h
          exact alterOf_standing b h1
  case h_14 => exact setOptions_standing
  all_goals
    stays
    all_goals first
      | exact relies_standing s _ _
      | (dsimp only; split <;> exact stays_ok (relies_standing s _ _))

theorem steps_within {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {read : Msg → V (RawStmt × List (Col × String))} (hk : ∀ b u, it.kind ≠ .transaction b u) :
    ∀ r, it.steps env s m read = .ok r → r.2.within = s.within := fun _ h => by
  obtain ⟨_, _, y, h1, h2⟩ | ⟨_, h1⟩ := steps_from h
  · rw [h2]; exact congrArg Prod.fst (commands_standing y h1)
  · exact h1 hk

theorem item_target {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) : r.2.target = s.target := by
  obtain ⟨_, _, _, _, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  have h1 : z.2.target = s.target := by
    obtain ⟨_, _, y, h1, h2⟩ | ⟨h1, -⟩ := steps_from p.steps
    · exact h2 ▸ congrArg (·.2.2.1) (commands_standing y h1)
    · exact h1.target
  exact (congrArg (·.2.2.1) (unzoned_standing z.2)).trans h1

/-- **Only the end of a job ends a temporary table** (`Scope.nextJob`): a statement neither adds to the names nor makes one of them usable again.

意味: 文を読んだ後も、前のジョブとともに終わったテーブルの一覧は、前と同じである。 -/
theorem item_ended {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) : r.2.ended = s.ended := by
  obtain ⟨_, _, _, _, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  have h1 : z.2.ended = s.ended := by
    obtain ⟨_, _, y, h1, h2⟩ | ⟨h1, -⟩ := steps_from p.steps
    · exact h2 ▸ congrArg (·.2.2.2) (commands_standing y h1)
    · exact h1.ended
  exact (congrArg (·.2.2.2) (unzoned_standing z.2)).trans h1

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
  split at h2
  · cases h2
  cases h2
  obtain ⟨_, _, raw, _, z, h3, rfl⟩ := effect_passed h1
  exact ⟨by simpa using hm, (raw, z.2), h3.steps, by dsimp only; rw [show z.2.unzoned.within = z.2.within from congrArg Prod.fst (unzoned_standing z.2)]⟩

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

/-- **What a statement is, is taken from the answer of the analyzer**, not from its words: a text that a script computes makes no function, and a transaction holds only what BigQuery allows there.

題名: 読めた文が関数か手続きを作るなら、文を切り出したときに、そうと分かっている。トランザクションの中の読めた文は、そこで実行できる文である

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文。例: `EXECUTE IMMEDIATE` の文字列
* `m` — 解析器の答え
* `r` — 読んだ結果 -/
theorem item_expected {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) :
    (makesRoutine m = true → it.body.isSome = true) ∧ (s.within.isSome = true → allowedInside m = true) := by
  unfold Script.Item.read at h
  replace h := (withReasons_ok.1 h).2
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨y, -, h2⟩ := bind_ok.1 h
  split at h2
  · cases h2
  rename_i h3
  have h3 := (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 h3).2).2
  unfold Script.Item.overlooked? at h3
  split at h3
  · cases h3
  rename_i h4
  split at h3
  · cases h3
  rename_i h5
  constructor
  · intro hm
    cases hb : it.body with
    | some _ => rfl
    | none => exact absurd (by rw [hb, hm]; rfl) h4
  · intro hw
    cases ha : allowedInside m with
    | true => rfl
    | false => exact absurd (by rw [hw, ha]; rfl) h5

end Flowtract.GoogleSql.Tree
