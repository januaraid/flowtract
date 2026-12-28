import Flowtract.GoogleSql.Tree.Script.Reference

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceRun — every written script has a run, and runs can be put together

About `Code.Run` alone, without any rewriting:

* `run_some` — however deep a script is followed, there is an outcome; so the meaning is never empty, and a statement about all runs is never true only because there is none.
* `run_deeper` — an outcome other than "still running" stays an outcome when the script is followed deeper.
* `ends_or_forever` — a script has a run that ends, or one that never does.
* `straight_ends` — a script without loops, calls and computed texts always ends.
* `seq_assoc`, `skip_seq`, `seq_skip` — the meaning of a sequence is put together from the meanings of its parts, in whatever way they are grouped.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)

variable {W : World} {R R' : Outcome → Prop} {Q Q' : Memory → Outcome → Prop} {o : Outcome} {β : Type}

/-! ## There is always an outcome -/

theorem answered_some {R : β → Prop} {Q : β → Outcome → Prop} (h : ∀ b, ∃ o, Q b o) : ∃ o, answered R Q o := by
  by_cases hr : ∃ b, R b
  · obtain ⟨b, hb⟩ := hr; obtain ⟨o, ho⟩ := h b; exact ⟨o, .inl ⟨b, hb, ho⟩⟩
  · exact ⟨_, .inr ⟨hr, rfl⟩⟩

theorem andThen_some (h : ∃ o, R o) (hq : ∀ t, ∃ o, Q t o) : ∃ o, andThen R Q o := by
  obtain ⟨o, h⟩ := h
  cases o with
  | on t => obtain ⟨o, h2⟩ := hq t; exact ⟨o, .inl ⟨t, h, h2⟩⟩
  | _ => exact ⟨_, .inr ⟨h, trivial⟩⟩

theorem caught_some (h : ∃ o, R o) (hq : ∀ t, ∃ o, Q t o) : ∃ o, caught R Q o := by
  obtain ⟨o, h⟩ := h
  cases o with
  | failed t => obtain ⟨o, h2⟩ := hq t; exact ⟨o, .inl ⟨t, h, h2⟩⟩
  | _ => exact ⟨_, .inr ⟨h, nofun⟩⟩

theorem turn_some (h : ∃ o, R o) (hq : ∀ t, ∃ o, Q t o) : ∃ o, turn R Q o := by
  obtain ⟨o, h⟩ := h
  cases o with
  | on t => obtain ⟨o, h2⟩ := hq t; exact ⟨o, .inl ⟨t, .inl h, h2⟩⟩
  | again t => obtain ⟨o, h2⟩ := hq t; exact ⟨o, .inl ⟨t, .inr h, h2⟩⟩
  | broke t => exact ⟨_, .inr (.inl ⟨t, h, rfl⟩)⟩
  | _ => exact ⟨_, .inr (.inr ⟨h, trivial⟩)⟩

theorem after_some {f : Memory → Memory} (h : ∃ o, R o) : ∃ o, after f R o := h.elim fun o h => ⟨o.map f, o, h, rfl⟩

theorem withVar_some {x : Var} {m : Memory} (h : ∀ t, ∃ o, Q t o) : ∃ o, withVar Q x m o := after_some (h _)

theorem rounds_some {F : List Value → Memory → Outcome → Prop} (h : ∀ r t, ∃ o, F r t o) : ∀ (l : List (List Value)) (m : Memory), ∃ o, rounds F l m o
  | [], _ => ⟨_, rfl⟩
  | r :: rs, m => turn_some (h r m) (rounds_some h rs)

theorem choice_some {m : Memory} {e : Expr} (h : ∃ o, R o) (h' : ∃ o, R' o) : ∃ o, W.Choice m e R R' o :=
  answered_some fun
    | some true => h
    | some false => h'
    | none => ⟨_, rfl⟩

theorem each_self {α : Type} {F : α → α → Prop} (h : ∀ a, F a a) : ∀ l : List α, Each F l l
  | [] => trivial
  | a :: l => ⟨h a, each_self h l⟩

theorem touched_self (ns : List String) (m : Memory) : Touched ns m m := ⟨m.vars, rfl, each_self (fun _ => ⟨rfl, rfl, fun _ => rfl⟩) _⟩

theorem assigned_some {m : Memory} {ns : List String} : ∀ r, ∃ o, Assigned m ns r o
  | .ok _ => ⟨_, rfl⟩
  | .error _ => ⟨_, m, touched_self ns m, rfl⟩

theorem returns_some {m : Memory} {l : List (String × String)} (h : ∃ o, R o) : ∃ o, W.Returns m l R o := by
  obtain ⟨o, h⟩ := h
  cases o with
  | on t => obtain ⟨o, h2⟩ := answered_some (R := W.Outs m t l) (assigned_some (m := m.back true t) (ns := l.map (·.2))); exact ⟨o, true, .inl ⟨t, .inl h, h2⟩⟩
  | returned t => obtain ⟨o, h2⟩ := answered_some (R := W.Outs m t l) (assigned_some (m := m.back true t) (ns := l.map (·.2))); exact ⟨o, true, .inl ⟨t, .inr h, h2⟩⟩
  | failed t => exact ⟨_, true, .inr (.inl ⟨t, h, rfl⟩)⟩
  | broke t => exact ⟨_, true, .inr (.inr (.inl ⟨t, .inl h, rfl⟩))⟩
  | again t => exact ⟨_, true, .inr (.inr (.inl ⟨t, .inr h, rfl⟩))⟩
  | unknown => exact ⟨_, true, .inr (.inr (.inr ⟨h, trivial⟩))⟩
  | going => exact ⟨_, true, .inr (.inr (.inr ⟨h, trivial⟩))⟩

theorem calls_some {below : Code → Memory → Outcome → Prop} (hb : ∀ p m, ∃ o, below p m o) (m : Memory) (n : String) (as : List Argument) :
    ∃ o, W.Calls below m n as o := by
  by_cases hd : m.depth < depthLimit
  · unfold World.Calls
    cases hp : m.procs.lookup n with
    | none => exact ⟨_, .inr ⟨hd, rfl⟩⟩
    | some p =>
      by_cases hl : p.params.length = as.length
      · simp only [hl, ite_true]
        obtain ⟨o, ho⟩ := answered_some (R := fun r => ∃ M, W.At m M ∧ All (W.Passes M m) (p.params.zip as) r) (Q := fun r o => match r with
          | .ok vs => W.Returns m (givesBack p.params as) (below p.body { m with vars := vs, depth := m.depth + 1 }) o
          | .error _ => o = .failed m) fun
            | .ok _ => returns_some (hb _ _)
            | .error _ => ⟨_, rfl⟩
        exact ⟨o, .inr ⟨hd, ho⟩⟩
      · simp only [hl, ite_false]; exact ⟨_, .inr ⟨hd, rfl⟩⟩
  · exact ⟨_, .inl ⟨by omega, rfl⟩⟩

theorem executes_some {below : Code → Memory → Outcome → Prop} (hb : ∀ p m, ∃ o, below p m o) (m : Memory) (e : Expr) (ns : List String)
    (us : List (Option String × Expr)) : ∃ o, W.Executes below m e ns us o := by
  refine answered_some fun r => ?_
  match r with
  | .error _ => exact ⟨_, rfl⟩
  | .ok (none, _) => exact ⟨_, rfl⟩
  | .ok (some s, vs) =>
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · split
      · exact answered_some fun _ => ⟨_, rfl⟩
      · split
        · exact answered_some assigned_some
        · exact ⟨_, rfl⟩
    · split
      · exact returns_some (hb _ _)
      · exact ⟨_, rfl⟩

theorem step_some {below : Code → Memory → Outcome → Prop} (hb : ∀ p m, ∃ o, below p m o) : ∀ (p : Code) (m : Memory), ∃ o, p.Step W below m o
  | .skip, _ | .function .., _ | .raise _, _ | .leave, _ | .next, _ | .return, _ | .procedure .., _ | .commit, _ => ⟨_, rfl⟩
  | .seq p q, m => andThen_some (step_some hb p m) (step_some hb q)
  | .tables _, _ => answered_some fun _ => ⟨_, rfl⟩
  | .declare ns t v, m => by
    simp only [Code.Step]
    split
    · exact ⟨_, rfl⟩
    · exact answered_some fun
        | .ok _ => ⟨_, rfl⟩
        | .error _ => ⟨_, rfl⟩
  | .set n e, m => by
    simp only [Code.Step]
    split
    · exact ⟨_, rfl⟩
    · exact answered_some fun _ => assigned_some _
  | .fields ns e, m => by
    simp only [Code.Step]
    split
    · exact answered_some assigned_some
    · exact ⟨_, rfl⟩
  | .ifs _ p q, m => choice_some (step_some hb p m) (step_some hb q m)
  | .hold _ _ p, m => answered_some fun
      | .ok _ => withVar_some (step_some hb p)
      | .error _ => ⟨_, rfl⟩
  | .block p, m => after_some (step_some hb p m)
  | .guarded p h, m => after_some (caught_some (after_some (step_some hb p m)) (step_some hb h))
  | .whilst _ p, m => choice_some (turn_some (after_some (step_some hb p m)) (hb _)) ⟨_, rfl⟩
  | .repeats p c, m =>
    have ⟨o, h⟩ := turn_some (after_some (f := Memory.within m.vars.length) (step_some hb p m)) (Q := fun t => W.Choice t c (fun o => o = .on t) (below (.repeats p c) t))
      fun t => choice_some ⟨_, rfl⟩ (hb _ t)
    ⟨o, .inl h⟩
  | .loop p, m => turn_some (after_some (step_some hb p m)) (hb _)
  | .each _ _ p, m => by
    simp only [Code.Step]
    split
    · exact ⟨_, rfl⟩
    · exact answered_some fun
        | .ok l => rounds_some (fun _ _ => withVar_some (step_some hb p)) l m
        | .error _ => ⟨_, rfl⟩
  | .call n as, m => calls_some hb m n as
  | .execute e ns us, m => executes_some hb m e ns us
  | .outside _ _ _ ns, m => answered_some fun
      | .ok _ => ⟨_, rfl⟩
      | .error (some _) => ⟨_, rfl⟩
      | .error none => ⟨_, [], m, touched_self ns m, rfl⟩
  | .start, m => by
    show ∃ o, Started m o
    unfold Started
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, 0, rfl⟩
  | .rollback, m => by
    show ∃ o, RolledBack m o
    unfold RolledBack
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, _, each_self (fun _ => ⟨rfl, rfl, .inl rfl⟩) _, rfl⟩
  | .zone _, m => answered_some fun
      | .ok v => (Classical.em (W.isZone v)).elim (fun h => ⟨_, .inl ⟨h, rfl⟩⟩) fun h => ⟨_, .inr ⟨h, rfl⟩⟩
      | .error _ => ⟨_, rfl⟩

/-- 題名: 書かれたどのスクリプトにも、どこまで追っても、許される終わり方がある

変数:
* `W` — スクリプトの周り
* `n` — 追う深さ
* `p` — 書かれたスクリプト
* `m` — 始まりの状態 -/
theorem run_some (W : World) : ∀ (n : Nat) (p : Code) (m : Memory), ∃ o, p.Run W n m o
  | 0, p, m => step_some (below := fun _ _ o => o = .going) (fun _ _ => ⟨_, rfl⟩) p m
  | n + 1, p, m => step_some (run_some W n) p m

/-- 題名: 書かれたどのスクリプトにも、終わる実行か、いつまでも終わらない実行がある

変数:
* `W` — スクリプトの周り
* `p` — 書かれたスクリプト
* `m` — 始まりの状態 -/
theorem ends_or_forever (W : World) (p : Code) (m : Memory) : (∃ r, p.Ends W m r) ∨ p.Forever W m := by
  by_cases h : p.Forever W m
  · exact .inr h
  · obtain ⟨n, h⟩ := Classical.not_forall.1 h
    obtain ⟨o, ho⟩ := run_some W n p m
    cases o with
    | going => exact absurd ho h
    | _ => exact .inl ⟨_, n, _, ho, rfl⟩

/-! ## Following a script deeper -/

/-- 意味: `R` の終わり方のうち、まだ終わっていないもののほかは、どれも `R'` にもあること。 -/
def Within (R R' : Outcome → Prop) : Prop := ∀ o, o ≠ .going → R o → R' o

theorem Within.refl : Within R R := fun _ _ h => h

theorem Within.answered {S : β → Prop} {Q Q' : β → Outcome → Prop} (h : ∀ b, Within (Q b) (Q' b)) : Within (answered S Q) (answered S Q') :=
  fun o ho => Or.imp_left fun ⟨b, hb, hq⟩ => ⟨b, hb, h b o ho hq⟩

theorem Within.andThen (h : Within R R') (hq : ∀ t, Within (Q t) (Q' t)) : Within (andThen R Q) (andThen R' Q') := fun o ho =>
  Or.imp (fun ⟨t, h1, h2⟩ => ⟨t, h _ nofun h1, hq t o ho h2⟩) fun ⟨h1, h2⟩ => ⟨h o ho h1, h2⟩

theorem Within.caught (h : Within R R') (hq : ∀ t, Within (Q t) (Q' t)) : Within (caught R Q) (caught R' Q') := fun o ho =>
  Or.imp (fun ⟨t, h1, h2⟩ => ⟨t, h _ nofun h1, hq t o ho h2⟩) fun ⟨h1, h2⟩ => ⟨h o ho h1, h2⟩

theorem Within.turn (h : Within R R') (hq : ∀ t, Within (Q t) (Q' t)) : Within (turn R Q) (turn R' Q') := fun o ho =>
  Or.imp (fun ⟨t, h1, h2⟩ => ⟨t, h1.imp (h _ nofun) (h _ nofun), hq t o ho h2⟩) (Or.imp (fun ⟨t, h1, h2⟩ => ⟨t, h _ nofun h1, h2⟩) fun ⟨h1, h2⟩ => ⟨h o ho h1, h2⟩)

theorem Within.after {f : Memory → Memory} (h : Within R R') : Within (after f R) (after f R') := by
  rintro _ ho ⟨x, hx, rfl⟩
  exact ⟨x, h x (by rintro rfl; exact ho rfl) hx, rfl⟩

theorem Within.rounds {F F' : List Value → Memory → Outcome → Prop} (h : ∀ r t, Within (F r t) (F' r t)) : ∀ (l : List (List Value)) (m : Memory),
    Within (rounds F l m) (rounds F' l m)
  | [], _ => .refl
  | r :: rs, m => .turn (h r m) (Within.rounds h rs)

theorem Within.choice {m : Memory} {e : Expr} {N N' : Outcome → Prop} (h : Within R R') (h' : Within N N') : Within (W.Choice m e R N) (W.Choice m e R' N') :=
  .answered fun
    | some true => h
    | some false => h'
    | none => .refl

theorem Within.returns {m : Memory} {l : List (String × String)} (h : Within R R') : Within (W.Returns m l R) (W.Returns m l R') := fun o ho => Exists.imp fun _ =>
  Or.imp (fun ⟨t, h1, h2⟩ => ⟨t, h1.imp (h _ nofun) (h _ nofun), h2⟩) (Or.imp (fun ⟨t, h1, h2⟩ => ⟨t, h _ nofun h1, h2⟩)
    (Or.imp (fun ⟨t, h1, h2⟩ => ⟨t, h1.imp (h _ nofun) (h _ nofun), h2⟩) fun ⟨h1, h2⟩ => ⟨h o ho h1, h2⟩))

theorem step_within {B B' : Code → Memory → Outcome → Prop} (hb : ∀ p m, Within (B p m) (B' p m)) : ∀ (p : Code) (m : Memory), Within (p.Step W B m) (p.Step W B' m)
  | .skip, _ | .function .., _ | .raise _, _ | .leave, _ | .next, _ | .return, _ | .procedure .., _ | .commit, _ | .tables _, _ | .declare .., _ | .set .., _
  | .fields .., _ | .outside .., _ | .start, _ | .rollback, _ | .zone _, _ => .refl
  | .seq p q, m => .andThen (step_within hb p m) (step_within hb q)
  | .ifs _ p q, m => .choice (step_within hb p m) (step_within hb q m)
  | .hold _ _ p, m => .answered fun
      | .ok _ => .after (step_within hb p _)
      | .error _ => .refl
  | .block p, m => .after (step_within hb p m)
  | .guarded p h, m => .after (.caught (.after (step_within hb p m)) (step_within hb h))
  | .whilst _ p, m => .choice (.turn (.after (step_within hb p m)) (hb _)) .refl
  | .repeats p c, m => fun o ho => Or.imp (Within.turn (.after (step_within hb p m)) (fun t => .choice .refl (hb _ t)) o ho)
      fun ⟨t, h1, h2⟩ => ⟨t, Within.after (step_within hb p m) _ nofun h1, hb _ t o ho h2⟩
  | .loop p, m => .turn (.after (step_within hb p m)) (hb _)
  | .each _ _ p, m => by
    simp only [Code.Step]
    split
    · exact .refl
    · exact .answered fun
        | .ok l => .rounds (fun _ _ => .after (step_within hb p _)) l m
        | .error _ => .refl
  | .call n as, m => fun o ho => Or.imp_right fun ⟨h1, h2⟩ => ⟨h1, by
      split at h2
      · exact h2
      · split at h2
        · rename_i p _ hl
          simp only [hl, ite_true]
          refine Within.answered (fun r => ?_) o ho h2
          cases r with
          | ok vs => exact .returns (hb _ _)
          | error e => exact .refl
        · rename_i hl; simp only [hl, ite_false]; exact h2⟩
  | .execute e ns us, m => .answered fun r => by
      match r with
      | .error _ => exact .refl
      | .ok (none, _) => exact .refl
      | .ok (some s, vs) =>
        dsimp only
        split
        · exact .refl
        · exact .refl
        · split
          · exact .returns (hb _ _)
          · exact .refl

theorem run_within (W : World) : ∀ (n : Nat) (p : Code) (m : Memory), Within (p.Run W n m) (p.Run W (n + 1) m)
  | 0, p, m => step_within (fun _ _ _ ho h => absurd h ho) p m
  | n + 1, p, m => step_within (run_within W n) p m

/-- 題名: スクリプトをもっと深く追っても、終わった実行は、そのまま許される

変数:
* `W` — スクリプトの周り
* `n` — 追う深さ
* `k` — もっと深く追う分
* `p` — 書かれたスクリプト
* `m` — 始まりの状態
* `o` — 終わり方 -/
theorem run_deeper {n : Nat} (k : Nat) {p : Code} {m : Memory} (h : p.Run W n m o) (ho : o ≠ .going) : p.Run W (n + k) m o := by
  induction k with
  | zero => exact h
  | succ k ih => exact run_within W _ p m o ho ih

/-! ## Scripts that always end -/

/-- 意味: 繰り返しの回数を実行しないと分からない繰り返しも、呼び出しも、計算した文字列も無いこと。FOR はあってもよい。 -/
def Code.straight : Code → Bool
  | .seq p q | .ifs _ p q | .guarded p q => p.straight && q.straight
  | .hold _ _ p | .block p | .each _ _ p => p.straight
  | .whilst .. | .repeats .. | .loop _ | .call .. | .execute .. => false
  | _ => true

/-- 意味: まだ終わっていないものが、`R` の終わり方に無いこと。 -/
def Ended (R : Outcome → Prop) : Prop := ¬ R .going

theorem ended_answered {S : β → Prop} {Q : β → Outcome → Prop} (h : ∀ b, Ended (Q b)) : Ended (answered S Q) := by
  rintro (⟨b, _, hq⟩ | ⟨_, e⟩)
  · exact h b hq
  · cases e

theorem ended_after {f : Memory → Memory} (h : Ended R) : Ended (after f R) := by
  rintro ⟨x, hx, e⟩
  cases x <;> cases e
  exact h hx

theorem ended_rounds {F : List Value → Memory → Outcome → Prop} (h : ∀ r t, Ended (F r t)) : ∀ (l : List (List Value)) (m : Memory), Ended (rounds F l m)
  | [], _ => nofun
  | r :: rs, m => by
    rintro (⟨t, _, h2⟩ | ⟨_, _, e⟩ | ⟨h1, _⟩)
    · exact ended_rounds h rs t h2
    · cases e
    · exact h r m h1

theorem ended_assigned {m : Memory} {ns : List String} : ∀ r, Ended (Assigned m ns r)
  | .ok _ => nofun
  | .error _ => by rintro ⟨_, _, e⟩; cases e

theorem step_ended {below : Code → Memory → Outcome → Prop} : ∀ (p : Code), p.straight = true → ∀ m : Memory, Ended (p.Step W below m)
  | .skip, _, _ | .function .., _, _ | .raise _, _, _ | .leave, _, _ | .next, _, _ | .return, _, _ | .procedure .., _, _ => nofun
  | .commit, _, m => by simp only [Ended, Code.Step]; split <;> nofun
  | .tables _, _, _ => ended_answered fun r h => by cases r <;> cases h
  | .declare .., _, m => by
    simp only [Ended, Code.Step]
    split
    · nofun
    · exact ended_answered fun r h => by cases r <;> cases h
  | .set .., _, m => by
    simp only [Ended, Code.Step]
    split
    · nofun
    · exact ended_answered fun _ => ended_assigned _
  | .fields .., _, m => by
    simp only [Ended, Code.Step]
    split
    · exact ended_answered ended_assigned
    · nofun
  | .outside .., _, _ => ended_answered fun
      | .ok _ => nofun
      | .error (some _) => nofun
      | .error none => by rintro ⟨_, _, _, e⟩; cases e
  | .start, _, m => by
    show ¬ Started m .going
    unfold Started
    split
    · nofun
    · rintro ⟨_, e⟩; cases e
  | .rollback, _, m => by
    show ¬ RolledBack m .going
    unfold RolledBack
    split
    · nofun
    · rintro ⟨_, _, e⟩; cases e
  | .zone _, _, _ => ended_answered fun
      | .ok _ => by rintro (⟨_, e⟩ | ⟨_, e⟩) <;> cases e
      | .error _ => nofun
  | .seq p q, h, m => by
    simp only [Code.straight, Bool.and_eq_true] at h
    rintro (⟨t, _, h2⟩ | ⟨h1, _⟩)
    · exact step_ended q h.2 t h2
    · exact step_ended p h.1 m h1
  | .ifs _ p q, h, m => by
    simp only [Code.straight, Bool.and_eq_true] at h
    exact ended_answered fun
      | some true => step_ended p h.1 m
      | some false => step_ended q h.2 m
      | none => nofun
  | .hold _ _ p, h, m => ended_answered fun
      | .ok _ => ended_after (step_ended p h _)
      | .error _ => nofun
  | .block p, h, m => ended_after (step_ended p h m)
  | .guarded p q, h, m => by
    simp only [Code.straight, Bool.and_eq_true] at h
    refine ended_after ?_
    rintro (⟨t, _, h2⟩ | ⟨h1, _⟩)
    · exact step_ended q h.2 t h2
    · exact ended_after (step_ended p h.1 m) h1
  | .each _ _ p, h, m => by
    simp only [Ended, Code.Step]
    split
    · nofun
    · exact ended_answered fun
        | .ok l => ended_rounds (fun _ _ => ended_after (step_ended p h _)) l m
        | .error _ => nofun

/-- 題名: WHILE、REPEAT、LOOP、CALL、EXECUTE IMMEDIATE の無いスクリプトには、終わらない実行が無い

変数:
* `W` — スクリプトの周り
* `p` — 書かれたスクリプト
* `m` — 始まりの状態 -/
theorem straight_ends (W : World) {p : Code} (h : p.straight = true) (m : Memory) : ¬ p.Forever W m := fun hf => step_ended p h m (hf 0)

/-! ## Putting scripts together -/

theorem run_step (W : World) (n : Nat) : ∃ below, ∀ p, Code.Run W n p = p.Step W below := by
  cases n with
  | zero => exact ⟨_, fun _ => rfl⟩
  | succ n => exact ⟨_, fun _ => rfl⟩

/-- 題名: 2 つの部分を続けたスクリプトの終わり方は、前の部分が普通に終わればその状態からの後の部分の終わり方、そうでなければ前の部分の終わり方である

変数:
* `W` — スクリプトの周り
* `n` — 追う深さ
* `p` — 前の部分
* `q` — 後の部分
* `m` — 始まりの状態
* `o` — 終わり方 -/
theorem run_seq {n : Nat} {p q : Code} {m : Memory} : (Code.seq p q).Run W n m o ↔ (∃ t, p.Run W n m (.on t) ∧ q.Run W n t o) ∨ (p.Run W n m o ∧ o.stops) := by
  cases n <;> exact Iff.rfl

theorem skip_seq {n : Nat} {p : Code} {m : Memory} : (Code.seq .skip p).Run W n m o ↔ p.Run W n m o := by
  have hs : ∀ x, Code.skip.Run W n m x ↔ x = .on m := by cases n <;> exact fun _ => Iff.rfl
  rw [run_seq]
  constructor
  · rintro (⟨t, h1, h2⟩ | ⟨h1, h2⟩)
    · cases (hs _).1 h1; exact h2
    · cases (hs _).1 h1; exact h2.elim
  · exact fun h => .inl ⟨m, (hs _).2 rfl, h⟩

theorem seq_skip {n : Nat} {p : Code} {m : Memory} : (Code.seq p .skip).Run W n m o ↔ p.Run W n m o := by
  have hs : ∀ t x, Code.skip.Run W n t x ↔ x = .on t := by cases n <;> exact fun _ _ => Iff.rfl
  rw [run_seq]
  constructor
  · rintro (⟨t, h1, h2⟩ | ⟨h1, _⟩)
    · cases (hs _ _).1 h2; exact h1
    · exact h1
  · intro h
    cases o with
    | on t => exact .inl ⟨t, h, (hs _ _).2 rfl⟩
    | _ => exact .inr ⟨h, trivial⟩

/-- 題名: 文の並びの意味は、どこで区切っても同じである

変数:
* `W` — スクリプトの周り
* `n` — 追う深さ
* `p` — 前の部分
* `q` — 中の部分
* `r` — 後の部分
* `m` — 始まりの状態
* `o` — 終わり方 -/
theorem seq_assoc {n : Nat} {p q r : Code} {m : Memory} : (Code.seq (.seq p q) r).Run W n m o ↔ (Code.seq p (.seq q r)).Run W n m o := by
  simp only [run_seq]
  constructor
  · rintro (⟨t, ⟨u, h1, h2⟩ | ⟨_, h2⟩, h3⟩ | ⟨⟨u, h1, h2⟩ | ⟨h1, _⟩, h3⟩)
    · exact .inl ⟨u, h1, .inl ⟨t, h2, h3⟩⟩
    · exact h2.elim
    · exact .inl ⟨u, h1, .inr ⟨h2, h3⟩⟩
    · exact .inr ⟨h1, h3⟩
  · rintro (⟨u, h1, ⟨t, h2, h3⟩ | ⟨h2, h3⟩⟩ | ⟨h1, h2⟩)
    · exact .inl ⟨t, .inl ⟨u, h1, h2⟩, h3⟩
    · exact .inr ⟨.inl ⟨u, h1, h2⟩, h3⟩
    · exact .inr ⟨.inr ⟨h1, h2⟩, h2⟩

end Flowtract.GoogleSql.Tree.Reference
