import Flowtract.GoogleSql.Tree.Script.ReferenceSim

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceTrail — RETURN written as a script without RETURN

`Code.trail` is the script without RETURN: a RETURN behind which nothing is left does nothing, and what stands behind an IF with a RETURN in a branch goes into the branches that go on (`IF c THEN RETURN; END IF; X` is
`IF c THEN … ELSE X END IF`). `run_trail` says that it can end in every way in which the script can, normally where the script ends with RETURN. That is what the reader does, too (`onward`), as long as
one branch only goes on: `gathers_trail` (ReferenceOnward.lean) says that what it makes has this shape. A RETURN in a loop or a procedure, one in a handler's protected body with statements behind it, and one in a block or a `CASE x` that can go on, stay in `Code.trail`; no read script corresponds to them there (`Sim` asks for a failure), and
the reader refuses them.
-/

namespace Flowtract.GoogleSql.Tree.Reference

variable {W : World}

/-- 意味: スクリプトに、繰り返しの中と手続きの本体の中のほかの所に、RETURN があること。 -/
def Code.returns : Code → Bool
  | .return => true
  | .seq p q | .ifs _ p q | .guarded p q => p.returns || q.returns
  | .block p | .hold _ _ p => p.returns
  | _ => false

/-- 意味: IF、CASE の分岐として、後ろの文に決して進まないと、形から分かること。どこかで必ず RETURN か RAISE に着く。 -/
def Code.quits : Code → Bool
  | .return | .raise _ => true
  | .seq p q => p.quits || q.quits
  | .ifs _ p q => (p.returns || q.returns) && p.quits && q.quits
  | .block p | .hold _ _ p => p.quits
  | _ => false

/-- **What follows a script goes to the paths that reach its end.** `none`: nothing follows. A RETURN then does nothing, because on its path nothing is left to run.

意味: `p` の後に `k`（あれば）を行うスクリプトから、RETURN を除いたもの。RETURN で終わらない道だけが、`k` に続く。必ず RETURN か RAISE に着く文の後ろには、`k` は続かない。後ろに文がある、ハンドラーの中の RETURN と、続くことのあるブロックと `CASE x` の中の RETURN は、そのまま残る。 -/
def Code.then : Code → Option Code → Code
  | .return, _ => .skip
  | .raise e, _ => .raise e
  | .seq p q, k => if p.returns then p.then (some (q.then k)) else .seq p (q.then (if p.quits then none else k))
  | .ifs e p q, none => .ifs e (p.then none) (q.then none)
  | .ifs e p q, some k => if p.returns || q.returns then .ifs e (p.then (some k)) (q.then (some k)) else .seq (.ifs e p q) k
  | .block p, none => .block (p.then none)
  | .block p, some k => if p.quits then .block (p.then none) else .seq (.block p) k
  | .guarded p h, none => .guarded (p.then none) h
  | .hold n e p, none => .hold n e (p.then none)
  | .hold n e p, some k => if p.quits then .hold n e (p.then none) else .seq (.hold n e p) k
  | p, none => p
  | p, some k => .seq p k

/-- 意味: スクリプトから、RETURN を除いたもの。最後に行う RETURN は、何もしない文になり、IF の分岐の RETURN の後ろの文は、RETURN で終わらない分岐の中に移る。 -/
def Code.trail (p : Code) : Code := p.then none

/-- 意味: `q` が、`o` で終わりうるか、`o` が RETURN のときは、その状態で普通に終わりうること。 -/
def Trails (q : Outcome → Prop) (o : Outcome) : Prop := q o ∨ ∃ t, o = .returned t ∧ q (.on t)

theorem Trails.after {q : Outcome → Prop} {o : Outcome} {f : Memory → Memory} (h : Trails q o) : Trails (Reference.after f q) (o.map f) := by
  rcases h with h | ⟨t, rfl, h⟩
  · exact .inl ⟨o, h, rfl⟩
  · exact .inr ⟨_, rfl, _, h, rfl⟩

/-- 意味: `p` の後に `k`（あれば）を行うときの終わり方が、`o` でありうること。 -/
def Code.With (W : World) (below : Code → Memory → Outcome → Prop) (p : Code) (k : Option Code) (m : Memory) (o : Outcome) : Prop := match k with
  | none => p.Step W below m o
  | some q => andThen (p.Step W below m) (q.Step W below) o

theorem Trails.imp {q q' : Outcome → Prop} {o : Outcome} (h : Trails q o) (hq : ∀ o, q o → Trails q' o) : Trails q' o := by
  rcases h with h | ⟨t, rfl, h⟩
  · exact hq _ h
  · rcases hq _ h with h | ⟨u, e, _⟩
    · exact .inr ⟨t, rfl, h⟩
    · cases e

theorem with_seq {below : Code → Memory → Outcome → Prop} {p q : Code} {k : Option Code} {m : Memory} {o : Outcome} (h : (Code.seq p q).With W below k m o) :
    (∃ s, p.Step W below m (.on s) ∧ q.With W below k s o) ∨ (p.Step W below m o ∧ o.stops) := by
  cases k with
  | none => exact h
  | some r =>
    rcases h with ⟨t, ⟨s, h1, h2⟩ | ⟨_, h2⟩, h3⟩ | ⟨⟨s, h1, h2⟩ | h1, h3⟩
    · exact .inl ⟨s, h1, .inl ⟨t, h2, h3⟩⟩
    · exact h2.elim
    · exact .inl ⟨s, h1, .inr ⟨h2, h3⟩⟩
    · exact .inr h1

theorem with_ifs {below : Code → Memory → Outcome → Prop} {e : Expr} {p q p' q' : Code} {k : Option Code} {m : Memory} {o : Outcome} (hp : ∀ m o, p.With W below k m o → Trails (p'.Step W below m) o)
    (hq : ∀ m o, q.With W below k m o → Trails (q'.Step W below m) o) (h : (Code.ifs e p q).With W below k m o) : Trails ((Code.ifs e p' q').Step W below m) o := by
  have key : W.Choice m e (p.With W below k) (q.With W below k) o := by
    cases k with
    | none => exact h
    | some r =>
      rcases h with ⟨t, ⟨m', M, ha, hM, ⟨b, h3, h4⟩ | ⟨_, h4⟩⟩, h5⟩ | ⟨⟨m', M, ha, hM, ⟨b, h3, h4⟩ | ⟨h3, h4⟩⟩, h5⟩
      · match b, h4 with
        | some true, h4 => exact ⟨m', M, ha, hM, .inl ⟨some true, h3, .inl ⟨t, h4, h5⟩⟩⟩
        | some false, h4 => exact ⟨m', M, ha, hM, .inl ⟨some false, h3, .inl ⟨t, h4, h5⟩⟩⟩
      · cases h4
      · match b, h4 with
        | some true, h4 => exact ⟨m', M, ha, hM, .inl ⟨some true, h3, .inr ⟨h4, h5⟩⟩⟩
        | some false, h4 => exact ⟨m', M, ha, hM, .inl ⟨some false, h3, .inr ⟨h4, h5⟩⟩⟩
        | none, h4 => exact ⟨m', M, ha, hM, .inl ⟨none, h3, h4⟩⟩
      · exact ⟨m', M, ha, hM, .inr ⟨h3, h4⟩⟩
  obtain ⟨m', M, ha, hM, ⟨b, h3, h4⟩ | ⟨h3, h4⟩⟩ := key
  · match b, h4 with
    | some true, h4 => exact (hp _ _ h4).imp fun _ h5 => .inl ⟨m', M, ha, hM, .inl ⟨some true, h3, h5⟩⟩
    | some false, h4 => exact (hq _ _ h4).imp fun _ h5 => .inl ⟨m', M, ha, hM, .inl ⟨some false, h3, h5⟩⟩
    | none, h4 => exact .inl ⟨m', M, ha, hM, .inl ⟨none, h3, h4⟩⟩
  · exact .inl ⟨m', M, ha, hM, .inr ⟨h3, h4⟩⟩

theorem quits_stops {below : Code → Memory → Outcome → Prop} {p : Code} : p.quits = true → ∀ m t, ¬ p.Step W below m (.on t) := by
  induction p with
  | «return» | raise _ => intro _ m t h; cases h
  | seq p q ih1 ih =>
    rintro hq m t (⟨s, h1, h⟩ | ⟨_, h⟩)
    · rcases Bool.or_eq_true _ _ ▸ hq with hq | hq
      · exact ih1 hq _ _ h1
      · exact ih hq _ _ h
    · exact h
  | ifs e p q ih1 ih2 =>
    intro hq m t h
    simp only [Code.quits, Bool.and_eq_true] at hq
    obtain ⟨m', M, _, _, ⟨b, _, h⟩ | ⟨_, h⟩⟩ := h
    · match b, h with
      | some true, h => exact ih1 hq.1.2 _ _ h
      | some false, h => exact ih2 hq.2 _ _ h
      | none, h => cases h
    · cases h
  | block p ih =>
    rintro hq m t ⟨x, h, e⟩
    cases x <;> first | exact ih hq _ _ h | cases e
  | hold n e p ih =>
    rintro hq m t ⟨k, M, _, _, ⟨r, _, h2⟩ | ⟨_, h2⟩⟩
    · cases r with
      | ok v =>
        rcases h2 with ⟨w, _, y, h4, h5⟩ | h3
        · cases y <;> first | exact ih hq _ _ h4 | cases h5
        · obtain ⟨_, _, h⟩ := h3; cases h
      | error x => first | cases h2 | (obtain ⟨_, h⟩ := h2; cases h)
    · first | cases h2 | (obtain ⟨_, h⟩ := h2; cases h)
  | _ => intro hq; cases hq

/-- `run_trail` for one level of calls, with anything behind the script. -/
theorem step_then {below : Code → Memory → Outcome → Prop} {p : Code} {k : Option Code} {m : Memory} {o : Outcome} (h : p.With W below k m o) : Trails ((p.then k).Step W below m) o := by
  induction p generalizing k m o with
  | «return» =>
    cases k with
    | none => cases h; exact .inr ⟨m, rfl, rfl⟩
    | some q => rcases h with ⟨_, h, _⟩ | ⟨h, _⟩ <;> cases h; exact .inr ⟨m, rfl, rfl⟩
  | raise e =>
    cases k with
    | none => exact .inl h
    | some q => rcases h with ⟨_, h, _⟩ | ⟨h, _⟩ <;> first | cases h; done | exact .inl h
  | seq p q ih1 ih2 =>
    unfold Code.then
    split
    · refine Trails.imp (q := andThen (p.Step W below m) ((q.then k).Step W below)) ?_ fun _ h => ih1 (k := some _) h
      rcases with_seq h with ⟨s, h1, h2⟩ | h1
      · exact (ih2 h2).imp fun _ h3 => .inl (.inl ⟨s, h1, h3⟩)
      · exact .inl (.inr h1)
    · rcases with_seq h with ⟨s, h1, h2⟩ | h1
      · split
        · next hq => exact (quits_stops hq _ _ h1).elim
        · exact (ih2 h2).imp fun _ h3 => .inl (.inl ⟨s, h1, h3⟩)
      · exact .inl (.inr h1)
  | ifs e p q ih1 ih2 =>
    cases k with
    | none => exact with_ifs (fun _ _ => ih1) (fun _ _ => ih2) h
    | some r =>
      unfold Code.then
      split
      · exact with_ifs (fun _ _ => ih1) (fun _ _ => ih2) h
      · exact .inl h
  | block p ih =>
    have go : ∀ {o}, (Code.block p).Step W below m o → Trails ((Code.block (p.then none)).Step W below m) o := by
      rintro o ⟨x, h1, rfl⟩
      exact (ih (k := none) h1).after
    cases k with
    | none => exact go h
    | some r =>
      unfold Code.then
      split
      · next hq =>
        rcases h with ⟨t, h, _⟩ | ⟨h, _⟩
        · exact (quits_stops (p := .block p) hq _ _ h).elim
        · exact go h
      · exact .inl h
  | guarded p h' ih _ =>
    cases k with
    | some r => exact .inl h
    | none =>
      obtain ⟨x, h1, rfl⟩ := h
      refine Trails.after ?_
      rcases h1 with ⟨t, ⟨y, h2, h3⟩, h4⟩ | ⟨⟨y, h2, h3⟩, h4⟩
      · rcases ih (k := none) h2 with h5 | ⟨u, rfl, _⟩
        · exact .inl (.inl ⟨t, ⟨y, h5, h3⟩, h4⟩)
        · cases h3
      · subst h3
        rcases ih (k := none) h2 with h5 | ⟨u, rfl, h5⟩
        · exact .inl (.inr ⟨⟨y, h5, rfl⟩, h4⟩)
        · exact .inr ⟨_, rfl, .inr ⟨⟨_, h5, rfl⟩, nofun⟩⟩
  | hold x e p ih =>
    have go : ∀ {o}, (Code.hold x e p).Step W below m o → Trails ((Code.hold x e (p.then none)).Step W below m) o := by
      rintro o ⟨k, M, hk, hM, ⟨r, h1, h2⟩ | ⟨h1, h2⟩⟩
      · cases r with
        | ok v =>
          rcases h2 with ⟨w, h3, y, h4, h5⟩ | h3
          · subst h5
            rcases ih (k := none) h4 with h5 | ⟨u, e, h5⟩
            · exact .inl ⟨k, M, hk, hM, .inl ⟨.ok v, h1, .inl ⟨w, h3, y, h5, rfl⟩⟩⟩
            · subst e; exact .inr ⟨_, rfl, k, M, hk, hM, .inl ⟨.ok v, h1, .inl ⟨w, h3, _, h5, rfl⟩⟩⟩
          · exact .inl ⟨k, M, hk, hM, .inl ⟨.ok v, h1, .inr h3⟩⟩
        | error x => exact .inl ⟨k, M, hk, hM, .inl ⟨.error x, h1, h2⟩⟩
      · exact .inl ⟨k, M, hk, hM, .inr ⟨h1, h2⟩⟩
    cases k with
    | none => exact go h
    | some r =>
      unfold Code.then
      split
      · next hq =>
        rcases h with ⟨t, h, _⟩ | ⟨h, _⟩
        · exact (quits_stops (p := .hold x e p) hq _ _ h).elim
        · exact go h
      · exact .inl h
  | _ => cases k <;> exact .inl h

/-- 題名: RETURN を除いたスクリプトは、元のスクリプトの終わり方をどれもし、元のスクリプトが RETURN で終わるときは、同じ状態で普通に終わりうる

変数:
* `W` — スクリプトの周り
* `n` — 追う深さ
* `p` — スクリプト
* `m` — 始まりの状態
* `o` — 終わり方 -/
theorem run_trail {n : Nat} {p : Code} {m : Memory} {o : Outcome} (h : p.Run W n m o) : Trails (p.trail.Run W n m) o := by
  obtain ⟨below, hr⟩ := run_step W n
  rw [hr] at h ⊢
  exact step_then (k := none) h

/-- 意味: スクリプトが、状態 `t` で成功して終わりうること。最後の文まで行ったか、RETURN で終わった。 -/
def Code.Succeeds (W : World) (p : Code) (n : Nat) (m t : Memory) : Prop := p.Run W n m (.on t) ∨ p.Run W n m (.returned t)

theorem succeeds_trail {p : Code} {n : Nat} {m t : Memory} (h : p.Succeeds W n m t) : p.trail.Run W n m (.on t) ∨ ∃ o, p.trail.Run W n m o ∧ o.halts False := by
  rcases h with h | h <;> rcases run_trail h with h | ⟨u, e, h⟩
  · exact .inl h
  · cases e
  · exact .inr ⟨_, h, trivial⟩
  · cases e; exact .inl h

theorem failed_trail {p : Code} {n : Nat} {m t : Memory} (h : p.Run W n m (.failed t)) : p.trail.Run W n m (.failed t) := by
  rcases run_trail h with h | ⟨u, e, _⟩
  · exact h
  · cases e

end Flowtract.GoogleSql.Tree.Reference
