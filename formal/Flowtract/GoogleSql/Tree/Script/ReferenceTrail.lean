import Flowtract.GoogleSql.Tree.Script.ReferenceSim

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceTrail — RETURN as the last statement that is run

The reader accepts RETURN only where nothing stands behind it that it would skip, and reads nothing for it. `Code.trail` is the script without these RETURNs, and `run_trail` says that it ends normally where the script
ends with RETURN. A RETURN at another place stays in `Code.trail`, and there no read script corresponds to it (`Sim` asks for a failure).
-/

namespace Flowtract.GoogleSql.Tree.Reference

variable {W : World}

/-- 意味: スクリプトの、最後に行う文である RETURN を、何もしない文にしたもの。 -/
def Code.trail : Code → Code
  | .return => .skip
  | .seq p q => .seq p q.trail
  | .ifs c p q => .ifs c p.trail q.trail
  | .block p => .block p.trail
  | .guarded p h => .guarded p.trail h
  | .hold n e p => .hold n e p.trail
  | p => p

/-- 意味: `q` が、`o` で終わりうるか、`o` が RETURN のときは、その状態で普通に終わりうること。 -/
def Trails (q : Outcome → Prop) (o : Outcome) : Prop := q o ∨ ∃ t, o = .returned t ∧ q (.on t)

theorem Trails.after {q : Outcome → Prop} {o : Outcome} {f : Memory → Memory} (h : Trails q o) : Trails (Reference.after f q) (o.map f) := by
  rcases h with h | ⟨t, rfl, h⟩
  · exact .inl ⟨o, h, rfl⟩
  · exact .inr ⟨_, rfl, _, h, rfl⟩

/-- 題名: 最後の RETURN を除いたスクリプトは、元のスクリプトの終わり方をどれもし、元のスクリプトが RETURN で終わるときは、同じ状態で普通に終わりうる

変数:
* `W` — スクリプトの周り
* `n` — 追う深さ
* `p` — スクリプト
* `m` — 始まりの状態
* `o` — 終わり方 -/
theorem run_trail {n : Nat} {p : Code} {m : Memory} {o : Outcome} (h : p.Run W n m o) : Trails (p.trail.Run W n m) o := by
  obtain ⟨below, hr⟩ := run_step W n
  rw [hr] at h ⊢
  have choice : ∀ {e : Expr} {p q : Code} {m : Memory} {o : Outcome}, (∀ m o, p.Step W below m o → Trails (p.trail.Step W below m) o) → (∀ m o, q.Step W below m o → Trails (q.trail.Step W below m) o) →
      (Code.ifs e p q).Step W below m o → Trails ((Code.ifs e p.trail q.trail).Step W below m) o := by
    intro e p q m o h1 h2 h
    obtain ⟨k, M, hk, hM, ⟨b, h3, h4⟩ | ⟨h3, h4⟩⟩ := h
    · match b, h4 with
      | some true, h4 => exact (h1 _ _ h4).imp (fun h5 => ⟨k, M, hk, hM, .inl ⟨some true, h3, h5⟩⟩) fun ⟨t, e, h5⟩ => ⟨t, e, k, M, hk, hM, .inl ⟨some true, h3, h5⟩⟩
      | some false, h4 => exact (h2 _ _ h4).imp (fun h5 => ⟨k, M, hk, hM, .inl ⟨some false, h3, h5⟩⟩) fun ⟨t, e, h5⟩ => ⟨t, e, k, M, hk, hM, .inl ⟨some false, h3, h5⟩⟩
      | none, h4 => exact .inl ⟨k, M, hk, hM, .inl ⟨none, h3, h4⟩⟩
    · exact .inl ⟨k, M, hk, hM, .inr ⟨h3, h4⟩⟩
  induction p generalizing m o with
  | «return» => subst h; exact .inr ⟨m, rfl, rfl⟩
  | seq p q _ ih =>
    rcases h with ⟨t, h1, h2⟩ | h1
    · exact (ih h2).imp (fun h3 => .inl ⟨t, h1, h3⟩) fun ⟨u, e, h3⟩ => ⟨u, e, .inl ⟨t, h1, h3⟩⟩
    · exact .inl (.inr h1)
  | ifs c p q ih1 ih2 => exact choice (fun _ _ => ih1) (fun _ _ => ih2) h
  | block p ih => obtain ⟨x, h1, rfl⟩ := h; exact (ih h1).after
  | guarded p h' ih _ =>
    obtain ⟨x, h1, rfl⟩ := h
    refine Trails.after ?_
    rcases h1 with ⟨t, ⟨y, h2, h3⟩, h4⟩ | ⟨⟨y, h2, h3⟩, h4⟩
    · rcases ih h2 with h5 | ⟨u, rfl, _⟩
      · exact .inl (.inl ⟨t, ⟨y, h5, h3⟩, h4⟩)
      · cases h3
    · subst h3
      rcases ih h2 with h5 | ⟨u, rfl, h5⟩
      · exact .inl (.inr ⟨⟨y, h5, rfl⟩, h4⟩)
      · exact .inr ⟨_, rfl, .inr ⟨⟨_, h5, rfl⟩, nofun⟩⟩
  | hold x e p ih =>
    obtain ⟨k, M, hk, hM, ⟨r, h1, h2⟩ | ⟨h1, h2⟩⟩ := h
    · cases r with
      | ok v =>
        rcases h2 with ⟨w, h3, y, h4, h5⟩ | h3
        · subst h5
          rcases ih h4 with h5 | ⟨u, e, h5⟩
          · exact .inl ⟨k, M, hk, hM, .inl ⟨.ok v, h1, .inl ⟨w, h3, y, h5, rfl⟩⟩⟩
          · subst e; exact .inr ⟨_, rfl, k, M, hk, hM, .inl ⟨.ok v, h1, .inl ⟨w, h3, _, h5, rfl⟩⟩⟩
        · exact .inl ⟨k, M, hk, hM, .inl ⟨.ok v, h1, .inr h3⟩⟩
      | error x => exact .inl ⟨k, M, hk, hM, .inl ⟨.error x, h1, h2⟩⟩
    · exact .inl ⟨k, M, hk, hM, .inr ⟨h1, h2⟩⟩
  | _ => exact .inl h

/-- 意味: スクリプトが、状態 `t` で成功して終わりうること。最後の文まで行ったか、RETURN で終わった。 -/
def Code.Succeeds (W : World) (p : Code) (n : Nat) (m t : Memory) : Prop := p.Run W n m (.on t) ∨ p.Run W n m (.returned t)

theorem succeeds_trail {p : Code} {n : Nat} {m t : Memory} (h : p.Succeeds W n m t) : p.trail.Run W n m (.on t) ∨ ∃ o, p.trail.Run W n m o ∧ o.halts := by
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
