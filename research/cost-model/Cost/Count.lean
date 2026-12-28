/-!
# A result with a number of steps

The monad in which a program written over any monad is counted. The product runs the same text in `Id`, so the number
exists in proofs only. **What a step is, the author of the text says; what is not marked is not counted.** So a
statement in this monad names the operation it counts, and says nothing about the rest of the time.
-/

namespace Cost

structure Count (α : Type) where
  val : α
  ticks : Nat

namespace Count

instance : Monad Count where
  pure a := ⟨a, 0⟩
  bind x f := ⟨(f x.val).val, x.ticks + (f x.val).ticks⟩

variable {α β : Type}

theorem ticks_pure (a : α) : (pure a : Count α).ticks = 0 := rfl
theorem val_pure (a : α) : (pure a : Count α).val = a := rfl
theorem ticks_bind (x : Count α) (f : α → Count β) : (x >>= f).ticks = x.ticks + (f x.val).ticks := rfl
theorem val_bind (x : Count α) (f : α → Count β) : (x >>= f).val = (f x.val).val := rfl

/-- Without the numbers, a loop is the loop. -/
theorem val_forIn {γ : Type} (l : List γ) : ∀ (b : β) (f : γ → β → Count (ForInStep β)),
    (forIn l b f).val = Id.run (forIn (m := Id) l b fun x b => (f x b).val) := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons x l ih =>
    intro b f
    rw [List.forIn_cons, List.forIn_cons, val_bind]
    show _ = Id.run (match (f x b).val with | .done b => pure b | .yield b => forIn (m := Id) l b _)
    cases (f x b).val with
    | done b => rfl
    | yield b => exact ih b f

/-- A loop that never leaves early and pays `k` each time pays `k` for every element. -/
theorem ticks_forIn {γ : Type} (l : List γ) : ∀ (b : β) (f : γ → β → Count (ForInStep β)) (k : Nat),
    (∀ x b, (f x b).ticks = k) → (∀ x b, ∃ b', (f x b).val = .yield b') → (forIn l b f).ticks = l.length * k := by
  induction l with
  | nil => intro b f k _ _; rw [List.forIn_nil, ticks_pure, List.length_nil, Nat.zero_mul]
  | cons x l ih =>
    intro b f k hk hy
    obtain ⟨b', hb⟩ := hy x b
    rw [List.forIn_cons, ticks_bind, hk, hb]
    dsimp only
    rw [ih b' f k hk hy, List.length_cons, Nat.succ_mul, Nat.add_comm]

end Count
end Cost
