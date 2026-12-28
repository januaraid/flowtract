import Flowtract.GoogleSql.Tree.Script.ReferenceStood

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceMoved — the place a script stands at changes only the places of its record

A script that stands inside another one does what it does alone; the record of what stood when names every place behind the place of the script (`Code.walk_moved`).
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Flowtract.GoogleSql.Core (Err Value)

/-- 意味: 記録 `l` の場所を、どれも、場所 `ρ` の中のものとしたもの。 -/
def Trail.under (ρ : Place) (l : Trail) : Trail := l.map fun x => (ρ ++ x.1, x.2)

/-- 意味: `R'` が、場所を `ρ` の中のものとするほかは、`R` と同じであること。 -/
def Moved (ρ : Place) (R R' : Walks) : Prop := ∀ o l, R' o l ↔ ∃ l0, R o l0 ∧ l = Trail.under ρ l0

section
variable {W : World} {ρ π : Place} {R R' : Walks} {K K' : Memory → Walks} {m : Memory} {β : Type}

theorem under_append (a b : Trail) : Trail.under ρ (a ++ b) = Trail.under ρ a ++ Trail.under ρ b := List.map_append

theorem Moved.idle (Q : Outcome → Prop) : Moved ρ (idle Q) (idle Q) := fun _ _ => ⟨fun ⟨h, e⟩ => ⟨[], ⟨h, rfl⟩, e⟩, fun ⟨_, ⟨h, e0⟩, e⟩ => ⟨h, by rw [e, e0]; rfl⟩⟩

theorem Moved.nothing {A : Outcome → Prop} : Moved ρ (fun o l => A o ∧ l = []) (fun o l => A o ∧ l = []) := .idle A

theorem Moved.or {S S' : Walks} (h : Moved ρ R R') (h' : Moved ρ S S') : Moved ρ (fun o l => R o l ∨ S o l) (fun o l => R' o l ∨ S' o l) := fun o l => by
  simp only [h o l, h' o l, or_and_right, exists_or]

theorem Moved.guard {A : Prop} (h : Moved ρ R R') : Moved ρ (fun o l => A ∧ R o l) (fun o l => A ∧ R' o l) := fun o l => by
  simp only [h o l, and_assoc, exists_and_left]

theorem Moved.ends {A : Outcome → Prop} (h : Moved ρ R R') : Moved ρ (fun o l => R o l ∧ A o) (fun o l => R' o l ∧ A o) := fun o l =>
  ⟨fun ⟨h1, h2⟩ => by obtain ⟨l0, h1, e⟩ := (h o l).1 h1; exact ⟨l0, ⟨h1, h2⟩, e⟩, fun ⟨l0, ⟨h1, h2⟩, e⟩ => ⟨(h o l).2 ⟨l0, h1, e⟩, h2⟩⟩

theorem Moved.exist {α : Type} {F F' : α → Walks} (h : ∀ a, Moved ρ (F a) (F' a)) : Moved ρ (fun o l => ∃ a, F a o l) (fun o l => ∃ a, F' a o l) := fun o l =>
  ⟨fun ⟨a, h1⟩ => by obtain ⟨l0, h1, e⟩ := (h a o l).1 h1; exact ⟨l0, ⟨a, h1⟩, e⟩, fun ⟨l0, ⟨a, h1⟩, e⟩ => ⟨a, (h a o l).2 ⟨l0, h1, e⟩⟩⟩

/-- One after the other: `x` is how the first ended. -/
theorem Moved.two {x : Outcome} {S S' : Walks} (h : Moved ρ R R') (h' : Moved ρ S S') :
    Moved ρ (fun o l => ∃ l₁ l₂, R x l₁ ∧ S o l₂ ∧ l = l₁ ++ l₂) (fun o l => ∃ l₁ l₂, R' x l₁ ∧ S' o l₂ ∧ l = l₁ ++ l₂) := fun o l => by
  constructor
  · rintro ⟨l1, l2, h1, h2, rfl⟩
    obtain ⟨a, h3, rfl⟩ := (h _ _).1 h1; obtain ⟨b, h4, rfl⟩ := (h' _ _).1 h2
    exact ⟨_, ⟨a, b, h3, h4, rfl⟩, (under_append a b).symm⟩
  · rintro ⟨_, ⟨a, b, h1, h2, rfl⟩, rfl⟩
    exact ⟨_, _, (h _ _).2 ⟨a, h1, rfl⟩, (h' _ _).2 ⟨b, h2, rfl⟩, under_append a b⟩

/-- Only the end is looked at: `x` is how the part ended. -/
theorem Moved.at {A : Outcome → Prop} {x : Outcome} (h : Moved ρ R R') : Moved ρ (fun o l => R x l ∧ A o) (fun o l => R' x l ∧ A o) := fun o l =>
  ⟨fun ⟨h1, h2⟩ => by obtain ⟨l0, h1, e⟩ := (h x l).1 h1; exact ⟨l0, ⟨h1, h2⟩, e⟩, fun ⟨l0, ⟨h1, h2⟩, e⟩ => ⟨(h x l).2 ⟨l0, h1, e⟩, h2⟩⟩

theorem Moved.congr {S S' : Walks} (h : Moved ρ R R') (h1 : ∀ o l, S o l ↔ R o l) (h2 : ∀ o l, S' o l ↔ R' o l) : Moved ρ S S' := fun o l => by simp only [h1, h2]; exact h o l

/-- 意味: `R` と `S` のどちらかであること。 -/
abbrev either (R : Walks) (x y : Outcome) : Walks := fun _ l => R x l ∨ R y l

theorem Moved.either {x y : Outcome} (h : Moved ρ R R') : Moved ρ (either R x y) (either R' x y) := fun _ l => by
  show (R' x l ∨ R' y l) ↔ ∃ l0, (R x l0 ∨ R y l0) ∧ _
  simp only [h x l, h y l, or_and_right, exists_or]

theorem Moved.during {F F' : Memory → Meaning → Walks} (h : ∀ m M, Moved ρ (F m M) (F' m M)) : Moved ρ (W.DuringAt π m F) (W.DuringAt (ρ ++ π) m F') := fun o l => by
  constructor
  · rintro ⟨m', M, l', h1, h2, h3, rfl⟩
    obtain ⟨l0, h4, rfl⟩ := (h m' M o l').1 h3
    exact ⟨_, ⟨m', M, l0, h1, h2, h4, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨m', M, l0, h1, h2, h3, rfl⟩, rfl⟩
    exact ⟨m', M, _, h1, h2, (h m' M o _).2 ⟨l0, h3, rfl⟩, rfl⟩

theorem Moved.answered {A : Option β → Prop} {F F' : β → Walks} (h : ∀ b, Moved ρ (F b) (F' b)) : Moved ρ (answeredBy A F) (answeredBy A F') :=
  .or (.exist fun b => .guard (h b)) (.guard .nothing)

theorem Moved.choice {e : Expr} {N N' : Memory → Walks} (h : ∀ m, Moved ρ (K m) (K' m)) (h' : ∀ m, Moved ρ (N m) (N' m)) : Moved ρ (W.ChoiceAt π m e K N) (W.ChoiceAt (ρ ++ π) m e K' N') :=
  .during fun m _ => .answered fun b => match b with
    | some true => h m
    | some false => h' m
    | none => .idle _

theorem Moved.bound {u : Ty} {v : Value} {F F' : Value → Walks} (h : ∀ w, Moved ρ (F w) (F' w)) : Moved ρ (boundBy u v F m) (boundBy u v F' m) :=
  .or (.exist fun w => .guard (h w)) (.exist fun _ => .guard .nothing)

theorem Moved.andThen (h : Moved ρ R R') (h' : ∀ t, Moved ρ (K t) (K' t)) : Moved ρ (andThenBy R K) (andThenBy R' K') :=
  .or (.exist fun t => .two h (h' t)) (.ends h)

theorem Moved.caught (h : Moved ρ R R') (h' : ∀ t, Moved ρ (K t) (K' t)) : Moved ρ (caughtBy R K) (caughtBy R' K') :=
  .or (.exist fun t => .two h (h' t)) (.ends (A := fun o => ∀ t, o ≠ .failed t) h)

theorem Moved.turn (h : Moved ρ R R') (h' : ∀ t, Moved ρ (K t) (K' t)) : Moved ρ (turnBy R K) (turnBy R' K') :=
  .or (.exist fun t => .two (x := .going) (h.either (x := .on t) (y := .again t)) (h' t)) (.or (.exist fun t => .at (A := fun o => o = .on t) h) (.ends h))

theorem Moved.after {f : Memory → Memory} (h : Moved ρ R R') : Moved ρ (afterBy f R) (afterBy f R') := .exist fun x => .at (A := fun o => o = x.map f) h

theorem Moved.withVar {x : Var} (h : ∀ t, Moved ρ (K t) (K' t)) : Moved ρ (withVarBy K x m) (withVarBy K' x m) := .after (h _)

theorem Moved.rounds {F F' : Nat → List Value → Memory → Walks} (h : ∀ i r t, Moved ρ (F i r t) (F' i r t)) : ∀ (rs : List (List Value)) (i : Nat) (m : Memory), Moved ρ (roundsBy F i rs m) (roundsBy F' i rs m)
  | [], _, _ => .idle _
  | r :: rs, i, m => .turn (h i r m) fun t => Moved.rounds h rs (i + 1) t

theorem Moved.returns {own : Bool} {gives : List (String × String)} (h : Moved ρ R R') : Moved ρ (W.ReturnsAt π own m gives R) (W.ReturnsAt (ρ ++ π) own m gives R') :=
  .exist fun k => .exist fun z => .guard (.or
    (.congr (.exist fun t => .exist fun t' => .guard (A := Closes m t t') (.two (x := .going) (h.either (x := .on t) (y := .returned t))
        (.during (W := W) (m := t') (π := π) fun t' M => .answered (A := Outs M (m.back k z t') t' gives) fun r => .idle (Assigned (m.back k z t') (gives.map (·.2)) r))))
      (fun _ _ => ⟨fun ⟨t, t', l1, l2, h1, h2, h3, h4⟩ => ⟨t, t', h2, l1, l2, h1, h3, h4⟩, fun ⟨t, t', h2, l1, l2, h1, h3, h4⟩ => ⟨t, t', l1, l2, h1, h2, h3, h4⟩⟩)
      (fun _ _ => ⟨fun ⟨t, t', l1, l2, h1, h2, h3, h4⟩ => ⟨t, t', h2, l1, l2, h1, h3, h4⟩, fun ⟨t, t', h2, l1, l2, h1, h3, h4⟩ => ⟨t, t', l1, l2, h1, h2, h3, h4⟩⟩))
    (.or (.exist fun t => .exist fun t' => .at (x := .going) (A := fun o => Unclosed m t ∧ Closes m t t' ∧ o = .failed (m.back k z t')) (h.either (x := .on t) (y := .returned t)))
    (.or (.exist fun t => .at (A := fun o => o = .returned (m.back k z t)) h)
    (.or (.exist fun t => .exist fun t' => .at (A := fun o => Closes m t t' ∧ o = .failed (m.back k z t')) h)
    (.or (.exist fun t => .at (x := .going) (A := fun o => o = .unknown) (h.either (x := .broke t) (y := .again t))) (.ends h))))))

theorem Moved.eachRow {F F' : Place → Memory → Walks} (h : ∀ i m, Moved ρ (F (π ++ [i]) m) (F' ((ρ ++ π) ++ [i]) m)) (n : String) (fs : List (String × Ty)) (m : Memory) : ∀ r, Moved ρ (eachRowBy F π n fs m r) (eachRowBy F' (ρ ++ π) n fs m r)
  | .ok l => .rounds (fun _ _ _ => .bound fun _ => .withVar (h _)) l 0 m
  | .error _ => .idle _

end

variable {W : World} {ρ : Place} {below : Code → Place → Memory → Walks}

theorem Moved.calls (hb : ∀ c π m, Moved ρ (below c π m) (below c (ρ ++ π) m)) (π : Place) (m : Memory) (n : String) (as : List Argument) : Moved ρ (W.CallsAt below π m n as) (W.CallsAt below (ρ ++ π) m n as) := by
  refine .or (.guard .nothing) (.guard ?_)
  cases m.procs.lookup n with
  | none => exact .nothing
  | some p =>
    dsimp only
    by_cases h : p.params.length = as.length ∧ ((givesBack p.params as).map (·.2)).Nodup
    · simp only [h, and_self, ↓reduceIte]
      refine .or (.guard .nothing) (.during fun m M => .answered fun r => ?_)
      cases r with
      | error e => exact .idle _
      | ok vs =>
        refine .exist fun z => .guard ?_
        have := Moved.returns (W := W) (π := π ++ [1]) (own := true) (m := m) (gives := givesBack p.params as) (hb p.body (π ++ [0]) { m.enter vs with zone := z, depth := m.depth + 1 })
        simpa only [List.append_assoc] using this
    · simp only [h, ↓reduceIte]
      exact .nothing

theorem Moved.executes (hb : ∀ c π m, Moved ρ (below c π m) (below c (ρ ++ π) m)) (π : Place) (m : Memory) (e : Expr) (ns : List String) (us : List (String × Expr)) :
    Moved ρ (W.ExecutesAt below π m e ns us) (W.ExecutesAt below (ρ ++ π) m e ns us) := by
  refine .or (.guard .nothing) (.or (.guard .nothing) (.during fun m M => .answered fun r => ?_))
  match r with
  | .error _ => exact .idle _
  | .ok (none, _) => exact .idle _
  | .ok (some s, vs) =>
    dsimp only
    cases W.read (m.enter vs) s with
    | refused => exact .idle _
    | unknown => exact .idle _
    | query q =>
      rw [List.append_assoc]
      exact .during fun _ _ => .idle _
    | other p =>
      by_cases h : ns.length = 0
      · simp only [h, ↓reduceIte]
        have := Moved.returns (W := W) (π := π ++ [1]) (own := false) (m := m) (gives := []) (hb p (π ++ [0]) (m.enter vs))
        simpa only [List.append_assoc] using this
      · simp only [h, ↓reduceIte]; exact .idle _

theorem Moved.step (hb : ∀ c π m, Moved ρ (below c π m) (below c (ρ ++ π) m)) : ∀ (c : Code) (π : Place) (m : Memory), Moved ρ (c.StepWalk W below π m) (c.StepWalk W below (ρ ++ π) m)
  | .seq p q, π, m => .andThen (by simpa only [List.append_assoc] using Moved.step hb p (π ++ [0]) m) fun t => by simpa only [List.append_assoc] using Moved.step hb q (π ++ [1]) t
  | .tables cs, π, m => .or (.guard (.guard .nothing)) (.guard (.during fun _ _ => .answered fun _ => .idle _))
  | .declare ns t l v, π, m => by
    unfold Code.StepWalk
    split
    · exact .nothing
    · split
      · exact .nothing
      · refine .exist fun ms => .exist fun k => .guard (.guard ?_)
        intro o l
        exact ⟨fun ⟨h, e⟩ => ⟨_, ⟨h, rfl⟩, by rw [e]; simp [Trail.under]⟩, fun ⟨_, ⟨h, e0⟩, e⟩ => ⟨h, by rw [e, e0]; simp [Trail.under]⟩⟩
  | .set n e, π, m => by
    unfold Code.StepWalk
    cases h : m.var? n with
    | none => exact .nothing
    | some x => exact .during fun _ _ => .answered fun _ => .idle _
  | .fields ns e, π, m => by
    unfold Code.StepWalk
    by_cases h : ns.Nodup
    · simp only [h, ↓reduceIte]; exact .during fun _ _ => .answered fun _ => .idle _
    · simp only [h, ↓reduceIte]; exact .nothing
  | .ifs _ p q, π, _ => .choice (fun m => by simpa only [List.append_assoc] using Moved.step hb p (π ++ [0]) m) fun m => by simpa only [List.append_assoc] using Moved.step hb q (π ++ [1]) m
  | .hold _ _ p, π, _ => .during fun _ _ => .answered fun r => match r with
      | .ok _ => .bound fun _ => .withVar fun t => by simpa only [List.append_assoc] using Moved.step hb p (π ++ [0]) t
      | .error _ => .idle _
  | .block p, π, m => .after (by simpa only [List.append_assoc] using Moved.step hb p (π ++ [0]) m)
  | .guarded p h, π, m => .after (.caught (.after (by simpa only [List.append_assoc] using Moved.step hb p (π ++ [0]) m)) fun t => by simpa only [List.append_assoc] using Moved.step hb h (π ++ [1]) t)
  | .whilst c p, π, _ => .choice (fun m => .turn (.after (by simpa only [List.append_assoc] using Moved.step hb p (π ++ [0]) m)) fun t => by simpa only [List.append_assoc] using hb (.whilst c p) (π ++ [1]) t) fun _ => .idle _
  | .loop p, π, m => .turn (.after (by simpa only [List.append_assoc] using Moved.step hb p (π ++ [0]) m)) fun t => by simpa only [List.append_assoc] using hb (.loop p) (π ++ [1]) t
  | .repeats p c, π, m => by
    have h1 : Moved ρ (afterBy (Memory.within m.vars.length) (p.StepWalk W below (π ++ [0]) m)) (afterBy (Memory.within m.vars.length) (p.StepWalk W below (ρ ++ π ++ [0]) m)) :=
      .after (by simpa only [List.append_assoc] using Moved.step hb p (π ++ [0]) m)
    have h2 : ∀ t, Moved ρ (below (.repeats p c) (π ++ [1]) t) (below (.repeats p c) (ρ ++ π ++ [1]) t) := fun t => by simpa only [List.append_assoc] using hb (.repeats p c) (π ++ [1]) t
    exact .or (.turn h1 fun t => .choice (fun t => .idle fun o => o = .on t) h2) (.exist fun t => .two h1 (h2 t))
  | .each n rows p, π, m => .or (.guard .nothing) (.during fun _ _ => .answered (.eachRow (fun i t => by simpa only [List.append_assoc] using Moved.step hb p (π ++ [i]) t) n rows.fields _))
  | .call .., _, _ => .calls hb _ _ _ _
  | .execute .., _, _ => .executes hb _ _ _ _ _
  | .outside .., _, _ => .or (.guard .nothing) (.during fun _ _ => .idle _)
  | .start, π, m => by
    unfold Code.StepWalk
    cases m.saved with
    | some _ => exact .nothing
    | none =>
      refine .exist fun m' => .guard ?_
      exact fun o l => ⟨fun ⟨h, e⟩ => ⟨_, ⟨h, rfl⟩, by rw [e]; rfl⟩, fun ⟨_, ⟨h, e0⟩, e⟩ => ⟨h, by rw [e, e0]; rfl⟩⟩
  | .alter .., _, _ => .or (.guard .nothing) (.during fun _ _ => .answered fun _ => .idle _)
  | .zone _, _, _ => .during fun _ _ => .answered fun r => match r with
      | .ok _ => .idle _
      | .error _ => .idle _
  | .skip, _, _ | .function .., _, _ | .raise _, _, _ | .leave, _, _ | .next, _, _ | .return, _, _ | .procedure .., _, _ | .commit, _, _ | .rollback, _, _ | .passed .., _, _ => .idle _

/-- 題名: スクリプトが別のスクリプトの中のどの場所にあっても、すること、終わり方、時刻は同じで、記録の中の場所だけが、その場所の中のものになる

変数:
* `W` — スクリプトの周り
* `ρ` — 外側の場所
* `n` — 追う深さ
* `c` — スクリプト
* `π` — 内側の場所
* `m` — 始まりの状態
* `o` — 終わり方
* `l` — 行ったものの場所と時刻 -/
theorem walk_moved {W : World} {ρ : Place} : ∀ {n : Nat} {c : Code} {π : Place} {m : Memory} {o : Outcome} {l : Trail}, c.Walk W n (ρ ++ π) m o l ↔ ∃ l0, c.Walk W n π m o l0 ∧ l = Trail.under ρ l0
  | 0, c, π, m, o, l => Moved.step (W := W) (ρ := ρ) (below := fun _ _ _ => idle fun o => o = .going) (fun _ _ _ => .idle _) c π m o l
  | n + 1, c, π, m, o, l => Moved.step (W := W) (ρ := ρ) (below := Code.Walk W n) (fun _ _ _ _ _ => walk_moved) c π m o l

end Flowtract.GoogleSql.Tree.Reference
