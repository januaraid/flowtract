import Flowtract.GoogleSql.Tree.Script.ReferenceTables

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceCalm — inside a transaction no row disappears by its age

`World.Ages` takes no row while a transaction is open. So the statements inside one run as they would in a world in which nothing expires, as long as none of them ends the transaction (`Code.Calm`).
`Code.Plain.calm` shows this for all code that has no COMMIT and no ROLLBACK in it, nor in the procedures it can call and the texts it can execute.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)

variable {W : World}

/-- 意味: 開いているトランザクションの中で、手続きが `procs` のとき、`p` のすることが、行が期限によって消えない周りでも、`p` のすることであること。 -/
def Code.Calm (W : World) (procs : List (String × Procedure)) (p : Code) : Prop := ∀ n m o, m.saved.isSome = true → m.procs = procs → p.Run W n m o → p.Run W.still n m o

/-- 意味: `p` に、`COMMIT` と `ROLLBACK` が無いこと。`x` は、`EXECUTE IMMEDIATE` があってよいか。手続きを作る文は、トランザクションの中では失敗するので、その本体は問わない。 -/
def Code.Plain (x : Prop) : Code → Prop
  | .commit | .rollback => False
  | .seq p q | .ifs _ p q | .guarded p q => p.Plain x ∧ q.Plain x
  | .block p | .whilst _ p | .repeats p _ | .loop p | .each _ _ p | .hold _ _ p => p.Plain x
  | .execute .. => x
  | _ => True

/-- What stays the same inside a transaction. -/
abbrev Memory.Same (c : Option Saved × List (String × Procedure)) (m : Memory) : Prop := (m.saved, m.procs) = c

/-- 意味: 終わり方の状態で、開いているトランザクションと手続きが `c` であること。 -/
def Outcome.Same (c : Option Saved × List (String × Procedure)) : Outcome → Prop
  | .on m | .failed m | .returned m | .broke m | .again m => m.Same c
  | .unknown | .going => True

/-- 意味: `R` の終わり方が、どれも `R'` の終わり方で、開いているトランザクションと手続きが `c` のままであること。 -/
def Hushed (c : Option Saved × List (String × Procedure)) (R R' : Outcome → Prop) : Prop := ∀ o, R o → R' o ∧ o.Same c

namespace Hushed
variable {c : Option Saved × List (String × Procedure)} {R R' N N' : Outcome → Prop} {m : Memory}

theorem self (h : ∀ o, R o → o.Same c) : Hushed c R R := fun o ho => ⟨ho, h o ho⟩

theorem or (h : Hushed c R R') (h' : Hushed c N N') : Hushed c (fun o => R o ∨ N o) (fun o => R' o ∨ N' o) :=
  fun o ho => ho.elim (fun h1 => ⟨.inl (h o h1).1, (h o h1).2⟩) fun h1 => ⟨.inr (h' o h1).1, (h' o h1).2⟩

theorem also {p : Prop} (h : Hushed c R R') : Hushed c (fun o => p ∧ R o) (fun o => p ∧ R' o) := fun o ho => ⟨⟨ho.1, (h o ho.2).1⟩, (h o ho.2).2⟩

theorem answered {β : Type} {A : Option β → Prop} {Q Q' : β → Outcome → Prop} (h : ∀ b, A (some b) → Hushed c (Q b) (Q' b)) : Hushed c (answered A Q) (answered A Q') := by
  rintro o (⟨b, h1, h2⟩ | ⟨h1, rfl⟩)
  · exact ⟨.inl ⟨b, h1, (h b h1 o h2).1⟩, (h b h1 o h2).2⟩
  · exact ⟨.inr ⟨h1, rfl⟩, trivial⟩

theorem ages {m' : Memory} (hm : m.Same c) (h : W.Ages m m') : m'.Same c := by obtain ⟨_, _, _, _, _, rfl⟩ := h; exact hm

theorem during (hc : c.1.isSome = true) {Q Q' : Memory → Meaning → Outcome → Prop} (hm : m.Same c) (h : ∀ m, m.Same c → ∀ M, Hushed c (Q m M) (Q' m M)) : Hushed c (W.During m Q) (W.still.During m Q') :=
  fun o ⟨m', M, h0, h1, h2⟩ => ⟨⟨m', M, (ages_inside (by cases hm; exact hc)).1 h0, h1, (h m' (ages hm h0) M o h2).1⟩, (h m' (ages hm h0) M o h2).2⟩

theorem bound {u : Ty} {v : Value} {K K' : Value → Outcome → Prop} (hm : m.Same c) (h : ∀ w, Hushed c (K w) (K' w)) : Hushed c (bound u v K m) (bound u v K' m) := by
  rintro o (⟨w, h1, h2⟩ | ⟨e, h1, rfl⟩)
  · exact ⟨.inl ⟨w, h1, (h w o h2).1⟩, (h w o h2).2⟩
  · exact ⟨.inr ⟨e, h1, rfl⟩, hm⟩

theorem andThen {Q Q' : Memory → Outcome → Prop} (h : Hushed c R R') (hq : ∀ t, t.Same c → Hushed c (Q t) (Q' t)) : Hushed c (andThen R Q) (andThen R' Q') := by
  rintro o (⟨t, h1, h2⟩ | ⟨h1, h2⟩)
  · obtain ⟨h3, h4⟩ := h _ h1; obtain ⟨h5, h6⟩ := hq t h4 o h2; exact ⟨.inl ⟨t, h3, h5⟩, h6⟩
  · exact ⟨.inr ⟨(h o h1).1, h2⟩, (h o h1).2⟩

theorem caught {Q Q' : Memory → Outcome → Prop} (h : Hushed c R R') (hq : ∀ t, t.Same c → Hushed c (Q t) (Q' t)) : Hushed c (caught R Q) (caught R' Q') := by
  rintro o (⟨t, h1, h2⟩ | ⟨h1, h2⟩)
  · obtain ⟨h3, h4⟩ := h _ h1; obtain ⟨h5, h6⟩ := hq t h4 o h2; exact ⟨.inl ⟨t, h3, h5⟩, h6⟩
  · exact ⟨.inr ⟨(h o h1).1, h2⟩, (h o h1).2⟩

theorem turn {Q Q' : Memory → Outcome → Prop} (h : Hushed c R R') (hq : ∀ t, t.Same c → Hushed c (Q t) (Q' t)) : Hushed c (turn R Q) (turn R' Q') := by
  rintro o (⟨t, h1, h2⟩ | ⟨t, h1, rfl⟩ | ⟨h1, h2⟩)
  · have h4 : t.Same c := h1.elim (fun h1 => (h _ h1).2) fun h1 => (h _ h1).2
    obtain ⟨h5, h6⟩ := hq t h4 o h2
    exact ⟨.inl ⟨t, h1.imp (fun h1 => (h _ h1).1) fun h1 => (h _ h1).1, h5⟩, h6⟩
  · obtain ⟨h3, h4⟩ := h _ h1; exact ⟨.inr (.inl ⟨t, h3, rfl⟩), h4⟩
  · exact ⟨.inr (.inr ⟨(h o h1).1, h2⟩), (h o h1).2⟩

theorem after {k : Nat} (h : Hushed c R R') : Hushed c (after (Memory.within k) R) (after (Memory.within k) R') := by
  rintro o ⟨x, h1, rfl⟩
  obtain ⟨h3, h4⟩ := h x h1
  exact ⟨⟨x, h3, rfl⟩, by cases x <;> exact h4⟩

theorem withVar {x : Var} {Q Q' : Memory → Outcome → Prop} (hm : m.Same c) (h : ∀ t, t.Same c → Hushed c (Q t) (Q' t)) : Hushed c (withVar Q x m) (withVar Q' x m) := after (h _ hm)

theorem rounds {F F' : List Value → Memory → Outcome → Prop} (h : ∀ r t, t.Same c → Hushed c (F r t) (F' r t)) : ∀ (l : List (List Value)) {m : Memory}, m.Same c →
    Hushed c (rounds F l m) (rounds F' l m)
  | [], _, hm => by rintro _ rfl; exact ⟨rfl, hm⟩
  | r :: rs, _, hm => .turn (h r _ hm) fun _ ht => rounds h rs ht

theorem choice (hc : c.1.isSome = true) {e : Expr} (hm : m.Same c) {Y Y' N N' : Memory → Outcome → Prop} (h : ∀ t, t.Same c → Hushed c (Y t) (Y' t)) (h' : ∀ t, t.Same c → Hushed c (N t) (N' t)) :
    Hushed c (W.Choice m e Y N) (W.still.Choice m e Y' N') := by
  refine during hc hm fun m hm M => answered (A := W.Test M m e) fun b _ => ?_
  match b with
  | some true => exact h m hm
  | some false => exact h' m hm
  | none => rintro _ rfl; exact ⟨rfl, hm⟩

theorem fails (hm : m.Same c) : Hushed c (fun o => o = .failed m) (fun o => o = .failed m) := .self fun _ h => by subst h; exact hm

theorem touched {ns : List String} {t : Memory} (hm : m.Same c) (h : Touched ns m t) : t.Same c := by obtain ⟨_, rfl, _⟩ := h; exact hm

theorem assigned (hm : m.Same c) {ns : List String} : ∀ (r : Except Err (List Value)), Hushed c (Assigned m ns r) (Assigned m ns r)
  | .ok _ => .self fun _ h => by cases h; exact hm
  | .error _ => .self fun _ ⟨_, h, e⟩ => by subst e; exact touched hm h

/-- A body that leaves the transaction alone gives back to its caller. -/
theorem returns (hc : c.1.isSome = true) {own : Bool} {l : List (String × String)} (hm : m.Same c) (h : Hushed c R R') : Hushed c (W.Returns own m l R) (W.still.Returns own m l R') := by
  have back : ∀ {k z t}, Memory.Same c t → (Memory.back k z m t).Same c := fun h => h
  have closed : ∀ {t t'}, Memory.Same c t → Closes m t t' → t' = t := fun ht h => h.elim id fun h => absurd ((Prod.mk.inj (ht.trans hm.symm)).1) h.1.2
  rintro o ⟨k, z, hz, h1⟩
  rcases h1 with ⟨t, t', h1, h2, h3⟩ | ⟨t, t', h1, h2, h3, rfl⟩ | ⟨t, h1, rfl⟩ | ⟨t, t', h1, h2, rfl⟩ | ⟨t, h1, rfl⟩ | ⟨h1, h2⟩
  · have ht : t.Same c := h1.elim (fun h1 => (h _ h1).2) fun h1 => (h _ h1).2
    cases closed ht h2
    obtain ⟨h4, h5⟩ := during (Q' := fun t' M => Reference.answered (Outs M (m.back k z t') t' l) (Assigned (m.back k z t') (l.map (·.2)))) hc ht (fun t ht M => answered fun r _ => assigned (back ht) r) o h3
    exact ⟨⟨k, z, hz, .inl ⟨t, t, h1.imp (fun h1 => (h _ h1).1) fun h1 => (h _ h1).1, .inl rfl, h4⟩⟩, h5⟩
  · have ht : t.Same c := h1.elim (fun h1 => (h _ h1).2) fun h1 => (h _ h1).2
    exact absurd ((Prod.mk.inj (ht.trans hm.symm)).1) h2.2
  · exact ⟨⟨k, z, hz, .inr (.inr (.inl ⟨t, (h _ h1).1, rfl⟩))⟩, back (h _ h1).2⟩
  · cases closed (h _ h1).2 h2
    exact ⟨⟨k, z, hz, .inr (.inr (.inr (.inl ⟨t, t, (h _ h1).1, .inl rfl, rfl⟩)))⟩, back (h _ h1).2⟩
  · exact ⟨⟨k, z, hz, .inr (.inr (.inr (.inr (.inl ⟨t, h1.imp (fun h1 => (h _ h1).1) fun h1 => (h _ h1).1, rfl⟩))))⟩, trivial⟩
  · exact ⟨⟨k, z, hz, .inr (.inr (.inr (.inr (.inr ⟨(h _ h1).1, h2⟩))))⟩, (h _ h1).2⟩

end Hushed

section
variable {c : Option Saved × List (String × Procedure)} {x : Prop}

theorem steps_still {M : Meaning} {m : Memory} : ∀ (cs : List Command) (st : State), W.still.Steps M m cs st = W.Steps M m cs st
  | [], _ => rfl
  | c :: cs, st => by simp only [World.Steps, steps_still cs]; rfl

theorem step_calm (hc : c.1.isSome = true) (hp : ∀ n q, c.2.lookup n = some q → q.body.Plain x) (hx : x → ∀ m s q, W.read m s = .other q → q.Plain x) {B B' : Code → Memory → Outcome → Prop}
    (hb : ∀ p, p.Plain x → ∀ m, m.Same c → Hushed c (B p m) (B' p m)) : ∀ (p : Code), p.Plain x → ∀ m, m.Same c → Hushed c (p.Step W B m) (p.Step W.still B' m)
  | .skip, _, _, hm | .raise _, _, _, hm | .leave, _, _, hm | .next, _, _, hm | .return, _, _, hm => by rintro _ rfl; exact ⟨rfl, hm⟩
  | .commit, h, _, _ | .rollback, h, _, _ => h.elim
  | .start, _, m, hm => fun o ho => by
    obtain ⟨v, hs⟩ := Option.isSome_iff_exists.1 (show m.saved.isSome = true by rw [show m.saved = c.1 from congrArg Prod.fst hm]; exact hc)
    replace ho : W.Started m o := ho
    show W.still.Started m o ∧ _
    unfold World.Started at ho ⊢
    rw [hs] at ho ⊢
    cases ho; exact ⟨rfl, hm⟩
  | .seq p q, h, m, hm => .andThen (step_calm hc hp hx hb p h.1 m hm) (step_calm hc hp hx hb q h.2)
  | .tables cs, _, m, hm => by
    rintro o (⟨h1, h2, rfl⟩ | ⟨h1, h2⟩)
    · exact ⟨.inl ⟨h1, h2, rfl⟩, hm⟩
    · obtain ⟨h3, h4⟩ := Hushed.during (Q' := fun m M => answered (W.still.Steps M m cs m.tables) fun r o => o = wrote m r) hc hm (fun m hm M => by rw [steps_still]; exact .answered fun r _ => .self fun o ho => by subst ho; cases r <;> exact hm) o h2
      exact ⟨.inr ⟨h1, h3⟩, h4⟩
  | .function .., _, m, hm | .procedure .., _, m, hm => by
    have made : ∀ {b k mode t o}, Memory.Same c t → Made b k mode m t o → o.Same c := by
      rintro b k mode t o ht (⟨_, rfl⟩ | h)
      · exact hm
      · cases mode with
        | replace => cases h; exact ht
        | _ => rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    have hs : m.saved.isSome = true := by rw [show m.saved = c.1 from congrArg Prod.fst hm]; exact hc
    refine .self fun o ho => ?_
    simp only [Code.Step] at ho
    split at ho
    · cases ho; exact hm
    · first | exact absurd hs (by assumption) | (refine made ?_ ho; exact hm)
  | .declare ns t l v, _, m, hm => by
    intro o ho
    simp only [Code.Step] at ho ⊢
    split at ho
    · rename_i h1; rw [ite_eq_left h1]; cases ho; exact ⟨rfl, trivial⟩
    split at ho
    · rename_i h1 h2; rw [ite_eq_right h1, ite_eq_left h2]; cases ho; exact ⟨rfl, hm⟩
    · rename_i h1 h2
      rw [ite_eq_right h1, ite_eq_right h2]
      obtain ⟨ms, k, h3, h4, ho⟩ := ho
      have go : ∀ (ms : List Memory) {m : Memory}, m.Same c → W.Passing m ms k → W.still.Passing m ms k ∧ k.Same c := by
        intro ms
        induction ms with
        | nil => intro m hm h; cases h; exact ⟨rfl, hm⟩
        | cons s ss ih => intro m hm h; exact ⟨⟨(ages_inside (by cases hm; exact hc)).1 h.1, (ih (Hushed.ages hm h.1) h.2).1⟩, (ih (Hushed.ages hm h.1) h.2).2⟩
      obtain ⟨h5, h6⟩ := go ms hm h4
      refine ⟨⟨ms, k, h3, h5, ho⟩, ?_⟩
      rcases ho with ⟨r, _, ho⟩ | ⟨_, rfl⟩
      · cases r <;> cases ho <;> exact h6
      · trivial
  | .set n e, _, m, hm => by
    simp only [Code.Step]
    split
    · exact .fails hm
    · exact .during hc hm fun m hm M => .answered fun r _ => .assigned hm _
  | .fields ns e, _, m, hm => by
    simp only [Code.Step]
    split
    · exact .during hc hm fun m hm M => .answered fun r _ => .assigned hm _
    · exact .fails hm
  | .ifs e p q, h, m, hm => .choice hc hm (step_calm hc hp hx hb p h.1) (step_calm hc hp hx hb q h.2)
  | .hold n e p, h, m, hm => .during hc hm fun m hm M => .answered fun r _ => by
    cases r with
    | ok v => exact .bound hm fun w => .withVar hm (step_calm hc hp hx hb p h)
    | error e => exact .fails hm
  | .block p, h, m, hm => .after (step_calm hc hp hx hb p h m hm)
  | .guarded p q, h, m, hm => .after (.caught (.after (step_calm hc hp hx hb p h.1 m hm)) (step_calm hc hp hx hb q h.2))
  | .whilst e p, h, m, hm => .choice hc hm (fun m hm => .turn (.after (step_calm hc hp hx hb p h m hm)) (hb (.whilst e p) h)) (by rintro _ hm _ rfl; exact ⟨rfl, hm⟩)
  | .repeats p e, h, m, hm => by
    have h1 := Hushed.after (k := m.vars.length) (step_calm hc hp hx hb p h m hm)
    rintro o (h2 | ⟨t, h2, h3⟩)
    · obtain ⟨h4, h5⟩ := Hushed.turn (Q' := fun t => W.still.Choice t e (fun t o => o = .on t) (B' (.repeats p e))) h1 (fun t ht => .choice hc ht (by rintro _ ht _ rfl; exact ⟨rfl, ht⟩) (hb (.repeats p e) h)) o h2
      exact ⟨.inl h4, h5⟩
    · obtain ⟨h4, h5⟩ := h1 _ h2
      obtain ⟨h6, h7⟩ := hb (.repeats p e) h t h5 o h3
      exact ⟨.inr ⟨t, h4, h6⟩, h7⟩
  | .loop p, h, m, hm => .turn (.after (step_calm hc hp hx hb p h m hm)) (hb (.loop p) h)
  | .each n rows p, h, m, hm => .or (by rintro _ ⟨h1, rfl⟩; exact ⟨⟨h1, rfl⟩, hm⟩) (.during hc hm fun m hm M => .answered fun r _ => by
    cases r with
    | ok l => exact .rounds (fun _ _ ht => .bound ht fun _ => .withVar ht (step_calm hc hp hx hb p h)) l hm
    | error e => exact .fails hm)
  | .call n as, _, m, hm => .or (by rintro _ ⟨h1, rfl⟩; exact ⟨⟨h1, rfl⟩, hm⟩) (by
    have := hp n
    rw [← show m.procs = c.2 from congrArg Prod.snd hm] at this
    refine .also ?_
    cases h3 : m.procs.lookup n with
    | none => rintro _ rfl; exact ⟨rfl, trivial⟩
    | some q =>
      have hq := this q h3
      dsimp only
      split
      · refine .or (by rintro _ ⟨h1, rfl⟩; exact ⟨⟨h1, rfl⟩, hm⟩) (.during hc hm fun m hm M => .answered (A := All (W.Passes M m) (q.params.zip as)) fun r _ => ?_)
        cases r with
        | ok vs => exact fun o ⟨z, hz, h4⟩ => (Hushed.returns hc hm (hb q.body hq { m.enter vs with zone := z, depth := m.depth + 1 } hm) o h4).imp_left fun h => ⟨z, hz, h⟩
        | error e => exact .fails hm
      · exact .fails hm)
  | .execute e ns us, h, m, hm => .or (by rintro _ ⟨h1, rfl⟩; exact ⟨⟨h1, rfl⟩, hm⟩) (.or (by rintro _ ⟨h1, rfl⟩; exact ⟨⟨h1, rfl⟩, hm⟩) (.during hc hm fun m hm M => .answered fun r _ => by
    match r with
    | .error _ => exact .fails hm
    | .ok (none, _) => exact .or (.fails hm) (.or (by rintro _ rfl; exact ⟨rfl, hm⟩) (.answered fun r _ => .assigned hm r))
    | .ok (some s, vs) =>
      dsimp only
      show Hushed c (fun o => _) (fun o => _)
      have e : W.still.read = W.read := rfl
      rw [e]
      cases hr : W.read (m.enter vs) s with
      | refused => exact .fails hm
      | unknown => rintro _ rfl; exact ⟨rfl, trivial⟩
      | query q =>
        refine .during hc hm fun m hm N => ?_
        split
        · exact .answered fun r _ => .self fun o ho => by subst ho; cases r <;> exact hm
        split
        · exact .answered fun r _ => .assigned hm r
        · exact .fails hm
      | other p =>
        dsimp only
        split
        · exact .returns hc hm (hb p (hx h _ _ _ hr) _ hm)
        · exact .fails hm))
  | .outside n e as ts ns, _, m, hm => .or (by rintro _ ⟨h1, rfl⟩; exact ⟨⟨h1, rfl⟩, hm⟩) (.during hc hm fun m hm M => by
    have spoilt : Hushed c (Spoilt m ts ns) (Spoilt m ts ns) := .self fun _ ⟨_, _, h, e⟩ => by subst e; have := Hushed.touched hm h; exact this
    refine .answered fun r _ => ?_
    match r with
    | .error _ => exact .fails hm
    | .ok false => exact .or (.fails hm) (.or (by rintro _ rfl; exact ⟨rfl, hm⟩) (.answered fun r _ => .assigned hm r))
    | .ok true =>
    refine .answered fun r _ => ?_
    cases r with
    | error _ => exact .fails hm
    | ok vs =>
      refine .answered fun r _ => ?_
      cases r with
      | error _ => exact spoilt
      | ok y =>
        refine .answered fun r _ => ?_
        cases r with
        | error _ => exact spoilt
        | ok vs => rintro _ rfl; exact ⟨rfl, hm⟩)
  | .alter n before as, _, m, hm => .or (by rintro _ ⟨h1, rfl⟩; exact ⟨⟨h1, rfl⟩, hm⟩) (.during hc hm fun m hm M => .answered fun r _ => .self fun o ho => by subst ho; cases r <;> exact hm)
  | .passed .., _, m, hm => .self fun o ho => by rcases ho with ⟨_, rfl⟩ | rfl <;> exact hm
  | .zone e, _, m, hm => .during hc hm fun m hm M => .answered fun r _ => .self fun o ho => by
    cases r with
    | ok v => rcases ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hm
    | error e => cases ho; exact hm

theorem run_calm (hc : c.1.isSome = true) (hp : ∀ n q, c.2.lookup n = some q → q.body.Plain x) (hx : x → ∀ m s q, W.read m s = .other q → q.Plain x) :
    ∀ (n : Nat) (p : Code), p.Plain x → ∀ m, m.Same c → Hushed c (p.Run W n m) (p.Run W.still n m)
  | 0 => step_calm hc hp hx fun _ _ _ _ => by rintro _ rfl; exact ⟨rfl, trivial⟩
  | n + 1 => step_calm hc hp hx (run_calm hc hp hx n)

end

/-- 題名: `COMMIT` も `ROLLBACK` も無い、トランザクションの中のスクリプトは、行が期限によって消えない周りと同じことをする

変数:
* `W` — スクリプトの周り
* `procs` — 前に作った手続き。その本体にも、`COMMIT` と `ROLLBACK` が無い
* `x` — `EXECUTE IMMEDIATE` があってよいか。あるなら、読む文字列のどれにも、`COMMIT` と `ROLLBACK` が無い
* `p` — 中の文 -/
theorem Code.Plain.calm {procs : List (String × Procedure)} {x : Prop} {p : Code} (h : p.Plain x) (hp : ∀ n q, procs.lookup n = some q → q.body.Plain x) (hx : x → ∀ m s q, W.read m s = .other q → q.Plain x) :
    p.Calm W procs := fun n m o hs e ho => (run_calm (c := (m.saved, procs)) hs hp hx n p h m (by rw [← e]) o ho).1

end Flowtract.GoogleSql.Tree.Reference
