import Flowtract.GoogleSql.Tree.Script.ReferenceSim

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceLoops — loops that were written out round by round

The reader writes a loop as so many rounds as it computed, and asks the condition in every round: where the script would leave earlier, or go on behind the last round, the read script fails (`Control.Loop.turns`). So
whatever number was computed, the read script can do what the loop does, or it can fail. No theorem here asks that the number is right.

* `Sim.whilst_last`, `Sim.whilst_turn` — WHILE: the last question, and one round more.
* `Sim.repeats_last`, `Sim.repeats_turn` — REPEAT.
* `Sim.loop_last`, `Sim.loop_turn` — LOOP with one `IF c THEN BREAK; END IF;` among its own statements.
* `sim_each` — FOR over rows that are the same at every time.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)
open Control (Flow Out)

variable {W : World} {α σ : Type} {L L1 L2 L' : Memory → σ → Prop} {X : Walk α σ} {n : Nat} {m : Memory} {s : σ} {o : Outcome} {f g : Flow α} {z : Prop}

/-! ## One outcome -/

/-- 意味: 書かれたものの終わり方 `o` に対して、読んだ `f` が、`L'` で対応する状態で終わりうるか、失敗しうること。 -/
def Meets (z : Prop) (L' : Memory → σ → Prop) (X : Walk α σ) (f : Flow α) (s : σ) (o : Outcome) : Prop :=
  (∀ t, o = .on t → (∃ u, X.Ends f s (.on u) ∧ L' t u) ∨ ∃ u, X.Ends f s (.fail u)) ∧ (o.halts z → ∃ u, X.Ends f s (.fail u))

theorem Meets.mono {z z' : Prop} (h : Meets z L' X f s o) (hz : z' → z) : Meets z' L' X f s o := ⟨h.1, fun hh => h.2 (hh.mono hz)⟩

theorem Sim.meets {p : Code} (h : Sim W L L' X p f) (hm : L m s) (ho : p.Run W n m o) : Meets (deep f m ≤ n) L' X f s o :=
  ⟨fun t e => (h n m s hm).1 t (e ▸ ho), (h n m s hm).2 o ho⟩

theorem Sim.of {p : Code} (h : ∀ n m s, L m s → ∀ o, p.Run W n m o → Meets (deep f m ≤ n) L' X f s o) : Sim W L L' X p f := fun n m s hm =>
  ⟨fun t ht => (h n m s hm _ ht).1 t rfl, fun o ho => (h n m s hm o ho).2⟩

theorem Meets.fail (h : ∃ u, X.Ends f s (.fail u)) : Meets z L' X f s o := ⟨fun _ _ => .inr h, fun _ => h⟩

theorem Meets.quiet (h : ∀ t, o ≠ .on t) (h' : ¬ o.halts z) : Meets z L' X f s o := ⟨fun t e => absurd e (h t), fun ho => absurd ho h'⟩

/-- What follows is met from every state in which the part before can end. -/
theorem Meets.append {t : Memory} (h : Meets z L1 X f s (.on t)) (hg : ∀ u, L1 t u → Meets z L' X g u o) : Meets z L' X (f.append g) s o := by
  have stop : (∃ u, X.Ends f s (.fail u)) → ∃ u, X.Ends (f.append g) s (.fail u) := fun ⟨u, hu⟩ => ⟨u, Walk.ends_append.2 (.inl ⟨u, rfl, hu⟩)⟩
  rcases h.1 t rfl with ⟨u, h1, h2⟩ | h1
  · obtain ⟨h3, h4⟩ := hg u h2
    exact ⟨fun v e => (h3 v e).imp (fun ⟨w, h5, h6⟩ => ⟨w, Walk.ends_append.2 (.inr ⟨u, h1, h5⟩), h6⟩) fun ⟨w, h5⟩ => ⟨w, Walk.ends_append.2 (.inr ⟨u, h1, h5⟩)⟩,
      fun ho => (h4 ho).elim fun w h5 => ⟨w, Walk.ends_append.2 (.inr ⟨u, h1, h5⟩)⟩⟩
  · exact .fail (stop h1)

theorem Meets.halted {t : Outcome} (h : Meets z L1 X f s t) (ht : t.halts z) : Meets z L' X (f.append g) s o :=
  .fail ((h.2 ht).elim fun u hu => ⟨u, Walk.ends_append.2 (.inl ⟨u, rfl, hu⟩)⟩)

/-- The end of the variables of a round. -/
theorem Meets.within {k : Nat} (h : Meets z L1 X f s o) (hl : ∀ t u, L1 t u → L2 (t.within k) u) : Meets z L2 X f s (o.map (Memory.within k)) := by
  refine ⟨fun t e => ?_, fun ho => h.2 (halts_map.1 ho)⟩
  cases o <;> cases e
  exact (h.1 _ rfl).imp_left fun ⟨u, h1, h2⟩ => ⟨u, h1, hl _ _ h2⟩

theorem raise_meets {r : α} : Meets z L' X (.raise r .done) s o := .fail ⟨s, rfl⟩

/-- A part that was read and does nothing. -/
theorem idle_meets {t : Memory} (hg : ∀ v, X.Ends g v (.on v)) (h : L' t s) : Meets z L' X g s (.on t) := ⟨fun _ e => by cases e; exact .inl ⟨s, hg s, h⟩, fun h => h.elim⟩

/-- **A condition**, whatever stands behind it. -/
theorem choice_meets {e : Expr} {c a b : α} {Y N : Memory → Outcome → Prop} (hc : SimTest W L X e c) (hm : L m s) (ho : W.Choice m e Y N o)
    (hy : ∀ k v, W.Ages m k → L k v → Y k o → Meets z L' X f v o) (hn : ∀ k v, W.Ages m k → L k v → N k o → Meets z L' X g v o) :
    Meets z L' X (.ifs c a b f g .done) s o := by
  have out : ∀ {o}, X.choice c (X.Ends f) (X.Ends g) s o → X.Ends (Flow.ifs c a b f g .done) s o := fun ho => on_pure.2 ho
  obtain ⟨k, M, hk, hM, ⟨b, h1, h2⟩ | ⟨_, h2⟩⟩ := ho
  · obtain ⟨v, hv, h3 | h3⟩ := hc m s hm k M hk hM b h1
    · match b, h2 with
      | some true, h2 =>
        obtain ⟨h4, h5⟩ := hy k v hk hv h2
        exact ⟨fun t e => (h4 t e).imp (fun ⟨u, h6, h7⟩ => ⟨u, out (.inr (.inl ⟨v, h3, h6⟩)), h7⟩) fun ⟨u, h6⟩ => ⟨u, out (.inr (.inl ⟨v, h3, h6⟩))⟩,
          fun h => (h5 h).imp fun u h6 => out (.inr (.inl ⟨v, h3, h6⟩))⟩
      | some false, h2 =>
        obtain ⟨h4, h5⟩ := hn k v hk hv h2
        exact ⟨fun t e => (h4 t e).imp (fun ⟨u, h6, h7⟩ => ⟨u, out (.inr (.inr ⟨v, h3, h6⟩)), h7⟩) fun ⟨u, h6⟩ => ⟨u, out (.inr (.inr ⟨v, h3, h6⟩))⟩,
          fun h => (h5 h).imp fun u h6 => out (.inr (.inr ⟨v, h3, h6⟩))⟩
      | none, _ => exact .fail ⟨v, out (.inl ⟨v, h3, rfl⟩)⟩
    · exact .fail ⟨v, out (.inl ⟨v, h3, rfl⟩)⟩
  · subst h2; exact .quiet nofun id

/-- **One round and what follows.** BREAK and CONTINUE do not come out of a part that was read. -/
theorem turn_meets {R : Outcome → Prop} {Q : Memory → Outcome → Prop} (hr : ∀ x, R x → Meets z L1 X f s x) (hq : ∀ t u, R (.on t) → L1 t u → Q t o → Meets z L' X g u o) (h : turn R Q o) : Meets z L' X (f.append g) s o := by
  rcases h with ⟨t, h1 | h1, h2⟩ | ⟨t, h1, _⟩ | ⟨h1, h2⟩
  · exact (hr _ h1).append fun u hu => hq t u h1 hu h2
  · exact (hr _ h1).halted trivial
  · exact (hr _ h1).halted trivial
  · by_cases h3 : o.halts z
    · exact (hr _ h1).halted h3
    · exact .quiet (fun t e => by subst e; exact h2.elim) h3

theorem after_meets {p : Code} {k : Nat} {x : Outcome} (hp : Sim W L L1 X p f) (hm : L m s) (hl : ∀ t u, L1 t u → L2 (t.within k) u) (h : after (Memory.within k) (p.Run W n m) x) : Meets (deep f m ≤ n) L2 X f s x := by
  obtain ⟨y, h1, rfl⟩ := h
  exact (hp.meets hm h1).within hl

/-- What is said of the next round: it is not followed any more, or it is a run of the loop, followed one step less deep. -/
def Below (W : World) (n : Nat) (below : Code → Memory → Outcome → Prop) : Prop := (n = 0 ∧ below = fun _ _ o => o = .going) ∨ ∃ k, n = k + 1 ∧ below = Code.Run W k

theorem below_meets {p : Code} (h : Sim W L L' X p f) (hm : L m s) {below : Code → Memory → Outcome → Prop} (hb : Below W n below) (hz : z → deep f m < n) (ho : below p m o) : Meets z L' X f s o := by
  rcases hb with ⟨rfl, rfl⟩ | ⟨k, rfl, rfl⟩
  · subst ho; exact .quiet nofun fun h => absurd (hz h) (Nat.not_lt_zero _)
  · exact (h.meets hm ho).mono fun h => Nat.le_of_lt_succ (hz h)

theorem run_below (W : World) (n : Nat) : ∃ below : Code → Memory → Outcome → Prop, Below W n below ∧ ∀ p, Code.Run W n p = p.Step W below := by
  cases n with
  | zero => exact ⟨_, .inl ⟨rfl, rfl⟩, fun _ => rfl⟩
  | succ n => exact ⟨_, .inr ⟨n, rfl, rfl⟩, fun _ => rfl⟩

/-! ## WHILE, REPEAT, LOOP -/

variable {e : Expr} {p q : Code} {c a b r : α}

/-- The depth is enough for a part, if it is enough for the whole. -/
local macro "deeper" : tactic => `(tactic| (intro h; simp only [deep, Flow.size, size_append] at h ⊢; omega))

theorem after_depth {k : Nat} {t : Memory} (h : after (Memory.within k) (p.Run W n m) (.on t)) : t.depth = m.depth := SameDepth.within (run_depth W n p m) _ h

/-- 題名: WHILE の条件をもう一度調べ、TRUE なら失敗すると読んだものは、WHILE のすることを許すか、失敗しうる

変数:
* `W` — スクリプトの周り
* `L` — 状態の対応
* `L'` — 後の状態の対応
* `X` — 読んだもののすること
* `e` — 書かれた条件
* `p` — 書かれた本体
* `c` — 読んだ条件
* `g` — 読んだ、抜けるときの部分 -/
theorem Sim.whilst_last (hc : SimTest W L X e c) (hg : ∀ v, X.Ends g v (.on v)) : Sim W L L X (.whilst e p) (.ifs c a b (.raise r .done) g .done) := .of fun n m s hm o ho => by
  obtain ⟨below, _, hr⟩ := run_below W n
  rw [hr] at ho
  exact choice_meets hc hm ho (fun _ _ _ _ _ => raise_meets) fun k v _ hv h => by cases h; exact idle_meets hg hv

/-- 題名: WHILE の条件を調べ、FALSE なら失敗し、TRUE なら本体と残りを行うと読んだものは、残りが WHILE のすることを許すなら、WHILE のすることを許すか、失敗しうる

変数:
* `W` — スクリプトの周り
* `L` — 前の状態の対応
* `L1` — 本体の後の状態の対応
* `L2` — 本体の変数が終わった後の状態の対応
* `L'` — 後の状態の対応
* `X` — 読んだもののすること
* `e` — 書かれた条件
* `p` — 書かれた本体
* `f` — 読んだ本体
* `g` — 読んだ残り
* `c` — 読んだ条件 -/
theorem Sim.whilst_turn (hc : SimTest W L X e c) (hp : Sim W L L1 X p f) (hl : ∀ m s t u, L m s → L1 t u → L2 (t.within m.vars.length) u) (hg : Sim W L2 L' X (.whilst e p) g) :
    Sim W L L' X (.whilst e p) (.ifs c a b (f.append g) (.raise r .done) .done) := .of fun n m s hm o ho => by
  obtain ⟨below, hb, hr⟩ := run_below W n
  rw [hr] at ho
  exact choice_meets hc hm ho (fun k v hk hv h => turn_meets (fun x hx => (after_meets (n := n) hp hv (hl _ _ · · hv) (by rw [hr]; exact hx)).mono (by have := SameDepth.ages hk; deeper))
    (fun t u h1 hu => below_meets hg hu hb (by have := (after_depth (n := n) (by rw [hr]; exact h1)).trans (SameDepth.ages hk); deeper)) h) fun _ _ _ _ _ => raise_meets

/-- 題名: REPEAT の本体を行い、条件が FALSE なら失敗すると読んだものは、REPEAT のすることを許すか、失敗しうる

変数:
* `W` — スクリプトの周り
* `L` — 前の状態の対応
* `L1` — 本体の後の状態の対応
* `L2` — 本体の変数が終わった後の状態の対応
* `X` — 読んだもののすること
* `e` — 書かれた条件
* `p` — 書かれた本体
* `f` — 読んだ本体
* `g` — 読んだ、抜けるときの部分
* `c` — 読んだ条件 -/
theorem Sim.repeats_last (hc : SimTest W L2 X e c) (hg : ∀ v, X.Ends g v (.on v)) (hp : Sim W L L1 X p f) (hl : ∀ m s t u, L m s → L1 t u → L2 (t.within m.vars.length) u) :
    Sim W L L2 X (.repeats p e) (f.append (.ifs c a b g (.raise r .done) .done)) := .of fun n m s hm o ho => by
  obtain ⟨below, _, hr⟩ := run_below W n
  rw [hr] at ho
  have body : ∀ x, after (Memory.within m.vars.length) (p.Step W below m) x → Meets (deep (f.append (.ifs c a b g (.raise r .done) .done)) m ≤ n) L2 X f s x := fun x hx => (after_meets (n := n) hp hm (hl _ _ · · hm) (by rw [hr]; exact hx)).mono (by deeper)
  rcases ho with h | ⟨t, h, _⟩
  · exact turn_meets body (fun t u _ hu h => choice_meets hc hu h (fun _ _ _ hv h => by cases h; exact idle_meets hg hv) fun _ _ _ _ _ => raise_meets) h
  · exact (body _ h).halted trivial

/-- 題名: REPEAT の本体を行い、条件が TRUE なら失敗し、FALSE なら残りを行うと読んだものは、残りが REPEAT のすることを許すなら、REPEAT のすることを許すか、失敗しうる

変数:
* `W` — スクリプトの周り
* `L` — 前の状態の対応
* `L1` — 本体の後の状態の対応
* `L2` — 本体の変数が終わった後の状態の対応
* `L'` — 後の状態の対応
* `X` — 読んだもののすること
* `e` — 書かれた条件
* `p` — 書かれた本体
* `f` — 読んだ本体
* `g` — 読んだ残り
* `c` — 読んだ条件 -/
theorem Sim.repeats_turn (hc : SimTest W L2 X e c) (hp : Sim W L L1 X p f) (hl : ∀ m s t u, L m s → L1 t u → L2 (t.within m.vars.length) u) (hg : Sim W L2 L' X (.repeats p e) g) :
    Sim W L L' X (.repeats p e) (f.append (.ifs c a b (.raise r .done) g .done)) := .of fun n m s hm o ho => by
  obtain ⟨below, hb, hr⟩ := run_below W n
  rw [hr] at ho
  have body : ∀ x, after (Memory.within m.vars.length) (p.Step W below m) x → Meets (deep (f.append (.ifs c a b (.raise r .done) g .done)) m ≤ n) L2 X f s x := fun x hx => (after_meets (n := n) hp hm (hl _ _ · · hm) (by rw [hr]; exact hx)).mono (by deeper)
  rcases ho with h | ⟨t, h, _⟩
  · exact turn_meets body (fun t u h1 hu h => choice_meets hc hu h (fun _ _ _ _ _ => raise_meets) fun _ _ hk hv h => below_meets hg hv hb (by have := (SameDepth.ages hk).trans (after_depth (n := n) (by rw [hr]; exact h1)); deeper) h) h
  · exact (body _ h).halted trivial

/-- The body of a LOOP with its one way out: what comes before the question, the question, and what comes behind. -/
theorem loop_body {f1 : Flow α} {L0 : Memory → σ → Prop} {k : Nat} {Q : Memory → Outcome → Prop} (hc : SimTest W L0 X e c) (hp : Sim W L L0 X p f1) (hm : L m s) (hz : z → deep f1 m ≤ n)
    (stay : ∀ t v x, t.depth = m.depth → L0 t v → q.Run W n t x → turn (fun y => y = x.map (Memory.within k)) Q o → Meets z L' X g v o) (leave : Flow α) (out : ∀ t v, L0 t v → Meets z L' X leave v (.on (t.within k)))
    (h : turn (after (Memory.within k) ((Code.seq p (.seq (.ifs e .leave .skip) q)).Run W n m)) Q o) : Meets z L' X (f1.append (.ifs c a b leave g .done)) s o := by
  -- the outcome of the body, and what the loop makes of it
  obtain ⟨x, hx, ht⟩ : ∃ x, (Code.seq p (.seq (.ifs e .leave .skip) q)).Run W n m x ∧ turn (fun y => y = x.map (Memory.within k)) Q o := by
    rcases h with ⟨t, ⟨x, h1, h2⟩ | ⟨x, h1, h2⟩, h3⟩ | ⟨t, ⟨x, h1, h2⟩, h3⟩ | ⟨⟨x, h1, h2⟩, h3⟩
    · exact ⟨x, h1, .inl ⟨t, .inl h2, h3⟩⟩
    · exact ⟨x, h1, .inl ⟨t, .inr h2, h3⟩⟩
    · exact ⟨x, h1, .inr (.inl ⟨t, h2, h3⟩)⟩
    · exact ⟨x, h1, .inr (.inr ⟨h2, h3⟩)⟩
  have quiet : ∀ {x : Outcome}, turn (fun y => y = x.map (Memory.within k)) Q o → (∀ t, x ≠ .on t) → ¬ x.halts z → Meets z L' X (f1.append (.ifs c a b leave g .done)) s o := by
    intro x h h1 h2
    cases x <;> first | exact absurd rfl (h1 _) | exact absurd trivial h2 | skip
    all_goals
      rcases h with ⟨_, h | h, _⟩ | ⟨_, h, _⟩ | ⟨rfl, _⟩
      · cases h
      · cases h
      · cases h
      · exact .quiet nofun h2
  rcases run_seq.1 hx with ⟨t, h1, h2⟩ | ⟨h1, h2⟩
  · refine ((hp.meets hm h1).mono hz).append fun u hu => ?_
    rcases run_seq.1 h2 with ⟨v, h3, h4⟩ | ⟨h3, h4⟩
    · -- the question is answered with no
      have h5 : W.Choice t e (Code.Run W n .leave) (Code.Run W n .skip) (.on v) := by cases n <;> exact h3
      obtain ⟨j, M, hj, hM, ⟨b', h6, h7⟩ | ⟨_, h7⟩⟩ := h5
      · obtain ⟨w, hw, h8 | h8⟩ := hc t u hu j M hj hM b' h6
        · match b', h7 with
          | some true, h7 => cases n <;> cases h7
          | some false, h7 =>
            have : v = j := by cases n <;> cases h7 <;> rfl
            subst this
            obtain ⟨h9, h10⟩ := stay _ w x ((SameDepth.ages hj).trans (run_depth W n p m _ h1)) hw h4 ht
            exact ⟨fun t e => (h9 t e).imp (fun ⟨u, h6, h7⟩ => ⟨u, on_pure.2 (.inr (.inr ⟨w, h8, h6⟩)), h7⟩) fun ⟨u, h6⟩ => ⟨u, on_pure.2 (.inr (.inr ⟨w, h8, h6⟩))⟩,
              fun h => (h10 h).imp fun u h6 => on_pure.2 (.inr (.inr ⟨w, h8, h6⟩))⟩
          | none, h7 => cases h7
        · exact .fail ⟨w, on_pure.2 (.inl ⟨w, h8, rfl⟩)⟩
      · cases h7
    · have h5 : W.Choice t e (Code.Run W n .leave) (Code.Run W n .skip) x := by cases n <;> exact h3
      obtain ⟨j, M, hj, hM, ⟨b', h6, h7⟩ | ⟨_, h7⟩⟩ := h5
      · obtain ⟨w, hw, h8 | h8⟩ := hc t u hu j M hj hM b' h6
        · match b', h7 with
          | some true, h7 =>
            have : x = .broke j := by cases n <;> exact h7
            subst this
            have : o = .on (j.within k) := by
              rcases ht with ⟨_, h | h, _⟩ | ⟨_, h, h9⟩ | ⟨h, h9⟩
              · cases h
              · cases h
              · cases h; exact h9
              · subst h; exact h9.elim
            subst this
            obtain ⟨h9, _⟩ := out _ w hw
            exact ⟨fun t e => (h9 t e).imp (fun ⟨u, h6, h7⟩ => ⟨u, on_pure.2 (.inr (.inl ⟨w, h8, h6⟩)), h7⟩) fun ⟨u, h6⟩ => ⟨u, on_pure.2 (.inr (.inl ⟨w, h8, h6⟩))⟩, fun h => h.elim⟩
          | some false, h7 =>
            have : x = .on j := by cases n <;> exact h7
            subst this; exact h4.elim
          | none, _ => exact .fail ⟨w, on_pure.2 (.inl ⟨w, h8, rfl⟩)⟩
        · exact .fail ⟨w, on_pure.2 (.inl ⟨w, h8, rfl⟩)⟩
      · subst h7
        rcases ht with ⟨_, h | h, _⟩ | ⟨_, h, _⟩ | ⟨rfl, _⟩
        · cases h
        · cases h
        · cases h
        · exact .quiet nofun id
  · by_cases h3 : x.halts z
    · exact ((hp.meets hm h1).mono hz).halted h3
    · exact quiet ht (fun t e => by subst e; exact h2.elim) h3

theorem loop_key {below : Code → Memory → Outcome → Prop} (hr : ∀ p, Code.Run W n p = p.Step W below) (ho : (Code.loop p).Run W n m o) :
    turn (after (Memory.within m.vars.length) (p.Run W n m)) (below (.loop p)) o := by
  rw [hr] at ho ⊢; exact ho

/-- 題名: 抜ける条件までの部分を行い、条件が TRUE なら抜け、そうでなければ失敗すると読んだものは、LOOP のすることを許すか、失敗しうる

変数:
* `W` — スクリプトの周り
* `L` — 前の状態の対応
* `L0` — 条件の前の状態の対応
* `L'` — 後の状態の対応
* `X` — 読んだもののすること
* `e` — 書かれた、抜ける条件
* `p` — 書かれた、条件までの部分
* `q` — 書かれた、条件の後の部分
* `f` — 読んだ、条件までの部分
* `g` — 読んだ、抜けるときの部分
* `c` — 読んだ条件 -/
theorem Sim.loop_last {L0 : Memory → σ → Prop} (hc : SimTest W L0 X e c) (hp : Sim W L L0 X p f) (hl : ∀ m s t u, L m s → L0 t u → L' (t.within m.vars.length) u) (hg : ∀ v, X.Ends g v (.on v)) :
    Sim W L L' X (.loop (.seq p (.seq (.ifs e .leave .skip) q))) (f.append (.ifs c a b g (.raise r .done) .done)) := .of fun n m s hm o ho => by
  obtain ⟨below, _, hr⟩ := run_below W n
  exact loop_body hc hp hm (by deeper) (fun _ _ _ _ _ _ _ => raise_meets) g (fun _ _ h => idle_meets hg (hl _ _ _ _ hm h)) (loop_key hr ho)

/-- 題名: 抜ける条件までの部分を行い、条件が TRUE なら失敗し、そうでなければ残りの部分と、続く回を行うと読んだものは、続く回が LOOP のすることを許すなら、LOOP のすることを許すか、失敗しうる

変数:
* `W` — スクリプトの周り
* `L` — 前の状態の対応
* `L0` — 条件の前の状態の対応
* `L1` — 本体の後の状態の対応
* `L2` — 本体の変数が終わった後の状態の対応
* `L'` — 後の状態の対応
* `X` — 読んだもののすること
* `e` — 書かれた、抜ける条件
* `p` — 書かれた、条件までの部分
* `q` — 書かれた、条件の後の部分
* `f` — 読んだ、条件までの部分
* `f'` — 読んだ、条件の後の部分
* `g` — 読んだ、続く回
* `c` — 読んだ条件 -/
theorem Sim.loop_turn {L0 : Memory → σ → Prop} {f' : Flow α} (hc : SimTest W L0 X e c) (hp : Sim W L L0 X p f) (hq : Sim W L0 L1 X q f')
    (hl : ∀ m s t u, L m s → L1 t u → L2 (t.within m.vars.length) u) (hg : Sim W L2 L' X (.loop (.seq p (.seq (.ifs e .leave .skip) q))) g) :
    Sim W L L' X (.loop (.seq p (.seq (.ifs e .leave .skip) q))) (f.append (.ifs c a b (.raise r .done) (f'.append g) .done)) := .of fun n m s hm o ho => by
  obtain ⟨below, hb, hr⟩ := run_below W n
  exact loop_body (k := m.vars.length) hc hp hm (by deeper) (fun t v x hd hv hx h => turn_meets (L1 := L2) (fun y hy => by subst hy; exact ((hq.meets hv hx).mono (by deeper)).within (fun t u => hl m s t u hm))
    (fun u w h1 hu => below_meets hg hu hb (by have : u.depth = t.depth := after_depth (p := q) (n := n) (k := m.vars.length) ⟨x, hx, h1⟩; deeper)) h) _
    (fun _ _ _ => raise_meets) (loop_key hr ho)

/-! ## FOR -/

/-- 意味: FOR の行の変数が、行 `r` の値で始まるようにした後の状態。 -/
def Memory.turned (m : Memory) (n : String) (u : Ty) (w : Value) : Memory := { m with vars := { name := n, type := u, value := w } :: m.vars }

/-- **One round of FOR.** The read script gives it that value in a statement `a`.

題名: 行の変数に値を入れてから本体を行うと読んだものは、FOR の 1 回と、続く回のすることを許すか、失敗しうる

変数:
* `W` — スクリプトの周り
* `L` — 前の状態の対応
* `L0` — 行の変数が見えるときの状態の対応
* `L1` — 本体の後の状態の対応
* `L2` — 本体の変数が終わった後の状態の対応
* `L'` — 後の状態の対応
* `X` — 読んだもののすること
* `x` — 行の変数の名前
* `u` — 行の型
* `v` — 行
* `vs` — 残りの行
* `p` — 書かれた本体
* `f` — 読んだ本体
* `g` — 読んだ、続く回
* `a` — 行の変数に値を入れる文 -/
theorem each_turn {L0 : Memory → σ → Prop} {below : Code → Memory → Outcome → Prop} {x : String} {fs : List (String × Ty)} {v : List Value} {vs : List (List Value)}
    (ha : ∀ m s, L m s → (∀ w, Stored (.struct fs) (some (.struct v)) (.ok w) → (∃ z, X.Ends (.stmt a .done) s (.on z) ∧ L0 (m.turned x (.struct fs) w) z) ∨ ∃ z, X.Ends (.stmt a .done) s (.fail z)) ∧
      ∀ e, Stored (.struct fs) (some (.struct v)) (.error e) → ∃ z, X.Ends (.stmt a .done) s (.fail z))
    (hr : ∀ p, Code.Run W n p = p.Step W below) (hp : Sim W L0 L1 X p f) (hl : ∀ m s t u, L m s → L1 t u → L2 (t.within m.vars.length) u)
    (hz : z → deep (.stmt a (f.append g)) m ≤ n) (hg : ∀ t s o, t.depth = m.depth → L2 t s → rounds (fun vs t => bound (.struct fs) (some (.struct vs)) (fun w => withVar (fun u => p.Step W below u) { name := x, type := .struct fs, value := w } t) t) vs t o → Meets z L' X g s o)
    (hm : L m s) (ho : rounds (fun vs t => bound (.struct fs) (some (.struct vs)) (fun w => withVar (fun u => p.Step W below u) { name := x, type := .struct fs, value := w } t) t) (v :: vs) m o) :
    Meets z L' X (.stmt a (f.append g)) s o := by
  show Meets z L' X ((Flow.stmt a f).append g) s o
  refine turn_meets (L1 := L2) (fun y hy => ?_) (fun t u h1 hu h => hg t u o (SameDepth.bound rfl (fun _ => SameDepth.within (by rw [← hr]; exact run_depth W n p _)) _ h1) hu h) ho
  show Meets z L2 X ((Flow.stmt a .done).append f) s y
  rcases hy with ⟨w, h1, z, h2, rfl⟩ | ⟨e, h1, rfl⟩
  · refine Meets.append (L1 := L0) (t := m.turned x (.struct fs) w) ⟨fun t e => by cases e; exact (ha m s hm).1 w h1, fun h => h.elim⟩ fun u hu => ?_
    exact ((hp.meets (n := n) hu (by rw [hr]; exact h2)).mono fun h => by have := hz h; simp only [deep, Flow.size, size_append, Memory.turned] at this ⊢; omega).within fun t u => hl m s t u hm
  · exact .fail (((ha m s hm).2 e h1).elim fun z h2 => ⟨z, Walk.ends_append.2 (.inl ⟨z, rfl, h2⟩)⟩)

end Flowtract.GoogleSql.Tree.Reference
