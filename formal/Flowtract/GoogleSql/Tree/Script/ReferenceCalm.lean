import Flowtract.GoogleSql.Tree.Script.ReferenceTables

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceCalm — what the tables are while a transaction is open

While a transaction is open, the tables are those of its beginning, less rows that have gone by their age, and in front of them what the statements inside wrote or dropped (`Memory.Inside`). So ROLLBACK
(`Memory.restored`) gives every table outside the names of those statements as it is, and the others as they were at the beginning. `Code.Plain.writes` shows this for all code that has no COMMIT and no ROLLBACK in
it, nor in the procedures it can call and the texts it can execute, and that writes no other names.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)

variable {W : World}

/-- 意味: 開いているトランザクションについて分かっていること。`names` は、中の文が書いてよい名前、`began` は、始まりのもの、`procs` は、手続き。 -/
structure Opened where
  names : String → Prop
  began : Saved
  procs : List (String × Procedure)

/-- 意味: 状態 `m` が、`c` のトランザクションの中のものであること。テーブルは、中の文が書いたか消したもの（前にあるもの）と、始まりのものから、期限によっていくつかの行が消えたものからなる。 -/
def Memory.Inside (W : World) (c : Opened) (m : Memory) : Prop := (m.saved = some c.began ∧ m.procs = c.procs) ∧
  ∃ new old, m.tables = new ++ old ∧ (∀ x ∈ new, c.names x.1) ∧ Each (W.Aged c.began.time) c.began.tables old

theorem each_length {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, Each R l l' → l.length = l'.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) (each_length h.2)

theorem each_split {α β : Type} {R : α → β → Prop} : ∀ {a b : List α} {l : List β}, Each R (a ++ b) l → ∃ a' b', l = a' ++ b' ∧ Each R a a' ∧ Each R b b'
  | [], _, l, h => ⟨[], l, rfl, trivial, h⟩
  | _ :: _, _, _ :: _, h => by
    obtain ⟨a', b', rfl, h1, h2⟩ := each_split h.2
    exact ⟨_ :: a', b', rfl, ⟨h.1, h1⟩, h2⟩

theorem World.Aged.name {k : Nat} {a b} (h : W.Aged k a b) : b.1 = a.1 := by rcases h with rfl | ⟨_, _, _, rfl, _⟩ <;> rfl

theorem each_names {k : Nat} {X : String → Prop} : ∀ {l l' : State}, Each (W.Aged k) l l' → (∀ x ∈ l, X x.1) → ∀ x ∈ l', X x.1
  | [], [], _, _ => nofun
  | _ :: _, _ :: _, h, hX => List.forall_mem_cons.2 ⟨h.1.name ▸ hX _ List.mem_cons_self, each_names h.2 fun x hx => hX x (List.mem_cons_of_mem _ hx)⟩

theorem lookup_names {l old : State} {n : String} (h : n ∉ l.map (·.1)) : (l ++ old).lookup n = old.lookup n := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [List.cons_append, List.lookup_cons, beq_false_of_ne h.1]
    exact ih h.2

/-- **What ROLLBACK leaves.**

題名: トランザクションを取り消すと、中の文が書いてよい名前のほかのテーブルは、いまのまま残る。どのテーブルも、始まりのものから、期限によっていくつかの行が消えただけである

変数:
* `W` — スクリプトの周り
* `c` — 開いているトランザクション
* `m` — いまの状態 -/
theorem Memory.Inside.restored {c : Opened} {m : Memory} (h : m.Inside W c) : Each (W.Aged c.began.time) c.began.tables (m.restored c.began.tables) ∧
    ∀ n, ¬ c.names n → (m.restored c.began.tables).lookup n = m.tables.lookup n := by
  obtain ⟨_, new, old, e, hn, ho⟩ := h
  have k : m.tables.length - c.began.tables.length = new.length := by rw [e, List.length_append, each_length ho, Nat.add_sub_cancel]
  unfold Memory.restored
  dsimp only
  rw [k, e, List.drop_left, List.take_left]
  refine ⟨?_, fun n h => ?_⟩
  · clear e k hn
    generalize new.map (·.1) = N
    generalize c.began.tables = l at ho ⊢
    induction l generalizing old with
    | nil => trivial
    | cons x l ih => cases old with
      | nil => exact ho.elim
      | cons y old =>
        refine ⟨?_, ih _ ho.2⟩
        dsimp only
        split
        · exact .inl rfl
        · have : (x.1, y.2) = y := Prod.ext ho.1.name.symm rfl
          rw [this]; exact ho.1
  · have hN : n ∉ new.map (·.1) := fun hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact h (hn y hy)
    rw [lookup_names hN]
    clear e k hn
    generalize new.map (·.1) = N at hN ⊢
    generalize c.began.tables = l at ho ⊢
    induction l generalizing old with
    | nil => cases old with
      | nil => rfl
      | cons => exact ho.elim
    | cons x l ih => cases old with
      | nil => exact ho.elim
      | cons y old =>
        rw [List.zip_cons_cons, List.map_cons, List.lookup_cons, List.lookup_cons, ho.1.name]
        by_cases hx : n = x.1
        · subst hx
          simp [hN]
        · rw [beq_false_of_ne hx]; exact ih _ ho.2

/-- 意味: `p` が普通に終わったとき、`p` の前に始まったトランザクションが開いたままで、書いた名前が `X` に当たること。`procs` は、そのときの手続き。 -/
def Code.Writes (W : World) (procs : List (String × Procedure)) (X : String → Prop) (p : Code) : Prop := ∀ n m v t, m.saved = some v → m.procs = procs → m.tables = v.tables →
  p.Run W n m (.on t) → t.Inside W ⟨X, v, procs⟩

/-- 意味: `p` に、`COMMIT` と `ROLLBACK` が無く、`X` の名前だけを書くこと。`x` は、`EXECUTE IMMEDIATE` があってよいか。手続きを作る文は、トランザクションの中では失敗するので、その本体は問わない。 -/
def Code.Plain (X : String → Prop) (x : Prop) : Code → Prop
  | .commit | .rollback => False
  | .seq p q | .ifs _ p q | .guarded p q => p.Plain X x ∧ q.Plain X x
  | .block p | .whilst _ p | .repeats p _ | .loop p | .each _ _ p | .hold _ _ p => p.Plain X x
  | .execute .. => x
  | .tables cs => ∀ c ∈ cs, ∀ n ∈ c.writes ++ c.dropped, X n
  | .alter n _ _ => X n
  | .outside _ _ ts _ => ∀ n ∈ ts, X n
  | _ => True

/-- 意味: `Code.Plain` を計算で確かめるもの。`EXECUTE IMMEDIATE` は認めない。 -/
def Code.plainB (X : String → Bool) : Code → Bool
  | .commit | .rollback | .execute .. => false
  | .seq p q | .ifs _ p q | .guarded p q => p.plainB X && q.plainB X
  | .block p | .whilst _ p | .repeats p _ | .loop p | .each _ _ p | .hold _ _ p => p.plainB X
  | .tables cs => cs.all fun c => (c.writes ++ c.dropped).all X
  | .alter n _ _ => X n
  | .outside _ _ ts _ => ts.all X
  | _ => true

theorem Code.plainB_ok {X : String → Bool} : ∀ {p : Code}, p.plainB X = true → p.Plain (X · = true) False
  | .commit, h | .rollback, h | .execute .., h => nomatch h
  | .seq _ _, h | .ifs _ _ _, h | .guarded _ _, h => have h := Bool.and_eq_true_iff.1 h; ⟨plainB_ok h.1, plainB_ok h.2⟩
  | .block p, h | .whilst _ p, h | .repeats p _, h | .loop p, h | .each _ _ p, h | .hold _ _ p, h => plainB_ok (p := p) h
  | .tables _, h => fun c hc n hn => List.all_eq_true.1 (List.all_eq_true.1 h c hc) n hn
  | .alter .., h => h
  | .outside .., h => fun n hn => List.all_eq_true.1 h n hn
  | .skip, _ | .leave, _ | .next, _ | .return, _ | .start, _ | .raise _, _ | .function .., _ | .procedure .., _ | .passed .., _ | .declare .., _ | .set .., _ | .fields .., _ | .call .., _ | .zone _, _ => trivial

/-- 意味: 終わり方の状態が、`c` のトランザクションの中のものであること。 -/
def Outcome.Inside (W : World) (c : Opened) : Outcome → Prop
  | .on m | .failed m | .returned m | .broke m | .again m => m.Inside W c
  | .unknown | .going => True

/-- 意味: `R` のどの終わり方でも、`c` のトランザクションの中にいること。 -/
def Hushed (W : World) (c : Opened) (R : Outcome → Prop) : Prop := ∀ o, R o → o.Inside W c

namespace Hushed
variable {c : Opened} {R N : Outcome → Prop} {m : Memory}

theorem or (h : Hushed W c R) (h' : Hushed W c N) : Hushed W c (fun o => R o ∨ N o) := fun o ho => ho.elim (h o) (h' o)

theorem also {p : Prop} (h : Hushed W c R) : Hushed W c (fun o => p ∧ R o) := fun o ho => h o ho.2

theorem answered {β : Type} {A : Option β → Prop} {Q : β → Outcome → Prop} (h : ∀ b, A (some b) → Hushed W c (Q b)) : Hushed W c (answered A Q) := by
  rintro o (⟨b, h1, h2⟩ | ⟨_, rfl⟩)
  · exact h b h1 o h2
  · trivial

theorem ages {m' : Memory} (hm : m.Inside W c) (h : W.Ages m m') : m'.Inside W c := by
  obtain ⟨⟨h1, h2⟩, new, old, e, h3, h4⟩ := hm
  obtain ⟨s, T, _, h5, rfl⟩ := h
  have k : (m.at s).clock = c.began.time := by simp only [Memory.clock, Memory.at, h1, Option.elim]
  rw [k, e] at h5
  obtain ⟨a, b, rfl, h6, h7⟩ := each_split h5
  exact ⟨⟨h1, h2⟩, a, b, rfl, each_names h6 h3, each_step (fun _ _ _ => .trans) h4 h7⟩

theorem during {Q : Memory → Meaning → Outcome → Prop} (hm : m.Inside W c) (h : ∀ m, m.Inside W c → ∀ M, Hushed W c (Q m M)) : Hushed W c (W.During m Q) :=
  fun o ⟨m', M, h0, _, h2⟩ => h m' (ages hm h0) M o h2

theorem bound {u : Ty} {v : Value} {K : Value → Outcome → Prop} (hm : m.Inside W c) (h : ∀ w, Hushed W c (K w)) : Hushed W c (bound u v K m) := by
  rintro o (⟨w, _, h2⟩ | ⟨e, _, rfl⟩)
  · exact h w o h2
  · exact hm

theorem andThen {Q : Memory → Outcome → Prop} (h : Hushed W c R) (hq : ∀ t, t.Inside W c → Hushed W c (Q t)) : Hushed W c (andThen R Q) := by
  rintro o (⟨t, h1, h2⟩ | ⟨h1, _⟩)
  · exact hq t (h _ h1) o h2
  · exact h o h1

theorem caught {Q : Memory → Outcome → Prop} (h : Hushed W c R) (hq : ∀ t, t.Inside W c → Hushed W c (Q t)) : Hushed W c (caught R Q) := by
  rintro o (⟨t, h1, h2⟩ | ⟨h1, _⟩)
  · exact hq t (h _ h1) o h2
  · exact h o h1

theorem turn {Q : Memory → Outcome → Prop} (h : Hushed W c R) (hq : ∀ t, t.Inside W c → Hushed W c (Q t)) : Hushed W c (turn R Q) := by
  rintro o (⟨t, h1, h2⟩ | ⟨t, h1, rfl⟩ | ⟨h1, _⟩)
  · exact hq t (h1.elim (h _) (h _)) o h2
  · exact h (.broke t) h1
  · exact h o h1

theorem after {k : Nat} (h : Hushed W c R) : Hushed W c (after (Memory.within k) R) := by
  rintro o ⟨x, h1, rfl⟩
  have := h x h1
  cases x <;> exact this

theorem withVar {x : Var} {Q : Memory → Outcome → Prop} (hm : m.Inside W c) (h : ∀ t, t.Inside W c → Hushed W c (Q t)) : Hushed W c (withVar Q x m) := after (h _ hm)

theorem rounds {F : List Value → Memory → Outcome → Prop} (h : ∀ r t, t.Inside W c → Hushed W c (F r t)) : ∀ (l : List (List Value)) {m : Memory}, m.Inside W c → Hushed W c (rounds F l m)
  | [], _, hm => by rintro _ rfl; exact hm
  | r :: rs, _, hm => .turn (h r _ hm) fun _ ht => rounds h rs ht

theorem choice {e : Expr} (hm : m.Inside W c) {Y N : Memory → Outcome → Prop} (h : ∀ t, t.Inside W c → Hushed W c (Y t)) (h' : ∀ t, t.Inside W c → Hushed W c (N t)) : Hushed W c (W.Choice m e Y N) := by
  refine during hm fun m hm M => answered (A := W.Test M m e) fun b _ => ?_
  match b with
  | some true => exact h m hm
  | some false => exact h' m hm
  | none => rintro _ rfl; exact hm

theorem fails (hm : m.Inside W c) : Hushed W c (fun o => o = .failed m) := fun _ h => by subst h; exact hm

theorem touched {ns : List String} {t : Memory} (hm : m.Inside W c) (h : Touched ns m t) : t.Inside W c := by obtain ⟨_, rfl, _⟩ := h; exact hm

theorem assigned (hm : m.Inside W c) {ns : List String} : ∀ (r : Except Err (List Value)), Hushed W c (Assigned m ns r)
  | .ok _ => fun _ h => by cases h; exact hm
  | .error _ => fun _ ⟨_, h, e⟩ => by subst e; exact touched hm h

/-- What is written stands in front. -/
theorem _root_.Flowtract.GoogleSql.Tree.Reference.Memory.Inside.put (hm : m.Inside W c) {l t : State} (hl : ∀ x ∈ l, c.names x.1) (e : t = l ++ m.tables) : Memory.Inside W c { m with tables := t } := by
  obtain ⟨h, new, old, h1, h2, h3⟩ := hm
  exact ⟨h, l ++ new, old, by rw [e, h1, List.append_assoc], fun x hx => (List.mem_append.1 hx).elim (hl x) (h2 x), h3⟩

/-- A body that leaves the transaction alone gives back to its caller. -/
theorem returns {own : Bool} {l : List (String × String)} (hm : m.Inside W c) (h : Hushed W c R) : Hushed W c (W.Returns own m l R) := by
  have back : ∀ {k z t}, Memory.Inside W c t → (Memory.back k z m t).Inside W c := fun h => h
  have closed : ∀ {t t'}, Memory.Inside W c t → Closes m t t' → t' = t := fun ht h => h.elim id fun h => absurd (ht.1.1.trans hm.1.1.symm) h.1.2
  rintro o ⟨k, z, _, h1⟩
  rcases h1 with ⟨t, t', h1, h2, h3⟩ | ⟨t, t', h1, h2, _, _⟩ | ⟨t, h1, rfl⟩ | ⟨t, t', h1, h2, rfl⟩ | ⟨t, _, rfl⟩ | ⟨h1, _⟩
  · have ht : t.Inside W c := h1.elim (h _) (h _)
    cases closed ht h2
    exact during ht (fun t ht M => answered fun r _ => assigned (back ht) r) o h3
  · exact absurd ((h1.elim (h _) (h _) : t.Inside W c).1.1.trans hm.1.1.symm) h2.2
  · exact back (h _ h1)
  · cases closed (h _ h1) h2; exact back (h _ h1)
  · trivial
  · exact h _ h1

end Hushed

section
variable {c : Opened} {x : Prop}

theorem step_put {E : String → Option Bool} {N : Meaning} {T : Tables} {st t : State} {q : Command} (h : Step.Ev N E T st q (.ok t)) : ∃ l : State, t = l ++ st ∧ ∀ x ∈ l, x.1 ∈ q.writes ++ q.dropped := by
  cases h with
  | run => exact ⟨_, rfl, fun x hx => List.mem_append_left _ (List.of_mem_zip hx).1⟩
  | keep => exact ⟨[], rfl, nofun⟩
  | drop => exact ⟨[_], rfl, by simp [Command.dropped]⟩

theorem steps_put {X : String → Prop} {M : Meaning} {m : Memory} : ∀ {cs : List Command} {st t : State}, (∀ q ∈ cs, ∀ n ∈ q.writes ++ q.dropped, X n) → W.Steps M m cs st (some (.ok t)) →
    ∃ l : State, t = l ++ st ∧ ∀ x ∈ l, X x.1
  | [], _, _, _, h => by cases h; exact ⟨[], rfl, nofun⟩
  | q :: cs, st, t, hc, ⟨r, h1, h2⟩ => by
    match r, h1, h2 with
    | some (.ok u), h1, h2 =>
      obtain ⟨a, rfl, h3⟩ := step_put h1
      obtain ⟨b, rfl, h4⟩ := steps_put (fun q hq => hc q (List.mem_cons_of_mem _ hq)) h2
      exact ⟨b ++ a, (List.append_assoc ..).symm, fun x hx => (List.mem_append.1 hx).elim (h4 x) fun hx => hc q List.mem_cons_self _ (h3 x hx)⟩
    | some (.error _), _, h2 => cases h2
    | none, _, h2 => cases h2

theorem altered_put {M : Meaning} {T : Tables} {st t : State} {name : String} {before : List HeldColumn} {as : List Alteration} (h : Altered M T name before as st (.ok t)) :
    ∃ l : State, t = l ++ st ∧ ∀ x ∈ l, x.1 = name := by
  rcases h with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, ⟨_, h⟩ | ⟨_, _, _, _, ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩⟩⟩ <;> cases h
  · exact ⟨[], rfl, nofun⟩
  · exact ⟨[_], rfl, by simp⟩

theorem step_inside (hp : ∀ n q, c.procs.lookup n = some q → q.body.Plain c.names x) (hx : x → ∀ m s q, W.read m s = .other q → q.Plain c.names x) {B : Code → Memory → Outcome → Prop}
    (hb : ∀ p, p.Plain c.names x → ∀ m, m.Inside W c → Hushed W c (B p m)) : ∀ (p : Code), p.Plain c.names x → ∀ m, m.Inside W c → Hushed W c (p.Step W B m)
  | .skip, _, _, hm | .raise _, _, _, hm | .leave, _, _, hm | .next, _, _, hm | .return, _, _, hm => by rintro _ rfl; exact hm
  | .commit, h, _, _ | .rollback, h, _, _ => h.elim
  | .start, _, m, hm => fun o ho => by
    replace ho : W.Started m o := ho
    unfold World.Started at ho
    rw [hm.1.1] at ho
    cases ho; exact hm
  | .seq p q, h, m, hm => .andThen (step_inside hp hx hb p h.1 m hm) (step_inside hp hx hb q h.2)
  | .tables cs, h, m, hm => .or (by rintro _ ⟨_, _, rfl⟩; exact hm) (.also (.during hm fun m hm M => .answered fun r hr o ho => by
    subst ho
    cases r with
    | ok t => obtain ⟨l, e, hl⟩ := steps_put h hr; exact hm.put hl e
    | error _ => exact hm))
  | .function .., _, m, hm | .procedure .., _, m, hm => by
    have made : ∀ {b k mode t o}, Memory.Inside W c t → Made b k mode m t o → o.Inside W c := by
      rintro b k mode t o ht (⟨_, rfl⟩ | h)
      · exact hm
      · cases mode with
        | replace => cases h; exact ht
        | _ => rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    have hs : m.saved.isSome = true := by rw [hm.1.1]; rfl
    refine fun o ho => ?_
    simp only [Code.Step] at ho
    split at ho
    · cases ho; exact hm
    · first | exact absurd hs (by assumption) | (refine made ?_ ho; exact hm)
  | .declare ns t l v, _, m, hm => by
    intro o ho
    simp only [Code.Step] at ho
    split at ho
    · cases ho; trivial
    split at ho
    · cases ho; exact hm
    · obtain ⟨ms, k, _, h4, ho⟩ := ho
      have h6 := Hushed.ages hm h4.ages.2
      rcases ho with ⟨r, _, ho⟩ | ⟨_, rfl⟩
      · cases r <;> cases ho <;> exact h6
      · trivial
  | .set n e, _, m, hm => by
    simp only [Code.Step]
    split
    · exact .fails hm
    · exact .during hm fun m hm M => .answered fun r _ => .assigned hm _
  | .fields ns e, _, m, hm => by
    simp only [Code.Step]
    split
    · exact .during hm fun m hm M => .answered fun r _ => .assigned hm _
    · exact .fails hm
  | .ifs e p q, h, m, hm => .choice hm (step_inside hp hx hb p h.1) (step_inside hp hx hb q h.2)
  | .hold n e p, h, m, hm => .during hm fun m hm M => .answered fun r _ => by
    cases r with
    | ok v => exact .bound hm fun w => .withVar hm (step_inside hp hx hb p h)
    | error e => exact .fails hm
  | .block p, h, m, hm => .after (step_inside hp hx hb p h m hm)
  | .guarded p q, h, m, hm => .after (.caught (.after (step_inside hp hx hb p h.1 m hm)) (step_inside hp hx hb q h.2))
  | .whilst e p, h, m, hm => .choice hm (fun m hm => .turn (.after (step_inside hp hx hb p h m hm)) (hb (.whilst e p) h)) (by rintro _ hm _ rfl; exact hm)
  | .repeats p e, h, m, hm => by
    have h1 := Hushed.after (k := m.vars.length) (step_inside hp hx hb p h m hm)
    rintro o (h2 | ⟨t, h2, h3⟩)
    · exact Hushed.turn h1 (fun t ht => .choice ht (by rintro _ ht _ rfl; exact ht) (hb (.repeats p e) h)) o h2
    · exact hb (.repeats p e) h t (h1 _ h2) o h3
  | .loop p, h, m, hm => .turn (.after (step_inside hp hx hb p h m hm)) (hb (.loop p) h)
  | .each n rows p, h, m, hm => .or (by rintro _ ⟨_, rfl⟩; exact hm) (.during hm fun m hm M => .answered fun r _ => by
    cases r with
    | ok l => exact .rounds (fun _ _ ht => .bound ht fun _ => .withVar ht (step_inside hp hx hb p h)) l hm
    | error e => exact .fails hm)
  | .call n as, _, m, hm => .or (by rintro _ ⟨_, rfl⟩; exact hm) (by
    have := hp n
    rw [← hm.1.2] at this
    refine .also ?_
    cases h3 : m.procs.lookup n with
    | none => rintro _ rfl; trivial
    | some q =>
      have hq := this q h3
      dsimp only
      split
      · refine .or (by rintro _ ⟨_, rfl⟩; exact hm) (.during hm fun m hm M => .answered (A := All (W.Passes M m) (q.params.zip as)) fun r _ => ?_)
        cases r with
        | ok vs => exact fun o ⟨z, _, h4⟩ => Hushed.returns hm (hb q.body hq { m.enter vs with zone := z, depth := m.depth + 1 } hm) o h4
        | error e => exact .fails hm
      · exact .fails hm)
  | .execute e ns us, h, m, hm => .or (by rintro _ ⟨_, rfl⟩; exact hm) (.or (by rintro _ ⟨_, rfl⟩; exact hm) (.during hm fun m hm M => .answered fun r _ => by
    match r with
    | .error _ => exact .fails hm
    | .ok (none, _) => exact .or (.fails hm) (.or (by rintro _ rfl; exact hm) (.answered fun r _ => .assigned hm r))
    | .ok (some s, vs) =>
      dsimp only
      cases hr : W.read (m.enter vs) s with
      | refused => exact .fails hm
      | unknown => rintro _ rfl; trivial
      | query q =>
        refine .during hm fun m hm N => ?_
        split
        · exact .answered fun r _ o ho => by subst ho; cases r <;> exact hm
        split
        · exact .answered fun r _ => .assigned hm r
        · exact .fails hm
      | other p =>
        dsimp only
        split
        · exact .returns hm (hb p (hx h _ _ _ hr) _ hm)
        · exact .fails hm))
  | .outside n as ts ns, h, m, hm => .or (by rintro _ ⟨_, rfl⟩; exact hm) (.during hm fun m hm M => by
    have front : ∀ {cs : List (Option (List (List Value)))}, ∀ x ∈ ts.zip cs, c.names x.1 := fun x hx => h _ (List.of_mem_zip hx).1
    have spoilt : Hushed W c (Spoilt m ts ns) := fun _ ⟨_, _, ⟨_, h, _⟩, e⟩ => by subst e h; exact hm.put front rfl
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
        | ok vs => rintro _ rfl; exact hm.put front rfl)
  | .alter n before as, h, m, hm => .or (by rintro _ ⟨_, rfl⟩; exact hm) (.during hm fun m hm M => .answered fun r hr o ho => by
    subst ho
    cases r with
    | ok t => obtain ⟨l, e, hl⟩ := altered_put hr; exact hm.put (fun x hx => hl x hx ▸ h) e
    | error _ => exact hm)
  | .passed .., _, m, hm => fun o ho => by rcases ho with ⟨_, rfl⟩ | rfl <;> exact hm
  | .zone e, _, m, hm => .during hm fun m hm M => .answered fun r _ o ho => by
    cases r with
    | ok v => rcases ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hm
    | error e => cases ho; exact hm

theorem run_inside (hp : ∀ n q, c.procs.lookup n = some q → q.body.Plain c.names x) (hx : x → ∀ m s q, W.read m s = .other q → q.Plain c.names x) :
    ∀ (n : Nat) (p : Code), p.Plain c.names x → ∀ m, m.Inside W c → Hushed W c (p.Run W n m)
  | 0 => step_inside hp hx fun _ _ _ _ => by rintro _ rfl; trivial
  | n + 1 => step_inside hp hx (run_inside hp hx n)

end

/-- 題名: `COMMIT` も `ROLLBACK` も無く、書く名前が `X` に当たるスクリプトは、トランザクションを開いたままにし、`X` のほかのテーブルには、期限によって行が消えることのほかは、何もしない

変数:
* `W` — スクリプトの周り
* `X` — 書いてよい名前
* `procs` — 前に作った手続き。その本体も、同じ条件に当たる
* `x` — `EXECUTE IMMEDIATE` があってよいか。あるなら、読む文字列のどれも、同じ条件に当たる
* `p` — 中の文 -/
theorem Code.Plain.writes {procs : List (String × Procedure)} {X : String → Prop} {x : Prop} {p : Code} (h : p.Plain X x) (hp : ∀ n q, procs.lookup n = some q → q.body.Plain X x)
    (hx : x → ∀ m s q, W.read m s = .other q → q.Plain X x) : p.Writes W procs X := fun n m v _ hs e ht ho =>
  run_inside (c := ⟨X, v, procs⟩) hp hx n p h m ⟨⟨hs, e⟩, [], m.tables, rfl, nofun, ht ▸ each_self (fun _ => .inl rfl) _⟩ _ ho

/-- 意味: 行が期限によって消えない周りで、`p` が `Code.Writes` に当たること。書く名前は問わない。 -/
def Code.Calm (W : World) (procs : List (String × Procedure)) (p : Code) : Prop := (∀ k n r, ¬ W.gone k n r) ∧ p.Writes W procs fun _ => True

end Flowtract.GoogleSql.Tree.Reference
