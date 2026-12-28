import Flowtract.GoogleSql.Tree.Script.ReferenceAssign

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceMany — one written statement that was read as several

The reader writes checks before and behind a statement (defaults, declared keys), turns one statement into several, and passes over statements that change neither rows nor columns. `Covers` says when that is right:
what the written statement does, the read ones do one after the other, or they fail. `sim_many` is the leaf.

The written statement runs at one time and under one meaning. The read ones may have a time and a meaning each, so the same for all of them is one of their choices.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)
open Control (Flow Out)

variable {W : World} {α : Type} {S : Meaning → Tables} {P : String → Bool} {wr : String → Prop} {Γ : Scene} {m : Memory} {s : State} {R : Parts α}
  {Can : α → Nat → Meaning → Prop} {E : String → Option Bool} {M N : Meaning} {cs cs' : List Command}

/-- 意味: 文 `cs` を、関数の意味 `M` で、順に行った結果。前からあるものの内容は、`N` のときのもの。どれかが失敗すれば、そのエラー。 -/
def Did (E : String → Option Bool) (S : Meaning → Tables) (M N : Meaning) : State → List Command → Except Err State → Prop
  | st, [] => fun r => r = .ok st
  | st, c :: cs => fun r => (∃ t, Step.Ev M E (S N) st c (.ok t) ∧ Did E S M N t cs r) ∨ ∃ e, r = .error e ∧ Step.Ev M E (S N) st c (.error e)

/-- What the reference says of the statements is this, where nothing that was there before changes. -/
theorem steps_did (hS : W.Fixed S) : ∀ {cs : List Command} {st : State} {r : Except Err State}, W.Steps N m cs st (some r) → Did W.there S (m.meaning N) N st cs r
  | [], _, _, h => Option.some.inj h
  | c :: cs, st, r, ⟨x, h1, h2⟩ => by
    match x, h1, h2 with
    | some (.ok t), h1, h2 => exact .inl ⟨t, hS st ▸ h1, steps_did hS h2⟩
    | some (.error e), h1, h2 => cases h2; exact .inr ⟨e, rfl, hS st ▸ h1⟩
    | none, _, h2 => cases h2

/-! ## When the read statements are right -/

/-- **What is asked of the statements that were read for one.** `I` says which meanings and states are met: a check of the reader's own has an outcome only where the tables it reads are there with their columns.

意味: `I` に当たる、どの関数の意味、どの状態からでも、書かれた文のすること `A` が成功するとき、読んだ文 `cs'` も、同じ内容を残して成功するか、失敗しうること。書かれた文が失敗するとき、読んだ文も失敗しうること。 -/
def CoversBy (S : Meaning → Tables) (E : String → Option Bool) (I : Meaning → Meaning → State → Prop) (A : Meaning → Meaning → State → Except Err State → Prop) (cs' : List Command) : Prop :=
  ∀ (M N : Meaning) (st : State), I M N st →
    (∀ t, A M N st (.ok t) → (∃ t', Did E S M N st cs' (.ok t') ∧ ∀ n, t'.lookup n = t.lookup n) ∨ ∃ e, Did E S M N st cs' (.error e)) ∧
      ∀ e, A M N st (.error e) → ∃ e', Did E S M N st cs' (.error e')

/-- 意味: 読んだ文 `cs'` が、書かれた文 `cs` のすることをすること。 -/
def Covers (S : Meaning → Tables) (E : String → Option Bool) (I : Meaning → Meaning → State → Prop) (cs cs' : List Command) : Prop := CoversBy S E I (fun M N st => Did E S M N st cs) cs'

variable {I : Meaning → Meaning → State → Prop}

/-- 題名: 書かれた文のままに読んだものは、書かれた文のすることをする

変数:
* `S` — 前からあるものの内容
* `E` — テーブルが前からあるか
* `I` — 起こる意味と状態
* `cs` — 文 -/
theorem Covers.refl (cs : List Command) : Covers S E I cs cs := fun _ _ _ _ => ⟨fun t h => .inl ⟨t, h, fun _ => rfl⟩, fun e h => ⟨e, h⟩⟩

theorem did_append {r : Except Err State} : ∀ {cs : List Command} {st : State}, Did E S M N st (cs ++ cs') r ↔
    (∃ t, Did E S M N st cs (.ok t) ∧ Did E S M N t cs' r) ∨ ∃ e, r = .error e ∧ Did E S M N st cs (.error e)
  | [], st => ⟨fun h => .inl ⟨st, rfl, h⟩, fun h => by rcases h with ⟨_, e, h⟩ | ⟨_, _, e⟩ <;> cases e; exact h⟩
  | c :: cs, st => by
    simp only [List.cons_append, Did, did_append (cs := cs)]
    constructor
    · rintro (⟨t, h1, ⟨u, h2, h3⟩ | ⟨e, rfl, h2⟩⟩ | ⟨e, rfl, h1⟩)
      · exact .inl ⟨u, .inl ⟨t, h1, h2⟩, h3⟩
      · exact .inr ⟨e, rfl, .inl ⟨t, h1, h2⟩⟩
      · exact .inr ⟨e, rfl, .inr ⟨e, rfl, h1⟩⟩
    · rintro (⟨u, ⟨t, h1, h2⟩ | ⟨_, h, _⟩, h3⟩ | ⟨e, rfl, ⟨t, h1, h2⟩ | ⟨_, h, h1⟩⟩)
      · exact .inl ⟨t, h1, .inl ⟨u, h2, h3⟩⟩
      · cases h
      · exact .inl ⟨t, h1, .inr ⟨e, rfl, h2⟩⟩
      · cases h; exact .inr ⟨e, rfl, h1⟩

/-- **A check of the reader's own.** It changes nothing, and it has an outcome.

意味: 文 `cs` が、状態 `st` から、何も変えずに成功するか、失敗しうること。 -/
def Checks (S : Meaning → Tables) (E : String → Option Bool) (M N : Meaning) (st : State) (cs : List Command) : Prop := Did E S M N st cs (.ok st) ∨ ∃ e, Did E S M N st cs (.error e)

/-- 題名: 何も変えない確かめを前に加えても、書かれた文のすることは変わらない。失敗が増えるだけである

変数:
* `S` — 前からあるものの内容
* `E` — テーブルが前からあるか
* `I` — 起こる意味と状態
* `cs` — 書かれた文
* `cs'` — 読んだ文
* `ks` — 加えた確かめ -/
theorem Covers.before {ks : List Command} (hk : ∀ M N st, I M N st → Checks S E M N st ks) (h : Covers S E I cs cs') : Covers S E I cs (ks ++ cs') := fun M N st hi => by
  obtain ⟨h1, h2⟩ := h M N st hi
  rcases hk M N st hi with h3 | ⟨e, h3⟩
  · exact ⟨fun t ht => (h1 t ht).imp (fun ⟨t', h4, h5⟩ => ⟨t', did_append.2 (.inl ⟨st, h3, h4⟩), h5⟩) fun ⟨e, h4⟩ => ⟨e, did_append.2 (.inl ⟨st, h3, h4⟩)⟩,
      fun e he => (h2 e he).imp fun _ h4 => did_append.2 (.inl ⟨st, h3, h4⟩)⟩
  · exact ⟨fun _ _ => .inr ⟨e, did_append.2 (.inr ⟨e, rfl, h3⟩)⟩, fun _ _ => ⟨e, did_append.2 (.inr ⟨e, rfl, h3⟩)⟩⟩

/-- 題名: 何も変えない確かめを後に加えても、書かれた文のすることは変わらない。失敗が増えるだけである

変数:
* `S` — 前からあるものの内容
* `E` — テーブルが前からあるか
* `I` — 起こる意味と状態
* `cs` — 書かれた文
* `cs'` — 読んだ文
* `ks` — 加えた確かめ -/
theorem Covers.behind {ks : List Command} (hk : ∀ M N st t, I M N st → Did E S M N st cs' (.ok t) → Checks S E M N t ks) (h : Covers S E I cs cs') : Covers S E I cs (cs' ++ ks) := fun M N st hi => by
  obtain ⟨h1, h2⟩ := h M N st hi
  refine ⟨fun t ht => ?_, fun e he => (h2 e he).imp fun e' h3 => did_append.2 (.inr ⟨e', rfl, h3⟩)⟩
  rcases h1 t ht with ⟨t', h3, h4⟩ | ⟨e, h3⟩
  · exact (hk M N st t' hi h3).imp (fun h5 => ⟨t', did_append.2 (.inl ⟨t', h3, h5⟩), h4⟩) fun ⟨e, h5⟩ => ⟨e, did_append.2 (.inl ⟨t', h3, h5⟩)⟩
  · exact .inr ⟨e, did_append.2 (.inr ⟨e, rfl, h3⟩)⟩

/-! ## The leaf -/

/-- 意味: 場所 `as` の文が、順に `cs` で、`Γ` の変数を読め、変数のテーブルには書かないこと。 -/
def Reads (R : Parts α) (Γ : Scene) (P : String → Bool) (as : List α) (cs : List Command) : Prop :=
  Each (fun a c => VarTypes.Sees (R.vars a) Γ ∧ R.stmt a = .other c ∧ ∀ n ∈ c.writes ++ c.dropped, P n = false) as cs

theorem Like.same (h : Like W S P wr Γ m s) {st : State} (he : ∀ n, st.lookup n = m.tables.lookup n) : Like W S P wr Γ { m with tables := st } s :=
  ⟨fun n => by show s.lookup n = st.lookup n ∨ _; rw [he n]; exact h.tables n, fun n hn => (he n).trans (h.clean n hn), h.scope, h.names, h.vars, h.funs, h.rest, h.saved, h.zone,
    ⟨fun n hn => h.wrote.1 n (he n ▸ hn), h.wrote.2⟩, fun n => (he n).symm ▸ h.holds n⟩

/-- The statements that were read, one after the other, from a state that corresponds when the rows are gone that go by the time `k`. -/
theorem did_ends {as : List α} (hP : ∀ M n r, P n = true → ¬ S M n r) {k : Nat} (hM : ∀ a ∈ as, Can a k M) : ∀ {as' : List α} {cs : List Command} {st s0 : State} {s : State × Nat}, (∀ a ∈ as', a ∈ as) →
    Reads R Γ P as' cs → (∀ c ∈ cs, (∀ n ∈ c.writes ++ c.dropped, wr n) ∧ c.Leaves Γ.holds.written) → Like W S P wr Γ { m with tables := st } s0 → s.1.Worn (W.Off P k) s0 → s.2 ≤ k →
    (∀ t, Did W.there S (m.meaning M) M st cs (.ok t) → ∃ u, (readsAny Can (W.Off P) R W.there S).Ends (as'.foldr .stmt .done) s (.on u) ∧ (∃ v, u.1.Worn (W.Off P k) v ∧ Like W S P wr Γ { m with tables := t } v) ∧ u.2 ≤ k) ∧
      ∀ e, Did W.there S (m.meaning M) M st cs (.error e) → ∃ u, (readsAny Can (W.Off P) R W.there S).Ends (as'.foldr .stmt .done) s (.fail u)
  | [], [], st, s0, s, _, _, _, h, h0, hs => ⟨fun t ht => by cases ht; exact ⟨s, rfl, ⟨s0, h0, h⟩, hs⟩, fun _ he => by cases he⟩
  | a :: as', c :: cs, st, s0, s, ha, ⟨⟨hv, hc, hw⟩, hr⟩, hu, h, h0, hs => by
    have one : ∀ {x : Out State}, (reads (Parts.under R fun _ => M) W.there S).step a s0 x → (readsAny Can (W.Off P) R W.there S).step a s (x.at k) := fun h1 => ⟨k, M, _, _, hs, hM a (ha a List.mem_cons_self), h0, h1, rfl⟩
    have wide := step_wider (h.reading hv M) h.tables hP M hw
    have next : ∀ {t}, Step.Ev (m.meaning M) W.there (S M) st c (.ok t) → ∃ v : State, (readsAny Can (W.Off P) R W.there S).step a s (.on (v, k)) ∧ Like W S P wr Γ { m with tables := t } v := fun {t} h1 => by
      obtain ⟨l, rfl, h4, h5⟩ := wide.1 t h1
      have hl : ∀ n, P n = true → l.lookup n = none := fun n hn => Classical.byContradiction fun hc => by rw [hw n (h5 n hc)] at hn; cases hn
      refine ⟨l ++ s0, one (x := .on _) (show Original.Step _ _ _ _ _ (R.stmt a) _ by rw [hc]; exact .other h4), h.tables.app l, fun n hn => ?_, h.scope, h.names, fun x hx => ?_, h.funs, h.rest, h.saved, h.zone,
        ⟨command_wrote h.wrote.1 (hu c List.mem_cons_self).1 h1, h.wrote.2⟩, command_met h.holds (hu c List.mem_cons_self).2 h1⟩
      · show (l ++ st).lookup n = none
        rw [lookup_app, hl n hn]; exact h.clean n hn
      · obtain ⟨h6, h8⟩ := h.vars x hx
        exact ⟨h6, by rw [lookup_app, hl _ h6]; exact h8⟩
    have ih := fun {t} {u : State × Nat} (h1 : Like W S P wr Γ { m with tables := t } u.1) (h2 : u.2 ≤ k) => did_ends hP hM (fun a h => ha a (List.mem_cons_of_mem _ h)) hr (fun c h => hu c (List.mem_cons_of_mem _ h)) h1 .refl h2
    constructor
    · rintro t (⟨u, h1, h2⟩ | ⟨_, h1, _⟩)
      · obtain ⟨v, h3, h4⟩ := next h1
        obtain ⟨w, h5, h6⟩ := (ih (u := (v, k)) h4 (Nat.le_refl _)).1 t h2
        exact ⟨w, .inr ⟨_, h3, h5⟩, h6⟩
      · cases h1
    · rintro e (⟨u, h1, h2⟩ | ⟨_, h1, h2⟩)
      · obtain ⟨v, h3, h4⟩ := next h1
        obtain ⟨w, h5⟩ := (ih (u := (v, k)) h4 (Nat.le_refl _)).2 e h2
        exact ⟨w, .inr ⟨_, h3, h5⟩⟩
      · cases h1
        exact ⟨(s0, k), .inl ⟨_, rfl, one (x := .fail _) ⟨rfl, .inl ⟨e, show Original.Step _ _ _ _ _ (R.stmt a) _ by rw [hc]; exact .other (wide.2 e h2)⟩⟩⟩⟩

/-- **A statement on tables, whatever its meaning is.** `Q` is what the written statement does by the reference, `A` the same without the memory. -/
theorem sim_covered {p : Code} {Q : Memory → Meaning → Option (Except Err State) → Prop} {A : Meaning → Meaning → State → Except Err State → Prop} (hP : ∀ M n r, P n = true → ¬ S M n r) {as : List α}
    (hp : ∀ {n m o}, m.saved = Γ.saved → p.Run W n m o → W.During m (fun m M => answered (Q m M) fun r o => o = wrote m r) o) (hQ : ∀ {m N r}, Q m N (some r) → A (m.meaning N) N m.tables r)
    (hW : W.Timely Γ (fun k M => ∀ a ∈ as, Can a k M) fun N m => A (m.meaning N) N m.tables) (hc : CoversBy S W.there I A cs')
    (hi : ∀ {m s} k M, Like W S P wr Γ m s → (∀ a ∈ as, Can a k M) → I (m.meaning M) M m.tables) (hr : Reads R Γ P as cs') (hu : ∀ c ∈ cs', (∀ n ∈ c.writes ++ c.dropped, wr n) ∧ c.Leaves Γ.holds.written) :
    Sim W (Level W S P wr Γ) (Level W S P wr Γ) (readsAny Can (W.Off P) R W.there S) p (as.foldr .stmt .done) := by
  rintro n m s hL
  have key : ∀ o, p.Run W n m o → W.During m (fun m M => answered (Q m M) fun r o => o = wrote m r) o := fun _ => hp hL.1.choose_spec.2.saved
  have go : ∀ {m' N r}, W.Ages m m' → W.At m' N → Q m' N (some r) → (∃ t u, r = .ok t ∧ (readsAny Can (W.Off P) R W.there S).Ends (as.foldr .stmt .done) s (.on u) ∧
      Level W S P wr Γ { m' with tables := t } u) ∨ ∃ u, (readsAny Can (W.Off P) R W.there S).Ends (as.foldr .stmt .done) s (.fail u) := fun {m' N r} ha h1 h2 => by
    obtain ⟨⟨st, hw, h⟩, hk, hcalm⟩ := hL.ages ha
    obtain ⟨M, hM, h3⟩ := hW m' N h.zone h.saved h.funs h1
    have h4 := h3 _ (hQ h2)
    obtain ⟨h5, h6⟩ := did_ends hP hM (m := m') (st := m'.tables) (fun _ h => h) hr hu h hw hk.1
    obtain ⟨h7, h8⟩ := hc (m'.meaning M) M m'.tables (hi _ M h hM)
    cases r with
    | ok t =>
      rcases h7 t h4 with ⟨t', h9, he⟩ | ⟨e, h9⟩
      · obtain ⟨u, h10, ⟨v, h11, h12⟩, h13⟩ := h5 t' h9
        exact .inl ⟨t, u, rfl, h10, ⟨v, h11, h12.same (m := { m' with tables := t' }) fun n => (he n).symm⟩, ⟨h13, hk.2⟩, hcalm⟩
      · exact .inr (h6 e h9)
    | error e => exact .inr ((h8 e h4).elim fun e' h9 => h6 e' h9)
  constructor
  · intro t ht
    rcases key _ ht with ⟨m', N, ha, h1, ⟨r, h2, h3⟩ | ⟨_, h3⟩⟩
    · rcases go ha h1 h2 with ⟨t, u, rfl, h4, h5⟩ | h4
      · cases h3; exact .inl ⟨u, h4, h5⟩
      · exact .inr h4
    · cases h3
  · intro t ht ho
    rcases key _ ht with ⟨m', N, ha, h1, ⟨r, h2, rfl⟩ | ⟨_, rfl⟩⟩
    · rcases go ha h1 h2 with ⟨t, u, rfl, _⟩ | h4
      · exact ho.elim
      · exact h4
    · exact ho.elim

/-- 題名: テーブルについての 1 つの文を、いくつかの文に読んでも、1 つも読まなくても、読んだ文が書かれた文のすることをするなら、書かれた文のすることは許されるか、失敗しうる

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `Γ` — 見える変数、関数、手続きと、呼び出しの場所
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `as` — 読んだ文の場所
* `cs` — 書かれた文がテーブルに行うこと
* `cs'` — 読んだ文
* `I` — 起こる意味と状態
* `wr` — 書いてよい名前 -/
theorem sim_many (hS : W.Fixed S) (hP : ∀ M n r, P n = true → ¬ S M n r) {as : List α}
    (hW : W.Timely Γ (fun k M => ∀ a ∈ as, Can a k M) fun N m => Did W.there S (m.meaning N) N m.tables cs) (hc : Covers S W.there I cs cs')
    (hi : ∀ {m s} k M, Like W S P wr Γ m s → (∀ a ∈ as, Can a k M) → I (m.meaning M) M m.tables) (hr : Reads R Γ P as cs')
    (hu : ∀ c ∈ cs', (∀ n ∈ c.writes ++ c.dropped, wr n) ∧ c.Leaves Γ.holds.written) (hb : Γ.saved = none ∨ ∀ c ∈ cs, c.barred = some false) :
    Sim W (Level W S P wr Γ) (Level W S P wr Γ) (readsAny Can (W.Off P) R W.there S) (.tables cs) (as.foldr .stmt .done) := by
  refine sim_covered (Q := fun m M => W.Steps M m cs m.tables) hP (fun {n m _} hm => ?_) (fun h => steps_did hS h) hW hc hi hr hu
  have hk : ¬ (m.saved.isSome = true ∧ cs.any (fun c => c.barred != some false) = true) := fun h1 => hb.elim (fun h2 => by rw [hm, h2] at h1; cases h1.1) fun h2 => by
    obtain ⟨c, h3, h4⟩ := List.any_eq_true.1 h1.2
    rw [h2 c h3] at h4; cases h4
  cases n <;> exact fun ho => ho.elim (fun h => absurd ⟨h.1, h.2.1⟩ hk) (·.2)

end Flowtract.GoogleSql.Tree.Reference
