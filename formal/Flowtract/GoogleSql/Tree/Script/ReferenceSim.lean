import Flowtract.GoogleSql.Tree.Script.ReferenceTables
import Flowtract.GoogleSql.Tree.Script.Followed

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceSim — what a written script does, the statements read for it do

`Sim L L' X p f`: whatever the written script `p` (`Code.Run`) can do, the read script `f` (`Control.Flow.Ends`) can do, or `f` can fail. "Or can fail" is enough for a
verification, which is established only with the proof that nothing fails, and it is needed: a variable of Flowtract holds no array with a NULL element, one of BigQuery may.

* `Sim.skip`, `.seq`, `.raise`, `.ifs`, `.block`, `.guarded` — the relation is put together from its parts. The leaves are open, so the forms that are rewritten (CALL, FOR, EXECUTE
  IMMEDIATE, INTO, loops) enter in the same way, each with a proof of its own `Sim`.
* `Like` — how the memory of a written script and the state of the read statements belong together.
* `sim_tables`, `sim_set`, `sim_declare`, `test_like` — the leaves: a statement on tables, SET, DECLARE, a condition.
* `Takes` — what the expression of a read assignment has to do: the coercion to the type of the variable and its length, precision and scale are in it. `takes_taken` shows it for a type that is the same or of which
  the documentation says that it is coerced, and only where no value of the expression becomes another one in the variable (`Settled`: no NULL array, which BigQuery may keep or turn into an empty one).
* `straight_sim` — a script of these forms that was read in its own shape. What `Matched` asks besides: one variable for each DECLARE and SET, with a type whose values are stored as they are (`Ty.steady`);
  read assignments that satisfy `Takes`; handlers that never end normally; no default time zone, no variable, function or procedure from outside at the start (`Like.start`).
* `does_total`, `does_no_variable` — **the premise of `written_permits` on what the statements do (`Parts.Does`) can be met only where every read statement and condition has an outcome in every
  state.** No statement or condition that needs the value of a variable, or a table the script makes, has one in a state without it. So for nearly every script no `Control.World` satisfies the
  premise, and `written_permits` says nothing; `does_no_variable` shows it for a condition that is a variable.
* `readsAny`, `ends_choice`, `straight_choice` — **the time.** The read statement of a place runs under any meaning the place may have (`Can`), and a run is a run under one choice of a meaning for every place. So a
  statement that asks for the current time is covered, with the meanings of all times as those its place may have (`timely_all`). For one that does not, one meaning is enough (`World.Timeless.timely`; `Script.ReferenceTime`
  derives that from the functions it calls). How the times of two places belong together is not kept: the choices are more than the runs of one clock.
* `sim_permits` — from the written script to the list of statements, where that premise can be met (`Total`).

**What is assumed.** No view that the script
reads depends on a table that it writes (`World.Still`, and `Code.Uses` for the names): BigQuery evaluates a view when it is read, so of a script that writes a table and then reads an older view of it nothing is
said here. Views and tables the script does not read are not spoken of; they may change or depend on the time. No default time zone is set (`Like.zone`).
The tables of variables have the written names (`Like`), not those the reader gives them.

A run of the written script whose outcome is `unknown` is not spoken of: that it does not occur has to be shown apart, for every choice (`Reference`, "What has no meaning here").
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)
open Control (Flow Out ends_append fail_of_fails)

variable {W : World} {α σ : Type} {L L' L'' : Memory → σ → Prop} {X : Control.World α σ}

/-! ## The relation and its composition -/

/-- **The read script `f` permits what the written script `p` permits**, from states that belong together (`L`), or it permits a failure.

意味: `L` で対応する状態から始めたとき、書かれたスクリプト `p` が普通に終わるなら、読んだスクリプト `f` も、`L'` で対応する状態で普通に終わりうるか、失敗しうること。`p` が失敗するなら、
`f` も失敗しうること。 -/
def Sim (W : World) (L L' : Memory → σ → Prop) (X : Control.World α σ) (p : Code) (f : Flow α) : Prop := ∀ n m s, L m s →
  (∀ t, p.Run W n m (.on t) → (∃ u, f.Ends X s (.on u) ∧ L' t u) ∨ ∃ u, f.Ends X s (.fail u)) ∧ ∀ t, p.Run W n m (.failed t) → ∃ u, f.Ends X s (.fail u)

/-- 意味: 書かれたスクリプト `p` が、どの状態からも、普通には終わらないこと。 -/
def Code.Fails (W : World) (p : Code) : Prop := ∀ n m t, ¬ p.Run W n m (.on t)

/-- 意味: 読んだ条件 `c` が、対応する状態で、書かれた条件 `e` の値を許すか、失敗しうること。 -/
def SimTest (W : World) (L : Memory → σ → Prop) (X : Control.World α σ) (e : Expr) (c : α) : Prop :=
  ∀ m s, L m s → ∀ M, W.At m M → ∀ b, W.Test M m e (some b) → X.test c s b ∨ X.test c s none

theorem ends_one {a : α} {s : σ} {o : Out σ} : (Flow.stmt a .done).Ends X s o ↔ X.step a s o := by
  constructor
  · rintro (⟨t, rfl, h⟩ | ⟨t, h, rfl⟩) <;> exact h
  · intro h
    cases o with
    | on t => exact .inr ⟨t, h, rfl⟩
    | fail t => exact .inl ⟨t, rfl, h⟩

theorem Sim.skip : Sim W L L X .skip .done := by
  intro n m s h
  have key : ∀ o, Code.skip.Run W n m o → o = .on m := by cases n <;> exact fun _ h => h
  exact ⟨fun t e => by cases key _ e; exact .inl ⟨s, rfl, h⟩, fun t e => by cases key _ e⟩

/-- 題名: 前の部分と後の部分のそれぞれで、読んだスクリプトが、書かれたスクリプトのすることを許すなら、続けたものでも許す

変数:
* `p` — 書かれた前の部分
* `q` — 書かれた後の部分
* `f` — 読んだ前の部分
* `g` — 読んだ後の部分 -/
theorem Sim.seq {p q : Code} {f g : Flow α} (hp : Sim W L L' X p f) (hq : Sim W L' L'' X q g) : Sim W L L'' X (.seq p q) (f.append g) := by
  intro n m s h
  have stop : (∃ u, f.Ends X s (.fail u)) → ∃ u, (f.append g).Ends X s (.fail u) := fun ⟨u, hu⟩ => ⟨u, ends_append.2 (.inl ⟨u, rfl, hu⟩)⟩
  constructor
  · intro t ht
    rcases run_seq.1 ht with ⟨v, h1, h2⟩ | ⟨_, h2⟩
    · rcases (hp n m s h).1 v h1 with ⟨u, h3, h4⟩ | h3
      · rcases (hq n v u h4).1 t h2 with ⟨w, h5, h6⟩ | ⟨w, h5⟩
        · exact .inl ⟨w, ends_append.2 (.inr ⟨u, h3, h5⟩), h6⟩
        · exact .inr ⟨w, ends_append.2 (.inr ⟨u, h3, h5⟩)⟩
      · exact .inr (stop h3)
    · exact h2.elim
  · intro t ht
    rcases run_seq.1 ht with ⟨v, h1, h2⟩ | ⟨h1, _⟩
    · rcases (hp n m s h).1 v h1 with ⟨u, h3, h4⟩ | h3
      · obtain ⟨w, h5⟩ := (hq n v u h4).2 t h2
        exact ⟨w, ends_append.2 (.inr ⟨u, h3, h5⟩)⟩
      · exact stop h3
    · exact stop ((hp n m s h).2 t h1)

theorem Sim.raise {x : Option Expr} {a : α} : Sim W L L' X (.raise x) (.raise a .done) := by
  intro n m s _
  have key : ∀ o, (Code.raise x).Run W n m o → o = .failed m := by cases n <;> exact fun _ h => h
  exact ⟨fun t e => (by cases key _ e), fun _ _ => ⟨s, rfl⟩⟩

theorem on_pure {R : Out σ → Prop} {o : Out σ} : Control.andThen R (fun t o => o = .on t) o ↔ R o := by
  constructor
  · rintro (⟨t, rfl, h⟩ | ⟨t, h, rfl⟩) <;> exact h
  · intro h
    cases o with
    | on t => exact .inr ⟨t, h, rfl⟩
    | fail t => exact .inl ⟨t, rfl, h⟩

/-- 題名: 条件と 2 つの分岐のそれぞれで、読んだものが、書かれたもののすることを許すなら、IF の全体でも許す

変数:
* `e` — 書かれた条件
* `p` — 書かれた THEN の部分
* `q` — 書かれた ELSE の部分
* `c` — 読んだ条件
* `f` — 読んだ THEN の部分
* `g` — 読んだ ELSE の部分 -/
theorem Sim.ifs {e : Expr} {p q : Code} {c a b : α} {f g : Flow α} (hc : SimTest W L X e c) (hp : Sim W L L' X p f) (hq : Sim W L L' X q g) :
    Sim W L L' X (.ifs e p q) (.ifs c a b f g .done) := by
  intro n m s h
  have key : ∀ o, (Code.ifs e p q).Run W n m o → W.Choice m e (p.Run W n m) (q.Run W n m) o := by cases n <;> exact fun _ h => h
  have out : ∀ o, Control.choice X c (f.Ends X s) (g.Ends X s) s o → (Flow.ifs c a b f g .done).Ends X s o := fun o ho => on_pure.2 ho
  have err : X.test c s none → ∃ u, (Flow.ifs c a b f g .done).Ends X s (.fail u) := fun h => ⟨s, out _ (.inl ⟨h, rfl⟩)⟩
  constructor
  · intro t ht
    rcases key _ ht with ⟨M, hM, ⟨b, h1, h2⟩ | ⟨_, h2⟩⟩
    · rcases hc m s h M hM b h1 with h3 | h3
      · match b, h2 with
        | some true, h2 =>
          exact ((hp n m s h).1 t h2).imp (fun ⟨u, h4, h5⟩ => ⟨u, out _ (.inr (.inl ⟨h3, h4⟩)), h5⟩) fun ⟨u, h4⟩ => ⟨u, out _ (.inr (.inl ⟨h3, h4⟩))⟩
        | some false, h2 =>
          exact ((hq n m s h).1 t h2).imp (fun ⟨u, h4, h5⟩ => ⟨u, out _ (.inr (.inr ⟨h3, h4⟩)), h5⟩) fun ⟨u, h4⟩ => ⟨u, out _ (.inr (.inr ⟨h3, h4⟩))⟩
        | none, h2 => cases h2
      · exact .inr (err h3)
    · cases h2
  · intro t ht
    rcases key _ ht with ⟨M, hM, ⟨b, h1, h2⟩ | ⟨_, h2⟩⟩
    · rcases hc m s h M hM b h1 with h3 | h3
      · match b, h2 with
        | some true, h2 => exact ((hp n m s h).2 t h2).imp fun u h4 => out _ (.inr (.inl ⟨h3, h4⟩))
        | some false, h2 => exact ((hq n m s h).2 t h2).imp fun u h4 => out _ (.inr (.inr ⟨h3, h4⟩))
        | none, _ => exact err h3
      · exact err h3
    · cases h2

theorem run_after_on {n : Nat} {f : Memory → Memory} {p : Code} {m t : Memory} (h : after f (p.Run W n m) (.on t)) : ∃ u, p.Run W n m (.on u) ∧ t = f u := by
  obtain ⟨x, h1, h2⟩ := h
  cases x <;> cases h2
  exact ⟨_, h1, rfl⟩

theorem run_after_failed {n : Nat} {f : Memory → Memory} {p : Code} {m t : Memory} (h : after f (p.Run W n m) (.failed t)) : ∃ u, p.Run W n m (.failed u) := by
  obtain ⟨x, h1, h2⟩ := h
  cases x <;> cases h2
  exact ⟨_, h1⟩

theorem within_within (k : Nat) (m : Memory) : (m.within k).within k = m.within k := by
  simp only [Memory.within, List.drop_drop, List.length_drop]
  congr 2; omega

/-- 題名: ブロックの終わりに変数が終わることが、状態の対応を壊さなければ、読んだスクリプトは、ブロックのすることを許す

変数:
* `p` — 書かれたブロックの中
* `f` — 読んだブロックの中 -/
theorem Sim.block {p : Code} {f : Flow α} (hl : ∀ m s t u, L m s → L' t u → L'' (t.within m.vars.length) u) (hp : Sim W L L' X p f) : Sim W L L'' X (.block p) f := by
  intro n m s h
  have key : ∀ o, (Code.block p).Run W n m o → after (Memory.within m.vars.length) (p.Run W n m) o := by cases n <;> exact fun _ h => h
  constructor
  · intro t ht
    obtain ⟨u, h1, rfl⟩ := run_after_on (key _ ht)
    exact ((hp n m s h).1 u h1).imp_left fun ⟨w, h2, h3⟩ => ⟨w, h2, hl _ _ _ _ h h3⟩
  · intro t ht
    obtain ⟨u, h1⟩ := run_after_failed (key _ ht)
    exact (hp n m s h).2 u h1

/-- **A block with a handler.** The handler has to be one that never ends normally, which is what the reader accepts.

題名: ハンドラーが普通には終わらないとき、読んだスクリプトは、EXCEPTION のあるブロックのすることを許す

変数:
* `p` — 書かれたブロックの中
* `h` — 書かれたハンドラー
* `f` — 読んだブロックの中
* `g` — 読んだハンドラー -/
theorem Sim.guarded {p h : Code} {f g : Flow α} {a : α} (hl : ∀ m s t u, L m s → L' t u → L'' (t.within m.vars.length) u)
    (hp : Sim W L L' X p f) (hh : h.Fails W) (hg : g.fails = true) :
    Sim W L L'' X (.guarded p h) (.guarded f a g .done) := by
  intro n m s hm
  have key : ∀ o, (Code.guarded p h).Run W n m o →
      after (Memory.within m.vars.length) (caught (after (Memory.within m.vars.length) (p.Run W n m)) fun t => h.Run W n t) o := by cases n <;> exact fun _ h => h
  have fail : (∃ u, f.Ends X s (.fail u)) → ∃ u, (Flow.guarded f a g .done).Ends X s (.fail u) := fun ⟨u, hu⟩ =>
    (fail_of_fails (W := X) hg u).imp fun v hv => on_pure.2 (.inr ⟨u, hu, hv⟩)
  constructor
  · intro t ht
    obtain ⟨x, h1, h2⟩ := key _ ht
    cases x with
    | on x =>
      cases h2
      rcases h1 with ⟨v, _, h3⟩ | ⟨h3, _⟩
      · exact absurd h3 (hh _ _ _)
      · obtain ⟨u, h4, rfl⟩ := run_after_on h3
        rcases (hp n m s hm).1 u h4 with ⟨w, h5, h6⟩ | h5
        · exact .inl ⟨w, on_pure.2 (.inl ⟨w, h5, rfl⟩), by rw [within_within]; exact hl _ _ _ _ hm h6⟩
        · exact .inr (fail h5)
    | _ => cases h2
  · intro t ht
    obtain ⟨x, h1, h2⟩ := key _ ht
    cases x with
    | failed x =>
      rcases h1 with ⟨v, h3, _⟩ | ⟨_, h3⟩
      · obtain ⟨u, h4⟩ := run_after_failed h3
        exact fail ((hp n m s hm).2 u h4)
      · exact absurd rfl (h3 x)
    | _ => cases h2

/-! ### Scripts that never end normally -/

theorem Code.Fails.raise {x : Option Expr} : (Code.raise x).Fails W := by intro n m t h; cases n <;> cases h

theorem Code.Fails.left {p q : Code} (h : p.Fails W) : (Code.seq p q).Fails W := by
  intro n m t ht
  rcases run_seq.1 ht with ⟨v, h1, _⟩ | ⟨_, h1⟩
  · exact h _ _ _ h1
  · exact h1

theorem Code.Fails.right {p q : Code} (h : q.Fails W) : (Code.seq p q).Fails W := by
  intro n m t ht
  rcases run_seq.1 ht with ⟨v, _, h1⟩ | ⟨_, h1⟩
  · exact h _ _ _ h1
  · exact h1

theorem Code.Fails.ifs {e : Expr} {p q : Code} (hp : p.Fails W) (hq : q.Fails W) : (Code.ifs e p q).Fails W := by
  intro n m t ht
  have key : W.Choice m e (p.Run W n m) (q.Run W n m) (.on t) := by cases n <;> exact ht
  rcases key with ⟨_, _, ⟨b, _, h2⟩ | ⟨_, h2⟩⟩
  · match b, h2 with
    | some true, h2 => exact hp _ _ _ h2
    | some false, h2 => exact hq _ _ _ h2
    | none, h2 => cases h2
  · cases h2

theorem Code.Fails.block {p : Code} (h : p.Fails W) : (Code.block p).Fails W := by
  intro n m t ht
  have key : after (Memory.within m.vars.length) (p.Run W n m) (.on t) := by cases n <;> exact ht
  obtain ⟨u, h1, _⟩ := run_after_on key
  exact h _ _ _ h1

/-! ## The leaves -/

section
variable {M M' : Meaning} {P : String → Bool} {E : String → Option Bool} {S : Meaning → Tables} {st st' : State}

/-- 題名: テーブルについての文がある状態でしうることは、変数がもっとある状態と、もっと多くを許す関数の意味でもしうる。書き加えるものも同じである

変数:
* `M` — 関数の意味
* `M'` — もっと多くを許す、関数の意味
* `P` — 変数のテーブルの名前であること
* `E` — テーブルが前からあるか
* `S` — 前の内容
* `N` — 前の内容を読む、関数の意味
* `st` — 状態
* `st'` — もっとある状態
* `c` — 文 -/
theorem step_wider (hM : M.Wider M') (h : st.More P E S st') (hP : ∀ M n r, P n = true → ¬ S M n r) (N : Meaning) {c : Command}
    (hw : ∀ n ∈ c.writes ++ c.dropped, P n = false) :
    (∀ u, Step.Ev M E (S N) st c (.ok u) → ∃ l, u = l ++ st ∧ Step.Ev M' E (S N) st' c (.ok (l ++ st')) ∧ ∀ n, l.lookup n ≠ none → n ∈ c.writes ++ c.dropped) ∧
      ∀ e, Step.Ev M E (S N) st c (.error e) → Step.Ev M' E (S N) st' c (.error e) := by
  have hT : ∀ n r, st.tables (S N) n r → st'.tables (S N) n r := fun _ _ => h.tables hP N
  have named : ∀ {ns : List String} {vs : List (Option (List (List Value)))} {n}, (ns.zip vs).lookup n ≠ none → n ∈ ns := fun hn =>
    Classical.byContradiction fun hm => hn (lookup_miss hm)
  have runs : c.runs E st → c.runs E st' := by
    intro hr
    cases c <;> try exact hr
    all_goals
      simp only [Command.runs] at hr ⊢
      rw [h.has (hw _ (by simp [Command.writes]))]; exact hr
  have made : ∀ {n k p}, c.creates = some (n, k, p) → n ∈ c.writes := by
    intro n k p hc
    cases c <;> simp_all [Command.creates, Command.writes]
  constructor
  · intro u hu
    cases hu with
    | run hr h1 => exact ⟨_, rfl, .run (runs hr) (h1.wider hM hT), fun n hn => List.mem_append_left _ (named hn)⟩
    | keep hc h1 => exact ⟨[], rfl, .keep hc (by rw [h.has (hw _ (List.mem_append_left _ (made hc)))]; exact h1), fun n hn => absurd rfl hn⟩
    | drop h1 =>
      rename_i n quiet
      refine ⟨[(n, none)], rfl, .drop (by rw [h.has (hw n (by simp [Command.dropped]))]; exact h1), fun m hm => ?_⟩
      simp only [List.lookup_cons, List.lookup_nil] at hm
      split at hm
      · rename_i e; simp [Command.dropped, beq_iff_eq.1 e]
      · exact absurd rfl hm
  · intro e hu
    cases hu with
    | fail hr h1 => exact .fail (runs hr) (h1.wider hM hT)
    | there hc h1 => exact .there hc (by rw [h.has (hw _ (List.mem_append_left _ (made hc)))]; exact h1)
    | dropErr h1 => exact .dropErr (by rw [h.has (hw _ (by simp [Command.dropped]))]; exact h1)

end

/-- **What the read statements do**, as a `Control.World`. Where the meaning gives a read statement no outcome at all it fails here, so that there is always an outcome.

意味: 読んだ文と条件のすること。意味がどの結果も許さない所では、失敗とする。 -/
def reads (R : Parts α) (E : String → Option Bool) (S : Meaning → Tables) : Control.World α State where
  step a s o := match o with
    | .on t => Original.Step (R.meaning a) (R.vars a) E (S (R.meaning a)) s (R.stmt a) (.ok t)
    | .fail t => t = s ∧ ((∃ e, Original.Step (R.meaning a) (R.vars a) E (S (R.meaning a)) s (R.stmt a) (.error e)) ∨
        ¬ ∃ r, Original.Step (R.meaning a) (R.vars a) E (S (R.meaning a)) s (R.stmt a) r)
  test c s b := (∃ r, Expr.Ev ((R.meaning c).reading (s.values (R.vars c))) (.mk (s.tables (S (R.meaning c))) []) .empty .empty (R.cond c) r ∧ tested r = b) ∨
    (b = none ∧ ¬ ∃ r, Expr.Ev ((R.meaning c).reading (s.values (R.vars c))) (.mk (s.tables (S (R.meaning c))) []) .empty .empty (R.cond c) r)
  step_some a s := by
    by_cases h : ∃ r, Original.Step (R.meaning a) (R.vars a) E (S (R.meaning a)) s (R.stmt a) r
    · obtain ⟨r, h⟩ := h
      cases r with
      | ok t => exact ⟨.on t, h⟩
      | error e => exact ⟨.fail s, rfl, .inl ⟨e, h⟩⟩
    · exact ⟨.fail s, rfl, .inr h⟩
  test_some c s := by
    by_cases h : ∃ r, Expr.Ev ((R.meaning c).reading (s.values (R.vars c))) (.mk (s.tables (S (R.meaning c))) []) .empty .empty (R.cond c) r
    · obtain ⟨r, h⟩ := h; exact ⟨_, .inl ⟨r, h, rfl⟩⟩
    · exact ⟨none, .inr ⟨rfl, h⟩⟩

/-- 意味: 見える変数の、名前と、型と、型に書かれた制限。新しいものが先。 -/
abbrev Scope := List (String × Ty × Core.Conv)

/-- The leaves are stated in such a world. It is no premise on BigQuery: `World.frozen` is such a world by definition, and `straight_sim` goes there from any world in which the names that are read are not changed by
what is written (`World.Still`).

意味: 前からあるどのテーブルとビューの内容も、スクリプトが何を書いても、`S` のままであること。 -/
def World.Fixed (W : World) (S : Meaning → Tables) : Prop := ∀ st, W.before st = S

/-- **The premise of this file about the time**, for one statement `Q`. It is about the outcomes of that statement only, so that it can hold in a world with a clock.

意味: 既定の時間帯を設定しておらず、作った関数が `F` であるどの状態、どの時刻でも、`Q` に許される結果が、どれも、1 つの `M` の下でも許されること。 -/
def World.Timeless {β : Type} (W : World) (F : List (String × FunDef)) (M : Meaning) (Q : Meaning → Memory → β → Prop) : Prop := ∀ m N, m.zone = none → m.funs = F → W.At m N → ∀ r, Q N m r → Q M m r

/-- **What is asked of the meanings of a place.** The meaning is chosen after the time: a statement that asks for the current time gets the meaning of the time it runs at. If the time does not matter, one meaning is
enough (`World.Timeless.timely`); if every meaning of a time may be chosen, nothing at all is asked (`timely_all`).

意味: 既定の時間帯を設定しておらず、作った関数が `F` であるどの状態、どの時刻 `N` にも、`Can` に当たる意味 `M` があって、時刻 `N` で `Q` に許される結果が、どれも `M` の下でも許されること。 -/
def World.Timely {β : Type} (W : World) (F : List (String × FunDef)) (Can : Meaning → Prop) (Q : Meaning → Memory → β → Prop) : Prop :=
  ∀ m N, m.zone = none → m.funs = F → W.At m N → ∃ M, Can M ∧ ∀ r, Q N m r → Q M m r

/-- 題名: 結果が時刻によらず、その 1 つの意味を選べるなら、どの時刻の結果にも、選べる意味がある

変数:
* `W` — スクリプトの周り
* `F` — 関数の定義
* `M` — 1 つの意味
* `Can` — 選べる意味
* `Q` — 文の、許される結果 -/
theorem World.Timeless.timely {β : Type} {F : List (String × FunDef)} {M : Meaning} {Can : Meaning → Prop} {Q : Meaning → Memory → β → Prop} (h : W.Timeless F M Q) (hM : Can M) :
    W.Timely F Can Q := fun m N hz hf hN => ⟨M, hM, h m N hz hf hN⟩

/-- 題名: どの時刻の意味も選べるなら、現在の時刻を使う文にも、どの時刻の結果にも、選べる意味がある

変数:
* `W` — スクリプトの周り
* `F` — 関数の定義
* `Can` — 選べる意味
* `Q` — 文の、許される結果 -/
theorem timely_all {β : Type} {F : List (String × FunDef)} {Can : Meaning → Prop} {Q : Meaning → Memory → β → Prop} (h : ∀ t s, Can (W.meaning t s none)) : W.Timely F Can Q := by
  rintro m N hz _ ⟨t, s, _, rfl⟩
  exact ⟨_, by rw [hz]; exact h t s, fun _ h => h⟩

/-- 意味: 読んだ部分の、場所ごとの意味を `μ` にしたもの。 -/
def Parts.under (R : Parts α) (μ : α → Meaning) : Parts α := { R with meaning := μ }

/-- **What the read statements do when each may run at any of its times.** `ends_choice` turns a run into a choice of one meaning for every place.

意味: 読んだ文と条件が、`Can` に当たる意味のどれかの下ですること。 -/
def readsAny {Can : α → Meaning → Prop} (hC : ∀ a, ∃ M, Can a M) (R : Parts α) (E : String → Option Bool) (S : Meaning → Tables) : Control.World α State where
  step a s o := ∃ M, Can a M ∧ (reads (Parts.under R fun _ => M) E S).step a s o
  test c s b := ∃ M, Can c M ∧ (reads (Parts.under R fun _ => M) E S).test c s b
  step_some a s := (hC a).elim fun M h => ((reads (Parts.under R fun _ => M) E S).step_some a s).imp fun _ h1 => ⟨M, h, h1⟩
  test_some a s := (hC a).elim fun M h => ((reads (Parts.under R fun _ => M) E S).test_some a s).imp fun _ h1 => ⟨M, h, h1⟩

theorem ends_any {Can : α → Meaning → Prop} {hC : ∀ a, ∃ M, Can a M} {R : Parts α} {E : String → Option Bool} {S : Meaning → Tables} {a : α} {M : Meaning} (hM : Can a M) {s : State} {o : Out State}
    (h : (Flow.stmt a .done).Ends (reads (Parts.under R fun _ => M) E S) s o) : (Flow.stmt a .done).Ends (readsAny hC R E S) s o := ends_one.2 ⟨M, hM, ends_one.1 h⟩

/-- **The memory of a written script and the state of the read statements.** `S`: what is there before the script; `P`: the names of the tables of variables; `V`: the variables that are visible, the
newest first.

意味: 書かれたスクリプトの途中の状態 `m` と、読んだ文の途中の状態 `s` の対応。テーブルの内容は同じで、見える変数は `V` で、どれも `s` の変数のテーブルに同じ値を持つ。関数は `F` である。`s` には、
終わったブロックの変数が残っていてもよい。開いているトランザクションは無く、既定の時間帯は設定されていない。 -/
structure Like (W : World) (S : Meaning → Tables) (P : String → Bool) (V : Scope) (F : List (String × FunDef)) (m : Memory) (s : State) : Prop where
  tables : m.tables.More P W.there S s
  clean : ∀ n, P n = true → m.tables.lookup n = none
  scope : m.vars.map (fun x => (x.name, x.type, x.limit)) = V
  names : (V.map (·.1)).Nodup
  vars : ∀ x ∈ m.vars, P x.name = true ∧ s.lookup x.name = some (some [[heldAs x.type x.value]])
  funs : m.funs = F
  saved : m.saved = none
  zone : m.zone = none

/-- 意味: 読んだ文から、見える変数 `V` が同じ型で見え、関数が `F` であること。 -/
def VarTypes.Sees (τ : VarTypes) (V : Scope) (F : List (String × FunDef)) : Prop := (∀ x ∈ V, τ x.1 = some x.2.1) ∧ τ.defs = F

variable {S : Meaning → Tables} {P : String → Bool} {V : Scope} {F : List (String × FunDef)} {τ : VarTypes} {m : Memory} {s : State}

/-- 題名: ブロックの終わりに変数が終わると、読んだ文の状態は、ブロックの前の変数だけが見える状態に対応する

変数:
* `P` — 変数のテーブルの名前であること
* `V` — ブロックの前に見える変数
* `N` — ブロックの中で宣言した変数
* `F` — 関数の定義
* `m` — ブロックの前の、書かれたスクリプトの状態
* `s` — ブロックの前の、読んだ文の状態
* `t` — ブロックの中の終わりの、書かれたスクリプトの状態
* `u` — ブロックの中の終わりの、読んだ文の状態 -/
theorem Like.leave {N : Scope} {t : Memory} {u : State} (h : Like W S P V F m s) (h' : Like W S P (N ++ V) F t u) :
    Like W S P V F (t.within m.vars.length) u := by
  have hl : m.vars.length = V.length := by rw [← h.scope, List.length_map]
  have hk : t.vars.length - m.vars.length = N.length := by
    have := congrArg List.length h'.scope
    simp only [List.length_map, List.length_append] at this
    omega
  exact ⟨h'.tables, h'.clean, by simp only [Memory.within, hk, List.map_drop, h'.scope, List.drop_left], h.names,
    fun x hx => h'.vars x (List.mem_of_mem_drop hx), h'.funs, h'.saved, h'.zone⟩

theorem var_name {n : String} {x : Var} (h : m.var? n = some x) : x ∈ m.vars ∧ x.name = n := by
  unfold Memory.var? at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- 題名: 対応する状態では、書かれたスクリプトの変数と関数の値は、読んだ文でも同じである

変数:
* `P` — 変数のテーブルの名前であること
* `V` — 見える変数
* `F` — 関数の定義
* `τ` — 読んだ文が読める変数
* `m` — 書かれたスクリプトの状態
* `s` — 読んだ文の状態
* `M` — 関数の意味 -/
theorem Like.reading (h : Like W S P V F m s) (hv : VarTypes.Sees τ V F) (M : Meaning) : (M.reading m.values).Wider (M.reading (s.values τ)) := by
  have e : definition (s.values τ).defs = definition m.values.defs := by show definition τ.defs = definition m.funs; rw [h.funs, hv.2]
  refine ⟨fun f ps t vs r hr => ?_, by simp only [Meaning.reading, e], rfl, rfl, rfl, rfl, rfl, by simp only [Meaning.reading, e]⟩
  simp only [Meaning.reading, e] at hr ⊢
  split at hr
  · obtain ⟨h1, v, h2, h3⟩ := hr
    refine ⟨h1, v, ?_, h3⟩
    simp only [Memory.values, Option.map_eq_some_iff] at h2
    obtain ⟨x, h4, h5⟩ := h2
    cases h5
    obtain ⟨h6, h7⟩ := var_name h4
    rw [← h7]
    exact held_values (hv.1 _ (by rw [← h.scope]; exact List.mem_map_of_mem h6)) (h.vars x h6).2
  · exact hr

theorem Like.eval (h : Like W S P V F m s) (hS : W.Fixed S) (hv : VarTypes.Sees τ V F) (hP : ∀ M n r, P n = true → ¬ S M n r) {M : Meaning} {e : Expr} {r} (he : W.Eval M m e r) :
    Expr.Ev (M.reading (s.values τ)) (.mk (s.tables (S M)) []) .empty .empty e r := by
  unfold World.Eval at he
  rw [hS] at he
  exact Expr.Ev.wider (h.reading hv M) he (.mk (fun _ => .mk (s.tables (S M)) []) (fun _ _ => h.tables.tables hP M) nofun nofun)

variable {R : Parts α} {Can : α → Meaning → Prop} {hC : ∀ a, ∃ M, Can a M}

/-- 題名: どの時刻の条件の結果にも、選べる意味があり、前からあるものの内容が変わらないなら、書かれた条件と同じ式を読んだ条件は、書かれた条件の値を許す

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `V` — 見える変数
* `F` — 関数の定義
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `c` — 読んだ条件 -/
theorem test_like (hS : W.Fixed S) (hP : ∀ M n r, P n = true → ¬ S M n r) {c : α} (hW : W.Timely F (Can c) fun N m => W.Eval N m (R.cond c)) (hv : VarTypes.Sees (R.vars c) V F) :
    SimTest W (Like W S P V F) (readsAny hC R W.there S) (R.cond c) c := by
  rintro m s h N h1 b ⟨r, h2, h3⟩
  obtain ⟨M, hM, hW⟩ := hW m N h.zone h.funs h1
  match r, h2, h3 with
  | some (.ok v), h2, h3 =>
    simp only [metBy] at h3
    split at h3
    · rename_i h4
      cases h3
      exact .inl ⟨M, hM, .inl ⟨_, h.eval hS hv hP (hW _ h2), by simp [tested, h4]⟩⟩
    · cases h3
  | some (.error x), h2, h3 => cases h3; exact .inl ⟨M, hM, .inl ⟨_, h.eval hS hv hP (hW _ h2), rfl⟩⟩
  | none, _, h3 => cases h3

theorem steps_one {N : Meaning} {c : Command} {st : State} {r : Except Err State} (h : W.Steps N m [c] st (some r)) :
    Step.Ev (N.reading m.values) W.there (W.before st N) st c r := by
  obtain ⟨x, h1, h2⟩ := h
  match x, h1, h2 with
  | some (.ok t), h1, h2 => cases h2; exact h1
  | some (.error e), h1, h2 => cases h2; exact h1
  | none, _, h2 => cases h2

/-- 題名: どの時刻の結果にも、選べる意味があり、前からあるものの内容が変わらないなら、テーブルについての文は、読んだ文が書かれた文と同じなら、書かれた文のすることを許す

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `V` — 見える変数
* `F` — 関数の定義
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `a` — 読んだ文の場所
* `c` — 文 -/
theorem sim_tables (hS : W.Fixed S) (hP : ∀ M n r, P n = true → ¬ S M n r) {a : α} {c : Command}
    (hW : W.Timely F (Can a) fun N m => Step.Ev (N.reading m.values) W.there (S N) m.tables c) (hv : VarTypes.Sees (R.vars a) V F)
    (hs : R.stmt a = .other c) (hw : ∀ n ∈ c.writes ++ c.dropped, P n = false) :
    Sim W (Like W S P V F) (Like W S P V F) (readsAny hC R W.there S) (.tables [c]) (.stmt a .done) := by
  intro n m s h
  have key : ∀ o, (Code.tables [c]).Run W n m o → W.During m (fun M => answered (W.Steps M m [c] m.tables) fun r o => o = wrote m r) o := by
    have hk : ¬ m.saved.isSome = true := by rw [h.saved]; nofun
    cases n <;> exact fun _ ho => ho.elim (fun h => absurd h.1 hk) (·.2)
  have step : ∀ {N r}, W.At m N → W.Steps N m [c] m.tables (some r) → ∃ M, Can a M ∧ Step.Ev (M.reading m.values) W.there (S M) m.tables c r := fun h1 h2 =>
    (hW m _ h.zone h.funs h1).imp fun M ⟨hM, h3⟩ => ⟨hM, h3 _ (by have h4 := steps_one h2; rw [hS] at h4; exact h4)⟩
  constructor
  · intro t ht
    rcases key _ ht with ⟨N, h1, ⟨r, h2, h3⟩ | ⟨_, h3⟩⟩
    · cases r with
      | error e => cases h3
      | ok u =>
        cases h3
        obtain ⟨M, hM, h2⟩ := step h1 h2
        obtain ⟨l, rfl, h4, h5⟩ := (step_wider (h.reading hv M) h.tables hP M hw).1 u h2
        have hl : ∀ n, P n = true → l.lookup n = none := fun n hn => Classical.byContradiction fun hc => by
          rw [hw n (h5 n hc)] at hn; cases hn
        refine .inl ⟨l ++ s, ends_any hM (ends_one.2 (show Original.Step _ _ _ _ _ (R.stmt a) _ by rw [hs]; exact .other h4)),
          ⟨h.tables.app l, fun n hn => ?_, h.scope, h.names, fun x hx => ?_, h.funs, h.saved, h.zone⟩⟩
        · show (l ++ m.tables).lookup n = none
          rw [lookup_app, hl n hn]; exact h.clean n hn
        · obtain ⟨h6, h8⟩ := h.vars x hx
          exact ⟨h6, by rw [lookup_app, hl _ h6]; exact h8⟩
    · cases h3
  · intro t ht
    rcases key _ ht with ⟨N, h1, ⟨r, h2, h3⟩ | ⟨_, h3⟩⟩
    · cases r with
      | ok u => cases h3
      | error e =>
        obtain ⟨M, hM, h2⟩ := step h1 h2
        exact ⟨s, ends_any hM (ends_one.2 ⟨rfl, .inl ⟨e, show Original.Step _ _ _ _ _ (R.stmt a) _ by rw [hs]; exact .other ((step_wider (h.reading hv M) h.tables hP M hw).2 e h2)⟩⟩)⟩
    · cases h3

/-! ### Variables that get a value -/

/-- 意味: 型 `t` の変数の値が、変数のテーブルに書き込めるなら、変わらずに残ること。FLOAT64 を含む型では、`-0` があるので成り立たない。 -/
def Steady (t : Ty) : Prop := ∀ v u w, (heldIn t).sql? = some u → Core.Row.write [heldAs t v] [u] = some w → w = [heldAs t v]

/-- 意味: 値の形を変えずに書き込める型か、そのような要素の配列。読み取りは、ほかの型の変数を断る（`arrayInside`）。 -/
def Ty.steady : Ty → Bool
  | .array e => e.sql?.all (·.storedAsIs)
  | t => t.sql?.all (·.storedAsIs)

theorem writeElems_same {t : Core.SqlType} (ht : t.storedAsIs = true) : ∀ {xs ys : List Value}, Core.Datum.writeElems xs t = some ys → ys = xs
  | [], _, h => by simp [Core.Datum.writeElems] at h; exact h
  | none :: _, _, h => by simp [Core.Datum.writeElems] at h
  | some d :: xs, ys, h => by
    simp only [Core.Datum.writeElems, Core.Datum.write_asIs d t ht] at h
    split at h
    · rename_i a b e1 e2; cases e1; cases h; rw [writeElems_same ht e2]
    · cases h

theorem write_same {u : Core.SqlType} (hu : u.storedAsIs = true) (v : Value) : Core.Row.write [v] [u] = some [v] := by
  cases v with
  | none => cases u <;> first | rfl | cases hu
  | some d => simp [Core.Row.write, Core.Datum.writeFields, Core.Datum.write_asIs d u hu]

/-- 題名: 読み取りが受け付ける型の変数の値は、変数のテーブルに書き込めるなら、変わらずに残る

変数:
* `t` — 変数の型 -/
theorem steady_ok {t : Ty} (h : Ty.steady t = true) : Steady t := by
  intro v u w hu hw
  have plain : ∀ {t : Ty}, heldIn t = t → (∀ v, heldAs t v = v) → t.sql?.all (·.storedAsIs) = true → (heldIn t).sql? = some u →
      Core.Row.write [heldAs t v] [u] = some w → w = [heldAs t v] := by
    intro t h1 h2 h3 h4 h5
    rw [h1] at h4
    rw [h4] at h3
    rw [h2] at h5 ⊢
    rw [write_same h3] at h5
    exact (Option.some.inj h5).symm
  cases t with
  | array e =>
    cases hs : e.sql? with
    | none => simp [heldIn, Ty.sql?, Ty.sql?.fields, hs] at hu
    | some a =>
      simp [heldIn, Ty.sql?, Ty.sql?.fields, hs] at hu
      subst hu
      have ha : a.storedAsIs = true := by simpa [Ty.steady, hs] using h
      cases v with
      | none => simp [heldAs, Core.Row.write, Core.Datum.writeFields, Core.SqlType.writtenNull] at hw ⊢; exact hw.symm
      | some d =>
        have h1 : ∀ d', d.write (.array a) = some d' → d' = d := by
          intro d' h1
          cases d with
          | arr xs =>
            simp only [Core.Datum.write, Option.map_eq_some_iff] at h1
            obtain ⟨ys, h2, rfl⟩ := h1
            rw [writeElems_same ha h2]
          | _ => simp only [Core.Datum.write] at h1; exact (Option.some.inj h1).symm
        simp only [heldAs, Option.map_some, Core.Row.write, Core.Datum.writeFields, Core.Datum.write, List.map_cons, List.map_nil] at hw ⊢
        cases hx : d.write (.array a) with
        | none => simp [hx] at hw
        | some d' => cases h1 d' hx; simp [hx] at hw; exact hw.symm
  | simple _ => exact plain rfl (fun _ => rfl) h hu hw
  | range _ => exact plain rfl (fun _ => rfl) h hu hw
  | struct _ => exact plain rfl (fun _ => rfl) h hu hw
  | enum _ _ => exact plain rfl (fun _ => rfl) h hu hw

/-- 意味: 型 `u` の変数の値 `v` が、読んだ文の変数のテーブルに書き込めないこと。 -/
def Unfit (u : Ty) (v : Value) : Prop := ∃ s, (heldIn u).sql? = some s ∧ Core.Row.write [heldAs u v] [s] = none

/-- 意味: 読んだ式 `e` の値を、型 `u` の変数に入れることが、失敗しうること。 -/
def Refused (N : Meaning) (T : Tables) (u : Ty) (e : Expr) : Prop :=
  (∃ x, Expr.Ev N (.mk T []) .empty .empty e (.error x)) ∨ ∃ v, Expr.Ev N (.mk T []) .empty .empty e (.ok v) ∧ Unfit u v

/-- **What the expression of a read assignment has to do.** The conversion and the limit of the variable are in it: it is not the written expression but that expression inside a CAST, as the analyzer gives it.

意味: 書かれた式 `e` の値を、型 `u`、制限 `l` の変数に入れるときに許される値を、読んだ式 `e'` がどれも許すか、失敗しうること。書かれたほうが失敗しうるなら、読んだほうも失敗しうること。 -/
def Takes (M : Meaning) (u : Ty) (l : Core.Conv) (e e' : Expr) : Prop := ∀ (V : Values) (T : Tables),
  (∀ v, Expr.Ev (M.reading V) (.mk T []) .empty .empty e (.ok v) → ∀ r, Converts M (e.coercion u) e.type u l v (some r) →
      (∃ w, r = .ok w ∧ Expr.Ev (M.reading V) (.mk T []) .empty .empty e' (.ok w)) ∨ Refused (M.reading V) T u e') ∧
    ∀ x, Expr.Ev (M.reading V) (.mk T []) .empty .empty e (.error x) → Refused (M.reading V) T u e'

/-- 意味: 読んだ式 `e'` が、式 `e` の値に制限 `l` を当てはめた結果を許し、`e` が失敗しうるなら失敗しうること。 -/
def Limits (M : Meaning) (l : Core.Conv) (e e' : Expr) : Prop := ∀ (V : Values) (T : Tables),
  (∀ v, Expr.Ev (M.reading V) (.mk T []) .empty .empty e (.ok v) → Expr.Ev (M.reading V) (.mk T []) .empty .empty e' (fitted l v)) ∧
    ∀ x, Expr.Ev (M.reading V) (.mk T []) .empty .empty e (.error x) → ∃ y, Expr.Ev (M.reading V) (.mk T []) .empty .empty e' (.error y)

theorem fitted_keep (v : Value) : fitted .keep v = .ok v := by cases v <;> rfl

theorem Limits.keep {M : Meaning} (e : Expr) : Limits M .keep e e := fun _ _ => ⟨fun v h => by rw [fitted_keep]; exact h, fun x h => ⟨x, h⟩⟩

/-- 題名: 制限を当てはめる関数の呼び出しは、式の値に制限を当てはめた結果を許す

変数:
* `M` — 関数の意味
* `l` — 制限
* `e` — 式
* `f` — 制限を当てはめる関数
* `t` — 呼び出しの型
* `ns` — 長さと桁数の定数
* `vs` — その値 -/
theorem Limits.call {M : Meaning} {l : Core.Conv} {e : Expr} {f : Fn} {t : Ty} {ns : List Expr} {vs : List Value} (hf : f.name ∉ lazyNames) (hv : f.variable? = none)
    (hd : ∀ ds, definition ds f = none) (he : (partOf e).isNone = true) (hn : ∀ N x o r, Exprs.Ev N x o r (valueArgs ns) (.ok vs))
    (hm : ∀ v, M.scalar f ((e :: ns).filterMap partOf) t (v :: vs) (fitted l v)) : Limits M l e (.call f t (e :: ns)) := by
  have ha : valueArgs (e :: ns) = e :: valueArgs ns := by simp [valueArgs, he]
  refine fun V T => ⟨fun v h => ?_, fun x h => ⟨x, .callErr hf (by rw [ha]; exact .err List.mem_cons_self h)⟩⟩
  refine .call hf (by rw [ha]; exact .cons h (hn ..)) ?_
  simp only [Meaning.reading, hv, hd]
  exact hm v

/-- 意味: 型 `t` の変数に入れる値を計算する、読んだ式。文書が、変換すると述べる組では、CAST する。 -/
def taken (t : Ty) (e : Expr) : Expr := if e.coercion t = .cast then .cast t e false else e

/-- 意味: 型 `u` の変数の中で、値 `v` が別の値にならないこと。書き込めないなら、読んだ文の変数のテーブルにも書き込めない。 -/
def Settled (u : Ty) (v : Value) : Prop := writtenAs u v = .ok v ∨ ((∃ x, writtenAs u v = .error x) ∧ Unfit u v)

/-- **The read expression for a value whose coercion is known**, with the limit of the variable. Where the value could be a NULL array, `Settled` fails: BigQuery's pages permit a variable to hold an empty array then,
and the read statement gives it NULL only.

題名: 値の型が変数の型と同じか、文書が暗黙に変換すると述べる組で、変数の中で値が変わらないなら、CAST して制限を当てはめる式は、書かれた代入のすることを許すか、失敗しうる

変数:
* `M` — 関数の意味
* `u` — 変数の型
* `l` — 変数の制限
* `e` — 書かれた式
* `e'` — 読んだ式 -/
theorem takes_taken {M : Meaning} {u : Ty} {l : Core.Conv} {e e' : Expr} (hk : e.coercion u = .same ∨ e.coercion u = .cast) (hl : Limits M l (taken u e) e')
    (hu : ∀ V T v, Expr.Ev (M.reading V) (.mk T []) .empty .empty e' (.ok v) → Settled u v) : Takes M u l e e' := by
  intro V T
  -- a value behind the conversion
  have go : ∀ w, Expr.Ev (M.reading V) (.mk T []) .empty .empty (taken u e) (.ok w) → ∀ r, Kept u l w r →
      (∃ w, r = .ok w ∧ Expr.Ev (M.reading V) (.mk T []) .empty .empty e' (.ok w)) ∨ Refused (M.reading V) T u e' := by
    intro w h1 r h2
    have h3 := (hl V T).1 w h1
    unfold Kept at h2
    split at h2
    · rename_i z hz
      rw [hz] at h3
      rcases h2 with rfl | rfl
      · exact .inl ⟨z, rfl, h3⟩
      · rcases hu V T z h3 with h4 | ⟨_, h4⟩
        · exact .inl ⟨z, h4, h3⟩
        · exact .inr (.inr ⟨z, h3, h4⟩)
    · rename_i x hx
      rw [hx] at h3
      exact .inr (.inl ⟨x, h3⟩)
  have bad : ∀ x, Expr.Ev (M.reading V) (.mk T []) .empty .empty (taken u e) (.error x) → Refused (M.reading V) T u e' := fun x h => .inl ((hl V T).2 x h)
  constructor
  · rintro v h1 r ⟨x, h2, h3⟩
    rcases hk with hk | hk <;> rw [hk] at h2
    · cases h2
      obtain ⟨y, h3, h4⟩ := h3
      cases h4
      exact go v (by rw [taken, hk]; exact h1) _ h3
    · have h4 : taken u e = .cast u e false := by rw [taken, ite_eq_left hk]
      match x, h2, h3 with
      | some (.ok w), h2, ⟨y, h3, h5⟩ => cases h5; exact go w (by rw [h4]; exact .cast h1 h2) _ h3
      | some (.error x), h2, _ => exact .inr (bad x (by rw [h4]; exact .cast h1 h2))
      | none, _, h3 => cases h3
  · intro x h1
    refine bad x ?_
    unfold taken
    split
    · exact .castErr h1
    · exact h1

/-- 題名: 値の形を変えずに書き込める型の変数では、値は変わらない

変数:
* `u` — 変数の型
* `s` — その SQL の型
* `v` — 値 -/
theorem settled_plain {u : Ty} {s : Core.SqlType} (hs : u.sql? = some s) (ha : s.storedAsIs = true) (v : Value) : Settled u v := .inl (by
  simp only [writtenAs, hs, write_same ha]; rfl)

/-- 題名: 要素が値の形を変えずに書き込める配列の変数では、NULL でない配列は、変わらないか、書き込めない

変数:
* `t` — 要素の型
* `s` — その SQL の型
* `d` — 値 -/
theorem settled_array {t : Ty} {s : Core.SqlType} (hs : t.sql? = some s) (ha : s.storedAsIs = true) (d : Core.Datum) : Settled (.array t) (some d) := by
  have h1 : (Ty.array t).sql? = some (.array s) := by simp [Ty.sql?, hs]
  have h2 : (heldIn (.array t)).sql? = some (.struct [("value", .array s)]) := by simp [heldIn, Ty.sql?, Ty.sql?.fields, hs]
  cases hw : d.write (.array s) with
  | none => exact .inr ⟨⟨_, by simp only [writtenAs, h1, Core.Row.write, Core.Datum.writeFields, hw]; rfl⟩, _, h2,
      by simp [heldAs, Core.Row.write, Core.Datum.writeFields, Core.Datum.write, hw]⟩
  | some d' =>
    have : d' = d := by
      cases d with
      | arr xs =>
        simp only [Core.Datum.write, Option.map_eq_some_iff] at hw
        obtain ⟨ys, h3, rfl⟩ := hw
        rw [writeElems_same ha h3]
      | _ => simp only [Core.Datum.write] at hw; exact (Option.some.inj hw).symm
    subst this
    exact .inl (by simp only [writtenAs, h1, Core.Row.write, Core.Datum.writeFields, hw]; rfl)

/-- 意味: 変数 `n` に、式 `e` の値を入れる、読んだ文。`c` は、値の列。 -/
def giving (n : String) (c : Col) (e : Expr) (g : Head) : Original := .set ⟨[n], [c], [e], .singleRow g⟩

/-- What a read statement does that gives one variable the value of an expression: the table of the variable takes it as it is, or refuses it. -/
theorem giving_ok {T : Tables} {N : Meaning} {n : String} {c : Col} {e : Expr} {g : Head} (hq : c.type.sql?.isSome = true) (hy : Steady c.type) :
    ∃ u, (heldIn c.type).sql? = some u ∧ (∀ v, Expr.Ev (N.reading (s.values τ)) (.mk (s.tables T) []) .empty .empty e (.ok v) →
      if Core.Row.write [heldAs c.type v] [u] = none then Original.Step N τ W.there T s (giving n c e g) (.error .nullElement)
      else Original.Step N τ W.there T s (giving n c e g) (.ok ((n, some [[heldAs c.type v]]) :: s))) ∧
      ∀ x, Expr.Ev (N.reading (s.values τ)) (.mk (s.tables T) []) .empty .empty e (.error x) → Original.Step N τ W.there T s (giving n c e g) (.error x) := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (heldIn_sql hq)
  have types : (Assign.held ⟨[n], [c], [e], .singleRow g⟩).types = [u] := by simp [Assign.held, Stmt.types, heldCol, hu]
  refine ⟨u, hu, fun v h1 => ?_, fun x h1 => .setErr (.err (.projectErr .singleRow (.err List.mem_cons_self (.err List.mem_cons_self h1))))⟩
  have h2 : Stmt.Ev (N.reading (s.values τ)) (s.tables T) (Assign.query ⟨[n], [c], [e], .singleRow g⟩) (.ok [[v]]) :=
    (Assign.query_iff (cols := [c]) (es := [e]) (by simp) rfl (by simpa using hq)).2 ⟨.empty, .singleRow, .cons h1 .nil⟩
  cases hz : Core.Row.write [heldAs c.type v] [u] with
  | none => rw [ite_eq_left rfl]; exact .unfit h2 (by rw [types]; exact hz)
  | some w =>
    rw [ite_eq_right nofun]
    cases hy v u w hu hz
    exact .set h2 (by rw [types]; exact hz)

/-- The value of a written assignment is one that the read expression has, or the table of the variable refuses it. -/
theorem takes_ok (h : Like W S P V F m s) (hS : W.Fixed S) (hv : VarTypes.Sees τ V F) (hP : ∀ M n r, P n = true → ¬ S M n r) {N : Meaning} {t : Ty} {l : Core.Conv} {e e' : Expr}
    (ht : Takes N t l e e') {r : Except Err Value} (hg : W.Given N m t l e (some r)) :
    (∃ w, r = .ok w ∧ Expr.Ev (N.reading (s.values τ)) (.mk (s.tables (S N)) []) .empty .empty e' (.ok w)) ∨ Refused (N.reading (s.values τ)) (s.tables (S N)) t e' := by
  obtain ⟨x, h1, h2⟩ := hg
  match x, h1, h2 with
  | some (.ok v), h1, h2 => exact (ht (s.values τ) (s.tables (S N))).1 v (h.eval hS hv hP h1) r h2
  | some (.error x), h1, _ => exact .inr ((ht (s.values τ) (s.tables (S N))).2 x (h.eval hS hv hP h1))
  | none, _, h2 => cases h2

theorem assign_scope {n : String} {v : Value} : ∀ l : List Var, (assign n v l).map (fun x => (x.name, x.type, x.limit)) = l.map fun x => (x.name, x.type, x.limit)
  | [] => rfl
  | x :: l => by
    unfold assign
    split
    · rfl
    · simp [assign_scope l]

theorem assign_mem {n : String} {v : Value} : ∀ {l : List Var}, (l.map (·.name)).Nodup → ∀ y ∈ assign n v l,
    ∃ x ∈ l, y.name = x.name ∧ y.type = x.type ∧ y.value = if x.name = n then v else x.value
  | [], _, _, h => by cases h
  | x :: l, hd, y, h => by
    simp only [List.map_cons, List.nodup_cons] at hd
    unfold assign at h
    split at h
    · rename_i e
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨x, List.mem_cons_self, rfl, rfl, by simp [e]⟩
      · refine ⟨y, List.mem_cons_of_mem _ h, rfl, rfl, ?_⟩
        have : y.name ≠ n := fun e' => hd.1 (by rw [e, ← e']; exact List.mem_map_of_mem h)
        simp [this]
    · rename_i e
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨y, List.mem_cons_self, rfl, rfl, by simp [e]⟩
      · obtain ⟨x', h1, h2⟩ := assign_mem hd.2 y h
        exact ⟨x', List.mem_cons_of_mem _ h1, h2⟩

/-- A new content of the table of a variable changes nothing else. -/
theorem More.over {st st' : State} {E : String → Option Bool} {S : Meaning → Tables} {n : String} {c} (h : st.More P E S st') (hn : P n = true) (hc : st.lookup n = none) :
    st.More P E S ((n, c) :: st') := h.put fun k => by
  by_cases hk : k = n
  · subst hk; exact .inr (.inl ⟨hc, hn⟩)
  · exact .inl (by simp [List.lookup_cons, beq_eq_false_iff_ne.2 hk])

/-- One name has one type. -/
theorem one_type {β : Type} {n : String} {t u : β} : ∀ {l : List (String × β)}, (l.map (·.1)).Nodup → (n, t) ∈ l → (n, u) ∈ l → t = u
  | [], _, h, _ => by cases h
  | b :: l, hd, h1, h2 => by
    simp only [List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.1 h1 with h1 | h1 <;> rcases List.mem_cons.1 h2 with h2 | h2
    · rw [← h2] at h1; exact (Prod.mk.inj h1).2
    · rw [← h1] at hd; exact absurd (List.mem_map_of_mem (f := (·.1)) h2) hd.1
    · rw [← h2] at hd; exact absurd (List.mem_map_of_mem (f := (·.1)) h1) hd.1
    · exact one_type hd.2 h1 h2

/-- **What an assignment asks of the read statement**, for SET and for DECLARE. -/
theorem sim_giving (hS : W.Fixed S) (hP : ∀ M n r, P n = true → ¬ S M n r) {a : α} (hv : VarTypes.Sees (R.vars a) V F) {n : String} {c : Col} {l : Core.Conv} {e e' : Expr} {g : Head}
    (hs : R.stmt a = giving n c e' g) (ht : Takes (R.meaning a) c.type l e e') (hq : c.type.sql?.isSome = true) (hy : Steady c.type) (h : Like W S P V F m s) :
    (∀ v, W.Given (R.meaning a) m c.type l e (some (.ok v)) → (Flow.stmt a .done).Ends (reads R W.there S) s (.on ((n, some [[heldAs c.type v]]) :: s)) ∨
      ∃ u, (Flow.stmt a .done).Ends (reads R W.there S) s (.fail u)) ∧
    ∀ x, W.Given (R.meaning a) m c.type l e (some (.error x)) → ∃ u, (Flow.stmt a .done).Ends (reads R W.there S) s (.fail u) := by
  obtain ⟨u, hu, act, bad⟩ := giving_ok (W := W) (τ := R.vars a) (s := s) (T := S (R.meaning a)) (N := R.meaning a) (n := n) (e := e') (g := g) hq hy
  have fail : ∀ {x}, Original.Step (R.meaning a) (R.vars a) W.there (S (R.meaning a)) s (giving n c e' g) (.error x) →
      ∃ u, (Flow.stmt a .done).Ends (reads R W.there S) s (.fail u) := fun h => ⟨s, ends_one.2 ⟨rfl, .inl ⟨_, by rw [hs]; exact h⟩⟩⟩
  have refused : Refused ((R.meaning a).reading (s.values (R.vars a))) (s.tables (S (R.meaning a))) c.type e' → ∃ u, (Flow.stmt a .done).Ends (reads R W.there S) s (.fail u) := by
    rintro (⟨x, h1⟩ | ⟨v, h1, u', h3, h4⟩)
    · exact fail (bad x h1)
    · cases hu.symm.trans h3
      have h5 := act v h1
      rw [ite_eq_left h4] at h5
      exact fail h5
  constructor
  · intro v h1
    rcases takes_ok h hS hv hP ht h1 with ⟨w, h2, h3⟩ | h2
    · cases h2
      have h3 := act v h3
      split at h3
      · exact .inr (fail h3)
      · exact .inl (ends_one.2 (show Original.Step _ _ _ _ _ _ _ by rw [hs]; exact h3))
    · exact .inr (refused h2)
  · intro x h1
    rcases takes_ok h hS hv hP ht h1 with ⟨w, h2, _⟩ | h2
    · cases h2
    · exact refused h2

theorem Like.nodup (h : Like W S P V F m s) : (m.vars.map (·.name)).Nodup := by
  have := h.names
  rw [← h.scope, List.map_map] at this
  exact this

/-- **SET.** The conversion and the limit of the variable are in the read expression (`Takes`).

題名: どの時刻の結果にも、選べる意味があり、前からあるものの内容が変わらないなら、SET は、読んだ文が、変換と制限を当てはめた値を変数に入れるとき、書かれた文のすることを許すか、失敗しうる

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `V` — 見える変数
* `F` — 関数の定義
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `a` — 読んだ文の場所
* `n` — 変数の名前
* `c` — 読んだ文の列。型は変数の型
* `l` — 変数の制限
* `e` — 書かれた式
* `e'` — 読んだ式
* `g` — 1 行だけの走査の、列 -/
theorem sim_set (hS : W.Fixed S) (hP : ∀ M n r, P n = true → ¬ S M n r) {a : α} {n : String} {c : Col} {l : Core.Conv} {e e' : Expr} {g : Head}
    (hW : W.Timely F (Can a) fun N m r => W.Given N m c.type l e (some r)) (hv : VarTypes.Sees (R.vars a) V F)
    (hs : R.stmt a = giving n c e' g) (hT : ∀ M, Can a M → Takes M c.type l e e') (hn : (n, c.type, l) ∈ V) (hq : c.type.sql?.isSome = true) (hy : Steady c.type) :
    Sim W (Like W S P V F) (Like W S P V F) (readsAny hC R W.there S) (.set n e) (.stmt a .done) := by
  intro k m s h
  have key : ∀ o, (Code.set n e).Run W k m o → match m.var? n with
      | none => o = .failed m
      | some x => W.During m (fun M => answered (W.Given M m x.type x.limit e) fun r => Assigned m [n] (r.map fun v => [v])) o := by cases k <;> exact fun _ h => h
  -- the variable is visible, with the type of the column
  obtain ⟨y, hy1, hy2⟩ : ∃ y ∈ m.vars, (y.name, y.type, y.limit) = (n, c.type, l) := by rw [← h.scope] at hn; exact List.mem_map.1 hn
  cases hx : m.var? n with
  | none => exact absurd (List.find?_eq_none.1 hx y hy1) (by simp [(Prod.mk.inj hy2).1])
  | some x =>
  obtain ⟨hx1, hx2⟩ := var_name hx
  have hxt := one_type h.names (by rw [← h.scope, ← hx2]; exact List.mem_map_of_mem hx1) hn
  have hPn : P n = true := by rw [← hx2]; exact (h.vars x hx1).1
  simp only [hx, (Prod.mk.inj hxt).1, (Prod.mk.inj hxt).2] at key
  constructor
  · intro t ht
    rcases key _ ht with ⟨N, h1, ⟨r, h2, h3⟩ | ⟨_, h3⟩⟩
    · cases r with
      | error x => obtain ⟨_, _, h3⟩ := h3; cases h3
      | ok v =>
        cases h3
        obtain ⟨M, hM, hW⟩ := hW m N h.zone h.funs h1
        refine ((sim_giving (R := Parts.under R fun _ => M) hS hP hv hs (hT M hM) hq hy h).1 v (hW _ h2)).imp (fun h5 =>
          ⟨_, ends_any hM h5, More.over h.tables hPn (h.clean n hPn), h.clean, (assign_scope m.vars).trans h.scope, h.names, fun z hz => ?_, h.funs, h.saved, h.zone⟩) fun ⟨u, h5⟩ => ⟨u, ends_any hM h5⟩
        obtain ⟨z', h6, h7, h8, h9⟩ := assign_mem h.nodup z hz
        have h10 := h.vars z' h6
        refine ⟨by rw [h7]; exact h10.1, ?_⟩
        by_cases hk : z'.name = n
        · have : z'.type = c.type := (Prod.mk.inj (one_type h.names (by rw [← h.scope, ← hk]; exact List.mem_map_of_mem h6) hn)).1
          rw [h7, h8, h9, ite_eq_left hk, hk, this, List.lookup_cons_self]
        · rw [h7, h8, h9, ite_eq_right hk, List.lookup_cons, beq_eq_false_iff_ne.2 hk]; exact h10.2
    · cases h3
  · intro t ht
    rcases key _ ht with ⟨N, h1, ⟨r, h2, h3⟩ | ⟨_, h3⟩⟩
    · cases r with
      | ok v => cases h3
      | error x =>
        obtain ⟨M, hM, hW⟩ := hW m N h.zone h.funs h1
        exact ((sim_giving (R := Parts.under R fun _ => M) hS hP hv hs (hT M hM) hq hy h).2 x (hW _ h2)).imp fun _ h5 => ends_any hM h5
    · cases h3

/-- 意味: DECLARE の値の式。DEFAULT が無ければ、NULL。 -/
def startValue (t : Ty) (value : Option Expr) : Expr := value.getD (.lit t .null false 0)

/-- **DECLARE of one variable**, with a DEFAULT or without one.

題名: どの時刻の結果にも、選べる意味があり、前からあるものの内容が変わらないなら、変数 1 つの DECLARE は、読んだ文が、変換と制限を当てはめた DEFAULT の値か NULL を変数に入れるとき、書かれた文のすることを許すか、失敗しうる。
後では、その変数も見える

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `V` — 前から見える変数
* `F` — 関数の定義
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `a` — 読んだ文の場所
* `n` — 変数の名前
* `c` — 読んだ文の列。型は変数の型
* `type` — 書かれた型
* `l` — 型に書かれた制限
* `value` — DEFAULT の式
* `e'` — 読んだ式
* `g` — 1 行だけの走査の、列 -/
theorem sim_declare (hS : W.Fixed S) (hP : ∀ M n r, P n = true → ¬ S M n r) {a : α} {n : String} {c : Col} {type : Option Ty} {l : Core.Conv} {value : Option Expr} {e' : Expr} {g : Head}
    (hW : W.Timely F (Can a) fun N m r => W.Given N m c.type l (startValue c.type value) (some r)) (hv : VarTypes.Sees (R.vars a) V F)
    (hs : R.stmt a = giving n c e' g) (hT : ∀ M, Can a M → Takes M c.type l (startValue c.type value) e')
    (hc : type.or (value.map (·.type)) = some c.type) (hn : n ∉ V.map (·.1)) (hPn : P n = true) (hq : c.type.sql?.isSome = true) (hy : Steady c.type) :
    Sim W (Like W S P V F) (Like W S P ((n, c.type, l) :: V) F) (readsAny hC R W.there S) (.declare [n] type l value) (.stmt a .done) := by
  intro k m s h
  have hx : m.var? n = none := List.find?_eq_none.2 fun y hy1 => by
    have : y.name ∈ V.map (·.1) := by rw [← h.scope, List.map_map]; exact List.mem_map_of_mem (f := fun x : Var => x.name) hy1
    simpa using fun e : y.name = n => hn (e ▸ this)
  have key : ∀ o, o ≠ .unknown → (Code.declare [n] type l value).Run W k m o → answered (W.Declared m [n] type l value) (fun r o => match r with
        | .ok vs => o = .on (m.declare c.type l ([n].zip vs))
        | .error _ => o = .failed m) o := by
    have e : ∀ below o, o ≠ .unknown → (Code.declare [n] type l value).Step W below m o → answered (W.Declared m [n] type l value) (fun r o => match r with
        | .ok vs => o = .on (m.declare c.type l ([n].zip vs))
        | .error _ => o = .failed m) o := fun _ o hu ho => by
      have hd : ¬ ([n].any (fun n => (m.var? n).isSome) = true ∨ ¬ [n].Nodup) := by simp [hx]
      simp only [Code.Step] at ho
      split at ho
      · exact absurd ho hu
      refine ho.imp_left fun ⟨r, h1, h2⟩ => ⟨r, h1, ?_⟩
      rw [hc] at h2
      cases r <;> exact h2
    cases k <;> exact e _
  -- what is declared is a value of the read expression
  have given : ∀ r, W.Declared m [n] type l value (some r) → ∃ M, Can a M ∧ ((∃ v, r = .ok [v] ∧ W.Given M m c.type l (startValue c.type value) (some (.ok v))) ∨
      ∃ x, r = .error x ∧ W.Given M m c.type l (startValue c.type value) (some (.error x))) := by
    intro r ⟨xs, h1, h2⟩
    match xs, h1 with
    | [x], ⟨h1, _⟩ =>
    obtain ⟨N, hN, h3⟩ : ∃ N, W.At m N ∧ W.Given N m c.type l (startValue c.type value) x := by
      cases value with
      | none =>
        obtain ⟨z, h4, rfl⟩ := h1
        have hty : type.getD default = c.type := by cases type <;> simp_all
        rw [hty] at h4
        exact (at_some W m).imp fun N hN => ⟨hN, some (.ok none), .lit rfl, some (.ok none), rfl, z, h4, rfl⟩
      | some e =>
        have hty : type.getD e.type = c.type := by cases type <;> simpa using hc
        rw [← hty]; exact h1
    obtain ⟨M, hM, hW⟩ := hW m N h.zone h.funs hN
    refine ⟨M, hM, ?_⟩
    rcases h2 with ⟨vs, h4, h5⟩ | ⟨e, h4, h5⟩ | ⟨_, h5⟩
    · cases h5
      match vs, h4 with
      | [v], h4 => cases h4; exact .inl ⟨v, rfl, hW _ h3⟩
    · cases h5; cases List.mem_singleton.1 h4; exact .inr ⟨e, rfl, hW _ h3⟩
    · cases h5
  constructor
  · intro t ht
    rcases key (.on t) nofun ht with ⟨r, h1, h2⟩ | ⟨_, h2⟩
    · rcases given r h1 with ⟨M, hM, ⟨v, rfl, h3⟩ | ⟨x, rfl, _⟩⟩
      · cases h2
        refine ((sim_giving (R := Parts.under R fun _ => M) hS hP hv hs (hT M hM) hq hy h).1 v h3).imp (fun h5 => ⟨_, ends_any hM h5, More.over h.tables hPn (h.clean n hPn), h.clean, ?_, List.nodup_cons.2 ⟨hn, h.names⟩, fun z hz => ?_, h.funs, h.saved, h.zone⟩) fun ⟨u, h5⟩ => ⟨u, ends_any hM h5⟩
        · show (n, c.type, l) :: m.vars.map (fun x => (x.name, x.type, x.limit)) = _
          rw [h.scope]
        · rcases List.mem_cons.1 (show z ∈ ({ name := n, type := c.type, limit := l, value := v } : Var) :: m.vars from hz) with rfl | hz
          · exact ⟨hPn, List.lookup_cons_self⟩
          · obtain ⟨h6, h7⟩ := h.vars z hz
            have hk : z.name ≠ n := fun e => hn (by
              rw [← e, ← h.scope, List.map_map]; exact List.mem_map_of_mem (f := fun x : Var => x.name) hz)
            exact ⟨h6, by rw [List.lookup_cons, beq_eq_false_iff_ne.2 hk]; exact h7⟩
      · cases h2
    · cases h2
  · intro t ht
    rcases key (.failed t) nofun ht with ⟨r, h1, h2⟩ | ⟨_, h2⟩
    · rcases given r h1 with ⟨M, hM, ⟨v, rfl, _⟩ | ⟨x, rfl, h3⟩⟩
      · cases h2
      · exact ((sim_giving (R := Parts.under R fun _ => M) hS hP hv hs (hT M hM) hq hy h).2 x h3).imp fun _ h5 => ends_any hM h5
    · cases h2

/-! ## Straight scripts -/

/-- **A straight script and what was read for it.** `V`: the variables that are visible before it and behind it.

意味: 文、DECLARE、SET、IF、RAISE、ブロック、普通には終わらないハンドラーからなるスクリプトの、書かれたものと、読んだものが、形が同じで、文と条件が同じで、代入の式が、変換と制限を当てはめたものであること。`Can` は、
場所ごとの、選べる意味で、どの時刻の結果にも、選べる意味があること。`V` は、前に見える変数と、後に見える変数。読んだものは、分岐に付ける変数を入れる前のもので、式は、変数を、書かれた名前で読む。 -/
inductive Matched (W : World) (S : Meaning → Tables) (P : String → Bool) (F : List (String × FunDef)) (Can : α → Meaning → Prop) (R : Parts α) : Scope → Code → Flow α → Scope → Prop
  | skip {V : Scope} : Matched W S P F Can R V .skip .done V
  | seq {V V1 V2 : Scope} {p q : Code} {f g : Flow α} : Matched W S P F Can R V p f V1 → Matched W S P F Can R V1 q g V2 → Matched W S P F Can R V (.seq p q) (f.append g) V2
  | raise {V V' : Scope} {x : Option Expr} {a : α} : Matched W S P F Can R V (.raise x) (.raise a .done) V'
  | ifs {V V' : Scope} {p q : Code} {f g : Flow α} {c a b : α} : W.Timely F (Can c) (fun N m => W.Eval N m (R.cond c)) → VarTypes.Sees (R.vars c) V F →
      Matched W S P F Can R V p f V' → Matched W S P F Can R V q g V' → Matched W S P F Can R V (.ifs (R.cond c) p q) (.ifs c a b f g .done) V'
  | block {V N : Scope} {p : Code} {f : Flow α} : Matched W S P F Can R V p f (N ++ V) → Matched W S P F Can R V (.block p) f V
  | guarded {V N : Scope} {p h : Code} {f g : Flow α} {a : α} : Matched W S P F Can R V p f (N ++ V) → h.Fails W → g.fails = true → Matched W S P F Can R V (.guarded p h) (.guarded f a g .done) V
  | tables {V : Scope} {a : α} {c : Command} : W.Timely F (Can a) (fun N m => Step.Ev (N.reading m.values) W.there (S N) m.tables c) → VarTypes.Sees (R.vars a) V F →
      R.stmt a = .other c → (∀ n ∈ c.writes ++ c.dropped, P n = false) → Matched W S P F Can R V (.tables [c]) (.stmt a .done) V
  | set {V : Scope} {a : α} {n : String} {e e' : Expr} {c : Col} {l : Core.Conv} {g : Head} : W.Timely F (Can a) (fun N m r => W.Given N m c.type l e (some r)) →
      VarTypes.Sees (R.vars a) V F → R.stmt a = giving n c e' g → (∀ M, Can a M → Takes M c.type l e e') → (n, c.type, l) ∈ V → c.type.sql?.isSome = true → Ty.steady c.type = true →
      Matched W S P F Can R V (.set n e) (.stmt a .done) V
  | declare {V : Scope} {a : α} {n : String} {type : Option Ty} {value : Option Expr} {e' : Expr} {c : Col} {l : Core.Conv} {g : Head} :
      W.Timely F (Can a) (fun N m r => W.Given N m c.type l (startValue c.type value) (some r)) → VarTypes.Sees (R.vars a) V F → R.stmt a = giving n c e' g →
      (∀ M, Can a M → Takes M c.type l (startValue c.type value) e') → type.or (value.map (·.type)) = some c.type → n ∉ V.map (·.1) → P n = true → c.type.sql?.isSome = true →
      Ty.steady c.type = true → Matched W S P F Can R V (.declare [n] type l value) (.stmt a .done) ((n, c.type, l) :: V)

/-- A straight script in a world in which nothing that was there before changes. -/
theorem fixed_sim (hS : W.Fixed S) (hP : ∀ M n r, P n = true → ¬ S M n r) {V V' : Scope} {p : Code} {f : Flow α} (h : Matched W S P F Can R V p f V') :
    Sim W (Like W S P V F) (Like W S P V' F) (readsAny hC R W.there S) p f := by
  induction h with
  | skip => exact .skip
  | seq _ _ h1 h2 => exact h1.seq h2
  | raise => exact .raise
  | ifs hW hv _ _ h1 h2 => exact .ifs (test_like hS hP hW hv) h1 h2
  | block _ h1 => exact .block (fun _ _ _ _ => .leave) h1
  | guarded _ hh hg h1 => exact .guarded (fun _ _ _ _ => .leave) h1 hh hg
  | tables hW hv hs hw => exact sim_tables hS hP hW hv hs hw
  | set hW hv hs ht hn hq hy => exact sim_set hS hP hW hv hs ht hn hq (steady_ok hy)
  | declare hW hv hs ht hc hn hp hq hy => exact sim_declare hS hP hW hv hs ht hc hn hp hq (steady_ok hy)

/-! ### One meaning for every place -/

/-- 意味: スクリプトの、文と条件の場所。RAISE と、分岐やハンドラーの目印は、入らない。 -/
def _root_.Flowtract.GoogleSql.Tree.Control.Flow.places : Flow α → List α
  | .done | .raise .. => []
  | .stmt a r => a :: r.places
  | .ifs c _ _ yes no r => c :: (yes.places ++ (no.places ++ r.places))
  | .guarded b _ h r => b.places ++ (h.places ++ r.places)

theorem ends_congr {E : String → Option Bool} {μ ν : α → Meaning} : ∀ (f : Flow α), (∀ a ∈ f.places, μ a = ν a) → ∀ {s : State} {o : Out State},
    f.Ends (reads (Parts.under R μ) E S) s o → f.Ends (reads (Parts.under R ν) E S) s o
  | .done, _, _, _, h | .raise .., _, _, _, h => h
  | .stmt a r, he, s, o, h => by
    have e : (reads (Parts.under R μ) E S).step a = (reads (Parts.under R ν) E S).step a := by
      simp only [reads, Parts.under, he a List.mem_cons_self]
    exact h.imp (fun ⟨t, h1, h2⟩ => ⟨t, h1, e ▸ h2⟩) fun ⟨t, h1, h2⟩ => ⟨t, e ▸ h1, ends_congr r (fun a h => he a (List.mem_cons_of_mem _ h)) h2⟩
  | .ifs c _ _ yes no r, he, s, o, h => by
    have e : (reads (Parts.under R μ) E S).test c = (reads (Parts.under R ν) E S).test c := by
      simp only [reads, Parts.under, he c List.mem_cons_self]
    have go : ∀ {o}, Control.choice (reads (Parts.under R μ) E S) c (yes.Ends (reads (Parts.under R μ) E S) s) (no.Ends (reads (Parts.under R μ) E S) s) s o →
        Control.choice (reads (Parts.under R ν) E S) c (yes.Ends (reads (Parts.under R ν) E S) s) (no.Ends (reads (Parts.under R ν) E S) s) s o := fun h1 =>
      h1.imp (fun h2 => ⟨e ▸ h2.1, h2.2⟩) fun h1 => h1.imp (fun h2 => ⟨e ▸ h2.1, ends_congr yes (fun a h => he a (by simp [Flow.places, h])) h2.2⟩)
        fun h2 => ⟨e ▸ h2.1, ends_congr no (fun a h => he a (by simp [Flow.places, h])) h2.2⟩
    exact h.imp (fun ⟨t, h1, h2⟩ => ⟨t, h1, go h2⟩) fun ⟨t, h1, h2⟩ => ⟨t, go h1, ends_congr r (fun a h => he a (by simp [Flow.places, h])) h2⟩
  | .guarded b _ g r, he, s, o, h => by
    have go : ∀ {o}, Control.caught (b.Ends (reads (Parts.under R μ) E S) s) (fun t => g.Ends (reads (Parts.under R μ) E S) t) o →
        Control.caught (b.Ends (reads (Parts.under R ν) E S) s) (fun t => g.Ends (reads (Parts.under R ν) E S) t) o := fun h1 =>
      h1.imp (fun ⟨t, h2, h3⟩ => ⟨t, ends_congr b (fun a h => he a (by simp [Flow.places, h])) h2, h3⟩)
        fun ⟨t, h2, h3⟩ => ⟨t, ends_congr b (fun a h => he a (by simp [Flow.places, h])) h2, ends_congr g (fun a h => he a (by simp [Flow.places, h])) h3⟩
    exact h.imp (fun ⟨t, h1, h2⟩ => ⟨t, h1, go h2⟩) fun ⟨t, h1, h2⟩ => ⟨t, go h1, ends_congr r (fun a h => he a (by simp [Flow.places, h])) h2⟩

/-- Two choices are put together: the first on `l`, the second elsewhere. -/
theorem choice_join {l : List α} {μ ν : α → Meaning} (hμ : ∀ a, Can a (μ a)) (hν : ∀ a, Can a (ν a)) :
    ∃ κ : α → Meaning, (∀ a, Can a (κ a)) ∧ (∀ a ∈ l, μ a = κ a) ∧ ∀ a, a ∉ l → ν a = κ a := by
  classical
  refine ⟨fun a => if a ∈ l then μ a else ν a, fun a => ?_, fun a h => by simp [h], fun a h => by simp [h]⟩
  dsimp only
  split
  · exact hμ a
  · exact hν a

/-- **A run is a run under one choice of meanings.** A script without loops comes to every place at most once, so the time at which it does is one time. Where a place stands twice in the read script, as in a
written-out loop, the two have to be told apart first (`Nodup`).

題名: どの場所も 1 度しか現れないスクリプトで、文ごとに選べる意味のどれかの下で実行した結果は、場所ごとに意味を 1 つずつ選んで実行した結果である

変数:
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `E` — テーブルが前からあるか
* `S` — 前の内容
* `f` — 読んだスクリプト
* `s` — 始まりの状態
* `o` — 終わり方 -/
theorem ends_choice {E : String → Option Bool} : ∀ (f : Flow α), f.places.Nodup → ∀ {s : State} {o : Out State}, f.Ends (readsAny hC R E S) s o →
    ∃ μ : α → Meaning, (∀ a, Can a (μ a)) ∧ f.Ends (reads (Parts.under R μ) E S) s o
  | .done, _, _, _, h | .raise .., _, _, _, h => ⟨fun a => (hC a).choose, fun a => (hC a).choose_spec, h⟩
  | .stmt a r, hd, s, o, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hd
    rcases h with ⟨t, rfl, M, hM, h3⟩ | ⟨t, ⟨M, hM, h3⟩, h4⟩
    · obtain ⟨κ, h5, h6⟩ := one hC a hM
      exact ⟨κ, h5, .inl ⟨t, rfl, by have := h3; simp only [reads, Parts.under, h6] at this ⊢; exact this⟩⟩
    · obtain ⟨μ, h5, h6⟩ := one hC a hM
      obtain ⟨ν, h7, h8⟩ := ends_choice r h2 h4
      obtain ⟨κ, h9, h10, h11⟩ := choice_join (l := [a]) h5 h7
      refine ⟨κ, h9, .inr ⟨t, ?_, ends_congr r (fun b hb => h11 b fun hc => h1 (List.mem_singleton.1 hc ▸ hb)) h8⟩⟩
      have := h3; simp only [reads, Parts.under, ← h10 a (List.mem_singleton_self a), h6] at this ⊢; exact this
  | .ifs c x y yes no r, hd, s, o, h => by
    simp only [Flow.places, List.nodup_cons, List.nodup_append, List.mem_append, not_or] at hd
    obtain ⟨⟨hc1, hc2, hc3⟩, hy, ⟨hn, hr, hnr⟩, hyr⟩ := hd
    -- the condition and the branch
    have go : ∀ {o}, Control.choice (readsAny hC R E S) c (yes.Ends (readsAny hC R E S) s) (no.Ends (readsAny hC R E S) s) s o →
        ∃ μ : α → Meaning, (∀ a, Can a (μ a)) ∧ Control.choice (reads (Parts.under R μ) E S) c (yes.Ends (reads (Parts.under R μ) E S) s) (no.Ends (reads (Parts.under R μ) E S) s) s o := by
      have test : ∀ {M b} {κ : α → Meaning}, κ c = M → (reads (Parts.under R fun _ => M) E S).test c s b → (reads (Parts.under R κ) E S).test c s b := by
        intro M b κ e h; simp only [reads, Parts.under, e] at h ⊢; exact h
      rintro o (⟨⟨M, hM, h1⟩, rfl⟩ | ⟨⟨M, hM, h1⟩, h2⟩ | ⟨⟨M, hM, h1⟩, h2⟩) <;> obtain ⟨μ, h5, h6⟩ := one hC c hM
      · exact ⟨μ, h5, .inl ⟨test h6 h1, rfl⟩⟩
      · obtain ⟨ν, h7, h8⟩ := ends_choice yes hy h2
        obtain ⟨κ, h9, h10, h11⟩ := choice_join (l := [c]) h5 h7
        exact ⟨κ, h9, .inr (.inl ⟨test ((h10 c (List.mem_singleton_self c)).symm.trans h6) h1, ends_congr yes (fun b hb => h11 b fun hc => hc1 (List.mem_singleton.1 hc ▸ hb)) h8⟩)⟩
      · obtain ⟨ν, h7, h8⟩ := ends_choice no hn h2
        obtain ⟨κ, h9, h10, h11⟩ := choice_join (l := [c]) h5 h7
        exact ⟨κ, h9, .inr (.inr ⟨test ((h10 c (List.mem_singleton_self c)).symm.trans h6) h1, ends_congr no (fun b hb => h11 b fun hc => hc2 (List.mem_singleton.1 hc ▸ hb)) h8⟩)⟩
    rcases h with ⟨t, rfl, h1⟩ | ⟨t, h1, h2⟩
    · obtain ⟨μ, h3, h4⟩ := go h1; exact ⟨μ, h3, .inl ⟨t, rfl, h4⟩⟩
    · obtain ⟨μ, h3, h4⟩ := go h1
      obtain ⟨ν, h5, h6⟩ := ends_choice r hr h2
      obtain ⟨κ, h7, h8, h9⟩ := choice_join (l := (Flow.ifs c x y yes no .done).places) h3 h5
      have h10 := ends_congr (R := R) (S := S) (E := E) (Flow.ifs c x y yes no .done) h8 (on_pure.2 h4)
      refine ⟨κ, h7, .inr ⟨t, on_pure.1 h10, ends_congr r (fun b hb => h9 b ?_) h6⟩⟩
      simp only [Flow.places, List.append_nil, List.mem_cons, List.mem_append, not_or]
      exact ⟨fun e => hc3 (e ▸ hb), fun h => hyr b h b (.inr hb) rfl, fun h => hnr b h b hb rfl⟩
  | .guarded b x g r, hd, s, o, h => by
    simp only [Flow.places, List.nodup_append, List.mem_append] at hd
    obtain ⟨hb, ⟨hg, hr, hgr⟩, hbr⟩ := hd
    have go : ∀ {o}, Control.caught (b.Ends (readsAny hC R E S) s) (fun t => g.Ends (readsAny hC R E S) t) o →
        ∃ μ : α → Meaning, (∀ a, Can a (μ a)) ∧ Control.caught (b.Ends (reads (Parts.under R μ) E S) s) (fun t => g.Ends (reads (Parts.under R μ) E S) t) o := by
      rintro o (⟨t, h1, h2⟩ | ⟨t, h1, h2⟩) <;> obtain ⟨μ, h3, h4⟩ := ends_choice b hb h1
      · exact ⟨μ, h3, .inl ⟨t, h4, h2⟩⟩
      · obtain ⟨ν, h5, h6⟩ := ends_choice g hg h2
        obtain ⟨κ, h7, h8, h9⟩ := choice_join (l := b.places) h3 h5
        exact ⟨κ, h7, .inr ⟨t, ends_congr b h8 h4, ends_congr g (fun a ha => h9 a fun hc => hbr a hc a (.inl ha) rfl) h6⟩⟩
    rcases h with ⟨t, rfl, h1⟩ | ⟨t, h1, h2⟩
    · obtain ⟨μ, h3, h4⟩ := go h1; exact ⟨μ, h3, .inl ⟨t, rfl, h4⟩⟩
    · obtain ⟨μ, h3, h4⟩ := go h1
      obtain ⟨ν, h5, h6⟩ := ends_choice r hr h2
      obtain ⟨κ, h7, h8, h9⟩ := choice_join (l := (Flow.guarded b x g .done).places) h3 h5
      have h10 := ends_congr (R := R) (S := S) (E := E) (Flow.guarded b x g .done) h8 (on_pure.2 h4)
      refine ⟨κ, h7, .inr ⟨t, on_pure.1 h10, ends_congr r (fun a ha => h9 a ?_) h6⟩⟩
      simp only [Flow.places, List.append_nil, List.mem_append, not_or]
      exact ⟨fun h => hbr a h a (.inr ha) rfl, fun h => hgr a h a ha rfl⟩
where
  one (hC : ∀ a, ∃ M, Can a M) (a : α) {M : Meaning} (hM : Can a M) : ∃ μ : α → Meaning, (∀ a, Can a (μ a)) ∧ μ a = M := by
    classical
    refine ⟨fun b => if b = a then M else (hC b).choose, fun b => ?_, by simp⟩
    dsimp only
    split
    · rename_i e; rw [e]; exact hM
    · exact (hC b).choose_spec

/-! ### The theorem -/

theorem Like.frozen {T : Meaning → Tables} {V : Scope} : Like W S P V F m s ↔ Like (W.frozen T) S P V F m s :=
  ⟨fun h => ⟨h.tables, h.clean, h.scope, h.names, h.vars, h.funs, h.saved, h.zone⟩, fun h => ⟨h.tables, h.clean, h.scope, h.names, h.vars, h.funs, h.saved, h.zone⟩⟩

/-- **Everything a straight script can do, the statements read for it can do, or they can fail** — if no view that it reads depends on a table that it writes (`World.Still`; `still_of_reads` derives it from the
dependencies). A statement may ask for the current time: it runs under one of the meanings its place may have (`readsAny`), and `straight_choice` gives one meaning for every place of the run. What else is asked of the
script is in `Matched`.

題名: 文、変数を 1 つずつ扱う DECLARE と SET、IF、RAISE、ブロック、普通には終わらないハンドラーからなるスクリプトを、そのままの形で読み、変数の値がどれもそのまま保存される型で、代入を読んだ式が書かれた代入のすることを許し、
既定の時間帯が無く、どの文にも、どの時刻の結果を許す意味もあり、スクリプトが読むビューの内容がスクリプトの書くもので変わらないなら、書かれたスクリプトが普通に終わるとき、
読んだものも、同じテーブルと変数の値で普通に終わりうるか、失敗しうる。書かれたスクリプトが失敗するとき、読んだものも失敗しうる

変数:
* `W` — スクリプトの周り
* `rd` — スクリプトが読む名前
* `wr` — スクリプトが書く名前
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `F` — 関数の定義
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `V` — 前に見える変数
* `V'` — 後に見える変数
* `p` — 書かれたスクリプト
* `f` — 読んだスクリプト -/
theorem straight_sim {rd wr : String → Prop} (hS : W.Still rd wr S) (hP : ∀ M n r, P n = true → ¬ S M n r) {V V' : Scope} {p : Code} {f : Flow α} (hu : p.Uses rd wr)
    (h : Matched (W.frozen S) S P F Can R V p f V') :
    Sim W (fun m s => Like W S P V F m s ∧ m.Wrote wr) (fun m s => Like W S P V' F m s ∧ m.Wrote wr) (readsAny hC R W.there S) p f := by
  intro n m s ⟨hm, hw⟩
  have go := run_frozen hS n p hu m hw
  obtain ⟨h1, h2⟩ := fixed_sim (hC := hC) (W := W.frozen S) (fun _ => rfl) hP h n m s (Like.frozen.1 hm)
  exact ⟨fun t ht => (h1 t (go _ ht).1).imp_left fun ⟨u, h3, h4⟩ => ⟨u, h3, Like.frozen.2 h4, (go _ ht).2⟩, fun t ht => h2 t (go _ ht).1⟩

/-- 題名: 読んだスクリプトが、文ごとに選べる意味のどれかの下で、書かれたスクリプトのすることを許し、どの場所も 1 度しか現れないなら、書かれたスクリプトのどの実行にも、場所ごとに 1 つずつの意味の選び方があって、
その意味の下で読んだものが、同じように終わりうるか、失敗しうる

変数:
* `W` — スクリプトの周り
* `L` — 始まりの状態の対応
* `L'` — 終わりの状態の対応
* `S` — 前からあるものの内容
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `p` — 書かれたスクリプト
* `f` — 読んだスクリプト
* `n` — 追う深さ
* `m` — 書かれたスクリプトの始まりの状態
* `s` — 読んだものの始まりの状態 -/
theorem straight_choice {E : String → Option Bool} {L L' : Memory → State → Prop} {p : Code} {f : Flow α} (h : Sim W L L' (readsAny hC R E S) p f) (hd : f.places.Nodup) {n : Nat} (hm : L m s) :
    (∀ t, p.Run W n m (.on t) → ∃ μ : α → Meaning, (∀ a, Can a (μ a)) ∧ ((∃ u, f.Ends (reads (Parts.under R μ) E S) s (.on u) ∧ L' t u) ∨ ∃ u, f.Ends (reads (Parts.under R μ) E S) s (.fail u))) ∧
      ∀ t, p.Run W n m (.failed t) → ∃ μ : α → Meaning, (∀ a, Can a (μ a)) ∧ ∃ u, f.Ends (reads (Parts.under R μ) E S) s (.fail u) := by
  obtain ⟨h1, h2⟩ := h n m s hm
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rcases h1 t ht with ⟨u, h3, h4⟩ | ⟨u, h3⟩ <;> obtain ⟨μ, h5, h6⟩ := ends_choice f hd h3
    · exact ⟨μ, h5, .inl ⟨u, h6, h4⟩⟩
    · exact ⟨μ, h5, .inr ⟨u, h6⟩⟩
  · obtain ⟨u, h3⟩ := h2 t ht
    obtain ⟨μ, h5, h6⟩ := ends_choice f hd h3
    exact ⟨μ, h5, u, h6⟩

theorem Like.start : Like W S P [] F { funs := F } [] :=
  ⟨fun _ => .inl rfl, fun _ _ => rfl, rfl, .nil, nofun, rfl, rfl, rfl⟩

/-! ## The list without branches -/

variable {E : String → Option Bool}

/-- 意味: 読んだ文と条件のどれにも、どの状態でも、許される結果があること。 -/
def Total (R : Parts α) (E : String → Option Bool) (S : Meaning → Tables) : Prop :=
  (∀ a, R.read a → ∀ s, ∃ r, Original.Step (R.meaning a) (R.vars a) E (S (R.meaning a)) s (R.stmt a) r) ∧
    ∀ c, R.read c → ∀ s : State, ∃ r, Expr.Ev ((R.meaning c).reading (s.values (R.vars c))) (.mk (s.tables (S (R.meaning c))) []) .empty .empty (R.cond c) r

/-- **What `written_permits` asks of its `W`.**

題名: 「分岐のために書いた文の並びは、分岐のあるスクリプトのすることを許す」という定理の仮定を満たす動作があるのは、読んだ文と条件のどれにも、どの状態でも、許される結果があるときに限る

`Control.World` は、どの文にも、どの状態でも結果があることを求め、`Parts.Does` は、その結果がどれも読んだ文のものであることを求めるからである。

変数:
* `R` — 読んだ部分
* `E` — テーブルが前からあるか
* `S` — 前の内容 -/
theorem does_total : (∃ X : Control.World α State, R.Does E S X) ↔ Total R E S := by
  constructor
  · rintro ⟨X, h⟩
    refine ⟨fun a ha s => ?_, fun c hc s => ?_⟩
    · obtain ⟨o, ho⟩ := X.step_some a s
      cases o with
      | on t => exact ⟨_, h.on a s t ha ho⟩
      | fail t => obtain ⟨e, he⟩ := h.fail a s t ha ho; exact ⟨_, he⟩
    · obtain ⟨b, hb⟩ := X.test_some c s
      obtain ⟨r, hr, _⟩ := h.test c s b hc hb
      exact ⟨r, hr⟩
  · refine fun h => ⟨reads R E S, fun a s t _ h1 => h1, fun a s t ha h1 => ?_, fun c s b hc h1 => ?_⟩
    · exact h1.2.resolve_right fun h2 => h2 (h.1 a ha s)
    · exact h1.resolve_right fun h2 => h2.2 (h.2 c hc s)

/-- **No behaviour meets that premise where a condition is a variable**: in a state in which the variable has no value, reading it has no outcome. The same holds for every other condition and statement that
needs the value of a variable or a table the script makes.

題名: 変数をそのまま条件にする IF のあるスクリプトでは、「分岐のために書いた文の並びは、分岐のあるスクリプトのすることを許す」という定理の仮定を満たす動作が、1 つも無い

変数:
* `R` — 読んだ部分
* `E` — テーブルが前からあるか
* `S` — 前の内容
* `c` — 読んだ条件
* `f` — 変数を読む関数
* `n` — 変数の名前
* `t` — 変数の型 -/
theorem does_no_variable {c : α} (hc : R.read c) {f : Fn} {n : String} {t : Ty} (hf : f.variable? = some n) (he : R.cond c = .call f t []) :
    ¬ ∃ X : Control.World α State, R.Does E S X := by
  rw [does_total]
  intro h
  obtain ⟨r, hr⟩ := h.2 c hc []
  rw [he] at hr
  obtain ⟨v, h1, _⟩ := read_value hf hr
  simp only [State.values, List.lookup_nil] at h1
  split at h1 <;> simp_all

/-- **From the script as it is written to the list of statements**, where the premise of `written_permits` can be met (`does_total`). The statements of the list carry the meanings chosen for their places, so the list
depends on the choice (`ws μ`); what is shown for the list under every choice is shown for the script.

題名: どの場所も 1 度しか現れず、どの選び方でも、読んだ文と条件のどれにも、どの状態でも結果があるなら、書かれたスクリプトのどの実行にも、場所ごとに 1 つずつの意味の選び方があって、書かれたスクリプトが普通に終わるとき、
分岐のために書いた文の並びも、同じテーブルで成功するか、失敗しうる。書かれたスクリプトが失敗するとき、並びも失敗しうる

変数:
* `W` — スクリプトの周り
* `P` — 変数のテーブルの名前であること
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `name` — 条件の変数の名前
* `p` — 書かれたスクリプト
* `r` — 読んだスクリプト
* `ops` — 分岐の無い並び
* `k` — 次に使える番号
* `ws` — 意味の選び方ごとの、並びの要素ごとに書いた文の、読んだもの
* `b` — 始まりに分かっていること
* `L'` — 始まりの状態の対応
* `L` — 終わりの状態の対応
* `F` — 関数の定義
* `n` — 追う深さ -/
theorem sim_permits {name : Nat → String} {p : Code} {r : Flow α} {ops : List (Control.Op α)} {k : Nat} {ws : (α → Meaning) → List (Meaning × VarTypes × Original)} {b : Place}
    {L' L : Memory → State → Prop} (hs : Sim W L' L (readsAny hC R W.there S) p r) (h0 : L' { funs := F } []) (hd : r.places.Nodup)
    (hR : ∀ μ : α → Meaning, (∀ a, Can a (μ a)) → Total (Parts.under R μ) W.there S) (hF : ∀ i, P (name i) = true)
    (hN : ∀ i j, name i = name j → i = j) (hP : ∀ M n r, P n = true → ¬ S M n r) (hr : r.flat none 0 = .ok (ops, k))
    (h : ∀ μ : α → Meaning, (∀ a, Can a (μ a)) → ∃ q, Control.Op.All (Parts.under R μ) name P b ops (ws μ) q)
    (hb : b.flags = []) (hv : ∀ n, b.vars n = none) (ht : b.tables.Hold W.there S []) (n : Nat) :
    (∀ t, p.Run W n { funs := F } (.on t) → ∃ μ : α → Meaning, (∀ a, Can a (μ a)) ∧ ((∃ u u', L t u ∧ u.More P W.there S u' ∧ Original.Ev W.there S [] (ws μ) (u', none)) ∨
        ∃ u' e, Original.Ev W.there S [] (ws μ) (u', some e))) ∧
      ∀ t, p.Run W n { funs := F } (.failed t) → ∃ μ : α → Meaning, (∀ a, Can a (μ a)) ∧ ∃ u' e, Original.Ev W.there S [] (ws μ) (u', some e) := by
  have go : ∀ μ : α → Meaning, (∀ a, Can a (μ a)) → (∀ t, r.Ends (reads (Parts.under R μ) W.there S) [] (.on t) → ∃ t', Original.Ev W.there S [] (ws μ) (t', none) ∧ t.More P W.there S t') ∧
      ∀ t, r.Ends (reads (Parts.under R μ) W.there S) [] (.fail t) → ∃ t' e, Original.Ev W.there S [] (ws μ) (t', some e) := by
    intro μ hμ
    have hR := hR μ hμ
    have hD : (Parts.under R μ).Does W.there S (reads (Parts.under R μ) W.there S) :=
      ⟨fun a s t _ h1 => h1, fun a s t ha h1 => h1.2.resolve_right fun h2 => h2 (hR.1 a ha s), fun c s b hc h1 => h1.resolve_right fun h2 => h2.2 (hR.2 c hc s)⟩
    obtain ⟨q, h⟩ := h μ hμ
    exact written_permits hP hD hF hN hr h hb (fun _ _ => rfl) (.empty hv) ht
  obtain ⟨h3, h4⟩ := straight_choice hs hd (n := n) h0
  refine ⟨fun t hk => ?_, fun t hk => ?_⟩
  · obtain ⟨μ, hμ, h5⟩ := h3 t hk
    refine ⟨μ, hμ, ?_⟩
    rcases h5 with ⟨u, h5, h6⟩ | ⟨u, h5⟩
    · obtain ⟨u', h7, h8⟩ := (go μ hμ).1 u h5
      exact .inl ⟨u, u', h6, h8, h7⟩
    · exact .inr ((go μ hμ).2 u h5)
  · obtain ⟨μ, hμ, u, h5⟩ := h4 t hk
    exact ⟨μ, hμ, (go μ hμ).2 u h5⟩

end Flowtract.GoogleSql.Tree.Reference
