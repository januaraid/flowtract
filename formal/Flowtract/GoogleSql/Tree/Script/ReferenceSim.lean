import Flowtract.GoogleSql.Tree.Script.ReferenceRun
import Flowtract.GoogleSql.Tree.Script.Followed

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceSim — what a written script does, the statements read for it do

`Sim L L' X p f`: whatever the written script `p` (`Code.Run`) can do, the read script `f` (`Control.Flow.Ends`) can do, or `f` can fail. "Or can fail" is enough for a
verification, which is established only with the proof that nothing fails, and it is needed: a variable of Flowtract holds no array with a NULL element, one of BigQuery may.

* `Sim.skip`, `.seq`, `.raise`, `.ifs`, `.block`, `.guarded` — the relation is put together from its parts. The leaves are open, so the forms that are rewritten (CALL, FOR, EXECUTE
  IMMEDIATE, INTO, loops) enter in the same way, each with a proof of its own `Sim`.
* `Like` — how the memory of a written script and the state of the read statements belong together.
* `sim_tables`, `sim_set`, `sim_declare`, `test_like` — the leaves: a statement on tables, SET, DECLARE (both with the conversion to the type of the variable), a condition.
* `straight_sim` — a script of these forms that was read in its own shape (`Matched`).
* `does_total`, `does_no_variable` — **the premise of `written_permits` on what the statements do (`Parts.Does`) can be met only where every read statement has an outcome in every
  state**, and that is not so where a condition is a variable: no `Control.World` satisfies it then, and `written_permits` says nothing.
* `sim_permits` — from the written script to the list of statements, where that premise can be met (`Total`).

A run of the written script whose outcome is `unknown` is not spoken of: that it does not occur is to be shown from the statements that were read. `World.Fixed` and the written names of the variables (`Like`) are what is left out of the leaves: the time and the zone of a
statement, and the names that the reader gives to the tables of variables.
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
  ∀ m s, L m s → ∀ b, W.Test m e b → X.test c s b ∨ X.test c s none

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
    rcases key _ ht with ⟨b, h1, h2⟩ | ⟨_, h2⟩
    · rcases hc m s h b h1 with h3 | h3
      · match b, h2 with
        | some true, h2 =>
          exact ((hp n m s h).1 t h2).imp (fun ⟨u, h4, h5⟩ => ⟨u, out _ (.inr (.inl ⟨h3, h4⟩)), h5⟩) fun ⟨u, h4⟩ => ⟨u, out _ (.inr (.inl ⟨h3, h4⟩))⟩
        | some false, h2 =>
          exact ((hq n m s h).1 t h2).imp (fun ⟨u, h4, h5⟩ => ⟨u, out _ (.inr (.inr ⟨h3, h4⟩)), h5⟩) fun ⟨u, h4⟩ => ⟨u, out _ (.inr (.inr ⟨h3, h4⟩))⟩
        | none, h2 => cases h2
      · exact .inr (err h3)
    · cases h2
  · intro t ht
    rcases key _ ht with ⟨b, h1, h2⟩ | ⟨_, h2⟩
    · rcases hc m s h b h1 with h3 | h3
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
  rcases key with ⟨b, _, h2⟩ | ⟨_, h2⟩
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

/-- **The memory of a written script and the state of the read statements.** `P`: the names of the tables of variables; `V`: the variables that are visible, the newest first.

意味: 書かれたスクリプトの途中の状態 `m` と、読んだ文の途中の状態 `s` の対応。テーブルの内容は同じで、見える変数は `V` で、どれも `s` の変数のテーブルに同じ値を持つ。関数は `F` である。`s` には、
終わったブロックの変数が残っていてもよい。開いているトランザクションは無い。 -/
structure Like (W : World) (P : String → Bool) (V : List (String × Ty)) (F : List (String × FunDef)) (m : Memory) (s : State) : Prop where
  tables : m.tables.More P W.there W.before s
  clean : ∀ n, P n = true → m.tables.lookup n = none
  scope : m.vars.map (fun x => (x.name, x.type)) = V
  names : (V.map (·.1)).Nodup
  vars : ∀ x ∈ m.vars, P x.name = true ∧ s.lookup x.name = some (some [[heldAs x.type x.value]])
  funs : m.funs = F
  saved : m.saved = none

/-- 意味: 読んだ文から、見える変数 `V` が同じ型で見え、関数が `F` であること。 -/
def VarTypes.Sees (τ : VarTypes) (V : List (String × Ty)) (F : List (String × FunDef)) : Prop := (∀ x ∈ V, τ x.1 = some x.2) ∧ τ.defs = F

variable {P : String → Bool} {V : List (String × Ty)} {F : List (String × FunDef)} {τ : VarTypes} {m : Memory} {s : State}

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
theorem Like.leave {N : List (String × Ty)} {t : Memory} {u : State} (h : Like W P V F m s) (h' : Like W P (N ++ V) F t u) :
    Like W P V F (t.within m.vars.length) u := by
  have hl : m.vars.length = V.length := by rw [← h.scope, List.length_map]
  have hk : t.vars.length - m.vars.length = N.length := by
    have := congrArg List.length h'.scope
    simp only [List.length_map, List.length_append] at this
    omega
  exact ⟨h'.tables, h'.clean, by simp only [Memory.within, hk, List.map_drop, h'.scope, List.drop_left], h.names,
    fun x hx => h'.vars x (List.mem_of_mem_drop hx), h'.funs, h'.saved⟩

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
theorem Like.reading (h : Like W P V F m s) (hv : VarTypes.Sees τ V F) (M : Meaning) : (M.reading m.values).Wider (M.reading (s.values τ)) := by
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

theorem Like.eval (h : Like W P V F m s) (hv : VarTypes.Sees τ V F) (hP : ∀ M n r, P n = true → ¬ W.before M n r) {M : Meaning} {e : Expr} {r} (he : W.Eval M m e r) :
    Expr.Ev (M.reading (s.values τ)) (.mk (s.tables (W.before M)) []) .empty .empty e r :=
  Expr.Ev.wider (h.reading hv M) he (.mk (fun _ => .mk (s.tables (W.before M)) []) (fun _ _ => h.tables.tables hP M) nofun nofun)

/-- 意味: スクリプトのどの文でも、関数の意味が `M` であること。時刻も既定の時間帯も結果を変えないスクリプトでは、そうである。 -/
def World.Fixed (W : World) (M : Meaning) : Prop := ∀ m N, W.At m N → N = M

variable {R : Parts α} {M : Meaning}

/-- 題名: 書かれた条件と同じ式を読んだ条件は、書かれた条件の値を許す

変数:
* `W` — スクリプトの周り
* `P` — 変数のテーブルの名前であること
* `V` — 見える変数
* `F` — 関数の定義
* `R` — 読んだ部分
* `M` — 関数の意味
* `c` — 読んだ条件 -/
theorem test_like (hW : W.Fixed M) (hP : ∀ M n r, P n = true → ¬ W.before M n r) {c : α} (hm : R.meaning c = M) (hv : VarTypes.Sees (R.vars c) V F) :
    SimTest W (Like W P V F) (reads R W.there W.before) (R.cond c) c := by
  rintro m s h b ⟨N, h1, h2⟩
  cases hW m N h1
  subst hm
  rcases h2 with ⟨v, h3, h4, rfl⟩ | ⟨x, h3, rfl⟩
  · exact .inl (.inl ⟨_, h.eval hv hP h3, by simp [tested, h4]⟩)
  · exact .inl (.inl ⟨_, h.eval hv hP h3, rfl⟩)

theorem steps_one {N : Meaning} {c : Command} {st : State} {r : Except Err State} (h : W.Steps N m [c] st r) :
    Step.Ev (N.reading m.values) W.there (W.before N) st c r := by
  rcases h with ⟨t, h1, rfl⟩ | ⟨e, h1, rfl⟩ <;> exact h1

/-- 題名: テーブルについての文は、読んだ文が書かれた文と同じなら、書かれた文のすることを許す

変数:
* `W` — スクリプトの周り
* `P` — 変数のテーブルの名前であること
* `V` — 見える変数
* `F` — 関数の定義
* `R` — 読んだ部分
* `M` — 関数の意味
* `a` — 読んだ文の場所
* `c` — 文 -/
theorem sim_tables (hW : W.Fixed M) (hP : ∀ M n r, P n = true → ¬ W.before M n r) {a : α} (hm : R.meaning a = M) (hv : VarTypes.Sees (R.vars a) V F) {c : Command}
    (hs : R.stmt a = .other c) (hw : ∀ n ∈ c.writes ++ c.dropped, P n = false) :
    Sim W (Like W P V F) (Like W P V F) (reads R W.there W.before) (.tables [c]) (.stmt a .done) := by
  intro n m s h
  have key : ∀ o, (Code.tables [c]).Run W n m o → answered (fun r => ∃ N, W.At m N ∧ W.Steps N m [c] m.tables r) (fun r o => o = wrote m r) o := by
    cases n <;> exact fun _ h => h
  subst hm
  have h0 := step_wider (h.reading hv (R.meaning a)) h.tables hP (R.meaning a) hw
  constructor
  · intro t ht
    rcases key _ ht with ⟨r, ⟨N, h1, h2⟩, h3⟩ | ⟨_, h3⟩
    · cases hW m N h1
      cases r with
      | error e => cases h3
      | ok u =>
        cases h3
        obtain ⟨l, rfl, h4, h5⟩ := h0.1 u (steps_one h2)
        have hl : ∀ n, P n = true → l.lookup n = none := fun n hn => Classical.byContradiction fun hc => by
          rw [hw n (h5 n hc)] at hn; cases hn
        refine .inl ⟨l ++ s, ends_one.2 (show Original.Step _ _ _ _ _ _ _ by rw [hs]; exact .other h4), ⟨h.tables.app l, fun n hn => ?_, h.scope, h.names, fun x hx => ?_, h.funs, h.saved⟩⟩
        · show (l ++ m.tables).lookup n = none
          rw [lookup_app, hl n hn]; exact h.clean n hn
        · obtain ⟨h6, h8⟩ := h.vars x hx
          exact ⟨h6, by rw [lookup_app, hl _ h6]; exact h8⟩
    · cases h3
  · intro t ht
    rcases key _ ht with ⟨r, ⟨N, h1, h2⟩, h3⟩ | ⟨_, h3⟩
    · cases hW m N h1
      cases r with
      | ok u => cases h3
      | error e => exact ⟨s, ends_one.2 ⟨rfl, .inl ⟨e, by rw [hs]; exact .other (h0.2 e (steps_one h2))⟩⟩⟩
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

/-- 意味: 型 `t` の変数に入れる値を計算する、読んだ式。型が違えば、CAST する。 -/
def taken (t : Ty) (e : Expr) : Expr := if e.type = t then e else .cast t e false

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
theorem taken_ok (h : Like W P V F m s) (hv : VarTypes.Sees τ V F) (hP : ∀ M n r, P n = true → ¬ W.before M n r) {N : Meaning} {t : Ty} {e : Expr} {r : Except Err Value}
    (hg : W.Given N m t e r) : Expr.Ev (N.reading (s.values τ)) (.mk (s.tables (W.before N)) []) .empty .empty (taken t e) r ∨
      ∃ v u, r = .error .nullElement ∧ Expr.Ev (N.reading (s.values τ)) (.mk (s.tables (W.before N)) []) .empty .empty (taken t e) (.ok v) ∧
        (heldIn t).sql? = some u ∧ Core.Row.write [heldAs t v] [u] = none := by
  rcases hg with ⟨v, h1, ⟨h2, rfl⟩ | ⟨h2, h3⟩ | ⟨h2, h3, rfl⟩⟩ | ⟨x, h1, rfl⟩
  · exact .inl (by rw [taken, ite_eq_left h2]; exact h.eval hv hP h1)
  · exact .inl (by rw [taken, ite_eq_right h2]; exact .cast (h.eval hv hP h1) h3)
  · obtain ⟨u, h4, h5⟩ := (Option.any_eq_true _ _).1 h3
    exact .inr ⟨v, u, rfl, by rw [taken, ite_eq_left h2]; exact h.eval hv hP h1, h4, by simpa using h5⟩
  · refine .inl ?_
    unfold taken
    split
    · exact h.eval hv hP h1
    · exact .castErr (h.eval hv hP h1)

theorem assign_scope {n : String} {v : Value} : ∀ l : List Var, (assign n v l).map (fun x => (x.name, x.type)) = l.map fun x => (x.name, x.type)
  | [] => rfl
  | x :: l => by
    unfold assign
    split
    · rfl
    · simp [assign_scope l]

theorem assign_mem {n : String} {v : Value} : ∀ {l : List Var}, ((l.map fun x => (x.name, x.type)).map (·.1)).Nodup → ∀ y ∈ assign n v l,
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
        have : y.name ≠ n := fun e' => hd.1 (by rw [e, ← e']; exact List.mem_map_of_mem (f := (·.1)) (List.mem_map_of_mem (f := fun x : Var => (x.name, x.type)) h))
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
theorem one_type {n : String} {t u : Ty} : ∀ {l : List (String × Ty)}, (l.map (·.1)).Nodup → (n, t) ∈ l → (n, u) ∈ l → t = u
  | [], _, h, _ => by cases h
  | b :: l, hd, h1, h2 => by
    simp only [List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.1 h1 with h1 | h1 <;> rcases List.mem_cons.1 h2 with h2 | h2
    · rw [← h2] at h1; exact (Prod.mk.inj h1).2
    · rw [← h1] at hd; exact absurd (List.mem_map_of_mem (f := (·.1)) h2) hd.1
    · rw [← h2] at hd; exact absurd (List.mem_map_of_mem (f := (·.1)) h1) hd.1
    · exact one_type hd.2 h1 h2

/-- **What an assignment asks of the read statement**, for SET and for DECLARE. `G`: how the written script goes on with a value. -/
theorem sim_giving (hP : ∀ M n r, P n = true → ¬ W.before M n r) {a : α} (hv : VarTypes.Sees (R.vars a) V F) {n : String} {c : Col} {e : Expr} {g : Head}
    (hs : R.stmt a = giving n c (taken c.type e) g) (hq : c.type.sql?.isSome = true) (hy : Steady c.type) (h : Like W P V F m s) :
    (∀ v, W.Given (R.meaning a) m c.type e (.ok v) → (Flow.stmt a .done).Ends (reads R W.there W.before) s (.on ((n, some [[heldAs c.type v]]) :: s)) ∨
      ∃ u, (Flow.stmt a .done).Ends (reads R W.there W.before) s (.fail u)) ∧
    ∀ x, W.Given (R.meaning a) m c.type e (.error x) → ∃ u, (Flow.stmt a .done).Ends (reads R W.there W.before) s (.fail u) := by
  obtain ⟨u, hu, act, bad⟩ := giving_ok (W := W) (τ := R.vars a) (s := s) (T := W.before (R.meaning a)) (N := R.meaning a) (n := n) (e := taken c.type e) (g := g) hq hy
  have fail : ∀ {x}, Original.Step (R.meaning a) (R.vars a) W.there (W.before (R.meaning a)) s (giving n c (taken c.type e) g) (.error x) →
      ∃ u, (Flow.stmt a .done).Ends (reads R W.there W.before) s (.fail u) := fun h => ⟨s, ends_one.2 ⟨rfl, .inl ⟨_, by rw [hs]; exact h⟩⟩⟩
  constructor
  · intro v h1
    rcases taken_ok h hv hP h1 with h2 | ⟨_, _, h2, _⟩
    · have h3 := act v h2
      split at h3
      · exact .inr (fail h3)
      · exact .inl (ends_one.2 (show Original.Step _ _ _ _ _ _ _ by rw [hs]; exact h3))
    · cases h2
  · intro x h1
    rcases taken_ok h hv hP h1 with h2 | ⟨v, u', _, h2, h3, h4⟩
    · exact fail (bad x h2)
    · cases hu.symm.trans h3
      have h5 := act v h2
      rw [ite_eq_left h4] at h5
      exact fail h5

/-- **SET.** The value is converted by a CAST where its type is another one.

題名: SET は、読んだ文が、同じ式の値を、型が違えば CAST して、変数に入れるなら、書かれた文のすることを許すか、失敗しうる

変数:
* `W` — スクリプトの周り
* `P` — 変数のテーブルの名前であること
* `V` — 見える変数
* `F` — 関数の定義
* `R` — 読んだ部分
* `M` — 関数の意味
* `a` — 読んだ文の場所
* `n` — 変数の名前
* `c` — 読んだ文の列。型は変数の型
* `e` — 式
* `g` — 1 行だけの走査の、列 -/
theorem sim_set (hW : W.Fixed M) (hP : ∀ M n r, P n = true → ¬ W.before M n r) {a : α} (hm : R.meaning a = M) (hv : VarTypes.Sees (R.vars a) V F) {n : String} {c : Col} {e : Expr}
    {g : Head} (hs : R.stmt a = giving n c (taken c.type e) g) (hn : (n, c.type) ∈ V) (hq : c.type.sql?.isSome = true) (hy : Steady c.type) :
    Sim W (Like W P V F) (Like W P V F) (reads R W.there W.before) (.set n e) (.stmt a .done) := by
  intro k m s h
  have key : ∀ o, (Code.set n e).Run W k m o → match m.var? n with
      | none => o = .failed m
      | some x => answered (fun r => ∃ M, W.At m M ∧ W.Given M m x.type e r) (fun r => Assigned m [n] (r.map fun v => [v])) o := by cases k <;> exact fun _ h => h
  -- the variable is visible, with the type of the column
  obtain ⟨y, hy1, hy2⟩ : ∃ y ∈ m.vars, (y.name, y.type) = (n, c.type) := by rw [← h.scope] at hn; exact List.mem_map.1 hn
  cases hx : m.var? n with
  | none => exact absurd (List.find?_eq_none.1 hx y hy1) (by simp [(Prod.mk.inj hy2).1])
  | some x =>
  obtain ⟨hx1, hx2⟩ := var_name hx
  have hxt : x.type = c.type := one_type h.names (by rw [← h.scope, ← hx2]; exact List.mem_map_of_mem hx1) hn
  have hPn : P n = true := by rw [← hx2]; exact (h.vars x hx1).1
  simp only [hx, hxt] at key
  subst hm
  obtain ⟨act, bad⟩ := sim_giving hP hv hs hq hy h
  constructor
  · intro t ht
    rcases key _ ht with ⟨r, ⟨N, h1, h2⟩, h3⟩ | ⟨_, h3⟩
    · cases hW m N h1
      cases r with
      | error x => obtain ⟨_, _, h3⟩ := h3; cases h3
      | ok v =>
        cases h3
        refine (act v h2).imp_left fun h5 => ⟨_, h5, More.over h.tables hPn (h.clean n hPn), h.clean, (assign_scope m.vars).trans h.scope, h.names, fun z hz => ?_, h.funs, h.saved⟩
        obtain ⟨z', h6, h7, h8, h9⟩ := assign_mem (by rw [h.scope]; exact h.names) z hz
        have h10 := h.vars z' h6
        refine ⟨by rw [h7]; exact h10.1, ?_⟩
        by_cases hk : z'.name = n
        · have : z'.type = c.type := one_type h.names (by rw [← h.scope, ← hk]; exact List.mem_map_of_mem h6) hn
          rw [h7, h8, h9, ite_eq_left hk, hk, this, List.lookup_cons_self]
        · rw [h7, h8, h9, ite_eq_right hk, List.lookup_cons, beq_eq_false_iff_ne.2 hk]; exact h10.2
    · cases h3
  · intro t ht
    rcases key _ ht with ⟨r, ⟨N, h1, h2⟩, h3⟩ | ⟨_, h3⟩
    · cases hW m N h1
      cases r with
      | ok v => cases h3
      | error x => exact bad x h2
    · cases h3

/-- 意味: DECLARE の値の式。DEFAULT が無ければ、NULL。 -/
def startValue (t : Ty) (value : Option Expr) : Expr := value.getD (.lit t .null false 0)

/-- **DECLARE of one variable**, with a DEFAULT or without one.

題名: 変数 1 つの DECLARE は、読んだ文が、DEFAULT の値か NULL を変数に入れるなら、書かれた文のすることを許すか、失敗しうる。後では、その変数も見える

変数:
* `W` — スクリプトの周り
* `P` — 変数のテーブルの名前であること
* `V` — 前から見える変数
* `F` — 関数の定義
* `R` — 読んだ部分
* `M` — 関数の意味
* `a` — 読んだ文の場所
* `n` — 変数の名前
* `c` — 読んだ文の列。型は変数の型
* `type` — 書かれた型
* `value` — DEFAULT の式
* `g` — 1 行だけの走査の、列 -/
theorem sim_declare (hW : W.Fixed M) (hP : ∀ M n r, P n = true → ¬ W.before M n r) {a : α} (hm : R.meaning a = M) (hv : VarTypes.Sees (R.vars a) V F) {n : String} {c : Col}
    {type : Option Ty} {value : Option Expr} {g : Head} (hs : R.stmt a = giving n c (taken c.type (startValue c.type value)) g)
    (hc : type.or (value.map (·.type)) = some c.type) (hn : n ∉ V.map (·.1)) (hPn : P n = true) (hq : c.type.sql?.isSome = true) (hy : Steady c.type) :
    Sim W (Like W P V F) (Like W P ((n, c.type) :: V) F) (reads R W.there W.before) (.declare [n] type value) (.stmt a .done) := by
  intro k m s h
  have hx : m.var? n = none := List.find?_eq_none.2 fun y hy1 => by
    have : y.name ∈ V.map (·.1) := by rw [← h.scope]; exact List.mem_map_of_mem (f := (·.1)) (List.mem_map_of_mem (f := fun x : Var => (x.name, x.type)) hy1)
    simpa using fun e : y.name = n => hn (e ▸ this)
  have key : ∀ o, (Code.declare [n] type value).Run W k m o → answered (W.Declared m [n] type value) (fun r o => match r with
        | .ok vs => o = .on (m.declare c.type ([n].zip vs))
        | .error _ => o = .failed m) o := by
    have e : ∀ below o, (Code.declare [n] type value).Step W below m o → answered (W.Declared m [n] type value) (fun r o => match r with
        | .ok vs => o = .on (m.declare c.type ([n].zip vs))
        | .error _ => o = .failed m) o := fun _ o ho => by
      simp only [Code.Step, List.any_cons, List.any_nil, hx, hc, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ite_false, Option.getD_some] at ho
      exact ho.imp_left fun ⟨r, h1, h2⟩ => ⟨r, h1, by cases r <;> exact h2⟩
    cases k <;> exact e _
  subst hm
  obtain ⟨act, bad⟩ := sim_giving hP hv hs hq hy h
  -- what is declared is a value of the read expression
  have given : ∀ r, W.Declared m [n] type value r → (∃ v, r = .ok [v] ∧ (W.Given (R.meaning a) m c.type (startValue c.type value) (.ok v))) ∨
      ∃ x, r = .error x ∧ W.Given (R.meaning a) m c.type (startValue c.type value) (.error x) := by
    intro r hr
    cases value with
    | none =>
      cases hr
      exact .inl ⟨none, rfl, .inl ⟨none, .lit rfl, .inl ⟨rfl, rfl⟩⟩⟩
    | some e =>
      have ht : type.getD e.type = c.type := by cases type <;> simpa using hc
      obtain ⟨N, h1, h2⟩ := hr
      cases hW m N h1
      rw [ht] at h2
      rcases h2 with ⟨vs, h3, rfl⟩ | ⟨_, _, x, h3, rfl⟩
      · match vs, h3 with
        | [v], h3 => exact .inl ⟨v, rfl, h3.1⟩
      · exact .inr ⟨x, rfl, h3⟩
  constructor
  · intro t ht
    rcases key _ ht with ⟨r, h1, h2⟩ | ⟨_, h2⟩
    · rcases given r h1 with ⟨v, rfl, h3⟩ | ⟨x, rfl, _⟩
      · cases h2
        refine (act v h3).imp_left fun h5 => ⟨_, h5, More.over h.tables hPn (h.clean n hPn), h.clean, ?_, List.nodup_cons.2 ⟨hn, h.names⟩, fun z hz => ?_, h.funs, h.saved⟩
        · show (n, c.type) :: m.vars.map (fun x => (x.name, x.type)) = _
          rw [h.scope]
        · rcases List.mem_cons.1 (show z ∈ (⟨n, c.type, v⟩ : Var) :: m.vars from hz) with rfl | hz
          · exact ⟨hPn, List.lookup_cons_self⟩
          · obtain ⟨h6, h7⟩ := h.vars z hz
            have hk : z.name ≠ n := fun e => hn (by
              rw [← e, ← h.scope]; exact List.mem_map_of_mem (f := (·.1)) (List.mem_map_of_mem (f := fun x : Var => (x.name, x.type)) hz))
            exact ⟨h6, by rw [List.lookup_cons, beq_eq_false_iff_ne.2 hk]; exact h7⟩
      · cases h2
    · cases h2
  · intro t ht
    rcases key _ ht with ⟨r, h1, h2⟩ | ⟨_, h2⟩
    · rcases given r h1 with ⟨v, rfl, _⟩ | ⟨x, rfl, h3⟩
      · cases h2
      · exact bad x h3
    · cases h2

/-! ## Straight scripts -/

/-- **A straight script and what was read for it.** `V`: the variables that are visible before it and behind it.

意味: 文、DECLARE、SET、IF、RAISE、ブロック、普通には終わらないハンドラーからなるスクリプトの、書かれたものと、読んだものが、形も、文も式も同じであること。`V` は、前に見える変数と、後に見える変数。
読んだものは、分岐に付ける変数を入れる前のもので、式は、変数を、書かれた名前で読む。 -/
inductive Matched (W : World) (P : String → Bool) (F : List (String × FunDef)) (R : Parts α) (M : Meaning) : List (String × Ty) → Code → Flow α → List (String × Ty) → Prop
  | skip {V : List (String × Ty)} : Matched W P F R M V .skip .done V
  | seq {V : List (String × Ty)} {V1 : List (String × Ty)} {V2 : List (String × Ty)} {p : Code} {q : Code} {f : Flow α} {g : Flow α} : Matched W P F R M V p f V1 → Matched W P F R M V1 q g V2 → Matched W P F R M V (.seq p q) (f.append g) V2
  | raise {V : List (String × Ty)} {V' : List (String × Ty)} {x : Option Expr} {a : α} : Matched W P F R M V (.raise x) (.raise a .done) V'
  | ifs {V : List (String × Ty)} {V' : List (String × Ty)} {p : Code} {q : Code} {f : Flow α} {g : Flow α} {c : α} {a : α} {b : α} : R.meaning c = M → VarTypes.Sees (R.vars c) V F → Matched W P F R M V p f V' → Matched W P F R M V q g V' →
      Matched W P F R M V (.ifs (R.cond c) p q) (.ifs c a b f g .done) V'
  | block {V : List (String × Ty)} {N : List (String × Ty)} {p : Code} {f : Flow α} : Matched W P F R M V p f (N ++ V) → Matched W P F R M V (.block p) f V
  | guarded {V : List (String × Ty)} {N : List (String × Ty)} {p : Code} {h : Code} {f : Flow α} {g : Flow α} {a : α} : Matched W P F R M V p f (N ++ V) → h.Fails W → g.fails = true → Matched W P F R M V (.guarded p h) (.guarded f a g .done) V
  | tables {V : List (String × Ty)} {a : α} {c : Command} : R.meaning a = M → VarTypes.Sees (R.vars a) V F → R.stmt a = .other c → (∀ n ∈ c.writes ++ c.dropped, P n = false) →
      Matched W P F R M V (.tables [c]) (.stmt a .done) V
  | set {V : List (String × Ty)} {a : α} {n : String} {e : Expr} {c : Col} {g : Head} : R.meaning a = M → VarTypes.Sees (R.vars a) V F → R.stmt a = giving n c (taken c.type e) g → (n, c.type) ∈ V → c.type.sql?.isSome = true →
      Ty.steady c.type = true → Matched W P F R M V (.set n e) (.stmt a .done) V
  | declare {V : List (String × Ty)} {a : α} {n : String} {type : Option Ty} {value : Option Expr} {c : Col} {g : Head} : R.meaning a = M → VarTypes.Sees (R.vars a) V F → R.stmt a = giving n c (taken c.type (startValue c.type value)) g →
      type.or (value.map (·.type)) = some c.type → n ∉ V.map (·.1) → P n = true → c.type.sql?.isSome = true → Ty.steady c.type = true →
      Matched W P F R M V (.declare [n] type value) (.stmt a .done) ((n, c.type) :: V)

/-- **Everything a straight script can do, the statements read for it can do, or they can fail.**

題名: 文、DECLARE、SET、IF、RAISE、ブロックからなるスクリプトを、そのままの形で読んだなら、書かれたスクリプトが普通に終わるとき、読んだものも、同じテーブルと変数の値で普通に終わりうるか、失敗しうる。書かれた
スクリプトが失敗するとき、読んだものも失敗しうる

変数:
* `W` — スクリプトの周り
* `P` — 変数のテーブルの名前であること
* `F` — 関数の定義
* `R` — 読んだ部分
* `M` — 関数の意味
* `V` — 前に見える変数
* `V'` — 後に見える変数
* `p` — 書かれたスクリプト
* `f` — 読んだスクリプト -/
theorem straight_sim (hW : W.Fixed M) (hP : ∀ M n r, P n = true → ¬ W.before M n r) {V V' : List (String × Ty)} {p : Code} {f : Flow α} (h : Matched W P F R M V p f V') :
    Sim W (Like W P V F) (Like W P V' F) (reads R W.there W.before) p f := by
  induction h with
  | skip => exact .skip
  | seq _ _ h1 h2 => exact h1.seq h2
  | raise => exact .raise
  | ifs hm hv _ _ h1 h2 => exact .ifs (test_like hW hP hm hv) h1 h2
  | block _ h1 => exact .block (fun _ _ _ _ => .leave) h1
  | guarded _ hh hg h1 => exact .guarded (fun _ _ _ _ => .leave) h1 hh hg
  | tables hm hv hs hw => exact sim_tables hW hP hm hv hs hw
  | set hm hv hs hn hq hy => exact sim_set hW hP hm hv hs hn hq (steady_ok hy)
  | declare hm hv hs hc hn hp hq hy => exact sim_declare hW hP hm hv hs hc hn hp hq (steady_ok hy)

theorem Like.start : Like W P [] F { funs := F } [] :=
  ⟨fun _ => .inl rfl, fun _ _ => rfl, rfl, .nil, nofun, rfl, rfl⟩

/-! ## The list without branches -/

variable {E : String → Option Bool} {S : Meaning → Tables}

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

/-- **No behaviour meets that premise where a condition is a variable**: in a state in which the variable has no value, reading it has no outcome.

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

/-- **From the script as it is written to the list of statements**, where the premise of `written_permits` can be met (`does_total`).

題名: 読んだ文と条件のどれにも、どの状態でも結果があるなら、書かれたスクリプトが普通に終わるとき、分岐のために書いた文の並びも、同じテーブルで成功するか、失敗しうる。書かれたスクリプトが失敗するとき、並びも失敗しうる

変数:
* `W` — スクリプトの周り
* `P` — 変数のテーブルの名前であること
* `R` — 読んだ部分
* `name` — 条件の変数の名前
* `p` — 書かれたスクリプト
* `r` — 読んだスクリプト
* `ops` — 分岐の無い並び
* `k` — 次に使える番号
* `ws` — 並びの要素ごとに書いた文の、読んだもの
* `b` — 始まりに分かっていること
* `q` — 終わりに分かっていること
* `L` — 終わりの状態の対応
* `F` — 関数の定義
* `n` — 追う深さ -/
theorem sim_permits {name : Nat → String} {p : Code} {r : Flow α} {ops : List (Control.Op α)} {k : Nat} {ws : List (Meaning × VarTypes × Original)} {b q : Place}
    {L : Memory → State → Prop} (hs : Sim W (Like W P [] F) L (reads R W.there W.before) p r) (hR : Total R W.there W.before) (hF : ∀ i, P (name i) = true)
    (hN : ∀ i j, name i = name j → i = j) (hP : ∀ M n r, P n = true → ¬ W.before M n r) (hr : r.flat none 0 = .ok (ops, k)) (h : Control.Op.All R name P b ops ws q)
    (hb : b.flags = []) (hv : ∀ n, b.vars n = none) (ht : b.tables.Hold W.there W.before []) (n : Nat) :
    (∀ t, p.Run W n { funs := F } (.on t) → (∃ u u', L t u ∧ u.More P W.there W.before u' ∧ Original.Ev W.there W.before [] ws (u', none)) ∨
        ∃ u' e, Original.Ev W.there W.before [] ws (u', some e)) ∧
      ∀ t, p.Run W n { funs := F } (.failed t) → ∃ u' e, Original.Ev W.there W.before [] ws (u', some e) := by
  have hD : R.Does W.there W.before (reads R W.there W.before) :=
    ⟨fun a s t _ h1 => h1, fun a s t ha h1 => h1.2.resolve_right fun h2 => h2 (hR.1 a ha s), fun c s b hc h1 => h1.resolve_right fun h2 => h2.2 (hR.2 c hc s)⟩
  obtain ⟨h1, h2⟩ := written_permits hP hD hF hN hr h hb (fun _ _ => rfl) (.empty hv) ht
  obtain ⟨h3, h4⟩ := hs n _ [] .start
  refine ⟨fun t hk => ?_, fun t hk => ?_⟩
  · rcases h3 t hk with ⟨u, h5, h6⟩ | ⟨u, h5⟩
    · obtain ⟨u', h7, h8⟩ := h1 u h5
      exact .inl ⟨u, u', h6, h8, h7⟩
    · exact .inr (h2 u h5)
  · obtain ⟨u, h5⟩ := h4 t hk
    exact h2 u h5

end Flowtract.GoogleSql.Tree.Reference
