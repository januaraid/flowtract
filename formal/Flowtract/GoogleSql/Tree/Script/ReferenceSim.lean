import Flowtract.GoogleSql.Tree.Script.ReferenceDepth
import Flowtract.GoogleSql.Tree.Script.ReferenceTables
import Flowtract.GoogleSql.Tree.Script.Followed

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceSim — what a written script does, the statements read for it do

`Sim L L' X p f`: whatever the written script `p` (`Code.Run`) can do, the read script `f` (`Walk.Ends`: `Control.Flow.Ends`
with a time that goes on) can do, or `f` can fail. "Or can fail" is enough for a
verification, which is established only with the proof that nothing fails, and it is needed: a variable of Flowtract holds no array with a NULL element, one of BigQuery may.

* `Sim.skip`, `.seq`, `.raise`, `.ifs`, `.block`, `.guarded` — the relation is put together from its parts. The leaves are open, so the forms that are rewritten (CALL, FOR, EXECUTE
  IMMEDIATE, INTO, loops) enter in the same way, each with a proof of its own `Sim`.
* `Like` — how the memory of a written script and the state of the read statements belong together.
* `test_like` — the leaf for a condition. SET and DECLARE are in `Script.ReferenceAssign`, the statements on tables in `Script.ReferenceMany`.
* `Takes` — what the expression of a read assignment has to do: the coercion to the type of the variable and its length, precision and scale are in it. `takes_taken` shows it for a type that is the same or of which
  the documentation says that it is coerced, and only where what the variable may hold then is what the read variable may hold (`Settled`: a NULL array or an empty one for a NULL array, `Rests`).
* `readsAny` — **the time.** The read statement of a place starts at a time not before the last one and runs under any meaning the place may have at that time (`Can`). So a
  statement that asks for the current time is covered, with the meanings of all times as those its place may have (`timely_all`). For one that does not, one meaning is enough (`World.Timeless.timely`; `Script.ReferenceTime`
  derives that from the functions it calls).

The whole script is put together in `Script.ReferenceStraight`.

**What is assumed.** No view that the script
reads depends on a table that it writes (`World.Still`, and `Code.Uses` for the names): BigQuery evaluates a view when it is read, so of a script that writes a table and then reads an older view of it nothing is
said here. Views and tables the script does not read are not spoken of; they may change or depend on the time. No default time zone is set (`Like.zone`).
The tables of variables have the written names (`Like`), not those the reader gives them.

A run of the written script whose outcome is `unknown` is not spoken of: that it does not occur has to be shown apart, for every choice (`Reference`, "What has no meaning here").
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)
open Control (Flow Out)

variable {W : World} {α σ : Type}

/-! ## Read statements that take their time -/

/-- `Control.World` with one difference: a condition, too, leaves a state behind. It is needed for the time: a branch does not start before its condition.

意味: 読んだ文と条件のすること。`test` は、条件の値と、条件を計算した後の状態。 -/
structure Walk (α σ : Type) where
  step : α → σ → Out σ → Prop
  test : α → σ → Option Bool → σ → Prop

/-- 意味: 条件 `c` が TRUE なら `Y` の結果、FALSE か NULL なら `N` の結果、エラーなら失敗。どれも、条件を計算した後の状態から。 -/
def Walk.choice (X : Walk α σ) (c : α) (Y N : σ → Out σ → Prop) (s : σ) (o : Out σ) : Prop :=
  (∃ t, X.test c s none t ∧ o = .fail t) ∨ (∃ t, X.test c s (some true) t ∧ Y t o) ∨ (∃ t, X.test c s (some false) t ∧ N t o)

/-- 意味: 読んだスクリプトを状態 `s` から実行した結果が、`o` でありうること。`Control.Flow.Ends` と同じ形である。 -/
def Walk.Ends (X : Walk α σ) : Flow α → σ → Out σ → Prop
  | .done, s => fun o => o = .on s
  | .stmt a r, s => Control.andThen (X.step a s) (X.Ends r)
  | .raise _ _, s => fun o => o = .fail s
  | .ifs c _ _ yes no r, s => Control.andThen (X.choice c (X.Ends yes) (X.Ends no) s) (X.Ends r)
  | .guarded b _ h r, s => Control.andThen (Control.caught (X.Ends b s) (X.Ends h)) (X.Ends r)

theorem andThen_assoc {A : Out σ → Prop} {B C : σ → Out σ → Prop} {o : Out σ} :
    Control.andThen A (fun t => Control.andThen (B t) C) o ↔ Control.andThen (Control.andThen A B) C o := by
  constructor
  · rintro (⟨t, rfl, h⟩ | ⟨t, h, ⟨u, rfl, h1⟩ | ⟨u, h1, h2⟩⟩)
    · exact .inl ⟨t, rfl, .inl ⟨t, rfl, h⟩⟩
    · exact .inl ⟨u, rfl, .inr ⟨t, h, h1⟩⟩
    · exact .inr ⟨u, .inr ⟨t, h, h1⟩, h2⟩
  · rintro (⟨t, rfl, ⟨_, e, h⟩ | ⟨u, h, h1⟩⟩ | ⟨t, ⟨_, e, _⟩ | ⟨u, h, h1⟩, h2⟩)
    · cases e; exact .inl ⟨_, rfl, h⟩
    · exact .inr ⟨u, h, .inl ⟨t, rfl, h1⟩⟩
    · cases e
    · exact .inr ⟨u, h, .inr ⟨t, h1, h2⟩⟩

theorem Walk.ends_append {X : Walk α σ} {g : Flow α} : ∀ {f : Flow α} {s : σ} {o : Out σ}, X.Ends (f.append g) s o ↔ Control.andThen (X.Ends f s) (X.Ends g) o
  | .done, s, o => by
    constructor
    · exact fun h => .inr ⟨s, rfl, h⟩
    · rintro (⟨_, _, e⟩ | ⟨t, e, h⟩) <;> cases e
      exact h
  | .raise _ _, s, o => by
    constructor
    · exact fun h => .inl ⟨s, h, rfl⟩
    · rintro (⟨_, rfl, e⟩ | ⟨t, e, _⟩) <;> cases e
      rfl
  | .stmt _ r, s, o | .ifs _ _ _ _ _ r, s, o | .guarded _ _ _ r, s, o => by
    have e : X.Ends (r.append g) = fun t => Control.andThen (X.Ends r t) (X.Ends g) := funext fun t => funext fun o => propext Walk.ends_append
    simp only [Flow.append, Walk.Ends, e]
    exact andThen_assoc

theorem Walk.fails_never_on (X : Walk α σ) : ∀ (p : Flow α), p.fails = true → ∀ s t, ¬ X.Ends p s (.on t)
  | .done, h, _, _ => by cases h
  | .stmt _ r, h, _, _ => by
    rintro (⟨_, e, _⟩ | ⟨_, _, h2⟩)
    · cases e
    · exact X.fails_never_on r h _ _ h2
  | .raise _ _, _, _, _ => nofun
  | .ifs _ _ _ yes no r, h, _, _ => by
    simp only [Flow.fails, Bool.or_eq_true, Bool.and_eq_true] at h
    rintro (⟨_, e, _⟩ | ⟨_, h1, h2⟩)
    · cases e
    · rcases h with ⟨hy, hn⟩ | hr
      · rcases h1 with ⟨_, _, e⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩
        · cases e
        · exact X.fails_never_on yes hy _ _ h1
        · exact X.fails_never_on no hn _ _ h1
      · exact X.fails_never_on r hr _ _ h2
  | .guarded b _ hd r, h, _, _ => by
    simp only [Flow.fails, Bool.or_eq_true, Bool.and_eq_true] at h
    rintro (⟨_, e, _⟩ | ⟨_, h1, h2⟩)
    · cases e
    · rcases h with ⟨hb, hh⟩ | hr
      · rcases h1 with ⟨_, h1, _⟩ | ⟨_, _, h1⟩
        · exact X.fails_never_on b hb _ _ h1
        · exact X.fails_never_on hd hh _ _ h1
      · exact X.fails_never_on r hr _ _ h2

variable {L L' L'' : Memory → σ → Prop} {X : Walk α σ}

/-! ## The relation and its composition -/

/-- 意味: 失敗のほか、BREAK、CONTINUE、RETURN で終わったこと。まだ終わっていないものも、`z` のときは、数える。 -/
def Outcome.halts (z : Prop) : Outcome → Prop
  | .failed _ | .returned _ | .broke _ | .again _ => True
  | .going => z
  | _ => False

theorem halts_map {z : Prop} {f : Memory → Memory} {o : Outcome} : (o.map f).halts z ↔ o.halts z := by cases o <;> rfl

theorem Outcome.halts.mono {z z' : Prop} (hz : z → z') {o : Outcome} (h : o.halts z) : o.halts z' := by cases o <;> first | exact h | exact hz h

/-- 意味: 読んだスクリプトの大きさ。文、条件、ブロックの数。 -/
def _root_.Flowtract.GoogleSql.Tree.Control.Flow.size : Flow α → Nat
  | .done => 0
  | .stmt _ r | .raise _ r => r.size + 1
  | .ifs _ _ _ f g r | .guarded f _ g r => f.size + g.size + r.size + 1

theorem size_append : ∀ f g : Flow α, (f.append g).size = f.size + g.size
  | .done, _ => (Nat.zero_add _).symm
  | .stmt _ r, g | .raise _ r, g | .ifs _ _ _ _ _ r, g | .guarded _ _ _ r, g => by simp only [Flow.append, Flow.size, size_append r g]; omega

/-- **How deep a script has to be followed until it has ended**, if the read script `f` belongs to it. Every round of a loop that was read has a condition in `f`, and the calls that stand in one another are fewer than the limit.

意味: 読んだスクリプト `f` に対応するスクリプトを、状態 `m` から追うときの深さ。ここまで追ってもまだ終わっていなければ、`f` は失敗しうる（`Sim`）。 -/
def deep (f : Flow α) (m : Memory) : Nat := f.size + (depthLimit - m.depth)

/-- **The read script `f` permits what the written script `p` permits**, from states that belong together (`L`), or it permits a failure. A part that ends with BREAK, CONTINUE or RETURN has no counterpart in what was
read, so there a failure is asked for: the forms with these words are covered as a whole (`sim_leaves`, `Last`).

**A run that does not end** is met by a failure too: a script that is still going at the depth `deep f m` permits a failure of `f`. So where what was read cannot fail, the written script ends (`Sim.ends`).

意味: `L` で対応する状態から始めたとき、書かれたスクリプト `p` が普通に終わるなら、読んだスクリプト `f` も、`L'` で対応する状態で普通に終わりうるか、失敗しうること。`p` が失敗するか、
BREAK、CONTINUE、RETURN で終わるなら、`f` は失敗しうること。深さ `deep f m` まで追ってもまだ終わっていないときも、`f` は失敗しうること。 -/
def Sim (W : World) (L L' : Memory → σ → Prop) (X : Walk α σ) (p : Code) (f : Flow α) : Prop := ∀ n m s, L m s →
  (∀ t, p.Run W n m (.on t) → (∃ u, X.Ends f s (.on u) ∧ L' t u) ∨ ∃ u, X.Ends f s (.fail u)) ∧ ∀ o, p.Run W n m o → o.halts (deep f m ≤ n) → ∃ u, X.Ends f s (.fail u)

/-- For a script that always ends the case of a run without an end is no case. -/
theorem Sim.straight {p : Code} {f : Flow α} (hp : p.straight = true) (h : ∀ n m s, L m s →
    (∀ t, p.Run W n m (.on t) → (∃ u, X.Ends f s (.on u) ∧ L' t u) ∨ ∃ u, X.Ends f s (.fail u)) ∧ ∀ o, p.Run W n m o → o.halts False → ∃ u, X.Ends f s (.fail u)) : Sim W L L' X p f := fun n m s hm =>
  ⟨(h n m s hm).1, fun o ho hh => (h n m s hm).2 o ho (by
    cases o with
    | going => cases n <;> exact (step_ended p hp m ho).elim
    | _ => exact hh)⟩

/-- 題名: 読んだスクリプトが失敗しえないなら、対応する状態から始めた書かれたスクリプトに、終わらない実行は無い

変数:
* `W` — スクリプトの周り
* `L` — 始まりの状態の対応
* `L'` — 終わりの状態の対応
* `X` — 読んだもののすること
* `p` — 書かれたスクリプト
* `f` — 読んだスクリプト
* `m` — 書かれたスクリプトの、始まりの状態
* `s` — 読んだスクリプトの、始まりの状態 -/
theorem Sim.ends {p : Code} {f : Flow α} (h : Sim W L L' X p f) {m : Memory} {s : σ} (hm : L m s) (hf : ∀ u, ¬ X.Ends f s (.fail u)) : ¬ p.Forever W m := fun hg =>
  ((h (deep f m) m s hm).2 _ (hg _) (Nat.le_refl _)).elim hf

/-- 意味: 書かれたスクリプト `p` が、どの状態からも、普通には終わらないこと。失敗するとは限らず、RETURN や BREAK で終わるものも当たる。 -/
def Code.Stops (W : World) (p : Code) : Prop := ∀ n m t, ¬ p.Run W n m (.on t)

/-- 意味: 読んだ条件 `c` が、対応する状態で、書かれた条件 `e` の、どの時刻の値も許して、その時刻の状態に対応する状態になるか、失敗しうること。 -/
def SimTest (W : World) (L : Memory → σ → Prop) (X : Walk α σ) (e : Expr) (c : α) : Prop :=
  ∀ m s, L m s → ∀ m' M, W.Ages m m' → W.At m' M → ∀ b, W.Test M m' e (some b) → ∃ t, L m' t ∧ (X.test c s b t ∨ X.test c s none t)

theorem ends_one {a : α} {s : σ} {o : Out σ} : X.Ends (Flow.stmt a .done) s o ↔ X.step a s o := by
  constructor
  · rintro (⟨t, rfl, h⟩ | ⟨t, h, rfl⟩) <;> exact h
  · intro h
    cases o with
    | on t => exact .inr ⟨t, h, rfl⟩
    | fail t => exact .inl ⟨t, rfl, h⟩

theorem Sim.skip : Sim W L L X .skip .done := by
  intro n m s h
  have key : ∀ o, Code.skip.Run W n m o → o = .on m := by cases n <;> exact fun _ h => h
  exact ⟨fun t e => by cases key _ e; exact .inl ⟨s, rfl, h⟩, fun _ e ho => by cases key _ e; exact ho.elim⟩

/-- 題名: 前の部分と後の部分のそれぞれで、読んだスクリプトが、書かれたスクリプトのすることを許すなら、続けたものでも許す

変数:
* `p` — 書かれた前の部分
* `q` — 書かれた後の部分
* `f` — 読んだ前の部分
* `g` — 読んだ後の部分 -/
theorem Sim.seq {p q : Code} {f g : Flow α} (hp : Sim W L L' X p f) (hq : Sim W L' L'' X q g) : Sim W L L'' X (.seq p q) (f.append g) := by
  intro n m s h
  have stop : (∃ u, X.Ends f s (.fail u)) → ∃ u, X.Ends (f.append g) s (.fail u) := fun ⟨u, hu⟩ => ⟨u, Walk.ends_append.2 (.inl ⟨u, rfl, hu⟩)⟩
  constructor
  · intro t ht
    rcases run_seq.1 ht with ⟨v, h1, h2⟩ | ⟨_, h2⟩
    · rcases (hp n m s h).1 v h1 with ⟨u, h3, h4⟩ | h3
      · rcases (hq n v u h4).1 t h2 with ⟨w, h5, h6⟩ | ⟨w, h5⟩
        · exact .inl ⟨w, Walk.ends_append.2 (.inr ⟨u, h3, h5⟩), h6⟩
        · exact .inr ⟨w, Walk.ends_append.2 (.inr ⟨u, h3, h5⟩)⟩
      · exact .inr (stop h3)
    · exact h2.elim
  · intro t ht ho
    rcases run_seq.1 ht with ⟨v, h1, h2⟩ | ⟨h1, _⟩
    · rcases (hp n m s h).1 v h1 with ⟨u, h3, h4⟩ | h3
      · have hv : v.depth = m.depth := run_depth W n p m _ h1
        obtain ⟨w, h5⟩ := (hq n v u h4).2 t h2 (ho.mono fun h => by unfold deep at h ⊢; rw [size_append] at h; omega)
        exact ⟨w, Walk.ends_append.2 (.inr ⟨u, h3, h5⟩)⟩
      · exact stop h3
    · exact stop ((hp n m s h).2 t h1 (ho.mono fun h => by unfold deep at h ⊢; rw [size_append] at h; omega))

theorem Sim.raise {x : Option Expr} {a : α} : Sim W L L' X (.raise x) (.raise a .done) := by
  intro n m s _
  have key : ∀ o, (Code.raise x).Run W n m o → o = .failed m := by cases n <;> exact fun _ h => h
  exact ⟨fun t e => (by cases key _ e), fun _ _ _ => ⟨s, rfl⟩⟩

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
  have key : ∀ o, (Code.ifs e p q).Run W n m o → W.Choice m e (p.Run W n) (q.Run W n) o := by cases n <;> exact fun _ h => h
  have out : ∀ o, X.choice c (X.Ends f) (X.Ends g) s o → X.Ends (Flow.ifs c a b f g .done) s o := fun o ho => on_pure.2 ho
  have err : ∀ {t}, X.test c s none t → ∃ u, X.Ends (Flow.ifs c a b f g .done) s (.fail u) := fun {t} h => ⟨t, out _ (.inl ⟨t, h, rfl⟩)⟩
  constructor
  · intro t ht
    rcases key _ ht with ⟨k, M, hk, hM, ⟨b, h1, h2⟩ | ⟨_, h2⟩⟩
    · obtain ⟨v, hv, h3 | h3⟩ := hc m s h k M hk hM b h1
      · match b, h2 with
        | some true, h2 =>
          exact ((hp n _ v hv).1 t h2).imp (fun ⟨u, h4, h5⟩ => ⟨u, out _ (.inr (.inl ⟨v, h3, h4⟩)), h5⟩) fun ⟨u, h4⟩ => ⟨u, out _ (.inr (.inl ⟨v, h3, h4⟩))⟩
        | some false, h2 =>
          exact ((hq n _ v hv).1 t h2).imp (fun ⟨u, h4, h5⟩ => ⟨u, out _ (.inr (.inr ⟨v, h3, h4⟩)), h5⟩) fun ⟨u, h4⟩ => ⟨u, out _ (.inr (.inr ⟨v, h3, h4⟩))⟩
        | none, h2 => cases h2
      · exact .inr (err h3)
    · cases h2
  · intro t ht ho
    rcases key _ ht with ⟨k, M, hk, hM, ⟨b, h1, h2⟩ | ⟨_, h2⟩⟩
    · obtain ⟨v, hv, h3 | h3⟩ := hc m s h k M hk hM b h1
      · match b, h2 with
        | some true, h2 => exact ((hp n _ v hv).2 t h2 (ho.mono fun h => by have := SameDepth.ages hk; simp only [deep, Flow.size] at h ⊢; omega)).imp fun u h4 => out _ (.inr (.inl ⟨v, h3, h4⟩))
        | some false, h2 => exact ((hq n _ v hv).2 t h2 (ho.mono fun h => by have := SameDepth.ages hk; simp only [deep, Flow.size] at h ⊢; omega)).imp fun u h4 => out _ (.inr (.inr ⟨v, h3, h4⟩))
        | none, _ => exact err h3
      · exact err h3
    · subst h2; exact ho.elim

theorem run_after_on {n : Nat} {f : Memory → Memory} {p : Code} {m t : Memory} (h : after f (p.Run W n m) (.on t)) : ∃ u, p.Run W n m (.on u) ∧ t = f u := by
  obtain ⟨x, h1, h2⟩ := h
  cases x <;> cases h2
  exact ⟨_, h1, rfl⟩

theorem run_after_halts {n : Nat} {f : Memory → Memory} {p : Code} {m : Memory} {o : Outcome} {z : Prop} (h : after f (p.Run W n m) o) (ho : o.halts z) : ∃ x, p.Run W n m x ∧ x.halts z := by
  obtain ⟨x, h1, rfl⟩ := h
  exact ⟨x, h1, halts_map.1 ho⟩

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
  · intro t ht ho
    obtain ⟨u, h1, h2⟩ := run_after_halts (key _ ht) ho
    exact (hp n m s h).2 u h1 h2

/-- **A block with a handler.** The handler has to be one that never ends normally, which is what the reader accepts; its statements are not read and fail
(`unread_fails`).

題名: ハンドラーが普通には終わらないとき、読んだスクリプトは、EXCEPTION のあるブロックのすることを許す

変数:
* `p` — 書かれたブロックの中
* `h` — 書かれたハンドラー
* `f` — 読んだブロックの中
* `g` — 読んだハンドラー -/
theorem Sim.guarded {p h : Code} {f g : Flow α} {a : α} (hl : ∀ m s t u, L m s → L' t u → L'' (t.within m.vars.length) u)
    (hp : Sim W L L' X p f) (hh : h.Stops W) (hg : ∀ u, ∃ v, X.Ends g u (.fail v)) :
    Sim W L L'' X (.guarded p h) (.guarded f a g .done) := by
  intro n m s hm
  have key : ∀ o, (Code.guarded p h).Run W n m o →
      after (Memory.within m.vars.length) (caught (after (Memory.within m.vars.length) (p.Run W n m)) fun t => h.Run W n t) o := by cases n <;> exact fun _ h => h
  have fail : (∃ u, X.Ends f s (.fail u)) → ∃ u, X.Ends (Flow.guarded f a g .done) s (.fail u) := fun ⟨u, hu⟩ =>
    (hg u).imp fun v hv => on_pure.2 (.inr ⟨u, hu, hv⟩)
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
  · intro t ht ho
    obtain ⟨x, h1, rfl⟩ := key _ ht
    have stop : ∀ {y}, after (Memory.within m.vars.length) (p.Run W n m) y → y.halts (deep (Flow.guarded f a g .done) m ≤ n) → ∃ u, X.Ends (Flow.guarded f a g .done) s (.fail u) := fun h3 h4 =>
      (run_after_halts h3 h4).elim fun y h5 => fail ((hp n m s hm).2 y h5.1 (h5.2.mono fun h => by simp only [deep, Flow.size] at h ⊢; omega))
    rcases h1 with ⟨v, h3, _⟩ | ⟨h3, _⟩
    · exact stop h3 trivial
    · exact stop h3 (halts_map.1 ho)

/-! ### Scripts that never end normally -/

theorem Code.Stops.raise {x : Option Expr} : (Code.raise x).Stops W := by intro n m t h; cases n <;> cases h

theorem Code.Stops.left {p q : Code} (h : p.Stops W) : (Code.seq p q).Stops W := by
  intro n m t ht
  rcases run_seq.1 ht with ⟨v, h1, _⟩ | ⟨_, h1⟩
  · exact h _ _ _ h1
  · exact h1

theorem Code.Stops.right {p q : Code} (h : q.Stops W) : (Code.seq p q).Stops W := by
  intro n m t ht
  rcases run_seq.1 ht with ⟨v, _, h1⟩ | ⟨_, h1⟩
  · exact h _ _ _ h1
  · exact h1

theorem Code.Stops.ifs {e : Expr} {p q : Code} (hp : p.Stops W) (hq : q.Stops W) : (Code.ifs e p q).Stops W := by
  intro n m t ht
  have key : W.Choice m e (p.Run W n) (q.Run W n) (.on t) := by cases n <;> exact ht
  rcases key with ⟨_, _, _, _, ⟨b, _, h2⟩ | ⟨_, h2⟩⟩
  · match b, h2 with
    | some true, h2 => exact hp _ _ _ h2
    | some false, h2 => exact hq _ _ _ h2
    | none, h2 => cases h2
  · cases h2

theorem Code.Stops.block {p : Code} (h : p.Stops W) : (Code.block p).Stops W := by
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

/-- **What the read statements do**, as a `Control.World`: what their meaning permits and nothing else (`Parts.exactly`). A statement that is not read, because its branch or handler always ends with an
error and is not written into the list, fails here. `reads_does`: this is a behaviour that `written_permits` accepts, for every script.

意味: 読んだ文と条件のすること。読まない文と条件（必ず RAISE に行き着く分岐とハンドラーの中のもの）は、失敗とする。 -/
def reads (R : Parts α) (E : String → Option Bool) (S : Meaning → Tables) : Control.World α State where
  step a s o := match o with
    | .on t => Original.Step (R.meaning a) (R.vars a) E (S (R.meaning a)) s (R.stmt a) (.ok t)
    | .fail t => t = s ∧ ((∃ e, Original.Step (R.meaning a) (R.vars a) E (S (R.meaning a)) s (R.stmt a) (.error e)) ∨ ¬ R.read a)
  test c s b t := t = s ∧ ((∃ r, Expr.Ev ((R.meaning c).reading (s.values (R.vars c))) (.mk (s.tables (S (R.meaning c))) []) .empty .empty (R.cond c) r ∧ tested r = b) ∨ (b = none ∧ ¬ R.read c))

/-- 題名: 読んだ文と条件に許されることをし、読まないものを失敗とする動作は、どのスクリプトでも、読んだとおりの動作として認められる

変数:
* `R` — 読んだ部分
* `E` — テーブルが前からあるか
* `S` — 前の内容
* `G` — 文と条件の始まる前に消えていてよい行。`reads` では、何も消えない -/
theorem reads_does (R : Parts α) (E : String → Option Bool) (S : Meaning → Tables) (G : Meaning → String → List Value → Prop) : R.Does E S G (reads R E S) :=
  ⟨fun _ _ _ _ h => ⟨_, .refl, h⟩, fun _ _ _ ha h => (h.2.resolve_right fun h1 => h1 ha).elim fun e h => ⟨_, e, .refl, h⟩, fun _ _ _ _ hc h => by obtain ⟨rfl, h⟩ := h; exact ⟨.refl, h.resolve_right fun h1 => h1.2 hc⟩⟩

/-- **The same, where rows are gone before a statement starts.** What is gone is told by the meaning of the statement, that is by its time.

意味: 読んだ文と条件のすること。ただし、意味 `M` の文と条件が始まる前に、`G M` の許す行のいくつかが、状態の持つテーブルから消えている。読まない場所については、どの行が消えてもよい。 -/
def losing (G : Meaning → String → List Value → Prop) (R : Parts α) (E : String → Option Bool) (S : Meaning → Tables) : Control.World α State where
  step a s o := ∃ st, s.Worn (fun n r => R.read a → G (R.meaning a) n r) st ∧ (reads R E S).step a st o
  test c s b t := ∃ st, s.Worn (fun n r => R.read c → G (R.meaning c) n r) st ∧ (reads R E S).test c st b t

/-- 題名: 文の間に行が消える動作も、どのスクリプトでも、読んだとおりの動作として認められる

変数:
* `R` — 読んだ部分
* `E` — テーブルが前からあるか
* `S` — 前の内容
* `G` — 文と条件の始まる前に消えていてよい行 -/
theorem losing_does (R : Parts α) (E : String → Option Bool) (S : Meaning → Tables) (G : Meaning → String → List Value → Prop) : R.Does E S G (losing G R E S) :=
  ⟨fun _ _ _ ha ⟨st, hw, h⟩ => ⟨st, hw.mono fun _ _ h => h ha, h⟩, fun _ _ _ ha ⟨st, hw, e, h⟩ => (h.resolve_right fun h1 => h1 ha).elim fun x h => ⟨st, x, hw.mono fun _ _ h => h ha, h⟩,
    fun _ _ _ _ hc ⟨st, hw, e, h⟩ => by subst e; exact ⟨hw.mono fun _ _ h => h hc, h.resolve_right fun h1 => h1.2 hc⟩⟩

/-- 意味: 見える変数の、名前と、型と、型に書かれた制限。新しいものが先。 -/
abbrev Scope := List (String × Ty × Core.Conv)

/-- The current time inside a transaction is the time at which it began.

意味: いま文が始まるときに、`CURRENT_TIMESTAMP()` が表す時刻の番号。開いているトランザクションがあれば、その始まりの時刻。 -/
def Memory.clock (m : Memory) : Nat := m.saved.elim m.now (·.time)

/-- **Where a script stands**, as far as it can be told from what is written before. `holds`: a condition on what the script has written up to here into the tables, by name, such as that it has written a table, and that the rows fit the columns the table has here. It belongs to the place: a script may make a
table again with other columns, and no condition for the whole script holds of both contents. `callers` and `depth`: the call or the computed text it is in.

意味: スクリプトのある所で、書かれたものから決まること。見える変数、作った関数と手続き、設定した既定の時間帯（無ければ NULL）、呼び出しの深さ、呼び出した側の変数、開いているトランザクション（始まりの内容は、実行ごとに違う）。 -/
structure Scene where
  vars : Scope := []
  funs : List (String × FunDef) := []
  procs : List (String × Procedure) := []
  zone : Value := none
  depth : Nat := 0
  callers : List (List Var) := []
  saved : Option Saved := none
  holds : AtPlace := .any

/-- **Where a script starts**: nothing is written yet. A script that begins with a transaction needs this: that every content the script may have written before BEGIN fits the columns is true because there is none.

意味: スクリプトの始まり。見えるものは、関数の定義 `F` と、在れば手続き `Q` だけで、どのテーブルにも、まだ何も書いていない。`O` は、スクリプトが自分で書くテーブルの、前からあった内容で、普通は空である（`Translate.Opened`）。 -/
abbrev Scene.first (F : List (String × FunDef)) (O : State := []) (Q : List (String × Procedure) := []) : Scene := { funs := F, procs := Q, holds := .since O }

/-- The leaves are stated in such a world. It is no premise on BigQuery: `World.frozen` is such a world by definition, and `straight_sim` goes there from any world in which the names that are read are not changed by
what is written (`World.Still`).

意味: 前からあるどのテーブルとビューの内容も、スクリプトが何を書いても、`S` のままであること。 -/
def World.Fixed (W : World) (S : Meaning → Tables) : Prop := ∀ st, W.before st = S

/-- **The premise of this file about the time**, for one statement `Q`. It is about the outcomes of that statement only, so that it can hold in a world with a clock.

意味: 既定の時間帯を設定しておらず、作った関数が `F` であるどの状態、どの時刻でも、`Q` に許される結果が、どれも、1 つの `M` の下でも許されること。 -/
def World.Timeless {β : Type} (W : World) (F : List (String × FunDef)) (M : Meaning) (Q : Meaning → Memory → β → Prop) : Prop := ∀ m N, m.zone = none → m.funs = F → W.At m N → ∀ r, Q N m r → Q M m r

/-- **What is asked of the meanings of a place.** The meaning is chosen after the time: a statement that asks for the current time gets the meaning of the time it runs at. If the time does not matter, one meaning is
enough (`World.Timeless.timely`); if every meaning of a time may be chosen, nothing at all is asked (`timely_all`).

意味: 既定の時間帯と、作った関数が `Γ` のとおりであるどの状態でも、文が始まる時刻に選べる意味 `M` が `Can` にあって、その時刻に `Q` に許される結果が、どれも `M` の下でも許されること。
開いているトランザクションは無いとする。 -/
def World.Timely {β : Type} (W : World) (Γ : Scene) (Can : Nat → Meaning → Prop) (Q : Meaning → Memory → β → Prop) : Prop :=
  ∀ m N, m.zone = Γ.zone → m.saved = Γ.saved → m.funs = Γ.funs → W.At m N → ∃ M, Can m.clock M ∧ ∀ r, Q N m r → Q M m r

/-- 題名: 結果が時刻によらず、その 1 つの意味を選べるなら、どの時刻の結果にも、選べる意味がある

変数:
* `W` — スクリプトの周り
* `Γ` — 作った関数と、既定の時間帯
* `M` — 1 つの意味
* `Can` — 選べる意味
* `Q` — 文の、許される結果 -/
theorem World.Timeless.timely {β : Type} {Γ : Scene} {M : Meaning} {Can : Nat → Meaning → Prop} {Q : Meaning → Memory → β → Prop} (h : W.Timeless Γ.funs M Q) (hz : Γ.zone = none) (hM : ∀ k, Can k M) :
    W.Timely Γ Can Q := fun m N h1 _ hf hN => ⟨M, hM _, h m N (h1.trans hz) hf hN⟩

/-- 題名: どの時刻の意味も選べるなら、現在の時刻を使う文にも、どの時刻の結果にも、選べる意味がある

変数:
* `W` — スクリプトの周り
* `Γ` — 作った関数と、既定の時間帯
* `Can` — 選べる意味
* `Q` — 文の、許される結果 -/
theorem timely_all {β : Type} {Γ : Scene} {Can : Nat → Meaning → Prop} {Q : Meaning → Memory → β → Prop} (h : ∀ j k, (Γ.saved = none → j = k) → Can j (W.meaning j k Γ.zone)) : W.Timely Γ Can Q := by
  intro m N hz hs _ hN
  have e : N = W.meaning (Γ.saved.elim m.now (·.time)) m.now Γ.zone := by rw [← hz]; unfold World.At at hN; rw [hs] at hN; exact hN
  refine ⟨N, ?_, fun _ h => h⟩
  rw [e, ← hs]
  exact h _ _ fun h => by unfold Memory.clock; rw [hs, h]; rfl

/-- 意味: 読んだ部分の、場所ごとの意味を `μ` にしたもの。 -/
def Parts.under (R : Parts α) (μ : α → Meaning) : Parts α := { R with meaning := μ }

/-- 意味: 時刻 `k` の終わり方。 -/
def _root_.Flowtract.GoogleSql.Tree.Control.Out.at (k : Nat) : Out State → Out (State × Nat)
  | .on t => .on (t, k)
  | .fail t => .fail (t, k)

/-- **What the read statements do when each runs at a time of its own, never before the one before it.** `Can a k`: the meanings the statement at `a` may have when it starts at `k`. `ends_choice` turns a run into a
choice of one time and one meaning for every place.

`g k`: the rows that may be gone by the time `k`; they go before the statement.

意味: 読んだ文と条件が、前の文より早くない時刻 `k` に始まり、`g k` の許す行のいくつかが消えた状態から、その時刻に `Can` に当たる意味のどれかの下ですること。状態は、テーブルと、最後の文の時刻。 -/
def readsAny (Can : α → Nat → Meaning → Prop) (g : Nat → String → List Value → Prop) (R : Parts α) (E : String → Option Bool) (S : Meaning → Tables) : Walk α (State × Nat) where
  step a s o := ∃ k M st x, s.2 ≤ k ∧ Can a k M ∧ s.1.Worn (g k) st ∧ (reads (Parts.under R fun _ => M) E S).step a st x ∧ o = x.at k
  test c s b t := ∃ k M st, s.2 ≤ k ∧ Can c k M ∧ s.1.Worn (g k) st ∧ (reads (Parts.under R fun _ => M) E S).test c st b t.1 ∧ t = (st, k)

theorem ends_stmt {a : α} {W : Control.World α σ} {s : σ} {o : Out σ} : (Flow.stmt a .done).Ends W s o ↔ W.step a s o := on_pure

theorem ends_worn {Can : α → Nat → Meaning → Prop} {g : Nat → String → List Value → Prop} {R : Parts α} {E : String → Option Bool} {S : Meaning → Tables} {a : α} {k : Nat} {M : Meaning} (hM : Can a k M)
    {s : State × Nat} (hk : s.2 ≤ k) {st : State} (hw : s.1.Worn (g k) st) {o : Out State} (h : (Flow.stmt a .done).Ends (reads (Parts.under R fun _ => M) E S) st o) :
    (readsAny Can g R E S).Ends (Flow.stmt a .done) s (o.at k) :=
  ends_one.2 ⟨k, M, st, o, hk, hM, hw, ends_stmt.1 h, rfl⟩

theorem ends_any {Can : α → Nat → Meaning → Prop} {g : Nat → String → List Value → Prop} {R : Parts α} {E : String → Option Bool} {S : Meaning → Tables} {a : α} {k : Nat} {M : Meaning} (hM : Can a k M)
    {s : State × Nat} (hk : s.2 ≤ k) {o : Out State} (h : (Flow.stmt a .done).Ends (reads (Parts.under R fun _ => M) E S) s.1 o) : (readsAny Can g R E S).Ends (Flow.stmt a .done) s (o.at k) :=
  ends_worn hM hk .refl h

/-- **The memory of a written script and the state of the read statements.** `S`: what is there before the script; `P`: the names of the tables of variables; `Γ`: the variables that are visible,
the newest first, and what else is there.

意味: 書かれたスクリプトの途中の状態 `m` と、読んだ文の途中の状態 `s` の対応。テーブルの内容は同じで、見える変数は `Γ` のもので、どれも `s` の変数のテーブルに同じ値を持つ。関数、手続き、既定の時間帯、呼び出しの深さ、呼び出した側の変数も、`Γ` のとおりである。`s` には、
終わったブロックの変数が残っていてもよい。開いているトランザクションは無い。書かれたテーブルの名前は、どれも `wr` に当たる。 -/
structure Like (W : World) (S : Meaning → Tables) (P : String → Bool) (wr : String → Prop) (Γ : Scene) (m : Memory) (s : State) : Prop where
  tables : m.tables.More P W.there S s
  clean : ∀ n, P n = true → m.tables.lookup n = none
  scope : m.vars.map (fun x => (x.name, x.type, x.limit)) = Γ.vars
  names : (Γ.vars.map (·.1)).Nodup
  vars : ∀ x ∈ m.vars, P x.name = true ∧ s.lookup x.name = some (some [[heldAs x.type x.value]])
  funs : m.funs = Γ.funs
  rest : (m.procs, m.depth, m.callers) = (Γ.procs, Γ.depth, Γ.callers)
  saved : m.saved = Γ.saved
  zone : m.zone = Γ.zone
  wrote : m.Wrote wr
  holds : Γ.holds.Met m.tables

theorem Like.at {S : Meaning → Tables} {P : String → Bool} {wr : String → Prop} {Γ : Scene} {m : Memory} {s : State} (h : Like W S P wr Γ m s) (k : Nat) : Like W S P wr Γ (m.at k) s :=
  ⟨h.tables, h.clean, h.scope, h.names, h.vars, h.funs, h.rest, h.saved, h.zone, h.wrote, h.holds⟩

/-- 意味: 時刻 `j` が、状態 `m` での現在の時刻（トランザクションの中では、その始まりの時刻）より遅くなく、それが、いまの文の始まる時刻より遅くないこと。 -/
def Memory.Past (m : Memory) (j : Nat) : Prop := j ≤ m.clock ∧ m.clock ≤ m.now

/-- 意味: 時刻 `k` までに、変数のテーブルでないテーブルから、期限によって消えていてよい行。 -/
def World.Off (W : World) (P : String → Bool) (k : Nat) (n : String) (r : List Value) : Prop := P n = false ∧ W.Gone k n r

/-- 意味: どの行も、期限によって消えないこと。 -/
def World.Lasting (W : World) : Prop := ∀ k n r, ¬ W.gone k n r

/-- **The read script may stand at an earlier time, and have rows that are gone in the written one**: a statement for which nothing is read takes time, and what was read does not. The next read statement loses them before
it starts. Inside a transaction the current time stands still while the clock goes on, and nothing is lost there (`World.Ages`).

意味: 読んだものの状態から、いまの時刻までに消えてよい行のいくつかが消えたものが、`Like` のように対応し、読んだものの最後の文の時刻が、書かれたものでの現在の時刻（トランザクションの中では、その始まりの時刻）より遅くないこと。 -/
def Level (W : World) (S : Meaning → Tables) (P : String → Bool) (wr : String → Prop) (Γ : Scene) (m : Memory) (s : State × Nat) : Prop :=
  (∃ st, s.1.Worn (W.Off P m.clock) st ∧ Like W S P wr Γ m st) ∧ m.Past s.2

/-- 題名: 前の文の時刻が、いまの文での現在の時刻より遅くなければ、もっと後に始まる文での現在の時刻よりも遅くない

変数:
* `m` — 書かれたものの状態
* `j` — 前の文の時刻
* `k` — 後に始まる文の時刻 -/
theorem Memory.later {m : Memory} {j k : Nat} (h : m.Past j) (hk : m.now ≤ k) : (m.at k).Past j := by
  unfold Memory.Past at *
  unfold Memory.clock Memory.at at *
  cases hs : m.saved with
  | none => rw [hs] at h; exact ⟨Nat.le_trans h.1 hk, Nat.le_refl _⟩
  | some v => rw [hs] at h; exact ⟨h.1, Nat.le_trans h.2 hk⟩

theorem World.Off.later {P : String → Bool} {j k : Nat} (h : j ≤ k) {n : String} {r : List Value} (h' : W.Off P j n r) : W.Off P k n r := ⟨h'.1, h'.2.later h⟩

theorem Worn.later {P : String → Bool} {j k : Nat} {s st u : State} (hk : j ≤ k) (h : s.Worn (W.Off P j) st) (h' : st.Worn (W.Off P k) u) : s.Worn (W.Off P k) u :=
  (h.trans h').mono fun _ _ => Or.rec (.later hk) id

theorem Memory.past_ages {m m' : Memory} {j : Nat} (h : m.Past j) (h' : W.Ages m m') : m'.Past j ∧ m.clock ≤ m'.clock := by
  have := h'.now
  obtain ⟨k, T, _, _, _, rfl⟩ := h'
  unfold Memory.Past Memory.clock at *
  cases hs : m.saved with
  | none => simp only [hs, Option.elim] at h ⊢; exact ⟨⟨Nat.le_trans h.1 this, Nat.le_refl _⟩, this⟩
  | some v => simp only [hs, Option.elim] at h ⊢; exact ⟨⟨h.1, Nat.le_trans h.2 this⟩, Nat.le_refl _⟩

/-- **What time takes from the written script it can take from the read one.**

題名: 書かれたスクリプトの状態から時間がたって行が消えるとき、読んだ文の状態からも同じ行が消えて、同じように対応する

変数:
* `P` — 変数のテーブルの名前であること
* `Γ` — 見える変数、関数、手続きと、呼び出しの場所
* `m` — 書かれたスクリプトの状態
* `m'` — 時間がたった後の、書かれたスクリプトの状態
* `s` — 読んだ文の状態 -/
theorem Like.ages {S : Meaning → Tables} {P : String → Bool} {wr : String → Prop} {Γ : Scene} {m m' : Memory} {s : State} (h : Like W S P wr Γ m s) (h' : W.Ages m m') :
    ∃ st, s.Worn (W.Off P m'.clock) st ∧ Like W S P wr Γ m' st := by
  cases hc : m.saved with
  | none =>
    have hw := h'.worn
    have hl := h'.lookup
    have hr := h.wrote.ages h'
    have ha0 := h'
    obtain ⟨k, T, _, _, _, rfl⟩ := h'
    have e : ({ m with tables := T, now := k } : Memory).clock = k := by unfold Memory.clock; simp only [hc]; rfl
    rw [e]
    have hw' : m.tables.Worn (W.Off P k) T := fun n => (hw n).imp_right fun ⟨A, B, h1, h2, ⟨r, hr, h3⟩, h4⟩ => by
      have hn : P n = false := Bool.eq_false_iff.2 fun hn => by rw [h.clean n hn] at h1; cases h1
      exact ⟨A, B, h1, h2, ⟨r, hr, hn, h3⟩, h4.mono fun _ _ h => ⟨hn, h⟩⟩
    obtain ⟨st, h1, h2, h3⟩ := h.tables.worn hw'
    have hv : ∀ n, P n = true → T.lookup n = m.tables.lookup n := fun n hn => ((hl n).2 (h.clean n hn)).trans (h.clean n hn).symm
    exact ⟨st, h1, h2, fun n hn => (hl n).2 (h.clean n hn), h.scope, h.names, fun x hx => ⟨(h.vars x hx).1, (h3 _ (hv _ (h.vars x hx).1)).trans (h.vars x hx).2⟩, h.funs, h.rest, h.saved, h.zone, hr, h.holds.ages ha0⟩
  | some v =>
    obtain ⟨k, _, rfl⟩ := ages_still.1 ((ages_inside (by rw [hc]; rfl)).1 h')
    exact ⟨s, .refl, h.at k⟩

/-- 題名: 時間がたっても、読んだ文の状態は、書かれたスクリプトの状態に対応したままである

変数:
* `P` — 変数のテーブルの名前であること
* `Γ` — 見える変数、関数、手続きと、呼び出しの場所
* `m` — 書かれたスクリプトの状態
* `m'` — 時間がたった後の、書かれたスクリプトの状態
* `s` — 読んだ文の状態 -/
theorem Level.ages {S : Meaning → Tables} {P : String → Bool} {wr : String → Prop} {Γ : Scene} {m m' : Memory} {s : State × Nat} (h : Level W S P wr Γ m s) (h' : W.Ages m m') : Level W S P wr Γ m' s := by
  obtain ⟨⟨st, h1, h2⟩, h3⟩ := h
  obtain ⟨h5, h6⟩ := Memory.past_ages h3 h'
  obtain ⟨u, h7, h8⟩ := h2.ages h'
  exact ⟨⟨u, Worn.later h6 h1 h7, h8⟩, h5⟩

/-- A correspondence of the states themselves, at the present time. -/
theorem Like.level {S : Meaning → Tables} {P : String → Bool} {wr : String → Prop} {Γ : Scene} {m : Memory} {s : State × Nat} (h : Like W S P wr Γ m s.1) (hk : m.Past s.2) :
    Level W S P wr Γ m s := ⟨⟨_, .refl, h⟩, hk⟩

/-- What changes neither the time nor what a rollback would restore. -/
theorem Level.map {S : Meaning → Tables} {P : String → Bool} {wr : String → Prop} {Γ Γ' : Scene} {m m' : Memory} {s : State × Nat} (h : Level W S P wr Γ m s) (e : (m'.now, m'.saved) = (m.now, m.saved)) (hf : ∀ st, Like W S P wr Γ m st → Like W S P wr Γ' m' st) :
    Level W S P wr Γ' m' s := by
  obtain ⟨⟨st, h1, h2⟩, h3⟩ := h
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have e3 : m'.clock = m.clock := by unfold Memory.clock; rw [e1, e2]
  exact ⟨⟨st, e3 ▸ h1, hf _ h2⟩, by unfold Memory.Past at *; rw [e3, e1]; exact h3⟩

/-- **The definitions that were read permit what the written ones permit.** `Γ.funs` are the written definitions, whose bodies may call one another; those of `τ` may have the calls in their bodies replaced.

意味: 読んだ文から、`Γ` の変数が同じ型で見え、読んだ文での関数の定義が、書かれた関数の、変数の値が何でも許される結果を、どれも許すこと。 -/
def VarTypes.Sees (τ : VarTypes) (Γ : Scene) : Prop :=
  (∀ x ∈ Γ.vars, τ x.1 = some x.2.1) ∧ ∀ (M : Meaning) (v : String → Option (Ty × Value)), ((M.define Γ.funs).reading ⟨v, Γ.funs⟩).Wider (M.reading ⟨v, τ.defs⟩)

/-- 題名: 関数の定義が書かれたとおりで、どの関数もほかの関数を呼ばないなら、読んだ文での関数は、書かれた関数に許される結果をどれも許す

変数:
* `τ` — 読んだ文が読める変数と関数の定義
* `Γ` — 見える変数と、書かれた関数の定義 -/
theorem VarTypes.Sees.flat {τ : VarTypes} {Γ : Scene} (hV : ∀ x ∈ Γ.vars, τ x.1 = some x.2.1) (hd : τ.defs = Γ.funs) (hF : Flat Γ.funs) : VarTypes.Sees τ Γ :=
  ⟨hV, fun M v => hd ▸ define_wider hF M v⟩

variable {S : Meaning → Tables} {P : String → Bool} {wr : String → Prop} {Γ : Scene} {τ : VarTypes} {m : Memory} {s : State}

/-- 題名: ブロックの終わりに変数が終わると、読んだ文の状態は、ブロックの前の変数だけが見える状態に対応する

変数:
* `P` — 変数のテーブルの名前であること
* `Γ` — ブロックの前に見えるもの
* `Γ'` — ブロックの中の終わりに見えるもの
* `N` — ブロックの中で宣言した変数
* `m` — ブロックの前の、書かれたスクリプトの状態
* `s` — ブロックの前の、読んだ文の状態
* `t` — ブロックの中の終わりの、書かれたスクリプトの状態
* `u` — ブロックの中の終わりの、読んだ文の状態 -/
theorem Like.leave {Γ' : Scene} {N : Scope} {t : Memory} {u : State} (h : Like W S P wr Γ m s) (h' : Like W S P wr Γ' t u) (hN : Γ'.vars = N ++ Γ.vars) :
    Like W S P wr { Γ' with vars := Γ.vars } (t.within m.vars.length) u := by
  have hl : m.vars.length = Γ.vars.length := by rw [← h.scope, List.length_map]
  have hk : t.vars.length - m.vars.length = N.length := by
    have := congrArg List.length (h'.scope.trans hN)
    simp only [List.length_map, List.length_append] at this
    omega
  exact ⟨h'.tables, h'.clean, by simp only [Memory.within, hk, List.map_drop, h'.scope, hN, List.drop_left], h.names,
    fun x hx => h'.vars x (List.mem_of_mem_drop hx), h'.funs, h'.rest, h'.saved, h'.zone, h'.wrote, h'.holds⟩

/-- A correspondence does not depend on what was there before. -/
theorem Like.frozen {T : Meaning → Tables} : Like W S P wr Γ m s ↔ Like (W.frozen T) S P wr Γ m s :=
  ⟨fun h => ⟨h.tables, h.clean, h.scope, h.names, h.vars, h.funs, h.rest, h.saved, h.zone, h.wrote, h.holds⟩, fun h => ⟨h.tables, h.clean, h.scope, h.names, h.vars, h.funs, h.rest, h.saved, h.zone, h.wrote, h.holds⟩⟩

theorem Level.frozen {T : Meaning → Tables} {s : State × Nat} : Level W S P wr Γ m s ↔ Level (W.frozen T) S P wr Γ m s :=
  ⟨fun ⟨⟨st, h1, h2⟩, h3⟩ => ⟨⟨st, h1, Like.frozen.1 h2⟩, h3⟩, fun ⟨⟨st, h1, h2⟩, h3⟩ => ⟨⟨st, h1, Like.frozen.2 h2⟩, h3⟩⟩

/-- **A leaf may be shown where nothing that was there before changes**, if it reads only names of `rd` and writes only names of `wr`.

題名: 前からあるものが変わらない所で成り立つ、文 1 つの対応は、文が読むものの内容がスクリプトの書くもので変わらない所でも成り立つ

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `rd` — 読む名前
* `wr` — 書く名前
* `Γ` — 前に見えるもの
* `Γ'` — 後に見えるもの
* `X` — 読んだもののすること
* `p` — 書かれた文
* `f` — 読んだもの -/
theorem Sim.leaf {rd : String → Prop} (hS : W.Still rd wr S) {Γ' : Scene} {X : Walk α (State × Nat)} {p : Code} {f : Flow α} (hu : p.Uses rd wr)
    (h : Sim (W.frozen S) (Level (W.frozen S) S P wr Γ) (Level (W.frozen S) S P wr Γ') X p f) : Sim W (Level W S P wr Γ) (Level W S P wr Γ') X p f := fun n m s hm => by
  have go := run_frozen hS n p hu m hm.1.choose_spec.2.wrote
  obtain ⟨h1, h2⟩ := h n m s (Level.frozen.1 hm)
  exact ⟨fun t ht => (h1 t (go _ ht).1).imp_left fun ⟨u, h3, h4⟩ => ⟨u, h3, Level.frozen.2 h4⟩, fun t ht ho => h2 t (go _ ht).1 ho⟩

theorem var_name {n : String} {x : Var} (h : m.var? n = some x) : x ∈ m.vars ∧ x.name = n := by
  unfold Memory.var? at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem Like.unseen {n : String} (h : Like W S P wr Γ m s) (hn : n ∉ Γ.vars.map (·.1)) : m.var? n = none := by
  cases e : m.var? n with
  | none => rfl
  | some y => exact absurd (by rw [← h.scope, List.map_map]; exact (var_name e).2 ▸ List.mem_map_of_mem (f := fun x : Var => x.name) (var_name e).1) hn

/-- 題名: 対応する状態では、書かれたスクリプトの変数と関数の値は、読んだ文でも同じである

変数:
* `P` — 変数のテーブルの名前であること
* `Γ` — 見える変数、関数、手続きと、呼び出しの場所
* `τ` — 読んだ文が読める変数
* `m` — 書かれたスクリプトの状態
* `s` — 読んだ文の状態
* `M` — 関数の意味 -/
theorem Like.reading (h : Like W S P wr Γ m s) (hv : VarTypes.Sees τ Γ) (M : Meaning) : (m.meaning M).Wider (M.reading (s.values τ)) := by
  have h0 : (m.meaning M).Wider (M.reading ⟨m.values.value, τ.defs⟩) := by
    have := hv.2 M m.values.value
    rw [← h.funs] at this; exact this
  refine h0.trans ⟨fun f ps t vs r hr => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h⟩
  simp only [Meaning.reading] at hr ⊢
  split at hr
  · refine hr.imp_left fun ⟨h1, v, h2, h3⟩ => ⟨h1, v, ?_, h3⟩
    simp only [Memory.values, Option.map_eq_some_iff] at h2
    obtain ⟨x, h4, h5⟩ := h2
    cases h5
    obtain ⟨h6, h7⟩ := var_name h4
    rw [← h7]
    exact held_values (hv.1 _ (by rw [← h.scope]; exact List.mem_map_of_mem h6)) (h.vars x h6).2
  · exact hr

theorem Like.eval (h : Like W S P wr Γ m s) (hS : W.Fixed S) (hv : VarTypes.Sees τ Γ) (hP : ∀ M n r, P n = true → ¬ S M n r) {M : Meaning} {e : Expr} {r} (he : W.Eval M m e r) :
    Expr.Ev (M.reading (s.values τ)) (.mk (s.tables (S M)) []) .empty .empty e r := by
  unfold World.Eval at he
  rw [hS] at he
  exact Expr.Ev.wider (h.reading hv M) he (.mk (fun _ => .mk (s.tables (S M)) []) (fun _ _ => h.tables.tables hP M) nofun nofun)

variable {R : Parts α} {Can : α → Nat → Meaning → Prop}

/-- 題名: どの時刻の条件の結果にも、選べる意味があり、前からあるものの内容が変わらないなら、書かれた条件と同じ式を読んだ条件は、書かれた条件の値を許す

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `Γ` — 見える変数、関数、手続きと、呼び出しの場所
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `c` — 読んだ条件 -/
theorem test_like (hS : W.Fixed S) (hP : ∀ M n r, P n = true → ¬ S M n r) {c : α} (hW : W.Timely Γ (Can c) fun N m => W.Eval N m (R.cond c)) (hv : VarTypes.Sees (R.vars c) Γ) :
    SimTest W (Level W S P wr Γ) (readsAny Can (W.Off P) R W.there S) (R.cond c) c := by
  rintro m s h m' N ha h1 b ⟨r, h2, h3⟩
  obtain ⟨⟨st, hw, h⟩, hk⟩ := h.ages ha
  obtain ⟨M, hM, hW⟩ := hW m' N h.zone h.saved h.funs h1
  refine ⟨(st, m'.clock), h.level ⟨Nat.le_refl _, hk.2⟩, ?_⟩
  match r, h2, h3 with
  | some (.ok v), h2, h3 =>
    simp only [metBy] at h3
    split at h3
    · rename_i h4
      cases h3
      exact .inl ⟨_, M, st, hk.1, hM, hw, ⟨rfl, .inl ⟨_, h.eval hS hv hP (hW _ h2), by simp [tested, h4]⟩⟩, rfl⟩
    · cases h3
  | some (.error x), h2, h3 => cases h3; exact .inl ⟨_, M, st, hk.1, hM, hw, ⟨rfl, .inl ⟨_, h.eval hS hv hP (hW _ h2), rfl⟩⟩, rfl⟩
  | none, _, h3 => cases h3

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

意味: 書かれた式 `e` の値を、型 `u`、制限 `l` の変数に入れるときに許されるどの値も、読んだ式 `e'` の値から変数が持ちうるもの（`Rests`）であるか、読んだ式が失敗しうること。書かれたほうが失敗しうるなら、読んだほうも失敗しうること。 -/
def Takes (M : Meaning) (u : Ty) (l : Core.Conv) (e e' : Expr) : Prop := ∀ (V : Values) (T : Tables),
  (∀ v, Expr.Ev (M.reading V) (.mk T []) .empty .empty e (.ok v) → ∀ r, Converts M (e.coercion u) e.type u l v (some r) →
      (∃ w y, r = .ok w ∧ Expr.Ev (M.reading V) (.mk T []) .empty .empty e' (.ok y) ∧ Rests u y w) ∨ Refused (M.reading V) T u e') ∧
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

/-- 意味: 型 `u` の変数に入れた値 `v` を、テーブルに書き込むときと同じに扱った結果が、読んだ文でも変数が持ちうる値であること。書き込めないなら、読んだ文の変数のテーブルにも書き込めない。 -/
def Settled (u : Ty) (v : Value) : Prop := (∃ w, writtenAs u v = .ok w ∧ Rests u v w) ∨ ((∃ x, writtenAs u v = .error x) ∧ Unfit u v)

/-- **The read expression for a value whose coercion is known**, with the limit of the variable. Where the value is a NULL array, BigQuery's pages permit the variable to hold it
or an empty array, and so does the read statement (`Rests`).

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
      (∃ w y, r = .ok w ∧ Expr.Ev (M.reading V) (.mk T []) .empty .empty e' (.ok y) ∧ Rests u y w) ∨ Refused (M.reading V) T u e' := by
    intro w h1 r h2
    have h3 := (hl V T).1 w h1
    unfold Kept at h2
    split at h2
    · rename_i z hz
      rw [hz] at h3
      rcases h2 with rfl | rfl
      · exact .inl ⟨z, z, rfl, h3, .inl rfl⟩
      · rcases hu V T z h3 with ⟨w', h4, h5⟩ | ⟨_, h4⟩
        · exact .inl ⟨w', z, h4, h3, h5⟩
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
theorem settled_plain {u : Ty} {s : Core.SqlType} (hs : u.sql? = some s) (ha : s.storedAsIs = true) (v : Value) : Settled u v := .inl ⟨v, by
  simp only [writtenAs, hs, write_same ha]; rfl, .inl rfl⟩

/-- 題名: 要素が値の形を変えずに書き込める配列の変数では、NULL でない配列は、変わらないか、書き込めない。NULL の配列は、空の配列になる

変数:
* `t` — 要素の型
* `s` — その SQL の型
* `v` — 値 -/
theorem settled_array {t : Ty} {s : Core.SqlType} (hs : t.sql? = some s) (ha : s.storedAsIs = true) (v : Value) : Settled (.array t) v := by
  have h1 : (Ty.array t).sql? = some (.array s) := by simp [Ty.sql?, hs]
  have h2 : (heldIn (.array t)).sql? = some (.struct [("value", .array s)]) := by simp [heldIn, Ty.sql?, Ty.sql?.fields, hs]
  cases v with
  | none => exact .inl ⟨some (.arr []), by simp only [writtenAs, h1, Core.Row.write, Core.Datum.writeFields]; rfl, .inr ⟨⟨_, rfl⟩, rfl, rfl⟩⟩
  | some d =>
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
    exact .inl ⟨_, by simp only [writtenAs, h1, Core.Row.write, Core.Datum.writeFields, hw]; rfl, .inl rfl⟩

/-- 題名: 読み取りが受け付ける型の変数に入れた値を、書き込むときと同じに扱った結果は、読んだ文でも変数が持ちうる値である

変数:
* `u` — 変数の型
* `v` — 値 -/
theorem settled_steady {u : Ty} (hu : u.sql?.isSome = true) (h : Ty.steady u = true) (v : Value) : Settled u v := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hu
  unfold Ty.steady at h
  split at h
  · rename_i e
    simp only [Ty.sql?, Option.map_eq_some_iff] at hs
    obtain ⟨a, ha, rfl⟩ := hs
    exact settled_array ha (by simpa [ha] using h) v
  · exact settled_plain hs (by simpa [hs] using h) v

/-- The value of a written assignment is one that the read expression has, or the table of the variable refuses it. -/
theorem takes_ok (h : Like W S P wr Γ m s) (hS : W.Fixed S) (hv : VarTypes.Sees τ Γ) (hP : ∀ M n r, P n = true → ¬ S M n r) {N : Meaning} {t : Ty} {l : Core.Conv} {e e' : Expr}
    (ht : Takes N t l e e') {r : Except Err Value} (hg : W.Given N m t l e (some r)) :
    (∃ w y, r = .ok w ∧ Expr.Ev (N.reading (s.values τ)) (.mk (s.tables (S N)) []) .empty .empty e' (.ok y) ∧ Rests t y w) ∨ Refused (N.reading (s.values τ)) (s.tables (S N)) t e' := by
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

theorem Like.nodup (h : Like W S P wr Γ m s) : (m.vars.map (·.name)).Nodup := by
  have := h.names
  rw [← h.scope, List.map_map] at this
  exact this

end Flowtract.GoogleSql.Tree.Reference
