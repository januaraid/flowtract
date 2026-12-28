import Flowtract.GoogleSql.Tree.Script.ReferenceLoops

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceLag — a read script that has not lost its rows yet

Time takes rows from the tables of a written script also where nothing is read for it. The read script loses them with its next statement. So its state may lag behind (`Lags`), and `ends_lag` says that this does no harm:
what it can do from the state in which the rows are gone, it can do from the one in which they are not, and it ends where it would have ended, or lags behind that. `Meets.lag` is the same for a whole form, so that a form is shown from a
state without a lag.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)
open Control (Flow Out)

variable {W : World} {α : Type} {S : Meaning → Tables} {P : String → Bool} {wr : String → Prop} {Γ : Scene} {R : Parts α} {Can : α → Nat → Meaning → Prop} {g : Nat → String → List Value → Prop}
  {E : String → Option Bool}

/-- 意味: `s` が `s0` より前の時刻のもので、`s0` までに消えてよい行のいくつかが消えると、`s0` になること。 -/
def Lags (g : Nat → String → List Value → Prop) (s s0 : State × Nat) : Prop := s.2 ≤ s0.2 ∧ s.1.Worn (g s0.2) s0.1

theorem Lags.refl (s : State × Nat) : Lags g s s := ⟨Nat.le_refl _, .refl⟩

/-- 意味: ある時刻に消えていてよい行は、後の時刻にも消えていてよいこと。 -/
def Grows (g : Nat → String → List Value → Prop) : Prop := ∀ j k, j ≤ k → ∀ n r, g j n r → g k n r

theorem World.Off.grows : Grows (W.Off P) := fun _ _ h _ _ => .later h

/-- 意味: 同じ終わり方で、`o` の状態が `o0` の状態より遅れているだけであること。 -/
def LagsOut (g : Nat → String → List Value → Prop) : Out (State × Nat) → Out (State × Nat) → Prop
  | .on u, .on u0 => Lags g u u0
  | .fail u, .fail u0 => Lags g u u0
  | _, _ => False

theorem LagsOut.refl : ∀ o : Out (State × Nat), LagsOut g o o
  | .on u | .fail u => Lags.refl u

/-- 題名: 行が消えた後の状態から読んだスクリプトがしうることは、まだ消えていない状態からもしうる。終わりの状態は、同じか、行がまだ消えていないだけである

変数:
* `g` — 時刻ごとの、消えていてよい行
* `f` — 読んだスクリプト
* `s` — まだ消えていない状態
* `s0` — 消えた後の状態
* `o0` — 消えた後の状態からの終わり方 -/
theorem ends_lag (hg : Grows g) : ∀ {f : Flow α} {s s0 : State × Nat} {o0 : Out (State × Nat)}, Lags g s s0 → (readsAny Can g R E S).Ends f s0 o0 →
    ∃ o, (readsAny Can g R E S).Ends f s o ∧ LagsOut g o o0
  | .done, s, _, _, hl, h => by cases h; exact ⟨.on s, rfl, hl⟩
  | .raise .., s, _, _, hl, h => by cases h; exact ⟨.fail s, rfl, hl⟩
  | .stmt a r, s, s0, o0, hl, h => by
    have one : ∀ {x}, (readsAny Can g R E S).step a s0 x → (readsAny Can g R E S).step a s x := fun ⟨k, M, st, x, h1, h2, h3, h4, h5⟩ =>
      ⟨k, M, st, x, Nat.le_trans hl.1 h1, h2, (hl.2.trans h3).mono fun _ _ => Or.rec (hg _ _ h1 _ _) id, h4, h5⟩
    exact ⟨o0, h.imp (fun ⟨t, h1, h2⟩ => ⟨t, h1, one h2⟩) fun ⟨t, h1, h2⟩ => ⟨t, one h1, h2⟩, .refl _⟩
  | .ifs c _ _ yes no r, s, s0, o0, hl, h => by
    have test : ∀ {b t}, (readsAny Can g R E S).test c s0 b t → (readsAny Can g R E S).test c s b t := fun ⟨k, M, st, h1, h2, h3, h4, h5⟩ =>
      ⟨k, M, st, Nat.le_trans hl.1 h1, h2, (hl.2.trans h3).mono fun _ _ => Or.rec (hg _ _ h1 _ _) id, h4, h5⟩
    have one : ∀ {x}, (readsAny Can g R E S).choice c ((readsAny Can g R E S).Ends yes) ((readsAny Can g R E S).Ends no) s0 x → (readsAny Can g R E S).choice c ((readsAny Can g R E S).Ends yes) ((readsAny Can g R E S).Ends no) s x :=
      Or.imp (fun ⟨t, h1, h2⟩ => ⟨t, test h1, h2⟩) (Or.imp (fun ⟨t, h1, h2⟩ => ⟨t, test h1, h2⟩) fun ⟨t, h1, h2⟩ => ⟨t, test h1, h2⟩)
    exact ⟨o0, h.imp (fun ⟨t, h1, h2⟩ => ⟨t, h1, one h2⟩) fun ⟨t, h1, h2⟩ => ⟨t, one h1, h2⟩, .refl _⟩
  | .guarded b _ h r, s, s0, o0, hl, h1 => by
    have one : ∀ {x0}, Control.caught ((readsAny Can g R E S).Ends b s0) ((readsAny Can g R E S).Ends h) x0 → ∃ x, Control.caught ((readsAny Can g R E S).Ends b s) ((readsAny Can g R E S).Ends h) x ∧ LagsOut g x x0 := by
      rintro x0 (⟨t, h2, rfl⟩ | ⟨t, h2, h3⟩)
      · obtain ⟨x, h4, h5⟩ := ends_lag hg hl h2
        match x, h5 with
        | .on u, h5 => exact ⟨.on u, .inl ⟨u, h4, rfl⟩, h5⟩
      · obtain ⟨x, h4, h5⟩ := ends_lag hg hl h2
        match x, h5 with
        | .fail u, h5 =>
          obtain ⟨y, h6, h7⟩ := ends_lag hg h5 h3
          exact ⟨y, .inr ⟨u, h4, h6⟩, h7⟩
    rcases h1 with ⟨t, rfl, h2⟩ | ⟨t, h2, h3⟩
    · obtain ⟨x, h4, h5⟩ := one h2
      match x, h5 with
      | .fail u, h5 => exact ⟨.fail u, .inl ⟨u, rfl, h4⟩, h5⟩
    · obtain ⟨x, h4, h5⟩ := one h2
      match x, h5 with
      | .on u, h5 =>
        obtain ⟨y, h6, h7⟩ := ends_lag hg h5 h3
        exact ⟨y, .inr ⟨u, h4, h6⟩, h7⟩

theorem ends_lag_on (hg : Grows g) {f : Flow α} {s s0 u0 : State × Nat} (hl : Lags g s s0) (h : (readsAny Can g R E S).Ends f s0 (.on u0)) :
    ∃ u, (readsAny Can g R E S).Ends f s (.on u) ∧ Lags g u u0 := by
  obtain ⟨o, h1, h2⟩ := ends_lag hg hl h
  match o, h2 with
  | .on u, h2 => exact ⟨u, h1, h2⟩

theorem ends_lag_fail (hg : Grows g) {f : Flow α} {s s0 u0 : State × Nat} (hl : Lags g s s0) (h : (readsAny Can g R E S).Ends f s0 (.fail u0)) :
    ∃ u, (readsAny Can g R E S).Ends f s (.fail u) := by
  obtain ⟨o, h1, h2⟩ := ends_lag hg hl h
  match o, h2 with
  | .fail u, h2 => exact ⟨u, h1⟩

/-- 題名: 文の間に消えてよい行が多いほど、読んだスクリプトのしうることも多い

変数:
* `g`、`g'` — 時刻ごとの、消えていてよい行。`g'` のほうが多い
* `f` — 読んだスクリプト -/
theorem ends_more {g' : Nat → String → List Value → Prop} (hg : ∀ k n r, g k n r → g' k n r) : ∀ (f : Flow α) {s : State × Nat} {o : Out (State × Nat)}, (readsAny Can g R E S).Ends f s o → (readsAny Can g' R E S).Ends f s o
  | .done, _, _, h | .raise .., _, _, h => h
  | .stmt a r, _, _, h => by
    have one : ∀ {s x}, (readsAny Can g R E S).step a s x → (readsAny Can g' R E S).step a s x := fun ⟨k, M, st, x, h1, h2, h3, h4⟩ => ⟨k, M, st, x, h1, h2, h3.mono fun _ _ => hg _ _ _, h4⟩
    exact h.imp (fun ⟨t, h1, h2⟩ => ⟨t, h1, one h2⟩) fun ⟨t, h1, h2⟩ => ⟨t, one h1, ends_more hg r h2⟩
  | .ifs c _ _ yes no r, _, _, h => by
    have test : ∀ {s b t}, (readsAny Can g R E S).test c s b t → (readsAny Can g' R E S).test c s b t := fun ⟨k, M, st, h1, h2, h3, h4⟩ => ⟨k, M, st, h1, h2, h3.mono fun _ _ => hg _ _ _, h4⟩
    have one : ∀ {s x}, (readsAny Can g R E S).choice c ((readsAny Can g R E S).Ends yes) ((readsAny Can g R E S).Ends no) s x → (readsAny Can g' R E S).choice c ((readsAny Can g' R E S).Ends yes) ((readsAny Can g' R E S).Ends no) s x :=
      Or.imp (fun ⟨t, h1, h2⟩ => ⟨t, test h1, h2⟩) (Or.imp (fun ⟨t, h1, h2⟩ => ⟨t, test h1, ends_more hg yes h2⟩) fun ⟨t, h1, h2⟩ => ⟨t, test h1, ends_more hg no h2⟩)
    exact h.imp (fun ⟨t, h1, h2⟩ => ⟨t, h1, one h2⟩) fun ⟨t, h1, h2⟩ => ⟨t, one h1, ends_more hg r h2⟩
  | .guarded b _ h r, _, _, h1 => by
    have one : ∀ {s x}, Control.caught ((readsAny Can g R E S).Ends b s) ((readsAny Can g R E S).Ends h) x → Control.caught ((readsAny Can g' R E S).Ends b s) ((readsAny Can g' R E S).Ends h) x :=
      Or.imp (fun ⟨t, h2, h3⟩ => ⟨t, ends_more hg b h2, h3⟩) fun ⟨t, h2, h3⟩ => ⟨t, ends_more hg b h2, ends_more hg h h3⟩
    exact h1.imp (fun ⟨t, h2, h3⟩ => ⟨t, h2, one h3⟩) fun ⟨t, h2, h3⟩ => ⟨t, one h2, ends_more hg r h3⟩

theorem Level.lag {m : Memory} {u u0 : State × Nat} (h : Level W S P wr Γ m u0) (hl : Lags (W.Off P) u u0) : Level W S P wr Γ m u := by
  obtain ⟨⟨st, h1, h2⟩, h3⟩ := h
  exact ⟨⟨st, Worn.later h3.1 hl.2 h1, h2⟩, ⟨Nat.le_trans hl.1 h3.1, h3.2⟩⟩

/-- 題名: 行が消えた後の状態から、読んだものが、書かれたもののすることを許すなら、まだ消えていない状態からも許す

変数:
* `f` — 読んだもの
* `s` — まだ消えていない状態
* `s0` — 消えた後の状態
* `o` — 書かれたものの終わり方 -/
theorem Meets.lag {f : Flow α} {s s0 : State × Nat} {o : Outcome} {z : Prop} (h : Meets z (Level W S P wr Γ) (readsAny Can (W.Off P) R E S) f s0 o) (hl : Lags (W.Off P) s s0) :
    Meets z (Level W S P wr Γ) (readsAny Can (W.Off P) R E S) f s o :=
  ⟨fun t e => (h.1 t e).imp (fun ⟨_, h1, h2⟩ => (ends_lag_on World.Off.grows hl h1).imp fun _ h3 => ⟨h3.1, h2.lag h3.2⟩) fun ⟨_, h1⟩ => ends_lag_fail World.Off.grows hl h1, fun ho => (h.2 ho).elim fun _ h1 => ends_lag_fail World.Off.grows hl h1⟩

/-- **A state without a lag**, at a later time.

題名: 時間がたった後の、書かれたスクリプトの状態に対して、遅れの無い、読んだ文の状態がある

変数:
* `P` — 変数のテーブルの名前であること
* `Γ` — 見える変数、関数、手続きと、呼び出しの場所
* `m` — 書かれたスクリプトの状態
* `m'` — 時間がたった後の、書かれたスクリプトの状態
* `s` — 読んだ文の状態 -/
theorem Level.even {m m' : Memory} {s : State × Nat} (h : Level W S P wr Γ m s) (ha : W.Ages m m') :
    ∃ st, Lags (W.Off P) s (st, m'.clock) ∧ Like W S P wr Γ m' st ∧ m'.Past m'.clock ∧ ∀ n, P n = true → st.lookup n = s.1.lookup n := by
  obtain ⟨⟨st, h1, h2⟩, h3⟩ := h.ages ha
  exact ⟨st, ⟨h3.1, h1⟩, h2, ⟨Nat.le_refl _, h3.2⟩, fun n hn => h1.same fun r hr => by rw [hr.1] at hn; cases hn⟩

theorem Lags.own {s s0 : State × Nat} (h : Lags (W.Off P) s s0) {n : String} (hn : P n = true) : s0.1.lookup n = s.1.lookup n := h.2.same fun r hr => by rw [hr.1] at hn; cases hn

theorem World.Lasting.off (h : W.Lasting) {k : Nat} {n : String} {r : List Value} : ¬ W.Off P k n r := fun ⟨_, j, _, h'⟩ => h j n r h'

/-- 題名: 期限によって消える行が無いなら、読んだ文の状態は、書かれたスクリプトの状態に、そのまま対応する

変数:
* `P` — 変数のテーブルの名前であること
* `Γ` — 見える変数、関数、手続きと、呼び出しの場所
* `m` — 書かれたスクリプトの状態
* `s` — 読んだ文の状態 -/
theorem Level.lasting {m : Memory} {s : State × Nat} (hL : W.Lasting) (h : Level W S P wr Γ m s) : Like W S P wr Γ m s.1 := by
  obtain ⟨⟨st, h1, h2⟩, _⟩ := h
  have e : ∀ n, s.1.lookup n = st.lookup n := fun n => (h1.same fun _ => hL.off).symm
  exact ⟨fun n => e n ▸ h2.tables n, h2.clean, h2.scope, h2.names, fun x hx => ⟨(h2.vars x hx).1, (e _).trans (h2.vars x hx).2⟩, h2.funs, h2.rest, h2.saved, h2.zone, h2.wrote, h2.holds⟩

end Flowtract.GoogleSql.Tree.Reference
