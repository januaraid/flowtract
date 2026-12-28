import Flowtract.GoogleSql.Tree.Script.Carried
import Flowtract.GoogleSql.Tree.Script.LivesAt
import Flowtract.GoogleSql.Tree.Script.VariablesScript
import Flowtract.GoogleSql.Tree.Script.Followed

/-!
# Flowtract.GoogleSql.Tree.Script.SkipsReads — what the statements as they were read do, passing over what the reading added

`Original.Ev.reads` compares a script with variables with its statements over tables, and has a case for a statement of the reading that has no outcome. Where such a statement changes no table it is passed over here instead
(`Script.Skips`): whether it has an outcome is then asked of the list that is verified, which is known to have one (`Conveys.runs`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err World)

theorem step_on {M : Meaning} {i : Nat} {E : String → Option Bool} {T : Tables} {st : State} {c : Command} {res} : Step.Ev (M.on i) E T st c res ↔ Step.Ev M E T st c res := by
  have key : ∀ {M M' : Meaning}, M.Wider M' → Step.Ev M E T st c res → Step.Ev M' E T st c res := fun hw h => by
    cases h with
    | run a b => exact .run a (b.wider hw fun _ _ h => h)
    | fail a b => exact .fail a (b.wider hw fun _ _ h => h)
    | there a b => exact .there a b
    | keep a b => exact .keep a b
    | drop a => exact .drop a
    | dropErr a => exact .dropErr a
  exact ⟨key (Meaning.Wider.moment M i).2, key (Meaning.Wider.moment M i).1⟩

/-- 意味: 文の並び `l'` が、`l` と、時点の番号だけが違うこと。 -/
inductive SameButMoment : List (Tables × Meaning × Command) → List (Tables × Meaning × Command) → Prop
  | nil : SameButMoment [] []
  | cons {x y l l'} : (x.1 = y.1 ∧ x.2.2 = y.2.2 ∧ ∀ (E : String → Option Bool) (T : Tables) st c res, Step.Ev x.2.1 E T st c res ↔ Step.Ev y.2.1 E T st c res) → SameButMoment l l' →
      SameButMoment (x :: l) (y :: l')

theorem SameButMoment.moments {S : String → Tables} {M M' : String → Meaning} (h : ∀ n, ∃ i, M n = (M' n).on i) : ∀ {ms : List String} {cs : List Command}, SameButMoment (withMoment S M ms cs) (withMoment S M' ms cs)
  | [], _ => .nil
  | _ :: _, [] => .nil
  | m :: _, _ :: _ => .cons ⟨rfl, rfl, fun E T st c res => (by obtain ⟨i, e⟩ := h m; show Step.Ev (M m) .. ↔ _; rw [e]; exact step_on)⟩ (moments h)

variable {E : String → Option Bool} {l l' : List (Tables × Meaning × Command)} {st : State} {res : State × Option Err}

theorem SameButMoment.symm (h : SameButMoment l l') : SameButMoment l' l := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons ⟨h.1.symm, h.2.1.symm, fun E T st c res => (h.2.2 E T st c res).symm⟩ ih

theorem SameButMoment.ev (h : SameButMoment l l') : ∀ {st}, Script.EvAt E st l res → Script.EvAt E st l' res := by
  induction h with
  | nil => exact id
  | @cons x y _ _ h _ ih =>
    obtain ⟨T, M, c⟩ := x
    obtain ⟨T', M', c'⟩ := y
    obtain ⟨h1, h2, h3⟩ := h
    dsimp only at h1 h2 h3
    subst h1 h2
    intro st h
    cases h with
    | next a b => exact .next ((h3 ..).1 a) (ih b)
    | stop a => exact .stop ((h3 ..).1 a)

theorem SameButMoment.skips (h : SameButMoment l l') : ∀ {st gs}, Script.Skips E st l gs res → Script.Skips E st l' gs res := by
  induction h with
  | nil => exact id
  | @cons x y _ _ h _ ih =>
    obtain ⟨T, M, c⟩ := x
    obtain ⟨T', M', c'⟩ := y
    obtain ⟨h1, h2, h3⟩ := h
    dsimp only at h1 h2 h3
    subst h1 h2
    intro st gs h
    cases h with
    | next a g b => exact .next ((h3 ..).1 a) g (ih b)
    | stop a => exact .stop ((h3 ..).1 a)
    | pass a b => exact .pass a (ih b)

/-- 意味: 文ごとの意味を付けた並びに、その意味が見つける内容を付けたもの。 -/
def found (S : Meaning → Tables) (l : List (Meaning × Command)) : List (Tables × Meaning × Command) := l.map fun x => (S x.1, x.1, x.2)

theorem moment_found {S : Meaning → Tables} {M : String → Meaning} {ms : List String} {cs : List Command} : withMoment (fun n => S (M n)) M ms cs = found S ((ms.map M).zip cs) := by
  unfold withMoment found
  rw [← List.map_id cs, List.zip_map, List.map_id, List.map_map]
  exact List.map_congr_left fun x _ => rfl

theorem SameButMoment.lives (h : SameButMoment l l') (hl : Script.LivesAt E st l) : Script.LivesAt E st l' := by
  have cut : ∀ {l l'}, SameButMoment l l' → ∀ {pre x post}, l' = pre ++ x :: post → ∃ pre' x' post', l = pre' ++ x' :: post' ∧ SameButMoment pre' pre ∧ x'.1 = x.1 ∧ x'.2.2 = x.2.2 ∧
      ∀ (E : String → Option Bool) (T : Tables) st c res, Step.Ev x'.2.1 E T st c res ↔ Step.Ev x.2.1 E T st c res := by
    intro l l' h
    induction h with
    | nil => intro pre x post e; cases pre <;> cases e
    | @cons a b l l' h0 h ih =>
      intro pre x post e
      cases pre with
      | nil => cases e; exact ⟨[], a, l, rfl, .nil, h0.1, h0.2.1, h0.2.2⟩
      | cons y pre =>
        cases e
        obtain ⟨p, x', q, rfl, i1, i2⟩ := ih rfl
        exact ⟨a :: p, x', q, rfl, .cons h0 i1, i2⟩
  intro pre x post st' e hev
  obtain ⟨p, x', q, e1, i1, i2, i3, i4⟩ := cut h e
  obtain ⟨r, hr⟩ := hl p x' q st' e1 (i1.symm.ev hev)
  exact ⟨r, (i4 ..).1 (by rw [← i2, ← i3]; exact hr)⟩

theorem Script.Lives.found {S : Meaning → Tables} {cs : List (Meaning × Command)} (h : Script.Lives E S st cs) : Script.LivesAt E st (found S cs) := by
  have back : ∀ {pre : List (Meaning × Command)} {st res}, Script.EvAt E st (Tree.found S pre) res → Script.Ev E S st pre res := by
    intro pre
    induction pre with
    | nil => intro st res h; cases h; exact .done
    | cons x pre ih =>
      intro st res h
      cases h with
      | next a b => exact .next a (ih b)
      | stop a => exact .stop a
  intro pre x post st' e hev
  obtain ⟨a, b, rfl, rfl, e2⟩ := List.map_eq_append_iff.1 e
  obtain ⟨y, b, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e2
  exact h a b y.1 y.2 st' rfl (back hev)

/-- A computation that Flowtract adds stays one when its variables are tables. -/
theorem Original.Reads.beside {τ : VarTypes} {w : Original} {c : Command} (h : Original.Reads τ w c) : c.isBeside = w.isBeside := by
  induction h with
  | setIf h => cases h; rfl
  | gated _ _ ih => exact ih
  | _ => rfl

theorem Original.Reads.fades {τ : VarTypes} {w : Original} {c : Command} (h : Original.Reads τ w c) {g : Perish} {st st' : State} (hf : w.Fades g st st') : c.Fades g st st' := by
  unfold Command.Fades; rw [h.beside]; exact hf

theorem State.Settled.worn {σ : VarTypes} {g : Perish} {st st' : State} (h : st.Settled σ) (hw : st.Worn g st') (hs : ∀ n t, σ n = some t → ∀ r, ¬ g n r) : st'.Settled σ := fun n t hn => by
  rw [hw.same (hs n t hn)]; exact h n t hn

/-- What a statement leaves of the variables has no value that can be gone. -/
theorem Original.Leaves.steady {G : Meaning → Perish} {σ σ' : VarTypes} {w : Original} (h : w.Leaves σ σ') (hp : σ.Steady G) (hw : ∀ n ∈ w.valued, ∀ M r, ¬ G M n r) : σ'.Steady G := fun n t hn => by
  have h1 := h n t hn
  cases w with
  | set a | setIf _ a =>
    rcases h1 with h1 | h1
    · exact hw n (List.of_mem_zip (mem_of_lookup h1)).1
    · exact hp n t h1.2
  | other => exact hp n t h1.2.2

/-- **The script over the tables of the variables permits what the script with variables permits**, or it permits an error; statements that change no table are passed over. What is gone between two
statements of the one is gone in the other: `G M` says which rows can be gone behind a statement with the meaning `M`, and the value of a variable is none of them.

題名: 変数をテーブルに置き換えたスクリプトは、元のスクリプトに許される結果をどれも許すか、エラーで終わる実行を許す。書き直しが加えた、テーブルを変えない問い合わせは、飛ばす。文と文の間に消える行も、同じである

変数:
* `G` — 文の意味ごとの、文の後に消えていてよい行
* `ws` — 変数を残したままのスクリプト
* `cs` — 変数をテーブルに置き換えたスクリプト
* `σ` — 値を持つ変数
* `st` — 始まりの状態
* `res` — 終わりの状態と、エラー -/
theorem Original.Wears.skips {S : Meaning → Tables} {G : Meaning → Perish} : ∀ {ws : List (Meaning × VarTypes × Original)} {cs : List (Meaning × Command)} {σ : VarTypes} {st : State} {res : State × Option Err}, Script.Reads σ ws cs →
    st.Settled σ → (∀ w ∈ ws, w.1.Whole) → σ.Steady G → SteadyValues G ws → Original.Wears E S G st ws res →
      Script.Skips E st (found S cs) (cs.map (G ·.1)) res ∨ ∃ st' e, Script.Skips E st (found S cs) (cs.map (G ·.1)) (st', some e)
  | _, _, _, st, res, .nil, _, _, _, _, he => by cases he; exact .inl .done
  | _, _, _, st, res, .beside hc hr, hh, hM, hs, hv, he => (Original.Wears.skips hr hh hM hs hv he).imp (.pass hc.quiet) fun ⟨st', e, h⟩ => ⟨st', e, .pass hc.quiet h⟩
  | _, _, _, st, res, .cons hP hw hs h1 hn hk hr, hh, hM, hσ, hv, he => by
    haveI := hM _ List.mem_cons_self
    have h0 := hh.held.within hs
    cases he with
    | next h2 hf h3 =>
      rcases h2.reads hP hh h0 hw h1 hn with h4 | ⟨e, h4⟩
      · have hσ' := hk.steady hσ (hv _ (by simp))
        have hf' := h1.fades hf
        exact (Original.Wears.skips hr ((h2.settled hh h1.holds hn hk).worn hf.worn fun n t h r => hσ' n t h _ r) (fun w h => hM w (List.mem_cons_of_mem _ h)) hσ'
          (fun w h => hv w (List.mem_cons_of_mem _ h)) h3).imp (.next h4 hf') fun ⟨st', e, h⟩ => ⟨st', e, .next h4 hf' h⟩
      · exact .inr ⟨_, _, .stop h4⟩
    | stop h2 => exact (h2.reads hP hh h0 hw h1 hn).imp .stop fun ⟨e, h⟩ => ⟨_, e, .stop h⟩

end Flowtract.GoogleSql.Tree
