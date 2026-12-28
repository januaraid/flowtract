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
    | pass a g b => exact .pass a g (ih b)

/-- 意味: 文ごとの意味を付けた並びに、その意味が見つける内容を付けたもの。 -/
def found (S : Meaning → Tables) (l : List (Meaning × Command)) : List (Tables × Meaning × Command) := l.map fun x => (S x.1, x.1, x.2)

theorem moment_found {S : Meaning → Tables} {M : String → Meaning} {ms : List String} {cs : List Command} : withMoment (fun n => S (M n)) M ms cs = found S ((ms.map M).zip cs) := by
  unfold withMoment found
  rw [← List.map_id cs, List.zip_map, List.map_id, List.map_map]
  exact List.map_congr_left fun x _ => rfl

theorem SameButMoment.tables {M M' : String → Meaning} (h : ∀ n, ∃ i, M n = (M' n).on i) : ∀ {Ts : List Tables} {ms : List String} {cs : List Command}, SameButMoment (withTables Ts M ms cs) (withTables Ts M' ms cs)
  | [], _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] => .nil
  | _ :: _, m :: _, _ :: _ => .cons ⟨rfl, rfl, fun E T st c res => (by obtain ⟨i, e⟩ := h m; show Step.Ev (M m) .. ↔ _; rw [e]; exact step_on)⟩ (tables h)

theorem withTables_found {S : Meaning → Tables} {M : String → Meaning} : ∀ {ms : List String} {cs : List Command}, withTables ((ms.map M).map S) M ms cs = found S ((ms.map M).zip cs)
  | [], _ | _ :: _, [] => rfl
  | m :: ms, c :: cs => congrArg ((S (M m), M m, c) :: ·) (withTables_found (ms := ms) (cs := cs))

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

/-- **What may be gone when the next statement starts.** A computation in front of a statement (`Command.isBeside`) belongs to that statement: between the two no place is left in the written list, so what may be gone
before the statement may be gone before the computation; the computation changes nothing and may be passed over.

意味: 並び `cs` の最初の文が始まる前に消えていてよい行。`G M` は、意味 `M` の文の始まる前に消えていてよい行、`last` は、最後の文の後に消えていてよい行。最初の文が、次の文の一部である計算なら、次の文の前に消えていてよい行も含む。 -/
def goneBefore (G : Meaning → Perish) (last : Perish) : List (Meaning × Command) → Perish
  | [] => last
  | (M, c) :: cs => fun n r => G M n r ∨ (c.isBeside = true ∧ goneBefore G last cs n r)

/-- 意味: 並び `cs` の文のそれぞれの後、次の文の始まるまでに、消えていてよい行（`goneBefore`）。 -/
def gapsOf (G : Meaning → Perish) (last : Perish) : List (Meaning × Command) → List Perish
  | [] => []
  | _ :: cs => goneBefore G last cs :: gapsOf G last cs

theorem goneBefore_none : ∀ {cs : List (Meaning × Command)} {n r}, ¬ goneBefore noLoss (fun _ _ => False) cs n r
  | [], _, _, h => h
  | _ :: _, _, _, h => h.elim id fun h => goneBefore_none h.2

theorem gapsOf_none {g : Perish} {n : String} {r : List Value} : ∀ {cs : List (Meaning × Command)}, g ∈ gapsOf noLoss (fun _ _ => False) cs → ¬ g n r
  | _ :: _, h, hr => by
    rcases List.mem_cons.1 h with rfl | h
    · exact goneBefore_none hr
    · exact gapsOf_none h hr

theorem gapsOf_length {G : Meaning → Perish} {last : Perish} : ∀ {cs : List (Meaning × Command)}, (gapsOf G last cs).length = cs.length
  | [] => rfl
  | _ :: _ => congrArg (· + 1) gapsOf_length

theorem goneBefore_steady {G : Meaning → Perish} {last : Perish} {V : String → Prop} (h : ∀ M n r, G M n r → ¬ V n) (hl : ∀ n r, last n r → ¬ V n) :
    ∀ {cs : List (Meaning × Command)} {n r}, goneBefore G last cs n r → ¬ V n
  | [], n, r, h1 => hl n r h1
  | (_, _) :: _, n, r, h1 => h1.elim (h _ n r) fun h1 => goneBefore_steady h hl h1.2

/-- 意味: 結果 `res` の後に、`last` の許す行のいくつかが消えて、`fin` になること。エラーで終わったのなら、そのまま。 -/
def Outlived (last : Perish) (res fin : State × Option Err) : Prop := (res.2 = none ∧ fin.2 = none ∧ res.1.Worn last fin.1) ∨ (res.2 ≠ none ∧ fin = res)

theorem Original.Reads.apart {τ : VarTypes} {w : Original} {c : Command} (h : Original.Reads τ w c) : c.isBeside = false := by
  induction h with
  | gated _ _ ih | setIf _ ih => exact ih
  | _ => rfl

theorem Command.Fades.of {c : Command} {g : Perish} {st st' : State} (hc : c.isBeside = false) (h : st.Worn g st') : c.Fades g st st' := by unfold Command.Fades; rw [hc]; exact h

/-- **The script over the tables of the variables permits what the script with variables permits**, or it permits an error; statements that change no table are passed over. Whatever is gone before a statement of the
one is gone before that statement in the other: `G M` says which rows can be gone when a statement with the meaning `M` starts, `last` which can be gone behind the last one, and the value of a variable is none of them.

題名: 変数をテーブルに置き換えたスクリプトは、元のスクリプトに許される結果をどれも許すか、エラーで終わる実行を許す。書き直しが加えた、テーブルを変えない問い合わせは、飛ばす。文のそれぞれの前と、最後の文の後に消える行も、同じである

変数:
* `G` — 文の意味ごとの、文の始まる前に消えていてよい行
* `last` — 最後の文の後に消えていてよい行
* `ws` — 変数を残したままのスクリプト
* `cs` — 変数をテーブルに置き換えたスクリプト
* `σ` — 値を持つ変数
* `st` — 始まりの状態
* `res` — 終わりの状態と、エラー
* `fin` — その後に行が消えた、終わりの状態 -/
theorem Original.Wears.skips {S : Meaning → Tables} {G : Meaning → Perish} {last : Perish} : ∀ {ws : List (Meaning × VarTypes × Original)} {cs : List (Meaning × Command)} {σ : VarTypes} {st : State} {res fin : State × Option Err}, Script.Reads σ ws cs →
    st.Settled σ → (∀ w ∈ ws, w.1.Whole) → σ.Steady G → SteadyValues G ws → Original.Wears E S G st ws res → Outlived last res fin →
      ∃ st0, st.Worn (goneBefore G last cs) st0 ∧ (Script.Skips E st0 (found S cs) (gapsOf G last cs) fin ∨ ∃ st' e, Script.Skips E st0 (found S cs) (gapsOf G last cs) (st', some e))
  | _, _, _, st, res, (s, x), .nil, _, _, _, _, he, hf => by
    cases he
    rcases hf with ⟨-, rfl, h⟩ | ⟨h, -⟩
    · exact ⟨s, h, .inl .done⟩
    · exact absurd rfl h
  | _, _, _, st, res, fin, .beside hc hr, hh, hM, hs, hv, he, hf =>
    let ⟨st0, h1, h2⟩ := Original.Wears.skips hr hh hM hs hv he hf
    ⟨st0, h1.mono fun _ _ h => .inr ⟨hc.isBeside, h⟩, h2.imp (.pass hc.quiet .refl) fun ⟨st', e, h⟩ => ⟨st', e, .pass hc.quiet .refl h⟩⟩
  | _, _, _, st, res, fin, .cons (M := M) hP hw hs h1 hn hk hr, hh, hM, hσ, hv, he, hf => by
    haveI := hM _ List.mem_cons_self
    have start : ∀ {st0}, st.Worn (G M) st0 → st0.Settled _ := fun h => hh.worn h fun n t hn r => hσ n t hn _ r
    cases he with
    | next hg h2 h3 =>
      refine ⟨_, hg.mono (fun _ _ => .inl), ?_⟩
      have hh := start hg
      rcases h2.reads hP hh (hh.held.within hs) hw h1 hn with h4 | ⟨e, h4⟩
      · have hσ' := hk.steady hσ (hv _ (by simp))
        obtain ⟨st1, h5, h6⟩ := Original.Wears.skips (last := last) hr (h2.settled hh h1.holds hn hk) (fun w h => hM w (List.mem_cons_of_mem _ h)) hσ' (fun w h => hv w (List.mem_cons_of_mem _ h)) h3 hf
        have h5 := Command.Fades.of h1.apart h5
        exact h6.imp (.next h4 h5) fun ⟨st', e, h⟩ => ⟨st', e, .next h4 h5 h⟩
      · exact .inr ⟨_, _, .stop h4⟩
    | stop hg h2 =>
      refine ⟨_, hg.mono (fun _ _ => .inl), ?_⟩
      have hh := start hg
      have hf := (hf.resolve_left fun h => nomatch h.1).2
      subst hf
      exact (h2.reads hP hh (hh.held.within hs) hw h1 hn).imp .stop fun ⟨e, h⟩ => ⟨_, e, .stop h⟩

end Flowtract.GoogleSql.Tree
