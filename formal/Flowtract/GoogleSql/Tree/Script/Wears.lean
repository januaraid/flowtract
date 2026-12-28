import Flowtract.GoogleSql.Tree.Script.Fades
import Flowtract.GoogleSql.Tree.Script.Undone
import Flowtract.GoogleSql.Tree.Script.WiderStep

/-!
# Flowtract.GoogleSql.Tree.Script.Wears — a script with variables, where rows expire between two statements

`Original.Ev` runs one statement on what the one before it has left. BigQuery may remove rows between two statements, where a table has an expiration that the script or an earlier run has set.
`Original.Wears` permits that: `G M n r` says that the row `r` of the table `n` may be gone when the statement with the meaning `M` starts. The rows go before the statement, so that they can be told by
its moment. `noLoss` permits no row to be gone.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Row)

/-- 意味: 状態 `st` の持つテーブルのいくつかから、`g` の許す行のいくつかが消えて、`st'` になること。 -/
def State.Worn (g : String → List Value → Prop) (st st' : State) : Prop := ∀ n, st'.lookup n = st.lookup n ∨
  ∃ rows rows', st.lookup n = some (some rows) ∧ st'.lookup n = some (some rows') ∧ (∃ r ∈ rows, g n r) ∧ Lost (g n) rows rows'

/-- 意味: どの文の前にも、どの行も消えないこと。 -/
def noLoss : Meaning → String → List Value → Prop := fun _ _ _ => False

theorem State.Worn.refl {g : String → List Value → Prop} {st : State} : st.Worn g st := fun _ => .inl rfl

theorem lost_trans {α : Type} {may : α → Prop} {a b c : List α} : Lost may a b → Lost may b c → Lost may a c
  | ⟨g, h1, h2⟩, ⟨g', h3, h4⟩ => ⟨g' ++ g, by rw [← List.append_assoc]; exact h1.trans (h3.append_right g), fun r hr => (List.mem_append.1 hr).elim (h4 r) (h2 r)⟩

/-- Two losses are one. -/
theorem State.Worn.trans {g g' : String → List Value → Prop} {st st1 st2 : State} (h : st.Worn g st1) (h' : st1.Worn g' st2) : st.Worn (fun n r => g n r ∨ g' n r) st2 := fun n => by
  rcases h n with e | ⟨A, B, h1, h2, ⟨r, hr, hg⟩, h3⟩
  · rcases h' n with e' | ⟨B, C, h4, h5, ⟨r, hr, hg⟩, h6⟩
    · exact .inl (e'.trans e)
    · exact .inr ⟨B, C, e ▸ h4, h5, ⟨r, hr, .inr hg⟩, h6.mono fun _ _ => .inr⟩
  · rcases h' n with e' | ⟨B', C, h4, h5, -, h6⟩
    · exact .inr ⟨A, B, h1, e'.trans h2, ⟨r, hr, .inl hg⟩, h3.mono fun _ _ => .inl⟩
    · rw [h2] at h4; cases h4
      exact .inr ⟨A, C, h1, h5, ⟨r, hr, .inl hg⟩, lost_trans (h3.mono fun _ _ => .inl) (h6.mono fun _ _ => .inr)⟩

theorem State.Worn.mono {g g' : String → List Value → Prop} {st st' : State} (hg : ∀ n r, g n r → g' n r) (h : st.Worn g st') : st.Worn g' st' := fun n =>
  (h n).imp_right fun ⟨A, B, h1, h2, ⟨r, hr, h3⟩, h4⟩ => ⟨A, B, h1, h2, ⟨r, hr, hg n r h3⟩, h4.mono fun _ _ => hg n _⟩

/-- A table without a row that can be gone keeps its rows. -/
theorem State.Worn.same {g : String → List Value → Prop} {st st' : State} (h : st.Worn g st') {n : String} (hn : ∀ r, ¬ g n r) : st'.lookup n = st.lookup n :=
  (h n).resolve_right fun ⟨_, _, _, _, ⟨r, _, hr⟩, _⟩ => hn r hr

variable {E : String → Option Bool} {S : Meaning → Tables} {G : Meaning → String → List Value → Prop}

/-- 意味: 変数を置き換える前のスクリプトの結果として許されるもの。`Original.Ev` と同じだが、意味 `M` の文の始まる前に、`G M` の許す行のいくつかが、状態の持つテーブルから消えてよい。 -/
inductive Original.Wears (E : String → Option Bool) (S : Meaning → Tables) (G : Meaning → String → List Value → Prop) : State → List (Meaning × VarTypes × Original) → State × Option Err → Prop
  | done {st} : Original.Wears E S G st [] (st, none)
  | next {st M τ w st0 st1 ws res} : st.Worn (G M) st0 → Original.Step M τ E (S M) st0 w (.ok st1) → Original.Wears E S G st1 ws res → Original.Wears E S G st ((M, τ, w) :: ws) res
  | stop {st M τ w st0 ws e} : st.Worn (G M) st0 → Original.Step M τ E (S M) st0 w (.error e) → Original.Wears E S G st ((M, τ, w) :: ws) (st0, some e)

/-- 題名: 行が消えない実行は、行が消えてもよい実行の 1 つである

変数:
* `ws` — スクリプトの文
* `st` — 始まりの状態
* `res` — 終わりの状態と、エラー -/
theorem Original.Ev.wears : ∀ {ws : List (Meaning × VarTypes × Original)} {st : State} {res : State × Option Err}, Original.Ev E S st ws res → Original.Wears E S G st ws res
  | _, _, _, .done => .done
  | _, _, _, .next h1 h2 => .next .refl h1 h2.wears
  | _, _, _, .stop h => .stop .refl h

theorem wears_app {ws us : List (Meaning × VarTypes × Original)} {res : State × Option Err} : ∀ {st st' : State}, Original.Wears E S G st ws (st', none) → Original.Wears E S G st' us res →
    Original.Wears E S G st (ws ++ us) res := by
  induction ws with
  | nil => intro st st' h1 h2; cases h1; exact h2
  | cons w ws ih => intro st st' h1 h2; cases h1 with | next hf h h1 => exact .next hf h (ih h1 h2)

theorem wears_stop {ws us : List (Meaning × VarTypes × Original)} {e : Err} : ∀ {st st' : State}, Original.Wears E S G st ws (st', some e) →
    Original.Wears E S G st (ws ++ us) (st', some e) := by
  induction ws with
  | nil => intro st st' h1; cases h1
  | cons w ws ih =>
    intro st st' h1
    cases h1 with
    | next hf h h1 => exact .next hf h (ih h1)
    | stop hf h => exact .stop hf h

/-- What is gone when the first statement is reached may be gone before it. -/
theorem wears_after {M : Meaning} {τ : VarTypes} {w : Original} {ws : List (Meaning × VarTypes × Original)} {st st0 : State} {res : State × Option Err} (hg : st.Worn (G M) st0)
    (h : Original.Wears E S G st0 ((M, τ, w) :: ws) res) : Original.Wears E S G st ((M, τ, w) :: ws) res := by
  have two : ∀ {u}, st0.Worn (G M) u → st.Worn (G M) u := fun h => (hg.trans h).mono fun _ _ h => h.elim id id
  cases h with
  | next h1 h2 h3 => exact .next (two h1) h2 h3
  | stop h1 h2 => exact .stop (two h1) h2

/-! ## What stays true when rows are gone -/

theorem lookup_over {t s' : State} {n : String} : (t ++ s').lookup n = (t.lookup n).or (s'.lookup n) := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    obtain ⟨m, v⟩ := x
    simp only [List.cons_append, List.lookup_cons]
    split
    · rfl
    · exact ih

/-- **The statements written for a script lose what the script loses.** `s'` has, besides the tables of `s`, variables of its own and tables that were there before.

題名: 分岐のあるスクリプトの状態から行が消えたとき、書いた並びの状態からも、同じ行が消えうる

変数:
* `P` — 並びだけが使う変数の名前であること
* `g` — 消えていてよい行
* `s` — スクリプトの状態
* `s'` — 並びの状態
* `t` — 行が消えた後の、スクリプトの状態 -/
theorem State.More.worn {P : String → Bool} {g : String → List Value → Prop} {s s' t : State} (h : s.More P E S s') (hg : s.Worn g t) :
    ∃ t', s'.Worn g t' ∧ t.More P E S t' ∧ ∀ n, t.lookup n = s.lookup n → t'.lookup n = s'.lookup n := by
  have there : ∀ n v, s.lookup n = some v → s'.lookup n = some v := fun n v hv => (h n).elim (·.trans hv) fun h1 => by
    rcases h1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at hv <;> cases hv
  have keep : ∀ n, t.lookup n = s.lookup n → (t ++ s').lookup n = s'.lookup n := fun n e => by
    rw [lookup_over, e]
    cases hv : s.lookup n with
    | none => rfl
    | some v => rw [there n v hv]; rfl
  refine ⟨t ++ s', fun n => ?_, fun n => ?_, keep⟩
  · rcases hg n with e | ⟨rows, rows', h1, h2, h3, h4⟩
    · exact .inl (keep n e)
    · exact .inr ⟨rows, rows', there n _ h1, by rw [lookup_over, h2]; rfl, h3, h4⟩
  · rcases hg n with e | ⟨rows, rows', h1, h2, h3, h4⟩
    · rw [keep n e, e]; exact h n
    · exact .inl (by rw [lookup_over, h2]; rfl)

/-- From nothing no row is gone. -/
theorem State.Worn.nil {g : String → List Value → Prop} {st : State} (h : State.Worn g [] st) : st = [] := by
  cases st with
  | nil => rfl
  | cons x st =>
    rcases h x.1 with h | ⟨_, _, h, _⟩
    · rw [List.lookup_cons_self] at h; cases h
    · cases h

end Flowtract.GoogleSql.Tree
