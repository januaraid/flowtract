import Flowtract.Viewer.Update
import Flowtract.Viewer.DiffSound

/-!
# Flowtract.Viewer.UpdateSound — after every message the browser shows the page of the state

The theorems are about `update`, the function the module of the page runs for every message.
-/

namespace Flowtract.Viewer

theorem settleProject_shown (a : App) : a.settleProject.shown = a.shown := by
  unfold App.settleProject
  dsimp only
  repeat' split
  all_goals first | rfl | (cases a.reveal <;> rfl) | (dsimp only; split <;> rfl)

theorem settle_shown : ∀ (n : Nat) (a : App), (App.settle n a).1.shown = a.shown
  | 0, a => settleProject_shown a
  | n + 1, a => by
    unfold App.settle
    simp only
    split
    · rw [settle_shown n]; exact settleProject_shown a
    · exact settleProject_shown a

theorem refresh_shown (a : App) : a.refresh.1.shown = a.shown := by
  unfold App.refresh
  simp only [settle_shown]

theorem act_shown (a : App) (f : From) (x : Act) : (a.act f x).1.shown = a.shown := by
  cases x <;> simp only [App.act, App.keep, App.closePanel, App.clearPanel] <;> repeat' split
  all_goals rfl

theorem acts_shown (f : From) (xs : List Act) (a : App) (cs : List Cmd) :
    (xs.foldl (fun (s : App × List Cmd) x => let (a, more) := s.1.act f x; (a, s.2 ++ more)) (a, cs)).1.shown = a.shown := by
  induction xs generalizing a cs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons]; rw [ih]; exact act_shown a f x

/-- The page the marks are drawn over is the page shown. -/
def App.Drawn (a : App) : Prop := a.shown = (dress a.ui {} 0 a.base).1

/-- The answer leads the browser from the page of `a` to the page of the new state, and the marks are drawn on it. -/
def Sound (a : App) (r : App × Answer) : Prop :=
  r.2.patch.apply a.shown.shown = r.1.shown.shown ∧ (a.Drawn → r.1.Drawn)

/-- What the marks and the page depend on has not changed. -/
def Same (a b : App) : Prop := b.shown = a.shown ∧ b.base = a.base ∧ (dress b.ui {} 0 b.base) = (dress a.ui {} 0 a.base)

theorem answer_again (a b : App) (h : b.shown = a.shown) (st : Stir) (hs : st ≠ .nothing) (cmds : List Cmd) (pr : Bool) (ho : Option Path) :
    Sound a (b.answer st cmds pr ho) := by
  cases st with
  | nothing => exact absurd rfl hs
  | marks => constructor <;> simp [App.answer, diff_sound, App.Drawn, h.symm]
  | page =>
    constructor
    · simp only [App.answer, reduceCtorEq, ite_false]
      rw [show a.shown = b.refresh.1.shown from by rw [refresh_shown, h]]
      exact diff_sound _ _
    · intro _; simp [App.answer, App.Drawn]

theorem answer_nothing (a b : App) (h : Same a b) (cmds : List Cmd) (pr : Bool) (ho : Option Path) :
    Sound a (b.answer .nothing cmds pr ho) := by
  constructor
  · simp [App.answer, Patch.apply, h.1]
  · intro hd; simp only [App.answer, ite_true, App.Drawn] at *; rw [h.1, hd, h.2.2]

theorem Same.rfl (a : App) : Same a a := ⟨Eq.refl _, Eq.refl _, Eq.refl _⟩

/-- What the shell is to measure is no part of the change. -/
theorem Sound.reading {a : App} {r : App × Answer} (h : Sound a r) (x : Option Path) : Sound a (r.1, { r.2 with reading := x }) := ⟨h.1, h.2⟩

theorem choose_sound (a b : App) (h : Same a b) (p : Path) (pr : Bool) : Sound a (b.choose p pr) := by
  unfold App.choose
  dsimp only
  split
  · exact answer_nothing a b h _ _ _
  · refine .reading ?_ _
    refine answer_again a _ ?_ .page (by simp) _ _ _
    rw [← h.1]; exact acts_shown _ _ _ _

theorem page_drawn (b : App) (cmds : List Cmd) (pr : Bool) (ho : Option Path) : (b.answer .page cmds pr ho).1.Drawn := by
  simp [App.answer, App.Drawn]

theorem start_drawn : App.Drawn {} := by unfold App.Drawn; simp [dress, dresses, Attr.isHide, Lamp.attrs, Lamp.lights, Lamp.into, Attr.place?, Attr.line?]

-- the proofs below only compare what a message changes; none of them looks into these
attribute [local irreducible] dress App.answer App.refresh App.choose diff

theorem closePanel_shown (a : App) : a.closePanel.shown = a.shown := by
  unfold App.closePanel App.clearPanel; split <;> rfl

theorem press_sound (a b : App) (h : Same a b) (p : Path) (k : String) (pl : Bool) : Sound a (b.press p k pl) := by
  unfold App.press
  dsimp only
  repeat' split
  all_goals first
    | exact answer_nothing a b h _ _ _
    | (refine answer_again a _ ?_ .page (by simp) _ _ _; first | exact h.1 | exact (closePanel_shown b).trans h.1)
    | (refine answer_again a _ ?_ .marks (by simp) _ _ _; exact h.1)
    | exact choose_sound a b h _ _

/-- 題名: どの状態でどんな出来事が起きても、差し替えの指示は画面を新しい状態のページに変え、印も付いている

変数:
* `a` — 出来事の前のページの状態
* `m` — ブラウザーから届いた出来事 -/
theorem update_sound (a : App) (m : Msg) : Sound a (update a m) := by
  cases m with
  | click p => exact choose_sound a a (.rfl a) p false
  | key p k pl => exact press_sound a { a with aim := none } (.rfl a) p k pl
  | _ =>
    simp only [update, App.lookTo]
    repeat' split
    all_goals first
      | (refine answer_nothing a _ ?_ _ _ _; exact .rfl a)
      | (refine answer_again a _ ?_ .page (by simp) _ _ _; first | rfl | exact act_shown a _ _)
      | (refine answer_again a _ ?_ .marks (by simp) _ _ _; rfl)

/-- The states the page can be in: what the messages of the browser lead to from the start. -/
inductive Reachable : App → Prop
  | start : Reachable {}
  | step (a : App) (m : Msg) : Reachable a → Reachable (update a m).1

theorem reachable_drawn (a : App) (h : Reachable a) : a.Drawn := by
  induction h with
  | start => exact start_drawn
  | step a m _ ih => exact (update_sound a m).2 ih

end Flowtract.Viewer
