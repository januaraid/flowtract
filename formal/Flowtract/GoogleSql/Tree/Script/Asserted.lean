import Flowtract.GoogleSql.Tree.Script.Answers

/-!
# Flowtract.GoogleSql.Tree.Script.Asserted — a script with checks before and after it

Flowtract asks declared keys before the first statement of a script and after the last one, by ASSERTs of its own (`Scope.firstChecks`, `Scope.lastChecks`). An ASSERT changes nothing, so where the whole list cannot
fail, every run of the statements between them is a run of the whole list and leaves the same tables (`Script.Lives.between`); where they can fail, the whole list can.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 並び `all` が、`cs` の前と後に ASSERT だけを加えたものであること。`k` は、前に加えた文の数。 -/
def Asserted (k : Nat) (cs all : List Command) : Prop := ∃ a b, all = a ++ (cs ++ b) ∧ a.length = k ∧ ∀ c ∈ a ++ b, ∃ q, c = .assert q

theorem Asserted.same (cs : List Command) : Asserted 0 cs cs := ⟨[], [], by simp, rfl, nofun⟩

/-- A check of a key is no part of the statement behind it. -/
theorem Asserted.none_beside {k : Nat} {cs all : List Command} (h : Asserted k cs all) (hc : ∀ c ∈ cs, c.isBeside = false) : ∀ c ∈ all, c.isBeside = false := by
  obtain ⟨a, b, rfl, -, hq⟩ := h
  intro c hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨q, rfl⟩ := hq c (List.mem_append_left _ hx); rfl
  · rcases List.mem_append.1 hx with hx | hx
    · exact hc c hx
    · obtain ⟨q, rfl⟩ := hq c (List.mem_append_right _ hx); rfl

open Core (Err)

variable {E : String → Option Bool} {S : Meaning → Tables}

theorem Step.Ev.assert {M : Meaning} {T : Tables} {st st' : State} {q : Stmt} (h : Step.Ev M E T st (.assert q) (.ok st')) : st' = st := by
  cases h with
  | run _ h => rfl
  | keep h => cases h

theorem Script.Ev.append {l r : List (Meaning × Command)} {st st' : State} {res : State × Option Err} (h : Script.Ev E S st l (st', none)) (hr : Script.Ev E S st' r res) : Script.Ev E S st (l ++ r) res := by
  generalize e : (st', (none : Option Err)) = o at h
  induction h with
  | done => cases e; exact hr
  | next h1 _ ih => exact .next h1 (ih e)
  | stop => cases e

theorem Script.Ev.stopped {l : List (Meaning × Command)} (r : List (Meaning × Command)) {st st' : State} {e : Err} (h : Script.Ev E S st l (st', some e)) : Script.Ev E S st (l ++ r) (st', some e) := by
  generalize e : (st', some e) = o at h ⊢
  induction h with
  | done => cases e
  | next h1 _ ih => exact .next h1 (ih e)
  | stop h1 => exact .stop h1

theorem Script.Ev.split {r : List (Meaning × Command)} : ∀ {l : List (Meaning × Command)} {st st' : State}, Script.Ev E S st (l ++ r) (st', none) → ∃ st1, Script.Ev E S st l (st1, none) ∧ Script.Ev E S st1 r (st', none)
  | [], _, _, h => ⟨_, .done, h⟩
  | _ :: _, _, _, h => by
    cases h with
    | next h1 h2 => obtain ⟨st1, h3, h4⟩ := h2.split; exact ⟨st1, .next h1 h3, h4⟩

theorem Script.Ev.asserts : ∀ {l : List (Meaning × Command)} {st st' : State}, (∀ x ∈ l, ∃ q, x.2 = .assert q) → Script.Ev E S st l (st', none) → st' = st
  | [], _, _, _, h => by cases h; rfl
  | x :: l, _, _, hl, h => by
    cases h with
    | next h1 h2 =>
      obtain ⟨q, e⟩ := hl _ List.mem_cons_self
      cases (show _ = Command.assert q from e)
      cases h1.assert
      exact h2.asserts fun y hy => hl y (.tail _ hy)

/-- What the whole list leaves, the statements between the checks leave. -/
theorem Script.Ev.inner {a l b : List (Meaning × Command)} {st st' : State} (ha : ∀ x ∈ a ++ b, ∃ q, x.2 = .assert q) (h : Script.Ev E S st (a ++ (l ++ b)) (st', none)) : Script.Ev E S st l (st', none) := by
  obtain ⟨st1, h1, h2⟩ := h.split
  obtain ⟨st2, h3, h4⟩ := h2.split
  cases h1.asserts fun x hx => ha x (List.mem_append_left _ hx)
  cases h4.asserts fun x hx => ha x (List.mem_append_right _ hx)
  exact h3

/-- ASSERTs that have an outcome wherever the script comes to them go through or fail, and change nothing. -/
theorem Script.Lives.asserts {st : State} : ∀ {l : List (Meaning × Command)}, (∀ x ∈ l, ∃ q, x.2 = .assert q) → Script.Lives E S st l → Script.Ev E S st l (st, none) ∨ ∃ st' e, Script.Ev E S st l (st', some e)
  | [], _, _ => .inl .done
  | (M, c) :: l, hl, h => by
    obtain ⟨q, rfl⟩ := hl _ List.mem_cons_self
    obtain ⟨res, h1⟩ := h [] l M _ st rfl .done
    cases res with
    | error e => exact .inr ⟨_, _, .stop h1⟩
    | ok st1 =>
      cases h1.assert
      exact (asserts (fun x hx => hl x (.tail _ hx)) fun b a M' c' st' e hb => h ((M, _) :: b) a M' c' st' (e ▸ rfl) (.next h1 hb)).imp (.next h1) fun ⟨st', e, h2⟩ => ⟨st', e, .next h1 h2⟩

/-- 題名: 前と後に ASSERT だけを加えた並びに、途中のどこでも次の文に結果があり、並びが失敗しえないなら、間の文のどの普通に終わる実行も、並び全体の、同じ状態を残す実行であり、間の文は、失敗しえず、許される結果の無い問い合わせにも着かない

変数:
* `a` — 前に加えた ASSERT
* `l` — 間の文
* `b` — 後に加えた ASSERT
* `st` — 始まりの状態
* `res` — 間の文の後の状態と、エラーで終わったときはそのエラー -/
theorem Script.Lives.between {a l b : List (Meaning × Command)} {st : State} (h : Script.Lives E S st (a ++ (l ++ b))) (ha : ∀ x ∈ a ++ b, ∃ q, x.2 = .assert q)
    (safe : ∀ st' e, ¬ Script.Ev E S st (a ++ (l ++ b)) (st', some e)) :
    (∀ st', Script.Ev E S st l (st', none) → Script.Ev E S st (a ++ (l ++ b)) (st', none)) ∧ (∀ st' e, ¬ Script.Ev E S st l (st', some e)) ∧ ¬ Script.Stuck E S st l := by
  have first : Script.Ev E S st a (st, none) := by
    refine (Script.Lives.asserts (fun x hx => ha x (List.mem_append_left _ hx)) fun b' a' M c st' e hb => h b' (a' ++ (l ++ b)) M c st' (by rw [e]; simp) hb).resolve_right ?_
    rintro ⟨st', e, h1⟩
    exact safe st' e (h1.stopped _)
  refine ⟨fun st' h1 => first.append (h1.append ?_), fun st' e h1 => safe st' e (first.append (h1.stopped _)), Script.Lives.free fun b' a' M c st' e hb => h (a ++ b') (a' ++ b) M c st' (by rw [e]; simp) (first.append hb)⟩
  refine (Script.Lives.asserts (fun x hx => ha x (List.mem_append_right _ hx)) fun b' a' M c st2 e hb => h (a ++ (l ++ b')) a' M c st2 (by rw [e]; simp) (first.append (h1.append hb))).resolve_right ?_
  rintro ⟨st2, e, h2⟩
  exact safe st2 e (first.append (h1.append h2))

theorem zip_short {α β : Type} : ∀ (l : List α) (r : List β), l.zip r = (l.take r.length).zip r
  | [], _ => by simp
  | _ :: _, [] => rfl
  | x :: l, y :: r => by rw [List.length_cons, List.take_succ_cons, List.zip_cons_cons, List.zip_cons_cons, zip_short l r]

/-- The list with its meanings, cut at the checks. -/
theorem Asserted.cut {k : Nat} {cs all : List Command} (h : Asserted k cs all) {Ms : List Meaning} (hl : Ms.length = all.length) :
    ∃ a b, Ms.zip all = a ++ ((Ms.drop k).zip cs ++ b) ∧ (∀ x ∈ a ++ b, ∃ q, x.2 = .assert q) ∧ cs.length ≤ (Ms.drop k).length := by
  obtain ⟨a, b, rfl, rfl, hc⟩ := h
  have e : Ms = Ms.take a.length ++ ((Ms.drop a.length).take cs.length ++ (Ms.drop a.length).drop cs.length) := by rw [List.take_append_drop, List.take_append_drop]
  simp only [List.length_append] at hl
  refine ⟨(Ms.take a.length).zip a, ((Ms.drop a.length).drop cs.length).zip b, ?_, fun x hx => ?_, by simp; omega⟩
  · conv => lhs; rw [e]
    rw [List.zip_append (by simp; omega), List.zip_append (by simp; omega), zip_short (Ms.drop a.length) cs]
  · refine hc _ ((List.mem_append.1 hx).elim (fun hx => List.mem_append_left _ (List.of_mem_zip hx).2) fun hx => List.mem_append_right _ (List.of_mem_zip hx).2)

end Flowtract.GoogleSql.Tree
