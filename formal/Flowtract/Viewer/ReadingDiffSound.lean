import Flowtract.Viewer.Operations
import Flowtract.Viewer.Screen

/-!
# Flowtract.Viewer.ReadingDiffSound — that a comparison of two readings leaves nothing out and marks what differs

First for any two lists (`beside`, `together`), then for the lines and parts of a reading, then for the elements of the page.
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)

section
variable {α : Type} (fit : α → α → Nat)

@[simp] theorem olds_nil : olds ([] : List (Step α)) = [] := rfl
@[simp] theorem news_nil : news ([] : List (Step α)) = [] := rfl
@[simp] theorem olds_cons (s : Step α) (ss) : olds (s :: ss) = s.old?.toList ++ olds ss := by cases s <;> rfl
@[simp] theorem news_cons (s : Step α) (ss) : news (s :: ss) = s.new?.toList ++ news ss := by cases s <;> rfl
theorem olds_append (xs ys : List (Step α)) : olds (xs ++ ys) = olds xs ++ olds ys := by simp [olds]
theorem news_append (xs ys : List (Step α)) : news (xs ++ ys) = news xs ++ news ys := by simp [news]

/-- What is claimed of a way through `as` and `bs`: it has both lists in full, its number is what it gains, no pair in it is
without any fit, and no other way gains more. -/
structure Good (as bs : List α) (w : Best α) : Prop where
  olds : olds w.2 = as
  news : news w.2 = bs
  gain : w.1 = gain fit w.2
  fits : ∀ a b, .both a b ∈ w.2 → 0 < fit a b
  best : ∀ ss : List (Step α), Viewer.olds ss = as → Viewer.news ss = bs → Viewer.gain fit ss ≤ w.1

/-- The entries of a row of ways: one for every end of the new list, from the whole list on. -/
inductive Row (as : List α) : List α → List (Best α) → Prop
  | nil (w : Best α) : Good fit as [] w → Row as [] [w]
  | cons (b : α) (bs : List α) (w : Best α) (r : List (Best α)) : Good fit as (b :: bs) w → Row as bs r → Row as (b :: bs) (w :: r)

variable {fit}

theorem Row.head {as bs : List α} {r : List (Best α)} (h : Row fit as bs r) : Good fit as bs (r.headD (0, [])) := by cases h <;> assumption

theorem gain_new : ∀ ss : List (Step α), Viewer.olds ss = [] → Viewer.gain fit ss = 0
  | [], _ => rfl
  | .new b :: ss, h => by simpa [Viewer.gain] using gain_new ss (by simpa [Step.old?] using h)
  | .both a b :: ss, h => by simp [Step.old?] at h
  | .old a :: ss, h => by simp [Step.old?] at h

theorem bare_row : ∀ bs : List α, Row fit [] bs (bare bs)
  | [] => .nil _ ⟨rfl, rfl, rfl, by simp, fun ss h _ => by simp [gain_new ss h]⟩
  | b :: bs => by
    have ih := bare_row bs
    have g := ih.head
    refine .cons _ _ _ _ ⟨g.olds, congrArg (b :: ·) g.news, ?_, ?_, fun ss h _ => by simp [gain_new ss h]⟩ ih
    · simp only [Viewer.gain]; rw [gain_new _ g.olds]
    · intro x y h; exact g.fits x y (by simpa using h)

theorem better_or (x y : Best α) : (better x y = x ∧ y.1 ≤ x.1) ∨ (better x y = y ∧ x.1 ≤ y.1) := by
  unfold better; split
  · exact .inr ⟨rfl, by omega⟩
  · exact .inl ⟨rfl, by omega⟩

/-- An old element in front, with nothing of the new list left. -/
theorem good_old {as : List α} {w : Best α} (a : α) (g : Good fit as [] w) : Good fit (a :: as) [] (w.1, .old a :: w.2) := by
  refine ⟨by simp [Step.old?, g.olds], by simp [Step.new?, g.news], g.gain, fun x y h => g.fits x y (by simpa using h), fun ss h1 h2 => ?_⟩
  cases ss with
  | nil => simp at h1
  | cons s ss =>
    cases s with
    | old x => exact g.best ss (List.cons.inj (show x :: Viewer.olds ss = a :: as from h1)).2 h2
    | both x y => simp [Step.new?] at h2
    | new y => simp [Step.new?] at h2

theorem good_next {as bs : List α} {a b : α} {d r e : Best α} (gd : Good fit as bs d) (gr : Good fit (a :: as) bs r) (ge : Good fit as (b :: bs) e) :
    let apart := better (e.1, .old a :: e.2) (r.1, .new b :: r.2)
    Good fit (a :: as) (b :: bs) (if fit a b = 0 then apart else better (d.1 + fit a b, .both a b :: d.2) apart) := by
  intro apart
  have hr : d.1 ≤ r.1 := by
    have := gr.best (.old a :: d.2) (by simp [Step.old?, gd.olds]) (by simp [Step.new?, gd.news])
    simpa [Viewer.gain, ← gd.gain] using this
  have ha : r.1 ≤ apart.1 ∧ e.1 ≤ apart.1 ∧ Viewer.olds apart.2 = a :: as ∧ Viewer.news apart.2 = b :: bs ∧ apart.1 = Viewer.gain fit apart.2 ∧
      ∀ x y, .both x y ∈ apart.2 → 0 < fit x y := by
    rcases better_or (e.1, .old a :: e.2) (r.1, .new b :: r.2) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> dsimp only at h' <;> simp only [apart, h]
    · exact ⟨h', Nat.le_refl _, by simp [Step.old?, ge.olds], by simp [Step.new?, ge.news], ge.gain, fun x y hm => ge.fits x y (by simpa using hm)⟩
    · exact ⟨Nat.le_refl _, h', by simp [Step.old?, gr.olds], by simp [Step.new?, gr.news], gr.gain, fun x y hm => gr.fits x y (by simpa using hm)⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ha
  have key : ∀ w : Best α, apart.1 ≤ w.1 → d.1 + fit a b ≤ w.1 → ∀ ss : List (Step α), Viewer.olds ss = a :: as → Viewer.news ss = b :: bs → Viewer.gain fit ss ≤ w.1 := by
    intro w hw hw' ss ho hn
    cases ss with
    | nil => simp at ho
    | cons s ss =>
      cases s with
      | both x y =>
        simp only [olds_cons, news_cons, Step.old?, Step.new?, Option.toList_some, List.cons_append, List.nil_append, List.cons.injEq] at ho hn
        have := gd.best ss ho.2 hn.2
        simp only [Viewer.gain, ho.1, hn.1]; omega
      | old x =>
        simp only [olds_cons, news_cons, Step.old?, Step.new?, Option.toList_some, Option.toList_none, List.cons_append, List.nil_append, List.cons.injEq] at ho hn
        have := ge.best ss ho.2 hn
        simp only [Viewer.gain]; omega
      | new y =>
        simp only [olds_cons, news_cons, Step.old?, Step.new?, Option.toList_some, Option.toList_none, List.cons_append, List.nil_append, List.cons.injEq] at ho hn
        have := gr.best ss ho hn.2
        simp only [Viewer.gain]; omega
  split
  · rename_i h0
    exact ⟨h3, h4, h5, h6, key _ (Nat.le_refl _) (by omega)⟩
  · rename_i h0
    rcases better_or (d.1 + fit a b, .both a b :: d.2) apart with ⟨h, h'⟩ | ⟨h, h'⟩ <;> dsimp only at h' <;> rw [h]
    · refine ⟨by simp [Step.old?, gd.olds], by simp [Step.new?, gd.news], by simp only [Viewer.gain, ← gd.gain]; omega, fun x y hm => ?_, key _ h' (Nat.le_refl _)⟩
      rcases List.mem_cons.mp hm with hm | hm
      · cases hm; omega
      · exact gd.fits x y hm
    · exact ⟨h3, h4, h5, h6, key _ (Nat.le_refl _) h'⟩

theorem lay_row (a : α) {as : List α} : ∀ {bs : List α} {r : List (Best α)}, Row fit as bs r → Row fit (a :: as) bs (lay fit a bs r)
  | _, _, .nil w h => .nil _ (good_old a h)
  | _, _, .cons b bs w r h hr => by
    have ih := lay_row a hr
    exact .cons _ _ _ _ (good_next hr.head ih.head h) ih

theorem ways_row (as bs : List α) : Row fit as bs (ways fit as bs) := by
  induction as with
  | nil => exact bare_row bs
  | cons a as ih => exact lay_row a ih

variable (fit)

theorem beside_good (as bs : List α) : Good fit as bs (beside fit as bs) := (ways_row as bs).head

variable [DecidableEq α]

theorem common_spec : ∀ as bs : List α, (common as bs).1 ++ (common as bs).2.1 = as ∧ (common as bs).1 ++ (common as bs).2.2 = bs
  | [], bs => by simp [common]
  | a :: as, [] => by simp [common]
  | a :: as, b :: bs => by
    unfold common; split
    · rename_i h; subst h; simp [common_spec as bs]
    · simp

theorem common_self : ∀ as : List α, common as as = (as, [], [])
  | [] => rfl
  | a :: as => by simp [common, common_self as]

omit [DecidableEq α] in
theorem olds_same (as : List α) : olds (as.map fun a => .both a a) = as := by induction as <;> simp_all [Step.old?]
omit [DecidableEq α] in
theorem news_same (as : List α) : news (as.map fun a => .both a a) = as := by induction as <;> simp_all [Step.new?]

theorem split_spec (as bs : List α) :
    (split as bs).1.1 ++ ((split as bs).2.1 ++ (split as bs).1.2.reverse) = as ∧
    (split as bs).1.1 ++ ((split as bs).2.2 ++ (split as bs).1.2.reverse) = bs := by
  have h1 := common_spec as bs
  have h2 := common_spec (common as bs).2.1.reverse (common as bs).2.2.reverse
  unfold split; dsimp only
  rw [← List.reverse_append, ← List.reverse_append, h2.1, h2.2, List.reverse_reverse, List.reverse_reverse]
  exact h1

omit [DecidableEq α] in
theorem all_old (as : List α) : olds (as.map Step.old) = as ∧ news (as.map Step.old) = [] := by induction as <;> simp_all [Step.old?, Step.new?]
omit [DecidableEq α] in
theorem all_new (as : List α) : olds (as.map Step.new) = [] ∧ news (as.map Step.new) = as := by induction as <;> simp_all [Step.old?, Step.new?]

theorem together_sides (best : Bool) (as bs : List α) : olds (together fit best as bs) = as ∧ news (together fit best as bs) = bs := by
  have h := split_spec as bs
  have g := beside_good fit (split as bs).2.1 (split as bs).2.2
  unfold together; dsimp only
  cases best
  rotate_left
  · simp only [ite_true, olds_append, news_append, olds_same, news_same, g.olds, g.news]; exact h
  · simp only [Bool.false_eq_true, ite_false, olds_append, news_append, olds_same, news_same, (all_old _).1, (all_old _).2, (all_new _).1, (all_new _).2,
      List.append_nil, List.nil_append]; exact h

/-- What stands beside each other is alike or fits. -/
theorem together_fits (best : Bool) (as bs : List α) (x y : α) (h : .both x y ∈ together fit best as bs) : x = y ∨ 0 < fit x y := by
  have g := beside_good fit (split as bs).2.1 (split as bs).2.2
  unfold together at h; dsimp only at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h; exact .inl rfl
  · rcases List.mem_append.mp h with h | h
    · revert h
      cases best
      rotate_left
      · intro h; exact .inr (g.fits x y h)
      · intro h
        rcases List.mem_append.mp h with h | h <;> (obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h)
    · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h; exact .inl rfl

/-- A list beside itself: every element beside itself. -/
theorem together_self (best : Bool) (as : List α) : together fit best as as = as.map fun a => .both a a := by
  cases best <;> simp [together, split, common_self, beside, ways, bare]

omit [DecidableEq α] in
theorem order_sides : ∀ as bs : List α, olds (inOrder as bs) = as ∧ news (inOrder as bs) = bs
  | [], bs => by simp [inOrder, all_new]
  | a :: as, [] => by simp only [inOrder, (all_old (a :: as)).1, (all_old (a :: as)).2, List.map_nil, List.append_nil, and_self]
  | a :: as, b :: bs => by simp [inOrder, Step.old?, Step.new?, order_sides as bs]

omit [DecidableEq α] in
/-- What is laid between the elements that stand beside each other already leaves both lists whole. -/
theorem between_sides (lay : List α → List α → List (Step α)) (hl : ∀ as bs, olds (lay as bs) = as ∧ news (lay as bs) = bs) :
    ∀ (ss : List (Step α)) (o n : List α), olds (between lay ss o n) = o.reverse ++ olds ss ∧ news (between lay ss o n) = n.reverse ++ news ss
  | [], o, n => by simp [between, hl]
  | .both a b :: ss, o, n => by
    obtain ⟨h1, h2⟩ := between_sides lay hl ss [] []
    simp [between, olds_append, news_append, hl, h1, h2, Step.old?, Step.new?]
  | .old a :: ss, o, n => by simp [between, between_sides lay hl ss, Step.old?, Step.new?]
  | .new b :: ss, o, n => by simp [between, between_sides lay hl ss, Step.old?, Step.new?]

omit [DecidableEq α] in
theorem between_same (lay : List α → List α → List (Step α)) (h : lay [] [] = []) :
    ∀ as : List α, between lay (as.map fun a => .both a a) [] [] = as.map fun a => .both a a
  | [] => by simp [between, h]
  | a :: as => by simp [between, h, between_same lay h as]

/-- Elements both lists have in the same order give a way that gains at least as many pairs. -/
theorem sublists_way {l as : List α} (h : l.Sublist as) : ∀ bs : List α, l.Sublist bs →
    ∃ ss : List (Step α), olds ss = as ∧ news ss = bs ∧ l.length ≤ gain (fun a b => if a = b then 1 else 0) ss := by
  have more : ∀ (bs : List α) (ss : List (Step α)), gain (fun a b => if a = b then 1 else 0) (bs.map Step.new ++ ss) = gain (fun a b => if a = b then 1 else 0) ss := by
    intro bs ss; induction bs <;> simp_all [gain]
  induction h with
  | slnil => intro bs _; exact ⟨bs.map .new, (all_new bs).1, (all_new bs).2, by simp⟩
  | cons a _ ih =>
    intro bs hb
    obtain ⟨ss, h1, h2, h3⟩ := ih bs hb
    exact ⟨.old a :: ss, by simp [Step.old?, h1], by simp [Step.new?, h2], by simpa [gain] using h3⟩
  | cons_cons a _ ih =>
    intro bs hb
    obtain ⟨r1, r2, rfl, hm, hs⟩ := List.cons_sublist_iff.mp hb
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hm
    obtain ⟨ss, h1, h2, h3⟩ := ih r2 hs
    refine ⟨s.map .new ++ .both a a :: (t.map .new ++ ss), ?_, ?_, ?_⟩
    · simp [olds_append, Step.old?, (all_new s).1, (all_new t).1, h1]
    · simp [news_append, Step.new?, (all_new s).2, (all_new t).2, h2]
    · simp only [more, gain, ite_true, List.length_cons]; omega

/-- What two lists have in common is in what they begin with alike and in the rest. -/
theorem common_most : ∀ (as bs l : List α), l.Sublist as → l.Sublist bs →
    ∃ m : List α, m.Sublist (common as bs).2.1 ∧ m.Sublist (common as bs).2.2 ∧ l.length ≤ (common as bs).1.length + m.length
  | [], bs, l, h1, h2 => ⟨l, by simpa [common] using h1, by simpa [common] using h2, Nat.le_add_left _ _⟩
  | a :: as, [], l, h1, h2 => ⟨l, by simpa [common] using h1, by simpa [common] using h2, Nat.le_add_left _ _⟩
  | a :: as, b :: bs, l, h1, h2 => by
    unfold common; split
    · obtain ⟨m, h3, h4, h5⟩ := common_most as bs l.tail h1.tail h2.tail
      exact ⟨m, h3, h4, by simp only [List.length_tail] at h5; simp only [List.length_cons]; omega⟩
    · exact ⟨l, h1, h2, Nat.le_add_left _ _⟩

omit [DecidableEq α] in
theorem gain_append (xs ys : List (Step α)) : gain fit (xs ++ ys) = gain fit xs + gain fit ys := by
  induction xs with
  | nil => simp [gain]
  | cons x xs ih => cases x <;> simp [gain, ih, Nat.add_assoc]

theorem gain_same (as : List α) : gain (fun a b => if a = b then 1 else 0) (as.map fun a => .both a a) = as.length := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, gain, ite_true, ih, List.length_cons]; omega

/-- Nothing both lists have in the same order is longer than what stands beside each other. -/
theorem together_most {as bs l : List α} (h1 : l.Sublist as) (h2 : l.Sublist bs) :
    l.length ≤ gain (fun a b => if a = b then 1 else 0) (together (fun a b => if a = b then 1 else 0) true as bs) := by
  obtain ⟨m, h3, h4, h5⟩ := common_most as bs l h1 h2
  obtain ⟨n, h6, h7, h8⟩ := common_most _ _ m.reverse h3.reverse h4.reverse
  obtain ⟨ss, ho, hn, hg⟩ := sublists_way h6.reverse _ h7.reverse
  have g := beside_good (fun a b : α => if a = b then 1 else 0) (split as bs).2.1 (split as bs).2.2
  have hb := g.best ss ho hn
  unfold together; dsimp only
  rw [gain_append, gain_append, gain_same, gain_same]
  simp only [ite_true, ← g.gain, List.length_reverse] at h8 hg ⊢
  have e1 : (split as bs).1.1 = (common as bs).1 := rfl
  have e2 : (split as bs).1.2 = (common (common as bs).2.1.reverse (common as bs).2.2.reverse).1 := rfl
  rw [e1, e2]; omega

end

/-! ## The parts of two lines -/

/-- 意味: 印の無い部分だけを、順に並べたもの。 -/
def unmarked (xs : List (Bool × String)) : List String := (xs.filter (!·.1)).map (·.2)

theorem parts_of (ss : List (Step String)) (h : ∀ x y, .both x y ∈ ss → x = y) :
    let o := ss.filterMap (fun | .both x _ => some (false, x) | .old x => some (true, x) | .new _ => none : Step String → Option (Bool × String))
    let n := ss.filterMap (fun | .both _ y => some (false, y) | .old _ => none | .new y => some (true, y) : Step String → Option (Bool × String))
    o.map (·.2) = olds ss ∧ n.map (·.2) = news ss ∧ unmarked o = unmarked n ∧ (unmarked o).length = gain fitPart ss := by
  induction ss with
  | nil => simp [unmarked, gain]
  | cons s ss ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih fun x y hm => h x y (List.mem_cons_of_mem _ hm)
    intro o n
    cases s with
    | both x y =>
      have := h x y (.head _); subst this
      exact ⟨congrArg (x :: ·) h1, congrArg (x :: ·) h2, congrArg (x :: ·) h3, (congrArg (· + 1) h4).trans (by simp [gain, fitPart, Nat.add_comm])⟩
    | old x => exact ⟨congrArg (x :: ·) h1, h2, h3, h4⟩
    | new y => exact ⟨h1, congrArg (y :: ·) h2, h3, h4⟩

theorem side_parts (best : Bool) (a b : Line) : (oldParts best a b).map (·.2) = a.parts ∧ (newParts best a b).map (·.2) = b.parts ∧
    unmarked (oldParts best a b) = unmarked (newParts best a b) ∧
    (unmarked (oldParts best a b)).length = gain fitPart (together fitPart best a.parts b.parts) := by
  have g := together_sides fitPart best a.parts b.parts
  have := parts_of (together fitPart best a.parts b.parts) fun x y hm => by
    rcases together_fits fitPart best _ _ x y hm with h | h
    · exact h
    · unfold fitPart at h; split at h
      · assumption
      · omega
  rw [g.1, g.2] at this
  exact this

theorem runs_text : ∀ xs : List (Bool × String), String.join ((runs xs).map (·.2)) = String.join (xs.map (·.2)) ∧
    String.join (unmarked (runs xs)) = String.join (unmarked xs)
  | [] => ⟨rfl, rfl⟩
  | (m, s) :: xs => by
    obtain ⟨h1, h2⟩ := runs_text xs
    unfold runs; split
    · rename_i n t ys hr
      rw [hr] at h1 h2
      simp only [unmarked] at h2 ⊢
      split
      · rename_i hm; subst hm
        cases m <;> simp_all [String.join_cons, String.append_assoc]
      · cases m <;> cases n <;> simp_all [String.join_cons]
    · rename_i hr
      rw [hr] at h1 h2
      simp only [unmarked] at h2 ⊢
      cases m <;> simp_all [String.join_cons]

/-! ## The elements of a row -/

mutual
/-- 意味: 消えた所と加わった所の印（HTML の del と ins）の中のものを除いた、ページの部分の文字を、順につないだもの。 -/
def Node.clear : Node → String
  | .text s => s
  | .el t _ _ ks => if t == .del || t == .ins then "" else Node.clears ks
  | .wait _ => ""
def Node.clears : List Node → String
  | [] => ""
  | k :: ks => k.clear ++ Node.clears ks
end

theorem marked_chars (t : Tag) (xs : List (Bool × String)) : Node.charss (markedParts t xs) = String.join (xs.map (·.2)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold markedParts at ih ⊢
    simp only [List.map_cons, Node.charss, ih, String.join_cons]; congr 1
    split <;> simp [el, Node.chars, Node.charss]

theorem marked_clear (t : Tag) (ht : t = .del ∨ t = .ins) (xs : List (Bool × String)) : Node.clears (markedParts t xs) = String.join (unmarked xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold markedParts unmarked at ih ⊢
    obtain ⟨m, s⟩ := x
    rcases ht with rfl | rfl <;> cases m <;> simp_all [Node.clears, Node.clear, el, String.join_cons]

theorem headEl_clear (s : String) : (headEl s).clear = s := by
  have out (acc : String) (rest : H) : Node.clears (headEl.out acc rest) = acc ++ Node.clears rest := by
    unfold headEl.out; split
    · next h => simp [h]
    · simp [Node.clears, Node.clear]
  have go : ∀ (cs : List Char) (acc : String), Node.clears (headEl.go cs acc) = acc ++ String.ofList cs := by
    intro cs
    induction cs with
    | nil => intro acc; simp [headEl.go, out, Node.clears]
    | cons c cs ih =>
      intro acc
      have e : acc ++ String.ofList (c :: cs) = acc ++ String.singleton c ++ String.ofList cs := by
        apply String.toList_inj.mp; simp
      unfold headEl.go; split
      · next h => subst h; rw [out, e]; simp [Node.clears, Node.clear, el, ih, String.append_assoc]
      · split
        · next h => subst h; rw [out, e]; simp [Node.clears, Node.clear, el, ih, String.append_assoc]
        · rw [ih, e]; congr 1
  simp only [headEl, el, Node.clear, go]; simp

theorem side_chars (t : Tag) (sign : String) (head : Bool) (l : Line) (xs : List (Bool × String)) :
    (sideLine t sign head l xs).chars = sign ++ l.head ++ String.join (xs.map (·.2)) := by
  unfold sideLine
  simp only [el, Node.chars, Node.charss, marked_chars, (runs_text xs).1, String.append_empty]
  split <;> simp [Node.chars, Node.charss, headEl_chars, String.append_assoc]

theorem side_clear (t : Tag) (ht : t = .del ∨ t = .ins) (sign : String) (head : Bool) (l : Line) (xs : List (Bool × String)) :
    (sideLine t sign head l xs).clear = sign ++ (if head then "" else l.head) ++ String.join (unmarked xs) := by
  unfold sideLine
  rcases ht with rfl | rfl <;> cases head <;>
    simp [el, Node.clear, Node.clears, marked_clear, (runs_text xs).2, headEl_clear, String.append_assoc]

theorem row_same {best : Bool} {a b : Line} (h : a.text = b.text) :
    rowEl best (.both a b) = el .div [headEl a.head, el .span [.text (String.join a.parts)] "rb"] "rl rsame" := by simp only [rowEl, h, ite_true]

theorem row_differs {best : Bool} {a b : Line} (h : a.text ≠ b.text) :
    Has (rowEl best (.both a b)) (sideLine .del OLDSIGN (a.head != b.head) a (oldParts best a b)) ∧
    Has (rowEl best (.both a b)) (sideLine .ins NEWSIGN (a.head != b.head) b (newParts best a b)) := by
  simp only [rowEl, h, ite_false]
  split
  · exact ⟨has_el (.head _) (has_el (.head _) has_self), has_el (.tail _ (.head _)) (has_el (.head _) has_self)⟩
  · exact ⟨has_el (.head _) (has_el (.head _) has_self), has_el (.tail _ (.head _)) (has_el (.head _) has_self)⟩

theorem row_seen (best : Bool) (s : Step Line) : Has (rowEl best s) (rowEl best s) := by
  refine .here _ ?_
  unfold rowEl; split
  · split
    · rfl
    · dsimp only; split <;> rfl
  · rfl
  · rfl

/-! ## What the page says -/

/-- 題名: 読み下しの比較には、前と後の読み下しのどの行も、元の順に、省かれずにある

意味: 比較の行から前の側だけを取り出すと前の読み下しに、後の側だけを取り出すと現在の読み下しになり、比較のどの行も見えている。

変数:
* `old` — 比較対象の読み下しの行
* `new` — 現在の読み下しの行 -/
theorem readings_beside (old new : List Line) :
    olds (rowsOf old new) = old ∧ news (rowsOf old new) = new ∧ ∀ s ∈ rowsOf old new, Has (readingDiff old new) (rowEl (fine old new) s) := by
  have hl : ∀ as bs, olds ((if fine old new then fun o n => (beside fitLine o n).2 else inOrder) as bs) = as ∧
      news ((if fine old new then fun o n => (beside fitLine o n).2 else inOrder) as bs) = bs := fun as bs => by
    split
    · exact ⟨(beside_good fitLine as bs).olds, (beside_good fitLine as bs).news⟩
    · exact order_sides as bs
  have h := between_sides _ hl (sameLines old new) [] []
  have g : olds (sameLines old new) = old ∧ news (sameLines old new) = new := together_sides _ _ _ _
  exact ⟨h.1.trans g.1, h.2.trans g.2, fun s hs => has_el (.tail _ (List.mem_append_right _ (List.mem_map_of_mem hs))) (row_seen _ s)⟩

/-- 題名: 比較の行では、前後で文字の同じ行は印なしで 1 度だけ、違う行は、前は「−」、後は「＋」の付いた側に、文のとおりに示す

変数:
* `best` — 違いを細かく探したか
* `s` — 比較の行
* `l` — その行の、前か後の読み下しの行 -/
theorem row_whole (best : Bool) (s : Step Line) (l : Line) :
    (s.old? = some l → ∃ e, Has (rowEl best s) e ∧ if s.new?.map Line.text = some l.text then e.chars = l.text else e.chars = OLDSIGN ++ l.text) ∧
    (s.new? = some l → ∃ e, Has (rowEl best s) e ∧ if s.old?.map Line.text = some l.text then e.chars = l.text else e.chars = NEWSIGN ++ l.text) := by
  have same : ∀ a b : Line, a.text = b.text → (rowEl best (.both a b)).chars = a.text := fun a b h => by
    rw [row_same h]
    simp [el, Node.chars, Node.charss, headEl_chars, Line.text]
  cases s with
  | both a b =>
    by_cases h : a.text = b.text
    · refine ⟨fun hl => ⟨_, row_seen _ _, ?_⟩, fun hl => ⟨_, row_seen _ _, ?_⟩⟩ <;>
        simp only [Step.old?, Step.new?, Option.some.injEq, Option.map_some] at hl ⊢ <;> subst hl
      · rw [ite_eq_left h.symm]; exact same _ _ h
      · rw [ite_eq_left h]; exact (same _ _ h).trans h
    · obtain ⟨h1, h2, _, _⟩ := side_parts best a b
      refine ⟨fun hl => ?_, fun hl => ?_⟩ <;> simp only [Step.old?, Step.new?, Option.some.injEq, Option.map_some] at hl ⊢ <;> subst hl
      · refine ⟨sideLine .del OLDSIGN (a.head != b.head) a (oldParts best a b), (row_differs h).1, ?_⟩
        · rw [ite_eq_right (Ne.symm h), side_chars, h1]; simp [Line.text, String.append_assoc]
      · refine ⟨sideLine .ins NEWSIGN (a.head != b.head) b (newParts best a b), (row_differs h).2, ?_⟩
        · rw [ite_eq_right h, side_chars, h2]; simp [Line.text, String.append_assoc]
  | old a =>
    refine ⟨fun hl => ?_, fun hl => by simp [Step.new?] at hl⟩
    simp only [Step.old?, Option.some.injEq] at hl; subst hl
    refine ⟨loneLine .del OLDSIGN a, has_el (.head _) (has_el (.head _) has_self), ?_⟩
    simp [Step.new?, loneLine, side_chars, Line.text, String.append_assoc]
  | new b =>
    refine ⟨fun hl => by simp [Step.old?] at hl, fun hl => ?_⟩
    simp only [Step.new?, Option.some.injEq] at hl; subst hl
    refine ⟨loneLine .ins NEWSIGN b, has_el (.tail _ (.head _)) (has_el (.head _) has_self), ?_⟩
    simp [Step.old?, loneLine, side_chars, Line.text, String.append_assoc]

/-- 題名: 変わった行で印の無い所だけを読むと、前と後は、行の符号のほか、1 文字も違わない

意味: 前と後で違う所には、どれも、消えた所か加わった所の印がある。

変数:
* `best` — 違いを細かく探したか
* `a` — 比較対象の行
* `b` — 並べて示した、現在の行 -/
theorem differences_marked (best : Bool) (a b : Line) (h : a.text ≠ b.text) :
    ∃ o n t, Has (rowEl best (.both a b)) o ∧ Has (rowEl best (.both a b)) n ∧ o.chars = OLDSIGN ++ a.text ∧ n.chars = NEWSIGN ++ b.text ∧
      o.clear = OLDSIGN ++ t ∧ n.clear = NEWSIGN ++ t := by
  obtain ⟨h1, h2, h3, _⟩ := side_parts best a b
  refine ⟨sideLine .del OLDSIGN (a.head != b.head) a (oldParts best a b), sideLine .ins NEWSIGN (a.head != b.head) b (newParts best a b),
    (if a.head != b.head then "" else a.head) ++ String.join (unmarked (oldParts best a b)), (row_differs h).1, (row_differs h).2, ?_, ?_, ?_, ?_⟩
  · refine (side_chars ..).trans ?_; rw [h1]; simp [Line.text, String.append_assoc]
  · refine (side_chars ..).trans ?_; rw [h2]; simp [Line.text, String.append_assoc]
  · refine (side_clear _ (.inl rfl) ..).trans ?_; simp [String.append_assoc]
  · refine (side_clear _ (.inr rfl) ..).trans ?_; rw [← h3]
    by_cases he : a.head = b.head <;> simp [he, String.append_assoc]

/-- 題名: 違いを細かく探した比較では、変わった行の中で印の無い部分は、両方に同じ順で現れる部分を取れるだけ取ったものである

意味: 前と後に同じ順で現れるどの部分の並びも、印の無い部分より多くはない。変わっていない所に、要らない印は付かない。違いが多すぎて細かく探さない比較では、範囲をまとめて示し、そう書く。

変数:
* `a` — 比較対象の行
* `b` — 並べて示した、現在の行
* `l` — 両方の行に、この順で現れる部分の並び -/
theorem marks_least (a b : Line) (l : List String) (h1 : l.Sublist a.parts) (h2 : l.Sublist b.parts) :
    l.length ≤ (unmarked (oldParts true a b)).length ∧ unmarked (oldParts true a b) = unmarked (newParts true a b) := by
  obtain ⟨_, _, h3, h4⟩ := side_parts true a b
  exact ⟨h4 ▸ together_most h1 h2, h3⟩

/-- 題名: 文が同じで、行の段だけが違うときは、その行に、そう書いてある

意味: 段とは、行の頭の字下げと点である。

変数:
* `best` — 違いを細かく探したか
* `a` — 比較対象の行
* `b` — 並べて示した、現在の行 -/
theorem level_said (best : Bool) (a b : Line) (h : a.parts = b.parts) (hh : a.head ≠ b.head) : Says (rowEl best (.both a b)) LEVEL := by
  have ht : a.text ≠ b.text := fun e => hh (by simpa only [Line.text, h, String.append_left_inj] using e)
  simp only [rowEl, ite_eq_right ht, ite_eq_left h]
  exact has_el (List.mem_append_right _ (.head _)) (has_el (.head _) (has_text _))

/-- 題名: 違いが多すぎて細かく探さなかったときは、読み下しの比較にそう書く

意味: 細かく探さない比較では、変わった行を順に並べ、違いのある範囲をまとめて示す。

変数:
* `old` — 比較対象の読み下しの行
* `new` — 現在の読み下しの行 -/
theorem coarse_said (old new : List Line) (h : fine old new = false) : Says (readingDiff old new) COARSE := by
  have hk : el .p [.text COARSE] "fh" ∈ when (!fine old new) [el .p [.text COARSE] "fh"] := by rw [h]; exact .head _
  exact has_el (.tail _ (List.mem_append_left _ hk)) (has_el (.head _) (has_text _))

/-- 題名: 同じ読み下しどうしを比べると、どの行にも印は付かない

変数:
* `xs` — 読み下しの行 -/
theorem same_unmarked (xs : List Line) : rowsOf xs xs = xs.map fun l => .both l l := by
  unfold rowsOf sameLines; dsimp only
  rw [together_self]
  exact between_same _ (by split <;> rfl) xs

end Flowtract.Viewer
