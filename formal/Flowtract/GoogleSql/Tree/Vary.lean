import Flowtract.GoogleSql.Core.Permitted

/-!
# Flowtract.GoogleSql.Tree.Vary — worlds in which a call answers like another call

The meaning of a tree says of an external call only that *some* permitted answer comes back; the
core numbers the calls by their place in the plan. To find a run of the core for an evaluation of
the tree, the answers have to be handed to the places. This file shows that this is possible
without leaving the declared contracts (`World.Varies.conforms`), and that worlds chosen for the
parts of a plan can be put together (`World.glue`), because a plan asks the world only at places
below its own (`Rel.den_agree`).
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: `w'` のどの呼び出しも、`w` の、同じノードのどこかの呼び出しと同じ答えをすること。環境は同じ。 -/
structure World.Varies (w w' : World) : Prop where
  env : w'.env = w.env
  ext : ∀ s f a, ∃ s' : Site, s'.node = s.node ∧ w'.ext s f a = w.ext s' f a

theorem World.Varies.refl (w : World) : w.Varies w := ⟨rfl, fun s _ _ => ⟨s, rfl, rfl⟩⟩

/-- **Such a world keeps every contract**: a contract speaks of a call by its node only.

意味: 呼び出しの答えを、同じノードの中で入れ替えても、契約は守られたままである。 -/
theorem World.Varies.conforms {w w' : World} (h : w.Varies w') {cs : List Contract} (hw : w.Conforms cs) :
    w'.Conforms cs := by
  intro c hc
  refine ⟨fun s a ha => ?_, fun k hk s s' a b t u hs ha hb hab ht hu => ?_⟩
  · obtain ⟨s', _, e⟩ := h.ext s c.callee a
    rw [e]; exact (hw c hc).permits s' a ha
  · obtain ⟨r, hr, e⟩ := h.ext s c.callee a
    obtain ⟨r', hr', e'⟩ := h.ext s' c.callee b
    exact (hw c hc).same k hk r r' a b t u (hs.of_node hr hr') ha hb hab (e ▸ ht) (e' ▸ hu)

/-- 意味: 場所 `t` が、場所 `s` か、その下にあること。 -/
def Site.Below (t s : Site) : Prop := t.node = s.node ∧ s.place <:+ t.place

theorem Site.Below.refl (s : Site) : s.Below s := ⟨rfl, List.suffix_refl _⟩
theorem Site.Below.of_at {t s : Site} {i : Nat} (h : t.Below (s.at i)) : t.Below s :=
  ⟨h.1, (List.suffix_cons i s.place).trans h.2⟩

/-- Two worlds that agree at and below a place. -/
def World.Agree (s : Site) (w w' : World) : Prop := w'.env = w.env ∧ ∀ t : Site, t.Below s → w'.ext t = w.ext t

theorem World.Agree.at {s : Site} {w w' : World} (h : w.Agree s w') (i : Nat) : w.Agree (s.at i) w' :=
  ⟨h.1, fun t ht => h.2 t ht.of_at⟩

/-- What stands above a place changes no call there. -/
theorem World.Agree.under {s : Site} {w w' : World} (h : w.Agree s w') (b : Bool) : w.Agree (s.under b) w' := h

theorem World.Agree.here {s : Site} {w w' : World} (h : w.Agree s w') : w'.ext s = w.ext s := h.2 s (.refl s)

/-- The step taken below a place, on the way to a place under it. -/
def Site.step (s t : Site) : Nat := (t.place.reverse[s.place.length]?).getD 0

theorem Site.step_of_below {s t : Site} {i : Nat} (h : t.Below (s.at i)) : s.step t = i := by
  obtain ⟨p, hp⟩ := h.2
  simp only [Site.at] at hp
  unfold Site.step
  rw [← hp]
  simp

/-- 意味: 場所 `s` のすぐ下の枝ごとに、別の世界を使う世界。 -/
def World.glue (w : World) (s : Site) (f : Nat → World) : World := ⟨w.env, fun t => (f (s.step t)).ext t⟩

theorem World.glue_varies {w : World} {s : Site} {f : Nat → World} (h : ∀ i, w.Varies (f i)) : w.Varies (w.glue s f) :=
  ⟨rfl, fun t g a => (h (s.step t)).ext t g a⟩

theorem World.glue_agree {w : World} {s : Site} {f : Nat → World} (i : Nat) (h : (f i).env = w.env) :
    (f i).Agree (s.at i) (w.glue s f) := ⟨h.symm, fun t ht => by simp only [glue, Site.step_of_below ht]⟩

/-- 意味: 場所 `s` の下の `i` 番目の呼び出しが、`w` の場所 `σ i` の呼び出しと同じ答えをする世界。 -/
def World.move (w : World) (s : Site) (σ : Nat → Site) : World :=
  ⟨w.env, fun t => if (σ (s.step t)).node = t.node then w.ext (σ (s.step t)) else w.ext t⟩

theorem World.move_varies {w : World} {s : Site} {σ : Nat → Site} : w.Varies (w.move s σ) := by
  refine ⟨rfl, fun t g a => ?_⟩
  simp only [move]
  split
  · exact ⟨_, ‹_›, rfl⟩
  · exact ⟨t, rfl, rfl⟩

theorem World.move_ext {w : World} {s : Site} {σ : Nat → Site} {i : Nat} (h : (σ i).node = s.node) :
    (w.move s σ).ext (s.at i) = w.ext (σ i) := by
  have e : s.step (s.at i) = i := Site.step_of_below (.refl _)
  simp only [move, e]
  exact ite_eq_left h

theorem AggFn.run_agree {w w' : World} {s : Site} (h : w.Agree s w') (ord : Shuffle Row) (rows : List Row) :
    ∀ f : AggFn, f.run w' s ord rows = f.run w s ord rows
  | .ext f consts => by simp only [AggFn.run, h.here]
  | .of m a => by simp only [AggFn.run, AggFn.run_agree h _ _ a]
  | .countStar | .count | .countDistinct | .sum | .min | .max | .anyValue | .arrayAgg | .arrayAggBy _ _ | .stringAgg _ _ _ | .lib _ => rfl

theorem WinFn.run_agree {w w' : World} {s : Site} (h : w.Agree s w') (ord : Shuffle Row) (rows : List Row) (i : Nat) :
    ∀ f : WinFn, f.run w' s ord rows i = f.run w s ord rows i
  | .ext f consts => by simp only [WinFn.run, h.here]
  | .whole a | .frame a .. => by simp only [WinFn.run, a.run_agree h]
  | .rowNumber | .lag | .lead | .sumRows | .pos .. => rfl

/-- **A plan asks the world only at and below its own place.** -/
theorem Rel.den_agree (db : Database) (q : Rel) {w w' : World} (ch : Choice) {s : Site} (h : w.Agree s w') (out : Cells) :
    q.den w' db ch s out = q.den w db ch s out :=
  Rel.den_local h.1 db q ch s out fun t ⟨hn, l, e⟩ => h.2 t ⟨hn, l, e.symm⟩

end Flowtract.GoogleSql.Core
