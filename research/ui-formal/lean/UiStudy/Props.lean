import UiStudy.App

/-!
# What is proved about the page

Everything here is about `view`, `update` and `step`, the definitions that run in the browser. A statement about the page
speaks of the view (what stands on the page) and of the places an event can come from, never only of a transition.
-/

namespace UiStudy

open Flowtract Flowtract.Verify
open Flowtract.Verify.Status
open Html

/-! ## The side bar -/

theorem clamp_of_mem {w : Nat} (h1 : minWidth ≤ w) (h2 : w ≤ maxWidth) : clamp w = w := by
  simp only [clamp, minWidth, maxWidth] at *; omega

theorem clamp_bounds (w : Nat) : minWidth ≤ clamp w ∧ clamp w ≤ maxWidth := by
  simp only [clamp, minWidth, maxWidth]; omega

theorem grip_mem (a : App) (h : a.wide = true) :
    (.separator a.width minWidth maxWidth, gripLabel,
      [.drag .resize, .key .left (.resize (a.width - 16)), .key .right (.resize (a.width + 16))]) ∈ (view a).controls := by
  simp [view, h, grip, box]

/-- **On a wide page the user can give the side bar every width within its bounds**: whatever the page shows and
whatever is open, the separator stands in the view; there is a place where dragging it to `w` gives a page whose side bar
has the width `w`; and nothing else of the state differs. -/
theorem resize_available (a : App) (hw : a.wide = true) (w : Nat) (h1 : minWidth ≤ w) (h2 : w ≤ maxWidth) :
    ∃ p, (∃ c on ks, (view a).at? p = some (.control c gripLabel on ks)) ∧
      step a p (.drag w) = { a with width := w } ∧
      ∃ q ks, (view (step a p (.drag w))).at? q = some (.box .side (some w) ks) := by
  obtain ⟨p, c, on, ks, hp, hf⟩ := offers_of_mem (e := .drag w) (grip_mem a hw) (m := .resize w) rfl
  have hs : step a p (.drag w) = { a with width := w } := by
    simp [step, hf, update, clamp_of_mem h1 h2]
  refine ⟨p, ⟨c, on, ks, hp⟩, hs, [1, 0], sideLinks { a with width := w }, ?_⟩
  rw [hs]
  simp [view, hw, at?, kids, box, side]

/-- **The same by the keyboard**: the arrow keys on the separator change the width by 16 pixels within the bounds. -/
theorem resize_by_key (a : App) (hw : a.wide = true) :
    (∃ p, step a p (.key .right) = { a with width := clamp (a.width + 16) }) ∧
    (∃ p, step a p (.key .left) = { a with width := clamp (a.width - 16) }) := by
  obtain ⟨p, _, _, _, _, hf⟩ := offers_of_mem (e := .key .right) (grip_mem a hw) (m := .resize (a.width + 16)) rfl
  obtain ⟨q, _, _, _, _, hg⟩ := offers_of_mem (e := .key .left) (grip_mem a hw) (m := .resize (a.width - 16)) rfl
  exact ⟨⟨p, by simp [step, hf, update]⟩, ⟨q, by simp [step, hg, update]⟩⟩

/-- **Changing the width changes nothing that is shown but the width**: the page and what is open stay. -/
theorem resize_keeps (a : App) (x : Nat) :
    (update a (.resize x)).page = a.page ∧ (update a (.resize x)).opened = a.opened ∧
      (update a (.resize x)).form = a.form ∧ mainView (update a (.resize x)) = mainView a := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  have hg : ∀ n g, treeGoal (update a (.resize x)) n g = treeGoal a n g := by
    intro n
    induction n with
    | zero => intro g; rfl
    | succ n ih => intro g; simp only [treeGoal, funext ih]; rfl
  unfold mainView
  cases hp : a.page <;> simp only [update, hp]
  · have hm : treeGoal (update a (.resize x)) a.data.goals.length = treeGoal a a.data.goals.length := funext (hg _)
    have ho : overview (update a (.resize x)) = overview a := by
      simp only [overview, hm, show (update a (.resize x)).data = a.data from rfl]
    simpa only [update, hp] using ho
  · rfl

/-- **Nothing but a change of the width changes the width**: it stays when the user goes to another page, opens and
closes, chooses a form, or the page gets narrow and wide again. -/
theorem width_kept (a : App) (m : Msg) (h : ∀ x, m ≠ .resize x) : (update a m).width = a.width := by
  cases m <;> first | rfl | exact absurd rfl (h _)

/-- The width that is kept between visits is the width of the next start. -/
theorem width_restored (a : App) (h : minWidth ≤ a.width ∧ a.width ≤ maxWidth) (d : Data) (wide : Bool) :
    (start d a.width wide).width = a.width := clamp_of_mem h.1 h.2

/-- The width is within its bounds in every state that can be reached. -/
theorem width_bounds (d : Data) (w : Nat) (wide : Bool) (ms : List Msg) :
    minWidth ≤ (ms.foldl update (start d w wide)).width ∧ (ms.foldl update (start d w wide)).width ≤ maxWidth := by
  have : ∀ (ms : List Msg) (a : App), (minWidth ≤ a.width ∧ a.width ≤ maxWidth) →
      minWidth ≤ (ms.foldl update a).width ∧ (ms.foldl update a).width ≤ maxWidth := by
    intro ms
    induction ms with
    | nil => intro a h; exact h
    | cons m ms ih =>
      intro a h
      refine ih _ ?_
      cases m <;> first | exact h | exact clamp_bounds _
  exact this ms _ (clamp_bounds w)

/-- **On a narrow page the list is one operation away**, and then stands in the view. The width is not offered there. -/
theorem drawer_available (a : App) (hn : a.wide = false) (hd : a.drawer = false) :
    (view a).Offers "一覧" .click .drawer ∧ ∃ ks, side a ∈ ks ∧ (view (update a .drawer)).at? [1] = some (.box .body none ks) := by
  constructor
  · exact offers_of_mem (c := .button) (on := [.click .drawer]) (by simp [view, header, menu, hn, box]) rfl
  · exact ⟨[side a, mainView (update a .drawer)], by simp, by simp [view, update, hn, hd, at?, kids, box, side, sideLinks]⟩

/-- **From every page every requirement can be reached** by one operation in the side bar. -/
theorem requirement_reachable (a : App) (hw : a.wide = true) (r : Nat) (q : ReqData) (h : a.data.reqs[r]? = some q) :
    (view a).Offers "要件のページへ" .click (.goto (.req r)) := by
  refine offers_of_mem (c := .link) (on := [.click (.goto (.req r))]) ?_ rfl
  simp only [view, hw, box, controls_box, controlsL_cons, List.mem_append, side, sideLinks, ↓reduceIte, controlsL_append]
  refine .inr (.inl (.inl (.inl (.inr (mem_controlsL.2 ⟨_, List.mem_mapIdx.2 ⟨r, ?_, rfl⟩, ?_⟩)))))
  · exact (List.getElem?_eq_some_iff.1 h).1
  · simp [pageLink]

/-! ## The tree -/

/-- **An operation changes nothing about the requirements, conditions and results.** -/
theorem data_kept (a : App) (m : Msg) : (update a m).data = a.data := by cases m <;> rfl

/-- **Opening down to a level opens exactly the nodes above it.** -/
theorem openTo_iff (a : App) (l : Level) (k : NodeKey) :
    k ∈ (update a (.openTo l)).opened ↔ ∃ n, (k, n) ∈ treeKeys a.data ∧ n < (if l = .reqs then 4 else l.rank) := by
  simp only [update, openAbove, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨k', n⟩, ⟨h1, h2⟩, rfl⟩; exact ⟨n, h1, h2⟩
  · rintro ⟨n, h1, h2⟩; exact ⟨(k, n), ⟨h1, h2⟩, rfl⟩

/-- **Every level can be chosen** on the overview. -/
theorem level_available (a : App) (hp : a.page = .overview) (l : Level) :
    (view a).Offers l.label .click (.openTo l) := by
  refine offers_of_mem (c := .button) (on := [.click (.openTo l)]) ?_ rfl
  simp only [view, box, controls_box, controlsL_cons, controlsL_append, controlsL_nil, List.append_nil, mainView, hp,
    overview, List.mem_append]
  refine .inr (.inr (.inr (.inl ?_)))
  exact mem_controlsL.2 ⟨levelButton l, List.mem_map.2 ⟨l, by cases l <;> simp [Level.all], rfl⟩, by simp [levelButton]⟩

/-- **Opening or closing one node changes no other node.** -/
theorem toggle_other (a : App) (k k' : NodeKey) (h : k' ≠ k) :
    k' ∈ (update a (.toggle k)).opened ↔ k' ∈ a.opened := by
  simp only [update]; split <;> simp [h]

/-- **It changes the node itself.** -/
theorem toggle_self (a : App) (k : NodeKey) : k ∈ (update a (.toggle k)).opened ↔ k ∉ a.opened := by
  simp only [update]; split <;> simp_all

/-! ## What the page says -/

/-- A statement of the page agrees with the data: the title and the state are those of the thing it names. -/
def FactOk (d : Data) : Fact → Prop
  | .goal id kind title n => ∃ g ∈ d.goals, g.id = id ∧ g.kind = kind ∧ g.title = title ∧ n = d.goalCount id
  | .req r id title n => ∃ q, d.reqs[r]? = some q ∧ q.id = id ∧ q.title = title ∧ n = countMarks q.marks
  | .cond r i title m rec => ∃ q c, d.reqs[r]? = some q ∧ q.conds[i]? = some c ∧ c.title = title ∧
      m = condMark q.corr c ∧ rec = condRecord q.corr c
  | .prop r i j title v => ∃ q c p, d.reqs[r]? = some q ∧ q.conds[i]? = some c ∧ c.props[j]? = some p ∧
      p.title = title ∧ v = propVerdict q.corr p
  | .form r i j f txt => ∃ q c p, d.reqs[r]? = some q ∧ q.conds[i]? = some c ∧ c.props[j]? = some p ∧ txt = p.form f
  | .stale r c => ∃ q, d.reqs[r]? = some q ∧ q.corr = some c ∧ c ≠ .corresponds

private theorem reqFact_ok {d : Data} {r : Nat} {q : ReqData} (h : d.reqs[r]? = some q) : FactOk d (reqFact r q) :=
  ⟨q, h, rfl, rfl, rfl⟩

private theorem condFact_ok {d : Data} {r i : Nat} {q : ReqData} {c : CondData} (h : d.reqs[r]? = some q)
    (hc : q.conds[i]? = some c) : FactOk d (condFact r q i c) := ⟨q, c, h, hc, rfl, rfl, rfl⟩

private theorem mem_reqsOf {d : Data} {g : Catalog.Purpose} {x : Nat × ReqData} (h : x ∈ reqsOf d g) :
    d.reqs[x.1]? = some x.2 := by
  simp only [reqsOf, List.mem_filter, List.mem_mapIdx] at h
  obtain ⟨⟨i, hi, rfl⟩, _⟩ := h
  simp [hi]

private theorem treeReq_ok (a : App) (g : String) (r : Nat) (q : ReqData) (h : a.data.reqs[r]? = some q) :
    ∀ f ∈ (treeReq a g r q).facts, FactOk a.data f := by
  intro f hf
  simp only [treeReq, box, opener, pageLink, facts_box, factsL_cons, facts_control, facts_text, facts_fact, factsL_nil,
    List.append_nil, List.nil_append, List.mem_append, List.mem_singleton] at hf
  rcases hf with rfl | hf
  · exact reqFact_ok h
  · split at hf
    · simp only [factsL_cons, facts_box, factsL_nil, List.append_nil] at hf
      obtain ⟨k, hk, hfk⟩ := mem_factsL.1 hf
      obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hk
      simp at hfk; subst hfk
      exact condFact_ok h (by simp [hi])
    · simp at hf

private theorem treeGoal_ok (a : App) : ∀ (n : Nat) (g : Catalog.Purpose), g ∈ a.data.goals →
    ∀ f ∈ (treeGoal a n g).facts, FactOk a.data f := by
  intro n
  induction n with
  | zero =>
    intro g hg f hf
    simp [treeGoal, box] at hf; subst hf
    exact ⟨g, hg, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    intro g hg f hf
    simp only [treeGoal, box, opener, facts_box, factsL_cons, facts_control, facts_text, facts_fact, factsL_nil,
      List.append_nil, List.nil_append, List.mem_append, List.mem_singleton] at hf
    rcases hf with rfl | hf
    · exact ⟨g, hg, rfl, rfl, rfl, rfl⟩
    · split at hf
      · simp only [factsL_cons, facts_box, factsL_nil, List.append_nil, factsL_append, List.mem_append] at hf
        rcases hf with hf | hf
        · obtain ⟨k, hk, hfk⟩ := mem_factsL.1 hf
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
          exact treeReq_ok a _ _ _ (mem_reqsOf hx) f hfk
        · obtain ⟨k, hk, hfk⟩ := mem_factsL.1 hf
          obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hk
          exact ih g' (List.mem_filter.1 hg').1 f hfk
      · simp at hf

private theorem condView_ok (a : App) (r : Nat) (q : ReqData) (i : Nat) (c : CondData) (h : a.data.reqs[r]? = some q)
    (hc : q.conds[i]? = some c) : ∀ f ∈ (condView a r q i c).facts, FactOk a.data f := by
  intro f hf
  simp only [condView, box, opener, facts_box, factsL_cons, facts_control, facts_text, facts_fact, factsL_nil,
    List.append_nil, List.nil_append, List.cons_append, factsL_append, List.mem_cons, List.mem_append] at hf
  rcases hf with rfl | hf | hf
  · exact condFact_ok h hc
  · obtain ⟨k, hk, hfk⟩ := mem_factsL.1 hf
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hk
    simp at hfk
  · split at hf
    · simp only [factsL_cons, facts_box, facts_text, factsL_nil, List.append_nil, List.nil_append, List.mem_append] at hf
      rcases hf with hf | hf
      · obtain ⟨k, hk, hfk⟩ := mem_factsL.1 hf
        obtain ⟨t, _, rfl⟩ := List.mem_map.1 hk
        simp [formButton] at hfk
      · obtain ⟨k, hk, hfk⟩ := mem_factsL.1 hf
        obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 hk
        simp [propView, box] at hfk
        rcases hfk with rfl | rfl
        · exact ⟨q, c, _, h, hc, by simp [hj], rfl, rfl⟩
        · exact ⟨q, c, _, h, hc, by simp [hj], rfl⟩
    · simp at hf

/-- **Every statement on the page about a requirement, a condition, a proposition or a goal agrees with the data**: on
every page, whatever is open. A title never stands with the state of another object, and a form of a proposition is
the form of that proposition. -/
theorem facts_ok (a : App) : ∀ f ∈ (view a).facts, FactOk a.data f := by
  intro f hf
  have hside : ∀ f ∈ (side a).facts, FactOk a.data f := by
    intro f hf
    simp only [side, sideLinks, facts_box, factsL_cons, facts_control, facts_text, factsL_nil, List.append_nil,
      List.nil_append] at hf
    obtain ⟨k, hk, hfk⟩ := mem_factsL.1 hf
    obtain ⟨r, hr, rfl⟩ := List.mem_mapIdx.1 hk
    simp [pageLink] at hfk; subst hfk
    exact reqFact_ok (by simp [hr])
  have hmain : ∀ f ∈ (mainView a).facts, FactOk a.data f := by
    intro f hf
    unfold mainView at hf
    split at hf
    · simp only [overview, box, facts_box, factsL_cons, facts_text, factsL_nil, List.append_nil, List.nil_append,
        List.mem_append] at hf
      rcases hf with hf | hf
      · obtain ⟨k, hk, hfk⟩ := mem_factsL.1 hf
        obtain ⟨t, _, rfl⟩ := List.mem_map.1 hk
        simp [levelButton] at hfk
      · obtain ⟨k, hk, hfk⟩ := mem_factsL.1 hf
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hk
        exact treeGoal_ok a _ g (List.mem_filter.1 hg).1 f hfk
    · split at hf
      · rename_i r _ _ q hq
        simp only [reqPage, box, facts_box, factsL_cons, facts_fact, factsL_nil, List.append_nil, factsL_append,
          List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hf
        rcases hf with rfl | hf | hf
        · exact reqFact_ok hq
        · unfold staleView at hf
          split at hf
          · simp at hf
          · simp at hf
          · rename_i c hne hc
            simp at hf; subst hf
            exact ⟨q, hq, hc, fun e => hne e⟩
        · obtain ⟨k, hk, hfk⟩ := mem_factsL.1 hf
          obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hk
          exact condView_ok a r q i _ hq (by simp [hi]) f hfk
      · simp [box] at hf
  have hhead : (header a).facts = [] := by
    unfold header box menu; split <;> simp
  simp only [view, box, facts_box, factsL_cons, hhead, factsL_nil, List.append_nil, List.nil_append, factsL_append,
    List.mem_append] at hf
  rcases hf with hf | hf
  · split at hf
    · simp only [factsL_cons, factsL_nil, List.append_nil, List.mem_append] at hf
      rcases hf with hf | hf
      · exact hside f hf
      · simp [grip] at hf
    · split at hf
      · simp only [factsL_cons, factsL_nil, List.append_nil] at hf; exact hside f hf
      · simp at hf
  · exact hmain f hf

private theorem mapM_all {α β : Type} (f : α → Option β) : ∀ (l : List α) (l' : List β), l.mapM f = some l' →
    l.map f = l'.map some
  | [], l', h => by simp at h; subst h; rfl
  | x :: xs, l', h => by
    rw [List.mapM_cons] at h
    cases hx : f x <;> cases hs : xs.mapM f <;> simp [hx, hs] at h
    subst h; simp [hx, mapM_all f xs _ hs]

/-- **"Proved" beside a condition means**: the condition has at least one proposition, the saved result corresponds to
the present object, and the result of every one of its propositions is "proved". So neither an unformalized condition nor
one with an unproved proposition, a counterexample or an old result is shown as proved. -/
theorem shown_proved (a : App) (r i : Nat) (t : String) (rec : Option Mark)
    (h : Fact.cond r i t .proved rec ∈ (view a).facts) :
    ∃ q c, a.data.reqs[r]? = some q ∧ q.conds[i]? = some c ∧ c.title = t ∧ c.props ≠ [] ∧ q.corr = some .corresponds ∧
      ∀ p ∈ c.props, p.verdict = some .proved := by
  obtain ⟨q, c, hq, hc, ht, hm, _⟩ := facts_ok a _ h
  unfold condMark at hm
  split at hm
  · cases hm
  · rename_i hne
    split at hm
    · rename_i vs hcorr hvs
      refine ⟨q, c, hq, hc, ht, hne, hcorr, ?_⟩
      have hall := mapM_all _ _ _ hvs
      have hst : conditionStatus vs = .proved := by
        cases hs : conditionStatus vs <;> simp [hs, Mark.of] at hm; rfl
      intro p hp
      have : p.verdict ∈ vs.map some := hall ▸ List.mem_map_of_mem hp
      obtain ⟨v, hv, hpv⟩ := List.mem_map.1 this
      unfold conditionStatus at hst
      split at hst
      · cases hst
      · split at hst
        · cases hst
        · split at hst
          · cases hst
          · rw [← hpv]; cases v <;> simp_all
    · cases hm

/-- **A counterexample is shown**: a condition with a proposition that has a confirmed counterexample is marked so when
the saved result is about the present object. -/
theorem counterexample_shown (q : ReqData) (c : CondData) (vs : List Status.Verdict) (hc : q.corr = some .corresponds)
    (hv : c.props.mapM PropData.verdict = some vs) (h : .counterexample ∈ vs) : condMark q.corr c = .counterexample := by
  have hne : c.props ≠ [] := by
    intro e
    rw [e] at hv; simp at hv; subst hv; cases h
  have hvs : vs ≠ [] := fun e => by rw [e] at h; cases h
  simp [condMark, hne, hc, hv, conditionStatus, hvs, h, Mark.of]

/-- **An unformalized condition is always marked as such**, whatever a saved result says. -/
theorem unformalized_shown (q : ReqData) (c : CondData) (h : c.props = []) : condMark q.corr c = .unformalized := by
  simp [condMark, h]

/-- **A result about another object gives no state of proof**: only the record of it, and the page says that it is not
about the present object. -/
theorem old_result_never_present (q : ReqData) (c : CondData) (h : q.corr ≠ some .corresponds) :
    condMark q.corr c = .unformalized ∨ condMark q.corr c = .formalized := by
  unfold condMark
  split
  · exact .inl rfl
  · split
    · rename_i h1 _; exact absurd h1 h
    · exact .inr rfl

theorem stale_said (a : App) (r : Nat) (q : ReqData) (c : Saved.Correspondence) (hp : a.page = .req r)
    (hq : a.data.reqs[r]? = some q) (hc : q.corr = some c) (hne : c ≠ .corresponds) :
    Fact.stale r c ∈ (view a).facts := by
  have : staleView r q = [.fact (.stale r c)] := by
    cases c <;> simp_all [staleView]
  simp [view, box, mainView, hp, hq, reqPage, this]

/-- **No condition is left out**: the page of a requirement states every one of its conditions with its state, and
beside it everything that narrows it, whether the condition is open or closed. -/
theorem every_condition_shown (a : App) (r : Nat) (q : ReqData) (hp : a.page = .req r) (hq : a.data.reqs[r]? = some q)
    (i : Nat) (c : CondData) (hc : q.conds[i]? = some c) :
    condFact r q i c ∈ (view a).facts ∧ ∀ t ∈ c.limits, t ∈ (view a).texts := by
  obtain ⟨hi, hci⟩ := List.getElem?_eq_some_iff.1 hc
  have hk : condView a r q i c ∈ q.conds.mapIdx (condView a r q) := List.mem_mapIdx.2 ⟨i, hi, by rw [hci]⟩
  constructor
  · simp only [view, box, mainView, hp, hq, reqPage, facts_box, factsL_cons, factsL_append, factsL_nil, List.append_nil,
      List.mem_append, List.cons_append]
    refine .inr (.inr (.inr (.inr (mem_factsL.2 ⟨_, hk, ?_⟩))))
    simp [condView, box]
  · intro t ht
    simp only [view, box, mainView, hp, hq, reqPage, texts_box, textsL_cons, textsL_append, textsL_nil, List.append_nil,
      List.mem_append, List.cons_append]
    refine .inr (.inr (.inr (.inr (mem_textsL.2 ⟨_, hk, ?_⟩))))
    simp only [condView, box, texts_box, textsL_cons, textsL_append, List.cons_append, List.mem_append]
    exact .inr (.inl (mem_textsL.2 ⟨_, List.mem_map.2 ⟨t, ht, rfl⟩, by simp⟩))

/-- **An open requirement of the tree lists every one of its conditions**, the unformalized ones too. -/
theorem tree_lists_every_condition (a : App) (g : String) (r : Nat) (q : ReqData) (ho : NodeKey.req g r ∈ a.opened)
    (i : Nat) (c : CondData) (hc : q.conds[i]? = some c) : condFact r q i c ∈ (treeReq a g r q).facts := by
  obtain ⟨hi, hci⟩ := List.getElem?_eq_some_iff.1 hc
  simp only [treeReq, box, ho, ↓reduceIte, facts_box, factsL_cons, factsL_nil, List.append_nil, List.mem_append]
  refine .inr (mem_factsL.2 ⟨_, List.mem_mapIdx.2 ⟨i, hi, rfl⟩, ?_⟩)
  simp [pageLink, hci]

end UiStudy
