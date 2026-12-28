import Flowtract.Viewer.Offered

/-!
# Flowtract.Viewer.Behaviour — what the operations do to the state, and what the pages always hold

About the functions the module runs: `App.act` for every operation, `App.go` for every address, the pages for every state.
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)

/-! ## Opening and closing -/

theorem lookup_append (k : String) (ys zs : List (String × Bool)) : (ys ++ zs).lookup k = (ys.lookup k).or (zs.lookup k) := by
  induction ys with
  | nil => simp
  | cons y ys ih => obtain ⟨a, b⟩ := y; simp only [List.cons_append, List.lookup_cons]; split <;> simp [ih]

theorem turn_lookup (xs more : List (String × Bool)) (k : String) :
    (turn xs more).lookup k = (more.lookup k).or (xs.lookup k) := by
  unfold turn; rw [lookup_append]
  cases hm : more.lookup k with
  | some v => simp
  | none =>
    have hk : ∀ x ∈ more, (x.1 == k) = false := by
      intro x hx
      have := List.lookup_eq_none_iff.mp hm x hx
      simp only [beq_eq_false_iff_ne]; intro h; simp [h] at this
    simp only [Option.none_or]
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      obtain ⟨a, b⟩ := y
      by_cases h : k = a
      · subst h
        have : (more.any fun x => x.1 == k) = false := by simpa [List.any_eq_false] using hk
        simp [this]
      · have h' : (k == a) = false := beq_eq_false_iff_ne.mpr h
        simp only [List.filter_cons]
        split <;> simp only [List.lookup_cons, h', ih]

theorem lookup_const (keys : List String) (o : Bool) (k : String) :
    (keys.map (·, o)).lookup k = if k ∈ keys then some o else none := by
  induction keys with
  | nil => rfl
  | cons a ks ih =>
    simp only [List.map_cons, List.lookup_cons, ih, List.mem_cons]
    by_cases h : k = a
    · simp [h]
    · simp [h, beq_eq_false_iff_ne.mpr h]

/-- Opening or closing blocks turns exactly the blocks named. -/
theorem put_opens (a : App) (f : From) (keys : List String) (o : Bool) (k : String) (first : Bool) :
    (((a.act f (.put keys o)).1.ui.opens.lookup k).getD first) = if k ∈ keys then o else (a.ui.opens.lookup k).getD first := by
  simp only [App.act, turn_lookup, lookup_const]; split <;> simp

/-- The heading of a block that can be chosen turns the block, whatever it holds. -/
theorem block_turns (n : Node) (p : Path) (key : String) (o keep always : Bool) (sum : H) (f : Unit → H) (cls : String)
    (as : List Attr) (ha : .opened ∉ as) (h : n.at' p = some (block key o keep sum f cls as always)) :
    (if keep then Act.keep key (!o) else .put [key] (!o)) ∈ (choice (hits n (p ++ [0]))).acts := by
  have hh : ∀ (p : Path) (n : Node) (at' : Path) (acc : List Hit), n.at' p = some (block key o keep sum f cls as always) →
      ∃ q q' rest, hits.go n (p ++ [0]) at' acc = ⟨el .summary sum, q⟩ :: ⟨block key o keep sum f cls as always, q'⟩ :: rest := by
    intro p
    induction p with
    | nil =>
      intro n at' acc h
      simp only [Node.at', Option.some.injEq] at h; subst h
      exact ⟨_, _, _, by simp [hits.go, block, el, Node.kids]; exact ⟨rfl, rfl, rfl⟩⟩
    | cons i p ih =>
      intro n at' acc h
      simp only [Node.at', Option.bind_eq_some_iff] at h
      obtain ⟨k, hk, h⟩ := h
      simp only [List.cons_append]; unfold hits.go; simp only [hk]; exact ih k _ _ h
  obtain ⟨q, q', rest, hh⟩ := hh p n [] [] h
  have ho : (block key o keep sum f cls as always).attrs.any Attr.isOpened = o := by
    have hf : as.any Attr.isOpened = false := by
      rw [List.any_eq_false]; intro x hx; cases x <;> first | exact absurd hx ha | simp [Attr.isOpened]
    cases o <;> by_cases hc : cls = "" <;> simp [block, el, Node.attrs, hc, hf, Attr.isOpened]
  unfold hits; rw [hh]
  generalize hx : (if keep then Act.keep key (!o) else .put [key] (!o)) = x
  have hg : x ∈ (choice.go false (⟨el .summary sum, q⟩ :: ⟨block key o keep sum f cls as always, q'⟩ :: rest) {}).1.acts := by
    unfold choice.go; dsimp only
    refine choice_mono x _ _ _ ?_
    simp only [el, isTag, Node.on, List.head?_cons, Option.map_some, Option.join_some]
    have hb : (block key o keep sum f cls as always).on.block = some (key, keep) := rfl
    simp only [Node.on] at hb
    simp [hb, ho, hx]
  unfold choice; dsimp only; split
  · exact List.mem_append_left _ hg
  · exact hg

/-! ## Going to another address and coming back -/

/-- Another page: the width of the navigation, the branches of the overview, the drawer and the form of the differences stay;
what was open on the page is what the entry of the history says, and nothing for a new entry. -/
theorem go_keeps (a : App) (hash : String) (state : Json) :
    let b := a.go hash state
    b.ui.route = Route.parse hash ∧ b.ui.side = a.ui.side ∧ b.ui.keeps = a.ui.keeps ∧ b.ui.window = a.ui.window ∧
      b.ui.split = a.ui.split ∧ b.ui.opens = ((stateOf hash state).map (·.2)).getD [] := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The page of an entry of the history begins at the position the entry says. -/
theorem go_back (a : App) (hash : String) (state : Json) (y : Nat) (os : List (String × Bool)) (h : stateOf hash state = some (y, os)) :
    (a.go hash state).aim = some (.y y) ∧ (a.go hash state).ui.opens = os := by simp [App.go, h]

/-! ## The width of the navigation -/

theorem clamp_limits (w : Int) (window : Nat) (panel : Bool) :
    Side.least ≤ Side.clamp w window panel ∧ Side.clamp w window panel ≤ Side.most ∧
      Side.clamp w window panel ≤ Side.limit window panel := by
  unfold Side.clamp Side.limit Side.least Side.most; omega

/-- A width between the limits is taken as it is: the edge follows the pointer. -/
theorem clamp_exact (w : Nat) (window : Nat) (panel : Bool) (h : Side.least ≤ w) (h' : w ≤ Side.limit window panel) :
    Side.clamp w window panel = w := by
  unfold Side.clamp; simp only [Int.toNat_natCast]; omega

/-- A width kept from an earlier visit is one the edge can be moved to, whatever the browser kept. -/
theorem keptWidth_limits (s : String) : Side.least ≤ keptWidth s ∧ keptWidth s ≤ Side.most := by
  unfold keptWidth Side.least Side.most Side.usual; split <;> omega

/-! ## From change to change -/

/-- The next change of the last is the first, and the way back is the way there: every change is reached in both directions. -/
theorem nextChange_cycle (n i : Nat) (h : i < n) :
    nextChange n (some i) true < n ∧ nextChange n (nextChange n (some i) true) false = i ∧
      nextChange n (nextChange n (some i) false) true = i ∧ (i + 1 < n → nextChange n (some i) true = i + 1) := by
  simp only [nextChange, ite_true, Bool.false_eq_true, ite_false]
  refine ⟨Nat.mod_lt _ (by omega), ?_, ?_, fun h' => Nat.mod_eq_of_lt h'⟩
  · by_cases h' : i + 1 < n
    · rw [Nat.mod_eq_of_lt h', show i + 1 + n - 1 = i + n from by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h]
    · have : i + 1 = n := by omega
      rw [this, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · by_cases h' : i = 0
    · subst h'
      have e : (0 + n - 1) % n = n - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [e, show n - 1 + 1 = n from by omega, Nat.mod_self]
    · have e : (i + n - 1) % n = i - 1 := by
        rw [show i + n - 1 = (i - 1) + n from by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
      rw [e, show i - 1 + 1 = i from by omega, Nat.mod_eq_of_lt h]

/-- A difference of more than one change offers both ways, in both of its forms. -/
theorem diff_offers (c : Ctx) (k : String) (rows : List Json) (old new : String) (h : (changeStarts rows).length > 1) (fwd : Bool) :
    Offers (c.diffTable k rows old new) (.change k (changeStarts rows).length fwd) := by
  unfold Ctx.diffTable; dsimp only
  refine .of (has_el (.head _) has_self) ?_
  cases fwd
  · exact ⟨_, has_el (List.mem_append_right _ (by simp only [when, h, decide_true, ite_true]; exact .head _)) has_self, by simp [el, Node.on]⟩
  · exact ⟨_, has_el (List.mem_append_right _ (by simp only [when, h, decide_true, ite_true]; exact .tail _ (.head _))) has_self, by simp [el, Node.on]⟩

theorem diff_forms (c : Ctx) (k : String) (rows : List Json) (old new : String) (s : Bool) :
    Offers (c.diffTable k rows old new) (.sides s) := by
  unfold Ctx.diffTable; dsimp only
  refine .of (has_el (.head _) has_self) ?_
  cases s
  · exact ⟨_, has_el (List.mem_append_left _ (.tail _ (.head _))) has_self, by simp [el, Node.on]⟩
  · exact ⟨_, has_el (List.mem_append_left _ (.head _)) has_self, by simp [el, Node.on]⟩

/-! ## Explanations -/

/-- Explaining a term, going back and closing leave the page as it is: its address, what is open on it, the overview. -/
theorem term_keeps (a : App) (f : From) (t : Term) (hf : f.inPanel = false) :
    let b := (a.act f (.term t)).1
    b.ui.panel = [(a.projectId, t)] ∧ b.ui.route = a.ui.route ∧ b.ui.keeps = a.ui.keeps ∧ b.aim = a.aim ∧
      ∀ k, k.startsWith "t/" = false → k ≠ "t" → b.ui.opens.lookup k = a.ui.opens.lookup k := by
  refine ⟨by simp [App.act, hf], rfl, rfl, rfl, fun k h1 h2 => ?_⟩
  simp only [App.act, App.clearPanel]
  induction a.ui.opens with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨x, o⟩ := y
    by_cases h : k = x
    · subst h; simp [h1, h2]
    · have h' : (k == x) = false := beq_eq_false_iff_ne.mpr h
      simp only [List.filter_cons]; split <;> simp only [List.lookup_cons, h', ih]

/-- A term chosen inside an explanation is explained above it, and the way back leads to the explanation it was chosen in. -/
theorem term_back (a : App) (f : From) (t : Term) (hf : f.inPanel = true) (hp : a.ui.panel ≠ []) :
    (((a.act f (.term t)).1.act f .back).1).ui.panel = a.ui.panel := by
  cases h : a.ui.panel with
  | nil => exact absurd h hp
  | cons x xs =>
    have e : ¬ (xs.length + 1 + 1 < 2) := by omega
    simp [App.act, hf, h, App.clearPanel, e]

theorem close_closes (a : App) (f : From) : (a.act f .close).1.ui.panel = [] ∧ (a.act f .close).1.ui.route = a.ui.route := by
  simp only [App.act, App.closePanel, App.clearPanel]; split
  · rename_i h; exact ⟨List.isEmpty_iff.mp h, rfl⟩
  · exact ⟨rfl, rfl⟩

/-! ## States -/

/-- The sign of a name in the data is that of the state it names: no state is shown as another. -/
theorem sign_state (s : Verify.Status.State) : Sign.of s.name = .state s := by cases s <;> decide

/-- Different states have different words and different icons. -/
theorem sign_distinct (s t : Verify.Status.State) (h : s ≠ t) :
    (Sign.state s).word ≠ (Sign.state t).word ∧ (Sign.state s).glyph ≠ (Sign.state t).glyph ∧
      (Sign.state s).word ≠ Sign.formalized.word ∧ (Sign.state s).glyph ≠ Sign.formalized.glyph := by
  cases s <;> cases t <;> first | exact absurd rfl h | decide

/-- A saved result is shown as present only if its identifications agree, its run ended normally and nothing is missing. -/
theorem present_iff (ts : Json) : isPresent (some ts) = true ↔
    J.s ts "correspondence" = Verify.Saved.Correspondence.corresponds.name ∧ J.s ts "run" = Verify.Status.RunKind.normal.name ∧
      J.has ts "incomplete" = false := by
  simp [isPresent, corresponds, and_assoc]

/-! ## The page of a requirement -/

/-- Every condition stands on the page of its requirement with its text and its state, however many there are and whatever
is open; one without a proposition says so. -/
theorem condition_shown (c : Ctx) (r : Req) (i : Nat) (x : Json) (folded : Bool) (chosen : Option Nat) (common : List String)
    (sr : Json) (ts : Option Json) :
    let n := c.condition r i x folded chosen common sr ts
    (∀ y ∈ tx (J.s x "title"), Has n y) ∧
    (formal? x = false → Has n (factMark true)) ∧
    (∀ s, formal? x = true → condStatus c.P r i = some s → Has n (stWord (signOf s) (ofCond r.item i))) := by
  have key : ∀ y : Node, (y ∈ tx (J.s x "title") ∨
      y ∈ (if formal? x then (match condStatus c.P r i with | some s => [stWord (signOf s) (ofCond r.item i)] | none => []) else [factMark true])) →
      Has (c.condition r i x folded chosen common sr ts) y := by
    intro y hy
    unfold Ctx.condition; dsimp only
    have hh : ∀ (pre : H) (hs : List Attr), shut .h2 hs = false → Has (el .h2 (el .span (pre ++
        if formal? x then (match condStatus c.P r i with | some s => [stWord (signOf s) (ofCond r.item i)] | none => []) else [factMark true]) "cn"
          :: tx (J.s x "title")) "" hs) y := fun pre hs hn => by
      rcases hy with hy | hy
      · exact has_el (.tail _ hy) (tx_seen _ y hy) hn
      · refine has_el (.head _) (has_el (List.mem_append_right _ hy) ?_) hn
        split at hy
        · split at hy <;> simp at hy
          subst hy; exact has_self
        · simp at hy; subst hy; exact has_self
    cases folded
    · exact has_el (.head _) (hh _ _ rfl)
    · exact has_el (.head _) (block_head (.head _) (hh _ _ rfl))
  refine ⟨fun y hy => key y (.inl hy), fun hf => key _ (.inr (by simp [hf])), fun s hf hs => key _ (.inr (by simp [hf, hs]))⟩

/-- Why a condition has no proposition is on the page, once the condition is open. -/
theorem reason_shown (c : Ctx) (r : Req) (i : Nat) (x : Json) (folded : Bool) (chosen : Option Nat) (common : List String)
    (sr : Json) (ts : Option Json) (hf : formal? x = false) (s : Json) (hs : s ∈ J.l x "description") (hr : J.s s "role" = "notFormal")
    (ho : folded = false ∨ c.isOpen (condKey i) (chosen == some (i + 1)) = true) :
    Has (c.condition r i x folded chosen common sr ts) (section' c.P s) := by
  unfold Ctx.condition; dsimp only
  have hm : section' c.P s ∈ ((J.l x "description").filter fun s => J.s s "role" == "notFormal").map (section' c.P ·) :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨hs, by simp [hr]⟩)
  cases folded
  · refine has_el (.tail _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_append_right _ ?_)))))) has_self
    simp only [when, hf, Bool.not_false, ite_true]; exact List.mem_append_left _ (List.mem_append_right _ hm)
  · refine has_el (.head _) (block_body (by simpa using ho) (k := section' c.P s) ?_ has_self)
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    simp only [when, hf, Bool.not_false, ite_true]; exact List.mem_append_left _ (List.mem_append_right _ hm)

theorem condition_seen (c : Ctx) (r : Req) (i : Nat) (x : Json) (folded : Bool) (chosen : Option Nat) (common : List String)
    (sr : Json) (ts : Option Json) :
    Has (c.condition r i x folded chosen common sr ts) (c.condition r i x folded chosen common sr ts) := by
  unfold Ctx.condition; dsimp only; cases folded <;> exact has_self

/-- The part of the page of a requirement that is about one condition of it. -/
def Ctx.conditionAt (c : Ctx) (r : Req) (chosen : Option Nat) (i : Nat) (x : Json) : Node :=
  c.condition r i x (decide ((parts r).length > MANY)) chosen (commonOf r.item) (resultFor c.P (J.s r.item "target"))
    (if J.s r.item "target" = "" then none else c.P.targetStatus[J.s r.item "target"]?)

/-- The page of a requirement has the part of every condition of it. -/
theorem condition_part (c : Ctx) (r : Req) (chosen : Option Nat) (i : Nat) (x : Json) (h : (parts r)[i]? = some x) :
    Has (c.reqPage r chosen) (c.conditionAt r chosen i x) := by
  unfold Ctx.reqPage Ctx.conditionAt; dsimp only
  refine has_el ?_ (condition_seen c r i x _ chosen _ _ _)
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(x, i), ?_, rfl⟩))))
  exact List.mem_zipIdx_iff_getElem?.mpr h

theorem requirement_conditions (c : Ctx) (r : Req) (chosen : Option Nat) (i : Nat) (x : Json) (h : (parts r)[i]? = some x) :
    ∃ common sr ts, Has (c.reqPage r chosen) (c.condition r i x (decide ((parts r).length > MANY)) chosen common sr ts) :=
  ⟨_, _, _, condition_part c r chosen i x h⟩

/-- With a list of closed conditions, one operation opens them all. -/
theorem requirement_open_all (c : Ctx) (r : Req) (chosen : Option Nat) (h : (parts r).length > MANY) :
    Offers (c.reqPage r chosen) (.put ((List.range (parts r).length).map condKey) true) := by
  unfold Ctx.reqPage; dsimp only
  have hd : Offers (el .div [meta' [s!"条件（{(parts r).length} 件）"],
      button [.put ((List.range (parts r).length).map condKey) true] ["すべて開く"] "pbtn"] "clhead")
      (.put ((List.range (parts r).length).map condKey) true) :=
    ⟨_, has_el (.tail _ (.head _)) has_self, by simp [el, Node.on]⟩
  refine .of (has_el ?_ has_self) hd
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))))
  simp only [h, ite_true]; exact List.mem_append_right _ (.head _)

/-! ## The overview -/

/-- Every level of the purpose tree can be opened, from the tree itself. -/
theorem tree_levels (c : Ctx) (l : Level) : ∃ n ∈ c.treeView, Offers n (.level l) := by
  refine ⟨_, .head _, ?_⟩
  have : ∃ w, (l, w) ∈ LEVELS := by cases l <;> simp [LEVELS]
  obtain ⟨w, hw⟩ := this
  exact ⟨_, has_el (.tail _ (List.mem_map_of_mem (f := fun (x : Level × String) => button [.level x.1] [tn x.2] "pbtn") hw)) has_self, by simp [el, Node.on]⟩

theorem overview_tree (c : Ctx) (h : J.l c.P.cat "goals" ≠ []) : ∀ n ∈ c.treeView, Has c.projectPage n := by
  intro n hn
  have hs : Has n n := by
    unfold Ctx.treeView at hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> exact has_self
  unfold Ctx.projectPage; dsimp only
  refine has_el ?_ hs
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  have e : (!(J.l c.P.cat "goals").isEmpty) = true := by simp [h]
  rw [when, e]; exact List.mem_append_right _ hn

/-- The conditions without a proposition have their place on the overview, with their number in its heading; so do the premises
to confirm outside. -/
theorem overview_unformalized (c : Ctx) (h : unformalized c.P ≠ []) :
    Has c.projectPage (c.unformalizedView (unformalized c.P)) ∧
      Says c.projectPage s!"形式化していない条件（{(unformalized c.P).length} 件）" := by
  unfold Ctx.projectPage; dsimp only
  have e : (!(unformalized c.P).isEmpty) = true := by simp [h]
  simp only [when, e, ite_true]
  refine ⟨has_el (List.mem_append_right _ (List.mem_append_left _ (.tail _ (.head _)))) ?_,
    has_el (List.mem_append_right _ (List.mem_append_left _ (.head _))) (has_el (.head _) (has_text _))⟩
  unfold Ctx.unformalizedView; dsimp only; split
  · exact block_seen
  · exact has_self

theorem overview_premises (c : Ctx) (h : c.premiseRows.1 ≠ []) : Has c.projectPage (premiseTable c.premiseRows.1) := by
  unfold Ctx.projectPage; dsimp only
  refine has_el (k := premiseTable c.premiseRows.1) ?_ (.here _ rfl)
  iterate 4 refine List.mem_append_left _ ?_
  exact List.mem_append_right _ (by simp [when, h])

/-- The list has every requirement it is to show, with a way to its page. -/
theorem list_shown (P : Project) (only : Bool) (r : Req) (h : r ∈ P.listed only) : Links (reqsPage P only) (.project P.id (.req r.n none)) := by
  have hz : ∀ (xs : List Req) (f : Req → Option String) (p : Option String), r ∈ xs → ∃ q, (r, q) ∈ xs.zip (p :: xs.map f) := by
    intro xs f
    induction xs with
    | nil => intro p h; cases h
    | cons x xs ih =>
      intro p h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨p, .head _⟩
      · obtain ⟨q, hq⟩ := ih (f x) h; exact ⟨q, .tail _ hq⟩
  obtain ⟨q, hq⟩ := hz _ (fun q => some (J.s q.item "target")) none h
  unfold reqsPage; dsimp only
  refine .of (has_el (k := table' _ _ _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (.head _)))) (.here _ rfl)) ?_
  unfold table'
  refine ⟨link (.project P.id (.req r.n none)) (if J.has r.item "title" then tx (J.s r.item "title") else ["（題名なし）"]), ?_, by simp [link, el, Node.attrs]⟩
  refine has_el (.head _) (has_el (.tail _ (List.mem_flatMap.mpr ⟨(r, q), hq, List.mem_append_right _ (.head _)⟩)) ?_)
  exact has_el (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _))))) (has_el (.head _) has_self)

theorem list_requirements (P : Project) (r : Req) (h : r ∈ P.reqs.toList) : Links (reqsPage P) (.project P.id (.req r.n none)) :=
  list_shown P false r (by simpa [Project.listed] using h)

/-! ## Variables -/

/-- A part of a reading that names a variable carries its binder, and it is marked as chosen exactly if that binder is the
one chosen: parts with the same text and another binder are not. -/
theorem segment_binder (P : Project) (o : Of) (s : String × Nat) (disp : Option String) (picked : Option Nat) (mark : Bool)
    (nd : RNode) (hn : o.R.nodes[s.2]? = some nd) :
    ∃ cls more, (segEl P o s disp picked mark).attrs = .cls cls false ((o.R.nameOf nd).any fun x => picked == some x.1) :: more ∧
      ∀ i x, o.R.nameOf nd = some (i, x) → .binder i ∈ more := by
  unfold segEl; dsimp only
  rw [hn]
  refine ⟨_, _, rfl, fun i x h => ?_⟩
  simp [h]

theorem segment_seen (P : Project) (o : Of) (s : String × Nat) (disp : Option String) (picked : Option Nat) (mark : Bool) :
    Has (segEl P o s disp picked mark) (segEl P o s disp picked mark) := by
  refine .here _ ?_
  unfold segEl; dsimp only [Node.hides]
  simp only [List.any_append, List.any_cons, List.any_nil, Attr.isHide, Bool.or_false, Bool.false_or, Bool.or_eq_false_iff]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> (repeat' split) <;> rfl

theorem line_seen (c : Ctx) (k : String) (o : Of) (i : Nat) (ln : String × List (String × Nat)) (fold : Option (Nat × List Nat)) (hidden : Bool)
    (h : hidden = false) : (c.readingLine k o i ln fold hidden).hides = false := by
  subst h; unfold Ctx.readingLine; dsimp only [el, Node.hides]; cases fold with
  | none => rfl
  | some f => dsimp only; cases c.isOpen (lineKey k f.1) true <;> rfl

/-- A part that stands for a term explains it when it is chosen. -/
theorem segment_term (P : Project) (o : Of) (s : String × Nat) (disp : String) (picked : Option Nat) (mark : Bool) (t : Term)
    (h : termOf P o s.2 = some t) : Offers (segEl P o s (some disp) picked mark) (.term t) :=
  ⟨_, segment_seen P o s (some disp) picked mark, by unfold segEl; simp [Node.on, h]⟩

/-! ## The same place in every display -/

/-- The place looked at is marked in every display of the proposition that shows it. -/
theorem place_marked (xs : List Spotted) (s : Spotted) (h : s ∈ xs) (ha : s.within = none)
    (hd : s.place.startsWith "=" = false ∨ s.disp = .reading ∨ s.disp = .table) :
    marked xs s.place none s.disp s.place none = true := by
  have hl : litIn xs s.disp s.place = some ⟨s.place, false⟩ := by
    unfold litIn; dsimp only
    have h1 : (s.place.startsWith "=" && (s.disp == .formula || s.disp == .lean)) = false := by
      rcases hd with hd | hd | hd <;> simp [hd]
    rw [h1]
    have h2 : ((xs.filter fun x => x.disp == s.disp && x.counts s.place).any (·.place.startsWith s.place)) = true := by
      refine List.any_eq_true.mpr ⟨s, List.mem_filter.mpr ⟨h, by simp [Spotted.counts, ha]⟩, by simp⟩
    simp [h2]
  unfold marked; dsimp only [targets]
  cases hdisp : s.disp <;> rw [hdisp] at hl <;> simp [List.lookup, hl]
  all_goals exact ⟨_, _, .head _, by simp⟩

/-! ## The keyboard -/

/-- A key leads to a part of the display, never out of it, whatever key it is. -/
theorem walk_inside (stops : Array Stop) (byLine : Bool) (i j : Nat) (k : Key) (h : walkTo stops byLine i k = some j) : j < stops.size := by
  unfold walkTo at h; dsimp only at h
  have := (Option.filter_eq_some_iff.mp h).2
  simpa using this

/-- Along the parts every one is reached, and the way back is the way there. -/
theorem walk_along (stops : Array Stop) (byLine : Bool) (i : Nat) (h : i + 1 < stops.size) :
    walkTo stops byLine i .right = some (i + 1) ∧ walkTo stops byLine (i + 1) .left = some i := by
  have h' : i < stops.size := by omega
  simp [walkTo, h, h']

theorem settleProject_panel (a : App) : a.settleProject.ui.panel = a.ui.panel := by
  unfold App.settleProject; dsimp only
  repeat' split
  all_goals first | rfl | (cases a.reveal <;> rfl)

theorem settle_panel : ∀ (n : Nat) (a : App), (App.settle n a).1.ui.panel = a.ui.panel
  | 0, a => settleProject_panel a
  | n + 1, a => by
    have h := settleProject_panel a
    unfold App.settle; simp only; split
    · rw [settle_panel n]; exact h
    · exact h

theorem answer_panel (a : App) (cmds : List Cmd) (pr : Bool) (h : Option Path) :
    (a.answer .page cmds pr h).1.ui.panel = a.ui.panel := settle_panel 64 a

/-- Escape closes an explanation from everywhere. -/
theorem escape_closes (a : App) (p : Path) (pl : Bool) (h : a.ui.panel ≠ []) : (a.press p "Escape" pl).1.ui.panel = [] := by
  have h' : a.ui.panel.isEmpty = false := by simp [h]
  unfold App.press; simp only [ite_true, h', Bool.not_false]
  rw [answer_panel]; unfold App.closePanel; simp [h']

/-! ## Addresses -/

/-- The address of a condition leads to its requirement, with the condition open and in view. -/
theorem condition_address (a : App) (hash id name : String) (n : Nat) (state : Json)
    (h : Route.parse hash = .project id (.named name (some n))) (hs : stateOf hash state = none) :
    (a.go hash state).ui.route = .project id (.named name (some n)) ∧ (a.go hash state).aim = some (.id s!"c{n}" true) := by
  simp [App.go, h, hs, aimOf, Page.condition]

theorem condition_page (c : Ctx) (name : String) (cond : Option Nat) (r : Req) (h : c.P.reqs.toList.filter (fun r => J.s r.item "id" == name) = [r]) :
    c.content (.named name cond) = (.req r.n, c.reqPage r cond) := by
  simp only [Ctx.content, h]

/-- The list of projects has every project, with a way to it. -/
theorem home_projects (list : List Json) (p : Json) (h : p ∈ list) : Links (homePage list) (.project (J.s p "id") (.overview .top)) := by
  unfold homePage; dsimp only
  refine .of (has_el (List.mem_append_right _ (.tail _ (.tail _ (.head _)))) has_self) ?_
  exact ⟨_, has_el (List.mem_map_of_mem h) (has_el (.head _) has_self), by simp [el, Node.attrs]⟩

/-! ## Nothing of a catalog becomes markup, code or an address outside the page -/

theorem tag_safe (t : Tag) : t.name ∉ ["script", "style", "iframe", "object", "embed", "img", "link", "form", "input", "meta", "base"] := by
  cases t <;> decide

/-- Every name an attribute of the page can have. None of them runs code or loads something. -/
def ATTRIBUTES : List String :=
  ["class", "id", "href", "title", "role", "lang", "type", "tabindex", "hidden", "open", "scope", "rowspan", "colspan",
   "aria-label", "aria-expanded", "aria-hidden", "aria-controls", "aria-orientation", "aria-valuemin", "aria-valuemax", "aria-valuenow",
   "data-disp", "data-p", "data-a", "data-n", "data-vr", "data-al", "data-v", "data-c", "data-r", "data-of", "data-st", "data-rec",
   "data-cnt", "data-fact", "data-prop", "data-run", "data-role", "data-sql", "data-t", "data-k", "data-l", "data-folded", "data-mc",
   "data-rq", "data-sub", "data-texts"]

theorem attr_safe (a : Attr) : a.pair.1 ∈ ATTRIBUTES ∧ (a.pair.1 = "href" → ∃ t, a.pair.2 = "#/" ++ t) := by
  cases a with
  | mark m v => cases m <;> simp [Attr.pair, Mark.name, ATTRIBUTES]
  | href r => exact ⟨by simp [Attr.pair, ATTRIBUTES], fun _ => ⟨r.rest, rfl⟩⟩
  | _ => simp [Attr.pair, ATTRIBUTES]

end Flowtract.Viewer
