import Flowtract.Viewer.UpdateSound

/-!
# Flowtract.Viewer.Offered — what every page offers, and what the operations do

`Has`: an element is part of a page. The theorems say for the pages the viewer really shows (`Reachable`) which operations,
addresses and texts are on them in every state, and what choosing one does to the state.
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)

/-- Whether an element itself is out of sight. -/
def Node.hides : Node → Bool
  | .el _ as _ _ => as.any Attr.isHide
  | _ => false

/-- The children a reader sees: none of an element out of sight, the heading alone of a closed block. -/
def seen (t : Tag) (as : List Attr) (ks : List Node) : List Node :=
  if as.any Attr.isHide then [] else if t == .details && !as.any Attr.isOpened then ks.take 1 else ks

/-- 意味: 部分がページの中にあり、隠れていないこと。隠された要素の中のものと、閉じた塊の見出しのほかのものは、含まない。

An element or a text is on a page, in sight: neither hidden nor inside a closed block. -/
inductive Has : Node → Node → Prop
  | here (n : Node) (h : n.hides = false) : Has n n
  | kid {t : Tag} {as : List Attr} {on : On} {ks : List Node} {k x : Node} : k ∈ seen t as ks → Has k x → Has (.el t as on ks) x

/-- The page offers an operation: an element of it carries the operation. -/
def Offers (n : Node) (x : Act) : Prop := ∃ e, Has n e ∧ x ∈ e.on.click
/-- The page has a link to an address. -/
def Links (n : Node) (r : Route) : Prop := ∃ e, Has n e ∧ .href r ∈ e.attrs
/-- The page has a piece of text. -/
def Says (n : Node) (s : String) : Prop := Has n (.text s)

/-- An element whose children are out of sight. -/
def shut (t : Tag) (as : List Attr) : Bool := as.any Attr.isHide || (t == .details && !as.any Attr.isOpened)

/-- An element of which something is in sight is in sight itself. -/
theorem Has.self {n x : Node} (h : Has n x) : Has n n := by
  cases h with
  | here _ h => exact .here _ h
  | @kid t as on ks k _ hk _ =>
    refine .here _ ?_
    unfold seen at hk
    cases hh : as.any Attr.isHide with
    | false => exact hh
    | true => rw [hh] at hk; cases hk

theorem seen_open {t : Tag} {as : List Attr} (ks : List Node) (h : shut t as = false) : seen t as ks = ks := by
  simp only [shut, Bool.or_eq_false_iff] at h; simp [seen, h.1, h.2]

theorem any_cls (f : Attr → Bool) (hf : ∀ s a b, f (.cls s a b) = false) (cls : String) (as : List Attr) :
    (if cls = "" then as else .cls cls false false :: as).any f = as.any f := by split <;> simp [hf]

theorem has_kid {t : Tag} {kids : H} {as : List Attr} {on : On} {k x : Node} (h : k ∈ kids) (hx : Has k x) (hs : shut t as = false := by rfl) :
    Has (.el t as on kids) x := .kid (by rw [seen_open kids hs]; exact h) hx

theorem has_el {t : Tag} {kids : H} {cls : String} {as : List Attr} {on : On} {k x : Node} (h : k ∈ kids) (hx : Has k x)
    (hs : shut t as = false := by rfl) : Has (el t kids cls as on) x :=
  has_kid h hx (by unfold shut at hs ⊢; rw [any_cls _ (fun _ _ _ => rfl), any_cls _ (fun _ _ _ => rfl)]; exact hs)

/-- An element made without the attribute that hides it is in sight. -/
theorem has_self {t : Tag} {kids : H} {cls : String} {as : List Attr} {on : On} (hs : as.any Attr.isHide = false := by rfl) :
    Has (el t kids cls as on) (el t kids cls as on) := .here _ (by simp only [el, Node.hides]; rw [any_cls _ (fun _ _ _ => rfl)]; exact hs)

theorem has_text (s : String) : Has (.text s) (.text s) := .here _ rfl

/-- The heading of a block is in sight whether the block is open or closed. -/
theorem block_head {key : String} {o keep always : Bool} {sum : H} {f : Unit → H} {cls : String} {as : List Attr} {k x : Node}
    (h : k ∈ sum) (hx : Has k x) (ha : as.any Attr.isHide = false := by rfl) : Has (block key o keep sum f cls as always) x := by
  have hs : Has (el .summary sum) x := has_el h hx
  have hh : (if o then Attr.opened :: as else as).any Attr.isHide = false := by cases o <;> simpa [Attr.isHide] using ha
  unfold block el
  refine .kid (k := el .summary sum) ?_ hs
  unfold seen
  rw [any_cls _ (fun _ _ _ => rfl), any_cls _ (fun _ _ _ => rfl), hh]
  have hb : ∀ (b : Bool) (m : Node) (ms : List Node), m ∈ if b then (m :: ms).take 1 else m :: ms := by intro b m ms; cases b <;> simp
  exact hb _ _ _

/-- The content of an open block is in sight. -/
theorem block_body {key : String} {o keep always : Bool} {sum : H} {f : Unit → H} {cls : String} {as : List Attr} {k x : Node}
    (ho : o = true) (h : k ∈ f ()) (hx : Has k x) (ha : as.any Attr.isHide = false := by rfl) : Has (block key o keep sum f cls as always) x := by
  subst ho; unfold block
  exact has_el (List.mem_cons_of_mem _ (by simpa using h)) hx (by simp only [shut, ite_true, List.any_cons, ha]; rfl)

/-- A block is in sight, open or closed. -/
theorem block_seen {key : String} {o keep always : Bool} {sum : H} {f : Unit → H} {cls : String} {as : List Attr}
    (ha : as.any Attr.isHide = false := by rfl) : Has (block key o keep sum f cls as always) (block key o keep sum f cls as always) :=
  has_self (by cases o <;> simpa [Attr.isHide] using ha)

/-! Neighbours: a run of elements that stands in a list without a gap. -/

theorem infix_left {α : Type} {x a : List α} (b : List α) (h : x <:+: a) : x <:+: a ++ b := h.trans (List.prefix_append _ _).isInfix

theorem infix_right {α : Type} {x b : List α} (a : List α) (h : x <:+: b) : x <:+: a ++ b := h.trans (List.suffix_append _ _).isInfix

theorem infix_piece {α β : Type} (f : α → List β) {l : List α} {a : α} (h : a ∈ l) : f a <:+: l.flatMap f := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem h
  exact ⟨p.flatMap f, q.flatMap f, by simp⟩

theorem infix_commas {xs : List H} {x : H} (h : x ∈ xs) (b : String) : x <:+: commas xs b := by
  cases h with
  | head => exact (List.prefix_append _ _).isInfix
  | tail _ h => exact infix_right _ ((List.infix_cons (List.infix_refl _)).trans (infix_piece (fun y => (b : Node) :: y) h))

/-- The parts of a text of the author are in sight. -/
theorem tx_seen (s : String) (y : Node) (h : y ∈ tx s) : Has y y := by
  have hg : ∀ (xs : List String) (y : Node), y ∈ tx.go xs → y.hides = false := by
    intro xs
    induction xs using tx.go.induct with
    | case1 a b r rs ih =>
      intro y hy
      simp only [tx.go, List.mem_cons] at hy
      rcases hy with rfl | rfl | hy
      · rfl
      · split <;> rfl
      · exact ih y hy
    | _ => intro y hy; simp only [tx.go] at hy; revert hy; repeat' split
           all_goals simp; try (rintro rfl; rfl)
  refine .here _ ?_
  unfold tx at h; split at h
  · split at h <;> simp at h; subst h; rfl
  · exact hg _ _ h

theorem Has.trans {a b c : Node} (h : Has a b) (h' : Has b c) : Has a c := by
  induction h with
  | here => exact h'
  | kid hk _ ih => exact .kid hk (ih h')

theorem Offers.of {a b : Node} {x : Act} (h : Has a b) : Offers b x → Offers a x := fun ⟨e, he, hx⟩ => ⟨e, h.trans he, hx⟩
theorem Links.of {a b : Node} {r : Route} (h : Has a b) : Links b r → Links a r := fun ⟨e, he, hx⟩ => ⟨e, h.trans he, hx⟩

/-! ## Places that cannot be read take nothing else from a page -/

theorem fills_mem (b : List (Need × String)) : ∀ (ks : List Node) (k : Node), k ∈ ks → k.fill b ∈ Node.fills b ks
  | _ :: _, _, .head _ => by simp [Node.fills]
  | _ :: ks, k, .tail _ h => by simp [Node.fills, fills_mem b ks k h]

theorem fills_seen (b : List (Need × String)) (t : Tag) (as : List Attr) (ks : List Node) (k : Node) (h : k ∈ seen t as ks) :
    k.fill b ∈ seen t as (Node.fills b ks) := by
  unfold seen at h ⊢; split
  · rename_i h1; simp [h1] at h
  · rename_i h1; simp only [h1, Bool.false_eq_true, ite_false] at h; split
    · rename_i h2; simp only [h2, ite_true] at h
      cases ks with
      | nil => simp at h
      | cons x xs => simp at h; subst h; simp [Node.fills]
    · rename_i h2; simp only [h2, Bool.false_eq_true, ite_false] at h; exact fills_mem b ks k h

theorem hides_fill (b : List (Need × String)) (n : Node) : (n.fill b).hides = n.hides := by
  cases n with
  | wait ns => simp only [Node.fill]; split <;> simp [el, Node.hides, Attr.isHide]
  | _ => simp [Node.fill, Node.hides]

theorem has_fill (b : List (Need × String)) {n x : Node} (h : Has n x) : Has (n.fill b) (x.fill b) := by
  induction h with
  | here n h => exact .here _ (by rw [hides_fill]; exact h)
  | @kid t as on ks k x hk _ ih =>
    have e : (Node.el t as on ks).fill b = .el t as on (Node.fills b ks) := by simp [Node.fill]
    rw [e]; exact .kid (fills_seen b t as ks k hk) ih

theorem offers_fill (b : List (Need × String)) {n : Node} {x : Act} : Offers n x → Offers (n.fill b) x := fun ⟨e, he, hx⟩ =>
  ⟨e.fill b, has_fill b he, by cases e <;> simp_all [Node.fill, Node.on]⟩

theorem links_fill (b : List (Need × String)) {n : Node} {r : Route} : Links n r → Links (n.fill b) r := fun ⟨e, he, hx⟩ =>
  ⟨e.fill b, has_fill b he, by cases e <;> simp_all [Node.fill, Node.attrs]⟩

theorem says_fill (b : List (Need × String)) {n : Node} {s : String} (h : Says n s) : Says (n.fill b) s := by
  have := has_fill b h; simp only [Node.fill] at this; exact this

/-! ## An element of a page can be chosen, and choosing it runs what it carries -/

theorem seen_sub {t : Tag} {as : List Attr} {ks : List Node} {k : Node} (h : k ∈ seen t as ks) : k ∈ ks := by
  unfold seen at h; split at h
  · simp at h
  · split at h
    · exact List.mem_of_mem_take h
    · exact h

theorem has_at {n x : Node} (h : Has n x) : ∃ p, n.at' p = some x := by
  induction h with
  | here n => exact ⟨[], rfl⟩
  | @kid t as on ks k x hk _ ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem (seen_sub hk)
    exact ⟨i :: p, by simp [Node.at', Node.kids, List.getElem?_eq_getElem hi, he, hp]⟩

theorem hits_head : ∀ (p : Path) (n x : Node) (at' : Path) (acc : List Hit), n.at' p = some x →
    ∃ q rest, hits.go n p at' acc = ⟨x, q⟩ :: rest
  | [], n, x, at', acc, h => by simp [Node.at'] at h; exact ⟨_, _, by rw [hits.go, h]⟩
  | i :: p, n, x, at', acc, h => by
    simp only [Node.at', Option.bind_eq_some_iff] at h
    obtain ⟨k, hk, h⟩ := h
    unfold hits.go; simp only [hk]; exact hits_head p k x _ _ h

theorem choice_mono (x : Act) : ∀ (hs : List Hit) (ctl : Bool) (c : Choice), x ∈ c.acts → x ∈ (choice.go ctl hs c).1.acts
  | [], _, _, h => by simpa [choice.go] using h
  | e :: rest, ctl, c, h => by
    unfold choice.go; dsimp only
    split <;> split <;> first
      | (simp [h]; done)
      | exact choice_mono x rest _ _ (by simp [h])

theorem choice_first (x : Act) (e : Hit) (rest : List Hit) (h : x ∈ e.node.on.click) : x ∈ (choice (e :: rest)).acts := by
  have hg : x ∈ (choice.go false (e :: rest) {}).1.acts := by
    unfold choice.go; dsimp only
    split <;> split <;> first
      | (simp [h]; done)
      | exact choice_mono x rest _ _ (by simp [h])
  unfold choice; dsimp only; split
  · exact List.mem_append_left _ hg
  · exact hg

/-- Whatever a page offers can be chosen: there is a place on it whose click runs the operation. -/
theorem offered_runs (n : Node) (x : Act) (h : Offers n x) : ∃ p, x ∈ (choice (hits n p)).acts := by
  obtain ⟨e, he, hx⟩ := h
  obtain ⟨p, hp⟩ := has_at he
  obtain ⟨q, rest, hh⟩ := hits_head p n e [] [] hp
  exact ⟨p, by unfold hits; rw [hh]; exact choice_first x ⟨e, q⟩ rest hx⟩

/-! ## The page shown is made from the state -/

/-- The parts of the state of the screen that a mark or the place of the keyboard changes. -/
def Ui.still (u : Ui) : Ui := { u with look := none, walks := [] }

/-- The page is that of the state — of its data and of what the reader turned —, with the reasons in the places that cannot be
read. -/
def App.Made (a : App) : Prop := ∃ b : App, b.ui.still = a.ui.still ∧ b.store = a.store ∧ b.names = a.names ∧ a.base = b.page.fill b.seek.broken

mutual
theorem fill_nil : ∀ n : Node, n.fill [] = n
  | .text _ => by simp [Node.fill]
  | .wait ns => by
    have : ns.findSome? (fun _ => (none : Option String)) = none := by simp [List.findSome?_eq_none_iff]
    simp only [Node.fill, List.lookup_nil, this]
  | .el _ _ _ ks => by simp [Node.fill, fills_nil ks]
theorem fills_nil : ∀ ks : List Node, Node.fills [] ks = ks
  | [] => by simp [Node.fills]
  | k :: ks => by simp [Node.fills, fill_nil k, fills_nil ks]
end

attribute [local irreducible] App.page App.seek App.settleProject

theorem make_made (a : App) : (a.make a.seek.broken).Made := by
  refine ⟨a, rfl, rfl, rfl, ?_⟩
  unfold App.make; dsimp only; split
  · rename_i h; rw [List.isEmpty_iff.mp h, fill_nil]
  · rfl

theorem settle_made : ∀ (n : Nat) (a : App), (App.settle n a).1.Made
  | 0, a => make_made _
  | n + 1, a => by
    unfold App.settle; simp only
    split
    · exact settle_made n _
    · exact make_made _

theorem refresh_made (a : App) : a.refresh.1.Made := settle_made 64 a

theorem answer_made (a : App) (st : Stir) (cmds : List Cmd) (pr : Bool) (h : Option Path) (hs : st ≠ .page → a.Made) :
    (a.answer st cmds pr h).1.Made := by
  cases st with
  | page => exact refresh_made a
  | nothing => exact hs (by simp)
  | marks => exact hs (by simp)

theorem made_of {a b : App} (h : a.Made) (hu : a.ui.still = b.ui.still) (hs : b.store = a.store) (hn : b.names = a.names)
    (hb : b.base = a.base) : b.Made := by
  obtain ⟨c, h1, h2, h3, h4⟩ := h; exact ⟨c, h1.trans hu, h2.trans hs.symm, h3.trans hn.symm, hb.trans h4⟩

attribute [local irreducible] App.answer App.refresh dress diff

theorem choose_made (a : App) (h : a.Made) (p : Path) (pr : Bool) : (a.choose p pr).1.Made := by
  unfold App.choose; dsimp only; split
  · exact answer_made _ _ _ _ _ fun _ => h
  · exact answer_made _ _ _ _ _ (by simp)

theorem press_made (a : App) (h : a.Made) (p : Path) (k : String) (pl : Bool) : (a.press p k pl).1.Made := by
  unfold App.press; dsimp only
  repeat' split
  all_goals first
    | (refine answer_made _ .nothing _ _ _ fun _ => ?_; exact h)
    | exact answer_made _ .page _ _ _ (by simp)
    | (refine answer_made _ .marks _ _ _ fun _ => ?_; exact made_of h rfl rfl rfl rfl)
    | exact choose_made a h _ _

/-- Once the page has been made, every message leaves the page of the state on the screen. -/
theorem update_made (a : App) (m : Msg) (h : a.Made) : (update a m).1.Made := by
  cases m with
  | click p => exact choose_made a h p false
  | key p k pl => exact press_made { a with aim := none } (made_of h rfl rfl rfl rfl) p k pl
  | _ =>
    simp only [update, App.lookTo]
    repeat' split
    all_goals first
      | (refine answer_made _ .nothing _ _ _ fun _ => ?_; first | exact h | exact made_of h rfl rfl rfl rfl)
      | exact answer_made _ .page _ _ _ (by simp)
      | (refine answer_made _ .marks _ _ _ fun _ => ?_; exact made_of h rfl rfl rfl rfl)

/-- The states of the page from its first message on. -/
inductive Running : App → Prop
  | start (a : App) (parts : List String) (hash : String) (state : Json) (window : Nat) (kept : List (String × String)) :
      Running (update a (.start parts hash state window kept)).1
  | step (a : App) (m : Msg) : Running a → Running (update a m).1

theorem running_made (a : App) (h : Running a) : a.Made := by
  induction h with
  | start => exact answer_made _ .page _ _ _ (by simp)
  | step a m _ ih => exact update_made a m ih

/-! ## Which page it is -/

/-- What a page is made from is the state: its route, its project, everything the reader turned. -/
theorem view_ui (a : App) : a.view.2.1.ui = a.ui := by
  unfold App.view; dsimp only; repeat' split
  all_goals rfl

theorem view_page (a : App) (pg : Page) (h : a.view.1 = .page pg) :
    ∃ id, a.ui.route = .project id pg ∧ a.store.project id = .is a.view.2.1.P := by
  unfold App.view at h ⊢; dsimp only at h ⊢; repeat' split at h
  all_goals simp_all

/-! ## The frame: on every screen -/

section
variable (c : Ctx) (v : View)

theorem screen_around : ∃ i t m, c.screen v = c.around i t m := by cases v <;> exact ⟨_, _, _, rfl⟩

theorem screen_drawer : Offers (c.screen v) .drawer := by
  obtain ⟨i, t, m, h⟩ := screen_around c v; rw [h]
  exact ⟨_, has_el (.head _) (has_el (.head _) has_self), by simp [el, Node.on]⟩

theorem screen_help : Offers (c.screen v) (.term .help) := by
  obtain ⟨i, t, m, h⟩ := screen_around c v; rw [h]
  exact ⟨_, has_el (.head _) (has_el (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) has_self), by simp [el, Node.on]⟩

theorem screen_home : Links (c.screen v) .home := by
  obtain ⟨i, t, m, h⟩ := screen_around c v; rw [h]
  exact ⟨_, has_el (.head _) (has_el (.tail _ (.tail _ (.head _))) has_self), by simp [el, Node.attrs]⟩

theorem edge_seen (u : Ui) : (edge u).hides = false := by unfold edge; cases u.drag <;> rfl

theorem screen_edge : Has (c.screen v) (edge c.ui) := by
  obtain ⟨i, t, m, h⟩ := screen_around c v; rw [h]
  exact has_el (.tail _ (.head _)) (has_el (.tail _ (.head _)) (.here _ (edge_seen _)))

/-- What an open explanation is made of is on the screen. -/
theorem screen_panel (hp : c.ui.panel ≠ []) : Has (c.screen v) c.panel := by
  obtain ⟨i, t, m, h⟩ := screen_around c v; rw [h]
  refine has_el (.tail _ (.head _)) (has_el (.tail _ (.tail _ (.tail _ (.head _)))) (.here _ ?_))
  unfold Ctx.panel; simp [hp, el, Node.hides, Attr.isHide]

theorem panel_open (hp : c.ui.panel ≠ []) : shut .aside (.id "panel" :: (if c.ui.panel.isEmpty then [.hide] else []) ++ [.label "用語の説明"]) = false := by
  simp [hp]; rfl

/-- An explanation can be closed from the explanation itself; and led back, where it was chosen in another. -/
theorem panel_close (hp : c.ui.panel ≠ []) : Offers c.panel .close ∧ (c.ui.panel.length ≥ 2 → Offers c.panel .back) := by
  unfold Ctx.panel
  refine ⟨⟨_, has_el (.head _) (has_el (.tail _ (.tail _ (.head _))) has_self) (panel_open c hp), by simp [el, Node.on]⟩, fun h2 => ?_⟩
  have : ¬ c.ui.panel.length < 2 := by omega
  exact ⟨_, has_el (.head _) (has_el (.head _) (has_self (by simp [this, Attr.isHide]))) (panel_open c hp), by simp [el, Node.on]⟩

/-- The explanation that is open is that of the term chosen last. -/
theorem panel_term (p : String) (t : Term) (rest : List (String × Term)) (hp : c.ui.panel = (p, t) :: rest) (h b : H)
    (ht : c.termView "t" t = .ok (h, b)) (x : Node) (hx : x ∈ h ∨ x ∈ b) (hs : x.hides = false) : Has c.panel x := by
  have ho := panel_open c (by simp [hp])
  unfold Ctx.panel; simp only [hp] at ho ⊢; simp only [ht]
  rcases hx with hx | hx
  · exact has_el (.head _) (has_el (.tail _ (.head _)) (has_el hx (.here _ hs))) ho
  · exact has_el (.tail _ (.head _)) (has_kid hx (.here _ hs)) ho

variable (pg : Page)

theorem screen_side {x : Node} (h : x ∈ sideOf c.P (c.content pg).1) (hs : x.hides = false) : Has (c.screen (.page pg)) x :=
  has_el (.tail _ (.head _)) (has_el (.head _) (has_el (kids := sideOf c.P (c.content pg).1) h (.here _ hs)))

theorem screen_main {x : Node} (h : Has (c.content pg).2 x) : Has (c.screen (.page pg)) x :=
  has_el (.tail _ (.head _)) (has_el (.tail _ (.tail _ (.head _))) (has_el (.tail _ (.head _)) h))
end

/-- On the page of any address of a project, the navigation leads to the main pages and to every requirement. -/
theorem navigation (c : Ctx) (pg : Page) :
    (∀ p ∈ [Page.overview .top, .reqs, .words], Links (c.screen (.page pg)) (.project c.P.id p)) ∧
    (c.P.delta.isSome → Links (c.screen (.page pg)) (.project c.P.id .diff)) ∧
    ∀ r ∈ c.P.reqs.toList, Links (c.screen (.page pg)) (.project c.P.id (.req r.n none)) := by
  have hn (r : Route) (ks : H) (cls : String) : Links (navLink r ks cls) r :=
    ⟨_, .here _ (by unfold navLink; simp only [Node.hides]; split <;> rfl), by unfold navLink; split <;> simp [Node.attrs]⟩
  have hl {t : Tag} {kids : H} {cls : String} {as : List Attr} {on : On} {k : Node} {r : Route} (h : k ∈ kids) (hk : Links k r)
      (hs : shut t as = false := by rfl) : Links (el t kids cls as on) r := let ⟨e, he, hx⟩ := hk; ⟨e, has_el h he hs, hx⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    refine .of (screen_side c pg (.head _) rfl) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hl (.head _) (hn _ _ _)
    · exact hl (.tail _ (.head _)) (hn _ _ _)
    · exact hl (List.mem_append_right _ (.head _)) (hn _ _ _)
  · intro hd
    refine .of (screen_side c pg (.head _) rfl) ?_
    exact hl (List.mem_append_left _ (List.mem_append_right _ (by simp [when, hd]; rfl))) (hn _ _ _)
  · intro r hr
    have hs : Links (sideReq c.P (c.content pg).1 r) (.project c.P.id (.req r.n none)) := hl (.head _) (hn _ _ _)
    refine .of (screen_side c pg (x := el .ul ((c.P.reqs.toList.filter fun q => J.s q.item "target" == J.s r.item "target").map
      (sideReq c.P (c.content pg).1)) "rq") ?_ rfl) (hl (List.mem_map_of_mem (by simp [hr])) hs)
    unfold sideOf
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨J.s r.item "target", ?_, by simp⟩))
    simp only [List.mem_eraseDups, List.mem_map]; exact ⟨r, hr, rfl⟩

/-! ## Marks take nothing from a page -/

section
variable (u : Ui)

theorem dresses_mem : ∀ (ks : List Node) (l : Lamp) (n : Nat) (k : Node), k ∈ ks → ∃ n', (dress u l n' k).1 ∈ (dresses u l n ks).1
  | _ :: _, l, n, _, .head _ => ⟨n, by simp [dresses]⟩
  | _ :: ks, l, n, k, .tail _ h => by
    obtain ⟨n', h'⟩ := dresses_mem ks l (dress u l n _).2 k h
    exact ⟨n', by simp only [dresses]; exact .tail _ h'⟩

theorem dresses_mem' (ks : List Node) (l : Lamp) (n : Nat) (k : Node) (h : k ∈ ks) :
    ∃ l' n', (dress u l' n' k).1 ∈ (dresses u l n ks).1 := let ⟨n', h⟩ := dresses_mem u ks l n k h; ⟨l, n', h⟩

theorem mem_light {x : Attr} (hx : ∀ s a b, x ≠ .cls s a b) : ∀ as : List Attr, x ∈ as → x ∈ light as
  | .cls s a b :: as, h => by
    rcases List.mem_cons.mp h with h | h
    · exact absurd h (hx _ _ _)
    · simp [light, h]
  | a :: as, h => by
    rcases List.mem_cons.mp h with h | h
    · subst h; cases x <;> simp_all [light]
    · have := mem_light hx as h; cases a <;> simp_all [light]

theorem mem_spanned (b : Bool) {x : Attr} (hx : ∀ s a b, x ≠ .cls s a b) : ∀ as : List Attr, x ∈ as → x ∈ spanned b as
  | .cls s a c :: as, h => by
    rcases List.mem_cons.mp h with h | h
    · exact absurd h (hx _ _ _)
    · simp [spanned, h]
  | a :: as, h => by
    rcases List.mem_cons.mp h with h | h
    · subst h; cases x <;> simp_all [spanned]
    · have := mem_spanned b hx as h; cases a <;> simp_all [spanned]

/-- An attribute the marks never touch: any but the look of an element and its place in the order of the keyboard. -/
def Attr.kept : Attr → Bool
  | .cls .. | .tab _ => false
  | _ => true

theorem lamp_mem (l : Lamp) (st : Bool) (x : Attr) (hx : x.kept = true) (as : List Attr) (h : x ∈ as) : x ∈ l.attrs st as := by
  have hc : ∀ s a b, x ≠ .cls s a b := by rintro s a b rfl; simp [Attr.kept] at hx
  have h1 : x ∈ (if l.lights as then light as else as) := by
    split
    · exact mem_light hc _ h
    · exact h
  unfold Lamp.attrs; dsimp only
  generalize (if l.lights as then light as else as) = bs at h1
  have h2 : x ∈ (match l.lines, bs.findSome? Attr.line? with
      | h :: ls, some i => if i = h then spanned true bs else if ls.contains i then spanned false bs else bs
      | _, _ => bs) := by
    repeat' split
    all_goals first | exact h1 | exact mem_spanned _ hc _ h1
  split
  · refine List.mem_map.mpr ⟨_, h2, ?_⟩
    cases x <;> first | rfl | simp [Attr.kept] at hx
  · exact h2

theorem lamp_any (l : Lamp) (st : Bool) (as : List Attr) (f : Attr → Bool) (hc : ∀ s a b, f (.cls s a b) = false)
    (ht : ∀ a b, f (.tab a) = f (.tab b)) : (l.attrs st as).any f = as.any f := by
  have h1 : ∀ as : List Attr, (light as).any f = as.any f := by
    intro as; induction as with
    | nil => simp only [light, List.any_cons, hc, List.any_nil, Bool.or_false]
    | cons a as ih => cases a <;> simp only [light, List.any_cons, hc, ih]
  have h2 : ∀ (b : Bool) (as : List Attr), (spanned b as).any f = as.any f := by
    intro b as; induction as with
    | nil => rfl
    | cons a as ih => cases a <;> simp only [spanned, List.any_cons, hc, ih]
  have h3 : ∀ as : List Attr, (stopHere as).any f = as.any f := by
    intro as; induction as with
    | nil => rfl
    | cons a as ih =>
      have e : stopHere (a :: as) = (match a with | .tab _ => .tab true | a => a) :: stopHere as := rfl
      rw [e, List.any_cons, List.any_cons, ih]; cases a <;> first | rfl | (dsimp only; rw [ht true])
  unfold Lamp.attrs; dsimp only
  repeat' split
  all_goals simp only [h1, h2, h3]

theorem lamp_shut (l : Lamp) (st : Bool) (t : Tag) (as : List Attr) (ks : List Node) : seen t (l.attrs st as) ks = seen t as ks := by
  unfold seen; rw [lamp_any l st as _ (fun _ _ _ => rfl) (fun _ _ => rfl), lamp_any l st as _ (fun _ _ _ => rfl) (fun _ _ => rfl)]

theorem dresses_seen (t : Tag) (as : List Attr) (ks : List Node) (l : Lamp) (n : Nat) (k : Node) (h : k ∈ seen t as ks) :
    ∃ l' n', (dress u l' n' k).1 ∈ seen t as (dresses u l n ks).1 := by
  unfold seen at h ⊢; split at h
  · simp at h
  · rename_i h1; simp only [h1, Bool.false_eq_true, ite_false]; split at h
    · rename_i h2; simp only [h2, ite_true]
      cases ks with
      | nil => simp at h
      | cons x xs => simp at h; subst h; exact ⟨l, n, by simp [dresses]⟩
    · rename_i h2; simp only [h2, Bool.false_eq_true, ite_false]; exact dresses_mem' u ks l n k h

theorem dress_eq (l : Lamp) (n : Nat) (t : Tag) (as : List Attr) (on : On) (ks : List Node) :
    ∃ (l1 : Lamp) (b : Bool) (ks' : List Node), (dress u l n (.el t as on ks)).1 = .el t (l1.attrs b as) on ks' ∧
      (ks' = ks ∨ ∃ l2 m, ks' = (dresses u l2 m ks).1) := by
  unfold dress; dsimp only
  split
  · exact ⟨_, _, _, rfl, .inr ⟨_, _, rfl⟩⟩
  · split
    · exact ⟨_, _, _, rfl, .inl rfl⟩
    · exact ⟨_, _, _, rfl, .inr ⟨_, _, rfl⟩⟩

/-- An element with its marks is the same element: its kind, what it answers, its address; and what is in it stays in it. -/
theorem dress_el (l : Lamp) (n : Nat) (t : Tag) (as : List Attr) (on : On) (ks : List Node) :
    ∃ as' ks', (dress u l n (.el t as on ks)).1 = .el t as' on ks' ∧ (∀ x ∈ as, x.kept = true → x ∈ as') ∧
      as'.any Attr.isHide = as.any Attr.isHide ∧
      ∀ k ∈ seen t as ks, k ∈ seen t as' ks' ∨ ∃ l' n', (dress u l' n' k).1 ∈ seen t as' ks' := by
  obtain ⟨l1, b, ks', he, hk⟩ := dress_eq u l n t as on ks
  refine ⟨_, _, he, fun x h hx => lamp_mem l1 b x hx as h, lamp_any l1 b as _ (fun _ _ _ => rfl) (fun _ _ => rfl), fun k h => ?_⟩
  rw [lamp_shut]
  rcases hk with rfl | ⟨l2, m, rfl⟩
  · exact .inl h
  · exact .inr (dresses_seen u t as ks l2 m k h)

theorem has_dress {n x : Node} (h : Has n x) : ∀ (l : Lamp) (k : Nat),
    Has (dress u l k n).1 x ∨ ∃ l' k', Has (dress u l k n).1 (dress u l' k' x).1 := by
  induction h with
  | here n hn =>
    intro l k; refine .inr ⟨l, k, .here _ ?_⟩
    cases n with
    | el t as on ks => obtain ⟨as', ks', he, _, hh, _⟩ := dress_el u l k t as on ks; rw [he]; exact hh.trans hn
    | _ => simp [dress, Node.hides]
  | @kid t as on ks k x hk hx ih =>
    intro l n
    obtain ⟨as', ks', he, _, _, hks⟩ := dress_el u l n t as on ks
    rw [he]
    rcases hks k hk with h1 | ⟨l1, n1, h1⟩
    · exact .inl (.kid h1 hx)
    · rcases ih l1 n1 with h2 | ⟨l2, n2, h2⟩
      · exact .inl (.kid h1 h2)
      · exact .inr ⟨l2, n2, .kid h1 h2⟩

theorem says_dress {n : Node} {s : String} (l : Lamp) (k : Nat) (h : Says n s) : Says (dress u l k n).1 s := by
  rcases has_dress u h l k with h' | ⟨l', k', h'⟩
  · exact h'
  simp only [dress] at h'; exact h'
end

/-! ## What is on the screen in every running state -/

/-- An element drawn with its marks, or with a reason in its place, answers the same and has the same attributes, its look apart. -/
theorem on_dress (u : Ui) {n x : Node} (l : Lamp) (k : Nat) (h : Has n x) :
    ∃ y, Has (dress u l k n).1 y ∧ y.on = x.on ∧ ∀ z ∈ x.attrs, z.kept = true → z ∈ y.attrs := by
  rcases has_dress u h l k with h' | ⟨l', k', h'⟩
  · exact ⟨x, h', rfl, fun _ hz _ => hz⟩
  refine ⟨_, h', ?_⟩
  cases x with
  | el t as on ks => obtain ⟨_, _, h, ha, _⟩ := dress_el u l' k' t as on ks; rw [h]; exact ⟨rfl, ha⟩
  | _ => simp [dress, Node.on, Node.attrs]

theorem on_fill (b : List (Need × String)) (x : Node) : (x.fill b).on = x.on ∧ ∀ z ∈ x.attrs, z ∈ (x.fill b).attrs := by
  cases x with
  | wait ns => simp only [Node.fill]; cases ns.findSome? (b.lookup ·) <;> exact ⟨rfl, by simp [Node.attrs]⟩
  | _ => simp [Node.fill, Node.on, Node.attrs]

/-- 意味: 状態の画面に、その状態の内容と表示先から作った画面のすべてが載っていること。表示先と内容は、その状態の、いま読み終わっているデータと、
いまのアドレスと、利用者が変えた設定（開いた塊、一覧の幅など）から決まるものである。要素は、行う操作、リンク先、何についての印かの
どれも変わらずに載っており、文字も落ちていない。

The screen of a state is made of the present data, the present address and what the reader turned. -/
structure App.Screen (a : App) (c : Ctx) (v : View) : Prop where
  /-- What is shown is what the address and the data of the state say. -/
  shows : v = a.view.1
  data : { c with ui := a.ui } = a.view.2.1
  turned : c.ui.still = a.ui.still
  /-- Every element made is on the screen: what it does, where it leads and what it is marked with. -/
  parts : ∀ x, Has (c.screen v) x → ∃ y, Has a.shown y ∧ y.on = x.on ∧ ∀ z ∈ x.attrs, z.kept = true → z ∈ y.attrs
  says : ∀ s, Says (c.screen v) s → Says a.shown s

section
variable {a : App} {c : Ctx} {v : View} (h : a.Screen c v)
include h

theorem App.Screen.offers (x : Act) (hx : Offers (c.screen v) x) : Offers a.shown x := by
  obtain ⟨e, he, hx⟩ := hx; obtain ⟨y, hy, ho, _⟩ := h.parts e he; exact ⟨y, hy, by rw [ho]; exact hx⟩

theorem App.Screen.links (r : Route) (hx : Links (c.screen v) r) : Links a.shown r := by
  obtain ⟨e, he, hx⟩ := hx; obtain ⟨y, hy, _, ha⟩ := h.parts e he; exact ⟨y, hy, ha _ hx rfl⟩

theorem App.Screen.project : c.P = a.view.2.1.P := by
  have := congrArg Ctx.P h.data; exact this

theorem App.Screen.panel : c.ui.panel = a.ui.panel := by
  have := congrArg Ui.panel h.turned; exact this

/-- A page of a project is that of the address, made from the project of the address. -/
theorem App.Screen.page (pg : Page) (hv : v = .page pg) : ∃ id, a.ui.route = .project id pg ∧ a.store.project id = .is c.P := by
  rw [h.project]; exact view_page a pg (h.shows.symm.trans hv)
end

/-- What is shown depends on the address, the data and what the reader turned only. -/
theorem view_of (a b : App) (hu : b.ui.still = a.ui.still) (hs : b.store = a.store) :
    b.view.1 = a.view.1 ∧ { b.view.2.1 with ui := a.ui } = a.view.2.1 := by
  have hr : b.ui.route = a.ui.route := by have := congrArg Ui.route hu; exact this
  unfold App.view; dsimp only; rw [hr, hs]
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem running_drawn (a : App) (h : Running a) : a.Drawn := by
  induction h with
  | start a => exact page_drawn _ _ _ _
  | step a m _ ih => exact (update_sound a m).2 ih

/-- The same, with the page the marks are drawn over: that screen with the reasons in the places that cannot be read. -/
theorem running_base (a : App) (h : Running a) : ∃ c br, a.Screen c a.view.1 ∧ a.base = (c.screen a.view.1).fill br := by
  obtain ⟨b, hu, hs, _, hb⟩ := running_made a h
  have hd := running_drawn a h
  obtain ⟨hv, hc⟩ := view_of a b hu hs
  have hp : b.page = b.view.2.1.screen a.view.1 := by rw [← hv]; unfold App.page; rfl
  refine ⟨b.view.2.1, b.seek.broken, ⟨rfl, hc, by rw [view_ui]; exact hu, ?_, ?_⟩, by rw [hb, hp]⟩
  all_goals intro x hx; rw [hd, hb, hp]
  · obtain ⟨y, hy, ho, ha⟩ := on_dress a.ui {} 0 (has_fill b.seek.broken hx)
    obtain ⟨fo, fa⟩ := on_fill b.seek.broken x
    exact ⟨y, hy, ho.trans fo, fun z hz hk => ha z (fa z hz) hk⟩
  · exact says_dress _ _ _ (says_fill _ hx)

/-- 題名: ページを開いてからのどの状態でも、画面には、その状態の内容と表示先から作った画面のすべてがある

変数:
* `a` — ページの状態。開いてから、どんな出来事の並びのあとでもよい -/
theorem running_screen (a : App) (h : Running a) : ∃ c, a.Screen c a.view.1 :=
  let ⟨c, _, h, _⟩ := running_base a h; ⟨c, h⟩

end Flowtract.Viewer
