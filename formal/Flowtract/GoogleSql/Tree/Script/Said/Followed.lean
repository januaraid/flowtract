import Flowtract.GoogleSql.Tree.Script.Said.Follow

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Followed — what passes the test has the shape

`follow_told` is the theorem; there is one lemma for every step of `follow`.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)
open Control (Flow)

variable {α : Type} [DecidableEq α] {W : World} {S : Meaning → Tables} {P : String → Bool} {rd wr : String → Prop} {Any : Nat → Meaning → Prop} {kind : α → PlaceKind} {T : FunTest}

/-- 意味: 書かれた部分 `c` が、構文木 `p` と、読んだもの `r` の先頭に対応し、その後が `p'` と `r'` で、`Γ'` が見えること。 -/
def Starts (S : Meaning → Tables) (P : String → Bool) (rd wr : String → Prop) (Any : Nat → Meaning → Prop) (kind : α → PlaceKind) (W : World) (Γ : Scene) (c : Code) (p : Flow α) (r : Flow (Reading α)) (Γ' : Scene) (p' : Flow α)
    (r' : Flow (Reading α)) : Prop := ∃ q u, p = q.append p' ∧ r = u.append r' ∧ Told S P rd wr Any kind W Γ c q u Γ'

theorem glue_ifs {β : Type} {p r : Flow β} {a x y : β} {u v : Flow β} : p.append (.ifs a x y u v r) = (p.append (.ifs a x y u v .done)).append r := (flow_append_assoc (p := p) (q := .ifs a x y u v .done) (r := r)).symm

theorem glue_stmt {β : Type} {p r : Flow β} {a : β} : p.append (.stmt a r) = (p.append (.stmt a .done)).append r := (flow_append_assoc (p := p) (q := .stmt a .done) (r := r)).symm

/-- 意味: 手続き `Q` が、見える手続き `F` のうちの、後に作ったものであること。`Q` にある名前は、`Q` のものである。 -/
def HasProcs (Q F : List (String × Procedure)) : Prop := ∃ R, F = Q ++ R

/-- 意味: 部分をたどる関数が「はい」と答えるとき、別に示すことが成り立てば、部分が `Told` の形であること。 -/
def GoerOk (W : World) (S : Meaning → Tables) (P : String → Bool) (rd wr : String → Prop) (Any : Nat → Meaning → Prop) (kind : α → PlaceKind) (Q : List (String × Procedure)) (go : Goer α) : Prop :=
  ∀ {c s b p r s' p' r' os}, go c s b p r = .ok (s', p', r', os) → ∀ {Γ}, s.Is b Γ → HasProcs Q Γ.procs → (∀ o ∈ os, o.Met W S P wr Any) → (∀ a ∈ r.every, a.Uses rd wr) → Starts S P rd wr Any kind W Γ c p r (s'.on Γ) p' r'

theorem Seen.Is.none {s : Seen} {Γ : Scene} (h : s.Is false Γ) : Γ.saved = none := by simpa using h.saved

theorem Seen.on_on {s t : Seen} {Γ : Scene} : s.on (t.on Γ) = s.on Γ := rfl

theorem spine_append {β : Type} {t : Flow β} : ∀ {q : Flow β}, spine (q.append t) = spine q + spine t
  | .done => (Nat.zero_add _).symm
  | .stmt _ r | .raise _ r | .ifs _ _ _ _ _ r | .guarded _ _ _ r => by
    show spine (r.append t) + 1 = _
    rw [spine_append (q := r)]; simp only [spine]; omega

/-- What is left tells what was taken. -/
theorem append_cancel {β : Type} {t : Flow β} : ∀ {q q' : Flow β}, q.append t = q'.append t → q = q' := by
  intro q
  induction q with
  | done =>
    intro q' h
    have := congrArg spine h
    rw [spine_append, spine_append] at this
    cases q' <;> first | rfl | (simp only [spine] at this; omega)
  | _ =>
    rename_i ih
    intro q' h
    have := congrArg spine h
    rw [spine_append, spine_append] at this
    cases q' <;> first
      | (exfalso; simp only [spine] at this; omega)
      | (cases h; done)
      | (obtain ⟨rfl, h1⟩ := Flow.stmt.inj h; rw [ih h1])
      | (obtain ⟨rfl, h1⟩ := Flow.raise.inj h; rw [ih h1])
      | (obtain ⟨rfl, rfl, rfl, rfl, rfl, h1⟩ := Flow.ifs.inj h; rw [ih h1])
      | (obtain ⟨rfl, rfl, rfl, h1⟩ := Flow.guarded.inj h; rw [ih h1])

omit [DecidableEq α] in
/-- A part that is one place, with the statements that were read for it. -/
theorem Starts.one {Γ Γ' : Scene} {c : Code} {a : α} {p : Flow α} {xs : List (Reading α)} {r : Flow (Reading α)} (h : Told S P rd wr Any kind W Γ c (.stmt a .done) (xs.foldr .stmt .done) Γ') :
    Starts S P rd wr Any kind W Γ c (.stmt a p) (xs.foldr .stmt r) Γ' p r := ⟨_, _, rfl, run_append, h⟩

theorem Starts.own {Γ Γ' : Scene} {c : Code} {a : α} {p : Flow α} {r : Flow (Reading α)} (h : Told S P rd wr Any kind W Γ c (.stmt a .done) ((Reference.own a r).1.foldr .stmt .done) Γ') :
    Starts S P rd wr Any kind W Γ c (.stmt a p) r Γ' p (Reference.own a r).2 := ⟨_, _, rfl, (own_ok a r).trans run_append, h⟩

theorem run_every {β : Type} {r : Flow β} : ∀ {xs : List β}, ∀ a ∈ xs, a ∈ (xs.foldr Flow.stmt r).every
  | _ :: _, a, h => (List.mem_cons.1 h).elim (fun e => e ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (run_every a h)

omit [DecidableEq α] in
theorem lists_uses {Γ : Scene} {a : α} {xs : List (Reading α)} {cs : List Command} {r : Flow (Reading α)} (h : Lists P Γ a xs cs) (hu : ∀ b ∈ (xs.foldr Flow.stmt r).every, b.Uses rd wr) :
    ∀ c ∈ cs, c.Meets (.within rd) ∧ ∀ n ∈ c.writes ++ c.dropped, wr n := fun c hc => by
  obtain ⟨x, hx, h1, h2, _⟩ := each_member h c hc
  exact (hu x (run_every x hx) h1.2.1).2.1 c h2

omit [DecidableEq α] in
theorem wholly_ok {go : Goer α} {Q : List (String × Procedure)} (hg : GoerOk W S P rd wr Any kind Q go) {c : Code} {s s' : Seen} {b : Bool} {p : Flow α} {r : Flow (Reading α)} {os : List Owed} (h : wholly go c s b p r = .ok (s', os)) {Γ : Scene} (hs : s.Is b Γ) (hq : HasProcs Q Γ.procs)
    (ho : ∀ o ∈ os, o.Met W S P wr Any) (hu : ∀ a ∈ r.every, a.Uses rd wr) : Told S P rd wr Any kind W Γ c p r (s'.on Γ) := by
  simp only [wholly, bind_ok, need_ok, Bool.and_eq_true, isDone_ok] at h
  obtain ⟨⟨s1, p1, r1, os1⟩, h1, ⟨rfl, rfl⟩, h2⟩ := h
  cases h2
  obtain ⟨q, u, rfl, rfl, h3⟩ := hg h1 hs hq ho hu
  rwa [flow_append_done, flow_append_done]

omit [DecidableEq α] in
theorem armOf_ok {go : Goer α} {Q : List (String × Procedure)} (hg : GoerOk W S P rd wr Any kind Q go) {c : Code} {s : Seen} {b : Bool} {p : Flow α} {r : Flow (Reading α)} {os : List Owed} (h : armOf go c s b p r = .ok os) {Γ : Scene} (hs : s.Is b Γ) (hq : HasProcs Q Γ.procs)
    (ho : ∀ o ∈ os, o.Met W S P wr Any) (hu : ∀ a ∈ r.every, a.Uses rd wr) : Told S P rd wr Any kind W Γ c p r Γ := by
  unfold armOf at h
  split at h
  · rename_i h1
    simp only [Bool.and_eq_true] at h1
    exact .dead (raises_fails W h1.1.1) h1.1.2 (shutB_ok h1.2)
  · simp only [bind_ok, need_ok] at h
    obtain ⟨⟨s1, os1⟩, h1, h2, h3⟩ := h
    cases h3
    cases Seen.same_ok h2
    have := wholly_ok hg h1 hs hq ho hu
    rwa [hs.self] at this

omit [DecidableEq α] in
theorem every_run {β : Type} : ∀ {xs : List β} {a : β}, a ∈ (xs.foldr Flow.stmt .done).every → a ∈ xs
  | _ :: _, _, h => (List.mem_cons.1 h).elim (fun e => e ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (every_run h)

theorem tablesAt_ok {cs : List Command} {s : Seen} {b : Bool} {a : α} {xs : List (Reading α)} {os : List Owed} (h : tablesAt T P cs s b a xs = .ok os) {Γ : Scene} (hs : s.Is b Γ)
    (ho : ∀ o ∈ os, o.Met W S P wr Any) (hu : ∀ a ∈ xs, a.Uses rd wr) : Checked S P rd wr Any W Γ a xs cs := by
  simp only [tablesAt, bind_ok, need_ok, orElse_ok] at h
  obtain ⟨ds, h1, ⟨ks, ls⟩, h2, h3, h4⟩ := h
  cases h4
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true, List.all_eq_true, List.isEmpty_iff, List.isEmpty_eq_false_iff] at h3
  obtain ⟨⟨h5, h6⟩, h7⟩ := h3
  cases aroundOf_ok h2
  have h8 := commandsOf_ok hs h1
  have h9 := lists_uses (r := .done) h8 fun b hb => hu b (every_run hb)
  have h11 : ∀ c ∈ cs, c.Meets (.within rd) ∧ ∀ n ∈ c.writes ++ c.dropped, wr n := fun c hc => h9 c (by simp [hc])
  have h10 : Γ.saved = none ∨ ∀ c ∈ cs, c.barred = some false := by
    rcases h6 with rfl | h6
    · exact .inl hs.none
    · exact .inr h6
  have hl : ∀ c ∈ cs, (∀ n ∈ c.writes ++ c.dropped, wr n) ∧ c.Leaves Γ.holds.written := fun c hc => ⟨(h11 c hc).2, leaves_any (fun _ _ => by rw [hs.holds]; trivial) c⟩
  by_cases he : (ks ++ ls).isEmpty = true
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 (List.isEmpty_iff.1 he)
    exact .mk (I := fun _ _ _ => True) h5 h8 h11 hl h10 (.refl cs) (fun _ _ _ _ => trivial) (fun _ _ _ _ => nofun) (fun _ _ _ _ _ _ => nofun) nofun
  · obtain ⟨I, i1, i2, i3⟩ := ho (.around s b ks cs ls) (by rw [ite_eq_right he]; exact List.mem_singleton.2 rfl)
    exact .mk h5 h8 h11 hl h10 (.refl cs) (i1 Γ hs) i2 i3 h7

theorem own_uses {a : α} {r : Flow (Reading α)} (hu : ∀ a ∈ r.every, a.Uses rd wr) : ∀ x ∈ (Reference.own a r).1, x.Uses rd wr := fun x hx =>
  hu x (own_ok a r ▸ run_every (xs := (Reference.own a r).1) (r := (Reference.own a r).2) x hx)

theorem tablesStep_ok {cs : List Command} {s s' : Seen} {b : Bool} {p p' : Flow α} {r r' : Flow (Reading α)} {os : List Owed} (h : tablesStep T P kind cs s b p r = .ok (s', p', r', os)) {Γ : Scene} (hs : s.Is b Γ)
    (ho : ∀ o ∈ os, o.Met W S P wr Any) (hu : ∀ a ∈ r.every, a.Uses rd wr) : Starts S P rd wr Any kind W Γ (.tables cs) p r (s'.on Γ) p' r' := by
  simp only [tablesStep, bind_ok, need_ok, oneOf_ok] at h
  obtain ⟨⟨a, p1⟩, rfl, κ, hκ, hf, os1, h1, h4⟩ := h
  cases h4
  rw [hs.self]
  exact .own (.checked (plainAt_ok.1 hκ) hf (tablesAt_ok h1 hs ho (own_uses hu)))

theorem setStep_ok {n : String} {e : Expr} {s s' : Seen} {b : Bool} {p p' : Flow α} {r r' : Flow (Reading α)} {os : List Owed} (h : setStep T P kind n e s p r = .ok (s', p', r', os)) {Γ : Scene} (hs : s.Is b Γ) :
    Starts S P rd wr Any kind W Γ (.set n e) p r (s'.on Γ) p' r' := by
  simp only [setStep, bind_ok, need_ok, orElse_ok, oneOf_ok] at h
  obtain ⟨⟨a, p1⟩, rfl, ⟨x, r1⟩, rfl, ⟨m, u, l⟩, h1, hk, h2, h3⟩ := h
  cases h3
  have h2 := Bool.and_eq_true_iff.1 h2
  have h4 := List.find?_some h1
  cases of_decide_eq_true (by simpa using h4 : decide (m = n) = true)
  rw [hs.self]
  exact .one (xs := [x]) (.set (of_decide_eq_true hk) (gaveAt_ok h2.2 hs) (hs.vars ▸ List.mem_of_find?_eq_some h1) h2.1)

theorem declareStep_ok {ns : List String} {type : Option Ty} {l : Core.Conv} {value : Option Expr} {s s' : Seen} {b : Bool} {p p' : Flow α} {r r' : Flow (Reading α)} {os : List Owed}
    (h : declareStep T P kind ns type l value s p r = .ok (s', p', r', os)) {Γ : Scene} (hs : s.Is b Γ) : Starts S P rd wr Any kind W Γ (.declare ns type l value) p r (s'.on Γ) p' r' := by
  simp only [declareStep, bind_ok, need_ok, orElse_ok, oneOf_ok] at h
  obtain ⟨⟨a, p1⟩, rfl, u, h1, r1, h2, hk, h3, h4⟩ := h
  cases h4
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true, List.isEmpty_eq_false_iff, List.contains_eq_mem, decide_eq_false_iff_not] at h3
  obtain ⟨⟨h4, h5⟩, h6⟩ := h3
  obtain ⟨xs, rfl, h7⟩ := gaveAll_ok hs h2
  have e : ({ s with vars := (ns.map fun n => (n, u, l)).reverse ++ s.vars } : Seen).on Γ = Γ.push (ns.map fun n => (n, u, l)).reverse := by
    unfold Seen.on Scene.push; rw [hs.vars, ← hs.funs, hs.depth]
  rw [e]
  exact .one (.declare (of_decide_eq_true hk) h4 h7 h1 h5 (fun n hn => hs.vars ▸ (h6 n hn).2) fun n hn => (h6 n hn).1)

theorem fieldsStep_ok {ns : List String} {e : Expr} {s s' : Seen} {b : Bool} {p p' : Flow α} {r r' : Flow (Reading α)} {os : List Owed} (h : fieldsStep T P kind ns e s b p r = .ok (s', p', r', os)) {Γ : Scene} (hs : s.Is b Γ)
    (ho : ∀ o ∈ os, o.Met W S P wr Any) : Starts S P rd wr Any kind W Γ (.fields ns e) p r (s'.on Γ) p' r' := by
  simp only [fieldsStep, bind_ok, need_ok, oneOf_ok] at h
  obtain ⟨⟨a, p1⟩, rfl, ⟨x, r1⟩, rfl, h2, h3⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h2
  obtain ⟨⟨⟨h2, h4⟩, h5⟩, h6⟩ := h2
  dsimp only at h3 h4
  split at h3
  · rename_i z hz
    rw [need_ok] at h3
    obtain ⟨h7, h3⟩ := h3
    split at h3
    · rename_i ls t es hl
      rw [need_ok, Bool.and_eq_true] at h3
      obtain ⟨⟨h8, h9⟩, h3⟩ := h3
      cases h3
      cases sameAll_eq (Expr.same_eq _) h8
      obtain ⟨h10, h11⟩ := laysB_ok hl
      rw [hs.self]
      refine .one (xs := [x]) (.fields h2 (standsAt_ok h4 hs) hz h10 h11 (of_decide_eq_true h7) h5 ?_ h6 (ho (.ready s b x.vars ls) (List.mem_singleton.2 rfl) Γ hs))
      have := holdsB_ok h9
      rwa [← hs.vars, List.map_map] at this
    · split at h3
      · rename_i e' _ _ hk
        simp only [need_ok, Bool.and_eq_true, List.all_eq_true] at h3
        obtain ⟨⟨⟨h8, h9⟩, h12⟩, h3⟩ := h3
        cases h3
        cases sameE_ok h8
        obtain ⟨h10, h11⟩ := picksB_ok hk
        rw [hs.self]
        refine .one (xs := [x]) (.picked h2 (standsAt_ok h4 hs) hz h10 (of_decide_eq_true h7) h5 (hs.vars ▸ holdsB_ok h9) h6 (fun u hu => ?_) fun _ _ _ _ => h11 _ _ _ _)
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hu
        exact h12 c hc
      · cases h3
  · cases h3

omit [DecidableEq α] in
theorem raiseStep_ok {e : Option Expr} {s s' : Seen} {p p' : Flow α} {r r' : Flow (Reading α)} {os : List Owed} (h : raiseStep s p r = .ok (s', p', r', os)) {Γ : Scene} :
    Starts S P rd wr Any kind W Γ (.raise e) p r (s'.on Γ) p' r' := by
  unfold raiseStep at h
  split at h
  · rename_i a _ x _
    cases h
    exact ⟨.raise a .done, .raise x .done, rfl, rfl, .raise⟩
  · cases h

omit [DecidableEq α] in
theorem functionStep_ok {n : String} {mode : CreateMode} {temp : Bool} {d : FunDef} {s s' : Seen} {b : Bool} {p p' : Flow α} {r r' : Flow (Reading α)} {os : List Owed} (h : functionStep kind n mode temp d s b p r = .ok (s', p', r', os)) {Γ : Scene} (hs : s.Is b Γ)
    (ho : ∀ o ∈ os, o.Met W S P wr Any) : Starts S P rd wr Any kind W Γ (.function n mode temp d) p r (s'.on Γ) p' r' := by
  simp only [functionStep, bind_ok, need_ok, orElse_ok, oneOf_ok] at h
  obtain ⟨⟨a, p1⟩, rfl, κ, hκ, f, hf, hn, h2, h3⟩ := h
  cases h3
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h2
  have e : ({ s with funs := (n, d) :: s.funs } : Seen).on Γ = { Γ with funs := (n, d) :: Γ.funs } := by
    unfold Seen.on; rw [hs.funs, hs.depth, ← hs.vars]
  rw [e]
  cases StatementKind.function?_ok hf
  refine ⟨.stmt a .done, .done, rfl, rfl, .function (plainAt_ok.1 hκ) (by simpa using hn) ?_ (.inr (ho (.makes n d) (List.mem_singleton.2 rfl)))⟩
  rcases h2 with h | ⟨h, rfl⟩
  · exact .inl ⟨h.1.1, h.1.2, hs.funs ▸ h.2⟩
  · exact .inr ⟨h.1, h.2, hs.none⟩

theorem weighs_owed {Γ : Scene} {s : Seen} {b : Bool} {ds : List Command} {os : List Owed} (hs : s.Is b Γ) (ho : ∀ o ∈ os, o.Met W S P wr Any) (h : ∀ o ∈ (if ds.isEmpty then [] else [Owed.weighs s b ds]), o ∈ os) :
    ∀ {m st} k M, Like (W.frozen S) S P wr Γ m st → Any k M → ∀ c ∈ ds, Weighs (m.meaning M) (m.tables.tables (S M)) c := by
  cases ds with
  | nil => exact fun _ _ _ _ => nofun
  | cons d ds => exact ho (.weighs s b (d :: ds)) (h _ (List.mem_singleton.2 rfl)) Γ hs

theorem passedStep_ok {what name : String} {s s' : Seen} {b : Bool} {p p' : Flow α} {r r' : Flow (Reading α)} {os : List Owed} (h : passedStep T P kind what name s b p r = .ok (s', p', r', os)) {Γ : Scene} (hs : s.Is b Γ)
    (ho : ∀ o ∈ os, o.Met W S P wr Any) : Starts S P rd wr Any kind W Γ (.passed what name) p r (s'.on Γ) p' r' := by
  simp only [passedStep, bind_ok, need_ok, orElse_ok, oneOf_ok] at h
  obtain ⟨⟨a, p1⟩, rfl, ds, h1, κ, hκ, ws, hw, h2, h3⟩ := h
  cases h3
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.isEmpty_iff] at h2
  obtain ⟨rfl, h4⟩ := h2
  rw [hs.self]
  refine .own (.passed (plainAt_ok.1 hκ) ?_ hs.none (ho (.accepted what name) List.mem_cons_self) (commandsOf_ok hs h1) (weighs_owed hs ho fun o h => List.mem_cons_of_mem _ (List.mem_append_right _ h)) h4)
  rcases idleAt_ok hw with e | ⟨n, e, rfl⟩
  · exact .inl e
  · exact .inr ⟨n, e, ho (.stands s false n) (List.mem_cons_of_mem _ List.mem_cons_self) Γ hs⟩

/-! ## The steps that go into a part -/

theorem forkStep_ok {go : Goer α} {Q : List (String × Procedure)} (hg : GoerOk W S P rd wr Any kind Q go) {e : Expr} {c d : Code} {s s' : Seen} {b : Bool} {p p' : Flow α} {r r' : Flow (Reading α)} {os : List Owed}
    (h : forkStep T kind go e c d s b p r = .ok (s', p', r', os)) {Γ : Scene} (hs : s.Is b Γ) (hq : HasProcs Q Γ.procs) (ho : ∀ o ∈ os, o.Met W S P wr Any) (hu : ∀ a ∈ r.every, a.Uses rd wr) : Starts S P rd wr Any kind W Γ (.ifs e c d) p r (s'.on Γ) p' r' := by
  simp only [forkStep, bind_ok, need_ok, forkOf_ok] at h
  obtain ⟨⟨a, a1, a2, p1, p2, p3⟩, rfl, ⟨x, x1, x2, r1, r2, r3⟩, rfl, os1, h1, os2, h2, h3, h4⟩ := h
  cases h4
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  cases sameE_ok h3.2
  simp only [Flow.every, List.mem_cons, List.mem_append] at hu
  rw [hs.self]
  exact ⟨.ifs a a1 a2 p1 p2 .done, .ifs x x1 x2 r1 r2 .done, rfl, rfl, .ifs h3.1.1 (standsAt_ok h3.1.2 hs) (armOf_ok hg h1 hs hq (fun o h => ho o (List.mem_append_left _ h)) fun b hb => hu b (.inr (.inl hb)))
    (armOf_ok hg h2 hs hq (fun o h => ho o (List.mem_append_right _ h)) fun b hb => hu b (.inr (.inr (.inl hb))))⟩

omit [DecidableEq α] in
theorem blockStep_ok {go : Goer α} {Q : List (String × Procedure)} (hg : GoerOk W S P rd wr Any kind Q go) {c : Code} {s s' : Seen} {b : Bool} {p p' : Flow α} {r r' : Flow (Reading α)} {os : List Owed}
    (h : blockStep go c s b p r = .ok (s', p', r', os)) {Γ : Scene} (hs : s.Is b Γ) (hq : HasProcs Q Γ.procs) (ho : ∀ o ∈ os, o.Met W S P wr Any) (hu : ∀ a ∈ r.every, a.Uses rd wr) : Starts S P rd wr Any kind W Γ (.block c) p r (s'.on Γ) p' r' := by
  simp only [blockStep, bind_ok, need_ok] at h
  obtain ⟨⟨s1, p1, r1, os1⟩, h1, h2, h3⟩ := h
  cases h3
  obtain ⟨N, hN⟩ := growsB_ok h2
  obtain ⟨q, u, e1, e2, h3⟩ := hg h1 hs hq ho hu
  have := Told.block (N := N) h3 (by rw [hs.vars]; exact hN)
  exact ⟨q, u, e1, e2, by rw [hs.vars] at this; exact this⟩

omit [DecidableEq α] in
theorem guardStep_ok {go : Goer α} {Q : List (String × Procedure)} (hg : GoerOk W S P rd wr Any kind Q go) {c k : Code} {s s' : Seen} {b : Bool} {p p' : Flow α} {r r' : Flow (Reading α)} {os : List Owed}
    (h : guardStep go c k s b p r = .ok (s', p', r', os)) {Γ : Scene} (hs : s.Is b Γ) (hq : HasProcs Q Γ.procs) (ho : ∀ o ∈ os, o.Met W S P wr Any) (hu : ∀ a ∈ r.every, a.Uses rd wr) : Starts S P rd wr Any kind W Γ (.guarded c k) p r (s'.on Γ) p' r' := by
  unfold guardStep at h
  split at h
  · rename_i p1 a q p2 r1 x u r2
    simp only [bind_ok, need_ok] at h
    obtain ⟨⟨s1, os1⟩, h1, h2, h3⟩ := h
    cases h3
    simp only [Bool.and_eq_true] at h2
    obtain ⟨N, hN⟩ := growsB_ok h2.1.1.1
    simp only [Flow.every, List.mem_append] at hu
    have := Told.guarded (N := N) (a := a) (x := x) (wholly_ok hg h1 hs hq ho fun b hb => hu b (.inl hb)) (by rw [hs.vars]; exact hN) (raises_fails W h2.1.1.2) h2.1.2 (shutB_ok h2.2)
    exact ⟨.guarded p1 a q .done, .guarded r1 x u .done, rfl, rfl, by rw [hs.vars] at this; exact this⟩
  · cases h

theorem holdStep_ok {go : Goer α} {Q : List (String × Procedure)} (hg : GoerOk W S P rd wr Any kind Q go) {n : String} {e : Expr} {c : Code} {s s' : Seen} {b : Bool} {p p' : Flow α} {r r' : Flow (Reading α)} {os : List Owed}
    (h : holdStep T P kind go n e c s b p r = .ok (s', p', r', os)) {Γ : Scene} (hs : s.Is b Γ) (hq : HasProcs Q Γ.procs) (ho : ∀ o ∈ os, o.Met W S P wr Any) (hu : ∀ a ∈ r.every, a.Uses rd wr) : Starts S P rd wr Any kind W Γ (.hold n e c) p r (s'.on Γ) p' r' := by
  simp only [holdStep, bind_ok, need_ok, oneOf_ok] at h
  obtain ⟨⟨a, p1⟩, rfl, ⟨x, r1⟩, rfl, hk, h2, ⟨s1, p2, r2, os1⟩, h3, h4, h5⟩ := h
  cases h5
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h2
  obtain ⟨⟨h6, h7⟩, h8⟩ := h2
  obtain ⟨N, hN⟩ := growsB_ok h4
  obtain ⟨h9, e', h10, h11⟩ := gaveAt_ok h6 hs
  have hs1 : ({ s with vars := (n, e.type, .keep) :: s.vars } : Seen).Is b { Γ with vars := (n, e.type, .keep) :: Γ.vars } := ⟨by rw [hs.vars], hs.funs, hs.zone, hs.holds, hs.saved, hs.depth⟩
  obtain ⟨q, u, rfl, rfl, h12⟩ := hg h3 hs1 hq ho fun a ha => hu a (List.mem_cons_of_mem _ ha)
  have := Told.hold (N := N) (of_decide_eq_true hk) h9 h10 h11 (hs.vars ▸ h7) h8 h12 (by rw [hs.vars]; exact hN)
  exact ⟨.stmt a q, .stmt x u, rfl, rfl, by rw [hs.vars] at this; exact this⟩

omit [DecidableEq α] in
theorem commitStep_ok {go : Goer α} {Q : List (String × Procedure)} (hg : GoerOk W S P rd wr Any kind Q go) {c : Code} {s s' : Seen} {b : Bool} {p p' : Flow α} {r r' : Flow (Reading α)} {os : List Owed}
    (h : commitStep kind go c s b p r = .ok (s', p', r', os)) {Γ : Scene} (hs : s.Is b Γ) (hq : HasProcs Q Γ.procs) (ho : ∀ o ∈ os, o.Met W S P wr Any) (hu : ∀ a ∈ r.every, a.Uses rd wr) :
    Starts S P rd wr Any kind W Γ (.seq .start (.seq c .commit)) p r (s'.on Γ) p' r' := by
  simp only [commitStep, bind_ok, need_ok, oneOf_ok] at h
  obtain ⟨⟨a, p1⟩, rfl, ⟨s1, p2, r1, os1⟩, h1, ⟨z, p3⟩, rfl, h2, h3⟩ := h
  cases h3
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h2
  obtain ⟨⟨h2, h3⟩, rfl⟩ := h2
  have h4 : ∀ v, Starts S P rd wr Any kind W { Γ with saved := some v } c p1 r (s1.on { Γ with saved := some v }) (.stmt z p3) r1 := fun v =>
    hg h1 ⟨hs.vars, hs.funs, hs.zone, hs.holds, rfl, hs.depth⟩ hq ho hu
  obtain ⟨q, u, rfl, rfl, -⟩ := h4 ⟨[], [], [], none, 0⟩
  have h5 : ∀ v, Told S P rd wr Any kind W { Γ with saved := some v } c q u { s1.on Γ with saved := some v } := fun v => by
    obtain ⟨q', u', e1, e2, h⟩ := h4 v
    cases append_cancel e1; cases append_cancel e2; exact h
  have := Told.committed h2 h3 hs.none h5
  refine ⟨.stmt a (q.append (.stmt z .done)), u, congrArg (Flow.stmt a) (glue_stmt), rfl, ?_⟩
  have e : ({ s1.on Γ with saved := none } : Scene) = s1.on Γ := by unfold Seen.on; rw [← hs.none]
  rwa [e] at this
/-! ## Loops -/

theorem endsAt_ok {o : α} {q : Flow α} {r : Flow (Reading α)} (h : endsAt kind o q r = true) : q = .stmt o .done ∧ kind o = .silent ∧ r = .done := by
  unfold endsAt at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, isDone_ok] at h
    obtain ⟨⟨rfl, h⟩, h1⟩ := h
    exact ⟨rfl, h, h1⟩
  · cases h

theorem failsAt_ok {o : α} {q : Flow α} {r : Flow (Reading α)} (h : failsAt o q r = true) : q = .raise o .done ∧ ∃ x, r = .raise x .done := by
  simp only [failsAt, Bool.and_eq_true, decide_eq_true_eq, isRaise_ok, Option.isSome_iff_exists] at h
  exact h

theorem whilstStep_ok {go : Goer α} {Q : List (String × Procedure)} (hg : GoerOk W S P rd wr Any kind Q go) {e : Expr} {c : Code} {s s' : Seen} {b : Bool} {p p' : Flow α} {r r' : Flow (Reading α)} {os : List Owed}
    (h : whilstStep T kind go e c s b p r = .ok (s', p', r', os)) {Γ : Scene} (hs : s.Is b Γ) (hq : HasProcs Q Γ.procs) (ho : ∀ o ∈ os, o.Met W S P wr Any) (hu : ∀ a ∈ r.every, a.Uses rd wr) : Starts S P rd wr Any kind W Γ (.whilst e c) p r (s'.on Γ) p' r' := by
  simp only [whilstStep, bind_ok, need_ok, forkOf_ok] at h
  obtain ⟨⟨a, a1, a2, p1, p2, p3⟩, rfl, ⟨x, x1, x2, r1, r2, r3⟩, rfl, h1, h2⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  cases sameE_ok h1.2
  have hx := standsAt_ok h1.1.2 hs
  dsimp only at h2 h1
  split at h2
  · rename_i h3
    cases h2
    simp only [Bool.and_eq_true] at h3
    obtain ⟨rfl, x3, rfl⟩ := failsAt_ok h3.1
    obtain ⟨rfl, h4, rfl⟩ := endsAt_ok h3.2
    rw [hs.self]
    exact ⟨.ifs a a1 a2 (.raise a1 .done) (.stmt a2 .done) .done, .ifs x x1 x2 (.raise x3 .done) .done .done, rfl, rfl, .whilstLast h1.1.1 h4 hx⟩
  · simp only [bind_ok, need_ok] at h2
    obtain ⟨h3, ⟨s1, p4, r4, os1⟩, h4, ⟨s2, os2⟩, h5, h6, h7⟩ := h2
    cases h7
    obtain ⟨rfl, x3, rfl⟩ := failsAt_ok h3
    simp only [Flow.every, List.mem_cons, List.mem_append] at hu
    obtain ⟨N, hN⟩ := growsB_ok h6
    obtain ⟨q, u, rfl, rfl, h8⟩ := hg h4 hs hq (fun o h => ho o (List.mem_append_left _ h)) fun b hb => hu b (.inr (.inl hb))
    have h9 := wholly_ok hg h5 (Γ := { s1.on Γ with vars := Γ.vars }) ⟨hs.vars, rfl, hs.zone, hs.holds, hs.saved, rfl⟩ hq (fun o h => ho o (List.mem_append_right _ h)) fun b hb => hu b (.inr (.inl (by rw [every_append]; exact List.mem_append_right _ hb)))
    exact ⟨.ifs a a1 a2 (q.append p4) (.raise a2 .done) .done, .ifs x x1 x2 (u.append r4) (.raise x3 .done) .done, rfl, rfl, .whilstTurn (N := N) h1.1.1 hx h8 (by rw [hs.vars]; exact hN) h9⟩

theorem repeatsStep_ok {go : Goer α} {Q : List (String × Procedure)} (hg : GoerOk W S P rd wr Any kind Q go) {e : Expr} {c : Code} {s s' : Seen} {b : Bool} {p p' : Flow α} {r r' : Flow (Reading α)} {os : List Owed}
    (h : repeatsStep T kind go e c s b p r = .ok (s', p', r', os)) {Γ : Scene} (hs : s.Is b Γ) (hq : HasProcs Q Γ.procs) (ho : ∀ o ∈ os, o.Met W S P wr Any) (hu : ∀ a ∈ r.every, a.Uses rd wr) : Starts S P rd wr Any kind W Γ (.repeats c e) p r (s'.on Γ) p' r' := by
  simp only [repeatsStep, bind_ok, need_ok, forkOf_ok] at h
  obtain ⟨⟨s1, p4, r4, os1⟩, h4, ⟨a, a1, a2, p1, p2, p3⟩, e1, ⟨x, x1, x2, r1, r2, r3⟩, e2, h1, h2⟩ := h
  dsimp only at e1 e2 h1 h2
  subst e1 e2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  cases sameE_ok h1.1.2
  obtain ⟨N, hN⟩ := growsB_ok h1.2
  have hs2 : ({ s1 with vars := s.vars } : Seen).Is b { s1.on Γ with vars := Γ.vars } := ⟨hs.vars, rfl, hs.zone, hs.holds, hs.saved, rfl⟩
  have hx := standsAt_ok h1.1.1.2 hs2
  split at h2
  · rename_i h3
    cases h2
    simp only [Bool.and_eq_true] at h3
    obtain ⟨rfl, h5, rfl⟩ := endsAt_ok h3.1
    obtain ⟨rfl, x3, rfl⟩ := failsAt_ok h3.2
    obtain ⟨q, u, rfl, rfl, h8⟩ := hg h4 hs hq ho hu
    have h9 := Told.repeatsLast (N := N) (b := a2) (x1 := x1) (x2 := x2) (x3 := x3) h1.1.1.1 h5 h8 (by rw [hs.vars]; exact hN) hx
    refine ⟨_, _, glue_ifs, glue_ifs, ?_⟩
    rw [hs.vars] at h9; exact h9
  · simp only [bind_ok, need_ok] at h2
    obtain ⟨h3, ⟨s2, os2⟩, h5, h7⟩ := h2
    cases h7
    obtain ⟨rfl, x3, rfl⟩ := failsAt_ok h3
    obtain ⟨q, u, rfl, rfl, h8⟩ := hg h4 hs hq (fun o h => ho o (List.mem_append_left _ h)) hu
    have h9 := wholly_ok hg h5 hs2 hq (fun o h => ho o (List.mem_append_right _ h)) fun b hb => hu b (by simp only [every_append, Flow.every, List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inl hb))))
    exact ⟨_, _, glue_ifs, glue_ifs, .repeatsTurn (N := N) (b := a2) (x1 := x1) (x2 := x2) (x3 := x3) h1.1.1.1 h8 (by rw [hs.vars]; exact hN) hx h9⟩

theorem loopStep_ok {go : Goer α} {Q : List (String × Procedure)} (hg : GoerOk W S P rd wr Any kind Q go) {e : Expr} {c d : Code} {s s' : Seen} {b : Bool} {p p' : Flow α} {r r' : Flow (Reading α)} {os : List Owed}
    (h : loopStep T kind go e c d s b p r = .ok (s', p', r', os)) {Γ : Scene} (hs : s.Is b Γ) (hq : HasProcs Q Γ.procs) (ho : ∀ o ∈ os, o.Met W S P wr Any) (hu : ∀ a ∈ r.every, a.Uses rd wr) :
    Starts S P rd wr Any kind W Γ (.loop (.seq c (.seq (.ifs e .leave .skip) d))) p r (s'.on Γ) p' r' := by
  simp only [loopStep, bind_ok, need_ok, forkOf_ok] at h
  obtain ⟨⟨s1, p4, r4, os1⟩, h4, ⟨a, a1, a2, p1, p2, p3⟩, e1, ⟨x, x1, x2, r1, r2, r3⟩, e2, h1, h2⟩ := h
  dsimp only at e1 e2 h1 h2
  subst e1 e2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  cases sameE_ok h1.1.2
  obtain ⟨N, hN⟩ := growsB_ok h1.2
  have hs1 : s1.Is b (s1.on Γ) := hs.on
  have hx := standsAt_ok h1.1.1.2 hs1
  split at h2
  · rename_i h3
    cases h2
    simp only [Bool.and_eq_true] at h3
    obtain ⟨rfl, h5, rfl⟩ := endsAt_ok h3.1
    obtain ⟨rfl, x3, rfl⟩ := failsAt_ok h3.2
    obtain ⟨q, u, rfl, rfl, h8⟩ := hg h4 hs hq ho hu
    have h9 := Told.loopLast (N := N) (b := a2) (x1 := x1) (x2 := x2) (x3 := x3) (d := d) h1.1.1.1 h5 h8 (by rw [hs.vars]; exact hN) hx
    refine ⟨_, _, glue_ifs, glue_ifs, ?_⟩
    rw [hs.vars] at h9; exact h9
  · simp only [bind_ok, need_ok] at h2
    obtain ⟨h3, ⟨s2, p5, r5, os2⟩, h5, ⟨s3, os3⟩, h6, h10, h7⟩ := h2
    cases h7
    obtain ⟨rfl, x3, rfl⟩ := failsAt_ok h3
    obtain ⟨N2, hN2⟩ := growsB_ok h10
    obtain ⟨q, u, rfl, rfl, h8⟩ := hg h4 hs hq (fun o h => ho o (List.mem_append_left _ h)) hu
    have hu2 : ∀ b ∈ r2.every, b.Uses rd wr := fun b hb => hu b (by simp only [every_append, Flow.every, List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inl hb))))
    obtain ⟨q2, u2, rfl, rfl, h11⟩ := hg h5 hs1 hq (fun o h => ho o (List.mem_append_right _ (List.mem_append_left _ h))) hu2
    have h9 := wholly_ok hg h6 (Γ := { s2.on Γ with vars := Γ.vars }) ⟨hs.vars, rfl, hs.zone, hs.holds, hs.saved, rfl⟩ hq (fun o h => ho o (List.mem_append_right _ (List.mem_append_right _ h))) fun b hb => hu2 b (by rw [every_append]; exact List.mem_append_right _ hb)
    exact ⟨_, _, glue_ifs, glue_ifs, .loopTurn (N := N2) (b := a2) (x1 := x1) (x2 := x2) (x3 := x3) h1.1.1.1 h8 hx h11 (by rw [hs.vars]; exact hN2) h9⟩

/-! ## FOR -/

theorem lapsStep_ok {go : Goer α} {Q : List (String × Procedure)} (hg : GoerOk W S P rd wr Any kind Q go) {x : String} {fs : List (String × Ty)} {c : Code} {b : Bool} : ∀ {rows : List (List Value)} {s s' : Seen} {p p' : Flow α} {r r' : Flow (Reading α)} {os : List Owed},
    lapsStep kind go x fs c b rows s p r = .ok (s', p', r', os) → ∀ {Γ : Scene}, s.Is b Γ → HasProcs Q Γ.procs → (∀ o ∈ os, o.Met W S P wr Any) → (∀ a ∈ r.every, a.Uses rd wr) →
    ∃ ts : List (Lap α), p = (lapsOf ts).append p' ∧ r = (readOf ts).append r' ∧ ts.map (·.row) = rows ∧ Laps (s'.on Γ) Γ ts ∧ (∀ y ∈ ts, kind y.a = .row x ∧ y.x.part = y.a ∧ filled? x fs y.x.stmt = some y.row) ∧
      ∀ y ∈ ts, Told S P rd wr Any kind W (y.scene x (.struct fs)) c y.p y.r y.after
  | [], s, s', p, p', r, r', os, h, Γ, hs, _, _, _ => by
    cases h; exact ⟨[], rfl, rfl, rfl, hs.self.symm, nofun, nofun⟩
  | row :: rows, s, s', p, p', r, r', os, h, Γ, hs, hq, ho, hu => by
    simp only [lapsStep, bind_ok, need_ok, oneOf_ok] at h
    obtain ⟨⟨a, p1⟩, rfl, ⟨y, r1⟩, rfl, h1, ⟨s1, p2, r2, os1⟩, h2, ⟨s2, p3, r3, os2⟩, h3, h4, h5⟩ := h
    cases h5
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨N, hN⟩ := growsB_ok h4
    have hs1 : ({ s with vars := (x, .struct fs, .keep) :: s.vars } : Seen).Is b { Γ with vars := (x, .struct fs, .keep) :: Γ.vars } := ⟨by rw [hs.vars], hs.funs, hs.zone, hs.holds, hs.saved, hs.depth⟩
    have hu1 : ∀ a ∈ r1.every, a.Uses rd wr := fun a ha => hu a (List.mem_cons_of_mem _ ha)
    obtain ⟨q, u, rfl, rfl, h6⟩ := hg h2 hs1 hq (fun o h => ho o (List.mem_append_left _ h)) hu1
    have hs2 : ({ s1 with vars := s.vars } : Seen).Is b { s1.on Γ with vars := Γ.vars } := ⟨hs.vars, rfl, hs.zone, hs.holds, hs.saved, rfl⟩
    obtain ⟨ts, rfl, rfl, h7, h8, h9, h10⟩ := lapsStep_ok hg h3 hs2 hq (fun o h => ho o (List.mem_append_right _ h)) fun a ha => hu1 a (by rw [every_append]; exact List.mem_append_right _ ha)
    refine ⟨⟨a, q, y, u, row, Γ, s1.on Γ⟩ :: ts, congrArg (Flow.stmt a) flow_append_assoc.symm, congrArg (Flow.stmt y) flow_append_assoc.symm, by rw [List.map_cons, h7], ⟨rfl, ⟨N, by rw [hs.vars]; exact hN⟩, h8⟩, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨h1.1.1, h1.1.2, h1.2⟩
      · exact h9 z hz
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact h6
      · exact h10 z hz

theorem mapped_within {β : Type} {f : Expr → Option β} (hf : ∀ {a l}, f a = some l → a.Meets (.within rd)) : ∀ {as : List Expr} {ls : List β}, as.mapM f = some ls → Exprs.Meets (.within rd) as
  | [], _, _ => trivial
  | a :: as, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, h1, _, h2, _⟩ := h
    exact ⟨hf h1, mapped_within hf h2⟩

theorem constants_within {e : Expr} {cs : List (Ty × Lit)} (h : e.constants = some cs) : e.Meets (.within rd) := by
  unfold Expr.constants at h
  split at h
  · trivial
  · refine mapped_within (fun h => ?_) h
    split at h
    · trivial
    · cases h
  · cases h

theorem listed_within {e : Expr} {x : Ty × List Lit} (h : e.listed = some x) : e.Meets (.within rd) := by
  unfold Expr.listed at h
  split at h
  · trivial
  · refine ⟨trivial, ?_⟩
    split at h
    · obtain ⟨_, h1, _⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨ds, h1, _⟩ := Option.bind_eq_some_iff.1 h1
      refine mapped_within (fun h => ?_) h1
      unfold Expr.whole? at h
      split at h
      · trivial
      · cases h
    · split at h
      · obtain ⟨ls, h1, _⟩ := Option.map_eq_some_iff.1 h
        refine mapped_within (fun h => ?_) h1
        unfold Expr.element at h
        split at h
        · split at h
          · trivial
          · obtain ⟨_, h, _⟩ := Option.map_eq_some_iff.1 h; exact constants_within h
        · cases h
      · cases h
  · cases h

/-- The rows of a FOR that are constants read no table. -/
theorem rounds_within {q : Stmt} {rows : List RoundRow} (h : q.rounds = some rows) (hp : takesB q = true) : q.scan.Meets (.within rd) := by
  have from_ : ∀ {out hs cs g c e} {rs : List RoundRow}, roundsFrom out hs cs g c e = some rs → e.Meets (.within rd) := fun h => by
    obtain ⟨x, h1, _⟩ := Option.bind_eq_some_iff.1 h
    exact listed_within h1
  have cells : ∀ {cs : List (Col × Expr)}, (∀ x ∈ cs, x.2.Meets (.within rd)) → Computed.Meets (.within rd) cs := by
    intro cs
    induction cs with
    | nil => exact fun _ => trivial
    | cons c cs ih => exact fun h => ⟨h _ List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
  have picked : ∀ {cs : List (Col × Expr)}, (cs.all fun | (_, .getField _ (.col ..) _) => true | _ => false) = true → Computed.Meets (.within rd) cs := fun h => cells fun x hx => by
    have := List.all_eq_true.1 h x hx
    split at this
    · trivial
    · cases this
  unfold Stmt.rounds at h
  unfold takesB at hp
  dsimp only at hp
  split at h
  · rename_i e1
    rw [e1] at hp ⊢
    exact ⟨picked hp, trivial, ⟨from_ (Option.filter_eq_some_iff.1 h).1, trivial⟩, trivial⟩
  · rename_i e1
    rw [e1]
    split at h
    · exact ⟨trivial, ⟨from_ h, trivial⟩, trivial⟩
    · cases h
  · rename_i e1
    rw [e1] at hp ⊢
    split at h
    · exact ⟨picked hp, trivial, ⟨from_ h, trivial⟩, trivial⟩
    · cases h
  · cases h

theorem eachStep_ok {go : Goer α} {Q : List (String × Procedure)} (hg : GoerOk W S P rd wr Any kind Q go) {x : String} {q : Stmt} {sorted : Bool} {c : Code} {s s' : Seen} {b : Bool} {p p' : Flow α} {r r' : Flow (Reading α)} {os : List Owed}
    (h : eachStep T P kind go x q sorted c s b p r = .ok (s', p', r', os)) {Γ : Scene} (hs : s.Is b Γ) (hq : HasProcs Q Γ.procs) (ho : ∀ o ∈ os, o.Met W S P wr Any) (hu : ∀ a ∈ r.every, a.Uses rd wr) :
    Starts S P rd wr Any kind W Γ (.each x (.query q sorted) c) p r (s'.on Γ) p' r' := by
  simp only [eachStep, bind_ok, need_ok, orElse_ok] at h
  obtain ⟨rows, h1, vals, h2, h3, h4⟩ := h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, Option.any_eq_true] at h3
  obtain ⟨⟨⟨⟨hp, h3⟩, t, h5, h6⟩, h7⟩, h8⟩ := h3
  split at h4
  · rename_i he
    cases List.isEmpty_iff.1 he
    simp only [bind_ok, need_ok, oneOf_ok] at h4
    obtain ⟨⟨a, p1⟩, rfl, ds, h9, h10, h11⟩ := h4
    cases h11
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true, List.isEmpty_iff] at h10
    obtain ⟨⟨h10, rfl⟩, h12⟩ := h10
    rw [hs.self]
    exact .own (.unturned h10 (rounds_within h1 hp) h1 h5 h6 (hs.vars ▸ h7) h8 hs.none (commandsOf_ok hs h9) (weighs_owed hs ho fun o h => h) h12)
  · obtain ⟨ts, rfl, rfl, rfl, h9, h10, h11⟩ := lapsStep_ok hg h4 hs hq ho hu
    exact ⟨_, _, rfl, rfl, .each (rounds_within h1 hp) h1 (fun e => h3.resolve_left (by rw [e]; exact Bool.false_ne_true)) h2 h5 h6 (hs.vars ▸ h7) h8 h9 h10 h11⟩

theorem own_parts {a : α} : ∀ {r : Flow (Reading α)}, ∀ x ∈ (Reference.own a r).1, x.part = a
  | .stmt y r, x, h => by
    unfold Reference.own at h
    split at h
    · rename_i e
      rcases List.mem_cons.1 h with rfl | h
      · exact e
      · exact own_parts x h
    · cases h
  | .done, _, h | .raise .., _, h | .ifs .., _, h | .guarded .., _, h => by cases h

/-- Statements marked by their numbers. -/
theorem counted {β : Type} : ∀ {l : List β} {n : Nat}, ((l.zipIdx n).map fun x => ([x.2], x.1)).map (·.2) = l ∧ (((l.zipIdx n).map fun x => ([x.2], x.1)).map (·.1)).Nodup := by
  intro l n
  refine ⟨by rw [List.map_map]; exact List.zipIdx_map_fst n l, ?_⟩
  have h : ((l.zipIdx n).map fun x => ([x.2], x.1)).map (·.1) = (List.range' n l.length).map fun i => [i] := by
    rw [List.map_map, ← List.zipIdx_map_snd n l, List.map_map]; rfl
  rw [h]
  exact (List.nodup_range').map _ fun a b h e => h (List.cons.inj e).1

theorem outsideStep_ok {name : String} {text : Option Expr} {args : List Expr} {ts ns : List String} {s s' : Seen} {b : Bool} {p p' : Flow α} {r r' : Flow (Reading α)} {os : List Owed}
    (h : outsideStep T P kind name text args ts ns s b p r = .ok (s', p', r', os)) {Γ : Scene} (hs : s.Is b Γ) (ho : ∀ o ∈ os, o.Met W S P wr Any) (hu : ∀ a ∈ r.every, a.Uses rd wr) :
    Starts S P rd wr Any kind W Γ (.outside name text args ts ns) p r (s'.on Γ) p' r' := by
  simp only [outsideStep, bind_ok, need_ok, orElse_ok, oneOf_ok, outsideAt] at h
  obtain ⟨⟨a, p1⟩, rfl, E, hk, y, h1, z, h2, h3, h4, h5, h6⟩ := h
  cases h6
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true] at h3 h4
  obtain ⟨⟨rfl, rfl⟩, h3⟩ := h3
  obtain ⟨rfl, h4⟩ := h4
  have e1 := partsOf_ok h1
  have c := counted (l := (Reference.own a r).1) (n := 0)
  have hx : ∀ x ∈ y.all, x.2 ∈ (Reference.own a r).1 := fun x hx => by
    have := List.mem_map_of_mem (f := (·.2)) hx
    rwa [e1, c.1] at this
  have hu1 : ∀ x ∈ y.all, x.2.Uses rd wr := fun x h => hu _ (own_ok a r ▸ run_every (xs := (Reference.own a r).1) (r := (Reference.own a r).2) _ (hx x h))
  obtain ⟨r1, r2, r3⟩ := servesB_reads h2 hu1
  rw [← hs.vars] at h2
  have ht : ∀ e ∈ text.toList ++ args, ∀ m s M, Like (W.frozen S) S P wr Γ m s → (∃ k, Any k M) → ∃ r, (W.frozen S).Eval M m e r := fun e he m t M hm ⟨k, hM⟩ => by
    by_cases hp : surelyB s e = true
    · unfold surelyB at hp
      rw [← hs.vars] at hp
      exact settledB_ok (M := M) ⟨(fun _ _ _ _ h => Bool.noConfusion h), (fun _ _ _ _ h => Bool.noConfusion h)⟩ hm hp
    · exact ho (.total s false e) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simpa using hp⟩, rfl⟩)) Γ hs k M hm hM
  obtain ⟨g1, g2⟩ := servesB_ok (W := W) (S := S) (Q := fun M => ∃ k, Any k M) h2 ht (fun x hx => (standsAt_ok (List.all_eq_true.1 h5 x hx) hs).2.2.2) r1 r2 fun j _ c _ => by rw [hs.holds]; trivial
  have g3 := g2.trans e1
  rw [hs.self]
  refine .own (.outside hk h3 (ho _ List.mem_cons_self) hs.zone hs.none (fun e => ?_) r3 (fun x h => own_parts _ (hx x (e1 ▸ g3 ▸ h))) g1 (g3 ▸ c.2) (g3 ▸ c.1))
  rw [hs.depth]
  exact h4.resolve_left (by simp only [Option.isNone_iff_eq_none]; rintro rfl; cases e)

/-! ### EXECUTE IMMEDIATE of a text that was computed -/

omit [DecidableEq α] in
theorem toldB_meets {x : Reading α} {y : Expr × String} (h : toldB x = some y) (hu : x.Uses rd wr) : y.1.Meets (.within rd) := by
  unfold toldB at h
  split at h
  · rename_i h0
    split at h
    · rename_i c h1
      split at h
      · rename_i h2
        split at h
        · cases h
          exact (value_meets h2 ((hu h0).2.1 _ h1).1).2.1
        · cases h
      · cases h
    · cases h
  · cases h

omit [DecidableEq α] in
theorem usedB_meets {x : Reading α} {u : String × Expr} (h : usedB P x = some u) (hu : x.Uses rd wr) : u.2.Meets (.within rd) := by
  unfold usedB at h
  split at h
  · rename_i h0
    split at h
    · rename_i h1
      split at h
      · cases h
        have hp := putsOf_ok h1
        obtain ⟨b, hb⟩ := hp.assign
        exact (hb ▸ hp).reads ((hu h0).2.2 _ hb)
      · cases h
    · cases h
  · cases h

omit [DecidableEq α] in
/-- An expression that is owed, or that needs no function. -/
theorem total_owed {s : Seen} {b : Bool} {Γ : Scene} (hs : s.Is b Γ) {e : Expr} (ho : surelyB s e = false → (Owed.total s b e).Met W S P wr Any) :
    ∀ m t M, Like (W.frozen S) S P wr Γ m t → (∃ k, Any k M) → ∃ r, (W.frozen S).Eval M m e r := fun m t M hm ⟨k, hM⟩ => by
  by_cases hp : surelyB s e = true
  · unfold surelyB at hp
    rw [← hs.vars] at hp
    exact settledB_ok (M := M) ⟨(fun _ _ _ _ h => Bool.noConfusion h), (fun _ _ _ _ h => Bool.noConfusion h)⟩ hm hp
  · exact ho (by simpa using hp) Γ hs k M hm hM

theorem openStep_ok {e : Expr} {us : List (String × Expr)} {s : Seen} {b : Bool} {a : α} {l xs : List (Reading α)} {t : String} {bs : List (Reading α × Expr)} {os : List Owed} (h : openStep T P e us s b a l = .ok (t, bs, xs, os)) {Γ : Scene}
    (hs : s.Is b Γ) (ho : ∀ o ∈ os, o.Met W S P wr Any) (hu : ∀ x ∈ l, x.Uses rd wr) (hp : ∀ x ∈ l, x.part = a) :
    ∃ x as, l = x :: ((as ++ bs.map (·.1)) ++ xs) ∧ Opens S P rd wr Any W Γ a x as (bs.map (·.1)) e us t ∧ ∀ v ∈ Γ.vars, P v.1 = true := by
  cases l with
  | nil => cases h
  | cons x r =>
    simp only [openStep, bind_ok, need_ok, orElse_ok] at h
    obtain ⟨⟨e', t'⟩, h1, us', h2, h3, h4, h5, h6⟩ := h
    cases h6
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at h3 h4 h5
    cases sameE_ok h3.1
    cases sameAll_eq (samePair_eq sameAs_eq fun _ _ => Expr.same_eq _ _ _) h3.2
    obtain ⟨c1, c2⟩ := checksOf_ok (xs := r.drop us.length)
    have e1 : r = (r.take us.length ++ (checksOf (r.drop us.length)).1.map (·.1)) ++ (checksOf (r.drop us.length)).2 := by
      rw [List.append_assoc, ← c1, List.take_append_drop]
    have mem : ∀ y ∈ r.take us.length ++ (checksOf (r.drop us.length)).1.map (·.1), y ∈ r := fun y hy => e1 ▸ List.mem_append_left _ hy
    have seen : ∀ y ∈ x :: r.take us.length, VarTypes.Sees y.vars Γ := fun y hy => (standsAt_ok (h4.1 y hy) hs).2.2.2
    have owed : ∀ g ∈ e :: us.map (·.2), surelyB s g = false → (Owed.total s b g).Met W S P wr Any := fun g hg hn =>
      ho _ (List.mem_append_left _ (List.mem_map.2 ⟨g, List.mem_filter.2 ⟨hg, by simp [hn]⟩, rfl⟩))
    refine ⟨x, r.take us.length, congrArg (x :: ·) e1, ⟨⟨toldB_ok h1 (seen x List.mem_cons_self) (total_owed hs (owed e List.mem_cons_self)), ?_, ?_, h5.1.1.1, ?_⟩, fun y hy => ?_, hs.zone, ?_, toldB_meets h1 (hu x List.mem_cons_self), fun u hu' => ?_⟩, ?_⟩
    · exact Tree.each_imp (fun x hx u hu' h => usedB_ok h (seen x (List.mem_cons_of_mem _ hx)) (total_owed hs (owed u.2 (List.mem_cons_of_mem _ (List.mem_map_of_mem hu'))))) (Tree.mapM_some.1 h2)
    · intro y hy C
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact triedB_ok (c2 z hz) (standsAt_ok (h4.2 z hz) (hs.told us C)).2.2.2 (total_owed (hs.told us C) fun _ => ho _ (List.mem_append_right _ (List.mem_map.2 ⟨z, hz, rfl⟩)))
    · intro n hn
      obtain ⟨u, hu', rfl⟩ := List.mem_map.1 hn
      have := h5.1.1.2 u hu'
      rw [hs.vars]; simpa using this
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact hp y List.mem_cons_self
      · exact hp y (List.mem_cons_of_mem _ (mem y hy))
    · rw [hs.depth]; exact h5.2
    · obtain ⟨y, hy, h7⟩ := Each.of_mem (Tree.mapM_some.1 h2) u hu'
      exact usedB_meets h7 (hu y (List.mem_cons_of_mem _ (List.mem_of_mem_take hy)))
    · rw [hs.vars]; exact h5.1.2

omit [DecidableEq α] in
theorem queryOf_ok {xs : List (Reading α)} {q : Stmt} (h : queryOf xs = some q) : ∃ y b, xs = [y] ∧ y.stmt = .other (.query b q) := by
  unfold queryOf at h
  split at h
  · split at h
    · rename_i h1; cases h; exact ⟨_, _, rfl, h1⟩
    · cases h
  · cases h

omit [DecidableEq α] in
theorem receivesB_ok {V : Scope} {n : String} {w i : Nat} {x : Reading α} {y : String × Ty × Core.Conv} {Γ : Scene} (h : receivesB P V n w i x y = true) (hv : Γ.vars = V) : Receives P Γ n w i x y := by
  simp only [receivesB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨⟨n', u', e'⟩, h6, h7⟩ := (Option.any_eq_true _ _).1 h5
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h7
  obtain ⟨⟨rfl, rfl⟩, h8⟩ := h7
  obtain ⟨q, -, h9⟩ := (Option.any_eq_true _ _).1 h8
  obtain ⟨h9, h10⟩ := Bool.and_eq_true_iff.1 h9
  exact ⟨h1, h2, hv ▸ h3, h4, q, e', h9, assignsB_ok h10, putsOf_ok h6⟩

theorem found_vars {V : Scope} : ∀ {ns : List String} {ys : Scope}, (ns.mapM fun n => V.find? (·.1 == n)) = some ys → ns = ys.map (·.1) ∧ ∀ y ∈ ys, y ∈ V := fun {ns ys} h => by
  replace h := Tree.mapM_some.1 h
  induction ns generalizing ys with
  | nil => cases ys with
    | nil => exact ⟨rfl, nofun⟩
    | cons => exact h.elim
  | cons n ns ih => cases ys with
    | nil => exact h.elim
    | cons y ys =>
      obtain ⟨h1, h2⟩ := h
      obtain ⟨h3, h4⟩ := ih h2
      have h5 := List.find?_some h1
      exact ⟨by rw [List.map_cons, ← h3, show y.1 = n by simpa using h5], fun z hz => (List.mem_cons.1 hz).elim (fun e => e ▸ List.mem_of_find?_eq_some h1) (h4 z)⟩

/-- What is owed of the text, in the scene of the text. -/
theorem reads_owed {s : Seen} {b : Bool} {Γ : Scene} (hs : s.Is b Γ) {us : List (String × Expr)} {t : String} {r : Read} (h : ∀ Γ, (s.told us).Is b Γ → ∀ m st, Like (W.frozen S) S P wr Γ m st → W.read m t = r) : ReadsAs W S P wr Γ us t r :=
  fun C m st hm => h _ (hs.told us C) m st hm

theorem textStep_ok {e : Expr} {ns : List String} {us : List (String × Expr)} {s s' : Seen} {b : Bool} {p p' : Flow α} {r r' : Flow (Reading α)} {os : List Owed} (h : textStep T P kind e ns us s b p r = .ok (s', p', r', os)) {Γ : Scene} (hs : s.Is b Γ)
    (ho : ∀ o ∈ os, o.Met W S P wr Any) (hu : ∀ a ∈ r.every, a.Uses rd wr) : Starts S P rd wr Any kind W Γ (.execute e ns us) p r (s'.on Γ) p' r' := by
  simp only [textStep, bind_ok, need_ok, oneOf_ok, decide_eq_true_eq, Bool.and_eq_true] at h
  obtain ⟨⟨a, p1⟩, rfl, ⟨n, ns'⟩, hk, ⟨rfl, rfl⟩, ⟨t, bs, xs, os1⟩, h1, os2, h2, h3⟩ := h
  cases h3
  dsimp only at h2 ho
  unfold bodyAt at h2
  obtain ⟨E, hk⟩ := textAt_ok hk
  obtain ⟨x, as, h4, h5, hv⟩ := openStep_ok h1 hs (fun o h => ho o (List.mem_append_left _ h)) (own_uses hu) own_parts
  have ho := fun o h => ho o (List.mem_append_right _ h)
  have hu' : ∀ y ∈ xs, y.Uses rd wr := fun y hy => own_uses hu y (h4 ▸ List.mem_cons_of_mem _ (List.mem_append_right _ hy))
  have hp : ∀ y ∈ xs, y.part = a := fun y hy => own_parts y (h4 ▸ List.mem_cons_of_mem _ (List.mem_append_right _ hy))
  rw [hs.self]
  refine .own ?_
  rw [h4]
  split at h2
  · rename_i q hq _
    obtain ⟨h6, h7⟩ := need_ok.1 h2
    cases h7
    obtain ⟨y, b', rfl, hy⟩ := queryOf_ok hq
    have st := fun C => standsAt_ok (List.all_eq_true.1 h6 y (List.mem_singleton.2 rfl)) (hs.told us C)
    exact .asked hk h5 (reads_owed hs (ho _ (List.mem_singleton.2 rfl))) (hp y (List.mem_singleton.2 rfl)) (st []).2.1 hy fun C => (st C).2.2.2
  · simp only [bind_ok] at h2
    obtain ⟨ds, -, cs, -, os3, h6, h7⟩ := h2
    cases h7
    exact .text hk h5 (reads_owed hs (ho _ List.mem_cons_self)) (fun C => tablesAt_ok h6 (hs.told us C) (fun o h => ho o (List.mem_cons_of_mem _ h)) hu') hv
  · simp only [intoAt, bind_ok, orElse_ok] at h2
    obtain ⟨ys, h6, h7⟩ := h2
    obtain ⟨h9, h8⟩ := found_vars h6
    rw [h9] at hk ⊢
    clear h9
    split at h7
    · rename_i y x
      obtain ⟨y1, u, l⟩ := y
      simp only [bind_ok, orElse_ok, need_ok, Bool.and_eq_true, decide_eq_true_eq] at h7
      obtain ⟨⟨n', u', e'⟩, h9, q, -, ⟨⟨⟨⟨g1, g2⟩, rfl⟩, rfl⟩, g3⟩, h10⟩ := h7
      cases h10
      obtain ⟨q', rfl, g4, g5, g6⟩ := ho _ (List.mem_singleton.2 rfl)
      have st := fun C => standsAt_ok g1 (hs.told us C)
      exact .askedInto hk h5 (reads_owed hs g6) (hp x (List.mem_singleton.2 rfl)) (st []).2.1 (fun C => (st C).2.2.2) (hs.vars ▸ h8 _ (List.mem_singleton.2 rfl)) g2 g4 g5 (assignsB_ok g3) (putsOf_ok h9)
    · rename_i y ys x xs _
      split at h7
      · rename_i m b' q hx
        simp only [need_ok, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h7
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩, h10⟩ := h7
        cases h10
        obtain ⟨q', i1, i2, i3, i4⟩ := ho _ (List.mem_singleton.2 rfl)
        have st := fun C => standsAt_ok g1 (hs.told us C)
        refine .askedIntos (ys := y :: ys) hk h5 (reads_owed hs i4) hp (st []).2.1 (fun C => (st C).2.2.2) hx ⟨i1.symm, g4.trans i3.symm⟩ i2 g5 g2 (by rw [hs.vars]; simpa using g3) (List.cons_ne_nil _ _) g6 g7 fun i c z hc hz => ?_
        have := List.all_eq_true.1 g8 ((c, z), i) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_zip_eq_some.2 ⟨hc, hz⟩))
        exact receivesB_ok this hs.vars
      · cases h7
    · cases h7

/-! ## CREATE PROCEDURE and CALL -/

theorem HasProcs.lookup {Q F : List (String × Procedure)} (h : HasProcs Q F) {n : String} {d : Procedure} (hn : Q.lookup n = some d) : F.lookup n = some d := by
  obtain ⟨R, rfl⟩ := h
  rw [List.lookup_append, hn]; rfl

theorem front_append {β : Type} {t : Flow β} : ∀ {q : Flow β}, front (spine q) (q.append t) = q
  | .done => by simp [spine, front]
  | .stmt _ _ | .raise _ _ | .ifs _ _ _ _ _ _ | .guarded _ _ _ _ => by simp [spine, Flow.append, front, front_append]

omit [DecidableEq α] in
theorem createsAt_ok {name : String} {p : Flow α} (h : createsAt kind name p = true) : ∃ a p' ps, p = .stmt a p' ∧ kind a = .procedure name ps := by
  unfold createsAt at h
  split at h
  · split at h
    · rename_i h1; cases of_decide_eq_true h; exact ⟨_, _, _, rfl, h1⟩
    · cases h
  · cases h

omit [DecidableEq α] in
theorem uncalledStep_ok {what name : String} {s s' : Seen} {b : Bool} {p p' : Flow α} {r r' : Flow (Reading α)} {os : List Owed} (hk : createsAt kind name p = true)
    (h : uncalledStep what name s b p r = .ok (s', p', r', os)) {Γ : Scene} (hs : s.Is b Γ) (ho : ∀ o ∈ os, o.Met W S P wr Any) : Starts S P rd wr Any kind W Γ (.passed what name) p r (s'.on Γ) p' r' := by
  obtain ⟨a, p1, ps, rfl, h1⟩ := createsAt_ok hk
  simp only [uncalledStep, bind_ok, need_ok, oneOf_ok] at h
  obtain ⟨⟨_, _⟩, e, h2, h3⟩ := h
  cases e; cases h3
  simp only [Bool.not_eq_true'] at h2
  subst h2
  rw [hs.self]
  exact ⟨.stmt _ .done, .done, rfl, rfl, .uncalled h1 hs.none (ho _ List.mem_cons_self)⟩

theorem mem_valuesOf {args : List Argument} {e : Expr} : e ∈ valuesOf args ↔ .value e ∈ args := by
  simp only [valuesOf, List.mem_filterMap]
  constructor
  · rintro ⟨x, h, h1⟩
    cases x <;> cases h1
    exact h
  · exact fun h => ⟨_, h, rfl⟩

omit [DecidableEq α] in
/-- An argument that is an expression uses what its statement uses. -/
theorem paired_values {n : Nat} {V : Scope} : ∀ {ps : List Param} {args : List Argument} {xs : List (Reading α)} {hs : List ((String × Ty) × String)}, ps.length = args.length → pairedB (handB P n V) (ps.zip args) xs = some hs → (∀ x ∈ xs, x.Uses rd wr) → ∀ a ∈ args, a.Uses rd
  | _, [], _, _, _, _, _, _, ha => by cases ha
  | [], _ :: _, _, _, hl, _, _, _, _ => by cases hl
  | p :: ps, b :: args, [], _, _, h, _, _, _ => by cases h
  | p :: ps, b :: args, x :: xs, hs, hl, h, hu, a, ha => by
    simp only [List.zip_cons_cons, pairedB] at h
    split at h
    · rename_i h1 h2
      rcases List.mem_cons.1 ha with rfl | ha
      · cases a with
        | «variable» => trivial
        | value e =>
          obtain ⟨h3, d, t, h4⟩ := handB_value h1
          obtain ⟨c, hc⟩ := h4.assign
          exact (hc ▸ h4).reads ((hu x List.mem_cons_self h3).2.2 _ hc)
      · exact paired_values (by simpa using hl) h2 (fun y hy => hu y (List.mem_cons_of_mem _ hy)) a ha
    · cases h

theorem callStep_ok {go : Goer α} {Q : List (String × Procedure)} (hg : GoerOk W S P rd wr Any kind Q go) {n : String} {args : List Argument} {s s' : Seen} {b : Bool} {p p' : Flow α} {r r' : Flow (Reading α)} {os : List Owed}
    (h : callStep T P kind go Q n args s b p r = .ok (s', p', r', os)) {Γ : Scene} (hs : s.Is b Γ) (hq : HasProcs Q Γ.procs) (ho : ∀ o ∈ os, o.Met W S P wr Any) (hu : ∀ a ∈ r.every, a.Uses rd wr) :
    Starts S P rd wr Any kind W Γ (.call n args) p r (s'.on Γ) p' r' := by
  simp only [callStep, bind_ok, need_ok, orElse_ok, oneOf_ok] at h
  obtain ⟨⟨a, p1⟩, rfl, d, h1, h2, y, h3, h4, ⟨s1, p2, r2, os1⟩, h5, ⟨z, p3⟩, rfl, ls, h6, h7, h8⟩ := h
  cases h8
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2 h7
  obtain ⟨⟨h2, h2'⟩, hd⟩ := h2
  obtain ⟨⟨h7, hf⟩, hk⟩ := h7
  have hf : s1.funs = s.funs := by have := congrArg Seen.funs (Seen.same_ok hf :); exact this
  have hr := own_ok a r
  have hu1 : ∀ x ∈ (Reference.own a r).1, x.Uses rd wr := fun x hx => hu x (hr ▸ run_every _ hx)
  have hu2 : ∀ x ∈ (Reference.own a r).2.every, x.Uses rd wr := fun x hx => hu x (by rw [hr, run_append, every_append]; exact List.mem_append_right _ hx)
  have hargs : ∀ e ∈ args, e.Uses rd := by
    unfold entersB at h3
    split at h3
    · rename_i h9 _
      exact paired_values h2' h9 fun x hx => hu1 x (List.mem_of_mem_take hx)
    · cases h3
  have ht : ∀ c ∈ d.params.zip args, ∀ e, c.2 = .value e → ∀ m t M, Like (W.frozen S) S P wr Γ m t → (∃ k, Any k M) → ∃ r, (W.frozen S).Eval M m e r := fun c hc e he m t M hm ⟨k, hM⟩ => by
    by_cases hp : surelyB s e = true
    · unfold surelyB at hp
      rw [← hs.vars] at hp
      exact settledB_ok (M := M) ⟨(fun _ _ _ _ h => Bool.noConfusion h), (fun _ _ _ _ h => Bool.noConfusion h)⟩ hm hp
    · exact ho (.total s b e) (List.mem_append_left _ (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨mem_valuesOf.2 (he ▸ (List.of_mem_zip hc).2), by simpa using hp⟩, rfl⟩)) Γ hs k M hm hM
  rw [← hs.vars] at h3 h6
  have he := entersB_ok (W := W.frozen S) (S := S) (wr := wr) (Q := fun M => ∃ k, Any k M) h3 (fun x hx => (standsAt_ok (List.all_eq_true.1 h4 x hx) hs).2.2.2) ht
  have h9 : ∀ C, Starts S P rd wr Any kind W { Γ with vars := y.1.map fun h => (h.2, h.1.2, .keep), depth := Γ.depth + 1, callers := C } d.body p1 (Reference.own a r).2
      (s1.on { Γ with vars := y.1.map fun h => (h.2, h.1.2, .keep), depth := Γ.depth + 1, callers := C }) (.stmt z p3) r2 := fun C =>
    hg h5 ⟨rfl, hs.funs, hs.zone, hs.holds, hs.saved, congrArg (· + 1) hs.depth⟩ hq (fun o h => ho o (List.mem_append_right _ h)) hu2
  obtain ⟨q, u, rfl, e2, -⟩ := h9 []
  have h10 : ∀ C, Told S P rd wr Any kind W { Γ with vars := y.1.map fun h => (h.2, h.1.2, .keep), depth := Γ.depth + 1, callers := C } d.body q u { s1.on Γ with callers := C } := fun C => by
    obtain ⟨q', u', e1, e3, h⟩ := h9 C
    cases append_cancel e1; cases append_cancel (e2.symm.trans e3); exact h
  have hc : front (spine (Reference.own a r).2 - spine r2) (Reference.own a r).2 = u := by
    rw [e2, spine_append, Nat.add_sub_cancel]; exact front_append
  rw [hc] at hk
  have hl := leavesB_ok (Γ := Γ) (Γ' := s1.on Γ) h6
  have := Told.called (S := S) (rd := rd) (Any := Any) (kind := kind) (a := a) (z := z) h2 h7 (hq.lookup h1) (hs.depth ▸ hd) h2' hs.zone hargs (fun x hx => own_parts x (List.take_append_drop args.length (Reference.own a r).1 ▸ hx)) (fun x hx => own_parts x hx) he hl h10
    (hf.trans hs.funs.symm) rfl hs.zone fun x hx => by simpa using List.all_eq_true.1 hk x (hs.vars ▸ hx)
  have hw := own_ok z r2
  have e4 : (Reference.own a r).1.foldr Flow.stmt .done = Flow.append (((Reference.own a r).1.take args.length).foldr .stmt .done) (((Reference.own a r).1.drop args.length).foldr .stmt .done) := by
    rw [← run_append, ← List.foldr_append, List.take_append_drop]
  have e5 : r = (Flow.append (Flow.append (((Reference.own a r).1.take args.length).foldr .stmt .done) (((Reference.own a r).1.drop args.length).foldr .stmt .done)) (Flow.append u ((Reference.own z r2).1.foldr .stmt .done))).append (Reference.own z r2).2 := by
    have e6 : (Reference.own a r).2 = u.append (Flow.append ((Reference.own z r2).1.foldr .stmt .done) (Reference.own z r2).2) := e2.trans (congrArg (u.append ·) (hw.trans run_append))
    rw [← e4]
    exact (hr.trans run_append).trans ((congrArg (Flow.append _) e6).trans (by simp only [flow_append_assoc]))
  rw [hs.self]
  exact ⟨.stmt a (q.append (.stmt z .done)), _, congrArg (Flow.stmt a) glue_stmt, e5, this⟩

/-! ## The theorem -/

theorem follow_ok {Q : List (String × Procedure)} : ∀ n, GoerOk W S P rd wr Any kind Q (follow T P kind Q n)
  | 0 => fun h => by cases h
  | n + 1 => by
    have ih : GoerOk W S P rd wr Any kind Q (follow T P kind Q n) := follow_ok n
    rename_i c s b p r s' p' r' os
    intro h Γ hs hq ho hu
    unfold follow at h
    split at h
    · split at h
      · split at h
        · rename_i a p1 hk
          cases h
          rw [hs.self]
          exact ⟨.stmt a .done, .done, rfl, rfl, .silent hk⟩
        · cases h
          rw [hs.self]
          exact ⟨.done, .done, rfl, rfl, .skip⟩
      · cases h
        rw [hs.self]
        exact ⟨.done, .done, rfl, rfl, .skip⟩
    · exact commitStep_ok ih h hs hq ho hu
    · simp only [bind_ok] at h
      obtain ⟨⟨s1, p1, r1, os1⟩, h1, ⟨s2, p2, r2, os2⟩, h2, h3⟩ := h
      cases h3
      obtain ⟨q, u, rfl, rfl, h4⟩ := ih h1 hs hq (fun o h => ho o (List.mem_append_left _ h)) hu
      obtain ⟨q', u', rfl, rfl, h5⟩ := ih h2 hs.on hq (fun o h => ho o (List.mem_append_right _ h)) fun a ha => hu a (by rw [every_append]; exact List.mem_append_right _ ha)
      exact ⟨_, _, flow_append_assoc.symm, flow_append_assoc.symm, .seq h4 h5⟩
    · exact tablesStep_ok h hs ho hu
    · exact functionStep_ok h hs ho
    · exact declareStep_ok h hs
    · exact setStep_ok h hs
    · exact fieldsStep_ok h hs ho
    · exact forkStep_ok ih h hs hq ho hu
    · exact holdStep_ok ih h hs hq ho hu
    · exact raiseStep_ok h
    · exact blockStep_ok ih h hs hq ho hu
    · exact guardStep_ok ih h hs hq ho hu
    · exact whilstStep_ok ih h hs hq ho hu
    · exact repeatsStep_ok ih h hs hq ho hu
    · exact loopStep_ok ih h hs hq ho hu
    · exact eachStep_ok ih h hs hq ho hu
    · split at h
      · rename_i hk; exact uncalledStep_ok hk h hs ho
      · exact passedStep_ok h hs ho
    · cases h
    · exact textStep_ok h hs ho hu
    · exact callStep_ok ih h hs hq ho hu
    · exact outsideStep_ok h hs ho hu
    all_goals cases h

/-- 題名: 検査を通ったスクリプトは、別に示すことが成り立てば、`Told` の形である。手続きを作る文が、並びの中にあってよい -/
theorem followAll_ok {m : Nat} : ∀ {c : Code} {Q : List (String × Procedure)} {s s' : Seen} {p p' : Flow α} {r r' : Flow (Reading α)} {os : List Owed}, followAll T P kind m c Q s p r = .ok (s', p', r', os) →
    ∀ {Γ : Scene}, s.Is false Γ → HasProcs Q Γ.procs → (∀ o ∈ os, o.Met W S P wr Any) → (∀ a ∈ r.every, a.Uses rd wr) → ∃ F, Starts S P rd wr Any kind W Γ c p r { s'.on Γ with procs := F } p' r' := by
  intro c
  have one : ∀ {c : Code} {Q : List (String × Procedure)} {s s' : Seen} {p p' : Flow α} {r r' : Flow (Reading α)} {os : List Owed}, follow T P kind Q m c s false p r = .ok (s', p', r', os) →
      ∀ {Γ : Scene}, s.Is false Γ → HasProcs Q Γ.procs → (∀ o ∈ os, o.Met W S P wr Any) → (∀ a ∈ r.every, a.Uses rd wr) → ∃ F, Starts S P rd wr Any kind W Γ c p r { s'.on Γ with procs := F } p' r' := fun h Γ hs hq ho hu => ⟨Γ.procs, follow_ok m h hs hq ho hu⟩
  induction c with
  | seq c d ih1 ih2 =>
    clear ih1
    intro Q s s' p p' r r' os h Γ hs hq ho hu
    unfold followAll at h
    split at h
    · rename_i e
      cases e
      simp only [bind_ok, need_ok, oneOf_ok] at h
      obtain ⟨⟨a, p1⟩, rfl, h1, ⟨s1, p2, r2, os1⟩, h2, h3⟩ := h
      cases h3
      have h4 := Told.procedure (S := S) (P := P) (rd := rd) (wr := wr) (Any := Any) (kind := kind) (of_decide_eq_true h1) hs.none (ho _ List.mem_cons_self)
      obtain ⟨R, hR⟩ := hq
      obtain ⟨F, q, u, rfl, rfl, h5⟩ := ih2 h2 (Γ := { Γ with procs := _ :: Γ.procs }) ⟨hs.vars, hs.funs, hs.zone, hs.holds, hs.saved, hs.depth⟩ ⟨R, congrArg (List.cons _) hR⟩ (fun o h => ho o (List.mem_cons_of_mem _ h)) hu
      exact ⟨F, .stmt a q, u, rfl, rfl, .seq h4 h5⟩
    · rename_i e
      cases e
      exact one h hs hq ho hu
    · rename_i e
      cases e
      simp only [bind_ok] at h
      obtain ⟨⟨s1, p1, r1, os1⟩, h1, ⟨s2, p2, r2, os2⟩, h2, h3⟩ := h
      cases h3
      obtain ⟨q, u, rfl, rfl, h4⟩ := follow_ok (W := W) (S := S) (rd := rd) (wr := wr) (Any := Any) m h1 hs hq (fun o h => ho o (List.mem_append_left _ h)) hu
      obtain ⟨F, q', u', rfl, rfl, h5⟩ := ih2 h2 hs.on hq (fun o h => ho o (List.mem_append_right _ h)) fun a ha => hu a (by rw [every_append]; exact List.mem_append_right _ ha)
      exact ⟨F, _, _, flow_append_assoc.symm, flow_append_assoc.symm, .seq h4 h5⟩
    · rename_i e
      exact absurd rfl (e _ _)
  | _ => intro Q s s' p p' r r' os h Γ hs hq ho hu; exact one h hs hq ho hu

end Flowtract.GoogleSql.Tree.Reference
