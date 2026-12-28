import Flowtract.Translate.StepSound

/-!
# Flowtract.Translate.Asked — a request is only for what has no answer yet

A step that cannot go on asks the analyzer. The theorems here follow the judgement of `Translate.step` through every way of reading a node and say that what it then asks for is
not empty and has no answer among those that were handed over. `Flowtract.Translate.step_need` states it for a whole step.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode)
open Flowtract.Proto (Descriptors Msg)
open Flowtract.GoogleSql.Tree (Scope)

/-- 意味: 要求の並び `l` が空でなく、そのどれにも、渡された答え `rs` の中に答えが無いこと。要求と答えは、識別子で対応する。 -/
def Unanswered (rs : List Response) (l : List Request) : Prop := l ≠ [] ∧ ∀ r ∈ l, ∀ a ∈ rs, a.id ≠ r.id

theorem Unanswered.append {rs : List Response} {l l' : List Request} (h : ∀ r ∈ l, ∀ a ∈ rs, a.id ≠ r.id) (h' : Unanswered rs l') : Unanswered rs (l ++ l') :=
  ⟨fun e => h'.1 (List.append_eq_nil_iff.1 e).2, fun r hr => (List.mem_append.1 hr).elim (h r) (h'.2 r)⟩

theorem answerOf_none {ds : Descriptors} {rs : List Response} {node : String} {r : Request} {say : String → String} (h : answerOf ds rs node r say = .ok none) :
    ∀ a ∈ rs, a.id ≠ r.id := by
  unfold answerOf at h
  split at h
  · rename_i hf
    intro a ha he
    exact List.find?_eq_none.1 hf a ha (by simpa using he)
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h <;> cases h
    · cases h
    · split at h <;> cases h
    all_goals first | cases h | (split at h <;> first | cases h | (split at h <;> cases h))

theorem one_unanswered {ds : Descriptors} {rs : List Response} {node : String} {r : Request} {say : String → String} (h : answerOf ds rs node r say = .ok none) :
    Unanswered rs [r] := ⟨nofun, fun _ hr => List.mem_singleton.1 hr ▸ answerOf_none h⟩

/-! ## The statements of a script -/

theorem Desk.answer_none {t : Desk} {s : GoogleSql.Tree.Scope} {it : GoogleSql.Tree.Script.Item} {r : Request} {made : List (String × Option String)} (h : t.answer s it r made = .ok none) : ∀ a ∈ t.responses, a.id ≠ r.id := by
  unfold Desk.answer at h
  split at h
  · cases h
  · exact answerOf_none h

theorem Desk.items_waits {t : Desk} {j : Nat} : ∀ {its : List GoogleSql.Tree.Script.Item} {k : Nat} {s : Scope} {needed l : List Request},
    (∀ r ∈ needed, ∀ a ∈ t.responses, a.id ≠ r.id) → t.items j k s its needed = .ok (.wait l) → Unanswered t.responses l
  | [], k, s, needed, l, hn, h => by
    simp only [Desk.items] at h
    split at h
    · cases h
    · rename_i he
      cases h
      exact ⟨by simpa using he, hn⟩
  | it :: its, k, s, needed, l, hn, h => by
    simp only [Desk.items] at h
    obtain ⟨r, -, h⟩ := bind_ok h
    obtain ⟨a, ha, h⟩ := bind_ok h
    have more : a = none → ∀ q ∈ needed ++ [r], ∀ a ∈ t.responses, a.id ≠ q.id := fun e q hq =>
      (List.mem_append.1 hq).elim (hn q) fun hq => List.mem_singleton.1 hq ▸ Desk.answer_none (e ▸ ha)
    cases a with
    | none =>
      dsimp only at h
      split at h
      · cases h; exact ⟨by simp, more rfl⟩
      · exact Desk.items_waits (more rfl) h
    | some x =>
      dsimp only at h
      split at h
      · unfold stopReasons at h; dsimp only at h; split at h <;> cases h
      · obtain ⟨y, hy, h⟩ := bind_ok h
        cases y with
        | wait rs => cases h; exact Desk.items_waits hn hy
        | read => cases h

theorem Desk.jobs_waits {t : Desk} : ∀ {texts : List String} {j : Nat} {s : Scope} {l : List Request}, t.jobs j s texts = .ok (.wait l) → Unanswered t.responses l
  | [], j, s, l, h => by simp only [Desk.jobs] at h; cases h
  | text :: texts, j, s, l, h => by
    simp only [Desk.jobs] at h
    obtain ⟨r, -, h⟩ := bind_ok h
    obtain ⟨a, ha, h⟩ := bind_ok h
    cases a with
    | none => cases h; exact one_unanswered ha
    | some x =>
      dsimp only at h
      split at h
      · unfold stopReasons at h; dsimp only at h; split at h <;> cases h
      · obtain ⟨y, hy, h⟩ := bind_ok h
        cases y with
        | wait rs => cases h; exact Desk.items_waits (fun _ h => absurd h List.not_mem_nil) hy
        | read =>
          obtain ⟨z, hz, h⟩ := bind_ok h
          cases z with
          | wait rs => cases h; exact Desk.jobs_waits hz
          | read => cases h

theorem Script.read_waits {w : Script} {desk : String → Desk} {sha : ByteArray → String} {l : List Request} (h : w.read desk sha = .ok (.inl l)) :
    Unanswered (desk w.path).responses l := by
  unfold Script.read at h
  obtain ⟨y, hy, h⟩ := bind_ok h
  cases y with
  | wait rs => cases h; exact Desk.jobs_waits hy
  | read =>
    dsimp only at h
    repeat' split at h
    all_goals first | cases h | (unfold stopReasons at h; dsimp only at h; split at h <;> cases h)

/-! ## The nodes -/

/-- What a node still waits for has no answer. -/
def AsksOpen (rs : List Response) (m : M Looked) : Prop := ∀ l, m = .ok (.wait l) → Unanswered rs l

section
variable {sha : ByteArray → String} {rs : List Response} {desk : String → Desk}

theorem waits_error (e : Stop) : AsksOpen rs (.error e) := fun _ h => by cases h

theorem waits_bind {α : Type} {m : M α} {f : α → M Looked} (h : ∀ a, m = .ok a → AsksOpen rs (f a)) : AsksOpen rs (m >>= f) := fun l hl => by
  obtain ⟨a, ha, hl⟩ := bind_ok hl
  exact h a ha l hl

theorem waits_reasons (n : String) (r : GoogleSql.Tree.Refusals) (l : List String) : AsksOpen rs (stopReasons n r l) := by
  unfold stopReasons; dsimp only; split <;> exact waits_error _

theorem waits_scripted (moved ts x source parts notes ex plain fading scopes) : AsksOpen rs (scripted sha moved ts x source parts notes ex plain fading scopes) := by
  unfold scripted
  refine waits_bind fun _ _ => ?_
  dsimp only
  generalize List.find? _ _ = found
  cases found with
  | none => exact waits_error _
  | some y => exact fun _ h => by cases h

theorem waits_operated (D moved ts x ns outs notes ex fading scopes) : AsksOpen rs (operated sha D moved ts x ns outs notes ex fading scopes) := by
  unfold operated
  refine waits_bind fun _ _ => ?_
  dsimp only
  split
  · exact waits_error _
  · split
    · exact waits_error _
    · exact fun _ h => by cases h

theorem waits_read (hd : ∀ p, (desk p).responses = rs) {w : Script} {l : List Request} (h : w.read desk sha = .ok (.inl l)) : AsksOpen rs (.ok (.wait l)) :=
  fun _ hl => by cases hl; exact hd w.path ▸ Script.read_waits h

theorem waits_keptStep (hd : ∀ p, (desk p).responses = rs) (D moved ts x start texts fading) : AsksOpen rs (keptStep sha desk D moved ts x start texts fading) := by
  unfold keptStep; dsimp only
  refine waits_bind fun a ha => ?_
  split
  · exact waits_read hd ha
  · split
    · exact waits_error _
    · split
      · refine waits_bind fun b hb => ?_
        split
        · exact waits_read hd hb
        · refine waits_bind fun _ _ => ?_
          split
          · exact waits_error _
          · split
            · exact waits_error _
            · exact waits_scripted _ _ _ _ _ _ _ _ _ _
      · exact waits_error _

theorem waits_filesStep (a ts x cs s ex) : AsksOpen rs (filesStep sha a ts x cs s ex) := by
  unfold filesStep; dsimp only
  split
  · exact waits_error _
  · split
    · split
      · exact waits_error _
      · exact waits_bind fun _ _ => waits_bind fun _ _ => waits_bind fun _ _ _ h => by cases h
    · exact waits_error _

theorem waits_shownStep (ages D moved ts x start cs s ex) : AsksOpen rs (shownStep sha ages D moved ts x start cs s ex) := by
  unfold shownStep; dsimp only
  split
  · exact waits_error _
  · split
    · exact waits_error _
    · split
      · exact waits_reasons _ _ _
      · split
        · split
          · exact waits_error _
          split
          · exact waits_error _
          · refine waits_bind fun _ _ => ?_
            split
            · split
              · exact waits_scripted _ _ _ _ _ _ _ _ _ _
              · exact waits_bind fun _ h => absurd h stopReasons_ne
            · exact waits_scripted _ _ _ _ _ _ _ _ _ _
        · exact waits_error _

theorem waits_operationStep (hd : ∀ p, (desk p).responses = rs) (D moved a ts x start texts) : AsksOpen rs (operationStep sha desk D moved a ts x start texts) := by
  unfold operationStep; dsimp only
  split
  · exact waits_error _
  · refine waits_bind fun b hb => ?_
    split
    · exact fun _ hl => by cases hl; exact hd "create" ▸ Desk.jobs_waits hb
    · split
      · exact waits_error _
      split
      · exact waits_filesStep _ _ _ _ _ _
      split
      · exact waits_shownStep _ _ _ _ _ _ _ _ _
      split
      · exact waits_error _
      split
      · exact waits_error _
      · split
        · split
          · split
            · exact waits_error _
            · exact waits_keptStep hd _ _ _ _ _ _ _
          · exact waits_error _
        · split
          · exact waits_reasons _ _ _
          · split
            · exact waits_error _
            split
            · exact waits_error _
            · exact waits_bind fun _ _ => waits_operated _ _ _ _ _ _ _ _ _ _

theorem lastingPlan_waits (hd : ∀ p, (desk p).responses = rs) {D ts n start texts l} (h : lastingPlan sha desk D ts n start texts = .ok (.inl l)) : Unanswered rs l := by
  unfold lastingPlan at h
  obtain ⟨a, ha, h⟩ := bind_ok h
  split at h
  · cases h
    have := Script.read_waits ha
    rwa [show ({ desk (tableScript { n with expires := .never } start texts).path with
      tables := ts.map fun t => { t with expires := .never } } : Desk).responses = _ from hd _] at this
  · split at h
    · cases h
    · unfold stopReasons at h; dsimp only at h; split at h <;> cases h
  · cases h

theorem waits_viewStep (hd : ∀ p, (desk p).responses = rs) (D moved ts x start) : AsksOpen rs (viewStep sha desk D moved ts x start) := by
  unfold viewStep
  refine waits_bind fun _ _ => waits_bind fun a ha => ?_
  split
  · exact waits_read hd ha
  · split
    · exact waits_error _
    · split
      · exact waits_error _
      · split
        · refine waits_bind fun _ _ => ?_
          split
          · refine waits_bind fun b hb => ?_
            split
            · exact fun _ hl => by cases hl; exact lastingPlan_waits hd hb
            · exact waits_scripted _ _ _ _ _ _ _ _ _ _
          · exact waits_scripted _ _ _ _ _ _ _ _ _ _
        · exact waits_error _

theorem waiting_unanswered {α : Type} {l : List (List Request ⊕ α)} (h : ∀ x ∈ l, ∀ r, x = .inl r → Unanswered rs r) (he : (waiting l).isEmpty = false) :
    Unanswered rs (waiting l) := by
  refine ⟨by simpa using he, fun r hr => ?_⟩
  obtain ⟨x, hx, hr⟩ := List.mem_flatMap.1 hr
  cases x with
  | inl q => exact (h _ hx q rfl).2 r hr
  | inr _ => cases hr

theorem waits_updateStep (hd : ∀ p, (desk p).responses = rs) (D moved x start creation inc) : AsksOpen rs (updateStep sha desk D moved x start creation inc) := by
  unfold updateStep; dsimp only
  refine waits_bind fun a ha => ?_
  split
  · exact waits_read hd ha
  · split
    · exact waits_error _
    · split
      · exact fun _ h => by cases h
      · refine waits_bind fun _ _ => waits_bind fun _ _ => waits_bind fun read hr => waits_bind fun _ _ => ?_
        split
        · rename_i hw
          refine fun _ hl => ?_
          cases hl
          refine waiting_unanswered (fun y hy r e => ?_) (by simpa using hw)
          subst e
          obtain ⟨w, -, hw⟩ := mapM_ok_mem _ _ _ hr _ hy
          exact hd w.path ▸ Script.read_waits hw
        · repeat first
            | exact waits_scripted _ _ _ _ _ _ _ _ _ _ | exact waits_error _ | split

theorem waits_scriptStep (ds cs a D moved ts x) : AsksOpen rs (scriptStep sha ds rs cs a D moved ts x) := by
  unfold scriptStep; dsimp only
  generalize hk : (fun path => (⟨ds, rs, ts, cs, D.env, x.node.name, path, jobPlaces x.node path, x.node.creations, authored x.node, x.node.ordering⟩ : Desk)) = desk
  have hd : ∀ p, (desk p).responses = rs := fun _ => hk ▸ rfl
  refine waits_bind fun _ _ => waits_bind fun _ _ => waits_bind fun _ _ => ?_
  split
  · exact waits_updateStep hd _ _ _ _ _ _
  · split
    · exact waits_operationStep hd _ _ _ _ _ _ _
    · split
      · exact waits_viewStep hd _ _ _ _ _
      · refine waits_bind fun b hb => ?_
        split
        · exact waits_read hd hb
        · exact waits_bind fun _ _ => waits_scripted _ _ _ _ _ _ _ _ _ _

theorem waits_queryStep (ds f D moved ts x) : AsksOpen rs (queryStep sha ds rs f D moved ts x) := by
  unfold queryStep
  split
  · exact waits_error _
  split
  · exact waits_error _
  · split
    · exact waits_error _
    · rename_i h
      exact fun _ hl => by cases hl; exact one_unanswered h
    · split
      · exact waits_error _
      · dsimp only
        split
        · exact waits_error _
        · split
          · exact waits_error _
          · exact fun _ h => by cases h

theorem nodeStep_needed {ds f g} {p p' : Progress} {x : Mentioned} (h : nodeStep sha ds rs f g p x = .ok p') (hp : ∀ r ∈ p.needed, ∀ a ∈ rs, a.id ≠ r.id) :
    ∀ r ∈ p'.needed, ∀ a ∈ rs, a.id ≠ r.id := by
  unfold nodeStep at h; dsimp only at h
  split at h
  · cases h; exact hp
  · obtain ⟨l, hl, rfl⟩ := map_ok h
    cases l with
    | done => exact hp
    | wait q =>
      have : Unanswered rs q := by
        split at hl
        · exact waits_queryStep _ _ _ _ _ _ _ hl
        · exact waits_scriptStep _ _ _ _ _ _ _ _ (namingLate_ok.1 hl)
      exact fun r hr => (List.mem_append.1 hr).elim (hp r) (this.2 r)

theorem nodeSteps_needed {ds f g} : ∀ {l : List Mentioned} {p p' : Progress}, l.foldlM (nodeStep sha ds rs f g) p = .ok p' → (∀ r ∈ p.needed, ∀ a ∈ rs, a.id ≠ r.id) →
    ∀ r ∈ p'.needed, ∀ a ∈ rs, a.id ≠ r.id
  | [], _, _, h, hp => by cases h; exact hp
  | _ :: _, _, _, h, hp => by
    rw [List.foldlM_cons] at h
    obtain ⟨_, h1, h⟩ := bind_ok h
    exact nodeSteps_needed h (nodeStep_needed h1 hp)

end

end Flowtract.Translate
