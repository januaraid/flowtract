/-!
# A view as a value

A view is a tree without behaviour of its own: texts, facts (what the page says about the verified object), boxes and
controls. Only a control carries bindings from events to messages, and it cannot be written without a label. What is not
in the tree is not on the page: there is no attribute that hides. Nothing here knows what the program is about.
-/

namespace UiStudy

/-- Keys the shell forwards. -/
inductive Key where
  | left | right
  deriving DecidableEq, Repr

/-- What a user can do at a control. The payload of a drag is the horizontal position of the pointer in the page. -/
inductive Ev where
  | click
  | key (k : Key)
  | drag (x : Nat)
  deriving DecidableEq, Repr

/-- A binding of an event to a message. -/
inductive On (μ : Type) where
  | click (m : μ)
  | key (k : Key) (m : μ)
  | drag (f : Nat → μ)

/-- What a control answers to an event. -/
def respond {μ : Type} : List (On μ) → Ev → Option μ
  | [], _ => none
  | .click m :: _, .click => some m
  | .key k m :: os, .key k' => if k = k' then some m else respond os (.key k')
  | .drag f :: _, .drag x => some (f x)
  | _ :: os, e => respond os e

inductive Control where
  | button
  | link
  /-- A movable separator with its value and its bounds. -/
  | separator (now min max : Nat)
  deriving DecidableEq, Repr

variable (β φ μ : Type)

/-- A view: `β` the kinds of boxes, `φ` the facts, `μ` the messages. -/
inductive Html where
  | text (s : String)
  | fact (f : φ)
  /-- A box; its width in pixels when the state decides it. -/
  | box (b : β) (width : Option Nat) (kids : List Html)
  | control (c : Control) (label : String) (on : List (On μ)) (kids : List Html)

variable {β φ μ}

namespace Html

def kids : Html β φ μ → List (Html β φ μ)
  | .box _ _ ks | .control _ _ _ ks => ks
  | _ => []

/-- The element at a path of positions. -/
def at? (h : Html β φ μ) : List Nat → Option (Html β φ μ)
  | [] => some h
  | i :: p => (h.kids[i]?).bind (at? · p)

/-- **The message of an event at a path**: that of the control that stands there in the view; none elsewhere. -/
def fire (h : Html β φ μ) (p : List Nat) (e : Ev) : Option μ :=
  match h.at? p with
  | some (.control _ _ on _) => respond on e
  | _ => none

mutual
/-- Every control of the view, in order. -/
def controls : Html β φ μ → List (Control × String × List (On μ))
  | .text _ | .fact _ => []
  | .box _ _ ks => controlsL ks
  | .control c l on ks => (c, l, on) :: controlsL ks
def controlsL : List (Html β φ μ) → List (Control × String × List (On μ))
  | [] => []
  | k :: ks => k.controls ++ controlsL ks
end

mutual
/-- Every fact the view states, in order. -/
def facts : Html β φ μ → List φ
  | .text _ => []
  | .fact f => [f]
  | .box _ _ ks | .control _ _ _ ks => factsL ks
def factsL : List (Html β φ μ) → List φ
  | [] => []
  | k :: ks => k.facts ++ factsL ks
end

mutual
/-- Every plain text of the view, in order. -/
def texts : Html β φ μ → List String
  | .text s => [s]
  | .fact _ => []
  | .box _ _ ks | .control _ _ _ ks => textsL ks
def textsL : List (Html β φ μ) → List String
  | [] => []
  | k :: ks => k.texts ++ textsL ks
end

/-- **An operation is offered**: some control with this label stands in the view, and the event at its place gives the
message. The place is part of the claim: this is about what the user can reach, not about what the program would do if a
message arrived. -/
def Offers (h : Html β φ μ) (label : String) (e : Ev) (m : μ) : Prop :=
  ∃ p c on ks, h.at? p = some (.control c label on ks) ∧ h.fire p e = some m

section
variable (a b : List (Html β φ μ)) (h : Html β φ μ)

@[simp] theorem factsL_nil : factsL ([] : List (Html β φ μ)) = [] := by simp [factsL]
@[simp] theorem factsL_cons : factsL (h :: a) = h.facts ++ factsL a := by simp [factsL]
@[simp] theorem factsL_append : factsL (a ++ b) = factsL a ++ factsL b := by
  induction a <;> simp_all [List.append_assoc]
@[simp] theorem textsL_nil : textsL ([] : List (Html β φ μ)) = [] := by simp [textsL]
@[simp] theorem textsL_cons : textsL (h :: a) = h.texts ++ textsL a := by simp [textsL]
@[simp] theorem textsL_append : textsL (a ++ b) = textsL a ++ textsL b := by
  induction a <;> simp_all [List.append_assoc]
@[simp] theorem controlsL_nil : controlsL ([] : List (Html β φ μ)) = [] := by simp [controlsL]
@[simp] theorem controlsL_cons : controlsL (h :: a) = h.controls ++ controlsL a := by simp [controlsL]
@[simp] theorem controlsL_append : controlsL (a ++ b) = controlsL a ++ controlsL b := by
  induction a <;> simp_all [List.append_assoc]
end

section
variable (s : String) (f : φ) (b : β) (w : Option Nat) (c : Control) (l : String) (on : List (On μ))
  (ks : List (Html β φ μ))

@[simp] theorem facts_text : (text s : Html β φ μ).facts = [] := by simp [facts]
@[simp] theorem facts_fact : (fact f : Html β φ μ).facts = [f] := by simp [facts]
@[simp] theorem facts_box : (box b w ks).facts = factsL ks := by simp [facts]
@[simp] theorem facts_control : (control c l on ks).facts = factsL ks := by simp [facts]
@[simp] theorem texts_text : (text s : Html β φ μ).texts = [s] := by simp [texts]
@[simp] theorem texts_fact : (fact f : Html β φ μ).texts = [] := by simp [texts]
@[simp] theorem texts_box : (box b w ks).texts = textsL ks := by simp [texts]
@[simp] theorem texts_control : (control c l on ks).texts = textsL ks := by simp [texts]
@[simp] theorem controls_text : (text s : Html β φ μ).controls = [] := by simp [controls]
@[simp] theorem controls_fact : (fact f : Html β φ μ).controls = [] := by simp [controls]
@[simp] theorem controls_box : (box b w ks).controls = controlsL ks := by simp [controls]
@[simp] theorem controls_control : (control c l on ks).controls = (c, l, on) :: controlsL ks := by simp [controls]
end

theorem mem_factsL {f : φ} : ∀ {ks : List (Html β φ μ)}, f ∈ factsL ks ↔ ∃ k ∈ ks, f ∈ k.facts
  | [] => by simp
  | k :: ks => by simp [mem_factsL (ks := ks)]

theorem mem_textsL {s : String} : ∀ {ks : List (Html β φ μ)}, s ∈ textsL ks ↔ ∃ k ∈ ks, s ∈ k.texts
  | [] => by simp
  | k :: ks => by simp [mem_textsL (ks := ks)]

theorem mem_controlsL {x : Control × String × List (On μ)} :
    ∀ {ks : List (Html β φ μ)}, x ∈ controlsL ks ↔ ∃ k ∈ ks, x ∈ k.controls
  | [] => by simp
  | k :: ks => by simp [mem_controlsL (ks := ks)]

mutual
private theorem at_of_mem {x : Control × String × List (On μ)} :
    ∀ (h : Html β φ μ), x ∈ h.controls → ∃ p ks, h.at? p = some (.control x.1 x.2.1 x.2.2 ks)
  | .text _, h => by simp at h
  | .fact _, h => by simp at h
  | .box b w ks, h => by
    obtain ⟨i, p, k, ks', hi, hp⟩ := at_of_memL ks (by simpa using h)
    exact ⟨i :: p, ks', by simp [at?, kids, hi, hp]⟩
  | .control c l on ks, h => by
    simp only [controls_control, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨[], ks, rfl⟩
    · obtain ⟨i, p, k, ks', hi, hp⟩ := at_of_memL ks h
      exact ⟨i :: p, ks', by simp [at?, kids, hi, hp]⟩
private theorem at_of_memL {x : Control × String × List (On μ)} :
    ∀ (ks : List (Html β φ μ)), x ∈ controlsL ks →
      ∃ (i : Nat) (p : List Nat) (k : Html β φ μ) (ks' : List (Html β φ μ)),
        ks[i]? = some k ∧ k.at? p = some (.control x.1 x.2.1 x.2.2 ks')
  | [], h => by simp at h
  | k :: ks, h => by
    simp only [controlsL_cons, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨p, ks', hp⟩ := at_of_mem k h
      exact ⟨0, p, k, ks', rfl, hp⟩
    · obtain ⟨i, p, k', ks', hi, hp⟩ := at_of_memL ks h
      exact ⟨i + 1, p, k', ks', by simpa using hi, hp⟩
end

/-- **A control of the view that answers an event is offered**: there is a place at which the event reaches it. So the
availability of an operation is shown by naming its control among the controls of the view. -/
theorem offers_of_mem {h : Html β φ μ} {c : Control} {l : String} {on : List (On μ)} {e : Ev} {m : μ}
    (hm : (c, l, on) ∈ h.controls) (hr : respond on e = some m) : h.Offers l e m := by
  obtain ⟨p, ks, hp⟩ := at_of_mem h hm
  exact ⟨p, c, on, ks, hp, by unfold fire; simp only [hp, hr]⟩

end Html
end UiStudy
