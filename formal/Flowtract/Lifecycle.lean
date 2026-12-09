import Flowtract.Verdict

/-!
# Flowtract.Lifecycle — approval / evidence state machine (REQ-04, REQ-29, P03, D07)

State of one requirement artifact: current content digest, the digest the human owner
approved, and the latest evidence record. Only a *human* approval event sets the
approved digest; AI or tool events never do (P03, R1). `Accepted` requires approval and
PROVED evidence for the *current* content, so any edit invalidates acceptance.
-/

namespace Flowtract.Lifecycle

open Flowtract

inductive Principal where
  | human (id : String)
  | ai (id : String)
  | tool (id : String)
  deriving DecidableEq, Repr

structure LState where
  content : Digest
  approved : Option Digest
  evidence : Option (Digest × Verdict)
  deriving DecidableEq, Repr

inductive Event where
  | edit (by_ : Principal) (newContent : Digest)
  | approve (by_ : Principal)
  | record (forContent : Digest) (v : Verdict)
  deriving DecidableEq, Repr

def step (s : LState) : Event → LState
  | .edit _ d => { s with content := d }
  | .approve (.human _) => { s with approved := some s.content }
  | .approve _ => s
  | .record d v => { s with evidence := some (d, v) }

def run (s : LState) (es : List Event) : LState := es.foldl step s

def Accepted (s : LState) : Prop :=
  s.approved = some s.content ∧ s.evidence = some (s.content, .proved)

instance (s : LState) : Decidable (Accepted s) := by unfold Accepted; infer_instance

def IsHumanApproval : Event → Prop
  | .approve (.human _) => True
  | _ => False

/-- Editing an accepted artifact to different content removes acceptance. -/
theorem edit_invalidates (s : LState) (p : Principal) (d : Digest) (hd : d ≠ s.content)
    (h : Accepted s) : ¬ Accepted (step s (.edit p d)) := by
  intro ⟨ha, _⟩
  simp only [step] at ha
  rw [h.1] at ha
  exact hd (Option.some.inj ha).symm

/-- Without human approval events, the approved digest never changes. -/
theorem approved_stable (s : LState) :
    ∀ es : List Event, (∀ e ∈ es, ¬ IsHumanApproval e) → (run s es).approved = s.approved
  | [], _ => rfl
  | e :: es, h => by
    have he := h e (List.mem_cons_self)
    have ih := approved_stable (step s e) es (fun e' hm => h e' (List.mem_cons_of_mem _ hm))
    simp only [run, List.foldl_cons] at ih ⊢
    rw [ih]
    cases e with
    | edit _ _ => rfl
    | record _ _ => rfl
    | approve p =>
      cases p with
      | human _ => exact absurd trivial he
      | ai _ => rfl
      | tool _ => rfl

/-- AI or tools alone cannot make unapproved content accepted. -/
theorem no_acceptance_without_human (s : LState) (hs : s.approved = none) (es : List Event)
    (h : ∀ e ∈ es, ¬ IsHumanApproval e) : ¬ Accepted (run s es) := by
  intro ⟨ha, _⟩
  rw [approved_stable s es h, hs] at ha
  cases ha

/-- Non-vacuity: the intended path reaches acceptance. -/
example : Accepted (run ⟨"v1", none, none⟩
    [.approve (.human "owner"), .record "v1" .proved]) := by decide

/-- Evidence recorded for an older content version does not count. -/
example : ¬ Accepted (run ⟨"v1", none, none⟩
    [.approve (.human "owner"), .record "v1" .proved, .edit (.ai "llm") "v2",
     .approve (.human "owner")]) := by decide

end Flowtract.Lifecycle
