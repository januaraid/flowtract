import Flowtract.Verdict

/-!
# Flowtract.Repository — persistent requirement sets (REQ-43, REQ-44, v0.4 要件蓄積型)

Per final table the requirement repository holds the set of active propositions (id and
statement digest). A transition from the old to the new active set is acceptable only
if every addition, modification and retirement is covered by an explicit approved
change record. Silent deletion or silent modification is rejected.
-/

namespace Flowtract.Repository

open Flowtract

structure Entry where
  id : String
  digest : Digest
  deriving DecidableEq, Repr

inductive ChangeKind where
  | add
  | modify
  | retire
  deriving DecidableEq, Repr

structure Change where
  kind : ChangeKind
  id : String
  newDigest : Option Digest
  approver : String
  deriving DecidableEq, Repr

def TransitionApproved (old new : List Entry) (log : List Change) : Prop :=
  (∀ e ∈ old, e ∈ new ∨
    ∃ c ∈ log, c.id = e.id ∧ (c.kind = .retire ∨ c.kind = .modify)) ∧
  (∀ e ∈ new, e ∈ old ∨
    ∃ c ∈ log, c.id = e.id ∧ c.newDigest = some e.digest ∧ (c.kind = .add ∨ c.kind = .modify)) ∧
  (∀ c ∈ log, c.kind = .retire → ∀ e ∈ new, e.id ≠ c.id)

def checkTransition (old new : List Entry) (log : List Change) : Bool :=
  old.all (fun e => new.contains e ||
    log.any fun c => c.id == e.id && (c.kind == .retire || c.kind == .modify)) &&
  new.all (fun e => old.contains e ||
    log.any fun c => c.id == e.id && c.newDigest == some e.digest &&
      (c.kind == .add || c.kind == .modify)) &&
  log.all (fun c => c.kind != .retire || new.all fun e => e.id != c.id)

theorem checkTransition_sound (old new : List Entry) (log : List Change)
    (h : checkTransition old new log = true) : TransitionApproved old new log := by
  simp only [checkTransition, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    List.contains_iff_mem, List.any_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, and_assoc] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun c hc hr e he => ?_⟩
  rcases h3 c hc with h | h
  · exact absurd hr h
  · exact h e he

/-- Silent deletion is never approved. -/
theorem silent_deletion_rejected (old new : List Entry) (log : List Change) (e : Entry)
    (he : e ∈ old) (hn : e ∉ new) (hlog : ∀ c ∈ log, c.id ≠ e.id) :
    ¬ TransitionApproved old new log := by
  intro ⟨h1, _, _⟩
  rcases h1 e he with h | ⟨c, hc, hid, _⟩
  · exact hn h
  · exact hlog c hc hid

def p1 : Entry := ⟨"P1", "d1"⟩
def p2 : Entry := ⟨"P2", "d2"⟩

example : checkTransition [p1, p2] [p1] [] = false := by decide
example : checkTransition [p1, p2] [p1] [⟨.retire, "P2", none, "owner"⟩] = true := by decide
example : checkTransition [p1] [⟨"P1", "d1'"⟩] [] = false := by decide
example : checkTransition [p1] [⟨"P1", "d1'"⟩] [⟨.modify, "P1", some "d1'", "owner"⟩] = true := by
  decide

end Flowtract.Repository
