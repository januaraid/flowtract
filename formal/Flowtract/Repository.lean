import Flowtract.Verdict

/-!
# Flowtract.Repository — persistent requirement sets (REQ-43, REQ-44; RV-04)

Per final table the requirement repository holds the active obligations (id and
statement digest). A transition `old → new` of one table at one base version is valid
only if

* ids are unique in `old`, `new` and the change log (one record per id);
* every change record **applies to this transition** (same table, same base version)
  and its kind matches the actual effect exactly:
  - `add`: id absent from `old`, present in `new` with the recorded digest;
  - `modify`: id present in `old` with the recorded old digest and in `new` with a
    *different* recorded new digest;
  - `retire`: id present in `old` with the recorded old digest and absent from `new`;
* every difference between `old` and `new` is covered by a record.

Consequences (proved): removal needs a `retire` record (`removal_requires_retire`); a
`modify` record can never delete; records of another table / base version or records
without effect are rejected.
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
  table : String
  /-- Version (digest) of the requirement set this change was approved against. -/
  baseVersion : Digest
  kind : ChangeKind
  id : String
  oldDigest : Option Digest
  newDigest : Option Digest
  approver : String
  deriving DecidableEq, Repr

structure Transition where
  table : String
  baseVersion : Digest
  old : List Entry
  new : List Entry
  log : List Change
  deriving DecidableEq, Repr

def Effect (t : Transition) (c : Change) : Prop :=
  match c.kind, c.oldDigest, c.newDigest with
  | .add, none, some d => (∀ e ∈ t.old, e.id ≠ c.id) ∧ ⟨c.id, d⟩ ∈ t.new
  | .modify, some d₀, some d₁ => d₀ ≠ d₁ ∧ ⟨c.id, d₀⟩ ∈ t.old ∧ ⟨c.id, d₁⟩ ∈ t.new
  | .retire, some d₀, none => ⟨c.id, d₀⟩ ∈ t.old ∧ ∀ e ∈ t.new, e.id ≠ c.id
  | _, _, _ => False

def Applies (t : Transition) (c : Change) : Prop :=
  c.table = t.table ∧ c.baseVersion = t.baseVersion ∧ Effect t c

structure TransitionValid (t : Transition) : Prop where
  oldIds : (t.old.map (·.id)).Nodup
  newIds : (t.new.map (·.id)).Nodup
  logIds : (t.log.map (·.id)).Nodup
  applies : ∀ c ∈ t.log, Applies t c
  coverOld : ∀ e ∈ t.old, e ∈ t.new ∨ ∃ c ∈ t.log, c.id = e.id
  coverNew : ∀ e ∈ t.new, e ∈ t.old ∨ ∃ c ∈ t.log, c.id = e.id

def effectOk (t : Transition) (c : Change) : Bool :=
  match c.kind, c.oldDigest, c.newDigest with
  | .add, none, some d => t.old.all (·.id != c.id) && t.new.contains ⟨c.id, d⟩
  | .modify, some d₀, some d₁ => d₀ != d₁ && t.old.contains ⟨c.id, d₀⟩ && t.new.contains ⟨c.id, d₁⟩
  | .retire, some d₀, none => t.old.contains ⟨c.id, d₀⟩ && t.new.all (·.id != c.id)
  | _, _, _ => false

def checkTransition (t : Transition) : Bool :=
  decide (t.old.map (·.id)).Nodup && decide (t.new.map (·.id)).Nodup &&
  decide (t.log.map (·.id)).Nodup &&
  t.log.all (fun c => c.table == t.table && c.baseVersion == t.baseVersion && effectOk t c) &&
  t.old.all (fun e => t.new.contains e || t.log.any (·.id == e.id)) &&
  t.new.all (fun e => t.old.contains e || t.log.any (·.id == e.id))

theorem effectOk_sound (t : Transition) (c : Change) (h : effectOk t c = true) : Effect t c := by
  unfold effectOk at h
  unfold Effect
  cases hk : c.kind <;> cases ho : c.oldDigest <;> cases hn : c.newDigest <;>
    simp_all [List.all_eq_true, bne_iff_ne]

theorem checkTransition_sound (t : Transition) (h : checkTransition t = true) :
    TransitionValid t := by
  simp only [checkTransition, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ho, hn⟩, hl⟩, happ⟩, hco⟩, hcn⟩ := h
  refine ⟨ho, hn, hl, fun c hc => ?_, hco, hcn⟩
  obtain ⟨⟨htab, hbase⟩, heff⟩ := happ c hc
  exact ⟨htab, hbase, effectOk_sound t c heff⟩

/-- RV-04: removing an obligation requires a `retire` record for it; in particular a
`modify` (or `add`) record can never be used to delete. -/
theorem removal_requires_retire (t : Transition) (hv : TransitionValid t) (e : Entry)
    (he : e ∈ t.old) (hgone : ∀ e' ∈ t.new, e'.id ≠ e.id) :
    ∃ c ∈ t.log, c.id = e.id ∧ c.kind = .retire := by
  rcases hv.coverOld e he with hin | ⟨c, hc, hid⟩
  · exact absurd rfl (hgone e hin)
  · refine ⟨c, hc, hid, ?_⟩
    obtain ⟨_, _, heff⟩ := hv.applies c hc
    unfold Effect at heff
    cases hk : c.kind with
    | retire => rfl
    | add =>
      cases ho : c.oldDigest <;> cases hn : c.newDigest <;> simp only [hk, ho, hn] at heff
      exact absurd hid.symm (heff.1 e he)
    | modify =>
      cases ho : c.oldDigest <;> cases hn : c.newDigest <;> simp only [hk, ho, hn] at heff
      exact absurd hid (hgone _ heff.2.2)

/-- RV-04: a record for another table or another base version is rejected. -/
theorem foreign_record_rejected (t : Transition) (c : Change) (hc : c ∈ t.log)
    (hf : c.table ≠ t.table ∨ c.baseVersion ≠ t.baseVersion) : ¬ TransitionValid t := by
  intro hv
  obtain ⟨htab, hbase, _⟩ := hv.applies c hc
  rcases hf with h | h
  · exact h htab
  · exact h hbase

/-- RV-04: a record without the effect of its kind is rejected (no reuse of records
that do not describe this transition). -/
theorem ineffective_record_rejected (t : Transition) (c : Change) (hc : c ∈ t.log)
    (hn : ¬ Effect t c) : ¬ TransitionValid t :=
  fun hv => hn (hv.applies c hc).2.2

/-! ### Examples -/

def p1 : Entry := ⟨"P1", "d1"⟩
def p2 : Entry := ⟨"P2", "d2"⟩

def chg (k : ChangeKind) (id : String) (o n : Option Digest) : Change :=
  { table := "mart.sales", baseVersion := "v1", kind := k, id, oldDigest := o, newDigest := n,
    approver := "owner" }

def tr (old new : List Entry) (log : List Change) : Transition :=
  { table := "mart.sales", baseVersion := "v1", old, new, log }

/-- Silent deletion rejected. -/
example : checkTransition (tr [p1, p2] [p1] []) = false := by decide
/-- Deletion via a `modify` record rejected. -/
example : checkTransition (tr [p1, p2] [p1] [chg .modify "P2" (some "d2") (some "d2'")])
    = false := by decide
/-- Proper retirement accepted. -/
example : checkTransition (tr [p1, p2] [p1] [chg .retire "P2" (some "d2") none]) = true := by
  decide
/-- Proper modification accepted. -/
example : checkTransition (tr [p1] [⟨"P1", "d1'"⟩] [chg .modify "P1" (some "d1") (some "d1'")])
    = true := by decide
/-- Record without effect (unused `add`) rejected. -/
example : checkTransition (tr [p1] [p1] [chg .add "P3" none (some "d3")]) = false := by decide
/-- Record approved against another base version rejected. -/
example : checkTransition (tr [p1, p2] [p1]
    [{ chg .retire "P2" (some "d2") none with baseVersion := "v0" }]) = false := by decide
/-- Record of another table rejected. -/
example : checkTransition (tr [p1, p2] [p1]
    [{ chg .retire "P2" (some "d2") none with table := "mart.other" }]) = false := by decide

end Flowtract.Repository
