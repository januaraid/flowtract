import Flowtract.Identity

/-!
# Flowtract.Repository — persistent requirement sets (REQ-43, REQ-44; RV-04, RV-10)

The requirement repository holds, per final table and requirement revision, the active
obligations (`PropSpec`: key, statement, proposition-specific assumptions) and the
table-wide assumptions (`ReqVersion`). Entries are identified by their obligation key
`(id, kind)`.

A transition `old → new` of one table from one base version is valid only if

* keys are unique in `old`, `new` and the change log (one record per key);
* every change record **applies to this transition** (same table, same base version)
  and its kind matches the actual effect exactly:
  - `add`: key absent from `old`, the recorded entry is in `new`;
  - `modify`: the recorded old entry is in `old`, the recorded *different* new entry with
    the same key is in `new`;
  - `retire`: the recorded old entry is in `old`, the key is absent from `new`;
* every difference between `old` and `new` is covered by a record.

`deltaEntries` derives the added and modified obligations from the change log; the gate
uses it in delta mode (RV-10).
-/

namespace Flowtract.Repository

open Flowtract

/-- Content of the requirement repository for one table at one revision. -/
structure ReqVersion where
  entries : List PropSpec
  commonAssumptions : AssumptionSet
  deriving DecidableEq, Repr

inductive ChangeKind where
  | add
  | modify
  | retire
  deriving DecidableEq, Repr

structure Change where
  table : String
  /-- Requirement revision this change was approved against. -/
  baseVersion : Digest
  kind : ChangeKind
  key : String × ObligationKind
  old : Option PropSpec
  new : Option PropSpec
  approver : String
  deriving DecidableEq, Repr

structure Transition where
  table : String
  baseVersion : Digest
  old : List PropSpec
  new : List PropSpec
  log : List Change
  deriving DecidableEq, Repr

def Effect (t : Transition) (c : Change) : Prop :=
  match c.kind, c.old, c.new with
  | .add, none, some e => e.key = c.key ∧ (∀ x ∈ t.old, x.key ≠ c.key) ∧ e ∈ t.new
  | .modify, some e₀, some e₁ =>
    e₀.key = c.key ∧ e₁.key = c.key ∧ e₀ ≠ e₁ ∧ e₀ ∈ t.old ∧ e₁ ∈ t.new
  | .retire, some e₀, none => e₀.key = c.key ∧ e₀ ∈ t.old ∧ ∀ x ∈ t.new, x.key ≠ c.key
  | _, _, _ => False

def Applies (t : Transition) (c : Change) : Prop :=
  c.table = t.table ∧ c.baseVersion = t.baseVersion ∧ Effect t c

structure TransitionValid (t : Transition) : Prop where
  oldKeys : (t.old.map PropSpec.key).Nodup
  newKeys : (t.new.map PropSpec.key).Nodup
  logKeys : (t.log.map Change.key).Nodup
  applies : ∀ c ∈ t.log, Applies t c
  coverOld : ∀ e ∈ t.old, e ∈ t.new ∨ ∃ c ∈ t.log, c.key = e.key
  coverNew : ∀ e ∈ t.new, e ∈ t.old ∨ ∃ c ∈ t.log, c.key = e.key

def effectOk (t : Transition) (c : Change) : Bool :=
  match c.kind, c.old, c.new with
  | .add, none, some e => e.key == c.key && t.old.all (·.key != c.key) && t.new.contains e
  | .modify, some e₀, some e₁ =>
    e₀.key == c.key && e₁.key == c.key && e₀ != e₁ && t.old.contains e₀ && t.new.contains e₁
  | .retire, some e₀, none => e₀.key == c.key && t.old.contains e₀ && t.new.all (·.key != c.key)
  | _, _, _ => false

def checkTransition (t : Transition) : Bool :=
  decide (t.old.map PropSpec.key).Nodup && decide (t.new.map PropSpec.key).Nodup &&
  decide (t.log.map Change.key).Nodup &&
  t.log.all (fun c => c.table == t.table && c.baseVersion == t.baseVersion && effectOk t c) &&
  t.old.all (fun e => t.new.contains e || t.log.any (·.key == e.key)) &&
  t.new.all (fun e => t.old.contains e || t.log.any (·.key == e.key))

theorem effectOk_iff (t : Transition) (c : Change) : effectOk t c = true ↔ Effect t c := by
  unfold effectOk Effect
  cases c.kind <;> cases c.old <;> cases c.new <;>
    simp [List.all_eq_true, bne_iff_ne, and_assoc]

theorem checkTransition_iff (t : Transition) : checkTransition t = true ↔ TransitionValid t := by
  constructor
  · intro h
    simp only [checkTransition, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      beq_iff_eq, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at h
    obtain ⟨⟨⟨⟨⟨ho, hn⟩, hl⟩, happ⟩, hco⟩, hcn⟩ := h
    refine ⟨ho, hn, hl, fun c hc => ?_, hco, hcn⟩
    obtain ⟨⟨htab, hbase⟩, heff⟩ := happ c hc
    exact ⟨htab, hbase, (effectOk_iff t c).1 heff⟩
  · intro hv
    simp only [checkTransition, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      beq_iff_eq, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true]
    refine ⟨⟨⟨⟨⟨hv.oldKeys, hv.newKeys⟩, hv.logKeys⟩, fun c hc => ?_⟩, hv.coverOld⟩, hv.coverNew⟩
    obtain ⟨htab, hbase, heff⟩ := hv.applies c hc
    exact ⟨⟨htab, hbase⟩, (effectOk_iff t c).2 heff⟩

theorem checkTransition_sound (t : Transition) (h : checkTransition t = true) :
    TransitionValid t := (checkTransition_iff t).1 h

/-- Members of a list with injective-on-list key are determined by the key. -/
theorem eq_of_key_nodup {α β : Type} (f : α → β) :
    ∀ (l : List α), (l.map f).Nodup → ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | [], _, a, ha, _, _, _ => absurd ha List.not_mem_nil
  | x :: xs, hnd, a, ha, b, hb, hf => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    obtain ⟨hx, hnd'⟩ := hnd
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · rfl
      · exact absurd ⟨b, hb', hf.symm⟩ hx
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact absurd ⟨a, ha', hf⟩ hx
      · exact eq_of_key_nodup f xs hnd' a ha' b hb' hf

/-- RV-04: removing an obligation requires a `retire` record for it. -/
theorem removal_requires_retire (t : Transition) (hv : TransitionValid t) (e : PropSpec)
    (he : e ∈ t.old) (hgone : ∀ e' ∈ t.new, e'.key ≠ e.key) :
    ∃ c ∈ t.log, c.key = e.key ∧ c.kind = .retire := by
  rcases hv.coverOld e he with hin | ⟨c, hc, hid⟩
  · exact absurd rfl (hgone e hin)
  · refine ⟨c, hc, hid, ?_⟩
    obtain ⟨_, _, heff⟩ := hv.applies c hc
    unfold Effect at heff
    cases hk : c.kind with
    | retire => rfl
    | add =>
      cases ho : c.old <;> cases hn : c.new <;> simp only [hk, ho, hn] at heff
      exact absurd hid.symm (heff.2.1 e he)
    | modify =>
      cases ho : c.old <;> cases hn : c.new <;> simp only [hk, ho, hn] at heff
      exact absurd (heff.2.1.trans hid) (hgone _ heff.2.2.2.2)

theorem foreign_record_rejected (t : Transition) (c : Change) (hc : c ∈ t.log)
    (hf : c.table ≠ t.table ∨ c.baseVersion ≠ t.baseVersion) : ¬ TransitionValid t := by
  intro hv
  obtain ⟨htab, hbase, _⟩ := hv.applies c hc
  rcases hf with h | h
  · exact h htab
  · exact h hbase

theorem ineffective_record_rejected (t : Transition) (c : Change) (hc : c ∈ t.log)
    (hn : ¬ Effect t c) : ¬ TransitionValid t :=
  fun hv => hn (hv.applies c hc).2.2

/-! ### Derived delta set (RV-10) -/

/-- Added and modified obligations, derived from the change log. -/
def deltaEntries (log : List Change) : List PropSpec :=
  log.filterMap fun c => if c.kind = .retire then none else c.new

/-- RV-10: every obligation that is new or changed in `new` is in the derived delta set. -/
theorem changed_in_delta (t : Transition) (hv : TransitionValid t) (e : PropSpec)
    (he : e ∈ t.new) (hnot : e ∉ t.old) : e ∈ deltaEntries t.log := by
  rcases hv.coverNew e he with hin | ⟨c, hc, hkey⟩
  · exact absurd hin hnot
  · obtain ⟨_, _, heff⟩ := hv.applies c hc
    unfold Effect at heff
    unfold deltaEntries
    rw [List.mem_filterMap]
    refine ⟨c, hc, ?_⟩
    cases hk : c.kind <;> cases ho : c.old <;> cases hn : c.new <;>
      simp only [hk, ho, hn] at heff <;> simp only [reduceCtorEq, ↓reduceIte]
    · -- add
      rename_i e'
      have : e' = e := eq_of_key_nodup PropSpec.key t.new hv.newKeys e' heff.2.2 e he
        (heff.1.trans hkey)
      rw [this]
    · -- modify
      rename_i _ e'
      have : e' = e := eq_of_key_nodup PropSpec.key t.new hv.newKeys e' heff.2.2.2.2 e he
        (heff.2.1.trans hkey)
      rw [this]
    · -- retire
      exact absurd hkey (heff.2.2 e he).symm

/-- Derived delta entries are active in the new version (no phantom obligations). -/
theorem delta_in_new (t : Transition) (hv : TransitionValid t) (e : PropSpec)
    (he : e ∈ deltaEntries t.log) : e ∈ t.new := by
  unfold deltaEntries at he
  rw [List.mem_filterMap] at he
  obtain ⟨c, hc, hce⟩ := he
  obtain ⟨_, _, heff⟩ := hv.applies c hc
  unfold Effect at heff
  cases hk : c.kind <;> cases ho : c.old <;> cases hn : c.new <;>
    simp only [hk, ho, hn, reduceCtorEq, ↓reduceIte, Option.some.injEq] at heff hce <;>
    first | exact (hce ▸ heff.2.2) | exact (hce ▸ heff.2.2.2.2) | cases hce

/-! ### Examples -/

def e1 : PropSpec := { id := "P1", kind := .post, statement := "d1", localAssumptions := [] }
def e1' : PropSpec := { e1 with statement := "d1'" }
def e2 : PropSpec := { id := "P2", kind := .post, statement := "d2", localAssumptions := [] }
def e3 : PropSpec := { id := "P3", kind := .post, statement := "d3", localAssumptions := [] }

def chg (k : ChangeKind) (e : PropSpec) (o n : Option PropSpec) : Change :=
  { table := "mart.sales", baseVersion := "v1", kind := k, key := e.key, old := o, new := n,
    approver := "owner" }

def tr (old new : List PropSpec) (log : List Change) : Transition :=
  { table := "mart.sales", baseVersion := "v1", old, new, log }

/-- Silent deletion rejected. -/
example : checkTransition (tr [e1, e2] [e1] []) = false := by decide
/-- Deletion via a `modify` record rejected. -/
example : checkTransition (tr [e1, e2] [e1] [chg .modify e2 (some e2) (some e1')]) = false := by
  decide
/-- Proper retirement accepted. -/
example : checkTransition (tr [e1, e2] [e1] [chg .retire e2 (some e2) none]) = true := by decide
/-- Proper modification accepted, and it is in the derived delta set. -/
example : checkTransition (tr [e1] [e1'] [chg .modify e1 (some e1) (some e1')]) = true ∧
    deltaEntries [chg .modify e1 (some e1) (some e1')] = [e1'] := by decide
/-- Record without effect (unused `add`) rejected. -/
example : checkTransition (tr [e1] [e1] [chg .add e3 none (some e3)]) = false := by decide
/-- Record approved against another base version / for another table rejected. -/
example : checkTransition (tr [e1, e2] [e1] [{ chg .retire e2 (some e2) none with baseVersion := "v0" }]) = false := by
  decide
example : checkTransition (tr [e1, e2] [e1] [{ chg .retire e2 (some e2) none with table := "mart.other" }]) = false := by
  decide

end Flowtract.Repository
