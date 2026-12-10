import Flowtract.Inheritance
import Flowtract.TestOmission
import Flowtract.ReviewModel

/-!
# Flowtract.Report — the verification report
(REQ-16, REQ-27, REQ-31, REQ-33, REQ-41, REQ-44)

`mkReport` computes the verification report from the same inputs as the gates — the
trusted checkers, the release request and the tests proposed for omission — and from
nothing else. The report is plain data (`Report`): one structure for the command line
output and for the HTML viewer. It stores no conclusion of its own: the decision is read
off the conditions it lists (`Report.decision`), and that value **is** the value of the
gate (`mkReport_decision`).

What the report keeps apart:

* **Formal proof** — `obligations`: per required proposition a conclusion (`Conclusion`:
  proved, unsupported, no evidence, conflicting, not proved) and every attempt with its
  verdict (`Verdict`: proved, conditional, refuted, unknown, unsupported, invalid
  assumptions, error). `conclusion_proved_iff`, `conclusion_proved_sound`.
* **Checks on real data** — `assumptions`: per approved assumption whether a check on the
  release snapshot confirmed it, violated it, could not be verified, or is missing
  (`CheckStatus`). A violated data check is not a refuted proposition, and a proved
  proposition is not a confirmed assumption: the two are different fields with different
  meanings (`checkStatus_confirmed_sound`, `checkStatus_violated_sound`).
* **Gate conditions** — `conditions`, `releaseConditions`: every condition of the proof
  gate and of the release gate with its value (`gate_eq_conditions`,
  `releaseGate_eq_conditions`).
* **Support** — `closure`, `nodes`: whether the pipeline is inside the formalized
  fragment, and for each node why not (unresolved, order dependent, the calls without a
  usable entry, by resolved signature); `functions`, `signatures`: the support table of
  the registry per function and per signature, in which the maturity of the formal
  specification and of the product implementation are separate fields.
* **Delta / equivalence** — `preservation`, `inheritance`: the preservation obligation,
  and for every existing requirement outside the required set whether it is inherited,
  or why not.
* **Tests** — `tests`: for every test proposed for omission whether it may be omitted, or
  what prevents it; `Report.remainingTests` are the tests that must still run.
* **Approval** — `approval`: whether a human approved exactly the present subject, and
  what prevents acceptance of the formalization record. A proposition can be proved
  without being approved; the two are reported independently
  (`conclusion_ignores_approval`).
* **Aspects** — the conditions of the proof gate grouped by what they are about
  (`Aspect`): approval, consistency of requirement and implementation, provenance of the
  evidence, formal proof. Each is read on its own (`Report.aspect`); the proof gate passes
  exactly when all four hold (`mkReport_proofGate_aspects`).
* **Counterexamples and violations** — kept apart: `refutations` are counterexamples of the
  **formal model** (never shown as realizable in the real environment, never as minimal,
  with the target table but without a diagnosis of the faulty node);
  `Report.observedViolations` are assumptions a data check found **false on real data**.
* **Not guaranteed** — `notGuaranteed`: excluded clauses and postconditions without a
  covering success obligation.

Explanations by an AI or a person are not part of the report. `present` places them next
to it, bound to the exact report they explain; they cannot change it
(`present_report`).

What the report does not establish: that the requirement is the right one, or that its
formalization is faithful. A passing report is a report about the approved propositions.
-/

namespace Flowtract

open Flowtract.Sql Flowtract.Pipeline Flowtract.Authoring

/-! ## Gate conditions -/

inductive GateCondition where
  | wellFormed
  | target
  | nonempty
  | approval
  | record
  | bindings
  | version
  | support
  | requirements
  | types
  | obligations
  | preservation
  | conformance
  deriving DecidableEq, Repr

/-- Every condition of the proof gate, with its value. -/
def gateConditions (c : Checkers) (r : Request) : List (GateCondition × Bool) :=
  [(.wellFormed, decide r.spec.WellFormed), (.target, r.spec.target == r.target),
   (.nonempty, !r.spec.propositions.isEmpty || r.spec.mode != .full),
   (.approval, approvalOk c r), (.record, recordOk c r), (.bindings, bindingsOk r),
   (.version, versionOk c r.spec.target r.impl.version r.closureOrder),
   (.support, supportOk c r), (.requirements, requirementsOk c r), (.types, typesOk c r),
   (.obligations, obligationsOk c r), (.preservation, preservationOk c r),
   (.conformance, conformanceOk c r)]

/-- The proof gate passes exactly when every listed condition holds. -/
theorem gate_eq_conditions (c : Checkers) (r : Request) :
    gate c r = (gateConditions c r).all (·.2) := by
  simp [gate, gateConditions, Bool.and_assoc]

inductive ReleaseCondition where
  | proofGate
  | snapshot
  | assumptionsConfirmed
  | policy
  deriving DecidableEq, Repr

def assumptionsConfirmed (c : Checkers) (rr : ReleaseRequest) : Bool :=
  rr.proof.spec.allAssumptions.all fun a => confirmedBy rr.checks (checkRel c rr a) (checkPass c a)

def releaseConditions (c : Checkers) (rr : ReleaseRequest) : List (ReleaseCondition × Bool) :=
  [(.proofGate, gate c rr.proof), (.snapshot, snapshotOk c rr),
   (.assumptionsConfirmed, assumptionsConfirmed c rr), (.policy, policyOk c rr)]

theorem releaseGate_eq_conditions (c : Checkers) (rr : ReleaseRequest) :
    releaseGate c rr = (releaseConditions c rr).all (·.2) := by
  simp [releaseGate, releaseConditions, assumptionsConfirmed, Bool.and_assoc]

/-! ### Aspects of the proof gate

The conditions of the proof gate are about four different things. The report shows each
on its own; none is folded into another. -/

inductive Aspect where
  /-- A human approved exactly the present subject, and the formalization record is
  accepted and stored. -/
  | approval
  /-- Requirement and implementation fit together: well-formed specification for this
  target, checked closure with a supported configuration inside the formalized fragment,
  required set matching the requirement repository, statements typed against the target,
  catalog conformance where needed. -/
  | consistency
  /-- The evidence was produced by the present tool versions against the present
  requirement revision. -/
  | provenance
  /-- Every required proposition, and preservation where required, has an accepted proof
  without conflict. -/
  | proof
  deriving DecidableEq, Repr

def GateCondition.aspect : GateCondition → Aspect
  | .approval | .record => .approval
  | .bindings => .provenance
  | .obligations | .preservation => .proof
  | .wellFormed | .target | .nonempty | .version | .support | .requirements | .types
  | .conformance => .consistency

/-! ## Required propositions: formal proof -/

/-- One piece of evidence for a proposition, as reported. -/
structure AttemptRow where
  /-- UNSUPPORTED whenever the closure is outside the formalized fragment. -/
  verdict : Verdict
  /-- Recorded apart from the verdict: the kernel accepted the proof and the audit passed. -/
  kernelChecked : Bool
  /-- What the checkers observed (statement match, satisfiability of the approved and of
  the used assumptions, ...). -/
  observation : Observation
  /-- Provenance: tool versions and requirement revision the evidence was produced with. -/
  binding : EvidenceBinding
  /-- The provenance is that of the present run (tool versions and requirement revision).
  It does not enter the verdict. -/
  provenanceCurrent : Bool
  artifact : Artifact
  deriving DecidableEq, Repr

def attemptRow (c : Checkers) (r : Request) (p : PropSpec) (e : ProofEvidence) : AttemptRow :=
  let o := observeWith c (r.spec.approvedFor p) (genGoal r.spec r.impl.version p) e.goal
    e.artifact e.approvedSat e.usedSat
  ⟨requirementVerdict c r p e, kernelChecked o, o, e.binding,
    e.binding == genBinding r.spec r.impl, e.artifact⟩

/-- The evidence presented for a proposition. -/
def attemptsOf (r : Request) (p : PropSpec) : List ProofEvidence :=
  r.evidence.filter fun e => e.key == p.key

/-- What the report concludes about a required proposition. -/
inductive Conclusion where
  /-- A checked proof of the generated goal under approved, satisfiable assumptions, no
  validated counterexample and no contradiction of assumptions; the closure has formal
  semantics. -/
  | proved
  /-- The pipeline is outside the formalized fragment. Nothing is concluded, whatever
  evidence exists. -/
  | unsupported
  /-- No evidence was presented: not proved, and not attempted. -/
  | noEvidence
  /-- A checked proof exists together with a validated counterexample or a contradiction
  of assumptions. -/
  | conflicting
  /-- Evidence was presented, none of it is an accepted proof. The verdicts of the
  attempts say why (conditional, refuted, unknown, invalid assumptions, error). -/
  | notProved
  deriving DecidableEq, Repr

def conclusion (c : Checkers) (r : Request) (p : PropSpec) : Conclusion :=
  if closureStatus c r.impl.version ≠ .supported then .unsupported
  else if provedNoConflict r.evidence (fun e => e.key == p.key)
      (evidenceVerdict c r.spec r.impl.version p) then .proved
  else if (attemptsOf r p).isEmpty then .noEvidence
  else if r.evidence.any (fun e => e.key == p.key &&
      evidenceVerdict c r.spec r.impl.version p e == .proved) then .conflicting
  else .notProved

/-- **"Proved" is reported exactly when the gate's condition for the proposition holds**
and the closure is supported. -/
theorem conclusion_proved_iff (c : Checkers) (r : Request) (p : PropSpec) :
    conclusion c r p = .proved ↔
      closureStatus c r.impl.version = .supported ∧
      ProvedNoConflict r.evidence (fun e => e.key == p.key)
        (evidenceVerdict c r.spec r.impl.version p) := by
  rw [← provedNoConflict_iff]
  unfold conclusion
  by_cases hs : closureStatus c r.impl.version = .supported
  · simp only [hs, ne_eq, not_true_eq_false, ↓reduceIte, true_and]
    split
    · simp [*]
    · rename_i hp
      simp only [hp]
      split
      · simp
      · split <;> simp
  · simp [hs]

theorem conclusion_unsupported_iff (c : Checkers) (r : Request) (p : PropSpec) :
    conclusion c r p = .unsupported ↔ closureStatus c r.impl.version ≠ .supported := by
  unfold conclusion
  by_cases hs : closureStatus c r.impl.version = .supported
  · simp only [hs, ne_eq, not_true_eq_false, ↓reduceIte, iff_false]
    split
    · simp
    · split
      · simp
      · split <;> simp
  · simp [hs]

/-- "No evidence" is reported only if no evidence for the proposition was presented. -/
theorem conclusion_noEvidence (c : Checkers) (r : Request) (p : PropSpec)
    (h : conclusion c r p = .noEvidence) : ∀ e ∈ r.evidence, e.key ≠ p.key := by
  unfold conclusion at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i hemp
        intro e he hk
        have : e ∈ attemptsOf r p := List.mem_filter.2 ⟨he, by simpa using hk⟩
        rw [List.isEmpty_iff.1 hemp] at this
        cases this
      · split at h <;> cases h

/-- "Conflicting" is reported only if an accepted proof and a validated counterexample
or a contradiction of assumptions are both present. -/
theorem conclusion_conflicting (c : Checkers) (r : Request) (p : PropSpec)
    (h : conclusion c r p = .conflicting) :
    (∃ e ∈ r.evidence, e.key = p.key ∧ evidenceVerdict c r.spec r.impl.version p e = .proved) ∧
    ∃ e ∈ r.evidence, e.key = p.key ∧
      (evidenceVerdict c r.spec r.impl.version p e = .refuted ∨
        evidenceVerdict c r.spec r.impl.version p e = .invalidAssumptions) := by
  unfold conclusion at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hnot
      split at h
      · cases h
      · split at h
        · rename_i hany
          have hany' := hany
          simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hany'
          refine ⟨hany', ?_⟩
          have hall : (r.evidence.all fun x => !(x.key == p.key) ||
              (evidenceVerdict c r.spec r.impl.version p x != .refuted &&
                evidenceVerdict c r.spec r.impl.version p x != .invalidAssumptions)) = false := by
            cases hall : (r.evidence.all fun x => !(x.key == p.key) ||
              (evidenceVerdict c r.spec r.impl.version p x != .refuted &&
                evidenceVerdict c r.spec r.impl.version p x != .invalidAssumptions))
            · rfl
            · exact absurd (by simp only [provedNoConflict, hany, hall, Bool.and_self]) hnot
          obtain ⟨e, he, hbad⟩ := List.all_eq_false.1 hall
          refine ⟨e, he, ?_⟩
          cases hk : (e.key == p.key)
          · simp [hk] at hbad
          · refine ⟨by simpa using hk, ?_⟩
            cases hv : evidenceVerdict c r.spec r.impl.version p e <;> simp_all
        · cases h

/-- **Formal proof and approval are independent results.** The conclusion about a
proposition does not read the approval history of the requirement: an unapproved
proposition can be reported as proved, and approving it does not change what is proved.
Whether it is approved is reported by `Report.approval` and by the approval aspect. -/
theorem conclusion_ignores_approval (c : Checkers) (r : Request) (p : PropSpec)
    (initial : Digest) (history : List Lifecycle.Event) :
    conclusion c { r with initialContent := initial, history := history } p = conclusion c r p :=
  rfl

/-- **A reported "proved" is a proof**: with sound checkers, the generated goal for the
proposition holds under its approved assumptions, those assumptions are satisfiable, and
the closure has formal semantics. -/
theorem conclusion_proved_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (r : Request) (p : PropSpec) (h : conclusion c r p = .proved) :
    closureStatus c r.impl.version = .supported ∧
    (genGoal r.spec r.impl.version p (r.spec.approvedFor p)).denote σ.E ∧
    satDenote σ.E (r.spec.approvedFor p) := by
  obtain ⟨hs, ⟨e, _, _, hv⟩, _⟩ := (conclusion_proved_iff c r p).1 h
  exact ⟨hs, proved_semantics σ c hc hv⟩

structure ObligationRow where
  /-- Identifier and kind of guarantee (postcondition or success). -/
  key : String × ObligationKind
  statement : Digest
  /-- The assumptions approved for the proposition. -/
  assumptions : AssumptionSet
  conclusion : Conclusion
  attempts : List AttemptRow
  deriving DecidableEq, Repr

def obligationRow (c : Checkers) (r : Request) (p : PropSpec) : ObligationRow :=
  ⟨p.key, p.statement, r.spec.approvedFor p, conclusion c r p,
    (attemptsOf r p).map (attemptRow c r p)⟩

/-- Every piece of evidence presented for a proposition is reported with it, with the
verdict the gate uses. -/
theorem attempt_reported (c : Checkers) (r : Request) (p : PropSpec) (e : ProofEvidence)
    (he : e ∈ r.evidence) (hk : e.key = p.key) :
    ∃ a ∈ (obligationRow c r p).attempts, a.verdict = requirementVerdict c r p e ∧
      a.artifact = e.artifact ∧ a.binding = e.binding ∧
      (a.provenanceCurrent = true ↔ e.binding = genBinding r.spec r.impl) :=
  ⟨attemptRow c r p e, List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simpa using hk⟩, rfl⟩,
    rfl, rfl, rfl, by simp [attemptRow]⟩

/-- The gate's obligation condition holds exactly when every required proposition is
reported as proved, provided the closure is supported. -/
theorem obligations_all_proved (c : Checkers) (r : Request)
    (hs : closureStatus c r.impl.version = .supported) :
    obligationsOk c r = true ↔ ∀ p ∈ r.spec.propositions, conclusion c r p = .proved := by
  simp only [obligationsOk, List.all_eq_true, conclusion_proved_iff, hs, true_and,
    provedNoConflict_iff]

/-! ## Preservation (delta and equivalence) -/

/-- The preservation obligation, as reported: the parts of the gate's condition and the
verdicts of the evidence. -/
structure PreservationRow where
  baseline : VersionIdentity
  scope : Digest
  statement : Digest
  assumptions : AssumptionSet
  /-- The baseline is the version released against the baseline requirement revision. -/
  baselineRegistered : Bool
  /-- The baseline version is a checked closure with a supported configuration. -/
  baselineVersion : Bool
  /-- The preservation statement is defined for this target and scope. -/
  definition : Bool
  /-- Both versions are in the exact fragment (the proof transfers to real runs). -/
  exact : Bool
  /-- Accepted proof of preservation, without conflict. -/
  proved : Bool
  /-- Verdict of every piece of preservation evidence; UNSUPPORTED if a closure is
  outside the formalized fragment. -/
  verdicts : List Verdict
  deriving DecidableEq, Repr

inductive PreservationReport where
  /-- Full verification: nothing is inherited, no preservation obligation. -/
  | notRequired
  /-- Delta or equivalence without baseline requirement revision, baseline version,
  observation scope or preservation statement. -/
  | incomplete
  | checked (row : PreservationRow)
  deriving DecidableEq, Repr

def preservationReport (c : Checkers) (r : Request) : PreservationReport :=
  match r.spec.mode with
  | .full => .notRequired
  | _ =>
    match r.spec.baseReqRevision, r.impl.baseline, r.spec.observationScope,
      r.spec.preservationStatement with
    | some br, some b, some sc, some st =>
      .checked
        { baseline := b, scope := sc, statement := st,
          assumptions := r.spec.preservationAssumptions,
          baselineRegistered := c.baselineOf br r.spec.target == some b,
          baselineVersion := versionOk c r.spec.target b r.baselineClosureOrder,
          definition := presDefOk c r sc st, exact := exactOk c r b,
          proved := provedNoConflict r.preservation (fun _ => true)
            (presVerdict c r.spec r.impl.version b sc st),
          verdicts := r.preservation.map fun pe =>
            if supportOk c r then presVerdict c r.spec r.impl.version b sc st pe
            else .unsupported }
    | _, _, _, _ => .incomplete

def PreservationRow.established (x : PreservationRow) : Bool :=
  x.baselineRegistered && x.baselineVersion && x.definition && x.exact && x.proved

def PreservationReport.ok : PreservationReport → Bool
  | .notRequired => true
  | .incomplete => false
  | .checked row => row.established

/-- The reported preservation result is the gate's preservation condition. -/
theorem preservationReport_ok (c : Checkers) (r : Request) :
    (preservationReport c r).ok = preservationOk c r := by
  unfold preservationReport preservationOk
  cases r.spec.mode <;> try rfl
  all_goals
    cases r.spec.baseReqRevision <;> cases r.impl.baseline <;>
      cases r.spec.observationScope <;> cases r.spec.preservationStatement <;>
      simp [PreservationReport.ok, PreservationRow.established]

/-- No preservation verdict other than UNSUPPORTED is reported when a closure is outside
the formalized fragment. -/
theorem preservation_unsupported (c : Checkers) (r : Request) (row : PreservationRow)
    (h : preservationReport c r = .checked row) (hs : supportOk c r = false) :
    ∀ v ∈ row.verdicts, v = .unsupported := by
  unfold preservationReport at h
  cases hm : r.spec.mode <;> simp only [hm] at h <;> try cases h
  all_goals
    cases hbr : r.spec.baseReqRevision <;> cases hb : r.impl.baseline <;>
      cases hsc : r.spec.observationScope <;> cases hst : r.spec.preservationStatement <;>
      simp only [hbr, hb, hsc, hst] at h <;> try cases h
    all_goals
      intro v hv
      simp only [hs, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hv
      obtain ⟨_, _, rfl⟩ := hv
      rfl

/-! ## Support: the nodes of the closure -/

inductive NodeSupport where
  | supported
  /-- The compiled SQL of the node does not resolve. -/
  | unresolved
  /-- ORDER BY or LIMIT: no formal semantics. -/
  | orderDependent
  /-- The calls — function, `SAFE.` flag and resolved signature — without a usable
  registry entry. -/
  | unsupportedCalls (calls : List (FnRef × Signature))
  deriving DecidableEq, Repr

def nodeSupport (c : Checkers) (sql : Digest) : NodeSupport :=
  match c.resolve sql with
  | none => .unresolved
  | some q =>
    if q.OrderFree then
      match q.calls.filter fun x => (c.registry.entry x.1 x.2).isNone with
      | [] => .supported
      | x :: xs => .unsupportedCalls (x :: xs)
    else .orderDependent

/-- **The classification is total and exact**: a node is reported as supported exactly
when its SQL resolves and lowers. -/
theorem nodeSupport_supported_iff (c : Checkers) (sql : Digest) :
    nodeSupport c sql = .supported ↔
      ∃ q, c.resolve sql = some q ∧ (lowerQ c.registry q).isSome = true := by
  unfold nodeSupport
  cases hq : c.resolve sql with
  | none => simp
  | some q =>
    simp only [Option.some.injEq, exists_eq_left', lowerQ_isSome_iff]
    by_cases hof : q.OrderFree
    · simp only [hof, ↓reduceIte, true_and]
      cases hf : q.calls.filter fun x => (c.registry.entry x.1 x.2).isNone with
      | nil =>
        simp only [true_iff]
        intro x hx
        have hx' := List.filter_eq_nil_iff.1 hf x hx
        cases he : c.registry.entry x.1 x.2 with
        | none => simp [he] at hx'
        | some _ => rfl
      | cons y ys =>
        simp only [reduceCtorEq, false_iff]
        intro hall
        have hy : y ∈ q.calls.filter fun x => (c.registry.entry x.1 x.2).isNone := by
          rw [hf]; exact List.mem_cons_self
        obtain ⟨hy1, hy2⟩ := List.mem_filter.1 hy
        rw [Option.isNone_iff_eq_none] at hy2
        have := hall y hy1
        rw [hy2] at this
        cases this
    · simp [hof]

/-- The calls reported for a node are exactly its calls without a usable entry. -/
theorem mem_unsupportedCalls (c : Checkers) (sql : Digest) (calls : List (FnRef × Signature))
    (h : nodeSupport c sql = .unsupportedCalls calls) :
    ∃ q, c.resolve sql = some q ∧ q.OrderFree ∧
      ∀ x, x ∈ calls ↔ x ∈ q.calls ∧ c.registry.entry x.1 x.2 = none := by
  unfold nodeSupport at h
  cases hq : c.resolve sql with
  | none => simp [hq] at h
  | some q =>
    simp only [hq] at h
    by_cases hof : q.OrderFree
    · simp only [hof, ↓reduceIte] at h
      cases hf : q.calls.filter fun x => (c.registry.entry x.1 x.2).isNone with
      | nil => simp [hf] at h
      | cons y ys =>
        simp only [hf, NodeSupport.unsupportedCalls.injEq] at h
        refine ⟨q, rfl, hof, fun x => ?_⟩
        rw [← h, ← hf, List.mem_filter, Option.isNone_iff_eq_none]
    · simp [hof] at h

theorem nodeSupport_unresolved_iff (c : Checkers) (sql : Digest) :
    nodeSupport c sql = .unresolved ↔ c.resolve sql = none := by
  unfold nodeSupport
  cases c.resolve sql with
  | none => simp
  | some q =>
    simp only [reduceCtorEq, iff_false]
    split
    · split <;> simp
    · simp

structure NodeRow where
  name : String
  sql : Digest
  support : NodeSupport
  deriving DecidableEq, Repr

def nodeRows (c : Checkers) (v : VersionIdentity) : List NodeRow :=
  v.closure.map fun nd => ⟨nd.1, nd.2, nodeSupport c nd.2⟩

theorem pipelineNodes_cons (resolve : Digest → Option Query) (nd : String × Digest)
    (cl : List (String × Digest)) :
    pipelineNodes resolve (nd :: cl) =
      match resolve nd.2, pipelineNodes resolve cl with
      | some q, some ns => some ((nd.1, q) :: ns)
      | _, _ => none := by
  unfold pipelineNodes
  rw [List.mapM_cons]
  cases resolve nd.2 with
  | none => rfl
  | some q =>
    cases List.mapM (fun nd : String × Digest => (resolve nd.2).map fun q => (nd.1, q)) cl <;> rfl

theorem pipelineNodes_none (resolve : Digest → Option Query) :
    ∀ cl : List (String × Digest), pipelineNodes resolve cl = none →
      ∃ nd ∈ cl, resolve nd.2 = none
  | [], h => by simp [pipelineNodes] at h
  | nd :: cl, h => by
    rw [pipelineNodes_cons] at h
    cases hq : resolve nd.2 with
    | none => exact ⟨nd, List.mem_cons_self, hq⟩
    | some q =>
      cases hr : pipelineNodes resolve cl with
      | none =>
        obtain ⟨x, hx, hxn⟩ := pipelineNodes_none resolve cl hr
        exact ⟨x, List.mem_cons_of_mem _ hx, hxn⟩
      | some ns => simp [hq, hr] at h

theorem pipelineNodes_some (resolve : Digest → Option Query) :
    ∀ (cl : List (String × Digest)) (ns : List (String × Query)),
      pipelineNodes resolve cl = some ns →
      (∀ nd ∈ cl, ∃ q, resolve nd.2 = some q ∧ (nd.1, q) ∈ ns) ∧
      (∀ nq ∈ ns, ∃ nd ∈ cl, nd.1 = nq.1 ∧ resolve nd.2 = some nq.2)
  | [], ns, h => by
    have : ns = [] := by simpa [pipelineNodes] using h.symm
    subst this
    exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | nd :: cl, ns, h => by
    rw [pipelineNodes_cons] at h
    cases hq : resolve nd.2 with
    | none => simp [hq] at h
    | some q =>
      cases hr : pipelineNodes resolve cl with
      | none => simp [hq, hr] at h
      | some ns' =>
        simp only [hq, hr, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := pipelineNodes_some resolve cl ns' hr
        refine ⟨fun x hx => ?_, fun nq hnq => ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨q, hq, List.mem_cons_self⟩
          · obtain ⟨q', hq', hm⟩ := h1 x hx
            exact ⟨q', hq', List.mem_cons_of_mem _ hm⟩
        · rcases List.mem_cons.1 hnq with rfl | hnq
          · exact ⟨nd, List.mem_cons_self, rfl, hq⟩
          · obtain ⟨x, hx, hx1, hx2⟩ := h2 nq hnq
            exact ⟨x, List.mem_cons_of_mem _ hx, hx1, hx2⟩

theorem lowerDag_none (g : Registry) : ∀ ns : List (String × Query), lowerDag g ns = none →
    ∃ nq ∈ ns, lowerQ g nq.2 = none
  | [], h => by simp [lowerDag] at h
  | (n, q) :: rest, h => by
    cases hq : lowerQ g q with
    | none => exact ⟨(n, q), List.mem_cons_self, hq⟩
    | some p =>
      cases hr : lowerDag g rest with
      | none =>
        obtain ⟨x, hx, hxn⟩ := lowerDag_none g rest hr
        exact ⟨x, List.mem_cons_of_mem _ hx, hxn⟩
      | some ps => simp [lowerDag, hq, hr] at h

/-- A supported closure has no node reported as unsupported. -/
theorem closure_supported_nodes (c : Checkers) (v : VersionIdentity)
    (h : closureStatus c v = .supported) : ∀ row ∈ nodeRows c v, row.support = .supported := by
  obtain ⟨ns, plans, _, hns, hlow, _⟩ := (closureStatus_supported_iff c v).1 h
  intro row hrow
  obtain ⟨nd, hnd, rfl⟩ := List.mem_map.1 hrow
  obtain ⟨q, hq, hm⟩ := (pipelineNodes_some c.resolve v.closure ns hns).1 nd hnd
  obtain ⟨p, hp⟩ := lowerDag_mem hlow (nd.1, q) hm
  exact (nodeSupport_supported_iff c nd.2).2 ⟨q, hq, by simp [hp]⟩

/-- **An unsupported closure is located**: if the closure does not resolve, a node is
reported as unresolved; if it does not lower, a node is reported as order dependent or
with the calls that have no usable entry. -/
theorem closure_unsupported_located (c : Checkers) (v : VersionIdentity) :
    (closureStatus c v = .unresolved → ∃ row ∈ nodeRows c v, row.support = .unresolved) ∧
    (closureStatus c v = .notLowerable →
      ∃ row ∈ nodeRows c v, row.support = .orderDependent ∨
        ∃ calls, row.support = .unsupportedCalls calls) := by
  unfold closureStatus
  cases hns : pipelineNodes c.resolve v.closure with
  | none =>
    refine ⟨fun _ => ?_, fun h => by cases h⟩
    obtain ⟨nd, hnd, hq⟩ := pipelineNodes_none c.resolve v.closure hns
    exact ⟨⟨nd.1, nd.2, nodeSupport c nd.2⟩, List.mem_map.2 ⟨nd, hnd, rfl⟩,
      by simp [nodeSupport, hq]⟩
  | some ns =>
    cases hl : lowerDag c.registry ns with
    | some plans =>
      cases ht : typeDag c.registry (c.catalog v.compiledArtifact) ns <;> simp [hl, ht]
    | none =>
      refine ⟨fun h => by simp [hl] at h, fun _ => ?_⟩
      obtain ⟨nq, hnq, hlq⟩ := lowerDag_none c.registry ns hl
      obtain ⟨nd, hnd, _, hq⟩ := (pipelineNodes_some c.resolve v.closure ns hns).2 nq hnq
      refine ⟨⟨nd.1, nd.2, nodeSupport c nd.2⟩, List.mem_map.2 ⟨nd, hnd, rfl⟩, ?_⟩
      have hnot : nodeSupport c nd.2 ≠ .supported := by
        intro hsup
        obtain ⟨q, hq', hsome⟩ := (nodeSupport_supported_iff c nd.2).1 hsup
        rw [hq] at hq'
        cases hq'
        rw [hlq] at hsome
        cases hsome
      cases hsup : nodeSupport c nd.2 with
      | supported => exact absurd hsup hnot
      | unresolved =>
        rw [(nodeSupport_unresolved_iff c nd.2).1 hsup] at hq
        cases hq
      | orderDependent => exact Or.inl rfl
      | unsupportedCalls calls => exact Or.inr ⟨calls, rfl⟩

/-! ## Assumptions: checks on the release snapshot -/

/-- Result of the data checks for one approved assumption. Not a verdict of a proof. -/
inductive CheckStatus where
  /-- A relevant check passed and no relevant check did otherwise. -/
  | confirmed
  /-- A relevant check found the assumption false on the snapshot. -/
  | violated
  /-- Relevant check records exist, but a result could not be verified. -/
  | unverified
  /-- No check record for this assumption, snapshot and context. -/
  | noCheck
  deriving DecidableEq, Repr

def checkStatus (c : Checkers) (rr : ReleaseRequest) (a : String × Digest) : CheckStatus :=
  if confirmedBy rr.checks (checkRel c rr a) (checkPass c a) then .confirmed
  else if rr.checks.any (fun k => checkRel c rr a k &&
      c.dataCheck k.snapshot a k.context k.result == some false) then .violated
  else if rr.checks.any (checkRel c rr a) then .unverified
  else .noCheck

theorem checkStatus_confirmed_iff (c : Checkers) (rr : ReleaseRequest) (a : String × Digest) :
    checkStatus c rr a = .confirmed ↔
      confirmedBy rr.checks (checkRel c rr a) (checkPass c a) = true := by
  unfold checkStatus
  split
  · simp [*]
  · rename_i h
    simp only [h]
    split
    · simp
    · split <;> simp

/-- A confirmed assumption holds on the release snapshot (in the release context, if it
depends on the context). -/
theorem checkStatus_confirmed_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (rr : ReleaseRequest) (a : String × Digest) (h : checkStatus c rr a = .confirmed) :
    ∃ ctx, σ.holdsOn rr.snapshot a ctx ∧ (ctxDep c a = true → ctx = rr.context) := by
  obtain ⟨⟨k, _, hrel, hok⟩, _⟩ := (confirmedBy_iff _ _ _).1 ((checkStatus_confirmed_iff c rr a).1 h)
  simp only [checkRel, checkPass, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at hrel hok
  obtain ⟨⟨_, hks⟩, hctx⟩ := hrel
  refine ⟨k.context, ?_, fun hd => ?_⟩
  · rw [← hks]
    exact hc.dataPass _ _ _ _ hok
  · rcases hctx with h1 | h1
    · rw [hd] at h1
      cases h1
    · exact h1

/-- A violated assumption is false on the release snapshot, for the context of the
check. -/
theorem checkStatus_violated_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (rr : ReleaseRequest) (a : String × Digest) (h : checkStatus c rr a = .violated) :
    ∃ ctx, ¬ σ.holdsOn rr.snapshot a ctx := by
  unfold checkStatus at h
  split at h
  · cases h
  · split at h
    · rename_i hany
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, checkRel, Bool.or_eq_true,
        Bool.not_eq_true'] at hany
      obtain ⟨k, _, ⟨⟨_, hks⟩, _⟩, hfail⟩ := hany
      exact ⟨k.context, by rw [← hks]; exact hc.dataFail _ _ _ _ hfail⟩
    · split at h <;> cases h

structure AssumptionRow where
  assumption : String × Digest
  /-- The check must be made in the release context. -/
  contextDependent : Bool
  status : CheckStatus
  deriving DecidableEq, Repr

def assumptionRows (c : Checkers) (rr : ReleaseRequest) : List AssumptionRow :=
  rr.proof.spec.allAssumptions.map fun a => ⟨a, ctxDep c a, checkStatus c rr a⟩

/-- The release gate's condition on assumptions holds exactly when every approved
assumption is reported as confirmed. -/
theorem assumptionsConfirmed_iff (c : Checkers) (rr : ReleaseRequest) :
    assumptionsConfirmed c rr = true ↔ ∀ row ∈ assumptionRows c rr, row.status = .confirmed := by
  simp only [assumptionsConfirmed, List.all_eq_true, assumptionRows, List.mem_map,
    forall_exists_index, and_imp]
  constructor
  · rintro h row a ha rfl
    exact (checkStatus_confirmed_iff c rr a).2 (h a ha)
  · intro h a ha
    exact (checkStatus_confirmed_iff c rr a).1 (h _ a ha rfl)

/-! ## Release policy: residual checks and organizational approval -/

structure PolicyRow where
  /-- Residual checks the policy requires, each with whether it is attested for this
  implementation, snapshot and context. -/
  residual : List (String × Bool)
  orgApproval : Bool
  deriving DecidableEq, Repr

/-- `none`: no release policy is registered for the target. -/
def policyReport (c : Checkers) (rr : ReleaseRequest) : Option PolicyRow :=
  (c.policy rr.proof.spec.target).map fun pol =>
    ⟨pol.residualChecks.map fun n =>
        (n, confirmedBy rr.attestations (residualRel rr n) (attPass c)),
      confirmedBy rr.attestations (orgRel rr pol) (attPass c)⟩

theorem policyOk_eq_report (c : Checkers) (rr : ReleaseRequest) :
    policyOk c rr =
      match policyReport c rr with
      | some row => row.residual.all (·.2) && row.orgApproval
      | none => false := by
  unfold policyOk policyReport
  cases c.policy rr.proof.spec.target <;> simp [List.all_map, Function.comp_def]

/-! ## Tests proposed for omission -/

inductive OmissionBlocker where
  | releaseGateNotPassed
  /-- The meaning of the test cannot be resolved. -/
  | unregistered
  /-- The test is a test of another table. -/
  | otherTable
  /-- No required postcondition of the named requirement is certified to imply the test
  under its approved assumptions. -/
  | notImplied
  /-- The test also fails when the run fails, and the success obligation of the named
  requirement is not required. -/
  | successNotRequired
  deriving DecidableEq, Repr

def omissionBlockers (c : Checkers) (rr : ReleaseRequest) (t : TestSpec) : List OmissionBlocker :=
  (if releaseGate c rr then [] else [.releaseGateNotPassed]) ++
    match c.testDef t.property with
    | none => [.unregistered]
    | some (target, failsOnError) =>
      (if target == rr.proof.spec.target then [] else [.otherTable]) ++
      (if rr.proof.spec.propositions.any (coversPost c rr t) then [] else [.notImplied]) ++
      (if !failsOnError || rr.proof.spec.propositions.any (coversSuccess t) then []
        else [.successNotRequired])

/-- A test may be omitted exactly when nothing prevents it. -/
theorem omissionBlockers_eq_nil_iff (c : Checkers) (rr : ReleaseRequest) (t : TestSpec) :
    omissionBlockers c rr t = [] ↔ testOmittable c rr t = true := by
  unfold omissionBlockers testOmittable
  cases releaseGate c rr <;> cases c.testDef t.property with
  | none => simp
  | some m =>
    obtain ⟨target, foe⟩ := m
    by_cases h1 : target = rr.proof.spec.target <;>
      cases h2 : rr.proof.spec.propositions.any (coversPost c rr t) <;>
      cases foe <;> cases h3 : rr.proof.spec.propositions.any (coversSuccess t) <;>
      simp [h1]

structure TestRow where
  test : TestSpec
  omittable : Bool
  blockers : List OmissionBlocker
  deriving DecidableEq, Repr

def testRows (c : Checkers) (rr : ReleaseRequest) (tests : List TestSpec) : List TestRow :=
  tests.map fun t => ⟨t, testOmittable c rr t, omissionBlockers c rr t⟩

/-! ## The report -/

structure Report where
  /-- Which gate decides (`GateSelection`). -/
  selection : GateSelection
  target : String
  /-- Digest of the approval subject: specification and formalization record. -/
  subject : Digest
  mode : Mode
  reqRevision : Digest
  impl : ImplIdentity
  snapshot : Snapshot
  context : Digest
  conditions : List (GateCondition × Bool)
  /-- Approval state of the requirement: approved, not approved or lapsed; whether the
  formalization record is stored; what prevents its acceptance. Independent of the
  conclusions about the propositions. -/
  approval : Review.Status
  /-- What prevents acceptance of the formalization record. -/
  recordBlockers : List Blocker
  obligations : List ObligationRow
  refutations : List Review.Refutation
  preservation : PreservationReport
  closure : ClosureStatus
  baselineClosure : Option ClosureStatus
  nodes : List NodeRow
  baselineNodes : List NodeRow
  functions : List FnSupport
  signatures : List SupportRecord
  releaseConditions : List (ReleaseCondition × Bool)
  assumptions : List AssumptionRow
  policy : Option PolicyRow
  /-- Existing requirements outside the required set: inherited, or why not. -/
  inheritance : List (PropSpec × InheritStatus)
  tests : List TestRow
  /-- Excluded clauses and postconditions without a covering success obligation. -/
  notGuaranteed : List Review.NotGuaranteed
  deriving DecidableEq, Repr

def mkReport (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest) (tests : List TestSpec) :
    Report :=
  let r := rr.proof
  { selection := sel
    target := r.target
    subject := c.subject r.spec r.record
    mode := r.spec.mode
    reqRevision := r.spec.reqRevision
    impl := r.impl
    snapshot := rr.snapshot
    context := rr.context
    conditions := gateConditions c r
    approval := Review.statusOf c r
    recordBlockers := recordBlockers c r
    obligations := r.spec.propositions.map (obligationRow c r)
    refutations := Review.refutations c r
    preservation := preservationReport c r
    closure := closureStatus c r.impl.version
    baselineClosure := r.impl.baseline.map (closureStatus c)
    nodes := nodeRows c r.impl.version
    baselineNodes := match r.impl.baseline with
      | some b => nodeRows c b
      | none => []
    functions := c.registry.functionTable
    signatures := c.registry.supportTable
    releaseConditions := releaseConditions c rr
    assumptions := assumptionRows c rr
    policy := policyReport c rr
    inheritance := inheritanceReport c rr
    tests := testRows c rr tests
    notGuaranteed := Review.notGuaranteed r.spec r.record }

/-! ### Reading the report -/

def Report.proofGate (x : Report) : Bool := x.conditions.all (·.2)

def Report.releaseGate (x : Report) : Bool := x.releaseConditions.all (·.2)

/-- The decision of the report: the selected gate, read off the conditions listed. -/
def Report.decision (x : Report) : Bool :=
  match x.selection with
  | .proof => x.proofGate
  | .release => x.releaseGate

/-- One aspect of the proof gate, read on its own: all its conditions hold. -/
def Report.aspect (x : Report) (a : Aspect) : Bool :=
  (x.conditions.filter fun k => k.1.aspect == a).all (·.2)

/-- Assumptions that a data check found false on the release snapshot: violations
observed on real data. -/
def Report.observedViolations (x : Report) : List (String × Digest) :=
  (x.assumptions.filter fun a => a.status == .violated).map (·.assumption)

/-- The conditions that fail. -/
def Report.failed (x : Report) : List GateCondition :=
  (x.conditions.filter fun k => !k.2).map (·.1)

/-- Tests that must still run: proposed for omission, but not omittable. -/
def Report.remainingTests (x : Report) : List TestSpec :=
  (x.tests.filter fun t => !t.omittable).map (·.test)

/-- Approved assumptions whose data check is not confirmed: checks that remain. -/
def Report.openAssumptions (x : Report) : List (String × Digest) :=
  (x.assumptions.filter fun a => a.status != .confirmed).map (·.assumption)

/-! ### The report agrees with the verification result -/

theorem mkReport_proofGate (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) : (mkReport c sel rr tests).proofGate = gate c rr.proof :=
  (gate_eq_conditions c rr.proof).symm

theorem mkReport_releaseGate (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) : (mkReport c sel rr tests).releaseGate = releaseGate c rr :=
  (releaseGate_eq_conditions c rr).symm

/-- **The decision of the report is the decision of the gate.** -/
theorem mkReport_decision (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) : (mkReport c sel rr tests).decision = ciDecision c sel rr := by
  cases sel
  · exact mkReport_proofGate c .proof rr tests
  · exact mkReport_releaseGate c .release rr tests

/-- **Each aspect is exactly its part of the gate.** -/
theorem mkReport_aspects (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) :
    (mkReport c sel rr tests).aspect .approval = (approvalOk c rr.proof && recordOk c rr.proof) ∧
    (mkReport c sel rr tests).aspect .provenance = bindingsOk rr.proof ∧
    (mkReport c sel rr tests).aspect .proof =
      (obligationsOk c rr.proof && preservationOk c rr.proof) ∧
    (mkReport c sel rr tests).aspect .consistency =
      (decide rr.proof.spec.WellFormed && rr.proof.spec.target == rr.proof.target &&
        (!rr.proof.spec.propositions.isEmpty || rr.proof.spec.mode != .full) &&
        versionOk c rr.proof.spec.target rr.proof.impl.version rr.proof.closureOrder &&
        supportOk c rr.proof && requirementsOk c rr.proof && typesOk c rr.proof &&
        conformanceOk c rr.proof) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Report.aspect, mkReport, gateConditions, GateCondition.aspect, Bool.and_assoc]

/-- The proof gate passes exactly when all four aspects hold. A proved proposition alone
does not pass the gate, and an approval alone does not either. -/
theorem mkReport_proofGate_aspects (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) :
    (mkReport c sel rr tests).proofGate =
      ((mkReport c sel rr tests).aspect .approval && (mkReport c sel rr tests).aspect .consistency &&
        (mkReport c sel rr tests).aspect .provenance && (mkReport c sel rr tests).aspect .proof) := by
  obtain ⟨h1, h2, h3, h4⟩ := mkReport_aspects c sel rr tests
  rw [h1, h2, h3, h4, mkReport_proofGate, gate]
  cases decide rr.proof.spec.WellFormed <;> cases (rr.proof.spec.target == rr.proof.target) <;>
    cases (!rr.proof.spec.propositions.isEmpty || rr.proof.spec.mode != .full) <;>
    cases approvalOk c rr.proof <;> cases recordOk c rr.proof <;> cases bindingsOk rr.proof <;>
    cases versionOk c rr.proof.spec.target rr.proof.impl.version rr.proof.closureOrder <;>
    cases supportOk c rr.proof <;> cases requirementsOk c rr.proof <;> cases typesOk c rr.proof <;>
    cases obligationsOk c rr.proof <;> cases preservationOk c rr.proof <;>
    cases conformanceOk c rr.proof <;> rfl

/-- The approval shown is the approval state of the requirement: "approved" exactly when
a human approved the present subject and nothing was edited since; the approval aspect
holds exactly when, in addition, the formalization record is accepted and stored. -/
theorem mkReport_approval (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) :
    ((mkReport c sel rr tests).approval.approval = .approved ↔ ApprovalValid c rr.proof) ∧
    ((mkReport c sel rr tests).aspect .approval = true ↔
      (mkReport c sel rr tests).approval = ⟨[], true, .approved⟩) := by
  refine ⟨Review.approvalState_approved_iff c rr.proof, ?_⟩
  rw [(mkReport_aspects c sel rr tests).1]
  show _ ↔ Review.statusOf c rr.proof = _
  rw [Review.status_ready_iff, Bool.and_eq_true, approvalOk_iff, recordOk_iff]
  exact And.comm

/-- Counterexamples in the report are counterexamples of the formal model only; the
violations observed on real data are exactly the assumptions a data check found false. -/
theorem mkReport_counterexamples (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) :
    (∀ x ∈ (mkReport c sel rr tests).refutations,
      x.scope = .formalModel ∧ x.minimality = .notEstablished) ∧
    ∀ a, a ∈ (mkReport c sel rr tests).observedViolations ↔
      a ∈ rr.proof.spec.allAssumptions ∧ checkStatus c rr a = .violated := by
  refine ⟨fun x hx => ⟨Review.refutation_formal_only c rr.proof x hx,
    Review.refutation_not_minimal x⟩, fun a => ?_⟩
  simp only [Report.observedViolations, mkReport, assumptionRows, List.mem_map, List.mem_filter,
    beq_iff_eq]
  constructor
  · rintro ⟨row, ⟨⟨a', ha', rfl⟩, hst⟩, rfl⟩
    exact ⟨ha', hst⟩
  · rintro ⟨ha, hst⟩
    exact ⟨_, ⟨⟨a, ha, rfl⟩, hst⟩, rfl⟩

/-- No failed condition is listed exactly when the proof gate passes. -/
theorem mkReport_failed_nil (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) : (mkReport c sel rr tests).failed = [] ↔ gate c rr.proof = true := by
  rw [← mkReport_proofGate c sel rr tests]
  simp [Report.failed, Report.proofGate, List.filter_eq_nil_iff, List.all_eq_true]

/-- Every required proposition has exactly its row, in order. -/
theorem mkReport_obligations (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) :
    (mkReport c sel rr tests).obligations.map (·.key) = rr.proof.spec.propositions.map (·.key) ∧
    ∀ p ∈ rr.proof.spec.propositions,
      obligationRow c rr.proof p ∈ (mkReport c sel rr tests).obligations := by
  refine ⟨?_, fun p hp => List.mem_map.2 ⟨p, hp, rfl⟩⟩
  simp [mkReport, obligationRow, Function.comp_def]

/-- A row reported as proved is a proof (with sound checkers). -/
theorem mkReport_proved_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (sel : GateSelection) (rr : ReleaseRequest) (tests : List TestSpec) (row : ObligationRow)
    (hrow : row ∈ (mkReport c sel rr tests).obligations) (hp : row.conclusion = .proved) :
    ∃ p ∈ rr.proof.spec.propositions, row.key = p.key ∧ row.statement = p.statement ∧
      row.assumptions = rr.proof.spec.approvedFor p ∧
      (genGoal rr.proof.spec rr.proof.impl.version p (rr.proof.spec.approvedFor p)).denote σ.E ∧
      satDenote σ.E (rr.proof.spec.approvedFor p) := by
  obtain ⟨p, hpm, rfl⟩ := List.mem_map.1 hrow
  exact ⟨p, hpm, rfl, rfl, rfl, (conclusion_proved_sound σ c hc rr.proof p hp).2⟩

/-- A passing report has no failed condition, an accepted record, a supported closure and
every required proposition proved. -/
theorem mkReport_pass (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) (h : (mkReport c sel rr tests).proofGate = true) :
    (mkReport c sel rr tests).failed = [] ∧ (mkReport c sel rr tests).recordBlockers = [] ∧
    (mkReport c sel rr tests).closure = .supported ∧
    ∀ row ∈ (mkReport c sel rr tests).obligations, row.conclusion = .proved := by
  rw [mkReport_proofGate] at h
  have hv := gate_sound c rr.proof h
  refine ⟨(mkReport_failed_nil c sel rr tests).2 h, (blockers_eq_nil_iff _ _ _ _).2 hv.record.1,
    hv.support.1, fun row hrow => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hrow
  exact (conclusion_proved_iff c rr.proof p).2 ⟨hv.support.1, hv.obligations p hp⟩

/-- Every approved assumption has its row: omitting a test or passing the proof gate
never removes a data check from the report. -/
theorem mkReport_assumptions (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) :
    (mkReport c sel rr tests).assumptions.map (·.assumption) = rr.proof.spec.allAssumptions := by
  simp [mkReport, assumptionRows, Function.comp_def]

/-- Every test proposed for omission is reported: as omittable with no blocker — and
then the omission is the gate's decision — or as remaining, with what prevents the
omission. Nothing else is reported as omittable. -/
theorem mkReport_tests (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) :
    (mkReport c sel rr tests).tests.map (·.test) = tests ∧
    (∀ row ∈ (mkReport c sel rr tests).tests,
      row.omittable = testOmittable c rr row.test ∧
      (row.omittable = true ↔ row.blockers = [])) ∧
    ∀ t, t ∈ (mkReport c sel rr tests).remainingTests ↔
      t ∈ tests ∧ testOmittable c rr t = false := by
  refine ⟨by simp [mkReport, testRows, Function.comp_def], fun row hrow => ?_, fun t => ?_⟩
  · obtain ⟨t, _, rfl⟩ := List.mem_map.1 hrow
    exact ⟨rfl, (omissionBlockers_eq_nil_iff c rr t).symm⟩
  · simp only [Report.remainingTests, mkReport, testRows, List.mem_map, List.mem_filter,
      Bool.not_eq_true']
    constructor
    · rintro ⟨row, ⟨⟨t', ht', rfl⟩, hom⟩, rfl⟩
      exact ⟨ht', hom⟩
    · rintro ⟨ht, hom⟩
      exact ⟨_, ⟨⟨t, ht, rfl⟩, hom⟩, rfl⟩

/-- The existing requirements are reported as the inheritance decision computes them: none
is left out, and "inherited" is reported only after a passing release gate, without
coverage gap and with its own assumptions confirmed. -/
theorem mkReport_inheritance (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) :
    (mkReport c sel rr tests).inheritance = inheritanceReport c rr := rfl

/-- The support tables of the report are those of the registry: one record per signature
entry, one row per function. No record shows a product implementation. -/
theorem mkReport_support (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) :
    (mkReport c sel rr tests).signatures = c.registry.supportTable ∧
    (mkReport c sel rr tests).functions = c.registry.functionTable ∧
    (∀ x ∈ (mkReport c sel rr tests).signatures,
      x.implemented = false ∧ x.shownSupported = false) ∧
    ∀ x ∈ (mkReport c sel rr tests).functions,
      x.implemented = false ∧ x.implProved = false ∧
      (x.level = .full → ∃ rec, x.completeness = .reviewed rec) :=
  ⟨rfl, rfl, fun x hx =>
    ⟨(c.registry.supportTable_not_implemented x hx).1,
      (c.registry.supportTable_not_implemented x hx).2.2⟩,
    fun x hx => ⟨(c.registry.functionTable_not_implemented x hx).1,
      (c.registry.functionTable_not_implemented x hx).2,
      fun hl => (c.registry.functionTable_full x hx hl).1⟩⟩

/-! ## Explanations next to the report -/

/-- An explanation of a report by a person, an AI or a tool. It records the report it
explains. -/
structure ReportNote where
  author : Lifecycle.Principal
  basis : Report
  text : Digest
  deriving DecidableEq

/-- What is shown: the report, the notes written for exactly this report, and the notes
written for another one. -/
structure Presented where
  report : Report
  notes : List ReportNote
  stale : List ReportNote

def present (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest) (tests : List TestSpec)
    (notes : List ReportNote) : Presented :=
  let rep := mkReport c sel rr tests
  ⟨rep, notes.filter fun n => decide (n.basis = rep), notes.filter fun n => decide (n.basis ≠ rep)⟩

/-- **Explanations cannot change the report** or its decision. -/
theorem present_report (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) (notes : List ReportNote) :
    (present c sel rr tests notes).report = mkReport c sel rr tests ∧
    (present c sel rr tests notes).report.decision = ciDecision c sel rr :=
  ⟨rfl, mkReport_decision c sel rr tests⟩

/-- Every note is shown once: with the report it was written for, or as stale. A note is
shown as current only if the report it explains is the report shown. -/
theorem present_notes (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) (notes : List ReportNote) (n : ReportNote) :
    (n ∈ (present c sel rr tests notes).notes ↔ n ∈ notes ∧ n.basis = mkReport c sel rr tests) ∧
    (n ∈ (present c sel rr tests notes).stale ↔ n ∈ notes ∧ n.basis ≠ mkReport c sel rr tests) := by
  simp [present]

end Flowtract
