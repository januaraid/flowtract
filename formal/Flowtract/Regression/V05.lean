import Flowtract.Sql.Lowering
import Flowtract.Delta

/-!
# Flowtract.Regression.V05 — frozen v0.5 definitions (review target 145e4b55b4a5c7f0db9262949c48a05bfba31eb0)

Verbatim copy (imports, module docstrings and `open Flowtract` removed; namespaces moved
under `Flowtract.V05`) of the definitions examined by the third independent review.
Used only by `Flowtract.Regression.RV3` to show the defects RV-12..RV-16 / N-16 *before*
the fix. Not part of the specification. Imports the unchanged SQL fragment and `Delta`.
-/

-- ===== frozen copy of formal/Flowtract/Verdict.lean at 145e4b55b4a5c7f0db9262949c48a05bfba31eb0 =====

namespace Flowtract.V05

abbrev Digest := String

/-- Assumption references: id and digest of the approved definition. -/
abbrev AssumptionSet := List (String × Digest)

inductive Verdict where
  | proved
  | conditional
  | refuted
  | unknown
  | unsupported
  | invalidAssumptions
  | error
  deriving DecidableEq, Repr

/-- Q-07: postcondition (partial correctness) and success guarantee are judged apart. -/
inductive ObligationKind where
  | post
  | success
  deriving DecidableEq, Repr

/-- Result of a satisfiability checker on a stored witness / refutation artifact. -/
inductive SatResult where
  | witnessed
  | contradictory
  | unchecked
  deriving DecidableEq, Repr

/-- What the trusted checkers established about one attempt. -/
inductive Observation where
  | proof (statementMatches : Bool) (kernelAndAuditOk : Bool) (withinApproved : Bool)
      (approvedSat : SatResult) (usedSat : SatResult)
  | counterexample (valid : Bool)
  | timeout
  | exhausted
  | unsupported
  | toolFailure
  deriving DecidableEq, Repr

/-- Every assumption used by the proof is an approved one (same id and digest). -/
def withinApproved (approved used : AssumptionSet) : Bool := used.all approved.contains

def classify : Observation → Verdict
  | .toolFailure => .error
  | .unsupported => .unsupported
  | .timeout => .unknown
  | .exhausted => .unknown
  | .counterexample v => if v then .refuted else .error
  | .proof sm ok w aS uS =>
    if sm = false then .error
    else if ok = false then .error
    else if aS = .contradictory ∨ uS = .contradictory then .invalidAssumptions
    else if w = true then (if aS = .witnessed then .proved else .unknown)
    else if aS = .witnessed ∧ uS = .witnessed then .conditional
    else .unknown

/-- Recorded separately from the verdict (Q-10). -/
def kernelChecked : Observation → Bool
  | .proof sm ok _ _ _ => sm && ok
  | _ => false

theorem classify_proved_iff (o : Observation) :
    classify o = .proved ↔
      ∃ uS, o = .proof true true true .witnessed uS ∧ uS ≠ .contradictory := by
  cases o with
  | proof sm ok w aS uS =>
    cases sm <;> cases ok <;> cases w <;> cases aS <;> cases uS <;> simp [classify]
  | counterexample v => cases v <;> simp [classify]
  | timeout | exhausted | unsupported | toolFailure => simp [classify]

theorem classify_conditional_iff (o : Observation) :
    classify o = .conditional ↔ o = .proof true true false .witnessed .witnessed := by
  cases o with
  | proof sm ok w aS uS =>
    cases sm <;> cases ok <;> cases w <;> cases aS <;> cases uS <;> simp [classify]
  | counterexample v => cases v <;> simp [classify]
  | timeout | exhausted | unsupported | toolFailure => simp [classify]

theorem classify_refuted_iff (o : Observation) :
    classify o = .refuted ↔ o = .counterexample true := by
  cases o with
  | proof sm ok w aS uS =>
    cases sm <;> cases ok <;> cases w <;> cases aS <;> cases uS <;> simp [classify]
  | counterexample v => cases v <;> simp [classify]
  | timeout | exhausted | unsupported | toolFailure => simp [classify]

/-- Q-03 / RV-03: a contradiction in the approved set or in the used set is reported as
INVALID_ASSUMPTIONS whenever the proof itself checks. -/
theorem contradiction_invalid (w : Bool) (aS uS : SatResult)
    (h : aS = .contradictory ∨ uS = .contradictory) :
    classify (.proof true true w aS uS) = .invalidAssumptions := by
  cases w <;> cases aS <;> cases uS <;> simp_all [classify]

/-- RV-03: without a satisfiability witness for the *approved* set, never PROVED or
CONDITIONAL, even if the used set is witnessed. -/
theorem approved_unwitnessed_not_accepted (sm ok w : Bool) (aS uS : SatResult)
    (h : aS ≠ .witnessed) :
    classify (.proof sm ok w aS uS) ≠ .proved ∧ classify (.proof sm ok w aS uS) ≠ .conditional := by
  cases sm <;> cases ok <;> cases w <;> cases aS <;> cases uS <;> simp_all [classify]

/-- Q-10: missing satisfiability evidence yields UNKNOWN, while the kernel check is
still recorded. -/
example : classify (.proof true true true .unchecked .witnessed) = .unknown ∧
    kernelChecked (.proof true true true .unchecked .witnessed) = true := by decide

/-- Q-02 / REQ-28. -/
theorem search_failure_unknown : classify .timeout = .unknown ∧ classify .exhausted = .unknown :=
  ⟨rfl, rfl⟩

example : classify (.counterexample false) = .error := rfl

/-- REQ-29 / Q-01. -/
theorem mismatch_or_audit_failure_error (ok w : Bool) (aS uS : SatResult) :
    classify (.proof false ok w aS uS) = .error ∧ classify (.proof true false w aS uS) = .error := by
  constructor <;> simp [classify]

/-- REQ-09: an unapproved assumption never yields PROVED. -/
theorem unapproved_assumption_not_proved (sm ok : Bool) (aS uS : SatResult) :
    classify (.proof sm ok false aS uS) ≠ .proved := by
  intro h
  obtain ⟨_, he, _⟩ := (classify_proved_iff _).1 h
  cases he

end Flowtract.V05

-- ===== frozen copy of formal/Flowtract/Identity.lean at 145e4b55b4a5c7f0db9262949c48a05bfba31eb0 =====

/-!
# Flowtract.Identity — identity, approval binding, evidence artifacts and reuse
(REQ-04, REQ-14, REQ-15, REQ-29, REQ-36, REQ-39, REQ-42, REQ-44; Q-05, Q-07, RV-02, RV-06)

Digests are opaque strings computed outside the formal model. Their collision
resistance and the authenticity of approvers are external obligations (Q-08: concrete
mechanisms are chosen in architecture design; the required guarantee is that equal
digests denote equal content and that an `Approval` was issued by the named owner).

Evidence records carry **artifacts** (proof terms, witnesses, counterexamples by digest),
not claims such as "audit passed": all verdict-relevant facts are recomputed by the
trusted checkers in `Flowtract.Gate` (RV-02).
-/

namespace Flowtract.V05

inductive Mode where
  | full
  | delta
  | equivalence
  deriving DecidableEq, Repr

/-- One approved required obligation (Q-07: `kind` separates postcondition and success
guarantee; Q-05: proposition-specific assumptions). -/
structure PropSpec where
  id : String
  kind : ObligationKind
  statement : Digest
  localAssumptions : AssumptionSet
  deriving DecidableEq, Repr

def PropSpec.key (p : PropSpec) : String × ObligationKind := (p.id, p.kind)

/-- What the requirement owner approves (per final table). -/
structure SpecIdentity where
  target : String
  /-- Commit of the requirement repository (may differ from the implementation repo). -/
  reqCommit : Digest
  /-- Baseline requirement commit for delta / equivalence (RV-10). -/
  baseReqCommit : Option Digest
  mode : Mode
  /-- Active required obligations (for `delta`: the added/changed ones only, REQ-37). -/
  propositions : List PropSpec
  /-- Table-wide approved assumptions (Q-05). -/
  commonAssumptions : AssumptionSet
  /-- Approved observation projection for delta/equivalence (REQ-39). -/
  observationScope : Option Digest
  /-- Approved preservation statement for delta/equivalence (RV-01, Q-06). -/
  preservationStatement : Option Digest
  /-- Approved assumptions of the preservation statement (RV-08). -/
  preservationAssumptions : AssumptionSet
  deriving DecidableEq, Repr

/-- Approved assumptions of one obligation: table-wide ∪ proposition-specific (Q-05). -/
def SpecIdentity.approvedFor (s : SpecIdentity) (p : PropSpec) : AssumptionSet :=
  s.commonAssumptions ++ p.localAssumptions

/-- Every approved assumption that a release must confirm on data: table-wide,
proposition-specific and preservation assumptions (Q-05, RV-08). -/
def SpecIdentity.allAssumptions (s : SpecIdentity) : AssumptionSet :=
  s.commonAssumptions ++ s.propositions.flatMap (·.localAssumptions) ++
    s.preservationAssumptions

/-- RV-06: obligation keys are unique and an assumption id never denotes two different
definitions. -/
def SpecIdentity.WellFormed (s : SpecIdentity) : Prop :=
  (s.propositions.map PropSpec.key).Nodup ∧
  ∀ a ∈ s.allAssumptions, ∀ b ∈ s.allAssumptions, a.1 = b.1 → a.2 = b.2

instance (s : SpecIdentity) : Decidable s.WellFormed := by
  unfold SpecIdentity.WellFormed; infer_instance

/-- What the evidence was produced against. -/
structure ImplIdentity where
  implCommit : Digest
  /-- Digest of the official CLI compiled artifact (Dataform compilation result / dbt
  manifest) from which the dependency graph is read (RV-09). -/
  compiledArtifact : Digest
  /-- Baseline commit for delta / equivalence (REQ-36). -/
  baselineCommit : Option Digest
  /-- Every node of the verified dependency closure with its compiled-SQL digest. -/
  closure : List (String × Digest)
  /-- Compilation settings, materialization, execution context. -/
  configuration : Digest
  semanticsVersion : String
  toolVersions : List (String × String)
  deriving DecidableEq, Repr

structure Approval where
  /-- Authenticity of the approver identity is an external obligation (Q-08). -/
  approver : String
  spec : SpecIdentity
  deriving DecidableEq, Repr

def Approval.ValidFor (a : Approval) (s : SpecIdentity) : Prop := a.spec = s

/-- REQ-04: any change of the approved identity invalidates the approval. -/
theorem approval_invalid_of_change (a : Approval) (s : SpecIdentity) (h : a.spec ≠ s) :
    ¬ a.ValidFor s := h

/-- Stored satisfiability artifact for an assumption set. -/
inductive SatArtifact where
  | witness (d : Digest)
  | contradiction (d : Digest)
  | none
  deriving DecidableEq, Repr

/-- Stored result of one attempt. -/
inductive Artifact where
  /-- Proof term (by digest) and the assumptions it depends on. -/
  | proof (proofDigest : Digest) (used : AssumptionSet)
  | counterexample (witness : Digest)
  | timeout
  | exhausted
  | unsupported
  | toolFailure
  deriving DecidableEq, Repr

/-- Evidence for one obligation. -/
structure ProofEvidence where
  key : String × ObligationKind
  statement : Digest
  impl : ImplIdentity
  artifact : Artifact
  /-- Satisfiability artifact for the obligation's *approved* assumption set (RV-03). -/
  approvedSat : SatArtifact
  /-- Satisfiability artifact for the set the proof *uses* (RV-03). -/
  usedSat : SatArtifact
  deriving DecidableEq, Repr

/-- Evidence for the preservation obligation of delta / equivalence mode (RV-01). -/
structure PreservationEvidence where
  impl : ImplIdentity
  baseline : Digest
  scope : Digest
  statement : Digest
  artifact : Artifact
  /-- Satisfiability artifact for the approved preservation assumptions (RV-08). -/
  approvedSat : SatArtifact
  /-- Satisfiability artifact for the assumptions the preservation proof uses (RV-08). -/
  usedSat : SatArtifact
  deriving DecidableEq, Repr

/-- Conservative reuse criterion (REQ-15, REQ-42): same obligation, statement and
*entire* implementation identity (including the transitive closure). Reused evidence is
still re-checked by the gate under the current approved assumptions. -/
def reusable (ev : ProofEvidence) (key : String × ObligationKind) (statement : Digest)
    (impl : ImplIdentity) : Bool :=
  ev.key == key && ev.statement == statement && ev.impl == impl

theorem reusable_sound (ev : ProofEvidence) (key : String × ObligationKind)
    (statement : Digest) (impl : ImplIdentity) (h : reusable ev key statement impl = true) :
    ev.key = key ∧ ev.statement = statement ∧ ev.impl = impl := by
  simpa [reusable, and_assoc] using h

theorem closure_change_blocks_reuse (ev : ProofEvidence) (key : String × ObligationKind)
    (statement : Digest) (impl : ImplIdentity) (h : ev.impl.closure ≠ impl.closure) :
    reusable ev key statement impl = false := by
  cases hr : reusable ev key statement impl
  · rfl
  · exact absurd (congrArg ImplIdentity.closure (reusable_sound _ _ _ _ hr).2.2) h

theorem semantics_change_blocks_reuse (ev : ProofEvidence) (key : String × ObligationKind)
    (statement : Digest) (impl : ImplIdentity)
    (h : ev.impl.semanticsVersion ≠ impl.semanticsVersion) :
    reusable ev key statement impl = false := by
  cases hr : reusable ev key statement impl
  · rfl
  · exact absurd (congrArg ImplIdentity.semanticsVersion (reusable_sound _ _ _ _ hr).2.2) h

end Flowtract.V05

-- ===== frozen copy of formal/Flowtract/Dependency.lean at 145e4b55b4a5c7f0db9262949c48a05bfba31eb0 =====

namespace Flowtract.V05.Dependency

inductive NodeKind where
  | table
  | view
  | incremental
  | operation
  deriving DecidableEq, Repr

structure Node where
  name : String
  kind : NodeKind
  /-- Other names under which SQL may refer to this node (e.g. unqualified names). -/
  aliases : List String
  declaredDeps : List String
  sqlRefs : List String
  /-- Digest of the node's compiled SQL (bound into `ImplIdentity.closure`, RV-09). -/
  sqlDigest : String
  deriving DecidableEq, Repr

structure Graph where
  nodes : List Node
  sources : List String
  deriving DecidableEq, Repr

def Graph.find? (g : Graph) (n : String) : Option Node := g.nodes.find? (·.name == n)

/-- The implementation-identity view of a checked closure: every node with its compiled
SQL digest, in certificate order (RV-09). `none` if a name is not a compiled node. -/
def closureIdentity (g : Graph) (S : List String) : Option (List (String × String)) :=
  S.mapM fun n => (g.find? n).map fun nd => (n, nd.sqlDigest)

/-- Everything a reference string may denote. -/
def Graph.candidates (g : Graph) (ref : String) : List String :=
  (g.nodes.filter fun nd => nd.name == ref || nd.aliases.contains ref).map (·.name) ++
    g.sources.filter (· == ref)

/-- Unique resolution; `none` if unresolved or ambiguous. -/
def Graph.resolve (g : Graph) (ref : String) : Option String :=
  match g.candidates ref with
  | [x] => some x
  | _ => none

/-- DAG dependency edge (state self-references are not edges). -/
def Edge (g : Graph) (a b : String) : Prop :=
  ∃ node, g.find? a = some node ∧ b ∈ node.declaredDeps

inductive Path (g : Graph) : String → String → Prop
  | single {a b : String} : Edge g a b → Path g a b
  | tail {a b c : String} : Path g a b → Edge g b c → Path g a c

inductive Reach (g : Graph) (root : String) : String → Prop
  | refl : Reach g root root
  | step {m d : String} : Reach g root m → Edge g m d → Reach g root d

def nodeOk (g : Graph) (S : List String) (n : String) : Bool :=
  match g.find? n with
  | none => false
  | some node =>
    node.sqlRefs.all (fun r =>
      match g.resolve r with
      | some x => if x == n then node.kind == .incremental else node.declaredDeps.contains x
      | none => false) &&
    node.declaredDeps.all (fun d =>
      (g.sources.contains d || (S.contains d && decide (S.idxOf d < S.idxOf n))) &&
      node.sqlRefs.any (fun r => g.resolve r == some d))

def checkClosure (g : Graph) (root : String) (S : List String) : Bool :=
  decide (g.nodes.map (·.name)).Nodup && decide S.Nodup && S.contains root &&
    g.sources.all (fun s => g.nodes.all (fun nd => nd.name != s)) && S.all (nodeOk g S)

theorem find?_name {g : Graph} {n : String} {node : Node} (h : g.find? n = some node) :
    node.name = n ∧ node ∈ g.nodes := by
  unfold Graph.find? at h
  exact ⟨by simpa using List.find?_some h, List.mem_of_find?_eq_some h⟩

structure Facts (g : Graph) (root : String) (S : List String) : Prop where
  root : root ∈ S
  disjoint : ∀ s ∈ g.sources, ∀ nd ∈ g.nodes, nd.name ≠ s
  inS : ∀ n ∈ S, ∃ node, g.find? n = some node ∧
    (∀ r ∈ node.sqlRefs, ∃ x, g.resolve r = some x ∧
      (x = n → node.kind = .incremental) ∧ (x ≠ n → x ∈ node.declaredDeps)) ∧
    (∀ d ∈ node.declaredDeps, (d ∈ g.sources ∨ (d ∈ S ∧ S.idxOf d < S.idxOf n)) ∧
      ∃ r ∈ node.sqlRefs, g.resolve r = some d)
  namesNodup : (g.nodes.map (·.name)).Nodup
  closureNodup : S.Nodup

theorem checkClosure_facts (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) : Facts g root S := by
  simp only [checkClosure, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    List.all_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hnd, hsnd⟩, hroot⟩, hdisj⟩, hall⟩ := h
  refine ⟨hroot, fun s hs nd hnd' => hdisj s hs nd hnd', fun n hn => ?_, hnd, hsnd⟩
  have hc := hall n hn
  cases hf : g.find? n with
  | none => simp [nodeOk, hf] at hc
  | some node =>
    simp only [nodeOk, hf, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨hrefs, hdeps⟩ := hc
    refine ⟨node, rfl, fun r hr => ?_, fun d hd => hdeps d hd⟩
    have := hrefs r hr
    cases hres : g.resolve r with
    | none => simp [hres] at this
    | some x =>
      rw [hres] at this
      refine ⟨x, rfl, fun hx => ?_, fun hx => ?_⟩
      · simpa [hx] using this
      · simpa [hx] using this

theorem edge_from_S {g : Graph} {root : String} {S : List String} (F : Facts g root S)
    {a b : String} (ha : a ∈ S) (he : Edge g a b) :
    b ∈ g.sources ∨ (b ∈ S ∧ S.idxOf b < S.idxOf a) := by
  obtain ⟨node, hf, hb⟩ := he
  obtain ⟨node', hf', _, hdeps⟩ := F.inS a ha
  rw [hf] at hf'
  cases hf'
  exact (hdeps b hb).1

theorem no_edge_from_source {g : Graph} {root : String} {S : List String} (F : Facts g root S)
    {a b : String} (ha : a ∈ g.sources) (he : Edge g a b) : False := by
  obtain ⟨node, hf, _⟩ := he
  obtain ⟨hname, hmem⟩ := find?_name hf
  exact F.disjoint a ha node hmem hname

/-- Transitive dependency closure is contained in `S` ∪ sources. -/
theorem checkClosure_closed (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) : ∀ n, Reach g root n → n ∈ S ∨ n ∈ g.sources := by
  have F := checkClosure_facts g root S h
  intro n hr
  induction hr with
  | refl => exact Or.inl F.root
  | step _ he ih =>
    rcases ih with hm | hm
    · rcases edge_from_S F hm he with hs | ⟨hS, _⟩
      · exact Or.inr hs
      · exact Or.inl hS
    · exact (no_edge_from_source F hm he).elim

theorem path_decreases {g : Graph} {root : String} {S : List String} (F : Facts g root S)
    {a b : String} (ha : a ∈ S) (hp : Path g a b) :
    b ∈ g.sources ∨ (b ∈ S ∧ S.idxOf b < S.idxOf a) := by
  induction hp with
  | single he => exact edge_from_S F ha he
  | tail _ he ih =>
    rcases ih with hs | ⟨hS, hlt⟩
    · exact (no_edge_from_source F hs he).elim
    · rcases edge_from_S F hS he with hs' | ⟨hS', hlt'⟩
      · exact Or.inl hs'
      · exact Or.inr ⟨hS', Nat.lt_trans hlt' hlt⟩

/-- RV-06: no node of the closure lies on a dependency cycle. -/
theorem checkClosure_acyclic (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) : ∀ n, Reach g root n → ¬ Path g n n := by
  have F := checkClosure_facts g root S h
  intro n hr hp
  rcases checkClosure_closed g root S h n hr with hS | hs
  · rcases path_decreases F hS hp with hs | ⟨_, hlt⟩
    · obtain ⟨node, hf, _⟩ := F.inS n hS
      obtain ⟨hname, hmem⟩ := find?_name hf
      exact F.disjoint n hs node hmem hname
    · exact Nat.lt_irrefl _ hlt
  · cases hp with
    | single he => exact no_edge_from_source F hs he
    | tail _ _ =>
      rename_i b hpb heb
      exact (path_first_source F hs hpb)
where
  path_first_source {g : Graph} {root : String} {S : List String} (F : Facts g root S)
      {a b : String} (ha : a ∈ g.sources) (hp : Path g a b) : False := by
    induction hp with
    | single he => exact no_edge_from_source F ha he
    | tail _ _ ih => exact ih

/-- RV-06: every SQL reference resolves to exactly one object; a self-reference is
allowed only as incremental state and is not a dependency. -/
theorem checkClosure_refs (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) : ∀ n ∈ S, ∃ node, g.find? n = some node ∧
      n ∉ node.declaredDeps ∧
      ∀ r ∈ node.sqlRefs, ∃ x, g.resolve r = some x ∧
        (x = n → node.kind = .incremental) ∧ (x ≠ n → x ∈ node.declaredDeps) := by
  have F := checkClosure_facts g root S h
  intro n hn
  obtain ⟨node, hf, hrefs, hdeps⟩ := F.inS n hn
  refine ⟨node, hf, fun hself => ?_, hrefs⟩
  rcases (hdeps n hself).1 with hs | ⟨_, hlt⟩
  · obtain ⟨hname, hmem⟩ := find?_name hf
    exact F.disjoint n hs node hmem hname
  · exact Nat.lt_irrefl _ hlt

theorem checkClosure_unique_names (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) : (g.nodes.map (·.name)).Nodup :=
  (checkClosure_facts g root S h).namesNodup

/-! ### Examples -/

def salesNode : Node :=
  { name := "mart.sales", kind := .table, aliases := [], declaredDeps := ["stg.orders"],
    sqlRefs := ["stg.orders"], sqlDigest := "h1" }

def ordersNode : Node :=
  { name := "stg.orders", kind := .view, aliases := ["orders"], declaredDeps := ["raw.orders"],
    sqlRefs := ["raw.orders"], sqlDigest := "h0" }

def exGraph : Graph := { nodes := [salesNode, ordersNode], sources := ["raw.orders"] }

/-- Positive: complete closure in topological order. -/
example : checkClosure exGraph "mart.sales" ["stg.orders", "mart.sales"] = true := by decide

/-- Negative: order violates dependencies (certificate is not topological). -/
example : checkClosure exGraph "mart.sales" ["mart.sales", "stg.orders"] = false := by decide

/-- Negative: missing transitive dependency. -/
example : checkClosure exGraph "mart.sales" ["mart.sales"] = false := by decide

/-- Positive: an incremental model that reads its own previous state. -/
def incSales : Node :=
  { salesNode with kind := .incremental, sqlRefs := ["stg.orders", "mart.sales"] }

example : checkClosure { exGraph with nodes := [incSales, ordersNode] } "mart.sales"
    ["stg.orders", "mart.sales"] = true := by decide

/-- Negative: the same self-reference in a non-incremental table. -/
def selfTable : Node := { salesNode with sqlRefs := ["stg.orders", "mart.sales"] }

example : checkClosure { exGraph with nodes := [selfTable, ordersNode] } "mart.sales"
    ["stg.orders", "mart.sales"] = false := by decide

end Flowtract.V05.Dependency

-- ===== frozen copy of formal/Flowtract/Repository.lean at 145e4b55b4a5c7f0db9262949c48a05bfba31eb0 =====

/-!
# Flowtract.Repository — persistent requirement sets (REQ-43, REQ-44; RV-04, RV-10)

The requirement repository holds, per final table and requirement commit, the active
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

namespace Flowtract.V05.Repository


/-- Content of the requirement repository for one table at one commit. -/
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
  /-- Requirement commit this change was approved against. -/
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

end Flowtract.V05.Repository

-- ===== frozen copy of formal/Flowtract/Gate.lean at 145e4b55b4a5c7f0db9262949c48a05bfba31eb0 =====

/-!
# Flowtract.Gate — checkers, proof gate, release gate
(REQ-17, REQ-24, REQ-26, REQ-27, REQ-43, D02, D06, I-01, I-05, Q-05, Q-06;
 RV-01, RV-02, RV-03, RV-07, RV-08, RV-09, RV-10, RV-11; N-05)

## Connection of checkers, propositions, identities, approvals, evidence and gates (RV-02)

* `Interp` is the *meaning* fixed by the trusted elaboration of the approved Lean files.
* `Checkers` are the trusted programs the gate **re-runs on stored artifacts**: kernel
  re-check, axiom audit, counterexample evaluator, satisfiability checkers, preservation
  checker, exactness table, data-check result reader, compiled-artifact reader (RV-09),
  requirement-repository reader (RV-10), release-policy registry and attestation verifier
  (RV-11).
* `CheckersSound σ c` lists, per checker, the implication from its result to the
  mathematical / real-world fact. These are the **external trust obligations**; they are
  hypotheses, never axioms.

## Acceptance conditions
* Proof gate (`GateValid`): well-formed approved spec, approval, **checked dependency
  closure bound to `ImplIdentity`** (RV-09), **required set equal to the active
  requirement set of the requirement commit** (full) or to the change-log delta (delta)
  (RV-10), every obligation PROVED without conflicting evidence (RV-07), and in delta /
  equivalence mode a PROVED preservation obligation under approved, satisfiable
  preservation assumptions (RV-01, RV-08) plus exactness (RV-05).
* Release gate (`ReleaseValid`): proof gate, every approved assumption (table-wide,
  proposition-specific, preservation) confirmed on the released snapshot, and every
  residual check and the organizational approval required by the **trusted release
  policy of the target** attested for the current implementation, snapshot and execution
  context by verified attestations (RV-11). No self-declared Boolean is consulted.

Both reference gates are proved sound **and complete** w.r.t. these conditions (N-05).
-/

namespace Flowtract.V05

/-! ## Release attestations and policy (RV-11) -/

inductive AttestKind where
  | residual (name : String)
  | orgApproval
  deriving DecidableEq, Repr

/-- A signed statement by `issuer` about `subject` in a given snapshot and execution
context. Authenticity and issuer authorization are checked by `Checkers.attestation`. -/
structure Attestation where
  kind : AttestKind
  issuer : String
  subject : ImplIdentity
  snapshot : Digest
  context : Digest
  record : Digest
  deriving DecidableEq, Repr

/-- Release policy of a target, read from the trusted organizational policy registry. -/
structure ReleasePolicy where
  residualChecks : List String
  approvers : List String
  deriving DecidableEq, Repr

/-! ## Meaning and checkers -/

structure Interp where
  holds : ImplIdentity → Digest → AssumptionSet → Prop
  sat : ImplIdentity → AssumptionSet → Prop
  weaken : ∀ i st (a b : AssumptionSet), (∀ x ∈ a, x ∈ b) → holds i st a → holds i st b
  /-- Model-level preservation (impl, baseline, scope, statement) under an assumption set. -/
  preservedModel : ImplIdentity → Digest → Digest → Digest → AssumptionSet → Prop
  presWeaken : ∀ i b sc st (a a' : AssumptionSet), (∀ x ∈ a, x ∈ a') →
    preservedModel i b sc st a → preservedModel i b sc st a'
  exact : ImplIdentity → Digest → Prop
  holdsOn : Digest → (String × Digest) → Prop
  /-- The real-world fact stated by an attestation (residual check passed / approval). -/
  attested : Attestation → Prop

structure Checkers where
  kernel : ImplIdentity → Digest → AssumptionSet → Digest → Bool
  audit : Digest → Bool
  counterexample : ImplIdentity → Digest → AssumptionSet → Digest → Bool
  satWitness : ImplIdentity → AssumptionSet → Digest → Bool
  satRefutation : ImplIdentity → AssumptionSet → Digest → Bool
  preservation : ImplIdentity → Digest → Digest → Digest → AssumptionSet → Digest → Bool
  preservationCex : ImplIdentity → Digest → Digest → Digest → AssumptionSet → Digest → Bool
  exact : ImplIdentity → Digest → Bool
  dataCheck : Digest → (String × Digest) → Digest → Option Bool
  /-- Reader of the official compiled artifact (RV-09). -/
  graph : Digest → Option Dependency.Graph
  /-- Reader of the requirement repository: commit, table → version content (RV-10). -/
  reqStore : Digest → String → Option Repository.ReqVersion
  /-- Reader of the approved change log between two requirement commits (RV-10). -/
  reqLog : Digest → Digest → String → Option (List Repository.Change)
  /-- Organizational release-policy registry (RV-11). -/
  policy : String → Option ReleasePolicy
  /-- Attestation verifier: `some true` authentic and positive, `some false` authentic
  and negative, `none` not authentic / unreadable (RV-11). -/
  attestation : Attestation → Option Bool

/-- External trust obligations, one per checker. The readers `graph`, `reqStore`,
`reqLog` and `policy` are trusted for *faithfulness* to their sources (CLI artifact,
requirement repository commit, policy registry); this is stated in `TrustBoundary` and
needs no `Interp` counterpart. -/
structure CheckersSound (σ : Interp) (c : Checkers) : Prop where
  kernel : ∀ i st as prf, c.kernel i st as prf = true → c.audit prf = true → σ.holds i st as
  counterexample : ∀ i st as w, c.counterexample i st as w = true → ¬ σ.holds i st as
  satWitness : ∀ i as d, c.satWitness i as d = true → σ.sat i as
  satRefutation : ∀ i as d, c.satRefutation i as d = true → ¬ σ.sat i as
  preservation : ∀ i b sc st as prf, c.preservation i b sc st as prf = true →
    c.audit prf = true → σ.preservedModel i b sc st as
  preservationCex : ∀ i b sc st as w, c.preservationCex i b sc st as w = true →
    ¬ σ.preservedModel i b sc st as
  exact : ∀ i b, c.exact i b = true → σ.exact i b
  dataPass : ∀ s a d, c.dataCheck s a d = some true → σ.holdsOn s a
  dataFail : ∀ s a d, c.dataCheck s a d = some false → ¬ σ.holdsOn s a
  attPass : ∀ a, c.attestation a = some true → σ.attested a
  attFail : ∀ a, c.attestation a = some false → ¬ σ.attested a

def satResult (c : Checkers) (i : ImplIdentity) (as : AssumptionSet) : SatArtifact → SatResult
  | .witness d => if c.satWitness i as d then .witnessed else .unchecked
  | .contradiction d => if c.satRefutation i as d then .contradictory else .unchecked
  | .none => .unchecked

theorem satResult_witnessed {c : Checkers} {i : ImplIdentity} {as : AssumptionSet}
    {a : SatArtifact} (h : satResult c i as a = .witnessed) :
    ∃ d, a = .witness d ∧ c.satWitness i as d = true := by
  cases a with
  | witness d =>
    refine ⟨d, rfl, ?_⟩
    cases hw : c.satWitness i as d <;> simp_all [satResult]
  | contradiction d =>
    cases hr : c.satRefutation i as d <;> simp_all [satResult]
  | none => simp [satResult] at h

/-- Observation of one attempt, recomputed by the checkers (RV-02). `proofCheck` and
`cexCheck` are the statement-specific checkers; `approved` the approved assumptions. -/
def observeWith (c : Checkers) (i : ImplIdentity) (proofCheck : AssumptionSet → Digest → Bool)
    (cexCheck : Digest → Bool) (stmtOk : Bool) (approved : AssumptionSet)
    (a : Artifact) (aSat uSat : SatArtifact) : Observation :=
  match a with
  | .proof prf used =>
    .proof stmtOk (proofCheck used prf && c.audit prf) (withinApproved approved used)
      (satResult c i approved aSat) (satResult c i used uSat)
  | .counterexample w => .counterexample (cexCheck w)
  | .timeout => .timeout
  | .exhausted => .exhausted
  | .unsupported => .unsupported
  | .toolFailure => .toolFailure

theorem observeWith_proved {c : Checkers} {i : ImplIdentity}
    {pc : AssumptionSet → Digest → Bool} {cc : Digest → Bool} {sm : Bool} {ap : AssumptionSet}
    {a : Artifact} {aS uS : SatArtifact}
    (h : classify (observeWith c i pc cc sm ap a aS uS) = .proved) :
    ∃ prf used, a = .proof prf used ∧ sm = true ∧ pc used prf = true ∧ c.audit prf = true ∧
      withinApproved ap used = true ∧ ∃ d, aS = .witness d ∧ c.satWitness i ap d = true := by
  obtain ⟨uS', heq, _⟩ := (classify_proved_iff _).1 h
  cases a with
  | proof prf used =>
    simp only [observeWith, Observation.proof.injEq, Bool.and_eq_true] at heq
    obtain ⟨hst, ⟨hk, hau⟩, hw, hsat, _⟩ := heq
    exact ⟨prf, used, rfl, hst, hk, hau, hw, satResult_witnessed hsat⟩
  | counterexample w => simp [observeWith] at heq
  | timeout | exhausted | unsupported | toolFailure => simp [observeWith] at heq

theorem observeWith_refuted {c : Checkers} {i : ImplIdentity}
    {pc : AssumptionSet → Digest → Bool} {cc : Digest → Bool} {sm : Bool} {ap : AssumptionSet}
    {a : Artifact} {aS uS : SatArtifact}
    (h : classify (observeWith c i pc cc sm ap a aS uS) = .refuted) :
    ∃ w, a = .counterexample w ∧ cc w = true := by
  have heq := (classify_refuted_iff _).1 h
  cases a with
  | counterexample w =>
    simp only [observeWith, Observation.counterexample.injEq] at heq
    exact ⟨w, rfl, heq⟩
  | proof prf used => simp [observeWith] at heq
  | timeout | exhausted | unsupported | toolFailure => simp [observeWith] at heq

def evidenceVerdict (c : Checkers) (i : ImplIdentity) (s : SpecIdentity) (p : PropSpec)
    (e : ProofEvidence) : Verdict :=
  classify (observeWith c i (fun used prf => c.kernel i p.statement used prf)
    (fun w => c.counterexample i p.statement (s.approvedFor p) w) (e.statement == p.statement)
    (s.approvedFor p) e.artifact e.approvedSat e.usedSat)

theorem withinApproved_sub {approved used : AssumptionSet}
    (h : withinApproved approved used = true) : ∀ x ∈ used, x ∈ approved := by
  intro x hx
  have := List.all_eq_true.1 h x hx
  simpa using this

/-- RV-02 core lemma. -/
theorem proved_semantics (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    {i : ImplIdentity} {s : SpecIdentity} {p : PropSpec} {e : ProofEvidence}
    (h : evidenceVerdict c i s p e = .proved) :
    σ.holds i p.statement (s.approvedFor p) ∧ σ.sat i (s.approvedFor p) := by
  obtain ⟨prf, used, _, _, hk, hau, hw, d, _, hsat⟩ := observeWith_proved h
  exact ⟨σ.weaken _ _ _ _ (withinApproved_sub hw) (hc.kernel _ _ _ _ hk hau),
    hc.satWitness _ _ _ hsat⟩

/-- RV-07 consistency: under sound checkers PROVED and REFUTED cannot coexist. -/
theorem conflict_implies_unsound (σ : Interp) (c : Checkers) {i : ImplIdentity}
    {s : SpecIdentity} {p : PropSpec} {e₁ e₂ : ProofEvidence}
    (h₁ : evidenceVerdict c i s p e₁ = .proved) (h₂ : evidenceVerdict c i s p e₂ = .refuted) :
    ¬ CheckersSound σ c := by
  intro hc
  obtain ⟨w, _, hw⟩ := observeWith_refuted h₂
  exact hc.counterexample _ _ _ _ hw (proved_semantics σ c hc h₁).1

/-! ## Generic acceptance patterns -/

/-- Some relevant item is PROVED and no relevant item is REFUTED / INVALID (RV-07). -/
def provedNoConflict {α : Type} (xs : List α) (rel : α → Bool) (v : α → Verdict) : Bool :=
  xs.any (fun x => rel x && v x == .proved) &&
  xs.all (fun x => !rel x || (v x != .refuted && v x != .invalidAssumptions))

def ProvedNoConflict {α : Type} (xs : List α) (rel : α → Bool) (v : α → Verdict) : Prop :=
  (∃ x ∈ xs, rel x = true ∧ v x = .proved) ∧
  (∀ x ∈ xs, rel x = true → v x ≠ .refuted ∧ v x ≠ .invalidAssumptions)

theorem provedNoConflict_iff {α : Type} (xs : List α) (rel : α → Bool) (v : α → Verdict) :
    provedNoConflict xs rel v = true ↔ ProvedNoConflict xs rel v := by
  unfold provedNoConflict ProvedNoConflict
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true', bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x hx hr => ?_⟩
    rcases h2 x hx with h | h
    · simp [hr] at h
    · exact h
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x hx => ?_⟩
    by_cases hr : rel x = true
    · exact Or.inr (h2 x hx hr)
    · exact Or.inl (by simpa using hr)

/-- Some relevant item is positively confirmed and every relevant item is (RV-07). -/
def confirmedBy {α : Type} (xs : List α) (rel ok : α → Bool) : Bool :=
  xs.any (fun x => rel x && ok x) && xs.all (fun x => !rel x || ok x)

def ConfirmedBy {α : Type} (xs : List α) (rel ok : α → Bool) : Prop :=
  (∃ x ∈ xs, rel x = true ∧ ok x = true) ∧ (∀ x ∈ xs, rel x = true → ok x = true)

theorem confirmedBy_iff {α : Type} (xs : List α) (rel ok : α → Bool) :
    confirmedBy xs rel ok = true ↔ ConfirmedBy xs rel ok := by
  unfold confirmedBy ConfirmedBy
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x hx hr => ?_⟩
    rcases h2 x hx with h | h
    · simp [hr] at h
    · exact h
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x hx => ?_⟩
    by_cases hr : rel x = true
    · exact Or.inr (h2 x hx hr)
    · exact Or.inl (by simpa using hr)

def sameSet {α : Type} [DecidableEq α] (a b : List α) : Bool := a.all b.contains && b.all a.contains

def SameSet {α : Type} (a b : List α) : Prop := (∀ x ∈ a, x ∈ b) ∧ (∀ x ∈ b, x ∈ a)

theorem sameSet_iff {α : Type} [DecidableEq α] (a b : List α) :
    sameSet a b = true ↔ SameSet a b := by
  simp [sameSet, SameSet, List.all_eq_true]

/-! ## Proof gate -/

structure Request where
  target : String
  spec : SpecIdentity
  approval : Option Approval
  impl : ImplIdentity
  /-- Topological-order certificate for the dependency closure (untrusted, checked). -/
  closureOrder : List String
  evidence : List ProofEvidence
  preservation : List PreservationEvidence
  deriving DecidableEq, Repr

def relevant (r : Request) (p : PropSpec) (e : ProofEvidence) : Bool :=
  e.key == p.key && e.impl == r.impl

def approvalOk (r : Request) : Bool :=
  match r.approval with
  | some a => a.spec == r.spec
  | none => false

theorem approvalOk_iff (r : Request) :
    approvalOk r = true ↔ ∃ a, r.approval = some a ∧ a.ValidFor r.spec := by
  unfold approvalOk Approval.ValidFor
  cases r.approval <;> simp

/-! ### RV-09: dependency closure bound to the implementation identity -/

def closureOk (c : Checkers) (r : Request) : Bool :=
  match c.graph r.impl.compiledArtifact with
  | some g => Dependency.checkClosure g r.spec.target r.closureOrder &&
      Dependency.closureIdentity g r.closureOrder == some r.impl.closure
  | none => false

def ClosureValid (c : Checkers) (r : Request) : Prop :=
  ∃ g, c.graph r.impl.compiledArtifact = some g ∧
    Dependency.checkClosure g r.spec.target r.closureOrder = true ∧
    Dependency.closureIdentity g r.closureOrder = some r.impl.closure

theorem closureOk_iff (c : Checkers) (r : Request) : closureOk c r = true ↔ ClosureValid c r := by
  unfold closureOk ClosureValid
  cases c.graph r.impl.compiledArtifact <;> simp

/-! ### RV-10: required set = active requirement set / derived delta -/

def modeReqOk (c : Checkers) (r : Request) (head : Repository.ReqVersion) : Bool :=
  match r.spec.mode with
  | .full => sameSet r.spec.propositions head.entries
  | .delta =>
    match r.spec.baseReqCommit with
    | none => false
    | some b =>
      match c.reqStore b r.spec.target, c.reqLog b r.spec.reqCommit r.spec.target with
      | some base, some log =>
        base.commonAssumptions == head.commonAssumptions &&
        Repository.checkTransition ⟨r.spec.target, b, base.entries, head.entries, log⟩ &&
        sameSet r.spec.propositions (Repository.deltaEntries log)
      | _, _ => false
  | .equivalence =>
    match r.spec.baseReqCommit with
    | none => false
    | some b =>
      match c.reqStore b r.spec.target with
      | some base => base == head && r.spec.propositions.isEmpty
      | none => false

def ModeReq (c : Checkers) (r : Request) (head : Repository.ReqVersion) : Prop :=
  (r.spec.mode = .full → SameSet r.spec.propositions head.entries) ∧
  (r.spec.mode = .delta → ∃ b base log, r.spec.baseReqCommit = some b ∧
    c.reqStore b r.spec.target = some base ∧ c.reqLog b r.spec.reqCommit r.spec.target = some log ∧
    base.commonAssumptions = head.commonAssumptions ∧
    Repository.TransitionValid ⟨r.spec.target, b, base.entries, head.entries, log⟩ ∧
    SameSet r.spec.propositions (Repository.deltaEntries log)) ∧
  (r.spec.mode = .equivalence → ∃ b, r.spec.baseReqCommit = some b ∧
    c.reqStore b r.spec.target = some head ∧ r.spec.propositions = [])

theorem modeReqOk_iff (c : Checkers) (r : Request) (head : Repository.ReqVersion) :
    modeReqOk c r head = true ↔ ModeReq c r head := by
  unfold modeReqOk ModeReq
  cases hm : r.spec.mode with
  | full => simp [sameSet_iff]
  | delta =>
    cases hb : r.spec.baseReqCommit with
    | none => simp
    | some b =>
      cases hs : c.reqStore b r.spec.target <;>
        cases hl : c.reqLog b r.spec.reqCommit r.spec.target <;>
        simp [hs, hl, sameSet_iff, Repository.checkTransition_iff, and_assoc]
  | equivalence =>
    cases hb : r.spec.baseReqCommit with
    | none => simp
    | some b =>
      cases hs : c.reqStore b r.spec.target <;> simp [hs]

def requirementsOk (c : Checkers) (r : Request) : Bool :=
  match c.reqStore r.spec.reqCommit r.spec.target with
  | none => false
  | some head => head.commonAssumptions == r.spec.commonAssumptions && modeReqOk c r head

def RequirementsValid (c : Checkers) (r : Request) : Prop :=
  ∃ head, c.reqStore r.spec.reqCommit r.spec.target = some head ∧
    head.commonAssumptions = r.spec.commonAssumptions ∧ ModeReq c r head

theorem requirementsOk_iff (c : Checkers) (r : Request) :
    requirementsOk c r = true ↔ RequirementsValid c r := by
  unfold requirementsOk RequirementsValid
  cases c.reqStore r.spec.reqCommit r.spec.target <;> simp [modeReqOk_iff]

/-! ### RV-01 / RV-05 / RV-08: preservation obligation -/

def presMatch (r : Request) (b sc : Digest) (pe : PreservationEvidence) : Bool :=
  pe.impl == r.impl && pe.baseline == b && pe.scope == sc

/-- Verdict of preservation evidence under the approved preservation assumptions (RV-08):
the same classification as ordinary obligations, so approved-set satisfiability is
required and contradictory assumptions yield INVALID_ASSUMPTIONS. -/
def presVerdict (c : Checkers) (r : Request) (b sc st : Digest) (pe : PreservationEvidence) :
    Verdict :=
  classify (observeWith c r.impl (fun used prf => c.preservation r.impl b sc st used prf)
    (fun w => c.preservationCex r.impl b sc st r.spec.preservationAssumptions w)
    (pe.statement == st) r.spec.preservationAssumptions pe.artifact pe.approvedSat pe.usedSat)

def preservationOk (c : Checkers) (r : Request) : Bool :=
  match r.spec.mode with
  | .full => true
  | _ =>
    match r.impl.baselineCommit, r.spec.observationScope, r.spec.preservationStatement with
    | some b, some sc, some st =>
      c.exact r.impl b && provedNoConflict r.preservation (presMatch r b sc) (presVerdict c r b sc st)
    | _, _, _ => false

def PreservationValid (c : Checkers) (r : Request) : Prop :=
  r.spec.mode ≠ .full → ∃ b sc st,
    r.impl.baselineCommit = some b ∧ r.spec.observationScope = some sc ∧
    r.spec.preservationStatement = some st ∧ c.exact r.impl b = true ∧
    ProvedNoConflict r.preservation (presMatch r b sc) (presVerdict c r b sc st)

theorem preservationOk_iff (c : Checkers) (r : Request) :
    preservationOk c r = true ↔ PreservationValid c r := by
  unfold preservationOk PreservationValid
  cases hm : r.spec.mode with
  | full => simp
  | delta | equivalence =>
    cases hb : r.impl.baselineCommit <;> cases hs : r.spec.observationScope <;>
      cases hst : r.spec.preservationStatement <;> simp [provedNoConflict_iff]

/-! ### The proof gate -/

def obligationsOk (c : Checkers) (r : Request) : Bool :=
  r.spec.propositions.all fun p =>
    provedNoConflict r.evidence (relevant r p) (evidenceVerdict c r.impl r.spec p)

/-- Executable reference proof gate. -/
def gate (c : Checkers) (r : Request) : Bool :=
  decide r.spec.WellFormed && r.spec.target == r.target &&
    (!r.spec.propositions.isEmpty || r.spec.mode != .full) && approvalOk r &&
    closureOk c r && requirementsOk c r && obligationsOk c r && preservationOk c r

/-- Semantic acceptance condition of the proof gate. -/
structure GateValid (c : Checkers) (r : Request) : Prop where
  wellFormed : r.spec.WellFormed
  target : r.spec.target = r.target
  nonempty : r.spec.propositions ≠ [] ∨ r.spec.mode ≠ .full
  approved : ∃ a, r.approval = some a ∧ a.ValidFor r.spec
  closure : ClosureValid c r
  requirements : RequirementsValid c r
  obligations : ∀ p ∈ r.spec.propositions,
    ProvedNoConflict r.evidence (relevant r p) (evidenceVerdict c r.impl r.spec p)
  preservation : PreservationValid c r

/-- N-05: the reference proof gate is sound **and complete** for `GateValid`. -/
theorem gate_iff (c : Checkers) (r : Request) : gate c r = true ↔ GateValid c r := by
  simp only [gate, obligationsOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, bne_iff_ne, ne_eq,
    approvalOk_iff, closureOk_iff, requirementsOk_iff, preservationOk_iff, List.all_eq_true,
    provedNoConflict_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨hwf, ht⟩, hne⟩, ha⟩, hcl⟩, hrq⟩, hob⟩, hpr⟩
    exact ⟨hwf, ht, hne, ha, hcl, hrq, hob, hpr⟩
  · intro hv
    exact ⟨⟨⟨⟨⟨⟨⟨hv.wellFormed, hv.target⟩, hv.nonempty⟩, hv.approved⟩, hv.closure⟩,
      hv.requirements⟩, hv.obligations⟩, hv.preservation⟩

theorem gate_sound (c : Checkers) (r : Request) (h : gate c r = true) : GateValid c r :=
  (gate_iff c r).1 h

theorem gate_complete (c : Checkers) (r : Request) (h : GateValid c r) : gate c r = true :=
  (gate_iff c r).2 h

/-- Implementation obligation for any product proof gate. -/
def GateSound (c : Checkers) (g : Request → Bool) : Prop := ∀ r, g r = true → GateValid c r

theorem gate_isSound (c : Checkers) : GateSound c (gate c) := gate_sound c

/-! ### Semantic consequences -/

/-- RV-02 / RV-08: obligations, their approved assumptions' satisfiability, and in
delta / equivalence mode preservation under the approved, satisfiable preservation
assumptions together with exactness. -/
theorem gate_semantic_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (g : Request → Bool) (hg : GateSound c g) (r : Request) (h : g r = true) :
    (∃ a, r.approval = some a ∧ a.ValidFor r.spec) ∧
    (∀ p ∈ r.spec.propositions,
      σ.holds r.impl p.statement (r.spec.approvedFor p) ∧ σ.sat r.impl (r.spec.approvedFor p)) ∧
    (r.spec.mode ≠ .full → ∃ b sc st, r.impl.baselineCommit = some b ∧
      r.spec.observationScope = some sc ∧ r.spec.preservationStatement = some st ∧
      σ.preservedModel r.impl b sc st r.spec.preservationAssumptions ∧
      σ.sat r.impl r.spec.preservationAssumptions ∧ σ.exact r.impl b) := by
  have hv := hg r h
  refine ⟨hv.approved, fun p hp => ?_, fun hm => ?_⟩
  · obtain ⟨⟨e, _, _, hpr⟩, _⟩ := hv.obligations p hp
    exact proved_semantics σ c hc hpr
  · obtain ⟨b, sc, st, hb, hs, hst, hex, ⟨pe, _, _, hpv⟩, _⟩ := hv.preservation hm
    obtain ⟨prf, used, _, _, hpc, hau, hw, d, _, hsat⟩ := observeWith_proved hpv
    exact ⟨b, sc, st, hb, hs, hst,
      σ.presWeaken _ _ _ _ _ _ (withinApproved_sub hw) (hc.preservation _ _ _ _ _ _ hpc hau),
      hc.satWitness _ _ _ hsat, hc.exact _ _ hex⟩

/-- RV-09: a passing gate has read the compiled graph of *its* implementation identity,
checked its closure (closed, acyclic, references unique) and bound it to
`ImplIdentity.closure`. -/
theorem gate_closure_sound (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : g r = true) :
    ∃ gr, c.graph r.impl.compiledArtifact = some gr ∧
      Dependency.closureIdentity gr r.closureOrder = some r.impl.closure ∧
      (∀ n, Dependency.Reach gr r.spec.target n → n ∈ r.closureOrder ∨ n ∈ gr.sources) ∧
      (∀ n, Dependency.Reach gr r.spec.target n → ¬ Dependency.Path gr n n) := by
  obtain ⟨gr, hgr, hck, hid⟩ := (hg r h).closure
  exact ⟨gr, hgr, hid, Dependency.checkClosure_closed gr _ _ hck,
    Dependency.checkClosure_acyclic gr _ _ hck⟩

/-- RV-10 (full): every active requirement of the requirement commit is verified. -/
theorem gate_full_complete (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : g r = true) (hm : r.spec.mode = .full) :
    ∃ head, c.reqStore r.spec.reqCommit r.spec.target = some head ∧
      ∀ e ∈ head.entries, e ∈ r.spec.propositions := by
  obtain ⟨head, hh, _, hfull, _, _⟩ := (hg r h).requirements
  exact ⟨head, hh, (hfull hm).2⟩

/-- RV-10 (delta): every requirement added or changed since the baseline requirement
commit is verified. -/
theorem gate_delta_complete (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : g r = true) (hm : r.spec.mode = .delta) :
    ∃ b head base, r.spec.baseReqCommit = some b ∧
      c.reqStore r.spec.reqCommit r.spec.target = some head ∧
      c.reqStore b r.spec.target = some base ∧
      ∀ e ∈ head.entries, e ∉ base.entries → e ∈ r.spec.propositions := by
  obtain ⟨head, hh, _, _, hdelta, _⟩ := (hg r h).requirements
  obtain ⟨b, base, log, hb, hbs, _, _, htv, hsame⟩ := hdelta hm
  exact ⟨b, head, base, hb, hh, hbs, fun e he hne =>
    hsame.2 e (Repository.changed_in_delta _ htv e he hne)⟩

/-! ### Rejection theorems (hold for every sound gate) -/

theorem empty_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g) (r : Request)
    (he : r.spec.propositions = []) (hm : r.spec.mode = .full) : g r ≠ true := by
  intro hp
  rcases (hg r hp).nonempty with h | h
  · exact h he
  · exact h hm

theorem missing_baseline_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hm : r.spec.mode ≠ .full) (hb : r.impl.baselineCommit = none) :
    g r ≠ true := by
  intro hp
  obtain ⟨b, _, _, hb', _⟩ := (hg r hp).preservation hm
  rw [hb] at hb'
  cases hb'

theorem missing_preservation_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hm : r.spec.mode ≠ .full) (hp0 : r.preservation = []) : g r ≠ true := by
  intro hp
  obtain ⟨_, _, _, _, _, _, _, ⟨pe, hpe, _⟩, _⟩ := (hg r hp).preservation hm
  rw [hp0] at hpe
  cases hpe

theorem missing_preservation_statement_rejected (c : Checkers) (g : Request → Bool)
    (hg : GateSound c g) (r : Request) (hm : r.spec.mode ≠ .full)
    (hs : r.spec.preservationStatement = none) : g r ≠ true := by
  intro hp
  obtain ⟨_, _, st, _, _, hst, _⟩ := (hg r hp).preservation hm
  rw [hs] at hst
  cases hst

theorem inexact_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hm : r.spec.mode ≠ .full) (hx : ∀ b, c.exact r.impl b = false) :
    g r ≠ true := by
  intro hp
  obtain ⟨b, _, _, _, _, _, hex, _⟩ := (hg r hp).preservation hm
  rw [hx b] at hex
  cases hex

/-- RV-08: relevant preservation evidence that is INVALID_ASSUMPTIONS (contradictory
approved or used preservation assumptions) blocks the gate, even next to a proof. -/
theorem invalid_preservation_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hm : r.spec.mode ≠ .full) (b sc st : Digest)
    (hb : r.impl.baselineCommit = some b) (hs : r.spec.observationScope = some sc)
    (hst : r.spec.preservationStatement = some st) (pe : PreservationEvidence)
    (hpe : pe ∈ r.preservation) (hmatch : presMatch r b sc pe = true)
    (hbad : presVerdict c r b sc st pe = .invalidAssumptions) : g r ≠ true := by
  intro hp
  obtain ⟨b', sc', st', hb', hs', hst', _, _, hno⟩ := (hg r hp).preservation hm
  rw [hb] at hb'
  rw [hs] at hs'
  rw [hst] at hst'
  cases hb'
  cases hs'
  cases hst'
  exact (hno pe hpe hmatch).2 hbad

theorem unapproved_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hn : r.approval = none) : g r ≠ true := by
  intro hp
  obtain ⟨a, ha, _⟩ := (hg r hp).approved
  rw [hn] at ha
  cases ha

theorem altered_spec_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (a : Approval) (ha : r.approval = some a) (hne : a.spec ≠ r.spec) :
    g r ≠ true := by
  intro hp
  obtain ⟨a', ha', hv⟩ := (hg r hp).approved
  rw [ha] at ha'
  cases ha'
  exact hne hv

theorem duplicate_keys_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hd : ¬ (r.spec.propositions.map PropSpec.key).Nodup) : g r ≠ true :=
  fun hp => hd (hg r hp).wellFormed.1

theorem conflicting_evidence_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (p : PropSpec) (hp : p ∈ r.spec.propositions) (e : ProofEvidence)
    (he : e ∈ r.evidence) (hrel : relevant r p e = true)
    (hbad : evidenceVerdict c r.impl r.spec p e = .refuted ∨
      evidenceVerdict c r.impl r.spec p e = .invalidAssumptions) : g r ≠ true := by
  intro hg'
  have := ((hg r hg').obligations p hp).2 e he hrel
  rcases hbad with h | h
  · exact this.1 h
  · exact this.2 h

theorem stale_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g) (r : Request)
    (p : PropSpec) (hp : p ∈ r.spec.propositions)
    (hstale : ∀ e ∈ r.evidence, e.impl ≠ r.impl) : g r ≠ true := by
  intro hg'
  obtain ⟨⟨e, he, hrel, _⟩, _⟩ := (hg r hg').obligations p hp
  simp only [relevant, Bool.and_eq_true, beq_iff_eq] at hrel
  exact hstale e he hrel.2

/-- RV-09: without a readable compiled artifact the gate rejects. -/
theorem missing_graph_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hn : c.graph r.impl.compiledArtifact = none) : g r ≠ true := by
  intro hp
  obtain ⟨gr, hgr, _⟩ := (hg r hp).closure
  rw [hn] at hgr
  cases hgr

/-- RV-09: a closure that does not match `ImplIdentity.closure` is rejected. -/
theorem closure_mismatch_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request)
    (hmis : ∀ gr, c.graph r.impl.compiledArtifact = some gr →
      Dependency.closureIdentity gr r.closureOrder ≠ some r.impl.closure) : g r ≠ true := by
  intro hp
  obtain ⟨gr, hgr, _, hid⟩ := (hg r hp).closure
  exact hmis gr hgr hid

/-- RV-10: in full mode, omitting an active requirement is rejected. -/
theorem exclusion_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hm : r.spec.mode = .full) (head : Repository.ReqVersion)
    (hh : c.reqStore r.spec.reqCommit r.spec.target = some head) (e : PropSpec)
    (he : e ∈ head.entries) (hout : e ∉ r.spec.propositions) : g r ≠ true := by
  intro hp
  obtain ⟨head', hh', he'⟩ := gate_full_complete c g hg r hp hm
  rw [hh] at hh'
  cases hh'
  exact hout (he' e he)

/-! ## Release gate (I-01, D06, REQ-27, RV-07, RV-11) -/

structure CheckRecord where
  assumption : String × Digest
  snapshot : Digest
  /-- Stored result artifact; read by the trusted `dataCheck`, never a reported flag. -/
  result : Digest
  deriving DecidableEq, Repr

structure ReleaseRequest where
  proof : Request
  /-- Data snapshot read by the run being released. -/
  snapshot : Digest
  /-- Execution context of that run (environment, run id). -/
  context : Digest
  checks : List CheckRecord
  attestations : List Attestation
  deriving DecidableEq, Repr

def checkRel (rr : ReleaseRequest) (a : String × Digest) (k : CheckRecord) : Bool :=
  k.assumption == a && k.snapshot == rr.snapshot

def checkPass (c : Checkers) (a : String × Digest) (k : CheckRecord) : Bool :=
  c.dataCheck k.snapshot a k.result == some true

/-- Attestation bound to the current implementation, snapshot and execution context. -/
def attBound (rr : ReleaseRequest) (a : Attestation) : Bool :=
  a.subject == rr.proof.impl && a.snapshot == rr.snapshot && a.context == rr.context

def residualRel (rr : ReleaseRequest) (name : String) (a : Attestation) : Bool :=
  a.kind == .residual name && attBound rr a

def orgRel (rr : ReleaseRequest) (pol : ReleasePolicy) (a : Attestation) : Bool :=
  a.kind == .orgApproval && pol.approvers.contains a.issuer && attBound rr a

def attPass (c : Checkers) (a : Attestation) : Bool := c.attestation a == some true

def policyOk (c : Checkers) (rr : ReleaseRequest) : Bool :=
  match c.policy rr.proof.spec.target with
  | some pol =>
    pol.residualChecks.all (fun n => confirmedBy rr.attestations (residualRel rr n) (attPass c)) &&
    confirmedBy rr.attestations (orgRel rr pol) (attPass c)
  | none => false

def PolicyValid (c : Checkers) (rr : ReleaseRequest) : Prop :=
  ∃ pol, c.policy rr.proof.spec.target = some pol ∧
    (∀ n ∈ pol.residualChecks, ConfirmedBy rr.attestations (residualRel rr n) (attPass c)) ∧
    ConfirmedBy rr.attestations (orgRel rr pol) (attPass c)

theorem policyOk_iff (c : Checkers) (rr : ReleaseRequest) : policyOk c rr = true ↔ PolicyValid c rr := by
  unfold policyOk PolicyValid
  cases c.policy rr.proof.spec.target <;> simp [List.all_eq_true, confirmedBy_iff]

def releaseGate (c : Checkers) (rr : ReleaseRequest) : Bool :=
  gate c rr.proof &&
    rr.proof.spec.allAssumptions.all (fun a => confirmedBy rr.checks (checkRel rr a) (checkPass c a)) &&
    policyOk c rr

structure ReleaseValid (c : Checkers) (rr : ReleaseRequest) : Prop where
  proofGate : GateValid c rr.proof
  confirmed : ∀ a ∈ rr.proof.spec.allAssumptions,
    ConfirmedBy rr.checks (checkRel rr a) (checkPass c a)
  policy : PolicyValid c rr

/-- N-05: the reference release gate is sound and complete for `ReleaseValid`. -/
theorem releaseGate_iff (c : Checkers) (rr : ReleaseRequest) :
    releaseGate c rr = true ↔ ReleaseValid c rr := by
  simp only [releaseGate, Bool.and_eq_true, List.all_eq_true, gate_iff, confirmedBy_iff,
    policyOk_iff]
  constructor
  · rintro ⟨⟨hg, hc⟩, hp⟩
    exact ⟨hg, hc, hp⟩
  · intro hv
    exact ⟨⟨hv.proofGate, hv.confirmed⟩, hv.policy⟩

theorem releaseGate_sound (c : Checkers) (rr : ReleaseRequest) (h : releaseGate c rr = true) :
    ReleaseValid c rr := (releaseGate_iff c rr).1 h

def ReleaseSound (c : Checkers) (g : ReleaseRequest → Bool) : Prop :=
  ∀ rr, g rr = true → ReleaseValid c rr

/-- Release semantics (RV-08, RV-11): obligations; every approved assumption including
preservation assumptions holds on the released snapshot; every residual check required
by the trusted policy and an authorized organizational approval are attested — as
real-world facts — for the current implementation, snapshot and execution context. -/
theorem releaseGate_semantic_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (g : ReleaseRequest → Bool) (hg : ReleaseSound c g) (rr : ReleaseRequest)
    (h : g rr = true) :
    (∀ p ∈ rr.proof.spec.propositions, σ.holds rr.proof.impl p.statement
      (rr.proof.spec.approvedFor p)) ∧
    (∀ a ∈ rr.proof.spec.allAssumptions, σ.holdsOn rr.snapshot a) ∧
    ∃ pol, c.policy rr.proof.spec.target = some pol ∧
      (∀ n ∈ pol.residualChecks, ∃ att ∈ rr.attestations, att.kind = .residual n ∧
        att.subject = rr.proof.impl ∧ att.snapshot = rr.snapshot ∧ att.context = rr.context ∧
        σ.attested att) ∧
      (∃ att ∈ rr.attestations, att.kind = .orgApproval ∧ att.issuer ∈ pol.approvers ∧
        att.subject = rr.proof.impl ∧ att.snapshot = rr.snapshot ∧ att.context = rr.context ∧
        σ.attested att) := by
  have hv := hg rr h
  refine ⟨fun p hp => ?_, fun a ha => ?_, ?_⟩
  · obtain ⟨⟨e, _, _, hpr⟩, _⟩ := hv.proofGate.obligations p hp
    exact (proved_semantics σ c hc hpr).1
  · obtain ⟨⟨k, _, hrel, hok⟩, _⟩ := hv.confirmed a ha
    simp only [checkRel, checkPass, Bool.and_eq_true, beq_iff_eq] at hrel hok
    rw [← hrel.2]
    exact hc.dataPass _ _ _ hok
  · obtain ⟨pol, hpol, hres, horg⟩ := hv.policy
    refine ⟨pol, hpol, fun n hn => ?_, ?_⟩
    · obtain ⟨⟨att, hatt, hrel, hok⟩, _⟩ := hres n hn
      simp only [residualRel, attBound, attPass, Bool.and_eq_true, beq_iff_eq] at hrel hok
      exact ⟨att, hatt, hrel.1, hrel.2.1.1, hrel.2.1.2, hrel.2.2, hc.attPass _ hok⟩
    · obtain ⟨⟨att, hatt, hrel, hok⟩, _⟩ := horg
      simp only [orgRel, attBound, attPass, Bool.and_eq_true, beq_iff_eq,
        List.contains_iff_mem] at hrel hok
      exact ⟨att, hatt, hrel.1.1, hrel.1.2, hrel.2.1.1, hrel.2.1.2, hrel.2.2, hc.attPass _ hok⟩

/-- RV-07: a failing or unreadable data-check record blocks release. -/
theorem conflicting_check_rejected (c : Checkers) (g : ReleaseRequest → Bool)
    (hg : ReleaseSound c g) (rr : ReleaseRequest) (a : String × Digest)
    (ha : a ∈ rr.proof.spec.allAssumptions) (k : CheckRecord) (hk : k ∈ rr.checks)
    (hrel : checkRel rr a k = true) (hbad : checkPass c a k = false) : g rr ≠ true := by
  intro h
  have := ((hg rr h).confirmed a ha).2 k hk hrel
  rw [hbad] at this
  cases this

/-- RV-08: preservation assumptions must be confirmed on the released snapshot. -/
theorem preservation_assumption_unchecked_rejected (c : Checkers) (g : ReleaseRequest → Bool)
    (hg : ReleaseSound c g) (rr : ReleaseRequest) (a : String × Digest)
    (ha : a ∈ rr.proof.spec.preservationAssumptions)
    (hnone : ∀ k ∈ rr.checks, checkRel rr a k = false) : g rr ≠ true := by
  intro h
  have hmem : a ∈ rr.proof.spec.allAssumptions := by
    simp [SpecIdentity.allAssumptions, ha]
  obtain ⟨⟨k, hk, hrel, _⟩, _⟩ := (hg rr h).confirmed a hmem
  rw [hnone k hk] at hrel
  cases hrel

/-- RV-11: a required residual check without a verified attestation bound to the current
implementation, snapshot and context blocks release. -/
theorem unattested_residual_rejected (c : Checkers) (g : ReleaseRequest → Bool)
    (hg : ReleaseSound c g) (rr : ReleaseRequest) (pol : ReleasePolicy)
    (hpol : c.policy rr.proof.spec.target = some pol) (n : String) (hn : n ∈ pol.residualChecks)
    (hnone : ∀ att ∈ rr.attestations, residualRel rr n att = true → attPass c att = false) :
    g rr ≠ true := by
  intro h
  obtain ⟨pol', hpol', hres, _⟩ := (hg rr h).policy
  rw [hpol] at hpol'
  cases hpol'
  obtain ⟨⟨att, hatt, hrel, hok⟩, _⟩ := hres n hn
  rw [hnone att hatt hrel] at hok
  cases hok

/-- RV-11: without a release policy for the target, release is rejected. -/
theorem missing_policy_rejected (c : Checkers) (g : ReleaseRequest → Bool)
    (hg : ReleaseSound c g) (rr : ReleaseRequest) (hn : c.policy rr.proof.spec.target = none) :
    g rr ≠ true := by
  intro h
  obtain ⟨pol, hpol, _⟩ := (hg rr h).policy
  rw [hn] at hpol
  cases hpol

/-! ## CI gate selection (I-05) -/

inductive GateSelection where
  | proof
  | release
  deriving DecidableEq, Repr

def ciDecision (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest) : Bool :=
  match sel with
  | .proof => gate c rr.proof
  | .release => releaseGate c rr

theorem ciDecision_sound (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (h : ciDecision c sel rr = true) :
    (sel = .proof → GateValid c rr.proof) ∧ (sel = .release → ReleaseValid c rr) := by
  cases sel with
  | proof => exact And.intro (fun _ => gate_sound c _ h) (fun h' => nomatch h')
  | release => exact And.intro (fun h' => nomatch h') (fun _ => releaseGate_sound c _ h)

/-- Separate report channels (REQ-16, REQ-27, REQ-41, Q-10, I-05). -/
structure ObligationReport where
  key : String × ObligationKind
  verdict : Verdict
  kernelChecked : Bool
  approvedSat : SatResult
  usedSat : SatResult
  deriving Repr

structure Report where
  mode : Mode
  obligations : List ObligationReport
  preservation : Option Verdict
  dataChecks : List CheckRecord
  attestations : List Attestation
  selection : GateSelection
  proofGate : Bool
  releaseGate : Option Bool
  deriving Repr

end Flowtract.V05

-- ===== frozen copy of formal/Flowtract/Pipeline.lean at 145e4b55b4a5c7f0db9262949c48a05bfba31eb0 =====

/-!
# Flowtract.Pipeline — from implementation identity to pipeline semantics (N-02, RV-09)

* `RunDag`: composed semantics of a dependency closure executed in its topological
  order. Each node reads the current database and writes its output under its own name.
  An incremental node that reads its own name sees the **previous state** of its target
  (RV-06 state reference) because the write happens after the read. A failing or
  diverging node aborts the run (no partial result is observable).
* `pipelineNodes`: the closure recorded in `ImplIdentity.closure` (node names and
  compiled-SQL digests, bound to the checked compiled graph by the gate, RV-09) mapped
  to resolved queries by a trusted `Resolver` (GoogleSQL resolution of the compiled
  SQL; external obligation).
* `implSemantics`: the source semantics of the implementation identity for a target.
* `runDag_lower` / `dagLowering_sound`: lowering every node preserves the composed
  semantics (proved from `Sql.lowerQ_sound`).
* `runDag_mono`: node-level conformance implies pipeline-level conformance.
* `pipelineInterp`: an `Interp` whose `holds` is correctness of exactly this semantics,
  so `Gate.gate_semantic_sound` speaks about the pipeline denoted by the identity.
-/

namespace Flowtract.V05.Pipeline

open Flowtract.Sql

def setTable (db : Database) (n : String) (t : Table) : Database :=
  fun x => if x = n then some t else db x

inductive RunDag {α : Type} (sem : α → Semantics Database Table) :
    List (String × α) → Database → Outcome Database → Prop
  | nil (db : Database) : RunDag sem [] db (.success db)
  | step {n : String} {a : α} {rest : List (String × α)} {db : Database} {t : Table}
      {o : Outcome Database} :
      sem a db (.success t) → RunDag sem rest (setTable db n t) o → RunDag sem ((n, a) :: rest) db o
  | fail {n : String} {a : α} {rest : List (String × α)} {db : Database} :
      sem a db .failure → RunDag sem ((n, a) :: rest) db .failure
  | diverge {n : String} {a : α} {rest : List (String × α)} {db : Database} :
      sem a db .divergence → RunDag sem ((n, a) :: rest) db .divergence

/-- Observable result for a target table. -/
def output (target : String) : Outcome Database → Outcome Table
  | .success db =>
    match db target with
    | some t => .success t
    | none => .failure
  | .failure => .failure
  | .divergence => .divergence

def dagSem {α : Type} (sem : α → Semantics Database Table) (nodes : List (String × α))
    (target : String) : Semantics Database Table :=
  fun db o => ∃ o', RunDag sem nodes db o' ∧ output target o' = o

def lowerDag : List (String × Query) → Option (List (String × IR.Plan))
  | [] => some []
  | (n, q) :: rest =>
    match lowerQ q, lowerDag rest with
    | some p, some ps => some ((n, p) :: ps)
    | _, _ => none

theorem runDag_lower (fnSem : FnSem) :
    ∀ (nodes : List (String × Query)) (plans : List (String × IR.Plan)),
      lowerDag nodes = some plans →
      ∀ db o, RunDag (srcSem fnSem) nodes db o ↔ RunDag IR.irSem plans db o
  | [], plans, h, db, o => by
    simp only [lowerDag, Option.some.injEq] at h
    subst h
    constructor <;> intro hr <;> cases hr <;> exact .nil _
  | (n, q) :: rest, plans, h, db, o => by
    cases hq : lowerQ q with
    | none => simp [lowerDag, hq] at h
    | some p =>
      cases hr : lowerDag rest with
      | none => simp [lowerDag, hq, hr] at h
      | some ps =>
        simp only [lowerDag, hq, hr, Option.some.injEq] at h
        subst h
        have hs := lowerQ_sound fnSem q p hq
        have ih := runDag_lower fnSem rest ps hr
        constructor
        · intro hrun
          cases hrun with
          | step hsem hrest => exact .step ((hs _ _).1 hsem) ((ih _ _).1 hrest)
          | fail hsem => exact .fail ((hs _ _).1 hsem)
          | diverge hsem => exact .diverge ((hs _ _).1 hsem)
        · intro hrun
          cases hrun with
          | step hsem hrest => exact .step ((hs _ _).2 hsem) ((ih _ _).2 hrest)
          | fail hsem => exact .fail ((hs _ _).2 hsem)
          | diverge hsem => exact .diverge ((hs _ _).2 hsem)

/-- Composition preserves the lowering theorem: the IR pipeline has exactly the
outcomes of the source pipeline. -/
theorem dagLowering_sound (fnSem : FnSem) (nodes : List (String × Query))
    (plans : List (String × IR.Plan)) (h : lowerDag nodes = some plans) (target : String) :
    ∀ db o, dagSem (srcSem fnSem) nodes target db o ↔ dagSem IR.irSem plans target db o := by
  intro db o
  constructor
  · rintro ⟨o', hr, ho⟩
    exact ⟨o', (runDag_lower fnSem nodes plans h db o').1 hr, ho⟩
  · rintro ⟨o', hr, ho⟩
    exact ⟨o', (runDag_lower fnSem nodes plans h db o').2 hr, ho⟩

/-- Node-level conformance lifts to pipeline-level conformance. -/
theorem runDag_mono {α : Type} {s₁ s₂ : α → Semantics Database Table}
    (h : ∀ a db o, s₁ a db o → s₂ a db o) :
    ∀ {nodes : List (String × α)} {db : Database} {o : Outcome Database},
      RunDag s₁ nodes db o → RunDag s₂ nodes db o := by
  intro nodes db o hr
  induction hr with
  | nil db => exact .nil db
  | step hsem _ ih => exact .step (h _ _ _ hsem) ih
  | fail hsem => exact .fail (h _ _ _ hsem)
  | diverge hsem => exact .diverge (h _ _ _ hsem)

/-! ## From implementation identity to semantics -/

/-- Trusted resolution of compiled SQL (by digest) to a resolved query. -/
structure Resolver where
  query : Digest → Option Query

def pipelineNodes (res : Resolver) (i : ImplIdentity) : Option (List (String × Query)) :=
  i.closure.mapM fun nd => (res.query nd.2).map fun q => (nd.1, q)

def implSemantics (fnSem : FnSem) (res : Resolver) (i : ImplIdentity) (target : String) :
    Option (Semantics Database Table) :=
  (pipelineNodes res i).map fun nodes => dagSem (srcSem fnSem) nodes target

/-- The meaning of a statement for an implementation identity: correctness of the
pipeline denoted by that identity. Assumptions are predicates on input databases; an
assumption set is their conjunction. Unresolvable identities make every statement false
(fail closed). -/
def pipelineInterp (fnSem : FnSem) (res : Resolver) (target : String)
    (assumption : String × Digest → Database → Prop)
    (post : Digest → Database → Table → Prop) (requireSuccess : Digest → Bool)
    (baselineSem : Digest → Option (Semantics Database Table)) (obs : Digest → Table → Table)
    (exact : ImplIdentity → Digest → Prop) (holdsOn : Digest → (String × Digest) → Prop)
    (attested : Attestation → Prop) : Interp where
  holds i st as := ∃ sem, implSemantics fnSem res i target = some sem ∧
    Correct sem ⟨fun x => ∀ a ∈ as, assumption a x, post st, requireSuccess st⟩
  sat _ as := ∃ x, ∀ a ∈ as, assumption a x
  weaken := by
    intro i st a b hab ⟨sem, hsem, hc⟩
    exact ⟨sem, hsem, correct_of_stronger_assumptions
      (c := ⟨fun x => ∀ y ∈ a, assumption y x, post st, requireSuccess st⟩)
      (fun x hx y hy => hx y (hab y hy)) rfl rfl hc⟩
  preservedModel i b sc _ as := ∃ sem old, implSemantics fnSem res i target = some sem ∧
    baselineSem b = some old ∧
    Preserves (fun x => ∀ a ∈ as, assumption a x) old (obs sc) sem (obs sc)
  presWeaken := by
    intro i b sc st a a' hab ⟨sem, old, hs, ho, hp⟩
    exact ⟨sem, old, hs, ho, fun x hx => hp x (fun y hy => hx y (hab y hy))⟩
  exact := exact
  holdsOn := holdsOn
  attested := attested

/-! ## Examples -/

def qStg : Query := { source := "raw", select := [.col 0], filter := Cond.not (Cond.isNull (Expr.col 1)) }
def qMart : Query := { source := "stg", select := [.col 0], filter := .const .T }

def res₀ : Resolver := ⟨fun d => if d = "h0" then some qStg else if d = "h1" then some qMart else none⟩

def impl₀ : ImplIdentity :=
  { implCommit := "c1", compiledArtifact := "art", baselineCommit := none,
    closure := [("stg", "h0"), ("mart", "h1")], configuration := "cfg",
    semanticsVersion := "sem", toolVersions := [] }

/-- The identity resolves to a two-node pipeline in closure order. -/
example : pipelineNodes res₀ impl₀ = some [("stg", qStg), ("mart", qMart)] := by decide

/-- An identity whose closure mentions unresolvable SQL has no semantics (fail closed). -/
example : pipelineNodes res₀ { impl₀ with closure := [("stg", "hX")] } = none := by decide

/-- Every node of the example lowers, so the IR pipeline has the same outcomes. -/
example : (lowerDag [("stg", qStg), ("mart", qMart)]).isSome = true := by decide

end Flowtract.V05.Pipeline
