import Flowtract.Effects
import Flowtract.Equivalence
import Flowtract.Reach

/-!
# Flowtract.Assist — the work interface for external AI

Flowtract calls no AI. An external AI — any product, any model — operates Flowtract
through the command line; usability for AI is the job of the machine-readable command
line. This module fixes the **contract** of that work: what goes in, what comes out, and
how a product is checked. The JSON schema and the wording of instructions are settled
with the product; they are renderings of the structures here.

**The Lean specification is the only source of truth of a requirement.** What a person
wants is told to the AI in conversation, in whatever form; Flowtract takes no
natural-language requirement text, keeps none, and does not manage how a requirement is
arrived at. The AI writes Lean; purpose and background may go into documentation
comments.

## Two stages

1. **Authoring a requirement** (`Work.formalize`, `Work.amend`). A **new** requirement is
   written for a target, without any existing requirement, pipeline or verification
   request (`formalize_package`). **Amending** takes, in addition, the current
   requirement and the definitions it depends on, transitively, with their bodies
   (`amend_gives_current`). The product is a requirement draft; its check
   (`draftProblems`) is **structural**: well-formed, unique keys, about the target,
   statements and assumptions defined in the library. It needs no pipeline and no proof
   (`draftProblems_nil_iff`).
2. **Formal verification** (`Work.prove`, `Work.preserve`). It is about one pipeline and
   the current specification — or, for an equivalence verification, about an old and a
   new version of a pipeline and the stated equivalence specification.

The first stage never replaces the second: a draft that passes its check is not
verified. The converse holds: a requirement whose verification is established has no
draft problem (`verified_draft_ok`).
Checking writes nothing (`Effects.answer_operations_write_nothing`), and no operation
writes into the directory of the specification (`Effects.inputs_not_written`): a draft
becomes the current requirement only when the people who own it put it there.

## What the work needs

Work cannot be done from digests. A package carries, for everything it names, the
**content**: the Lean text of every definition, statement and assumption (`Material`),
the Lean code obtained from the compiled SQL of every node of the closure (`NodeInput`),
every generated goal as Lean text (`GoalInput`) — for the propositions of the
specification or, in an equivalence verification, for the preservation statement — and
the library modules that may be imported.

**Dependencies are followed to the end, and missing information is not "none".** The
definitions a requirement depends on are found with the traversal the catalog uses
(`Reach.reach`). If the dependencies of a statement cannot be determined — the
information is not available, or the bound was reached — the statement is listed in
`Package.undetermined`; it is not treated as having no dependencies
(`requirement_dependencies`).

Whatever is missing is listed, machine-readably, in `Package.unavailable`: a text, a
goal, a node, or the dependencies of a statement. A package is `usable` only if nothing
is (`usable_iff`). A digest alone never counts as available.

A proof product — for a proposition (`Product.proof`) or for the preservation statement
of an equivalence verification (`Product.preservation`) — is checked by the checks of the
verification (`diagnose_nil_iff`).
What is reported for a rejected one is concrete (`Diagnostic`): the goal that was
expected and the one declared, what the checkers observed, the verdict, and — as
information that decides nothing — the messages of the elaborator and the kernel.
`Work.repair` gives the product back together with these (`repair_package`).

## Guaranteed

* **Deterministic and current.** `package` is a function of the tool and the work; it
  carries the tool and semantics versions and the support table of exactly that tool
  (`package_current`).
* **Products are untrusted input.** A product is accepted by its check, never because of
  who or what produced it (`diagnose_nil_iff`, `exit_check`).
* **A proof cannot change what is to be proved** (`proof_keeps_requirement`).

## How a requirement is written

The rules of authoring (`taskDirectives` of `formalize` and `amend`) carry the writing
conventions to whatever AI does the work: say what must hold as a sentence, keep
requirement and conditions apart and match conditions with statements, connect the
requirement to the written purpose, goal and means, explain definitions and variables,
and read the texts against the statements. These are rules of the work, not checks:
the draft check stays structural (`draftProblems_nil_iff`), no verification reads them, and
whether they were followed well is listed under `notJudged`.

**Not established by proof.** That an AI understands the rendered instruction and
follows it; whether the requirement it wrote is the right one, whether a requirement is
missing, and whether a proposition says what was intended. People judge that with the
catalog. That the content rendered for a digest or a goal is the content it stands for
is an obligation of the product implementation.
-/

namespace Flowtract.Assist

open Flowtract Flowtract.Cli Flowtract.Review Flowtract.Sql

/-! ## Products -/

/-- A requirement: a specification written in Lean.

意味: 一つの対象についての要件。Lean で書かれた仕様（命題と前提の一式）からなる。

例: 対象テーブル `sales_daily` の要件（命題 3 件、共通の前提 1 件）。 -/
structure Requirement where
  /-- 意味: 要件の仕様（対象、仕様の本文の識別子、命題の一覧、前提）。 -/
  spec : SpecIdentity
  deriving DecidableEq, Repr

inductive ProductKind where
  /-- A requirement draft. -/
  | requirement
  /-- Proof evidence: for a proposition of the specification or for the preservation
  statement of an equivalence verification. -/
  | proof
  deriving DecidableEq, Repr

/-- 意味: 外部の AI や人が作って Flowtract に検査させる成果物。要件（の下書き）、命題の証明の
証拠、等価性検証の保存の証明の証拠のいずれか。

例: 対象テーブル `sales_daily` の要件の下書き。あるいは、要件 `REQ-SALES-01` の事後条件の
証明の証拠。 -/
inductive Product where
  | requirement (d : Requirement)
  | proof (ev : ProofEvidence)
  /-- Evidence for the preservation statement of an equivalence verification. -/
  | preservation (ev : PreservationEvidence)
  deriving DecidableEq, Repr

def Product.kind : Product → ProductKind
  | .requirement _ => .requirement
  | .proof _ => .proof
  | .preservation _ => .proof

/-- The directory, below the output directory, a product is written to. -/
def ProductKind.destination : ProductKind → String
  | .requirement => "requirement"
  | .proof => "proof"

/-- The structures of the specification a product must be an instance of; the
machine-readable schema is generated from them. -/
def ProductKind.schema : ProductKind → List Lean.Name
  | .requirement => [``SpecIdentity]
  | .proof => [``ProofEvidence, ``PreservationEvidence]

/-- Destinations are plain names: a product is written inside the output directory. -/
theorem destination_safe (k : ProductKind) : Effects.safeName k.destination = true := by
  cases k <;> decide

/-! ## Stage 1: the structural check of a requirement draft -/

/-- The statement of a proposition is defined in the library, as a requirement on the
target. -/
def statementDefined (c : Checkers) (target : String) (p : PropSpec) : Bool :=
  match c.lib.req p.statement with
  | some rd => rd.target == target
  | none => false

theorem statementDefined_iff (c : Checkers) (target : String) (p : PropSpec) :
    statementDefined c target p = true ↔
      ∃ rd, c.lib.req p.statement = some rd ∧ rd.target = target := by
  unfold statementDefined
  cases c.lib.req p.statement <;> simp

inductive DraftProblem where
  /-- Obligation keys are not unique, or an assumption identifier has two contents. -/
  | notWellFormed
  /-- The specification is not about the target that was named. -/
  | wrongTarget
  /-- A specification without any proposition. -/
  | noProposition
  /-- A stated assumption has no definition in the library. -/
  | assumptionUndefined (a : String × Digest)
  /-- The statement is not defined in the library as a requirement on the target. -/
  | statementUndefined (key : String × ObligationKind)
  deriving DecidableEq, Repr

/-- **The problems of a requirement draft.** The check uses the draft, the name of the
target and the Lean library — and nothing else: no pipeline, no proof of a proposition.

意味: 要件の下書きについて見つかった構造上の問題の一覧。仕様の形が整っていない、指定した
対象と違う、命題が一つもない、前提の定義がライブラリにない、命題の内容がその対象の要件として
ライブラリに定義されていない、を調べる。パイプラインと証明は使わない。

例: 対象 `sales_daily` を指定したのに仕様の対象が `orders_daily` である下書きでは、「対象が
違う」が挙がる。 -/
def draftProblems (c : Checkers) (target : String) (d : Requirement) : List DraftProblem :=
  (if d.spec.WellFormed then [] else [.notWellFormed]) ++
  (if d.spec.target = target then [] else [.wrongTarget]) ++
  (if d.spec.propositions = [] then [.noProposition] else []) ++
  (d.spec.allAssumptions.filter fun a => (c.lib.assume a).isNone).map .assumptionUndefined ++
  (d.spec.propositions.filter fun p => !statementDefined c target p).map
    fun p => .statementUndefined p.key

/-- What it means that a draft is structurally sound.

意味: 要件の下書きが構造的に健全であること。仕様の形が整っており、指定した対象についての
もので、命題が空でなく、前提と命題の内容がすべてライブラリに定義されていること。

例: 対象 `sales_daily` の下書きで、命題 3 件の内容がどれも `sales_daily` の要件として
ライブラリに定義されているもの。 -/
structure DraftOk (c : Checkers) (target : String) (d : Requirement) : Prop where
  wellFormed : d.spec.WellFormed
  target : d.spec.target = target
  nonempty : d.spec.propositions ≠ []
  assumptions : ∀ a ∈ d.spec.allAssumptions, ∃ x, c.lib.assume a = some x
  statements : ∀ p ∈ d.spec.propositions,
    ∃ rd, c.lib.req p.statement = some rd ∧ rd.target = d.spec.target

/-- **作成段階の検査が問題を報告しないのは、下書きが構造的に健全なとき、そのときに
限る。** この検査は、パイプラインも証明も必要としない。

変数:
* `c` — 検査に使う検査の一式（要件のライブラリを含む）。例: 製品が実装する検査の一式
* `target` — 下書きを書いた対象として指定された名前。例: `sales_daily`
* `d` — 検査される要件の下書き。例: `sales_daily` について命題 3 件を書いた下書き -/
theorem draftProblems_nil_iff (c : Checkers) (target : String) (d : Requirement) :
    draftProblems c target d = [] ↔ DraftOk c target d := by
  simp only [draftProblems, List.append_eq_nil_iff, List.map_eq_nil_iff,
    List.filter_eq_nil_iff]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h6⟩
    refine ⟨?_, ?_, ?_, fun a ha => ?_, fun p hp => ?_⟩
    · by_cases hw : d.spec.WellFormed
      · exact hw
      · simp [hw] at h1
    · by_cases ht : d.spec.target = target
      · exact ht
      · simp [ht] at h2
    · intro hp
      simp [hp] at h3
    · cases hx : c.lib.assume a with
      | none => exact absurd (h5 a ha) (by simp [hx])
      | some x => exact ⟨x, rfl⟩
    · have := h6 p hp
      have ht : d.spec.target = target := by
        by_cases ht : d.spec.target = target
        · exact ht
        · simp [ht] at h2
      rw [ht]
      exact (statementDefined_iff c target p).1 (by simpa using this)
  · intro h
    refine ⟨⟨⟨⟨by simp [h.wellFormed], by simp [h.target]⟩, by simp [h.nonempty]⟩,
      fun a ha => ?_⟩, fun p hp => ?_⟩
    · obtain ⟨x, hx⟩ := h.assumptions a ha
      simp [hx]
    · have := h.statements p hp
      rw [h.target] at this
      simp [(statementDefined_iff c target p).2 this]

/-- **Verification implies the structural check**: a requirement whose verification is
established has no draft problem. The converse does not hold — the verification also
needs an implementation and proofs. -/
theorem verified_draft_ok (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (h : g r = true) : draftProblems c r.target ⟨r.spec⟩ = [] := by
  have hv := hg r h
  refine (draftProblems_nil_iff c r.target _).2
    ⟨hv.wellFormed, hv.target, hv.nonempty, hv.types.2, fun p hp => ?_⟩
  obtain ⟨rd, hrd, ht, _⟩ := hv.types.1 p hp
  exact ⟨rd, hrd, ht⟩

/-! ## Stage 2: the check of proof products -/

/-- What a product is checked against.

意味: 成果物を何に照らして検査するか。対象の名前だけ（要件の下書きの検査）、パイプラインと
その現在の仕様を指す要件検証の依頼、新旧二つの版を指す等価性検証の依頼、のいずれか。

例: 対象 `sales_daily` だけを指定した下書きの検査。あるいは、`sales_daily` の実装の版 v12 に
ついての検証の依頼に照らした証明の検査。 -/
inductive Subject where
  /-- A requirement draft for a target; nothing else is known or needed. -/
  | draft (target : String)
  /-- A pipeline and its current specification. -/
  | pipeline (r : Request)
  /-- An old and a new version of a pipeline and the stated equivalence specification. -/
  | equivalence (q : EquivRequest)

inductive Diagnostic where
  | draft (p : DraftProblem)
  /-- A proof product was given without a pipeline: there is no goal to check it
  against. -/
  | pipelineNeeded
  /-- The evidence was not produced for this specification text and these tools. -/
  | foreignProvenance
  /-- The specification has no proposition with the key of the evidence. -/
  | noSuchProposition (key : String × ObligationKind)
  /-- The product is not of the kind the subject is about: evidence for a proposition
  given to an equivalence verification, or preservation evidence given to a requirement
  verification. -/
  | wrongSubject
  /-- The evidence does not establish the goal: the goal generated for the assumptions
  the evidence uses, the goal it declares, what the checkers observed, and the verdict. -/
  | notProved (expected declared : Goal) (observed : Observation) (verdict : Verdict)
  deriving DecidableEq, Repr

/-- The assumptions a proof artifact says it uses. -/
def usedOf : Artifact → AssumptionSet
  | .proof _ used => used
  | _ => []

/-- The problems of evidence for one proposition. The verdict is the one the verification
report uses for the proposition (`requirementVerdict`): a proof about an implementation
that is not the checked closure of the compiled artifact, that lies outside the supported
range, or for a statement that is not defined for the target, is not accepted. -/
def proofProblems (c : Checkers) (r : Request) (ev : ProofEvidence) : List Diagnostic :=
  (if ev.binding = genBinding r.spec r.impl then [] else [.foreignProvenance]) ++
  (if (r.spec.propositions.filter fun p => p.key == ev.key).isEmpty
    then [.noSuchProposition ev.key] else []) ++
  ((r.spec.propositions.filter fun p => p.key == ev.key).filter fun p =>
      requirementVerdict c r p ev != .proved).map fun p =>
    .notProved (genGoal r.spec r.impl.version p (usedOf ev.artifact)) ev.goal
      (observeWith c (r.spec.statedFor p) (genGoal r.spec r.impl.version p) ev.goal
        ev.artifact ev.statedSat ev.usedSat)
      (requirementVerdict c r p ev)

/-- The problems of evidence for the preservation statement of an equivalence
verification. -/
def preservationProblems (c : Checkers) (q : EquivRequest) (ev : PreservationEvidence) :
    List Diagnostic :=
  (if ev.binding = genEquivBinding q.spec q.toolVersions then [] else [.foreignProvenance]) ++
  if presVerdict c q.spec q.new q.old ev = .proved then []
  else [.notProved (genPresGoal q.spec q.new q.old (usedOf ev.artifact)) ev.goal
    (observeWith c q.spec.assumptions (genPresGoal q.spec q.new q.old)
      ev.goal ev.artifact ev.statedSat ev.usedSat)
    (presVerdict c q.spec q.new q.old ev)]

/-- **The problems of a product**, machine-readable.

意味: 成果物の検査で見つかった問題の一覧（機械可読）。要件の下書きなら構造上の問題、証明の
証拠なら、この依頼のものでない、該当する命題がない、証明が成立していない、などを挙げる。
パイプラインなしに証明の証拠を出した場合は「パイプラインが必要」を、依頼の種類と証拠の種類が
合わない場合は「照らす相手が違う」を挙げる。

例: 別の仕様の本文に対して作られた証明の証拠を出すと、「この依頼のものでない」が挙がる。 -/
def diagnose (c : Checkers) : Subject → Product → List Diagnostic
  | .draft target, .requirement d => (draftProblems c target d).map .draft
  | .pipeline r, .requirement d => (draftProblems c r.target d).map .draft
  | .equivalence _, .requirement _ => [.wrongSubject]
  | .draft _, .proof _ => [.pipelineNeeded]
  | .draft _, .preservation _ => [.pipelineNeeded]
  | .pipeline r, .proof ev => proofProblems c r ev
  | .pipeline _, .preservation _ => [.wrongSubject]
  | .equivalence _, .proof _ => [.wrongSubject]
  | .equivalence q, .preservation ev => preservationProblems c q ev

/-- What it means that a product is acceptable.

意味: 成果物が受け入れられるものであること。要件の下書きなら構造的に健全であること。証明の
証拠なら、この依頼の仕様と実装に結び付いており、該当する命題があり、その命題について、検証の
報告が使う判定（`requirementVerdict`）が「証明済み」であること。実装の版が検査済みでない、
対応範囲外である、命題の文が対象テーブルに合わない、のいずれかなら受け入れられない。保存の証明の証拠なら、等価性検証の依頼に結び付いており、生成された
保存の目標について判定が「証明済み」であること。パイプラインなしの証明の証拠、依頼の種類に
合わない成果物は受け入れられない。

例: `sales_daily` の検証の依頼に結び付いた、要件 `REQ-SALES-01` の事後条件の証明で、検査の
結果が「証明済み」のもの。 -/
def Acceptable (c : Checkers) : Subject → Product → Prop
  | .draft target, .requirement d => DraftOk c target d
  | .pipeline r, .requirement d => DraftOk c r.target d
  | .equivalence _, .requirement _ => False
  | .draft _, .proof _ => False
  | .draft _, .preservation _ => False
  | .pipeline r, .proof ev =>
    ev.binding = genBinding r.spec r.impl ∧
    (∃ p ∈ r.spec.propositions, p.key = ev.key) ∧
    ∀ p ∈ r.spec.propositions, p.key = ev.key →
      requirementVerdict c r p ev = .proved
  | .pipeline _, .preservation _ => False
  | .equivalence _, .proof _ => False
  | .equivalence q, .preservation ev =>
    ev.binding = genEquivBinding q.spec q.toolVersions ∧
      presVerdict c q.spec q.new q.old ev = .proved

theorem proofProblems_nil_iff (c : Checkers) (r : Request) (ev : ProofEvidence) :
    proofProblems c r ev = [] ↔ Acceptable c (.pipeline r) (.proof ev) := by
  simp only [proofProblems, Acceptable, List.append_eq_nil_iff, List.map_eq_nil_iff,
    List.filter_eq_nil_iff, List.mem_filter, beq_iff_eq, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, fun p hp hk => ?_⟩
    · by_cases hb : ev.binding = genBinding r.spec r.impl
      · exact hb
      · simp [hb] at h1
    · cases hf : r.spec.propositions.filter (fun p => p.key == ev.key) with
      | nil => simp [hf] at h2
      | cons q qs =>
        have hq : q ∈ r.spec.propositions.filter (fun p => p.key == ev.key) := by simp [hf]
        simp only [List.mem_filter, beq_iff_eq] at hq
        exact ⟨q, hq.1, hq.2⟩
    · have := h3 p ⟨hp, hk⟩
      simpa using this
  · rintro ⟨hb, ⟨q, hq, hk⟩, hall⟩
    refine ⟨by simp [hb], ?_, fun p hp => by simp [hall p hp.1 hp.2]⟩
    have hq' : q ∈ r.spec.propositions.filter (fun p => p.key == ev.key) := by
      simp [hq, hk]
    cases hf : r.spec.propositions.filter (fun p => p.key == ev.key) with
    | nil => rw [hf] at hq'; cases hq'
    | cons _ _ => simp

theorem preservationProblems_nil_iff (c : Checkers) (q : EquivRequest)
    (ev : PreservationEvidence) :
    preservationProblems c q ev = [] ↔ Acceptable c (.equivalence q) (.preservation ev) := by
  simp only [preservationProblems, Acceptable, List.append_eq_nil_iff]
  refine and_congr ?_ ?_
  · by_cases hb : ev.binding = genEquivBinding q.spec q.toolVersions <;> simp [hb]
  · by_cases hv : presVerdict c q.spec q.new q.old ev = .proved <;> simp [hv]

/-- **No problem is reported exactly for acceptable products.** A requirement draft must
be structurally sound; a proof must be for this run, for a proposition of the
specification, and pass the kernel check, the audit and the checks of its assumptions; a
preservation proof must do so for the generated preservation goal. Nothing depends on who
made the product.

変数:
* `c` — 検査に使う検査の一式。例: 製品が実装する検査の一式
* `s` — 成果物を何に照らして検査するか。例: `sales_daily` の実装の版 v12 についての検証の依頼
* `p` — 検査される成果物。例: 要件 `REQ-SALES-01` の事後条件の証明の証拠 -/
theorem diagnose_nil_iff (c : Checkers) (s : Subject) (p : Product) :
    diagnose c s p = [] ↔ Acceptable c s p := by
  cases s with
  | draft target =>
    cases p with
    | requirement d =>
      simp only [diagnose, Acceptable, List.map_eq_nil_iff, draftProblems_nil_iff]
    | proof ev => simp [diagnose, Acceptable]
    | preservation ev => simp [diagnose, Acceptable]
  | pipeline r =>
    cases p with
    | requirement d =>
      simp only [diagnose, Acceptable, List.map_eq_nil_iff, draftProblems_nil_iff]
    | proof ev => exact proofProblems_nil_iff c r ev
    | preservation ev => simp [diagnose, Acceptable]
  | equivalence q =>
    cases p with
    | requirement d => simp [diagnose, Acceptable]
    | proof ev => simp [diagnose, Acceptable]
    | preservation ev => exact preservationProblems_nil_iff c q ev

/-- **An accepted proof is evidence the verification counts.** It is bound to the run, and
for its proposition the verification takes place inside the formalized semantics — the
implementation version is checked and supported, the closure translates, the statement is
typed for the target — and the verdict of the evidence is "proved".

変数:
* `c` — 判定に使う検査の一式。例: 製品が実装する検査の一式
* `r` — 検証の依頼。例: 対象テーブル `sales_daily`、実装の版 v12 の検証の依頼
* `ev` — 検査を受ける証明の証拠。例: 要件 `REQ-SALES-01` の事後条件の証明
* `p` — その証拠が対応する仕様の命題。例: 要件 `REQ-SALES-01` の事後条件 -/
theorem accepted_proof_counts (c : Checkers) (r : Request) (ev : ProofEvidence)
    (h : diagnose c (.pipeline r) (.proof ev) = []) :
    ev.binding = genBinding r.spec r.impl ∧
    ∃ p ∈ r.spec.propositions, p.key = ev.key ∧
      VersionValid c r.spec.target r.impl.version r.closureOrder ∧
      closureStatus c r.impl.version = .supported ∧ ReqTypeValid c r p ∧
      evidenceVerdict c r.spec r.impl.version p ev = .proved := by
  obtain ⟨hb, ⟨p, hp, hk⟩, hall⟩ := (diagnose_nil_iff c (.pipeline r) (.proof ev)).1 h
  obtain ⟨hg, heq⟩ := requirementVerdict_decisive c r p ev (Or.inl (hall p hp hk))
  obtain ⟨hv, hs, ht⟩ := (propositionGate_none_iff c r p).1 hg
  exact ⟨hb, p, hp, hk, hv, hs, ht, heq ▸ hall p hp hk⟩

/-- **An accepted proof makes its proposition "proved" in the verification report**, once
it is among the evidence of the request, unless the request also carries a validated
counterexample or a contradiction of assumptions for that proposition (then the reason
"conflicting evidence" is reported). A product that `check` accepts is never one the
verification silently does not count.

変数:
* `c` — 判定に使う検査の一式。例: 製品が実装する検査の一式
* `r` — 検証の依頼。例: 対象テーブル `sales_daily`、実装の版 v12 の検証の依頼
* `ev` — 検査を通り、依頼の証拠に含まれる証明の証拠。例: 要件 `REQ-SALES-01` の事後条件の証明
* `p` — その証拠が対応する仕様の命題。例: 要件 `REQ-SALES-01` の事後条件 -/
theorem accepted_proof_row (c : Checkers) (r : Request) (ev : ProofEvidence)
    (h : diagnose c (.pipeline r) (.proof ev) = []) (hmem : ev ∈ r.evidence) :
    ∃ p ∈ r.spec.propositions, p.key = ev.key ∧
      (rowResult c r p = .proved ∨ .conflictingEvidence ∈ rowReasons c r p) := by
  obtain ⟨_, ⟨p, hp, hk⟩, hall⟩ := (diagnose_nil_iff c (.pipeline r) (.proof ev)).1 h
  obtain ⟨hg, heq⟩ := requirementVerdict_decisive c r p ev (Or.inl (hall p hp hk))
  have hpr : HasVerdict c r p .proved := ⟨ev, hmem, hk.symm, heq ▸ hall p hp hk⟩
  refine ⟨p, hp, hk, ?_⟩
  by_cases hconf : HasVerdict c r p .refuted ∨ HasVerdict c r p .invalidAssumptions
  · exact Or.inr ((rowReasons_conflicting_iff c r p).2 ⟨hg, hpr, hconf⟩)
  · exact Or.inl ((rowResult_proved_gate c r p).2
      ⟨hg, hpr, fun h => hconf (Or.inl h), fun h => hconf (Or.inr h)⟩)

/-- The result of checking a product. -/
structure CheckResult where
  problems : List Diagnostic
  /-- Output of the elaborator and the kernel for the product (positions, unsolved goals,
  errors): information for the correction. It decides nothing. -/
  messages : List String

/-- **Checking a product.** `messages` is what the tools printed. -/
def check (c : Checkers) (messages : Product → List String) (s : Subject) (p : Product) :
    CheckResult :=
  ⟨diagnose c s p, messages p⟩

/-- The outcome of checking a product.

意味: 成果物を検査した操作の結果。見つかった問題の件数を伴う「検査した」という結果になる。
ツールが出力したメッセージは件数に影響しない。

例: 問題が 2 件見つかった下書きの検査では、「検査した（問題 2 件）」。 -/
def checkOutcome (c : Checkers) (messages : Product → List String) (s : Subject)
    (p : Product) : Cli.Outcome :=
  .checked (check c messages s p).problems.length

/-- **The check exits with 0 exactly for acceptable products** — whatever the tools
printed.

変数:
* `c` — 検査に使う検査の一式。例: 製品が実装する検査の一式
* `messages` — 成果物ごとに、ツール（Lean の解釈と検査）が出力したメッセージ。例: 未解決の証明目標の位置を示すエラーメッセージ
* `s` — 成果物を何に照らして検査するか。例: 対象 `sales_daily` だけを指定した下書きの検査
* `p` — 検査される成果物。例: `sales_daily` の要件の下書き -/
theorem exit_check (c : Checkers) (messages : Product → List String) (s : Subject)
    (p : Product) : exitCode (checkOutcome c messages s p) = 0 ↔ Acceptable c s p := by
  rw [← diagnose_nil_iff]
  simp only [checkOutcome, check, exitCode, Cli.Outcome.exitClass]
  cases diagnose c s p <;> simp [ExitClass.code]

/-- Presenting evidence to a requirement verification. -/
def withEvidence (r : Request) : Product → Request
  | .proof ev => { r with evidence := r.evidence ++ [ev] }
  | .requirement _ | .preservation _ => r

/-- Presenting evidence to an equivalence verification. -/
def withPreservation (q : EquivRequest) : Product → EquivRequest
  | .preservation ev => { q with evidence := q.evidence ++ [ev] }
  | .requirement _ | .proof _ => q

/-- **A proof cannot change what is to be proved**: presenting evidence leaves the
specification, the implementation identity and the target as they are — in a requirement
verification and in an equivalence verification. A requirement draft is never taken into
a request by Flowtract. -/
theorem proof_keeps_requirement (r : Request) (q : EquivRequest) (p : Product) :
    ((withEvidence r p).spec = r.spec ∧ (withEvidence r p).impl = r.impl ∧
      (withEvidence r p).target = r.target) ∧
    ((withPreservation q p).spec = q.spec ∧ (withPreservation q p).old = q.old ∧
      (withPreservation q p).new = q.new ∧ (withPreservation q p).target = q.target) := by
  cases p <;> exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-! ## The rules of the work -/

/-- The rules of a task. The instruction text is rendered from them. -/
inductive Directive where
  /-- Use only the listed definitions, types and library modules. -/
  | useListedDefinitions
  /-- What is outside the supported fragment is reported as unsupported, not worked
  around. -/
  | stayWithinSupport
  /-- The requirement is written in Lean; purpose and background go into documentation
  comments. No natural-language requirement file is produced. -/
  | writeLean
  /-- An ambiguity is put to the person; it is not resolved by choosing a reading. -/
  | askWhenAmbiguous
  /-- The title of a requirement is a sentence that says what has to hold; it is not a
  noun or the name of a function. The requirement is told apart from its conditions:
  each condition says concretely what must be the case and names the statements that
  express it; a condition without a statement is left visibly without one. -/
  | stateWhatMustHold
  /-- Where the project writes purposes, goals and means, a requirement is written so
  that reading down from the purpose shows why it is needed: its purpose text says so,
  and it is listed under the means it makes work. Nothing is linked only to fill the
  tree; a requirement that serves no written means is reported as an open item. -/
  | connectToPurpose
  /-- Definitions and variables carry, in documentation comments, the meaning and an
  example a reader needs. Before reporting, the texts are read against the statements;
  a text that says more, less or something else than its statement is corrected or
  reported. -/
  | explainAndCompare
  /-- Requirements that are not being changed keep their keys, statements and
  assumptions. -/
  | keepUnchangedRequirements
  /-- Prove the generated goal as given; do not restate it. -/
  | proveGivenGoal
  /-- No placeholder for a missing proof, no additional axiom, no evaluation that
  bypasses the kernel: the proof must pass the kernel check and the axiom audit. -/
  | noProofShortcut
  /-- Do not work from a package that lists unavailable content. -/
  | stopIfUnavailable
  /-- Write only into the destination of the product; never into the directory of the
  specification. -/
  | writeToDestination
  /-- Run the check on the product and correct it from the reported problems before
  reporting. -/
  | checkBeforeReporting
  /-- Report what Flowtract does not judge, so that people can review it. -/
  | reportOpenItems
  deriving DecidableEq, Repr

/-- The rules of every task. -/
def commonDirectives : List Directive :=
  [.stopIfUnavailable, .writeToDestination, .checkBeforeReporting, .reportOpenItems]

def taskDirectives : Task → List Directive
  | .formalize =>
    [.useListedDefinitions, .stayWithinSupport, .writeLean, .askWhenAmbiguous,
     .stateWhatMustHold, .connectToPurpose, .explainAndCompare] ++ commonDirectives
  | .amend =>
    [.useListedDefinitions, .stayWithinSupport, .writeLean, .askWhenAmbiguous,
     .stateWhatMustHold, .connectToPurpose, .explainAndCompare,
     .keepUnchangedRequirements] ++ commonDirectives
  | .prove =>
    [.proveGivenGoal, .noProofShortcut, .useListedDefinitions, .stayWithinSupport] ++
      commonDirectives
  | .repair => [.noProofShortcut, .askWhenAmbiguous] ++ commonDirectives

/-- Every task carries the common rules. -/
theorem directives_common (t : Task) (d : Directive) (hd : d ∈ commonDirectives) :
    d ∈ taskDirectives t := by
  cases t <;> simp [taskDirectives, hd]

def taskProducts : Task → List ProductKind
  | .formalize => [.requirement]
  | .amend => [.requirement]
  | .prove => [.proof]
  | .repair => [.requirement, .proof]

/-- What Flowtract does not judge. A product that passes the check is silent about
these; people review them. -/
inductive NotJudged where
  /-- Whether the statements say what was intended. -/
  | fidelity
  /-- Whether the requirement is the right requirement. -/
  | validity
  /-- Whether a requirement is missing: the set of requirements is not checked for
  completeness, only that every given requirement is verified. -/
  | completeness
  /-- Whether an assumption is acceptable. -/
  | assumption
  /-- Whether titles, purposes, conditions and explanations are apt and agree with the
  statements, and whether a requirement serves the means, goal and purpose it is listed
  under. None of this is a condition of the draft check or of a verification. -/
  | wordingAndConnection
  /-- Whether the AI followed the rules of the task: its products are checked instead. -/
  | rulesFollowed
  deriving DecidableEq, Repr

def notJudged : List NotJudged :=
  [.fidelity, .validity, .completeness, .assumption, .wordingAndConnection, .rulesFollowed]

/-- The steps of the work, in order. -/
inductive Step where
  | getPackage
  | produce
  | check
  | correct
  | reportOpenItems
  | generateCatalog
  deriving DecidableEq, Repr

def workflow : List Step :=
  [.getPackage, .produce, .check, .correct, .reportOpenItems, .generateCatalog]

/-- The operation of the command line a step uses; `none` for the AI's own work. Every
operation is described by `Cli.describe` (`Cli.describe_complete`). -/
def Step.operation : Step → Option Operation
  | .getPackage => some .instruct
  | .produce => none
  | .check => some .check
  | .correct => some .instruct
  | .reportOpenItems => none
  | .generateCatalog => some .docs

/-! ## The work package -/

/-- What the running tool knows and can render.

意味: 実行中のツールが知っていて、作業パッケージに書き出せる情報。ツールと意味論の版、関数の
登録簿、使ってよいライブラリの定義、識別値に対応する Lean の文、定義どうしの依存、SQL から
得た Lean のコード、証明目標の Lean の文など。

例: Flowtract のある版が持つ定義ライブラリと、仕様のディレクトリから読み取った命題の Lean の文。 -/
structure Context where
  toolVersions : List (String × String)
  semanticsVersion : String
  registry : Registry
  /-- The library modules a statement or a proof may import. -/
  imports : List String
  /-- The definitions and types of the Lean library of this tool version that may be
  used.

  意味: この版のツールの Lean ライブラリのうち、要件や証明で使ってよい定義と型の一覧
  （識別値で指す）。 -/
  library : List Digest
  /-- The Lean text behind a digest: a definition, a statement, an assumption.

  意味: 識別値に対応する Lean の文（定義、命題、前提）。手に入らなければ「なし」。 -/
  text : Digest → Option String
  /-- The definitions a Lean text depends on, directly. `none`: not available.

  意味: ある Lean の文が直接に依存している定義の一覧。依存の情報が手に入らなければ「なし」
  （「依存なし」とは区別する）。 -/
  deps : Digest → Option (List Digest)
  /-- Bound of the dependency traversal (`Reach.reach`). -/
  limit : Nat
  /-- The Lean code obtained from the compiled SQL with a given digest. -/
  lowered : Digest → Option String
  /-- A generated goal as Lean text: what is to be proved, in full. -/
  goalText : Goal → Option String
  /-- What the elaborator and the kernel printed for a product. -/
  messages : Product → List String

/-- A Lean text of the package: its digest **and its content**. -/
structure Material where
  digest : Digest
  text : Option String
  deriving DecidableEq, Repr

structure GoalInput where
  /-- The proposition the goal is for; `none`: the preservation statement of an
  equivalence verification. -/
  key : Option (String × ObligationKind)
  goal : Goal
  /-- The goal as Lean text. -/
  lean : Option String
  deriving DecidableEq, Repr

structure NodeInput where
  name : String
  sql : Digest
  /-- The Lean code obtained from the compiled SQL of the node. -/
  lean : Option String
  deriving DecidableEq, Repr

/-- Content a package names but cannot give. -/
inductive Unavailable where
  | text (d : Digest)
  | goal (key : Option (String × ObligationKind))
  | node (name : String)
  /-- The dependencies of this statement cannot be determined. -/
  | dependencies (statement : Digest)
  deriving DecidableEq, Repr

/-- The work. -/
inductive Work where
  /-- Write a new requirement for a target.

  意味: 作業の一つ「新しい要件の作成」。対象 `target` について、要件を新しく書く。

  例: 対象テーブル `sales_daily` の要件を新しく書く作業。 -/
  | formalize (target : String)
  /-- Amend the current requirement of a target.

  意味: 作業の一つ「要件の改訂」。現行の要件 `current` に、追加、変更、廃止を行う。

  例: `sales_daily` の現行の要件に条件を一つ書き足す作業。 -/
  | amend (current : Requirement)
  /-- Prove the propositions of the specification for a pipeline. -/
  | prove (r : Request)
  /-- Prove the preservation statement of an equivalence verification. -/
  | preserve (q : EquivRequest)
  /-- Correct a product that was checked. -/
  | repair (s : Subject) (p : Product)

def Work.task : Work → Task
  | .formalize .. => .formalize
  | .amend .. => .amend
  | .prove _ => .prove
  | .preserve _ => .prove
  | .repair .. => .repair

structure ProductSpec where
  kind : ProductKind
  destination : String
  schema : List Lean.Name

/-- 意味: 作業パッケージ。外部の AI（または人）が一つの作業をするために Flowtract から受け取る
材料の一式。作業の種類、ツールの版、守るべき規則、対象、現行の要件、使える定義、命題と前提の
文、証明目標、パイプラインのノード、直す成果物とその診断、成果物の出し方、検査の方法などを
含む。

例: 対象 `sales_daily` の「新しい要件の作成」のための作業パッケージ（対象の名前と、使える
定義の本体つき一覧を含む）。 -/
structure Package where
  task : Task
  toolVersions : List (String × String)
  semanticsVersion : String
  directives : List Directive
  /-- 意味: 作業の対象（最終テーブルまたはビュー）の名前。決まっていなければ「なし」。
  例: `sales_daily`。 -/
  target : Option String
  /-- The current requirement.

  意味: 現行の要件（仕様）。新しい要件の作成のように、現行の要件を使わない作業では
  「なし」。 -/
  current : Option Requirement
  imports : List String
  /-- Definitions that may be used or are referred to, with their bodies.

  意味: 使ってよい定義と、要件が参照する定義の一覧。それぞれ識別値と本体（Lean の文）を伴う。 -/
  definitions : List Material
  /-- Statements and assumptions of the requirement, with their Lean text.

  意味: 要件の命題と前提の一覧。それぞれ識別値と Lean の文を伴う。 -/
  statements : List Material
  /-- Statements whose dependencies cannot be determined.

  意味: 依存する定義を突き止められなかった命題・前提の一覧（識別値で指す）。「依存なし」では
  なく「未確定」として報告するためのもの。 -/
  undetermined : List Digest
  functions : List FnSupport
  signatures : List SupportRecord
  /-- 意味: 証明すべき証明目標の一覧。要件検証では命題ごとに一つ、等価性検証では保存の目標。
  それぞれ Lean の文を伴う。 -/
  goals : List GoalInput
  /-- The closure — in an equivalence verification the closures of both versions — as
  Lean. -/
  nodes : List NodeInput
  /-- The product to correct, with what its check reported. -/
  product : Option Product
  diagnostics : List Diagnostic
  messages : List String
  products : List ProductSpec
  /-- The operation that checks a product. -/
  check : Operation
  notJudged : List NotJudged
  workflow : List Step

/-- 意味: 識別値の一覧のそれぞれに、対応する Lean の文（手に入らなければ「なし」）を添えた
材料の一覧。

例: ライブラリの定義の識別値の一覧から、各定義の本体つきの一覧を作る。 -/
def materials (ctx : Context) (ds : List Digest) : List Material :=
  ds.map fun d => ⟨d, ctx.text d⟩

/-- Every Lean text a specification consists of.

意味: 一つの仕様を構成する Lean の文すべて（識別値で指す）。命題の内容と、すべての前提。

例: 命題 3 件と前提 1 件からなる仕様では、その 4 つの文の識別値。 -/
def specDigests (s : SpecIdentity) : List Digest :=
  s.propositions.map (·.statement) ++ s.allAssumptions.map (·.2)

/-- Every Lean text an equivalence specification consists of.

意味: 等価性検証の仕様を構成する Lean の文すべて（識別値で指す）。保存の命題、観測範囲、
すべての前提。

例: 保存の命題、観測範囲、前提 1 件からなる仕様では、その 3 つの文の識別値。 -/
def equivDigests (s : EquivSpec) : List Digest :=
  s.statement :: s.observationScope :: s.assumptions.map (·.2)

/-- Everything below a statement, each entry with its direct dependencies; `none`: the
dependencies cannot be determined. The traversal is the one of the catalog. -/
def closureOf (ctx : Context) (d : Digest) : Option (List (Digest × List Digest)) :=
  Reach.reach ctx.deps ctx.limit [d] []

/-- The statements of a requirement whose dependencies cannot be determined.

意味: 要件の命題・前提のうち、依存する定義の全体を突き止められなかったものの一覧。

例: ある命題が参照する定義の依存の情報が手に入らないとき、その命題の識別値が挙がる。 -/
def undeterminedOf (ctx : Context) (d : Requirement) : List Digest :=
  (specDigests d.spec).filter fun x => (closureOf ctx x).isNone

/-- The definitions a requirement depends on, transitively, as far as they can be
determined. What cannot be determined is in `undeterminedOf`, never silently empty. -/
def requirementDefinitions (ctx : Context) (d : Requirement) : List Digest :=
  (specDigests d.spec).flatMap fun x => ((closureOf ctx x).getD []).flatMap (·.2)

/-- The generated goals of a request: one per proposition, with the stated assumptions. A
proof may use fewer assumptions; the check compares the goal it declares with the
generated one. -/
def goalsOf (ctx : Context) (r : Request) : List GoalInput :=
  r.spec.propositions.map fun p =>
    ⟨some p.key, genGoal r.spec r.impl.version p (r.spec.statedFor p),
      ctx.goalText (genGoal r.spec r.impl.version p (r.spec.statedFor p))⟩

def nodesOf (ctx : Context) (r : Request) : List NodeInput :=
  r.impl.closure.map fun x => ⟨x.1, x.2, ctx.lowered x.2⟩

/-- 意味: どの作業にも共通する、作業パッケージの土台。作業の種類、ツールと意味論の版、その
作業の規則、ライブラリの定義（本体つき）、対応している関数の表、成果物の出し方、検査の操作、
Flowtract が判断しないことの一覧、作業の手順を含む。対象、現行の要件、命題、証明目標、
ノードはまだ入っていない。

例: 「要件の改訂」の土台。ここに現行の要件の内容を足して、改訂の作業パッケージにする。 -/
def basePackage (ctx : Context) (t : Task) : Package :=
  { task := t
    toolVersions := ctx.toolVersions
    semanticsVersion := ctx.semanticsVersion
    directives := taskDirectives t
    target := none
    current := none
    imports := ctx.imports
    definitions := materials ctx ctx.library
    statements := []
    undetermined := []
    functions := ctx.registry.functionTable
    signatures := ctx.registry.supportTable
    goals := []
    nodes := []
    product := none
    diagnostics := []
    messages := []
    products := (taskProducts t).map fun k => ⟨k, k.destination, k.schema⟩
    check := .check
    notJudged := notJudged
    workflow := workflow }

/-- The content for work on a requirement.

意味: 作業パッケージに、要件についての作業に要る内容を足したもの。現行の要件、要件が
推移的に依存する定義（突き止められた範囲）、命題と前提の文、依存を突き止められなかった文の
一覧を入れる。

例: 土台のパッケージに、`sales_daily` の現行の要件と、その命題が参照する定義を足す。 -/
def withRequirement (ctx : Context) (d : Requirement) (p : Package) : Package :=
  { p with
    current := some d
    definitions := p.definitions ++ materials ctx (requirementDefinitions ctx d)
    statements := materials ctx (specDigests d.spec)
    undetermined := undeterminedOf ctx d }

/-- The content for work on the proofs of a pipeline. -/
def withPipeline (ctx : Context) (r : Request) (p : Package) : Package :=
  { withRequirement ctx ⟨r.spec⟩ p with
    target := some r.target
    goals := goalsOf ctx r
    nodes := nodesOf ctx r }

/-- The content for work on the preservation proof of an equivalence verification: the
texts of the equivalence specification with the definitions they depend on, the generated
preservation goal with the stated assumptions, and the nodes of the new and of the old
version. -/
def withEquivalence (ctx : Context) (q : EquivRequest) (p : Package) : Package :=
  { p with
    target := some q.target
    definitions := p.definitions ++ materials ctx
      ((equivDigests q.spec).flatMap fun x => ((closureOf ctx x).getD []).flatMap (·.2))
    statements := materials ctx (equivDigests q.spec)
    undetermined := (equivDigests q.spec).filter fun x => (closureOf ctx x).isNone
    goals := [⟨none, genPresGoal q.spec q.new q.old q.spec.assumptions,
      ctx.goalText (genPresGoal q.spec q.new q.old q.spec.assumptions)⟩]
    nodes := (q.new.closure ++ q.old.closure).map fun x => ⟨x.1, x.2, ctx.lowered x.2⟩ }

/-- The content of a repair package, before the product and its diagnostics are added. -/
def repairBase (ctx : Context) : Subject → Product → Package
  | .pipeline r, _ => withPipeline ctx r (basePackage ctx .repair)
  | .equivalence q, _ => withEquivalence ctx q (basePackage ctx .repair)
  | .draft target, .requirement d =>
    { withRequirement ctx d (basePackage ctx .repair) with target := some target }
  | .draft target, _ => { basePackage ctx .repair with target := some target }

/-- **The work package.**

意味: 作業ごとに組み立てる作業パッケージ。新しい要件の作成では土台に対象だけを足し、改訂
では現行の要件の内容を、証明ではパイプラインの証明目標とノードを（保存の証明では新旧二つの
版のノードを）、修正では直す成果物と
その診断およびツールのメッセージを足す。

例: 「`sales_daily` の要件の改訂」の作業に対する、現行の要件と参照する定義を含むパッケージ。 -/
def package (c : Checkers) (ctx : Context) : Work → Package
  | .formalize target => { basePackage ctx .formalize with target := some target }
  | .amend current =>
    { withRequirement ctx current (basePackage ctx .amend) with
      target := some current.spec.target }
  | .prove r => withPipeline ctx r (basePackage ctx .prove)
  | .preserve q => withEquivalence ctx q (basePackage ctx .prove)
  | .repair s p =>
    { repairBase ctx s p with
      product := some p, diagnostics := diagnose c s p, messages := ctx.messages p }

/-- The content a package names without giving it. -/
def Package.unavailable (p : Package) : List Unavailable :=
  ((p.definitions ++ p.statements).filter fun m => m.text.isNone).map
    (fun m => Unavailable.text m.digest) ++
  (p.goals.filter fun g => g.lean.isNone).map (fun g => Unavailable.goal g.key) ++
  (p.nodes.filter fun n => n.lean.isNone).map (fun n => Unavailable.node n.name) ++
  p.undetermined.map Unavailable.dependencies

/-- The package can be worked from. -/
def Package.usable (p : Package) : Bool := p.unavailable.isEmpty

/-- **A digest alone is never enough, and missing dependency information is not "no
dependencies"**: a package is usable exactly if every definition, statement and
assumption it names comes with its Lean text, every goal with its Lean text, every node
with the Lean code of its SQL, and the dependencies of every statement are determined. -/
theorem usable_iff (p : Package) :
    p.usable = true ↔
      (∀ m ∈ p.definitions ++ p.statements, ∃ t, m.text = some t) ∧
      (∀ g ∈ p.goals, ∃ t, g.lean = some t) ∧ (∀ n ∈ p.nodes, ∃ t, n.lean = some t) ∧
      p.undetermined = [] := by
  have key : ∀ o : Option String, (¬ o.isNone = true) ↔ ∃ t, o = some t := by
    intro o
    cases o <;> simp
  simp only [Package.usable, Package.unavailable, List.isEmpty_iff, List.append_eq_nil_iff,
    List.map_eq_nil_iff, List.filter_eq_nil_iff, and_assoc, key]

/-- **The package is that of the running tool**: its versions, its support table, its
library modules, the rules of the task, and what Flowtract does not judge. -/
theorem package_current (c : Checkers) (ctx : Context) (w : Work) :
    (package c ctx w).task = w.task ∧
    (package c ctx w).toolVersions = ctx.toolVersions ∧
    (package c ctx w).semanticsVersion = ctx.semanticsVersion ∧
    (package c ctx w).functions = ctx.registry.functionTable ∧
    (package c ctx w).signatures = ctx.registry.supportTable ∧
    (package c ctx w).imports = ctx.imports ∧
    (package c ctx w).directives = taskDirectives w.task ∧
    (package c ctx w).notJudged = notJudged := by
  cases w with
  | formalize _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | amend _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | prove _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | preserve _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | repair s p =>
    cases s <;> cases p <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **新しい要件の作成には、既存のものを何も必要としない。** 対象の名前だけを指定した
作業パッケージは、その対象と定義ライブラリ（本体つき）を含む。既存の要件も証明目標も
含まず、取得できない依存として挙がるものも無い。

変数:
* `c` — 検査の一式（修正の作業で診断に使うもの。この命題の結論には関わらない）。例: 製品が実装する検査の一式
* `ctx` — 実行中のツールが知っている情報（定義ライブラリなど）。例: Flowtract のある版の定義ライブラリと Lean の文
* `target` — 新しく要件を書く対象の名前。例: `sales_daily` -/
theorem formalize_package (c : Checkers) (ctx : Context) (target : String) :
    (package c ctx (.formalize target)).target = some target ∧
    (package c ctx (.formalize target)).current = none ∧
    (package c ctx (.formalize target)).definitions = materials ctx ctx.library ∧
    (package c ctx (.formalize target)).goals = [] ∧
    (package c ctx (.formalize target)).undetermined = [] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **要件が依存する定義は、作業パッケージに入っているか、不足として報告される。**
要件のどの命題・前提についても、次のどちらかである: 「未確定」として挙がっている。
または、そこから推移的に辿れる依存の全体が求まり、その定義がすべてパッケージに入って
いる。依存の情報を取得できないものを「依存なし」として扱うことはない。

変数:
* `ctx` — 実行中のツールが知っている情報（Lean の文と、定義どうしの依存）。例: Flowtract のある版の定義ライブラリと依存の情報
* `d` — 作業の対象となる要件。例: `sales_daily` の現行の要件
* `p` — 要件の内容を足す前の作業パッケージ。例: 「要件の改訂」の土台のパッケージ
* `x` — 要件の命題または前提の一つ（識別値で指す）。例: 命題「売上合計が入力と一致する」の識別値
* `r` — `x` から推移的に辿れる依存の全体（各項目とその直接の依存先の一覧）。例: 命題が参照する定義と、その定義がさらに参照する定義の一覧
* `e` — その依存の全体に含まれる一つの項目（文と、その直接の依存先）。例: 命題の文と、それが直接参照する定義 2 個
* `y` — その項目が直接依存する定義の一つ（識別値で指す）。例: 「売上合計」の定義の識別値 -/
theorem requirement_dependencies (ctx : Context) (d : Requirement) (p : Package)
    (x : Digest) (hx : x ∈ specDigests d.spec) :
    x ∈ (withRequirement ctx d p).undetermined ∨
    ∃ r, Reach.Covers ctx.deps [x] r ∧
      ∀ e ∈ r, ∀ y ∈ e.2, ⟨y, ctx.text y⟩ ∈ (withRequirement ctx d p).definitions := by
  cases h : closureOf ctx x with
  | none =>
    refine Or.inl ?_
    simp only [withRequirement, undeterminedOf, List.mem_filter]
    exact ⟨hx, by simp [h]⟩
  | some r =>
    refine Or.inr ⟨r, Reach.reach_covers _ _ _ _ h, fun e he y hy => ?_⟩
    simp only [withRequirement, materials, requirementDefinitions, List.mem_append,
      List.mem_map, List.mem_flatMap]
    exact Or.inr ⟨y, ⟨x, hx, e, by simpa [h] using he, hy⟩, rfl⟩

/-- **要件の変更では、現行の要件一式を受け取れる。** 作業パッケージは、現行の要件、
その対象、すべての命題と前提の Lean の文、参照する定義を含む。取得できなかった
依存は、不足として挙げる（`requirement_dependencies`）。

変数:
* `c` — 検査の一式（修正の作業で診断に使うもの。この命題の結論には関わらない）。例: 製品が実装する検査の一式
* `ctx` — 実行中のツールが知っている情報（Lean の文と、定義どうしの依存）。例: Flowtract のある版の定義ライブラリと依存の情報
* `cur` — 改訂の対象となる現行の要件。例: `sales_daily` の現行の要件（命題 3 件）
* `d` — 現行の要件の命題または前提の一つ（識別値で指す）。例: 命題「売上合計が入力と一致する」の識別値 -/
theorem amend_gives_current (c : Checkers) (ctx : Context) (cur : Requirement) :
    (package c ctx (.amend cur)).current = some cur ∧
    (package c ctx (.amend cur)).target = some cur.spec.target ∧
    (∀ d ∈ specDigests cur.spec, ⟨d, ctx.text d⟩ ∈ (package c ctx (.amend cur)).statements) ∧
    (package c ctx (.amend cur)).definitions =
      (withRequirement ctx cur (basePackage ctx .amend)).definitions ∧
    (package c ctx (.amend cur)).undetermined = undeterminedOf ctx cur := by
  refine ⟨rfl, rfl, fun d hd => ?_, rfl, rfl⟩
  exact List.mem_map.2 ⟨d, hd, rfl⟩

/-- **The proof package names every goal and every node**: one goal per proposition of
the specification and every node of the closure — each with its content as far as the
tool has it. -/
theorem prove_package (c : Checkers) (ctx : Context) (r : Request) :
    (∀ p ∈ r.spec.propositions,
      ⟨some p.key, genGoal r.spec r.impl.version p (r.spec.statedFor p),
        ctx.goalText (genGoal r.spec r.impl.version p (r.spec.statedFor p))⟩ ∈
        (package c ctx (.prove r)).goals) ∧
    (∀ x ∈ r.impl.closure, ⟨x.1, x.2, ctx.lowered x.2⟩ ∈ (package c ctx (.prove r)).nodes) := by
  refine ⟨fun p hp => ?_, fun x hx => ?_⟩
  · simp only [package, withPipeline, goalsOf, List.mem_map]
    exact ⟨p, hp, rfl⟩
  · simp only [package, withPipeline, nodesOf, List.mem_map]
    exact ⟨x, hx, rfl⟩

/-- **The preservation proof package names the goal, every node of both versions, and the
dependencies of every text**: the generated preservation goal under the stated
assumptions, the nodes of the new and of the old closure, and for every text of the
equivalence specification either the definitions it depends on or the report that they
cannot be determined — never "no dependencies". -/
theorem preserve_package (c : Checkers) (ctx : Context) (q : EquivRequest) :
    (package c ctx (.preserve q)).goals =
      [⟨none, genPresGoal q.spec q.new q.old q.spec.assumptions,
        ctx.goalText (genPresGoal q.spec q.new q.old q.spec.assumptions)⟩] ∧
    (∀ x ∈ q.new.closure ++ q.old.closure,
      ⟨x.1, x.2, ctx.lowered x.2⟩ ∈ (package c ctx (.preserve q)).nodes) ∧
    ∀ x ∈ equivDigests q.spec,
      x ∈ (package c ctx (.preserve q)).undetermined ∨
      ∃ r, Reach.Covers ctx.deps [x] r ∧
        ∀ e ∈ r, ∀ y ∈ e.2, ⟨y, ctx.text y⟩ ∈ (package c ctx (.preserve q)).definitions := by
  refine ⟨rfl, fun x hx => List.mem_map.2 ⟨x, hx, rfl⟩, fun x hx => ?_⟩
  cases h : closureOf ctx x with
  | none =>
    refine Or.inl ?_
    simp only [package, withEquivalence, List.mem_filter]
    exact ⟨hx, by simp [h]⟩
  | some r =>
    refine Or.inr ⟨r, Reach.reach_covers _ _ _ _ h, fun e he y hy => ?_⟩
    simp only [package, withEquivalence, materials, List.mem_append, List.mem_map,
      List.mem_flatMap]
    exact Or.inr ⟨y, ⟨x, hx, e, by simpa [h] using he, hy⟩, rfl⟩

/-- **Repairing gives the product back with what its check reported.** -/
theorem repair_package (c : Checkers) (ctx : Context) (s : Subject) (p : Product) :
    (package c ctx (.repair s p)).product = some p ∧
    (package c ctx (.repair s p)).diagnostics = diagnose c s p ∧
    (package c ctx (.repair s p)).messages = ctx.messages p :=
  ⟨rfl, rfl, rfl⟩

end Flowtract.Assist
