import Flowtract.Effects
import Flowtract.Reach
import Flowtract.GoogleSql.Tree.Support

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
   (`draftProblems_nil_iff`), and it does not ask for a formal proposition: a draft whose
   conditions are all still written in words only can pass it. Three things are kept
   apart: the structure of a requirement is correct (this check); its conditions are
   formalized (the propositions of the specification; the others are listed as not
   formalized); the formalized conditions are proved (the verification, which is never
   established for a specification without a proposition, `empty_rejected`).
2. **Formal verification** (`Work.prove`). It is about one pipeline and the current
   specification.

The first stage never replaces the second: a draft that passes its check is not
verified. The converse holds: a requirement whose verification is established has no
draft problem (`verified_draft_ok`).
Checking creates and replaces no file of the user (`Effects.answer_operations_write_nothing`;
the Lean project is built into the build area of Flowtract inside the project, and the
build directory `.lake/build` of the user is left as it is — see `Flowtract.Effects`), and no operation
writes into the directory of the specification (`Effects.inputs_not_written`): a draft
becomes the current requirement only when the people who own it put it there.

## What the work needs

Work cannot be done from digests. A package carries, for everything it names, the
**content**: the Lean text of every definition, statement and assumption (`Material`),
the Lean code obtained from the compiled SQL of every node of the closure (`NodeInput`),
every generated goal as Lean text (`GoalInput`), one per proposition of the
specification, and the library modules that may be imported.

**Dependencies are followed to the end, and missing information is not "none".** The
definitions a requirement depends on are found with the traversal the catalog uses
(`Reach.reach`). If the dependencies of a statement cannot be determined — the
information is not available, or the bound was reached — the statement is listed in
`Package.undetermined`; it is not treated as having no dependencies
(`requirement_dependencies`).

Whatever is missing is listed, machine-readably, in `Package.unavailable`: a text, a
goal, a node, or the dependencies of a statement. A package is `usable` only if nothing
is (`usable_iff`). A digest alone never counts as available.

A proof product (`Product.proof`) is checked by the checks of the verification
(`diagnose_nil_iff`).
What is reported for a rejected one is concrete (`Diagnostic`): the goal that was
expected and the one declared, what the checkers observed, the verdict, and — as
information that decides nothing — the messages of the elaborator and the kernel.
`Work.repair` gives the product back together with these (`repair_package`).

## Guaranteed

* **Deterministic and current.** `package` is a function of the tool and the work; it
  carries the tool version, the semantics digest and the support table of exactly that tool
  (`package_current`).
* **Products are untrusted input.** A product is accepted by its check, never because of
  who or what produced it (`diagnose_nil_iff`, `exit_check`).
* **A proof cannot change what is to be proved** (`proof_keeps_requirement`).

## How a requirement is written

The rules of authoring (`taskDirectives` of `formalize` and `amend`) carry the writing
conventions to whatever AI does the work: say what must hold as a sentence, keep
requirement and conditions apart and match conditions with statements, connect the
requirement to the written purpose, goal and means, explain definitions and variables,
write what is meant for people under its role — with a usage scene for each condition
where one is known (`describeByRole`, `Flowtract.Describe`) —, give every formal proposition
a human title and the definitions it uses their words (`makeReviewable`, with the quality check
`Flowtract.Reading.Quality`),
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

open Flowtract Flowtract.Cli Flowtract.Review Flowtract.GoogleSql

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
  /-- Proof evidence for a proposition of the specification. -/
  | proof
  deriving DecidableEq, Repr

/-- 意味: 外部の AI や人が作って Flowtract に検査させる成果物。要件（の下書き）か、命題の証明の
証拠。

例: 対象テーブル `sales_daily` の要件の下書き。あるいは、要件 `REQ-SALES-01` の事後条件の
証明の証拠。 -/
inductive Product where
  | requirement (d : Requirement)
  | proof (ev : ProofEvidence)
  deriving DecidableEq, Repr

def Product.kind : Product → ProductKind
  | .requirement _ => .requirement
  | .proof _ => .proof

/-- The directory, below the output directory, a product is written to. -/
def ProductKind.destination : ProductKind → String
  | .requirement => "requirement"
  | .proof => "proof"

/-- The structures of the specification a product must be an instance of; the
machine-readable schema is generated from them. -/
def ProductKind.schema : ProductKind → List Lean.Name
  | .requirement => [``SpecIdentity]
  | .proof => [``ProofEvidence]

/-- 題名: 作業の成果物の書き込み先は、どの種類でも単純なファイル名である

Destinations are plain names: a product is written inside the output directory. -/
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
  /-- A stated assumption has no definition in the library. -/
  | assumptionUndefined (a : String × Digest)
  /-- The statement is not defined in the library as a requirement on the target. -/
  | statementUndefined (key : String × ObligationKind)
  deriving DecidableEq, Repr

/-- **The problems of a requirement draft.** The check uses the draft, the name of the
target and the Lean library — and nothing else: no pipeline, no proof of a proposition.

意味: 要件の下書きについて見つかった構造上の問題の一覧。仕様の形が整っていない、指定した
対象と違う、前提の定義がライブラリにない、命題の内容がその対象の要件としてライブラリに定義
されていない、を調べる。パイプラインと証明は使わない。形式命題が一つも無いことは、構造上の
問題ではない: 条件を言葉で書いただけの段階の下書きも、ほかに問題が無ければ検査に通る
（`draft_without_proposition_ok`）。構造が正しいこと、条件が形式化されている
こと、形式化された条件が証明されていることは、別々の事柄である。

例: 対象 `sales_daily` を指定したのに仕様の対象が `orders_daily` である下書きでは、「対象が
違う」が挙がる。 -/
def draftProblems (c : Checkers) (target : String) (d : Requirement) : List DraftProblem :=
  (if d.spec.WellFormed then [] else [.notWellFormed]) ++
  (if d.spec.target = target then [] else [.wrongTarget]) ++
  (d.spec.allAssumptions.filter fun a => (c.lib.assume a).isNone).map .assumptionUndefined ++
  (d.spec.propositions.filter fun p => !statementDefined c target p).map
    fun p => .statementUndefined p.key

/-- What it means that a draft is structurally sound.

意味: 要件の下書きが構造的に健全であること。仕様の形が整っており、指定した対象についての
もので、前提と命題の内容がすべてライブラリに定義されていること。命題が一つも無くてもよい。
これは構造についての条件であり、条件が形式化されていることも、証明されていることも意味しない。
命題が一つも無い仕様の検証は成立しない（`empty_rejected`）。

例: 対象 `sales_daily` の下書きで、命題 3 件の内容がどれも `sales_daily` の要件として
ライブラリに定義されているもの。 -/
structure DraftOk (c : Checkers) (target : String) (d : Requirement) : Prop where
  wellFormed : d.spec.WellFormed
  target : d.spec.target = target
  assumptions : ∀ a ∈ d.spec.allAssumptions, ∃ x, c.lib.assume a = some x
  statements : ∀ p ∈ d.spec.propositions,
    ∃ rd, c.lib.req p.statement = some rd ∧ rd.target = d.spec.target

/-- 題名: 要件の下書きの構造検査が問題を一件も挙げないことと、下書きの形が整い、対象が合い、前提と命題の内容がライブラリに定義され、どの命題の内容も同じ対象についてのものであることは同値

**作成段階の検査が問題を報告しないのは、下書きが構造的に健全なとき、そのときに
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
  · rintro ⟨⟨⟨h1, h2⟩, h5⟩, h6⟩
    refine ⟨?_, ?_, fun a ha => ?_, fun p hp => ?_⟩
    · by_cases hw : d.spec.WellFormed
      · exact hw
      · simp [hw] at h1
    · by_cases ht : d.spec.target = target
      · exact ht
      · simp [ht] at h2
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
    refine ⟨⟨⟨by simp [h.wellFormed], by simp [h.target]⟩, fun a ha => ?_⟩, fun p hp => ?_⟩
    · obtain ⟨x, hx⟩ := h.assumptions a ha
      simp [hx]
    · have := h.statements p hp
      rw [h.target] at this
      simp [(statementDefined_iff c target p).2 this]

/-- 題名: 検証器が健全という仮定のもとで、検証が成立した依頼の仕様は、下書きとしての構造検査でも問題を挙げられない

**Verification implies the structural check**: a requirement whose verification is
established has no draft problem. The converse does not hold — the verification also
needs an implementation and proofs. -/
theorem verified_draft_ok (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (h : g r = true) : draftProblems c r.target ⟨r.spec⟩ = [] := by
  have hv := hg r h
  refine (draftProblems_nil_iff c r.target _).2
    ⟨hv.wellFormed, hv.target, hv.types.2.1, fun p hp => ?_⟩
  obtain ⟨rd, hrd, ht, _⟩ := hv.types.1 p hp
  exact ⟨rd, hrd, ht⟩

/-- 題名: 指定した対象についての、形式命題も前提もまだ無く条件を言葉だけで書いた下書きは、構造検査で問題を挙げられない

**形式命題が一つも無い下書きも、構造検査に通りうる。** 指定した対象についての下書きで、命題も
前提もまだ書かれておらず、条件が言葉だけで書かれているものには、構造上の問題が無い。構造が
正しいことは、条件が形式化されていることも、証明されていることも意味しない: その仕様の検証は
成立しない（`empty_rejected`）。

変数:
* `c` — 検査に使う検査の一式。例: 製品が実装する検査の一式
* `target` — 下書きを書いた対象の名前。例: `sales_daily`
* `digest` — 下書きの本文の識別子。例: 仕様ファイル群の要約値
* `conditions` — 言葉で書かれ、形式命題のまだ無い条件の一覧。例: 条件「返品は売上から除く」一件 -/
theorem draft_without_proposition_ok (c : Checkers) (target : String) (digest : Digest)
    (conditions : List String) :
    draftProblems c target ⟨⟨target, digest, [], [], conditions⟩⟩ = [] := by
  refine (draftProblems_nil_iff c target _).2 ⟨⟨List.nodup_nil, ?_⟩, rfl, ?_, ?_⟩
  · intro a ha
    simp [SpecIdentity.allAssumptions] at ha
  · intro a ha
    simp [SpecIdentity.allAssumptions] at ha
  · intro p hp
    cases hp

/-! ## Stage 2: the check of proof products -/

/-- What a product is checked against.

意味: 成果物を何に照らして検査するか。対象の名前だけ（要件の下書きの検査）か、パイプラインと
その現在の仕様を指す要件検証の依頼。

例: 対象 `sales_daily` だけを指定した下書きの検査。あるいは、`sales_daily` の実装の版 v12 に
ついての検証の依頼に照らした証明の検査。 -/
inductive Subject where
  /-- A requirement draft for a target; nothing else is known or needed. -/
  | draft (target : String)
  /-- A pipeline and its current specification. -/
  | pipeline (r : Request)

inductive Diagnostic where
  | draft (p : DraftProblem)
  /-- A proof product was given without a pipeline: there is no goal to check it
  against. -/
  | pipelineNeeded
  /-- The evidence was not produced for this specification text and these tools. -/
  | foreignProvenance
  /-- The specification has no proposition with the key of the evidence. -/
  | noSuchProposition (key : String × ObligationKind)
  /-- The evidence does not establish the goal: the goal generated for the assumptions
  the evidence uses, the goal it declares, what the checkers observed, and the verdict. -/
  | notProved (expected declared : Goal) (observed : Observation) (verdict : Verdict)
  /-- The SQL does not give the final table the output columns the statement states. This says
  nothing against the proof. -/
  | otherColumns (differences : List ColumnDifference)
  deriving DecidableEq, Repr

/-- The assumptions a proof artifact says it uses. -/
def usedOf : Artifact → AssumptionSet
  | .proof _ used => used
  | _ => []

/-- The problems of evidence for one proposition. The verdict is the one the verification
report uses for the proposition (`requirementVerdict`): a proof about an implementation
that is not the checked closure of the compiled artifact, that lies outside the supported
range, or for a statement that is not defined for the target, is not accepted. Neither is a proof
for an implementation whose output does not have the columns the statement states: no proof makes
such a verification established. That is a problem of its own, with the columns that differ: the
proof is not called missing or wrong for it (`accepted_proof_not_called_missing`). Where the types or
the number of the columns differ, the evidence is judged by itself (`evidenceVerdict`), so that a
wrong or missing theorem is named beside the columns (`evidence_problem_named`). -/
def proofProblems (c : Checkers) (r : Request) (ev : ProofEvidence) : List Diagnostic :=
  (if ev.binding = genBinding r.spec r.impl then [] else [.foreignProvenance]) ++
  (if (r.spec.propositions.filter fun p => p.key == ev.key).isEmpty
    then [.noSuchProposition ev.key] else []) ++
  ((r.spec.propositions.filter fun p => p.key == ev.key).filter fun p =>
      statementColumnDifferences c r p != []).map (fun p =>
        .otherColumns (statementColumnDifferences c r p)) ++
  ((r.spec.propositions.filter fun p => p.key == ev.key).filter fun p =>
      if statementColumnDifferences c r p != [] then
        requirementVerdict c r p ev != .proved &&
          (reqTypeOk c r p || evidenceVerdict c r.spec r.impl.version p ev != .proved)
      else requirementVerdict c r p ev != .proved || !outputColumnsOk c r p).map fun p =>
    .notProved (genGoal r.spec r.impl.version p (usedOf ev.artifact)) ev.goal
      (observeWith c (r.spec.statedFor p) (genGoal r.spec r.impl.version p) ev.goal
        ev.artifact ev.statedSat ev.usedSat)
      (if requirementVerdict c r p ev = .proved then .error else requirementVerdict c r p ev)

/-- **The problems of a product**, machine-readable.

意味: 成果物の検査で見つかった問題の一覧（機械可読）。要件の下書きなら構造上の問題、証明の
証拠なら、この依頼のものでない、該当する命題がない、証明が成立していない、などを挙げる。
パイプラインなしに証明の証拠を出した場合は「パイプラインが必要」を挙げる。

例: 別の仕様の本文に対して作られた証明の証拠を出すと、「この依頼のものでない」が挙がる。 -/
def diagnose (c : Checkers) : Subject → Product → List Diagnostic
  | .draft target, .requirement d => (draftProblems c target d).map .draft
  | .pipeline r, .requirement d => (draftProblems c r.target d).map .draft
  | .draft _, .proof _ => [.pipelineNeeded]
  | .pipeline r, .proof ev => proofProblems c r ev

/-- What it means that a product is acceptable.

意味: 成果物が受け入れられるものであること。要件の下書きなら構造的に健全であること。証明の
証拠なら、この依頼の仕様と実装に結び付いており、該当する命題があり、その命題について、検証の
報告が使う判定（`requirementVerdict`）が「証明済み」であること。実装の版が検査済みでない、
対応範囲外である、命題の文が対象テーブルに合わない、SQL の出力の列が文の述べる列と違う、のいずれかなら受け入れられない。
パイプラインなしの証明の証拠は受け入れられない。

例: `sales_daily` の検証の依頼に結び付いた、要件 `REQ-SALES-01` の事後条件の証明で、検査の
結果が「証明済み」のもの。 -/
def Acceptable (c : Checkers) : Subject → Product → Prop
  | .draft target, .requirement d => DraftOk c target d
  | .pipeline r, .requirement d => DraftOk c r.target d
  | .draft _, .proof _ => False
  | .pipeline r, .proof ev =>
    ev.binding = genBinding r.spec r.impl ∧
    (∃ p ∈ r.spec.propositions, p.key = ev.key) ∧
    ∀ p ∈ r.spec.propositions, p.key = ev.key →
      requirementVerdict c r p ev = .proved ∧ OutputColumnsValid c r p

/-- 題名: 証明の検査が問題を 1 つも報告しないのは、その証明が受け入れられるとき、かつそのときに限る -/
theorem proofProblems_nil_iff (c : Checkers) (r : Request) (ev : ProofEvidence) :
    proofProblems c r ev = [] ↔ Acceptable c (.pipeline r) (.proof ev) := by
  have hd : ∀ p, outputColumnsOk c r p = true → statementColumnDifferences c r p = [] := by
    intro p hp
    obtain ⟨rd, h1, h2⟩ := (outputColumnsOk_iff c r p).1 hp
    unfold statementColumnDifferences
    rw [h1, h2]
    exact (columnDifferences_nil_iff _ _).2 rfl
  simp only [proofProblems, Acceptable, List.append_eq_nil_iff, List.map_eq_nil_iff,
    List.filter_eq_nil_iff, List.mem_filter, beq_iff_eq, and_assoc]
  constructor
  · rintro ⟨h1, h2, h4, h3⟩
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
    · have h5 : statementColumnDifferences c r p = [] := by simpa using h4 p ⟨hp, hk⟩
      have := h3 p ⟨hp, hk⟩
      simpa [h5, outputColumnsOk_iff] using this
  · rintro ⟨hb, ⟨q, hq, hk⟩, hall⟩
    have hok := fun p (hp : p ∈ r.spec.propositions ∧ p.key = ev.key) =>
      (outputColumnsOk_iff c r p).2 (hall p hp.1 hp.2).2
    refine ⟨by simp [hb], ?_, fun p hp => by simp [hd p (hok p hp)], fun p hp => by
      simp [(hall p hp.1 hp.2).1, hok p hp, hd p (hok p hp)]⟩
    have hq' : q ∈ r.spec.propositions.filter (fun p => p.key == ev.key) := by
      simp [hq, hk]
    cases hf : r.spec.propositions.filter (fun p => p.key == ev.key) with
    | nil => rw [hf] at hq'; cases hq'
    | cons _ _ => simp

/-- 題名: 判定が「証明済み」の証明は、出力の列が違うだけなら「証明が成立していない」とは報告されない

**A difference of the output columns is never reported as a missing proof**: for evidence whose verdict is
"proved" for every proposition it is about, where the columns of the SQL differ from the stated ones, the
check of proofs lists no problem of the kind "the evidence does not establish the goal".

変数:
* `c` — 検査に使う検査の一式。例: 製品が実装する検査の一式
* `r` — 検証の依頼。例: SQL が `customer_id` を出力し、文が `client_id` を述べる依頼
* `ev` — 検査を受ける証明の証拠。例: 判定が「証明済み」の証明
* `e`、`d`、`o`、`v` — 「証明が成立していない」という問題の、証明目標、宣言された証明目標、検査器が見たこと、判定 -/
theorem accepted_proof_not_called_missing (c : Checkers) (r : Request) (ev : ProofEvidence)
    (h : ∀ p ∈ r.spec.propositions, p.key = ev.key →
      requirementVerdict c r p ev = .proved ∧ statementColumnDifferences c r p ≠ [])
    (e d : Goal) (o : Observation) (v : Verdict) :
    Diagnostic.notProved e d o v ∉ proofProblems c r ev := by
  intro hm
  simp only [proofProblems, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq] at hm
  rcases hm with ((hm | hm) | ⟨p, _, hm⟩) | ⟨p, ⟨⟨hp, hk⟩, hf⟩, _⟩
  · split at hm <;> simp at hm
  · split at hm <;> simp at hm
  · cases hm
  · simp [(h p hp hk).1, (h p hp hk).2] at hf

/-- 題名: 証明目標を証明していない証拠は、出力の列の名前・型・数が違っていても、必ず「証明が成立していない」と報告される

**A problem of the evidence is never dropped because of the columns**: evidence that belongs to a
proposition of the specification and is not judged "proved" for its goal is listed as such, whether
or not the columns of the SQL differ from the stated ones.

変数:
* `c` — 検査に使う検査の一式。例: 製品が実装する検査の一式
* `r` — 検証の依頼。例: 文が `client_id` を BOOL と述べ、SQL が INT64 を出力する依頼
* `ev` — 検査を受ける証明の証拠。例: 別の命題の定理を挙げた証拠
* `p` — その証拠が挙げる命題。例: `R-02` の命題 -/
theorem evidence_problem_named (c : Checkers) (r : Request) (ev : ProofEvidence) (p : PropSpec)
    (hp : p ∈ r.spec.propositions) (hk : p.key = ev.key)
    (h : evidenceVerdict c r.spec r.impl.version p ev ≠ .proved) :
    ∃ e d o v, Diagnostic.notProved e d o v ∈ proofProblems c r ev := by
  have hv : requirementVerdict c r p ev ≠ .proved := fun hq =>
    h ((requirementVerdict_decisive c r p ev (.inl hq)).2 ▸ hq)
  refine ⟨_, _, _, _, List.mem_append_right _ (List.mem_map.2 ⟨p, ?_, rfl⟩)⟩
  simp only [List.mem_filter, beq_iff_eq]
  refine ⟨⟨hp, hk⟩, ?_⟩
  split <;> simp [hv, h]

/-- 題名: 成果物の検査が問題を 1 つも報告しないのは、成果物が受け入れられるとき、かつそのときに限る

**No problem is reported exactly for acceptable products.** A requirement draft must
be structurally sound; a proof must be for this run, for a proposition of the
specification, and pass the kernel check, the audit and the checks of its assumptions.
Nothing depends on who made the product.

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
  | pipeline r =>
    cases p with
    | requirement d =>
      simp only [diagnose, Acceptable, List.map_eq_nil_iff, draftProblems_nil_iff]
    | proof ev => exact proofProblems_nil_iff c r ev

/-- 題名: 検査で問題の無い証明は今回の依頼に結び付き、仕様のある命題について意味論の中で検査でき、判定は「証明済み」である

**An accepted proof is evidence the verification counts.** It is bound to the run, and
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
      OutputColumnsValid c r p ∧
      evidenceVerdict c r.spec r.impl.version p ev = .proved := by
  obtain ⟨hb, ⟨p, hp, hk⟩, hall⟩ := (diagnose_nil_iff c (.pipeline r) (.proof ev)).1 h
  obtain ⟨hrv, hcol⟩ := hall p hp hk
  obtain ⟨hg, heq⟩ := requirementVerdict_decisive c r p ev (Or.inl hrv)
  obtain ⟨hv, hs, ht⟩ := (propositionPrecheck_none_iff c r p).1 hg
  exact ⟨hb, p, hp, hk, hv, hs, ht, hcol, heq ▸ hrv⟩

/-- 題名: 検査で問題の無い証明が依頼の証拠にあれば、その命題は「証明済み」か、理由「証拠の食い違い」か「前提の矛盾」の未証明である

**An accepted proof makes its proposition "proved" in the verification report**, once
it is among the evidence of the request, unless the request also carries a validated
counterexample or a contradiction of assumptions for that proposition, or a valid
contradiction of its stated assumption set or of a subset of it anywhere in its evidence.
Then the report names the reason: "conflicting evidence" for a technical anomaly (a
validated counterexample, or evidence of the proposition that takes part in a valid
witness of an assumption set and a valid contradiction of a set contained in it — the same
set or a strict subset —, wherever in the request the other side is), "contradictory
assumptions" for a contradiction of assumptions without a valid witness for that set or a
set containing it. A product that `check` accepts is never one the verification silently does
not count.

変数:
* `c` — 判定に使う検査の一式。例: 製品が実装する検査の一式
* `r` — 検証の依頼。例: 対象テーブル `sales_daily`、実装の版 v12 の検証の依頼
* `ev` — 検査を通り、依頼の証拠に含まれる証明の証拠。例: 要件 `REQ-SALES-01` の事後条件の証明
* `p` — その証拠が対応する仕様の命題。例: 要件 `REQ-SALES-01` の事後条件 -/
theorem accepted_proof_row (c : Checkers) (r : Request) (ev : ProofEvidence)
    (h : diagnose c (.pipeline r) (.proof ev) = []) (hmem : ev ∈ r.evidence) :
    ∃ p ∈ r.spec.propositions, p.key = ev.key ∧
      (rowResult c r p = .proved ∨ rowReasons c r p = [.conflictingEvidence] ∨
        rowReasons c r p = [.invalidAssumptions]) := by
  obtain ⟨_, ⟨p, hp, hk⟩, hall⟩ := (diagnose_nil_iff c (.pipeline r) (.proof ev)).1 h
  obtain ⟨hrv, hcol⟩ := hall p hp hk
  obtain ⟨hg, heq⟩ := requirementVerdict_decisive c r p ev (Or.inl hrv)
  have hpr : HasVerdict c r p .proved := ⟨ev, hmem, hk.symm, heq ▸ hrv⟩
  refine ⟨p, hp, hk, ?_⟩
  by_cases ha : HasAnomaly c r p
  · exact Or.inr (Or.inl (by simp [rowReasons, rowOutcome, hg, ha]))
  · by_cases hi : HasVerdict c r p .invalidAssumptions
    · exact Or.inr (Or.inr (by simp [rowReasons, rowOutcome, hg, ha, hpr, hi]))
    · exact Or.inl ((rowResult_proved_precheck c r p).2
        ⟨hg, hcol, hpr, fun hr => ha (Or.inl (hasConflict_of_proved c r p hg hpr hr)), hi,
          fun hs => ha (Or.inr hs)⟩)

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

/-- 題名: 成果物の検査が終了コード 0 で終わるのは、成果物が受け入れられるとき、かつそのときに限る（ツールの出力に依らない）

**The check exits with 0 exactly for acceptable products** — whatever the tools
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
  | .requirement _ => r

/-- 題名: 成果物を検証の依頼に出しても、依頼の仕様・実装の識別・対象テーブルは変わらない

**A proof cannot change what is to be proved**: presenting evidence leaves the
specification, the implementation identity and the target as they are. A requirement
draft is never taken into a request by Flowtract. -/
theorem proof_keeps_requirement (r : Request) (p : Product) :
    (withEvidence r p).spec = r.spec ∧ (withEvidence r p).impl = r.impl ∧
      (withEvidence r p).target = r.target := by
  cases p <;> exact ⟨rfl, rfl, rfl⟩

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
  /-- An ambiguity is put to the person; it is not resolved by choosing a reading. Documents
  that contradict each other are such an ambiguity. -/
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
  /-- What is written for people is written under its role (`Flowtract.Describe`), in the
  fields the project's types have: summary, scope, what is out of scope, what has to be
  confirmed outside (with an example of how, if one is known), limits, trust boundary.
  Writing a usage scene for every condition is a required step of the work: who, in what
  situation, wants to do what. Premises, conclusion, and the definitions and theorems
  involved are not repeated in words: they are derived from the proposition. A scene is not
  invented: where it is not known, the person is asked; until then the field stays empty and
  is reported. A missing scene never prevents a verification. -/
  | describeByRole
  /-- A specification is finished only when a person who cannot read Lean can review it. With
  the requirement, its conditions, the formal propositions, the premises and the things to
  confirm outside, the standard products are: a human title for every formal proposition
  (the paragraph `題名:` of its documentation comment, never stronger than the proposition);
  words for the definitions the propositions use, written once per definition
  (`reading_noun`, `reading_phrase`), names for the variables of a declaration
  (`reading_names`) and templates where a term has arguments; `reading_keep` with a reason
  for a name that is right as it is. The quality check of the readings that `flowtract docs`
  writes (`quality.json`, `Flowtract.Reading.Quality`) lists what is still missing, at its
  requirement, condition and declaration: work through the classes `missing` and `metadata`.
  The check is not a verification and says nothing about whether a person understands the
  readings (docs/lean-spec-conventions.md §14). -/
  | makeReviewable
  /-- Requirements that are not being changed keep their keys, statements and
  assumptions; a retired key names nothing else later; the project as it was is kept, built,
  for the difference the reviewers see. -/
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
  /-- A requirement, a condition, a statement or an assumption is never weakened, narrowed or
  removed in order to make a proof pass; such a change is a change of the requirement, which
  its owner decides. -/
  | neverWeakenToProve
  /-- That a proof could not be written is not reported as a violation of the requirement: only
  a counterexample that `verify` confirmed shows a violation, and only in the formal model. -/
  | unprovedIsNotViolation
  /-- When the satisfiability goal cannot be proved, the assumptions are examined for a
  contradiction and the proof method for what is missing. The report says which of the two it
  is, and never presents a failed proof of satisfiability as a proved contradiction. -/
  | investigateSatisfiability
  /-- What is reported about a premise the AI introduces, and who decides about it.
  `Directive.text` is the only place this rule is written out: the instructions, the work
  package and `describe` print it, the skill points to it. -/
  | justifyAddedPremise
  /-- A contract of external processing says what that processing is known to do, as weakly as
  possible: it is no requirement in another form, it is not made stronger because a proof needs
  it, and it stands for no processing that has a semantics of its own. -/
  | contractSaysWhatIsKnown
  /-- An input that several statements read may change between them. A requirement that needs
  the readings told apart names the one it is about (`Flowtract.Verify.ReadNames`); which one
  that is, is a question to the person. -/
  | nameTheReading
  /-- A change of the SQL (the implementation) and a change of the business requirement are
  kept apart; which of the two is at fault is put to the people who own them. A proposition the
  SQL violates stays, and a counterexample is written for it. -/
  | separateImplementationAndRequirement
  /-- What the present SQL does is not taken as the business requirement: a requirement is
  written from what the people who use the table need, not copied from the query. Examining the
  source and the compiled artifacts of an existing pipeline is allowed and is the AI's own work:
  Flowtract hands them over in no task about a requirement
  (`Cli.authoring_takes_no_pipeline`). -/
  | sqlIsNotTheRequirement
  /-- A counterexample uses as few rows and as simple values as show the violation; no formal
  minimality is asked for. -/
  | smallCounterexamples
  /-- Products contain no information specific to an environment (project or dataset ids,
  accounts, paths, credentials) and no real data unless it is needed and permitted. -/
  | noEnvironmentData
  /-- Where compile variables, the date, environment variables or other conditions of the
  compilation can change the SQL, the conditions that could matter are listed, so that people
  decide which compiled artifacts to verify; only the artifacts given are verified. -/
  | listCompileConditions
  /-- Nothing outside the object of the verification — conditions without a formal
  proposition, assumptions to be confirmed outside, trust boundaries, compile conditions that
  were not verified — is described as verified. -/
  | noClaimBeyondVerification
  deriving DecidableEq, Repr

/-- **The text of a rule**, as `describe` and the instruction texts print it. Fixed English
sentences; the rule decides nothing and no check reads it.

意味: 作業の規則の文。`describe` と作業の説明の文章が、規則ごとに示す決まった英文。規則は検査ではなく、
この文は判定に使われない。 -/
def Directive.text : Directive → String
  | .useListedDefinitions => "Use only the definitions, types and library modules the package lists (and the Lean standard library)."
  | .stayWithinSupport => "What is outside the supported fragment is reported as unsupported; it is never worked around or approximated. " ++ Cli.assertionDependency ++ "."
  | .writeLean => "The requirement is written in Lean; purpose and background go into documentation comments. No natural-language requirement file is produced."
  | .askWhenAmbiguous => "An ambiguity is put to the person who owns the requirement; it is not resolved by choosing a reading. The same holds when documents contradict each other: formalize what they agree on, write the disputed point as a condition without a proposition with the question as the reason, and report the question with both places. Never write a requirement or an assumption that takes both to be true."
  | .stateWhatMustHold => "The title of a requirement is a sentence that says what has to hold. Each condition says concretely what must be the case and names the statements that express it; a condition without a statement stays visibly without one."
  | .connectToPurpose => "Where the project writes purposes, goals and means, a requirement is listed under the means it makes work, and its purpose text says why. Nothing is linked only to fill the tree."
  | .explainAndCompare => "Definitions and variables carry, in documentation comments, the meaning and an example a reader needs. Before reporting, every text is read against its statement; a text that says more, less or something else is corrected or reported."
  | .describeByRole => "What is written for people goes under its role (summary, scope, out of scope, what to confirm outside, limits, trust boundary). Writing a usage scene for every condition is a required step: who, in which situation, wants to do what. A scene is not invented: if it is not known, ask the person. If nobody can be asked, leave the field empty and tell the user which conditions have none; the step is then done."
  | .makeReviewable => "A specification is finished only when a person who cannot read Lean can review it: a human title for every formal proposition (`題名:`), words for the definitions it uses (`reading_noun`, `reading_phrase`), names for variables (`reading_names`), `reading_keep` with a reason; their forms are in the instructions of the work package. Run `flowtract docs` and work through the classes `missing` and `metadata` of `quality.json` for the target; what the class `confirm` lists stays as it is when it is right. The quality check is not a verification."
  | .keepUnchangedRequirements => "Requirements that are not being changed keep their identifiers, statements and assumptions, and the identifier of a retired requirement or proposition is not given to another one. Before the first change, keep a copy of the built Lean project (with its `.lake`): `flowtract docs … --baseline <that copy>` shows the people who review what changed."
  | .proveGivenGoal => "Prove the generated goal as given; do not restate it, and do not edit the generated module."
  | .noProofShortcut => "No omitted proof, no additional axiom, no evaluation that bypasses the kernel: the proof must pass the kernel check and the axiom audit."
  | .stopIfUnavailable => "Do not work from a package that lists unavailable content (`usable` is false); report what is missing."
  | .writeToDestination => "Write only the products of the task, into their destination; never into the generated files or the build area."
  | .checkBeforeReporting => "Run the check on the product and correct it from the reported problems before reporting."
  | .reportOpenItems => "Report what Flowtract does not judge (listed under `notJudged`), so that people review it."
  | .neverWeakenToProve => "Never weaken, narrow or remove a requirement, a condition, a statement or an assumption in order to make a proof pass. Such a change is a change of the requirement, which its owner decides."
  | .unprovedIsNotViolation => "A proof that could not be written is not a violation of the requirement. Only a counterexample that `flowtract verify` confirmed shows a violation, and only in the formal model. After a change of the SQL every proposition can be reported as not proved, for a right change and a wrong one alike. To judge several proposals for the SQL, verify each in a copy of its own (pipeline, compiled artifacts, Lean project) and give for each a proof or a confirmed counterexample; without either, say that it is undecided."
  | .investigateSatisfiability => "If the satisfiability goal of a set of assumptions cannot be proved, examine whether the assumptions contradict each other and whether the proof method is missing something. Report a contradiction only when you proved it in Lean; otherwise report that satisfiability is unproved, with the cause you suspect and what you tried. A failed proof of satisfiability is never a proved contradiction. Write the witness with at least one row in every table the assumptions speak about: empty tables satisfy most assumptions, and Flowtract accepts such a witness although it does not show that the assumptions can hold on data. If you find a witness with empty tables only, tell the user."
  | .justifyAddedPremise => "If a goal needs a premise the specification does not state, you may propose it and write a proof under it in a working copy; adding it to the specification is the owner's decision. For every premise you introduce, report (a) why the proof needs it; (b) the ground for believing it; (c) which inputs the guarantee no longer covers because of it: a premise can narrow what is guaranteed; (d) how it can be confirmed on the real data (a test or an assertion of the pipeline, for example; a table under verification may name a Dataform assertion in its `dependencies`, and a failing assertion then stops the table, but Flowtract does not assume that it holds); (e) of which kind it is, naming every kind that applies: already guaranteed by the business; guaranteed by a schema or an external system; newly proposed by you for the proof; to be confirmed on real data or by an outside test; needing a judgement of the business, validity not confirmed. The first two kinds need a source you can name. That a proof succeeds under a premise confirms neither the premise nor that it is right for the business: leave that judgement to the people who own the requirement. A premise about the rows a table of the pipeline holds before the run is one the pipeline has to keep by itself: propose with it the requirement that says the same of the rows after the run, to be proved for the creation, the update and the full refresh. Without that requirement the premise can hide a defect of the SQL. The exception is what only the outside can give, such as that the records are older than the run, or a property of data from before the pipeline existed. State it no stronger than the proof needs: about the rows and columns concerned only, a bound no tighter than necessary, and nothing that follows from the schema, from the SQL or from another premise. What counts is how much it restricts the inputs, not how many premises there are. Never add or change a premise silently, or only to keep an existing proof passing."
  | .contractSaysWhatIsKnown => "A contract of external processing (a model, a remote or a user-defined function) is a premise about something Flowtract cannot look into. Write one only for processing the SQL calls and that has no semantics in the formal model; `flowtract translate` names it. State what its documentation promises and nothing because a proof would need it: not that equal inputs give equal results, that a value is not NULL, how many rows come back or that a call succeeds, unless there is a ground for it. It speaks about the arguments and the result of one call, never about what the final table has to satisfy: a requirement in the form of a contract proves nothing. For every clause report the ground (documentation, an observation, an agreement), what is no longer covered because of it and how it can be confirmed. If a proof fails for want of a clause, first look for a change of the SQL that handles the case (a NULL, a failure, a missing row); a stronger contract is a proposal to its owner. A contract that permits a failure of the statement makes normal execution unprovable, and that is the right result as long as the failure is possible."
  | .nameTheReading => "An input table that several statements of a run read can change between them, so each reading has a name of its own, `<table>@<reader>`; `flowtract translate` lists the names with the statements they stand for (member `readings`); an input that is not listed there keeps its plain name. In a statement, look up one table at a time and write its name as a text, or as texts joined with `++`. Ask of every requirement whether it needs the readings told apart, not whether they are the same. If it holds whichever reading is meant (\"the order number is not NULL\"), no reading is named. If it depends on the reading (\"the sales add up to the order amounts\"), name the reading. Where the business text does not say which reading is meant, ask the person; never choose one, and never take the last one. Do not assume that a table stays unchanged during the run because a proof needs it: that is a premise like any other. State the weakest that suffices (`everyRead`, `fixedRows`, `rowsOnlyAdded`, `unchanged` in `Flowtract.Verify.Reads`) and what of the operation is its ground."
  | .separateImplementationAndRequirement => "Keep a change of the SQL (the implementation) apart from a change of the business requirement. When the two disagree, put the question which one is at fault to the people who own them. If you find that the SQL does not satisfy a requirement as it is worded, keep its proposition as worded, look for a counterexample and let `flowtract verify` confirm it (the instructions of the task `prove` say how), and report it with the question. Do not reword the proposition to fit the SQL, and do not turn it into a condition without a proposition: the violation would then be missing from the result. That `verify` ends with 1 is the right result until they have decided."
  | .sqlIsNotTheRequirement => "To learn what an existing pipeline does, read its source code and compiled artifacts yourself. Do not take what the present SQL does as the business requirement: write the requirement from what the readers of the table need, not by copying the query. The usual case is NULL: that the query drops or keeps a row because a column is NULL (`WHERE NOT x` drops it when x is NULL), or gives NULL, is a fact of the SQL and not a decision of anyone. Ask what the readers want for NULL; until it is answered, write it as a condition without a proposition, with the open question as the reason, and not into the statement or its wording as if it were decided."
  | .smallCounterexamples => "A counterexample uses as few rows and as simple values as show the violation. No formal minimality is required."
  | .noEnvironmentData => "Put no information specific to an environment (project or dataset ids, accounts, local paths, credentials) and no real data into the products unless it is needed and permitted."
  | .listCompileConditions => "Where compile variables, the date, environment variables or other conditions can change the compiled SQL, list the conditions that could matter so that people decide which compiled artifacts to verify. Only the artifacts given are verified."
  | .noClaimBeyondVerification => "Never describe as verified what lies outside the verification: conditions without a formal proposition, assumptions to be confirmed outside, trust boundaries, compile conditions and artifacts that were not verified."

/-- The rules of every task. -/
def commonDirectives : List Directive :=
  [.stopIfUnavailable, .writeToDestination, .checkBeforeReporting, .reportOpenItems,
   .neverWeakenToProve, .noEnvironmentData, .noClaimBeyondVerification]

def taskDirectives : Task → List Directive
  | .formalize =>
    [.useListedDefinitions, .stayWithinSupport, .writeLean, .askWhenAmbiguous,
     .stateWhatMustHold, .connectToPurpose, .explainAndCompare, .describeByRole,
     .makeReviewable, .sqlIsNotTheRequirement, .separateImplementationAndRequirement,
     .justifyAddedPremise, .contractSaysWhatIsKnown, .nameTheReading, .listCompileConditions] ++ commonDirectives
  | .amend =>
    [.useListedDefinitions, .stayWithinSupport, .writeLean, .askWhenAmbiguous,
     .stateWhatMustHold, .connectToPurpose, .explainAndCompare, .describeByRole,
     .makeReviewable, .keepUnchangedRequirements, .sqlIsNotTheRequirement,
     .separateImplementationAndRequirement, .justifyAddedPremise, .contractSaysWhatIsKnown, .nameTheReading,
     .listCompileConditions] ++
      commonDirectives
  | .prove =>
    [.proveGivenGoal, .noProofShortcut, .useListedDefinitions, .stayWithinSupport,
     .unprovedIsNotViolation, .investigateSatisfiability, .justifyAddedPremise,
     .contractSaysWhatIsKnown, .nameTheReading, .smallCounterexamples, .separateImplementationAndRequirement,
     .listCompileConditions] ++ commonDirectives
  | .repair =>
    [.noProofShortcut, .askWhenAmbiguous, .stayWithinSupport, .keepUnchangedRequirements,
     .unprovedIsNotViolation, .investigateSatisfiability, .justifyAddedPremise,
     .contractSaysWhatIsKnown, .nameTheReading, .smallCounterexamples, .separateImplementationAndRequirement,
     .sqlIsNotTheRequirement] ++ commonDirectives

/-- 題名: どの作業の規則にも、全作業に共通の規則（利用できない内容があれば止める、出力先にだけ書く、報告前に検査する、判断しない事項を報告する）がすべて含まれる

Every task carries the common rules. -/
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
  | compile
  | getPackage
  | produce
  | check
  | correct
  | verify
  | reportOpenItems
  | generateCatalog
  deriving DecidableEq, Repr

def workflow : List Step :=
  [.compile, .getPackage, .produce, .check, .correct, .verify, .reportOpenItems, .generateCatalog]

/-- The operation of the command line a step uses; `none` for the AI's own work. Every
operation is described by `Cli.describe` (`Cli.describe_complete`). -/
def Step.operation : Step → Option Operation
  | .compile => none
  | .getPackage => some .instruct
  | .produce => none
  | .check => some .check
  | .correct => some .instruct
  | .verify => some .verify
  | .reportOpenItems => none
  | .generateCatalog => some .docs

/-- The text of what Flowtract does not judge, as `describe` and the instruction texts print it. -/
def NotJudged.text : NotJudged → String
  | .fidelity => "Whether the statements say what was intended."
  | .validity => "Whether the requirement is the right requirement."
  | .completeness => "Whether a requirement is missing: only that every given formal proposition is verified is checked, not that the requirements are complete."
  | .assumption => "Whether an assumption is acceptable and holds in the real environment."
  | .wordingAndConnection => "Whether titles, purposes, conditions, usage scenes and explanations are apt and agree with the statements, and whether a requirement serves the means, goal and purpose it is listed under."
  | .rulesFollowed => "Whether the rules of the task were followed: the products are checked instead."

/-- The text of a step of the work. -/
def Step.text : Step → String
  | .compile => "Compile the pipeline with Dataform or dbt, outside Flowtract, and again after every change of its code or of what the compiled SQL depends on (writing or changing a requirement needs no compiled artifact; proving and verifying do). For dbt use `dbt compile` without `--no-introspect`, `--empty` or a selection: such results are refused."
  | .getPackage => "Get the work package of the task (`flowtract instruct`)."
  | .produce => "Write the product (a requirement draft or proofs) in the Lean project."
  | .check => "Check the product (`flowtract check`); a passing check is not a verification."
  | .correct => "Correct the product from the reported problems: for a requirement, `flowtract instruct --task repair --artifact requirement` gives them back with the package; for proofs, `flowtract check --artifact proof` lists them and `flowtract instruct --task prove` gives the goals again."
  | .verify => "Verify the final table (`flowtract verify`), once requirements and proofs pass the check: only this establishes a verification (exit code 0). After a change of the SQL or of a requirement, verify again."
  | .reportOpenItems => "Report to the people who own the requirement what Flowtract does not judge and what is still open."
  | .generateCatalog => "Generate the catalog for people to review: `flowtract docs` writes its data, `flowtract docs-site` makes the page `flowtract-catalog.html` of it."

/-- What `describe` tells about one task: the products, the rules with their texts, and the
operation that checks the products.

意味: `describe` が作業の種類 1 つについて示すもの。成果物の種類、規則（名前と文）、成果物を検査する
操作。 -/
structure TaskDoc where
  task : Task
  products : List ProductKind
  directives : List (Directive × String)
  check : Operation

/-- The description of the work for external AI: every task with its products and rules, the
steps of the work, and what Flowtract does not judge. It is computed from the same definitions
the work packages use.

意味: 外部の AI 向けの作業の説明。作業の種類ごとの成果物と規則、作業の手順、Flowtract が判断
しない事項。作業パッケージが使うのと同じ定義から求める。 -/
structure WorkDescription where
  tasks : List TaskDoc
  workflow : List (Step × Option Operation × String)
  notJudged : List (NotJudged × String)

def allTasks : List Task := [.formalize, .amend, .prove, .repair]

def workDescription : WorkDescription :=
  { tasks := allTasks.map fun t =>
      ⟨t, taskProducts t, (taskDirectives t).map fun d => (d, d.text), .check⟩
    workflow := workflow.map fun s => (s, s.operation, s.text)
    notJudged := notJudged.map fun n => (n, n.text) }

/-- 題名: 作業の説明は、どの作業の種類についても、作業パッケージが渡すのと同じ規則（文つき）と成果物の種類を、同じ順で示す

**What `describe` tells an AI about a task is what the work package of that task carries**:
for every task there is exactly one entry, and its rules, in order, are the rules of the work
package of that task (`package_current`), each with its text, and its products are the kinds
of product of the task.

変数:
* `t` — 作業の種類。例: 証明（`prove`） -/
theorem workDescription_task (t : Task) :
    ∃ d ∈ workDescription.tasks, d.task = t ∧ d.directives.map (·.1) = taskDirectives t ∧
      (∀ x ∈ d.directives, x.2 = x.1.text) ∧ d.products = taskProducts t ∧
      (workDescription.tasks.filter (·.task == t)).length = 1 := by
  refine ⟨⟨t, taskProducts t, (taskDirectives t).map fun d => (d, d.text), .check⟩, ?_, rfl, ?_,
    ?_, rfl, ?_⟩
  · cases t <;> simp [workDescription, allTasks]
  · simp [List.map_map, Function.comp_def]
  · intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨d, _, rfl⟩ := hx
    rfl
  · cases t <;> decide

/-! ## The work package -/

/-- What the running tool knows and can render.

意味: 実行中のツールが知っていて、作業パッケージに書き出せる情報。ツールの版と意味論のダイジェスト、
使ってよいライブラリの定義、識別値に対応する Lean の文、定義どうしの依存、SQL から
得た Lean のコード、証明目標の Lean の文など。

例: Flowtract のある版が持つ定義ライブラリと、仕様のディレクトリから読み取った命題の Lean の文。 -/
structure Context where
  /-- 意味: ツールの名前と版の一覧。Flowtract 本体のバージョン（利用者向けの識別情報）を含む。 -/
  toolVersions : List (String × String)
  /-- 意味: 実行中のツールの意味論のダイジェスト（証明目標の意味を定める定義とその依存の内容から
  機械的に計算した識別値。`Checkers.semantics` と同じ値）。手で付ける版名ではない。 -/
  semanticsDigest : Digest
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
  /-- The proposition the goal is for. -/
  key : String × ObligationKind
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
  | goal (key : String × ObligationKind)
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
  /-- Correct a product that was checked. -/
  | repair (s : Subject) (p : Product)

def Work.task : Work → Task
  | .formalize .. => .formalize
  | .amend .. => .amend
  | .prove _ => .prove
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
  /-- 意味: この作業パッケージを作ったツールの意味論のダイジェスト。証明目標はこの意味論のもとで
  述べられる。別のダイジェストのツールで作った証明は、検査のときに別の証明目標についての証拠に
  なり、使われない。 -/
  semanticsDigest : Digest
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
  /-- 意味: 対応している関数とシグネチャの表。変換を実行して作ったもの。 -/
  functions : List GoogleSql.Tree.SupportedFunction
  /-- 意味: 証明すべき証明目標の一覧。命題ごとに一つで、それぞれ Lean の文を伴う。 -/
  goals : List GoalInput
  /-- The closure, as Lean. -/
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
    ⟨p.key, genGoal r.spec r.impl.version p (r.spec.statedFor p),
      ctx.goalText (genGoal r.spec r.impl.version p (r.spec.statedFor p))⟩

def nodesOf (ctx : Context) (r : Request) : List NodeInput :=
  r.impl.closure.map fun x => ⟨x.1, x.2, ctx.lowered x.2⟩

-- The table of the functions is computed when a package is made, not when a program starts.
set_option compiler.extract_closed false in
/-- 意味: どの作業にも共通する、作業パッケージの土台。作業の種類、ツールの版と意味論のダイジェスト、その
作業の規則、ライブラリの定義（本体つき）、成果物の出し方、検査の操作、
対応している関数の表、Flowtract が判断しないことの一覧、作業の手順を含む。対象、現行の要件、命題、証明目標、
ノードはまだ入っていない。

例: 「要件の改訂」の土台。ここに現行の要件の内容を足して、改訂の作業パッケージにする。 -/
def basePackage (ctx : Context) (t : Task) : Package :=
  { task := t
    toolVersions := ctx.toolVersions
    semanticsDigest := ctx.semanticsDigest
    directives := taskDirectives t
    target := none
    current := none
    imports := ctx.imports
    definitions := materials ctx ctx.library
    statements := []
    undetermined := []
    functions := GoogleSql.Tree.supportTable ()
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

/-- The content of a repair package, before the product and its diagnostics are added. -/
def repairBase (ctx : Context) : Subject → Product → Package
  | .pipeline r, _ => withPipeline ctx r (basePackage ctx .repair)
  | .draft target, .requirement d =>
    { withRequirement ctx d (basePackage ctx .repair) with target := some target }
  | .draft target, _ => { basePackage ctx .repair with target := some target }

/-- **The work package.**

意味: 作業ごとに組み立てる作業パッケージ。新しい要件の作成では土台に対象だけを足し、改訂
では現行の要件の内容を、証明ではパイプラインの証明目標とノードを、修正では直す成果物と
その診断およびツールのメッセージを足す。

例: 「`sales_daily` の要件の改訂」の作業に対する、現行の要件と参照する定義を含むパッケージ。 -/
def package (c : Checkers) (ctx : Context) : Work → Package
  | .formalize target => { basePackage ctx .formalize with target := some target }
  | .amend current =>
    { withRequirement ctx current (basePackage ctx .amend) with
      target := some current.spec.target }
  | .prove r => withPipeline ctx r (basePackage ctx .prove)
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

/-- 題名: 作業パッケージが使えることと、挙げた定義・文・証明目標・ノードのすべてに Lean の文が付き、依存が未確定の文が無いことは同値

**A digest alone is never enough, and missing dependency information is not "no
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

/-- 題名: 作業パッケージの作業の種類・ツールの版・意味論のダイジェスト・取り込むモジュール・規則・判断しない事項・対応している関数の表は、実行中のツールと作業の種類のとおりである

**The package is that of the running tool**: its versions, its
library modules, the rules of the task, what Flowtract does not judge, and the table of the supported functions. -/
theorem package_current (c : Checkers) (ctx : Context) (w : Work) :
    (package c ctx w).task = w.task ∧
    (package c ctx w).toolVersions = ctx.toolVersions ∧
    (package c ctx w).semanticsDigest = ctx.semanticsDigest ∧
    (package c ctx w).imports = ctx.imports ∧
    (package c ctx w).directives = taskDirectives w.task ∧
    (package c ctx w).notJudged = notJudged ∧
    (package c ctx w).functions = GoogleSql.Tree.supportTable () := by
  cases w with
  | formalize _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | amend _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | prove _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | repair s p =>
    cases s <;> cases p <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 題名: 新しい要件の作業パッケージは対象名だけから作られ、現行の要件も証明目標も未確定のものも含まず、定義はライブラリから渡される

**新しい要件の作成には、既存のものを何も必要としない。**

対象外: 渡される定義のどれにも Lean の文が付いていること（`usable_iff` が扱う）。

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

/-- 題名: 要件の命題・前提のどれについても、依存が未確定として挙がるか、推移的に辿れる依存の定義がすべて作業パッケージに入る

**要件が依存する定義は、作業パッケージに入っているか、不足として報告される。**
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

/-- 題名: 要件の改訂の作業パッケージは、現行の要件・その対象・命題と前提のすべての文・参照する定義・依存が未確定の文の一覧を含む

**要件の変更では、現行の要件一式を受け取れる。** 作業パッケージは、現行の要件、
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

/-- 題名: 証明の作業パッケージには、仕様の命題ごとの証明目標と、依存閉包のすべてのノードが、ツールが持つ内容とともに入る

**The proof package names every goal and every node**: one goal per proposition of
the specification and every node of the closure — each with its content as far as the
tool has it. -/
theorem prove_package (c : Checkers) (ctx : Context) (r : Request) :
    (∀ p ∈ r.spec.propositions,
      ⟨p.key, genGoal r.spec r.impl.version p (r.spec.statedFor p),
        ctx.goalText (genGoal r.spec r.impl.version p (r.spec.statedFor p))⟩ ∈
        (package c ctx (.prove r)).goals) ∧
    (∀ x ∈ r.impl.closure, ⟨x.1, x.2, ctx.lowered x.2⟩ ∈ (package c ctx (.prove r)).nodes) := by
  refine ⟨fun p hp => ?_, fun x hx => ?_⟩
  · simp only [package, withPipeline, goalsOf, List.mem_map]
    exact ⟨p, hp, rfl⟩
  · simp only [package, withPipeline, nodesOf, List.mem_map]
    exact ⟨x, hx, rfl⟩

/-- 題名: 修正の作業パッケージは、成果物を、その検査が報告した問題とツールの出力とともに返す

**Repairing gives the product back with what its check reported.** -/
theorem repair_package (c : Checkers) (ctx : Context) (s : Subject) (p : Product) :
    (package c ctx (.repair s p)).product = some p ∧
    (package c ctx (.repair s p)).diagnostics = diagnose c s p ∧
    (package c ctx (.repair s p)).messages = ctx.messages p :=
  ⟨rfl, rfl, rfl⟩

end Flowtract.Assist
