import Flowtract.Obligation

/-!
# Flowtract.Authoring — what accompanies a requirement written in Lean (REQ-01, D07)

**The Lean specification is the only source of truth of a requirement.** A requirement is
its required propositions and stated assumptions, written in Lean. Natural-language
purpose, background and remarks may be written as documentation comments in the Lean
source; they are optional, they are shown by the catalog as they are, and nothing checks
them. Flowtract keeps no natural-language requirement text, no division of a text into
clauses, no correspondence between text and propositions, no exclusions and no list of
open questions; how a requirement was arrived at — a conversation with an AI, a document,
a meeting — is not recorded here.

What may accompany a requirement, and is checked if present, are **examples**: stored
data that satisfies a proposition, violates it, or lies outside the stated assumptions,
each with a checked proof of that fact (`Example`, `ExampleDenote`). Examples are
optional. One that is not what it claims to be is rejected (`rejected`,
`rejected_eq_nil_iff`).

**What this file does not establish.** Whether the propositions are the right
requirement, whether a requirement is missing, and whether a proposition says what its
author intended. These are found by people reading the catalog — with whatever help they
choose — and corrected in the Lean source.
-/

namespace Flowtract.Authoring

open Flowtract Flowtract.Sql

/-! ## Examples -/

inductive ExampleKind where
  /-- Admissible input and an output that satisfies the proposition. -/
  | satisfies
  /-- Admissible input and an output that violates the proposition. -/
  | violates
  /-- Input that violates the stated assumptions: nothing is guaranteed for it. -/
  | outOfScope
  deriving DecidableEq, Repr

/-- 意味: 要件に添える例。保存されたデータ（入力のデータベースと出力のテーブル）が、ある命題を
満たす例か、破る例か、前提の範囲外の例かを述べ、そのことの証明を伴う。例は任意で、あれば
確かめられる。

例: 命題「売上合計が入力と一致する」を満たす例として保存した、注文 3 行の入力と、その合計を
持つ出力。 -/
structure Example where
  id : String
  /-- 意味: この例がどの命題についてのものか（要件 ID と種別の組）。
  例: （`REQ-SALES-01`、事後条件）。 -/
  proposition : String × ObligationKind
  /-- 意味: 例の種類。命題を満たす例、破る例、前提の範囲外の例のいずれか。 -/
  kind : ExampleKind
  /-- Stored input database and output table.

  意味: 保存された例のデータ（入力のデータベースと出力のテーブル）の識別値。 -/
  data : Digest
  /-- Proof artifact that the data is of the stated kind. -/
  proof : Digest
  deriving DecidableEq, Repr

/-- The examples that are not what they claim to be. `ExOk` is the check of one example. -/
def rejected (ExOk : Example → Prop) [DecidablePred ExOk] (examples : List Example) :
    List Example :=
  examples.filter fun e => decide (¬ ExOk e)

/-- No example is rejected exactly if every example passes its check. -/
theorem rejected_eq_nil_iff (ExOk : Example → Prop) [DecidablePred ExOk]
    (examples : List Example) : rejected ExOk examples = [] ↔ ∀ e ∈ examples, ExOk e := by
  simp [rejected, List.filter_eq_nil_iff]

/-! ## Meaning of an example -/

/-- What an example of a kind establishes, for the statement `st` under the assumptions
`as`: the stored data `d` is an input database and an output table such that
* `satisfies`: the assumptions hold and the output satisfies the statement;
* `violates`: the assumptions hold and the output violates the statement;
* `outOfScope`: the assumptions do not hold.

意味: ある種類の例が、実際にその種類の例であること。保存されたデータ `d` が入力の
データベースと出力のテーブルであり、「満たす例」なら前提が成り立って出力が命題を満たし、
「破る例」なら前提が成り立って出力が命題を破り、「範囲外の例」なら前提が成り立たないこと。

例: 前提「`orders` の `customer_id` 列は NULL でない」を満たす入力と、命題「売上合計が入力と
一致する」に合わない出力の組は、「破る例」である。 -/
def ExampleDenote (E : Elab) (as : AssumptionSet) (st : Digest) (k : ExampleKind) (d : Digest) :
    Prop :=
  ∃ rd db t, E.lib.req st = some rd ∧ E.lib.sample d = some (db, t) ∧
    match k with
    | .satisfies => asDenote E as db ∧ rd.post db t
    | .violates => asDenote E as db ∧ ¬ rd.post db t
    | .outOfScope => ¬ asDenote E as db

/-- A satisfying example shows that the stated assumptions are satisfiable and that the
statement can hold on an admissible input: the proposition is not vacuous. -/
theorem satisfies_nonvacuous {E : Elab} {as : AssumptionSet} {st d : Digest}
    (h : ExampleDenote E as st .satisfies d) :
    satDenote E as ∧ ∃ rd db t, E.lib.req st = some rd ∧ asDenote E as db ∧ rd.post db t := by
  obtain ⟨rd, db, t, hrd, _, ha, hp⟩ := h
  exact ⟨⟨db, ha⟩, rd, db, t, hrd, ha, hp⟩

/-- A violating example shows that the statement does not follow from the stated
assumptions alone: the proposition constrains the output. -/
theorem violates_nontrivial {E : Elab} {as : AssumptionSet} {st d : Digest}
    (h : ExampleDenote E as st .violates d) :
    ∃ rd, E.lib.req st = some rd ∧ ¬ ∀ db t, asDenote E as db → rd.post db t := by
  obtain ⟨rd, db, t, hrd, _, ha, hp⟩ := h
  exact ⟨rd, hrd, fun hall => hp (hall db t ha)⟩

/-- An out-of-scope example shows an input for which nothing is guaranteed. -/
theorem outOfScope_outside {E : Elab} {as : AssumptionSet} {st d : Digest}
    (h : ExampleDenote E as st .outOfScope d) : ∃ db, ¬ asDenote E as db := by
  obtain ⟨_, db, _, _, _, ha⟩ := h
  exact ⟨db, ha⟩

end Flowtract.Authoring
