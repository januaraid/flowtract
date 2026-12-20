import Flowtract.Rejections

/-!
# Flowtract.ReviewModel — what a report shows of one requirement besides its rows

Derived mechanically from a specification and a verification request, for the report
(`Flowtract.Report`):

* the counterexamples. One is shown only if it was validated against the generated goal
  under the stated assumptions and the proposition has no conflicting evidence
  (`refutation_sound`), and every validated counterexample of a proposition without
  conflicting evidence is shown (`refutation_complete`). Where the checkers accepted both a
  proof and a counterexample of a proposition, or the evidence of a proposition takes part in
  a witness and a contradiction of the same assumption set (`Flowtract.HasAnomaly`), its
  counterexamples are not listed here: the conflicting evidence appears in the diagnostics of
  the report (`Flowtract.conflict_reported`, `Flowtract.assumptionConflict_reported`) and
  every piece of evidence stays in the row of the proposition, so that no side is shown as if
  it had prevailed.

How the requirements themselves are shown to people is the catalog (`Flowtract.Catalog`,
`Flowtract.Describe.Check.system_shown`).
-/

namespace Flowtract.Review

open Flowtract

/-! ## Counterexamples -/

/-- What a counterexample is a counterexample **of**.

* `formalModel` — the generated goal is false in the formal semantics: some outcome the
  model permits violates the statement. The model over-approximates the engine (permitted
  results of nondeterministic functions, errors that may or may not surface), so such an
  outcome need not be one the real engine can produce.
* `realizable` — the violation occurs in the real environment. Showing this requires a
  theorem that transfers the model counterexample to real runs. The specification has no
  such theorem, and nothing is ever shown with this scope (`refutation_formal_only`).

A violation **observed on real data** is neither: Flowtract has no access to data, and
such an observation is made and kept outside. -/
inductive RefutationScope where
  /-- 意味: 形式モデルの上での反例であること。モデルが許す結果のどれかが文に反するという意味で、実際の実行環境で起こるとは限らない。 -/
  | formalModel
  | realizable
  deriving DecidableEq, Repr

/-- A validated counterexample, as shown: the proposition, its statement, the stated
assumptions the counterexample satisfies, the stored witness, its scope, and the **target
table** whose output violates the statement.

`closure` is the whole dependency closure of the verified version — the pipeline the
counterexample runs through. It is context, **not a diagnosis**: it does not say which
node causes the violation. Rows, columns and the faulty node are not identified.

意味: 検査を通った反例 1 件を表示する姿。どの命題のどの文に対する反例か、反例が満たす前提、保存されている反例の実体、反例の及ぶ範囲、対象テーブル、通過するパイプライン全体を持つ。どのノードが原因かは示さない。

例: `sales_daily` の事後条件「合計は負にならない」に対する、形式モデル上の反例。 -/
structure Refutation where
  /-- 意味: 反例が反する命題の識別子と保証の種類の組。 -/
  key : String × ObligationKind
  /-- 意味: 反例が反する Lean の文の内容識別子。 -/
  statement : Digest
  /-- 意味: 反例が満たしている、その命題に明示された前提。 -/
  assumptions : AssumptionSet
  witness : Digest
  /-- 意味: 反例の及ぶ範囲。形式モデルの上での反例か、実環境で起こる反例か。表示されるのは常に前者である。 -/
  scope : RefutationScope
  /-- 意味: 出力が文に反する対象テーブルの名前。

  例: `sales_daily`。 -/
  target : String
  /-- 意味: 検証された実装の版の依存の全体（反例が通過するパイプラインのノード名と内容識別子）。文脈として示すもので、原因の診断ではない。 -/
  closure : List (String × Digest)
  deriving DecidableEq, Repr

/-- A counterexample is shown only if the verification of the proposition takes place
inside the formalized semantics (`requirementVerdict`, `propositionPrecheck`): for an
unsupported construct the semantics permits every outcome, for an unchecked closure the
goal is not about the compiled artifact, and for a statement that is not defined the goal
is false whatever the implementation does; a counterexample there would say nothing about
the real pipeline. The size of a counterexample is not part of what is shown: the
specification defines no notion of a minimal counterexample. -/
def refutationOf (c : Checkers) (r : Request) (p : PropSpec) (e : ProofEvidence) :
    Option Refutation :=
  match e.artifact with
  | .counterexample w =>
    if e.key = p.key ∧ requirementVerdict c r p e = .refuted
    then some ⟨p.key, p.statement, r.spec.statedFor p, w, .formalModel, r.spec.target,
      r.impl.version.closure⟩ else none
  | _ => none

/-- 意味: 検証の依頼 `r` について表示する反例の一覧。仕様の命題ごとに、依頼に添えられた証拠のうち、検査器が反例として確認したものを集める。ただし、検証の仕組みに技術的な異常のある命題（`HasAnomaly`: 検査を通った証明と確認済みの反例の両方が出されている、またはその命題の証拠が、前提の集合の充足可能性の証人と、その集合に含まれる集合（同じ集合か真部分集合）の矛盾の証明の食い違いに加わっている。食い違いの相手はほかの命題の証拠でもよい）の反例は、ここには並べない。その命題については検査器の答えが矛盾しており、反例の側だけが成り立ったように見せないためである。その反例は、命題の行の証拠の一覧に判定とともに現れ、証明と反例の矛盾の場合は報告書の矛盾の診断にも並ぶ。

例: `sales_daily` の依頼に添えられた証拠のうち、反例と確認された 1 件。同じ命題に検査を通った証明もあれば、その反例は並ばない。 -/
def refutations (c : Checkers) (r : Request) : List Refutation :=
  r.spec.propositions.flatMap fun p =>
    if HasAnomaly c r p then [] else r.evidence.filterMap (refutationOf c r p)

/-- 題名: 要件の判定が反証なら、その命題の検査は形式化された意味論の中で行え、証拠の判定も反証である -/
theorem requirementVerdict_refuted {c : Checkers} {r : Request} {p : PropSpec}
    {e : ProofEvidence} (h : requirementVerdict c r p e = .refuted) :
    propositionPrecheck c r p = none ∧
      evidenceVerdict c r.spec r.impl.version p e = .refuted := by
  obtain ⟨hg, heq⟩ := requirementVerdict_decisive c r p e (Or.inr h)
  exact ⟨hg, heq ▸ h⟩

/-- 題名: （検査器が健全なら）表示される反例は依頼の命題のもので、検証した版の形式意味論のもとで、その証明目標は成り立たない

A counterexample is shown only if the checkers validated it and the proposition has no
technical anomaly (no accepted proof of the same proposition; no evidence of the
proposition that takes part in an accepted witness together with an accepted contradiction
of the same assumption set): the generated goal for
the proposition, under the stated assumptions, is false **in the formal semantics** of
the verified version — a checked and supported version whose closure has formal
semantics, with the statement defined and typed for the target, so that the goal is not
false merely for lack of a definition (`refuted_semantics`). The target and the closure
shown are those of that version. Nothing is claimed about real runs.

変数:
* `E` — 信頼される翻訳（コンパイル済み SQL と要件ライブラリが表す意味）。例: 要件の文の識別子を「売上金額は負にならない」という条件に対応づける翻訳
* `c` — 検査器の一式（証明や反例を確認する外部の検査）。例: Lean の核による証明の検査と反例の検査
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `x` — 表示される反例。例: 事後条件「合計は負にならない」に対する反例
* `p` — その反例が反する仕様の命題。例: 事後条件「合計は負にならない」 -/
theorem refutation_sound (E : Elab) (c : Checkers) (hc : CheckersSound E c) (r : Request)
    (x : Refutation) (hx : x ∈ refutations c r) :
    ∃ p ∈ r.spec.propositions, x.key = p.key ∧ x.statement = p.statement ∧
      x.assumptions = r.spec.statedFor p ∧ x.target = r.spec.target ∧
      x.closure = r.impl.version.closure ∧
      VersionValid c r.spec.target r.impl.version r.closureOrder ∧
      closureStatus c r.impl.version = .supported ∧ ReqTypeValid c r p ∧
      OutputColumnsValid c r p ∧
      ¬ HasAnomaly c r p ∧
      ¬ (genGoal r.spec r.impl.version p (r.spec.statedFor p)).denote E := by
  simp only [refutations, List.mem_flatMap] at hx
  obtain ⟨p, hp, hx⟩ := hx
  by_cases hcf : HasAnomaly c r p
  · simp [hcf] at hx
  simp only [hcf, ↓reduceIte, List.mem_filterMap] at hx
  obtain ⟨e, _, hx⟩ := hx
  unfold refutationOf at hx
  split at hx
  · split at hx
    · rename_i hv
      cases hx
      obtain ⟨hpre, hev⟩ := requirementVerdict_refuted hv.2
      obtain ⟨hver, hsup, hty, hcol⟩ := (propositionPrecheck_none_iff c r p).1 hpre
      obtain ⟨w', _, hw⟩ := observeWith_refuted hev
      exact ⟨p, hp, rfl, rfl, rfl, rfl, rfl, hver, hsup, hty, hcol, hcf, hc.counterexample _ _ hw⟩
    · cases hx
  · cases hx

/-- 題名: 技術的な異常の無い命題について反証と判定された証拠があれば、その命題の反例が表示される

Every validated counterexample of a proposition without a technical anomaly
(`HasAnomaly`) is shown. For a proposition with one, the counterexamples are among the
attempts of its row, and for a conflict of proof and counterexample also in the conflict
diagnostics of the report (`Flowtract.conflict_reported`).

変数:
* `c` — 検査器の一式（証明や反例を確認する外部の検査）。例: Lean の核による証明の検査と反例の検査
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題。例: 事後条件「合計は負にならない」
* `e` — 依頼に添えられた証拠で、その命題に対する反例と確認されたもの（その命題に検査を通った証明は出されていない）。例: 負の金額の注文を含む入力という反例
* `x` — その証拠に対応して表示される反例。例: 事後条件「合計は負にならない」に対する反例 -/
theorem refutation_complete (c : Checkers) (r : Request) (p : PropSpec)
    (hp : p ∈ r.spec.propositions) (e : ProofEvidence) (he : e ∈ r.evidence)
    (hk : e.key = p.key) (hv : requirementVerdict c r p e = .refuted)
    (hnc : ¬ HasAnomaly c r p) :
    ∃ x ∈ refutations c r, x.key = p.key ∧ x.statement = p.statement := by
  obtain ⟨w, hw, _⟩ := observeWith_refuted (requirementVerdict_refuted hv).2
  refine ⟨⟨p.key, p.statement, r.spec.statedFor p, w, .formalModel, r.spec.target,
    r.impl.version.closure⟩, ?_, rfl, rfl⟩
  simp only [refutations, List.mem_flatMap]
  refine ⟨p, hp, ?_⟩
  simp only [hnc, ↓reduceIte, List.mem_filterMap]
  refine ⟨e, he, ?_⟩
  simp [refutationOf, hw, hk, hv]

/-- 題名: 表示されるどの反例も、範囲が「形式モデル上」と記される

**Every counterexample shown is a counterexample of the formal model**, never shown as
realizable in the real environment.

変数:
* `c` — 検査器の一式（証明や反例を確認する外部の検査）。例: Lean の核による証明の検査と反例の検査
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `x` — その依頼について表示される反例。例: 事後条件「合計は負にならない」に対する反例 -/
theorem refutation_formal_only (c : Checkers) (r : Request) (x : Refutation)
    (hx : x ∈ refutations c r) : x.scope = .formalModel := by
  simp only [refutations, List.mem_flatMap] at hx
  obtain ⟨p, _, hx⟩ := hx
  split at hx
  · cases hx
  simp only [List.mem_filterMap] at hx
  obtain ⟨e, _, hx⟩ := hx
  unfold refutationOf at hx
  split at hx
  · split at hx
    · cases hx
      rfl
    · cases hx
  · cases hx

end Flowtract.Review
