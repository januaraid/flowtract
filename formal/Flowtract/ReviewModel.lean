import Flowtract.Rejections

/-!
# Flowtract.ReviewModel — the mechanical view of one requirement

What is shown about one requirement — a specification written in Lean — is **derived
mechanically** from it and from nothing else (`canonicalOf`). It contains the
specification itself and indices over it: per proposition the kind of guarantee, the
statement, the assumptions stated for it, and the success obligations of the same
requirement with *their* statements and assumptions; every stated assumption; and the
list of what is *not guaranteed* as far as the specification itself shows it. Rendering
is not part of the model; the catalog of a whole project, with the Lean text, its logical
structure and its documentation comments, is `Flowtract.Catalog`.

There is no explanation, back-translation or review note in the view, and no
natural-language requirement text: the Lean specification is the only source of truth.
Examples are optional text in documentation comments; they are not data of this model.

Theorems:
* the view determines the requirement (`canonicalOf_inj`);
* the indices are complete and sound (`proposition_shown`, `shown_proposition`,
  `assumptions_shown`);
* a success guarantee is shown as covering a postcondition only where that follows:
  same statement, assumptions included (`SuccessCovers`, `success_covered_sound`);
* when the verification is established, what the view shows as a proposition with its
  assumptions is what was proved (`shown_is_proved`);
* a counterexample is shown only if it was validated against the generated goal under the
  stated assumptions and the proposition has no conflicting evidence (`refutation_sound`),
  and every validated counterexample of a proposition without conflicting evidence is
  shown (`refutation_complete`). Where the checkers accepted both a proof and a
  counterexample of a proposition, or the evidence of a proposition takes part in a witness
  and a contradiction of the same assumption set (`Flowtract.HasAnomaly`), its
  counterexamples are not listed here: the
  conflicting evidence appears in the diagnostics of the report
  (`Flowtract.conflict_reported`, `Flowtract.assumptionConflict_reported`) and every piece
  of evidence stays in the row of the proposition, so that no side is shown as if it had
  prevailed.

**What this file does not establish.** Whether the propositions are the right
requirement, whether one is missing, and whether a statement says what was intended.
People find that by reading the catalog, and correct the Lean source.
-/

namespace Flowtract.Review

open Flowtract

/-! ## The view: derived from the requirement -/

/-- The success obligation `q` covers the proposition `p`: it belongs to the same
requirement, has the **same statement**, and every assumption stated for it is stated
for `p`. Then, wherever the assumptions of `p` hold, the run is guaranteed to succeed with
an output that satisfies the statement of `p` (`success_covered_sound`). A success
obligation with another statement or with further assumptions does not cover `p`. -/
def SuccessCovers (s : SpecIdentity) (p q : PropSpec) : Prop :=
  q.key = (p.id, .success) ∧ q.statement = p.statement ∧
    ∀ a ∈ s.statedFor q, a ∈ s.statedFor p

instance (s : SpecIdentity) (p q : PropSpec) : Decidable (SuccessCovers s p q) :=
  inferInstanceAs (Decidable (q.key = (p.id, .success) ∧ q.statement = p.statement ∧
    ∀ a ∈ s.statedFor q, a ∈ s.statedFor p))

/-- Some success obligation of the specification covers `p`.

意味: 命題 `p` が、同じ仕様のどれかの成功の義務に覆われていること。その成功の義務は同じ要件の識別子と同じ文を持ち、その前提はすべて `p` の前提でもある。覆われていれば、`p` の前提の下で実行の成功まで保証の対象になる。

例: 事後条件「合計は負にならない」に対し、同じ文・同じ前提の成功の義務が仕様にある場合。 -/
def SuccessCovered (s : SpecIdentity) (p : PropSpec) : Prop :=
  ∃ q ∈ s.propositions, SuccessCovers s p q

instance (s : SpecIdentity) (p : PropSpec) : Decidable (SuccessCovered s p) :=
  inferInstanceAs (Decidable (∃ q ∈ s.propositions, SuccessCovers s p q))

/-- A success obligation, as shown: its own statement and its own assumptions. -/
structure SuccessView where
  key : String × ObligationKind
  statement : Digest
  assumptions : AssumptionSet
  deriving DecidableEq, Repr

/-- One required proposition, as shown.

意味: 要求された命題 1 件を表示する姿。識別子と保証の種類、証明される文、明示された前提、同じ要件の成功の義務、成功の義務に覆われているかどうかを持つ。

例: `REQ-12` の事後条件「合計は負にならない」、前提 1 件、成功の義務なし。 -/
structure PropView where
  /-- Identifier and **kind of guarantee**: `post` — every successful run yields an output
  that satisfies the statement; `success` — the run succeeds, with such an output.

  意味: 命題の識別子と保証の種類の組。保証の種類は、事後条件（成功した実行の出力が文を満たす）か、成功（実行が成功し、その出力が文を満たす）か。

  例: （`REQ-12`、事後条件）。 -/
  key : String × ObligationKind
  /-- The Lean statement that is proved.

  意味: 証明の対象となる Lean の文の内容識別子。 -/
  statement : Digest
  /-- The assumptions stated for it: common and proposition-specific.

  意味: この命題に対して明示された前提。要件全体に共通のものと、この命題だけのもの。 -/
  assumptions : AssumptionSet
  /-- The success obligations with the same requirement identifier, each with its own
  statement and assumptions. They need not agree with this proposition's. -/
  successObligations : List SuccessView
  /-- `true` only if one of them covers this proposition (`SuccessCovers`). `false`: under
  this proposition's assumptions, success of the run is not established. -/
  successCovered : Bool
  deriving DecidableEq, Repr

/-- 意味: 仕様 `s` から、命題 `p` の表示を機械的に作る。文と識別子は命題のもの、前提は仕様がその命題に対して明示するものである。

例: `REQ-12` の事後条件から、文・前提 1 件を持つ表示を作る。 -/
def propView (s : SpecIdentity) (p : PropSpec) : PropView :=
  { key := p.key
    statement := p.statement
    assumptions := s.statedFor p
    successObligations :=
      (s.propositions.filter fun q => decide (q.key = (p.id, .success))).map
        fun q => ⟨q.key, q.statement, s.statedFor q⟩
    successCovered := decide (SuccessCovered s p) }

/-- What is **not** guaranteed, as far as it follows from the specification itself. A
requirement that was never written down is not in this list: it cannot be.

意味: 仕様そのものから分かる範囲での「保証されないこと」1 件。書かれなかった要件はここには現れない。

例: 事後条件 `REQ-12` について「実行が成功することは保証の対象になっていない」。 -/
inductive NotGuaranteed where
  /-- The postcondition is not covered by a success obligation (`SuccessCovers`): under
  its assumptions, a failing run is not excluded.

  意味: その識別子の事後条件が、どの成功の義務にも覆われていないこと。その前提の下で、実行が失敗する場合は排除されていない。 -/
  | successNotCovered (key : String × ObligationKind)
  deriving DecidableEq, Repr

/-- 意味: 仕様 `s` について「保証されないこと」の一覧を作る。成功の義務に覆われていない事後条件を、漏れなく、それだけを挙げる。

例: 事後条件 2 件のうち 1 件だけに対応する成功の義務がある仕様なら、残りの 1 件が挙がる。 -/
def notGuaranteed (s : SpecIdentity) : List NotGuaranteed :=
  (s.propositions.filter fun p => decide (p.kind = .post ∧ ¬ SuccessCovered s p)).map
    fun p => .successNotCovered p.key

/-- 題名: 成功の保証が無いと挙がるのは、その識別の事後条件がどの成功の義務にも覆われていないとき、かつそのときに限る

A missing success guarantee is listed for every postcondition that no success
obligation covers — also when a success obligation with the same identifier exists but
has another statement or further assumptions — and for nothing else.

変数:
* `s` — 要件の仕様。例: `sales_daily` の現在の仕様
* `k` — 命題の識別子と保証の種類の組。例: （`REQ-12`、事後条件）
* `p` — 仕様の命題で、その識別子と種類を持つもの。例: 事後条件「合計は負にならない」 -/
theorem mem_notGuaranteed_success (s : SpecIdentity) (k : String × ObligationKind) :
    .successNotCovered k ∈ notGuaranteed s ↔
      ∃ p ∈ s.propositions, p.key = k ∧ p.kind = .post ∧ ¬ SuccessCovered s p := by
  simp only [notGuaranteed, List.mem_map, List.mem_filter, decide_eq_true_eq,
    NotGuaranteed.successNotCovered.injEq]
  constructor
  · rintro ⟨p, ⟨hp, hk, hn⟩, rfl⟩
    exact ⟨p, hp, rfl, hk, hn⟩
  · rintro ⟨p, hp, rfl, hk, hn⟩
    exact ⟨p, ⟨hp, hk, hn⟩, rfl⟩

/-- The canonical part of a view.

意味: 要件 1 件について表示する内容の中心部分。仕様そのものと、そこから機械的に導かれた索引（命題ごとの表示、明示された前提すべて、保証されないこと）からなる。説明文や解釈は含まない。

例: `sales_daily` の仕様、命題の表示 3 件、前提 1 件、保証されないこと 1 件。 -/
structure Canonical where
  /-- The requirement itself, in full.

  意味: 要件の仕様そのもの。省略なしの全体。 -/
  spec : SpecIdentity
  /-- 意味: 仕様の命題それぞれの表示。命題 1 件につき 1 つ。 -/
  propositions : List PropView
  /-- Every stated assumption: common and proposition-specific.

  意味: 明示された前提のすべて。要件全体に共通のものと、命題ごとのもの。 -/
  assumptions : AssumptionSet
  notGuaranteed : List NotGuaranteed
  deriving DecidableEq, Repr

/-- 意味: 仕様 `s` から、表示する内容を機械的に作る。仕様のほかには何も使わない。

例: `sales_daily` の仕様から、命題の表示・前提・保証されないことの一覧を作る。 -/
def canonicalOf (s : SpecIdentity) : Canonical :=
  { spec := s
    propositions := s.propositions.map (propView s)
    assumptions := s.allAssumptions
    notGuaranteed := notGuaranteed s }

/-- 題名: 表示の中心部分が同じ二つの要件は、仕様が同じである

The view determines the requirement: two different requirements are never shown
alike. -/
theorem canonicalOf_inj {s s' : SpecIdentity} (h : canonicalOf s = canonicalOf s') : s = s' :=
  congrArg Canonical.spec h

/-- 題名: 仕様が要求するどの命題も、その文と、その命題に明示された前提だけを添えて表示される

Completeness: every required proposition is shown, with its statement and exactly the
assumptions stated for it.

変数:
* `s` — 要件の仕様。例: `sales_daily` の現在の仕様
* `p` — 仕様が要求する命題。例: 事後条件「合計は負にならない」
* `v` — その命題に対応する表示。例: `REQ-12` の文と前提 1 件を持つ表示 -/
theorem proposition_shown (s : SpecIdentity) (p : PropSpec)
    (hp : p ∈ s.propositions) :
    ∃ v ∈ (canonicalOf s).propositions,
      v.key = p.key ∧ v.statement = p.statement ∧ v.assumptions = s.statedFor p :=
  ⟨propView s p, List.mem_map.2 ⟨p, hp, rfl⟩, rfl, rfl, rfl⟩

/-- 題名: 表示されるどの命題も、仕様が要求する命題から作られたものである

Soundness: every proposition shown is a required proposition of the specification.

変数:
* `s` — 要件の仕様。例: `sales_daily` の現在の仕様
* `v` — 表示される命題。例: `REQ-12` の表示
* `p` — その表示の元になった仕様の命題。例: 事後条件「合計は負にならない」 -/
theorem shown_proposition (s : SpecIdentity) (v : PropView)
    (hv : v ∈ (canonicalOf s).propositions) : ∃ p ∈ s.propositions, v = propView s p := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
  exact ⟨p, hp, rfl⟩

/-- 題名: 表示される前提の一覧は、共通の前提と命題ごとの前提の全体である

Every stated assumption — common and proposition-specific — is shown.

変数:
* `s` — 要件の仕様。例: `sales_daily` の現在の仕様 -/
theorem assumptions_shown (s : SpecIdentity) :
    (canonicalOf s).assumptions = s.allAssumptions := rfl

/-! ## The view and the verification -/

/-- 題名: 検査器と検証の判定が健全で検証が成立したなら、表示される命題の証明目標は表示された前提の下で成り立ち、その前提は同時に成り立ちうる

**What is shown is what is proved.** When the verification is established (with sound
checkers and a sound judgement `g`), every proposition shown is a required proposition; the generated goal for the statement shown,
under the assumptions shown, holds for the verified version; and those assumptions are
satisfiable.

変数:
* `E` — 信頼される翻訳（コンパイル済み SQL と要件ライブラリが表す意味）。例: 要件の文の識別子を「売上金額は負にならない」という条件に対応づける翻訳
* `c` — 検査器の一式（証明や反例を確認する外部の検査）。例: Lean の核による証明の検査と反例の検査
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `v` — その依頼の要件について表示される命題。例: `REQ-12` の表示
* `p` — その表示の元になった仕様の命題。例: 事後条件「合計は負にならない」 -/
theorem shown_is_proved (E : Elab) (c : Checkers) (hc : CheckersSound E c)
    (g : Request → Bool) (hg : VerifySound c g) (r : Request) (h : g r = true) (v : PropView)
    (hv : v ∈ (canonicalOf r.spec).propositions) :
    ∃ p ∈ r.spec.propositions, v = propView r.spec p ∧ p.statement = v.statement ∧
      (genGoal r.spec r.impl.version p v.assumptions).denote E ∧
      satDenote E v.assumptions := by
  obtain ⟨p, hp, rfl⟩ := shown_proposition _ v hv
  have hsem := verify_semantic_sound E c hc g hg r h
  exact ⟨p, hp, rfl, rfl, (hsem p hp).1, (hsem p hp).2⟩

/-- 題名: 検査器と検証の判定が健全で検証が成立したとき、成功の義務に覆われた事後条件には、同じ文の成功の証明目標がその前提の下で成り立つ

**When a success guarantee is shown as covering a postcondition, it does.** If the
verification is established (with sound checkers and a sound judgement `g`) and the proposition `p` is covered (`SuccessCovered`),
there is a success obligation with the statement of `p` whose generated goal holds under
the assumptions of `p`: wherever those assumptions hold, the run succeeds with an output
satisfying that statement. -/
theorem success_covered_sound (E : Elab) (c : Checkers) (hc : CheckersSound E c)
    (g : Request → Bool) (hg : VerifySound c g) (r : Request) (h : g r = true) (p : PropSpec)
    (hcov : SuccessCovered r.spec p) :
    ∃ q ∈ r.spec.propositions, q.kind = .success ∧ q.statement = p.statement ∧
      (genGoal r.spec r.impl.version q (r.spec.statedFor p)).denote E := by
  obtain ⟨q, hq, hk, hst, hsub⟩ := hcov
  have hsem := verify_semantic_sound E c hc g hg r h
  refine ⟨q, hq, ?_, hst, ?_⟩
  · simpa [PropSpec.key] using (congrArg Prod.snd hk)
  · exact denote_weaken E _ (r.spec.statedFor p) hsub (hsem q hq).1

/-- 題名: 成功の義務に覆われているという印が付くのは、実際に覆われているとき、かつそのときに限る

The mark "covered by a success obligation" is shown exactly when it holds. -/
theorem successCovered_iff (s : SpecIdentity) (p : PropSpec) :
    (propView s p).successCovered = true ↔ SuccessCovered s p := by
  simp [propView]

/-- 題名: 同じ要件の成功の義務は、どれもそれ自身の文と前提で表示され、それ以外は表示されない

Every success obligation of the same requirement is shown with its **own** statement
and its **own** assumptions. -/
theorem mem_successObligations (s : SpecIdentity) (p : PropSpec)
    (v : SuccessView) :
    v ∈ (propView s p).successObligations ↔
      ∃ q ∈ s.propositions, q.key = (p.id, .success) ∧
        v = ⟨q.key, q.statement, s.statedFor q⟩ := by
  simp only [propView, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨q, ⟨hq, hk⟩, rfl⟩
    exact ⟨q, hq, hk, rfl⟩
  · rintro ⟨q, hq, hk, rfl⟩
    exact ⟨q, ⟨hq, hk⟩, rfl⟩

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
      obtain ⟨hver, hsup, hty⟩ := (propositionPrecheck_none_iff c r p).1 hpre
      obtain ⟨w', _, hw⟩ := observeWith_refuted hev
      exact ⟨p, hp, rfl, rfl, rfl, rfl, rfl, hver, hsup, hty, hcf, hc.counterexample _ _ hw⟩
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
