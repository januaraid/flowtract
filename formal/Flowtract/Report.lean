import Flowtract.Inheritance
import Flowtract.TestOmission
import Flowtract.ReviewModel

/-!
# Flowtract.Report — the verification report
(REQ-16, REQ-27, REQ-31, REQ-33, REQ-41)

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
* **Checks on real data** — `assumptions`: per stated assumption whether a check on the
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
* **Examples** — `exampleStatus`: the examples that are not what they claim to be, and
  whether the examples are the stored ones. A result of its own: it is not a condition
  of the proof gate and not one of its aspects (`mkReport_examples_independent`).
* **Aspects** — the conditions of the proof gate grouped by what they are about
  (`Aspect`): consistency of requirement and implementation,
  provenance of the evidence, formal proof. Each is read on its own (`Report.aspect`); the
  proof gate passes exactly when all three hold (`mkReport_proofGate_aspects`).
* **Counterexamples and violations** — kept apart: `refutations` are counterexamples of the
  **formal model** (never shown as realizable in the real environment, never as minimal,
  with the target table but without a diagnosis of the faulty node);
  `Report.observedViolations` are assumptions a data check found **false on real data**.
* **Not guaranteed** — `notGuaranteed`: postconditions without a covering success
  obligation.

**What a passing report means.** The technical conditions Flowtract can decide hold:
the stated propositions are proved for the identified implementation, the evidence belongs to the run, and — for the release gate — the stated
assumptions were confirmed on the identified data. It does **not** mean that the
requirement is the right one, that its formalization is faithful, that anyone reviewed or
approved it, or that an organization has decided to release. Those are decided by people
outside Flowtract, and the report contains no field about them. Explanations by a person
or an AI are not part of the report either.
-/

namespace Flowtract

open Flowtract.Sql Flowtract.Pipeline Flowtract.Authoring

/-! ## Gate conditions -/

inductive GateCondition where
  | wellFormed
  | target
  | nonempty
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
   (.bindings, bindingsOk r),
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
  deriving DecidableEq, Repr

def assumptionsConfirmed (c : Checkers) (rr : ReleaseRequest) : Bool :=
  rr.proof.spec.allAssumptions.all fun a => confirmedBy rr.checks (checkRel c rr a) (checkPass c a)

def releaseConditions (c : Checkers) (rr : ReleaseRequest) : List (ReleaseCondition × Bool) :=
  [(.proofGate, gate c rr.proof), (.snapshot, snapshotOk c rr),
   (.assumptionsConfirmed, assumptionsConfirmed c rr)]

theorem releaseGate_eq_conditions (c : Checkers) (rr : ReleaseRequest) :
    releaseGate c rr = (releaseConditions c rr).all (·.2) := by
  simp [releaseGate, releaseConditions, assumptionsConfirmed, Bool.and_assoc]

/-! ### Aspects of the proof gate

The conditions of the proof gate are about three different things. The report shows each
on its own; none is folded into another. -/

inductive Aspect where
  /-- Requirement and implementation fit together: well-formed specification for this
  target, checked closure with a supported configuration inside the formalized fragment,
  required set matching the requirement repository, statements typed against the target,
  catalog conformance where needed.

  意味: 証明ゲートの条件を三つの観点に分けたうちの「整合」。要件と実装がかみ合っていること
  （仕様の形が整っている、対象テーブルが一致する、パイプラインが対応範囲内にある、など）を表す。 -/
  | consistency
  /-- The evidence was produced by the present tool versions against the present
  requirement revision.

  意味: 証明ゲートの条件を三つの観点に分けたうちの「来歴」。証拠が、今回のツールの版と今回の
  要件の版で作られたものであることを表す。 -/
  | provenance
  /-- Every required proposition, and preservation where required, has an accepted proof
  without conflict.

  意味: 証明ゲートの条件を三つの観点に分けたうちの「形式証明」。必要な命題すべて（必要な場合は
  既存の振る舞いの保存も）に、矛盾のない受理済みの証明があることを表す。 -/
  | proof
  deriving DecidableEq, Repr

def GateCondition.aspect : GateCondition → Aspect
  | .bindings => .provenance
  | .obligations | .preservation => .proof
  | .wellFormed | .target | .nonempty | .version | .support | .requirements | .types
  | .conformance => .consistency

/-! ## Required propositions: formal proof -/

/-- One piece of evidence for a proposition, as reported.

意味: 検証報告書の中で、一つの命題に対して提出された証拠一件を表す行。その証拠への判定、
検査器が観測した内容、来歴、証拠そのものを持つ。

例: 要件 REQ-01 の事後条件に対して提出された証明一件が、判定「証明済み」、来歴は今回の実行の
もの、と報告される行。 -/
structure AttemptRow where
  /-- UNSUPPORTED whenever the closure is outside the formalized fragment.

  意味: この証拠一件への判定（証明済み、条件付き、反証、不明、対象外、仮定不正、エラーの
  いずれか）。 -/
  verdict : Verdict
  /-- Recorded apart from the verdict: the kernel accepted the proof and the audit passed. -/
  kernelChecked : Bool
  /-- What the checkers observed (statement match, satisfiability of the stated and of
  the used assumptions, ...). -/
  observation : Observation
  /-- Provenance: tool versions and requirement revision the evidence was produced with.

  意味: この証拠の来歴。どのツールの版と、どの要件の版に対して作られた証拠かの記録。 -/
  binding : EvidenceBinding
  /-- The provenance is that of the present run (tool versions and requirement revision).
  It does not enter the verdict.

  意味: この証拠の来歴が、今回の実行のもの（今回のツールの版と要件の版）と一致するかどうか。
  判定には影響しない。 -/
  provenanceCurrent : Bool
  /-- 意味: 提出された証拠そのもの（証明や反例などの成果物）。 -/
  artifact : Artifact
  deriving DecidableEq, Repr

def attemptRow (c : Checkers) (r : Request) (p : PropSpec) (e : ProofEvidence) : AttemptRow :=
  let o := observeWith c (r.spec.statedFor p) (genGoal r.spec r.impl.version p) e.goal
    e.artifact e.statedSat e.usedSat
  ⟨requirementVerdict c r p e, kernelChecked o, o, e.binding,
    e.binding == genBinding r.spec r.impl, e.artifact⟩

/-- The evidence presented for a proposition. -/
def attemptsOf (r : Request) (p : PropSpec) : List ProofEvidence :=
  r.evidence.filter fun e => e.key == p.key

/-- What the report concludes about a required proposition. -/
inductive Conclusion where
  /-- A checked proof of the generated goal under stated, satisfiable assumptions, no
  validated counterexample and no contradiction of assumptions; the closure has formal
  semantics.

  意味: 報告書が命題について出す結論「証明済み」。明示された仮定（同時に成り立ちうることが
  確認されたもの）のもとで検査済みの証明があり、反例も仮定の矛盾も見つかっていない。 -/
  | proved
  /-- The pipeline is outside the formalized fragment. Nothing is concluded, whatever
  evidence exists.

  意味: 報告書が命題について出す結論「対象外」。パイプラインが形式化の範囲外にあるため、
  どんな証拠があっても何も結論しない。 -/
  | unsupported
  /-- No evidence was presented: not proved, and not attempted.

  意味: 報告書が命題について出す結論「証拠なし」。この命題への証拠が一件も提出されていない。 -/
  | noEvidence
  /-- A checked proof exists together with a validated counterexample or a contradiction
  of assumptions.

  意味: 報告書が命題について出す結論「矛盾あり」。検査済みの証明がある一方で、確認済みの反例
  または仮定の矛盾も提出されている。 -/
  | conflicting
  /-- Evidence was presented, none of it is an accepted proof. The verdicts of the
  attempts say why (conditional, refuted, unknown, invalid assumptions, error). -/
  | notProved
  deriving DecidableEq, Repr

/-- 意味: 必要な命題一つについて、報告書が出す結論を決める関数。パイプラインが形式化の範囲外
なら「対象外」、矛盾のない受理済みの証明があれば「証明済み」、証拠が一件もなければ「証拠なし」、
証明済みと判定された証拠があるのに反証や仮定の矛盾もあれば「矛盾あり」、それ以外は「未証明」。

例: 要件 REQ-01 の事後条件に証明が一件だけ提出され、それが受理されたなら、結論は「証明済み」。 -/
def conclusion (c : Checkers) (r : Request) (p : PropSpec) : Conclusion :=
  if closureStatus c r.impl.version ≠ .supported then .unsupported
  else if provedNoConflict r.evidence (fun e => e.key == p.key)
      (evidenceVerdict c r.spec r.impl.version p) then .proved
  else if (attemptsOf r p).isEmpty then .noEvidence
  else if r.evidence.any (fun e => e.key == p.key &&
      evidenceVerdict c r.spec r.impl.version p e == .proved) then .conflicting
  else .notProved

/-- **"Proved" is reported exactly when the gate's condition for the proposition holds**
and the closure is supported.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3 と実装の版 v12 を指定した依頼
* `p` — 結論を出す対象の、要件の命題。例: 要件 REQ-01 の事後条件「売上金額は負にならない」
-/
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

/-- 変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3 と実装の版 v12 を指定した依頼
* `p` — 結論を出す対象の、要件の命題。例: 要件 REQ-01 の事後条件「売上金額は負にならない」
-/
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

/-- "No evidence" is reported only if no evidence for the proposition was presented.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3 と実装の版 v12 を指定した依頼
* `p` — 結論が「証拠なし」と報告された、要件の命題。例: 要件 REQ-02 の事後条件「注文 ID は重複しない」
* `e` — 依頼に添えて提出された証拠の任意の一件。例: 要件 REQ-01 の事後条件に対する証明
-/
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
or a contradiction of assumptions are both present.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3 と実装の版 v12 を指定した依頼
* `p` — 結論が「矛盾あり」と報告された、要件の命題。例: 要件 REQ-01 の事後条件「売上金額は負にならない」
* `e` — この命題への証拠のうち、「証明済み」と判定されるもの。例: 検査を通った証明
* `e#2` — この命題への証拠のうち、「反証」または「仮定不正」と判定されるもの。例: 確認済みの反例
-/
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

/-- **A reported "proved" is a proof**: with sound checkers, the generated goal for the
proposition holds under its stated assumptions, those assumptions are satisfiable, and
the closure has formal semantics. -/
theorem conclusion_proved_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (r : Request) (p : PropSpec) (h : conclusion c r p = .proved) :
    closureStatus c r.impl.version = .supported ∧
    (genGoal r.spec r.impl.version p (r.spec.statedFor p)).denote σ.E ∧
    satDenote σ.E (r.spec.statedFor p) := by
  obtain ⟨hs, ⟨e, _, _, hv⟩, _⟩ := (conclusion_proved_iff c r p).1 h
  exact ⟨hs, proved_semantics σ c hc hv⟩

/-- 意味: 検証報告書の中で、必要な命題一つを表す行。命題の識別、命題の文、明示された仮定、
結論、提出された証拠の一覧を持つ。

例: 要件 REQ-01 の事後条件について、仮定「order_id は NULL でない」のもとで結論「証明済み」、
提出された証拠は一件、という行。 -/
structure ObligationRow where
  /-- Identifier and kind of guarantee (postcondition or success).

  意味: 命題の識別。要件 ID と、保証の種類（事後条件か、実行成功の保証か）の組。
  例: 要件 ID「REQ-01」と種類「事後条件」。 -/
  key : String × ObligationKind
  /-- 意味: 命題の文を指す識別子（内容から決まるダイジェスト）。 -/
  statement : Digest
  /-- The assumptions stated for the proposition.

  意味: この命題に対して要件が明示している仮定の一覧（全命題に共通の仮定と、この命題だけの
  仮定）。 -/
  assumptions : AssumptionSet
  /-- 意味: この命題について報告書が出す結論（証明済み、対象外、証拠なし、矛盾あり、未証明）。 -/
  conclusion : Conclusion
  /-- 意味: この命題に対して提出された証拠それぞれの行。 -/
  attempts : List AttemptRow
  deriving DecidableEq, Repr

/-- 意味: 検証の依頼と命題一つから、報告書のその命題の行を作る関数。命題の識別・文・仮定を
そのまま写し、結論と、その命題に提出された証拠すべての行を付ける。

例: 要件 REQ-01 の事後条件に証明が二件提出されていれば、証拠の行を二つ持つ行ができる。 -/
def obligationRow (c : Checkers) (r : Request) (p : PropSpec) : ObligationRow :=
  ⟨p.key, p.statement, r.spec.statedFor p, conclusion c r p,
    (attemptsOf r p).map (attemptRow c r p)⟩

/-- Every piece of evidence presented for a proposition is reported with it, with the
verdict the gate uses.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3 と実装の版 v12 を指定した依頼
* `p` — 証拠が対象とする、要件の命題。例: 要件 REQ-01 の事後条件「売上金額は負にならない」
* `e` — 依頼に添えて提出された、この命題への証拠。例: 要件 REQ-01 の事後条件に対する証明
* `a` — 報告書のこの命題の行に載る、証拠の行。例: 上の証明を「証明済み」と報告する行
-/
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
verdicts of the evidence.

意味: 差分検証・同値検証で、「既存の振る舞いが保たれている」という保存の義務について報告する行。
基準とする実装の版、観測範囲、保存の文、仮定と、ゲートの保存条件の内訳（基準の版の登録、基準の
版の妥当性、定義、厳密性、証明）、および証拠ごとの判定を持つ。

例: 基準の実装の版 v11 に対し、観測範囲「label 列を除く全列」で保存が証明済み、と報告する行。 -/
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
  outside the formalized fragment.

  意味: 保存について提出された証拠それぞれへの判定の一覧。パイプラインが形式化の範囲外なら
  すべて「対象外」になる。 -/
  verdicts : List Verdict
  deriving DecidableEq, Repr

inductive PreservationReport where
  /-- Full verification: nothing is inherited, no preservation obligation. -/
  | notRequired
  /-- Delta or equivalence without baseline requirement revision, baseline version,
  observation scope or preservation statement. -/
  | incomplete
  /-- 意味: 保存の義務が検査された状態。その内訳を行 `row` として持つ。 -/
  | checked (row : PreservationRow)
  deriving DecidableEq, Repr

/-- 意味: 検証の依頼から、保存についての報告を作る関数。全件検証なら「不要」。差分検証・同値検証
で、基準の要件の版・基準の実装の版・観測範囲・保存の文のどれかが欠けていれば「不完全」。そろって
いれば、ゲートの保存条件の内訳と証拠ごとの判定を載せた行。

例: 差分検証の依頼に基準の実装の版が指定されていなければ、報告は「不完全」。 -/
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

/-- 意味: 保存についての報告が「条件を満たしている」かどうか。保存が不要なら真、情報が欠けて
不完全なら偽、検査済みなら行の内訳（基準の版の登録、基準の版の妥当性、定義、厳密性、証明）が
すべて成り立つときに真。

例: 全件検証の報告では保存は不要なので真。 -/
def PreservationReport.ok : PreservationReport → Bool
  | .notRequired => true
  | .incomplete => false
  | .checked row => row.established

/-- The reported preservation result is the gate's preservation condition.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、基準の実装の版 v11 からの差分検証を求める依頼
-/
theorem preservationReport_ok (c : Checkers) (r : Request) :
    (preservationReport c r).ok = preservationOk c r := by
  unfold preservationReport preservationOk
  cases r.spec.mode <;> try rfl
  all_goals
    cases r.spec.baseReqRevision <;> cases r.impl.baseline <;>
      cases r.spec.observationScope <;> cases r.spec.preservationStatement <;>
      simp [PreservationReport.ok, PreservationRow.established]

/-- No preservation verdict other than UNSUPPORTED is reported when a closure is outside
the formalized fragment.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、基準の実装の版 v11 からの差分検証を求める依頼
* `row` — 保存についての報告に載った行。例: 基準の実装の版 v11 に対する保存の検査結果の行
* `v` — その行に載った、保存の証拠への判定の任意の一つ。例: 「対象外」
-/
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
  /-- 意味: このノードの SQL は形式化の範囲内にある（解決でき、順序に依存せず、呼び出す関数は
  すべて登録簿に使える項目がある）。 -/
  | supported
  /-- The compiled SQL of the node does not resolve.

  意味: このノードのコンパイル済み SQL を解決できない（構文や参照を解釈できない）ため、範囲外。 -/
  | unresolved
  /-- ORDER BY or LIMIT: no formal semantics.

  意味: このノードの SQL が ORDER BY や LIMIT のように行の順序に依存し、形式的な意味を
  与えられないため、範囲外。 -/
  | orderDependent
  /-- The calls — function, `SAFE.` flag and resolved signature — without a usable
  registry entry.

  意味: このノードの SQL が、関数の登録簿に使える項目のない関数呼び出しを含むため、範囲外。
  該当する呼び出し（関数と、解決された引数・戻り値の型）の一覧 `calls` を持つ。
  例: 登録簿に項目のない `REGEXP_EXTRACT(STRING, STRING)` の呼び出し。 -/
  | unsupportedCalls (calls : List (FnRef × Signature))
  deriving DecidableEq, Repr

/-- 意味: パイプラインのノード一つ（コンパイル済み SQL）が形式化の範囲内かどうか、範囲外なら
その理由を決める関数。SQL を解決できなければ「未解決」、行の順序に依存すれば「順序依存」、
登録簿に使える項目のない関数呼び出しがあればその一覧、どれでもなければ「対応」。

例: `SELECT ... ORDER BY amount LIMIT 10` を含むノードは「順序依存」。 -/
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
when its SQL resolves and lowers.

変数:
* `c` — 信頼する検査器一式（SQL の解決と関数の登録簿を含む）。例: 製品に組み込まれた検査器
* `sql` — ノードのコンパイル済み SQL を指す識別子（ダイジェスト）。例: ノード stg_orders の SQL のダイジェスト
* `q` — その SQL を解決して得られた問い合わせ。例: `SELECT order_id, amount FROM raw_orders` を解釈した結果
-/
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

/-- The calls reported for a node are exactly its calls without a usable entry.

変数:
* `c` — 信頼する検査器一式（SQL の解決と関数の登録簿を含む）。例: 製品に組み込まれた検査器
* `sql` — ノードのコンパイル済み SQL を指す識別子（ダイジェスト）。例: ノード stg_orders の SQL のダイジェスト
* `calls` — そのノードについて「対応していない呼び出し」として報告された一覧。例: `REGEXP_EXTRACT(STRING, STRING)` の呼び出し一件
* `q` — その SQL を解決して得られた問い合わせ。例: `SELECT REGEXP_EXTRACT(code, '[0-9]+') FROM raw_orders` を解釈した結果
* `x` — 任意の関数呼び出し（関数と、解決された引数・戻り値の型の組）。例: `REGEXP_EXTRACT(STRING, STRING)`
-/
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

/-- 意味: 検証報告書の中で、パイプラインのノード一つを表す行。ノードの名前、コンパイル済み SQL
の識別子、形式化の範囲内かどうか（範囲外ならその理由）を持つ。

例: ノード `stg_orders` が ORDER BY を含むため「順序依存」と報告される行。 -/
structure NodeRow where
  name : String
  sql : Digest
  /-- 意味: このノードが形式化の範囲内かどうか。範囲外なら、未解決・順序依存・対応していない
  関数呼び出しのどれが理由か。 -/
  support : NodeSupport
  deriving DecidableEq, Repr

/-- 意味: 実装の版一つについて、最終テーブルが依存するすべてのノード（依存閉包）それぞれの行を
作る関数。

例: sales_daily が stg_orders と raw_orders に依存していれば、それらのノードごとに一行ずつ。 -/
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

/-- A supported closure has no node reported as unsupported.

変数:
* `c` — 信頼する検査器一式（SQL の解決と関数の登録簿を含む）。例: 製品に組み込まれた検査器
* `v` — 実装の版（コンパイル済み成果物と、最終テーブルが依存する全ノードの SQL を特定するもの）。例: sales_daily の実装の版 v12
* `row` — その版について報告されるノードの行の任意の一つ。例: ノード stg_orders の行
-/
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
with the calls that have no usable entry.

変数:
* `c` — 信頼する検査器一式（SQL の解決と関数の登録簿を含む）。例: 製品に組み込まれた検査器
* `v` — 実装の版（コンパイル済み成果物と、最終テーブルが依存する全ノードの SQL を特定するもの）。例: sales_daily の実装の版 v12
* `row` — 「未解決」と報告されるノードの行。例: SQL を解釈できなかったノード stg_orders の行
* `row#2` — 「順序依存」または「対応していない呼び出しあり」と報告されるノードの行。例: ORDER BY を含むノード top_customers の行
* `calls` — そのノードについて報告される、対応していない関数呼び出しの一覧。例: `REGEXP_EXTRACT(STRING, STRING)` の呼び出し一件
-/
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

/-- Result of the data checks for one stated assumption. Not a verdict of a proof. -/
inductive CheckStatus where
  /-- A relevant check passed and no relevant check did otherwise.

  意味: 仮定についてのデータ検査の結果「確認済み」。この仮定・このスナップショットに該当する
  検査のうち合格したものがあり、合格でないものは一つもない。 -/
  | confirmed
  /-- A relevant check found the assumption false on the snapshot.

  意味: 仮定についてのデータ検査の結果「違反」。該当する検査が、スナップショット上でこの仮定が
  成り立たないことを見つけた。証明の反証とは別のもの。 -/
  | violated
  /-- Relevant check records exist, but a result could not be verified. -/
  | unverified
  /-- No check record for this assumption, snapshot and context. -/
  | noCheck
  deriving DecidableEq, Repr

/-- 意味: 明示された仮定一つについて、リリース対象のスナップショットでのデータ検査の結果を
まとめる関数。該当する検査が合格し、合格でない該当検査がなければ「確認済み」、仮定が成り立た
ないと分かった該当検査があれば「違反」、該当する検査記録はあるが結果を確かめられなければ
「未確認」、該当する検査記録がなければ「検査なし」。

例: 仮定「order_id は NULL でない」を 2026-12-01 時点のスナップショットで検査して合格していれば
「確認済み」。 -/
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
depends on the context).

変数:
* `σ` — 識別子（ダイジェスト）が実際に何を意味するかを与える解釈。例: 仮定のダイジェストに「order_id は NULL でない」という実際の条件を対応させる解釈
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `rr` — リリース判定の依頼（検証の依頼に、リリース対象データのスナップショットとデータ検査の記録を添えたもの）。例: sales_daily の実装の版 v12 を 2026-12-01 時点のデータでリリースしてよいかの依頼
* `a` — 「確認済み」と報告された、明示された仮定（名前と定義の識別子）。例: 仮定「order_id は NULL でない」
* `ctx` — その仮定が成り立つ実行コンテキスト。例: リリース時の実行日 2026-12-01 を含むコンテキスト
-/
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
check.

変数:
* `σ` — 識別子（ダイジェスト）が実際に何を意味するかを与える解釈。例: 仮定のダイジェストに「order_id は NULL でない」という実際の条件を対応させる解釈
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `rr` — リリース判定の依頼（検証の依頼に、リリース対象データのスナップショットとデータ検査の記録を添えたもの）。例: sales_daily の実装の版 v12 を 2026-12-01 時点のデータでリリースしてよいかの依頼
* `a` — 「違反」と報告された、明示された仮定（名前と定義の識別子）。例: 仮定「order_id は NULL でない」
* `ctx` — その仮定が成り立たなかった、検査時の実行コンテキスト。例: 実行日 2026-12-01 を含むコンテキスト
-/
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

/-- 意味: 検証報告書の中で、明示された仮定一つを表す行。仮定、その検査をリリース時のコンテキスト
で行う必要があるかどうか、データ検査の結果を持つ。

例: 仮定「order_id は NULL でない」が、リリース対象のスナップショットで「確認済み」と報告される行。 -/
structure AssumptionRow where
  /-- 意味: この行が対象とする仮定。仮定の名前と、その定義を指す識別子（ダイジェスト）の組。 -/
  assumption : String × Digest
  /-- The check must be made in the release context. -/
  contextDependent : Bool
  status : CheckStatus
  deriving DecidableEq, Repr

def assumptionRows (c : Checkers) (rr : ReleaseRequest) : List AssumptionRow :=
  rr.proof.spec.allAssumptions.map fun a => ⟨a, ctxDep c a, checkStatus c rr a⟩

/-- The release gate's condition on assumptions holds exactly when every stated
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

/-! ## Tests proposed for omission -/

inductive OmissionBlocker where
  | releaseGateNotPassed
  /-- The meaning of the test cannot be resolved. -/
  | unregistered
  /-- The test is a test of another table. -/
  | otherTable
  /-- No required postcondition of the named requirement is certified to imply the test
  under its stated assumptions. -/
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

/-- 意味: 検証報告書の中で、省略を提案された既存テスト一つを表す行。テスト、省略してよいか
どうか、省略を妨げている理由の一覧を持つ。

例: sales_daily の not_null テストが、リリースゲートを通過していないため省略不可、と報告される行。 -/
structure TestRow where
  /-- 意味: この行が対象とする、省略を提案された既存テスト。 -/
  test : TestSpec
  /-- 意味: このテストを省略してよいかどうかの判断。 -/
  omittable : Bool
  /-- 意味: このテストの省略を妨げている理由の一覧（リリースゲート未通過、テストが未登録、
  別のテーブルのテスト、要件から導かれない、成功保証が必要なのに要求されていない）。
  空なら妨げるものはない。 -/
  blockers : List OmissionBlocker
  deriving DecidableEq, Repr

def testRows (c : Checkers) (rr : ReleaseRequest) (tests : List TestSpec) : List TestRow :=
  tests.map fun t => ⟨t, testOmittable c rr t, omissionBlockers c rr t⟩

/-! ## The report -/

/-- 意味: 検証報告書。コマンドラインの出力とビューアの両方が読む一つのデータで、何を検証したか
（対象テーブル、要件の版、実装の版、スナップショット）、ゲートの各条件とその成否、命題ごとの
結論、保存、パイプラインの対応状況、仮定のデータ検査、継承、テストの省略可否などを並べる。
報告書自身は合否を別に持たず、合否は並べた条件から読み取る。

例: 対象テーブル sales_daily、要件の版 r3、実装の版 v12 について、必要な命題 5 件がすべて
「証明済み」、仮定 2 件が「確認済み」と並んだ報告書。 -/
structure Report where
  /-- Which gate decides (`GateSelection`). -/
  selection : GateSelection
  /-- 意味: 検証の対象である最終テーブル（またはビュー）の名前。例: `sales_daily`。 -/
  target : String
  mode : Mode
  /-- 意味: 検証に使った要件の版を指す識別子。例: 要件リポジトリのコミット ID。 -/
  reqRevision : Digest
  /-- 意味: 検証した実装を特定する情報（実装の版、コンパイル済み成果物、依存するノードの SQL、
  設定、ツールの版など）。 -/
  impl : ImplIdentity
  /-- 意味: リリース対象のデータのスナップショット。テーブル名と、その時点の内容を指す識別子の
  一覧。例: `raw_orders` の 2026-12-01 時点の内容。 -/
  snapshot : Snapshot
  /-- 意味: リリース時の実行コンテキスト（実行日など、実行ごとに変わる条件）を指す識別子。 -/
  context : Digest
  conditions : List (GateCondition × Bool)
  /-- State of the examples: those rejected, and whether they are the stored ones.

  意味: 要件に添えられた例の状態。例として認められなかったものの一覧と、例が保管されている
  ものと同じかどうか。証明ゲートの条件ではない。 -/
  exampleStatus : Review.Status
  /-- 意味: 必要な命題それぞれの行（結論と、提出された証拠）。 -/
  obligations : List ObligationRow
  /-- 意味: 形式モデル上の反例の一覧。実データで起きた違反とは別のもの。 -/
  refutations : List Review.Refutation
  preservation : PreservationReport
  /-- 意味: 検証した実装の版のパイプライン全体（依存閉包）が形式化の範囲内かどうか。範囲外なら
  未解決・変換不可・型が合わないのどれか。 -/
  closure : ClosureStatus
  baselineClosure : Option ClosureStatus
  nodes : List NodeRow
  baselineNodes : List NodeRow
  /-- 意味: 関数の登録簿の対応表（関数ごと）。どの SQL 関数がどこまで形式化されているか。 -/
  functions : List FnSupport
  /-- 意味: 関数の登録簿の対応表（引数・戻り値の型の組み合わせごと）。 -/
  signatures : List SupportRecord
  releaseConditions : List (ReleaseCondition × Bool)
  /-- 意味: 明示された仮定それぞれの行（リリース対象のスナップショットでのデータ検査の結果）。 -/
  assumptions : List AssumptionRow
  /-- Existing requirements outside the required set: inherited, or why not.

  意味: 今回の検証対象に含まれない既存の要件それぞれについて、差分検証・同値検証の結果として
  引き継がれるか、引き継がれないならその理由。 -/
  inheritance : List (PropSpec × InheritStatus)
  /-- 意味: 省略を提案された既存テストそれぞれの行（省略してよいか、妨げている理由）。 -/
  tests : List TestRow
  /-- Postconditions without a covering success obligation. -/
  notGuaranteed : List Review.NotGuaranteed
  deriving DecidableEq, Repr

/-- 意味: 検証報告書を作る関数。ゲートと同じ入力（信頼する検査器、どちらのゲートで判定するか、
リリース判定の依頼、省略を提案されたテスト）だけから、報告書のすべての項目を計算する。

例: sales_daily のリリース判定の依頼と、省略を提案された not_null テストから、条件の成否・命題
ごとの結論・仮定の検査結果・テストの省略可否を並べた報告書ができる。 -/
def mkReport (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest) (tests : List TestSpec) :
    Report :=
  let r := rr.proof
  { selection := sel
    target := r.target
    mode := r.spec.mode
    reqRevision := r.spec.reqRevision
    impl := r.impl
    snapshot := rr.snapshot
    context := rr.context
    conditions := gateConditions c r
    exampleStatus := Review.statusOf c r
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
    inheritance := inheritanceReport c rr
    tests := testRows c rr tests
    notGuaranteed := Review.notGuaranteed r.spec }

/-! ### Reading the report -/

/-- 意味: 報告書から読み取る証明ゲートの合否。報告書に並んだ証明ゲートの条件がすべて成り立つ
ときに真。

例: 11 個の条件がすべて成立と並んでいれば真、一つでも不成立なら偽。 -/
def Report.proofGate (x : Report) : Bool := x.conditions.all (·.2)

/-- 意味: 報告書から読み取るリリースゲートの合否。報告書に並んだリリースゲートの条件（証明
ゲート、スナップショット、仮定の確認）がすべて成り立つときに真。

例: 証明ゲートは通過したが仮定の一つが未確認なら偽。 -/
def Report.releaseGate (x : Report) : Bool := x.releaseConditions.all (·.2)

/-- The decision of the report: the selected gate, read off the conditions listed.

意味: 報告書の合否。判定に選ばれたゲート（証明ゲートかリリースゲート）の合否を、報告書に並んだ
条件から読み取ったもの。

例: リリースゲートで判定する報告書なら、リリースゲートの条件がすべて成り立つときに合格。 -/
def Report.decision (x : Report) : Bool :=
  match x.selection with
  | .proof => x.proofGate
  | .release => x.releaseGate

/-- One aspect of the proof gate, read on its own: all its conditions hold.

意味: 証明ゲートの観点一つ（整合・来歴・形式証明）だけを取り出した合否。その観点に属する条件が
すべて成り立つときに真。

例: 観点「来歴」は、証拠が今回のツールの版と要件の版で作られているという条件が成り立てば真。 -/
def Report.aspect (x : Report) (a : Aspect) : Bool :=
  (x.conditions.filter fun k => k.1.aspect == a).all (·.2)

/-- Assumptions that a data check found false on the release snapshot: violations
observed on real data.

意味: 報告書の仮定のうち、データ検査の結果が「違反」のものの一覧。実データで観測された違反で
あり、形式モデル上の反例とは別のもの。

例: 仮定「order_id は NULL でない」がスナップショット上で成り立たなかった場合、その仮定が載る。 -/
def Report.observedViolations (x : Report) : List (String × Digest) :=
  (x.assumptions.filter fun a => a.status == .violated).map (·.assumption)

/-- The conditions that fail.

意味: 報告書に並んだ証明ゲートの条件のうち、成り立っていないものの一覧。

例: 証拠の来歴が今回の実行のものでなければ、条件「来歴」が載る。 -/
def Report.failed (x : Report) : List GateCondition :=
  (x.conditions.filter fun k => !k.2).map (·.1)

/-- Tests that must still run: proposed for omission, but not omittable.

意味: 省略を提案されたが省略できないと判断されたテストの一覧。引き続き実行が必要なテスト。

例: リリースゲートを通過していなければ、提案されたテストはすべてここに残る。 -/
def Report.remainingTests (x : Report) : List TestSpec :=
  (x.tests.filter fun t => !t.omittable).map (·.test)

/-- Stated assumptions whose data check is not confirmed: checks that remain. -/
def Report.openAssumptions (x : Report) : List (String × Digest) :=
  (x.assumptions.filter fun a => a.status != .confirmed).map (·.assumption)

/-! ### The report agrees with the verification result -/

/-- 変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `sel` — どちらのゲートで判定するかの指定。例: リリースゲート
* `rr` — リリース判定の依頼（検証の依頼に、リリース対象データのスナップショットとデータ検査の記録を添えたもの）。例: sales_daily の実装の版 v12 を 2026-12-01 時点のデータでリリースしてよいかの依頼
* `tests` — 省略を提案された既存テストの一覧。例: sales_daily の not_null テストと unique テスト
-/
theorem mkReport_proofGate (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) : (mkReport c sel rr tests).proofGate = gate c rr.proof :=
  (gate_eq_conditions c rr.proof).symm

/-- 変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `sel` — どちらのゲートで判定するかの指定。例: リリースゲート
* `rr` — リリース判定の依頼（検証の依頼に、リリース対象データのスナップショットとデータ検査の記録を添えたもの）。例: sales_daily の実装の版 v12 を 2026-12-01 時点のデータでリリースしてよいかの依頼
* `tests` — 省略を提案された既存テストの一覧。例: sales_daily の not_null テストと unique テスト
-/
theorem mkReport_releaseGate (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) : (mkReport c sel rr tests).releaseGate = releaseGate c rr :=
  (releaseGate_eq_conditions c rr).symm

/-- **The decision of the report is the decision of the gate.**

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `sel` — どちらのゲートで判定するかの指定。例: リリースゲート
* `rr` — リリース判定の依頼（検証の依頼に、リリース対象データのスナップショットとデータ検査の記録を添えたもの）。例: sales_daily の実装の版 v12 を 2026-12-01 時点のデータでリリースしてよいかの依頼
* `tests` — 省略を提案された既存テストの一覧。例: sales_daily の not_null テストと unique テスト
-/
theorem mkReport_decision (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) : (mkReport c sel rr tests).decision = ciDecision c sel rr := by
  cases sel
  · exact mkReport_proofGate c .proof rr tests
  · exact mkReport_releaseGate c .release rr tests

/-- **Each aspect is exactly its part of the gate.**

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `sel` — どちらのゲートで判定するかの指定。例: 証明ゲート
* `rr` — リリース判定の依頼（検証の依頼に、リリース対象データのスナップショットとデータ検査の記録を添えたもの）。例: sales_daily の実装の版 v12 を 2026-12-01 時点のデータでリリースしてよいかの依頼
* `tests` — 省略を提案された既存テストの一覧。例: sales_daily の not_null テストと unique テスト
-/
theorem mkReport_aspects (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) :
    (mkReport c sel rr tests).aspect .provenance = bindingsOk rr.proof ∧
    (mkReport c sel rr tests).aspect .proof =
      (obligationsOk c rr.proof && preservationOk c rr.proof) ∧
    (mkReport c sel rr tests).aspect .consistency =
      (decide rr.proof.spec.WellFormed && rr.proof.spec.target == rr.proof.target &&
        (!rr.proof.spec.propositions.isEmpty || rr.proof.spec.mode != .full) &&
        versionOk c rr.proof.spec.target rr.proof.impl.version rr.proof.closureOrder &&
        supportOk c rr.proof && requirementsOk c rr.proof && typesOk c rr.proof &&
        conformanceOk c rr.proof) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Report.aspect, mkReport, gateConditions, GateCondition.aspect, Bool.and_assoc]

/-- The proof gate passes exactly when all three aspects hold. A proved proposition alone
does not pass the gate.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `sel` — どちらのゲートで判定するかの指定。例: 証明ゲート
* `rr` — リリース判定の依頼（検証の依頼に、リリース対象データのスナップショットとデータ検査の記録を添えたもの）。例: sales_daily の実装の版 v12 を 2026-12-01 時点のデータでリリースしてよいかの依頼
* `tests` — 省略を提案された既存テストの一覧。例: sales_daily の not_null テストと unique テスト
-/
theorem mkReport_proofGate_aspects (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) :
    (mkReport c sel rr tests).proofGate =
      ((mkReport c sel rr tests).aspect .consistency &&
        (mkReport c sel rr tests).aspect .provenance && (mkReport c sel rr tests).aspect .proof) := by
  obtain ⟨h2, h3, h4⟩ := mkReport_aspects c sel rr tests
  rw [h2, h3, h4, mkReport_proofGate, gate]
  cases decide rr.proof.spec.WellFormed <;> cases (rr.proof.spec.target == rr.proof.target) <;>
    cases (!rr.proof.spec.propositions.isEmpty || rr.proof.spec.mode != .full) <;>
    cases bindingsOk rr.proof <;>
    cases versionOk c rr.proof.spec.target rr.proof.impl.version rr.proof.closureOrder <;>
    cases supportOk c rr.proof <;> cases requirementsOk c rr.proof <;> cases typesOk c rr.proof <;>
    cases obligationsOk c rr.proof <;> cases preservationOk c rr.proof <;>
    cases conformanceOk c rr.proof <;> rfl

/-- The state of the examples shown is "none rejected, stored" exactly when the check of
the examples passes.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `sel` — どちらのゲートで判定するかの指定。例: 証明ゲート
* `rr` — リリース判定の依頼（検証の依頼に、リリース対象データのスナップショットとデータ検査の記録を添えたもの）。例: 要件に例を 3 件添えた、sales_daily の実装の版 v12 についての依頼
* `tests` — 省略を提案された既存テストの一覧。例: sales_daily の not_null テストと unique テスト
-/
theorem mkReport_examples (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) :
    (mkReport c sel rr tests).exampleStatus = ⟨[], true⟩ ↔ examplesOk c rr.proof = true := by
  show Review.statusOf c rr.proof = _ ↔ _
  rw [Review.status_ready_iff, examplesOk_iff]

/-- **The result of the examples is independent of the proof gate**: the decision of the
proof gate, its conditions and the conclusion of every proposition are the same whatever
examples are given. -/
theorem mkReport_examples_independent (c : Checkers) (sel : GateSelection)
    (rr : ReleaseRequest) (tests : List TestSpec) (x : List Authoring.Example) :
    (mkReport c sel { rr with proof := { rr.proof with examples := x } } tests).proofGate =
      (mkReport c sel rr tests).proofGate ∧
    (mkReport c sel { rr with proof := { rr.proof with examples := x } } tests).conditions =
      (mkReport c sel rr tests).conditions ∧
    (mkReport c sel { rr with proof := { rr.proof with examples := x } } tests).obligations =
      (mkReport c sel rr tests).obligations :=
  ⟨rfl, rfl, rfl⟩

/-- Counterexamples in the report are counterexamples of the formal model only; the
violations observed on real data are exactly the assumptions a data check found false.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `sel` — どちらのゲートで判定するかの指定。例: リリースゲート
* `rr` — リリース判定の依頼（検証の依頼に、リリース対象データのスナップショットとデータ検査の記録を添えたもの）。例: sales_daily の実装の版 v12 を 2026-12-01 時点のデータでリリースしてよいかの依頼
* `tests` — 省略を提案された既存テストの一覧。例: sales_daily の not_null テストと unique テスト
* `x` — 報告書に載った反例の任意の一件。例: 要件 REQ-01 の事後条件に対する、形式モデル上の反例
* `a` — 任意の仮定（名前と定義の識別子）。例: 仮定「order_id は NULL でない」
-/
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

/-- No failed condition is listed exactly when the proof gate passes.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `sel` — どちらのゲートで判定するかの指定。例: 証明ゲート
* `rr` — リリース判定の依頼（検証の依頼に、リリース対象データのスナップショットとデータ検査の記録を添えたもの）。例: sales_daily の実装の版 v12 を 2026-12-01 時点のデータでリリースしてよいかの依頼
* `tests` — 省略を提案された既存テストの一覧。例: sales_daily の not_null テストと unique テスト
-/
theorem mkReport_failed_nil (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) : (mkReport c sel rr tests).failed = [] ↔ gate c rr.proof = true := by
  rw [← mkReport_proofGate c sel rr tests]
  simp [Report.failed, Report.proofGate, List.filter_eq_nil_iff, List.all_eq_true]

/-- Every required proposition has exactly its row, in order.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `sel` — どちらのゲートで判定するかの指定。例: 証明ゲート
* `rr` — リリース判定の依頼（検証の依頼に、リリース対象データのスナップショットとデータ検査の記録を添えたもの）。例: sales_daily の実装の版 v12 を 2026-12-01 時点のデータでリリースしてよいかの依頼
* `tests` — 省略を提案された既存テストの一覧。例: sales_daily の not_null テストと unique テスト
* `p` — 依頼の要件が必要としている命題の任意の一つ。例: 要件 REQ-01 の事後条件「売上金額は負にならない」
-/
theorem mkReport_obligations (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) :
    (mkReport c sel rr tests).obligations.map (·.key) = rr.proof.spec.propositions.map (·.key) ∧
    ∀ p ∈ rr.proof.spec.propositions,
      obligationRow c rr.proof p ∈ (mkReport c sel rr tests).obligations := by
  refine ⟨?_, fun p hp => List.mem_map.2 ⟨p, hp, rfl⟩⟩
  simp [mkReport, obligationRow, Function.comp_def]

/-- A row reported as proved is a proof (with sound checkers).

変数:
* `σ` — 識別子（ダイジェスト）が実際に何を意味するかを与える解釈。例: 命題のダイジェストに「売上金額は負にならない」という実際の条件を対応させる解釈
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `sel` — どちらのゲートで判定するかの指定。例: 証明ゲート
* `rr` — リリース判定の依頼（検証の依頼に、リリース対象データのスナップショットとデータ検査の記録を添えたもの）。例: sales_daily の実装の版 v12 を 2026-12-01 時点のデータでリリースしてよいかの依頼
* `tests` — 省略を提案された既存テストの一覧。例: sales_daily の not_null テストと unique テスト
* `row` — 報告書に載った命題の行のうち、結論が「証明済み」のもの。例: 要件 REQ-01 の事後条件の行
* `p` — その行が表している、要件の命題。例: 要件 REQ-01 の事後条件「売上金額は負にならない」
-/
theorem mkReport_proved_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (sel : GateSelection) (rr : ReleaseRequest) (tests : List TestSpec) (row : ObligationRow)
    (hrow : row ∈ (mkReport c sel rr tests).obligations) (hp : row.conclusion = .proved) :
    ∃ p ∈ rr.proof.spec.propositions, row.key = p.key ∧ row.statement = p.statement ∧
      row.assumptions = rr.proof.spec.statedFor p ∧
      (genGoal rr.proof.spec rr.proof.impl.version p (rr.proof.spec.statedFor p)).denote σ.E ∧
      satDenote σ.E (rr.proof.spec.statedFor p) := by
  obtain ⟨p, hpm, rfl⟩ := List.mem_map.1 hrow
  exact ⟨p, hpm, rfl, rfl, rfl, (conclusion_proved_sound σ c hc rr.proof p hp).2⟩

/-- A passing report has no failed condition, a supported closure and every required
proposition proved.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `sel` — どちらのゲートで判定するかの指定。例: 証明ゲート
* `rr` — リリース判定の依頼（検証の依頼に、リリース対象データのスナップショットとデータ検査の記録を添えたもの）。例: sales_daily の実装の版 v12 を 2026-12-01 時点のデータでリリースしてよいかの依頼
* `tests` — 省略を提案された既存テストの一覧。例: sales_daily の not_null テストと unique テスト
* `row` — 報告書に載った命題の行の任意の一つ。例: 要件 REQ-01 の事後条件の行
-/
theorem mkReport_pass (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) (h : (mkReport c sel rr tests).proofGate = true) :
    (mkReport c sel rr tests).failed = [] ∧
    (mkReport c sel rr tests).closure = .supported ∧
    ∀ row ∈ (mkReport c sel rr tests).obligations, row.conclusion = .proved := by
  rw [mkReport_proofGate] at h
  have hv := gate_sound c rr.proof h
  refine ⟨(mkReport_failed_nil c sel rr tests).2 h, hv.support.1, fun row hrow => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hrow
  exact (conclusion_proved_iff c rr.proof p).2 ⟨hv.support.1, hv.obligations p hp⟩

/-- Every stated assumption has its row: omitting a test or passing the proof gate
never removes a data check from the report.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `sel` — どちらのゲートで判定するかの指定。例: 証明ゲート
* `rr` — リリース判定の依頼（検証の依頼に、リリース対象データのスナップショットとデータ検査の記録を添えたもの）。例: 仮定を 2 件明示した要件についての、sales_daily の実装の版 v12 の依頼
* `tests` — 省略を提案された既存テストの一覧。例: sales_daily の not_null テストと unique テスト
-/
theorem mkReport_assumptions (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) :
    (mkReport c sel rr tests).assumptions.map (·.assumption) = rr.proof.spec.allAssumptions := by
  simp [mkReport, assumptionRows, Function.comp_def]

/-- Every test proposed for omission is reported: as omittable with no blocker — and
then the omission is the gate's decision — or as remaining, with what prevents the
omission. Nothing else is reported as omittable.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `sel` — どちらのゲートで判定するかの指定。例: リリースゲート
* `rr` — リリース判定の依頼（検証の依頼に、リリース対象データのスナップショットとデータ検査の記録を添えたもの）。例: sales_daily の実装の版 v12 を 2026-12-01 時点のデータでリリースしてよいかの依頼
* `tests` — 省略を提案された既存テストの一覧。例: sales_daily の not_null テストと unique テスト
* `row` — 報告書に載ったテストの行の任意の一つ。例: not_null テストの行
* `t` — 任意の既存テスト。例: sales_daily の unique テスト
-/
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
coverage gap and with its own assumptions confirmed.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `sel` — どちらのゲートで判定するかの指定。例: リリースゲート
* `rr` — リリース判定の依頼（検証の依頼に、リリース対象データのスナップショットとデータ検査の記録を添えたもの）。例: sales_daily について、基準の実装の版 v11 からの差分検証でリリースしてよいかの依頼
* `tests` — 省略を提案された既存テストの一覧。例: sales_daily の not_null テストと unique テスト
-/
theorem mkReport_inheritance (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) :
    (mkReport c sel rr tests).inheritance = inheritanceReport c rr := rfl

/-- The support tables of the report are those of the registry: one record per signature
entry, one row per function. No record shows a product implementation.

変数:
* `c` — 信頼する検査器一式（関数の登録簿を含む）。例: 製品に組み込まれた検査器
* `sel` — どちらのゲートで判定するかの指定。例: 証明ゲート
* `rr` — リリース判定の依頼（検証の依頼に、リリース対象データのスナップショットとデータ検査の記録を添えたもの）。例: sales_daily の実装の版 v12 を 2026-12-01 時点のデータでリリースしてよいかの依頼
* `tests` — 省略を提案された既存テストの一覧。例: sales_daily の not_null テストと unique テスト
* `x` — 報告書の対応表（引数・戻り値の型の組み合わせごと）の任意の一件。例: `ABS(INT64)` の記録
* `x#2` — 報告書の対応表（関数ごと）の任意の一行。例: 関数 `ABS` の行
* `rec` — その関数の網羅性について確認が行われたことを示す記録。例: 関数 `ABS` の型の組み合わせを確認した記録
-/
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

end Flowtract
