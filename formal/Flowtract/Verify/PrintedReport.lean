import Flowtract.Verify.ProductRun

/-!
# Flowtract.Verify.PrintedReport — the report of a run, as it is printed

`Flowtract.mkReport` defines what a report holds. What `flowtract verify` prints is made from
it by `Verify.resultMembers` and `Verify.reportJson`. The theorems here are about the printed
lists: which counterexamples, which items of evidence, which assumptions and which conditions
without a proposition are in them, and what every end names.
-/

namespace Flowtract

/-! ## Reasons of a result that is not proved -/

/-- 題名: 未証明の理由に「対応範囲外」が挙がるのは、証拠を見る前の検査がそう決めたとき、または、証明・反例・異常がどれも無く、対応範囲外と判定された証拠があるとき、かつそのときに限る

変数:
* `c` — 検査器の一式
* `r` — 検証の依頼
* `p` — 仕様の命題 -/
theorem rowReasons_unsupported_iff (c : Checkers) (r : Request) (p : PropSpec) :
    .unsupported ∈ rowReasons c r p ↔
      propositionPrecheck c r p = some .unsupported ∨
      (propositionPrecheck c r p = none ∧ ¬ HasAnomaly c r p ∧ ¬ HasVerdict c r p .proved ∧
        ¬ HasVerdict c r p .refuted ∧ HasVerdict c r p .unsupported) := by
  have hv : HasVerdict c r p .unsupported ↔
      ∃ e ∈ attemptsOf r p, (evidenceVerdict c r.spec r.impl.version p e).reason = some .unsupported := by
    simp only [HasVerdict, attemptsOf, List.mem_filter, beq_iff_eq, and_assoc]
    constructor
    · rintro ⟨e, h1, h2, h3⟩; exact ⟨e, h1, h2, by rw [h3]; rfl⟩
    · rintro ⟨e, h1, h2, h3⟩
      refine ⟨e, h1, h2, ?_⟩
      cases h : evidenceVerdict c r.spec r.impl.version p e <;> rw [h] at h3 <;> simp_all [Verdict.reason]
  unfold rowReasons rowOutcome
  cases hg : propositionPrecheck c r p with
  | some x => rcases propositionPrecheck_some c r p x hg with rfl | rfl <;> simp
  | none =>
    by_cases ha : HasAnomaly c r p <;> by_cases hp : HasVerdict c r p .proved <;>
      by_cases hr : HasVerdict c r p .refuted <;>
      by_cases hi : HasVerdict c r p .invalidAssumptions <;>
      by_cases he : (attemptsOf r p).isEmpty = true <;>
      cases outputColumnsOk c r p <;> simp [ha, hp, hr, hi, he, hv]
    all_goals
      rw [List.isEmpty_iff] at he; simp [he]

/-- 題名: 未証明の理由に「入力が使えない」が挙がるのは、証拠を見る前の検査がそう決めたとき、かつそのときに限る

変数:
* `c` — 検査器の一式
* `r` — 検証の依頼
* `p` — 仕様の命題 -/
theorem rowReasons_unusable_iff (c : Checkers) (r : Request) (p : PropSpec) :
    .unusableInput ∈ rowReasons c r p ↔ propositionPrecheck c r p = some .unusableInput := by
  have hreason : ∀ e : ProofEvidence,
      (evidenceVerdict c r.spec r.impl.version p e).reason ≠ some .unusableInput :=
    fun e => (Verdict.reason_of_evidence _).2.2.1
  unfold rowReasons rowOutcome
  cases hg : propositionPrecheck c r p with
  | some x => rcases propositionPrecheck_some c r p x hg with rfl | rfl <;> simp
  | none =>
    by_cases ha : HasAnomaly c r p <;> by_cases hp : HasVerdict c r p .proved <;>
      by_cases hr : HasVerdict c r p .refuted <;>
      by_cases hi : HasVerdict c r p .invalidAssumptions <;>
      cases outputColumnsOk c r p <;>
      by_cases he : (attemptsOf r p).isEmpty = true <;> simp [ha, hp, hr, hi, he, hreason]

/-- 題名: 未証明の理由に「出力の列が仕様と違う」が挙がるのは、命題の文が定義され型は合うのに、受理された証明があり、食い違う証拠も無いが、SQL の出力の列が文の述べる列と違うとき、かつそのときに限る

**The reason says that the implementation lacks the stated columns only where it does**, and only
for a proposition that would otherwise be proved: a proposition without a proof keeps its own reason,
and a confirmed counterexample stays a counterexample.

変数:
* `c` — 検査器の一式
* `r` — 検証の依頼
* `p` — 仕様の命題 -/
theorem rowReasons_outputColumns_iff (c : Checkers) (r : Request) (p : PropSpec) :
    .outputColumns ∈ rowReasons c r p ↔
      VersionValid c r.spec.target r.impl.version r.closureOrder ∧
      closureStatus c r.impl.version = .supported ∧ ReqTypeValid c r p ∧
      ¬ OutputColumnsValid c r p ∧ ¬ HasAnomaly c r p ∧ HasVerdict c r p .proved ∧
      ¬ HasVerdict c r p .invalidAssumptions := by
  have hreason : ∀ e : ProofEvidence,
      (evidenceVerdict c r.spec r.impl.version p e).reason ≠ some .outputColumns :=
    fun e => (Verdict.reason_of_evidence _).2.2.2
  have hpre : (VersionValid c r.spec.target r.impl.version r.closureOrder ∧
      closureStatus c r.impl.version = .supported ∧ ReqTypeValid c r p ∧
      ¬ OutputColumnsValid c r p ∧ ¬ HasAnomaly c r p ∧ HasVerdict c r p .proved ∧
      ¬ HasVerdict c r p .invalidAssumptions) ↔
      propositionPrecheck c r p = none ∧ outputColumnsOk c r p = false ∧ ¬ HasAnomaly c r p ∧
        HasVerdict c r p .proved ∧ ¬ HasVerdict c r p .invalidAssumptions := by
    rw [propositionPrecheck_none_iff, ← outputColumnsOk_iff, Bool.not_eq_true, and_assoc, and_assoc]
  rw [hpre]
  unfold rowReasons rowOutcome
  cases hg : propositionPrecheck c r p with
  | some x => rcases propositionPrecheck_some c r p x hg with rfl | rfl <;> simp
  | none =>
    by_cases ha : HasAnomaly c r p <;> by_cases hp : HasVerdict c r p .proved <;>
      by_cases hr : HasVerdict c r p .refuted <;>
      by_cases hi : HasVerdict c r p .invalidAssumptions <;>
      cases outputColumnsOk c r p <;>
      by_cases he : (attemptsOf r p).isEmpty = true <;> simp [ha, hp, hr, hi, he, hreason]

/-- The conditions on the input of a verification, which come before the supported range.

意味: 検証の条件のうち、対応範囲より先に確かめる、入力が使えるかの条件がすべて成り立つこと。仕様が整っている、
対象が一致する、仕様が読み取ったものと一致する、証拠の来歴、証拠と命題の対応、実装の識別。 -/
def inputUsable (c : Checkers) (r : Request) : Bool :=
  decide r.spec.WellFormed && r.spec.target == r.target &&
    c.spec r.spec.specDigest r.target == some r.spec && bindingsOk r && evidenceMatchedOk r &&
    identityOk c r.spec.target r.impl.version r.closureOrder

/-- The conditions on the supported range.

意味: 検証の条件のうち、対応範囲の条件（実行設定と依存閉包）がすべて成り立つこと。 -/
def rangeSupported (c : Checkers) (r : Request) : Bool :=
  environmentOk c r.impl.version r.closureOrder && closureStatus c r.impl.version == .supported

/-- 題名: 報告の終了の大分類は、証拠の矛盾（処理エラー）、使えない入力、対応範囲外、文の型（使えない入力）、出力の列（成立しない）、証明の不足、の順に最初に当たるもので決まる

**The order in which the conditions of a report decide its exit class**, spelled out: the first
of the six groups that does not hold gives the class, and "success" means that all hold.

変数:
* `c` — 検査器の一式
* `r` — 検証の依頼 -/
theorem exitClass_order (c : Checkers) (r : Request) :
    (mkReport c r).exitClass =
      if evidenceConsistentOk c r = false then .failure
      else if inputUsable c r = false then .unusableInput
      else if rangeSupported c r = false then .unsupported
      else if typesOk c r = false then .unusableInput
      else if columnsOk c r = false then .notEstablished
      else if r.spec.propositions = [] ∨ obligationsOk c r = false then .notEstablished
      else .success := by
  show exitClassOf VerifyCondition.exitClass (verifyConditions c r) = _
  unfold exitClassOf firstFailed verifyConditions inputUsable rangeSupported
  cases h1 : evidenceConsistentOk c r
  · simp [VerifyCondition.exitClass]
  cases h2 : decide r.spec.WellFormed
  · simp [VerifyCondition.exitClass]
  cases h3 : r.spec.target == r.target
  · simp [VerifyCondition.exitClass]
  cases h4 : c.spec r.spec.specDigest r.target == some r.spec
  · simp [VerifyCondition.exitClass]
  cases h5 : bindingsOk r
  · simp [VerifyCondition.exitClass]
  cases h6 : evidenceMatchedOk r
  · simp [VerifyCondition.exitClass]
  cases h7 : identityOk c r.spec.target r.impl.version r.closureOrder
  · simp [VerifyCondition.exitClass]
  cases h8 : environmentOk c r.impl.version r.closureOrder
  · simp [VerifyCondition.exitClass]
  cases h9 : closureStatus c r.impl.version == .supported
  · simp [VerifyCondition.exitClass]
  cases h10 : typesOk c r
  · simp [VerifyCondition.exitClass]
  cases h10' : columnsOk c r
  · simp [VerifyCondition.exitClass]
  cases h11 : r.spec.propositions with
  | nil => simp [VerifyCondition.exitClass]
  | cons p ps =>
    cases h12 : obligationsOk c r <;> simp [VerifyCondition.exitClass]

/-- 題名: 成功した実行が同じ 2 つの意味のもとでは、事後条件の性質が成り立つかどうかは同じである

**A postcondition says nothing about runs that do not succeed**: failures may be added or
removed without changing whether it holds.

変数:
* `run` — 実行の意味
* `run'` — 成功した実行だけが同じ、別の実行の意味。例: 失敗する場合を加えたもの
* `c` — 前提と事後条件
* `i` — 入力
* `s` — 成功した実行の結果 -/
theorem partialCorrect_only_success {I S : Type} (run run' : Semantics I S) (c : Contract I S)
    (h : ∀ i s, run i (.success s) ↔ run' i (.success s)) :
    PartialCorrect run c ↔ PartialCorrect run' c := by
  simp [PartialCorrect, h]

/-- 題名: （検査器が健全なら）成功の命題の行が、既にある実行の「すべて」に及ぶと示すなら、更新前の状態をどう差し替えても、使う前提を満たす入力で実行は必ず成功する

求める前提は 2 種類だけである。ほかの入力についての前提と、差し替えた入力についての、このツールの置く前提（期待するスキーマと実行環境の容量）。

変数:
* `E` — 信頼される翻訳
* `c` — 検査器の一式
* `r` — 検証の依頼
* `p` — 成功の保証の命題
* `cv` — その行が示す範囲
* `rd` — 命題の文
* `w` — 実行の日と、外部の処理の答え
* `sem` — その日、その答えでの、検証した版のパイプラインの意味
* `db` — 入力のデータベース
* `pre` — 対象テーブルの、更新前の状態
* `a` — 受理された証明が使う前提
* `d` — その定義
* `t` — 成功した実行の結果
* `o` — 実行の結果 -/
theorem coverage_success_every_prestate (E : Elab) (c : Checkers) (hc : CheckersSound E c)
    (r : Request) (p : PropSpec) (hk : p.kind = .success) (cv : PreStateCoverage)
    (h : rowCoverage c r p = some cv) (hu : cv.update = .every) :
    ∃ rd, E.lib.req p.statement = some rd ∧ rd.target = r.spec.target ∧
      ∀ w, ∃ sem, versionSem E w r.impl.version r.spec.target = some sem ∧
      letI := E.moment w
      ∀ (db : GoogleSql.Core.Database) (pre : Pipeline.PreState),
        (∀ a ∈ rowUsed c r p, ∀ d, E.lib.assume a = some d → d.about r.spec.target = .otherInputs → d.holds w db) →
        (∀ a ∈ rowUsed c r p, ∀ d, E.lib.assume a = some d → d.about r.spec.target = .generated →
          d.holds w (Pipeline.withPre db r.spec.target pre)) →
        (∃ t, sem (Pipeline.withPre db r.spec.target pre) (.success t)) ∧
        ∀ o, sem (Pipeline.withPre db r.spec.target pre) o → ∃ t, o = .success t := by
  have hpr := coverage_only_proved c r p cv h (Or.inr (by rw [hu]; decide))
  unfold rowCoverage at h
  split at h
  · cases h
    obtain ⟨hd, hno⟩ := ((coverageOf_spec _ _).2.2.1 hu).2
    have hg := rowUsed_sufficient E c hc r p hpr
    simp only [Goal.denote, genGoal, hk] at hg
    obtain ⟨rd, h1, h2, hw⟩ := hg
    refine ⟨rd, h1, h2, fun w => ?_⟩
    obtain ⟨sem, h3, hpc⟩ := hw w
    refine ⟨sem, h3, fun db pre ho hgen => hpc _ (used_hold hc hd fun a hm d he => ?_)⟩
    cases hp : d.about r.spec.target with
    | preState => exact absurd (List.mem_map.2 ⟨a, hm, by simp [aboutOf, hc.lib, he, hp]⟩) hno
    | generated => exact hgen a hm d he hp
    | otherInputs => exact (@Premise.otherInputs_any_prestate (E.moment w) d _ hp w db pre).2 (ho a hm d he hp)
  · cases h

end Flowtract

namespace Flowtract.Verify

open Flowtract
open Flowtract.Adapter (Json)

/-! ## The counterexamples of the printed report -/

/-- 題名: 報告に反例として並ぶのは、結果が「反例あり」の命題の行と、その命題について確認された反例の証拠との組であり、そのすべてである

変数:
* `i` — 検証の入力
* `r` — 報告
* `x` — 命題の行と証拠の組 -/
theorem mem_confirmedCounterexamples (i : Input) (r : Report) (x : ObligationRow × Entry) :
    x ∈ confirmedCounterexamples i r ↔
      x.1 ∈ r.obligations ∧ x.1.result = .refuted ∧ x.2 ∈ entries i ∧ x.2.refutes = true ∧
        (x.2.evidence.proposition, x.2.evidence.kind) = x.1.key := by
  simp only [confirmedCounterexamples, List.mem_flatMap, List.mem_filter, List.mem_map,
    Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨row, ⟨h1, h2⟩, en, ⟨h3, h4, h5⟩, rfl⟩
    exact ⟨h1, h2, h3, h5, h4⟩
  · rintro ⟨h1, h2, h3, h5, h4⟩
    exact ⟨x.1, ⟨h1, h2⟩, x.2, ⟨h3, h4, h5⟩, rfl⟩

theorem fault_not_verified (i : Input) (o : Cli.Outcome) (h : fault i = some o) (r : Report) : o ≠ .verified r := by
  unfold fault at h
  repeat' split at h
  all_goals cases h
  all_goals exact nofun

/-- 題名: 報告の出る検証では、確認された反例は、その命題の検証が行え、技術的な異常が無ければ、1 つも漏れずに報告に並ぶ

**No confirmed counterexample is missing from the report**, whatever the exit code: an anomaly of another proposition (5) or a difference of the output columns
hides none. `confirmed_printed` is the case of a run that ends with 1.

変数:
* `i` — 検証の入力
* `L` — ライブラリ
* `r` — その実行の報告
* `en` — 確認された反例の証拠
* `row` — その命題の行 -/
theorem confirmed_printed_anyway (i : Input) (L : Project) (r : Report) (ho : outcomeWith i L = .verified r) (en : Entry) (hen : en ∈ entries i) (hr : en.refutes = true)
    (hp' : ∀ p ∈ i.spec.propositions, p.key = (en.evidence.proposition, en.evidence.kind) →
      propositionPrecheck (checkers i L) (request i) p = none ∧ ¬ HasAnomaly (checkers i L) (request i) p) :
    ∃ row, (row, en) ∈ confirmedCounterexamples i r := by
  have hf : fault i = none := by
    unfold outcomeWith at ho
    cases h : fault i with
    | none => rfl
    | some o => rw [h] at ho; dsimp only at ho; subst ho; exact absurd rfl (fault_not_verified i _ h r)
  have hrep : r = mkReport (checkers i L) (request i) := by
    simp only [outcomeWith, hf, Cli.verifyOutcome, Cli.Outcome.verified.injEq] at ho
    exact ho.symm
  have hen' := hen
  simp only [entries, List.mem_map] at hen
  obtain ⟨⟨e, k⟩, -, hee⟩ := hen
  have hr' := hr
  simp only [Entry.refutes, Bool.and_eq_true] at hr'
  obtain ⟨hc, hm⟩ := hr'
  have hce : e.counterexample.isSome = true := by rw [← hee] at hc; exact hc
  have hx : ∃ x, expected i.system e = some x := by
    rw [← hee] at hm
    cases hx : expected i.system e with
    | none => rw [hx] at hm; split at hm <;> simp_all
    | some x => exact ⟨x, rfl⟩
  obtain ⟨x, hx⟩ := hx
  simp only [expected, Option.map_eq_some_iff] at hx
  obtain ⟨sp, hsp, -⟩ := hx
  cases hp : i.propOf e with
  | none => rw [propOf_propositionOf, hsp] at hp; cases hp
  | some p =>
    have hf' := hp
    simp only [Input.propOf] at hf'
    have hkey := List.find?_some hf'
    simp only [beq_iff_eq] at hkey
    have hpm : p ∈ i.spec.propositions := List.mem_of_find?_eq_some hf'
    have hgoal : en.goal = some (genGoal i.spec i.impl.version p (i.spec.statedFor p)) := by
      rw [← hee]; simp [hp, Input.goalRefs, hce]
    have hcx : (checkers i L).counterexample (genGoal i.spec i.impl.version p (i.spec.statedFor p))
        en.proofDigest = true := by
      simp only [checkers, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact ⟨en, hen', ⟨hgoal, rfl⟩, hr⟩
    have hev : (en.evidence.proposition, en.evidence.kind) = p.key := by rw [← hee]; exact hkey.symm
    have href : HasVerdict (checkers i L) (request i) p .refuted := by
      refine ⟨Entry.toEvidence i en, List.mem_map.2 ⟨en, hen', rfl⟩, by simp [Entry.toEvidence, hev], ?_⟩
      show classify (observeWith (checkers i L) (i.spec.statedFor p) (genGoal i.spec i.impl.version p)
        (Entry.toEvidence i en).goal (Entry.toEvidence i en).artifact _ _) = .refuted
      have hg' : (Entry.toEvidence i en).goal =
          genGoal i.spec i.impl.version p (i.spec.statedFor p) := by simp [Entry.toEvidence, hgoal]
      have hart : (Entry.toEvidence i en).artifact = .counterexample en.proofDigest := by
        simp [Entry.toEvidence, hc]
      rw [hg', hart]
      simp [observeWith, hcx, classify]
    obtain ⟨hpre, hno⟩ := hp' p hpm hev.symm
    obtain ⟨hver, hsup, hty⟩ := (propositionPrecheck_none_iff _ _ _).1 hpre
    have hres : rowResult (checkers i L) (request i) p = .refuted :=
      (rowResult_refuted_iff _ _ _).2 ⟨hver, hsup, hty, href,
        fun h => hno (.inl ⟨hpre, h, href⟩), fun h => hno (.inr h)⟩
    refine ⟨obligationRow (checkers i L) (request i) p, (mem_confirmedCounterexamples i r _).2 ?_⟩
    rw [hrep]
    exact ⟨List.mem_map.2 ⟨p, hpm, rfl⟩, hres, hen', hr, hev⟩

/-- 題名: 終了コード 1 で終わる検証では、確認された反例は 1 つも漏れずに報告に並ぶ

**No confirmed counterexample is missing from the report** of a run that ends with "not
established", also where the output columns differ from the stated ones. (With a checked proof and
a confirmed counterexample of one proposition the run ends with 5 instead.)

変数:
* `i` — 検証の入力
* `L` — ライブラリ
* `r` — その実行の報告
* `en` — 確認された反例の証拠
* `row` — その命題の行 -/
theorem confirmed_printed (i : Input) (L : Project) (r : Report)
    (ho : outcomeWith i L = .verified r) (h1 : Cli.exitCode (outcomeWith i L) = 1)
    (en : Entry) (hen : en ∈ entries i) (hr : en.refutes = true) :
    ∃ row, (row, en) ∈ confirmedCounterexamples i r := by
  obtain ⟨hf, h1'⟩ := (outcome_one i L).1 h1
  have hcls : (mkReport (checkers i L) (request i)).exitClass = .notEstablished := by
    simp only [Cli.verifyOutcome, Cli.exitCode, Cli.Outcome.exitClass] at h1'
    cases hx : (mkReport (checkers i L) (request i)).exitClass <;> rw [hx] at h1' <;>
      simp [ExitClass.code] at h1' ⊢
  obtain ⟨hno, -, -, -, -, -, hver, hsup, hty, -⟩ := (exit_notEstablished_iff _ _).1 hcls
  exact confirmed_printed_anyway i L r ho en hen hr fun p hp _ => ⟨(propositionPrecheck_none_iff _ _ _).2 ⟨hver, hsup, hty.1 p hp⟩, hno p hp⟩

/-- 題名: 報告の反例はどれも、形式モデル上の反例で BigQuery では再現を確かめていないと記され、カーネルが確かめたデータを内容に持つ

**What a printed counterexample says about itself.** The scope is always the formal model, the
member about BigQuery is always "not reproduced", and the content is made from the data the
kernel was asked about.

変数:
* `i` — 検証の入力
* `row` — 命題の行
* `en` — 確認された反例の証拠
* `cx` — その反例のデータ -/
theorem confirmedJson_facts (i : Input) (row : ObligationRow) (en : Entry) (cx : Counterexample)
    (h : en.fact.bind (·.counterexample) = some cx) :
    (confirmedJson i row en).get? "scope" = some (.str "formalModel") ∧
    (confirmedJson i row en).get? "reproducedOnBigQuery" = some (.bool false) ∧
    (confirmedJson i row en).get? "content" = some (counterexampleDataJson i true cx) := by
  refine ⟨rfl, rfl, ?_⟩
  show some (match en.fact.bind (·.counterexample) with
    | some cx => counterexampleDataJson i true cx
    | none => .null) = _
  rw [h]

/-! ## The other lists -/

/-- 題名: 証拠はどれも、その命題の行か、どの命題にも当たらない証拠の一覧に書かれる

**No item of evidence disappears from the printed report.** The row of a proposition prints
every entry with its key (`obligationJson`, `normalExecutionJson`).

変数:
* `i` — 検証の入力
* `L` — ライブラリ
* `en` — 証拠と事実の組
* `row` — 報告の、命題の行
* `u` — 報告の、どの命題にも当たらない証拠 -/
theorem evidence_printed (i : Input) (L : Project) (en : Entry) (hen : en ∈ entries i) :
    (∃ row ∈ (mkReport (checkers i L) (request i)).obligations,
      en ∈ (entries i).filter fun en => (en.evidence.proposition, en.evidence.kind) == row.key) ∨
    ∃ u ∈ (mkReport (checkers i L) (request i)).unmatched,
      u.key = (en.evidence.proposition, en.evidence.kind) := by
  rcases evidence_reported (checkers i L) (request i) (Entry.toEvidence i en)
    (List.mem_map.2 ⟨en, hen, rfl⟩) with ⟨p, hp, hk, -⟩ | ⟨u, hu, hk, -⟩
  · exact .inl ⟨_, (mkReport_obligations _ _).2 p hp, List.mem_filter.2 ⟨hen, beq_iff_eq.2 hk⟩⟩
  · exact .inr ⟨u, hu, hk⟩

/-- 題名: JSON の報告の命題の行には、その命題に出された証拠がどれも、定理について確かめた事実とともに書かれる

**The printed row of a proposition holds every entry of evidence with its key, with the facts of
its theorem**: whether it is in the project, whether its type is the goal of this run, whether
the kernel accepted it, and the axioms it uses.

変数:
* `i` — 検証の入力
* `row` — 命題の行
* `en` — その命題に出された証拠と事実の組
* `f` — その証拠について確かめた事実 -/
theorem row_evidence_printed (i : Input) (row : ObligationRow) (en : Entry) (f : EvidenceFact)
    (hen : en ∈ entries i) (hk : (en.evidence.proposition, en.evidence.kind) = row.key)
    (hf : en.fact = some f) :
    ∃ es facts, (obligationJson i row).get? "evidence" = some (.arr es) ∧
      (normalExecutionJson i row).get? "evidence" = some (.arr es) ∧
      entryJson i en ∈ es ∧ (entryJson i en).get? "facts" = some facts ∧
      facts.get? "proof" = some (theoremFactJson f.proof) := by
  refine ⟨_, _, rfl, rfl, List.mem_map.2 ⟨en, List.mem_filter.2 ⟨hen, beq_iff_eq.2 hk⟩, rfl⟩, rfl, ?_⟩
  rw [hf]; rfl

/-- 題名: 報告の前提の行から重なりを除いても、どの前提も、その使用の区分とともに残り、新しい行は増えない

変数:
* `r` — 報告
* `a` — 前提の行 -/
theorem rowsOnce_same (r : Report) :
    (∀ a ∈ r.assumptionRows, ∃ b ∈ rowsOnce r, b.assumption = a.assumption ∧ b.use = a.use) ∧
      ∀ b ∈ rowsOnce r, b ∈ r.assumptionRows := by
  have key : ∀ (xs acc : List AssumptionRow),
      let out := xs.foldl (fun acc a =>
        if acc.any (fun b => b.assumption == a.assumption && b.use == a.use) then acc else acc ++ [a]) acc
      (∀ a, a ∈ acc ∨ a ∈ xs → ∃ b ∈ out, b.assumption = a.assumption ∧ b.use = a.use) ∧
        ∀ b ∈ out, b ∈ acc ∨ b ∈ xs := by
    intro xs
    induction xs with
    | nil =>
      intro acc
      exact ⟨fun a ha => ⟨a, ha.resolve_right (by simp), rfl, rfl⟩, fun b hb => .inl hb⟩
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons]
      by_cases hx : acc.any (fun b => b.assumption == x.assumption && b.use == x.use) = true
      · rw [ite_eq_left hx]
        obtain ⟨h1, h2⟩ := ih acc
        refine ⟨fun a ha => ?_, fun b hb => ?_⟩
        · rcases ha with ha | ha
          · exact h1 a (.inl ha)
          · rcases List.mem_cons.1 ha with rfl | ha
            · obtain ⟨c, hc, he⟩ := List.any_eq_true.1 hx
              simp only [Bool.and_eq_true, beq_iff_eq] at he
              obtain ⟨b, hb, h3, h4⟩ := h1 c (.inl hc)
              exact ⟨b, hb, h3.trans he.1, h4.trans he.2⟩
            · exact h1 a (.inr ha)
        · exact (h2 b hb).imp_right (List.mem_cons_of_mem _)
      · rw [ite_eq_right hx]
        obtain ⟨h1, h2⟩ := ih (acc ++ [x])
        refine ⟨fun a ha => h1 a ?_, fun b hb => ?_⟩
        · rcases ha with ha | ha
          · exact .inl (List.mem_append_left _ ha)
          · rcases List.mem_cons.1 ha with rfl | ha
            · exact .inl (by simp)
            · exact .inr ha
        · rcases h2 b hb with h | h
          · rcases List.mem_append.1 h with h | h
            · exact .inl h
            · exact .inr (by simp at h; simp [h])
          · exact .inr (List.mem_cons_of_mem _ h)
  obtain ⟨h1, h2⟩ := key r.assumptionRows []
  exact ⟨fun a ha => h1 a (.inr ha), fun b hb => (h2 b hb).resolve_left (by simp)⟩

/-- 題名: 報告の「形式命題の無い条件」に並ぶのは、要件体系の条件のうち命題が 1 つも無いものであり、そのすべてである

変数:
* `s` — 要件体系
* `x` — 報告に書く条件。名前、要件の識別子、条件の文、形式化していない理由
* `q` — 要件体系の要件
* `k` — 要件の中での条件の順番
* `c` — 要件の条件 -/
theorem mem_unformalizedConditions (s : Spec.System) (x : UnformalizedCondition) :
    x ∈ unformalizedConditions s ↔ ∃ q ∈ s.requirements, ∃ (k : Nat) (c : Spec.Condition),
      q.conditions[k]? = some c ∧ c.propositions = [] ∧
        x = ⟨Spec.conditionLabel q.id k, q.id, c.text, flatText c.description.notFormal⟩ := by
  simp only [unformalizedConditions, List.mem_flatMap, List.mem_filterMap, Prod.exists,
    List.mem_zipIdx_iff_getElem?, List.isEmpty_iff]
  constructor
  · rintro ⟨q, hq, c, k, hc, h⟩
    split at h
    · rename_i he; cases h; exact ⟨q, hq, k, c, hc, he, rfl⟩
    · cases h
  · rintro ⟨q, hq, k, c, hc, he, rfl⟩
    exact ⟨q, hq, c, k, hc, by simp [he]⟩

/-! ## The text report and the JSON report -/

/-- 意味: JSON の報告から、種類 `k` の項目の並びを取り出したもの。その場所が無ければ「なし」。正常実行は
1 件だけの項目で、無いときは `null` と書かれている。 -/
def jsonItems (doc : Json) : ItemKind → Option (List Json)
  | .propositions => (doc.get? "propositions").bind Json.items?
  | .normalExecution => (doc.get? "normalExecution").map fun
      | .null => []
      | v => [v]
  | .unformalized => (doc.get? "unformalizedConditions").bind Json.items?
  | .needsConfirmation => (doc.get? "assumptions").bind fun a =>
      (a.get? "needingOutsideConfirmation").bind Json.items?
  | .unusedAssumptions => (doc.get? "assumptions").bind fun a =>
      (a.get? "unusedInThisRun").bind Json.items?
  | .undetermined => (doc.get? "assumptions").bind fun a =>
      (a.get? "undetermined").bind Json.items?
  | .nodes => (doc.get? "closure").bind fun a => (a.get? "nodes").bind Json.items?
  | .unmatchedEvidence => (doc.get? "unmatchedEvidence").bind Json.items?
  | .outsidePremises => (doc.get? "outsidePremises").bind Json.items?
  | .readingWarnings => (doc.get? "warnings").bind Json.items?
  | .unusedContracts => (doc.get? "contracts").bind fun a => (a.get? "notCalled").bind Json.items?
  | .ordering => (doc.get? "ordering").bind fun a => (a.get? "dependencies").bind Json.items?
  | .unreadDependencies => (doc.get? "ordering").bind fun a => (a.get? "unread").bind Json.items?
  | .readings => (doc.get? "readings").bind Json.items?

/-- The lines of a section appear in the text report one after another. -/
theorem section_lines (i : Input) (g : Origin) (r : Report) (s : TextSection)
    (hs : s ∈ textSections i r) (k : ItemKind) (hk : k ∈ s.kinds) :
    ∃ before after, reportLines i g (.verified r) =
      before ++ ((reportItems i r k).flatMap (itemLines i)).map oneLine ++ after := by
  obtain ⟨a, b, hab⟩ := List.append_of_mem hk
  have hb : ∃ x y, s.lines i r = x ++ (reportItems i r k).flatMap (itemLines i) ++ y := by
    unfold TextSection.lines
    dsimp only
    split
    · rename_i h
      rw [List.isEmpty_iff, hab] at h
      have h0 : (reportItems i r k).flatMap (itemLines i) = [] := by
        simp only [List.flatMap_append, List.flatMap_cons, List.append_eq_nil_iff] at h
        exact h.1.2.1
      exact ⟨s.head ++ s.empty ++ [""], [], by rw [h0]; simp⟩
    · exact ⟨s.head ++ a.flatMap (fun k => (reportItems i r k).flatMap (itemLines i)),
        b.flatMap (fun k => (reportItems i r k).flatMap (itemLines i)) ++ s.other ++ [""], by
          rw [hab]; simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]⟩
  obtain ⟨x, y, hxy⟩ := hb
  obtain ⟨c, d, hcd⟩ := List.append_of_mem hs
  have h1 : (reportItems i r k).flatMap (itemLines i) <:+: (textSections i r).flatMap (·.lines i r) := by
    rw [hcd, List.flatMap_append, List.flatMap_cons, hxy]
    exact ⟨c.flatMap (·.lines i r) ++ x, y ++ d.flatMap (·.lines i r), by simp only [List.append_assoc]⟩
  have h2 : ∀ p q : List String, (textSections i r).flatMap (·.lines i r) <:+:
      p ++ (textSections i r).flatMap (·.lines i r) ++ q := fun p q => ⟨p, q, rfl⟩
  obtain ⟨u, v, huv⟩ := (h1.trans (h2 _ _)).map oneLine
  exact ⟨u, v, huv.symm⟩

/-- 題名: 文の報告と JSON の報告は、外部の前提のほかのどの種類の項目についても、同じ一覧の項目を、同じ順に、漏れも追加も無く書く

**Both reports print exactly the items of one list.** In the JSON report the items of a kind
are the JSON forms of `reportItems`; in the text report the lines of the same items stand one
after another, and every kind has exactly one section. The outside premises stand in the text report ask by ask, put together by the fact they are about: that every ask of every premise is printed is `reports_same_premises`.

変数:
* `i` — 検証の入力
* `g` — 要件体系と証拠の出どころ
* `r` — 報告
* `k` — 項目の種類。例: 形式命題の無い条件
* `before` — 文の報告の、それより前の行
* `after` — 文の報告の、それより後の行
* `x` — 報告の項目、または文の報告の節
* `l` — 文の報告の行 -/
theorem reports_same_items (i : Input) (g : Origin) (r : Report) (k : ItemKind) :
    jsonItems (reportJson i g (.verified r)) k = some ((reportItems i r k).map fun x => itemJson i x) ∧
    (k ≠ .outsidePremises → ((textSections i r).flatMap (·.kinds)).count k = 1 ∧
      ∃ before after, reportLines i g (.verified r) =
        before ++ ((reportItems i r k).flatMap fun x => itemLines i x).map (fun l => oneLine l) ++ after) := by
  refine ⟨?_, fun ho => ?_⟩
  · unfold reportJson
    by_cases hv : viewTarget i.translation <;> simp only [hv, ↓reduceIte, Bool.false_eq_true] <;> cases k
    case pos.normalExecution | neg.normalExecution =>
      simp only [jsonItems, resultMembers, reportItems]
      cases runRow r <;> rfl
    case pos.readingWarnings | neg.readingWarnings =>
      simp only [reportItems, List.map_map]
      rfl
    all_goals rfl
  · have hc : ((textSections i r).flatMap (·.kinds)).count k = 1 := by
      cases k <;> first | rfl | exact absurd rfl ho
    have hm : k ∈ (textSections i r).flatMap (·.kinds) := List.count_pos_iff.1 (by omega)
    obtain ⟨s, hs, hk⟩ := List.mem_flatMap.1 hm
    exact ⟨hc, section_lines i g r s hs k hk⟩

/-- Every fact stands in the text report, in the part it belongs to. -/
theorem premiseLines_group {ps : List PrintedPremise} {x : ModelConditions.Topic × List PrintedPremise} (hx : x ∈ premiseGroups ps) :
    groupLines x <:+: premiseLines ps := by
  have hh : ∃ h ∈ premiseHeads, h.1 = groupPlace x := by
    cases groupPlace x <;> simp [premiseHeads]
  obtain ⟨h, hm, e⟩ := hh
  have hf : x ∈ (premiseGroups ps).filter (groupPlace · = h.1) := List.mem_filter.2 ⟨hx, by simp [e]⟩
  have one : groupLines x <:+: placeLines ps h := by
    unfold placeLines
    split
    · rename_i h0; rw [h0] at hf; cases hf
    · rename_i g gs h0
      rw [h0] at hf
      obtain ⟨a, b, hab⟩ := List.append_of_mem hf
      rw [hab, List.flatMap_append, List.flatMap_cons]
      exact ⟨h.2 :: a.flatMap groupLines, b.flatMap groupLines, by simp⟩
  obtain ⟨a, b, hab⟩ := List.append_of_mem hm
  refine one.trans ⟨a.flatMap (placeLines ps), b.flatMap (placeLines ps), ?_⟩
  unfold premiseLines
  rw [hab, List.flatMap_append, List.flatMap_cons, List.append_assoc]

theorem premiseLines_mem {ps : List PrintedPremise} {l : String} (hl : l ∈ premiseLines ps) :
    l ∈ premiseHeads.map (·.2) ∨ ∃ x ∈ premiseGroups ps, l ∈ groupLines x := by
  obtain ⟨h, hm, hl⟩ := List.mem_flatMap.1 hl
  unfold placeLines at hl
  split at hl
  · cases hl
  · rename_i g gs h0
    rcases List.mem_cons.1 hl with rfl | hl
    · exact .inl (List.mem_map_of_mem hm)
    · obtain ⟨x, hx, hl⟩ := List.mem_flatMap.1 hl
      exact .inr ⟨x, (List.mem_filter.1 (h0 ▸ hx)).1, hl⟩

/-- Every line of a premise stands in the lines of its fact, after some words of its own line. -/
theorem groupLines_line {x : ModelConditions.Topic × List PrintedPremise} {p : PrintedPremise} {l : String} (hp : p ∈ x.2) (hl : l ∈ p.lines) :
    ∃ u ∈ groupLines x, ∃ pre, u = pre ++ l := by
  have h : l ∈ (x.2.flatMap (·.lines)).eraseDups := List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨p, hp, hl⟩)
  unfold groupLines
  split
  · rename_i k h0
    rw [h0] at h
    exact ⟨_, List.mem_singleton.2 rfl, groupHead x ++ " ", by rw [List.mem_singleton.1 h]⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem h), "      - ", rfl⟩

/-- And nothing else stands there: a line of a fact is its heading, or ends with a line of one of its premises. -/
theorem groupLines_mem {x : ModelConditions.Topic × List PrintedPremise} {u : String} (hu : u ∈ groupLines x) :
    u = groupHead x ∨ ∃ p ∈ x.2, ∃ l ∈ p.lines, ∃ pre, u = pre ++ l := by
  have back : ∀ l ∈ (x.2.flatMap (·.lines)).eraseDups, ∃ p ∈ x.2, l ∈ p.lines := fun l h => List.mem_flatMap.1 (List.mem_eraseDups.1 h)
  unfold groupLines at hu
  split at hu
  · rename_i k h0
    obtain ⟨p, hp, hl⟩ := back k (by rw [h0]; exact List.mem_singleton.2 rfl)
    exact .inr ⟨p, hp, k, hl, groupHead x ++ " ", List.mem_singleton.1 hu⟩
  · rcases List.mem_cons.1 hu with rfl | hu
    · exact .inl rfl
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
      obtain ⟨p, hp, hl⟩ := back l hl
      exact .inr ⟨p, hp, l, hl, "      - ", rfl⟩

theorem oneLine_append (a b : String) : oneLine (a ++ b) = oneLine a ++ oneLine b := by
  simp only [oneLine, String.toList_append, List.flatMap_append, String.ofList_append]

/-- 題名: JSON の報告に載る外部の前提が確認するよう求めることは、どれも、文の報告に書かれる。文の報告には、それ以外のことを書かない

**Every ask of every premise is printed, and nothing is invented.** (`lead` names the table of a schema premise and asks for nothing; the item prints it before the asks.) The JSON report lists every premise in full; its text is put together from a list of
asks with their explanations. The text report says every fact once (`premiseGroups`): each premise belongs to a printed item, whose heading names the
tables of the premise, and each of its asks stands in a line of the text report. Each item holds at least one premise, and only premises of the JSON
report about its fact; every line of the section is a heading, or ends with a line of such a premise: its columns, the digest of its contract, or one of its asks.

説明の文（確認することに添えてある理由など）は、JSON の報告にだけある。確認することを、説明のほうに書いていないかどうかは、証明していない。

変数:
* `i` — 検証の入力
* `g` — 要件体系と証拠の出どころ
* `r` — 報告
* `p` — 報告に書く前提 1 件
* `a` — 前提が確認するよう求めること 1 つ
* `x` — 文の報告の項目。事実と、その事実についての前提
* `t` — 前提が名前を挙げるテーブル
* `l` — 文の報告の行、または前提の行
* `u` — 項目の行
* `pre` — 行の、それより前の部分
* `post` — 行の、それより後の部分
* `before` — 文の報告の、それより前の行
* `after` — 文の報告の、それより後の行 -/
theorem reports_same_premises (i : Input) (g : Origin) (r : Report) :
    jsonItems (reportJson i g (.verified r)) .outsidePremises = some ((printedPremises i r).map (·.toJson)) ∧
    (∀ p ∈ printedPremises i r, p.toJson.getStr? "text" = some (p.lead ++ Ask.full p.asks) ∧ p.asks ≠ [] ∧
      (∀ a ∈ p.asks, ∃ l ∈ reportLines i g (.verified r), ∃ pre post, l = pre ++ oneLine a.en ++ post) ∧
      ∃ x ∈ premiseGroups (printedPremises i r), x.1 = p.topic ∧ p ∈ x.2 ∧ ∀ t ∈ p.tables, t ∈ (x.2.flatMap (·.tables)).eraseDups) ∧
    (∀ x ∈ premiseGroups (printedPremises i r), x.2 ≠ [] ∧ (∀ p ∈ x.2, p ∈ printedPremises i r ∧ p.topic = x.1) ∧
      (∃ before after, reportLines i g (.verified r) = before ++ (groupLines x).map (fun l => oneLine l) ++ after) ∧
      ∀ u ∈ groupLines x, u = groupHead x ∨ ∃ p ∈ x.2, ∃ l ∈ p.lines, ∃ pre, u = pre ++ l) ∧
    ∀ l ∈ premiseLines (printedPremises i r), l ∈ premiseHeads.map (·.2) ∨ ∃ x ∈ premiseGroups (printedPremises i r), l ∈ groupLines x := by
  have cov := ModelConditions.grouped_covers PrintedPremise.topic (printedPremises i r)
  have shown : ∀ x ∈ premiseGroups (printedPremises i r), ∃ before after, reportLines i g (.verified r) = before ++ (groupLines x).map (fun l => oneLine l) ++ after := by
    intro x hx
    have hs : ∃ s ∈ textSections i r, s.other = premiseLines (printedPremises i r) := by
      exact ⟨(textSections i r)[11]'(show 11 < 18 by decide), List.getElem_mem _, rfl⟩
    obtain ⟨s, hs, he⟩ := hs
    have h0 : groupLines x <:+: s.lines i r := by
      have h1 := premiseLines_group hx
      rw [← he] at h1
      refine h1.trans ?_
      unfold TextSection.lines
      dsimp only
      split
      · rename_i h
        rw [List.isEmpty_iff, List.append_eq_nil_iff] at h
        rw [h.2]; exact List.nil_infix
      · exact ⟨s.head ++ s.kinds.flatMap (fun k => (reportItems i r k).flatMap (itemLines i)), [""], by simp only [List.append_assoc]⟩
    obtain ⟨c, d, hcd⟩ := List.append_of_mem hs
    have h2 : groupLines x <:+: (textSections i r).flatMap (·.lines i r) := h0.trans (by
      rw [hcd, List.flatMap_append, List.flatMap_cons]
      exact ⟨c.flatMap (·.lines i r), d.flatMap (·.lines i r), by simp only [List.append_assoc]⟩)
    have h3 : ∀ p q : List String, (textSections i r).flatMap (·.lines i r) <:+: p ++ (textSections i r).flatMap (·.lines i r) ++ q := fun p q => ⟨p, q, rfl⟩
    obtain ⟨u, v, huv⟩ := (h2.trans (h3 _ _)).map oneLine
    exact ⟨u, v, huv.symm⟩
  refine ⟨?_, fun p hp => ⟨p.text_json, p.asks_ne, fun a ha => ?_, ?_⟩, fun x hx => ⟨(cov.2 x hx).1, (cov.2 x hx).2, shown x hx, fun u hu => groupLines_mem hu⟩,
    fun l hl => premiseLines_mem hl⟩
  · rw [(reports_same_items i g r .outsidePremises).1]
    simp only [reportItems, List.map_map]; rfl
  · obtain ⟨x, hx, -, h2⟩ := cov.1 p hp
    obtain ⟨u, hu, pre, rfl⟩ := groupLines_line h2 (List.mem_append_right _ (List.mem_map_of_mem ha))
    obtain ⟨b, c, e⟩ := shown x hx
    refine ⟨_, by rw [e]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hu)), ?_⟩
    have hq : ∃ q s, p.askLine a = q ++ a.en ++ s := by
      unfold PrintedPremise.askLine
      split
      · exact ⟨_, "", (String.append_empty ..).symm⟩
      · exact ⟨"", _, by rw [String.empty_append]; simp only [String.append_assoc]; rfl⟩
      · exact ⟨"", "", by rw [String.empty_append, String.append_empty]⟩
    obtain ⟨q, s, hq⟩ := hq
    exact ⟨oneLine pre ++ oneLine q, oneLine s, by rw [hq]; simp only [oneLine_append, String.append_assoc]⟩
  · obtain ⟨x, hx, h1, h2⟩ := cov.1 p hp
    exact ⟨x, hx, h1, h2, fun t ht => List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨p, h2, ht⟩)⟩

/-- 題名: 成果物の読み取りが外で確認するよう求めることは、JSON の報告に載るものがどれも、文の報告にも、対象の名前とともに 1 行ずつ現れる

**No warning of the reading is lost in the text report**, whatever its kind; the JSON report carries the same list.

変数:
* `i` — 検証の入力
* `g` — 要件体系と証拠の出どころ
* `r` — 検証の報告
* `w` — 読み取りの警告。例: `microbatch` のモデルについて、1 つのバッチだけを検証したこと -/
theorem warnings_in_text (i : Input) (g : Origin) (r : Report) :
    jsonItems (reportJson i g (.verified r)) .readingWarnings =
      some (i.translation.warnings.map Translate.warningJson) ∧
    ∃ before after, reportLines i g (.verified r) = before ++
      i.translation.warnings.map (fun w => oneLine ("  - " ++ w.about ++ ": " ++ inWords w.confirm)) ++ after := by
  obtain ⟨h1, h0⟩ := reports_same_items i g r .readingWarnings
  obtain ⟨-, a, b, h⟩ := h0 (by decide)
  refine ⟨by rw [h1]; simp only [reportItems, List.map_map]; rfl, a, b, ?_⟩
  rw [h]
  congr 2
  simp only [reportItems]
  generalize i.translation.warnings = ws
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons, List.flatMap_cons, List.map_append, ih]; rfl

/-- 題名: `microbatch` のモデルが閉包にあれば、命題の行にも正常実行の行にも、「実行」が 1 つのバッチを指すことが、そのモデルの名前とともに書かれる

変数:
* `i` — 検証の入力
* `row` — 報告の、命題の行
* `w` — 1 つのバッチだけを検証したと述べる警告 -/
theorem one_batch_said (i : Input) (row : ObligationRow) (w : Adapter.Warning) (h : w ∈ i.translation.warnings) (hw : w.confirm = Adapter.Dbt.batchPremise) :
    w.node ∈ Adapter.batchNodes i.translation.warnings ∧ batchLines i ≠ [] ∧ batchLines i <:+: obligationLines i row ∧ batchLines i <:+: runLines i row := by
  have hm : w.node ∈ Adapter.batchNodes i.translation.warnings :=
    List.mem_eraseDups.2 (List.mem_map_of_mem (List.mem_filter.2 ⟨h, by simp [hw]⟩))
  have here : ∀ {x t u : List String}, x <:+: t → x <:+: t ++ u := fun h => h.trans (List.prefix_append _ _).isInfix
  refine ⟨hm, ?_, ?_, ?_⟩
  · unfold batchLines; split
    · rename_i hn; rw [hn] at hm; cases hm
    · simp
  · unfold obligationLines; dsimp only
    repeat (first | with_reducible exact List.infix_append _ _ _ | with_reducible exact (List.suffix_append _ _).isInfix | apply here)
  · unfold runLines; dsimp only
    repeat (first | with_reducible exact List.infix_append _ _ _ | with_reducible exact (List.suffix_append _ _).isInfix | apply here)

/-- 意味: 文の報告が結果を表す語。 -/
def resultWord : Result → String
  | .proved => "PROVED"
  | .notProved => "NOT PROVED"
  | .refuted => "COUNTEREXAMPLE"

/-- 題名: 命題の行は、JSON の報告にも文の報告の 1 行目にも、同じ識別子と、同じ結果を書く

変数:
* `i` — 検証の入力
* `row` — 報告の、命題の行
* `item` — その行を項目にしたもの
* `rest` — 1 行目の残り
* `tail` — 2 行目以降 -/
theorem result_forms_agree (i : Input) (row : ObligationRow) (item : ReportItem)
    (hi : item = .proposition row ∨ item = .run row) :
    (itemJson i item).get? "id" = some (.str row.key.1) ∧
    (itemJson i item).get? "kind" = some (.str (kindName row.key.2)) ∧
    (itemJson i item).get? "result" = some (.str (resultName row.result)) ∧
    ∃ rest tail, itemLines i item =
      ("  " ++ row.key.1 ++ " [" ++ kindName row.key.2 ++ "]: " ++ resultWord row.result ++ rest) :: tail := by
  have key : ∀ (a b c : String) (x : String) (t : List String), c = b ++ x → (a ++ c) :: t = (a ++ b ++ x) :: t := by
    intro a b c x t h; rw [h, String.append_assoc]
  rcases hi with rfl | rfl
  · refine ⟨rfl, rfl, rfl, ?_⟩
    cases h : row.result <;> simp only [itemLines, obligationLines, h, resultWord, List.cons_append]
    · exact ⟨" (under the assumptions listed for it)", _, key _ _ _ _ _ (by decide)⟩
    · exact ⟨onlyColumnsNote row, _, key _ _ _ _ _ rfl⟩
    · exact ⟨" (in the formal model: the requirement is violated; see the confirmed counterexample below)", _, key _ _ _ _ _ (by decide)⟩
  · refine ⟨rfl, rfl, rfl, ?_⟩
    cases h : row.result <;> simp only [itemLines, runLines, h, resultWord, List.cons_append]
    · exact ⟨" (under the assumptions listed for it)", _, key _ _ _ _ _ (by decide)⟩
    · exact ⟨onlyColumnsNote row, _, key _ _ _ _ _ rfl⟩
    · exact ⟨" (in the formal model: a run that is not a success is permitted; see the confirmed counterexample below)", _, key _ _ _ _ _ (by decide)⟩

/-! ## What every end names -/

/-- 題名: JSON の報告はどの終わり方でも、終了コード・機械可読の理由・見出しを持ち、それは今回の結果のものである

変数:
* `i` — 検証の入力
* `g` — 要件体系と証拠の出どころ
* `o` — 検証の結果 -/
theorem reportJson_exit (i : Input) (g : Origin) (o : Cli.Outcome) :
    (reportJson i g o).get? "exit" = some (Translate.nat (Cli.exitCode o)) ∧
    (reportJson i g o).get? "reason" = some (reasonJson o (misread i o)) ∧
    (reportJson i g o).get? "message" = some (.str (headline i.translation.target o (misread i o))) := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

/-- 題名: 報告に至らなかった検証の JSON は、成立していないと書かれ、命題の結果を 1 つも持たない

変数:
* `i` — 検証の入力
* `g` — 要件体系と証拠の出どころ
* `o` — 報告を伴わない結果。例: 処理の失敗
* `r` — 報告 -/
theorem reportJson_no_result (i : Input) (g : Origin) (o : Cli.Outcome)
    (h : ∀ r, o ≠ .verified r) :
    (reportJson i g o).get? "established" = some (.bool false) ∧
    (reportJson i g o).get? "propositions" = none := by
  cases o <;> first | (exact absurd rfl (h _)) | skip
  all_goals
    constructor
    · rfl
    · unfold reportJson; by_cases hv : viewTarget i.translation <;> simp [hv, basisMembers] <;> rfl

/-- 題名: 中断の機械可読の理由が同じなら、中断させた上限の種類（時間かメモリか）も同じである

変数:
* `k` — 中断させた上限の種類
* `k'` — 別の中断の、上限の種類 -/
theorem interrupted_names_limit (k k' : Cli.LimitKind)
    (h : reasonJson (.interrupted k) = reasonJson (.interrupted k')) : k = k' := by
  cases k <;> cases k' <;> first | rfl | (simp [reasonJson] at h)

/-- 題名: 使えない入力で終わる検証の、文の報告には、その理由が書かれている

変数:
* `i` — 検証の入力
* `g` — 要件体系と証拠の出どころ
* `d` — 入力が使えない理由 -/
theorem input_reason_printed (i : Input) (g : Origin) (d : String) :
    oneLine ("Reason: " ++ d) ∈ reportLines i g (.input (.artifact d)) := by
  unfold reportLines
  exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- 題名: 文の報告は、信頼していることのどれもを、JSON の報告が全文を挙げる番号とともに題名で挙げ、ほかには見出しだけを書く

題名が全文を言い尽くすことは、証明していない。全文は JSON の報告にある。

変数:
* `i` — 検証の入力
* `g` — 要件体系と証拠の出どころ
* `r` — 報告
* `o` — 検証の結果
* `n` — 番号（先頭が 0）
* `t` — 題名と全文の組
* `before` — 文の報告の、それより前の行 -/
theorem trust_titles_printed (i : Input) (g : Origin) (r : Report) (o : Cli.Outcome) :
    (reportJson i g (.verified r)).get? "trustBoundary" = some (.arr ((Translate.trustStatements ++ trustStatements).map Json.str)) ∧
    (∃ before, reportLines i g o = before ++ (trustHead :: trustLines).map oneLine) ∧
    trustLines.length = (Translate.trustStatements ++ trustStatements).length + 2 ∧
    ∀ (n : Nat) (t : String × String), (Translate.trustTitled ++ trustTitled)[n]? = some t →
      "    " ++ toString (n + 1) ++ ". " ++ t.1 ∈ trustLines ∧ (Translate.trustStatements ++ trustStatements)[n]? = some t.2 := by
  refine ⟨?_, ?_, ?_, fun n t h => ⟨?_, ?_⟩⟩
  · unfold reportJson; by_cases hv : viewTarget i.translation <;> simp [hv, basisMembers] <;> rfl
  · unfold reportLines
    dsimp only
    rw [List.map_append]
    exact ⟨_, rfl⟩
  · have h := List.length_eq_countP_add_countP (fun x : (String × String) × Nat => trustOfProject.contains x.1.1 == true)
      (l := (Translate.trustTitled ++ trustTitled).zipIdx)
    have e : ((Translate.trustTitled ++ trustTitled).zipIdx.countP fun x => ¬(trustOfProject.contains x.1.1 == true) = true) =
        (Translate.trustTitled ++ trustTitled).zipIdx.countP fun x => trustOfProject.contains x.1.1 == false :=
      List.countP_congr fun x _ => by cases trustOfProject.contains x.1.1 <;> simp
    rw [e] at h
    simp only [trustLines, trustPart, List.length_append, List.length_cons, List.length_map, ← List.countP_eq_length_filter,
      Translate.trustStatements, trustStatements]
    simp only [List.length_zipIdx, List.length_append] at h
    omega
  · have hz : (t, n) ∈ (Translate.trustTitled ++ trustTitled).zipIdx := List.mem_zipIdx_iff_getElem?.2 h
    unfold trustLines trustPart
    cases hc : trustOfProject.contains t.1
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨(t, n), List.mem_filter.2 ⟨hz, by simp only [hc]; rfl⟩, rfl⟩))
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨(t, n), List.mem_filter.2 ⟨hz, by simp only [hc]; rfl⟩, rfl⟩))
  · rw [Translate.trustStatements, trustStatements, ← List.map_append, List.getElem?_map, h]; rfl

end Flowtract.Verify
