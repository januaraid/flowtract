import Flowtract.Gate

/-!
# Flowtract.Inheritance — existing requirements inherited by a delta / equivalence release
(REQ-40, REQ-41)

A delta or equivalence release proves the required (changed) propositions and the
preservation of existing behaviour. An **existing** requirement — active, but outside the
required set — may be reported as *inherited* only if all of the following hold:

1. the **release gate passed** for this request (proof gate, snapshot, checks);
2. the requirement has no coverage gap (`coverageGaps`: proved for the baseline under its
   own satisfiable assumptions, preservation assumptions included in them, postcondition
   within the preservation scope);
3. **its own** stated assumptions are confirmed on the release snapshot.

Otherwise it is reported as not inheritable, with the reasons. Nothing is reported as
guaranteed under unconfirmed or contradictory assumptions (`inherited_sound`).
-/

namespace Flowtract

/-- Stated assumptions of `p` without a passing, relevant check on the release snapshot. -/
def unconfirmed (c : Checkers) (rr : ReleaseRequest) (p : PropSpec) : AssumptionSet :=
  (rr.proof.spec.statedFor p).filter fun a =>
    !confirmedBy rr.checks (checkRel c rr a) (checkPass c a)

/-- Coverage gaps of `p` for the request's baseline and preservation statement; a missing
baseline or statement counts as "no baseline proof". -/
def inheritGaps (c : Checkers) (rr : ReleaseRequest) (p : PropSpec) : List CoverageGap :=
  match rr.proof.impl.baseline, rr.proof.spec.preservationStatement with
  | some b, some st => coverageGaps c rr.proof b st p
  | _, _ => [.noBaselineProof]

/-- `p` is an active requirement of the head requirement version. -/
def activeRequirement (c : Checkers) (rr : ReleaseRequest) (p : PropSpec) : Bool :=
  match c.reqStore rr.proof.spec.reqRevision rr.proof.spec.target with
  | some head => head.entries.contains p
  | none => false

def inheritedOk (c : Checkers) (rr : ReleaseRequest) (p : PropSpec) : Bool :=
  releaseGate c rr && rr.proof.spec.mode != .full && activeRequirement c rr p &&
    (inheritGaps c rr p).isEmpty && (unconfirmed c rr p).isEmpty

inductive InheritStatus where
  /-- 意味: 既存の要件が、差分検証・同値検証の結果として新しい版に「引き継がれる」と報告される
  状態。リリースゲートを通過し、引き継ぎを妨げる欠け（基準の版での証明がない、など）がなく、
  その要件自身の仮定がリリース対象のスナップショットで確認されている。 -/
  | inherited
  /-- Not inheritable: whether the release gate passed, the coverage gaps and the
  unconfirmed assumptions. -/
  | notInheritable (released : Bool) (gaps : List CoverageGap) (unconfirmed : AssumptionSet)
  deriving DecidableEq, Repr

/-- 意味: 既存の要件の命題一つについて、新しい版に引き継がれるかどうかを決める関数。リリース
ゲートを通過し、全件検証ではなく、命題が現在の要件の版で有効で、引き継ぎを妨げる欠けがなく、
命題自身の仮定がすべて確認済みなら「引き継がれる」。そうでなければ「引き継げない」とし、リリース
ゲートの合否、欠けの一覧、未確認の仮定の一覧を添える。

例: 今回変更していない要件 REQ-05 が基準の実装の版 v11 で証明済みで、その仮定も確認済みなら、
実装の版 v12 に引き継がれる。 -/
def inheritStatus (c : Checkers) (rr : ReleaseRequest) (p : PropSpec) : InheritStatus :=
  if inheritedOk c rr p then .inherited
  else .notInheritable (releaseGate c rr) (inheritGaps c rr p) (unconfirmed c rr p)

theorem inheritStatus_inherited_iff (c : Checkers) (rr : ReleaseRequest) (p : PropSpec) :
    inheritStatus c rr p = .inherited ↔ inheritedOk c rr p = true := by
  unfold inheritStatus
  cases inheritedOk c rr p <;> simp

/-- Report of every active requirement outside the required set.

意味: 継承の報告を作る関数。現在の要件の版で有効な命題のうち、今回の検証で必要とされていない
もの（既存の要件）それぞれに、引き継がれるかどうかの状態を付けた一覧。要件の版が保管場所に
見つからなければ空。

例: 差分検証で REQ-01 だけを検証する依頼なら、残りの有効な要件 REQ-02 から REQ-05 について
それぞれ「引き継がれる」か「引き継げない」かが並ぶ。 -/
def inheritanceReport (c : Checkers) (rr : ReleaseRequest) :
    List (PropSpec × InheritStatus) :=
  match c.reqStore rr.proof.spec.reqRevision rr.proof.spec.target with
  | some head =>
    (head.entries.filter fun p => !rr.proof.spec.propositions.contains p).map fun p =>
      (p, inheritStatus c rr p)
  | none => []

/-- No existing requirement is left out of the report.

変数:
* `c` — 信頼する検査器一式（証明の再検査、要件の保管場所の参照、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `rr` — リリース判定の依頼（検証の依頼に、リリース対象データのスナップショットとデータ検査の記録を添えたもの）。例: sales_daily について、基準の実装の版 v11 からの差分検証でリリースしてよいかの依頼
* `head` — 保管場所にある、依頼の要件の版・対象テーブルの有効な要件一式。例: 要件の版 r3 の sales_daily の要件 REQ-01 から REQ-05
* `p` — その中にあり、今回の検証で必要とされていない既存の要件の命題。例: 要件 REQ-05 の事後条件
-/
theorem inheritanceReport_complete (c : Checkers) (rr : ReleaseRequest)
    (head : Repository.ReqVersion)
    (hh : c.reqStore rr.proof.spec.reqRevision rr.proof.spec.target = some head) (p : PropSpec)
    (hp : p ∈ head.entries) (hout : p ∉ rr.proof.spec.propositions) :
    (p, inheritStatus c rr p) ∈ inheritanceReport c rr := by
  simp only [inheritanceReport, hh, List.mem_map, List.mem_filter]
  exact ⟨p, ⟨hp, by simpa using hout⟩, rfl⟩

/-- An inherited status is reported only when the release gate passed. -/
theorem inherited_requires_release (c : Checkers) (rr : ReleaseRequest) (p : PropSpec)
    (hs : inheritStatus c rr p = .inherited) : releaseGate c rr = true := by
  have hok := (inheritStatus_inherited_iff c rr p).1 hs
  simp only [inheritedOk, Bool.and_eq_true] at hok
  exact hok.1.1.1.1

/-- A requirement reported as inherited holds for the new version (its generated goal
under its own stated assumptions); those assumptions are jointly satisfiable; and each
of them holds on the release snapshot (in the release context if context dependent).

変数:
* `σ` — 識別子（ダイジェスト）が実際に何を意味するかを与える解釈。例: 仮定のダイジェストに「order_id は NULL でない」という実際の条件を対応させる解釈
* `c` — 信頼する検査器一式（証明の再検査、要件の保管場所の参照、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `rr` — リリース判定の依頼（検証の依頼に、リリース対象データのスナップショットとデータ検査の記録を添えたもの）。例: sales_daily について、基準の実装の版 v11 からの差分検証でリリースしてよいかの依頼
* `p` — 「引き継がれる」と報告された既存の要件の命題。例: 要件 REQ-05 の事後条件
* `a` — その命題に対して明示された仮定の任意の一つ。例: 仮定「order_id は NULL でない」
* `ctx` — その仮定がリリース対象のスナップショットで成り立つ実行コンテキスト。例: リリース時の実行日 2026-12-01 を含むコンテキスト
-/
theorem inherited_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (rr : ReleaseRequest) (p : PropSpec) (hs : inheritStatus c rr p = .inherited) :
    (genGoal rr.proof.spec rr.proof.impl.version p (rr.proof.spec.statedFor p)).denote σ.E ∧
    satDenote σ.E (rr.proof.spec.statedFor p) ∧
    (∀ a ∈ rr.proof.spec.statedFor p, ∃ ctx, σ.holdsOn rr.snapshot a ctx ∧
      (ctxDep c a = true → ctx = rr.context)) := by
  have hok := (inheritStatus_inherited_iff c rr p).1 hs
  simp only [inheritedOk, Bool.and_eq_true, bne_iff_ne, ne_eq, List.isEmpty_iff] at hok
  obtain ⟨⟨⟨⟨hrel, hm⟩, _⟩, hgap⟩, hun⟩ := hok
  have hgate : gate c rr.proof = true := gate_complete c rr.proof (releaseGate_sound c rr hrel).proofGate
  unfold inheritGaps at hgap
  cases hb : rr.proof.impl.baseline with
  | none => simp [hb] at hgap
  | some b =>
    cases hst : rr.proof.spec.preservationStatement with
    | none => simp [hb, hst] at hgap
    | some st =>
      simp only [hb, hst] at hgap
      refine ⟨coverage_transfer σ c hc (gate c) (gate_isSound c) rr.proof hgate hm b st hb hst p hgap,
        ?_, fun a ha => ?_⟩
      · have hbase := hgap
        simp only [coverageGaps, List.append_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false,
          Decidable.not_not] at hbase
        obtain ⟨⟨hbase, _⟩, _⟩ := hbase
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hbase
        obtain ⟨e, _, _, hbp⟩ := hbase
        exact (proved_semantics σ c hc hbp).2
      · have hconf : confirmedBy rr.checks (checkRel c rr a) (checkPass c a) = true := by
          have hnot : a ∉ unconfirmed c rr p := by rw [hun]; exact List.not_mem_nil
          simp only [unconfirmed, List.mem_filter, Bool.not_eq_true', not_and,
            Bool.not_eq_false] at hnot
          exact hnot ha
        obtain ⟨⟨k, _, hrel', hok'⟩, _⟩ := (confirmedBy_iff _ _ _).1 hconf
        simp only [checkRel, checkPass, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
          Bool.not_eq_true'] at hrel' hok'
        obtain ⟨⟨_, hks⟩, hctx⟩ := hrel'
        refine ⟨k.context, ?_, fun hd => ?_⟩
        · rw [← hks]
          exact hc.dataPass _ _ _ _ hok'
        · rcases hctx with h1 | h1
          · rw [hd] at h1
            cases h1
          · exact h1

/-- An existing requirement with an unconfirmed own assumption is reported as not
inheritable, whatever its coverage.

変数:
* `c` — 信頼する検査器一式（証明の再検査、要件の保管場所の参照、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `rr` — リリース判定の依頼（検証の依頼に、リリース対象データのスナップショットとデータ検査の記録を添えたもの）。例: sales_daily について、基準の実装の版 v11 からの差分検証でリリースしてよいかの依頼
* `p` — 既存の要件の命題。例: 要件 REQ-05 の事後条件
* `a` — その命題に対して明示された仮定のうち、データ検査で確認されていないもの。例: 検査記録のない仮定「amount は 0 以上」
-/
theorem unconfirmed_not_inherited (c : Checkers) (rr : ReleaseRequest) (p : PropSpec)
    (a : String × Digest) (ha : a ∈ rr.proof.spec.statedFor p)
    (hno : confirmedBy rr.checks (checkRel c rr a) (checkPass c a) = false) :
    inheritStatus c rr p ≠ .inherited := by
  intro hs
  have hok := (inheritStatus_inherited_iff c rr p).1 hs
  simp only [inheritedOk, Bool.and_eq_true, List.isEmpty_iff] at hok
  have hmem : a ∈ unconfirmed c rr p := by
    simp only [unconfirmed, List.mem_filter, Bool.not_eq_true']
    exact ⟨ha, hno⟩
  rw [hok.2] at hmem
  cases hmem

/-- Without a passing release gate nothing is reported as inherited. -/
theorem no_inheritance_without_release (c : Checkers) (rr : ReleaseRequest) (p : PropSpec)
    (h : releaseGate c rr = false) : inheritStatus c rr p ≠ .inherited := by
  intro hs
  rw [inherited_requires_release c rr p hs] at h
  cases h

/-- Full verification inherits nothing (every active requirement is required).

変数:
* `c` — 信頼する検査器一式（証明の再検査、要件の保管場所の参照、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `rr` — 全件検証を指定した、リリース判定の依頼。例: sales_daily の全要件を実装の版 v12 について検証する依頼
* `p` — 任意の要件の命題。例: 要件 REQ-05 の事後条件
-/
theorem full_inherits_nothing (c : Checkers) (rr : ReleaseRequest) (p : PropSpec)
    (hm : rr.proof.spec.mode = .full) : inheritStatus c rr p ≠ .inherited := by
  intro hs
  have hok := (inheritStatus_inherited_iff c rr p).1 hs
  simp [inheritedOk, hm] at hok

end Flowtract
