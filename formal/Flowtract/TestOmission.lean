import Flowtract.Gate
import Flowtract.TestReplacement

/-!
# Flowtract.TestOmission — when an existing test may be omitted (REQ-27)

A decision separate from the proof gate. An existing test may be omitted only if

1. the **release gate passed** (proof and every stated assumption confirmed on the
   release snapshot);
2. the test is **registered**: its meaning is resolvable (`Checkers.testDef`), it is a test
   of the request's target table, and the registry — not the caller — says whether it also
   fails when the run fails;
3. a required postcondition is certified to imply the test property **under that
   proposition's stated assumptions** (the preconditions of the guarantee);
4. if the test fails on run errors: the success obligation of the same requirement is
   required as well.

A test whose meaning cannot be resolved is never omittable. The soundness theorem states
what the proof then guarantees about the test, and under which (confirmed, satisfiable)
assumptions.
-/

namespace Flowtract

open Flowtract.Sql Flowtract.Pipeline

/-- An existing test proposed for omission.

意味: 省略を提案された既存テスト一件。テストの名前、そのテストを不要にすると主張される要件の
ID、テストの定義を指す識別子を持つ。

例: sales_daily の `order_id` 列の not_null テストを、要件 REQ-02 が証明されたので省略したい、
という提案。 -/
structure TestSpec where
  name : String
  /-- Id of the stated requirement claimed to imply the test.

  意味: このテストが確かめる性質を導くと主張される要件の ID。例: `REQ-02`。 -/
  requirement : String
  /-- Digest of the test definition (key of the test registry).

  意味: テストの定義を指す識別子（ダイジェスト）。テストの登録簿を引く鍵で、テストが何を
  確かめるかはここから決まる。 -/
  property : Digest
  deriving DecidableEq, Repr

def coversPost (c : Checkers) (rr : ReleaseRequest) (t : TestSpec) (p : PropSpec) : Bool :=
  p.id == t.requirement && p.kind == .post &&
    c.impliesTest (rr.proof.spec.statedFor p) p.statement t.property

/-- 意味: 命題 `q` が、テスト `t` の名指しする要件の「実行成功の保証」であるかどうか。実行が
失敗したときにも失敗するテストを省略するには、この保証が必要になる。

例: テストが要件 REQ-02 を名指しし、`q` が REQ-02 の実行成功の保証なら真。 -/
def coversSuccess (t : TestSpec) (q : PropSpec) : Bool :=
  q.id == t.requirement && q.kind == .success

/-- 意味: 既存テスト一件を省略してよいかどうかの判断。リリースゲートを通過しており、テストが
登録簿に登録されていて対象テーブルのテストであり、名指しされた要件の必要な事後条件がその明示
された仮定のもとでテストの性質を導くと確認されており、さらに実行の失敗でも失敗するテストなら
同じ要件の実行成功の保証も必要な命題に含まれているときに限り、真。

例: sales_daily の not_null テストは、リリースゲート通過後、要件 REQ-02 の事後条件がそのテストの
性質を導くと確認されていれば省略してよい。 -/
def testOmittable (c : Checkers) (rr : ReleaseRequest) (t : TestSpec) : Bool :=
  releaseGate c rr &&
    match c.testDef t.property with
    | some (target, failsOnError) =>
      target == rr.proof.spec.target && rr.proof.spec.propositions.any (coversPost c rr t) &&
        (!failsOnError || rr.proof.spec.propositions.any (coversSuccess t))
    | none => false

/-- The proof gate alone never replaces a test.

変数:
* `c` — 信頼する検査器一式（証明の再検査、テストの登録簿、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `rr` — リリース判定の依頼（検証の依頼に、リリース対象データのスナップショットとデータ検査の記録を添えたもの）。例: sales_daily の実装の版 v12 を 2026-12-01 時点のデータでリリースしてよいかの依頼
* `t` — 省略を提案された既存テスト。例: sales_daily の `order_id` 列の not_null テスト
-/
theorem no_omission_without_release (c : Checkers) (rr : ReleaseRequest) (t : TestSpec)
    (h : releaseGate c rr = false) : testOmittable c rr t = false := by
  simp [testOmittable, h]

/-- A test whose meaning cannot be resolved is not omittable. -/
theorem unresolved_test_not_omittable (c : Checkers) (rr : ReleaseRequest) (t : TestSpec)
    (h : c.testDef t.property = none) : testOmittable c rr t = false := by
  simp [testOmittable, h]

/-- A test of another table is not omittable. -/
theorem foreign_test_not_omittable (c : Checkers) (rr : ReleaseRequest) (t : TestSpec)
    (target : String) (f : Bool) (h : c.testDef t.property = some (target, f))
    (hne : target ≠ rr.proof.spec.target) : testOmittable c rr t = false := by
  simp [testOmittable, h, hne]

/-- A test that fails on run errors is not replaced by a postcondition alone.

変数:
* `c` — 信頼する検査器一式（証明の再検査、テストの登録簿、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `rr` — リリース判定の依頼（検証の依頼に、リリース対象データのスナップショットとデータ検査の記録を添えたもの）。例: sales_daily の実装の版 v12 を 2026-12-01 時点のデータでリリースしてよいかの依頼
* `t` — 省略を提案された既存テストで、実行の失敗でも失敗すると登録されているもの。例: sales_daily の `order_id` 列の not_null テスト
* `target` — 登録簿がそのテストの対象として記録しているテーブルの名前。例: sales_daily
* `q` — 依頼の要件が必要としている命題の任意の一つ。例: 要件 REQ-02 の事後条件
-/
theorem no_omission_without_success (c : Checkers) (rr : ReleaseRequest) (t : TestSpec)
    (target : String) (h : c.testDef t.property = some (target, true))
    (hno : ∀ q ∈ rr.proof.spec.propositions, coversSuccess t q = false) :
    testOmittable c rr t = false := by
  cases hr : testOmittable c rr t
  · rfl
  · simp only [testOmittable, h, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.any_eq_true] at hr
    rcases hr.2.2 with h' | ⟨q, hq, hcov⟩
    · cases h'
    · rw [hno q hq] at hcov
      cases hcov

/-- Soundness of the omission decision. The test has a meaning `T`, it is a test of the
target, and for a required proposition `p` of the named requirement:
* every successful output of an input satisfying `p`'s stated assumptions satisfies `T`;
* those assumptions are jointly satisfiable, and each holds on the release snapshot;
* if the test fails on run errors, there is a required success obligation `q` of the same
  requirement such that every outcome of an input admissible for both passes the test,
  and `q`'s assumptions are satisfiable and hold on the snapshot as well.

変数:
* `σ` — 識別子（ダイジェスト）が実際に何を意味するかを与える解釈。例: テストの定義のダイジェストに「order_id は NULL でない」という実際の性質を対応させる解釈
* `c` — 信頼する検査器一式（証明の再検査、テストの登録簿、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `rr` — リリース判定の依頼（検証の依頼に、リリース対象データのスナップショットとデータ検査の記録を添えたもの）。例: sales_daily の実装の版 v12 を 2026-12-01 時点のデータでリリースしてよいかの依頼
* `t` — 省略してよいと判断された既存テスト。例: sales_daily の `order_id` 列の not_null テスト
* `T` — そのテストが確かめる性質（入力データと出力テーブルについての条件）。例: 「出力テーブルの order_id に NULL がない」
* `failsOnError` — そのテストが実行の失敗でも失敗するかどうか（登録簿の記録）。例: 実行が失敗すると不合格になるテストなら真
* `p` — テストの名指しする要件の、必要な命題（事後条件）。例: 要件 REQ-02 の事後条件「order_id は NULL でない」
* `sem` — 検証した実装の版が対象テーブルについて示す振る舞い（入力データに対して起こりうる実行結果）。例: 実装の版 v12 の sales_daily の計算
* `db` — `p` の仮定を満たす任意の入力データ。例: raw_orders の order_id に NULL がないデータ
* `tb` — その入力に対する実行が成功したときの出力テーブル。例: 計算された sales_daily の内容
* `a` — `p` に対して明示された仮定の任意の一つ。例: 仮定「raw_orders の order_id は NULL でない」
* `ctx` — その仮定がリリース対象のスナップショットで成り立つ実行コンテキスト。例: 実行日 2026-12-01 を含むコンテキスト
* `q` — 同じ要件の、必要な命題（実行成功の保証）。例: 要件 REQ-02 の「実行は必ず成功する」
* `a#2` — `q` に対して明示された仮定の任意の一つ。例: 仮定「raw_orders の amount は数値に変換できる」
* `ctx#2` — その仮定がリリース対象のスナップショットで成り立つ実行コンテキスト。例: 実行日 2026-12-01 を含むコンテキスト
* `db#2` — `p` の仮定と `q` の仮定をともに満たす任意の入力データ。例: order_id に NULL がなく amount がすべて数値のデータ
* `o` — その入力に対して起こりうる任意の実行結果（成功・失敗・終わらない）。例: sales_daily の計算が成功して得られた出力
-/
theorem testOmittable_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (rr : ReleaseRequest) (t : TestSpec) (h : testOmittable c rr t = true) :
    ∃ T failsOnError, σ.test t.property = some T ∧
      c.testDef t.property = some (rr.proof.spec.target, failsOnError) ∧
      ∃ p ∈ rr.proof.spec.propositions, p.id = t.requirement ∧ ∃ sem,
        versionSem σ.E rr.proof.impl.version rr.proof.spec.target = some sem ∧
        (∀ db tb, asDenote σ.E (rr.proof.spec.statedFor p) db → sem db (.success tb) → T db tb) ∧
        satDenote σ.E (rr.proof.spec.statedFor p) ∧
        (∀ a ∈ rr.proof.spec.statedFor p, ∃ ctx, σ.holdsOn rr.snapshot a ctx) ∧
        (failsOnError = true → ∃ q ∈ rr.proof.spec.propositions, q.id = t.requirement ∧
          satDenote σ.E (rr.proof.spec.statedFor q) ∧
          (∀ a ∈ rr.proof.spec.statedFor q, ∃ ctx, σ.holdsOn rr.snapshot a ctx) ∧
          ∀ db, asDenote σ.E (rr.proof.spec.statedFor p) db →
            asDenote σ.E (rr.proof.spec.statedFor q) db → ∀ o, sem db o → TestPasses T db o) := by
  simp only [testOmittable, Bool.and_eq_true] at h
  obtain ⟨hrel, hrest⟩ := h
  cases hdef : c.testDef t.property with
  | none => simp [hdef] at hrest
  | some m =>
    obtain ⟨target, foe⟩ := m
    simp only [hdef, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
      List.any_eq_true] at hrest
    obtain ⟨⟨htgt, p, hp, hcov⟩, hsucc⟩ := hrest
    subst htgt
    obtain ⟨T, hT⟩ := hc.testDef _ _ hdef
    simp only [coversPost, Bool.and_eq_true, beq_iff_eq] at hcov
    obtain ⟨⟨hid, hkind⟩, himp⟩ := hcov
    obtain ⟨hden, hhold⟩ := releaseGate_semantic_sound σ c hc (releaseGate c)
      (releaseGate_sound c) rr hrel
    have hsem := gate_semantic_sound σ c hc (gate c) (gate_isSound c) rr.proof
      (gate_complete c rr.proof (releaseGate_sound c rr hrel).proofGate)
    have hall : ∀ x : PropSpec, x ∈ rr.proof.spec.propositions →
        ∀ a ∈ rr.proof.spec.statedFor x, ∃ ctx, σ.holdsOn rr.snapshot a ctx := by
      intro x hx a ha
      have hmem : a ∈ rr.proof.spec.allAssumptions := by
        simp only [SpecIdentity.statedFor, List.mem_append] at ha
        simp only [SpecIdentity.allAssumptions, List.mem_append, List.mem_flatMap]
        rcases ha with ha | ha
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr ⟨x, hx, ha⟩)
      obtain ⟨ctx, hctx, _⟩ := hhold a hmem
      exact ⟨ctx, hctx⟩
    have hpd := hden p hp
    simp only [Goal.denote, genGoal, hkind, ObligationKind.goalKind] at hpd
    obtain ⟨rd, sem, hrd, _, hsemv, hpc⟩ := hpd
    have hTimp := hc.impliesTest _ _ _ himp rd T hrd hT
    refine ⟨T, foe, hT, rfl, p, hp, hid, sem, hsemv,
      fun db tb hadm hrun => hTimp db tb hadm (hpc db tb hadm hrun), (hsem.1 p hp).2,
      hall p hp, ?_⟩
    intro hf
    rcases hsucc with hs | ⟨q, hq, hcq⟩
    · rw [hf] at hs
      cases hs
    · simp only [coversSuccess, Bool.and_eq_true, beq_iff_eq] at hcq
      obtain ⟨hqid, hqk⟩ := hcq
      have hqd := hden q hq
      simp only [Goal.denote, genGoal, hqk, ObligationKind.goalKind] at hqd
      obtain ⟨rd', sem', _, _, hsem', hts⟩ := hqd
      have hss : sem' = sem := Option.some.inj (hsem'.symm.trans hsemv)
      subst hss
      refine ⟨q, hq, hqid, (hsem.1 q hq).2, hall q hq, fun db hap haq => ?_⟩
      exact replacement_sound_total
        (c := ⟨fun i => asDenote σ.E (rr.proof.spec.statedFor p) i ∧
          asDenote σ.E (rr.proof.spec.statedFor q) i, rd.post, false⟩)
        (fun i s ha hr => hpc i s ha.1 hr) (fun i ha => hts i ha.2)
        (fun i s ha hpost => hTimp i s ha.1 hpost) db ⟨hap, haq⟩

end Flowtract
