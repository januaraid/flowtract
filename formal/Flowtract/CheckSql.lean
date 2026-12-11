import Flowtract.Assumption
import Flowtract.Gate

/-!
# Flowtract.CheckSql — generated check queries justify the gate's data checks (F1 / G-4)
(REQ-10, D03)

`Flowtract.Assumption` proves that the generated check query of an assumption is sound and
complete against the source semantics (`check_sound`, `check_complete`,
`check_result_empty`), for every registry that includes the core entries. The release gate,
however, only knew the data-check result through the external obligations
`CheckersSound.dataPass` / `dataFail`. This module connects the two: for assumptions whose
check is the **generated query**, those two obligations are *derived* from

* `Model.Conformant` — engine conformance on the snapshot (BigQuery ⊆ source semantics for
  the database the snapshot denotes; this includes `SnapshotBinding`: `dbOf` is the data the
  verified run reads), and
* `Faithful` — the data-check program reports `pass` only for an empty successful result
  of the generated query on that snapshot, and `fail` only for a non-empty successful
  result (a failed or missing run is neither).

What remains external is therefore engine conformance and the faithfulness of the check
runner, no longer the meaning of the check itself. Nothing in `Flowtract.Gate` is changed.

Covered assumption forms: those of `Flowtract.Assumption` (`notNull`). They do not depend
on the execution context.
-/

namespace Flowtract.CheckSql

open Flowtract Flowtract.Sql Flowtract.Assumption

/-- Real-world side of the generated data checks.

意味: 生成された検査クエリによるデータ検査の、現実の側をまとめたもの。SQL の意味を定める環境、
スナップショットが表すデータベース、仕様に書かれた前提がどの形の前提を表すかの読み取り、
実際のエンジンがクエリに対して出した結果。

例: BigQuery の標準の関数を登録した環境と、スナップショット `2026-12-01T00:00:00Z` 時点の
テーブル群、BigQuery が実際に返した結果の組。 -/
structure Model where
  env : Env
  /-- The database a snapshot denotes: the data the verified run reads (`SnapshotBinding`).

  意味: スナップショットが表すデータベース。検証された実行が読むデータそのもの。 -/
  dbOf : Snapshot → Database
  /-- Which generated assumption a stated assumption reference denotes. -/
  decode : (String × Digest) → Option Assumption
  /-- Outcomes the real engine produced for a query on a snapshot. -/
  engine : Snapshot → Query → Outcome Table → Prop

/-- Truth of a stated assumption on a snapshot (independent of the context).

意味: 仕様に書かれた前提が、あるスナップショットのデータの上で成り立っていること。その前提が
表す前提の形が読み取れて、スナップショットが表すデータベースで成り立つこと。実行コンテキスト
にはよらない。

例: スナップショット `2026-12-01T00:00:00Z` の `orders` で `customer_id` に NULL の行がなく、
前提「`orders` の `customer_id` 列は NULL でない」が成り立つ。 -/
def Model.holdsOn (m : Model) (s : Snapshot) (a : String × Digest) (_ctx : Digest) : Prop :=
  ∃ A, m.decode a = some A ∧ A.Holds (m.dbOf s)

/-- External obligation: engine conformance on the data of the snapshot. -/
def Model.Conformant (m : Model) : Prop :=
  ∀ s q o, m.engine s q o → srcSem m.env q (m.dbOf s) o

/-- External obligation: the data-check program runs the generated query and reports
`pass` exactly for an empty successful result, `fail` only for a non-empty one. -/
structure Faithful (m : Model)
    (dataCheck : Snapshot → (String × Digest) → Digest → Digest → Option Bool) : Prop where
  pass : ∀ s a ctx d, dataCheck s a ctx d = some true →
    ∃ A, m.decode a = some A ∧ m.engine s A.checkQuery (.success [])
  fail : ∀ s a ctx d, dataCheck s a ctx d = some false →
    ∃ A t, m.decode a = some A ∧ t ≠ [] ∧ m.engine s A.checkQuery (.success t)

/-- G-4: `dataPass` derived from `check_sound`. -/
theorem dataPass (m : Model) (hreg : m.env.reg.IncludesCore) (hconf : m.Conformant)
    (dataCheck : Snapshot → (String × Digest) → Digest → Digest → Option Bool)
    (hf : Faithful m dataCheck) (s : Snapshot) (a : String × Digest) (ctx d : Digest)
    (h : dataCheck s a ctx d = some true) : m.holdsOn s a ctx := by
  obtain ⟨A, hA, hrun⟩ := hf.pass s a ctx d h
  exact ⟨A, hA, check_sound hreg A (m.dbOf s) (hconf s _ _ hrun)⟩

/-- G-4: `dataFail` derived from the completeness side (a holding assumption permits only
the empty result). -/
theorem dataFail (m : Model) (hreg : m.env.reg.IncludesCore) (hconf : m.Conformant)
    (dataCheck : Snapshot → (String × Digest) → Digest → Digest → Option Bool)
    (hf : Faithful m dataCheck) (s : Snapshot) (a : String × Digest) (ctx d : Digest)
    (h : dataCheck s a ctx d = some false) : ¬ m.holdsOn s a ctx := by
  rintro ⟨A', hA', hholds⟩
  obtain ⟨A, t, hA, hne, hrun⟩ := hf.fail s a ctx d h
  have hEq : A' = A := Option.some.inj (hA'.symm.trans hA)
  rw [hEq] at hholds
  exact hne (check_result_empty hreg A (m.dbOf s) hholds t (hconf s _ _ hrun))

/-- The two data-check fields of `CheckersSound`, for an interpretation whose assumption
truth is the model's. -/
theorem checkers_data_sound (σ : Interp) (c : Checkers) (m : Model) (hσ : σ.holdsOn = m.holdsOn)
    (hreg : m.env.reg.IncludesCore) (hconf : m.Conformant) (hf : Faithful m c.dataCheck) :
    (∀ s a ctx d, c.dataCheck s a ctx d = some true → σ.holdsOn s a ctx) ∧
    (∀ s a ctx d, c.dataCheck s a ctx d = some false → ¬ σ.holdsOn s a ctx) := by
  rw [hσ]
  exact ⟨dataPass m hreg hconf c.dataCheck hf, dataFail m hreg hconf c.dataCheck hf⟩

/-- The stated library gives the decoded assumptions their generated meaning.

意味: 要件のライブラリでの前提の意味が、検査クエリを生成する前提の形と食い違わないこと。
読み取れる前提はどれもライブラリに定義があり、前提の形がデータベースで成り立てば、
ライブラリでの意味でも成り立つこと。

例: 前提「`orders` の `customer_id` 列は NULL でない」のライブラリでの定義が、生成される
「NULL でない」の検査と同じ内容を述べている。 -/
def LibAgrees (E : Elab) (m : Model) : Prop :=
  ∀ a A, m.decode a = some A → ∃ d, E.lib.assume a = some d ∧ ∀ db, A.Holds db → d.pred db

/-- Confirmed assumptions make the snapshot's database admissible. -/
theorem asDenote_of_holds (E : Elab) (m : Model) (hlib : LibAgrees E m) (as : AssumptionSet)
    (s : Snapshot) (h : ∀ a ∈ as, ∃ ctx, m.holdsOn s a ctx) : asDenote E as (m.dbOf s) := by
  intro a ha
  obtain ⟨_, A, hA, hH⟩ := h a ha
  obtain ⟨d, hd, hp⟩ := hlib a A hA
  exact ⟨d, hd, hp _ hH⟩

/-- **証明と前提の検査をつないだ、連鎖の終点。** リリース判定を通過し、検査器が健全で、
データ検査が生成された検査クエリの実行であるとき: 必須の事後条件はどれも、snapshot の
データベースに対してパイプラインの意味論が許す**すべての**成功出力で成り立つ。これを
実際の実行についての主張にするには、エンジンが意味論に適合すること
（`TrustBoundary.EngineConformance`）が要る。

変数:
* `σ` — 識別値や証明目標が何を意味するかの解釈（要件のライブラリ、前提の真偽など）。例: 要件のライブラリに基づく標準の解釈
* `c` — 判定に使う検査の一式（健全であるもの）。例: 製品が実装する検査の一式
* `g` — リリースゲート（リリースの依頼を通すかどうかを決める関数で、健全であるもの）。例: 製品が実装する releaseGate
* `rr` — ゲートを通過したリリースの依頼。例: 対象テーブル `sales_daily`、実装の版 v12 の検証の依頼に、スナップショットと検査の記録を添えたもの
* `m` — データ検査の現実の側（スナップショットが表すデータベースなど）。例: スナップショット時点の BigQuery のテーブル群と、検査クエリの実行結果
* `p` — 依頼の要件に含まれる、事後条件の命題。例: 要件 `REQ-SALES-01` の事後条件「売上合計が入力と一致する」
* `rd` — その命題の内容として要件のライブラリに登録されている定義。例: 「出力の売上合計が入力の注文金額の合計と一致する」という条件
* `sem` — 依頼の実装の版について、対象テーブルを作るパイプラインの意味。例: 実装の版 v12 の `sales_daily` が、入力に対してどんな結果を出しうるかの関係
* `t` — スナップショットのデータベースに対してパイプラインの意味が許す、任意の成功した出力テーブル。例: 日別の売上合計の行からなるテーブル -/
theorem release_post_on_snapshot (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (g : ReleaseRequest → Bool) (hg : ReleaseSound c g) (rr : ReleaseRequest) (h : g rr = true)
    (m : Model) (hσ : σ.holdsOn = m.holdsOn) (hlib : LibAgrees σ.E m)
    (p : PropSpec) (hp : p ∈ rr.proof.spec.propositions) (hk : p.kind = .post) :
    ∃ rd sem, σ.E.lib.req p.statement = some rd ∧
      versionSem σ.E rr.proof.impl.version rr.proof.spec.target = some sem ∧
      ∀ t, sem (m.dbOf rr.snapshot) (.success t) → rd.post (m.dbOf rr.snapshot) t := by
  obtain ⟨hden, hhold⟩ := releaseGate_semantic_sound σ c hc g hg rr h
  have hden := hden p hp
  simp only [Goal.denote, genGoal, hk, ObligationKind.goalKind] at hden
  obtain ⟨rd, sem, hrd, _, hsem, hpc⟩ := hden
  refine ⟨rd, sem, hrd, hsem, fun t ht => hpc _ t ?_ ht⟩
  apply asDenote_of_holds σ.E m hlib
  intro a ha
  have hall : a ∈ rr.proof.spec.allAssumptions := by
    simp only [SpecIdentity.statedFor, List.mem_append] at ha
    simp only [SpecIdentity.allAssumptions, List.mem_append, List.mem_flatMap]
    rcases ha with ha | ha
    · exact Or.inl (Or.inl ha)
    · exact Or.inl (Or.inr ⟨p, hp, ha⟩)
  obtain ⟨ctx, hctx, _⟩ := hhold a hall
  exact ⟨ctx, hσ ▸ hctx⟩

end Flowtract.CheckSql
