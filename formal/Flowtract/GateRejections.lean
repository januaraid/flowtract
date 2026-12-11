import Flowtract.Gate

/-!
# Flowtract.GateRejections — what the gates reject, as general theorems
(REQ-06, REQ-10, REQ-14, REQ-15, REQ-24, REQ-35, D07)

Consequences of `GateValid` / `ReleaseValid`, stated for **every** sound gate
(`GateSound` / `ReleaseSound`), not only for the reference gate. Together with the
rejection theorems in `Flowtract.Gate` they replace example-based regression tests.

Sections: examples; provenance of evidence; version and
requirement set; preservation; release.
-/

namespace Flowtract

/-! ## Examples (REQ-01)

Examples are checked, and the result is reported apart from the proof. -/

/-- **証明ゲートは例に依存しない。** 例を別のものに替えても、無くしても、同じ依頼は同じ
ように判定される。合わない例は報告される（`Review.statusOf`）が、何が証明されたかを
変えない。

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `x` — 依頼の例と置き換える、任意の例の一覧。例: 例を 1 件も含まない空の一覧 -/
theorem gate_ignores_examples (c : Checkers) (r : Request) (x : List Authoring.Example) :
    gate c { r with examples := x } = gate c r := rfl

/-- 検査器が受け入れない例が 1 つでもあれば、例の検査は不合格になる。

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `e` — 依頼に添えられた例の 1 つ。例: 正例として保存されたが、検査器が受理しない例 -/
theorem failed_example_reported (c : Checkers) (r : Request) (e : Authoring.Example)
    (he : e ∈ r.examples) (hn : ¬ ExampleOk c r.spec e) : examplesOk c r ≠ true :=
  fun h => hn (((examplesOk_iff c r).1 h).1 e he)

/-- Examples that are not the stored ones of the requirement revision make the check of
the examples fail: an example cannot be left out or exchanged unnoticed.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼 -/
theorem examples_not_stored_reported (c : Checkers) (r : Request)
    (hne : c.exampleStore r.spec.reqRevision r.spec.target ≠ some r.examples) :
    examplesOk c r ≠ true :=
  fun h => hne ((examplesOk_iff c r).1 h).2

/-- **検査に通った例は、主張どおりのものである。** 例の検査が通ったとき（検査器が健全
なら）、どの例も、要件のある命題についてのものであり、その命題の文と明示された前提に
対して、正例・反例・前提外という自分の種類どおりの意味を持つ。

変数:
* `σ` — 解釈（SQL と要件ライブラリが表す意味、および前提が実データで成り立つかという事実）。例: 要件の文の識別子を「売上金額は負にならない」という条件に対応づける解釈
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `e` — 依頼に添えられた例の 1 つ。例: 「売上金額は負にならない」の正例として保存された入出力データ
* `p` — その例が対象とする必須命題。例: 「売上金額は負にならない」という命題 -/
theorem checked_examples_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (r : Request) (h : examplesOk c r = true) (e : Authoring.Example) (he : e ∈ r.examples) :
    ∃ p ∈ r.spec.propositions, p.key = e.proposition ∧
      Authoring.ExampleDenote σ.E (r.spec.statedFor p) p.statement e.kind e.data :=
  exampleOk_sound σ c hc r.spec e (((examplesOk_iff c r).1 h).1 e he)

/-! ## Provenance of evidence (REQ-14, REQ-15) -/

/-- A request carrying current-version evidence produced with other tool versions is
rejected (not silently ignored).

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `e` — 依頼に添えられた現在の版の証拠の 1 件。例: 以前のツールの版で作られた証拠 -/
theorem stale_tools_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (e : ProofEvidence) (he : e ∈ r.evidence)
    (h : e.binding.toolVersions ≠ r.impl.toolVersions) : g r ≠ true := by
  intro hp
  have := (hg r hp).bindings.1 e he
  exact h (by rw [this]; rfl)

/-- A request carrying current-version evidence produced against another requirement
revision is rejected.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `e` — 依頼に添えられた現在の版の証拠の 1 件。例: 以前の要件の版 r2 に対して作られた証拠 -/
theorem stale_reqRevision_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (e : ProofEvidence) (he : e ∈ r.evidence)
    (h : e.binding.reqRevision ≠ r.spec.reqRevision) : g r ≠ true := by
  intro hp
  have := (hg r hp).bindings.1 e he
  exact h (by rw [this]; rfl)

/-- Preservation evidence is produced for the current run, like current-version evidence. -/
theorem stale_preservation_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (e : PreservationEvidence) (he : e ∈ r.preservation)
    (h : e.binding ≠ genBinding r.spec r.impl) : g r ≠ true :=
  fun hp => h ((hg r hp).bindings.2.1 e he)

/-- Baseline evidence produced when the baseline was verified — against the baseline
requirement revision, with whatever tools were current then — has an acceptable provenance. -/
theorem baseline_binding_of_baseline_revision (s : SpecIdentity) (b : EvidenceBinding)
    (h : s.baseReqRevision = some b.reqRevision) : baselineBindingOk s b = true := by
  simp [baselineBindingOk, h]

/-- Baseline evidence from an unrelated requirement revision is rejected. -/
theorem foreign_baseline_evidence_rejected (c : Checkers) (g : Request → Bool)
    (hg : GateSound c g) (r : Request) (e : ProofEvidence) (he : e ∈ r.baselineEvidence)
    (h1 : e.binding.reqRevision ≠ r.spec.reqRevision)
    (h2 : r.spec.baseReqRevision ≠ some e.binding.reqRevision) : g r ≠ true := by
  intro hp
  rcases (hg r hp).bindings.2.2 e he with h | h
  · exact h1 h
  · exact h2 h

/-- For every required proposition some evidence declares exactly the generated goal
**and** carries the provenance of this run: the prover chooses neither.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `p` — 依頼の必須命題の 1 つ。例: sales_daily の「売上金額は負にならない」という命題
* `e` — 依頼に添えられた、その命題を証明済みとする証拠。例: この依頼の要件の版とツールの版で作られた証明の証拠
* `used` — その証明が実際に使った前提の集合。例: 明示された前提 3 つのうちの 2 つ
* `x` — 証明が使った前提の 1 つ。例: 前提「注文IDは重複しない」 -/
theorem proved_evidence_bound (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : g r = true) (p : PropSpec) (hp : p ∈ r.spec.propositions) :
    ∃ e ∈ r.evidence, e.binding = genBinding r.spec r.impl ∧
      ∃ used, e.goal = genGoal r.spec r.impl.version p used ∧
        ∀ x ∈ used, x ∈ r.spec.statedFor p := by
  have hv := hg r h
  obtain ⟨⟨e, he, _, hpr⟩, _⟩ := hv.obligations p hp
  obtain ⟨used, hgoal, hsub⟩ := proved_goal_generated c hpr
  exact ⟨e, he, hv.bindings.1 e he, used, hgoal, hsub⟩

/-- Rewriting only the provenance of evidence cannot make the gate accept an unproved
obligation: whatever the bindings say, acceptance implies that some evidence item passes
the proof check for the generated goal. (Soundness never rests on the recorded binding;
`verdict_ignores_binding`.) -/
theorem rebinding_cannot_forge (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : g r = true) (p : PropSpec) (hp : p ∈ r.spec.propositions) :
    ∃ e ∈ r.evidence, ∀ b : EvidenceBinding,
      evidenceVerdict c r.spec r.impl.version p { e with binding := b } = .proved := by
  obtain ⟨⟨e, he, _, hpr⟩, _⟩ := (hg r h).obligations p hp
  exact ⟨e, he, fun b => (verdict_ignores_binding c _ _ p e b).trans hpr⟩

/-! ## Version and requirement set -/

/-- REQ-06: a compiled artifact whose graph cannot be read is rejected.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼 -/
theorem missing_graph_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hn : c.graph r.impl.compiledArtifact = none) : g r ≠ true := by
  intro hp
  obtain ⟨gr, _, hgr, _⟩ := (hg r hp).version
  simp only [ImplIdentity.version] at hgr
  rw [hn] at hgr
  cases hgr

/-- REQ-06 / REQ-35: a closure identity that the compiled graph does not yield for the
given order is rejected.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `gr` — 現在の版のコンパイル済み成果物から読んだ依存グラフ。例: stg_orders、int_sales、sales_daily とその依存関係 -/
theorem closure_mismatch_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request)
    (hmis : ∀ gr, c.graph r.impl.compiledArtifact = some gr →
      Dependency.closureIdentity gr r.closureOrder ≠ some r.impl.closure) : g r ≠ true := by
  intro hp
  obtain ⟨gr, _, hgr, _, _, hid, _⟩ := (hg r hp).version
  exact hmis gr hgr hid

/-- REQ-24: in full mode an active requirement of the repository that is left out of the
required set is rejected.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `head` — 現在の要件の版の要件一式（要件リポジトリから読んだもの）。例: 要件の版 r3 で有効な sales_daily の要件 5 件
* `e` — その要件一式に含まれるが、依頼の必須命題から外された要件の命題。例: 「返品は売上から除く」という命題 -/
theorem exclusion_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hm : r.spec.mode = .full) (head : Repository.ReqVersion)
    (hh : c.reqStore r.spec.reqRevision r.spec.target = some head) (e : PropSpec)
    (he : e ∈ head.entries) (hout : e ∉ r.spec.propositions) : g r ≠ true := by
  intro hp
  obtain ⟨head', hh', hin⟩ := gate_full_complete c g hg r hp hm
  rw [hh] at hh'
  cases hh'
  exact hout (hin e he)

/-- REQ-35: delta / equivalence verification without a stated preservation statement
is rejected.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼 -/
theorem missing_preservation_statement_rejected (c : Checkers) (g : Request → Bool)
    (hg : GateSound c g) (r : Request) (hm : r.spec.mode ≠ .full)
    (hs : r.spec.preservationStatement = none) : g r ≠ true := by
  intro hp
  obtain ⟨_, _, _, st, _, _, _, hst, _⟩ := (hg r hp).preservation hm
  rw [hs] at hst
  cases hst

/-- REQ-35 / RV-08: preservation evidence that is refuted, or whose assumptions are shown
contradictory, blocks the gate (for the identified baseline, scope and statement).

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `b` — 依頼が指定する基準の実装の版。例: 前回リリースした実装の版 v11
* `sc` — 依頼が指定する観測範囲の識別子。例: sales_daily の全列を観測するという範囲の識別子
* `st` — 依頼が指定する保存の文の識別子。例: 「観測範囲の内容が変わらない」という保存の文の識別子
* `pe` — 依頼に添えられた保存の証拠の 1 件。例: 新旧の版で結果が異なる入力を示す反例 -/
theorem invalid_preservation_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hm : r.spec.mode ≠ .full) (b : VersionIdentity) (sc st : Digest)
    (hb : r.impl.baseline = some b) (hs : r.spec.observationScope = some sc)
    (hst : r.spec.preservationStatement = some st) (pe : PreservationEvidence)
    (hpe : pe ∈ r.preservation)
    (hbad : presVerdict c r.spec r.impl.version b sc st pe = .invalidAssumptions ∨
      presVerdict c r.spec r.impl.version b sc st pe = .refuted) : g r ≠ true := by
  intro hp
  obtain ⟨_, b', sc', st', _, hb', hs', hst', _, _, _, _, _, hall⟩ := (hg r hp).preservation hm
  rw [hb] at hb'
  rw [hs] at hs'
  rw [hst] at hst'
  cases hb'
  cases hs'
  cases hst'
  have := hall pe hpe rfl
  rcases hbad with h | h
  · exact this.2 h
  · exact this.1 h

/-- REQ-15: if every evidence item for a required proposition declares a goal about another
implementation version, the gate rejects (stale evidence is never accepted).

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `p` — 依頼の必須命題の 1 つ。例: sales_daily の「売上金額は負にならない」という命題
* `e` — 依頼に添えられた現在の版の証拠の 1 件。例: 以前の実装の版 v11 についての目標を申告した証拠 -/
theorem stale_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g) (r : Request)
    (p : PropSpec) (hp : p ∈ r.spec.propositions)
    (hstale : ∀ e ∈ r.evidence, e.goal.impl ≠ r.impl.version) : g r ≠ true := by
  intro hg'
  obtain ⟨⟨e, he, _, hpr⟩, _⟩ := (hg r hg').obligations p hp
  obtain ⟨used, hgoal, _⟩ := proved_goal_generated c hpr
  exact hstale e he (by rw [hgoal]; rfl)

/-- N-20: in delta / equivalence mode a request without a stated assumption certified
to imply conformance to the current catalog is rejected.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `a` — 保存の前提の 1 つ（名前と識別子）。例: 前提「注文IDは重複しない」 -/
theorem missing_conformance_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hm : r.spec.mode ≠ .full)
    (hno : ∀ a ∈ r.spec.preservationAssumptions,
      c.conformance a r.impl.compiledArtifact = false) : g r ≠ true := by
  intro hp
  obtain ⟨_, _, ⟨a, ha, hca⟩, _⟩ := (hg r hp).conformance hm
  rw [hno a ha] at hca
  cases hca

/-! ## Release -/

/-- 保存証明の前提のうち、該当する検査の記録（同じ前提、同じ snapshot、文脈に依存する
なら同じ文脈）が 1 つも無いものがあれば、リリース判定を通さない。

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のリリース判定（リリース判定の依頼を通すかどうかを決める関数）。例: 製品が実装する `releaseGate c`
* `rr` — リリース判定の依頼（検証の依頼に、データの snapshot、実行文脈、前提の検査記録を添えたもの）。例: sales_daily の検証の依頼に、12 月 1 日時点のソーステーブルの snapshot と検査記録 3 件を添えたもの
* `a` — 保存の前提の 1 つ（名前と識別子）。例: 前提「注文IDは重複しない」
* `k` — 依頼に添えられた検査記録の 1 つ。例: 別の前提について行った検査の記録 -/
theorem preservation_assumption_unchecked_rejected (c : Checkers) (g : ReleaseRequest → Bool)
    (hg : ReleaseSound c g) (rr : ReleaseRequest) (a : String × Digest)
    (ha : a ∈ rr.proof.spec.preservationAssumptions)
    (hnone : ∀ k ∈ rr.checks, checkRel c rr a k = false) : g rr ≠ true := by
  intro h
  have hall : a ∈ rr.proof.spec.allAssumptions := by
    simp only [SpecIdentity.allAssumptions, List.mem_append]
    exact Or.inr ha
  obtain ⟨⟨k, hk, hrel, _⟩, _⟩ := (hg rr h).confirmed a hall
  rw [hnone k hk] at hrel
  cases hrel

end Flowtract
