import Flowtract.Verification

/-!
# Flowtract.Rejections — what a requirement verification rejects, as general theorems

Consequences of `VerifyValid`, stated for **every** sound verification (`VerifySound`),
not only for the reference definition. Together with the rejection theorems in
`Flowtract.Verification` they replace example-based regression tests.

Sections: provenance of evidence; implementation version; the specification given as input.
-/

namespace Flowtract

/-! ## Provenance of evidence -/

/-- 題名: 健全な検証の判定では、別のツールの版で作った証拠を一件でも含む依頼は成立しない

A request carrying evidence produced with other tool versions is rejected (not
silently ignored).

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `e` — 依頼に添えられた証拠の 1 件。例: 以前のツールの版で作られた証拠 -/
theorem stale_tools_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (e : ProofEvidence) (he : e ∈ r.evidence)
    (h : e.binding.toolVersions ≠ r.impl.toolVersions) : g r ≠ true := by
  intro hp
  have := (hg r hp).bindings e he
  exact h (by rw [this]; rfl)

/-- 題名: 健全な検証の判定では、別の仕様の本文に対して作った証拠を一件でも含む依頼は成立しない

A request carrying evidence produced against another specification text is rejected:
evidence for another specification is never accepted unchecked.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `e` — 依頼に添えられた証拠の 1 件。例: 書き換える前の仕様の本文に対して作られた証拠 -/
theorem stale_spec_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (e : ProofEvidence) (he : e ∈ r.evidence)
    (h : e.binding.specDigest ≠ r.spec.specDigest) : g r ≠ true := by
  intro hp
  have := (hg r hp).bindings e he
  exact h (by rw [this]; rfl)

/-- 題名: 健全な検証の判定で成立した依頼では、どの命題にも、今回の来歴を持ち今回生成した証明目標を申告し、明示された前提だけを使う証拠がある

For every required proposition some evidence declares exactly the generated goal
**and** carries the provenance of this run: the prover chooses neither.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 依頼の仕様の命題の 1 つ。例: sales_daily の「売上金額は負にならない」という命題
* `e` — 依頼に添えられた、その命題を証明済みとする証拠。例: この依頼の仕様の本文とツールの版に対して作られた証明の証拠
* `used` — その証明が実際に使った前提の集合。例: 明示された前提 3 つのうちの 2 つ
* `x` — 証明が使った前提の 1 つ。例: 前提「注文IDは重複しない」 -/
theorem proved_evidence_bound (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (h : g r = true) (p : PropSpec) (hp : p ∈ r.spec.propositions) :
    ∃ e ∈ r.evidence, e.binding = genBinding r.spec r.impl ∧
      ∃ used, e.goal = genGoal r.spec r.impl.version p used ∧
        ∀ x ∈ used, x ∈ r.spec.statedFor p := by
  have hv := hg r h
  obtain ⟨⟨e, he, _, hpr⟩, _⟩ := hv.obligations p hp
  obtain ⟨used, hgoal, hsub⟩ := proved_goal_generated c hpr
  exact ⟨e, he, hv.bindings e he, used, hgoal, hsub⟩

/-- 題名: 健全な検証の判定で成立した依頼では、どの命題にも、来歴の記録をどう書き換えても判定が証明済みのままの証拠がある

Rewriting only the provenance of evidence cannot make a verification accept an unproved
obligation: whatever the bindings say, acceptance implies that some evidence item passes
the proof check for the generated goal. (Soundness never rests on the recorded binding;
`verdict_ignores_binding`.) -/
theorem rebinding_cannot_forge (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (h : g r = true) (p : PropSpec) (hp : p ∈ r.spec.propositions) :
    ∃ e ∈ r.evidence, ∀ b : EvidenceBinding,
      evidenceVerdict c r.spec r.impl.version p { e with binding := b } = .proved := by
  obtain ⟨⟨e, he, _, hpr⟩, _⟩ := (hg r h).obligations p hp
  exact ⟨e, he, fun b => (verdict_ignores_binding c _ _ p e b).trans hpr⟩

/-! ## Implementation version -/

/-- 題名: 健全な検証の判定では、依存グラフを読めないコンパイル済み成果物を指す依頼は成立しない

A compiled artifact whose graph cannot be read is rejected.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem missing_graph_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (hn : c.graph r.impl.compiledArtifact = none) : g r ≠ true := by
  intro hp
  obtain ⟨gr, _, hgr, _⟩ := (hg r hp).version
  simp only [ImplIdentity.version] at hgr
  rw [hn] at hgr
  cases hgr

/-- 題名: 健全な検証の判定では、依存グラフと依頼の順序から得られる依存閉包の識別が依頼の閉包と違えば成立しない

A closure identity that the compiled graph does not yield for the
given order is rejected.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `gr` — 現在の版のコンパイル済み成果物から読んだ依存グラフ。例: stg_orders、int_sales、sales_daily とその依存関係 -/
theorem closure_mismatch_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request)
    (hmis : ∀ gr, c.graph r.impl.compiledArtifact = some gr →
      Dependency.closureIdentity gr r.closureOrder ≠ some r.impl.closure) : g r ≠ true := by
  intro hp
  obtain ⟨gr, _, hgr, _, _, hid, _⟩ := (hg r hp).version
  exact hmis gr hgr hid

/-- 題名: 健全な検証の判定では、ある命題の証拠がどれも別の実装の版についての目標を申告していれば、依頼は成立しない

If every evidence item for one proposition declares a goal about another implementation
version, the verification rejects — whatever the evidence for the other propositions is: evidence for another implementation is never accepted,
and a result of an earlier run is never carried over.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 依頼の仕様の命題の 1 つ。例: sales_daily の「売上金額は負にならない」という命題
* `e` — その命題について依頼に添えられた証拠の 1 件。例: 以前の実装の版 v11 についての目標を申告した証拠 -/
theorem stale_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g) (r : Request)
    (p : PropSpec) (hp : p ∈ r.spec.propositions)
    (hstale : ∀ e ∈ r.evidence, e.key = p.key → e.goal.impl ≠ r.impl.version) : g r ≠ true := by
  intro hg'
  obtain ⟨⟨e, he, hk, hpr⟩, _⟩ := (hg r hg').obligations p hp
  obtain ⟨used, hgoal, _⟩ := proved_goal_generated c hpr
  exact hstale e he (by simpa using hk) (by rw [hgoal]; rfl)

/-! ## The specification given as input -/

/-- 題名: 健全な検証の判定では、依頼の仕様が入力の仕様の本文から読み取った仕様と違えば成立しない

**A request whose specification is not what was read from the specification given as
input is rejected.** Whatever the request says the specification is — a proposition
omitted, a proposition added, an assumption added, removed or changed, another list of
conditions without a formal proposition — it is compared with what the trusted reader
reads from the specification text, and any difference rejects.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `s` — 入力として与えられた仕様の本文から読取り器が読んだ仕様。例: 命題 3 件と共通の前提 1 件を持つ sales_daily の仕様 -/
theorem spec_difference_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (s : SpecIdentity) (hs : c.spec r.spec.specDigest r.target = some s)
    (hne : r.spec ≠ s) : g r ≠ true := by
  intro hp
  have := (hg r hp).specification
  rw [hs] at this
  exact hne (Option.some.inj this).symm

/-- 題名: 健全な検証の判定では、対象について仕様の本文を読み取れない依頼は成立しない

A specification text that cannot be read for the target: rejected.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem unread_spec_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (hn : c.spec r.spec.specDigest r.target = none) : g r ≠ true := by
  intro hp
  have := (hg r hp).specification
  rw [hn] at this
  cases this

/-- 題名: （判定が健全なら）成立した検証の仕様は入力から読んだ仕様そのもので、その命題のどれにも、食い違いの無い受理された証明がある

**An established verification covers every proposition of the specification given as
input.** The specification of the request is the one that was read, and every proposition
of the read specification has, under the assumptions the read specification states for it,
an accepted proof without conflicting evidence. A request can therefore not be established
by leaving a proposition out or by stating other assumptions.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `s` — 入力として与えられた仕様の本文から読取り器が読んだ仕様。例: 命題 3 件と共通の前提 1 件を持つ sales_daily の仕様
* `p` — 読み取った仕様の命題の 1 つ。例: sales_daily の「売上金額は負にならない」という命題 -/
theorem verify_covers_read_spec (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (h : g r = true) (s : SpecIdentity)
    (hs : c.spec r.spec.specDigest r.target = some s) :
    r.spec = s ∧ ∀ p ∈ s.propositions,
      ProvedNoConflict r.evidence (fun e => e.key == p.key)
        (evidenceVerdict c s r.impl.version p) := by
  have hv := hg r h
  have heq : r.spec = s := by
    have := hv.specification
    rw [hs] at this
    exact (Option.some.inj this).symm
  subst heq
  exact ⟨rfl, hv.obligations⟩

/-- 題名: （判定が健全なら）入力の仕様の命題を 1 つでも欠いた依頼の検証は成立しない

A request that omits a proposition of the specification given as input is rejected.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `s` — 入力として与えられた仕様の本文から読取り器が読んだ仕様。例: 命題 3 件と共通の前提 1 件を持つ sales_daily の仕様
* `p` — 読み取った仕様の命題の 1 つ。例: 依頼から省かれた「売上金額は負にならない」という命題 -/
theorem omitted_proposition_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (s : SpecIdentity) (hs : c.spec r.spec.specDigest r.target = some s)
    (p : PropSpec) (hp : p ∈ s.propositions) (hno : p ∉ r.spec.propositions) : g r ≠ true :=
  spec_difference_rejected c g hg r s hs (fun h => hno (h ▸ hp))

/-- 題名: （判定が健全なら）入力の仕様と違う共通の前提を述べる依頼の検証は成立しない

A request that states other common assumptions than the specification given as input
is rejected.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `s` — 入力として与えられた仕様の本文から読取り器が読んだ仕様。例: 命題 3 件と共通の前提 1 件を持つ sales_daily の仕様 -/
theorem changed_assumptions_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (s : SpecIdentity) (hs : c.spec r.spec.specDigest r.target = some s)
    (hne : r.spec.commonAssumptions ≠ s.commonAssumptions) : g r ≠ true :=
  spec_difference_rejected c g hg r s hs (fun h => hne (h ▸ rfl))

end Flowtract
