import Flowtract.Verification

/-!
# Flowtract.Equivalence — equivalence verification of two implementation versions

An auxiliary verification, separate from requirement verification: for refactoring,
performance work, strict preservation, or a pipeline without a specification. It takes
**two versions given explicitly** — the old and the new official compiled artifacts —
and establishes that, on every input satisfying the stated assumptions, both produce the
same observed result within the **stated observation scope**.

It needs no requirement propositions and it never means that a business requirement
holds: a defect of the old version is preserved (`equivalence_is_not_correctness` in
`Flowtract.Preservation`).

## `EquivValid`
The specification is well formed and is about the target, and it is what the trusted
reader reads from the specification text its digest names; every stated assumption is
defined; every evidence item carries the provenance of this run; **both** versions are
checked closures with a supported execution configuration, and both closures resolve,
lower and are well typed; the preservation statement is defined for this target and this
observation scope; **the observation scope is not empty** (an equivalence that compares
nothing is never established) and **every observed column exists in the target table of
both versions** (`ScopeInRange`: a scope of columns that do not exist compares nothing
either); both pipelines lie in the exact fragment; the generated
preservation goal is PROVED without conflicting evidence; stated assumptions are
certified to imply conformance of the input to the catalogs of both versions.

The reference definition `equivalent` is sound and complete for `EquivValid`
(`equivalent_iff`). The rejection theorems hold for every sound implementation
(`EquivSound`).
-/

namespace Flowtract

open Flowtract.Sql Flowtract.Pipeline

/-- 意味: 保存の証拠 1 件 pe に対する判定。等価性検証の仕様 s、新しい版 v、旧い版 old から生成した保存の証明目標に対して検査器を実行し直し、その結果を分類する。証拠に記録された来歴は読まない。

例: 旧い版と新しい版で観測範囲の内容が変わらないことの証明が検査を通れば「証明済み」。 -/
def presVerdict (c : Checkers) (s : EquivSpec) (v old : VersionIdentity)
    (pe : PreservationEvidence) : Verdict :=
  classify (observeWith c s.assumptions (genPresGoal s v old) pe.goal pe.artifact pe.statedSat
    pe.usedSat)

/-- The verdict of preservation evidence does not depend on the recorded provenance.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `s` — 等価性検証の仕様。例: sales_daily の全列を観測範囲とする仕様
* `v` — 新しい版。例: 実装の版 v12
* `old` — 旧い版。例: 実装の版 v11
* `pe` — 保存の証拠 1 件。例: 新旧の版で結果が変わらないことの証明
* `bd` — 書き換えた来歴の記録。例: 別のツールの版を書いた記録 -/
theorem presVerdict_ignores_binding (c : Checkers) (s : EquivSpec) (v old : VersionIdentity)
    (pe : PreservationEvidence) (bd : EvidenceBinding) :
    presVerdict c s v old { pe with binding := bd } = presVerdict c s v old pe := rfl

/-- **保存が「証明済み」なら、生成された保存の証明目標は成り立つ。** 検査器が健全なとき:
仕様に明示された前提のもとで、生成された保存の証明目標は真であり、その前提は同時に
成り立ちうる。

変数:
* `E` — 信頼される翻訳（コンパイル済み SQL と要件ライブラリが表す意味）。例: 保存の文の識別子を「全列の内容が変わらない」という定義に対応づける翻訳
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `s` — 等価性検証の仕様。例: sales_daily の全列を観測範囲とする仕様
* `v` — 新しい版。例: 実装の版 v12
* `old` — 旧い版。例: 実装の版 v11
* `pe` — 保存の証拠 1 件。例: カーネルの検査を通る証明を添えた証拠 -/
theorem pres_proved_semantics (E : Elab) (c : Checkers) (hc : CheckersSound E c)
    {s : EquivSpec} {v old : VersionIdentity} {pe : PreservationEvidence}
    (h : presVerdict c s v old pe = .proved) :
    (genPresGoal s v old s.assumptions).denote E ∧ satDenote E s.assumptions := by
  obtain ⟨prf, used, _, _, hk, hau, hw, d, _, hsat⟩ := observeWith_proved h
  exact ⟨denote_weaken E _ _ (withinStated_sub hw) (hc.kernel _ _ hk hau),
    hc.satWitness _ _ hsat⟩

/-! ## Request -/

/-- 意味: 等価性検証の依頼。対象テーブル、等価性検証の仕様、明示的に与えた旧い版と新しい版、ツールの版、両方の版の依存閉包の順序、保存の証拠をまとめたもの。どの 2 つの版を比べるかは依頼が直接指定し、登録簿から引くことはない。

例: 対象テーブル `sales_daily` について、旧い版 v11 と新しい版 v12 を指定し、全列を観測範囲として、保存の証明を添えた依頼。 -/
structure EquivRequest where
  /-- 意味: 比較の対象とする最終テーブル（またはビュー）の名前。例: `sales_daily` -/
  target : String
  /-- 意味: 等価性検証の仕様（対象テーブル、明示された前提、観測範囲、保存の命題）。 -/
  spec : EquivSpec
  /-- 意味: 旧い版。公式CLIがコンパイルした成果物で特定される。例: リファクタリング前の実装の版 v11。 -/
  old : VersionIdentity
  /-- 意味: 新しい版。公式CLIがコンパイルした成果物で特定される。例: リファクタリング後の実装の版 v12。 -/
  new : VersionIdentity
  /-- 意味: 検証に使ったツールの名前と版の一覧。例: （`lean`、`4.20.0`）。 -/
  toolVersions : List (String × String)
  /-- 意味: 旧い版の依存閉包のノード名を、依存の順に並べた一覧。 -/
  oldClosureOrder : List String
  /-- 意味: 新しい版の依存閉包のノード名を、依存の順に並べた一覧。 -/
  newClosureOrder : List String
  /-- 意味: 保存の証拠（旧い版と新しい版で観測範囲の内容が変わらないことの証明など）の一覧。 -/
  evidence : List PreservationEvidence
  deriving DecidableEq, Repr

/-! ## Conditions -/

/-- 意味: 保存の命題が要件ライブラリに定義され、依頼の対象テーブルと観測範囲についてのものであるかを計算する。

例: 保存の命題が別のテーブルについて定義されていれば false。 -/
def presDefOk (c : Checkers) (s : EquivSpec) : Bool :=
  match c.lib.pres s.statement with
  | some pd => pd.target == s.target && pd.scope == s.observationScope
  | none => false

/-- 意味: 保存の命題が要件ライブラリに定義され、依頼の対象テーブルと観測範囲についてのものである、という条件。

例: 保存の命題 "ps" が、対象 `sales_daily`、観測範囲 "scope" について定義されている。 -/
def PresDefValid (c : Checkers) (s : EquivSpec) : Prop :=
  ∃ pd, c.lib.pres s.statement = some pd ∧ pd.target = s.target ∧ pd.scope = s.observationScope

/-- 変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `s` — 等価性検証の仕様。例: sales_daily の全列を観測範囲とする仕様 -/
theorem presDefOk_iff (c : Checkers) (s : EquivSpec) : presDefOk c s = true ↔ PresDefValid c s := by
  unfold presDefOk PresDefValid
  cases c.lib.pres s.statement <;> simp

/-- 意味: 保存の命題の定義が、観測する列を 1 つ以上持つかを計算する。定義が無ければ false。

例: 観測する列が 0 個の定義は false。 -/
def scopeOk (c : Checkers) (s : EquivSpec) : Bool :=
  match c.lib.pres s.statement with
  | some pd => !pd.columns.isEmpty
  | none => false

/-- An equivalence that observes nothing compares nothing.

意味: 観測範囲が空でない、という条件。保存の命題の定義が在り、観測する列を 1 つ以上持つこと。何も観測しない比較は、何も比べていない。

例: 0 番目の列を観測する定義は条件を満たす。観測する列の無い定義は満たさない。 -/
def ScopeNonempty (c : Checkers) (s : EquivSpec) : Prop :=
  ∃ pd, c.lib.pres s.statement = some pd ∧ pd.columns ≠ []

/-- 変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `s` — 等価性検証の仕様。例: sales_daily の全列を観測範囲とする仕様 -/
theorem scopeOk_iff (c : Checkers) (s : EquivSpec) : scopeOk c s = true ↔ ScopeNonempty c s := by
  unfold scopeOk ScopeNonempty
  cases c.lib.pres s.statement <;> simp

/-- Every observed column exists in the target table of both versions.

意味: 観測する列がどれも、新しい版と旧い版の両方の対象テーブルに実在するかを計算する。保存の命題の定義が在り、両方の版の対象テーブルの列の型の並びが求まり、観測する列の番号がどれも両方の列数より小さいこと。存在しない列を観測する比較は、どの行でも「値なし」どうしを比べるだけで、内容を何も比べていない。

例: 対象テーブルが 1 列なのに 99 番目の列を観測する定義なら false。 -/
def scopeRangeOk (c : Checkers) (q : EquivRequest) : Bool :=
  match c.lib.pres q.spec.statement, targetSchema c q.new q.spec.target,
    targetSchema c q.old q.spec.target with
  | some pd, some sn, some so => pd.columns.all fun i => i < sn.length && i < so.length
  | _, _, _ => false

/-- An observation scope that names a column the target does not have observes nothing of
the content there.

意味: 観測する列がどれも、新しい版と旧い版の両方の対象テーブルに実在する、という条件。保存の命題の定義が在り、両方の版の対象テーブルの列の型の並びが求まり、観測する列の番号がどれも両方の列数より小さいこと。`scopeRangeOk` が計算する内容と同じ。

例: 対象テーブルが 2 列で、0 番目と 1 番目の列を観測する定義は条件を満たす。99 番目の列を観測する定義は満たさない。 -/
def ScopeInRange (c : Checkers) (q : EquivRequest) : Prop :=
  ∃ pd sn so, c.lib.pres q.spec.statement = some pd ∧
    targetSchema c q.new q.spec.target = some sn ∧
    targetSchema c q.old q.spec.target = some so ∧
    ∀ i ∈ pd.columns, i < sn.length ∧ i < so.length

/-- 変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `q` — 等価性検証の依頼。例: sales_daily について旧い版 v11 と新しい版 v12 を比べる依頼 -/
theorem scopeRangeOk_iff (c : Checkers) (q : EquivRequest) :
    scopeRangeOk c q = true ↔ ScopeInRange c q := by
  unfold scopeRangeOk ScopeInRange
  cases c.lib.pres q.spec.statement <;> cases targetSchema c q.new q.spec.target <;>
    cases targetSchema c q.old q.spec.target <;> simp [List.all_eq_true]

/-- Both pipelines resolve and lie in the exact fragment w.r.t. their catalogs.

意味: 新しい版と旧い版の依存閉包がどちらも解決でき、それぞれのカタログに対して厳密に扱える範囲にあるかを計算する。

例: 新しい版に、失敗しうる加算を含むノードがあれば false。 -/
def exactOk (c : Checkers) (v old : VersionIdentity) : Bool :=
  match pipelineNodes c.resolve v.closure, pipelineNodes c.resolve old.closure with
  | some ns, some os =>
    exactDag c.registry (c.catalog v.compiledArtifact) ns &&
      exactDag c.registry (c.catalog old.compiledArtifact) os
  | _, _ => false

/-- 意味: 新しい版と旧い版の依存閉包がどちらも解決でき、それぞれのカタログに対して厳密に扱える範囲にある、という条件。この範囲では、モデル上の保存が実際の実行に移せる。

例: 両方の版が、列をそのまま写すクエリだけからなる。 -/
def ExactValid (c : Checkers) (v old : VersionIdentity) : Prop :=
  ∃ ns os, pipelineNodes c.resolve v.closure = some ns ∧
    pipelineNodes c.resolve old.closure = some os ∧
    exactDag c.registry (c.catalog v.compiledArtifact) ns = true ∧
    exactDag c.registry (c.catalog old.compiledArtifact) os = true

/-- 変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `v` — 新しい版。例: 実装の版 v12
* `old` — 旧い版。例: 実装の版 v11 -/
theorem exactOk_iff (c : Checkers) (v old : VersionIdentity) :
    exactOk c v old = true ↔ ExactValid c v old := by
  unfold exactOk ExactValid
  cases pipelineNodes c.resolve v.closure <;> cases pipelineNodes c.resolve old.closure <;> simp

/-- 意味: 明示された前提の中に、「入力データが新しい版のカタログに適合する」ことを導くと確認された前提と、旧い版のカタログについて同様に確認された前提があるかを計算する。

例: 適合を導くと確認された前提が 1 つも無ければ false。 -/
def conformanceOk (c : Checkers) (q : EquivRequest) : Bool :=
  q.spec.assumptions.any (fun a => c.conformance a q.new.compiledArtifact) &&
    q.spec.assumptions.any (fun a => c.conformance a q.old.compiledArtifact)

/-- The stated assumptions contain assumptions certified to imply conformance of the
input to the catalogs of both versions. Being stated assumptions, they are reported as
assumptions to be confirmed outside.

意味: 明示された前提の中に、入力データが新しい版のカタログに適合することを導くと確認された前提と、旧い版のカタログについて同様に確認された前提がある、という条件。

例: 前提「入力はカタログの型に合う」が、両方の版のカタログについて確認されている。 -/
def ConformanceValid (c : Checkers) (q : EquivRequest) : Prop :=
  (∃ a ∈ q.spec.assumptions, c.conformance a q.new.compiledArtifact = true) ∧
  (∃ a ∈ q.spec.assumptions, c.conformance a q.old.compiledArtifact = true)

/-- 変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `q` — 等価性検証の依頼。例: sales_daily について旧い版 v11 と新しい版 v12 を比べる依頼 -/
theorem conformanceOk_iff (c : Checkers) (q : EquivRequest) :
    conformanceOk c q = true ↔ ConformanceValid c q := by
  simp [conformanceOk, ConformanceValid, List.any_eq_true]

/-! ## The equivalence verification -/

/-- 意味: 等価性検証の基準となる定義。依頼 q の検証が成立するなら true。仕様が整っていること、対象テーブルの一致、依頼の仕様が入力の仕様から読んだ内容そのものであること、前提の定義、証拠の来歴、両方の版の検査、両方の閉包が対応範囲内であること、保存の命題の定義、観測範囲が空でないこと、観測する列が両方の版の対象テーブルに実在すること、厳密に扱える範囲であること、保存の証明、適合の条件のすべてに通ったときだけ true になる。業務要件が正しいことは判定しない。

例: 列をそのまま写すだけの旧い版と新しい版について、全列を観測範囲とする保存の証明が検査を通る依頼は true。観測する列が 0 個なら false。 -/
def equivalent (c : Checkers) (q : EquivRequest) : Bool :=
  decide q.spec.WellFormed && q.spec.target == q.target &&
    c.equivSpec q.spec.specDigest q.target == some q.spec &&
    q.spec.assumptions.all (fun a => (c.lib.assume a).isSome) &&
    q.evidence.all (fun e => e.binding == genEquivBinding q.spec q.toolVersions) &&
    versionOk c q.spec.target q.new q.newClosureOrder &&
    versionOk c q.spec.target q.old q.oldClosureOrder &&
    closureStatus c q.new == .supported && closureStatus c q.old == .supported &&
    presDefOk c q.spec && scopeOk c q.spec && scopeRangeOk c q && exactOk c q.new q.old &&
    provedNoConflict q.evidence (fun _ => true) (presVerdict c q.spec q.new q.old) &&
    conformanceOk c q

/-- 意味: 等価性検証が成立する依頼の条件を、項目ごとに述べたもの。`equivalent` はこの条件が成り立つときに限り true を返す（`equivalent_iff`）。

例: 対象テーブル `sales_daily` について、旧い版 v11 と新しい版 v12 がどちらも対応範囲内で、全列を観測範囲とする保存の証明がこの依頼のために作られている依頼。 -/
structure EquivValid (c : Checkers) (q : EquivRequest) : Prop where
  /-- 意味: 仕様が整っている（同じ名前の前提が違う内容で現れない）。 -/
  wellFormed : q.spec.WellFormed
  /-- 意味: 仕様の対象テーブルが、依頼の対象テーブルと一致する。 -/
  target : q.spec.target = q.target
  /-- The specification of the request is exactly what the trusted reader reads from the
  specification text given as input: the same assumptions, observation scope and statement.

  意味: 依頼の仕様は、入力として与えられた等価性検証の仕様の本文から読取り器が読んだ内容そのものである。前提、観測範囲、保存の命題を変えることはできない。 -/
  specification : c.equivSpec q.spec.specDigest q.target = some q.spec
  /-- 意味: 明示された前提がすべて要件ライブラリに定義されている。 -/
  assumptions : ∀ a ∈ q.spec.assumptions, ∃ d, c.lib.assume a = some d
  /-- 意味: 証拠の来歴がどれもこの依頼のもの（仕様の本文の識別子とツールの版）である。 -/
  bindings : ∀ e ∈ q.evidence, e.binding = genEquivBinding q.spec q.toolVersions
  /-- 意味: 新しい版が検査済みで、実行設定が対応範囲内である。 -/
  newVersion : VersionValid c q.spec.target q.new q.newClosureOrder
  /-- 意味: 旧い版が検査済みで、実行設定が対応範囲内である。 -/
  oldVersion : VersionValid c q.spec.target q.old q.oldClosureOrder
  /-- 意味: 新しい版の依存閉包の全ノードが解決でき、変換でき、型が合っている。 -/
  newSupport : closureStatus c q.new = .supported
  /-- 意味: 旧い版の依存閉包の全ノードが解決でき、変換でき、型が合っている。 -/
  oldSupport : closureStatus c q.old = .supported
  /-- 意味: 保存の命題が、この対象テーブルとこの観測範囲について定義されている。 -/
  presDef : PresDefValid c q.spec
  /-- An equivalence that compares nothing is never established.

  意味: 観測範囲が空でない。何も比べない等価性検証を「成立」とはしない。 -/
  scope : ScopeNonempty c q.spec
  /-- An observed column that the target does not have is never compared as if it existed.

  意味: 観測する列がどれも、新しい版と旧い版の両方の対象テーブルに実在する。存在しない列だけを観測して、内容を何も比べない等価性検証を「成立」とはしない。 -/
  scopeRange : ScopeInRange c q
  /-- 意味: 両方の版が、厳密に扱える範囲にある。 -/
  exact : ExactValid c q.new q.old
  /-- 意味: 保存の証拠に証明済みのものがあり、反証済みや前提が矛盾のものが無い。 -/
  preservation : ProvedNoConflict q.evidence (fun _ => true) (presVerdict c q.spec q.new q.old)
  /-- 意味: 入力が両方の版のカタログに適合することが、明示された前提から導かれると確認されている。 -/
  conformance : ConformanceValid c q

/-- Sound and complete: the reference definition accepts exactly the valid requests.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `q` — 等価性検証の依頼。例: sales_daily について旧い版 v11 と新しい版 v12 を比べる依頼 -/
theorem equivalent_iff (c : Checkers) (q : EquivRequest) :
    equivalent c q = true ↔ EquivValid c q := by
  simp only [equivalent, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Option.isSome_iff_exists, versionOk_iff, presDefOk_iff, scopeOk_iff, scopeRangeOk_iff, exactOk_iff,
    provedNoConflict_iff, conformanceOk_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, hrd⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, hrg⟩, h11⟩, h12⟩,
      h13⟩
    exact ⟨h1, h2, hrd, h3, h4, h5, h6, h7, h8, h9, h10, hrg, h11, h12, h13⟩
  · intro hv
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv.wellFormed, hv.target⟩, hv.specification⟩, hv.assumptions⟩,
      hv.bindings⟩, hv.newVersion⟩, hv.oldVersion⟩, hv.newSupport⟩, hv.oldSupport⟩, hv.presDef⟩,
      hv.scope⟩, hv.scopeRange⟩, hv.exact⟩, hv.preservation⟩, hv.conformance⟩

/-- 意味: 等価性検証の判定 g が健全であること。g が受け入れた依頼は、必ず `EquivValid` の条件を満たす。製品の等価性検証の実装に求める性質。

例: 基準の定義 `equivalent c` は健全である。 -/
def EquivSound (c : Checkers) (g : EquivRequest → Bool) : Prop :=
  ∀ q, g q = true → EquivValid c q

/-- 変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの -/
theorem equivalent_isSound (c : Checkers) : EquivSound c (equivalent c) :=
  fun q h => (equivalent_iff c q).1 h

/-! ## Semantic consequences -/

/-- **等価性検証が成立したなら、生成された保存の証明目標は成り立つ。** 検査器が健全な
とき: 依頼が指定した旧い版、新しい版、観測範囲、保存の命題から生成された証明目標は、
明示された前提のもとで真であり、その前提は同時に成り立ちうる。

変数:
* `E` — 信頼される翻訳（コンパイル済み SQL と要件ライブラリが表す意味）。例: 保存の文の識別子を「全列の内容が変わらない」という定義に対応づける翻訳
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の等価性検証の判定。例: 製品が実装する `equivalent c`
* `q` — 等価性検証の依頼。例: sales_daily について旧い版 v11 と新しい版 v12 を比べる依頼 -/
theorem equiv_semantic_sound (E : Elab) (c : Checkers) (hc : CheckersSound E c)
    (g : EquivRequest → Bool) (hg : EquivSound c g) (q : EquivRequest) (h : g q = true) :
    (genPresGoal q.spec q.new q.old q.spec.assumptions).denote E ∧
      satDenote E q.spec.assumptions := by
  obtain ⟨⟨pe, _, _, hpv⟩, _⟩ := (hg q h).preservation
  exact pres_proved_semantics E c hc hpv

/-- Preservation of the generated goal transfers to real engines that conform to the
per-node semantics and are live. Conformance of every admissible input to both catalogs
is not a hypothesis: it follows from the stated, certified assumptions. The observation
definition `pd` of the conclusion is the one of the request: the definition of the
preservation statement the request names, for the target and the observation scope the
request names, it observes at least one column, and every column it observes exists in
the target table of both versions.

変数:
* `E` — 信頼される翻訳（コンパイル済み SQL と要件ライブラリが表す意味）。例: 保存の文の識別子を「全列の内容が変わらない」という定義に対応づける翻訳
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の等価性検証の判定。例: 製品が実装する `equivalent c`
* `q` — 等価性検証の依頼。例: sales_daily について旧い版 v11 と新しい版 v12 を比べる依頼
* `pd` — 保存の命題の定義（対象テーブル、観測範囲、観測する列）。例: sales_daily の 0 番目と 1 番目の列を観測するという定義
* `ns` — 新しい版の依存閉包を解決して得たノードの一覧。例: 新しい版の stg_orders と sales_daily のクエリ
* `os` — 旧い版の依存閉包を解決して得たノードの一覧。例: 旧い版の stg_orders と sales_daily のクエリ
* `sn` — 新しい版の対象テーブルの列の型の並び。例: 整数の列 2 つ
* `so` — 旧い版の対象テーブルの列の型の並び。例: 整数の列 2 つ
* `i#5` — 観測する列の番号の 1 つ。例: 0 番目の列
* `rOld` — 旧い版を実際に動かす実行エンジンの振る舞い。例: 旧い版を BigQuery で実行したときの入力と結果の関係
* `rNew` — 新しい版を実際に動かす実行エンジンの振る舞い。例: 新しい版を BigQuery で実行したときの入力と結果の関係
* `i` — 入力データベース（旧い版のエンジンが意味論に従うことを述べる部分）。例: raw.orders に 3 行が入ったデータベース
* `o` — 旧い版のエンジンが出す実行結果。例: 2 行からなる sales_daily が得られたという結果
* `i#2` — 入力データベース（新しい版のエンジンが意味論に従うことを述べる部分）。例: raw.orders に 3 行が入ったデータベース
* `o#2` — 新しい版のエンジンが出す実行結果。例: 2 行からなる sales_daily が得られたという結果
* `i#3` — 明示された前提を満たす入力データベース（旧い版のエンジンが必ず結果を出すことを述べる部分）。例: 注文IDに重複の無い raw.orders を持つデータベース
* `o#3` — その入力に対して旧い版のエンジンが出す結果。例: 2 行からなる sales_daily が得られたという結果
* `i#4` — 明示された前提を満たす入力データベース（新しい版のエンジンが必ず結果を出すことを述べる部分）。例: 注文IDに重複の無い raw.orders を持つデータベース
* `o#4` — その入力に対して新しい版のエンジンが出す結果。例: 2 行からなる sales_daily が得られたという結果 -/
theorem equiv_real_preservation (E : Elab) (c : Checkers) (hc : CheckersSound E c)
    (g : EquivRequest → Bool) (hg : EquivSound c g) (q : EquivRequest) (h : g q = true) :
    ∃ pd ns os, c.lib.pres q.spec.statement = some pd ∧ pd.target = q.spec.target ∧
      pd.scope = q.spec.observationScope ∧ pd.columns ≠ [] ∧
      (∃ sn so, targetSchema c q.new q.spec.target = some sn ∧
        targetSchema c q.old q.spec.target = some so ∧
        ∀ i ∈ pd.columns, i < sn.length ∧ i < so.length) ∧
      pipelineNodes E.resolve q.new.closure = some ns ∧
      pipelineNodes E.resolve q.old.closure = some os ∧
      ∀ (rOld rNew : Semantics Database Table),
        (∀ i o, rOld i o → dagSem (srcSem E.env) os q.spec.target i o) →
        (∀ i o, rNew i o → dagSem (srcSem E.env) ns q.spec.target i o) →
        (∀ i, asDenote E q.spec.assumptions i → ∃ o, rOld i o) →
        (∀ i, asDenote E q.spec.assumptions i → ∃ o, rNew i o) →
        Preserves (asDenote E q.spec.assumptions) rOld (presObs pd) rNew (presObs pd) := by
  have hv := hg q h
  obtain ⟨ns, os, hns, hos, hen, heo⟩ := hv.exact
  obtain ⟨hden, _⟩ := equiv_semantic_sound E c hc g hg q h
  rw [hc.resolve] at hns hos
  rw [hc.registry] at hen heo
  simp only [Goal.denote, genPresGoal] at hden
  obtain ⟨pd, b, sc, sem, old, hbb, hsc, hlib, htg, hps, hsem, hold, hpres⟩ := hden
  cases hbb
  cases hsc
  simp only [versionSem, hns, hos, Option.map_some, Option.some.injEq] at hsem hold
  subst hsem
  subst hold
  obtain ⟨pd', hpd', hcols⟩ := hv.scope
  rw [hc.lib, hlib] at hpd'
  cases hpd'
  obtain ⟨⟨a₁, ha₁, hc₁⟩, ⟨a₂, ha₂, hc₂⟩⟩ := hv.conformance
  have hconf : ∀ db, asDenote E q.spec.assumptions db →
      Conforms (c.catalog q.old.compiledArtifact) db ∧
      Conforms (c.catalog q.new.compiledArtifact) db := by
    intro db hadm
    obtain ⟨d₁, hd₁, hp₁⟩ := hadm a₁ ha₁
    obtain ⟨d₂, hd₂, hp₂⟩ := hadm a₂ ha₂
    exact ⟨hc.conformance a₂ _ hc₂ d₂ hd₂ db hp₂, hc.conformance a₁ _ hc₁ d₁ hd₁ db hp₁⟩
  obtain ⟨pd'', sn, so, hpd'', hsn, hso, hrange⟩ := hv.scopeRange
  rw [hc.lib, hlib] at hpd''
  cases hpd''
  refine ⟨pd, ns, os, by rw [hc.lib]; exact hlib, htg, hps, hcols, ⟨sn, so, hsn, hso, hrange⟩,
    hns, hos,
    fun rOld rNew cO cN lO lN => ?_⟩
  exact dag_preservation_transfer E.env E.consistent (presObs_permInv pd) os ns _ _ heo hen
    q.spec.target _ hconf rOld rNew cO cN lO lN hpres

/-- Both versions of an established equivalence verification are checked versions with a
supported execution configuration.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の等価性検証の判定。例: 製品が実装する `equivalent c`
* `q` — 等価性検証の依頼。例: sales_daily について旧い版 v11 と新しい版 v12 を比べる依頼 -/
theorem equiv_versions_sound (c : Checkers) (g : EquivRequest → Bool) (hg : EquivSound c g)
    (q : EquivRequest) (h : g q = true) :
    VersionValid c q.spec.target q.new q.newClosureOrder ∧
      VersionValid c q.spec.target q.old q.oldClosureOrder :=
  ⟨(hg q h).newVersion, (hg q h).oldVersion⟩

/-! ## Rejection theorems (hold for every sound equivalence verification) -/

section
variable (c : Checkers) (g : EquivRequest → Bool) (hg : EquivSound c g) (q : EquivRequest)
include hg

/-- **何も観測しない等価性検証は、成立しない。** 保存の命題の定義が観測する列を 1 つも
持たなければ、依頼は受け入れられない。

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の等価性検証の判定。例: 製品が実装する `equivalent c`
* `q` — 等価性検証の依頼。例: 観測する列を 1 つも指定していない保存の命題を使う依頼
* `pd` — 依頼の保存の命題の定義。例: 観測する列が 0 個の定義 -/
theorem empty_scope_rejected (pd : PresDef) (hpd : c.lib.pres q.spec.statement = some pd)
    (he : pd.columns = []) : g q ≠ true := by
  intro hp
  obtain ⟨pd', hpd', hne⟩ := (hg q hp).scope
  rw [hpd] at hpd'
  cases hpd'
  exact hne he

/-- **対象テーブルに無い列を観測する等価性検証は、成立しない。** 観測する列の番号が、
新しい版または旧い版の対象テーブルの列数以上であれば、依頼は受け入れられない。存在しない
列だけを挙げて「観測範囲は空でない」とすることはできない。

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の等価性検証の判定。例: 製品が実装する `equivalent c`
* `q` — 等価性検証の依頼。例: 1 列しかない sales_daily の 99 番目の列を観測する保存の命題を使う依頼
* `pd` — 依頼の保存の命題の定義。例: 99 番目の列を観測する定義
* `v` — 依頼の新しい版または旧い版。例: 新しい版 v12
* `sch` — その版の対象テーブルの列の型の並び。例: 整数の列 1 つ
* `i` — 観測する列の番号の 1 つ。例: 99 -/
theorem out_of_range_scope_rejected (pd : PresDef)
    (hpd : c.lib.pres q.spec.statement = some pd) (v : VersionIdentity)
    (hv : v = q.new ∨ v = q.old) (sch : Schema)
    (hsch : targetSchema c v q.spec.target = some sch) (i : Nat) (hi : i ∈ pd.columns)
    (hout : sch.length ≤ i) : g q ≠ true := by
  intro hp
  obtain ⟨pd', sn, so, hpd', hsn, hso, hrange⟩ := (hg q hp).scopeRange
  rw [hpd] at hpd'
  cases hpd'
  rcases hv with rfl | rfl
  · rw [hsch] at hsn
    cases hsn
    exact Nat.not_lt.2 hout (hrange i hi).1
  · rw [hsch] at hso
    cases hso
    exact Nat.not_lt.2 hout (hrange i hi).2

/-- A version whose target schema cannot be determined: rejected (the observed columns
cannot be checked against it).

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の等価性検証の判定。例: 製品が実装する `equivalent c`
* `q` — 等価性検証の依頼。例: sales_daily について旧い版 v11 と新しい版 v12 を比べる依頼
* `v` — 依頼の新しい版または旧い版。例: 旧い版 v11 -/
theorem unknown_target_schema_rejected (v : VersionIdentity) (hv : v = q.new ∨ v = q.old)
    (hn : targetSchema c v q.spec.target = none) : g q ≠ true := by
  intro hp
  obtain ⟨_, sn, so, _, hsn, hso, _⟩ := (hg q hp).scopeRange
  rcases hv with rfl | rfl
  · rw [hn] at hsn
    cases hsn
  · rw [hn] at hso
    cases hso

/-- **入力の仕様と違う仕様での等価性検証は、成立しない。** 依頼の仕様（前提、観測範囲、
保存の命題）が、入力として与えられた仕様の本文から読取り器が読んだ内容と少しでも違えば、
依頼は受け入れられない。

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の等価性検証の判定。例: 製品が実装する `equivalent c`
* `q` — 等価性検証の依頼。例: 入力の仕様より狭い観測範囲を指定した依頼
* `s` — 入力として与えられた仕様の本文から読取り器が読んだ等価性検証の仕様。例: sales_daily の全列を観測範囲とする仕様 -/
theorem equiv_spec_difference_rejected (s : EquivSpec)
    (hs : c.equivSpec q.spec.specDigest q.target = some s) (hne : q.spec ≠ s) : g q ≠ true := by
  intro hp
  have := (hg q hp).specification
  rw [hs] at this
  exact hne (Option.some.inj this).symm

/-- 保存の証拠が 1 件も無い等価性検証は、成立しない。

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の等価性検証の判定。例: 製品が実装する `equivalent c`
* `q` — 等価性検証の依頼。例: 証拠を 1 件も添えていない依頼 -/
theorem missing_preservation_rejected (hp0 : q.evidence = []) : g q ≠ true := by
  intro hp
  obtain ⟨⟨pe, hpe, _⟩, _⟩ := (hg q hp).preservation
  rw [hp0] at hpe
  cases hpe

/-- Preservation evidence that is refuted, or whose assumptions are shown contradictory,
blocks the equivalence verification.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の等価性検証の判定。例: 製品が実装する `equivalent c`
* `q` — 等価性検証の依頼。例: sales_daily について旧い版 v11 と新しい版 v12 を比べる依頼
* `pe` — 依頼に添えられた保存の証拠の 1 件。例: 新旧の版で結果が異なる入力を示す反例 -/
theorem invalid_preservation_rejected (pe : PreservationEvidence) (hpe : pe ∈ q.evidence)
    (hbad : presVerdict c q.spec q.new q.old pe = .invalidAssumptions ∨
      presVerdict c q.spec q.new q.old pe = .refuted) : g q ≠ true := by
  intro hp
  have := (hg q hp).preservation.2 pe hpe rfl
  rcases hbad with h | h
  · exact this.2 h
  · exact this.1 h

/-- A request without a stated assumption certified to imply conformance of the input to
the catalog of the new version, or to that of the old version, is rejected.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の等価性検証の判定。例: 製品が実装する `equivalent c`
* `q` — 等価性検証の依頼。例: sales_daily について旧い版 v11 と新しい版 v12 を比べる依頼
* `a` — 明示された前提の 1 つ（名前と識別子）。例: 前提「注文IDは重複しない」 -/
theorem missing_conformance_rejected
    (hno : (∀ a ∈ q.spec.assumptions, c.conformance a q.new.compiledArtifact = false) ∨
      (∀ a ∈ q.spec.assumptions, c.conformance a q.old.compiledArtifact = false)) :
    g q ≠ true := by
  intro hp
  obtain ⟨⟨a, ha, hca⟩, ⟨b, hb, hcb⟩⟩ := (hg q hp).conformance
  rcases hno with hno | hno
  · rw [hno a ha] at hca
    cases hca
  · rw [hno b hb] at hcb
    cases hcb

/-- A pipeline outside the exact fragment — the new one or the old one — is rejected.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の等価性検証の判定。例: 製品が実装する `equivalent c`
* `q` — 等価性検証の依頼。例: sales_daily について旧い版 v11 と新しい版 v12 を比べる依頼
* `v` — 依頼の新しい版または旧い版。例: 新しい版 v12
* `ns` — その版の依存閉包を解決して得たノードの一覧。例: 失敗しうる加算を含むノードの一覧 -/
theorem inexact_rejected (v : VersionIdentity) (hv : v = q.new ∨ v = q.old)
    (ns : List (String × Query)) (hns : pipelineNodes c.resolve v.closure = some ns)
    (hx : exactDag c.registry (c.catalog v.compiledArtifact) ns = false) : g q ≠ true := by
  intro hp
  obtain ⟨ns', os', hns', hos', hen, heo⟩ := (hg q hp).exact
  rcases hv with rfl | rfl
  · rw [hns] at hns'
    cases hns'
    rw [hx] at hen
    cases hen
  · rw [hns] at hos'
    cases hos'
    rw [hx] at heo
    cases heo

/-- 新しい版の依存閉包が対応範囲外なら、等価性検証は成立しない。

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の等価性検証の判定。例: 製品が実装する `equivalent c`
* `q` — 等価性検証の依頼。例: 新しい版に未対応の関数呼出しがある依頼 -/
theorem unsupported_new_rejected (h : closureStatus c q.new ≠ .supported) : g q ≠ true :=
  fun hp => h (hg q hp).newSupport

/-- 旧い版の依存閉包が対応範囲外なら、等価性検証は成立しない。

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の等価性検証の判定。例: 製品が実装する `equivalent c`
* `q` — 等価性検証の依頼。例: 旧い版に ORDER BY に依存するクエリがある依頼 -/
theorem unsupported_old_rejected (h : closureStatus c q.old ≠ .supported) : g q ≠ true :=
  fun hp => h (hg q hp).oldSupport

/-- Preservation evidence produced with other tools, or against another specification
text, is rejected (not silently ignored).

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の等価性検証の判定。例: 製品が実装する `equivalent c`
* `q` — 等価性検証の依頼。例: sales_daily について旧い版 v11 と新しい版 v12 を比べる依頼
* `e` — 依頼に添えられた保存の証拠の 1 件。例: 以前のツールの版で作られた証拠 -/
theorem stale_preservation_rejected (e : PreservationEvidence) (he : e ∈ q.evidence)
    (h : e.binding ≠ genEquivBinding q.spec q.toolVersions) : g q ≠ true :=
  fun hp => h ((hg q hp).bindings e he)

/-- **別の版についての保存の証拠だけでは、等価性検証は成立しない。** どの証拠も、依頼の
新しい版と旧い版の組とは違う版の組についての目標を申告しているなら、依頼は受け入れ
られない。以前の検証の結果を持ち越すことはできない。

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の等価性検証の判定。例: 製品が実装する `equivalent c`
* `q` — 等価性検証の依頼。例: sales_daily について旧い版 v11 と新しい版 v12 を比べる依頼
* `e` — 依頼に添えられた保存の証拠の 1 件。例: 版 v10 と v11 の比較について作られた証拠 -/
theorem other_versions_rejected
    (hstale : ∀ e ∈ q.evidence, e.goal.impl ≠ q.new ∨ e.goal.old ≠ some q.old) :
    g q ≠ true := by
  intro hp
  obtain ⟨⟨pe, hpe, _, hpv⟩, _⟩ := (hg q hp).preservation
  obtain ⟨_, used, _, hdg, _⟩ := observeWith_proved hpv
  rcases hstale pe hpe with h | h
  · exact h (by rw [hdg]; rfl)
  · exact h (by rw [hdg]; rfl)

/-- **対応していない SQL の方言または実行エンジンを指定した版の等価性検証は、成立しない。**
新しい版と旧い版のどちらの実行設定についても同じである。

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の等価性検証の判定。例: 製品が実装する `equivalent c`
* `q` — 等価性検証の依頼。例: sales_daily について旧い版 v11 と新しい版 v12 を比べる依頼
* `v` — 依頼の新しい版または旧い版。例: 旧い版 v11
* `cfg` — その版の実行設定。例: エンジンが "snowflake" の設定 -/
theorem equiv_unsupported_environment_rejected (v : VersionIdentity)
    (hv : v = q.new ∨ v = q.old) (cfg : ExecConfig)
    (hcfg : c.config v.configuration = some cfg)
    (hbad : cfg.dialect ≠ supportedDialect ∨ cfg.engine ≠ supportedEngine) : g q ≠ true := by
  intro hp
  have hver : ∃ order, VersionValid c q.spec.target v order := by
    rcases hv with rfl | rfl
    · exact ⟨_, (hg q hp).newVersion⟩
    · exact ⟨_, (hg q hp).oldVersion⟩
  obtain ⟨_, _, cfg', _, hcfg', _, _, _, _, _, hdi, hen, _⟩ := hver
  rw [hcfg] at hcfg'
  cases hcfg'
  rcases hbad with h1 | h1
  · exact h1 hdi
  · exact h1 hen

end

end Flowtract
