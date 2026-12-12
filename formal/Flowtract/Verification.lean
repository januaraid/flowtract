import Flowtract.Obligation
import Flowtract.Dependency

/-!
# Flowtract.Verification — checkers and requirement verification

* `Elab` (in `Flowtract.Obligation`) is the trusted elaboration: SQL resolution and the
  stated requirement library. Proof obligations have **no free meaning**: a goal means
  `Goal.denote E` (fixed template).
* `Checkers` are the trusted programs re-run on the submitted artifacts, plus trusted
  readers (compiled artifact graph, catalog, execution configuration, the specification
  given as input).
* `CheckersSound E c` — the external trust obligations: kernel/audit soundness w.r.t.
  `Goal.denote`, counterexample and satisfiability checkers, reader equality with the
  elaboration (`resolve`, `lib`, `registry`).

## Requirement verification (`VerifyValid`)
The propositions verified are exactly the propositions of the current specification
given as input (`r.spec.propositions`); nothing is selected, inherited or carried over.
The verification is established only if: the specification is well formed and is about
the target; it is exactly what the trusted reader reads from the specification text given
as input (`Checkers.spec`); it states at least one proposition; every evidence item carries the
**provenance** of this run; the **implementation version** is a checked closure — exactly
the nodes the target depends on — bound to the identity, in which every resolved query of
every node reads a declared dependency of that node (the incremental query of an
incremental node may instead read the node's own table: its state before the run), with
a supported execution configuration (semantics version, atomic writes, SQL dialect,
execution engine, node kinds); the whole closure resolves, has update methods with a
formal meaning, lowers and is well typed; every proposition's library definition has the specification's target
and the target's columns with their types, and every stated assumption is defined; every
proposition is PROVED for its **generated goal** without conflicting evidence.

The reference definition `verify` is sound **and complete** for `VerifyValid`
(`verify_iff`).

**The verification decides technical conditions only.** Whether a requirement is the
right requirement, whether its formalization is faithful, who reviewed or approved it,
and what an organization accepts, are decided outside Flowtract — by people and by the
systems they already use. An established verification says none of this. Assumptions
that the specification states are not confirmed here either: they are reported as
assumptions to be confirmed outside.
-/

namespace Flowtract

open Flowtract.Sql Flowtract.Pipeline

/-- Execution configuration read from `VersionIdentity.configuration`.

意味: 実装の版の実行設定。どの版の意味論で動かすか、テーブルへの書込みが不可分かどうか、SQL の方言、実行エンジンを表す。パイプラインの枠組み、SQL の方言、実行エンジンは別々の軸であり、方言とエンジンはここに明示される。

例: 意味論の版が "flowtract-sem-0.6"、書込みは不可分、方言は "googlesql"、エンジンは "bigquery" という設定。 -/
structure ExecConfig where
  /-- 意味: この設定が指定する、SQL の形式的意味論の版。例: "flowtract-sem-0.6" -/
  semanticsVersion : String
  /-- Every node write is atomic (no partially written table is observable).

  意味: 各ノードの書込みが不可分で、書きかけのテーブルが外から見えないなら true。 -/
  atomicWrites : Bool
  /-- 意味: コンパイル済み SQL が書かれている SQL の方言の名前。例: "googlesql" -/
  dialect : String
  /-- 意味: コンパイル済み SQL を実行するエンジンの名前。例: "bigquery" -/
  engine : String
  deriving DecidableEq, Repr

/-- The semantics formalized here: full-refresh `table` / `view` nodes, `incremental`
nodes with the update methods append and merge by key, atomic writes.

意味: この仕様が形式化している意味論の版の名前（全件洗い替えの table と view、更新方式が「追加」「キーによる更新と追加」の incremental、不可分な書込み）。実装の版がこの名前の意味論を指定しているときだけ検証が成立しうる。

例: 値は "flowtract-sem-0.6"。

増分更新（incremental）の意味を加えたときに、この名前は変えていない。table・view だけの依存閉包の意味は変わらず、incremental のノードを含む依存閉包は、加える前は必ず対応範囲外だったので、同じ名前のもとで「証明済み」になった結果は無い。証明は毎回、今回生成した証明目標に対して検査し直す。ただし、同じ名前の報告が、同じ依存閉包について、加える前は「対応範囲外」、加えた後は「証明済み」や「反例あり」になりうる。名前を上げるかどうかは決まっていない（docs/requirement-restructuring.md 7 章）。 -/
def supportedSemantics : String := "flowtract-sem-0.6"

/-- 意味: この仕様が意味論を与えている SQL の方言の名前。実行設定がこの方言を指定しているときだけ検証が成立しうる。別の方言を推測で処理することはない。

例: 値は "googlesql"。 -/
def supportedDialect : String := "googlesql"

/-- 意味: この仕様が意味論を与えている実行エンジンの名前。実行設定がこのエンジンを指定しているときだけ検証が成立しうる。別のエンジンを推測で処理することはない。

例: 値は "bigquery"。 -/
def supportedEngine : String := "bigquery"

/-! ## Checkers -/

/-- 意味: 提出された成果物に対して実行し直す、信頼された検査プログラムと読取り器の一式。証明・反例・前提の充足可能性の検査器と、SQL の解決、要件ライブラリ、関数の登録簿、カタログ、依存グラフ、実行設定の読取り、入力として与えられた仕様の読取りからなる。実データには接続しない。

例: Lean カーネルによる証明検査、Dataform のコンパイル済み成果物から依存グラフを読む読取り器、実行設定を読む読取り器などの組。 -/
structure Checkers where
  /-- 意味: 証明の検査器。証明目標と証明の識別子を受け取り、その証明がその目標の証明として検査を通れば true。 -/
  kernel : Goal → Digest → Bool
  /-- 意味: 証明の依存の監査。証明の識別子を受け取り、認められていない公理や未完成の証明に依存していなければ true。 -/
  audit : Digest → Bool
  /-- 意味: 反例の検査器。証明目標と反例の識別子を受け取り、それが確かにその目標の反例であれば true。 -/
  counterexample : Goal → Digest → Bool
  /-- 意味: 前提が同時に成り立ちうることの検査器。前提の集まりと実例の識別子を受け取り、その実例がすべての前提を満たせば true。 -/
  satWitness : AssumptionSet → Digest → Bool
  /-- 意味: 前提が矛盾していることの検査器。前提の集まりと矛盾の証明の識別子を受け取り、矛盾が確かめられれば true。 -/
  satRefutation : AssumptionSet → Digest → Bool
  /-- 意味: ノードのコンパイル済みの定義の識別子から、解決済みのノードの定義（作成のクエリと、増分更新のノードなら増分クエリ・更新方式・全件更新の指定）を得る読取り器。解決できなければ結果は無い。 -/
  resolve : Digest → Option (NodeProgram Query)
  /-- 意味: 検査に使う要件ライブラリ。要件の文と前提の定義を識別子から引く。 -/
  lib : ReqLib
  /-- The function registry the checks are made against.

  意味: 関数の登録簿。SQL の関数呼出しを変換・型付けできるかの検査に使う。 -/
  registry : Registry
  /-- 意味: コンパイル済み成果物の識別子から、入力テーブルの列の型の表（カタログ）を読む読取り器。 -/
  catalog : Digest → Catalog
  /-- 意味: コンパイル済み成果物の識別子から、ノードの依存グラフを読む読取り器。読めなければ結果は無い。 -/
  graph : Digest → Option Dependency.Graph
  /-- 意味: 実行設定の識別子から、実行設定（意味論の版、書込みが不可分か、方言、エンジン）を読む読取り器。読めなければ結果は無い。 -/
  config : Digest → Option ExecConfig
  /-- Trusted reader of the Lean specification given as input: the specification text
  identified by the digest, for the named target. It reads the input of this run; it is
  not a store and keeps no revisions.

  意味: 入力として与えられた Lean の仕様を読む読取り器。仕様の本文の識別子と対象テーブルの名前を受け取り、その本文がその対象テーブルについて述べている内容（検証すべき命題、共通の前提、形式命題の無い条件）を返す。読めなければ結果は無い。今回の実行の入力を読むだけで、仕様の版を保管したり登録したりはしない。

  例: 識別子 d3 の本文と対象テーブル `sales_daily` から、命題 3 件と共通の前提 1 件を読み取る。 -/
  spec : Digest → String → Option SpecIdentity

/-- 意味: 検査器の一式 c が信頼される翻訳 E に対して正しい、という外部への信頼の条件をまとめたもの。検査器が「証明を受理」「反例を受理」などと答えたなら翻訳の上で実際にそのとおりであること、読取り器が翻訳と同じ内容を読むことを求める。この仕様の中では証明されず、定理の前提として置かれる。

例: カーネルの検査と監査の両方を通った証明があれば、その証明目標は本当に成り立つ。 -/
structure CheckersSound (E : Elab) (c : Checkers) : Prop where
  kernel : ∀ g prf, c.kernel g prf = true → c.audit prf = true → g.denote E
  counterexample : ∀ g w, c.counterexample g w = true → ¬ g.denote E
  satWitness : ∀ as d, c.satWitness as d = true → satDenote E as
  satRefutation : ∀ as d, c.satRefutation as d = true → ¬ satDenote E as
  resolve : c.resolve = E.resolve
  lib : c.lib = E.lib
  registry : c.registry = E.env.reg

def satResult (c : Checkers) (as : AssumptionSet) : SatArtifact → SatResult
  | .witness d => if c.satWitness as d then .witnessed else .unchecked
  | .contradiction d => if c.satRefutation as d then .contradictory else .unchecked
  | .none => .unchecked

theorem satResult_witnessed {c : Checkers} {as : AssumptionSet} {a : SatArtifact}
    (h : satResult c as a = .witnessed) : ∃ d, a = .witness d ∧ c.satWitness as d = true := by
  cases a with
  | witness d =>
    refine ⟨d, rfl, ?_⟩
    cases hw : c.satWitness as d <;> simp_all [satResult]
  | contradiction d => cases hr : c.satRefutation as d <;> simp_all [satResult]
  | none => simp [satResult] at h

/-- Observation recomputed from artifacts. `goalOf used` is the generated goal for
the assumptions the proof uses; the declared goal must equal it. A counterexample
must target the generated goal under the stated assumptions. -/
def observeWith (c : Checkers) (stated : AssumptionSet) (goalOf : AssumptionSet → Goal)
    (declared : Goal) (a : Artifact) (aSat uSat : SatArtifact) : Observation :=
  match a with
  | .proof prf used =>
    .proof (declared == goalOf used) (c.kernel (goalOf used) prf && c.audit prf)
      (withinStated stated used) (satResult c stated aSat) (satResult c used uSat)
  | .counterexample w =>
    .counterexample (declared == goalOf stated && c.counterexample (goalOf stated) w)
  | .timeout => .timeout
  | .exhausted => .exhausted
  | .unsupported => .unsupported
  | .toolFailure => .toolFailure

theorem observeWith_proved {c : Checkers} {ap : AssumptionSet} {go : AssumptionSet → Goal}
    {dg : Goal} {a : Artifact} {aS uS : SatArtifact}
    (h : classify (observeWith c ap go dg a aS uS) = .proved) :
    ∃ prf used, a = .proof prf used ∧ dg = go used ∧ c.kernel (go used) prf = true ∧
      c.audit prf = true ∧ withinStated ap used = true ∧
      ∃ d, aS = .witness d ∧ c.satWitness ap d = true := by
  obtain ⟨_, heq, _⟩ := (classify_proved_iff _).1 h
  cases a with
  | proof prf used =>
    simp only [observeWith, Observation.proof.injEq, Bool.and_eq_true, beq_iff_eq] at heq
    obtain ⟨hst, ⟨hk, hau⟩, hw, hsat, _⟩ := heq
    exact ⟨prf, used, rfl, hst, hk, hau, hw, satResult_witnessed hsat⟩
  | counterexample w => simp [observeWith] at heq
  | timeout | exhausted | unsupported | toolFailure => simp [observeWith] at heq

theorem observeWith_refuted {c : Checkers} {ap : AssumptionSet} {go : AssumptionSet → Goal}
    {dg : Goal} {a : Artifact} {aS uS : SatArtifact}
    (h : classify (observeWith c ap go dg a aS uS) = .refuted) :
    ∃ w, a = .counterexample w ∧ c.counterexample (go ap) w = true := by
  have heq := (classify_refuted_iff _).1 h
  cases a with
  | counterexample w =>
    simp only [observeWith, Observation.counterexample.injEq, Bool.and_eq_true] at heq
    exact ⟨w, rfl, heq.2⟩
  | proof prf used => simp [observeWith] at heq
  | timeout | exhausted | unsupported | toolFailure => simp [observeWith] at heq

/-- 意味: 証拠 1 件 e に対する判定。要件一式 s、実装の版 v、命題 p から生成した証明目標に対して検査器を実行し直し、その結果を証明済み・反証済み・エラーなどに分類する。証拠に記録された来歴は読まない。

例: 生成された目標と同じ目標を申告し、カーネルの検査と監査を通る証明を持ち、前提が充足可能と確認された証拠は「証明済み」。申告した目標が生成された目標と違えば「エラー」。 -/
def evidenceVerdict (c : Checkers) (s : SpecIdentity) (v : VersionIdentity) (p : PropSpec)
    (e : ProofEvidence) : Verdict :=
  classify (observeWith c (s.statedFor p) (genGoal s v p) e.goal e.artifact e.statedSat
    e.usedSat)

/-- The verdict of a proof does not depend on the recorded provenance: rewriting the
binding of an evidence item can neither make an invalid proof valid nor a valid one
invalid. (It can only change whether the item belongs to the run, `BindingsValid`.) -/
theorem verdict_ignores_binding (c : Checkers) (s : SpecIdentity) (v : VersionIdentity)
    (p : PropSpec) (e : ProofEvidence) (b : EvidenceBinding) :
    evidenceVerdict c s v p { e with binding := b } = evidenceVerdict c s v p e := rfl

theorem withinStated_sub {stated used : AssumptionSet}
    (h : withinStated stated used = true) : ∀ x ∈ used, x ∈ stated := by
  intro x hx
  have := List.all_eq_true.1 h x hx
  simpa using this

/-- PROVED means the **generated** goal under the stated assumptions
denotes a true statement, and those assumptions are satisfiable.

変数:
* `E` — 信頼される翻訳（コンパイル済み SQL と要件ライブラリが表す意味）。例: 要件の文の識別子を「売上金額は負にならない」という条件に対応づける翻訳
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `s` — 検証する現在の仕様の識別情報。例: sales_daily の現在の仕様
* `v` — 検証する実装の版。例: 実装の版 v12
* `p` — 要件の命題 1 つ。例: 「売上金額は負にならない」という命題
* `e` — その命題についての証拠 1 件。例: カーネルの検査を通る証明を添えた証拠 -/
theorem proved_semantics (E : Elab) (c : Checkers) (hc : CheckersSound E c)
    {s : SpecIdentity} {v : VersionIdentity} {p : PropSpec} {e : ProofEvidence}
    (h : evidenceVerdict c s v p e = .proved) :
    (genGoal s v p (s.statedFor p)).denote E ∧ satDenote E (s.statedFor p) := by
  obtain ⟨prf, used, _, _, hk, hau, hw, d, _, hsat⟩ := observeWith_proved h
  exact ⟨denote_weaken E _ _ (withinStated_sub hw) (hc.kernel _ _ hk hau),
    hc.satWitness _ _ hsat⟩

/-- PROVED implies the declared goal **is** the generated goal for the used
assumptions — the prover cannot choose what is proved.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `s` — 検証する現在の仕様の識別情報。例: sales_daily の現在の仕様
* `v` — 検証する実装の版。例: 実装の版 v12
* `p` — 要件の命題 1 つ。例: 「売上金額は負にならない」という命題
* `e` — その命題についての証拠 1 件。例: カーネルの検査を通る証明を添えた証拠
* `used` — 証明が実際に使った前提の集合。例: 明示された前提 3 つのうち、証明が使った 2 つ
* `x` — 証明が使った前提の 1 つ。例: 前提「注文IDは重複しない」 -/
theorem proved_goal_generated (c : Checkers) {s : SpecIdentity} {v : VersionIdentity}
    {p : PropSpec} {e : ProofEvidence} (h : evidenceVerdict c s v p e = .proved) :
    ∃ used, e.goal = genGoal s v p used ∧ ∀ x ∈ used, x ∈ s.statedFor p := by
  obtain ⟨_, used, _, hdg, _, _, hw, _⟩ := observeWith_proved h
  exact ⟨used, hdg, withinStated_sub hw⟩

/-- A proof whose declared goal differs from the generated goal in any field
(statement, kind, target, version, assumptions) — e.g. a weaker statement — is ERROR.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `s` — 検証する現在の仕様の識別情報。例: sales_daily の現在の仕様
* `v` — 検証する実装の版。例: 実装の版 v12
* `p` — 要件の命題 1 つ。例: 「売上金額は負にならない」という命題
* `e` — その命題についての証拠 1 件。例: 要件より弱い文を目標として申告した証拠
* `prf` — 証拠に含まれる証明の識別子。例: 提出された証明ファイルの識別子
* `used` — 証明が使ったと申告する前提の集合。例: 明示された前提 3 つのうちの 2 つ -/
theorem substitution_error (c : Checkers) (s : SpecIdentity) (v : VersionIdentity)
    (p : PropSpec) (e : ProofEvidence) (prf : Digest) (used : AssumptionSet)
    (ha : e.artifact = .proof prf used) (hne : e.goal ≠ genGoal s v p used) :
    evidenceVerdict c s v p e = .error := by
  simp [evidenceVerdict, observeWith, ha, hne, classify]

theorem conflict_implies_unsound (E : Elab) (c : Checkers) {s : SpecIdentity}
    {v : VersionIdentity} {p : PropSpec} {e₁ e₂ : ProofEvidence}
    (h₁ : evidenceVerdict c s v p e₁ = .proved) (h₂ : evidenceVerdict c s v p e₂ = .refuted) :
    ¬ CheckersSound E c := by
  intro hc
  obtain ⟨w, _, hw⟩ := observeWith_refuted h₂
  exact hc.counterexample _ _ hw (proved_semantics E c hc h₁).1

/-! ## Generic acceptance patterns -/

def provedNoConflict {α : Type} (xs : List α) (rel : α → Bool) (v : α → Verdict) : Bool :=
  xs.any (fun x => rel x && v x == .proved) &&
  xs.all (fun x => !rel x || (v x != .refuted && v x != .invalidAssumptions))

/-- 意味: 一覧 xs のうち rel が「該当する」とするものの中に、判定が「証明済み」のものが少なくとも 1 つあり、かつ該当するものの中に「反証済み」や「前提が矛盾」の判定が 1 つも無い、という条件。

例: ある命題の証拠が 2 件あり、1 件が証明済みでもう 1 件が時間切れなら成り立つ。もう 1 件が反証済みなら成り立たない。 -/
def ProvedNoConflict {α : Type} (xs : List α) (rel : α → Bool) (v : α → Verdict) : Prop :=
  (∃ x ∈ xs, rel x = true ∧ v x = .proved) ∧
  (∀ x ∈ xs, rel x = true → v x ≠ .refuted ∧ v x ≠ .invalidAssumptions)

theorem provedNoConflict_iff {α : Type} (xs : List α) (rel : α → Bool) (v : α → Verdict) :
    provedNoConflict xs rel v = true ↔ ProvedNoConflict xs rel v := by
  unfold provedNoConflict ProvedNoConflict
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true', bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x hx hr => ?_⟩
    rcases h2 x hx with h | h
    · simp [hr] at h
    · exact h
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x hx => ?_⟩
    by_cases hr : rel x = true
    · exact Or.inr (h2 x hx hr)
    · exact Or.inl (by simpa using hr)

/-! ## Request -/

/-- 意味: 要件検証の依頼。対象テーブル、現在の仕様の識別情報、実装の識別情報、依存閉包の順序、証拠をまとめたもの。検証する命題は、仕様の命題そのもの全部である。

例: 対象テーブル `sales_daily` について、現在の仕様と実装の版 v12 を指定し、命題ごとの証拠を添えた依頼。 -/
structure Request where
  /-- 意味: 検証の対象とする最終テーブル（またはビュー）の名前。

  例: `sales_daily`。 -/
  target : String
  /-- 意味: 検証する現在の仕様の識別情報。対象テーブル、仕様の本文の識別子、検証すべき命題、明示された前提を持つ。 -/
  spec : SpecIdentity
  /-- 意味: 検証する実装の識別情報。実装の版とツールの版を持つ。 -/
  impl : ImplIdentity
  /-- 意味: 実装の版の依存閉包（対象テーブルが依存するノード全体）のノード名を、依存の順に並べた一覧。閉包の検査に使う。

  例: `stg_orders`、`int_sales`、`sales_daily` の順。 -/
  closureOrder : List String
  /-- 意味: 命題ごとの証拠（証明、反例など）の一覧。 -/
  evidence : List ProofEvidence
  deriving DecidableEq, Repr

/-! ### Provenance of the evidence

Two different checks, kept apart:

* **Is the proof valid?** Decided only by re-running the checkers on the artifact for the
  *generated* goal (`evidenceVerdict`). The goal fixes the implementation version,
  statement and assumptions. The recorded binding is not read
  (`verdict_ignores_binding`).
* **Does the evidence belong to this run?** Decided by the recorded binding
  (`BindingsValid`): the digest of the specification given as input and the tool
  versions of the implementation identity.

Evidence with a provenance that does not belong to the run is not ignored: the request is
rejected. The same holds for evidence that is declared for a proposition the specification
does not have (`EvidenceMatched`): no goal is generated for it, so no checker is run on
it, and its correspondence to the current specification cannot be confirmed. A request
that carries such evidence is not usable as it is; the evidence is listed in the report
(`Report.unmatched`). No evidence is carried over from an earlier run on the strength of its record:
whatever is submitted is checked against the goal generated now. The binding is a
*record* written by whoever produced the evidence. If only the record is rewritten to
satisfy these conditions, the verification cannot tell — and need not for soundness:
acceptance still implies a valid proof of the generated goal (`rebinding_cannot_forge` in
`Flowtract.Rejections`). What a rewritten record loses is the truth of the provenance
report. -/

/-- 意味: 依頼に添えられた証拠の来歴の記録が、どれもこの依頼のものかを計算する。依頼の仕様の本文の識別子とツールの版から作った来歴と一致すること。

例: 別の仕様の本文に対して作られた証拠が混じっていれば false。 -/
def bindingsOk (r : Request) : Bool :=
  r.evidence.all (fun e => e.binding == genBinding r.spec r.impl)

/-- 意味: 依頼に添えられた証拠の来歴の記録が、どれもこの依頼のものである、という条件。`bindingsOk` が計算する内容と同じ。

例: 証拠がすべて、依頼の仕様の本文とツールの版に対して作られている依頼。 -/
def BindingsValid (r : Request) : Prop :=
  ∀ e ∈ r.evidence, e.binding = genBinding r.spec r.impl

/-- 変数:
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem bindingsOk_iff (r : Request) : bindingsOk r = true ↔ BindingsValid r := by
  simp [bindingsOk, BindingsValid, List.all_eq_true]

/-- 意味: 依頼に添えられた証拠が、どれも仕様の命題のどれかに対応するかを計算する。証拠が申告する
命題の識別（要件 ID と保証の種類）を持つ命題が、仕様にあること。

例: 仕様の命題が REQ-SALES-01 の事後条件だけなのに、「ZZ」の事後条件への証拠が添えられていれば false。 -/
def evidenceMatchedOk (r : Request) : Bool :=
  r.evidence.all fun e => r.spec.propositions.any fun p => e.key == p.key

/-- 意味: 依頼に添えられた証拠が、どれも仕様の命題のどれかに対応する、という条件。
`evidenceMatchedOk` が計算する内容と同じ。どの命題にも対応しない証拠には、検査する証明目標が
無く、現在の仕様との対応を確かめられないので、そのような証拠を含む依頼は成立しない。

例: 証拠がすべて、仕様にある命題の識別を申告している依頼。 -/
def EvidenceMatched (r : Request) : Prop :=
  ∀ e ∈ r.evidence, ∃ p ∈ r.spec.propositions, e.key = p.key

/-- 変数:
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem evidenceMatchedOk_iff (r : Request) : evidenceMatchedOk r = true ↔ EvidenceMatched r := by
  simp [evidenceMatchedOk, EvidenceMatched, List.all_eq_true, List.any_eq_true]

/-! ### A version is checked and its execution configuration supported -/

/-- 意味: 依存グラフ g のノード n が、対応している種類（table、view、incremental）かを計算する。グラフに無いノードは false。incremental のノードの更新方式に意味が定められているかどうかは、ここではなく `closureStatus` が見る。

例: operation のノードは false。コンパイル結果に `snapshot` と書かれた「その他」の種別のノードも false。 -/
def supportedKind (g : Dependency.Graph) (n : String) : Bool :=
  match g.find? n with
  | some nd => nd.kind == .table || nd.kind == .view || nd.kind == .incremental
  | none => false

/-- A node of a kind the adapter does not know is never of a supported kind, whatever name
the artifact gives the kind.

変数:
* `g` — コンパイル済み成果物から読んだ依存グラフ。例: stg_orders、int_sales、sales_daily とその依存関係
* `n` — グラフのノードの名前。例: int_sales
* `nd` — グラフの中でその名前を持つノード。例: 種別が「その他」のノード int_sales
* `k` — コンパイル結果に書かれている種別の名前。例: "snapshot" -/
theorem other_kind_unsupported (g : Dependency.Graph) (n : String) (nd : Dependency.Node)
    (k : String) (hf : g.find? n = some nd) (hk : nd.kind = .other k) :
    supportedKind g n = false := by
  simp [supportedKind, hf, hk]

/-- The resolved definition of a node agrees with the dependency graph. The semantics of
a node is given by its resolved definition alone (`versionSem`), the dependency closure by
the graph alone; this check ties the two together. The query that creates the table reads
a declared dependency. The node has an incremental part exactly if its kind is
incremental; the incremental query reads a declared dependency, or the node's own table —
its state before the run — and then only if the graph records that reference in the
incremental query; a merge has at least one key. A node whose compiled definition does
not resolve passes here and is reported by `closureStatus`.

意味: 依存グラフ g のノード n について、解決して得たノードの定義が依存グラフと合っているかを計算する。作成のクエリが読むテーブルが宣言された依存先の一つであること。増分実行のための宣言があるのは種別が incremental のときで、かつそのときに限ること。増分クエリが読むテーブルは、宣言された依存先の一つか、自分自身（更新前の状態）であり、自分自身を読むのは、依存グラフが増分クエリの中の自分自身への参照を記録しているときに限ること。方式が「キーによる更新と追加」ならキーが 1 つ以上あること。グラフに無いノードは false。定義が解決できないノードはここでは true とし、解決できないことは `closureStatus` が扱う。

例: `mart.sales` の依存先が `stg.orders` だけなのに、解決したクエリが `hidden.t` を読むなら false。種別が table なのに増分クエリがあれば false。キーの無い「キーによる更新と追加」は false。 -/
def readsDeclared (g : Dependency.Graph) (resolve : Digest → Option (NodeProgram Query))
    (n : String) : Bool :=
  match g.find? n with
  | some nd =>
    match resolve nd.sqlDigest with
    | some P =>
      nd.declaredDeps.contains P.create.source &&
      match P.incremental with
      | none => nd.kind != .incremental
      | some inc =>
        nd.kind == .incremental && inc.method != .mergeByKey [] &&
        if inc.query.source = n then
          (nd.incrementalRefs.getD []).any fun r => g.resolve r == some n
        else nd.declaredDeps.contains inc.query.source
    | none => true
  | none => false

/-- 意味: 実装の版 v が検査済みで、その実行設定が対応範囲内かを計算する。依存グラフと実行設定が読めること、order が target の依存閉包の正しい並びであること、その閉包の識別子が v の記録と一致すること、設定と v の意味論の版が一致し対応済みの版であること、書込みが不可分であること、SQL の方言と実行エンジンが対応済みのものであること、全ノードが対応する種類であること、各ノードの解決済みの定義が依存グラフと合っていること（`readsDeclared`）、のすべてが必要。

例: 閉包の中に operation のノードが 1 つでもあれば false。方言が "googlesql" でなければ false。 -/
def versionOk (c : Checkers) (target : String) (v : VersionIdentity) (order : List String) :
    Bool :=
  match c.graph v.compiledArtifact, c.config v.configuration with
  | some g, some cfg =>
    Dependency.checkClosure g target order && Dependency.closureIdentity g order == some v.closure &&
      cfg.semanticsVersion == v.semanticsVersion && v.semanticsVersion == supportedSemantics &&
      cfg.atomicWrites && cfg.dialect == supportedDialect && cfg.engine == supportedEngine &&
      order.all (supportedKind g) && order.all (readsDeclared g c.resolve)
  | _, _ => false

/-- 意味: 実装の版 v が検査済みで、その実行設定が対応範囲内である、という条件。依存グラフと実行設定が読め、order が target の依存閉包の正しい並びで、その閉包の識別子が v の記録と一致し、設定と v の意味論の版が一致して対応済みの版であり、書込みが不可分で、SQL の方言と実行エンジンが対応済みのもので、全ノードが対応する種類であり、各ノードの解決済みの定義が依存グラフと合っていること（`readsDeclared`）。`versionOk` が計算する内容と同じ。

例: `sales_daily` の閉包 3 ノードがすべて table で、意味論の版が "flowtract-sem-0.6"、書込みが不可分、方言が "googlesql"、エンジンが "bigquery" の版。 -/
def VersionValid (c : Checkers) (target : String) (v : VersionIdentity) (order : List String) :
    Prop :=
  ∃ g cfg, c.graph v.compiledArtifact = some g ∧ c.config v.configuration = some cfg ∧
    Dependency.checkClosure g target order = true ∧
    Dependency.closureIdentity g order = some v.closure ∧
    cfg.semanticsVersion = v.semanticsVersion ∧ v.semanticsVersion = supportedSemantics ∧
    cfg.atomicWrites = true ∧ cfg.dialect = supportedDialect ∧ cfg.engine = supportedEngine ∧
    (∀ n ∈ order, supportedKind g n = true) ∧ ∀ n ∈ order, readsDeclared g c.resolve n = true

/-- 変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `target` — 検証の対象とする最終テーブルの名前。例: sales_daily
* `v` — 検査する実装の版。例: 実装の版 v12
* `order` — その版の依存閉包のノード名を依存の順に並べた一覧。例: stg_orders、sales_daily の順 -/
theorem versionOk_iff (c : Checkers) (target : String) (v : VersionIdentity)
    (order : List String) : versionOk c target v order = true ↔ VersionValid c target v order := by
  unfold versionOk VersionValid
  cases hg : c.graph v.compiledArtifact <;> cases hc : c.config v.configuration <;>
    simp [List.all_eq_true, and_assoc]

/-- The part of `versionOk` that is about the identity of the input: the compiled graph
and the execution configuration can be read, the given order is the checked dependency
closure of the target, its identity is the recorded one, the configuration and the
identity name the same semantics version, and the resolved definition of every node agrees
with the dependency graph (`readsDeclared`): its queries read declared dependencies, an
incremental query possibly the node's own table, and the declaration of the update is
consistent.

意味: 実装の版 `v` の入力が使えるかを計算する。依存グラフと実行設定が読めること、`order` が
`target` の依存閉包の正しい並びであること、その閉包の識別子が `v` の記録と一致すること、設定と
`v` が同じ意味論の版を指していること、各ノードの解決済みの定義が依存グラフと合っていること
（クエリが読むテーブルが宣言された依存先であること。増分クエリは自分のテーブルの更新前の
状態を読んでもよい。増分更新の宣言に不整合が無いこと）。対応範囲内かどうかは含まない（それは
`environmentOk` と `closureStatus`）。

例: コンパイル成果物から依存グラフを読めなければ false。依存グラフに無いテーブルを読むクエリが
あれば false。増分クエリが自分のテーブルを読むのに、依存グラフにその参照が無ければ false。
キーの無い「キーによる更新と追加」も false。 -/
def identityOk (c : Checkers) (target : String) (v : VersionIdentity) (order : List String) :
    Bool :=
  match c.graph v.compiledArtifact, c.config v.configuration with
  | some g, some cfg =>
    Dependency.checkClosure g target order && Dependency.closureIdentity g order == some v.closure &&
      cfg.semanticsVersion == v.semanticsVersion && order.all (readsDeclared g c.resolve)
  | _, _ => false

/-- The part of `versionOk` that is about the supported range: the semantics version,
atomic writes, the SQL dialect, the execution engine and the node kinds.

意味: 実装の版 `v` の実行環境が対応範囲内かを計算する。意味論の版が対応済みの版であること、
書込みが不可分であること、SQL の方言と実行エンジンが対応済みのものであること、全ノードが対応
する種類（table、view、incremental）であること。依存グラフか実行設定が読めなければ false。
incremental のノードの更新方式に意味が定められていること（追加、キーによる更新と追加）は、
`closureStatus` が見る。

例: 閉包の中に operation のノードが一つでもあれば false。 -/
def environmentOk (c : Checkers) (v : VersionIdentity) (order : List String) : Bool :=
  match c.graph v.compiledArtifact, c.config v.configuration with
  | some g, some cfg =>
    v.semanticsVersion == supportedSemantics && cfg.atomicWrites &&
      cfg.dialect == supportedDialect && cfg.engine == supportedEngine &&
      order.all (supportedKind g)
  | _, _ => false

/-- The check of a version is exactly the check of its identity together with the check
of its execution environment.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `target` — 検証の対象とする最終テーブルの名前。例: sales_daily
* `v` — 検査する実装の版。例: 実装の版 v12
* `order` — その版の依存閉包のノード名を依存の順に並べた一覧。例: stg_orders、sales_daily の順 -/
theorem versionOk_split (c : Checkers) (target : String) (v : VersionIdentity)
    (order : List String) :
    versionOk c target v order = (identityOk c target v order && environmentOk c v order) := by
  unfold versionOk identityOk environmentOk
  cases c.graph v.compiledArtifact <;> cases c.config v.configuration <;>
    simp [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

/-! ### Type / interface checks against the stated library -/

/-- Schema of the target table of a version: the column types that typing the whole
closure against the catalog of the compiled artifact gives the target node. `none` if the
closure does not resolve, is not well typed, or does not produce the target.

意味: 実装の版 v の依存閉包全体を型付けして得られる、対象テーブルの列の型の並び。閉包が解決できない、型が合わない、対象テーブルを作らない、のいずれかなら結果は無い。

例: `sales_daily` について、列 2 つ分の型の並び。 -/
def targetSchema (c : Checkers) (v : VersionIdentity) (target : String) : Option Schema :=
  (pipelineNodes c.resolve v.closure).bind fun ns =>
    (typeDag c.registry (c.catalog v.compiledArtifact) ns).bind fun cat => cat target

/-- The requirement is about the target, and the columns it declares — number **and
types**, in order — are the schema of the target. -/
def reqTypeOk (c : Checkers) (r : Request) (p : PropSpec) : Bool :=
  match c.lib.req p.statement with
  | some rd => rd.target == r.spec.target &&
      targetSchema c r.impl.version r.spec.target == some rd.columns
  | none => false

def ReqTypeValid (c : Checkers) (r : Request) (p : PropSpec) : Prop :=
  ∃ rd, c.lib.req p.statement = some rd ∧ rd.target = r.spec.target ∧
    targetSchema c r.impl.version r.spec.target = some rd.columns

theorem reqTypeOk_iff (c : Checkers) (r : Request) (p : PropSpec) :
    reqTypeOk c r p = true ↔ ReqTypeValid c r p := by
  unfold reqTypeOk ReqTypeValid
  cases c.lib.req p.statement <;> simp

/-- 意味: 仕様の命題のすべてについて、その文が要件ライブラリに定義され、依頼の対象テーブルについてのものであり、宣言した列（数、型、順序）が実装の対象テーブルのスキーマと一致すること、および明示された前提がすべてライブラリに定義されていることを計算する。

例: 要件が 3 列を宣言しているのに実装の対象テーブルが 2 列なら false。 -/
def typesOk (c : Checkers) (r : Request) : Bool :=
  r.spec.propositions.all (reqTypeOk c r) && r.spec.allAssumptions.all fun a => (c.lib.assume a).isSome

def TypesValid (c : Checkers) (r : Request) : Prop :=
  (∀ p ∈ r.spec.propositions, ReqTypeValid c r p) ∧
  ∀ a ∈ r.spec.allAssumptions, ∃ d, c.lib.assume a = some d

theorem typesOk_iff (c : Checkers) (r : Request) : typesOk c r = true ↔ TypesValid c r := by
  simp [typesOk, TypesValid, List.all_eq_true, reqTypeOk_iff, Option.isSome_iff_exists]

/-! ### Whole-closure support

For constructs without formal semantics the source semantics is a deliberate
over-approximation (every outcome is permitted). A weak statement can be provable about
such a semantics, so a kernel-checked proof alone must never establish a verification:
the whole dependency closure of the verified version must resolve, have update methods
with a formal meaning, lower and be well typed. "Cannot be translated" (`ClosureStatus`, verdict UNSUPPORTED) is thereby kept
apart from "cannot be proved" (verdict UNKNOWN). -/

inductive ClosureStatus where
  /-- 意味: 依存閉包の全ノードが解決でき、更新方式に意味が定められており、変換でき、型が合っている状態。 -/
  | supported
  /-- Some node's compiled SQL does not resolve.

  意味: 依存閉包のどれかのノードのコンパイル済み SQL が解決できない状態。 -/
  | unresolved
  /-- Some node does not lower: an order-dependent query or a call without a usable
  registry entry for its resolved signature.

  意味: どれかのノードが変換できない状態。順序に依存するクエリ、または解決されたシグネチャに使える登録簿の項目が無い関数呼出しがある。 -/
  | notLowerable
  /-- Some node is not well typed with respect to the catalog; for an incremental node
  also: the incremental query does not give the columns of the creation query, or a merge
  key is not a column. -/
  | illTyped
  /-- Some incremental node has an update method without a formal meaning
  (`Pipeline.UpdateMethod.other`).

  意味: どれかの増分更新のノードの更新方式に、意味が定められていない状態（追加、キーによる更新と追加のどちらでもない）。例: dbt の `insert_overwrite`。 -/
  | unsupportedUpdate
  deriving DecidableEq, Repr

/-- 意味: 実装の版 v の依存閉包が翻訳できるかどうかの状態を求める。定義が解決できなければ unresolved、意味の定められていない更新方式のノードがあれば unsupportedUpdate、変換できなければ notLowerable、カタログに対して型が合わなければ illTyped、どれでもなければ supported。

例: 閉包のどこかに ORDER BY や LIMIT に依存するクエリがあれば notLowerable。更新方式が `insert_overwrite` の増分更新のノードがあれば unsupportedUpdate。 -/
def closureStatus (c : Checkers) (v : VersionIdentity) : ClosureStatus :=
  match pipelineNodes c.resolve v.closure with
  | none => .unresolved
  | some ns =>
    if ns.all (fun np => np.2.methodSupported) = false then .unsupportedUpdate
    else if (lowerDag c.registry ns).isNone then .notLowerable
    else if (typeDag c.registry (c.catalog v.compiledArtifact) ns).isNone then .illTyped
    else .supported

theorem closureStatus_supported_iff (c : Checkers) (v : VersionIdentity) :
    closureStatus c v = .supported ↔
      ∃ ns plans cat, pipelineNodes c.resolve v.closure = some ns ∧
        lowerDag c.registry ns = some plans ∧
        typeDag c.registry (c.catalog v.compiledArtifact) ns = some cat ∧
        ∀ np ∈ ns, np.2.methodSupported = true := by
  unfold closureStatus
  cases hns : pipelineNodes c.resolve v.closure with
  | none => simp
  | some ns =>
    by_cases hm : ns.all (fun np => np.2.methodSupported) = false
    · simp only [hm, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨ns', _, _, hns', _, _, hall⟩
      cases hns'
      rw [List.all_eq_true.2 hall] at hm
      cases hm
    · have hm' : ns.all (fun np => np.2.methodSupported) = true := by simpa using hm
      have hall : ∀ np ∈ ns, np.2.methodSupported = true := List.all_eq_true.1 hm'
      cases hl : lowerDag c.registry ns with
      | none => simp [hm', hl]
      | some plans =>
        cases ht : typeDag c.registry (c.catalog v.compiledArtifact) ns with
        | none => simp [hm', hl, ht]
        | some cat =>
          refine ⟨fun _ => ⟨ns, plans, cat, rfl, by first | exact hl | rfl,
            by first | exact ht | rfl, hall⟩, fun _ => by simp [hm', hl, ht]⟩

/-- An update method without a formal meaning anywhere in the closure gives the status
"unsupported update method".

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `v` — 実装の版。例: 実装の版 v12
* `ns` — その版の依存閉包を解決して得たノードの一覧（ノード名とノードの定義の組）。例: stg_orders と sales_daily の 2 ノードとそれぞれの定義
* `np` — その一覧の中のノード 1 つ。例: 更新方式が `insert_overwrite` の増分更新のノード sales_daily -/
theorem closureStatus_unsupportedUpdate (c : Checkers) (v : VersionIdentity)
    (ns : List (String × NodeProgram Query)) (hns : pipelineNodes c.resolve v.closure = some ns)
    (np : String × NodeProgram Query) (hm : np ∈ ns) (hu : np.2.methodSupported = false) :
    closureStatus c v = .unsupportedUpdate := by
  unfold closureStatus
  have : ns.all (fun np => np.2.methodSupported) = false := by
    cases h : ns.all (fun np => np.2.methodSupported) with
    | false => rfl
    | true =>
      rw [List.all_eq_true.1 h np hm] at hu
      cases hu
  simp [hns, this]

/-- Whether the verification of one proposition takes place inside the formalized
semantics. A proof or a counterexample says something about the implementation only if
the implementation version is the checked closure of the compiled artifact, its execution
environment is supported, the whole closure translates, and the statement of the
proposition is defined for the target with the target's columns. `none` when all of this
holds; otherwise the reason why the proposition is not proved, whatever evidence exists.

意味: 命題 1 つの検査が、形式化された意味論の中で行われるかどうか。実装の版の入力が使えない（依存グラフや実行設定が読めない、依存閉包が成果物のものと一致しない）なら「入力が使えない」、実行環境が対応範囲外か依存閉包が翻訳できない（意味の定められていない更新方式を含む）なら「未対応」、命題の文が要件ライブラリに定義されていないか対象テーブルとその列の型に合わないなら「入力が使えない」。どれにも当たらなければ「なし」で、そのときだけ証拠の判定が命題の結果になる。

例: 書込みが不可分でない実行設定なら「未対応」。依存閉包の記録がコンパイル済み成果物の依存グラフと一致しなければ「入力が使えない」。 -/
def propositionPrecheck (c : Checkers) (r : Request) (p : PropSpec) : Option NotProvedReason :=
  if identityOk c r.spec.target r.impl.version r.closureOrder = false then some .unusableInput
  else if environmentOk c r.impl.version r.closureOrder = false then some .unsupported
  else if closureStatus c r.impl.version ≠ .supported then some .unsupported
  else if reqTypeOk c r p = false then some .unusableInput
  else none

/-- The precheck passes exactly when the implementation version is checked and supported, the
closure translates, and the statement is defined and typed for the target.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 要件の命題 1 つ。例: 「売上金額は負にならない」という命題 -/
theorem propositionPrecheck_none_iff (c : Checkers) (r : Request) (p : PropSpec) :
    propositionPrecheck c r p = none ↔
      VersionValid c r.spec.target r.impl.version r.closureOrder ∧
      closureStatus c r.impl.version = .supported ∧ ReqTypeValid c r p := by
  rw [← versionOk_iff, versionOk_split, ← reqTypeOk_iff]
  unfold propositionPrecheck
  cases identityOk c r.spec.target r.impl.version r.closureOrder <;>
    cases environmentOk c r.impl.version r.closureOrder <;>
    cases reqTypeOk c r p <;>
    by_cases hs : closureStatus c r.impl.version = .supported <;> simp [hs]

/-- The verdict reported for one piece of evidence of a proposition: the verdict of the
evidence only if the verification of the proposition takes place inside the formalized
semantics (`propositionPrecheck`); otherwise UNSUPPORTED (execution environment or closure
outside the supported range) or ERROR (unusable implementation identity, statement not
defined or not typed for the target), whatever evidence exists.

意味: 要件の命題 1 つと証拠 1 件について報告する判定。実装の版が検査済みで対応範囲内にあり、依存閉包が翻訳でき、命題の文が対象テーブルに合うときだけ、証拠の判定（`evidenceVerdict`）そのもの。実行環境か依存閉包が対応範囲外なら、証拠が何であっても「未対応」。実装の版の入力が使えないか、命題の文が対象テーブルに合わないなら、証拠が何であっても「エラー」。

例: 閉包に未対応の関数呼出しがあれば、証明が添えられていても「未対応」。更新方式が「追加」か「キーによる更新と追加」の増分更新のノードを含む閉包は、ほかの条件を満たせば、証拠の判定がそのまま結果になる。更新方式に意味が定められていない（例: `insert_overwrite`）増分更新のノードを含む閉包についての証明は「未対応」。増分更新の宣言に不整合がある（増分クエリが自分のテーブルを読むのに依存グラフにその参照が無い、キーの無い「キーによる更新と追加」、種別が incremental でないのに増分クエリがある）なら、定義と依存の照合（`readsDeclared`）に通らないので、実装の版の入力が使えないとして「エラー」になる。 -/
def requirementVerdict (c : Checkers) (r : Request) (p : PropSpec) (e : ProofEvidence) : Verdict :=
  match propositionPrecheck c r p with
  | none => evidenceVerdict c r.spec r.impl.version p e
  | some .unsupported => .unsupported
  | some _ => .error

/-- Outside the supported range the verdict is UNSUPPORTED — never PROVED, and never
UNKNOWN ("the proof was not found").

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 要件の命題 1 つ。例: 「売上金額は負にならない」という命題
* `e` — その命題についての証拠 1 件。例: カーネルの検査を通る証明を添えた証拠 -/
theorem requirementVerdict_unsupported (c : Checkers) (r : Request) (p : PropSpec)
    (e : ProofEvidence) (hid : identityOk c r.spec.target r.impl.version r.closureOrder = true)
    (h : environmentOk c r.impl.version r.closureOrder = false ∨
      closureStatus c r.impl.version ≠ .supported) :
    requirementVerdict c r p e = .unsupported := by
  unfold requirementVerdict propositionPrecheck
  rcases h with h | h
  · simp [hid, h]
  · cases environmentOk c r.impl.version r.closureOrder <;> simp [hid, h]

/-- 変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 要件の命題 1 つ。例: 「売上金額は負にならない」という命題
* `e` — その命題についての証拠 1 件。例: カーネルの検査を通る証明を添えた証拠 -/
theorem requirementVerdict_checked (c : Checkers) (r : Request) (p : PropSpec)
    (e : ProofEvidence) (h : propositionPrecheck c r p = none) :
    requirementVerdict c r p e = evidenceVerdict c r.spec r.impl.version p e := by
  simp [requirementVerdict, h]

/-- **A piece of evidence is reported as PROVED or REFUTED only inside the formalized
semantics.** If the reported verdict is PROVED or REFUTED, then the implementation
version is checked and supported, the closure translates, the statement is defined and
typed for the target, and the verdict is the verdict of the evidence itself.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 要件の命題 1 つ。例: 「売上金額は負にならない」という命題
* `e` — その命題についての証拠 1 件。例: カーネルの検査を通る証明を添えた証拠 -/
theorem requirementVerdict_decisive (c : Checkers) (r : Request) (p : PropSpec)
    (e : ProofEvidence)
    (h : requirementVerdict c r p e = .proved ∨ requirementVerdict c r p e = .refuted) :
    propositionPrecheck c r p = none ∧
      requirementVerdict c r p e = evidenceVerdict c r.spec r.impl.version p e := by
  unfold requirementVerdict at h ⊢
  cases hg : propositionPrecheck c r p with
  | none => exact ⟨rfl, rfl⟩
  | some x => cases x <;> simp [hg] at h

/-- 変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 要件の命題 1 つ。例: 「売上金額は負にならない」という命題
* `x` — 検査が成り立たない理由。例: 「未対応」 -/
theorem propositionPrecheck_some (c : Checkers) (r : Request) (p : PropSpec) (x : NotProvedReason)
    (h : propositionPrecheck c r p = some x) : x = .unusableInput ∨ x = .unsupported := by
  unfold propositionPrecheck at h
  repeat' split at h
  all_goals first | (cases h; simp) | cases h

/-- **A validated counterexample inside the formalized semantics refutes the requirement
itself, not a missing definition.** If the verification of the proposition takes place
inside the formalized semantics and the evidence is REFUTED, then (checkers sound) the
statement is defined in the library, the implementation version has a semantics, and the
requirement — partial correctness for a postcondition, total success for a success
guarantee — does not hold of that semantics under the stated assumptions.

変数:
* `E` — 信頼される翻訳（コンパイル済み SQL と要件ライブラリが表す意味）。例: 要件の文の識別子を「売上金額は負にならない」という条件に対応づける翻訳
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 要件の命題 1 つ。例: 「売上金額は負にならない」という命題
* `e` — その命題についての証拠 1 件。例: 確認済みの反例を添えた証拠
* `rd` — 命題の文の定義（対象テーブル、列、満たすべき条件）。例: sales_daily の「売上金額は負にならない」の定義
* `sem` — 実装の版の、対象テーブルについての意味論。例: 依存閉包の SQL が定める入力と結果の関係 -/
theorem refuted_semantics (E : Elab) (c : Checkers) (hc : CheckersSound E c) {r : Request}
    {p : PropSpec} {e : ProofEvidence} (hpre : propositionPrecheck c r p = none)
    (h : evidenceVerdict c r.spec r.impl.version p e = .refuted) :
    ∃ rd sem, E.lib.req p.statement = some rd ∧ rd.target = r.spec.target ∧
      versionSem E r.impl.version r.spec.target = some sem ∧
      match p.kind with
      | .post => ¬ PartialCorrect sem ⟨asDenote E (r.spec.statedFor p), rd.post, false⟩
      | .success => ¬ TotalSuccess sem ⟨asDenote E (r.spec.statedFor p), rd.post, true⟩ := by
  obtain ⟨_, hsup, rd, hrd, htg, _⟩ := (propositionPrecheck_none_iff c r p).1 hpre
  obtain ⟨ns, _, _, hns, _, _, _⟩ := (closureStatus_supported_iff c r.impl.version).1 hsup
  obtain ⟨w, _, hw⟩ := observeWith_refuted h
  have hnd := hc.counterexample _ _ hw
  rw [hc.lib] at hrd
  rw [hc.resolve] at hns
  have hsem : versionSem E r.impl.version r.spec.target =
      some (dagSem (nodeSem (srcSem E.env)) ns r.spec.target) := by simp [versionSem, hns]
  refine ⟨rd, _, hrd, htg, hsem, ?_⟩
  cases hk : p.kind with
  | post =>
    intro hpc
    refine hnd ?_
    simp only [Goal.denote, genGoal, hk]
    exact ⟨rd, _, hrd, htg, hsem, hpc⟩
  | success =>
    intro hts
    refine hnd ?_
    simp only [Goal.denote, genGoal, hk]
    exact ⟨rd, _, hrd, htg, hsem, hts⟩

/-! ### Evidence of one proposition: the verdicts present, and conflicts -/

/-- 意味: 命題 `p` に出された証拠の中に、判定が `v` のものがあること。判定は、今回生成した証明
目標に対して検査器を実行し直して決めたもの（`evidenceVerdict`）である。

例: 要件 REQ-SALES-01 の事後条件に、検査を通った証明が一件出されていれば、判定「証明済み」について
成り立つ。 -/
def HasVerdict (c : Checkers) (r : Request) (p : PropSpec) (v : Verdict) : Prop :=
  ∃ e ∈ r.evidence, e.key = p.key ∧ evidenceVerdict c r.spec r.impl.version p e = v

instance (c : Checkers) (r : Request) (p : PropSpec) (v : Verdict) :
    Decidable (HasVerdict c r p v) :=
  inferInstanceAs (Decidable (∃ e ∈ r.evidence,
    e.key = p.key ∧ evidenceVerdict c r.spec r.impl.version p e = v))

/-- 意味: 証拠 `e` が、命題 `p` について「検査と監査を通り、明示された前提だけを使う証明」であるか
どうかを計算する。証拠が証明であり、申告した証明目標が、現在の仕様 `s` と実装の版 `v` から今回
生成した証明目標と一致し、カーネルの検査と依存の監査を通り、仕様が明示した前提だけを使っていれば
true。前提の充足可能性の証人が添えられているかどうか、前提の矛盾が示されているかどうかは見ない。
判定「証明済み」にはこれに加えて、明示された前提が同時に成り立ちうることの確認が要る
（`evidenceVerdict`、`proved_checkedProof`）。

例: 検査と監査を通り、明示された前提だけを使うが、充足可能性の証人の無い証明は true（判定は
「不明」）。仕様に無い前提 A9 を使う証明は false。別の実装の版の証明目標を申告した証明は false。 -/
def checkedProof (c : Checkers) (s : SpecIdentity) (v : VersionIdentity) (p : PropSpec)
    (e : ProofEvidence) : Bool :=
  (observeWith c (s.statedFor p) (genGoal s v p) e.goal e.artifact e.statedSat
    e.usedSat).checkedProof

/-- **「検査と監査を通り、明示された前提だけを使う証明」であるのは、証拠が証明であり、申告した
証明目標が今回生成した証明目標と一致し、カーネルの検査と監査を通り、使った前提がどれも明示された
前提であるとき、かつそのときに限る。** 充足可能性の証人や矛盾の証拠（`statedSat`、`usedSat`）は
条件に現れない。

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `s` — 検証する現在の仕様の識別情報。例: sales_daily の現在の仕様
* `v` — 検証する実装の版。例: 実装の版 v12
* `p` — 要件の命題 1 つ。例: 「売上金額は負にならない」という命題
* `e` — その命題についての証拠 1 件。例: カーネルの検査を通る証明を添えた証拠
* `prf` — 証拠に含まれる証明の識別子。例: 提出された証明ファイルの識別子
* `used` — 証明が使った前提の集合。例: 明示された前提 3 つのうち、証明が使った 2 つ -/
theorem checkedProof_iff (c : Checkers) (s : SpecIdentity) (v : VersionIdentity) (p : PropSpec)
    (e : ProofEvidence) :
    checkedProof c s v p e = true ↔
      ∃ prf used, e.artifact = .proof prf used ∧ e.goal = genGoal s v p used ∧
        c.kernel (genGoal s v p used) prf = true ∧ c.audit prf = true ∧
        withinStated (s.statedFor p) used = true := by
  unfold checkedProof
  cases ha : e.artifact with
  | proof prf used =>
    simp [observeWith, Observation.checkedProof, and_assoc]
  | counterexample w => simp [observeWith, Observation.checkedProof]
  | timeout | exhausted | unsupported | toolFailure =>
    simp [observeWith, Observation.checkedProof]

/-- **充足可能性の証人の有無は、「検査と監査を通り、明示された前提だけを使う証明」であるかどうかを
変えない。** 証拠に添える充足可能性の証人や矛盾の証拠を差し替えても、結果は同じである。

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `s` — 検証する現在の仕様の識別情報。例: sales_daily の現在の仕様
* `v` — 検証する実装の版。例: 実装の版 v12
* `p` — 要件の命題 1 つ。例: 「売上金額は負にならない」という命題
* `e` — その命題についての証拠 1 件。例: カーネルの検査を通る証明を添えた証拠
* `a` — 明示された前提についての、別の充足可能性の成果物。例: 「なし」
* `u` — 証明が使った前提についての、別の充足可能性の成果物。例: 矛盾の証明 -/
theorem checkedProof_ignores_sat (c : Checkers) (s : SpecIdentity) (v : VersionIdentity)
    (p : PropSpec) (e : ProofEvidence) (a u : SatArtifact) :
    checkedProof c s v p { e with statedSat := a, usedSat := u } = checkedProof c s v p e := by
  unfold checkedProof
  cases e.artifact <;> rfl

/-- **判定「証明済み」の証拠は、検査と監査を通り、明示された前提だけを使う証明である。**

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `s` — 検証する現在の仕様の識別情報。例: sales_daily の現在の仕様
* `v` — 検証する実装の版。例: 実装の版 v12
* `p` — 要件の命題 1 つ。例: 「売上金額は負にならない」という命題
* `e` — その命題についての証拠 1 件。例: カーネルの検査を通る証明を添えた証拠 -/
theorem proved_checkedProof (c : Checkers) {s : SpecIdentity} {v : VersionIdentity}
    {p : PropSpec} {e : ProofEvidence} (h : evidenceVerdict c s v p e = .proved) :
    checkedProof c s v p e = true :=
  classify_proved_checkedProof _ h

/-- **検査と監査を通り、明示された前提だけを使う証明の判定は、「証明済み」「不明」「前提が矛盾」の
どれかである。** 充足可能性の確認が無ければ「不明」であり、「証明済み」にはならない: 通常の
証明成立に要る充足可能性の検査は変わらない。

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `s` — 検証する現在の仕様の識別情報。例: sales_daily の現在の仕様
* `v` — 検証する実装の版。例: 実装の版 v12
* `p` — 要件の命題 1 つ。例: 「売上金額は負にならない」という命題
* `e` — その命題についての証拠 1 件。例: 充足可能性の証人の無い証明を添えた証拠 -/
theorem checkedProof_verdicts (c : Checkers) {s : SpecIdentity} {v : VersionIdentity}
    {p : PropSpec} {e : ProofEvidence} (h : checkedProof c s v p e = true) :
    evidenceVerdict c s v p e = .proved ∨ evidenceVerdict c s v p e = .unknown ∨
      evidenceVerdict c s v p e = .invalidAssumptions :=
  checkedProof_verdict _ h

/-- **検査と監査を通り、明示された前提だけを使う証明があれば、生成された証明目標は、明示された
前提のもとで成り立つ**（検査器が健全なとき）。前提が同時に成り立ちうるかどうかは、ここからは
分からない: それは充足可能性の証人が示すことである（`proved_semantics`）。

変数:
* `E` — 信頼される翻訳（コンパイル済み SQL と要件ライブラリが表す意味）。例: 要件の文の識別子を「売上金額は負にならない」という条件に対応づける翻訳
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `s` — 検証する現在の仕様の識別情報。例: sales_daily の現在の仕様
* `v` — 検証する実装の版。例: 実装の版 v12
* `p` — 要件の命題 1 つ。例: 「売上金額は負にならない」という命題
* `e` — その命題についての証拠 1 件。例: カーネルの検査を通る証明を添えた証拠 -/
theorem checkedProof_semantics (E : Elab) (c : Checkers) (hc : CheckersSound E c)
    {s : SpecIdentity} {v : VersionIdentity} {p : PropSpec} {e : ProofEvidence}
    (h : checkedProof c s v p e = true) :
    (genGoal s v p (s.statedFor p)).denote E := by
  obtain ⟨prf, used, _, _, hk, hau, hw⟩ := (checkedProof_iff c s v p e).1 h
  exact denote_weaken E _ _ (withinStated_sub hw) (hc.kernel _ _ hk hau)

/-- **検査と監査を通り、明示された前提だけを使う証明と、確認済みの反例が、同じ命題・同じ実装の版・
同じ明示された前提について両方あるなら、検査器の一式は、どの翻訳に対しても健全ではない。**
証明に充足可能性の証人が添えられているかどうか、明示された前提の矛盾が示されているかどうかには
依らない。

変数:
* `E` — 信頼される翻訳（コンパイル済み SQL と要件ライブラリが表す意味）。例: 要件の文の識別子を「売上金額は負にならない」という条件に対応づける翻訳
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `s` — 検証する現在の仕様の識別情報。例: sales_daily の現在の仕様
* `v` — 検証する実装の版。例: 実装の版 v12
* `p` — 要件の命題 1 つ。例: 「売上金額は負にならない」という命題
* `e₁` — 検査と監査を通り、明示された前提だけを使う証明を添えた証拠。例: 充足可能性の証人の無い証明
* `e₂` — 確認済みの反例を添えた証拠。例: 負の売上金額の行ができる入力 -/
theorem checkedProof_conflict_unsound (E : Elab) (c : Checkers) {s : SpecIdentity}
    {v : VersionIdentity} {p : PropSpec} {e₁ e₂ : ProofEvidence}
    (h₁ : checkedProof c s v p e₁ = true) (h₂ : evidenceVerdict c s v p e₂ = .refuted) :
    ¬ CheckersSound E c := by
  intro hc
  obtain ⟨w, _, hw⟩ := observeWith_refuted h₂
  exact hc.counterexample _ _ hw (checkedProof_semantics E c hc h₁)

/-- 意味: 命題 `p` に出された証拠の中に、検査と監査を通り、明示された前提だけを使う証明があること
（`checkedProof`）。現在の仕様と実装の版から今回生成した証明目標に対して検査器を実行し直して
決める。充足可能性の証人の有無は見ない。

例: 要件 REQ-SALES-01 の事後条件に、検査と監査を通り、明示された前提だけを使う証明が一件出されて
いれば成り立つ。その証明に充足可能性の証人が無くても成り立つ。 -/
def HasCheckedProof (c : Checkers) (r : Request) (p : PropSpec) : Prop :=
  ∃ e ∈ r.evidence, e.key = p.key ∧ checkedProof c r.spec r.impl.version p e = true

instance (c : Checkers) (r : Request) (p : PropSpec) : Decidable (HasCheckedProof c r p) :=
  inferInstanceAs (Decidable (∃ e ∈ r.evidence,
    e.key = p.key ∧ checkedProof c r.spec r.impl.version p e = true))

/-- 変数:
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 要件の命題。例: 要件 REQ-SALES-01 の事後条件 -/
theorem hasVerdict_proved_checkedProof (c : Checkers) (r : Request) (p : PropSpec)
    (h : HasVerdict c r p .proved) : HasCheckedProof c r p := by
  obtain ⟨e, he, hk, hv⟩ := h
  exact ⟨e, he, hk, proved_checkedProof c hv⟩

/-- A proposition for which the checkers contradict each other: its verification takes
place inside the formalized semantics, and both a proof — one that passes the kernel check
and the audit for the generated goal and uses only stated assumptions (`checkedProof`) —
and a counterexample of the generated goal — the same formal model, the same proposition,
the same stated assumptions — were accepted. Whether the proof comes with a satisfiability
witness for the stated assumptions, or with a shown contradiction of them, does not change
this (owner decision 2026-12-12, fourth directive): the ordinary verdict PROVED still
requires the witness (`classify`), the anomaly does not. With sound checkers this cannot
happen (`hasConflict_unsound`): it is a technical anomaly of the verification mechanism,
not a result about the requirement.

The row precheck is part of the definition because "valid" evidence exists only inside
the formalized semantics: without a checked, supported implementation version and a
statement that fits the target, no proof and no counterexample is valid
(`requirementVerdict_decisive`), so there is nothing that could conflict.

意味: 命題 `p` について、検査器の答えどうしが矛盾していること。その命題の検査が形式化された
意味論の中で行え（実装の版が検査済みで対応範囲内、依存閉包が翻訳でき、文が対象テーブルに合う）、
同じ形式モデル・同じ命題・同じ明示された前提について、検査と監査を通り明示された前提だけを使う
証明と、確認済みの反例の両方が出されている。証明に充足可能性の証人が添えられているかどうか、
明示された前提の矛盾が示されているかどうかは問わない。検査器が健全ならこれは起こらない。検証の
仕組みの技術的な異常であり、命題が成り立つとも成り立たないとも結論しない。検査が形式化された
意味論の中で行えない命題には、有効な証明も有効な反例も無いので、矛盾も無い。仕様に無い前提を使う
証明は「明示された前提だけを使う証明」ではないので、反例と並んでも矛盾にはならない。

例: 要件 REQ-SALES-01 の事後条件に、検査と監査を通り明示された前提だけを使う証明が一件（充足
可能性の証人は無い）と、確認済みの反例が一件出されている。 -/
def HasConflict (c : Checkers) (r : Request) (p : PropSpec) : Prop :=
  propositionPrecheck c r p = none ∧ HasCheckedProof c r p ∧ HasVerdict c r p .refuted

instance (c : Checkers) (r : Request) (p : PropSpec) : Decidable (HasConflict c r p) :=
  inferInstanceAs (Decidable (propositionPrecheck c r p = none ∧ HasCheckedProof c r p ∧
    HasVerdict c r p .refuted))

/-- **判定「証明済み」の証拠と確認済みの反例の両方がある命題には、証拠の矛盾がある**（その命題の
検査が形式化された意味論の中で行えるとき）。証拠の矛盾の定義は、充足可能性の証人のある証明に
限っていたときより狭くなっていない。

変数:
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 要件の命題。例: 要件 REQ-SALES-01 の事後条件 -/
theorem hasConflict_of_proved (c : Checkers) (r : Request) (p : PropSpec)
    (hpre : propositionPrecheck c r p = none) (h₁ : HasVerdict c r p .proved)
    (h₂ : HasVerdict c r p .refuted) : HasConflict c r p :=
  ⟨hpre, hasVerdict_proved_checkedProof c r p h₁, h₂⟩

/-- **証拠の矛盾は、検査器が健全でないことを意味する。** ある命題に、検査と監査を通り明示された
前提だけを使う証明と、確認済みの反例の両方があるなら、検査器の一式は、どの翻訳に対しても健全では
ない。証明に充足可能性の証人があるかどうかには依らない。

変数:
* `E` — 信頼される翻訳（コンパイル済み SQL と要件ライブラリが表す意味）。例: 要件の文の識別子を「売上金額は負にならない」という条件に対応づける翻訳
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 証明と反例の両方が検査を通った命題。例: 要件 REQ-SALES-01 の事後条件 -/
theorem hasConflict_unsound (E : Elab) (c : Checkers) (r : Request) (p : PropSpec)
    (h : HasConflict c r p) : ¬ CheckersSound E c := by
  obtain ⟨_, ⟨e₁, _, _, h₁⟩, ⟨e₂, _, _, h₂⟩⟩ := h
  exact checkedProof_conflict_unsound E c h₁ h₂

/-! ### The requirement verification -/

/-- 意味: 仕様の命題のすべてについて、その命題の証拠の中に「証明済み」のものがあり、「反証済み」や「前提が矛盾」のものが無いことを計算する。

例: 仕様の命題 5 件のうち 1 件の証拠が時間切れだけなら false。 -/
def obligationsOk (c : Checkers) (r : Request) : Bool :=
  r.spec.propositions.all fun p =>
    provedNoConflict r.evidence (fun e => e.key == p.key) (evidenceVerdict c r.spec r.impl.version p)

/-- 意味: 要件検証の基準となる定義。依頼 r の検証が成立するなら true。仕様が整っていること、対象テーブルの一致、依頼の仕様が入力の仕様から読んだ内容そのものであること、命題が 1 つ以上あること、証拠の来歴、証拠がどれも仕様の命題に対応すること、版の検査、閉包が対応範囲内であること、型、命題の証明のすべての検査に通ったときだけ true になる。技術的な条件だけを判定し、要件が妥当か、承認されたかは判定しない。明示された前提が実データで成り立つかも判定しない。

例: 命題 5 件すべてに証明済みの証拠があり、ほかの検査にもすべて通る `sales_daily` の依頼は true。証拠が 1 件でも反証済みなら false。 -/
def verify (c : Checkers) (r : Request) : Bool :=
  decide r.spec.WellFormed && r.spec.target == r.target &&
    c.spec r.spec.specDigest r.target == some r.spec && !r.spec.propositions.isEmpty &&
    bindingsOk r && evidenceMatchedOk r &&
    versionOk c r.spec.target r.impl.version r.closureOrder &&
    closureStatus c r.impl.version == .supported && typesOk c r && obligationsOk c r

/-- 意味: 要件検証が成立する依頼の条件を、項目ごとに述べたもの。仕様が整っている、対象テーブルが一致する、依頼の仕様が入力の仕様から読んだ内容そのものである、命題が 1 つ以上ある、証拠の来歴がこの依頼のものである、証拠がどれも仕様の命題に対応する、実装の版が検査済みで対応範囲内、閉包全体が翻訳できる、型が合う、命題がすべて証明済みで矛盾する証拠が無い。`verify` はこの条件が成り立つときに限り true を返す（`verify_iff`）。

例: 対象テーブル `sales_daily` について、仕様の命題 5 件すべてに、この依頼のために作られた証明済みの証拠がある依頼。 -/
structure VerifyValid (c : Checkers) (r : Request) : Prop where
  /-- 意味: 仕様が整っている（命題のキーに重複が無く、同じ名前の前提が違う内容で現れない）。 -/
  wellFormed : r.spec.WellFormed
  /-- 意味: 仕様の対象テーブルが、依頼の対象テーブルと一致する。 -/
  target : r.spec.target = r.target
  /-- The specification of the request is exactly what the trusted reader reads from the
  specification text given as input: no proposition omitted or added, no assumption
  changed, the same list of conditions without a formal proposition.

  意味: 依頼の仕様は、入力として与えられた仕様の本文から読取り器が読んだ内容そのものである。命題を省くことも足すことも、前提を変えることもできない。 -/
  specification : c.spec r.spec.specDigest r.target = some r.spec
  /-- A verification with zero propositions is never reported as established.

  意味: 仕様に命題が 1 つ以上ある。命題が 0 件の検証を「成立」とは報告しない。 -/
  nonempty : r.spec.propositions ≠ []
  /-- 意味: 証拠の来歴がどれもこの依頼のものである。 -/
  bindings : BindingsValid r
  /-- Every piece of evidence is declared for a proposition of the specification.

  意味: 証拠がどれも仕様の命題のどれかに対応する。どの命題にも対応しない証拠を含む依頼は成立
  しない。 -/
  matched : EvidenceMatched r
  /-- 意味: 実装の版が検査済みで、実行設定が対応範囲内である。 -/
  version : VersionValid c r.spec.target r.impl.version r.closureOrder
  /-- The whole closure resolves, has update methods with a formal meaning, lowers and is
  well typed.

  意味: 依存閉包の全ノードが解決でき、更新方式に意味が定められており、変換でき、型が合っている。 -/
  support : closureStatus c r.impl.version = .supported
  /-- 意味: どの命題の文も対象テーブルとその列の型に合い、明示された前提がすべて定義されている。 -/
  types : TypesValid c r
  /-- 意味: 仕様のどの命題にも、証明済みの証拠があり、反証済みや前提が矛盾の証拠が無い。 -/
  obligations : ∀ p ∈ r.spec.propositions,
    ProvedNoConflict r.evidence (fun e => e.key == p.key) (evidenceVerdict c r.spec r.impl.version p)

/-- Sound and complete: the reference definition accepts exactly the valid requests.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem verify_iff (c : Checkers) (r : Request) : verify c r = true ↔ VerifyValid c r := by
  simp only [verify, obligationsOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq,
    bindingsOk_iff, evidenceMatchedOk_iff, versionOk_iff, typesOk_iff, List.all_eq_true,
    provedNoConflict_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨hwf, ht⟩, hrd⟩, hne⟩, hbd⟩, hm⟩, hv⟩, hsp⟩, hty⟩, hob⟩
    exact ⟨hwf, ht, hrd, hne, hbd, hm, hv, hsp, hty, hob⟩
  · intro hv
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hv.wellFormed, hv.target⟩, hv.specification⟩, hv.nonempty⟩, hv.bindings⟩,
      hv.matched⟩, hv.version⟩, hv.support⟩, hv.types⟩, hv.obligations⟩

/-- 変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem verify_sound (c : Checkers) (r : Request) (h : verify c r = true) : VerifyValid c r :=
  (verify_iff c r).1 h

/-- 変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem verify_complete (c : Checkers) (r : Request) (h : VerifyValid c r) : verify c r = true :=
  (verify_iff c r).2 h

/-- 意味: 検証の判定 g が健全であること。g が受け入れた依頼は、必ず `VerifyValid` の条件を満たす。製品の要件検証の実装に求める性質であり、棄却の定理はこの性質を持つすべての判定について述べられる。

例: 基準の定義 `verify c` は健全である。どの依頼も受け入れない判定も健全である。 -/
def VerifySound (c : Checkers) (g : Request → Bool) : Prop := ∀ r, g r = true → VerifyValid c r

/-- 変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの -/
theorem verify_isSound (c : Checkers) : VerifySound c (verify c) := verify_sound c

/-! ### Unsupported constructs never pass -/

/-- A request whose closure is not supported is rejected, whatever evidence it carries.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem unsupported_closure_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (h : closureStatus c r.impl.version ≠ .supported) : g r ≠ true :=
  fun hp => h (hg r hp).support

/-- A closure with **any** query — creation query or incremental query of any node — that
does not lower is rejected. -/
theorem unlowerable_node_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (ns : List (String × NodeProgram Query))
    (hns : pipelineNodes c.resolve r.impl.closure = some ns) (np : String × NodeProgram Query)
    (hm : np ∈ ns) (q : Query) (hq : q ∈ np.2.queries) (hl : lowerQ c.registry q = none) :
    g r ≠ true := by
  intro hp
  obtain ⟨ns', plans, _, hns', hlow, _⟩ :=
    (closureStatus_supported_iff c r.impl.version).1 (hg r hp).support
  rw [show r.impl.version.closure = r.impl.closure from rfl, hns] at hns'
  cases hns'
  obtain ⟨p, hp'⟩ := lowerDag_mem hlow np hm q hq
  rw [hl] at hp'
  cases hp'

/-- An order-dependent query (ORDER BY / LIMIT) anywhere in the closure: rejected.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `ns` — 現在の版の依存閉包を解決して得たノードの一覧（ノード名とノードの定義の組）。例: stg_orders と sales_daily の 2 ノードとそれぞれの定義
* `np` — その一覧の中のノード 1 つ（ノード名とノードの定義の組）。例: ノード stg_orders とその定義
* `q` — そのノードの定義に含まれるクエリ（作成のクエリまたは増分クエリ）。例: stg_orders の作成のクエリ -/
theorem order_dependent_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (ns : List (String × NodeProgram Query))
    (hns : pipelineNodes c.resolve r.impl.closure = some ns) (np : String × NodeProgram Query)
    (hm : np ∈ ns) (q : Query) (hq : q ∈ np.2.queries) (ho : ¬ q.OrderFree) : g r ≠ true :=
  unlowerable_node_rejected c g hg r ns hns np hm q hq (by simp [lowerQ, ho])

/-- A call without a usable registry entry (unknown function, signature not covered,
semantics not full, aggregate in a scalar position, `SAFE.` without a `SAFE.` variant)
anywhere in the filter or the SELECT list of any query of any node: rejected.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `ns` — 現在の版の依存閉包を解決して得たノードの一覧（ノード名とノードの定義の組）。例: stg_orders と sales_daily の 2 ノードとそれぞれの定義
* `np` — その一覧の中のノード 1 つ（ノード名とノードの定義の組）。例: ノード stg_orders とその定義
* `q` — そのノードの定義に含まれるクエリ（作成のクエリまたは増分クエリ）。例: stg_orders の作成のクエリ -/
theorem unsupported_call_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (ns : List (String × NodeProgram Query))
    (hns : pipelineNodes c.resolve r.impl.closure = some ns) (np : String × NodeProgram Query)
    (hm : np ∈ ns) (q : Query) (hq : q ∈ np.2.queries)
    (hu : q.filter.supported c.registry = false ∨
      Expr.supportedList c.registry q.select = false) : g r ≠ true := by
  refine unlowerable_node_rejected c g hg r ns hns np hm q hq ?_
  cases hl : lowerQ c.registry q with
  | none => rfl
  | some p =>
    have hof := lowerQ_orderFree hl
    simp only [lowerQ, hof, ↓reduceIte] at hl
    obtain ⟨pred, es, hf, hs, -⟩ := lowerCore_some hl
    rcases hu with hu | hu
    · rw [lowerE_supported _ _ hf] at hu
      cases hu
    · rw [lowerL_supported _ _ hs] at hu
      cases hu

/-- **意味の定められていない更新方式の増分更新のノードが依存閉包に一つでもあれば、検証は
成立しない。** 更新方式が「追加」「キーによる更新と追加」のどちらでもないノード（パーティションの
置換、microbatch、delete+insert、述語つきの MERGE など）についての証明は、証拠が何であっても
受け付けない。

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `ns` — 現在の版の依存閉包を解決して得たノードの一覧（ノード名とノードの定義の組）。例: stg_orders と sales_daily の 2 ノードとそれぞれの定義
* `np` — その一覧の中のノード 1 つ。例: 増分更新のノード sales_daily とその定義
* `inc` — そのノードの増分実行のための宣言。例: 更新方式が `insert_overwrite` の宣言
* `name` — 成果物に書かれている更新方式の名前。例: "insert_overwrite" -/
theorem unsupported_update_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (ns : List (String × NodeProgram Query))
    (hns : pipelineNodes c.resolve r.impl.closure = some ns) (np : String × NodeProgram Query)
    (hm : np ∈ ns) (inc : Incremental Query) (hi : np.2.incremental = some inc) (name : String)
    (hmeth : inc.method = .other name) : g r ≠ true := by
  refine unsupported_closure_rejected c g hg r ?_
  rw [closureStatus_unsupportedUpdate c r.impl.version ns hns np hm
    (by simp [NodeProgram.methodSupported, NodeProgram.unsupportedMethod, hi, hmeth])]
  exact fun h => by cases h

/-- What an established verification says about the closure: it resolves, lowers and is well
typed; every update method has a formal meaning; every query of every node is order free
and all its calls have usable entries. -/
theorem verify_closure_supported (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (h : g r = true) :
    ∃ ns plans cat, pipelineNodes c.resolve r.impl.closure = some ns ∧
      lowerDag c.registry ns = some plans ∧
      typeDag c.registry (c.catalog r.impl.compiledArtifact) ns = some cat ∧
      ∀ np ∈ ns, np.2.methodSupported = true ∧
        ∀ q ∈ np.2.queries, q.OrderFree ∧ q.filter.supported c.registry = true ∧
          Expr.supportedList c.registry q.select = true := by
  obtain ⟨ns, plans, cat, hns, hlow, hty, hms⟩ :=
    (closureStatus_supported_iff c r.impl.version).1 (hg r h).support
  refine ⟨ns, plans, cat, hns, hlow, hty, fun np hm => ⟨hms np hm, fun q hq => ?_⟩⟩
  obtain ⟨p, hp⟩ := lowerDag_mem hlow np hm q hq
  have hof := lowerQ_orderFree hp
  simp only [lowerQ, hof, ↓reduceIte] at hp
  obtain ⟨pred, es, hf, hs, -⟩ := lowerCore_some hp
  exact ⟨hof, lowerE_supported _ _ hf, lowerL_supported _ _ hs⟩

/-- **検証が扱う意味論は、変換された依存閉包の意味論である。** 検査器が健全で、依頼が
検証が成立したとき: 証明目標が対象とする実装の意味論は、依存閉包の SQL の意味論（各ノードは
全件置換、または更新前の状態への宣言された更新方式の適用）であり、その閉包は変換でき、変換の
前後で意味論は一致する。未対応の構文や更新方式を近似で置き換えたものではない。

変数:
* `E` — 信頼される翻訳（コンパイル済み SQL と要件ライブラリが表す意味）。例: 要件の文の識別子を「売上金額は負にならない」という条件に対応づける翻訳
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `ns` — 現在の版の依存閉包を解決して得たノードの一覧（ノード名とノードの定義の組）。例: stg_orders と sales_daily の 2 ノードとそれぞれの定義
* `plans` — それらのノードを変換して得た内部表現の一覧。例: 2 ノードそれぞれの変換結果
* `db` — 入力データベース（更新前の状態を含む）。例: ソーステーブル raw.orders に 3 行が入ったデータベース
* `o` — 対象テーブルについての実行結果（成功して得たテーブル、または失敗）。例: 2 行からなる sales_daily が得られたという結果 -/
theorem verify_semantics_lowered (E : Elab) (c : Checkers) (hc : CheckersSound E c)
    (g : Request → Bool) (hg : VerifySound c g) (r : Request) (h : g r = true) :
    ∃ ns plans, versionSem E r.impl.version r.spec.target =
        some (dagSem (nodeSem (srcSem E.env)) ns r.spec.target) ∧
      lowerDag E.env.reg ns = some plans ∧
      (∀ np ∈ ns, np.2.methodSupported = true) ∧
      ∀ db o, dagSem (nodeSem (srcSem E.env)) ns r.spec.target db o ↔
        dagSem (nodeSem (IR.irSem E.env)) plans r.spec.target db o := by
  obtain ⟨ns, plans, _, hns, hlow, -, hq⟩ := verify_closure_supported c g hg r h
  rw [hc.resolve] at hns
  rw [hc.registry] at hlow
  exact ⟨ns, plans, by simp [versionSem, ImplIdentity.version, hns], hlow,
    fun np hm => (hq np hm).1, dagLowering_sound E.env E.env.reg ns plans hlow r.spec.target⟩

/-! ### Semantic consequences -/

/-- **検証が成立したなら、仕様のどの命題も成り立つ。** 検査器が健全なとき: 仕様の命題
それぞれについて、生成された証明目標は、その命題に明示された前提のもとで、検証した
実装の版について真であり、その前提は同時に成り立ちうる。前提が実データで成り立つか
どうかは、ここでは確かめられない。

変数:
* `E` — 信頼される翻訳（コンパイル済み SQL と要件ライブラリが表す意味）。例: 要件の文の識別子を「売上金額は負にならない」という条件に対応づける翻訳
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題の 1 つ。例: sales_daily の「売上金額は負にならない」という命題 -/
theorem verify_semantic_sound (E : Elab) (c : Checkers) (hc : CheckersSound E c)
    (g : Request → Bool) (hg : VerifySound c g) (r : Request) (h : g r = true) :
    ∀ p ∈ r.spec.propositions,
      (genGoal r.spec r.impl.version p (r.spec.statedFor p)).denote E ∧
      satDenote E (r.spec.statedFor p) := by
  intro p hp
  obtain ⟨⟨e, _, _, hpr⟩, _⟩ := (hg r h).obligations p hp
  exact proved_semantics E c hc hpr

/-- The verified version's compiled graph was read, its closure checked (closed, with
nothing added, acyclic) and bound to the identity; its configuration states the supported
semantics with atomic writes, the supported SQL dialect and the supported engine; every
node is a `table`, a `view` or an `incremental` table.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `gr` — 実装の版のコンパイル済み成果物から読んだ依存グラフ。例: stg_orders、int_sales、sales_daily とその依存関係
* `cfg` — 実装の版の実行設定。例: 意味論の版が flowtract-sem-0.6、書込みが不可分、方言が googlesql、エンジンが bigquery という設定
* `n` — 対象テーブルから依存をたどって到達するノード（閉包が閉じていることを述べる部分）。例: sales_daily が参照する stg_orders
* `n#2` — 依頼の閉包の並びに含まれるノード（対象テーブルから依存をたどって到達できることを述べる部分）。例: int_sales
* `n#3` — 対象テーブルから依存をたどって到達するノード（循環が無いことを述べる部分）。例: sales_daily が参照する stg_orders
* `n#4` — 依頼の閉包の並びに含まれるノード（対応する種類であることを述べる部分）。例: int_sales -/
theorem verify_version_sound (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (h : g r = true) :
    ∃ gr cfg, c.graph r.impl.compiledArtifact = some gr ∧ c.config r.impl.configuration = some cfg ∧
      Dependency.closureIdentity gr r.closureOrder = some r.impl.closure ∧
      (∀ n, Dependency.Reach gr r.spec.target n → n ∈ r.closureOrder ∨ n ∈ gr.sources) ∧
      (∀ n ∈ r.closureOrder, Dependency.Reach gr r.spec.target n) ∧
      (∀ n, Dependency.Reach gr r.spec.target n → ¬ Dependency.Path gr n n) ∧
      r.impl.semanticsVersion = supportedSemantics ∧ cfg.atomicWrites = true ∧
      cfg.dialect = supportedDialect ∧ cfg.engine = supportedEngine ∧
      ∀ n ∈ r.closureOrder, supportedKind gr n = true := by
  obtain ⟨gr, cfg, hgr, hcfg, hck, hid, _, hsv, hat, hdi, hen, hk, _⟩ := (hg r h).version
  exact ⟨gr, cfg, hgr, hcfg, hid, Dependency.checkClosure_closed gr _ _ hck,
    Dependency.checkClosure_reachable gr _ _ hck,
    Dependency.checkClosure_acyclic gr _ _ hck, hsv, hat, hdi, hen, hk⟩

/-- A list built by `mapM` in `Option` has only results of the listed elements. -/
theorem mapM_some_mem {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (ys : List β), l.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ l, f x = some y
  | [], ys, h, y, hy => by
    have : ys = [] := by simpa using h.symm
    subst this
    cases hy
  | x :: l, ys, h, y, hy => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hx, hl] at h
      | some bs =>
        have : ys = b :: bs := by simpa [hx, hl] using h.symm
        subst this
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨x, List.mem_cons_self, hx⟩
        · obtain ⟨x', hx', hfx'⟩ := mapM_some_mem f l bs hl y hy
          exact ⟨x', List.mem_cons_of_mem _ hx', hfx'⟩

/-- **検証が成立したなら、依存閉包のどのノードのクエリも、そのノードの宣言された依存先だけを
読む。ただし増分更新のノードの増分クエリは、自分のテーブルの更新前の状態も読める。** 証明目標が
対象とする意味論を作る解決済みのノードの定義それぞれについて: (1) 作成のクエリが読むテーブルは、
依存グラフでそのノードの依存先として宣言された名前であり、そのノード自身ではなく、宣言された
ソースであるか、閉包の並びでより前にあるノードである。(2) 増分実行のための宣言が無いノードの
種別は増分更新ではない。(3) 増分実行のための宣言があるノードの種別は増分更新であり、方式が
キーの無い「キーによる更新と追加」ではなく、増分クエリが読むテーブルは、そのノード自身（依存
グラフが増分クエリの中の自分自身への参照を記録している）か、宣言された依存先（ソースであるか、
より前にあるノード）である。依存グラフに現れないテーブルを読むクエリや、宣言されていない上流を
読むクエリを持つ実装の検証は成立しない。何が「ソース」として宣言されているかは、コンパイル
成果物から読み取ったとおりに扱う。

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `gr` — 実装の版のコンパイル済み成果物から読んだ依存グラフ。例: stg_orders、sales_daily とその依存関係
* `ns` — 実装の版の依存閉包を解決して得たノードの一覧（ノード名とノードの定義の組）。例: stg_orders と sales_daily の 2 ノードとそれぞれの定義
* `np` — その一覧の中のノード 1 つ（ノード名とノードの定義の組）。例: ノード sales_daily と、stg_orders を読むクエリを持つ定義
* `node` — 依存グラフの中でその名前を持つノード。例: 依存先が stg_orders であるノード sales_daily
* `inc` — そのノードの増分実行のための宣言（あるとき）。例: 増分クエリが stg_orders と自分自身を読む、方式「追加」の宣言
* `x` — 増分クエリの中の参照で、そのノード自身を指すもの。例: sales_daily -/
theorem verify_reads_declared (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (h : g r = true) :
    ∃ gr ns, c.graph r.impl.compiledArtifact = some gr ∧
      pipelineNodes c.resolve r.impl.closure = some ns ∧
      ∀ np ∈ ns, ∃ node, gr.find? np.1 = some node ∧
        (np.2.create.source ∈ node.declaredDeps ∧ np.2.create.source ≠ np.1 ∧
          (np.2.create.source ∈ gr.sources ∨
            (np.2.create.source ∈ r.closureOrder ∧
              r.closureOrder.idxOf np.2.create.source < r.closureOrder.idxOf np.1))) ∧
        (np.2.incremental = none → node.kind ≠ .incremental) ∧
        ∀ inc, np.2.incremental = some inc →
          node.kind = .incremental ∧ inc.method ≠ .mergeByKey [] ∧
          ((inc.query.source = np.1 ∧
              ∃ x ∈ node.incrementalRefs.getD [], gr.resolve x = some np.1) ∨
            (inc.query.source ∈ node.declaredDeps ∧
              (inc.query.source ∈ gr.sources ∨
                (inc.query.source ∈ r.closureOrder ∧
                  r.closureOrder.idxOf inc.query.source < r.closureOrder.idxOf np.1)))) := by
  obtain ⟨gr, _, hgr, _, hck, hid, _, _, _, _, _, _, hreads⟩ := (hg r h).version
  obtain ⟨ns, _, _, hns, _, _, _⟩ :=
    (closureStatus_supported_iff c r.impl.version).1 (hg r h).support
  refine ⟨gr, ns, hgr, hns, fun np hnp => ?_⟩
  obtain ⟨nd, hnd, hres⟩ := mapM_some_mem _ _ _ hns np hnp
  obtain ⟨n, hn, hfind⟩ := mapM_some_mem _ _ _ hid nd hnd
  have F := Dependency.checkClosure_facts gr _ _ hck
  obtain ⟨node, hf, _, _, _, hdeps⟩ := F.inS n hn
  simp only [hf, Option.map_some, Option.some.injEq] at hfind
  subst hfind
  cases hq : c.resolve node.sqlDigest with
  | none => simp [hq] at hres
  | some P =>
    simp only [hq, Option.map_some, Option.some.injEq] at hres
    subst hres
    have hr := hreads n hn
    simp only [readsDeclared, hf, hq, Bool.and_eq_true, List.contains_iff_mem] at hr
    obtain ⟨hcreate, hinc⟩ := hr
    obtain ⟨node', hf', hself, _⟩ := Dependency.checkClosure_refs gr _ _ hck n hn
    rw [hf] at hf'
    cases hf'
    refine ⟨node, hf, ⟨hcreate, fun he => hself ?_, (hdeps _ hcreate).1⟩, fun hnone => ?_,
      fun inc hsome => ?_⟩
    · have he' : P.create.source = n := he
      exact he' ▸ hcreate
    · have hnone' : P.incremental = none := hnone
      rw [hnone'] at hinc
      simpa using hinc
    · have hsome' : P.incremental = some inc := hsome
      rw [hsome'] at hinc
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hinc
      obtain ⟨⟨hk, hmeth⟩, hsrc⟩ := hinc
      refine ⟨hk, hmeth, ?_⟩
      by_cases hs : inc.query.source = n
      · simp only [hs, ↓reduceIte, List.any_eq_true, beq_iff_eq] at hsrc
        exact Or.inl ⟨hs, hsrc⟩
      · simp only [hs, ↓reduceIte, List.contains_iff_mem] at hsrc
        exact Or.inr ⟨hsrc, (hdeps _ hsrc).1⟩

/-- **生成される証明目標の入力についての条件は、明示された前提だけであり、更新前の状態にも
それ以外の条件は付かない。** 事後条件の命題について、生成された証明目標が成り立つことは、次と
同じである: 命題の文の定義があり、対象テーブルについてのもので、実装の版の意味が得られ、
どの入力と、対象テーブルのどの更新前の状態（テーブルが無い場合を含む）についても、その入力が
命題に明示された前提を満たし、実行が成功したなら、結果は要件の条件を満たす。更新前の状態に
ついて何かを仮定してよいのは、それが明示された前提に書かれているときだけである。

変数:
* `E` — 信頼される翻訳（コンパイル済み SQL と要件ライブラリが表す意味）。例: 要件の文の識別子を「注文 ID は重複しない」という条件に対応づける翻訳
* `s` — 入力として与えられた仕様。例: `sales_daily` の仕様
* `v` — 検証する実装の版。例: 実装の版 v12
* `p` — 仕様の命題（事後条件）。例: 「注文 ID は重複しない」
* `rd` — 命題の文の定義。例: `sales_daily` の「注文 ID は重複しない」の定義
* `sem` — 実装の版の、対象テーブルについての意味。例: 依存閉包の定義が定める入力と結果の関係
* `db` — 任意の入力のデータベース。例: `raw.orders` に 3 行が入ったデータベース
* `pre` — 対象テーブルの任意の更新前の状態。例: テーブルが無い、または 2 行ある
* `t` — 実行が成功して得た対象テーブルの内容（更新後の最終状態）。例: 3 行 -/
theorem goal_covers_every_prestate (E : Elab) (s : SpecIdentity) (v : VersionIdentity)
    (p : PropSpec) (hk : p.kind = .post) :
    (genGoal s v p (s.statedFor p)).denote E ↔
      ∃ rd sem, E.lib.req p.statement = some rd ∧ rd.target = s.target ∧
        versionSem E v s.target = some sem ∧
        ∀ (db : Database) (pre : PreState) (t : Table),
          asDenote E (s.statedFor p) (withPre db s.target pre) →
          sem (withPre db s.target pre) (.success t) → rd.post (withPre db s.target pre) t := by
  simp only [Goal.denote, genGoal, hk]
  constructor
  · rintro ⟨rd, sem, h1, h2, h3, hpc⟩
    exact ⟨rd, sem, h1, h2, h3, fun db pre t ha hr => hpc _ _ ha hr⟩
  · rintro ⟨rd, sem, h1, h2, h3, hall⟩
    refine ⟨rd, sem, h1, h2, h3, fun db t ha hr => ?_⟩
    have := hall db (db s.target) t
    rw [withPre_self] at this
    exact this ha hr

/-- A list built by `mapM` in `Option` keeps a key of its elements, in order. -/
theorem mapM_names {α β : Type} (f : α → Option β) (ka : α → String) (kb : β → String)
    (hk : ∀ x y, f x = some y → kb y = ka x) :
    ∀ (l : List α) (ys : List β), l.mapM f = some ys → ys.map kb = l.map ka
  | [], ys, h => by
    have : ys = [] := by simpa using h.symm
    subst this; rfl
  | x :: l, ys, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hx, hl] at h
      | some bs =>
        have : ys = b :: bs := by simpa [hx, hl] using h.symm
        subst this
        simp [hk x b hx, mapM_names f ka kb hk l bs hl]

/-- **検証が成立したなら、証明目標が述べる対象テーブルの更新前の状態は、対象のノードの意味が
使う更新前の状態と同じものである。** ここで言う解決済みのノードの並びは、検査器が解決したもの
（`c.resolve`）である。証明目標の意味論が使う並び（読み取りの側の解決）と同じになるのは、検査器が
健全である（`CheckersSound.resolve`）ときで、この命題はそれを仮定に置いていない。 証明目標が対象とする意味論を作る解決済みのノードの並びは、
名前が依頼の閉包の並びと同じで、重複が無く、対象テーブルのノードを含む。その並びのパイプライン
全体の意味（ノードの意味が何であっても）が、対象テーブルの成功した結果を許すなら、対象のノードが
その結果を許すデータベースがあり、そのデータベースの対象テーブルは、入力のデータベースの対象
テーブルである。したがって、要件の文が入力のデータベースの対象テーブルとして述べる更新前の
状態は、対象のノードの増分クエリと更新方式が受け取る更新前の状態である。対象のノードが実行
されるときの、ほかのテーブル（上流の結果）については、ここでは述べない。

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `ns` — 実装の版の依存閉包を解決して得たノードの一覧（ノード名とノードの定義の組）。例: stg_orders と sales_daily の 2 ノードとそれぞれの定義
* `P` — 対象テーブルのノードの定義。例: sales_daily の作成のクエリと増分クエリ、方式「追加」
* `sem` — ノードの意味。例: SQL の意味論から決まる、全件置換または更新前の状態への更新方式の適用
* `db` — 入力のデータベース（更新前の状態を含む）。例: sales_daily に 2 行ある入力
* `t` — 対象テーブルの成功した結果（更新後の最終状態）。例: 3 行
* `db₁` — 対象のノードが実行されるときのデータベース。例: stg_orders が置き換わり、sales_daily は入力のままのデータベース -/
theorem verify_target_prestate (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (h : g r = true) :
    ∃ ns P, pipelineNodes c.resolve r.impl.closure = some ns ∧
      ns.map (·.1) = r.closureOrder ∧ r.closureOrder.Nodup ∧ (r.spec.target, P) ∈ ns ∧
      ∀ (sem : String → NodeProgram Query → Semantics Database Table) (db : Database) (t : Table),
        dagSem sem ns r.spec.target db (.success t) →
        ∃ db₁, db₁ r.spec.target = db r.spec.target ∧ sem r.spec.target P db₁ (.success t) := by
  obtain ⟨gr, _, hgr, _, hck, hid, _⟩ := (hg r h).version
  obtain ⟨ns, _, _, hns, _, _, _⟩ :=
    (closureStatus_supported_iff c r.impl.version).1 (hg r h).support
  have F := Dependency.checkClosure_facts gr _ _ hck
  have h1 : ns.map (·.1) = r.impl.closure.map (·.1) :=
    mapM_names _ (·.1) (·.1) (fun x y hxy => by
      cases hq : c.resolve x.2 with
      | none => simp [hq] at hxy
      | some q => simp [hq] at hxy; subst hxy; rfl) _ _ hns
  have h2 : r.impl.closure.map (·.1) = r.closureOrder := by
    have := mapM_names _ (fun n : String => n) (·.1) (fun x y hxy => by
      cases hq : gr.find? x with
      | none => simp [hq] at hxy
      | some q => simp [hq] at hxy; subst hxy; rfl) _ _ hid
    simpa [ImplIdentity.version] using this
  have hnames : ns.map (·.1) = r.closureOrder := h1.trans h2
  have hmem : r.spec.target ∈ ns.map (·.1) := hnames ▸ F.root
  obtain ⟨np, hnp, he⟩ := List.mem_map.1 hmem
  refine ⟨ns, np.2, hns, hnames, F.closureNodup, by rw [← he]; exact hnp, fun sem db t hd => ?_⟩
  exact dagSem_target_prestate sem ns (hnames ▸ F.closureNodup) _ _ (by rw [← he]; exact hnp) db t hd

/-- **正常終了の命題の証明目標も、入力に課す条件は明示された前提だけであり、更新前の状態にも
それ以外の条件は付かない。** 正常終了の命題について、生成された証明目標が成り立つことは、次と
同じである: 命題の文の定義があり、対象テーブルについてのもので、実装の版の意味が得られ、
どの入力と、対象テーブルのどの更新前の状態（テーブルが無い場合を含む）についても、その入力が
命題に明示された前提を満たすなら、成功する実行があり、許される結果はどれも成功である。

変数:
* `E` — 信頼される翻訳（コンパイル済み SQL と要件ライブラリが表す意味）。例: 要件の文の識別子を条件に対応づける翻訳
* `s` — 入力として与えられた仕様。例: `sales_daily` の仕様
* `v` — 検証する実装の版。例: 実装の版 v12
* `p` — 仕様の命題（正常終了）。例: 「`sales_daily` の更新は必ず成功する」
* `rd` — 命題の文の定義。例: `sales_daily` についての定義
* `sem` — 実装の版の、対象テーブルについての意味。例: 依存閉包の定義が定める入力と結果の関係
* `db` — 任意の入力のデータベース。例: `raw.orders` に 3 行が入ったデータベース
* `pre` — 対象テーブルの任意の更新前の状態。例: テーブルが無い、または 2 行ある
* `t` — 成功した実行の結果のテーブル。例: 3 行
* `o` — 許される任意の結果。例: 3 行のテーブルでの成功 -/
theorem success_goal_covers_every_prestate (E : Elab) (s : SpecIdentity) (v : VersionIdentity)
    (p : PropSpec) (hk : p.kind = .success) :
    (genGoal s v p (s.statedFor p)).denote E ↔
      ∃ rd sem, E.lib.req p.statement = some rd ∧ rd.target = s.target ∧
        versionSem E v s.target = some sem ∧
        ∀ (db : Database) (pre : PreState),
          asDenote E (s.statedFor p) (withPre db s.target pre) →
          (∃ t, sem (withPre db s.target pre) (.success t)) ∧
            ∀ o, sem (withPre db s.target pre) o → ∃ t, o = .success t := by
  simp only [Goal.denote, genGoal, hk]
  constructor
  · rintro ⟨rd, sem, h1, h2, h3, hts⟩
    exact ⟨rd, sem, h1, h2, h3, fun db pre ha => hts _ ha⟩
  · rintro ⟨rd, sem, h1, h2, h3, hall⟩
    refine ⟨rd, sem, h1, h2, h3, fun db ha => ?_⟩
    have := hall db (db s.target)
    rw [withPre_self] at this
    exact this ha

/-! ### Rejection theorems (hold for every sound verification) -/

/-- **命題が 1 つも無い仕様の検証は、成立しない。**

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 命題を 1 つも持たない仕様を指定した依頼 -/
theorem empty_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g) (r : Request)
    (he : r.spec.propositions = []) : g r ≠ true :=
  fun hp => (hg r hp).nonempty he

/-- An unsupported node kind (operation, or a kind the adapter does not know) is
rejected.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `gr` — 現在の版のコンパイル済み成果物から読んだ依存グラフ。例: stg_orders、int_sales、sales_daily とその依存関係
* `n` — 依頼の閉包の並びに含まれるノード。例: operation として定義された int_sales -/
theorem unsupported_kind_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (gr : Dependency.Graph) (hgr : c.graph r.impl.compiledArtifact = some gr)
    (n : String) (hn : n ∈ r.closureOrder) (hk : supportedKind gr n = false) : g r ≠ true := by
  intro hp
  obtain ⟨gr', _, hgr', _, _, _, _, _, _, _, _, hks, _⟩ := (hg r hp).version
  simp only [ImplIdentity.version] at hgr'
  rw [hgr] at hgr'
  cases hgr'
  rw [hks n hn] at hk
  cases hk

/-- Non-atomic writes or another semantics version are rejected.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `cfg` — 実装の版の実行設定。例: 書込みが不可分でない設定 -/
theorem unsupported_config_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (cfg : ExecConfig) (hcfg : c.config r.impl.configuration = some cfg)
    (hbad : cfg.atomicWrites = false ∨ r.impl.semanticsVersion ≠ supportedSemantics) :
    g r ≠ true := by
  intro hp
  obtain ⟨_, cfg', _, hcfg', _, _, _, hsv, hat, _⟩ := (hg r hp).version
  simp only [ImplIdentity.version] at hcfg' hsv
  rw [hcfg] at hcfg'
  cases hcfg'
  rcases hbad with h1 | h1
  · rw [h1] at hat
    cases hat
  · exact h1 hsv

/-- **対応していない SQL の方言または実行エンジンを指定した実装の検証は、成立しない。**
別の方言やエンジンの SQL を、対応済みのものとみなして処理することはない。

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `cfg` — 実装の版の実行設定。例: 方言が "postgresql" の設定 -/
theorem unsupported_environment_rejected (c : Checkers) (g : Request → Bool)
    (hg : VerifySound c g) (r : Request) (cfg : ExecConfig)
    (hcfg : c.config r.impl.configuration = some cfg)
    (hbad : cfg.dialect ≠ supportedDialect ∨ cfg.engine ≠ supportedEngine) : g r ≠ true := by
  intro hp
  obtain ⟨_, cfg', _, hcfg', _, _, _, _, _, hdi, hen, _⟩ := (hg r hp).version
  simp only [ImplIdentity.version] at hcfg'
  rw [hcfg] at hcfg'
  cases hcfg'
  rcases hbad with h1 | h1
  · exact h1 hdi
  · exact h1 hen

/-- **仕様のどの命題にも対応しない証拠を含む依頼の検証は、成立しない。** そのような証拠には
検査する証明目標が無く、検査器は実行されない。ほかの命題がすべて証明済みでも、依頼は成立しない。

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `e` — 依頼に添えられた証拠のうち、どの命題にも対応しないもの。例: 仕様に無い要件 ID「ZZ」の事後条件への反例
* `p` — 仕様の命題の任意の一つ。例: 要件 REQ-SALES-01 の事後条件 -/
theorem unmatched_evidence_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (e : ProofEvidence) (he : e ∈ r.evidence)
    (hno : ∀ p ∈ r.spec.propositions, e.key ≠ p.key) : g r ≠ true := by
  intro hp
  obtain ⟨p, hpm, hk⟩ := (hg r hp).matched e he
  exact hno p hpm hk

theorem duplicate_keys_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (hd : ¬ (r.spec.propositions.map PropSpec.key).Nodup) : g r ≠ true :=
  fun hp => hd (hg r hp).wellFormed.1

theorem conflicting_evidence_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (p : PropSpec) (hp : p ∈ r.spec.propositions) (e : ProofEvidence)
    (he : e ∈ r.evidence) (hk : e.key = p.key)
    (hbad : evidenceVerdict c r.spec r.impl.version p e = .refuted ∨
      evidenceVerdict c r.spec r.impl.version p e = .invalidAssumptions) : g r ≠ true := by
  intro hg'
  have := ((hg r hg').obligations p hp).2 e he (by simp [hk])
  rcases hbad with h | h
  · exact this.1 h
  · exact this.2 h

/-- If every relevant evidence declares a goal other than the generated one, the
verification rejects (substitution by a different or weaker statement).

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 依頼の仕様の命題の 1 つ。例: sales_daily の「売上金額は負にならない」という命題
* `e` — 依頼に添えられた、その命題についての証拠 1 件。例: 要件より弱い文を目標として申告した証拠
* `used` — 証明が使う前提の集合（どの集合を取っても、という意味）。例: 明示された前提 3 つのうちの 2 つ -/
theorem substitution_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (p : PropSpec) (hp : p ∈ r.spec.propositions)
    (hsub : ∀ e ∈ r.evidence, e.key = p.key → ∀ used, e.goal ≠ genGoal r.spec r.impl.version p used) :
    g r ≠ true := by
  intro hg'
  obtain ⟨⟨e, he, hk, hpr⟩, _⟩ := (hg r hg').obligations p hp
  obtain ⟨used, hgoal, _⟩ := proved_goal_generated c hpr
  exact hsub e he (by simpa using hk) used hgoal

/-- A proposition whose library definition is missing, for another table, or with
other columns (number or types) than the target's schema is rejected. -/
theorem type_mismatch_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (p : PropSpec) (hp : p ∈ r.spec.propositions) (hbad : ¬ ReqTypeValid c r p) :
    g r ≠ true := fun hg' => hbad ((hg r hg').types.1 p hp)

/-- A requirement whose declared columns differ from the schema of the target — in number
or in the type of any column — is rejected.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 依頼の仕様の命題の 1 つ。例: sales_daily の「売上金額は負にならない」という命題
* `rd` — その命題の文の、要件ライブラリでの定義。例: sales_daily の 3 列について述べる要件の定義 -/
theorem column_type_mismatch_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (p : PropSpec) (hp : p ∈ r.spec.propositions) (rd : ReqDef)
    (hrd : c.lib.req p.statement = some rd)
    (hne : targetSchema c r.impl.version r.spec.target ≠ some rd.columns) : g r ≠ true := by
  refine type_mismatch_rejected c g hg r p hp ?_
  rintro ⟨rd', hrd', -, hs⟩
  rw [hrd] at hrd'
  cases hrd'
  exact hne hs

/-- A request whose verification is established has a typed target, and every required statement
declares exactly its columns.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 依頼の仕様の命題の 1 つ。例: sales_daily の「売上金額は負にならない」という命題
* `rd` — その命題の文の、要件ライブラリでの定義。例: sales_daily の 2 列について述べる要件の定義 -/
theorem verify_columns_typed (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (h : g r = true) (p : PropSpec) (hp : p ∈ r.spec.propositions) :
    ∃ rd, c.lib.req p.statement = some rd ∧
      targetSchema c r.impl.version r.spec.target = some rd.columns := by
  obtain ⟨rd, hrd, -, hs⟩ := (hg r h).types.1 p hp
  exact ⟨rd, hrd, hs⟩

end Flowtract
