import Flowtract.Columns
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
a supported execution configuration (the semantics digest of the running tool, atomic
writes, SQL dialect, execution engine, node kinds without declared features that have no
formal meaning); the whole closure resolves, has update methods with a
formal meaning, lowers and is well typed; every proposition's library definition has the specification's target
and the target's columns with their types, every stated assumption is defined and declares
only legitimate inputs of the closure (declared sources the closure reads, the state before
the run of its incremental nodes; `AssumptionsScoped`); every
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

open Flowtract.GoogleSql Flowtract.Pipeline

/-- Execution configuration read from `VersionIdentity.configuration`.

意味: 実装の版の実行設定。テーブルへの書込みが不可分かどうか、SQL の方言、実行エンジンを表す。パイプラインの枠組み、SQL の方言、実行エンジンは別々の軸であり、方言とエンジンはここに明示される。どの意味論で検証するかは実行設定が選ぶものではない: 実行中のツールが持つ意味論（`Checkers.semantics`）で検証する。

例: 書込みは不可分、方言は "googlesql"、エンジンは "bigquery" という設定。 -/
structure ExecConfig where
  /-- Every node write is atomic (no partially written table is observable).

  意味: 各ノードの書込みが不可分で、書きかけのテーブルが外から見えないなら true。 -/
  atomicWrites : Bool
  /-- 意味: コンパイル済み SQL が書かれている SQL の方言の名前。例: "googlesql" -/
  dialect : String
  /-- 意味: コンパイル済み SQL を実行するエンジンの名前。例: "bigquery" -/
  engine : String
  deriving DecidableEq, Repr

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
  /-- 意味: ノードのコンパイル済みの定義の識別子から、解決済みのノードの定義（作成のクエリと、増分更新のノードなら増分クエリ・更新方式・全件更新を許すかどうかの宣言）を得る読取り器。解決できなければ結果は無い。 -/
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
  /-- 意味: コンパイル済み成果物の識別子とノードの名前から、そのノードの出力の列の名前と型を、SQL の出力の順に読む読取り器。読めなければ結果は無い。 -/
  outputColumns : Digest → String → Option (List OutputColumn)
  /-- 意味: 実行設定の識別子から、実行設定（書込みが不可分か、方言、エンジン）を読む読取り器。読めなければ結果は無い。 -/
  config : Digest → Option ExecConfig
  /-- The digest of the formal semantics these checkers work with: what the running tool
  computes from its own compiled Lean environment for the declarations that give a proof
  goal its meaning and everything they refer to (`Flowtract.SemanticsDigest.digest`). It is
  not written by hand and not read from the input. That the value is the digest of the
  semantics the checkers actually use is a trust boundary (`TrustBoundary`).

  意味: この検査器の一式が使う形式意味論のダイジェスト。実行中のツールが、自分の Lean の環境から、
  証明目標の意味を定める宣言とそれが参照するすべての宣言について機械的に計算した識別値。手で
  書く値でも、入力から読む値でもない。実装の版がこの値と同じダイジェストを持つときだけ検証が
  成立しうる。例: 要約値 `sha256:9f…`。 -/
  semantics : Digest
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

/-- 題名: 判定が「証明済み」の観測は、申告目標が生成目標と一致し、検査と監査を通り、明示された前提だけを使い、前提の充足可能性の証人が検査を通った証明から来る -/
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

/-- 題名: 分類が反証なら、その提出物は反例で、検査器はその反例を目標について受理している -/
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

/-- 題名: 証拠の判定は、記録された来歴を書き換えても変わらない

The verdict of a proof does not depend on the recorded provenance: rewriting the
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

/-- 題名: 検査器が健全なら、判定が「証明済み」の証拠について、明示された前提のもとの生成目標は真で、その前提は同時に成り立ちうる

PROVED means the **generated** goal under the stated assumptions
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

/-- 題名: 判定が「証明済み」なら、証拠が申告した目標は、明示された前提の一部を使う生成目標そのものである

PROVED implies the declared goal **is** the generated goal for the used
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

/-- 題名: 検証している実装の版と違う意味論のダイジェストの目標を申告した証拠は、「証明済み」にならない

**Evidence made under another semantics is never a proof for this one.** The
semantics digest is part of the generated goal. Evidence whose declared goal carries
another digest than the version under verification is not PROVED and is not a checked
proof, whatever the checkers answer.

**別の意味論のダイジェストを持つ証明目標を申告した証拠は、「証明済み」にならず、検査と監査を
通った証明としても数えられない。** 意味論のダイジェストは証明目標の一部であり、検査するのは
今回生成した証明目標だけである。検査器の答えには依らない。

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: 製品に組み込まれた検査器
* `s` — 検証する現在の仕様の識別情報。例: sales_daily の現在の仕様
* `v` — 検証する実装の版。例: 実装の版 v12（意味論のダイジェスト A）
* `p` — 要件の命題 1 つ。例: 「売上金額は負にならない」という命題
* `e` — その命題についての証拠 1 件。例: 意味論のダイジェスト B のもとの証明目標を申告した証明 -/
theorem other_semantics_not_proved (c : Checkers) (s : SpecIdentity) (v : VersionIdentity)
    (p : PropSpec) (e : ProofEvidence)
    (h : e.goal.impl.semanticsDigest ≠ v.semanticsDigest) :
    evidenceVerdict c s v p e ≠ .proved := by
  intro hp
  obtain ⟨used, hgoal, _⟩ := proved_goal_generated c hp
  rw [hgoal] at h
  exact h rfl

/-- 題名: 申告した目標が、証明が使う前提についての生成目標と違う証明の判定は「エラー」である

A proof whose declared goal differs from the generated goal in any field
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

/-- 題名: 同じ命題について、証明済みの証拠と反証の証拠の両方があれば、検査器は健全でない -/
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

/-- 題名: どの証拠の来歴もこの依頼のものかの計算が真であることと、その条件が成り立つことは同値

変数:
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

/-- 題名: どの証拠も仕様のいずれかの命題に対応するかの計算が真であることと、その条件が成り立つことは同値

変数:
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem evidenceMatchedOk_iff (r : Request) : evidenceMatchedOk r = true ↔ EvidenceMatched r := by
  simp [evidenceMatchedOk, EvidenceMatched, List.all_eq_true, List.any_eq_true]

/-! ### A version is checked and its execution configuration supported -/

/-- 意味: 依存グラフ g のノード n が、対応している種類（table、view、incremental）であり、かつ、成果物がそのノードについて、形式的な意味を定めていない機能を一つも宣言していないかを計算する。グラフに無いノードは false。incremental のノードの更新方式に意味が定められているかどうかは、ここではなく `closureStatus` が見る。

例: operation のノードは false。コンパイル結果に `snapshot` と書かれた「その他」の種別のノードも false。種別が table でも、前処理（`pre_operations`）が宣言されていれば false。 -/
def supportedKind (g : Dependency.Graph) (n : String) : Bool :=
  match g.find? n with
  | some nd => (nd.kind == .table || nd.kind == .view || nd.kind == .incremental) &&
      nd.declaredUnsupported.isEmpty
  | none => false

/-- 題名: 形式的な意味の無い機能を宣言したノードは、対応している種類ではない

**A node for which the artifact declares a feature without formal meaning is never
supported**, whatever its kind. The declaration is not dropped and not read as something
close to it.

**成果物が、形式的な意味を定めていない機能を宣言しているノードは、種別が何であっても、対応して
いるノードにならない。** 宣言を読み飛ばすことも、近い意味に読み替えることもない。

変数:
* `g` — コンパイル済み成果物から読んだ依存グラフ。例: stg_orders、sales_daily とその依存関係
* `n` — グラフのノードの名前。例: sales_daily
* `nd` — グラフの中でその名前を持つノード。例: 述語つきの MERGE を宣言した増分更新のノード
* `f` — 宣言されている、意味を定めていない機能。例: （`incremental_predicates`、述語の文） -/
theorem declared_unsupported_kind (g : Dependency.Graph) (n : String) (nd : Dependency.Node)
    (f : String × String) (hf : g.find? n = some nd) (hd : f ∈ nd.declaredUnsupported) :
    supportedKind g n = false := by
  have : nd.declaredUnsupported.isEmpty = false := by
    cases h : nd.declaredUnsupported with
    | nil => rw [h] at hd; cases hd
    | cons a l => rfl
  simp [supportedKind, hf, this]

/-- 題名: 依存グラフに table・view・incremental のノードとして無い名前は、対応している種類ではない

A name that the dependency graph has no table, view or incremental node for is never of a
supported kind: an operation, a kind the adapter does not know, a name not in the graph.

**依存グラフで、その名前のノードが table・view・incremental のどれでもなければ、対応している種類では
ない。** 操作、アダプタが知らない種別、グラフに無い名前の、どれも当たる。

変数:
* `g` — コンパイル済み成果物から読んだ依存グラフ。例: stg_orders、int_sales、sales_daily とその依存関係
* `n` — グラフのノードの名前。例: int_sales
* `nd` — グラフの中でその名前を持つノード（無ければ、前提は自明に成り立つ）。例: 種別が「操作」のノード int_sales -/
theorem other_kind_unsupported (g : Dependency.Graph) (n : String)
    (h : ∀ nd, g.find? n = some nd →
      nd.kind ≠ .table ∧ nd.kind ≠ .view ∧ nd.kind ≠ .incremental) :
    supportedKind g n = false := by
  unfold supportedKind
  split
  · rename_i nd hn
    obtain ⟨a, b, c⟩ := h nd hn
    simp [a, b, c]
  · rfl

/-- The resolved definition of a node agrees with the dependency graph. The semantics of
a node is given by its resolved definition alone (`versionSem`), the dependency closure by
the graph alone; this check ties the two together. The query that creates the table reads
a declared dependency. The node has an incremental part exactly if its kind is
incremental; the incremental query reads a declared dependency, or the node's own table —
its state before the run — and then only if the graph records that reference in the
incremental query; a merge has at least one key; a full-refresh query of its own reads a
declared dependency, like the creation query. A node whose compiled definition does
not resolve passes here and is reported by `closureStatus`.

意味: 依存グラフ g のノード n について、解決して得たノードの定義が依存グラフと合っているかを計算する。作成のクエリが読むテーブルが宣言された依存先の一つであること。増分実行のための宣言があるのは種別が incremental のときで、かつそのときに限ること。増分クエリが読むテーブルは、宣言された依存先の一つか、自分自身（更新前の状態）であり、自分自身を読むのは、依存グラフが増分クエリの中の自分自身への参照を記録しているときに限ること。方式が「キーによる更新と追加」ならキーが 1 つ以上あること。全件更新のクエリを別に持つなら、それが読むテーブルも、作成のクエリと同じく、宣言された依存先の一つであること（自分自身は読めない）。グラフに無いノードは false。定義が解決できないノードはここでは true とし、解決できないことは `closureStatus` が扱う。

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
        (if inc.query.source = n then
          (nd.incrementalRefs.getD []).any fun r => g.resolve r == some n
        else nd.declaredDeps.contains inc.query.source) &&
        match inc.refresh with
        | none => true
        | some r => nd.declaredDeps.contains r.source
    | none => true
  | none => false

/-- 意味: 実装の版 v が検査済みで、その実行設定が対応範囲内かを計算する。依存グラフと実行設定が読めること、order が target の依存閉包の正しい並びであること、その閉包の識別子が v の記録と一致すること、v の意味論のダイジェストが実行中のツールのもの（`c.semantics`）と同じであること、書込みが不可分であること、SQL の方言と実行エンジンが対応済みのものであること、全ノードが対応する種類であること、各ノードの解決済みの定義が依存グラフと合っていること（`readsDeclared`）、のすべてが必要。

例: 閉包の中に operation のノードが 1 つでもあれば false。方言が "googlesql" でなければ false。 -/
def versionOk (c : Checkers) (target : String) (v : VersionIdentity) (order : List String) :
    Bool :=
  match c.graph v.compiledArtifact, c.config v.configuration with
  | some g, some cfg =>
    Dependency.checkClosure g target order && Dependency.closureIdentity g order == some v.closure &&
      v.semanticsDigest == c.semantics &&
      cfg.atomicWrites && cfg.dialect == supportedDialect && cfg.engine == supportedEngine &&
      order.all (supportedKind g) && order.all (readsDeclared g c.resolve)
  | _, _ => false

/-- 意味: 実装の版 v が検査済みで、その実行設定が対応範囲内である、という条件。依存グラフと実行設定が読め、order が target の依存閉包の正しい並びで、その閉包の識別子が v の記録と一致し、v の意味論のダイジェストが実行中のツールのもの（`c.semantics`）と同じであり、書込みが不可分で、SQL の方言と実行エンジンが対応済みのもので、全ノードが対応する種類であり、各ノードの解決済みの定義が依存グラフと合っていること（`readsDeclared`）。`versionOk` が計算する内容と同じ。

例: `sales_daily` の閉包 3 ノードがすべて table で、意味論のダイジェストが実行中のツールのものと同じ、書込みが不可分、方言が "googlesql"、エンジンが "bigquery" の版。 -/
def VersionValid (c : Checkers) (target : String) (v : VersionIdentity) (order : List String) :
    Prop :=
  ∃ g cfg, c.graph v.compiledArtifact = some g ∧ c.config v.configuration = some cfg ∧
    Dependency.checkClosure g target order = true ∧
    Dependency.closureIdentity g order = some v.closure ∧
    v.semanticsDigest = c.semantics ∧
    cfg.atomicWrites = true ∧ cfg.dialect = supportedDialect ∧ cfg.engine = supportedEngine ∧
    (∀ n ∈ order, supportedKind g n = true) ∧ ∀ n ∈ order, readsDeclared g c.resolve n = true

/-- 題名: 実装の版が検査済みで実行設定が対応範囲内かの計算が真であることと、その条件が成り立つことは同値

変数:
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
closure of the target, its identity is the recorded one, and the resolved definition of every node agrees
with the dependency graph (`readsDeclared`): its queries read declared dependencies, an
incremental query possibly the node's own table, and the declaration of the update is
consistent.

意味: 実装の版 `v` の入力が使えるかを計算する。依存グラフと実行設定が読めること、`order` が
`target` の依存閉包の正しい並びであること、その閉包の識別子が `v` の記録と一致すること、各ノードの解決済みの定義が依存グラフと合っていること
（クエリが読むテーブルが宣言された依存先であること。増分クエリは自分のテーブルの更新前の
状態を読んでもよい。増分更新の宣言に不整合が無いこと）。対応範囲内かどうかは含まない（それは
`environmentOk` と `closureStatus`）。

例: コンパイル成果物から依存グラフを読めなければ false。依存グラフに無いテーブルを読むクエリが
あれば false。増分クエリが自分のテーブルを読むのに、依存グラフにその参照が無ければ false。
キーの無い「キーによる更新と追加」も false。 -/
def identityOk (c : Checkers) (target : String) (v : VersionIdentity) (order : List String) :
    Bool :=
  match c.graph v.compiledArtifact, c.config v.configuration with
  | some g, some _ =>
    Dependency.checkClosure g target order && Dependency.closureIdentity g order == some v.closure &&
      order.all (readsDeclared g c.resolve)
  | _, _ => false

/-- The part of `versionOk` that is about the supported range: the semantics digest
(the version names the semantics the running tool has: `c.semantics`), atomic writes, the SQL dialect, the execution engine and the node kinds.

意味: 実装の版 `v` の実行環境が対応範囲内かを計算する。意味論のダイジェストが実行中のツールのもの
（`c.semantics`）と同じであること（別の意味論のもとでの検証は、このツールにはできない）、
書込みが不可分であること、SQL の方言と実行エンジンが対応済みのものであること、全ノードが対応
する種類（table、view、incremental）であること。依存グラフか実行設定が読めなければ false。
incremental のノードの更新方式に意味が定められていること（追加、キーによる更新と追加）は、
`closureStatus` が見る。

例: 閉包の中に operation のノードが一つでもあれば false。 -/
def environmentOk (c : Checkers) (v : VersionIdentity) (order : List String) : Bool :=
  match c.graph v.compiledArtifact, c.config v.configuration with
  | some g, some cfg =>
    v.semanticsDigest == c.semantics && cfg.atomicWrites &&
      cfg.dialect == supportedDialect && cfg.engine == supportedEngine &&
      order.all (supportedKind g)
  | _, _ => false

/-- 題名: 実装の版の検査は、その識別の検査と実行環境の検査の両方である

The check of a version is exactly the check of its identity together with the check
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
      targetSchema c r.impl.version r.spec.target == some rd.schema
  | none => false

def ReqTypeValid (c : Checkers) (r : Request) (p : PropSpec) : Prop :=
  ∃ rd, c.lib.req p.statement = some rd ∧ rd.target = r.spec.target ∧
    targetSchema c r.impl.version r.spec.target = some rd.schema
/-- 題名: 要件の型の確認（真偽値）が真になるのは、要件の型が正しいという性質が成り立つとき、かつそのときに限る -/

theorem reqTypeOk_iff (c : Checkers) (r : Request) (p : PropSpec) :
    reqTypeOk c r p = true ↔ ReqTypeValid c r p := by
  unfold reqTypeOk ReqTypeValid
  cases c.lib.req p.statement <;> simp

/-- The output columns of the target — their names, types and order — are those the statement
states. Names are compared exactly, letter case included: BigQuery ignores the case of a column
name, the readers of the table need not.

意味: 命題の文が述べる最終テーブルの列が、実装の SQL の出力の列と、数・順序・名前・型のすべてで一致するかを計算する。名前は、大文字と小文字の違いも区別して比べる（BigQuery は区別しないが、テーブルを読む側のシステムが区別することがある）。

例: 文が `order_id`、`amount_cents` の 2 列を述べ、SQL が `amount_cents`、`order_id` の順に出力すれば false。型がどちらも INT64 でも false。 -/
def outputColumnsOk (c : Checkers) (r : Request) (p : PropSpec) : Bool :=
  match c.lib.req p.statement with
  | some rd => c.outputColumns r.impl.version.compiledArtifact r.spec.target == some rd.columns
  | none => false

/-- 意味: 命題の文が述べる最終テーブルの列と、実装の SQL の出力の列の、食い違いの一覧。どちらかを読めなければ空。 -/
def statementColumnDifferences (c : Checkers) (r : Request) (p : PropSpec) : List ColumnDifference :=
  match c.lib.req p.statement, c.outputColumns r.impl.version.compiledArtifact r.spec.target with
  | some rd, some cs => columnDifferences rd.columns cs
  | _, _ => []

/-- 意味: 命題の文が述べる最終テーブルの列が、実装の SQL の出力の列と、数・順序・名前・型のすべてで一致すること。 -/
def OutputColumnsValid (c : Checkers) (r : Request) (p : PropSpec) : Prop :=
  ∃ rd, c.lib.req p.statement = some rd ∧
    c.outputColumns r.impl.version.compiledArtifact r.spec.target = some rd.columns

/-- 題名: 出力の列の確認（真偽値）が真になるのは、文が述べる列と SQL の出力の列が一致するとき、かつそのときに限る -/
theorem outputColumnsOk_iff (c : Checkers) (r : Request) (p : PropSpec) :
    outputColumnsOk c r p = true ↔ OutputColumnsValid c r p := by
  unfold outputColumnsOk OutputColumnsValid
  cases c.lib.req p.statement <;> simp

/-! ### The tables a stated assumption is about

An assumption declares the tables it is about (`AssumptionDef.declared`), and its truth
depends on those tables only (`AssumptionDef.holds_congr`). The verification checks that
every declared table is a **legitimate input** of the dependency closure of the target: an
ordinary input table that the closure reads, or the state before the run of an incremental
node of the closure. A table that the pipeline computes (the result of an upstream node)
is not an input: an assumption about it would be an assumption about a derived table, and
what holds of it is to be proved from the SQL. A name the closure does not read is not an
input either. -/

/-- 意味: 名前 `t` が、依存グラフ `g` と依存閉包の並び `order` のもとで、検証対象の正当な入力で
あるかを計算する。正当な入力は次の二つである。(1) 宣言されたソース（通常の入力テーブル）で、
閉包のどれかのノードが依存先として宣言しているもの。(2) 閉包のノードで種別が増分更新のもの:
その名前は、入力データベースでは、そのノードのテーブルの更新前の状態を指す。table・view の
ノードの名前、閉包に無い名前、閉包のどのノードも依存していないソースは、正当な入力ではない。

例: `mart.sales`（増分更新）が `stg.orders`（view）に依存し、`stg.orders` がソース `raw.orders` に
依存するとき、`raw.orders` と `mart.sales` は正当な入力。`stg.orders` は計算されるテーブルなので
正当な入力ではない。閉包が読まないソース `raw.customers` も正当な入力ではない。 -/
def legitimateInput (g : Dependency.Graph) (order : List String) (t : String) : Bool :=
  (g.sources.contains t && order.any fun n =>
    match g.find? n with
    | some nd => nd.declaredDeps.contains t
    | none => false) ||
  (order.contains t &&
    match g.find? t with
    | some nd => nd.kind == .incremental
    | none => false)

/-- 意味: 名前 `t` が検証対象の正当な入力である、という条件。(1) 宣言されたソースで、閉包の
どれかのノードが依存先として宣言している。または (2) 閉包のノードで、種別が増分更新である（その
名前は更新前の状態を指す）。`legitimateInput` が計算する内容と同じ。

例: ソース `raw.orders` を閉包のノード `stg.orders` が依存先として宣言していれば、`raw.orders` は
正当な入力。 -/
def LegitimateInput (g : Dependency.Graph) (order : List String) (t : String) : Prop :=
  (t ∈ g.sources ∧ ∃ n ∈ order, Dependency.Edge g n t) ∨
  (t ∈ order ∧ ∃ nd, g.find? t = some nd ∧ nd.kind = .incremental)

/-- 題名: テーブル名が正当な入力かの計算が真であることと、閉包が依存する宣言されたソースか閉包の増分更新ノードであることは同値

変数:
* `g` — コンパイル済み成果物から読んだ依存グラフ。例: stg.orders、mart.sales とソース raw.orders
* `order` — 依存閉包のノード名の並び。例: stg.orders、mart.sales の順
* `t` — テーブルの名前。例: raw.orders -/
theorem legitimateInput_iff (g : Dependency.Graph) (order : List String) (t : String) :
    legitimateInput g order t = true ↔ LegitimateInput g order t := by
  unfold legitimateInput LegitimateInput Dependency.Edge
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, List.any_eq_true]
  constructor
  · rintro (⟨hs, n, hn, h⟩ | ⟨ho, h⟩)
    · cases hf : g.find? n with
      | none => simp [hf] at h
      | some nd =>
        simp only [hf, List.contains_iff_mem] at h
        exact Or.inl ⟨hs, n, hn, nd, hf, h⟩
    · cases hf : g.find? t with
      | none => simp [hf] at h
      | some nd =>
        simp only [hf, beq_iff_eq] at h
        exact Or.inr ⟨ho, nd, rfl, h⟩
  · rintro (⟨hs, n, hn, nd, hf, h⟩ | ⟨ho, nd, hf, h⟩)
    · exact Or.inl ⟨hs, n, hn, by simp [hf, h]⟩
    · exact Or.inr ⟨ho, by simp [hf, h]⟩

/-- 意味: 仕様が明示した前提のどれについても、その前提が宣言したテーブル（内容を読むテーブルと、
存在しないと述べるテーブル）が、すべて検証対象の正当な入力であるかを計算する。依存グラフが
読めないとき、前提の定義が無いときは false。

例: 前提が `raw.customers` を宣言しているが、閉包のどのノードも `raw.customers` を読まないなら
false。 -/
def assumptionsScopedOk (c : Checkers) (r : Request) : Bool :=
  match c.graph r.impl.version.compiledArtifact with
  | some g => r.spec.allAssumptions.all fun a =>
      match c.lib.assume a with
      | some d => d.declared.all (legitimateInput g r.closureOrder)
      | none => false
  | none => false

/-- 意味: 仕様が明示した前提のどれについても、その前提が宣言したテーブルが、すべて検証対象の
正当な入力である、という条件。`assumptionsScopedOk` が計算する内容と同じ。

例: 前提 A1 が `raw.orders` を宣言し、`raw.orders` が閉包の読むソースである仕様。 -/
def AssumptionsScoped (c : Checkers) (r : Request) : Prop :=
  ∃ g, c.graph r.impl.version.compiledArtifact = some g ∧
    ∀ a ∈ r.spec.allAssumptions, ∃ d, c.lib.assume a = some d ∧
      ∀ t ∈ d.declared, LegitimateInput g r.closureOrder t

/-- 題名: 明示された前提が宣言するテーブルがすべて正当な入力かの計算が真であることと、その条件が成り立つことは同値

変数:
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem assumptionsScopedOk_iff (c : Checkers) (r : Request) :
    assumptionsScopedOk c r = true ↔ AssumptionsScoped c r := by
  unfold assumptionsScopedOk AssumptionsScoped
  cases hg : c.graph r.impl.version.compiledArtifact with
  | none => simp
  | some g =>
    simp only [List.all_eq_true, Option.some.injEq, exists_eq_left']
    constructor
    · intro h a ha
      have := h a ha
      cases hd : c.lib.assume a with
      | none => simp [hd] at this
      | some d =>
        simp only [hd, List.all_eq_true] at this
        exact ⟨d, rfl, fun t ht => (legitimateInput_iff g _ t).1 (this t ht)⟩
    · intro h a ha
      obtain ⟨d, hd, hall⟩ := h a ha
      simp only [hd, List.all_eq_true]
      exact fun t ht => (legitimateInput_iff g _ t).2 (hall t ht)

/-- 意味: 明示された前提の宣言のうち、検証対象の正当な入力でないテーブルを挙げた一覧（前提と、
そのテーブルの名前の組）。報告の診断に使う。依存グラフが読めないとき、定義の無い前提については、
何も挙げない（それらは別の条件が報告する）。

例: 前提 A3 が、閉包の読まない `raw.customers` を宣言していれば、（A3、`raw.customers`）。 -/
def assumptionScopeViolations (c : Checkers) (r : Request) : List ((String × Digest) × String) :=
  match c.graph r.impl.version.compiledArtifact with
  | some g => r.spec.allAssumptions.flatMap fun a =>
      match c.lib.assume a with
      | some d => (d.declared.filter fun t => !legitimateInput g r.closureOrder t).map fun t => (a, t)
      | none => []
  | none => []

/-- 意味: 仕様の命題のすべてについて、その文が要件ライブラリに定義され、依頼の対象テーブルについてのものであり、宣言した列（数、型、順序）が実装の対象テーブルのスキーマと一致すること、明示された前提がすべてライブラリに定義されていること、および明示された前提が宣言したテーブルがすべて検証対象の正当な入力であること（`assumptionsScopedOk`）を計算する。

例: 要件が 3 列を宣言しているのに実装の対象テーブルが 2 列なら false。前提が、依存閉包の読まないテーブルを宣言していれば false。 -/
def typesOk (c : Checkers) (r : Request) : Bool :=
  r.spec.propositions.all (reqTypeOk c r) &&
    (r.spec.allAssumptions.all fun a => (c.lib.assume a).isSome) && assumptionsScopedOk c r

def TypesValid (c : Checkers) (r : Request) : Prop :=
  (∀ p ∈ r.spec.propositions, ReqTypeValid c r p) ∧
  (∀ a ∈ r.spec.allAssumptions, ∃ d, c.lib.assume a = some d) ∧ AssumptionsScoped c r

/-- 題名: 命題の文と列・前提の定義・前提の対象テーブルの検査の計算が真であることと、その条件が成り立つことは同値 -/
theorem typesOk_iff (c : Checkers) (r : Request) : typesOk c r = true ↔ TypesValid c r := by
  simp [typesOk, TypesValid, List.all_eq_true, reqTypeOk_iff, Option.isSome_iff_exists,
    assumptionsScopedOk_iff, and_assoc]

/-- 意味: 仕様の命題のすべてについて、文が述べる最終テーブルの列が SQL の出力の列と一致すること（`outputColumnsOk`）を計算する。 -/
def columnsOk (c : Checkers) (r : Request) : Bool :=
  r.spec.propositions.all (outputColumnsOk c r)

/-- 題名: 出力の列の検査の計算が真であることと、どの命題の文が述べる列も SQL の出力の列と一致することは同値 -/
theorem columnsOk_iff (c : Checkers) (r : Request) :
    columnsOk c r = true ↔ ∀ p ∈ r.spec.propositions, OutputColumnsValid c r p := by
  simp [columnsOk, List.all_eq_true, outputColumnsOk_iff]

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
/-- 題名: 依存閉包が対応範囲内の状態であるのは、全ノードの定義を解決でき、変換でき、型が付き、どの更新方式にも意味があるとき、かつそのときに限る -/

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

/-- 題名: 依存閉包のノードの 1 つでも更新方式に意味が定められていなければ、閉包の状態は「対応していない更新方式」である

An update method without a formal meaning anywhere in the closure gives the status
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

意味: 命題 1 つの検査が、形式化された意味論の中で行われるかどうか。実装の版の入力が使えない（依存グラフや実行設定が読めない、依存閉包が成果物のものと一致しない）なら「入力が使えない」、実行環境が対応範囲外か依存閉包が翻訳できない（意味の定められていない更新方式を含む）なら「未対応」、命題の文が要件ライブラリに定義されていないか対象テーブルとその列の型に合わないなら「入力が使えない」、SQL の出力の列の名前が文の述べるものと違うなら「出力の列が仕様と違う」。どれにも当たらなければ「なし」で、そのときだけ証拠の判定が命題の結果になる。

例: 書込みが不可分でない実行設定なら「未対応」。依存閉包の記録がコンパイル済み成果物の依存グラフと一致しなければ「入力が使えない」。 -/
def propositionPrecheck (c : Checkers) (r : Request) (p : PropSpec) : Option NotProvedReason :=
  if identityOk c r.spec.target r.impl.version r.closureOrder = false then some .unusableInput
  else if environmentOk c r.impl.version r.closureOrder = false then some .unsupported
  else if closureStatus c r.impl.version ≠ .supported then some .unsupported
  else if reqTypeOk c r p = false then some .unusableInput
  else none

/-- 題名: 命題の事前の確認に問題が無いのは、実装の版が正しく、依存閉包が対応範囲内で、要件の文の列の型が対象テーブルと合うとき、かつそのときに限る

The precheck passes exactly when the implementation version is checked and supported, the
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

/-- 題名: 識別が合っていても、実行設定か依存閉包が対応範囲に無ければ、証拠への判定は「対応範囲外」である

Outside the supported range the verdict is UNSUPPORTED — never PROVED, and never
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

/-- 題名: 命題の事前の確認に問題が無ければ、証拠への判定は、その証拠を検査した判定そのものである

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 要件の命題 1 つ。例: 「売上金額は負にならない」という命題
* `e` — その命題についての証拠 1 件。例: カーネルの検査を通る証明を添えた証拠 -/
theorem requirementVerdict_checked (c : Checkers) (r : Request) (p : PropSpec)
    (e : ProofEvidence) (h : propositionPrecheck c r p = none) :
    requirementVerdict c r p e = evidenceVerdict c r.spec r.impl.version p e := by
  simp [requirementVerdict, h]

/-- 題名: 証拠への判定が証明済みか反証なら、命題の事前の確認に問題は無く、その判定は証拠を検査した判定である

**A piece of evidence is reported as PROVED or REFUTED only inside the formalized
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

/-- 題名: （検査器が健全なら）形式化された意味論の中で反証と判定された命題は、文が定義され、その版の意味論のもとで要件そのものが成り立たない

**A validated counterexample inside the formalized semantics refutes the requirement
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

/-- 題名: 証拠が「検査と監査を通り、明示された前提だけを使う証明」であるのは、証明であり、目標が今回の生成と一致し、カーネルと監査を通り、使う前提が明示されたものであるとき、かつそのときに限る

**「検査と監査を通り、明示された前提だけを使う証明」であるのは、証拠が証明であり、申告した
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

/-- 題名: 証拠に添えた充足可能性の成果物を差し替えても、検査を通った証明であるかどうかは変わらない

**充足可能性の証人の有無は、「検査と監査を通り、明示された前提だけを使う証明」であるかどうかを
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

/-- 題名: 検査を通り明示された前提だけを使う証明の判定は、「証明済み」「不明」「前提が矛盾」のどれかである

**検査と監査を通り、明示された前提だけを使う証明の判定は、「証明済み」「不明」「前提が矛盾」の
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

/-- 題名: （検査が意味論の中で行える命題で）判定「証明済み」の証拠と確認済みの反例の両方があれば、証拠の矛盾がある

**判定「証明済み」の証拠と確認済みの反例の両方がある命題には、証拠の矛盾がある**（その命題の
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

/-- 題名: （検査が意味論の中で行える命題で）ある命題に検査を通った証明と確認済みの反例の両方があれば、検査器は健全でない

**証拠の矛盾は、検査器が健全でないことを意味する。** ある命題に、検査と監査を通り明示された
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

/-! ### Satisfiability of an assumption set: witness and contradiction both accepted

A piece of evidence carries up to two satisfiability artifacts: one about the assumption
set stated for its proposition (`statedSat`) and one about the set its proof uses
(`usedSat`). Each is read only when the evidence is a proof accepted for the goal generated
in this run that uses only stated assumptions (declared goal equal to the generated one,
kernel check and audit passed, every used assumption stated: `checkedProof`), and only for
a proposition whose verification takes place inside the formalized semantics.

The anomaly (owner decisions 2026-12-12, fifth directive, and 2026-12-13, sixth directive)
is about **assumption sets**, not about one proposition or one of the two artifacts: a
satisfiability witness for a set `W` and a proof of contradiction for a set `C` contained
in `W` were both judged valid — whichever of the two artifacts carries them, and whichever
proposition's evidence carries them. "Contained" is containment of sets of assumption
identities (`subAssumptions`): order and repetition do not matter, and the case `C = W`
(`sameAssumptions`) is included. A model of `W` is a model of every subset of `W`, so
sound checkers cannot give both answers (`satConflict_unsound`). The other direction is
**not** an anomaly: a contradiction of a set next to a witness of a strict subset of it is
consistent (a larger set of assumptions may be contradictory while a part of it is
satisfiable).

Only sets **within the stated assumptions** are counted (`carriesSat_within`): the set
stated for a proposition, or the set used by a proof that uses only stated assumptions.
The artifacts that come with a proof using an assumption the specification does not state
take part in nothing (`unstated_carries_nothing`): such a proof is rejected as a proof of
the requirement, and what is attached to it never turns another, correct proof into
conflicting evidence (owner decision 2026-12-13: evidence that depends on an assumption
the specification does not state does not prevent a legitimate proof from being
established; it stays in the diagnostics of the report — in the row of its proposition).

Both sides are evidence **for the goal generated in this run** and are read under one
interpretation: a counted artifact comes with a proof whose declared goal equals the
generated goal — the same implementation version, hence the same semantics digest, the
same statement and target (`satOf_accepted`, `carriesSat_current_goal`); evidence declared
for another implementation or another semantics digest is never counted. And an
assumption identity means, on both sides, the definition the one requirement library of
the request gives it (`Checkers.lib`, equal to `E.lib` for sound checkers): the witness
checker and the refutation checker are judged against the same `satDenote E`
(`CheckersSound.satWitness`, `CheckersSound.satRefutation`), so "the same assumption
identity" is the same assumption definition. -/

/-- 意味: 証拠の提出物が証明であるとき、その証明が使うと申告する前提の一覧。証明でなければ空。
検査器が検査する証明目標は、この一覧をちょうど仮定に持つ目標である。

例: 前提 A1 だけを使う証明なら、A1 の一件。 -/
def Artifact.used : Artifact → AssumptionSet
  | .proof _ used => used
  | _ => []

/-- 意味: 証拠 `e` に添えられた、命題 `p` に明示された前提の充足可能性の検査結果。証拠が、今回
生成した証明目標について証明検査と監査を通り、明示された前提だけを使う証明であるときだけ読む
（`Observation.statedSat`）。検査の対象は、命題に明示された前提の集合（`s.statedFor p`）である。
仕様に無い前提を使う証明に添えられたものは読まない（結果は「未検査」）。

例: 検査を通り明示された前提だけを使う証明に、明示された前提をすべて満たす実例が添えられ、検査器が
それを有効と判定すれば「確認済み」。矛盾の証明が添えられ、有効と判定されれば「矛盾」。 -/
def statedSatOf (c : Checkers) (s : SpecIdentity) (v : VersionIdentity) (p : PropSpec)
    (e : ProofEvidence) : SatResult :=
  (observeWith c (s.statedFor p) (genGoal s v p) e.goal e.artifact e.statedSat
    e.usedSat).statedSat

/-- 意味: 証拠 `e` に添えられた、その証明が使った前提の集合（`e.artifact.used`）の充足可能性の
検査結果。証拠が、今回生成した証明目標について証明検査と監査を通り、明示された前提だけを使う証明で
あるときだけ読む（`Observation.usedSat`）。したがって、読まれるのは、明示された前提の範囲内の集合に
ついての結果だけである。仕様に無い前提を使う証明に添えられたものは読まない（結果は「未検査」）。

例: 検査を通り明示された前提だけを使う証明に、その証明が使った前提 A1 の矛盾の証明が添えられ、有効と
判定されれば「矛盾」。 -/
def usedSatOf (c : Checkers) (s : SpecIdentity) (v : VersionIdentity) (p : PropSpec)
    (e : ProofEvidence) : SatResult :=
  (observeWith c (s.statedFor p) (genGoal s v p) e.goal e.artifact e.statedSat
    e.usedSat).usedSat

/-- 題名: 明示された前提の充足可能性が「確認済み」「矛盾」なら、検査器がその前提の集合について証人・矛盾の証明を有効と判定している

**明示された前提の充足可能性の検査結果が「確認済み」なら、検査器がその証人を、「矛盾」なら、
その矛盾の証明を、命題に明示された前提の集合について有効と判定している。**（逆向きは述べていない。）

変数:
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `s` — 検証する現在の仕様の識別情報。例: sales_daily の現在の仕様
* `v` — 検証する実装の版。例: 実装の版 v12
* `p` — 要件の命題。例: 要件 REQ-SALES-01 の事後条件
* `e` — その命題についての証拠。例: 充足可能性の証人を添えた証明
* `d` — 証拠に添えられた充足可能性の成果物の識別子。例: 前提をすべて満たす実例の識別子 -/
theorem statedSatOf_checked (c : Checkers) (s : SpecIdentity) (v : VersionIdentity)
    (p : PropSpec) (e : ProofEvidence) :
    (statedSatOf c s v p e = .witnessed →
      ∃ d, e.statedSat = .witness d ∧ c.satWitness (s.statedFor p) d = true) ∧
    (statedSatOf c s v p e = .contradictory →
      ∃ d, e.statedSat = .contradiction d ∧ c.satRefutation (s.statedFor p) d = true) := by
  unfold statedSatOf
  cases ha : e.artifact with
  | proof prf used =>
    simp only [observeWith, Observation.statedSat]
    cases hb : (e.goal == genGoal s v p used &&
        (c.kernel (genGoal s v p used) prf && c.audit prf) &&
        withinStated (s.statedFor p) used) with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      refine ⟨satResult_witnessed, fun h => ?_⟩
      cases hs : e.statedSat with
      | witness d => cases hw : c.satWitness (s.statedFor p) d <;> simp_all [satResult]
      | contradiction d =>
        refine ⟨d, rfl, ?_⟩
        cases hr : c.satRefutation (s.statedFor p) d <;> simp_all [satResult]
      | none => simp [hs, satResult] at h
  | counterexample w => simp [observeWith, Observation.statedSat]
  | timeout | exhausted | unsupported | toolFailure => simp [observeWith, Observation.statedSat]

/-- 題名: 証明が使った前提の充足可能性が「確認済み」「矛盾」なら、検査器がその集合について証人・矛盾の証明を有効と判定している

**証明が使った前提の充足可能性の検査結果が「確認済み」なら、検査器がその証人を、「矛盾」なら、
その矛盾の証明を、その証明が使った前提の集合について有効と判定している。**（逆向きは述べていない。）

変数:
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `s` — 検証する現在の仕様の識別情報。例: sales_daily の現在の仕様
* `v` — 検証する実装の版。例: 実装の版 v12
* `p` — 要件の命題。例: 要件 REQ-SALES-01 の事後条件
* `e` — その命題についての証拠。例: 使った前提の矛盾の証明を添えた証明
* `d` — 証拠に添えられた充足可能性の成果物の識別子。例: 矛盾の証明の識別子 -/
theorem usedSatOf_checked (c : Checkers) (s : SpecIdentity) (v : VersionIdentity)
    (p : PropSpec) (e : ProofEvidence) :
    (usedSatOf c s v p e = .witnessed →
      ∃ d, e.usedSat = .witness d ∧ c.satWitness e.artifact.used d = true) ∧
    (usedSatOf c s v p e = .contradictory →
      ∃ d, e.usedSat = .contradiction d ∧ c.satRefutation e.artifact.used d = true) := by
  unfold usedSatOf
  cases ha : e.artifact with
  | proof prf used =>
    simp only [observeWith, Observation.usedSat, Artifact.used]
    cases hb : (e.goal == genGoal s v p used &&
        (c.kernel (genGoal s v p used) prf && c.audit prf) &&
        withinStated (s.statedFor p) used) with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      refine ⟨satResult_witnessed, fun h => ?_⟩
      cases hs : e.usedSat with
      | witness d => cases hw : c.satWitness used d <;> simp_all [satResult]
      | contradiction d =>
        refine ⟨d, rfl, ?_⟩
        cases hr : c.satRefutation used d <;> simp_all [satResult]
      | none => simp [hs, satResult] at h
  | counterexample w => simp [observeWith, Observation.usedSat]
  | timeout | exhausted | unsupported | toolFailure => simp [observeWith, Observation.usedSat]

/-- 題名: 充足可能性の検査結果が読まれる証拠は、今回の証明目標について検査を通り、明示された前提だけを使う証明だけである

**充足可能性の検査結果が読まれる証拠は、今回生成した証明目標について証明検査と監査を通り、
明示された前提だけを使う証明だけである。** 明示された前提についての結果でも、証明が使った前提に
ついての結果でも、「未検査」でなければ、証拠は証明であり、申告した証明目標は今回生成した証明目標と
一致し、カーネルの検査と監査を通っており、証明が使った前提はどれも命題に明示された前提である。別の
証明目標（別の実装の版など）を申告した証拠、検査に通らない証明、仕様に無い前提を使う証明に添え
られた証人や矛盾の証明は、読まれない。

変数:
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `s` — 検証する現在の仕様の識別情報。例: sales_daily の現在の仕様
* `v` — 検証する実装の版。例: 実装の版 v12
* `p` — 要件の命題。例: 要件 REQ-SALES-01 の事後条件
* `e` — その命題についての証拠。例: 充足可能性の証人を添えた証明
* `prf` — 証拠に含まれる証明の識別子。例: 提出された証明ファイルの識別子
* `used` — 証明が使った前提の集合。例: 明示された前提 3 つのうち、証明が使った 2 つ -/
theorem satOf_accepted (c : Checkers) (s : SpecIdentity) (v : VersionIdentity)
    (p : PropSpec) (e : ProofEvidence)
    (h : statedSatOf c s v p e ≠ .unchecked ∨ usedSatOf c s v p e ≠ .unchecked) :
    ∃ prf used, e.artifact = .proof prf used ∧ e.goal = genGoal s v p used ∧
      c.kernel (genGoal s v p used) prf = true ∧ c.audit prf = true ∧
      withinStated (s.statedFor p) used = true :=
  (checkedProof_iff c s v p e).1 (Observation.sat_checkedProof _ h)

/-- The evidence `e`, presented for proposition `p`, carries the result `x` of a
satisfiability check about the assumption set `S`: either `S` is (as a set) the set stated
for `p` and the artifact about the stated set has the result `x`, or `S` is (as a set) the
set the proof uses and the artifact about the used set has the result `x`. Both results
are read only from a proof that passes the checks and uses only stated assumptions
(`statedSatOf`, `usedSatOf`), so for a result other than "unchecked" the set `S` lies
within the assumptions stated for `p` (`carriesSat_within`).

意味: 命題 `p` に出された証拠 `e` が、前提の集合 `S` についての充足可能性の検査結果 `x` を持つこと。
次のどちらかである。(1) `S` が `p` に明示された前提の集合と（集合として）同じで、明示された前提に
ついての検査結果が `x`。(2) `S` が `e` の証明が使った前提の集合と（集合として）同じで、使った前提に
ついての検査結果が `x`。集合として同じとは、並び順と重複を除いて同じ前提の識別からなることである
（`sameAssumptions`）。どちらの検査結果も、今回生成した証明目標について証明検査と監査を通り、
明示された前提だけを使う証明に添えられたものだけが「確認済み」「矛盾」になる（`satOf_accepted`）。
したがって、「確認済み」か「矛盾」を持つ集合 `S` は、`p` に明示された前提の範囲内にある
（`carriesSat_within`）。仕様に無い前提を使う証明は、どの集合についても何も持たない
（`unstated_carries_nothing`）。

例: 明示された前提が A1・A2 の命題に、A1 だけを使う証明が出され、A1・A2 を満たす実例と、A1 の矛盾の
証明が添えられて、どちらも有効と判定された。この証拠は、集合 A1・A2 について「確認済み」を、集合
A1 について「矛盾」を持つ。 -/
def CarriesSat (c : Checkers) (r : Request) (p : PropSpec) (e : ProofEvidence)
    (S : AssumptionSet) (x : SatResult) : Prop :=
  (sameAssumptions (r.spec.statedFor p) S = true ∧
      statedSatOf c r.spec r.impl.version p e = x) ∨
    (sameAssumptions e.artifact.used S = true ∧ usedSatOf c r.spec r.impl.version p e = x)

instance (c : Checkers) (r : Request) (p : PropSpec) (e : ProofEvidence) (S : AssumptionSet)
    (x : SatResult) : Decidable (CarriesSat c r p e S x) :=
  inferInstanceAs (Decidable
    ((sameAssumptions (r.spec.statedFor p) S = true ∧
        statedSatOf c r.spec r.impl.version p e = x) ∨
      (sameAssumptions e.artifact.used S = true ∧ usedSatOf c r.spec r.impl.version p e = x)))

/-- 変数:
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 要件の命題。例: 要件 REQ-SALES-01 の事後条件
* `e` — その命題についての証拠。例: 充足可能性の証人を添えた証明
* `S` — 前提の集合。例: A1・A2
* `T` — `S` と集合として同じ前提の並び。例: A2・A1
* `x` — 充足可能性の検査結果。例: 「確認済み」 -/
theorem CarriesSat.congr {c : Checkers} {r : Request} {p : PropSpec} {e : ProofEvidence}
    {S T : AssumptionSet} {x : SatResult} (hST : sameAssumptions S T = true)
    (h : CarriesSat c r p e S x) : CarriesSat c r p e T x :=
  h.imp (fun h => ⟨sameAssumptions_trans h.1 hST, h.2⟩)
    (fun h => ⟨sameAssumptions_trans h.1 hST, h.2⟩)

/-- 題名: 集合として同じ 2 つの前提の並びは、同時に成り立ちうるかどうかも同じである

変数:
* `E` — 信頼される翻訳。例: 前提の識別子を条件に対応づける翻訳
* `S` — 前提の集合。例: A1・A2
* `T` — `S` と集合として同じ前提の並び。例: A2・A1 -/
theorem satDenote_congr (E : Elab) {S T : AssumptionSet} (h : sameAssumptions S T = true) :
    satDenote E S ↔ satDenote E T := by
  have hm := (sameAssumptions_iff S T).1 h
  exact ⟨fun ⟨db, hdb⟩ => ⟨db, fun a ha => hdb a ((hm a).2 ha)⟩,
    fun ⟨db, hdb⟩ => ⟨db, fun a ha => hdb a ((hm a).1 ha)⟩⟩

/-- 題名: 前提の集合が同時に成り立ちうるなら、その部分集合も同時に成り立ちうる

**前提の集合が同時に成り立ちうるなら、その部分集合も同時に成り立ちうる。** 前提をすべて
満たす入力は、その一部の前提もすべて満たすからである。前提の識別は、一つの要件ライブラリ
（`E.lib`）の定義で解釈する。逆は成り立たない: 部分集合が同時に成り立ちえても、前提を足した
集合は矛盾しうる。

変数:
* `E` — 信頼される翻訳。例: 前提の識別子を条件に対応づける翻訳
* `C` — 前提の集合。例: A1
* `W` — `C` を含む前提の集合。例: A1・A2 -/
theorem satDenote_mono (E : Elab) {C W : AssumptionSet} (h : subAssumptions C W = true) :
    satDenote E W → satDenote E C :=
  fun ⟨db, hdb⟩ => ⟨db, asDenote_mono ((subAssumptions_iff C W).1 h) hdb⟩

/-- 題名: 証拠が前提の集合について証人（または矛盾の証明）を持つなら、検査器は集合として同じ前提の並びについてそれを有効と判定している

**証拠が前提の集合 `S` について「確認済み」を持つなら、検査器は、`S` と集合として同じ前提の
並びについて、充足可能性の証人を有効と判定している。「矛盾」を持つなら、矛盾の証明を有効と判定
している。**

変数:
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 要件の命題。例: 要件 REQ-SALES-01 の事後条件
* `e` — その命題についての証拠。例: 充足可能性の証人を添えた証明
* `S` — 前提の集合。例: A1・A2
* `T` — 検査器が判定した前提の並び（`S` と集合として同じ）。例: A2・A1
* `d` — 証拠に添えられた充足可能性の成果物の識別子。例: 前提をすべて満たす実例の識別子 -/
theorem carriesSat_checked (c : Checkers) (r : Request) (p : PropSpec) (e : ProofEvidence)
    (S : AssumptionSet) :
    (CarriesSat c r p e S .witnessed →
      ∃ T d, sameAssumptions T S = true ∧ c.satWitness T d = true) ∧
    (CarriesSat c r p e S .contradictory →
      ∃ T d, sameAssumptions T S = true ∧ c.satRefutation T d = true) := by
  constructor
  · rintro (⟨hs, hx⟩ | ⟨hs, hx⟩)
    · obtain ⟨d, _, hd⟩ := (statedSatOf_checked c _ _ p e).1 hx
      exact ⟨_, d, hs, hd⟩
    · obtain ⟨d, _, hd⟩ := (usedSatOf_checked c _ _ p e).1 hx
      exact ⟨_, d, hs, hd⟩
  · rintro (⟨hs, hx⟩ | ⟨hs, hx⟩)
    · obtain ⟨d, _, hd⟩ := (statedSatOf_checked c _ _ p e).2 hx
      exact ⟨_, d, hs, hd⟩
    · obtain ⟨d, _, hd⟩ := (usedSatOf_checked c _ _ p e).2 hx
      exact ⟨_, d, hs, hd⟩

/-- 題名: 前提の集合について証人か矛盾の証明を持つと数えられる証拠は、検査を通った証明で、その集合は明示された前提の範囲内にある

**証拠が前提の集合 `S` について「確認済み」か「矛盾」を持つなら、その証拠は、検査と監査を通り
明示された前提だけを使う証明であり、`S` の前提はどれも、その命題に明示された前提である。** 数え
られる前提の集合は、明示された前提の範囲内のものだけである。

変数:
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 要件の命題。例: 要件 REQ-SALES-01 の事後条件
* `e` — その命題についての証拠。例: 充足可能性の証人を添えた証明
* `S` — 前提の集合。例: A1・A2
* `x` — 充足可能性の検査結果（「確認済み」か「矛盾」）。例: 「確認済み」
* `a` — `S` にある前提一件の識別。例: 名前 A1 とその定義の識別子の組 -/
theorem carriesSat_within (c : Checkers) (r : Request) (p : PropSpec) (e : ProofEvidence)
    (S : AssumptionSet) (x : SatResult) (hx : x ≠ .unchecked) (h : CarriesSat c r p e S x) :
    checkedProof c r.spec r.impl.version p e = true ∧ ∀ a ∈ S, a ∈ r.spec.statedFor p := by
  have hne : statedSatOf c r.spec r.impl.version p e ≠ .unchecked ∨
      usedSatOf c r.spec r.impl.version p e ≠ .unchecked := by
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl (fun h' => hx (h ▸ h'))
    · exact Or.inr (fun h' => hx (h ▸ h'))
  have hcp : checkedProof c r.spec r.impl.version p e = true :=
    Observation.sat_checkedProof _ hne
  obtain ⟨prf, used, ha, _, _, _, hw⟩ := (checkedProof_iff c _ _ p e).1 hcp
  refine ⟨hcp, fun a haS => ?_⟩
  rcases h with ⟨hs, _⟩ | ⟨hs, _⟩
  · exact ((sameAssumptions_iff _ _).1 hs a).2 haS
  · have hmem : a ∈ e.artifact.used := ((sameAssumptions_iff _ _).1 hs a).2 haS
    rw [ha] at hmem
    exact withinStated_sub hw a hmem

/-- 題名: 数えられる充足可能性の証人と矛盾の証明は、今回生成した証明目標についての証明に添えられたものだけである

**数えられる充足可能性の証人と矛盾の証明は、今回生成した証明目標についての証拠に添えられた
ものだけである。** 証拠が前提の集合 `S` について「確認済み」か「矛盾」を持つなら、その証拠は
証明であり、申告した証明目標は、現在の仕様と検証中の実装の版から今回生成した証明目標そのもので
ある。したがって、申告した証明目標の実装の版は検証中の実装の版であり、意味論のダイジェストも
同じである。別の実装の版や、別の意味論のダイジェストのもとの証明目標を申告した証拠に添えられた
証人や矛盾の証明は、数えない。充足可能性の検査器が判定するのは、依頼の一つの要件ライブラリ
（`Checkers.lib`）が定める前提の定義についてであり（`CheckersSound.satWitness`、
`CheckersSound.satRefutation`）、証人の側と矛盾の証明の側で、同じ前提の識別は同じ定義を指す。

変数:
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 要件の命題。例: 要件 REQ-SALES-01 の事後条件
* `e` — その命題についての証拠。例: 充足可能性の証人を添えた証明
* `S` — 前提の集合。例: A1・A2
* `x` — 充足可能性の検査結果（「確認済み」か「矛盾」）。例: 「確認済み」
* `prf` — 証拠に含まれる証明の識別子。例: 提出された証明ファイルの識別子
* `used` — 証明が使った前提の集合。例: A1 -/
theorem carriesSat_current_goal (c : Checkers) (r : Request) (p : PropSpec) (e : ProofEvidence)
    (S : AssumptionSet) (x : SatResult) (hx : x ≠ .unchecked) (h : CarriesSat c r p e S x) :
    ∃ prf used, e.artifact = .proof prf used ∧
      e.goal = genGoal r.spec r.impl.version p used ∧
      e.goal.impl = r.impl.version ∧
      e.goal.impl.semanticsDigest = r.impl.version.semanticsDigest ∧
      e.goal.statement = p.statement ∧ e.goal.target = r.spec.target := by
  obtain ⟨hcp, _⟩ := carriesSat_within c r p e S x hx h
  obtain ⟨prf, used, ha, hg, _, _, _⟩ := (checkedProof_iff c _ _ p e).1 hcp
  exact ⟨prf, used, ha, hg, by rw [hg]; rfl, by rw [hg]; rfl, by rw [hg]; rfl, by rw [hg]; rfl⟩

/-- 題名: 仕様に無い前提を使う証明は、どの前提の集合についても、充足可能性の証人も矛盾の証明も持つと数えられない

**仕様に無い前提を使う証明は、どの前提の集合についても、充足可能性の証人も矛盾の証明も持た
ない。** その証明に添えられた証人や矛盾の証明が検査器に有効と判定されていても、数えない。添え
られたものが、証明の使った集合（仕様に無い前提を含む）についてのものでも、命題に明示された集合に
ついてのものでも同じである。

変数:
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 要件の命題。例: 要件 REQ-SALES-01 の事後条件
* `e` — その命題についての証拠。例: 仕様に無い前提 A9 を使い、矛盾の証明を添えた証明
* `S` — 前提の集合。例: A1・A9
* `x` — 充足可能性の検査結果（「確認済み」か「矛盾」）。例: 「矛盾」 -/
theorem unstated_carries_nothing (c : Checkers) (r : Request) (p : PropSpec) (e : ProofEvidence)
    (S : AssumptionSet) (x : SatResult) (hx : x ≠ .unchecked)
    (hu : withinStated (r.spec.statedFor p) e.artifact.used = false) :
    ¬ CarriesSat c r p e S x := by
  intro h
  obtain ⟨hcp, _⟩ := carriesSat_within c r p e S x hx h
  obtain ⟨prf, used, ha, _, _, _, hw⟩ := (checkedProof_iff c _ _ p e).1 hcp
  rw [ha] at hu
  exact Bool.false_ne_true (hu.symm.trans hw)

/-- **証拠が前提の集合について「矛盾」を持つなら、その証拠の判定は「前提が矛盾」である。** 数え
られる矛盾の証明は、明示された前提だけを使う証明に添えられたものだけなので、明示された集合に
ついてのものでも、証明が使った集合についてのものでも、判定の定義により「前提が矛盾」になる。
したがって、その命題は「証明済み」にならず、その依頼の検証は成立しない。

変数:
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 要件の命題。例: 要件 REQ-SALES-01 の事後条件
* `e` — その命題についての証拠。例: 使った前提 A1 の矛盾の証明を添えた証明
* `S` — 前提の集合。例: A1 -/
theorem carriesSat_contradictory_invalid (c : Checkers) (r : Request) (p : PropSpec)
    (e : ProofEvidence) (S : AssumptionSet) (h : CarriesSat c r p e S .contradictory) :
    evidenceVerdict c r.spec r.impl.version p e = .invalidAssumptions :=
  sat_contradictory_invalid _ (h.imp (·.2) (·.2))

/-- Somewhere in the evidence of the request, the result `x` of a satisfiability check
about the assumption set `S` was judged valid: by a piece of evidence presented for a
proposition of the specification whose verification takes place inside the formalized
semantics.

意味: 依頼の証拠のどこかで、前提の集合 `S` についての充足可能性の検査結果 `x` が有効と判定されて
いること。仕様の命題のどれかについて、その命題の検査が形式化された意味論の中で行え
（`propositionPrecheck`）、その命題に出された証拠が `S` について `x` を持つ（`CarriesSat`）。どの
命題の証拠かは問わない。数えるのは、検査と監査を通り明示された前提だけを使う証明に添えられた
ものだけなので、`S` は、その証拠が出された命題に明示された前提の範囲内にある。

例: 命題 P1 と P2 の明示された前提がどちらも A1 で、P2 の証明に A1 の矛盾の証明が添えられて有効と
判定されていれば、集合 A1 について「矛盾」が成り立つ。 -/
def HasSatClaim (c : Checkers) (r : Request) (S : AssumptionSet) (x : SatResult) : Prop :=
  ∃ p ∈ r.spec.propositions, (∃ e ∈ r.evidence, e.key = p.key ∧ CarriesSat c r p e S x) ∧
    propositionPrecheck c r p = none

instance (c : Checkers) (r : Request) (S : AssumptionSet) (x : SatResult) :
    Decidable (HasSatClaim c r S x) :=
  inferInstanceAs (Decidable (∃ p ∈ r.spec.propositions,
    (∃ e ∈ r.evidence, e.key = p.key ∧ CarriesSat c r p e S x) ∧
      propositionPrecheck c r p = none))

/-- 変数:
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `S` — 前提の集合。例: A1・A2
* `T` — `S` と集合として同じ前提の並び。例: A2・A1
* `x` — 充足可能性の検査結果。例: 「矛盾」 -/
theorem HasSatClaim.congr {c : Checkers} {r : Request} {S T : AssumptionSet} {x : SatResult}
    (hST : sameAssumptions S T = true) (h : HasSatClaim c r S x) : HasSatClaim c r T x := by
  obtain ⟨p, hp, ⟨e, he, hk, hc⟩, hpre⟩ := h
  exact ⟨p, hp, ⟨e, he, hk, hc.congr hST⟩, hpre⟩

/-- **ある前提の集合の矛盾の証明が依頼の証拠のどこかで有効と判定されているなら、仕様のある命題に、
判定「前提が矛盾」の証拠がある。** その命題の検査は形式化された意味論の中で行える。したがって、
その命題は「証明済み」にならず、検証は成立しない。

変数:
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `S` — 前提の集合。例: A1
* `q` — 矛盾の証明を添えた証拠が出された、仕様の命題。例: 要件 REQ-SALES-02 の事後条件 -/
theorem hasSatClaim_contradictory_invalid (c : Checkers) (r : Request) (S : AssumptionSet)
    (h : HasSatClaim c r S .contradictory) :
    ∃ q ∈ r.spec.propositions, propositionPrecheck c r q = none ∧
      HasVerdict c r q .invalidAssumptions := by
  obtain ⟨q, hq, ⟨e, he, hk, hc⟩, hpre⟩ := h
  exact ⟨q, hq, hpre, e, he, hk, carriesSat_contradictory_invalid c r q e S hc⟩

/-- Somewhere in the evidence of the request, a proof of contradiction was judged valid
for an assumption set contained in `W` (`subAssumptions`; `W` itself included).

意味: 依頼の証拠のどこかで、前提の集合 `W` に含まれる集合（`W` と同じ集合を含む）についての矛盾の
証明が有効と判定されていること。仕様の命題のどれかについて、その命題の検査が形式化された意味論の
中で行え、その命題に出された証拠が、命題に明示された前提の集合か、その証明が使った前提の集合に
ついて「矛盾」を持ち、その集合が（集合として）`W` に含まれる。数えるのは、検査と監査を通り
明示された前提だけを使う証明に添えられたものだけである。

例: `W` が A1・A2 で、命題 P2 の証明（A1 だけを使う）に A1 の矛盾の証明が添えられて有効と判定
されていれば成り立つ。 -/
def HasSubContradiction (c : Checkers) (r : Request) (W : AssumptionSet) : Prop :=
  ∃ q ∈ r.spec.propositions, (∃ e ∈ r.evidence, e.key = q.key ∧
    ∃ C ∈ [r.spec.statedFor q, e.artifact.used],
      subAssumptions C W = true ∧ CarriesSat c r q e C .contradictory) ∧
    propositionPrecheck c r q = none

instance (c : Checkers) (r : Request) (W : AssumptionSet) :
    Decidable (HasSubContradiction c r W) :=
  inferInstanceAs (Decidable (∃ q ∈ r.spec.propositions, (∃ e ∈ r.evidence, e.key = q.key ∧
    ∃ C ∈ [r.spec.statedFor q, e.artifact.used],
      subAssumptions C W = true ∧ CarriesSat c r q e C .contradictory) ∧
    propositionPrecheck c r q = none))

/-- Somewhere in the evidence of the request, a satisfiability witness was judged valid
for an assumption set that contains `C` (`subAssumptions`; `C` itself included).

意味: 依頼の証拠のどこかで、前提の集合 `C` を含む集合（`C` と同じ集合を含む）についての充足
可能性の証人が有効と判定されていること。仕様の命題のどれかについて、その命題の検査が形式化
された意味論の中で行え、その命題に出された証拠が、命題に明示された前提の集合か、その証明が
使った前提の集合について「確認済み」を持ち、`C` が（集合として）その集合に含まれる。数えるのは、
検査と監査を通り明示された前提だけを使う証明に添えられたものだけである。

例: `C` が A1 で、命題 P1（明示された前提は A1・A2）の証明に A1・A2 を満たす実例が添えられて
有効と判定されていれば成り立つ。 -/
def HasSuperWitness (c : Checkers) (r : Request) (C : AssumptionSet) : Prop :=
  ∃ q ∈ r.spec.propositions, (∃ e ∈ r.evidence, e.key = q.key ∧
    ∃ W ∈ [r.spec.statedFor q, e.artifact.used],
      subAssumptions C W = true ∧ CarriesSat c r q e W .witnessed) ∧
    propositionPrecheck c r q = none

instance (c : Checkers) (r : Request) (C : AssumptionSet) :
    Decidable (HasSuperWitness c r C) :=
  inferInstanceAs (Decidable (∃ q ∈ r.spec.propositions, (∃ e ∈ r.evidence, e.key = q.key ∧
    ∃ W ∈ [r.spec.statedFor q, e.artifact.used],
      subAssumptions C W = true ∧ CarriesSat c r q e W .witnessed) ∧
    propositionPrecheck c r q = none))

/-- 変数:
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 要件の命題。例: 要件 REQ-SALES-01 の事後条件
* `e` — その命題についての証拠。例: 充足可能性の証人を添えた証明
* `S` — 前提の集合。例: A1・A2
* `x` — 充足可能性の検査結果（「確認済み」か「矛盾」）。例: 「確認済み」 -/
theorem carriesSat_own_set {c : Checkers} {r : Request} {p : PropSpec} {e : ProofEvidence}
    {S : AssumptionSet} {x : SatResult} (h : CarriesSat c r p e S x) :
    ∃ T ∈ [r.spec.statedFor p, e.artifact.used], sameAssumptions T S = true ∧
      CarriesSat c r p e T x := by
  rcases h with ⟨hs, hx⟩ | ⟨hs, hx⟩
  · exact ⟨_, by simp, hs, Or.inl ⟨sameAssumptions_refl _, hx⟩⟩
  · exact ⟨_, by simp, hs, Or.inr ⟨sameAssumptions_refl _, hx⟩⟩

/-- 題名: 集合に含まれる集合の矛盾の証明が依頼で有効と判定されているのは、そのような集合のどれかについて矛盾の証明が有効なとき、かつそのときに限る

**`W` に含まれる集合の矛盾の証明が依頼の証拠のどこかで有効と判定されているのは、`W` に
（集合として）含まれるある前提の集合について、矛盾の証明が有効と判定されているとき、かつその
ときに限る。**

変数:
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `W` — 前提の集合。例: A1・A2
* `C` — `W` に含まれる、矛盾の証明が有効と判定された前提の集合。例: A1 -/
theorem hasSubContradiction_iff (c : Checkers) (r : Request) (W : AssumptionSet) :
    HasSubContradiction c r W ↔
      ∃ C, subAssumptions C W = true ∧ HasSatClaim c r C .contradictory := by
  constructor
  · rintro ⟨q, hq, ⟨e, he, hk, C, _, hsub, hc⟩, hpre⟩
    exact ⟨C, hsub, q, hq, ⟨e, he, hk, hc⟩, hpre⟩
  · rintro ⟨C, hsub, q, hq, ⟨e, he, hk, hc⟩, hpre⟩
    obtain ⟨T, hT, hTC, hcT⟩ := carriesSat_own_set hc
    exact ⟨q, hq, ⟨e, he, hk, T, hT,
      subAssumptions_trans ((sameAssumptions_iff_sub T C).1 hTC).1 hsub, hcT⟩, hpre⟩

/-- 題名: 集合を含む集合の証人が依頼で有効と判定されているのは、そのような集合のどれかについて証人が有効なとき、かつそのときに限る

**`C` を含む集合の充足可能性の証人が依頼の証拠のどこかで有効と判定されているのは、`C` を
（集合として）含むある前提の集合について、証人が有効と判定されているとき、かつそのときに限る。**

変数:
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `C` — 前提の集合。例: A1
* `W` — `C` を含む、証人が有効と判定された前提の集合。例: A1・A2 -/
theorem hasSuperWitness_iff (c : Checkers) (r : Request) (C : AssumptionSet) :
    HasSuperWitness c r C ↔
      ∃ W, subAssumptions C W = true ∧ HasSatClaim c r W .witnessed := by
  constructor
  · rintro ⟨q, hq, ⟨e, he, hk, W, _, hsub, hc⟩, hpre⟩
    exact ⟨W, hsub, q, hq, ⟨e, he, hk, hc⟩, hpre⟩
  · rintro ⟨W, hsub, q, hq, ⟨e, he, hk, hc⟩, hpre⟩
    obtain ⟨T, hT, hTW, hcT⟩ := carriesSat_own_set hc
    exact ⟨q, hq, ⟨e, he, hk, T, hT,
      subAssumptions_trans hsub ((sameAssumptions_iff_sub T W).1 hTW).2, hcT⟩, hpre⟩

/-- The checkers contradict each other about the satisfiability of assumption sets (owner
decisions 2026-12-12, fifth directive, and 2026-12-13, sixth directive): a satisfiability
witness for a set `W` and a proof of contradiction for a set `C` **contained in `W`** were
both judged valid — whichever of the two satisfiability artifacts of a piece of evidence
carries them (about the stated set or about the used set), and whichever proposition's
evidence carries them. `C` may be `W` itself or a strict subset. Only artifacts that come
with a proof that passes the checks for the goal generated in this run and uses only
stated assumptions are counted, so both sets lie within the stated assumptions of the
propositions concerned (`carriesSat_within`, `carriesSat_current_goal`); what comes with a
proof using an unstated assumption is not counted (`unstated_carries_nothing`). With sound
checkers this cannot happen (`satConflict_unsound`): it is a technical anomaly of the
verification mechanism, not a result about a requirement. A contradiction of a set next to
a witness of a strict subset of it is not this anomaly.

意味: 依頼の全体について、前提の充足可能性に関する検査器の答えどうしが矛盾していること。ある
前提の集合 `W` について充足可能性の証人が有効と判定された証拠と、`W` に含まれる前提の集合 `C`
（`W` と同じ集合でも、真部分集合でもよい）について矛盾の証明が有効と判定された証拠の両方が、
依頼の証拠の中にある。`W` の前提をすべて満たす入力は `C` の前提もすべて満たすので、検査器が
健全ならこれは起こらない。証人と矛盾の証明が、証拠のどちらの成果物（明示された前提についての
もの、証明が使った前提についてのもの）として出されたか、どの命題の証拠に添えられたかは問わない。
含まれるとは、並び順と重複を除いて、`C` の前提の識別がどれも `W` にあることである。数えるのは、
今回生成した証明目標について証明検査と監査を通り、明示された前提だけを使う証明に添えられ、その
命題の検査が形式化された意味論の中で行えるものだけである。したがって、数えられる集合は、明示
された前提の範囲内のもの（命題に明示された集合、または明示された前提だけを使う証明が使った集合）
だけであり（`carriesSat_within`）、どちらの側も、今回生成した証明目標（同じ実装の版、同じ意味論の
ダイジェスト）についての証拠である（`carriesSat_current_goal`）。仕様に無い前提を使う証明に添え
られた証人や矛盾の証明は、その証明が使った集合についてのものも、命題に明示された集合についての
ものも、数えない（`unstated_carries_nothing`）: そのような証明は要件の証明としては退けられるもので
あり、それに添えられたものが、ほかの正しい証明を食い違いにすることは無い。

これに当たらない場合: 矛盾の証明だけが有効で、その集合を含む集合（同じ集合を含む）についての
有効な証人がどこにも無い場合。ある集合の矛盾の証明と、その真部分集合の証人が並ぶ場合（前提を
足した集合が矛盾し、その一部は同時に成り立ちうる、ということはありうる）。

例: 命題 P1 の明示された前提が A1・A2、命題 P2 の明示された前提が A1 で、P1 の証明に A1・A2 を
満たす実例が、P2 の証明に A1 の矛盾の証明が添えられ、検査器が両方を有効と判定した。 -/
def SatConflict (c : Checkers) (r : Request) : Prop :=
  ∃ W C, subAssumptions C W = true ∧
    HasSatClaim c r W .witnessed ∧ HasSatClaim c r C .contradictory

/-- 題名: ある集合の充足可能性の証人と、その部分集合の矛盾の証明の両方を有効と答える検査器は、健全でない

変数:
* `E` — 信頼される翻訳。例: 前提の識別子を条件に対応づける翻訳
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `W` — 証人が有効と判定された前提の集合。例: A1・A2
* `C` — `W` に含まれる、矛盾の証明が有効と判定された前提の集合。例: A1
* `T` — 検査器が証人を判定した前提の並び（`W` と集合として同じ）。例: A2・A1
* `d` — 証人の識別子。例: 前提をすべて満たす実例の識別子
* `T'` — 検査器が矛盾の証明を判定した前提の並び（`C` と集合として同じ）。例: A1
* `d'` — 矛盾の証明の識別子。例: 矛盾の証明の識別子 -/
theorem sat_answers_unsound (E : Elab) (c : Checkers) {W C : AssumptionSet}
    (hsub : subAssumptions C W = true)
    (hw : ∃ T d, sameAssumptions T W = true ∧ c.satWitness T d = true)
    (hr : ∃ T' d', sameAssumptions T' C = true ∧ c.satRefutation T' d' = true) :
    ¬ CheckersSound E c := by
  obtain ⟨T, d, hT, hd⟩ := hw
  obtain ⟨T', d', hT', hd'⟩ := hr
  intro hc
  exact hc.satRefutation _ _ hd'
    ((satDenote_congr E hT').2 (satDenote_mono E hsub
      ((satDenote_congr E hT).1 (hc.satWitness _ _ hd))))

/-- 題名: （検査が意味論の中で行える仕様の命題の証拠で）前提の集合の充足可能性の証人と、その部分集合の矛盾の証明が両方有効なら、検査器は健全でない

**ある前提の集合の充足可能性の証人と、その集合に含まれる集合（同じ集合を含む）の矛盾の証明の
両方が有効と判定されたなら、検査器の一式は、どの翻訳に対しても健全ではない。** 前提をすべて
満たす入力は、その一部の前提もすべて満たす。前提をすべて満たす入力が在ることと無いことは、前提の
並び順や重複にも依らない。前提の識別は、証人の側でも矛盾の証明の側でも、同じ翻訳の同じ要件
ライブラリの定義で解釈する。

変数:
* `E` — 信頼される翻訳。例: 前提の識別子を条件に対応づける翻訳
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem satConflict_unsound (E : Elab) (c : Checkers) (r : Request)
    (h : SatConflict c r) : ¬ CheckersSound E c := by
  obtain ⟨W, C, hsub, ⟨p, _, ⟨e, _, _, hw⟩, _⟩, ⟨q, _, ⟨e', _, _, hr⟩, _⟩⟩ := h
  exact sat_answers_unsound E c hsub ((carriesSat_checked c r p e W).1 hw)
    ((carriesSat_checked c r q e' C).2 hr)

/-- The evidence of proposition `p` takes part in a contradiction of the checkers about the
satisfiability of assumption sets: a piece of evidence presented for `p` carries a valid
witness for a set and a proof of contradiction of a set contained in it was judged valid
somewhere in the evidence of the request, or it carries a valid proof of contradiction for
a set and a witness for a set containing it was judged valid somewhere — for `p` itself or
for another proposition.

The rows marked are those whose own evidence takes part. A row whose result is "proved"
always carries a valid witness for its stated set, so it is marked whenever a contradiction
of that set **or of any subset of it** was judged valid anywhere
(`hasSatConflict_of_proved`): no proposition is shown as proved under an assumption set of
which the same checkers judged a part contradictory. A row that merely states such a set,
without evidence that carries an answer about it, is not marked: its result does not rest
on either answer; the run still ends as a processing failure (`satConflict_iff`).

意味: 命題 `p` の証拠が、前提の充足可能性についての検査器の答えの食い違いに加わっていること。
`p` の検査が形式化された意味論の中で行え、次のどちらかが成り立つ。(1) `p` に出された証拠が、ある
前提の集合（`p` に明示された前提の集合か、その証拠の証明が使った前提の集合）について有効な証人を
持ち、その集合に含まれる集合（同じ集合を含む）の矛盾の証明が、依頼の証拠のどこかで有効と判定
されている（`HasSubContradiction`）。(2) `p` の証拠が、ある前提の集合について有効な矛盾の証明を
持ち、その集合を含む集合（同じ集合を含む）の証人が、どこかで有効と判定されている
（`HasSuperWitness`）。相手の証拠は、`p` 自身の証拠でも、ほかの命題の証拠でもよい。どちらの側も、
検査と監査を通り明示された前提だけを使う証明に添えられたものだけを数える。

印が付くのは、自分の証拠が食い違いに加わっている命題である。結果が「証明済み」になりうる命題は、
明示された前提の集合についての有効な証人を必ず持つので、その集合か、その部分集合の矛盾の証明が
どこかで有効と判定されていれば必ず印が付く（`hasSatConflict_of_proved`）: 同じ検査器が一部を矛盾と
判定した前提の集合のもとで「証明済み」と示される命題は無い。そのような前提の集合を明示している
だけで、その集合についての答えを持つ証拠が自分に無い命題には、印は付かない（その結果はどちらの
答えにも依っていない）。その場合も、検証の全体は処理エラーで終わる（`satConflict_iff`）。

例: 命題 P1 の明示された前提が A1・A2、命題 P2 の明示された前提が A1 で、P1 の証明に A1・A2 を
満たす実例が、P2 の証明に A1 の矛盾の証明が添えられ、どちらも有効と判定された。P1 にも P2 にも
成り立つ。 -/
def HasSatConflict (c : Checkers) (r : Request) (p : PropSpec) : Prop :=
  (∃ e ∈ r.evidence, e.key = p.key ∧ ∃ S ∈ [r.spec.statedFor p, e.artifact.used],
    (CarriesSat c r p e S .witnessed ∧ HasSubContradiction c r S) ∨
      (CarriesSat c r p e S .contradictory ∧ HasSuperWitness c r S)) ∧
    propositionPrecheck c r p = none

instance (c : Checkers) (r : Request) (p : PropSpec) : Decidable (HasSatConflict c r p) :=
  inferInstanceAs (Decidable
    ((∃ e ∈ r.evidence, e.key = p.key ∧ ∃ S ∈ [r.spec.statedFor p, e.artifact.used],
      (CarriesSat c r p e S .witnessed ∧ HasSubContradiction c r S) ∨
        (CarriesSat c r p e S .contradictory ∧ HasSuperWitness c r S)) ∧
      propositionPrecheck c r p = none))

/-- 題名: （検査が意味論の中で行える命題で）命題の証拠が、ある集合の有効な証人とその部分集合の有効な矛盾の証明の組（またはその逆の組）の一方を持てば、その命題は食い違いに加わる

**命題の事前の検査（`propositionPrecheck`）が問題を返さず、命題の証拠が、ある前提の集合についての有効な証人を持ち、その集合に含まれる集合の矛盾の
証明が依頼の証拠のどこかで有効と判定されているなら、または、有効な矛盾の証明を持ち、その集合を
含む集合の証人がどこかで有効と判定されているなら、その命題の証拠は食い違いに加わっている。**
含まれる集合・含む集合には、同じ集合を含む。

変数:
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 要件の命題。例: 要件 REQ-SALES-01 の事後条件
* `e` — その命題についての証拠。例: 充足可能性の証人を添えた証明
* `S` — 前提の集合。例: A1・A2
* `C` — `S` に含まれる、矛盾の証明が有効と判定された前提の集合。例: A1
* `W` — `S` を含む、証人が有効と判定された前提の集合。例: A1・A2・A3 -/
theorem hasSatConflict_intro (c : Checkers) (r : Request) (p : PropSpec)
    (hpre : propositionPrecheck c r p = none) (e : ProofEvidence) (he : e ∈ r.evidence)
    (hk : e.key = p.key) (S : AssumptionSet)
    (h : (CarriesSat c r p e S .witnessed ∧
        ∃ C, subAssumptions C S = true ∧ HasSatClaim c r C .contradictory) ∨
      (CarriesSat c r p e S .contradictory ∧
        ∃ W, subAssumptions S W = true ∧ HasSatClaim c r W .witnessed)) :
    HasSatConflict c r p := by
  rcases h with ⟨hc, C, hsub, hcl⟩ | ⟨hc, W, hsub, hcl⟩
  · obtain ⟨T, hT, hTS, hcT⟩ := carriesSat_own_set hc
    exact ⟨⟨e, he, hk, T, hT, Or.inl ⟨hcT, (hasSubContradiction_iff c r T).2
      ⟨C, subAssumptions_trans hsub ((sameAssumptions_iff_sub T S).1 hTS).2, hcl⟩⟩⟩, hpre⟩
  · obtain ⟨T, hT, hTS, hcT⟩ := carriesSat_own_set hc
    exact ⟨⟨e, he, hk, T, hT, Or.inr ⟨hcT, (hasSuperWitness_iff c r T).2
      ⟨W, subAssumptions_trans ((sameAssumptions_iff_sub T S).1 hTS).1 hsub, hcl⟩⟩⟩, hpre⟩

/-- 題名: 依頼に前提の充足可能性の食い違いがあるのは、仕様のある命題の証拠がそれに加わっているとき、かつそのときに限る

**依頼の全体に前提の充足可能性についての食い違いがあるのは、仕様のある命題の証拠がその食い違いに
加わっているとき、かつそのときに限る。** 証人を持つ証拠の命題と、矛盾の証明を持つ証拠の命題の
どちらにも成り立つ。

変数:
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 証拠が食い違いに加わっている、仕様の命題。例: 要件 REQ-SALES-01 の事後条件 -/
theorem satConflict_iff (c : Checkers) (r : Request) :
    SatConflict c r ↔ ∃ p ∈ r.spec.propositions, HasSatConflict c r p := by
  constructor
  · rintro ⟨W, C, hsub, ⟨p, hp, ⟨e, he, hk, hw⟩, hpre⟩, hr⟩
    exact ⟨p, hp, hasSatConflict_intro c r p hpre e he hk W (Or.inl ⟨hw, C, hsub, hr⟩)⟩
  · rintro ⟨p, hp, ⟨e, he, hk, S, _, h⟩, hpre⟩
    rcases h with ⟨hc, hcl⟩ | ⟨hc, hcl⟩
    · obtain ⟨C, hsub, hcn⟩ := (hasSubContradiction_iff c r S).1 hcl
      exact ⟨S, C, hsub, ⟨p, hp, ⟨e, he, hk, hc⟩, hpre⟩, hcn⟩
    · obtain ⟨W, hsub, hw⟩ := (hasSuperWitness_iff c r S).1 hcl
      exact ⟨W, S, hsub, hw, ⟨p, hp, ⟨e, he, hk, hc⟩, hpre⟩⟩

/-- 題名: 証拠が前提の充足可能性の食い違いに加わっている命題があれば、検査器は健全でない

**証拠が食い違いに加わっている命題があるなら、検査器の一式は、どの翻訳に対しても健全ではない。**

変数:
* `E` — 信頼される翻訳。例: 前提の識別子を条件に対応づける翻訳
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 証拠が食い違いに加わっている命題。例: 要件 REQ-SALES-01 の事後条件 -/
theorem hasSatConflict_unsound (E : Elab) (c : Checkers) (r : Request) (p : PropSpec)
    (h : HasSatConflict c r p) : ¬ CheckersSound E c := by
  obtain ⟨⟨e, _, _, S, _, h⟩, _⟩ := h
  rcases h with ⟨hw, hcl⟩ | ⟨hr, hcl⟩
  · obtain ⟨C, hsub, q, _, ⟨e', _, _, hr⟩, _⟩ := (hasSubContradiction_iff c r S).1 hcl
    exact sat_answers_unsound E c hsub ((carriesSat_checked c r p e S).1 hw)
      ((carriesSat_checked c r q e' C).2 hr)
  · obtain ⟨W, hsub, q, _, ⟨e', _, _, hw⟩, _⟩ := (hasSuperWitness_iff c r S).1 hcl
    exact sat_answers_unsound E c hsub ((carriesSat_checked c r q e' W).1 hw)
      ((carriesSat_checked c r p e S).2 hr)

/-- 題名: （検査が意味論の中で行える命題で）判定「証明済み」の証拠がある命題は、明示された前提の集合かその部分集合の矛盾の証明が有効なら、食い違いに加わる

**判定「証明済み」の証拠がある命題は、その命題に明示された前提の集合か、その部分集合の矛盾の
証明が依頼の証拠のどこかで有効と判定されていれば、食い違いに加わっている**（その命題の検査が
形式化された意味論の中で行えるとき）。判定「証明済み」は、明示された前提の充足可能性の証人が
有効と判定されたことを含むからである。矛盾の証明は、同じ命題の証拠に添えられていても、ほかの
命題の証拠に添えられていてもよい。

変数:
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 要件の命題。例: 要件 REQ-SALES-01 の事後条件
* `C` — その命題に明示された前提の集合に含まれる、矛盾の証明が有効と判定された集合。例: A1 -/
theorem hasSatConflict_of_proved (c : Checkers) (r : Request) (p : PropSpec)
    (hpre : propositionPrecheck c r p = none) (h₁ : HasVerdict c r p .proved)
    (h₂ : ∃ C, subAssumptions C (r.spec.statedFor p) = true ∧
      HasSatClaim c r C .contradictory) : HasSatConflict c r p := by
  obtain ⟨e, he, hk, hv⟩ := h₁
  exact hasSatConflict_intro c r p hpre e he hk _
    (Or.inl ⟨Or.inl ⟨sameAssumptions_refl _, classify_proved_statedSat _ hv⟩, h₂⟩)

/-- 意味: 命題 `p` について、検証の仕組みに技術的な異常があること。次のどちらかである。(1) 証拠の
矛盾（`HasConflict`）: 検査と監査を通り明示された前提だけを使う証明と、確認済みの反例の両方が
ある。(2) 前提の充足可能性についての食い違い（`HasSatConflict`）: この命題の証拠が、ある前提の
集合についての有効な証人を持ち、その集合に含まれる集合（同じ集合を含む）の矛盾の証明も、依頼の
証拠のどこかで（ほかの命題の証拠でもよい）有効と判定されている。または、有効な矛盾の証明を持ち、
その集合を含む集合の証人も、どこかで有効と判定されている。どちらも、その命題の検査が形式化された
意味論の中で行えるときに限る。検査器が健全なら起こらない（`hasAnomaly_unsound`）。異常のある
検証は、処理エラー（終了コード 5）で終わる。

例: 要件 REQ-SALES-01 の事後条件に、検査を通った証明と確認済みの反例が一件ずつ出されている。 -/
def HasAnomaly (c : Checkers) (r : Request) (p : PropSpec) : Prop :=
  HasConflict c r p ∨ HasSatConflict c r p

instance (c : Checkers) (r : Request) (p : PropSpec) : Decidable (HasAnomaly c r p) :=
  inferInstanceAs (Decidable (HasConflict c r p ∨ HasSatConflict c r p))

/-- 題名: 技術的な異常のある命題があれば、検査器は健全でない

**技術的な異常は、検査器が健全でないことを意味する。** 証拠の矛盾でも、前提の充足可能性に
ついての食い違いでも、検査器の一式は、どの翻訳に対しても健全ではない。

変数:
* `E` — 信頼される翻訳。例: 要件の文の識別子を条件に対応づける翻訳
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 異常のある命題。例: 要件 REQ-SALES-01 の事後条件 -/
theorem hasAnomaly_unsound (E : Elab) (c : Checkers) (r : Request) (p : PropSpec)
    (h : HasAnomaly c r p) : ¬ CheckersSound E c :=
  h.elim (hasConflict_unsound E c r p) (hasSatConflict_unsound E c r p)

/-- 題名: 技術的な異常のある命題は、その検査を形式化された意味論の中で行える命題である

**異常は、その命題の検査が形式化された意味論の中で行えるときにだけある。** 実装の版が検査
済みで対応範囲内になく、または命題の文が対象テーブルに合わなければ、どの証拠も有効と数えないので、
異常も無い（対応範囲外の設定のもとでの証明と反例、証人と矛盾の証明は、対応範囲外として終わる）。

変数:
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対応していない SQL の方言を指定した実装の版についての依頼
* `p` — 要件の命題。例: 要件 REQ-SALES-01 の事後条件 -/
theorem hasAnomaly_precheck (c : Checkers) (r : Request) (p : PropSpec)
    (h : HasAnomaly c r p) : propositionPrecheck c r p = none :=
  h.elim (·.1) (·.2)

/-! ### The requirement verification -/

/-- 意味: 仕様の命題のすべてについて、その命題の証拠の中に「証明済み」のものがあり、「反証済み」や「前提が矛盾」のものが無いことを計算する。これが成り立てば、前提の充足可能性についての検査器の答えの食い違い（`SatConflict`）も無い: 数えられる矛盾の証明を持つ証拠の判定は「前提が矛盾」だからである（`obligations_no_satConflict`）。

例: 仕様の命題 5 件のうち 1 件の証拠が時間切れだけなら false。 -/
def obligationsOk (c : Checkers) (r : Request) : Bool :=
  r.spec.propositions.all fun p =>
    provedNoConflict r.evidence (fun e => e.key == p.key) (evidenceVerdict c r.spec r.impl.version p)

/-- 意味: 要件検証の基準となる定義。依頼 r の検証が成立するなら true。仕様が整っていること、対象テーブルの一致、依頼の仕様が入力の仕様から読んだ内容そのものであること、命題が 1 つ以上あること、証拠の来歴、証拠がどれも仕様の命題に対応すること、版の検査、閉包が対応範囲内であること、型、出力の列、命題の証明のすべての検査に通ったときだけ true になる。技術的な条件だけを判定し、要件が妥当か、承認されたかは判定しない。明示された前提が実データで成り立つかも判定しない。

例: 命題 5 件すべてに証明済みの証拠があり、ほかの検査にもすべて通る `sales_daily` の依頼は true。証拠が 1 件でも反証済みなら false。 -/
def verify (c : Checkers) (r : Request) : Bool :=
  decide r.spec.WellFormed && r.spec.target == r.target &&
    c.spec r.spec.specDigest r.target == some r.spec && !r.spec.propositions.isEmpty &&
    bindingsOk r && evidenceMatchedOk r &&
    versionOk c r.spec.target r.impl.version r.closureOrder &&
    closureStatus c r.impl.version == .supported && typesOk c r &&
    columnsOk c r && obligationsOk c r

/-- 意味: 要件検証が成立する依頼の条件を、項目ごとに述べたもの。仕様が整っている、対象テーブルが一致する、依頼の仕様が入力の仕様から読んだ内容そのものである、命題が 1 つ以上ある、証拠の来歴がこの依頼のものである、証拠がどれも仕様の命題に対応する、実装の版が検査済みで対応範囲内、閉包全体が翻訳できる、型が合う、出力の列が仕様と一致する、命題がすべて証明済みで矛盾する証拠が無い。`verify` はこの条件が成り立つときに限り true を返す（`verify_iff`）。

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
  /-- 意味: どの命題の文も対象テーブルとその列の型に合い、明示された前提がすべて定義されており、
  明示された前提が宣言したテーブルがすべて検証対象の正当な入力である。 -/
  types : TypesValid c r
  /-- The output of the compiled SQL has exactly the columns every statement states.

  意味: どの命題の文が述べる最終テーブルの列も、実装の SQL の出力の列と、数・順序・名前・型のすべてで一致する。 -/
  columns : ∀ p ∈ r.spec.propositions, OutputColumnsValid c r p
  /-- 意味: 仕様のどの命題にも、証明済みの証拠があり、反証済みや前提が矛盾の証拠が無い。この
  項目が成り立てば、検証の仕組みの技術的な異常は無い: 検査を通った証明と確認済みの反例が並ぶ
  ことも、ある前提の集合の充足可能性の証人と、その集合に含まれる集合（同じ集合を含む）の矛盾の
  証明の両方が有効と判定されていることも無い（`obligations_no_satConflict`。数えられる矛盾の
  証明を持つ証拠の判定は「前提が矛盾」だからである）。 -/
  obligations : ∀ p ∈ r.spec.propositions,
    ProvedNoConflict r.evidence (fun e => e.key == p.key) (evidenceVerdict c r.spec r.impl.version p)

/-- **仕様のどの命題にも証明済みの証拠があり、反証済みや前提が矛盾の証拠が無いなら、前提の充足
可能性についての検査器の答えの食い違いは無い。** 食い違いに数えられる矛盾の証明は、検査と監査を
通り明示された前提だけを使う証明に添えられたものだけであり、そのような証拠の判定は「前提が矛盾」
になる（`carriesSat_contradictory_invalid`）。したがって、検証が成立する条件に、食い違いが無いことを
別に加える必要は無い。

変数:
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題の任意の一つ。例: 要件 REQ-SALES-01 の事後条件 -/
theorem obligations_no_satConflict (c : Checkers) (r : Request)
    (h : ∀ p ∈ r.spec.propositions,
      ProvedNoConflict r.evidence (fun e => e.key == p.key)
        (evidenceVerdict c r.spec r.impl.version p)) :
    ¬ SatConflict c r ∧ ∀ p ∈ r.spec.propositions, ¬ HasSatConflict c r p := by
  have hns : ¬ SatConflict c r := by
    rintro ⟨_, C, _, _, hcn⟩
    obtain ⟨q, hq, _, e, he, hk, hv⟩ := hasSatClaim_contradictory_invalid c r C hcn
    exact ((h q hq).2 e he (by simpa using hk)).2 hv
  exact ⟨hns, fun p hp hc => hns ((satConflict_iff c r).2 ⟨p, hp, hc⟩)⟩

/-- 題名: 基準の定義 verify が真を返すのは、依頼が検証の成立の条件をすべて満たすとき、かつそのときに限る

Sound and complete: the reference definition accepts exactly the valid requests.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem verify_iff (c : Checkers) (r : Request) : verify c r = true ↔ VerifyValid c r := by
  simp only [verify, obligationsOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq,
    bindingsOk_iff, evidenceMatchedOk_iff, versionOk_iff, typesOk_iff, columnsOk_iff, List.all_eq_true,
    provedNoConflict_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwf, ht⟩, hrd⟩, hne⟩, hbd⟩, hm⟩, hv⟩, hsp⟩, hty⟩, hcol⟩, hob⟩
    exact ⟨hwf, ht, hrd, hne, hbd, hm, hv, hsp, hty, hcol, hob⟩
  · intro hv
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv.wellFormed, hv.target⟩, hv.specification⟩, hv.nonempty⟩, hv.bindings⟩,
      hv.matched⟩, hv.version⟩, hv.support⟩, hv.types⟩, hv.columns⟩, hv.obligations⟩

/-- 題名: 基準の検証の定義が受け入れた依頼は、検証が成立する条件をすべて満たす

変数:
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

/-- 題名: 基準の検証の定義は健全な判定である（受け入れた依頼は必ず成立条件を満たす）

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの -/
theorem verify_isSound (c : Checkers) : VerifySound c (verify c) := verify_sound c

/-! ### Unsupported constructs never pass -/

/-- 題名: （検証の判定が健全なら）依存閉包が対応範囲内の状態でない依頼の検証は成立しない

A request whose closure is not supported is rejected, whatever evidence it carries.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem unsupported_closure_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (h : closureStatus c r.impl.version ≠ .supported) : g r ≠ true :=
  fun hp => h (hg r hp).support

/-- 題名: （検証の判定が健全なら）依存閉包のノードのクエリが 1 つでも変換できなければ、検証は成立しない

A closure with **any** query — creation query or incremental query of any node — that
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

/-- 題名: （検証の判定が健全なら）依存閉包のノードのクエリに順序に依存する句が 1 つでもあれば、検証は成立しない

An order-dependent query (ORDER BY / LIMIT) anywhere in the closure: rejected.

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

/-- 題名: （検証の判定が健全なら）依存閉包のノードのクエリの条件か選択の式に、登録簿の定義が無い関数呼び出しがあれば、検証は成立しない

A call without a usable registry entry (unknown function, signature not covered,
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

/-- 題名: （検証の判定が健全なら）依存閉包に、意味の定められていない更新方式を宣言した増分更新のノードがあれば、検証は成立しない

**意味の定められていない更新方式の増分更新のノードが依存閉包に一つでもあれば、検証は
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

/-- 題名: （検証の判定が健全なら）検証が成立したとき、依存閉包の全ノードは解決・変換・型付けができ、更新方式に意味があり、どのクエリも順序に依存せず、定義の無い関数呼び出しを含まない

What an established verification says about the closure: it resolves, lowers and is well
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

/-- 題名: 検査器が健全で、健全な判定で検証が成立したなら、証明目標の意味論は依存閉包の SQL の意味論で、閉包は変換でき、変換の前後で意味論が一致する

**検証が扱う意味論は、変換された依存閉包の意味論である。** 検査器が健全で、依頼が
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

/-- 題名: 検査器が健全で、健全な判定で検証が成立したなら、仕様のどの命題も明示された前提のもとで成り立ち、その前提は同時に成り立ちうる

**検証が成立したなら、仕様のどの命題も成り立つ。** 検査器が健全なとき: 仕様の命題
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

/-- 題名: 健全な判定で検証が成立したなら、依存閉包は閉じていて循環が無く識別が一致し、意味論のダイジェストは実行中のツールのものと等しく、実行設定（書き込みが不可分で、方言と実行エンジンが対応するもの）とノードの種類は対応範囲内である

When a sound judgement establishes the verification: the verified version's compiled graph was read, its closure checked (closed, with
nothing added, acyclic) and bound to the identity; the identity carries the semantics
digest of the running tool; its configuration states atomic writes, the supported SQL dialect and the supported engine; every
node is a `table`, a `view` or an `incremental` table.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `gr` — 実装の版のコンパイル済み成果物から読んだ依存グラフ。例: stg_orders、int_sales、sales_daily とその依存関係
* `cfg` — 実装の版の実行設定。例: 書込みが不可分、方言が googlesql、エンジンが bigquery という設定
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
      r.impl.semanticsDigest = c.semantics ∧ cfg.atomicWrites = true ∧
      cfg.dialect = supportedDialect ∧ cfg.engine = supportedEngine ∧
      ∀ n ∈ r.closureOrder, supportedKind gr n = true := by
  obtain ⟨gr, cfg, hgr, hcfg, hck, hid, hsv, hat, hdi, hen, hk, _⟩ := (hg r h).version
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

/-- 題名: 健全な判定で検証が成立したなら、閉包のどのノードのクエリも宣言された依存先だけを読む（増分クエリは自分の更新前の状態も読める）

**検証が成立したなら、依存閉包のどのノードのクエリも、そのノードの宣言された依存先だけを
読む。ただし増分更新のノードの増分クエリは、自分のテーブルの更新前の状態も読める。** 証明目標が
対象とする意味論を作る解決済みのノードの定義それぞれについて: (1) 作成のクエリが読むテーブルは、
依存グラフでそのノードの依存先として宣言された名前であり、そのノード自身ではなく、宣言された
ソースであるか、閉包の並びでより前にあるノードである。(2) 増分実行のための宣言が無いノードの
種別は増分更新ではない。(3) 増分実行のための宣言があるノードの種別は増分更新であり、方式が
キーの無い「キーによる更新と追加」ではなく、増分クエリが読むテーブルは、そのノード自身（依存
グラフが増分クエリの中の自分自身への参照を記録している）か、宣言された依存先（ソースであるか、
より前にあるノード）である。全件更新のクエリを別に持つなら、それが読むテーブルも、作成のクエリと
同じ条件を満たす（宣言された依存先で、自分自身ではなく、ソースかより前のノード）。依存グラフに
現れないテーブルを読むクエリや、宣言されていない上流を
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
* `x` — 増分クエリの中の参照で、そのノード自身を指すもの。例: sales_daily
* `q` — そのノードが別に持つ全件更新のクエリ（あるとき）。例: stg_orders を読むクエリ -/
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
                  r.closureOrder.idxOf inc.query.source < r.closureOrder.idxOf np.1)))) ∧
          ∀ q, inc.refresh = some q →
            q.source ∈ node.declaredDeps ∧ q.source ≠ np.1 ∧
              (q.source ∈ gr.sources ∨
                (q.source ∈ r.closureOrder ∧
                  r.closureOrder.idxOf q.source < r.closureOrder.idxOf np.1)) := by
  obtain ⟨gr, _, hgr, _, hck, hid, _, _, _, _, _, hreads⟩ := (hg r h).version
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
      obtain ⟨⟨⟨hk, hmeth⟩, hsrc⟩, hrefresh⟩ := hinc
      refine ⟨hk, hmeth, ?_, fun q hq => ?_⟩
      · by_cases hs : inc.query.source = n
        · simp only [hs, ↓reduceIte, List.any_eq_true, beq_iff_eq] at hsrc
          exact Or.inl ⟨hs, hsrc⟩
        · simp only [hs, ↓reduceIte, List.contains_iff_mem] at hsrc
          exact Or.inr ⟨hsrc, (hdeps _ hsrc).1⟩
      · have hq' : inc.refresh = some q := hq
        simp only [hq', List.contains_iff_mem] at hrefresh
        refine ⟨hrefresh, fun he => hself ?_, (hdeps _ hrefresh).1⟩
        have he' : q.source = n := he
        exact he' ▸ hrefresh

/-- 題名: 事後条件の証明目標が主張するのは、要件の文が定義されて対象テーブルが合い、その版の意味論があり、対象テーブルの更新前のどの状態についても、明示された前提が成り立てば、成功した実行の結果が要件の文の条件を満たすことである

**生成される証明目標の入力についての条件は、明示された前提だけであり、更新前の状態にも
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

/-- 題名: （検証の判定が健全なら）検証が成立したとき、依存閉包の並びは名前が重複せず、対象テーブルの結果は、対象テーブルが実行前のままのある入力に対する対象ノードの実行の結果である

**検証が成立したなら、証明目標が述べる対象テーブルの更新前の状態は、対象のノードの意味が
使う更新前の状態と同じものである。** ここで言う解決済みのノードの並びは、検査器が解決したもの
（`c.resolve`）である。証明目標の意味論が使う並び（読み取りの側の解決）と同じになるのは、検査器が
健全である（`CheckersSound.resolve`）ときで、この命題はそれを仮定に置いていない。検査器が解決した
その並びは、名前が依頼の閉包の並びと同じで、重複が無く、対象テーブルのノードを含む。その並びのパイプライン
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

/-- 題名: 成功の保証の証明目標が主張するのは、要件の文が定義されて対象テーブルが合い、その版の意味論があり、対象テーブルの更新前のどの状態についても、明示された前提が成り立てば、成功する実行があり、どの実行も成功することである

**正常終了の命題の証明目標も、入力に課す条件は明示された前提だけであり、更新前の状態にも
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

/-! ### What an established verification says about the stated assumptions -/

/-- 変数:
* `s` — 仕様。例: sales_daily の仕様
* `p` — 仕様の命題。例: 要件 REQ-SALES-01 の事後条件
* `a` — その命題に明示された前提。例: 前提 A1 -/
theorem statedFor_sub_all (s : SpecIdentity) (p : PropSpec) (hp : p ∈ s.propositions) :
    ∀ a ∈ s.statedFor p, a ∈ s.allAssumptions := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, h⟩)

/-- 題名: 健全な判定で検証が成立したなら、明示されたどの前提も、閉包が SQL で読むソースか増分更新ノードの更新前の状態だけを対象に宣言している

**検証が成立したなら、仕様が明示したどの前提も、検証対象の正当な入力だけを対象に宣言して
いる。** 前提が宣言したテーブル（内容を読むテーブルと、存在しないと述べるテーブル）のそれぞれは、
次のどちらかである。(1) 宣言されたソース（通常の入力テーブル）で、対象テーブルから依存をたどって
到達でき、閉包のあるノードがそれを依存先として宣言し、そのノードのコンパイル済み SQL の中に、
それを指す参照がある。(2) 閉包のノードで、種別が増分更新である（その名前は、入力データベースでは、
そのノードのテーブルの更新前の状態を指す）。閉包が読まないテーブル、上流のノードが計算する
テーブル、どこにも無い名前を宣言した前提を持つ仕様の検証は、成立しない。

ここで言う SQL の中の参照は、コンパイル成果物から読み取った依存グラフに記録された参照である。
前提の条件が業務上正しいこと、SQL が読む入力のすべてに前提があること、列ごとの対応、前提の条件が
宣言したテーブルを実際に使っていることは、ここでは述べない。

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `gr` — 実装の版のコンパイル済み成果物から読んだ依存グラフ。例: stg_orders、sales_daily とその依存関係
* `a` — 仕様が明示した前提。例: 前提 A1
* `d` — その前提の定義。例: `raw.orders` を宣言した定義
* `t` — その前提が宣言したテーブルの名前。例: `raw.orders`
* `n` — そのテーブルを依存先として宣言している閉包のノードの名前。例: stg_orders
* `node` — 依存グラフの中でその名前を持つノード。例: 依存先が `raw.orders` であるノード stg_orders
* `ref` — そのノードの SQL の中の参照で、そのテーブルを指すもの。例: `raw.orders` -/
theorem verify_assumptions_scoped (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (h : g r = true) :
    ∃ gr, c.graph r.impl.compiledArtifact = some gr ∧
      ∀ a ∈ r.spec.allAssumptions, ∃ d, c.lib.assume a = some d ∧
        ∀ t ∈ d.declared,
          (t ∈ gr.sources ∧ Dependency.Reach gr r.spec.target t ∧
            ∃ n ∈ r.closureOrder, ∃ node, gr.find? n = some node ∧ t ∈ node.declaredDeps ∧
              ∃ ref ∈ node.allRefs, gr.resolve ref = some t) ∨
          (t ∈ r.closureOrder ∧ ∃ node, gr.find? t = some node ∧ node.kind = .incremental) := by
  obtain ⟨gr, _, hgr, _, hck, _⟩ := (hg r h).version
  obtain ⟨g', hg', hsc⟩ := (hg r h).types.2.2
  rw [hgr] at hg'
  cases hg'
  have F := Dependency.checkClosure_facts gr _ _ hck
  refine ⟨gr, hgr, fun a ha => ?_⟩
  obtain ⟨d, hd, hall⟩ := hsc a ha
  refine ⟨d, hd, fun t ht => ?_⟩
  rcases hall t ht with ⟨hs, n, hn, node, hf, hdep⟩ | h2
  · obtain ⟨node', hf', _, _, _, hdeps⟩ := F.inS n hn
    rw [hf] at hf'
    cases hf'
    exact Or.inl ⟨hs, .step (Dependency.checkClosure_reachable gr _ _ hck n hn) ⟨node, hf, hdep⟩,
      n, hn, node, hf, hdep, (hdeps t hdep).2⟩
  · exact Or.inr h2

/-- 題名: 正当な入力でないテーブルを宣言した前提を持つ依頼は、健全な判定では成立しない

**検証対象の正当な入力でないテーブルを宣言した前提を持つ仕様の検証は、成立しない。**

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `gr` — 実装の版のコンパイル済み成果物から読んだ依存グラフ。例: stg_orders、sales_daily とその依存関係
* `a` — 仕様が明示した前提。例: 前提 A3
* `d` — その前提の定義。例: `raw.customers` を宣言した定義
* `t` — その前提が宣言したテーブルで、正当な入力でないもの。例: 閉包が読まない `raw.customers` -/
theorem assumption_outside_inputs_rejected (c : Checkers) (g : Request → Bool)
    (hg : VerifySound c g) (r : Request) (gr : Dependency.Graph)
    (hgr : c.graph r.impl.compiledArtifact = some gr) (a : String × Digest)
    (ha : a ∈ r.spec.allAssumptions) (d : AssumptionDef) (hd : c.lib.assume a = some d)
    (t : String) (ht : t ∈ d.declared) (hbad : ¬ LegitimateInput gr r.closureOrder t) :
    g r ≠ true := by
  intro hp
  obtain ⟨g', hg', hsc⟩ := (hg r hp).types.2.2
  have hgr' : c.graph r.impl.version.compiledArtifact = some gr := hgr
  rw [hgr'] at hg'
  cases hg'
  obtain ⟨d', hd', hall⟩ := hsc a ha
  rw [hd] at hd'
  cases hd'
  exact hbad (hall t ht)

/-- 題名: 検査器が健全で、健全な判定で検証が成立したなら、各命題の前提が満たされるかは正当な入力の内容だけで決まる

**検証が成立したなら、証明目標が入力に課す条件は、検証対象の正当な入力の内容だけで決まる。**
検査器が健全なとき: 仕様のどの命題についても、二つの入力データベースで、正当な入力（閉包が読む
ソースと、閉包の増分更新のノードの更新前の状態）の状態がすべて同じなら、その命題に明示された
前提は、一方で満たされるとき、かつそのときに限り、他方でも満たされる。それ以外のテーブル（閉包が
読まないテーブル、table・view のノードの名前の下にある値）の内容がどう違っていても変わらない。

変数:
* `E` — 信頼される翻訳（コンパイル済み SQL と要件ライブラリが表す意味）。例: 前提の識別子を条件に対応づける翻訳
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `gr` — 実装の版のコンパイル済み成果物から読んだ依存グラフ。例: stg_orders、sales_daily とその依存関係
* `p` — 仕様の命題。例: 要件 REQ-SALES-01 の事後条件
* `db` — 一方の入力データベース。例: `raw.orders` に 3 行、`raw.customers` に 2 行
* `db'` — もう一方の入力データベース。例: `raw.orders` は同じ 3 行、`raw.customers` は 0 行
* `t` — 正当な入力であるテーブルの名前。例: `raw.orders` -/
theorem verify_assumptions_inputs_only (E : Elab) (c : Checkers) (hc : CheckersSound E c)
    (g : Request → Bool) (hg : VerifySound c g) (r : Request) (h : g r = true) :
    ∃ gr, c.graph r.impl.compiledArtifact = some gr ∧
      ∀ p ∈ r.spec.propositions, ∀ db db' : Database,
        (∀ t, LegitimateInput gr r.closureOrder t → db t = db' t) →
        (asDenote E (r.spec.statedFor p) db ↔ asDenote E (r.spec.statedFor p) db') := by
  obtain ⟨gr, hgr, hsc⟩ := (hg r h).types.2.2
  refine ⟨gr, hgr, fun p hp db db' hagree => ?_⟩
  refine asDenote_congr E _ db db' fun a ha d hd t ht => ?_
  obtain ⟨d', hd', hall⟩ := hsc a (statedFor_sub_all r.spec p hp a ha)
  rw [hc.lib, hd] at hd'
  cases hd'
  exact hagree t (hall t ht)

/-! ### Rejection theorems (hold for every sound verification) -/

/-- 題名: （判定が健全なら）命題が 1 つも無い仕様の検証は成立しない

**命題が 1 つも無い仕様の検証は、成立しない。**

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 命題を 1 つも持たない仕様を指定した依頼 -/
theorem empty_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g) (r : Request)
    (he : r.spec.propositions = []) : g r ≠ true :=
  fun hp => (hg r hp).nonempty he

/-- 題名: （検証の判定が健全なら）依存閉包に、対応していない種類のノードがあれば、検証は成立しない

An unsupported node kind (operation, or a kind the adapter does not know) is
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
  obtain ⟨gr', _, hgr', _, _, _, _, _, _, _, hks, _⟩ := (hg r hp).version
  simp only [ImplIdentity.version] at hgr'
  rw [hgr] at hgr'
  cases hgr'
  rw [hks n hn] at hk
  cases hk

/-- 題名: （検証の判定が健全なら）書き込みが不可分でない実行設定、または実行中のツールと違う意味論の識別値を持つ実装では、検証は成立しない

Non-atomic writes, or an implementation identity that names another semantics digest
than the one the running tool computed for its own semantics, are rejected.

**書込みが不可分でない実行設定の実装、または、実行中のツールの意味論のダイジェストと違う
ダイジェストを持つ実装の識別では、検証は成立しない。** ダイジェストは証明目標の一部であり、
ツールが持たない意味論のもとでの証明目標を、このツールが検査して成立とすることはない。

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、実行設定の読取りをまとめたもの
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `cfg` — 実装の版の実行設定。例: 書込みが不可分でない設定 -/
theorem unsupported_config_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (cfg : ExecConfig) (hcfg : c.config r.impl.configuration = some cfg)
    (hbad : cfg.atomicWrites = false ∨ r.impl.semanticsDigest ≠ c.semantics) :
    g r ≠ true := by
  intro hp
  obtain ⟨_, cfg', _, hcfg', _, _, hsv, hat, _⟩ := (hg r hp).version
  simp only [ImplIdentity.version] at hcfg' hsv
  rw [hcfg] at hcfg'
  cases hcfg'
  rcases hbad with h1 | h1
  · rw [h1] at hat
    cases hat
  · exact h1 hsv

/-- 題名: （判定が健全なら）対応していない方言か実行エンジンの実行設定を持つ実装の検証は成立しない

**対応していない SQL の方言または実行エンジンを指定した実装の検証は、成立しない。**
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
  obtain ⟨_, cfg', _, hcfg', _, _, _, _, hdi, hen, _⟩ := (hg r hp).version
  simp only [ImplIdentity.version] at hcfg'
  rw [hcfg] at hcfg'
  cases hcfg'
  rcases hbad with h1 | h1
  · exact h1 hdi
  · exact h1 hen

/-- 題名: 仕様のどの命題にも対応しない証拠を含む依頼は、健全な判定では成立しない

**仕様のどの命題にも対応しない証拠を含む依頼の検証は、成立しない。** そのような証拠には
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

/-- 題名: （判定が健全なら）同じ要件 ID と種別の命題を 2 つ持つ仕様の検証は成立しない -/
theorem duplicate_keys_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (hd : ¬ (r.spec.propositions.map PropSpec.key).Nodup) : g r ≠ true :=
  fun hp => hd (hg r hp).wellFormed.1
/-- 題名: （判定が健全なら）ある命題に「反証」または「前提が矛盾」と判定された証拠があれば、その依頼の検証は成立しない -/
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

/-- 題名: ある命題の証拠がどれも生成目標と違う目標を申告していれば、健全な判定では検証は成立しない

If every relevant evidence declares a goal other than the generated one, the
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

/-- 題名: 文の定義が無い、別のテーブルについての、または列が対象のスキーマと違う命題を持つ依頼は、健全な判定では成立しない

A proposition whose library definition is missing, for another table, or with
other columns (number or types) than the target's schema is rejected. -/
theorem type_mismatch_rejected (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (p : PropSpec) (hp : p ∈ r.spec.propositions) (hbad : ¬ ReqTypeValid c r p) :
    g r ≠ true := fun hg' => hbad ((hg r hg').types.1 p hp)

/-- 題名: （検証の判定が健全なら）要件の文が宣言する列の型が対象テーブルの列の型と違えば、検証は成立しない

A requirement whose declared columns differ from the schema of the target — in number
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
    (hne : targetSchema c r.impl.version r.spec.target ≠ some rd.schema) : g r ≠ true := by
  refine type_mismatch_rejected c g hg r p hp ?_
  rintro ⟨rd', hrd', -, hs⟩
  rw [hrd] at hrd'
  cases hrd'
  exact hne hs

/-- 題名: （検証の判定が健全なら）検証が成立したとき、どの命題の要件の文も定義があり、その列の型は対象テーブルの列の型と一致する

A request whose verification is established has a typed target, and every required statement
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
      targetSchema c r.impl.version r.spec.target = some rd.schema := by
  obtain ⟨rd, hrd, -, hs⟩ := (hg r h).types.1 p hp
  exact ⟨rd, hrd, hs⟩

/-- 題名: （検証の判定が健全なら）検証が成立したとき、SQL の出力の列は、名前・型・順序のすべてで、どの命題の文が述べる列とも一致する

変数:
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily についての依頼
* `p` — 依頼の仕様の命題の 1 つ。例: 「売上金額は負にならない」という命題 -/
theorem verify_columns_stated (c : Checkers) (g : Request → Bool) (hg : VerifySound c g)
    (r : Request) (h : g r = true) (p : PropSpec) (hp : p ∈ r.spec.propositions) :
    OutputColumnsValid c r p := (hg r h).columns p hp

/-- 題名: （検証の判定が健全なら）SQL の出力の列が、ある命題の文が述べる列と違えば、検証は成立しない

**A difference in one column name keeps the verification from being established**, whatever
evidence exists: also where the types agree, as when two columns of one type are exchanged.

変数:
* `c` — 検査器の一式。例: 製品に組み込まれた検査器
* `g` — 任意の検証の判定（検証の依頼を受け入れるかどうかを決める関数）。例: 製品が実装する要件検証 `verify c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily についての依頼
* `p` — 依頼の仕様の命題の 1 つ。例: 「売上金額は負にならない」という命題
* `rd` — その命題の文の定義。例: 列 `order_id`、`amount_cents` を述べる要件の文 -/
theorem output_columns_mismatch_rejected (c : Checkers) (g : Request → Bool)
    (hg : VerifySound c g) (r : Request) (p : PropSpec) (hp : p ∈ r.spec.propositions)
    (rd : ReqDef) (hrd : c.lib.req p.statement = some rd)
    (hne : c.outputColumns r.impl.version.compiledArtifact r.spec.target ≠ some rd.columns) :
    g r ≠ true := by
  intro h
  obtain ⟨rd', hrd', hc⟩ := (hg r h).columns p hp
  rw [hrd] at hrd'
  cases hrd'
  exact hne hc

end Flowtract
