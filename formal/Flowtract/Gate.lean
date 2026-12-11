import Flowtract.Obligation
import Flowtract.Authoring
import Flowtract.Dependency
import Flowtract.Repository

/-!
# Flowtract.Gate — checkers, proof gate, release gate
(REQ-17, REQ-24, REQ-26, REQ-27, REQ-35, REQ-43, D02, D06, I-01, I-05;
 RV-01..RV-16, N-05, N-16)

* `Interp` = trusted elaboration `E` (SQL resolution, requirement library) plus the
  real-world facts the release gate relies on (assumption truth on a snapshot in a
  context). Proof obligations have **no free
  meaning**: a goal means `Goal.denote E` (fixed template, RV-12).
* `Checkers` are the trusted programs re-run by the gate on stored artifacts, plus
  trusted readers (compiled artifact graph, catalog, execution configuration, requirement
  repository, baseline registry).
* `CheckersSound σ c` — the external trust obligations: kernel/audit soundness w.r.t.
  `Goal.denote`, counterexample and satisfiability checkers, reader equality with the
  elaboration (`resolve`, `lib`), scope-factoring certificates, data checks.

## Proof gate (`GateValid`)
well-formed spec; every evidence
item carries the **provenance** of the run it is
presented in (REQ-14); **current version** closure checked and bound,
execution mode supported (RV-09, RV-15); required set = active requirement set / delta
(RV-10); **types**: every proposition's library definition has the spec's target and the
target's columns with their types, every stated assumption is defined (RV-12); every obligation
PROVED for its **generated goal** without conflicting evidence (RV-02, RV-07, RV-12); in
delta / equivalence mode: baseline paired with the baseline requirement revision and itself
checked (RV-13), preservation statement defined for the target and scope (RV-12), both DAGs
in the exact fragment (RV-14), preservation PROVED for its generated goal (RV-01, RV-08),
and stated preservation assumptions certified to imply conformance of the input to both
catalogs (N-20).

## Release gate (`ReleaseValid`)
proof gate; snapshot identifies every source table of the closure (N-16); every stated
assumption confirmed on that snapshot (and in the release context if context-dependent,
N-16); nothing else.

Both reference gates are sound **and complete** (N-05).

**The gates decide technical conditions only.** Whether a requirement is the right
requirement, whether its formalization is faithful, who reviewed or approved it, and
whether an organization releases, are decided outside Flowtract — by people, with the
review and approval systems they already use. A passing gate says none of this.
-/

namespace Flowtract

open Flowtract.Sql Flowtract.Pipeline Flowtract.Authoring

/-- Data snapshot: version digest of every table read (N-16).

意味: リリース判定の対象とするデータの時点。読み込むテーブルごとに、テーブル名とその版の識別子の組を並べた一覧。

例: ソーステーブル `raw.orders` と `raw.customers` それぞれの、12 月 1 日時点の版の識別子の一覧。 -/
abbrev Snapshot := List (String × Digest)

/-- Execution configuration read from `VersionIdentity.configuration` (RV-15).

意味: 実装の版の実行設定。どの版の意味論で動かすかと、テーブルへの書込みが不可分かどうかを表す。

例: 意味論の版が "flowtract-sem-0.6" で、書込みは不可分（atomicWrites = true）という設定。 -/
structure ExecConfig where
  semanticsVersion : String
  /-- Every node write is atomic (no partially written table is observable).

  意味: 各ノードの書込みが不可分で、書きかけのテーブルが外から見えないなら true。 -/
  atomicWrites : Bool
  deriving DecidableEq, Repr

/-- The semantics formalized here: full-refresh `table` / `view` nodes, atomic writes.

意味: この仕様が形式化している意味論の版の名前（全件洗い替えの table と view、不可分な書込み）。実装の版がこの名前の意味論を指定しているときだけゲートを通りうる。

例: 値は "flowtract-sem-0.6"。 -/
def supportedSemantics : String := "flowtract-sem-0.6"

/-! ## Meaning and checkers -/

/-- 意味: 検証結果が何を意味するかを定める「解釈」。信頼される翻訳（SQL と要件ライブラリの意味）、前提が実データで成り立つかという事実、既存テストの意味からなる。製品が計算するものではなく、検査器の正しさを述べるときの基準になる。

例: 要件の文の識別子を「売上金額は負にならない」という条件に対応づけ、前提「注文IDは重複しない」が 12 月 1 日の snapshot で成り立つかどうかを定めたもの。 -/
structure Interp where
  /-- 意味: 信頼される翻訳。コンパイル済み SQL の識別子をクエリに、要件や前提の識別子をその定義に対応づける。 -/
  E : Elab
  /-- 意味: 「この snapshot のデータの上で、この前提が、この実行文脈で成り立つ」という現実の事実。引数は順に snapshot、前提（名前と識別子）、実行文脈の識別子。

  例: 12 月 1 日の snapshot の上で、前提「注文IDは重複しない」が成り立つ。 -/
  holdsOn : Snapshot → (String × Digest) → Digest → Prop
  /-- Meaning of an existing test: the property its passing establishes (REQ-27).

  意味: 既存テストの識別子から、そのテストの合格が示す性質（入力データベースと対象テーブルについての条件）への対応。意味が定まっていないテストには結果が無い。 -/
  test : Digest → Option (Database → Table → Prop)

/-- 意味: ゲートが保存済みの成果物に対して実行し直す、信頼された検査プログラムと読取り器の一式。証明・反例・前提の充足可能性・例・データ検査の検査器と、SQL の解決、要件ライブラリ、関数の登録簿、カタログ、依存グラフ、実行設定、要件リポジトリ、基準版の登録簿、既存テストの登録簿の読取りからなる。

例: Lean カーネルによる証明検査、Dataform のコンパイル済み成果物から依存グラフを読む読取り器、要件リポジトリから要件の版を読む読取り器などの組。 -/
structure Checkers where
  kernel : Goal → Digest → Bool
  audit : Digest → Bool
  counterexample : Goal → Digest → Bool
  satWitness : AssumptionSet → Digest → Bool
  satRefutation : AssumptionSet → Digest → Bool
  /-- 意味: コンパイル済み SQL の識別子から、解決済みのクエリを得る読取り器。解決できなければ結果は無い。 -/
  resolve : Digest → Option Query
  /-- 意味: 検査に使う要件ライブラリ。要件の文、保存の文、前提の定義を識別子から引く。 -/
  lib : ReqLib
  /-- The function registry the checks (exact fragment) are made against.

  意味: 関数の登録簿。SQL の関数呼出しを変換・型付けできるか、厳密に扱える範囲にあるかの検査に使う。 -/
  registry : Registry
  catalog : Digest → Catalog
  /-- 意味: コンパイル済み成果物の識別子から、ノードの依存グラフを読む読取り器。読めなければ結果は無い。 -/
  graph : Digest → Option Dependency.Graph
  /-- 意味: 実行設定の識別子から、実行設定（意味論の版、書込みが不可分か）を読む読取り器。読めなければ結果は無い。 -/
  config : Digest → Option ExecConfig
  /-- 意味: 要件リポジトリの読取り器。要件の版の識別子と対象テーブル名から、その版の要件一式（要件の命題と共通の前提）を得る。無ければ結果は無い。

  例: 要件の版 r3 と `sales_daily` から、その版で有効な要件 5 件を得る。 -/
  reqStore : Digest → String → Option Repository.ReqVersion
  /-- Registry: implementation version released against a requirement revision (RV-13).

  意味: 基準版の登録簿。要件の版の識別子と対象テーブル名から、その要件の版に対してリリースされた実装の版を得る。登録が無ければ結果は無い。

  例: 要件の版 r2 と `sales_daily` から、実装の版 v11 を得る。 -/
  baselineOf : Digest → String → Option VersionIdentity
  /-- Certificate that a requirement's post depends only on a preservation scope (RV-16). -/
  factors : Digest → Digest → Bool
  dataCheck : Snapshot → (String × Digest) → Digest → Digest → Option Bool
  /-- The examples stored in the requirement repository with the specification.

  意味: 要件の版の識別子と対象テーブル名から、その要件と一緒に保存されている例の一覧を得る読取り器。 -/
  exampleStore : Digest → String → Option (List Example)
  /-- Checker of an example: assumptions, statement, kind, stored data, proof artifact
  (REQ-01). -/
  exampleCheck : AssumptionSet → Digest → ExampleKind → Digest → Digest → Bool
  /-- Certificate that a stated assumption implies conformance of the input to the
  catalog of a compiled artifact (N-20).

  意味: 前提（名前と識別子）とコンパイル済み成果物の識別子を受け取り、「その前提が成り立てば、入力データはその成果物のカタログに適合する」という証明書を確認できたら true。 -/
  conformance : (String × Digest) → Digest → Bool
  /-- Registry of existing tests: target table and whether the test also fails when the
  run fails (REQ-27).

  意味: 既存テストの登録簿。テストの識別子から、対象テーブル名と、「実行が失敗したときにテストも失敗するか」を得る。登録が無ければ結果は無い。 -/
  testDef : Digest → Option (String × Bool)
  /-- Certificate that, under the given assumptions, a requirement statement implies a
  test property (REQ-27). -/
  impliesTest : AssumptionSet → Digest → Digest → Bool

/-- 意味: 検査器の一式 c が解釈 σ に対して正しい、という外部への信頼の条件をまとめたもの。検査器が「証明を受理」「反例を受理」「データ検査に合格」などと答えたなら解釈の上で実際にそのとおりであること、読取り器が解釈と同じ内容を読むことを求める。この仕様の中では証明されず、定理の前提として置かれる。

例: カーネルの検査と監査の両方を通った証明があれば、その証明目標は本当に成り立つ。 -/
structure CheckersSound (σ : Interp) (c : Checkers) : Prop where
  kernel : ∀ g prf, c.kernel g prf = true → c.audit prf = true → g.denote σ.E
  counterexample : ∀ g w, c.counterexample g w = true → ¬ g.denote σ.E
  satWitness : ∀ as d, c.satWitness as d = true → satDenote σ.E as
  satRefutation : ∀ as d, c.satRefutation as d = true → ¬ satDenote σ.E as
  resolve : c.resolve = σ.E.resolve
  lib : c.lib = σ.E.lib
  registry : c.registry = σ.E.env.reg
  factors : ∀ st ps, c.factors st ps = true → ∀ rd pd, σ.E.lib.req st = some rd →
    σ.E.lib.pres ps = some pd → Factors rd pd
  dataPass : ∀ s a ctx d, c.dataCheck s a ctx d = some true → σ.holdsOn s a ctx
  dataFail : ∀ s a ctx d, c.dataCheck s a ctx d = some false → ¬ σ.holdsOn s a ctx
  conformance : ∀ a art, c.conformance a art = true → ∀ d, σ.E.lib.assume a = some d →
    ∀ db, d.pred db → Conforms (c.catalog art) db
  /-- A registered test has a meaning. -/
  testDef : ∀ td m, c.testDef td = some m → ∃ T, σ.test td = some T
  impliesTest : ∀ as st td, c.impliesTest as st td = true → ∀ rd T,
    σ.E.lib.req st = some rd → σ.test td = some T →
    ∀ db t, asDenote σ.E as db → rd.post db t → T db t
  /-- An accepted, audited example proof establishes what the example claims. -/
  exampleCheck : ∀ as st k d prf, c.exampleCheck as st k d prf = true → c.audit prf = true →
    ExampleDenote σ.E as st k d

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

/-- Observation recomputed from artifacts (RV-02). `goalOf used` is the generated goal for
the assumptions the proof uses; the declared goal must equal it (RV-12). A counterexample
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

/-- 意味: 保存の証拠 1 件 pe に対する判定。現在の版 v、基準の版 b、観測範囲 sc、保存の文 st から生成した保存の証明目標に対して検査器を実行し直し、その結果を分類する。

例: 基準の版と現在の版で観測範囲の内容が変わらないことの証明が検査を通れば「証明済み」。 -/
def presVerdict (c : Checkers) (s : SpecIdentity) (v b : VersionIdentity) (sc st : Digest)
    (pe : PreservationEvidence) : Verdict :=
  classify (observeWith c s.preservationAssumptions (genPresGoal s v b sc st) pe.goal
    pe.artifact pe.statedSat pe.usedSat)

/-- The verdict of a proof does not depend on the recorded provenance: rewriting the
binding of an evidence item can neither make an invalid proof valid nor a valid one
invalid. (It can only change whether the item belongs to the run, `BindingsValid`.) -/
theorem verdict_ignores_binding (c : Checkers) (s : SpecIdentity) (v : VersionIdentity)
    (p : PropSpec) (e : ProofEvidence) (b : EvidenceBinding) :
    evidenceVerdict c s v p { e with binding := b } = evidenceVerdict c s v p e := rfl

theorem presVerdict_ignores_binding (c : Checkers) (s : SpecIdentity) (v b : VersionIdentity)
    (sc st : Digest) (pe : PreservationEvidence) (bd : EvidenceBinding) :
    presVerdict c s v b sc st { pe with binding := bd } = presVerdict c s v b sc st pe := rfl

theorem withinStated_sub {stated used : AssumptionSet}
    (h : withinStated stated used = true) : ∀ x ∈ used, x ∈ stated := by
  intro x hx
  have := List.all_eq_true.1 h x hx
  simpa using this

/-- RV-02 / RV-12: PROVED means the **generated** goal under the stated assumptions
denotes a true statement, and those assumptions are satisfiable.

変数:
* `σ` — 解釈（SQL と要件ライブラリが表す意味、および前提が実データで成り立つかという事実）。例: 要件の文の識別子を「売上金額は負にならない」という条件に対応づける解釈
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `s` — 検証する要件一式の識別情報。例: sales_daily の要件の版 r3 の要件一式
* `v` — 検証する実装の版。例: 実装の版 v12
* `p` — 要件の命題 1 つ。例: 「売上金額は負にならない」という命題
* `e` — その命題についての証拠 1 件。例: カーネルの検査を通る証明を添えた証拠 -/
theorem proved_semantics (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    {s : SpecIdentity} {v : VersionIdentity} {p : PropSpec} {e : ProofEvidence}
    (h : evidenceVerdict c s v p e = .proved) :
    (genGoal s v p (s.statedFor p)).denote σ.E ∧ satDenote σ.E (s.statedFor p) := by
  obtain ⟨prf, used, _, _, hk, hau, hw, d, _, hsat⟩ := observeWith_proved h
  exact ⟨denote_weaken σ.E _ _ (withinStated_sub hw) (hc.kernel _ _ hk hau),
    hc.satWitness _ _ hsat⟩

theorem pres_proved_semantics (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    {s : SpecIdentity} {v b : VersionIdentity} {sc st : Digest} {pe : PreservationEvidence}
    (h : presVerdict c s v b sc st pe = .proved) :
    (genPresGoal s v b sc st s.preservationAssumptions).denote σ.E ∧
      satDenote σ.E s.preservationAssumptions := by
  obtain ⟨prf, used, _, _, hk, hau, hw, d, _, hsat⟩ := observeWith_proved h
  exact ⟨denote_weaken σ.E _ _ (withinStated_sub hw) (hc.kernel _ _ hk hau),
    hc.satWitness _ _ hsat⟩

/-- RV-12: PROVED implies the declared goal **is** the generated goal for the used
assumptions — the prover cannot choose what is proved.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `s` — 検証する要件一式の識別情報。例: sales_daily の要件の版 r3 の要件一式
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

/-- RV-12: a proof whose declared goal differs from the generated goal in any field
(statement, kind, target, version, assumptions) — e.g. a weaker statement — is ERROR.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `s` — 検証する要件一式の識別情報。例: sales_daily の要件の版 r3 の要件一式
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

theorem conflict_implies_unsound (σ : Interp) (c : Checkers) {s : SpecIdentity}
    {v : VersionIdentity} {p : PropSpec} {e₁ e₂ : ProofEvidence}
    (h₁ : evidenceVerdict c s v p e₁ = .proved) (h₂ : evidenceVerdict c s v p e₂ = .refuted) :
    ¬ CheckersSound σ c := by
  intro hc
  obtain ⟨w, _, hw⟩ := observeWith_refuted h₂
  exact hc.counterexample _ _ hw (proved_semantics σ c hc h₁).1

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

/-- 意味: 一覧 xs のうち rel が「該当する」とするものが少なくとも 1 つあって ok（合格）であり、かつ該当するものがすべて ok であるかを計算する。

例: ある前提に該当する検査記録が 2 件あり両方合格なら true。該当する記録が 0 件、または 1 件でも不合格なら false。 -/
def confirmedBy {α : Type} (xs : List α) (rel ok : α → Bool) : Bool :=
  xs.any (fun x => rel x && ok x) && xs.all (fun x => !rel x || ok x)

def ConfirmedBy {α : Type} (xs : List α) (rel ok : α → Bool) : Prop :=
  (∃ x ∈ xs, rel x = true ∧ ok x = true) ∧ (∀ x ∈ xs, rel x = true → ok x = true)

theorem confirmedBy_iff {α : Type} (xs : List α) (rel ok : α → Bool) :
    confirmedBy xs rel ok = true ↔ ConfirmedBy xs rel ok := by
  unfold confirmedBy ConfirmedBy
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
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

def sameSet {α : Type} [DecidableEq α] (a b : List α) : Bool := a.all b.contains && b.all a.contains

def SameSet {α : Type} (a b : List α) : Prop := (∀ x ∈ a, x ∈ b) ∧ (∀ x ∈ b, x ∈ a)

theorem sameSet_iff {α : Type} [DecidableEq α] (a b : List α) :
    sameSet a b = true ↔ SameSet a b := by
  simp [sameSet, SameSet, List.all_eq_true]

/-! ## Request -/

/-- 意味: 証明ゲートに出す検証の依頼。対象テーブル、要件一式の識別情報、例、実装の識別情報、依存閉包の順序、証拠をまとめたもの。

例: 対象テーブル `sales_daily` について、要件の版 r3、実装の版 v12 を指定し、命題ごとの証拠を添えた全要件検証の依頼。 -/
structure Request where
  /-- 意味: 検証の対象とする最終テーブル（またはビュー）の名前。

  例: `sales_daily`。 -/
  target : String
  /-- 意味: 検証する要件一式の識別情報。対象テーブル、要件の版、必須命題、明示された前提、検証モードを持ち、差分・同等性検証では基準の要件の版、観測範囲、保存の文も持つ。 -/
  spec : SpecIdentity
  /-- The examples given with the requirement; possibly none.

  意味: 要件に添えられた例の一覧。無くてもよい。証明ゲートの判定には使われず、別に検査されて報告される。 -/
  examples : List Example
  /-- 意味: 検証する実装の識別情報。現在の実装の版、ツールの版を持ち、差分・同等性検証では基準の実装の版も持つ。 -/
  impl : ImplIdentity
  /-- 意味: 現在の版の依存閉包（対象テーブルが依存するノード全体）のノード名を、依存の順に並べた一覧。閉包の検査に使う。

  例: `stg_orders`、`int_sales`、`sales_daily` の順。 -/
  closureOrder : List String
  /-- Topological certificate for the baseline closure (RV-13).

  意味: 基準の版の依存閉包のノード名を、依存の順に並べた一覧。基準の版の検査に使う。 -/
  baselineClosureOrder : List String
  /-- 意味: 現在の版についての証拠（必須命題ごとの証明、反例など）の一覧。 -/
  evidence : List ProofEvidence
  /-- 意味: 保存の証拠（基準の版と現在の版で観測範囲の内容が変わらないことの証明など）の一覧。差分・同等性検証で使う。 -/
  preservation : List PreservationEvidence
  /-- Evidence about the baseline version, used only for the coverage report (RV-16).

  意味: 基準の版についての証拠の一覧。既存の要件が差分検証でカバーされるかの報告だけに使う。 -/
  baselineEvidence : List ProofEvidence
  deriving DecidableEq, Repr

/-! ### Examples (REQ-01)

Examples are an optional aid for people reviewing a requirement. They are **checked** —
each must be what it claims to be, and they must be the ones stored with the
requirement revision (`examplesOk`) — and the result of that check is reported on its
own. It is **not a condition of the proof gate**: a requirement is proved or not
whatever examples accompany it (`gate_ignores_examples`). -/

/-- The example is for a required proposition, and its proof artifact is accepted by the
example checker for that proposition's statement and stated assumptions, and audited.

意味: 例 e が要件一式 s の必須命題のどれかについてのものであり、その命題の文と明示された前提に対して例の検査器が受理し、証明の監査にも通っている、という条件。

例: 命題「売上金額は負にならない」の正例として保存されたデータが、検査器に受理される。 -/
def ExampleOk (c : Checkers) (s : SpecIdentity) (e : Example) : Prop :=
  ∃ p ∈ s.propositions, p.key = e.proposition ∧
    c.exampleCheck (s.statedFor p) p.statement e.kind e.data e.proof = true ∧
    c.audit e.proof = true

instance (c : Checkers) (s : SpecIdentity) : DecidablePred (ExampleOk c s) := fun e =>
  inferInstanceAs (Decidable (∃ p ∈ s.propositions, p.key = e.proposition ∧
    c.exampleCheck (s.statedFor p) p.statement e.kind e.data e.proof = true ∧
    c.audit e.proof = true))

/-- The examples of the request that are not what they claim to be. -/
def rejectedExamples (c : Checkers) (r : Request) : List Example :=
  rejected (ExampleOk c r.spec) r.examples

/-- 意味: 依頼の例の検査の結果。どの例も主張どおりのものであり（`ExampleOk`）、かつ依頼の例が、その要件の版と一緒に保存されている例と同じ一覧であるときだけ true。証明ゲートの条件ではなく、別に報告される。

例: 保存されている例 3 件のうち 1 件を省いた依頼は false。 -/
def examplesOk (c : Checkers) (r : Request) : Bool :=
  (rejectedExamples c r).isEmpty &&
    c.exampleStore r.spec.reqRevision r.spec.target == some r.examples

def ExamplesValid (c : Checkers) (r : Request) : Prop :=
  (∀ e ∈ r.examples, ExampleOk c r.spec e) ∧
  c.exampleStore r.spec.reqRevision r.spec.target = some r.examples

theorem examplesOk_iff (c : Checkers) (r : Request) :
    examplesOk c r = true ↔ ExamplesValid c r := by
  simp [examplesOk, ExamplesValid, rejectedExamples, List.isEmpty_iff, rejected_eq_nil_iff]

/-- An accepted example establishes what it claims, for the statement and the stated
assumptions of its proposition. -/
theorem exampleOk_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c) (s : SpecIdentity)
    (e : Example) (h : ExampleOk c s e) :
    ∃ p ∈ s.propositions, p.key = e.proposition ∧
      ExampleDenote σ.E (s.statedFor p) p.statement e.kind e.data := by
  obtain ⟨p, hp, hk, hx, ha⟩ := h
  exact ⟨p, hp, hk, hc.exampleCheck _ _ _ _ _ hx ha⟩

/-! ### Provenance of the evidence (REQ-14, REQ-15)

Two different checks, kept apart:

* **Is the proof valid?** Decided only by re-running the checkers on the artifact for the
  *generated* goal (`evidenceVerdict`, `presVerdict`). The goal fixes the implementation
  version(s), statement, scope and assumptions. The recorded binding is not read
  (`verdict_ignores_binding`).
* **Does the stored evidence belong to this run?** Decided by the recorded binding
  (`BindingsValid`), per kind of evidence:

| evidence | implementation version (in the goal) | requirement revision (binding) | tool versions (binding) |
|---|---|---|---|
| current version | current version | current revision | those of the implementation identity |
| preservation | current version and baseline version | current revision | those of the implementation identity |
| baseline version (coverage report) | baseline version | baseline revision or current revision | recorded, not constrained |

Baseline evidence was legitimately produced when the baseline was verified, possibly with
earlier tools; requiring the current binding would make it unusable. It is still
re-checked with the current checkers before it counts (`coverageGaps`).

Evidence with a provenance that does not belong to the run is not ignored: the request is
rejected. The binding is a *record* written by whoever stored the evidence. If only the
record is rewritten to satisfy these conditions, the gate cannot tell — and need not for
soundness: acceptance still implies a valid proof of the generated goal
(`rebinding_cannot_forge` in `Flowtract.GateRejections`). What a rewritten record loses is
the truth of the provenance report; the integrity of the evidence store is an external
obligation. -/

def baselineBindingOk (s : SpecIdentity) (b : EvidenceBinding) : Bool :=
  b.reqRevision == s.reqRevision || s.baseReqRevision == some b.reqRevision

/-- 意味: 依頼に添えられた証拠の来歴の記録が、この依頼のものかを計算する。現在の版の証拠と保存の証拠は、依頼の要件の版とツールの版から作った来歴と一致すること。基準の版の証拠は、現在の要件の版か基準の要件の版に対して作られたものであること。

例: 別の要件の版 r2 に対して作られた証拠が現在の版の証拠に混じっていれば false。 -/
def bindingsOk (r : Request) : Bool :=
  r.evidence.all (fun e => e.binding == genBinding r.spec r.impl) &&
    r.preservation.all (fun e => e.binding == genBinding r.spec r.impl) &&
    r.baselineEvidence.all (fun e => baselineBindingOk r.spec e.binding)

def BindingsValid (r : Request) : Prop :=
  (∀ e ∈ r.evidence, e.binding = genBinding r.spec r.impl) ∧
  (∀ e ∈ r.preservation, e.binding = genBinding r.spec r.impl) ∧
  (∀ e ∈ r.baselineEvidence, e.binding.reqRevision = r.spec.reqRevision ∨
    r.spec.baseReqRevision = some e.binding.reqRevision)

theorem bindingsOk_iff (r : Request) : bindingsOk r = true ↔ BindingsValid r := by
  simp [bindingsOk, BindingsValid, baselineBindingOk, List.all_eq_true, and_assoc]

/-! ### RV-09 / RV-13 / RV-15: a version is checked and its execution mode supported -/

/-- 意味: 依存グラフ g のノード n が、対応している種類（table または view）かを計算する。グラフに無いノードは false。

例: incremental のノードは false。 -/
def supportedKind (g : Dependency.Graph) (n : String) : Bool :=
  match g.find? n with
  | some nd => nd.kind == .table || nd.kind == .view
  | none => false

/-- 意味: 実装の版 v が検査済みで、その実行方式が対応範囲内かを計算する。依存グラフと実行設定が読めること、order が target の依存閉包の正しい並びであること、その閉包の識別子が v の記録と一致すること、設定と v の意味論の版が一致し対応済みの版であること、書込みが不可分であること、全ノードが対応する種類であること、のすべてが必要。

例: 閉包の中に incremental のノードが 1 つでもあれば false。 -/
def versionOk (c : Checkers) (target : String) (v : VersionIdentity) (order : List String) :
    Bool :=
  match c.graph v.compiledArtifact, c.config v.configuration with
  | some g, some cfg =>
    Dependency.checkClosure g target order && Dependency.closureIdentity g order == some v.closure &&
      cfg.semanticsVersion == v.semanticsVersion && v.semanticsVersion == supportedSemantics &&
      cfg.atomicWrites && order.all (supportedKind g)
  | _, _ => false

/-- 意味: 実装の版 v が検査済みで、その実行方式が対応範囲内である、という条件。依存グラフと実行設定が読め、order が target の依存閉包の正しい並びで、その閉包の識別子が v の記録と一致し、設定と v の意味論の版が一致して対応済みの版であり、書込みが不可分で、全ノードが対応する種類であること。`versionOk` が計算する内容と同じ。

例: `sales_daily` の閉包 3 ノードがすべて table で、意味論の版が "flowtract-sem-0.6"、書込みが不可分な版。 -/
def VersionValid (c : Checkers) (target : String) (v : VersionIdentity) (order : List String) :
    Prop :=
  ∃ g cfg, c.graph v.compiledArtifact = some g ∧ c.config v.configuration = some cfg ∧
    Dependency.checkClosure g target order = true ∧
    Dependency.closureIdentity g order = some v.closure ∧
    cfg.semanticsVersion = v.semanticsVersion ∧ v.semanticsVersion = supportedSemantics ∧
    cfg.atomicWrites = true ∧ ∀ n ∈ order, supportedKind g n = true

theorem versionOk_iff (c : Checkers) (target : String) (v : VersionIdentity)
    (order : List String) : versionOk c target v order = true ↔ VersionValid c target v order := by
  unfold versionOk VersionValid
  cases hg : c.graph v.compiledArtifact <;> cases hc : c.config v.configuration <;>
    simp [List.all_eq_true, and_assoc]

/-! ### RV-10: required set = active requirement set / derived delta -/

/-- 意味: 依頼の必須命題の集合が、検証モードに応じた「検証すべき集合」と一致するかを計算する。全要件検証なら現在の要件の版 head の全要件と同じ集合。差分検証なら、基準の要件の版が読めて共通の前提が同じであり、現在の版にあって基準の版に（同じ内容では）無い要件と同じ集合。同等性検証なら、基準の要件の版が現在の版と同じで、必須命題は空。

例: 全要件検証で、リポジトリの要件 5 件のうち 4 件だけを必須命題にした依頼は false。 -/
def modeReqOk (c : Checkers) (r : Request) (head : Repository.ReqVersion) : Bool :=
  match r.spec.mode with
  | .full => sameSet r.spec.propositions head.entries
  | .delta =>
    match r.spec.baseReqRevision with
    | none => false
    | some b =>
      match c.reqStore b r.spec.target with
      | some base =>
        base.commonAssumptions == head.commonAssumptions &&
        sameSet r.spec.propositions (Repository.deltaEntries base.entries head.entries)
      | none => false
  | .equivalence =>
    match r.spec.baseReqRevision with
    | none => false
    | some b =>
      match c.reqStore b r.spec.target with
      | some base => base == head && r.spec.propositions.isEmpty
      | none => false

/-- 意味: 依頼の必須命題の集合が、検証モードに応じた「検証すべき集合」と一致する、という条件。全要件検証なら現在の要件の版 head の全要件と同じ集合。差分検証なら、基準の要件の版が読めて共通の前提が同じであり、現在の版にあって基準の版に（同じ内容では）無い要件と同じ集合。同等性検証なら、基準の要件の版が現在の版と同じで、必須命題は空。

例: 差分検証で、基準の版から追加・変更された要件 2 件がちょうど必須命題になっている依頼。 -/
def ModeReq (c : Checkers) (r : Request) (head : Repository.ReqVersion) : Prop :=
  (r.spec.mode = .full → SameSet r.spec.propositions head.entries) ∧
  (r.spec.mode = .delta → ∃ b base, r.spec.baseReqRevision = some b ∧
    c.reqStore b r.spec.target = some base ∧
    base.commonAssumptions = head.commonAssumptions ∧
    SameSet r.spec.propositions (Repository.deltaEntries base.entries head.entries)) ∧
  (r.spec.mode = .equivalence → ∃ b, r.spec.baseReqRevision = some b ∧
    c.reqStore b r.spec.target = some head ∧ r.spec.propositions = [])

/-- 変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `head` — 現在の要件の版の要件一式（要件リポジトリから読んだもの）。例: 要件の版 r3 で有効な sales_daily の要件 5 件と共通の前提 -/
theorem modeReqOk_iff (c : Checkers) (r : Request) (head : Repository.ReqVersion) :
    modeReqOk c r head = true ↔ ModeReq c r head := by
  unfold modeReqOk ModeReq
  cases hm : r.spec.mode with
  | full => simp [sameSet_iff]
  | delta =>
    cases hb : r.spec.baseReqRevision with
    | none => simp
    | some b =>
      cases hs : c.reqStore b r.spec.target <;> simp [hs, sameSet_iff]
  | equivalence =>
    cases hb : r.spec.baseReqRevision with
    | none => simp
    | some b =>
      cases hs : c.reqStore b r.spec.target <;> simp [hs]

/-- 意味: 依頼の要件の版が要件リポジトリに在り、その共通の前提が依頼のものと一致し、必須命題の集合が検証モードに合っている（`modeReqOk`）かを計算する。

例: 依頼の要件の版がリポジトリから読めなければ false。 -/
def requirementsOk (c : Checkers) (r : Request) : Bool :=
  match c.reqStore r.spec.reqRevision r.spec.target with
  | none => false
  | some head => head.commonAssumptions == r.spec.commonAssumptions && modeReqOk c r head

def RequirementsValid (c : Checkers) (r : Request) : Prop :=
  ∃ head, c.reqStore r.spec.reqRevision r.spec.target = some head ∧
    head.commonAssumptions = r.spec.commonAssumptions ∧ ModeReq c r head

theorem requirementsOk_iff (c : Checkers) (r : Request) :
    requirementsOk c r = true ↔ RequirementsValid c r := by
  unfold requirementsOk RequirementsValid
  cases c.reqStore r.spec.reqRevision r.spec.target <;> simp [modeReqOk_iff]

/-! ### RV-12: type / interface checks against the stated library -/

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

/-- 意味: 必須命題のすべてについて、その文が要件ライブラリに定義され、依頼の対象テーブルについてのものであり、宣言した列（数、型、順序）が実装の対象テーブルのスキーマと一致すること、および明示された前提がすべてライブラリに定義されていることを計算する。

例: 要件が 3 列を宣言しているのに実装の対象テーブルが 2 列なら false。 -/
def typesOk (c : Checkers) (r : Request) : Bool :=
  r.spec.propositions.all (reqTypeOk c r) && r.spec.allAssumptions.all fun a => (c.lib.assume a).isSome

def TypesValid (c : Checkers) (r : Request) : Prop :=
  (∀ p ∈ r.spec.propositions, ReqTypeValid c r p) ∧
  ∀ a ∈ r.spec.allAssumptions, ∃ d, c.lib.assume a = some d

theorem typesOk_iff (c : Checkers) (r : Request) : typesOk c r = true ↔ TypesValid c r := by
  simp [typesOk, TypesValid, List.all_eq_true, reqTypeOk_iff, Option.isSome_iff_exists]

/-! ### Preservation obligation (RV-01, RV-08, RV-12, RV-13, RV-14) -/

def presDefOk (c : Checkers) (r : Request) (sc st : Digest) : Bool :=
  match c.lib.pres st with
  | some pd => pd.target == r.spec.target && pd.scope == sc
  | none => false

def PresDefValid (c : Checkers) (r : Request) (sc st : Digest) : Prop :=
  ∃ pd, c.lib.pres st = some pd ∧ pd.target = r.spec.target ∧ pd.scope = sc

theorem presDefOk_iff (c : Checkers) (r : Request) (sc st : Digest) :
    presDefOk c r sc st = true ↔ PresDefValid c r sc st := by
  unfold presDefOk PresDefValid
  cases c.lib.pres st <;> simp

/-- RV-14: both DAGs resolve and lie in the exact fragment w.r.t. their catalogs. -/
def exactOk (c : Checkers) (r : Request) (b : VersionIdentity) : Bool :=
  match pipelineNodes c.resolve r.impl.closure, pipelineNodes c.resolve b.closure with
  | some ns, some os =>
    exactDag c.registry (c.catalog r.impl.compiledArtifact) ns &&
      exactDag c.registry (c.catalog b.compiledArtifact) os
  | _, _ => false

def ExactValid (c : Checkers) (r : Request) (b : VersionIdentity) : Prop :=
  ∃ ns os, pipelineNodes c.resolve r.impl.closure = some ns ∧
    pipelineNodes c.resolve b.closure = some os ∧
    exactDag c.registry (c.catalog r.impl.compiledArtifact) ns = true ∧
    exactDag c.registry (c.catalog b.compiledArtifact) os = true

theorem exactOk_iff (c : Checkers) (r : Request) (b : VersionIdentity) :
    exactOk c r b = true ↔ ExactValid c r b := by
  unfold exactOk ExactValid
  cases pipelineNodes c.resolve r.impl.closure <;> cases pipelineNodes c.resolve b.closure <;> simp

/-- N-20: in delta / equivalence mode the stated preservation assumptions contain
assumptions certified to imply conformance of the input to the catalogs of both versions.
Being stated assumptions, the release gate confirms them on the snapshot.

意味: 差分・同等性検証のとき、保存の前提の中に、「入力データが現在の版のカタログに適合する」ことを導くと確認された前提と、基準の版のカタログについて同様に確認された前提があるかを計算する。全要件検証では常に true。

例: 差分検証で基準の実装の版が指定されていなければ false。 -/
def conformanceOk (c : Checkers) (r : Request) : Bool :=
  match r.spec.mode with
  | .full => true
  | _ =>
    match r.impl.baseline with
    | some b =>
      r.spec.preservationAssumptions.any (fun a => c.conformance a r.impl.compiledArtifact) &&
        r.spec.preservationAssumptions.any (fun a => c.conformance a b.compiledArtifact)
    | none => false

def ConformanceValid (c : Checkers) (r : Request) : Prop :=
  r.spec.mode ≠ .full → ∃ b, r.impl.baseline = some b ∧
    (∃ a ∈ r.spec.preservationAssumptions, c.conformance a r.impl.compiledArtifact = true) ∧
    (∃ a ∈ r.spec.preservationAssumptions, c.conformance a b.compiledArtifact = true)

theorem conformanceOk_iff (c : Checkers) (r : Request) :
    conformanceOk c r = true ↔ ConformanceValid c r := by
  unfold conformanceOk ConformanceValid
  cases hm : r.spec.mode with
  | full => simp
  | delta | equivalence => cases hb : r.impl.baseline <;> simp [List.any_eq_true]

/-- 意味: 差分・同等性検証のための保存の条件を計算する。基準の要件の版、基準の実装の版、観測範囲、保存の文がすべて指定され、基準の実装の版が登録簿のものと一致し、基準の版自体が検査済みで、保存の文が依頼の対象と観測範囲について定義され、新旧の依存閉包がどちらも厳密に扱える範囲にあり、保存の証拠に証明済みのものがあって反証済みや前提が矛盾のものが無いこと。全要件検証では常に true。

例: 差分検証で保存の証拠が 1 件も無ければ false。 -/
def preservationOk (c : Checkers) (r : Request) : Bool :=
  match r.spec.mode with
  | .full => true
  | _ =>
    match r.spec.baseReqRevision, r.impl.baseline, r.spec.observationScope,
      r.spec.preservationStatement with
    | some br, some b, some sc, some st =>
      c.baselineOf br r.spec.target == some b &&
        versionOk c r.spec.target b r.baselineClosureOrder && presDefOk c r sc st &&
        exactOk c r b &&
        provedNoConflict r.preservation (fun _ => true) (presVerdict c r.spec r.impl.version b sc st)
    | _, _, _, _ => false

def PreservationValid (c : Checkers) (r : Request) : Prop :=
  r.spec.mode ≠ .full → ∃ br b sc st,
    r.spec.baseReqRevision = some br ∧ r.impl.baseline = some b ∧
    r.spec.observationScope = some sc ∧ r.spec.preservationStatement = some st ∧
    c.baselineOf br r.spec.target = some b ∧
    VersionValid c r.spec.target b r.baselineClosureOrder ∧ PresDefValid c r sc st ∧
    ExactValid c r b ∧
    ProvedNoConflict r.preservation (fun _ => true) (presVerdict c r.spec r.impl.version b sc st)

theorem preservationOk_iff (c : Checkers) (r : Request) :
    preservationOk c r = true ↔ PreservationValid c r := by
  unfold preservationOk PreservationValid
  cases hm : r.spec.mode with
  | full => simp
  | delta | equivalence =>
    cases hbr : r.spec.baseReqRevision <;> cases hb : r.impl.baseline <;>
      cases hs : r.spec.observationScope <;> cases hst : r.spec.preservationStatement <;>
      simp [versionOk_iff, presDefOk_iff, exactOk_iff, provedNoConflict_iff, and_assoc]

/-! ### The proof gate -/

/-- 意味: 必須命題のすべてについて、その命題の証拠の中に「証明済み」のものがあり、「反証済み」や「前提が矛盾」のものが無いことを計算する。

例: 必須命題 5 件のうち 1 件の証拠が時間切れだけなら false。 -/
def obligationsOk (c : Checkers) (r : Request) : Bool :=
  r.spec.propositions.all fun p =>
    provedNoConflict r.evidence (fun e => e.key == p.key) (evidenceVerdict c r.spec r.impl.version p)

/-! ### Whole-closure support (G0-RV-01)

For constructs without formal semantics the source semantics is a deliberate
over-approximation (every outcome is permitted). A weak statement can be provable about
such a semantics, so a kernel-checked proof alone must never pass the gate: the gate
requires, in **every** mode, that the whole dependency closure of the verified version
— and of the baseline, if there is one — resolves, lowers and is well typed. "Cannot be
translated" (`ClosureStatus`, verdict UNSUPPORTED) is thereby kept apart from "cannot be
proved" (verdict UNKNOWN). -/

inductive ClosureStatus where
  /-- 意味: 依存閉包の全ノードが解決でき、変換でき、型が合っている状態。 -/
  | supported
  /-- Some node's compiled SQL does not resolve.

  意味: 依存閉包のどれかのノードのコンパイル済み SQL が解決できない状態。 -/
  | unresolved
  /-- Some node does not lower: an order-dependent query or a call without a usable
  registry entry for its resolved signature.

  意味: どれかのノードが変換できない状態。順序に依存するクエリ、または解決されたシグネチャに使える登録簿の項目が無い関数呼出しがある。 -/
  | notLowerable
  /-- Some node is not well typed with respect to the catalog. -/
  | illTyped
  deriving DecidableEq, Repr

/-- 意味: 実装の版 v の依存閉包が翻訳できるかどうかの状態を求める。SQL が解決できなければ unresolved、変換できなければ notLowerable、カタログに対して型が合わなければ illTyped、どれでもなければ supported。

例: 閉包のどこかに ORDER BY や LIMIT に依存するクエリがあれば notLowerable。 -/
def closureStatus (c : Checkers) (v : VersionIdentity) : ClosureStatus :=
  match pipelineNodes c.resolve v.closure with
  | none => .unresolved
  | some ns =>
    if (lowerDag c.registry ns).isNone then .notLowerable
    else if (typeDag c.registry (c.catalog v.compiledArtifact) ns).isNone then .illTyped
    else .supported

theorem closureStatus_supported_iff (c : Checkers) (v : VersionIdentity) :
    closureStatus c v = .supported ↔
      ∃ ns plans cat, pipelineNodes c.resolve v.closure = some ns ∧
        lowerDag c.registry ns = some plans ∧
        typeDag c.registry (c.catalog v.compiledArtifact) ns = some cat := by
  unfold closureStatus
  cases hns : pipelineNodes c.resolve v.closure with
  | none => simp
  | some ns =>
    cases hl : lowerDag c.registry ns with
    | none => simp [hl]
    | some plans =>
      cases ht : typeDag c.registry (c.catalog v.compiledArtifact) ns <;> simp [hl, ht]

/-- 意味: 現在の版の依存閉包と、基準の版が指定されていればその依存閉包が、どちらも supported（解決、変換、型付けができる）かを計算する。

例: 現在の版は supported でも、基準の版に未対応の関数呼出しがあれば false。 -/
def supportOk (c : Checkers) (r : Request) : Bool :=
  closureStatus c r.impl.version == .supported &&
    match r.impl.baseline with
    | some b => closureStatus c b == .supported
    | none => true

def SupportValid (c : Checkers) (r : Request) : Prop :=
  closureStatus c r.impl.version = .supported ∧
    ∀ b, r.impl.baseline = some b → closureStatus c b = .supported

theorem supportOk_iff (c : Checkers) (r : Request) : supportOk c r = true ↔ SupportValid c r := by
  unfold supportOk SupportValid
  cases r.impl.baseline <;> simp

/-- The verdict reported for a requirement: UNSUPPORTED whenever the closure is not
supported, whatever evidence exists; otherwise the verdict of the evidence.

意味: 要件の命題 1 つと証拠 1 件について報告する判定。現在の版の依存閉包が対応範囲外なら、証拠が何であっても「未対応」。対応範囲内なら、証拠の判定（`evidenceVerdict`）そのもの。

例: 閉包に未対応の関数呼出しがあれば、証明が添えられていても「未対応」。 -/
def requirementVerdict (c : Checkers) (r : Request) (p : PropSpec) (e : ProofEvidence) : Verdict :=
  if closureStatus c r.impl.version = .supported then evidenceVerdict c r.spec r.impl.version p e
  else .unsupported

/-- An unsupported closure is reported as UNSUPPORTED — never as PROVED, and never as
UNKNOWN ("the proof was not found").

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `p` — 要件の命題 1 つ。例: 「売上金額は負にならない」という命題
* `e` — その命題についての証拠 1 件。例: カーネルの検査を通る証明を添えた証拠 -/
theorem requirementVerdict_unsupported (c : Checkers) (r : Request) (p : PropSpec)
    (e : ProofEvidence) (h : closureStatus c r.impl.version ≠ .supported) :
    requirementVerdict c r p e = .unsupported := by
  simp [requirementVerdict, h]

theorem requirementVerdict_supported (c : Checkers) (r : Request) (p : PropSpec)
    (e : ProofEvidence) (h : closureStatus c r.impl.version = .supported) :
    requirementVerdict c r p e = evidenceVerdict c r.spec r.impl.version p e := by
  simp [requirementVerdict, h]

/-- 意味: 証明ゲートの基準となる定義。依頼 r を通すなら true。要件一式が整っていること、対象テーブルの一致、空の全要件検証でないこと、証拠の来歴、版の検査、閉包が対応範囲内であること、要件の集合、型、命題の証明、保存、適合のすべての検査に通ったときだけ true になる。技術的な条件だけを判定し、要件が妥当か、承認されたかは判定しない。

例: 必須命題 5 件すべてに証明済みの証拠があり、ほかの検査にもすべて通る `sales_daily` の依頼は true。証拠が 1 件でも反証済みなら false。 -/
def gate (c : Checkers) (r : Request) : Bool :=
  decide r.spec.WellFormed && r.spec.target == r.target &&
    (!r.spec.propositions.isEmpty || r.spec.mode != .full) &&
    bindingsOk r && versionOk c r.spec.target r.impl.version r.closureOrder &&
    supportOk c r && requirementsOk c r && typesOk c r && obligationsOk c r &&
    preservationOk c r && conformanceOk c r

/-- 意味: 証明ゲートを通過してよい依頼の条件を、項目ごとに述べたもの。要件一式が整っている、対象テーブルが一致する、空の全要件検証でない、証拠の来歴がこの依頼のものである、現在の版が検査済みで対応範囲内、閉包全体が翻訳できる、必須命題の集合が正しい、型が合う、必須命題がすべて証明済みで矛盾する証拠が無い、保存の条件、適合の条件。`gate` はこの条件が成り立つときに限り true を返す（`gate_iff`）。

例: 対象テーブル `sales_daily` の全要件検証で、必須命題 5 件すべてに、この依頼のために作られた証明済みの証拠がある依頼。 -/
structure GateValid (c : Checkers) (r : Request) : Prop where
  wellFormed : r.spec.WellFormed
  target : r.spec.target = r.target
  nonempty : r.spec.propositions ≠ [] ∨ r.spec.mode ≠ .full
  bindings : BindingsValid r
  version : VersionValid c r.spec.target r.impl.version r.closureOrder
  /-- The whole closure resolves, lowers and is well typed (all modes). -/
  support : SupportValid c r
  requirements : RequirementsValid c r
  types : TypesValid c r
  obligations : ∀ p ∈ r.spec.propositions,
    ProvedNoConflict r.evidence (fun e => e.key == p.key) (evidenceVerdict c r.spec r.impl.version p)
  preservation : PreservationValid c r
  conformance : ConformanceValid c r

/-- N-05: sound and complete.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼 -/
theorem gate_iff (c : Checkers) (r : Request) : gate c r = true ↔ GateValid c r := by
  simp only [gate, obligationsOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, bne_iff_ne, ne_eq,
    bindingsOk_iff, versionOk_iff, supportOk_iff, requirementsOk_iff,
    typesOk_iff,
    preservationOk_iff, conformanceOk_iff, List.all_eq_true, provedNoConflict_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwf, ht⟩, hne⟩, hbd⟩, hv⟩, hsp⟩, hrq⟩, hty⟩, hob⟩, hpr⟩, hcf⟩
    exact ⟨hwf, ht, hne, hbd, hv, hsp, hrq, hty, hob, hpr, hcf⟩
  · intro hv
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv.wellFormed, hv.target⟩, hv.nonempty⟩, hv.bindings⟩,
      hv.version⟩, hv.support⟩, hv.requirements⟩, hv.types⟩, hv.obligations⟩, hv.preservation⟩,
      hv.conformance⟩

theorem gate_sound (c : Checkers) (r : Request) (h : gate c r = true) : GateValid c r :=
  (gate_iff c r).1 h

theorem gate_complete (c : Checkers) (r : Request) (h : GateValid c r) : gate c r = true :=
  (gate_iff c r).2 h

/-- 意味: ゲート g が健全であること。g が通した依頼は、必ず `GateValid` の条件を満たす。製品のゲートの実装に求める性質であり、棄却の定理はこの性質を持つすべてのゲートについて述べられる。

例: 基準の定義 `gate c` は健全である。どの依頼も通さないゲートも健全である。 -/
def GateSound (c : Checkers) (g : Request → Bool) : Prop := ∀ r, g r = true → GateValid c r

theorem gate_isSound (c : Checkers) : GateSound c (gate c) := gate_sound c

/-! ### Unsupported constructs never pass (G0-RV-01) -/

/-- A request whose closure is not supported is rejected, in every mode and whatever
evidence it carries.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼 -/
theorem unsupported_closure_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : closureStatus c r.impl.version ≠ .supported) : g r ≠ true :=
  fun hp => h (hg r hp).support.1

/-- The same for the baseline. -/
theorem unsupported_baseline_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (b : VersionIdentity) (hb : r.impl.baseline = some b)
    (h : closureStatus c b ≠ .supported) : g r ≠ true :=
  fun hp => h ((hg r hp).support.2 b hb)

/-- A closure with **any** node that does not lower is rejected. -/
theorem unlowerable_node_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (ns : List (String × Query))
    (hns : pipelineNodes c.resolve r.impl.closure = some ns) (nq : String × Query)
    (hm : nq ∈ ns) (hl : lowerQ c.registry nq.2 = none) : g r ≠ true := by
  intro hp
  obtain ⟨ns', plans, _, hns', hlow, _⟩ :=
    (closureStatus_supported_iff c r.impl.version).1 (hg r hp).support.1
  rw [show r.impl.version.closure = r.impl.closure from rfl, hns] at hns'
  cases hns'
  obtain ⟨p, hp'⟩ := lowerDag_mem hlow nq hm
  rw [hl] at hp'
  cases hp'

/-- An order-dependent query (ORDER BY / LIMIT, I-04) anywhere in the closure: rejected.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `ns` — 現在の版の依存閉包を解決して得たノードの一覧（ノード名とクエリの組）。例: stg_orders と sales_daily の 2 ノードとそれぞれのクエリ
* `nq` — その一覧の中のノード 1 つ（ノード名とクエリの組）。例: ノード stg_orders とそのクエリ -/
theorem order_dependent_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (ns : List (String × Query))
    (hns : pipelineNodes c.resolve r.impl.closure = some ns) (nq : String × Query)
    (hm : nq ∈ ns) (ho : ¬ nq.2.OrderFree) : g r ≠ true :=
  unlowerable_node_rejected c g hg r ns hns nq hm (by simp [lowerQ, ho])

/-- A call without a usable registry entry (unknown function, signature not covered,
semantics not full, aggregate in a scalar position, `SAFE.` without a `SAFE.` variant)
anywhere in the filter or the SELECT list of any node: rejected.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `ns` — 現在の版の依存閉包を解決して得たノードの一覧（ノード名とクエリの組）。例: stg_orders と sales_daily の 2 ノードとそれぞれのクエリ
* `nq` — その一覧の中のノード 1 つ（ノード名とクエリの組）。例: ノード stg_orders とそのクエリ -/
theorem unsupported_call_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (ns : List (String × Query))
    (hns : pipelineNodes c.resolve r.impl.closure = some ns) (nq : String × Query)
    (hm : nq ∈ ns)
    (hu : nq.2.filter.supported c.registry = false ∨
      Expr.supportedList c.registry nq.2.select = false) : g r ≠ true := by
  refine unlowerable_node_rejected c g hg r ns hns nq hm ?_
  cases hl : lowerQ c.registry nq.2 with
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

/-- What a passing gate establishes about the closure: it resolves, lowers and is well
typed; every node is order free and all its calls have usable entries. -/
theorem gate_closure_supported (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : g r = true) :
    ∃ ns plans cat, pipelineNodes c.resolve r.impl.closure = some ns ∧
      lowerDag c.registry ns = some plans ∧
      typeDag c.registry (c.catalog r.impl.compiledArtifact) ns = some cat ∧
      ∀ nq ∈ ns, nq.2.OrderFree ∧ nq.2.filter.supported c.registry = true ∧
        Expr.supportedList c.registry nq.2.select = true := by
  obtain ⟨ns, plans, cat, hns, hlow, hty⟩ :=
    (closureStatus_supported_iff c r.impl.version).1 (hg r h).support.1
  refine ⟨ns, plans, cat, hns, hlow, hty, fun nq hm => ?_⟩
  obtain ⟨p, hp⟩ := lowerDag_mem hlow nq hm
  have hof := lowerQ_orderFree hp
  simp only [lowerQ, hof, ↓reduceIte] at hp
  obtain ⟨pred, es, hf, hs, -⟩ := lowerCore_some hp
  exact ⟨hof, lowerE_supported _ _ hf, lowerL_supported _ _ hs⟩

/-- **ゲートが扱う意味論は、変換された依存閉包の意味論である。** 検査器が健全で、依頼が
ゲートを通過したとき: 証明目標が対象とする実装の意味論は、依存閉包の SQL の意味論で
あり、その閉包は変換でき、変換の前後で意味論は一致する。未対応の構文を近似で置き換え
たものではない。

変数:
* `σ` — 解釈（SQL と要件ライブラリが表す意味、および前提が実データで成り立つかという事実）。例: 要件の文の識別子を「売上金額は負にならない」という条件に対応づける解釈
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `ns` — 現在の版の依存閉包を解決して得たノードの一覧（ノード名とクエリの組）。例: stg_orders と sales_daily の 2 ノードとそれぞれのクエリ
* `plans` — それらのノードを変換して得た内部表現の一覧。例: 2 ノードそれぞれの変換結果
* `db` — 入力データベース。例: ソーステーブル raw.orders に 3 行が入ったデータベース
* `o` — 対象テーブルについての実行結果（成功して得たテーブル、または失敗）。例: 2 行からなる sales_daily が得られたという結果 -/
theorem gate_semantics_lowered (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (g : Request → Bool) (hg : GateSound c g) (r : Request) (h : g r = true) :
    ∃ ns plans, versionSem σ.E r.impl.version r.spec.target =
        some (dagSem (srcSem σ.E.env) ns r.spec.target) ∧
      lowerDag σ.E.env.reg ns = some plans ∧
      ∀ db o, dagSem (srcSem σ.E.env) ns r.spec.target db o ↔
        dagSem (IR.irSem σ.E.env) plans r.spec.target db o := by
  obtain ⟨ns, plans, _, hns, hlow, -, -⟩ := gate_closure_supported c g hg r h
  rw [hc.resolve] at hns
  rw [hc.registry] at hlow
  exact ⟨ns, plans, by simp [versionSem, ImplIdentity.version, hns], hlow,
    dagLowering_sound σ.E.env σ.E.env.reg ns plans hlow r.spec.target⟩

/-! ### Semantic consequences -/

/-- RV-02 / RV-08 / RV-12: every required obligation's **generated goal** under its
stated assumptions holds for the current version, the assumptions are satisfiable, and
in delta / equivalence mode the generated preservation goal (with the identified
baseline, scope and statement) holds under satisfiable preservation assumptions.

変数:
* `σ` — 解釈（SQL と要件ライブラリが表す意味、および前提が実データで成り立つかという事実）。例: 要件の文の識別子を「売上金額は負にならない」という条件に対応づける解釈
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `p` — 依頼の必須命題の 1 つ。例: sales_daily の「売上金額は負にならない」という命題
* `b` — 基準の実装の版。例: 前回リリースした実装の版 v11
* `sc` — 観測範囲の識別子。例: sales_daily の全列を観測するという範囲の識別子
* `st` — 保存の文の識別子。例: 「観測範囲の内容が変わらない」という保存の文の識別子 -/
theorem gate_semantic_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (g : Request → Bool) (hg : GateSound c g) (r : Request) (h : g r = true) :
    (∀ p ∈ r.spec.propositions,
      (genGoal r.spec r.impl.version p (r.spec.statedFor p)).denote σ.E ∧
      satDenote σ.E (r.spec.statedFor p)) ∧
    (r.spec.mode ≠ .full → ∃ b sc st, r.impl.baseline = some b ∧
      r.spec.observationScope = some sc ∧ r.spec.preservationStatement = some st ∧
      (genPresGoal r.spec r.impl.version b sc st r.spec.preservationAssumptions).denote σ.E ∧
      satDenote σ.E r.spec.preservationAssumptions) := by
  have hv := hg r h
  refine ⟨fun p hp => ?_, fun hm => ?_⟩
  · obtain ⟨⟨e, _, _, hpr⟩, _⟩ := hv.obligations p hp
    exact proved_semantics σ c hc hpr
  · obtain ⟨_, b, sc, st, _, hb, hs, hst, _, _, _, _, ⟨pe, _, _, hpv⟩, _⟩ := hv.preservation hm
    exact ⟨b, sc, st, hb, hs, hst, pres_proved_semantics σ c hc hpv⟩

/-- RV-09 / RV-15: the current version's compiled graph was read, its closure checked
(closed, acyclic) and bound to the identity; its configuration states the supported
semantics with atomic writes; every node is a full-refresh `table` or `view`.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `gr` — 現在の版のコンパイル済み成果物から読んだ依存グラフ。例: stg_orders、int_sales、sales_daily とその依存関係
* `cfg` — 現在の版の実行設定。例: 意味論の版が flowtract-sem-0.6 で書込みが不可分という設定
* `n` — 対象テーブルから依存をたどって到達するノード（閉包が閉じていることを述べる部分）。例: sales_daily が参照する stg_orders
* `n#2` — 対象テーブルから依存をたどって到達するノード（循環が無いことを述べる部分）。例: sales_daily が参照する stg_orders
* `n#3` — 依頼の閉包の並びに含まれるノード。例: int_sales -/
theorem gate_version_sound (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : g r = true) :
    ∃ gr cfg, c.graph r.impl.compiledArtifact = some gr ∧ c.config r.impl.configuration = some cfg ∧
      Dependency.closureIdentity gr r.closureOrder = some r.impl.closure ∧
      (∀ n, Dependency.Reach gr r.spec.target n → n ∈ r.closureOrder ∨ n ∈ gr.sources) ∧
      (∀ n, Dependency.Reach gr r.spec.target n → ¬ Dependency.Path gr n n) ∧
      r.impl.semanticsVersion = supportedSemantics ∧ cfg.atomicWrites = true ∧
      ∀ n ∈ r.closureOrder, supportedKind gr n = true := by
  obtain ⟨gr, cfg, hgr, hcfg, hck, hid, _, hsv, hat, hk⟩ := (hg r h).version
  exact ⟨gr, cfg, hgr, hcfg, hid, Dependency.checkClosure_closed gr _ _ hck,
    Dependency.checkClosure_acyclic gr _ _ hck, hsv, hat, hk⟩

/-- RV-13: the baseline is the version registered for the baseline requirement revision,
and it is itself a checked, supported version.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `br` — 基準の要件の版の識別子。例: 前回リリース時の要件の版 r2
* `b` — 基準の実装の版。例: 要件の版 r2 に対して登録されている実装の版 v11 -/
theorem gate_baseline_sound (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : g r = true) (hm : r.spec.mode ≠ .full) :
    ∃ br b, r.spec.baseReqRevision = some br ∧ r.impl.baseline = some b ∧
      c.baselineOf br r.spec.target = some b ∧
      VersionValid c r.spec.target b r.baselineClosureOrder := by
  obtain ⟨br, b, _, _, hbr, hb, _, _, hreg, hver, _⟩ := (hg r h).preservation hm
  exact ⟨br, b, hbr, hb, hreg, hver⟩

/-- RV-14 / N-20: preservation of the generated goal transfers to real engines that conform
to the per-node semantics and are live. Conformance of every admissible input to both
catalogs is not a hypothesis: it follows from the stated, certified preservation
assumptions. The observation definition `pd` of the conclusion is the one of the
request: the definition of the preservation statement the request names, for the target
and the observation scope the request names.

変数:
* `σ` — 解釈（SQL と要件ライブラリが表す意味、および前提が実データで成り立つかという事実）。例: 要件の文の識別子を「売上金額は負にならない」という条件に対応づける解釈
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `b` — 基準の実装の版。例: 前回リリースした実装の版 v11
* `sc` — 観測範囲の識別子。例: sales_daily の全列を観測するという範囲の識別子
* `st` — 保存の文の識別子。例: 「観測範囲の内容が変わらない」という保存の文の識別子
* `pd` — その保存の文の定義（対象テーブル、観測範囲、観測する列）。例: sales_daily の 0 番目と 1 番目の列を観測するという定義
* `ns` — 現在の版の依存閉包を解決して得たノードの一覧。例: 現在の版の stg_orders と sales_daily のクエリ
* `os` — 基準の版の依存閉包を解決して得たノードの一覧。例: 基準の版の stg_orders と sales_daily のクエリ
* `rOld` — 基準の版を実際に動かす実行エンジンの振る舞い。例: 基準の版を BigQuery で実行したときの入力と結果の関係
* `rNew` — 現在の版を実際に動かす実行エンジンの振る舞い。例: 現在の版を BigQuery で実行したときの入力と結果の関係
* `i` — 入力データベース（基準の版のエンジンが意味論に従うことを述べる部分）。例: raw.orders に 3 行が入ったデータベース
* `o` — 基準の版のエンジンが出す実行結果。例: 2 行からなる sales_daily が得られたという結果
* `i#2` — 入力データベース（現在の版のエンジンが意味論に従うことを述べる部分）。例: raw.orders に 3 行が入ったデータベース
* `o#2` — 現在の版のエンジンが出す実行結果。例: 2 行からなる sales_daily が得られたという結果
* `i#3` — 保存の前提を満たす入力データベース（基準の版のエンジンが必ず結果を出すことを述べる部分）。例: 注文IDに重複の無い raw.orders を持つデータベース
* `o#3` — その入力に対して基準の版のエンジンが出す結果。例: 2 行からなる sales_daily が得られたという結果
* `i#4` — 保存の前提を満たす入力データベース（現在の版のエンジンが必ず結果を出すことを述べる部分）。例: 注文IDに重複の無い raw.orders を持つデータベース
* `o#4` — その入力に対して現在の版のエンジンが出す結果。例: 2 行からなる sales_daily が得られたという結果 -/
theorem gate_real_preservation (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (g : Request → Bool) (hg : GateSound c g) (r : Request) (h : g r = true)
    (hm : r.spec.mode ≠ .full) :
    ∃ b sc st pd ns os, r.impl.baseline = some b ∧
      r.spec.observationScope = some sc ∧ r.spec.preservationStatement = some st ∧
      c.lib.pres st = some pd ∧ pd.target = r.spec.target ∧ pd.scope = sc ∧
      pipelineNodes σ.E.resolve r.impl.closure = some ns ∧
      pipelineNodes σ.E.resolve b.closure = some os ∧
      ∀ (rOld rNew : Semantics Database Table),
        (∀ i o, rOld i o → dagSem (srcSem σ.E.env) os r.spec.target i o) →
        (∀ i o, rNew i o → dagSem (srcSem σ.E.env) ns r.spec.target i o) →
        (∀ i, asDenote σ.E r.spec.preservationAssumptions i → ∃ o, rOld i o) →
        (∀ i, asDenote σ.E r.spec.preservationAssumptions i → ∃ o, rNew i o) →
        Preserves (asDenote σ.E r.spec.preservationAssumptions) rOld (presObs pd) rNew (presObs pd) := by
  have hv := hg r h
  obtain ⟨_, b, sc, st, _, hb, _, _, _, _, _, ⟨ns, os, hns, hos, hen, heo⟩, _⟩ := hv.preservation hm
  obtain ⟨b', sc', st', hb', hsc, hst, hden, _⟩ := (gate_semantic_sound σ c hc g hg r h).2 hm
  rw [hb] at hb'
  cases hb'
  rw [hc.resolve] at hns hos
  rw [hc.registry] at hen heo
  simp only [Goal.denote, genPresGoal] at hden
  obtain ⟨pd, b'', sc'', sem, old, hbb, hsc'', hlib, htg, hps, hsem, hold, hpres⟩ := hden
  cases hbb
  cases hsc''
  simp only [versionSem, ImplIdentity.version, hns, hos, Option.map_some, Option.some.injEq] at hsem hold
  subst hsem
  subst hold
  obtain ⟨b₂, hb₂, ⟨a₁, ha₁, hc₁⟩, ⟨a₂, ha₂, hc₂⟩⟩ := hv.conformance hm
  have hbb : b₂ = b := Option.some.inj (hb₂.symm.trans hb)
  subst hbb
  have hconf : ∀ db, asDenote σ.E r.spec.preservationAssumptions db →
      Conforms (c.catalog b₂.compiledArtifact) db ∧
      Conforms (c.catalog r.impl.compiledArtifact) db := by
    intro db hadm
    obtain ⟨d₁, hd₁, hp₁⟩ := hadm a₁ ha₁
    obtain ⟨d₂, hd₂, hp₂⟩ := hadm a₂ ha₂
    exact ⟨hc.conformance a₂ _ hc₂ d₂ hd₂ db hp₂, hc.conformance a₁ _ hc₁ d₁ hd₁ db hp₁⟩
  refine ⟨b₂, sc', st', pd, ns, os, hb, hsc, hst, by rw [hc.lib]; exact hlib, htg, hps, hns, hos,
    fun rOld rNew cO cN lO lN => ?_⟩
  exact dag_preservation_transfer σ.E.env σ.E.consistent (presObs_permInv pd) os ns _ _ heo hen r.spec.target
    _ hconf rOld rNew cO cN lO lN hpres

/-- 変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `head` — 現在の要件の版の要件一式（要件リポジトリから読んだもの）。例: 要件の版 r3 で有効な sales_daily の要件 5 件
* `e` — その要件一式に含まれる要件の命題 1 つ。例: 「売上金額は負にならない」という命題 -/
theorem gate_full_complete (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : g r = true) (hm : r.spec.mode = .full) :
    ∃ head, c.reqStore r.spec.reqRevision r.spec.target = some head ∧
      ∀ e ∈ head.entries, e ∈ r.spec.propositions := by
  obtain ⟨head, hh, _, hfull, _, _⟩ := (hg r h).requirements
  exact ⟨head, hh, (hfull hm).2⟩

/-- 変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `b` — 基準の要件の版の識別子。例: 前回リリース時の要件の版 r2
* `head` — 現在の要件の版の要件一式。例: 要件の版 r3 で有効な要件 5 件
* `base` — 基準の要件の版の要件一式。例: 要件の版 r2 で有効だった要件 4 件
* `e` — 現在の要件一式に含まれる要件の命題 1 つ。例: r3 で追加された「返品は売上から除く」という命題 -/
theorem gate_delta_complete (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : g r = true) (hm : r.spec.mode = .delta) :
    ∃ b head base, r.spec.baseReqRevision = some b ∧
      c.reqStore r.spec.reqRevision r.spec.target = some head ∧
      c.reqStore b r.spec.target = some base ∧
      ∀ e ∈ head.entries, e ∉ base.entries → e ∈ r.spec.propositions := by
  obtain ⟨head, hh, _, _, hdelta, _⟩ := (hg r h).requirements
  obtain ⟨b, base, hb, hbs, _, hsame⟩ := hdelta hm
  exact ⟨b, head, base, hb, hh, hbs, fun e he hne =>
    hsame.2 e (Repository.changed_in_delta _ _ e he hne)⟩

/-! ### Rejection theorems (hold for every sound gate) -/

/-- 変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼 -/
theorem empty_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g) (r : Request)
    (he : r.spec.propositions = []) (hm : r.spec.mode = .full) : g r ≠ true := by
  intro hp
  rcases (hg r hp).nonempty with h | h
  · exact h he
  · exact h hm

/-- 変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼 -/
theorem missing_baseline_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hm : r.spec.mode ≠ .full) (hb : r.impl.baseline = none) : g r ≠ true := by
  intro hp
  obtain ⟨_, b, _, _, _, hb', _⟩ := (hg r hp).preservation hm
  rw [hb] at hb'
  cases hb'

/-- RV-13: a baseline that is not the version registered for the baseline requirement
revision is rejected (no mixing of baseline versions).

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `br` — 依頼が指定する基準の要件の版の識別子。例: 前回リリース時の要件の版 r2
* `b` — 依頼が基準として指定する実装の版。例: 登録されている v11 ではない実装の版 v10 -/
theorem baseline_mismatch_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hm : r.spec.mode ≠ .full) (br : Digest) (b : VersionIdentity)
    (hbr : r.spec.baseReqRevision = some br) (hb : r.impl.baseline = some b)
    (hne : c.baselineOf br r.spec.target ≠ some b) : g r ≠ true := by
  intro hp
  obtain ⟨br', b', _, _, hbr', hb', _, _, hreg, _⟩ := (hg r hp).preservation hm
  rw [hbr] at hbr'
  rw [hb] at hb'
  cases hbr'
  cases hb'
  exact hne hreg

/-- 変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼 -/
theorem missing_preservation_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hm : r.spec.mode ≠ .full) (hp0 : r.preservation = []) : g r ≠ true := by
  intro hp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨pe, hpe, _⟩, _⟩ := (hg r hp).preservation hm
  rw [hp0] at hpe
  cases hpe

/-- RV-14: a DAG outside the exact fragment is rejected in delta / equivalence mode. -/
theorem inexact_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hm : r.spec.mode ≠ .full) (ns : List (String × Query))
    (hns : pipelineNodes c.resolve r.impl.closure = some ns)
    (hx : exactDag c.registry (c.catalog r.impl.compiledArtifact) ns = false) : g r ≠ true := by
  intro hp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨ns', _, hns', _, hen, _⟩, _⟩ := (hg r hp).preservation hm
  rw [hns] at hns'
  cases hns'
  rw [hx] at hen
  cases hen

/-- RV-15: an unsupported node kind (incremental / operation) is rejected.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `gr` — 現在の版のコンパイル済み成果物から読んだ依存グラフ。例: stg_orders、int_sales、sales_daily とその依存関係
* `n` — 依頼の閉包の並びに含まれるノード。例: incremental として定義された int_sales -/
theorem unsupported_kind_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (gr : Dependency.Graph) (hgr : c.graph r.impl.compiledArtifact = some gr)
    (n : String) (hn : n ∈ r.closureOrder) (hk : supportedKind gr n = false) : g r ≠ true := by
  intro hp
  obtain ⟨gr', _, hgr', _, _, _, _, _, _, hks⟩ := (hg r hp).version
  simp only [ImplIdentity.version] at hgr'
  rw [hgr] at hgr'
  cases hgr'
  rw [hks n hn] at hk
  cases hk

/-- RV-15: non-atomic writes or another semantics version are rejected.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `cfg` — 現在の版の実行設定。例: 書込みが不可分でない設定 -/
theorem unsupported_config_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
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

theorem duplicate_keys_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (hd : ¬ (r.spec.propositions.map PropSpec.key).Nodup) : g r ≠ true :=
  fun hp => hd (hg r hp).wellFormed.1

theorem conflicting_evidence_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (p : PropSpec) (hp : p ∈ r.spec.propositions) (e : ProofEvidence)
    (he : e ∈ r.evidence) (hk : e.key = p.key)
    (hbad : evidenceVerdict c r.spec r.impl.version p e = .refuted ∨
      evidenceVerdict c r.spec r.impl.version p e = .invalidAssumptions) : g r ≠ true := by
  intro hg'
  have := ((hg r hg').obligations p hp).2 e he (by simp [hk])
  rcases hbad with h | h
  · exact this.1 h
  · exact this.2 h

/-- RV-12: if every relevant evidence declares a goal other than the generated one, the
gate rejects (substitution by a different or weaker statement).

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `p` — 依頼の必須命題の 1 つ。例: sales_daily の「売上金額は負にならない」という命題
* `e` — 依頼に添えられた、その命題についての証拠 1 件。例: 要件より弱い文を目標として申告した証拠
* `used` — 証明が使う前提の集合（どの集合を取っても、という意味）。例: 明示された前提 3 つのうちの 2 つ -/
theorem substitution_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (p : PropSpec) (hp : p ∈ r.spec.propositions)
    (hsub : ∀ e ∈ r.evidence, e.key = p.key → ∀ used, e.goal ≠ genGoal r.spec r.impl.version p used) :
    g r ≠ true := by
  intro hg'
  obtain ⟨⟨e, he, hk, hpr⟩, _⟩ := (hg r hg').obligations p hp
  obtain ⟨used, hgoal, _⟩ := proved_goal_generated c hpr
  exact hsub e he (by simpa using hk) used hgoal

/-- RV-12: a proposition whose library definition is missing, for another table, or with
other columns (number or types) than the target's schema is rejected. -/
theorem type_mismatch_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (p : PropSpec) (hp : p ∈ r.spec.propositions) (hbad : ¬ ReqTypeValid c r p) :
    g r ≠ true := fun hg' => hbad ((hg r hg').types.1 p hp)

/-- A requirement whose declared columns differ from the schema of the target — in number
or in the type of any column — is rejected.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `p` — 依頼の必須命題の 1 つ。例: sales_daily の「売上金額は負にならない」という命題
* `rd` — その命題の文の、要件ライブラリでの定義。例: sales_daily の 3 列について述べる要件の定義 -/
theorem column_type_mismatch_rejected (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (p : PropSpec) (hp : p ∈ r.spec.propositions) (rd : ReqDef)
    (hrd : c.lib.req p.statement = some rd)
    (hne : targetSchema c r.impl.version r.spec.target ≠ some rd.columns) : g r ≠ true := by
  refine type_mismatch_rejected c g hg r p hp ?_
  rintro ⟨rd', hrd', -, hs⟩
  rw [hrd] at hrd'
  cases hrd'
  exact hne hs

/-- A request that passes the gate has a typed target, and every required statement
declares exactly its columns.

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `p` — 依頼の必須命題の 1 つ。例: sales_daily の「売上金額は負にならない」という命題
* `rd` — その命題の文の、要件ライブラリでの定義。例: sales_daily の 2 列について述べる要件の定義 -/
theorem gate_columns_typed (c : Checkers) (g : Request → Bool) (hg : GateSound c g)
    (r : Request) (h : g r = true) (p : PropSpec) (hp : p ∈ r.spec.propositions) :
    ∃ rd, c.lib.req p.statement = some rd ∧
      targetSchema c r.impl.version r.spec.target = some rd.columns := by
  obtain ⟨rd, hrd, -, hs⟩ := (hg r h).types.1 p hp
  exact ⟨rd, hrd, hs⟩

/-! ## Delta coverage of existing requirements (RV-16) -/

inductive CoverageGap where
  | noBaselineProof
  | assumptionsNotIncluded
  | notWithinScope
  deriving DecidableEq, Repr

/-- Why an existing requirement `p` is **not** guaranteed by a delta pass. Empty list =
covered: proved for the baseline, its assumptions include the preservation assumptions,
and its postcondition depends only on the preservation observation.

意味: 差分・同等性検証で、既存の要件の命題 p が新しい版でも成り立つとは言えない理由の一覧。基準の版 b についての証明済みの証拠が無い、p の前提が保存の前提をすべて含んではいない、p の条件が保存の文 st の観測だけで決まると確認できない、の 3 種類。空なら、差分検証の合格によって p もカバーされる。

例: 基準の版での証明が残っていない要件には noBaselineProof が付く。 -/
def coverageGaps (c : Checkers) (r : Request) (b : VersionIdentity) (st : Digest) (p : PropSpec) :
    List CoverageGap :=
  (if r.baselineEvidence.any (fun e => e.key == p.key && evidenceVerdict c r.spec b p e == .proved)
    then [] else [.noBaselineProof]) ++
  (if r.spec.preservationAssumptions.all (r.spec.statedFor p).contains then []
    else [.assumptionsNotIncluded]) ++
  (if c.factors p.statement st then [] else [.notWithinScope])

/-- RV-16: an existing requirement without coverage gaps holds for the new version (its
generated goal), under sound checkers and a passing delta / equivalence gate.

変数:
* `σ` — 解釈（SQL と要件ライブラリが表す意味、および前提が実データで成り立つかという事実）。例: 要件の文の識別子を「売上金額は負にならない」という条件に対応づける解釈
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のゲート（検証の依頼を通すかどうかを決める関数）。例: 製品が実装する証明ゲート `gate c`
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、要件の版 r3、実装の版 v12 を指定した依頼
* `b` — 基準の実装の版。例: 前回リリースした実装の版 v11
* `st` — 保存の文の識別子。例: 「観測範囲の内容が変わらない」という保存の文の識別子
* `p` — 既存の要件の命題 1 つ（今回の必須命題でなくてもよい）。例: 基準の版で証明済みの「売上金額は負にならない」という命題 -/
theorem coverage_transfer (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (g : Request → Bool) (hg : GateSound c g) (r : Request) (h : g r = true)
    (hm : r.spec.mode ≠ .full) (b : VersionIdentity) (st : Digest) (hb : r.impl.baseline = some b)
    (hst : r.spec.preservationStatement = some st) (p : PropSpec)
    (hgap : coverageGaps c r b st p = []) :
    (genGoal r.spec r.impl.version p (r.spec.statedFor p)).denote σ.E := by
  simp only [coverageGaps, List.append_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false,
    Decidable.not_not] at hgap
  obtain ⟨⟨hbase, hsub⟩, hfac⟩ := hgap
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hbase
  obtain ⟨e, _, _, hbp⟩ := hbase
  have hbden := (proved_semantics σ c hc hbp).1
  have hsub' : ∀ x ∈ r.spec.preservationAssumptions, x ∈ r.spec.statedFor p := by
    intro x hx
    simpa using List.all_eq_true.1 hsub x hx
  obtain ⟨b', sc', st', hb', _, hst', hpden, _⟩ := (gate_semantic_sound σ c hc g hg r h).2 hm
  rw [hb] at hb'
  cases hb'
  rw [hst] at hst'
  cases hst'
  simp only [Goal.denote, genPresGoal] at hpden
  obtain ⟨pd, bb, _, sem, old, hbb, _, hpd, _, _, hsem, hold, hpres⟩ := hpden
  cases hbb
  have hadm : ∀ i, asDenote σ.E (r.spec.statedFor p) i →
      asDenote σ.E r.spec.preservationAssumptions i := fun i ha => asDenote_mono hsub' ha
  cases hk : p.kind with
  | post =>
    simp only [Goal.denote, genGoal, hk, ObligationKind.goalKind] at hbden ⊢
    obtain ⟨rd, semB, hrd, hrt, hsemB, hpc⟩ := hbden
    rw [hold] at hsemB
    cases hsemB
    have hF := hc.factors _ _ hfac rd pd hrd hpd
    exact ⟨rd, sem, hrd, hrt, hsem, preserves_transfer_restrict_partial hadm hpres rd.post
      (fun i s s' hobs hps => hF i s s' hobs hps) false hpc⟩
  | success =>
    simp only [Goal.denote, genGoal, hk, ObligationKind.goalKind] at hbden ⊢
    obtain ⟨rd, semB, hrd, hrt, hsemB, hts⟩ := hbden
    rw [hold] at hsemB
    cases hsemB
    exact ⟨rd, sem, hrd, hrt, hsem, preserves_transfer_restrict_total hadm hpres rd.post rd.post
      true true hts⟩

/-! ## Release gate (I-01, D06, REQ-27, RV-07, RV-11, N-16) -/

/-- 意味: 前提をデータで確認した検査 1 回の記録。どの前提を、どの snapshot の上で、どの実行文脈で検査し、結果の記録がどれかを持つ。

例: 前提「注文IDは重複しない」を 12 月 1 日の snapshot で検査した結果の記録。 -/
structure CheckRecord where
  assumption : String × Digest
  snapshot : Snapshot
  context : Digest
  result : Digest
  deriving DecidableEq, Repr

/-- 意味: リリース判定に出す依頼。証明ゲートへの検証の依頼に、対象とするデータの snapshot、実行文脈、前提の検査記録を添えたもの。

例: `sales_daily` の検証の依頼に、12 月 1 日時点のソーステーブルの snapshot と、前提 3 つの検査記録を添えたもの。 -/
structure ReleaseRequest where
  /-- 意味: 証明ゲートに出す検証の依頼の部分。 -/
  proof : Request
  /-- 意味: リリースの対象とするデータの時点（各ソーステーブルの版）。前提はこの snapshot の上で確認されていなければならない。 -/
  snapshot : Snapshot
  /-- 意味: リリース時の実行文脈の識別子。実行文脈に依存する前提は、この文脈で確認されていなければならない。 -/
  context : Digest
  /-- 意味: 前提をデータで確認した検査記録の一覧。 -/
  checks : List CheckRecord
  deriving DecidableEq, Repr

/-- N-16: the snapshot names each table at most once and covers every source table of the
current closure. -/
def snapshotOk (c : Checkers) (rr : ReleaseRequest) : Bool :=
  match c.graph rr.proof.impl.compiledArtifact with
  | some g => decide (rr.snapshot.map Prod.fst).Nodup &&
      g.sources.all fun s => (rr.snapshot.map Prod.fst).contains s
  | none => false

def SnapshotValid (c : Checkers) (rr : ReleaseRequest) : Prop :=
  ∃ g, c.graph rr.proof.impl.compiledArtifact = some g ∧ (rr.snapshot.map Prod.fst).Nodup ∧
    ∀ s ∈ g.sources, s ∈ rr.snapshot.map Prod.fst

theorem snapshotOk_iff (c : Checkers) (rr : ReleaseRequest) :
    snapshotOk c rr = true ↔ SnapshotValid c rr := by
  unfold snapshotOk SnapshotValid
  cases c.graph rr.proof.impl.compiledArtifact <;> simp [List.all_eq_true]

/-- N-16: context dependence from the stated library; unknown counts as dependent.

意味: 前提 a が実行文脈に依存するかどうか。要件ライブラリの定義に従う。定義が見つからない前提は「依存する」として扱う。

例: ライブラリに定義の無い前提は true。 -/
def ctxDep (c : Checkers) (a : String × Digest) : Bool :=
  match c.lib.assume a with
  | some d => d.contextDependent
  | none => true

/-- 意味: 検査記録 k が、リリース判定の依頼 rr における前提 a に「該当する」かを計算する。同じ前提、同じ snapshot についての記録であり、前提が実行文脈に依存するなら実行文脈も同じであること。

例: 別の日の snapshot で行った検査の記録は該当しない。 -/
def checkRel (c : Checkers) (rr : ReleaseRequest) (a : String × Digest) (k : CheckRecord) : Bool :=
  k.assumption == a && k.snapshot == rr.snapshot && (!ctxDep c a || k.context == rr.context)

/-- 意味: 検査記録 k が前提 a について合格かを計算する。データ検査の検査器が、記録の snapshot、実行文脈、結果に対して「合格」と答えたときだけ true。

例: 検査器が合否を判定できない記録は合格ではない。 -/
def checkPass (c : Checkers) (a : String × Digest) (k : CheckRecord) : Bool :=
  c.dataCheck k.snapshot a k.context k.result == some true

/-- 意味: リリース判定の基準となる定義。証明ゲートを通り、snapshot が各テーブルを 1 回だけ挙げて現在の閉包の全ソーステーブルを含み、明示された前提のすべてが検査記録で確認されている（該当する記録が 1 件以上あり、該当する記録がすべて合格）ときだけ true。技術的な条件だけを判定し、組織としてリリースするかは判定しない。

例: 証明ゲートは通るが、前提の 1 つに該当する検査記録が無い依頼は false。 -/
def releaseGate (c : Checkers) (rr : ReleaseRequest) : Bool :=
  gate c rr.proof && snapshotOk c rr &&
    rr.proof.spec.allAssumptions.all (fun a => confirmedBy rr.checks (checkRel c rr a) (checkPass c a))

/-- 意味: リリース判定を通過してよい依頼の条件を、項目ごとに述べたもの。証明ゲートの条件（`GateValid`）、snapshot が各テーブルを 1 回だけ挙げて全ソーステーブルを含むこと、明示された前提のすべてが検査記録で確認されていること。`releaseGate` はこの条件が成り立つときに限り true を返す（`releaseGate_iff`）。

例: 証明ゲートの条件を満たし、前提 3 つそれぞれに、依頼と同じ snapshot での合格の検査記録がある依頼。 -/
structure ReleaseValid (c : Checkers) (rr : ReleaseRequest) : Prop where
  proofGate : GateValid c rr.proof
  snapshot : SnapshotValid c rr
  confirmed : ∀ a ∈ rr.proof.spec.allAssumptions,
    ConfirmedBy rr.checks (checkRel c rr a) (checkPass c a)

/-- 変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `rr` — リリース判定の依頼（検証の依頼に、データの snapshot、実行文脈、前提の検査記録を添えたもの）。例: sales_daily の検証の依頼に、12 月 1 日時点のソーステーブルの snapshot と検査記録 3 件を添えたもの -/
theorem releaseGate_iff (c : Checkers) (rr : ReleaseRequest) :
    releaseGate c rr = true ↔ ReleaseValid c rr := by
  simp only [releaseGate, Bool.and_eq_true, List.all_eq_true, gate_iff, confirmedBy_iff,
    snapshotOk_iff]
  constructor
  · rintro ⟨⟨hg, hs⟩, hc⟩
    exact ⟨hg, hs, hc⟩
  · intro hv
    exact ⟨⟨hv.proofGate, hv.snapshot⟩, hv.confirmed⟩

theorem releaseGate_sound (c : Checkers) (rr : ReleaseRequest) (h : releaseGate c rr = true) :
    ReleaseValid c rr := (releaseGate_iff c rr).1 h

/-- 意味: リリース判定 g が健全であること。g が通した依頼は、必ず `ReleaseValid` の条件を満たす。製品のリリース判定の実装に求める性質。

例: 基準の定義 `releaseGate c` は健全である。 -/
def ReleaseSound (c : Checkers) (g : ReleaseRequest → Bool) : Prop :=
  ∀ rr, g rr = true → ReleaseValid c rr

/-- **リリース判定を通過したなら、証明された命題は成り立ち、すべての前提がその snapshot
で確認されている。** 検査器が健全なとき: 必須命題の生成された証明目標はすべて真で
ある。また、明示された前提はどれも、依頼の snapshot の上で成り立つ。実行文脈に依存
する前提は、依頼と同じ文脈で確認されている。

変数:
* `σ` — 解釈（SQL と要件ライブラリが表す意味、および前提が実データで成り立つかという事実）。例: 要件の文の識別子を「売上金額は負にならない」という条件に対応づける解釈
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のリリース判定（リリース判定の依頼を通すかどうかを決める関数）。例: 製品が実装する `releaseGate c`
* `rr` — リリース判定の依頼（検証の依頼に、データの snapshot、実行文脈、前提の検査記録を添えたもの）。例: sales_daily の検証の依頼に、12 月 1 日時点のソーステーブルの snapshot と検査記録 3 件を添えたもの
* `p` — 依頼の必須命題の 1 つ。例: sales_daily の「売上金額は負にならない」という命題
* `a` — 明示された前提の 1 つ（名前と識別子）。例: 前提「注文IDは重複しない」
* `ctx` — その前提が確認された実行文脈の識別子。例: リリース時の実行文脈の識別子 -/
theorem releaseGate_semantic_sound (σ : Interp) (c : Checkers) (hc : CheckersSound σ c)
    (g : ReleaseRequest → Bool) (hg : ReleaseSound c g) (rr : ReleaseRequest)
    (h : g rr = true) :
    (∀ p ∈ rr.proof.spec.propositions,
      (genGoal rr.proof.spec rr.proof.impl.version p (rr.proof.spec.statedFor p)).denote σ.E) ∧
    (∀ a ∈ rr.proof.spec.allAssumptions, ∃ ctx, σ.holdsOn rr.snapshot a ctx ∧
      (ctxDep c a = true → ctx = rr.context)) := by
  have hv := hg rr h
  refine ⟨fun p hp => ?_, fun a ha => ?_⟩
  · obtain ⟨⟨e, _, _, hpr⟩, _⟩ := hv.proofGate.obligations p hp
    exact (proved_semantics σ c hc hpr).1
  · obtain ⟨⟨k, _, hrel, hok⟩, _⟩ := hv.confirmed a ha
    simp only [checkRel, checkPass, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
      Bool.not_eq_true'] at hrel hok
    obtain ⟨⟨hka, hks⟩, hctx⟩ := hrel
    refine ⟨k.context, ?_, fun hd => ?_⟩
    · rw [← hks]
      exact hc.dataPass _ _ _ _ hok
    · rcases hctx with h1 | h1
      · rw [hd] at h1
        cases h1
      · exact h1
/-- ある前提に該当する検査の記録のうち、合格でないものが 1 つでもあれば、リリース判定を
通さない。

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のリリース判定（リリース判定の依頼を通すかどうかを決める関数）。例: 製品が実装する `releaseGate c`
* `rr` — リリース判定の依頼（検証の依頼に、データの snapshot、実行文脈、前提の検査記録を添えたもの）。例: sales_daily の検証の依頼に、12 月 1 日時点のソーステーブルの snapshot と検査記録 3 件を添えたもの
* `a` — 明示された前提の 1 つ（名前と識別子）。例: 前提「注文IDは重複しない」
* `k` — その前提に該当する検査記録の 1 つ。例: 同じ snapshot で行い、重複が見つかった検査の記録 -/
theorem conflicting_check_rejected (c : Checkers) (g : ReleaseRequest → Bool)
    (hg : ReleaseSound c g) (rr : ReleaseRequest) (a : String × Digest)
    (ha : a ∈ rr.proof.spec.allAssumptions) (k : CheckRecord) (hk : k ∈ rr.checks)
    (hrel : checkRel c rr a k = true) (hbad : checkPass c a k = false) : g rr ≠ true := by
  intro h
  have := ((hg rr h).confirmed a ha).2 k hk hrel
  rw [hbad] at this
  cases this

/-- ソーステーブルを 1 つでも特定していない snapshot では、リリース判定を通さない。

変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `g` — 任意のリリース判定（リリース判定の依頼を通すかどうかを決める関数）。例: 製品が実装する `releaseGate c`
* `rr` — リリース判定の依頼（検証の依頼に、データの snapshot、実行文脈、前提の検査記録を添えたもの）。例: sales_daily の検証の依頼に、12 月 1 日時点のソーステーブルの snapshot と検査記録 3 件を添えたもの
* `gr` — 現在の版のコンパイル済み成果物から読んだ依存グラフ。例: ソーステーブル raw.orders と raw.customers を持つグラフ
* `s` — その依存グラフのソーステーブルの名前。例: snapshot に挙げられていない raw.customers -/
theorem incomplete_snapshot_rejected (c : Checkers) (g : ReleaseRequest → Bool)
    (hg : ReleaseSound c g) (rr : ReleaseRequest) (gr : Dependency.Graph)
    (hgr : c.graph rr.proof.impl.compiledArtifact = some gr) (s : String) (hs : s ∈ gr.sources)
    (hmiss : s ∉ rr.snapshot.map Prod.fst) : g rr ≠ true := by
  intro h
  obtain ⟨gr', hgr', _, hcov⟩ := (hg rr h).snapshot
  rw [hgr] at hgr'
  cases hgr'
  exact hmiss (hcov s hs)

/-! ## CI gate selection (I-05)

The verification report is defined in `Flowtract.Report`. -/

/-- 意味: CI で、証明ゲートとリリース判定のどちらで判定するかの選択。

例: プルリクエストの検査では proof、リリース前の検査では release を選ぶ。 -/
inductive GateSelection where
  /-- 意味: 証明ゲートで判定する、という選択。 -/
  | proof
  /-- 意味: リリース判定で判定する、という選択。 -/
  | release
  deriving DecidableEq, Repr

/-- 意味: CI での合否。選択が proof なら依頼のうち検証の依頼の部分を証明ゲート `gate` で、release なら依頼全体をリリース判定 `releaseGate` で判定する。

例: 選択が proof なら、前提の検査記録が無くても、証明ゲートを通る依頼は true。 -/
def ciDecision (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest) : Bool :=
  match sel with
  | .proof => gate c rr.proof
  | .release => releaseGate c rr

/-- 変数:
* `c` — 検査器の一式（成果物を検査し直す信頼されたプログラムと読取り器）。例: Lean カーネルによる証明検査、コンパイル済み成果物の依存グラフの読取り、要件リポジトリの読取りをまとめたもの
* `sel` — CI でどちらのゲートで判定するかの選択。例: 証明ゲートを選ぶ proof
* `rr` — リリース判定の依頼（検証の依頼に、データの snapshot、実行文脈、前提の検査記録を添えたもの）。例: sales_daily の検証の依頼に、12 月 1 日時点のソーステーブルの snapshot と検査記録 3 件を添えたもの -/
theorem ciDecision_sound (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (h : ciDecision c sel rr = true) :
    (sel = .proof → GateValid c rr.proof) ∧ (sel = .release → ReleaseValid c rr) := by
  cases sel with
  | proof => exact And.intro (fun _ => gate_sound c _ h) (fun h' => nomatch h')
  | release => exact And.intro (fun h' => nomatch h') (fun _ => releaseGate_sound c _ h)

end Flowtract
