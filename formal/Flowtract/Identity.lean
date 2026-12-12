import Flowtract.Verdict

/-!
# Flowtract.Identity — identities, generated goals, evidence

Digests are opaque strings computed outside the formal model (collision resistance is an
external obligation).

* `SpecIdentity` identifies the specification given as input to a requirement
  verification: the target, the digest of the specification text, the propositions to
  verify and the stated assumptions. `EquivSpec` does the same for an equivalence
  verification. The digest **identifies** the text that was given; Flowtract keeps no
  versions of a specification and no registry of them.
* `VersionIdentity` identifies one implementation version: revision, compiled artifact,
  dependency closure, configuration, semantics version.
* `Goal` is the **proof obligation** — kind, target table, implementation version, the
  old version (preservation only), statement, observation scope, assumptions. Goals are
  produced only by `genGoal` / `genPresGoal` from the stated specification and the
  implementation identity. A prover (AI or human) supplies a proof artifact and declares
  which goal it proves; it is accepted only if that declaration equals the generated
  goal, so the prover cannot choose or alter what is proved.
* Evidence carries its provenance (`EvidenceBinding`). Evidence is never carried over
  from an earlier run: every item is checked against the goal generated now.
-/

namespace Flowtract

/-- One stated required obligation.

意味: 要件として述べられた、検証すべき条件1件。要件ID、種別（事後条件か成功の保証か）、命題の内容の識別子、その条件だけに付く前提から成る。

例: 要件ID `REQ-SALES-01`、種別は事後条件、命題「売上合計が入力と一致する」の識別子、前提「`orders` に重複キーが無い」。 -/
structure PropSpec where
  /-- 意味: 要件ID（要件を見分ける名前）。例: `REQ-SALES-01` -/
  id : String
  /-- 意味: 条件の種別。事後条件（成功した結果が満たすべきこと）か、成功の保証か。 -/
  kind : ObligationKind
  /-- 意味: 命題の内容を表す識別子（内容から計算した要約値）。内容が変われば識別子も変わる。 -/
  statement : Digest
  localAssumptions : AssumptionSet
  deriving DecidableEq, Repr

/-- 意味: 条件を一意に指すキー。要件IDと種別の組。

例: （`REQ-SALES-01`、事後条件）。 -/
def PropSpec.key (p : PropSpec) : String × ObligationKind := (p.id, p.kind)

/-- The specification of one final table: what is required of it, under which stated
assumptions. It is the formal side of the Lean specification that people review.

意味: 1つの最終テーブルに対する、入力として与えられた現在の仕様の識別情報。対象テーブル、仕様の本文の識別子、検証すべき条件の一覧、共通の前提、形式命題の無い条件の一覧から成る。

例: 対象テーブル `sales_daily`、仕様の本文の要約値、条件3件、共通の前提1件。 -/
structure SpecIdentity where
  /-- 意味: 検証対象の最終テーブル（またはビュー）の名前。例: `sales_daily` -/
  target : String
  /-- Digest of the specification text given as input. It identifies that text and nothing
  else: Flowtract registers no revisions and manages no versions of a specification.

  意味: 入力として与えられた仕様の本文を特定する識別子（内容から計算した要約値）。版を管理するためのものではなく、どの本文に対する検証かを特定するためのもの。例: 仕様ファイル群の要約値。 -/
  specDigest : Digest
  /-- 意味: 検証すべき条件の一覧。例: `REQ-SALES-01` の事後条件と `REQ-SALES-02` の成功の保証の2件。 -/
  propositions : List PropSpec
  /-- 意味: すべての条件に共通する前提の一覧（前提の名前と内容の識別子の組）。例: 「入力テーブルは空でない」。 -/
  commonAssumptions : AssumptionSet
  /-- Conditions the specification states in words without a formal proposition. They are
  listed in the report as "not formalized"; no verification reads them
  (`report_ignores_unformalized` in `Flowtract.Report`).

  意味: 仕様に言葉で書かれているが、対応する形式命題がまだ無い条件の一覧（条件を見分ける名前）。報告に「形式化されていない条件」として並べるためだけに持つ。検証はこの一覧を読まず、これらの条件については何も主張しない。例: 「返品は売上から除く」という条件 `REQ-SALES-03/c2`。 -/
  unformalized : List String
  deriving DecidableEq, Repr

/-- 意味: ある条件について要件が述べている前提の全体。共通の前提に、その条件だけに付く前提を加えたもの。

例: 共通の前提「入力テーブルは空でない」と、条件 `REQ-SALES-01` 固有の前提「`orders` に重複キーが無い」を合わせた2件。 -/
def SpecIdentity.statedFor (s : SpecIdentity) (p : PropSpec) : AssumptionSet :=
  s.commonAssumptions ++ p.localAssumptions

/-- 意味: 仕様に現れる前提をすべて集めた一覧。共通の前提と、各条件に付く前提を合わせたもの。

例: 共通の前提1件と、条件 `REQ-SALES-01` 固有の前提1件の、合わせて2件。 -/
def SpecIdentity.allAssumptions (s : SpecIdentity) : AssumptionSet :=
  s.commonAssumptions ++ s.propositions.flatMap (·.localAssumptions)

/-- 意味: 要件一式が整っていること。条件のキー（要件IDと種別）に重複が無く、同じ名前の前提が違う内容で2度現れない。

例: `REQ-SALES-01` の事後条件が2件書かれている要件一式は、整っていない。 -/
def SpecIdentity.WellFormed (s : SpecIdentity) : Prop :=
  (s.propositions.map PropSpec.key).Nodup ∧
  ∀ a ∈ s.allAssumptions, ∀ b ∈ s.allAssumptions, a.1 = b.1 → a.2 = b.2

instance (s : SpecIdentity) : Decidable s.WellFormed := by
  unfold SpecIdentity.WellFormed; infer_instance

/-- Identity of one implementation version.

意味: 実装の1つの版を特定する情報。ソースの版、公式CLIがコンパイルした成果物、依存する全ノード、実行設定、意味論の版から成る。

例: 実装の版 v12。コンパイル済み成果物の要約値、`stg_orders` → `sales_daily` の依存閉包、実行設定の要約値、意味論の版 `2026.1`。 -/
structure VersionIdentity where
  /-- Identifier of the revision of the project sources (opaque; not necessarily a Git
  commit id). What is verified is decided by the compiled artifact and the closure
  below, never by this identifier alone. -/
  revision : Digest
  /-- Official CLI compiled artifact. -/
  compiledArtifact : Digest
  /-- Checked dependency closure: node name and compiled-SQL digest, topological order.

  意味: 最終テーブルが依存するすべてのノードの一覧。ノード名と、そのコンパイル済みSQLの識別子の組を依存順に並べたもの。例: `stg_orders`、`sales_daily` の2件。 -/
  closure : List (String × Digest)
  /-- Execution configuration (materializations, write mode, SQL dialect, engine). -/
  configuration : Digest
  /-- 意味: 検証に使った SQL の形式的意味論の版。例: `2026.1` -/
  semanticsVersion : String
  deriving DecidableEq, Repr

/-- 意味: 検証にかける実装の識別情報。検証対象の版の内容と、使ったツールの版を持つ。

例: 実装の版 v12、ツールは Dataform CLI 3.0 と Lean 4.x。 -/
structure ImplIdentity where
  /-- 意味: プロジェクトのソースの版の識別子。何を検証するかは、この識別子ではなく成果物と依存閉包で決まる。 -/
  implRevision : Digest
  /-- 意味: 公式CLIが実装をコンパイルして出力した成果物の識別子。 -/
  compiledArtifact : Digest
  /-- 意味: 最終テーブルが依存するすべてのノードの一覧。ノード名と、そのコンパイル済みSQLの識別子の組を依存順に並べたもの。 -/
  closure : List (String × Digest)
  /-- 意味: 実行設定（マテリアライズの方式、書き込み方式、SQL の方言、実行エンジンなど）の識別子。 -/
  configuration : Digest
  /-- 意味: 検証に使った SQL の形式的意味論の版。例: `2026.1` -/
  semanticsVersion : String
  /-- 意味: 検証に使ったツールの名前と版の一覧。例: （`dataform`、`3.0.0`）、（`lean`、`4.20.0`）。 -/
  toolVersions : List (String × String)
  deriving DecidableEq, Repr

/-- 意味: 実装の識別情報から、検証対象の版そのものを特定する部分（ソースの版、成果物、依存閉包、実行設定、意味論の版）を取り出したもの。ツールの版は含まない。

例: 実装の版 v12 の版識別情報。 -/
def ImplIdentity.version (i : ImplIdentity) : VersionIdentity :=
  ⟨i.implRevision, i.compiledArtifact, i.closure, i.configuration, i.semanticsVersion⟩

/-- The specification of an equivalence verification: which table is compared, under
which stated assumptions, within which stated observation scope.

意味: 等価性検証の仕様の識別情報。旧い版と新しい版の出力を、どのテーブルについて、どの前提のもとで、どの観測範囲で比べるかを定める。対象テーブル、仕様の本文の識別子、明示された前提、観測範囲、保存の命題から成る。どれも省略できない。

例: 対象テーブル `sales_daily` について、前提「入力はカタログの型に合う」のもとで、`label` 列を除く全列を観測範囲として、旧い版と新しい版の出力が一致することを求める仕様。 -/
structure EquivSpec where
  /-- 意味: 比較の対象とする最終テーブル（またはビュー）の名前。例: `sales_daily` -/
  target : String
  /-- 意味: 入力として与えられた等価性検証の仕様の本文を特定する識別子。版を管理するためのものではない。 -/
  specDigest : Digest
  /-- 意味: 保存の命題に付く、明示された前提の一覧（前提の名前と内容の識別子の組）。 -/
  assumptions : AssumptionSet
  /-- 意味: 「同じ」とみなす観測範囲（どの列・どの性質を比べるか）の識別子。 -/
  observationScope : Digest
  /-- 意味: 旧い版から保存されるべき内容を述べた命題（保存の命題）の識別子。 -/
  statement : Digest
  deriving DecidableEq, Repr

/-- 意味: 等価性検証の仕様が整っていること。同じ名前の前提が違う内容で2度現れない。

例: 前提「A1」が2つの異なる内容で書かれている仕様は、整っていない。 -/
def EquivSpec.WellFormed (s : EquivSpec) : Prop :=
  ∀ a ∈ s.assumptions, ∀ b ∈ s.assumptions, a.1 = b.1 → a.2 = b.2

instance (s : EquivSpec) : Decidable s.WellFormed := by
  unfold EquivSpec.WellFormed; infer_instance

/-! ## Generated proof obligations -/

inductive GoalKind where
  | post
  | success
  | preservation
  deriving DecidableEq, Repr

/-- 意味: 条件の種別（事後条件・成功の保証）を、対応する証明目標の種別に写す対応。違う種別は違う証明目標の種別になる。 -/
def ObligationKind.goalKind : ObligationKind → GoalKind
  | .post => .post
  | .success => .success

/-- 意味: 証明目標。何を証明しなければならないかを定める。種別、対象テーブル、実装の版、旧い版（保存のときだけ）、命題、観測範囲（保存のときだけ）、使う前提から成る。製品が仕様と実装から生成し、証明する側は選べない。

例: 対象テーブル `sales_daily`、実装の版 v12 について、命題「売上合計が入力と一致する」を前提「重複キーが無い」のもとで証明する、という目標。 -/
structure Goal where
  /-- 意味: 証明目標の種別。事後条件、成功の保証、保存のいずれか。 -/
  kind : GoalKind
  /-- 意味: この証明目標が対象にしている最終テーブルの名前。 -/
  target : String
  /-- 意味: この証明目標が対象にしている実装の版。例: 実装の版 v12。 -/
  impl : VersionIdentity
  /-- 意味: 保存の証明目標で、比較の相手となる旧い版。保存以外の目標には無い。 -/
  old : Option VersionIdentity
  /-- 意味: 証明すべき命題の内容を表す識別子。 -/
  statement : Digest
  /-- 意味: 保存の証明目標で、比較する観測範囲の識別子。保存以外の目標には無い。 -/
  scope : Option Digest
  /-- 意味: 証明が使ってよい前提の一覧。 -/
  assumptions : AssumptionSet
  deriving DecidableEq, Repr

/-- The only way an ordinary obligation's goal is formed: from the stated spec, the
stated proposition, the version under verification and the assumptions the proof
uses (which are then compared with the stated ones).

意味: 通常の条件1件に対する証明目標を生成する。仕様、検証対象の実装の版、条件、証明が使う前提から決まる。

例: `sales_daily` の仕様、実装の版 v12、条件 `REQ-SALES-01`、前提「重複キーが無い」から作った証明目標。 -/
def genGoal (s : SpecIdentity) (v : VersionIdentity) (p : PropSpec) (used : AssumptionSet) :
    Goal :=
  ⟨p.kind.goalKind, s.target, v, none, p.statement, none, used⟩

/-- The only way the preservation goal is formed.

意味: 保存の命題に対する証明目標を生成する。等価性検証の仕様（対象テーブル、観測範囲、保存の命題）、新しい版、旧い版、証明が使う前提から決まる。

例: `sales_daily` について、新しい版 v12 が旧い版 v11 と指定した観測範囲で同じ結果になる、という証明目標。 -/
def genPresGoal (s : EquivSpec) (v old : VersionIdentity) (used : AssumptionSet) : Goal :=
  ⟨.preservation, s.target, v, some old, s.statement, some s.observationScope, used⟩

/-- A generated goal determines kind, target, version, statement and assumptions;
any difference in one of them is a different goal.

変数:
* `s` — 1つ目の仕様。例: `sales_daily` の仕様
* `s'` — 2つ目の仕様。例: `orders_daily` の仕様
* `v` — 1つ目の実装の版。例: 実装の版 v12
* `v'` — 2つ目の実装の版。例: 実装の版 v11
* `p` — 1つ目の条件。例: `REQ-SALES-01` の事後条件
* `p'` — 2つ目の条件。例: `REQ-SALES-02` の事後条件
* `u` — 1つ目の目標で証明が使う前提。例: 「重複キーが無い」
* `u'` — 2つ目の目標で証明が使う前提。例: 前提なし -/
theorem genGoal_inj {s s' : SpecIdentity} {v v' : VersionIdentity} {p p' : PropSpec}
    {u u' : AssumptionSet} (h : genGoal s v p u = genGoal s' v' p' u') :
    p.kind.goalKind = p'.kind.goalKind ∧ s.target = s'.target ∧ v = v' ∧
      p.statement = p'.statement ∧ u = u' := by
  simp only [genGoal, Goal.mk.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- 変数:
* `k` — 1つ目の条件の種別。例: 事後条件
* `k'` — 2つ目の条件の種別。例: 成功の保証 -/
theorem goalKind_inj {k k' : ObligationKind} (h : k.goalKind = k'.goalKind) : k = k' := by
  cases k <;> cases k' <;> simp_all [ObligationKind.goalKind]

/-! ## Evidence -/

inductive SatArtifact where
  | witness (d : Digest)
  | contradiction (d : Digest)
  | none
  deriving DecidableEq, Repr

inductive Artifact where
  /-- 意味: 証明が提出されたこと。証明の識別子と、その証明が使った前提の一覧を持つ。例: 前提「重複キーが無い」だけを使った証明。 -/
  | proof (proofDigest : Digest) (used : AssumptionSet)
  | counterexample (witness : Digest)
  | timeout
  | exhausted
  | unsupported
  | toolFailure
  deriving DecidableEq, Repr

/-- **Provenance** of a piece of evidence: the tool versions it was produced and checked
with and the digest of the specification it was produced against.

Provenance is not part of what is proved. Whether a proof is valid is decided only by
re-running the checkers on the artifact for the generated goal (`evidenceVerdict` does
not read the binding, `verdict_ignores_binding` in `Flowtract.Verification`). The binding
decides something else: whether the evidence belongs to the run it is presented in.

意味: 証拠の出どころ（束縛）。その証拠がどのツールの版で作られ、どの仕様の本文に対して作られたか。

例: Lean 4.20.0 で検査され、要約値 d3 の仕様に対して作られた証拠。 -/
structure EvidenceBinding where
  /-- 意味: 証拠を作り、検査したツールの名前と版の一覧。 -/
  toolVersions : List (String × String)
  /-- 意味: 証拠が作られたときの仕様の本文の識別子。例: 仕様ファイル群の要約値 d3。 -/
  specDigest : Digest
  deriving DecidableEq, Repr

/-- The binding of evidence produced for the version under verification.

意味: 今回の要件検証で作られる証拠が持つべき束縛。実装の識別情報にあるツールの版と、仕様の本文の識別子から決まる。

例: ツールの版が Lean 4.20.0、仕様の要約値が d3 という束縛。 -/
def genBinding (s : SpecIdentity) (i : ImplIdentity) : EvidenceBinding :=
  ⟨i.toolVersions, s.specDigest⟩

/-- The binding of evidence produced for an equivalence verification.

意味: 今回の等価性検証で作られる証拠が持つべき束縛。依頼にあるツールの版と、等価性検証の仕様の本文の識別子から決まる。

例: ツールの版が Lean 4.20.0、等価性検証の仕様の要約値が e1 という束縛。 -/
def genEquivBinding (s : EquivSpec) (tools : List (String × String)) : EvidenceBinding :=
  ⟨tools, s.specDigest⟩

/-- Evidence for one obligation. `goal` is what the prover *declares* to have proved; it
is accepted only if it equals the generated goal.

意味: 条件1件に対する証拠。どの条件のものか、出どころ、証明したと申告する目標、提出物（証明・反例・時間切れなど）、前提が矛盾しないことの確認結果から成る。

例: 条件 `REQ-SALES-01`（事後条件）について、実装の版 v12 に対する証明を提出した証拠。 -/
structure ProofEvidence where
  /-- 意味: この証拠がどの条件のものか（要件IDと種別の組）。 -/
  key : String × ObligationKind
  /-- 意味: この証拠の出どころ（ツールの版、仕様の本文の識別子）。 -/
  binding : EvidenceBinding
  /-- 意味: 証明した側が「これを証明した」と申告する証明目標。製品が生成した目標と一致するときだけ受け入れられる。 -/
  goal : Goal
  /-- 意味: 提出物。証明、反例、時間切れ、探索の打ち切り、未対応、ツールの失敗のいずれか。 -/
  artifact : Artifact
  statedSat : SatArtifact
  usedSat : SatArtifact
  deriving DecidableEq, Repr

/-- Evidence for the preservation obligation of an equivalence verification.

意味: 保存の命題（旧い版から保存されるべき内容）に対する証拠。出どころ、申告する証明目標、提出物、前提が矛盾しないことの確認結果から成る。

例: 新しい版 v12 が旧い版 v11 と同じ `sales_daily` を出力することの証明を提出した証拠。 -/
structure PreservationEvidence where
  binding : EvidenceBinding
  goal : Goal
  artifact : Artifact
  statedSat : SatArtifact
  usedSat : SatArtifact
  deriving DecidableEq, Repr

end Flowtract
