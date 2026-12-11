import Flowtract.Verdict

/-!
# Flowtract.Identity — identities, generated goals, evidence
(REQ-04, REQ-14, REQ-15, REQ-29, REQ-36, REQ-39;
 Q-05, Q-07, RV-02, RV-06, RV-12, RV-13)

Digests are opaque strings computed outside the formal model (collision resistance is an
external obligation, Q-08).

* `VersionIdentity` identifies one implementation version: revision, compiled artifact,
  dependency closure, configuration, semantics version. The **baseline** of delta /
  equivalence verification is a full `VersionIdentity` (RV-13).
* `Goal` is the **proof obligation** — kind, target table, implementation version,
  baseline version, stated statement, observation scope, assumptions. Goals are
  produced only by `genGoal` / `genPresGoal` from the stated specification and the
  implementation identity (RV-12). A prover (AI or human) supplies a proof artifact and
  declares which goal it proves; the gate accepts it only if that declaration equals the
  generated goal, so the prover cannot choose or alter what is proved.
-/

namespace Flowtract

/-- 意味: 検証の方式。全要件を検証する（full）、基準の版との差分だけを検証する（delta）、基準の版と同じ結果になることを検証する（equivalence）、のいずれか。

例: リファクタリング後の実装が以前の版と同じ出力になることを確かめる依頼では equivalence を指定する。 -/
inductive Mode where
  /-- 意味: 対象テーブルに対する要件をすべて検証する方式。 -/
  | full
  /-- 意味: 基準の版からの差分を検証する方式（基準の版の指定が必要）。 -/
  | delta
  | equivalence
  deriving DecidableEq, Repr

/-- One stated required obligation (Q-07, Q-05).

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
assumptions. It is the formal side of the requirement artifact that people review.

意味: 1つの最終テーブルに対する要件一式の識別情報。対象テーブル、要件の版、検証の方式、条件の一覧、前提などから成る。

例: 対象テーブル `sales_daily`、要件の版 r3、方式は full、条件3件、共通の前提1件。 -/
structure SpecIdentity where
  /-- 意味: 検証対象の最終テーブル（またはビュー）の名前。例: `sales_daily` -/
  target : String
  /-- Identifier of the revision of the requirement repository. It is an opaque content
  identifier: a Git commit id is one possibility, a digest of the stored files is
  another. Nothing in the specification requires the repository to be under Git.

  意味: この要件一式が属する要件の版の識別子。例: 要件リポジトリのコミットID、または保存ファイルの要約値。 -/
  reqRevision : Digest
  /-- Baseline requirement revision for delta / equivalence (RV-10, RV-13).

  意味: 差分検証・同値性検証で比較の基準にする要件の版の識別子。指定が無いこともある。 -/
  baseReqRevision : Option Digest
  /-- 意味: この要件一式をどの方式（full / delta / equivalence）で検証するか。 -/
  mode : Mode
  /-- 意味: 検証すべき条件の一覧。例: `REQ-SALES-01` の事後条件と `REQ-SALES-02` の成功の保証の2件。 -/
  propositions : List PropSpec
  commonAssumptions : AssumptionSet
  /-- 意味: 差分検証・同値性検証で「同じ」とみなす観測範囲（どの列・どの性質を比べるか）の識別子。指定が無いこともある。 -/
  observationScope : Option Digest
  /-- 意味: 基準の版から保存されるべき内容を述べた命題（保存の命題）の識別子。指定が無いこともある。 -/
  preservationStatement : Option Digest
  /-- 意味: 保存の命題に付く前提の一覧（前提の名前と内容の識別子の組）。 -/
  preservationAssumptions : AssumptionSet
  deriving DecidableEq, Repr

/-- 意味: ある条件について要件が述べている前提の全体。共通の前提に、その条件だけに付く前提を加えたもの。

例: 共通の前提「入力テーブルは空でない」と、条件 `REQ-SALES-01` 固有の前提「`orders` に重複キーが無い」を合わせた2件。 -/
def SpecIdentity.statedFor (s : SpecIdentity) (p : PropSpec) : AssumptionSet :=
  s.commonAssumptions ++ p.localAssumptions

/-- 意味: 要件一式に現れる前提をすべて集めた一覧。共通の前提、各条件に付く前提、保存の命題に付く前提を合わせたもの。 -/
def SpecIdentity.allAssumptions (s : SpecIdentity) : AssumptionSet :=
  s.commonAssumptions ++ s.propositions.flatMap (·.localAssumptions) ++
    s.preservationAssumptions

/-- 意味: 要件一式が整っていること。条件のキー（要件IDと種別）に重複が無く、同じ名前の前提が違う内容で2度現れない。

例: `REQ-SALES-01` の事後条件が2件書かれている要件一式は、整っていない。 -/
def SpecIdentity.WellFormed (s : SpecIdentity) : Prop :=
  (s.propositions.map PropSpec.key).Nodup ∧
  ∀ a ∈ s.allAssumptions, ∀ b ∈ s.allAssumptions, a.1 = b.1 → a.2 = b.2

instance (s : SpecIdentity) : Decidable s.WellFormed := by
  unfold SpecIdentity.WellFormed; infer_instance

/-- RV-13: identity of one implementation version.

意味: 実装の1つの版を特定する情報。ソースの版、公式CLIがコンパイルした成果物、依存する全ノード、実行設定、意味論の版から成る。

例: 実装の版 v12。コンパイル済み成果物の要約値、`stg_orders` → `sales_daily` の依存閉包、実行設定の要約値、意味論の版 `2026.1`。 -/
structure VersionIdentity where
  /-- Identifier of the revision of the project sources (opaque; not necessarily a Git
  commit id). What is verified is decided by the compiled artifact and the closure
  below, never by this identifier alone. -/
  revision : Digest
  /-- Official CLI compiled artifact (RV-09). -/
  compiledArtifact : Digest
  /-- Checked dependency closure: node name and compiled-SQL digest, topological order.

  意味: 最終テーブルが依存するすべてのノードの一覧。ノード名と、そのコンパイル済みSQLの識別子の組を依存順に並べたもの。例: `stg_orders`、`sales_daily` の2件。 -/
  closure : List (String × Digest)
  /-- Execution configuration (materializations, write mode; RV-15). -/
  configuration : Digest
  /-- 意味: 検証に使った SQL の形式的意味論の版。例: `2026.1` -/
  semanticsVersion : String
  deriving DecidableEq, Repr

/-- 意味: 検証にかける実装の識別情報。検証対象の版の内容に加え、比較の基準にする版（あれば）と、使ったツールの版を持つ。

例: 実装の版 v12、基準の版 v11、ツールは Dataform CLI 3.0 と Lean 4.x。 -/
structure ImplIdentity where
  implRevision : Digest
  /-- 意味: 公式CLIが実装をコンパイルして出力した成果物の識別子。 -/
  compiledArtifact : Digest
  /-- Full identity of the baseline version for delta / equivalence (RV-13).

  意味: 差分検証・同値性検証で比較の基準にする実装の版。指定が無いこともある。例: 1つ前にリリースした版 v11。 -/
  baseline : Option VersionIdentity
  /-- 意味: 最終テーブルが依存するすべてのノードの一覧。ノード名と、そのコンパイル済みSQLの識別子の組を依存順に並べたもの。 -/
  closure : List (String × Digest)
  /-- 意味: 実行設定（マテリアライズの方式、書き込み方式など）の識別子。 -/
  configuration : Digest
  /-- 意味: 検証に使った SQL の形式的意味論の版。例: `2026.1` -/
  semanticsVersion : String
  /-- 意味: 検証に使ったツールの名前と版の一覧。例: （`dataform`、`3.0.0`）、（`lean`、`4.20.0`）。 -/
  toolVersions : List (String × String)
  deriving DecidableEq, Repr

/-- 意味: 実装の識別情報から、検証対象の版そのものを特定する部分（ソースの版、成果物、依存閉包、実行設定、意味論の版）を取り出したもの。基準の版とツールの版は含まない。

例: 実装の版 v12 の版識別情報。 -/
def ImplIdentity.version (i : ImplIdentity) : VersionIdentity :=
  ⟨i.implRevision, i.compiledArtifact, i.closure, i.configuration, i.semanticsVersion⟩

/-! ## Generated proof obligations (RV-12) -/

inductive GoalKind where
  | post
  | success
  | preservation
  deriving DecidableEq, Repr

/-- 意味: 条件の種別（事後条件・成功の保証）を、対応する証明目標の種別に写す対応。違う種別は違う証明目標の種別になる。 -/
def ObligationKind.goalKind : ObligationKind → GoalKind
  | .post => .post
  | .success => .success

/-- 意味: 証明目標。何を証明しなければならないかを定める。種別、対象テーブル、実装の版、基準の版、命題、観測範囲、使う前提から成る。製品が要件と実装から生成し、証明する側は選べない。

例: 対象テーブル `sales_daily`、実装の版 v12 について、命題「売上合計が入力と一致する」を前提「重複キーが無い」のもとで証明する、という目標。 -/
structure Goal where
  kind : GoalKind
  target : String
  /-- 意味: この証明目標が対象にしている実装の版。例: 実装の版 v12。 -/
  impl : VersionIdentity
  baseline : Option VersionIdentity
  statement : Digest
  scope : Option Digest
  assumptions : AssumptionSet
  deriving DecidableEq, Repr

/-- The only way an ordinary obligation's goal is formed: from the stated spec, the
stated proposition, the version under verification and the assumptions the proof
uses (which the gate then compares with the stated ones).

意味: 通常の条件1件に対する証明目標を生成する。要件一式、検証対象の実装の版、条件、証明が使う前提から決まる。

例: `sales_daily` の要件一式、実装の版 v12、条件 `REQ-SALES-01`、前提「重複キーが無い」から作った証明目標。 -/
def genGoal (s : SpecIdentity) (v : VersionIdentity) (p : PropSpec) (used : AssumptionSet) :
    Goal :=
  ⟨p.kind.goalKind, s.target, v, none, p.statement, none, used⟩

/-- The only way the preservation goal is formed (RV-12, RV-13).

意味: 保存の命題に対する証明目標を生成する。要件一式、検証対象の版、基準の版、観測範囲、保存の命題、証明が使う前提から決まる。

例: `sales_daily` について、実装の版 v12 が基準の版 v11 と指定した観測範囲で同じ結果になる、という証明目標。 -/
def genPresGoal (s : SpecIdentity) (v b : VersionIdentity) (sc st : Digest)
    (used : AssumptionSet) : Goal :=
  ⟨.preservation, s.target, v, some b, st, some sc, used⟩

/-- RV-12: a generated goal determines kind, target, version, statement and assumptions;
any difference in one of them is a different goal. -/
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
with and the requirement revision it was produced against (REQ-14).

Provenance is not part of what is proved. Whether a proof is valid is decided only by
re-running the checkers on the artifact for the generated goal (`evidenceVerdict` does
not read the binding, `verdict_ignores_binding` in `Flowtract.Gate`). The binding decides
something else: whether stored evidence belongs to the run it is presented in, and
whether it may be reused without a new proof search (`reusable`).

意味: 証拠の出どころ（束縛）。その証拠がどのツールの版で作られ、どの要件の版に対して作られたか。

例: Lean 4.20.0 で検査され、要件の版 r3 に対して作られた証拠。 -/
structure EvidenceBinding where
  /-- 意味: 証拠を作り、検査したツールの名前と版の一覧。 -/
  toolVersions : List (String × String)
  /-- 意味: 証拠が作られたときの要件の版の識別子。例: 要件の版 r3。 -/
  reqRevision : Digest
  deriving DecidableEq, Repr

/-- The binding of evidence produced for the version under verification.

意味: 今回の検証で作られる証拠が持つべき束縛。実装の識別情報にあるツールの版と、要件一式の要件の版から決まる。

例: ツールの版が Lean 4.20.0、要件の版が r3 という束縛。 -/
def genBinding (s : SpecIdentity) (i : ImplIdentity) : EvidenceBinding :=
  ⟨i.toolVersions, s.reqRevision⟩

/-- Evidence for one obligation. `goal` is what the prover *declares* to have proved; it
is accepted only if it equals the generated goal (RV-12).

意味: 条件1件に対する証拠。どの条件のものか、出どころ、証明したと申告する目標、提出物（証明・反例・時間切れなど）、前提が矛盾しないことの確認結果から成る。

例: 条件 `REQ-SALES-01`（事後条件）について、実装の版 v12 に対する証明を提出した証拠。 -/
structure ProofEvidence where
  /-- 意味: この証拠がどの条件のものか（要件IDと種別の組）。 -/
  key : String × ObligationKind
  /-- 意味: この証拠の出どころ（ツールの版、要件の版）。 -/
  binding : EvidenceBinding
  /-- 意味: 証明した側が「これを証明した」と申告する証明目標。製品が生成した目標と一致するときだけ受け入れられる。 -/
  goal : Goal
  /-- 意味: 提出物。証明、反例、時間切れ、探索の打ち切り、未対応、ツールの失敗のいずれか。 -/
  artifact : Artifact
  statedSat : SatArtifact
  usedSat : SatArtifact
  deriving DecidableEq, Repr

/-- Evidence for the preservation obligation (RV-01, RV-08, RV-13).

意味: 保存の命題（基準の版から保存されるべき内容）に対する証拠。出どころ、申告する証明目標、提出物、前提が矛盾しないことの確認結果から成る。

例: 実装の版 v12 が基準の版 v11 と同じ `sales_daily` を出力することの証明を提出した証拠。 -/
structure PreservationEvidence where
  binding : EvidenceBinding
  goal : Goal
  artifact : Artifact
  statedSat : SatArtifact
  usedSat : SatArtifact
  deriving DecidableEq, Repr

/-- Conservative reuse criterion (REQ-15): stored evidence may be presented again
without a new proof search only if its key, its declared goal (which contains the whole
version identity, statement and assumptions) and its provenance are identical to what the
current run generates. Reuse never skips the check of the proof: the gate re-runs the
checkers on every evidence item it is given.

意味: 保存してある証拠を、新しい証明探索なしにもう一度提出してよいかの判定。条件のキー、申告した証明目標、出どころの3つが、今回の検証で生成されるものとすべて同じときだけ「よい」とする。

例: 実装の版も要件の版もツールの版も前回と同じなら、前回の証拠を再利用できる。 -/
def reusable (ev : ProofEvidence) (key : String × ObligationKind) (g : Goal)
    (b : EvidenceBinding) : Bool :=
  ev.key == key && ev.goal == g && ev.binding == b

/-- **再利用できる証拠は、命題・証明目標・束縛がすべて一致するものだけである。**

変数:
* `ev` — 保存してある証拠。例: 前回の検証で作った `REQ-SALES-01` の証明
* `key` — 今回検証する条件のキー（要件IDと種別）。例: （`REQ-SALES-01`、事後条件）
* `g` — 今回の検証で生成された証明目標。例: `sales_daily`、実装の版 v12 に対する目標
* `b` — 今回の検証で証拠が持つべき束縛。例: Lean 4.20.0、要件の版 r3 -/
theorem reusable_sound (ev : ProofEvidence) (key : String × ObligationKind) (g : Goal)
    (b : EvidenceBinding) (h : reusable ev key g b = true) :
    ev.key = key ∧ ev.goal = g ∧ ev.binding = b := by
  simpa [reusable, and_assoc] using h

/-- 依存閉包が異なる証拠は、再利用しない。

変数:
* `ev` — 保存してある証拠。例: 依存ノード `stg_orders` を変更する前に作った証明
* `key` — 今回検証する条件のキー（要件IDと種別）。例: （`REQ-SALES-01`、事後条件）
* `g` — 今回の検証で生成された証明目標。例: `stg_orders` を変更した後の実装の版に対する目標
* `b` — 今回の検証で証拠が持つべき束縛。例: Lean 4.20.0、要件の版 r3 -/
theorem closure_change_blocks_reuse (ev : ProofEvidence) (key : String × ObligationKind)
    (g : Goal) (b : EvidenceBinding) (h : ev.goal.impl.closure ≠ g.impl.closure) :
    reusable ev key g b = false := by
  cases hr : reusable ev key g b
  · rfl
  · exact absurd (congrArg (fun g => g.impl.closure) (reusable_sound _ _ _ _ hr).2.1) h

/-- 意味論の版が異なる証拠は、再利用しない。

変数:
* `ev` — 保存してある証拠。例: 意味論の版 `2026.1` のもとで作った証明
* `key` — 今回検証する条件のキー（要件IDと種別）。例: （`REQ-SALES-01`、事後条件）
* `g` — 今回の検証で生成された証明目標。例: 意味論の版 `2026.2` の実装の版に対する目標
* `b` — 今回の検証で証拠が持つべき束縛。例: Lean 4.20.0、要件の版 r3 -/
theorem semantics_change_blocks_reuse (ev : ProofEvidence) (key : String × ObligationKind)
    (g : Goal) (b : EvidenceBinding)
    (h : ev.goal.impl.semanticsVersion ≠ g.impl.semanticsVersion) :
    reusable ev key g b = false := by
  cases hr : reusable ev key g b
  · rfl
  · exact absurd (congrArg (fun g => g.impl.semanticsVersion) (reusable_sound _ _ _ _ hr).2.1) h

/-- 別の版のツールで作られた証拠は、再利用しない。

変数:
* `ev` — 保存してある証拠。例: Lean 4.19.0 で作った証明
* `key` — 今回検証する条件のキー（要件IDと種別）。例: （`REQ-SALES-01`、事後条件）
* `g` — 今回の検証で生成された証明目標。例: `sales_daily`、実装の版 v12 に対する目標
* `b` — 今回の検証で証拠が持つべき束縛。例: Lean 4.20.0、要件の版 r3 -/
theorem tool_change_blocks_reuse (ev : ProofEvidence) (key : String × ObligationKind)
    (g : Goal) (b : EvidenceBinding) (h : ev.binding.toolVersions ≠ b.toolVersions) :
    reusable ev key g b = false := by
  cases hr : reusable ev key g b
  · rfl
  · exact absurd (congrArg (·.toolVersions) (reusable_sound _ _ _ _ hr).2.2) h

/-- 別の要件の版に対して作られた証拠は、再利用しない。

変数:
* `ev` — 保存してある証拠。例: 要件の版 r2 に対して作った証明
* `key` — 今回検証する条件のキー（要件IDと種別）。例: （`REQ-SALES-01`、事後条件）
* `g` — 今回の検証で生成された証明目標。例: `sales_daily`、実装の版 v12 に対する目標
* `b` — 今回の検証で証拠が持つべき束縛。例: Lean 4.20.0、要件の版 r3 -/
theorem reqRevision_change_blocks_reuse (ev : ProofEvidence) (key : String × ObligationKind)
    (g : Goal) (b : EvidenceBinding) (h : ev.binding.reqRevision ≠ b.reqRevision) :
    reusable ev key g b = false := by
  cases hr : reusable ev key g b
  · rfl
  · exact absurd (congrArg (·.reqRevision) (reusable_sound _ _ _ _ hr).2.2) h

end Flowtract
