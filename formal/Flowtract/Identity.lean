import Flowtract.Verdict

/-!
# Flowtract.Identity — identities, generated goals, evidence

Digests are opaque strings computed outside the formal model (collision resistance is an
external obligation).

* `SpecIdentity` identifies the specification given as input to a requirement
  verification: the target, the digest of the specification text, the propositions to
  verify and the stated assumptions. The digest **identifies** the text that was given;
  Flowtract keeps no versions of a specification and no registry of them.
* `VersionIdentity` identifies one implementation version: revision, compiled artifact,
  dependency closure, configuration, semantics digest (the mechanically computed
  identifier of the content of the formal semantics the goal is stated in and of
  everything that semantics depends on: `Flowtract.SemanticsDigest`; there is no
  hand-maintained name of a semantics version).
* `Goal` is the **proof obligation** — kind, target table, implementation version,
  statement, assumptions. Goals are produced only by `genGoal` from the stated
  specification and the implementation identity. A prover (AI or human) supplies a proof artifact and declares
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

意味: 実装の1つの版を特定する情報。ソースの版、公式CLIがコンパイルした成果物、依存する全ノード、実行設定、意味論のダイジェストから成る。

例: 実装の版 v12。コンパイル済み成果物の要約値、`stg_orders` → `sales_daily` の依存閉包、実行設定の要約値、意味論のダイジェスト。 -/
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
  /-- The digest of the formal semantics the proof goals of this version are stated in:
  computed mechanically from the content of the declarations that give a goal its meaning
  and of everything they refer to (`Flowtract.SemanticsDigest.digest`). It is part of
  every generated goal (`Goal.impl`), so a proof or counterexample made for a goal under
  another semantics is never evidence for this one. Nobody writes or updates this value
  by hand; no list of versions is kept.

  意味: 証明目標の意味を定める形式意味論の内容と、それが依存する定義の全体を、機械的に計算して
  識別する値（意味論のダイジェスト）。手で付ける版名ではなく、意味論に関わる定義が変われば値が
  変わる。証明目標の一部なので、別の意味論のもとで作られた証明や反例は、この版についての証拠に
  ならない。例: 要約値 `sha256:9f…`。 -/
  semanticsDigest : Digest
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
  /-- 意味: 証明目標の意味を定める形式意味論のダイジェスト（機械的に計算した識別値。
  `VersionIdentity.semanticsDigest` と同じもの）。 -/
  semanticsDigest : Digest
  /-- The tools used, with their versions. The version of Flowtract itself is one of the
  entries (name `flowtract`): it is the identification meant for users. It is part of the
  provenance of evidence (`genBinding`) and of the report; it is not part of a proof goal
  and does not identify the semantics — that is `semanticsDigest`.

  意味: 検証に使ったツールの名前と版の一覧。Flowtract 本体のバージョンもこの一覧の 1 項目
  （名前 `flowtract`）で、利用者向けの識別情報である。証拠の来歴と報告には入るが、証明目標には
  入らない。意味論を識別するのは `semanticsDigest` である。
  例: （`flowtract`、`0.7`）、（`dataform`、`3.0.0`）、（`lean`、`4.20.0`）。 -/
  toolVersions : List (String × String)
  deriving DecidableEq, Repr

/-- 意味: 実装の識別情報から、検証対象の版そのものを特定する部分（ソースの版、成果物、依存閉包、実行設定、意味論のダイジェスト）を取り出したもの。ツールの版は含まない。

例: 実装の版 v12 の版識別情報。 -/
def ImplIdentity.version (i : ImplIdentity) : VersionIdentity :=
  ⟨i.implRevision, i.compiledArtifact, i.closure, i.configuration, i.semanticsDigest⟩

/-! ## Generated proof obligations -/

/-- 意味: 証明目標。何を証明しなければならないかを定める。種別、対象テーブル、実装の版、命題、使う前提から成る。製品が仕様と実装から生成し、証明する側は選べない。

例: 対象テーブル `sales_daily`、実装の版 v12 について、命題「売上合計が入力と一致する」を前提「重複キーが無い」のもとで証明する、という目標。 -/
structure Goal where
  /-- 意味: 証明目標の種別。事後条件か、成功の保証か。条件の種別そのものである。 -/
  kind : ObligationKind
  /-- 意味: この証明目標が対象にしている最終テーブルの名前。 -/
  target : String
  /-- 意味: この証明目標が対象にしている実装の版。例: 実装の版 v12。 -/
  impl : VersionIdentity
  /-- 意味: 証明すべき命題の内容を表す識別子。 -/
  statement : Digest
  /-- 意味: 証明が使ってよい前提の一覧。 -/
  assumptions : AssumptionSet
  deriving DecidableEq, Repr

/-- The only way a goal is formed: from the stated spec, the
stated proposition, the version under verification and the assumptions the proof
uses (which are then compared with the stated ones).

意味: 条件1件に対する証明目標を生成する。仕様、検証対象の実装の版、条件、証明が使う前提から決まる。

例: `sales_daily` の仕様、実装の版 v12、条件 `REQ-SALES-01`、前提「重複キーが無い」から作った証明目標。 -/
def genGoal (s : SpecIdentity) (v : VersionIdentity) (p : PropSpec) (used : AssumptionSet) :
    Goal :=
  ⟨p.kind, s.target, v, p.statement, used⟩

/-- 題名: 生成した二つの証明目標が等しいなら、種別・対象テーブル・実装の版・命題の内容・前提はすべて等しい

A generated goal determines kind, target, version, statement and assumptions;
any difference in one of them is a different goal. In particular a postcondition and a
success guarantee never have the same goal.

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
    p.kind = p'.kind ∧ s.target = s'.target ∧ v = v' ∧
      p.statement = p'.statement ∧ u = u' := by
  simp only [genGoal, Goal.mk.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-! ## Evidence -/

inductive SatArtifact where
  | witness (d : Digest)
  | contradiction (d : Digest)
  | none
  deriving DecidableEq, Repr

/-- What the author of a piece of evidence submits for one proposition: a proof, a
counterexample, or a statement about the author's own search (it timed out, it was
exhausted, the pipeline is outside what the author's tools support, the author's tool
failed). The last four are declarations of whoever produced the evidence. They never
express a failure of Flowtract's own checking: a checker that crashes, an I/O error or an
interruption of the verification ends the run without a report, as a processing failure
(`Flowtract.Cli.Outcome.failed`, `Flowtract.Cli.Outcome.interrupted`, exit code 5), and is
never recorded as evidence or as the result of a proposition.

意味: 証拠を作った側（外部 AI や人）が、命題一つについて提出するもの。証明、反例、または自分の
探索についての申告（時間切れ、探索の打ち切り、対応範囲外、ツールの失敗）のどれか。後の四つは
証拠を作った側の申告であり、その命題が証明されていないことを意味するだけである。Flowtract 自身の
検査の失敗（検査器の異常終了、入出力の失敗、中断）は、証拠としては表されない。それは報告を
伴わない処理エラー（終了コード 5）として終わり、命題の結果にはならない。

例: 外部 AI が証明の探索を打ち切り、「時間切れ」とだけ記録した証拠。 -/
inductive Artifact where
  /-- 意味: 証明が提出されたこと。証明の識別子と、その証明が使った前提の一覧を持つ。例: 前提「重複キーが無い」だけを使った証明。 -/
  | proof (proofDigest : Digest) (used : AssumptionSet)
  /-- 意味: 反例が提出されたこと。反例の識別子を持つ。 -/
  | counterexample (witness : Digest)
  /-- 意味: 証拠を作った側の探索が時間切れで終わったという申告。Flowtract の検証が資源の上限で
  中断されたこと（終了コード 5）とは別である。 -/
  | timeout
  /-- 意味: 証拠を作った側が探索を尽くしたが、証明も反例も見つからなかったという申告。 -/
  | exhausted
  /-- 意味: 証拠を作った側が、対応範囲の外にある処理を含むため証明も反例も作れなかったという
  申告。Flowtract の検査が実行環境や依存閉包を対応範囲外と判定すること（終了コード 4）とは別で、
  この申告だけなら命題が未証明であるにとどまる。 -/
  | unsupported
  /-- 意味: 証拠を作った側が、自分の探索のツールが失敗したという申告。Flowtract 自身の検査器の
  失敗ではない: それは証拠としては表されず、報告を伴わない処理エラー（終了コード 5）として終わる。 -/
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
  /-- 意味: 提出物。証明、反例、または証拠を作った側の申告（時間切れ、探索の打ち切り、未対応、ツールの失敗）のいずれか。 -/
  artifact : Artifact
  statedSat : SatArtifact
  usedSat : SatArtifact
  deriving DecidableEq, Repr

end Flowtract
