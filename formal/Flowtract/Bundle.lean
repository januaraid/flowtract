import Flowtract.Report

/-!
# Flowtract.Bundle — identification of artifacts and shared proof evidence
(REQ-14, REQ-15)

**No version-control system is required.** Requirements, implementation and compiled
artifact are identified by opaque content identifiers (`SpecIdentity.reqRevision`,
`VersionIdentity.revision`, `compiledArtifact`, the closure with the digests of the
compiled SQL, the configuration digest). A Git commit id can serve as a revision
identifier; a digest of the stored files can as well. Requirements and project may live
in one directory tree or in two (`Cli.Invocation.requirementsRoot`): no identity contains
a location.

**What belongs together** is fixed by identities that already exist; nothing new is
introduced:

| artifact | identified by | bound to |
|---|---|---|
| requirement | `reqRevision` and target; the specification and the examples are the ones stored under them (`Checkers.reqStore`, `exampleStore`) | — |
| implementation | `ImplIdentity`: revision, compiled artifact, closure, configuration, semantics and tool versions | — |
| compiled artifact | its digest; the closure lists the digest of every node's compiled SQL | implementation |
| proof | the declared `Goal` (target, version identity, statement, assumptions) and the `EvidenceBinding` (requirement revision, tool versions) | requirement and implementation |
| report | target, requirement revision, implementation identity, and per proof its goal provenance and artifact (`report_identifies`) | all of the above |

**Sharing.** Proof evidence can be kept in any shared collection — a directory, a CI
cache. `select` takes from such a store the evidence that belongs to the present run. It
takes an item only if key, declared goal and provenance are *identical* to what the
present run generates (`select_sound`); evidence for another closure, another requirement
revision or other tools is never taken (`other_closure_not_selected`,
`other_revision_not_selected`, `other_tools_not_selected`). Selecting is not accepting:
the gate re-runs the checkers on every item it is given, whoever produced it.

Reuse of a proof for a version it was not produced for — because the change does not
affect it — is **not** permitted here: its safety is not established (handed to H1).
-/

namespace Flowtract.Bundle

open Flowtract

/-- A shared collection of proof evidence, from any number of people and runs.

意味: 証明の証拠を集めた共有の保管場所。誰が、いつの実行で作った証拠でも入れてよい。

例: CI のキャッシュや共有ディレクトリに置かれた、これまでの実行の証明ファイルの集まり。 -/
abbrev Store := List ProofEvidence

/-- The assumptions an evidence item declares to use. -/
def usedBy (s : SpecIdentity) (p : PropSpec) (ev : ProofEvidence) : AssumptionSet :=
  match ev.artifact with
  | .proof _ used => used
  | _ => s.statedFor p

/-- The goal the present run generates for the item, if it is evidence for `p`.

意味: 証拠 `ev` が命題 `p` への証拠だとしたときに、今回の実行（要件 `s` と実装 `i`）がその証拠に
対して生成する証明目標。対象テーブル、実装の版、命題の文、証拠が使うと宣言した仮定から決まる。

例: 要件の版 r3 の REQ-01 の事後条件と、実装の版 v12 から作られる「v12 の sales_daily は
売上金額が負にならない」という証明目標。 -/
def expectedGoal (s : SpecIdentity) (i : ImplIdentity) (p : PropSpec) (ev : ProofEvidence) :
    Goal :=
  genGoal s i.version p (usedBy s p ev)

/-- The item is evidence of the present run for one of its propositions. -/
def belongs (s : SpecIdentity) (i : ImplIdentity) (ev : ProofEvidence) : Bool :=
  s.propositions.any fun p => reusable ev p.key (expectedGoal s i p ev) (genBinding s i)

/-- The evidence of a store that belongs to the present run.

意味: 保管場所の証拠のうち、今回の実行のものだけを選び出す関数。命題の識別、宣言された証明
目標、来歴（要件の版とツールの版）が、今回の実行が生成するものと完全に一致する証拠だけを選ぶ。
選ぶことは受理することではなく、選ばれた証拠もゲートで改めて検査される。

例: 共有キャッシュにある証拠のうち、要件の版 r3・実装の版 v12・現在のツールの版で作られたもの
だけが選ばれ、実装の版 v11 のときの証拠は選ばれない。 -/
def select (s : SpecIdentity) (i : ImplIdentity) (store : Store) : List ProofEvidence :=
  store.filter (belongs s i)

/-- **厳密に一致するものだけを選ぶ。** 保管場所から選ばれた証拠は、仕様のある命題に
ついてのもので、今回の実行がその命題に生成する証明目標をそのまま宣言しており、現在の
要件の版と現在のツールで作られている。

変数:
* `s` — 今回の実行の要件（対象テーブル、要件の版、必要な命題と仮定）。例: sales_daily の要件の版 r3
* `i` — 今回の実行の実装を特定する情報（実装の版、コンパイル済み成果物、ツールの版など）。例: 実装の版 v12
* `store` — 証拠の共有の保管場所。例: CI のキャッシュにある証明ファイルの集まり
* `ev` — 保管場所から選ばれた証拠。例: 要件 REQ-01 の事後条件に対する証明
* `p` — その証拠が対象とする、要件の命題。例: 要件 REQ-01 の事後条件「売上金額は負にならない」
-/
theorem select_sound (s : SpecIdentity) (i : ImplIdentity) (store : Store)
    (ev : ProofEvidence) (h : ev ∈ select s i store) :
    ev ∈ store ∧ ∃ p ∈ s.propositions, ev.key = p.key ∧ ev.goal = expectedGoal s i p ev ∧
      ev.binding = genBinding s i := by
  obtain ⟨hm, hb⟩ := List.mem_filter.1 h
  obtain ⟨p, hp, hr⟩ := List.any_eq_true.1 hb
  exact ⟨hm, p, hp, reusable_sound _ _ _ _ hr⟩

/-- 一致する証拠は、保管場所から漏れなく選ばれる。

変数:
* `s` — 今回の実行の要件（対象テーブル、要件の版、必要な命題と仮定）。例: sales_daily の要件の版 r3
* `i` — 今回の実行の実装を特定する情報（実装の版、コンパイル済み成果物、ツールの版など）。例: 実装の版 v12
* `store` — 証拠の共有の保管場所。例: CI のキャッシュにある証明ファイルの集まり
* `ev` — 保管場所にある証拠で、今回の実行のものと一致するもの。例: 要件 REQ-01 の事後条件に対する証明
* `p` — その証拠が対象とする、要件の命題。例: 要件 REQ-01 の事後条件「売上金額は負にならない」
-/
theorem select_complete (s : SpecIdentity) (i : ImplIdentity) (store : Store)
    (ev : ProofEvidence) (hm : ev ∈ store) (p : PropSpec) (hp : p ∈ s.propositions)
    (hk : ev.key = p.key) (hg : ev.goal = expectedGoal s i p ev)
    (hb : ev.binding = genBinding s i) : ev ∈ select s i store :=
  List.mem_filter.2 ⟨hm, List.any_eq_true.2 ⟨p, hp, by simp [reusable, hk, ← hg, hb]⟩⟩

/-- The selected evidence has the provenance the gate requires of the evidence of a
run. -/
theorem select_bindings (s : SpecIdentity) (i : ImplIdentity) (store : Store) :
    ∀ ev ∈ select s i store, ev.binding = genBinding s i := fun ev h =>
  let ⟨_, _, _, _, _, hb⟩ := select_sound s i store ev h
  hb

/-- Stores can be merged: selecting from two stores together is selecting from each. -/
theorem select_append (s : SpecIdentity) (i : ImplIdentity) (a b : Store) :
    select s i (a ++ b) = select s i a ++ select s i b := List.filter_append ..

/-- Evidence for another dependency closure — any change of a node's compiled SQL or of
the set of nodes — is never taken. -/
theorem other_closure_not_selected (s : SpecIdentity) (i : ImplIdentity) (store : Store)
    (ev : ProofEvidence) (h : ev.goal.impl.closure ≠ i.closure) : ev ∉ select s i store :=
  fun hm =>
    let ⟨_, _, _, _, hg, _⟩ := select_sound s i store ev hm
    h (by rw [hg]; rfl)

/-- Evidence for another compiled artifact, configuration or semantics version is never
taken. -/
theorem other_version_not_selected (s : SpecIdentity) (i : ImplIdentity) (store : Store)
    (ev : ProofEvidence) (h : ev.goal.impl ≠ i.version) : ev ∉ select s i store :=
  fun hm =>
    let ⟨_, _, _, _, hg, _⟩ := select_sound s i store ev hm
    h (by rw [hg]; rfl)

/-- Evidence produced against another requirement revision is never taken. -/
theorem other_revision_not_selected (s : SpecIdentity) (i : ImplIdentity) (store : Store)
    (ev : ProofEvidence) (h : ev.binding.reqRevision ≠ s.reqRevision) :
    ev ∉ select s i store :=
  fun hm => h (by rw [select_bindings s i store ev hm]; rfl)

/-- Evidence produced with other tool versions is never taken. -/
theorem other_tools_not_selected (s : SpecIdentity) (i : ImplIdentity) (store : Store)
    (ev : ProofEvidence) (h : ev.binding.toolVersions ≠ i.toolVersions) :
    ev ∉ select s i store :=
  fun hm => h (by rw [select_bindings s i store ev hm]; rfl)

/-- **The report identifies what it is about**: the target, the requirement revision and the whole implementation identity (revision, compiled artifact,
closure, configuration, semantics and tool versions) of the request it was made for.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `sel` — どちらのゲートで判定するかの指定。例: リリースゲート
* `rr` — 報告書のもとになった、リリース判定の依頼（検証の依頼に、リリース対象データのスナップショットとデータ検査の記録を添えたもの）。例: sales_daily の要件の版 r3、実装の版 v12 を 2026-12-01 時点のデータでリリースしてよいかの依頼
* `tests` — 省略を提案された既存テストの一覧。例: sales_daily の not_null テストと unique テスト
-/
theorem report_identifies (c : Checkers) (sel : GateSelection) (rr : ReleaseRequest)
    (tests : List TestSpec) :
    let x := mkReport c sel rr tests
    x.target = rr.proof.target ∧
    x.reqRevision = rr.proof.spec.reqRevision ∧ x.impl = rr.proof.impl ∧
    x.snapshot = rr.snapshot ∧ x.context = rr.context :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **A passing report is about one requirement revision and one implementation**: every
proof it relied on was produced against the reported requirement revision with the
reported tools.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決、データ検査などを行う部品）。例: 製品に組み込まれた検査器
* `rr` — 報告書のもとになった、リリース判定の依頼（検証の依頼に、リリース対象データのスナップショットとデータ検査の記録を添えたもの）。例: sales_daily の要件の版 r3、実装の版 v12 を 2026-12-01 時点のデータでリリースしてよいかの依頼
* `tests` — 省略を提案された既存テストの一覧。例: sales_daily の not_null テストと unique テスト
* `sel` — どちらのゲートで判定するかの指定。例: 証明ゲート
* `ev` — 依頼に添えて提出された証拠の任意の一件。例: 要件 REQ-01 の事後条件に対する証明
-/
theorem passing_report_bound (c : Checkers) (rr : ReleaseRequest) (tests : List TestSpec)
    (sel : GateSelection) (h : (mkReport c sel rr tests).proofGate = true) :
    ∀ ev ∈ rr.proof.evidence,
      ev.binding.reqRevision = (mkReport c sel rr tests).reqRevision ∧
      ev.binding.toolVersions = (mkReport c sel rr tests).impl.toolVersions := by
  intro ev hev
  rw [mkReport_proofGate] at h
  have := (gate_sound c rr.proof h).bindings.1 ev hev
  rw [this]
  exact ⟨rfl, rfl⟩

end Flowtract.Bundle
