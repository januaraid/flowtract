import Flowtract.ReviewModel
import Flowtract.Equivalence

/-!
# Flowtract.Report — the reports of a requirement verification and of an equivalence verification

`mkReport` computes the report of a requirement verification from the same inputs as the
verification — the trusted checkers and the request — and from nothing else. The report
is plain data (`Report`): one structure for the command line output and for the viewer.
It stores no conclusion of its own: whether the verification is established is read off
the conditions it lists (`Report.established`), and that value **is** the value of the
verification (`mkReport_established`). `mkEquivReport` does the same for an equivalence
verification (`EquivReport`, `mkEquivReport_established`); the two reports are separate
structures, and an equivalence report has no row about a requirement proposition.

What the report of a requirement verification keeps apart:

* **Result per proposition** — `obligations`: per proposition of the specification the
  result shown to the user (`Result`: proved, not proved, counterexample), the reasons
  when it is not proved (`NotProvedReason`), the stated assumptions it is proved under,
  and every attempt with its verdict (`Verdict`). A row is "proved" or "counterexample"
  only if the verification of the proposition takes place inside the formalized
  semantics (`propositionGate`): the implementation version is a checked closure with a
  supported configuration, the closure translates, and the statement is defined and
  typed for the target. Otherwise the row is "not proved" with that one reason,
  whatever the evidence is (`rowOutcome_gated`). `rowResult_proved_iff`,
  `rowResult_proved_sound`, `rowResult_refuted_sound`, `rowResult_refuted_real`,
  `failure_row_notProved`.
* **Evidence that matches no proposition** — `unmatched`: every presented evidence item
  is reported, in the row of its proposition or here (`evidence_reported`).
* **Conditions** — `conditions`: every condition of the verification with its value
  (`verify_eq_conditions`), in the fixed order that decides the exit class
  (`Report.exitClass`).
* **Support** — `closure`, `nodes`: whether the pipeline is inside the formalized
  fragment, and for each node why not (unresolved, order dependent, the calls without a
  usable entry, by resolved signature); `functions`, `signatures`: the support table of
  the registry per function and per signature, in which the maturity of the formal
  specification and of the product implementation are separate fields.
* **Aspects** — the conditions grouped by what they are about (`Aspect`): consistency of
  specification and implementation, provenance of the evidence, formal proof. Each is
  read on its own (`Report.aspect`); the verification is established exactly when all
  three hold (`mkReport_established_aspects`).
* **Counterexamples** — `refutations`: counterexamples of the **formal model** (never
  shown as realizable in the real environment; the report has no field about
  minimality).
* **Stated assumptions** — `assumptions`: every assumption the specification states. A
  proved proposition holds under its stated assumptions; whether they hold on real data
  is not established by Flowtract, which has no access to data. They are the assumptions
  to be confirmed outside. Listing them changes no result: no condition reads the list.
* **Conditions that are not formalized** — `unformalized`: the conditions the
  specification states in words without a formal proposition. Nothing is claimed for
  them. The list belongs to the specification the request must agree with (condition
  `specification`: the request states what the trusted reader reads from the
  specification text); apart from that agreement it changes no result
  (`report_ignores_unformalized`).
* **Not guaranteed** — `notGuaranteed`: postconditions without a covering success
  obligation.

**The exit class.** A report that is not established says which kind of failure it is,
by the first condition that fails in a fixed order (`Report.exitClass`): conditions about
the usability of the input (specification, target, provenance of the evidence, the
compiled artifacts) come first, then the conditions about the supported range, then the
agreement of the statements with the target, and last the conditions about the proofs
themselves. "Not established for lack of proof" is therefore reported only when the input
is usable and the pipeline is inside the supported range (`exit_notEstablished_iff`).

**What an established verification means.** The technical conditions Flowtract can
decide hold: the stated propositions are proved for the identified implementation and
the evidence belongs to the run. It does **not** mean that the requirement is the right
one, that its formalization is faithful, that anyone reviewed or approved it, that the
stated assumptions hold on the data, or that an organization accepts the result. Those
are decided outside Flowtract, and the report contains no field about them.
Explanations by a person or an AI are not part of the report either.
-/

namespace Flowtract

open Flowtract.Sql Flowtract.Pipeline

/-! ## Exit classes

What a run of the command line ended with, as far as a calling program needs to tell it
apart. Defined here because the class of a decided verification is a function of its
report. The mapping of every outcome to a class is `Flowtract.Cli.Outcome.exitClass`. -/

/-- 意味: コマンドの実行がどう終わったかの大分類。呼び出し元のプログラム（CI など）が見分ける
必要のある六つで、それぞれに別の終了コードが付く。

例: 仕様の命題のうち一つが未証明だった検証は「成立しない」、コンパイル成果物が読めなかった
検証は「入力が使えない」。 -/
inductive ExitClass where
  /-- 意味: 成功。検証であれば、すべての命題が証明済みで、入力と証拠の整合も確かめられた。 -/
  | success
  /-- 意味: 判定は出たが成立しない。入力は使え、処理は対応範囲内にあり、未証明または反例ありの
  命題がある（または検証する命題が一つも無い）。 -/
  | notEstablished
  /-- 意味: コマンドの呼び出し方が誤っている。 -/
  | usage
  /-- 意味: 入力が使えない。成果物が欠けている、読めない、互いに整合しない、または証拠が
  この実行のものでない。 -/
  | unusableInput
  /-- 意味: 対応範囲の外にある処理が含まれる（依存閉包、関数、実行設定、実行環境）。 -/
  | unsupported
  /-- 意味: 検証の処理そのものが失敗した、または資源の上限で中断された。 -/
  | failure
  deriving DecidableEq, Repr

/-- 意味: 終了の大分類それぞれに付くプロセスの終了コード。成功は 0、成立しないは 1、呼び出し方の
誤りは 2、入力が使えないは 3、対応範囲外は 4、処理の失敗と中断は 5。

例: 「対応範囲外」の終了コードは 4。 -/
def ExitClass.code : ExitClass → Nat
  | .success => 0
  | .notEstablished => 1
  | .usage => 2
  | .unusableInput => 3
  | .unsupported => 4
  | .failure => 5

/-- **終了コードが違えば終了の大分類も違い、大分類が違えば終了コードも違う。** 六つの分類は
終了コードで互いに見分けられる。

変数:
* `a` — 一方の終了の大分類。例: 「入力が使えない」
* `b` — もう一方の終了の大分類。例: 「対応範囲外」 -/
theorem ExitClass.code_inj (a b : ExitClass) : a.code = b.code ↔ a = b := by
  cases a <;> cases b <;> decide

/-- The first condition that fails, in the order of the list.

意味: 条件と成否の一覧のうち、並び順で最初に成り立っていない条件。すべて成り立っていれば
「なし」。

例: 「来歴」が不成立で、それより前の条件がすべて成立なら「来歴」。 -/
def firstFailed {α : Type} (cs : List (α × Bool)) : Option α :=
  (cs.find? fun k => !k.2).map (·.1)

theorem firstFailed_none_iff {α : Type} (cs : List (α × Bool)) :
    firstFailed cs = none ↔ cs.all (·.2) = true := by
  simp [firstFailed, List.find?_eq_none, List.all_eq_true]

/-- 意味: 条件と成否の一覧から決まる終了の大分類。成り立たない条件が無ければ「成功」。あれば、
並び順で最初に成り立たない条件に付く分類。

例: 「来歴」が不成立で、それより前の条件がすべて成立なら、「来歴」に付く分類「入力が使えない」。 -/
def exitClassOf {α : Type} (cls : α → ExitClass) (cs : List (α × Bool)) : ExitClass :=
  match firstFailed cs with
  | none => .success
  | some k => cls k

/-- When the conditions are listed with those whose failure is "not established" last, the
class is "not established" exactly when every earlier condition holds and one of the last
ones fails.

変数:
* `cls` — 条件が成り立たないときの終了の大分類を与える対応。例: 条件「来歴」に「入力が使えない」を与える対応
* `pre` — 先に並ぶ条件と成否の一覧（どれも、不成立のときの大分類が「成立しない」でないもの）。例: 入力が使えるかの条件と対応範囲の条件
* `post` — 後に並ぶ条件と成否の一覧（どれも、不成立のときの大分類が「成立しない」のもの）。例: 証明についての条件
* `k` — 一覧の中の条件と成否の組の一つ。例: 条件「来歴」と「成立」 -/
theorem exitClass_notEstablished_split {α : Type} (cls : α → ExitClass)
    (pre post : List (α × Bool)) (hpre : ∀ k ∈ pre, cls k.1 ≠ .notEstablished)
    (hpost : ∀ k ∈ post, cls k.1 = .notEstablished) :
    exitClassOf cls (pre ++ post) = .notEstablished ↔
      pre.all (·.2) = true ∧ post.all (·.2) = false := by
  unfold exitClassOf firstFailed
  rw [List.find?_append]
  cases hp : pre.find? (fun k => !k.2) with
  | some k =>
    have hmem := List.mem_of_find?_eq_some hp
    have hk : (!k.2) = true := List.find?_some (p := fun k : α × Bool => !k.2) hp
    simp only [Option.some_or, Option.map_some]
    constructor
    · intro h
      exact absurd h (hpre k hmem)
    · rintro ⟨hall, _⟩
      have := List.all_eq_true.1 hall k hmem
      rw [this] at hk
      cases hk
  | none =>
    have hall : pre.all (·.2) = true := by
      rw [List.all_eq_true]
      intro k hk
      have := List.find?_eq_none.1 hp k hk
      simpa using this
    simp only [Option.none_or, hall, true_and]
    cases hq : post.find? (fun k => !k.2) with
    | some k =>
      have hmem := List.mem_of_find?_eq_some hq
      have hk : (!k.2) = true := List.find?_some (p := fun k : α × Bool => !k.2) hq
      simp only [Option.map_some]
      constructor
      · intro _
        cases hpa : post.all (·.2) with
        | false => rfl
        | true =>
          have := List.all_eq_true.1 hpa k hmem
          rw [this] at hk
          cases hk
      · intro _
        exact hpost k hmem
    | none =>
      have hpa : post.all (·.2) = true := by
        rw [List.all_eq_true]
        intro k hk
        have := List.find?_eq_none.1 hq k hk
        simpa using this
      simp [hpa]

/-! ## Conditions of the verification -/

/-- 意味: 要件検証の条件の名前。`VerifyValid` の項目に対応する（実装の版の項目だけは、入力が
使えるかどうかと、対応範囲内かどうかの二つに分けて並べる）。並べる順は、終了の大分類を決める
順である（`Report.exitClass`）。

例: 条件「来歴」（bindings）は、証拠がどれもこの依頼のものであること。 -/
inductive VerifyCondition where
  /-- 意味: 仕様が整っている。 -/
  | wellFormed
  /-- 意味: 仕様の対象テーブルが依頼の対象テーブルと一致する。 -/
  | target
  /-- 意味: 依頼の仕様が、入力として与えられた仕様の本文から読取り器が読んだ内容そのものである
  （命題の省略や追加、前提の変更が無い）。 -/
  | specification
  /-- 意味: 証拠の来歴がどれもこの依頼のものである。 -/
  | bindings
  /-- 意味: 実装の版のコンパイル成果物と実行設定が読め、依存閉包が検査済みで、記録された
  識別子と一致する。 -/
  | implementation
  /-- 意味: 実行設定が対応範囲内である（意味論の版、不可分な書込み、SQL の方言、実行エンジン、
  ノードの種類）。 -/
  | environment
  /-- 意味: 依存閉包の全体が翻訳できる。 -/
  | support
  /-- 意味: 命題の文が対象テーブルの列の型に合い、前提がすべて定義されている。 -/
  | types
  /-- 意味: 仕様に命題が 1 つ以上ある。 -/
  | nonempty
  /-- 意味: 仕様のどの命題も証明済みで、矛盾する証拠が無い。 -/
  | obligations
  deriving DecidableEq, Repr

/-- Every condition of the requirement verification, with its value, in the order that
decides the exit class.

意味: 要件検証の条件すべてと、それぞれが成り立つかどうかの一覧。入力が使えるかの条件、対応
範囲の条件、文と対象テーブルの整合の条件、証明についての条件の順に並ぶ。

例: 10 個の条件のうち「来歴」だけが不成立、という一覧。 -/
def verifyConditions (c : Checkers) (r : Request) : List (VerifyCondition × Bool) :=
  [(.wellFormed, decide r.spec.WellFormed), (.target, r.spec.target == r.target),
   (.specification, c.spec r.spec.specDigest r.target == some r.spec),
   (.bindings, bindingsOk r),
   (.implementation, identityOk c r.spec.target r.impl.version r.closureOrder),
   (.environment, environmentOk c r.impl.version r.closureOrder),
   (.support, closureStatus c r.impl.version == .supported), (.types, typesOk c r),
   (.nonempty, !r.spec.propositions.isEmpty),
   (.obligations, obligationsOk c r)]

/-- The verification is established exactly when every listed condition holds.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem verify_eq_conditions (c : Checkers) (r : Request) :
    verify c r = (verifyConditions c r).all (·.2) := by
  simp only [verify, verifyConditions, versionOk_split, List.all_cons, List.all_nil,
    Bool.and_true]
  cases decide r.spec.WellFormed <;> cases (r.spec.target == r.target) <;>
    cases (c.spec r.spec.specDigest r.target == some r.spec) <;>
    cases (!r.spec.propositions.isEmpty) <;> cases bindingsOk r <;>
    cases identityOk c r.spec.target r.impl.version r.closureOrder <;>
    cases environmentOk c r.impl.version r.closureOrder <;>
    cases (closureStatus c r.impl.version == .supported) <;> cases typesOk c r <;>
    cases obligationsOk c r <;> rfl

/-- 意味: 条件が成り立たないときの終了の大分類。仕様・対象・入力の仕様との一致・来歴・実装の版・型の条件は「入力が
使えない」、実行環境と依存閉包の対応の条件は「対応範囲外」、命題の有無と証明の条件は
「成立しない」。

例: 条件「来歴」が成り立たないときの大分類は「入力が使えない」。 -/
def VerifyCondition.exitClass : VerifyCondition → ExitClass
  | .wellFormed | .target | .specification | .bindings | .implementation | .types =>
    .unusableInput
  | .environment | .support => .unsupported
  | .nonempty | .obligations => .notEstablished

/-! ### Aspects of the verification

The conditions are about three different things. The report shows each on its own; none
is folded into another. -/

inductive Aspect where
  /-- Specification and implementation fit together: well-formed specification for this
  target with at least one proposition, checked closure with a supported configuration
  inside the formalized fragment, statements typed against the target.

  意味: 検証の条件を三つの観点に分けたうちの「整合」。仕様と実装がかみ合っていること
  （仕様の形が整っている、対象テーブルが一致する、パイプラインが対応範囲内にある、など）を表す。 -/
  | consistency
  /-- The evidence was produced by the present tool versions against the present
  specification text.

  意味: 検証の条件を三つの観点に分けたうちの「来歴」。証拠が、今回のツールの版と今回の
  仕様の本文に対して作られたものであることを表す。 -/
  | provenance
  /-- Every proposition has an accepted proof without conflict.

  意味: 検証の条件を三つの観点に分けたうちの「形式証明」。仕様の命題すべてに、矛盾のない
  受理済みの証明があることを表す。 -/
  | proof
  deriving DecidableEq, Repr

/-- 意味: 検証の条件それぞれが、三つの観点（整合・来歴・形式証明）のどれに属するかの対応。

例: 条件「来歴」は観点「来歴」に、条件「型」は観点「整合」に属する。 -/
def VerifyCondition.aspect : VerifyCondition → Aspect
  | .bindings => .provenance
  | .obligations => .proof
  | .wellFormed | .target | .specification | .nonempty | .implementation | .environment
  | .support | .types => .consistency

/-! ## Propositions of the specification: result per proposition -/

/-- One piece of evidence for a proposition, as reported.

意味: 検証報告書の中で、一つの命題（または保存の命題）に対して提出された証拠一件を表す行。
その証拠への判定、検査器が観測した内容、来歴、証拠そのものを持つ。

例: 要件 REQ-SALES-01 の事後条件に対して提出された証明一件が、判定「証明済み」、来歴は今回の実行の
もの、と報告される行。 -/
structure AttemptRow where
  /-- The verdict of the evidence only inside the formalized semantics; otherwise
  UNSUPPORTED or ERROR whatever the evidence is (`requirementVerdict`).

  意味: この証拠一件への判定（証明済み、条件付き、反証、不明、対象外、仮定不正、エラーの
  いずれか）。 -/
  verdict : Verdict
  /-- Recorded apart from the verdict: the kernel accepted the proof and the audit passed. -/
  kernelChecked : Bool
  /-- What the checkers observed (statement match, satisfiability of the stated and of
  the used assumptions, ...). -/
  observation : Observation
  /-- Provenance: tool versions and specification digest the evidence was produced with.

  意味: この証拠の来歴。どのツールの版と、どの仕様の本文に対して作られた証拠かの記録。 -/
  binding : EvidenceBinding
  /-- The provenance is that of the present run (tool versions and specification digest).
  It does not enter the verdict.

  意味: この証拠の来歴が、今回の実行のもの（今回のツールの版と仕様の本文の識別子）と一致するかどうか。
  判定には影響しない。 -/
  provenanceCurrent : Bool
  /-- 意味: 提出された証拠そのもの（証明や反例などの成果物）。 -/
  artifact : Artifact
  deriving DecidableEq, Repr

def attemptRow (c : Checkers) (r : Request) (p : PropSpec) (e : ProofEvidence) : AttemptRow :=
  let o := observeWith c (r.spec.statedFor p) (genGoal r.spec r.impl.version p) e.goal
    e.artifact e.statedSat e.usedSat
  ⟨requirementVerdict c r p e, kernelChecked o, o, e.binding,
    e.binding == genBinding r.spec r.impl, e.artifact⟩

/-- The evidence presented for a proposition. -/
def attemptsOf (r : Request) (p : PropSpec) : List ProofEvidence :=
  r.evidence.filter fun e => e.key == p.key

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

/-- The acceptance condition of the verification for one proposition, in terms of the
verdicts present: a proof, no validated counterexample, no contradiction of assumptions.

変数:
* `c` — 信頼する検査器一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 要件の命題。例: 要件 REQ-SALES-01 の事後条件「売上金額は負にならない」 -/
theorem provedNoConflict_hasVerdict (c : Checkers) (r : Request) (p : PropSpec) :
    ProvedNoConflict r.evidence (fun e => e.key == p.key)
        (evidenceVerdict c r.spec r.impl.version p) ↔
      HasVerdict c r p .proved ∧ ¬ HasVerdict c r p .refuted ∧
        ¬ HasVerdict c r p .invalidAssumptions := by
  simp only [ProvedNoConflict, HasVerdict, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun ⟨e, he, hk, hv⟩ => (h2 e he hk).1 hv, fun ⟨e, he, hk, hv⟩ => (h2 e he hk).2 hv⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun e he hk => ⟨fun hv => h2 ⟨e, he, hk, hv⟩, fun hv => h3 ⟨e, he, hk, hv⟩⟩⟩

/-- 意味: 仕様の命題一つについて、利用者に示す結果と、未証明のときの理由を決める関数。

* その命題の検査が形式化された意味論の中で行えないなら（`propositionGate`）、どんな証拠が
  あっても「未証明」。理由は、実行環境か依存閉包が対応範囲外なら「対応範囲外」、実装の版の入力が
  使えないか命題の文が対象テーブルに合わないなら「入力が使えない」。
* 検査を通った証明があり、確認済みの反例も仮定の矛盾も無ければ「証明済み」。
* 検査を通った証明があるのに、確認済みの反例または仮定の矛盾もあれば「未証明」（理由: 証拠の
  食い違い）。
* 検査を通った証明が無く、確認済みの反例があれば「反例あり」。
* 証拠が一件も無ければ「未証明」（理由: 証拠なし）。
* それ以外は「未証明」で、理由は出された証拠それぞれの判定から決まる理由を並べたもの。

例: 要件の事後条件に証明が一件だけ提出され、それが受理されたなら、結果は「証明済み」で
理由は無い。時間切れの証拠が一件だけなら、結果は「未証明」で理由は「不明」。増分更新のノードを
含むパイプラインなら、証明が提出されていても「未証明」で理由は「対応範囲外」。 -/
def rowOutcome (c : Checkers) (r : Request) (p : PropSpec) : Result × List NotProvedReason :=
  match propositionGate c r p with
  | some x => (.notProved, [x])
  | none =>
    if HasVerdict c r p .proved then
      if HasVerdict c r p .refuted ∨ HasVerdict c r p .invalidAssumptions
      then (.notProved, [.conflictingEvidence]) else (.proved, [])
    else if HasVerdict c r p .refuted then (.refuted, [])
    else if (attemptsOf r p).isEmpty then (.notProved, [.noEvidence])
    else (.notProved, (attemptsOf r p).filterMap fun e =>
      (evidenceVerdict c r.spec r.impl.version p e).reason)

/-- 意味: 仕様の命題一つについて利用者に示す結果（証明済み、未証明、反例あり）。

例: 受理された証明が一件あり、反例も仮定の矛盾も無い命題の結果は「証明済み」。 -/
def rowResult (c : Checkers) (r : Request) (p : PropSpec) : Result := (rowOutcome c r p).1

/-- 意味: 仕様の命題一つについて、結果が「未証明」である理由の一覧。結果が証明済みまたは
反例ありなら空（`rowReasons_nil_iff`）。

例: 時間切れの証拠と、目標の食い違う証拠が一件ずつ出された命題の理由は「不明」と「エラー」。 -/
def rowReasons (c : Checkers) (r : Request) (p : PropSpec) : List NotProvedReason :=
  (rowOutcome c r p).2

/-- 変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 結果を出す対象の、要件の命題。例: 要件の事後条件「売上金額は負にならない」 -/
theorem rowResult_proved_gate (c : Checkers) (r : Request) (p : PropSpec) :
    rowResult c r p = .proved ↔
      propositionGate c r p = none ∧ HasVerdict c r p .proved ∧ ¬ HasVerdict c r p .refuted ∧
        ¬ HasVerdict c r p .invalidAssumptions := by
  unfold rowResult rowOutcome
  cases hg : propositionGate c r p with
  | some x => simp
  | none =>
    by_cases hp : HasVerdict c r p .proved <;>
      by_cases hr : HasVerdict c r p .refuted <;>
      by_cases hi : HasVerdict c r p .invalidAssumptions <;>
      by_cases he : (attemptsOf r p).isEmpty = true <;> simp [hp, hr, hi, he]

/-- 変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 結果を出す対象の、要件の命題。例: 要件の事後条件「売上金額は負にならない」 -/
theorem rowResult_refuted_gate (c : Checkers) (r : Request) (p : PropSpec) :
    rowResult c r p = .refuted ↔
      propositionGate c r p = none ∧ HasVerdict c r p .refuted ∧ ¬ HasVerdict c r p .proved := by
  unfold rowResult rowOutcome
  cases hg : propositionGate c r p with
  | some x => simp
  | none =>
    by_cases hp : HasVerdict c r p .proved <;>
      by_cases hr : HasVerdict c r p .refuted <;>
      by_cases hi : HasVerdict c r p .invalidAssumptions <;>
      by_cases he : (attemptsOf r p).isEmpty = true <;> simp [hp, hr, hi, he]

/-- **「証明済み」と報告されるのは、その命題の検査が形式化された意味論の中で行われ、検査を
通った証明があり、食い違う証拠が無いとき、かつそのときに限る。** 形式化された意味論の中で
行われるとは、実装の版が検査済みで実行設定が対応範囲内にあり、依存閉包の全体が翻訳でき、命題の
文が対象テーブルとその列の型に合うことである。これは検証がその命題に課す条件そのものである。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 結果を出す対象の、要件の命題。例: 要件の事後条件「売上金額は負にならない」 -/
theorem rowResult_proved_iff (c : Checkers) (r : Request) (p : PropSpec) :
    rowResult c r p = .proved ↔
      VersionValid c r.spec.target r.impl.version r.closureOrder ∧
      closureStatus c r.impl.version = .supported ∧ ReqTypeValid c r p ∧
      ProvedNoConflict r.evidence (fun e => e.key == p.key)
        (evidenceVerdict c r.spec r.impl.version p) := by
  rw [rowResult_proved_gate, propositionGate_none_iff, provedNoConflict_hasVerdict, and_assoc,
    and_assoc]

/-- **「反例あり」と報告されるのは、その命題の検査が形式化された意味論の中で行われ、確認済みの
反例があり、検査を通った証明が無いとき、かつそのときに限る。** 実装の版が検査済みでない、
対応範囲外である、命題の文が定義されていない、といった場合に「反例あり」とは報告されない。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 結果を出す対象の、要件の命題。例: 要件の事後条件「売上金額は負にならない」 -/
theorem rowResult_refuted_iff (c : Checkers) (r : Request) (p : PropSpec) :
    rowResult c r p = .refuted ↔
      VersionValid c r.spec.target r.impl.version r.closureOrder ∧
      closureStatus c r.impl.version = .supported ∧ ReqTypeValid c r p ∧
      HasVerdict c r p .refuted ∧ ¬ HasVerdict c r p .proved := by
  rw [rowResult_refuted_gate, propositionGate_none_iff, and_assoc, and_assoc]

/-- **「証明済み」と報告された命題は、検査した実装について証明されている。** 検査器が健全な
とき: 実装の版は検査済みで実行設定が対応範囲内にあり、依存閉包は形式的な意味を持ち、命題の文は
対象テーブルに合い、その命題について生成された証明目標は、明示された前提のもとで成り立ち、
その前提は同時に成り立ちうる。

変数:
* `E` — 信頼される翻訳（コンパイル済み SQL と要件ライブラリが表す意味）。例: 要件の文の識別子を「売上金額は負にならない」という条件に対応づける翻訳
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 結果が「証明済み」と報告された、要件の命題。例: 要件の事後条件「売上金額は負にならない」 -/
theorem rowResult_proved_sound (E : Elab) (c : Checkers) (hc : CheckersSound E c)
    (r : Request) (p : PropSpec) (h : rowResult c r p = .proved) :
    VersionValid c r.spec.target r.impl.version r.closureOrder ∧
    closureStatus c r.impl.version = .supported ∧ ReqTypeValid c r p ∧
    (genGoal r.spec r.impl.version p (r.spec.statedFor p)).denote E ∧
    satDenote E (r.spec.statedFor p) := by
  obtain ⟨hver, hs, hty, ⟨e, _, _, hv⟩, _⟩ := (rowResult_proved_iff c r p).1 h
  exact ⟨hver, hs, hty, proved_semantics E c hc hv⟩

/-- **「反例あり」と報告された命題は、形式モデルの上で成り立たない。** 検査器が健全なとき:
実装の版は検査済みで実行設定が対応範囲内にあり、依存閉包は形式的な意味を持ち、命題の文は対象
テーブルに合い、その命題について生成された証明目標は、明示された前提のもとで偽である。
実データでの違反については何も言わない。

変数:
* `E` — 信頼される翻訳（コンパイル済み SQL と要件ライブラリが表す意味）。例: 要件の文の識別子を「売上金額は負にならない」という条件に対応づける翻訳
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 結果が「反例あり」と報告された、要件の命題。例: 要件の事後条件「売上金額は負にならない」 -/
theorem rowResult_refuted_sound (E : Elab) (c : Checkers) (hc : CheckersSound E c)
    (r : Request) (p : PropSpec) (h : rowResult c r p = .refuted) :
    VersionValid c r.spec.target r.impl.version r.closureOrder ∧
    closureStatus c r.impl.version = .supported ∧ ReqTypeValid c r p ∧
    ¬ (genGoal r.spec r.impl.version p (r.spec.statedFor p)).denote E := by
  obtain ⟨hver, hs, hty, ⟨e, _, _, hv⟩, _⟩ := (rowResult_refuted_iff c r p).1 h
  obtain ⟨w, _, hw⟩ := observeWith_refuted hv
  exact ⟨hver, hs, hty, hc.counterexample _ _ hw⟩

/-- **「反例あり」は、文の定義が無いことからは生じない。** 検査器が健全なとき: 「反例あり」と
報告された命題の文は要件ライブラリに定義されており、検査した実装の版は意味論を持ち、その
意味論について要件そのもの（事後条件なら部分正当性、成功の保証なら必ず成功すること）が、明示
された前提のもとで成り立たない。

変数:
* `E` — 信頼される翻訳（コンパイル済み SQL と要件ライブラリが表す意味）。例: 要件の文の識別子を「売上金額は負にならない」という条件に対応づける翻訳
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 結果が「反例あり」と報告された、要件の命題。例: 要件の事後条件「売上金額は負にならない」
* `rd` — 命題の文の定義（対象テーブル、列、満たすべき条件）。例: sales_daily の「売上金額は負にならない」の定義
* `sem` — 実装の版の、対象テーブルについての意味論。例: 依存閉包の SQL が定める入力と結果の関係 -/
theorem rowResult_refuted_real (E : Elab) (c : Checkers) (hc : CheckersSound E c)
    (r : Request) (p : PropSpec) (h : rowResult c r p = .refuted) :
    ∃ rd sem, E.lib.req p.statement = some rd ∧ rd.target = r.spec.target ∧
      versionSem E r.impl.version r.spec.target = some sem ∧
      match p.kind with
      | .post => ¬ PartialCorrect sem ⟨asDenote E (r.spec.statedFor p), rd.post, false⟩
      | .success => ¬ TotalSuccess sem ⟨asDenote E (r.spec.statedFor p), rd.post, true⟩ := by
  obtain ⟨hgate, ⟨e, _, _, hv⟩, _⟩ := (rowResult_refuted_gate c r p).1 h
  exact refuted_semantics E c hc hgate hv

/-- **技術的な失敗、対応範囲外、時間切れ、探索の打ち切りだけからは、証明済みにも反例ありにも
ならない。** 命題に出された証拠がどれもそのいずれかなら（証拠が一件も無い場合を含む）、結果は
「未証明」である。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 結果を出す対象の、要件の命題。例: 要件 REQ-SALES-01 の事後条件「売上金額は負にならない」
* `e` — その命題に出された証拠の任意の一件。例: 証明の探索が時間切れで終わったという証拠 -/
theorem failure_row_notProved (c : Checkers) (r : Request) (p : PropSpec)
    (h : ∀ e ∈ r.evidence, e.key = p.key →
      e.artifact = .toolFailure ∨ e.artifact = .unsupported ∨ e.artifact = .timeout ∨
        e.artifact = .exhausted) :
    rowResult c r p = .notProved := by
  have hnp : ¬ HasVerdict c r p .proved := by
    rintro ⟨e, he, hk, hv⟩
    obtain ⟨prf, used, ha, _⟩ := observeWith_proved hv
    rcases h e he hk with h' | h' | h' | h' <;> rw [ha] at h' <;> cases h'
  have hnr : ¬ HasVerdict c r p .refuted := by
    rintro ⟨e, he, hk, hv⟩
    obtain ⟨w, ha, _⟩ := observeWith_refuted hv
    rcases h e he hk with h' | h' | h' | h' <;> rw [ha] at h' <;> cases h'
  unfold rowResult rowOutcome
  cases hg : propositionGate c r p with
  | some x => rfl
  | none => by_cases he : (attemptsOf r p).isEmpty = true <;> simp [hnp, hnr, he]

/-- **検査が形式化された意味論の中で行えない命題は「未証明」で、理由はその行えない理由
ただ一つである。** どんな証拠が出されていても、証明済みにも反例ありにもならない。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 結果を出す対象の、要件の命題。例: 要件の事後条件「売上金額は負にならない」
* `x` — 検査が行えない理由。例: 「対応範囲外」 -/
theorem rowOutcome_gated (c : Checkers) (r : Request) (p : PropSpec) (x : NotProvedReason)
    (h : propositionGate c r p = some x) :
    rowResult c r p = .notProved ∧ rowReasons c r p = [x] := by
  simp [rowResult, rowReasons, rowOutcome, h]

/-- **実行環境か依存閉包が対応範囲外なら、どの命題も「未証明」で、理由は「対応範囲外」である。**
実装の版の入力は使えるが、書込みが不可分でない、増分更新のノードがある、方言やエンジンが
違う、依存閉包が翻訳できない、のいずれかの場合である。どんな証拠が出されていても、証明済みにも
反例ありにもならない。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 結果を出す対象の、要件の命題。例: 要件の事後条件「売上金額は負にならない」 -/
theorem rowOutcome_unsupported (c : Checkers) (r : Request) (p : PropSpec)
    (hid : identityOk c r.spec.target r.impl.version r.closureOrder = true)
    (h : environmentOk c r.impl.version r.closureOrder = false ∨
      closureStatus c r.impl.version ≠ .supported) :
    rowResult c r p = .notProved ∧ rowReasons c r p = [.unsupported] := by
  refine rowOutcome_gated c r p _ ?_
  unfold propositionGate
  rcases h with h | h
  · simp [hid, h]
  · cases environmentOk c r.impl.version r.closureOrder <;> simp [hid, h]

/-- **実装の版の入力が使えないなら、どの命題も「未証明」で、理由は「入力が使えない」である。**
依存グラフや実行設定が読めない、依存閉包の記録がコンパイル済み成果物の依存グラフと一致しない、
といった場合である。そのような実装について出された証明は、証明済みとして数えない。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 結果を出す対象の、要件の命題。例: 要件の事後条件「売上金額は負にならない」 -/
theorem rowOutcome_unusable (c : Checkers) (r : Request) (p : PropSpec)
    (hid : identityOk c r.spec.target r.impl.version r.closureOrder = false) :
    rowResult c r p = .notProved ∧ rowReasons c r p = [.unusableInput] :=
  rowOutcome_gated c r p _ (by simp [propositionGate, hid])

/-- **未証明の結果には必ず理由があり、理由があるのは未証明の結果だけである。**

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 結果を出す対象の、要件の命題。例: 要件 REQ-SALES-01 の事後条件「売上金額は負にならない」 -/
theorem rowReasons_nil_iff (c : Checkers) (r : Request) (p : PropSpec) :
    rowReasons c r p = [] ↔ rowResult c r p ≠ .notProved := by
  unfold rowReasons rowResult rowOutcome
  cases hg : propositionGate c r p with
  | some x => simp
  | none =>
  by_cases hp : HasVerdict c r p .proved <;>
    by_cases hr : HasVerdict c r p .refuted <;>
    by_cases hi : HasVerdict c r p .invalidAssumptions <;>
    by_cases he : (attemptsOf r p).isEmpty = true <;> simp [hp, hr, hi, he]
  -- evidence was presented, none of it a proof or a counterexample: each has a reason
  all_goals
    cases hat : attemptsOf r p with
    | nil => simp [hat] at he
    | cons e es =>
      have hmem : e ∈ attemptsOf r p := by rw [hat]; exact List.mem_cons_self
      obtain ⟨hev, hk⟩ := List.mem_filter.1 hmem
      have hk' : e.key = p.key := by simpa using hk
      refine ⟨e, List.mem_cons_self, ?_⟩
      cases hv : evidenceVerdict c r.spec r.impl.version p e <;> simp [Verdict.reason]
      · exact hp ⟨e, hev, hk', hv⟩
      · exact hr ⟨e, hev, hk', hv⟩

/-- **「証拠なし」が理由に挙がるのは、その命題の検査が形式化された意味論の中で行え、その命題への
証拠が一件も出されていないとき、かつそのときに限る。** 証明を試みて失敗した場合とは区別される。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 理由を出す対象の、要件の命題。例: 要件 REQ-SALES-02 の事後条件「注文 ID は重複しない」
* `e` — 依頼に添えて提出された証拠の任意の一件。例: 要件 REQ-SALES-01 の事後条件に対する証明 -/
theorem rowReasons_noEvidence_iff (c : Checkers) (r : Request) (p : PropSpec) :
    .noEvidence ∈ rowReasons c r p ↔
      propositionGate c r p = none ∧ ∀ e ∈ r.evidence, e.key ≠ p.key := by
  have hemp : (attemptsOf r p).isEmpty = true ↔ ∀ e ∈ r.evidence, e.key ≠ p.key := by
    simp [attemptsOf, List.isEmpty_iff, List.filter_eq_nil_iff]
  have hnone : (∀ e ∈ r.evidence, e.key ≠ p.key) → ∀ v, ¬ HasVerdict c r p v :=
    fun h v ⟨e, he, hk, _⟩ => h e he hk
  have hreason : ∀ e : ProofEvidence,
      (evidenceVerdict c r.spec r.impl.version p e).reason ≠ some .noEvidence :=
    fun e => (Verdict.reason_of_evidence _).1
  unfold rowReasons rowOutcome
  cases hg : propositionGate c r p with
  | none =>
    by_cases he : (attemptsOf r p).isEmpty = true
    · have hall := hemp.1 he
      simpa [he, hnone hall] using hall
    · have hall : ¬ ∀ e ∈ r.evidence, e.key ≠ p.key := fun h => he (hemp.2 h)
      by_cases hp : HasVerdict c r p .proved <;>
        by_cases hr : HasVerdict c r p .refuted <;>
        by_cases hi : HasVerdict c r p .invalidAssumptions <;>
        simp [hp, hr, hi, he, hall, hreason]
  | some x => rcases propositionGate_some c r p x hg with rfl | rfl <;> simp

/-- **「証拠の食い違い」が理由に挙がるのは、検査を通った証明と、確認済みの反例または仮定の
矛盾の両方が出されているとき、かつそのときに限る**（その命題の検査は形式化された意味論の中で
行える）。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 理由を出す対象の、要件の命題。例: 要件 REQ-SALES-01 の事後条件「売上金額は負にならない」 -/
theorem rowReasons_conflicting_iff (c : Checkers) (r : Request) (p : PropSpec) :
    .conflictingEvidence ∈ rowReasons c r p ↔
      propositionGate c r p = none ∧ HasVerdict c r p .proved ∧
        (HasVerdict c r p .refuted ∨ HasVerdict c r p .invalidAssumptions) := by
  have hreason : ∀ e : ProofEvidence,
      (evidenceVerdict c r.spec r.impl.version p e).reason ≠ some .conflictingEvidence :=
    fun e => (Verdict.reason_of_evidence _).2.1
  unfold rowReasons rowOutcome
  cases hg : propositionGate c r p with
  | some x => rcases propositionGate_some c r p x hg with rfl | rfl <;> simp
  | none =>
    by_cases hp : HasVerdict c r p .proved <;>
      by_cases hr : HasVerdict c r p .refuted <;>
      by_cases hi : HasVerdict c r p .invalidAssumptions <;>
      by_cases he : (attemptsOf r p).isEmpty = true <;> simp [hp, hr, hi, he, hreason]

/-- 意味: 検証報告書の中で、仕様の命題一つを表す行。命題の識別、命題の文、その命題が依る
明示された前提、利用者に示す結果、未証明のときの理由、提出された証拠の一覧を持つ。

例: 要件 REQ-SALES-01 の事後条件について、前提「order_id は NULL でない」のもとで結果「証明済み」、
提出された証拠は一件、という行。 -/
structure ObligationRow where
  /-- Identifier and kind of guarantee (postcondition or success).

  意味: 命題の識別。要件 ID と、保証の種類（事後条件か、実行成功の保証か）の組。
  例: 要件 ID「REQ-SALES-01」と種類「事後条件」。 -/
  key : String × ObligationKind
  /-- 意味: 命題の文を指す識別子（内容から決まるダイジェスト）。 -/
  statement : Digest
  /-- The assumptions stated for the proposition: a proved proposition is proved under
  these, and they are to be confirmed outside.

  意味: この命題に対して仕様が明示している前提の一覧（全命題に共通の前提と、この命題だけの
  前提）。結果が「証明済み」のとき、命題はこれらの前提のもとで証明されている。 -/
  assumptions : AssumptionSet
  /-- 意味: この命題について利用者に示す結果（証明済み、未証明、反例あり）。 -/
  result : Result
  /-- 意味: 結果が「未証明」である理由の一覧。結果が証明済みまたは反例ありなら空。 -/
  reasons : List NotProvedReason
  /-- 意味: この命題に対して提出された証拠それぞれの行。 -/
  attempts : List AttemptRow
  deriving DecidableEq, Repr

/-- 意味: 検証の依頼と命題一つから、報告書のその命題の行を作る関数。命題の識別・文・前提を
そのまま写し、結果と理由と、その命題に提出された証拠すべての行を付ける。

例: 要件 REQ-SALES-01 の事後条件に証明が二件提出されていれば、証拠の行を二つ持つ行ができる。 -/
def obligationRow (c : Checkers) (r : Request) (p : PropSpec) : ObligationRow :=
  ⟨p.key, p.statement, r.spec.statedFor p, rowResult c r p, rowReasons c r p,
    (attemptsOf r p).map (attemptRow c r p)⟩

/-- Every piece of evidence presented for a proposition is reported with it, with the
verdict the verification uses.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 証拠が対象とする、要件の命題。例: 要件 REQ-SALES-01 の事後条件「売上金額は負にならない」
* `e` — 依頼に添えて提出された、この命題への証拠。例: 要件 REQ-SALES-01 の事後条件に対する証明
* `a` — 報告書のこの命題の行に載る、証拠の行。例: 上の証明を「証明済み」と報告する行
-/
theorem attempt_reported (c : Checkers) (r : Request) (p : PropSpec) (e : ProofEvidence)
    (he : e ∈ r.evidence) (hk : e.key = p.key) :
    ∃ a ∈ (obligationRow c r p).attempts, a.verdict = requirementVerdict c r p e ∧
      a.artifact = e.artifact ∧ a.binding = e.binding ∧
      (a.provenanceCurrent = true ↔ e.binding = genBinding r.spec r.impl) :=
  ⟨attemptRow c r p e, List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simpa using hk⟩, rfl⟩,
    rfl, rfl, rfl, by simp [attemptRow]⟩

/-- The verification's obligation condition holds exactly when every proposition of the
specification is reported as proved, provided the implementation version is checked and
supported, the closure translates and the statements are typed for the target.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題の任意の一つ。例: 要件の事後条件「売上金額は負にならない」 -/
theorem obligations_all_proved (c : Checkers) (r : Request)
    (hv : VersionValid c r.spec.target r.impl.version r.closureOrder)
    (hs : closureStatus c r.impl.version = .supported) (ht : TypesValid c r) :
    obligationsOk c r = true ↔ ∀ p ∈ r.spec.propositions, rowResult c r p = .proved := by
  simp only [obligationsOk, List.all_eq_true, provedNoConflict_iff]
  constructor
  · intro h p hp
    exact (rowResult_proved_iff c r p).2 ⟨hv, hs, ht.1 p hp, h p hp⟩
  · intro h p hp
    exact ((rowResult_proved_iff c r p).1 (h p hp)).2.2.2

/-! ### Evidence that matches no proposition -/

/-- 意味: 検証報告書の中で、仕様のどの命題にも対応しない証拠一件を表す行。どの命題のものと
申告されているか、来歴、その来歴が今回の実行のものか、証拠そのものを持つ。判定は持たない
（対応する命題が無いので、検査する証明目標が無い）。

例: 仕様に無い要件 ID「ZZ」の事後条件に対するものとして提出された証明一件。 -/
structure UnmatchedEvidence where
  /-- 意味: この証拠がどの命題のものと申告されているか（要件 ID と保証の種類の組）。仕様には、
  この組を持つ命題が無い。 -/
  key : String × ObligationKind
  /-- 意味: この証拠の来歴。どのツールの版と、どの仕様の本文に対して作られた証拠かの記録。 -/
  binding : EvidenceBinding
  /-- 意味: この証拠の来歴が、今回の実行のものと一致するかどうか。 -/
  provenanceCurrent : Bool
  /-- 意味: 提出された証拠そのもの（証明や反例などの成果物）。 -/
  artifact : Artifact
  deriving DecidableEq, Repr

/-- 意味: 依頼に添えられた証拠のうち、仕様のどの命題にも対応しないものの一覧。提出された順に
並ぶ。

例: 仕様の命題が REQ-SALES-01 の事後条件だけなのに、「ZZ」の事後条件への証拠が一件添えられていれば、
その一件。 -/
def unmatchedEvidence (r : Request) : List UnmatchedEvidence :=
  (r.evidence.filter fun e => !(r.spec.propositions.any fun p => e.key == p.key)).map
    fun e => ⟨e.key, e.binding, e.binding == genBinding r.spec r.impl, e.artifact⟩

/-- **仕様のどの命題にも対応しない証拠として並ぶのは、本当にどの命題にも対応しないものだけで
ある。**

変数:
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `u` — どの命題にも対応しない証拠として並んだ行の一つ。例: 「ZZ」の事後条件への証拠の行
* `p` — 仕様の命題の任意の一つ。例: 要件の事後条件「売上金額は負にならない」 -/
theorem unmatched_matches_none (r : Request) (u : UnmatchedEvidence)
    (hu : u ∈ unmatchedEvidence r) : ∀ p ∈ r.spec.propositions, u.key ≠ p.key := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hu
  have := (List.mem_filter.1 he).2
  simpa using this

/-! ## Support: the nodes of the closure -/
/-! ## Support: the nodes of the closure -/

inductive NodeSupport where
  /-- 意味: このノードの SQL は形式化の範囲内にある（解決でき、順序に依存せず、呼び出す関数は
  すべて登録簿に使える項目がある）。 -/
  | supported
  /-- The compiled SQL of the node does not resolve.

  意味: このノードのコンパイル済み SQL を解決できない（構文や参照を解釈できない）ため、範囲外。 -/
  | unresolved
  /-- ORDER BY or LIMIT: no formal semantics.

  意味: このノードの SQL が ORDER BY や LIMIT のように行の順序に依存し、形式的な意味を
  与えられないため、範囲外。 -/
  | orderDependent
  /-- The calls — function, `SAFE.` flag and resolved signature — without a usable
  registry entry.

  意味: このノードの SQL が、関数の登録簿に使える項目のない関数呼び出しを含むため、範囲外。
  該当する呼び出し（関数と、解決された引数・戻り値の型）の一覧 `calls` を持つ。
  例: 登録簿に項目のない `REGEXP_EXTRACT(STRING, STRING)` の呼び出し。 -/
  | unsupportedCalls (calls : List (FnRef × Signature))
  deriving DecidableEq, Repr

/-- 意味: パイプラインのノード一つ（コンパイル済み SQL）が形式化の範囲内かどうか、範囲外なら
その理由を決める関数。SQL を解決できなければ「未解決」、行の順序に依存すれば「順序依存」、
登録簿に使える項目のない関数呼び出しがあればその一覧、どれでもなければ「対応」。

例: `SELECT ... ORDER BY amount LIMIT 10` を含むノードは「順序依存」。 -/
def nodeSupport (c : Checkers) (sql : Digest) : NodeSupport :=
  match c.resolve sql with
  | none => .unresolved
  | some q =>
    if q.OrderFree then
      match q.calls.filter fun x => (c.registry.entry x.1 x.2).isNone with
      | [] => .supported
      | x :: xs => .unsupportedCalls (x :: xs)
    else .orderDependent

/-- **The classification is total and exact**: a node is reported as supported exactly
when its SQL resolves and lowers.

変数:
* `c` — 信頼する検査器一式（SQL の解決と関数の登録簿を含む）。例: 製品に組み込まれた検査器
* `sql` — ノードのコンパイル済み SQL を指す識別子（ダイジェスト）。例: ノード stg_orders の SQL のダイジェスト
* `q` — その SQL を解決して得られた問い合わせ。例: `SELECT order_id, amount FROM raw_orders` を解釈した結果
-/
theorem nodeSupport_supported_iff (c : Checkers) (sql : Digest) :
    nodeSupport c sql = .supported ↔
      ∃ q, c.resolve sql = some q ∧ (lowerQ c.registry q).isSome = true := by
  unfold nodeSupport
  cases hq : c.resolve sql with
  | none => simp
  | some q =>
    simp only [Option.some.injEq, exists_eq_left', lowerQ_isSome_iff]
    by_cases hof : q.OrderFree
    · simp only [hof, ↓reduceIte, true_and]
      cases hf : q.calls.filter fun x => (c.registry.entry x.1 x.2).isNone with
      | nil =>
        simp only [true_iff]
        intro x hx
        have hx' := List.filter_eq_nil_iff.1 hf x hx
        cases he : c.registry.entry x.1 x.2 with
        | none => simp [he] at hx'
        | some _ => rfl
      | cons y ys =>
        simp only [reduceCtorEq, false_iff]
        intro hall
        have hy : y ∈ q.calls.filter fun x => (c.registry.entry x.1 x.2).isNone := by
          rw [hf]; exact List.mem_cons_self
        obtain ⟨hy1, hy2⟩ := List.mem_filter.1 hy
        rw [Option.isNone_iff_eq_none] at hy2
        have := hall y hy1
        rw [hy2] at this
        cases this
    · simp [hof]

/-- The calls reported for a node are exactly its calls without a usable entry.

変数:
* `c` — 信頼する検査器一式（SQL の解決と関数の登録簿を含む）。例: 製品に組み込まれた検査器
* `sql` — ノードのコンパイル済み SQL を指す識別子（ダイジェスト）。例: ノード stg_orders の SQL のダイジェスト
* `calls` — そのノードについて「対応していない呼び出し」として報告された一覧。例: `REGEXP_EXTRACT(STRING, STRING)` の呼び出し一件
* `q` — その SQL を解決して得られた問い合わせ。例: `SELECT REGEXP_EXTRACT(code, '[0-9]+') FROM raw_orders` を解釈した結果
* `x` — 任意の関数呼び出し（関数と、解決された引数・戻り値の型の組）。例: `REGEXP_EXTRACT(STRING, STRING)`
-/
theorem mem_unsupportedCalls (c : Checkers) (sql : Digest) (calls : List (FnRef × Signature))
    (h : nodeSupport c sql = .unsupportedCalls calls) :
    ∃ q, c.resolve sql = some q ∧ q.OrderFree ∧
      ∀ x, x ∈ calls ↔ x ∈ q.calls ∧ c.registry.entry x.1 x.2 = none := by
  unfold nodeSupport at h
  cases hq : c.resolve sql with
  | none => simp [hq] at h
  | some q =>
    simp only [hq] at h
    by_cases hof : q.OrderFree
    · simp only [hof, ↓reduceIte] at h
      cases hf : q.calls.filter fun x => (c.registry.entry x.1 x.2).isNone with
      | nil => simp [hf] at h
      | cons y ys =>
        simp only [hf, NodeSupport.unsupportedCalls.injEq] at h
        refine ⟨q, rfl, hof, fun x => ?_⟩
        rw [← h, ← hf, List.mem_filter, Option.isNone_iff_eq_none]
    · simp [hof] at h

theorem nodeSupport_unresolved_iff (c : Checkers) (sql : Digest) :
    nodeSupport c sql = .unresolved ↔ c.resolve sql = none := by
  unfold nodeSupport
  cases c.resolve sql with
  | none => simp
  | some q =>
    simp only [reduceCtorEq, iff_false]
    split
    · split <;> simp
    · simp

/-- 意味: 検証報告書の中で、パイプラインのノード一つを表す行。ノードの名前、コンパイル済み SQL
の識別子、形式化の範囲内かどうか（範囲外ならその理由）を持つ。

例: ノード `stg_orders` が ORDER BY を含むため「順序依存」と報告される行。 -/
structure NodeRow where
  name : String
  sql : Digest
  /-- 意味: このノードが形式化の範囲内かどうか。範囲外なら、未解決・順序依存・対応していない
  関数呼び出しのどれが理由か。 -/
  support : NodeSupport
  deriving DecidableEq, Repr

/-- 意味: 実装の版一つについて、最終テーブルが依存するすべてのノード（依存閉包）それぞれの行を
作る関数。

例: sales_daily が stg_orders と raw_orders に依存していれば、それらのノードごとに一行ずつ。 -/
def nodeRows (c : Checkers) (v : VersionIdentity) : List NodeRow :=
  v.closure.map fun nd => ⟨nd.1, nd.2, nodeSupport c nd.2⟩

theorem pipelineNodes_cons (resolve : Digest → Option Query) (nd : String × Digest)
    (cl : List (String × Digest)) :
    pipelineNodes resolve (nd :: cl) =
      match resolve nd.2, pipelineNodes resolve cl with
      | some q, some ns => some ((nd.1, q) :: ns)
      | _, _ => none := by
  unfold pipelineNodes
  rw [List.mapM_cons]
  cases resolve nd.2 with
  | none => rfl
  | some q =>
    cases List.mapM (fun nd : String × Digest => (resolve nd.2).map fun q => (nd.1, q)) cl <;> rfl

theorem pipelineNodes_none (resolve : Digest → Option Query) :
    ∀ cl : List (String × Digest), pipelineNodes resolve cl = none →
      ∃ nd ∈ cl, resolve nd.2 = none
  | [], h => by simp [pipelineNodes] at h
  | nd :: cl, h => by
    rw [pipelineNodes_cons] at h
    cases hq : resolve nd.2 with
    | none => exact ⟨nd, List.mem_cons_self, hq⟩
    | some q =>
      cases hr : pipelineNodes resolve cl with
      | none =>
        obtain ⟨x, hx, hxn⟩ := pipelineNodes_none resolve cl hr
        exact ⟨x, List.mem_cons_of_mem _ hx, hxn⟩
      | some ns => simp [hq, hr] at h

theorem pipelineNodes_some (resolve : Digest → Option Query) :
    ∀ (cl : List (String × Digest)) (ns : List (String × Query)),
      pipelineNodes resolve cl = some ns →
      (∀ nd ∈ cl, ∃ q, resolve nd.2 = some q ∧ (nd.1, q) ∈ ns) ∧
      (∀ nq ∈ ns, ∃ nd ∈ cl, nd.1 = nq.1 ∧ resolve nd.2 = some nq.2)
  | [], ns, h => by
    have : ns = [] := by simpa [pipelineNodes] using h.symm
    subst this
    exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | nd :: cl, ns, h => by
    rw [pipelineNodes_cons] at h
    cases hq : resolve nd.2 with
    | none => simp [hq] at h
    | some q =>
      cases hr : pipelineNodes resolve cl with
      | none => simp [hq, hr] at h
      | some ns' =>
        simp only [hq, hr, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := pipelineNodes_some resolve cl ns' hr
        refine ⟨fun x hx => ?_, fun nq hnq => ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨q, hq, List.mem_cons_self⟩
          · obtain ⟨q', hq', hm⟩ := h1 x hx
            exact ⟨q', hq', List.mem_cons_of_mem _ hm⟩
        · rcases List.mem_cons.1 hnq with rfl | hnq
          · exact ⟨nd, List.mem_cons_self, rfl, hq⟩
          · obtain ⟨x, hx, hx1, hx2⟩ := h2 nq hnq
            exact ⟨x, List.mem_cons_of_mem _ hx, hx1, hx2⟩

theorem lowerDag_none (g : Registry) : ∀ ns : List (String × Query), lowerDag g ns = none →
    ∃ nq ∈ ns, lowerQ g nq.2 = none
  | [], h => by simp [lowerDag] at h
  | (n, q) :: rest, h => by
    cases hq : lowerQ g q with
    | none => exact ⟨(n, q), List.mem_cons_self, hq⟩
    | some p =>
      cases hr : lowerDag g rest with
      | none =>
        obtain ⟨x, hx, hxn⟩ := lowerDag_none g rest hr
        exact ⟨x, List.mem_cons_of_mem _ hx, hxn⟩
      | some ps => simp [lowerDag, hq, hr] at h

/-- A supported closure has no node reported as unsupported.

変数:
* `c` — 信頼する検査器一式（SQL の解決と関数の登録簿を含む）。例: 製品に組み込まれた検査器
* `v` — 実装の版（コンパイル済み成果物と、最終テーブルが依存する全ノードの SQL を特定するもの）。例: sales_daily の実装の版 v12
* `row` — その版について報告されるノードの行の任意の一つ。例: ノード stg_orders の行
-/
theorem closure_supported_nodes (c : Checkers) (v : VersionIdentity)
    (h : closureStatus c v = .supported) : ∀ row ∈ nodeRows c v, row.support = .supported := by
  obtain ⟨ns, plans, _, hns, hlow, _⟩ := (closureStatus_supported_iff c v).1 h
  intro row hrow
  obtain ⟨nd, hnd, rfl⟩ := List.mem_map.1 hrow
  obtain ⟨q, hq, hm⟩ := (pipelineNodes_some c.resolve v.closure ns hns).1 nd hnd
  obtain ⟨p, hp⟩ := lowerDag_mem hlow (nd.1, q) hm
  exact (nodeSupport_supported_iff c nd.2).2 ⟨q, hq, by simp [hp]⟩

/-- **An unsupported closure is located**: if the closure does not resolve, a node is
reported as unresolved; if it does not lower, a node is reported as order dependent or
with the calls that have no usable entry.

変数:
* `c` — 信頼する検査器一式（SQL の解決と関数の登録簿を含む）。例: 製品に組み込まれた検査器
* `v` — 実装の版（コンパイル済み成果物と、最終テーブルが依存する全ノードの SQL を特定するもの）。例: sales_daily の実装の版 v12
* `row` — 「未解決」と報告されるノードの行。例: SQL を解釈できなかったノード stg_orders の行
* `row#2` — 「順序依存」または「対応していない呼び出しあり」と報告されるノードの行。例: ORDER BY を含むノード top_customers の行
* `calls` — そのノードについて報告される、対応していない関数呼び出しの一覧。例: `REGEXP_EXTRACT(STRING, STRING)` の呼び出し一件
-/
theorem closure_unsupported_located (c : Checkers) (v : VersionIdentity) :
    (closureStatus c v = .unresolved → ∃ row ∈ nodeRows c v, row.support = .unresolved) ∧
    (closureStatus c v = .notLowerable →
      ∃ row ∈ nodeRows c v, row.support = .orderDependent ∨
        ∃ calls, row.support = .unsupportedCalls calls) := by
  unfold closureStatus
  cases hns : pipelineNodes c.resolve v.closure with
  | none =>
    refine ⟨fun _ => ?_, fun h => by cases h⟩
    obtain ⟨nd, hnd, hq⟩ := pipelineNodes_none c.resolve v.closure hns
    exact ⟨⟨nd.1, nd.2, nodeSupport c nd.2⟩, List.mem_map.2 ⟨nd, hnd, rfl⟩,
      by simp [nodeSupport, hq]⟩
  | some ns =>
    cases hl : lowerDag c.registry ns with
    | some plans =>
      cases ht : typeDag c.registry (c.catalog v.compiledArtifact) ns <;> simp [hl, ht]
    | none =>
      refine ⟨fun h => by simp [hl] at h, fun _ => ?_⟩
      obtain ⟨nq, hnq, hlq⟩ := lowerDag_none c.registry ns hl
      obtain ⟨nd, hnd, _, hq⟩ := (pipelineNodes_some c.resolve v.closure ns hns).2 nq hnq
      refine ⟨⟨nd.1, nd.2, nodeSupport c nd.2⟩, List.mem_map.2 ⟨nd, hnd, rfl⟩, ?_⟩
      have hnot : nodeSupport c nd.2 ≠ .supported := by
        intro hsup
        obtain ⟨q, hq', hsome⟩ := (nodeSupport_supported_iff c nd.2).1 hsup
        rw [hq] at hq'
        cases hq'
        rw [hlq] at hsome
        cases hsome
      cases hsup : nodeSupport c nd.2 with
      | supported => exact absurd hsup hnot
      | unresolved =>
        rw [(nodeSupport_unresolved_iff c nd.2).1 hsup] at hq
        cases hq
      | orderDependent => exact Or.inl rfl
      | unsupportedCalls calls => exact Or.inr ⟨calls, rfl⟩

/-! ## The report of a requirement verification -/

/-- 意味: 要件検証の報告書。コマンドラインの出力とビューアの両方が読む一つのデータで、何を検証したか
（対象テーブル、仕様の本文の識別子、実装の版）、検証の各条件とその成否、命題ごとの結果、
パイプラインの対応状況、明示された前提、形式化されていない条件などを並べる。報告書自身は成否を
別に持たず、成否は並べた条件から読み取る。総合評価や成熟度の点数は持たない。

例: 対象テーブル sales_daily、現在の仕様、実装の版 v12 について、仕様の命題 5 件がすべて
「証明済み」、明示された前提 2 件が「外部で確認する前提」として、形式命題の無い条件 1 件が
「形式化されていない条件」として並んだ報告書。 -/
structure Report where
  /-- 意味: 検証の対象である最終テーブル（またはビュー）の名前。例: `sales_daily`。 -/
  target : String
  /-- 意味: 検証に使った仕様の本文を特定する識別子。 -/
  specDigest : Digest
  /-- 意味: 検証した実装を特定する情報（実装の版、コンパイル済み成果物、依存するノードの SQL、
  設定、ツールの版など）。 -/
  impl : ImplIdentity
  /-- 意味: 検証の条件それぞれと、その成否。終了の大分類を決める順に並ぶ。 -/
  conditions : List (VerifyCondition × Bool)
  /-- 意味: 仕様の命題それぞれの行（結果、未証明の理由、依る前提、提出された証拠）。 -/
  obligations : List ObligationRow
  /-- Evidence presented with the request that matches no proposition of the
  specification. It is shown, not dropped: its provenance still enters the condition
  about the provenance of the evidence.

  意味: 依頼に添えられた証拠のうち、仕様のどの命題にも対応しないものの一覧。捨てずに並べる。
  これらの証拠の来歴も、条件「来歴」の成否に入る。 -/
  unmatched : List UnmatchedEvidence
  /-- 意味: 形式モデル上の反例の一覧。 -/
  refutations : List Review.Refutation
  /-- 意味: 検証した実装の版のパイプライン全体（依存閉包）が形式化の範囲内かどうか。範囲外なら
  未解決・変換不可・型が合わないのどれか。 -/
  closure : ClosureStatus
  /-- 意味: 依存閉包のノードそれぞれの行（形式化の範囲内か、範囲外ならその理由）。 -/
  nodes : List NodeRow
  /-- 意味: 関数の登録簿の対応表（関数ごと）。どの SQL 関数がどこまで形式化されているか。 -/
  functions : List FnSupport
  /-- 意味: 関数の登録簿の対応表（引数・戻り値の型の組み合わせごと）。 -/
  signatures : List SupportRecord
  /-- Every assumption the specification states. Whether they hold on real data is to be
  confirmed outside.

  意味: 仕様が明示している前提の全部。証明済みの命題はこれらの前提のもとで成り立つ。実データで
  成り立つかどうかは Flowtract の外で確認する。 -/
  assumptions : AssumptionSet
  /-- The conditions stated in words without a formal proposition. Nothing is claimed
  for them.

  意味: 仕様に言葉で書かれているが形式命題の無い条件の一覧。「形式化されていない条件」として
  並べるだけで、これらについては何も主張しない。検証の成否にも終了コードにも影響しない。 -/
  unformalized : List String
  /-- Postconditions without a covering success obligation. -/
  notGuaranteed : List Review.NotGuaranteed
  deriving DecidableEq, Repr

/-- 意味: 要件検証の報告書を作る関数。検証と同じ入力（信頼する検査器と検証の依頼）だけから、
報告書のすべての項目を計算する。

例: sales_daily の検証の依頼から、条件の成否・命題ごとの結果・明示された前提を並べた報告書が
できる。 -/
def mkReport (c : Checkers) (r : Request) : Report :=
  { target := r.target
    specDigest := r.spec.specDigest
    impl := r.impl
    conditions := verifyConditions c r
    obligations := r.spec.propositions.map (obligationRow c r)
    unmatched := unmatchedEvidence r
    refutations := Review.refutations c r
    closure := closureStatus c r.impl.version
    nodes := nodeRows c r.impl.version
    functions := c.registry.functionTable
    signatures := c.registry.supportTable
    assumptions := r.spec.allAssumptions
    unformalized := r.spec.unformalized
    notGuaranteed := Review.notGuaranteed r.spec }

/-! ### Reading the report -/

/-- 意味: 報告書から読み取る、検証が成立したかどうか。報告書に並んだ条件がすべて成り立つ
ときに真。

例: 9 個の条件がすべて成立と並んでいれば真、一つでも不成立なら偽。 -/
def Report.established (x : Report) : Bool := x.conditions.all (·.2)

/-- One aspect of the verification, read on its own: all its conditions hold.

意味: 検証の観点一つ（整合・来歴・形式証明）だけを取り出した成否。その観点に属する条件が
すべて成り立つときに真。

例: 観点「来歴」は、証拠が今回のツールの版と仕様の本文に対して作られているという条件が成り立てば真。 -/
def Report.aspect (x : Report) (a : Aspect) : Bool :=
  (x.conditions.filter fun k => k.1.aspect == a).all (·.2)

/-- The conditions that fail.

意味: 報告書に並んだ条件のうち、成り立っていないものの一覧。

例: 証拠の来歴が今回の実行のものでなければ、条件「来歴」が載る。 -/
def Report.failed (x : Report) : List VerifyCondition :=
  (x.conditions.filter fun k => !k.2).map (·.1)

/-- The exit class of a decided requirement verification: success if no condition fails,
otherwise the class of the first failed condition in the fixed order of the report.

意味: 報告書から決まる終了の大分類。成り立たない条件が無ければ「成功」。あれば、報告書の並び順で
最初に成り立たない条件の分類になる。入力が使えるかの条件（仕様、対象、来歴、実装の版）が先、
対応範囲の条件（実行環境、依存閉包）が次、文と対象テーブルの整合、最後に証明についての条件、
という決まった優先順である。

例: 証拠の来歴が今回の実行のものでなく、未証明の命題もある報告書の分類は「入力が使えない」。 -/
def Report.exitClass (x : Report) : ExitClass :=
  exitClassOf VerifyCondition.exitClass x.conditions

/-! ### The report agrees with the verification result -/

/-- **The report is established exactly when the verification is.**

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem mkReport_established (c : Checkers) (r : Request) :
    (mkReport c r).established = verify c r :=
  (verify_eq_conditions c r).symm

/-- **The report identifies what it is about**: the target, the digest of the
specification and the whole implementation identity (revision, compiled artifact,
closure, configuration, semantics and tool versions) of the request it was made for.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem report_identifies (c : Checkers) (r : Request) :
    (mkReport c r).target = r.target ∧ (mkReport c r).specDigest = r.spec.specDigest ∧
      (mkReport c r).impl = r.impl :=
  ⟨rfl, rfl, rfl⟩

/-- **An established report is about one specification and one implementation**: every
evidence item it relied on was produced against the reported specification text with the
reported tools.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `ev` — 依頼に添えて提出された証拠の任意の一件。例: 要件 REQ-SALES-01 の事後条件に対する証明 -/
theorem established_report_bound (c : Checkers) (r : Request)
    (h : (mkReport c r).established = true) :
    ∀ ev ∈ r.evidence,
      ev.binding.specDigest = (mkReport c r).specDigest ∧
      ev.binding.toolVersions = (mkReport c r).impl.toolVersions := by
  intro ev hev
  rw [mkReport_established] at h
  have := (verify_sound c r h).bindings ev hev
  rw [this]
  exact ⟨rfl, rfl⟩

/-- **Each aspect is exactly its part of the verification.**

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem mkReport_aspects (c : Checkers) (r : Request) :
    (mkReport c r).aspect .provenance = bindingsOk r ∧
    (mkReport c r).aspect .proof = obligationsOk c r ∧
    (mkReport c r).aspect .consistency =
      (decide r.spec.WellFormed && r.spec.target == r.target &&
        c.spec r.spec.specDigest r.target == some r.spec && !r.spec.propositions.isEmpty &&
        versionOk c r.spec.target r.impl.version r.closureOrder &&
        (closureStatus c r.impl.version == .supported) && typesOk c r) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Report.aspect, mkReport, verifyConditions, VerifyCondition.aspect]
  · simp [Report.aspect, mkReport, verifyConditions, VerifyCondition.aspect]
  · simp only [Report.aspect, mkReport, verifyConditions, VerifyCondition.aspect, versionOk_split]
    cases decide r.spec.WellFormed <;> cases (r.spec.target == r.target) <;>
      cases (c.spec r.spec.specDigest r.target == some r.spec) <;>
      cases (!r.spec.propositions.isEmpty) <;>
      cases identityOk c r.spec.target r.impl.version r.closureOrder <;>
      cases environmentOk c r.impl.version r.closureOrder <;>
      cases (closureStatus c r.impl.version == .supported) <;> cases typesOk c r <;> rfl

/-- The verification is established exactly when all three aspects hold. A proved
proposition alone does not establish it.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem mkReport_established_aspects (c : Checkers) (r : Request) :
    (mkReport c r).established =
      ((mkReport c r).aspect .consistency && (mkReport c r).aspect .provenance &&
        (mkReport c r).aspect .proof) := by
  obtain ⟨h2, h3, h4⟩ := mkReport_aspects c r
  rw [h2, h3, h4, mkReport_established, verify]
  cases decide r.spec.WellFormed <;> cases (r.spec.target == r.target) <;>
    cases (c.spec r.spec.specDigest r.target == some r.spec) <;>
    cases (!r.spec.propositions.isEmpty) <;> cases bindingsOk r <;>
    cases versionOk c r.spec.target r.impl.version r.closureOrder <;>
    cases (closureStatus c r.impl.version == .supported) <;> cases typesOk c r <;>
    cases obligationsOk c r <;> rfl

/-- Counterexamples in the report are counterexamples of the formal model only.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `x` — 報告書に載った反例の任意の一件。例: 要件の事後条件に対する、形式モデル上の反例 -/
theorem mkReport_counterexamples (c : Checkers) (r : Request) :
    ∀ x ∈ (mkReport c r).refutations, x.scope = .formalModel :=
  fun x hx => Review.refutation_formal_only c r x hx

/-- **依頼に添えられた証拠は、一件残らず報告書に現れる。** 仕様の命題に対応する証拠は、その
命題の行に、検証が使う判定とともに現れる。どの命題にも対応しない証拠は、「どの命題にも対応
しない証拠」の一覧に現れる。どちらの場合も、来歴と、それが今回の実行のものかどうかが示される。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `e` — 依頼に添えて提出された証拠の任意の一件。例: 要件の事後条件に対する証明
* `p` — その証拠が対応する仕様の命題。例: 要件の事後条件「売上金額は負にならない」
* `a` — その命題の行に載る、証拠の行。例: 上の証明を「証明済み」と報告する行
* `u` — どの命題にも対応しない証拠として載る行。例: 仕様に無い要件 ID への証拠の行 -/
theorem evidence_reported (c : Checkers) (r : Request) (e : ProofEvidence)
    (he : e ∈ r.evidence) :
    (∃ p ∈ r.spec.propositions, e.key = p.key ∧
      ∃ a ∈ (obligationRow c r p).attempts, a.verdict = requirementVerdict c r p e ∧
        a.artifact = e.artifact ∧ a.binding = e.binding ∧
        (a.provenanceCurrent = true ↔ e.binding = genBinding r.spec r.impl)) ∨
    ∃ u ∈ (mkReport c r).unmatched, u.key = e.key ∧ u.artifact = e.artifact ∧
      u.binding = e.binding ∧
      (u.provenanceCurrent = true ↔ e.binding = genBinding r.spec r.impl) := by
  by_cases hm : ∃ p ∈ r.spec.propositions, e.key = p.key
  · obtain ⟨p, hp, hk⟩ := hm
    exact Or.inl ⟨p, hp, hk, attempt_reported c r p e he hk⟩
  · refine Or.inr ⟨⟨e.key, e.binding, e.binding == genBinding r.spec r.impl, e.artifact⟩, ?_,
      rfl, rfl, rfl, by simp⟩
    refine List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, ?_⟩, rfl⟩
    simpa using hm

/-- The failed conditions are empty exactly when the verification is established.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem mkReport_failed_nil (c : Checkers) (r : Request) :
    (mkReport c r).failed = [] ↔ verify c r = true := by
  rw [← mkReport_established c r]
  simp [Report.failed, Report.established, List.filter_eq_nil_iff, List.all_eq_true]

/-- Every proposition of the specification has exactly its row, in order. The report has
no other row: nothing is reported as proved that is not a proposition of the
specification.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 依頼の仕様の命題の任意の一つ。例: 要件 REQ-SALES-01 の事後条件「売上金額は負にならない」 -/
theorem mkReport_obligations (c : Checkers) (r : Request) :
    (mkReport c r).obligations.map (·.key) = r.spec.propositions.map (·.key) ∧
    ∀ p ∈ r.spec.propositions, obligationRow c r p ∈ (mkReport c r).obligations := by
  refine ⟨?_, fun p hp => List.mem_map.2 ⟨p, hp, rfl⟩⟩
  simp [mkReport, obligationRow, Function.comp_def]

/-- **報告書で「証明済み」とされた行は、証明である。** 検査器が健全なとき: その行は仕様の命題の
どれかの行で、文と前提はその命題のものであり、生成された証明目標はその前提のもとで成り立ち、
その前提は同時に成り立ちうる。行に並ぶ前提が、その命題が依る前提である。

変数:
* `E` — 信頼される翻訳（コンパイル済み SQL と要件ライブラリが表す意味）。例: 要件の文の識別子を「売上金額は負にならない」という条件に対応づける翻訳
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `row` — 報告書に載った命題の行のうち、結果が「証明済み」のもの。例: 要件 REQ-SALES-01 の事後条件の行
* `p` — その行が表している、仕様の命題。例: 要件 REQ-SALES-01 の事後条件「売上金額は負にならない」 -/
theorem mkReport_proved_sound (E : Elab) (c : Checkers) (hc : CheckersSound E c)
    (r : Request) (row : ObligationRow)
    (hrow : row ∈ (mkReport c r).obligations) (hp : row.result = .proved) :
    ∃ p ∈ r.spec.propositions, row.key = p.key ∧ row.statement = p.statement ∧
      row.assumptions = r.spec.statedFor p ∧
      (genGoal r.spec r.impl.version p (r.spec.statedFor p)).denote E ∧
      satDenote E (r.spec.statedFor p) := by
  obtain ⟨p, hpm, rfl⟩ := List.mem_map.1 hrow
  exact ⟨p, hpm, rfl, rfl, rfl, (rowResult_proved_sound E c hc r p hp).2.2.2⟩

/-- **報告書で「反例あり」とされた行は、形式モデルの上の反例である。** 検査器が健全なとき:
その行は仕様の命題のどれかの行で、生成された証明目標は、行に並ぶ前提のもとで偽である。

変数:
* `E` — 信頼される翻訳（コンパイル済み SQL と要件ライブラリが表す意味）。例: 要件の文の識別子を「売上金額は負にならない」という条件に対応づける翻訳
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `row` — 報告書に載った命題の行のうち、結果が「反例あり」のもの。例: 要件 REQ-SALES-01 の事後条件の行
* `p` — その行が表している、仕様の命題。例: 要件 REQ-SALES-01 の事後条件「売上金額は負にならない」 -/
theorem mkReport_refuted_sound (E : Elab) (c : Checkers) (hc : CheckersSound E c)
    (r : Request) (row : ObligationRow)
    (hrow : row ∈ (mkReport c r).obligations) (hp : row.result = .refuted) :
    ∃ p ∈ r.spec.propositions, row.key = p.key ∧ row.statement = p.statement ∧
      row.assumptions = r.spec.statedFor p ∧
      ¬ (genGoal r.spec r.impl.version p (r.spec.statedFor p)).denote E := by
  obtain ⟨p, hpm, rfl⟩ := List.mem_map.1 hrow
  exact ⟨p, hpm, rfl, rfl, rfl, (rowResult_refuted_sound E c hc r p hp).2.2.2⟩

/-- An established report has no failed condition, a supported closure and every
proposition of the specification proved.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `row` — 報告書に載った命題の行の任意の一つ。例: 要件 REQ-SALES-01 の事後条件の行 -/
theorem mkReport_pass (c : Checkers) (r : Request) (h : (mkReport c r).established = true) :
    (mkReport c r).failed = [] ∧
    (mkReport c r).closure = .supported ∧
    ∀ row ∈ (mkReport c r).obligations, row.result = .proved := by
  rw [mkReport_established] at h
  have hv := verify_sound c r h
  refine ⟨(mkReport_failed_nil c r).2 h, hv.support, fun row hrow => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hrow
  exact (rowResult_proved_iff c r p).2
    ⟨hv.version, hv.support, hv.types.1 p hp, hv.obligations p hp⟩

/-- Every stated assumption is listed: an established verification never removes an
assumption from the report.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 前提を 2 件明示した仕様についての、sales_daily の実装の版 v12 の依頼 -/
theorem mkReport_assumptions (c : Checkers) (r : Request) :
    (mkReport c r).assumptions = r.spec.allAssumptions := rfl

/-- **形式化されていない条件は、検証の結果を変えない。** 入力の仕様から読まれる内容が「形式
命題の無い条件」の一覧だけ違う二つの検証について、検証の成否は同じである。形式化された条件の
証明の成功は、形式化されていない条件が残っていることを理由に否定されない。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `u` — 形式命題の無い条件の、別の一覧。例: 条件「返品は売上から除く」の一件だけの一覧
* `read` — 入力の仕様の、もう一つの読取り結果。`c` の読取りと、形式命題の無い条件の一覧だけが違う。例: 同じ命題と前提に加えて、条件「返品は売上から除く」を読み取る読取り -/
theorem verify_ignores_unformalized (c : Checkers) (r : Request) (u : List String)
    (read : Digest → String → Option SpecIdentity)
    (hread : read r.spec.specDigest r.target = some { r.spec with unformalized := u } ↔
      c.spec r.spec.specDigest r.target = some r.spec) :
    verify { c with spec := read } { r with spec := { r.spec with unformalized := u } } =
      verify c r := by
  have hb : (read r.spec.specDigest r.target == some { r.spec with unformalized := u }) =
      (c.spec r.spec.specDigest r.target == some r.spec) := by
    rw [Bool.eq_iff_iff]
    simpa using hread
  show (decide r.spec.WellFormed && r.spec.target == r.target &&
    read r.spec.specDigest r.target == some { r.spec with unformalized := u } &&
    !r.spec.propositions.isEmpty && bindingsOk r &&
    versionOk c r.spec.target r.impl.version r.closureOrder &&
    closureStatus c r.impl.version == .supported && typesOk c r && obligationsOk c r) = _
  rw [hb]
  rfl

/-- **形式化されていない条件は、報告書の中でその一覧にだけ現れる。** 入力の仕様から読まれる
内容が「形式命題の無い条件」の一覧だけ違う二つの検証の報告書は、その一覧を除いて同じである。
条件の成否、命題ごとの行、終了の大分類のどれも変わらず、形式化されていない条件について何かを
主張する行は無い。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `u` — 形式命題の無い条件の、別の一覧。例: 条件「返品は売上から除く」の一件だけの一覧
* `read` — 入力の仕様の、もう一つの読取り結果。`c` の読取りと、形式命題の無い条件の一覧だけが違う。例: 同じ命題と前提に加えて、条件「返品は売上から除く」を読み取る読取り -/
theorem report_ignores_unformalized (c : Checkers) (r : Request) (u : List String)
    (read : Digest → String → Option SpecIdentity)
    (hread : read r.spec.specDigest r.target = some { r.spec with unformalized := u } ↔
      c.spec r.spec.specDigest r.target = some r.spec) :
    mkReport { c with spec := read } { r with spec := { r.spec with unformalized := u } } =
      { mkReport c r with unformalized := u } := by
  have hb : (read r.spec.specDigest r.target == some { r.spec with unformalized := u }) =
      (c.spec r.spec.specDigest r.target == some r.spec) := by
    rw [Bool.eq_iff_iff]
    simpa using hread
  have hc : verifyConditions { c with spec := read }
      { r with spec := { r.spec with unformalized := u } } = verifyConditions c r := by
    show [(VerifyCondition.wellFormed, decide r.spec.WellFormed),
      (.target, r.spec.target == r.target),
      (.specification,
        read r.spec.specDigest r.target == some { r.spec with unformalized := u }),
      (.bindings, bindingsOk r),
      (.implementation, identityOk c r.spec.target r.impl.version r.closureOrder),
      (.environment, environmentOk c r.impl.version r.closureOrder),
      (.support, closureStatus c r.impl.version == .supported), (.types, typesOk c r),
      (.nonempty, !r.spec.propositions.isEmpty), (.obligations, obligationsOk c r)] = _
    rw [hb]
    rfl
  show ({ mkReport c r with
    conditions := verifyConditions { c with spec := read }
      { r with spec := { r.spec with unformalized := u } }
    unformalized := u } : Report) = _
  rw [hc]
  rfl

/-- The support tables of the report are the tables of the registry. No entry is shown as
implemented or as shown-supported by the product, and a function is shown as fully
formalized only with a record of the review of its completeness.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `x` — 対応表の項目の任意の一つ。例: 関数 ABS の、整数を受け取る型の組み合わせの項目
* `rec` — 完全な形式化を確認した記録。例: 公式仕様と照らして確認した記録 -/
theorem mkReport_support (c : Checkers) (r : Request) :
    (mkReport c r).signatures = c.registry.supportTable ∧
    (mkReport c r).functions = c.registry.functionTable ∧
    (∀ x ∈ (mkReport c r).signatures,
      x.implemented = false ∧ x.shownSupported = false) ∧
    ∀ x ∈ (mkReport c r).functions,
      x.implemented = false ∧ x.implProved = false ∧
      (x.level = .full → ∃ rec, x.completeness = .reviewed rec) :=
  ⟨rfl, rfl, fun x hx =>
    ⟨(c.registry.supportTable_not_implemented x hx).1,
      (c.registry.supportTable_not_implemented x hx).2.2⟩,
    fun x hx => ⟨(c.registry.functionTable_not_implemented x hx).1,
      (c.registry.functionTable_not_implemented x hx).2,
      fun hl => (c.registry.functionTable_full x hx hl).1⟩⟩

/-! ### The exit class of a report -/

/-- **終了の大分類が「成功」になるのは、報告書が成立しているとき、かつそのときに限る。** どの
報告書についても成り立つ。

変数:
* `x` — 要件検証の報告書。例: 条件がすべて成立と並んだ報告書 -/
theorem Report.exitClass_success_iff (x : Report) :
    x.exitClass = .success ↔ x.established = true := by
  unfold Report.exitClass exitClassOf Report.established
  rw [← firstFailed_none_iff]
  cases firstFailed x.conditions with
  | none => simp
  | some k => cases k <;> simp [VerifyCondition.exitClass]

/-- A report never has the class of a wrong invocation or of a processing failure: those
are outcomes without a report.

変数:
* `x` — 要件検証の報告書。例: 条件「来歴」が不成立と並んだ報告書 -/
theorem Report.exitClass_decided (x : Report) :
    x.exitClass ≠ .usage ∧ x.exitClass ≠ .failure := by
  unfold Report.exitClass exitClassOf
  cases firstFailed x.conditions with
  | none => simp
  | some k => cases k <;> simp [VerifyCondition.exitClass]

/-- **「成立しない」（終了コード 1）と報告されるのは、入力が使え、処理が対応範囲内にあり、
それでも証明が足りないとき、かつそのときに限る。** すなわち、仕様が整い、対象テーブルが一致し、
依頼の仕様が入力の仕様から読んだ内容そのもので、証拠がどれもこの依頼のもので、実装の版が検査済みで実行設定が対応範囲内にあり、依存閉包の全体が
翻訳でき、文が対象テーブルの型に合っていて、そのうえで、仕様に命題が一つも無いか、結果が
「証明済み」でない命題がある。入力の不備や対応範囲外が、証明の不足として報告されることは無い。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題のうち、結果が「証明済み」でないもの。例: 証明が時間切れで終わった要件 REQ-SALES-02 の事後条件 -/
theorem exit_notEstablished_iff (c : Checkers) (r : Request) :
    (mkReport c r).exitClass = .notEstablished ↔
      r.spec.WellFormed ∧ r.spec.target = r.target ∧
      c.spec r.spec.specDigest r.target = some r.spec ∧ BindingsValid r ∧
      VersionValid c r.spec.target r.impl.version r.closureOrder ∧
      closureStatus c r.impl.version = .supported ∧ TypesValid c r ∧
      (r.spec.propositions = [] ∨ ∃ p ∈ r.spec.propositions, rowResult c r p ≠ .proved) := by
  show exitClassOf VerifyCondition.exitClass
      ([(VerifyCondition.wellFormed, decide r.spec.WellFormed),
        (.target, r.spec.target == r.target),
        (.specification, c.spec r.spec.specDigest r.target == some r.spec),
        (.bindings, bindingsOk r),
        (.implementation, identityOk c r.spec.target r.impl.version r.closureOrder),
        (.environment, environmentOk c r.impl.version r.closureOrder),
        (.support, closureStatus c r.impl.version == .supported), (.types, typesOk c r)] ++
       [(.nonempty, !r.spec.propositions.isEmpty), (.obligations, obligationsOk c r)]) =
    .notEstablished ↔ _
  refine (exitClass_notEstablished_split VerifyCondition.exitClass _ _ ?_ ?_).trans ?_
  · simp [VerifyCondition.exitClass]
  · simp [VerifyCondition.exitClass]
  rw [← bindingsOk_iff, ← versionOk_iff, ← typesOk_iff, versionOk_split]
  have hobl : VersionValid c r.spec.target r.impl.version r.closureOrder →
      closureStatus c r.impl.version = .supported → TypesValid c r →
      (obligationsOk c r = false ↔ ∃ p ∈ r.spec.propositions, rowResult c r p ≠ .proved) := by
    intro hv hs ht
    constructor
    · intro hf
      refine Classical.byContradiction fun hno => ?_
      have : obligationsOk c r = true := (obligations_all_proved c r hv hs ht).2 fun p hp =>
        Classical.byContradiction fun hne => hno ⟨p, hp, hne⟩
      rw [hf] at this
      cases this
    · rintro ⟨p, hp, hne⟩
      cases hob : obligationsOk c r with
      | false => rfl
      | true => exact absurd ((obligations_all_proved c r hv hs ht).1 hob p hp) hne
  simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq, beq_iff_eq,
    Bool.and_eq_true, Bool.and_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9⟩
    have hv := (versionOk_iff c _ _ _).1 (by rw [versionOk_split, h5, h6]; rfl)
    exact ⟨h1, h2, h3, h4, ⟨h5, h6⟩, h7, h8, h9.imp id (hobl hv h7 ((typesOk_iff c r).1 h8)).1⟩
  · rintro ⟨h1, h2, h3, h4, ⟨h5, h6⟩, h7, h8, h9⟩
    have hv := (versionOk_iff c _ _ _).1 (by rw [versionOk_split, h5, h6]; rfl)
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩,
      h9.imp id (hobl hv h7 ((typesOk_iff c r).1 h8)).2⟩

/-! ## The report of an equivalence verification

Separate from the report of a requirement verification. It has no row about a
requirement proposition: an equivalence verification says nothing about whether a
business requirement holds. -/

/-- 意味: 等価性検証の条件の名前。`EquivValid` の項目に対応する（新旧それぞれの版の項目は、入力が
使えるかどうかと、対応範囲内かどうかの二つに分けて並べる）。並べる順は、終了の大分類を決める
順である（`EquivReport.exitClass`）。

例: 条件「観測範囲」（scope）は、比べる列が一つ以上あること。 -/
inductive EquivCondition where
  /-- 意味: 仕様が整っている。 -/
  | wellFormed
  /-- 意味: 仕様の対象テーブルが依頼の対象テーブルと一致する。 -/
  | target
  /-- 意味: 依頼の仕様が、入力として与えられた等価性検証の仕様の本文から読取り器が読んだ内容
  そのものである（前提、観測範囲、保存の命題の変更が無い）。 -/
  | specification
  /-- 意味: 明示された前提がすべて定義されている。 -/
  | assumptions
  /-- 意味: 証拠の来歴がどれもこの依頼のものである。 -/
  | bindings
  /-- 意味: 新しい版のコンパイル成果物と実行設定が読め、依存閉包が検査済みで、識別子と一致する。 -/
  | newImplementation
  /-- 意味: 旧い版のコンパイル成果物と実行設定が読め、依存閉包が検査済みで、識別子と一致する。 -/
  | oldImplementation
  /-- 意味: 保存の命題が、この対象テーブルとこの観測範囲について定義されている。 -/
  | presDef
  /-- 意味: 新しい版の実行設定が対応範囲内である。 -/
  | newEnvironment
  /-- 意味: 旧い版の実行設定が対応範囲内である。 -/
  | oldEnvironment
  /-- 意味: 新しい版の依存閉包の全体が翻訳できる。 -/
  | newSupport
  /-- 意味: 旧い版の依存閉包の全体が翻訳できる。 -/
  | oldSupport
  /-- 意味: 両方の版が、厳密に扱える範囲にある。 -/
  | exact
  /-- 意味: 観測する列がどれも、新しい版と旧い版の両方の対象テーブルに実在する。 -/
  | scopeRange
  /-- 意味: 観測範囲が空でない（比べる列が一つ以上ある）。 -/
  | scope
  /-- 意味: 入力が両方の版のカタログに適合することが、明示された前提から導かれると確認されている。 -/
  | conformance
  /-- 意味: 保存の証拠に証明済みのものがあり、反証済みや前提が矛盾のものが無い。 -/
  | preservation
  deriving DecidableEq, Repr

/-- Every condition of the equivalence verification, with its value, in the order that
decides the exit class.

意味: 等価性検証の条件すべてと、それぞれが成り立つかどうかの一覧。入力が使えるかの条件、対応
範囲の条件、証明についての条件の順に並ぶ。

例: 17 個の条件のうち「観測範囲」だけが不成立、という一覧。 -/
def equivConditions (c : Checkers) (q : EquivRequest) : List (EquivCondition × Bool) :=
  [(.wellFormed, decide q.spec.WellFormed), (.target, q.spec.target == q.target),
   (.specification, c.equivSpec q.spec.specDigest q.target == some q.spec),
   (.assumptions, q.spec.assumptions.all fun a => (c.lib.assume a).isSome),
   (.bindings, q.evidence.all fun e => e.binding == genEquivBinding q.spec q.toolVersions),
   (.newImplementation, identityOk c q.spec.target q.new q.newClosureOrder),
   (.oldImplementation, identityOk c q.spec.target q.old q.oldClosureOrder),
   (.presDef, presDefOk c q.spec),
   (.newEnvironment, environmentOk c q.new q.newClosureOrder),
   (.oldEnvironment, environmentOk c q.old q.oldClosureOrder),
   (.newSupport, closureStatus c q.new == .supported),
   (.oldSupport, closureStatus c q.old == .supported),
   (.exact, exactOk c q.new q.old),
   (.scopeRange, scopeRangeOk c q),
   (.scope, scopeOk c q.spec),
   (.conformance, conformanceOk c q),
   (.preservation, provedNoConflict q.evidence (fun _ => true) (presVerdict c q.spec q.new q.old))]

/-- The equivalence verification is established exactly when every listed condition holds.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `q` — 等価性検証の依頼。例: sales_daily について旧い版 v11 と新しい版 v12 を比べる依頼 -/
theorem equivalent_eq_conditions (c : Checkers) (q : EquivRequest) :
    equivalent c q = (equivConditions c q).all (·.2) := by
  simp only [equivalent, equivConditions, versionOk_split, List.all_cons, List.all_nil,
    Bool.and_true]
  generalize decide q.spec.WellFormed = b1
  generalize (q.spec.target == q.target) = b2
  generalize (c.equivSpec q.spec.specDigest q.target == some q.spec) = b16
  generalize (q.spec.assumptions.all fun a => (c.lib.assume a).isSome) = b3
  generalize (q.evidence.all fun e => e.binding == genEquivBinding q.spec q.toolVersions) = b4
  generalize identityOk c q.spec.target q.new q.newClosureOrder = b5
  generalize identityOk c q.spec.target q.old q.oldClosureOrder = b6
  generalize environmentOk c q.new q.newClosureOrder = b7
  generalize environmentOk c q.old q.oldClosureOrder = b8
  generalize (closureStatus c q.new == .supported) = b9
  generalize (closureStatus c q.old == .supported) = b10
  generalize presDefOk c q.spec = b11
  generalize scopeOk c q.spec = b12
  generalize scopeRangeOk c q = b17
  generalize exactOk c q.new q.old = b13
  generalize provedNoConflict q.evidence (fun _ => true) (presVerdict c q.spec q.new q.old) = b14
  generalize conformanceOk c q = b15
  simp only [Bool.and_comm, Bool.and_left_comm]

/-- 意味: 等価性検証の条件が成り立たないときの終了の大分類。仕様・対象・入力の仕様との一致・前提の
定義・来歴・両方の版・保存の命題の定義・観測する列の実在の条件は「入力が使えない」、実行環境・依存閉包の対応・厳密に扱える範囲の
条件は「対応範囲外」、観測範囲・適合・保存の証明の条件は「成立しない」。

例: 観測する列が一つも無いときの大分類は「成立しない」。 -/
def EquivCondition.exitClass : EquivCondition → ExitClass
  | .wellFormed | .target | .specification | .assumptions | .bindings | .newImplementation
  | .oldImplementation | .presDef | .scopeRange => .unusableInput
  | .newEnvironment | .oldEnvironment | .newSupport | .oldSupport | .exact => .unsupported
  | .scope | .conformance | .preservation => .notEstablished

/-- The verdict reported for preservation evidence: UNSUPPORTED unless both closures are
supported; otherwise the verdict of the evidence.

意味: 保存の証拠一件について報告する判定。新旧どちらかの版の依存閉包が対応範囲外なら、証拠が
何であっても「対象外」。両方とも対応範囲内なら、証拠の判定（`presVerdict`）そのもの。

例: 旧い版に未対応の関数呼出しがあれば、保存の証明が添えられていても「対象外」。 -/
def equivVerdict (c : Checkers) (q : EquivRequest) (e : PreservationEvidence) : Verdict :=
  if closureStatus c q.new = .supported ∧ closureStatus c q.old = .supported
  then presVerdict c q.spec q.new q.old e else .unsupported

/-- 意味: 等価性検証の依頼と保存の証拠一件から、報告書のその証拠の行を作る関数。

例: 保存の証明一件が、判定「証明済み」、来歴は今回の実行のもの、と報告される行。 -/
def equivAttemptRow (c : Checkers) (q : EquivRequest) (e : PreservationEvidence) : AttemptRow :=
  let o := observeWith c q.spec.assumptions (genPresGoal q.spec q.new q.old) e.goal
    e.artifact e.statedSat e.usedSat
  ⟨equivVerdict c q e, kernelChecked o, o, e.binding,
    e.binding == genEquivBinding q.spec q.toolVersions, e.artifact⟩

/-- 意味: 等価性検証の報告書。何と何を比べたか（対象テーブル、仕様の本文の識別子、旧い版と
新しい版、ツールの版）、検証の各条件とその成否、保存の命題と観測範囲と観測する列、明示された
前提、提出された証拠それぞれの判定、両方の版のパイプラインの対応状況を並べる。要件の命題に
ついての行は持たない。同値であることは、業務要件が正しいことを意味しない。

例: 対象テーブル sales_daily について、旧い版 v11 と新しい版 v12 を、`label` 列を除く全列を観測
範囲として比べ、条件がすべて成立、明示された前提 2 件が「外部で確認する前提」として並んだ報告書。 -/
structure EquivReport where
  /-- 意味: 比較の対象である最終テーブル（またはビュー）の名前。例: `sales_daily`。 -/
  target : String
  /-- 意味: 検証に使った等価性検証の仕様の本文を特定する識別子。 -/
  specDigest : Digest
  /-- 意味: 比べた旧い版を特定する情報（コンパイル済み成果物、依存するノードの SQL、設定など）。 -/
  old : VersionIdentity
  /-- 意味: 比べた新しい版を特定する情報。 -/
  new : VersionIdentity
  /-- 意味: 検証に使ったツールの名前と版の一覧。 -/
  toolVersions : List (String × String)
  /-- 意味: 等価性検証の条件それぞれと、その成否。終了の大分類を決める順に並ぶ。 -/
  conditions : List (EquivCondition × Bool)
  /-- 意味: 保存の命題（旧い版から保存されるべき内容）の識別子。 -/
  statement : Digest
  /-- 意味: 観測範囲（どの列・どの性質を比べるか）の識別子。比べていない範囲については何も
  主張しない。 -/
  observationScope : Digest
  /-- The observed columns of the target, as the definition of the preservation statement
  gives them; `none` if the statement is not defined.

  意味: 保存の命題の定義が挙げる、観測する列（対象テーブルの列の位置）の一覧。保存の命題が
  定義されていなければ「なし」。例: 0 番目と 1 番目の列。 -/
  observedColumns : Option (List Nat)
  /-- The stated assumptions. Whether they hold on real data is to be confirmed outside.

  意味: 仕様が明示している前提の全部。等価性はこれらの前提のもとで成り立つ。実データで成り立つか
  どうかは Flowtract の外で確認する。 -/
  assumptions : AssumptionSet
  /-- 意味: 提出された保存の証拠それぞれの行（判定、観測、来歴）。 -/
  attempts : List AttemptRow
  /-- 意味: 旧い版の依存閉包が形式化の範囲内かどうか。 -/
  oldClosure : ClosureStatus
  /-- 意味: 新しい版の依存閉包が形式化の範囲内かどうか。 -/
  newClosure : ClosureStatus
  /-- 意味: 旧い版の依存閉包のノードそれぞれの行。 -/
  oldNodes : List NodeRow
  /-- 意味: 新しい版の依存閉包のノードそれぞれの行。 -/
  newNodes : List NodeRow
  deriving DecidableEq, Repr

/-- 意味: 等価性検証の報告書を作る関数。検証と同じ入力（信頼する検査器と等価性検証の依頼）だけ
から、報告書のすべての項目を計算する。

例: sales_daily の旧い版 v11 と新しい版 v12 を比べる依頼から、条件の成否・観測する列・証拠の
判定を並べた報告書ができる。 -/
def mkEquivReport (c : Checkers) (q : EquivRequest) : EquivReport :=
  { target := q.target
    specDigest := q.spec.specDigest
    old := q.old
    new := q.new
    toolVersions := q.toolVersions
    conditions := equivConditions c q
    statement := q.spec.statement
    observationScope := q.spec.observationScope
    observedColumns := (c.lib.pres q.spec.statement).map (·.columns)
    assumptions := q.spec.assumptions
    attempts := q.evidence.map (equivAttemptRow c q)
    oldClosure := closureStatus c q.old
    newClosure := closureStatus c q.new
    oldNodes := nodeRows c q.old
    newNodes := nodeRows c q.new }

/-- 意味: 報告書から読み取る、等価性検証が成立したかどうか。並んだ条件がすべて成り立つときに真。

例: 15 個の条件がすべて成立と並んでいれば真。 -/
def EquivReport.established (x : EquivReport) : Bool := x.conditions.all (·.2)

/-- 意味: 等価性検証の報告書に並んだ条件のうち、成り立っていないものの一覧。

例: 観測する列が一つも無ければ、条件「観測範囲」が載る。 -/
def EquivReport.failed (x : EquivReport) : List EquivCondition :=
  (x.conditions.filter fun k => !k.2).map (·.1)

/-- 意味: 等価性検証の報告書から決まる終了の大分類。成り立たない条件が無ければ「成功」。あれば、
報告書の並び順で最初に成り立たない条件の分類になる。

例: 旧い版のコンパイル成果物が読めなかった報告書の分類は「入力が使えない」。 -/
def EquivReport.exitClass (x : EquivReport) : ExitClass :=
  exitClassOf EquivCondition.exitClass x.conditions

/-- **等価性検証の報告書が成立しているのは、等価性検証が成立しているとき、かつそのときに限る。**

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `q` — 等価性検証の依頼。例: sales_daily について旧い版 v11 と新しい版 v12 を比べる依頼 -/
theorem mkEquivReport_established (c : Checkers) (q : EquivRequest) :
    (mkEquivReport c q).established = equivalent c q :=
  (equivalent_eq_conditions c q).symm

/-- **等価性検証の報告書は、何と何を比べたかを特定する。** 対象テーブル、仕様の本文の識別子、
旧い版と新しい版の識別情報の全体、ツールの版、保存の命題、観測範囲、明示された前提は、依頼の
ものである。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `q` — 等価性検証の依頼。例: sales_daily について旧い版 v11 と新しい版 v12 を比べる依頼 -/
theorem equivReport_identifies (c : Checkers) (q : EquivRequest) :
    (mkEquivReport c q).target = q.target ∧ (mkEquivReport c q).specDigest = q.spec.specDigest ∧
      (mkEquivReport c q).old = q.old ∧ (mkEquivReport c q).new = q.new ∧
      (mkEquivReport c q).toolVersions = q.toolVersions ∧
      (mkEquivReport c q).statement = q.spec.statement ∧
      (mkEquivReport c q).observationScope = q.spec.observationScope ∧
      (mkEquivReport c q).assumptions = q.spec.assumptions :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **成立した等価性検証の報告書は、空でない、実在する列からなる観測範囲についてのものである。**
報告書に並ぶ「観測する列」は、依頼の保存の命題の定義が挙げる列で、一つ以上あり、どれも新しい版と
旧い版の両方の対象テーブルに実在し、その定義は依頼の対象テーブルと観測範囲についてのものである。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `q` — 等価性検証の依頼。例: sales_daily について旧い版 v11 と新しい版 v12 を比べる依頼
* `pd` — 依頼の保存の命題の定義。例: sales_daily の 0 番目と 1 番目の列を観測するという定義
* `sn` — 新しい版の対象テーブルの列の型の並び。例: 整数の列 2 つ
* `so` — 旧い版の対象テーブルの列の型の並び。例: 整数の列 2 つ
* `i` — 観測する列の番号の一つ。例: 0 番目の列 -/
theorem equivReport_scope (c : Checkers) (q : EquivRequest)
    (h : (mkEquivReport c q).established = true) :
    ∃ pd, c.lib.pres q.spec.statement = some pd ∧ pd.target = q.target ∧
      pd.scope = (mkEquivReport c q).observationScope ∧
      (mkEquivReport c q).observedColumns = some pd.columns ∧ pd.columns ≠ [] ∧
      ∃ sn so, targetSchema c q.new q.spec.target = some sn ∧
        targetSchema c q.old q.spec.target = some so ∧
        ∀ i ∈ pd.columns, i < sn.length ∧ i < so.length := by
  rw [mkEquivReport_established] at h
  have hv := (equivalent_iff c q).1 h
  obtain ⟨pd, hpd, htg, hsc⟩ := hv.presDef
  obtain ⟨pd', hpd', hne⟩ := hv.scope
  rw [hpd] at hpd'
  cases hpd'
  obtain ⟨pd'', sn, so, hpd'', hsn, hso, hrange⟩ := hv.scopeRange
  rw [hpd] at hpd''
  cases hpd''
  exact ⟨pd, hpd, htg.trans hv.target, hsc, by simp [mkEquivReport, hpd], hne, sn, so, hsn, hso,
    hrange⟩

/-- **終了の大分類が「成功」になるのは、等価性検証の報告書が成立しているとき、かつそのときに
限る。** どの報告書についても成り立つ。

変数:
* `x` — 等価性検証の報告書。例: 条件がすべて成立と並んだ報告書 -/
theorem EquivReport.exitClass_success_iff (x : EquivReport) :
    x.exitClass = .success ↔ x.established = true := by
  unfold EquivReport.exitClass exitClassOf EquivReport.established
  rw [← firstFailed_none_iff]
  cases firstFailed x.conditions with
  | none => simp
  | some k => cases k <;> simp [EquivCondition.exitClass]

/-- An equivalence report never has the class of a wrong invocation or of a processing
failure.

変数:
* `x` — 等価性検証の報告書。例: 条件「観測範囲」が不成立と並んだ報告書 -/
theorem EquivReport.exitClass_decided (x : EquivReport) :
    x.exitClass ≠ .usage ∧ x.exitClass ≠ .failure := by
  unfold EquivReport.exitClass exitClassOf
  cases firstFailed x.conditions with
  | none => simp
  | some k => cases k <;> simp [EquivCondition.exitClass]

/-- **等価性検証が「成立しない」（終了コード 1）と報告されるのは、入力が使え、処理が対応範囲内に
あり、それでも観測範囲が空であるか、適合の確認が無いか、保存の証明が足りないとき、かつその
ときに限る。** 入力の不備や対応範囲外が、証明の不足として報告されることは無い。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `q` — 等価性検証の依頼。例: sales_daily について旧い版 v11 と新しい版 v12 を比べる依頼 -/
theorem equiv_exit_notEstablished_iff (c : Checkers) (q : EquivRequest) :
    (mkEquivReport c q).exitClass = .notEstablished ↔
      (q.spec.WellFormed ∧ q.spec.target = q.target ∧
        c.equivSpec q.spec.specDigest q.target = some q.spec ∧
        (∀ a ∈ q.spec.assumptions, ∃ d, c.lib.assume a = some d) ∧
        (∀ e ∈ q.evidence, e.binding = genEquivBinding q.spec q.toolVersions) ∧
        VersionValid c q.spec.target q.new q.newClosureOrder ∧
        VersionValid c q.spec.target q.old q.oldClosureOrder ∧ PresDefValid c q.spec ∧
        closureStatus c q.new = .supported ∧ closureStatus c q.old = .supported ∧
        ExactValid c q.new q.old ∧ ScopeInRange c q) ∧
      (¬ ScopeNonempty c q.spec ∨ ¬ ConformanceValid c q ∨
        ¬ ProvedNoConflict q.evidence (fun _ => true) (presVerdict c q.spec q.new q.old)) := by
  show exitClassOf EquivCondition.exitClass
      ([(EquivCondition.wellFormed, decide q.spec.WellFormed),
        (.target, q.spec.target == q.target),
        (.specification, c.equivSpec q.spec.specDigest q.target == some q.spec),
        (.assumptions, q.spec.assumptions.all fun a => (c.lib.assume a).isSome),
        (.bindings, q.evidence.all fun e => e.binding == genEquivBinding q.spec q.toolVersions),
        (.newImplementation, identityOk c q.spec.target q.new q.newClosureOrder),
        (.oldImplementation, identityOk c q.spec.target q.old q.oldClosureOrder),
        (.presDef, presDefOk c q.spec),
        (.newEnvironment, environmentOk c q.new q.newClosureOrder),
        (.oldEnvironment, environmentOk c q.old q.oldClosureOrder),
        (.newSupport, closureStatus c q.new == .supported),
        (.oldSupport, closureStatus c q.old == .supported),
        (.exact, exactOk c q.new q.old),
        (.scopeRange, scopeRangeOk c q)] ++
       [(.scope, scopeOk c q.spec), (.conformance, conformanceOk c q),
        (.preservation,
          provedNoConflict q.evidence (fun _ => true) (presVerdict c q.spec q.new q.old))]) =
    .notEstablished ↔ _
  refine (exitClass_notEstablished_split EquivCondition.exitClass _ _ ?_ ?_).trans ?_
  · simp [EquivCondition.exitClass]
  · simp [EquivCondition.exitClass]
  rw [← versionOk_iff, ← versionOk_iff, versionOk_split, versionOk_split, ← presDefOk_iff,
    ← exactOk_iff, ← scopeRangeOk_iff, ← scopeOk_iff, ← conformanceOk_iff, ← provedNoConflict_iff]
  simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq, beq_iff_eq,
    Bool.and_eq_true, Bool.and_eq_false_iff, Bool.not_eq_true, List.all_eq_true,
    Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩, h15⟩
    exact ⟨⟨h1, h2, h3, h4, h5, ⟨h6, h9⟩, ⟨h7, h10⟩, h8, h11, h12, h13, h14⟩, h15⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, ⟨h6, h9⟩, ⟨h7, h10⟩, h8, h11, h12, h13, h14⟩, h15⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩, h15⟩

end Flowtract
