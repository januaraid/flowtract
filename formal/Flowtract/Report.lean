import Flowtract.ReviewModel

/-!
# Flowtract.Report — the report of a requirement verification

`mkReport` computes the report of a requirement verification from the same inputs as the
verification — the trusted checkers and the request — and from nothing else. The report
is plain data (`Report`): one structure for the command line output and for the viewer.
It stores no conclusion of its own: whether the verification is established is read off
the conditions it lists (`Report.established`), and that value **is** the value of the
verification (`mkReport_established`).

What the report keeps apart:

* **Result per proposition** — `obligations`: per proposition of the specification the
  result shown to the user (`Result`: proved, not proved, counterexample), the reasons
  when it is not proved (`NotProvedReason`), the stated assumptions it is proved under,
  and every attempt with its verdict (`Verdict`). A row is "proved" or "counterexample"
  only if the verification of the proposition takes place inside the formalized
  semantics (`propositionPrecheck`): the implementation version is a checked closure with a
  supported configuration, the closure translates, and the statement is defined and
  typed for the target. Otherwise the row is "not proved" with that one reason,
  whatever the evidence is (`rowOutcome_prechecked`). `rowResult_proved_iff`,
  `rowResult_proved_sound`, `rowResult_refuted_sound`, `rowResult_refuted_real`,
  `failure_row_notProved`.
* **Evidence that matches no proposition** — `unmatched`: every presented evidence item
  is reported, in the row of its proposition or here (`evidence_reported`). No goal is
  generated for such evidence and no checker is run on it; a request that carries it is
  not usable as it is (condition `evidenceMatched`, exit class `unusableInput`), so the
  list is the diagnostic of that condition (`unmatched_nil_iff`,
  `failed_evidenceMatched_iff`).
* **Evidence that was not used** — `unused`: evidence that matches a proposition but
  declares another goal than the one generated for the current specification and
  implementation, e.g. a proof about another implementation version, with the reason
  (`UnusedReason`). Its verdict is ERROR: it is never counted as a proof or a
  counterexample of the current implementation (`unused_sound`), and it does not keep the
  verification from being established when valid proofs for the current implementation
  exist (`unused_evidence_no_effect`). Every evidence item is in one of the three places
  (`evidence_accounted`).
* **Conditions** — `conditions`: every condition of the verification with its value
  (`verify_eq_conditions`), in the fixed order that decides the exit class
  (`Report.exitClass`).
* **Conflicting evidence** — `Report.conflicts`: the propositions for which the checkers
  accepted both a proof and a counterexample of the same generated goal, each with the
  conflicting pieces of evidence. The proof is one that passes the kernel check and the
  audit for the generated goal and uses only stated assumptions (`checkedProof`), with or
  without a satisfiability witness for the stated assumptions. This is an anomaly of the verification mechanism, not a
  result about the requirement: neither side is preferred, the row stays "not proved"
  (reason `conflictingEvidence`), its counterexamples are not listed among the
  counterexamples of the report, and the exit class is `failure` whatever else the
  report says (`conflict_reported`, `exit_failure_iff`).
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
  minimality). Only counterexamples of propositions without conflicting evidence are
  listed; with a conflict they are in the conflict diagnostics.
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
by the first condition that fails in a fixed order (`Report.exitClass`,
`verifyConditions`):

1. `evidenceConsistent` — no proposition has both an accepted proof and an accepted
   counterexample; class `failure` (5).
2. `wellFormed`, `target`, `specification`, `bindings`, `evidenceMatched`,
   `implementation` — the input is usable; class `unusableInput` (3).
3. `environment`, `support` — the execution environment and the dependency closure are
   inside the supported range; class `unsupported` (4).
4. `types` — the statements fit the target and every assumption is defined; class
   `unusableInput` (3). It comes after the support conditions because the columns of the
   target are known only for a closure that translates.
5. `nonempty`, `obligations` — there is a proposition, and every proposition is proved;
   class `notEstablished` (1).

A conflict of the evidence comes first: where the checkers accepted both a proof and a
counterexample of one generated goal, the verification mechanism itself is at fault, and
no other statement of the run — "the input is unusable", "not proved" — is to be reported
in its place. The exit class is `failure` exactly when some proposition has such a
conflict (`exit_failure_iff`). (A conflict exists only where the verification of the
proposition takes place inside the formalized semantics, `HasConflict`: for an unchecked
or unsupported implementation version, or a statement that does not fit the target, no
evidence is valid, so none conflicts. And "an accepted proof" is here a proof that passes
the kernel check and the audit for the goal generated from the current specification and
implementation and uses only stated assumptions (`checkedProof`). Whether a satisfiability
witness for the stated assumptions exists does not change the anomaly, and neither does a
shown contradiction of the stated assumptions (owner decision 2026-12-12; with sound
checkers the proof alone makes the goal true, `checkedProof_semantics`, so a validated
counterexample next to it is a contradiction of the checkers either way,
`hasConflict_unsound`). The ordinary result "proved" still requires the witness
(`classify_proved_iff`). A proof that uses an assumption the specification does not state
is not such a proof: next to a counterexample the row is "counterexample" (1). A shown
contradiction of the stated assumptions next to a proof, without a counterexample, is not
a conflict either: the proposition is not proved (1),
`assumption_contradiction_not_conflict`.) "Not established for lack of proof" is reported
only when the evidence is consistent, the input is usable and the pipeline is inside the
supported range (`exit_notEstablished_iff`). A specification without any proposition is
"not established", never a success: nothing failed, and nothing was proved. The reason is
named: the failed condition is `nonempty` ("no formalized proposition to verify"),
`empty_spec_no_evidence`. If evidence is presented although the specification has no
proposition, the request is unusable (3): the failed conditions name both `evidenceMatched`
and `nonempty`, and all the evidence is listed as matching no proposition
(`empty_spec_with_evidence`). `Report.exitReason` is the first failed condition, the reason
of the exit class.

A failure of Flowtract's own checking (a checker that crashes, an I/O error, an
interruption) produces no report at all: it is an outcome of its own
(`Flowtract.Cli.Outcome.failed`, `Flowtract.Cli.Outcome.interrupted`), with the same
class `failure`. What a piece of evidence declares about its author's own search
(`Artifact.toolFailure`, `Artifact.timeout`, …) is not such a failure: the proposition is
then not proved.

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
必要のある六つで、それぞれに別の終了コードが付く。詳しい理由は報告に書かれる。

複数が当てはまるときの順は決まっている。呼び出し方の誤り（2）は何も実行しない。Flowtract 自身の
処理の失敗と中断（5）は報告を伴わずに終わる。報告まで進んだ検証は、報告の条件のうち並び順で最初に
成り立たないものの分類になる。並び順は、証拠の矛盾（5）、入力が使えない（3: 仕様、対象、入力の
仕様との一致、来歴、証拠と命題の対応、実装の版）、対応範囲外（4: 実行環境、依存閉包）、命題の文と
対象テーブルの整合（3）、成立しない（1: 命題が無い、未証明の命題がある）で、どの条件も成り立てば
成功（0）。その命題の検査が形式化された意味論の中で行えるとき（実装の版が検査済みで、依存閉包が
対応範囲内にあり、命題の文が対象テーブルに合うとき。`propositionPrecheck`）に、その命題に検査を
通った証明と確認済みの反例の両方があれば、ほかの条件がどうであっても 5 である: 検証の仕組み
そのものの異常であり、入力の不備や証明の不足として報告しない。ここで言う検査を通った証明は、
今回生成した証明目標について証明検査と監査を通り、明示された前提だけを使う証明であり、充足可能性の
証人があるかどうかは問わない。命題の検査がその意味論の中で
行えないときは、どの証拠も有効と数えないので、証明と反例の両方が出されていても 5 にはならない。

例: 仕様の命題のうち一つが未証明だった検証は「成立しない」、コンパイル成果物が読めなかった
検証は「入力が使えない」。 -/
inductive ExitClass where
  /-- 意味: 成功（終了コード 0）。検証であれば、形式検証が成立した: 命題が 1 つ以上あり、その
  すべてが証明済みで、入力と証拠の整合も確かめられた。形式命題の無い条件や、外部で確かめる前提が
  残っていても、成功である。 -/
  | success
  /-- 意味: 判定は出たが成立しない（終了コード 1）。証拠に矛盾は無く、入力は使え、処理は対応
  範囲内にあり、未証明または反例ありの命題がある。検証する命題が一つも無い場合もここに入る: 入力は
  使え、処理は対応範囲内にあり、何も失敗していないので 3・4・5 には当たらず、証明された命題が
  無いので成功でもない。 -/
  | notEstablished
  /-- 意味: コマンドの呼び出し方が誤っている（終了コード 2）。何も実行していない。 -/
  | usage
  /-- 意味: 入力が使えない（終了コード 3）。成果物が欠けている、読めない、互いに整合しない、
  証拠がこの実行のものでない、または仕様のどの命題にも対応しない証拠が添えられている。入力が不正で
  あることは、要件が成り立たないことではない。 -/
  | unusableInput
  /-- 意味: 対応範囲の外にある処理が含まれる（終了コード 4。依存閉包、関数、実行設定、実行環境）。
  対応していないことは、証明できなかったことでも、反例があることでもない。 -/
  | unsupported
  /-- 意味: 処理エラー（終了コード 5）。Flowtract 自身の検証の処理が失敗した、資源の上限で中断
  された、または検証の仕組みに技術的な異常がある（同じ証明目標に、検査を通った証明と確認済みの
  反例の両方がある）。要件が成り立たないことも、反例があることも意味しない。証拠を作った側が申告
  した探索の失敗や時間切れは、ここには入らない（その命題が未証明であるにとどまる）。 -/
  | failure
  deriving DecidableEq, Repr

/-- 意味: 終了の大分類それぞれに付くプロセスの終了コード。成功は 0、成立しないは 1、呼び出し方の
誤りは 2、入力が使えないは 3、対応範囲外は 4、処理エラー（失敗、中断、証拠の矛盾）は 5。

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

/-- When exactly one condition of the list has the class `x` (which is not "success"), the
class is `x` exactly when every condition before it holds and it fails.

変数:
* `cls` — 条件が成り立たないときの終了の大分類を与える対応。例: 条件「証拠に矛盾が無い」に「処理エラー」を与える対応
* `pre` — その条件より前に並ぶ条件と成否の一覧（どれも、不成立のときの大分類が `x` でないもの）。例: 入力が使えるかの条件と対応範囲の条件
* `k` — 不成立のときの大分類が `x` である、ただ一つの条件。例: 条件「証拠に矛盾が無い」
* `b` — その条件の成否。例: 不成立
* `post` — その条件より後に並ぶ条件と成否の一覧（どれも、不成立のときの大分類が `x` でないもの）。例: 証明についての条件
* `x` — 終了の大分類（「成功」以外）。例: 「処理エラー」
* `j` — 一覧の中の条件と成否の組の一つ。例: 条件「来歴」と「成立」 -/
theorem exitClass_single_split {α : Type} (cls : α → ExitClass)
    (pre : List (α × Bool)) (k : α) (b : Bool) (post : List (α × Bool)) (x : ExitClass)
    (hx : x ≠ .success) (hpre : ∀ j ∈ pre, cls j.1 ≠ x) (hk : cls k = x)
    (hpost : ∀ j ∈ post, cls j.1 ≠ x) :
    exitClassOf cls (pre ++ (k, b) :: post) = x ↔ pre.all (·.2) = true ∧ b = false := by
  unfold exitClassOf firstFailed
  rw [List.find?_append]
  cases hp : pre.find? (fun k => !k.2) with
  | some j =>
    have hmem := List.mem_of_find?_eq_some hp
    have hj : (!j.2) = true := List.find?_some (p := fun k : α × Bool => !k.2) hp
    simp only [Option.some_or, Option.map_some]
    constructor
    · intro h
      exact absurd h (hpre j hmem)
    · rintro ⟨hall, _⟩
      have := List.all_eq_true.1 hall j hmem
      rw [this] at hj
      cases hj
  | none =>
    have hall : pre.all (·.2) = true := by
      rw [List.all_eq_true]
      intro j hj
      have := List.find?_eq_none.1 hp j hj
      simpa using this
    simp only [Option.none_or, hall, true_and]
    cases b with
    | false => simp [hk]
    | true =>
      simp only [List.find?_cons, Bool.not_true, reduceCtorEq, iff_false]
      cases hq : post.find? (fun k => !k.2) with
      | some j =>
        simp only [Option.map_some]
        exact hpost j (List.mem_of_find?_eq_some hq)
      | none =>
        simp only [Option.map_none]
        exact fun h => hx h.symm

/-! ## Evidence of one proposition -/

/-- The evidence presented for a proposition. -/
def attemptsOf (r : Request) (p : PropSpec) : List ProofEvidence :=
  r.evidence.filter fun e => e.key == p.key

/-- 意味: 仕様のどの命題にも、検査器の答えの矛盾（検査を通った証明と確認済みの反例の両方）が
無いことを計算する。

例: 命題 5 件のうち 1 件に、検査を通った証明と確認済みの反例の両方が出されていれば false。 -/
def evidenceConsistentOk (c : Checkers) (r : Request) : Bool :=
  r.spec.propositions.all fun p => !decide (HasConflict c r p)

/-- 変数:
* `c` — 信頼する検査器一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題の任意の一つ。例: 要件 REQ-SALES-01 の事後条件 -/
theorem evidenceConsistentOk_iff (c : Checkers) (r : Request) :
    evidenceConsistentOk c r = true ↔ ∀ p ∈ r.spec.propositions, ¬ HasConflict c r p := by
  simp [evidenceConsistentOk]

/-- 変数:
* `c` — 信頼する検査器一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題のうち、証明と反例の両方が検査を通ったもの。例: 要件 REQ-SALES-01 の事後条件 -/
theorem evidenceConsistentOk_false_iff (c : Checkers) (r : Request) :
    evidenceConsistentOk c r = false ↔ ∃ p ∈ r.spec.propositions, HasConflict c r p := by
  rw [← Bool.not_eq_true, evidenceConsistentOk_iff]
  simp only [Classical.not_forall, Classical.not_not, exists_prop]

/-- **The condition about the proofs implies the consistency of the evidence**: where
every proposition has an accepted proof and no accepted counterexample, no proposition has
both. The consistency is therefore not a further condition of the verification; it is the
part of the condition about the proofs that is reported on its own, and first.

変数:
* `c` — 信頼する検査器一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem obligationsOk_evidenceConsistent (c : Checkers) (r : Request) (h : obligationsOk c r = true) :
    evidenceConsistentOk c r = true := by
  rw [evidenceConsistentOk_iff]
  rintro p hp ⟨_, _, e, he, hk, hv⟩
  have hall := List.all_eq_true.1 h p hp
  exact ((provedNoConflict_iff _ _ _).1 hall).2 e he (by simpa using hk) |>.1 hv

theorem obligationsOk_split (c : Checkers) (r : Request) :
    obligationsOk c r = (evidenceConsistentOk c r && obligationsOk c r) := by
  cases h : obligationsOk c r with
  | false => simp
  | true => simp [obligationsOk_evidenceConsistent c r h]

/-! ## Conditions of the verification -/

/-- 意味: 要件検証の条件の名前。`VerifyValid` の項目に対応する（実装の版の項目だけは、入力が
使えるかどうかと、対応範囲内かどうかの二つに分けて並べる。証拠に矛盾が無いことは、証明に
ついての項目の一部を取り出して並べる）。並べる順は、終了の大分類を決める順である
（`Report.exitClass`）。

例: 条件「来歴」（bindings）は、証拠がどれもこの依頼のものであること。 -/
inductive VerifyCondition where
  /-- 意味: 証拠に矛盾が無い。仕様のどの命題にも、検査と監査を通り明示された前提だけを使う証明
  （充足可能性の証人の有無は問わない）と確認済みの反例の両方が出されていることが無い
  （`HasConflict`）。成り立たなければ、検証の仕組みの技術的な異常である。
  ほかのどの条件よりも先に並ぶ。 -/
  | evidenceConsistent
  /-- 意味: 仕様が整っている。 -/
  | wellFormed
  /-- 意味: 仕様の対象テーブルが依頼の対象テーブルと一致する。 -/
  | target
  /-- 意味: 依頼の仕様が、入力として与えられた仕様の本文から読取り器が読んだ内容そのものである
  （命題の省略や追加、前提の変更が無い）。 -/
  | specification
  /-- 意味: 証拠の来歴がどれもこの依頼のものである。 -/
  | bindings
  /-- 意味: 証拠がどれも仕様の命題のどれかに対応する。成り立たなければ、どの命題にも対応しない
  証拠が添えられている。そのような証拠には検査する証明目標が無く、現在の仕様との対応を確かめ
  られない。該当する証拠は報告書の「どの命題にも対応しない証拠」に並ぶ。 -/
  | evidenceMatched
  /-- 意味: 実装の版のコンパイル成果物と実行設定が読め、依存閉包が検査済みで、記録された
  識別子と一致する。依存閉包の検査は、与えられた並びが対象テーブルから到達できるノードの全体と
  ちょうど一致すること（`Dependency.checkClosure_reachable`）を含む。さらに、閉包の各ノードの
  解決済みのクエリが読むテーブルが、そのノードの宣言された依存先であること
  （`verify_reads_declared`）を含む。 -/
  | implementation
  /-- 意味: 実行設定が対応範囲内である（意味論の版、不可分な書込み、SQL の方言、実行エンジン、
  ノードの種類）。 -/
  | environment
  /-- 意味: 依存閉包の全体が翻訳できる。 -/
  | support
  /-- 意味: 命題の文が対象テーブルの列の型に合い、前提がすべて定義されている。 -/
  | types
  /-- 意味: 仕様に命題が 1 つ以上ある。成り立たなければ、検証する命題が無いので、成立としない。 -/
  | nonempty
  /-- 意味: 仕様のどの命題も証明済みで、確認済みの反例も前提の矛盾も出されていない。 -/
  | obligations
  deriving DecidableEq, Repr

/-- Every condition of the requirement verification, with its value, in the order that
decides the exit class.

意味: 要件検証の条件すべてと、それぞれが成り立つかどうかの一覧。証拠に矛盾が無いことの条件、
入力が使えるかの条件（仕様、対象、入力の仕様との一致、来歴、証拠と命題の対応、実装の版）、対応
範囲の条件（実行環境、依存閉包）、文と対象テーブルの整合の条件、証明についての条件（命題が
1 つ以上あること、すべて証明済みであること）の順に並ぶ。

例: 12 個の条件のうち「来歴」だけが不成立、という一覧。 -/
def verifyConditions (c : Checkers) (r : Request) : List (VerifyCondition × Bool) :=
  [(.evidenceConsistent, evidenceConsistentOk c r),
   (.wellFormed, decide r.spec.WellFormed), (.target, r.spec.target == r.target),
   (.specification, c.spec r.spec.specDigest r.target == some r.spec),
   (.bindings, bindingsOk r), (.evidenceMatched, evidenceMatchedOk r),
   (.implementation, identityOk c r.spec.target r.impl.version r.closureOrder),
   (.environment, environmentOk c r.impl.version r.closureOrder),
   (.support, closureStatus c r.impl.version == .supported), (.types, typesOk c r),
   (.nonempty, !r.spec.propositions.isEmpty),
   (.obligations, obligationsOk c r)]

/-- The verification is established exactly when every listed condition holds. The
condition `evidenceConsistent` is implied by `obligations`
(`obligationsOk_evidenceConsistent`), so listing it — first — changes nothing about when
the verification is established.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem verify_eq_conditions (c : Checkers) (r : Request) :
    verify c r = (verifyConditions c r).all (·.2) := by
  simp only [verify, verifyConditions, versionOk_split, List.all_cons, List.all_nil,
    Bool.and_true]
  rw [obligationsOk_split c r]
  cases decide r.spec.WellFormed <;> cases (r.spec.target == r.target) <;>
    cases (c.spec r.spec.specDigest r.target == some r.spec) <;>
    cases (!r.spec.propositions.isEmpty) <;> cases bindingsOk r <;>
    cases evidenceMatchedOk r <;>
    cases identityOk c r.spec.target r.impl.version r.closureOrder <;>
    cases environmentOk c r.impl.version r.closureOrder <;>
    cases (closureStatus c r.impl.version == .supported) <;> cases typesOk c r <;>
    cases evidenceConsistentOk c r <;> cases obligationsOk c r <;> rfl

/-- 意味: 条件が成り立たないときの終了の大分類。証拠に矛盾が無いことの条件は「処理エラー」、
仕様・対象・入力の仕様との一致・来歴・証拠と命題の対応・実装の版・型の条件は「入力が使えない」、
実行環境と依存閉包の対応の条件は「対応範囲外」、命題の有無と証明の条件は「成立しない」。

例: 条件「来歴」が成り立たないときの大分類は「入力が使えない」。条件「証拠に矛盾が無い」が
成り立たないときは「処理エラー」。 -/
def VerifyCondition.exitClass : VerifyCondition → ExitClass
  | .wellFormed | .target | .specification | .bindings | .evidenceMatched | .implementation
  | .types => .unusableInput
  | .environment | .support => .unsupported
  | .evidenceConsistent => .failure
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
  specification text, and every piece of it is declared for a proposition of that
  specification.

  意味: 検証の条件を三つの観点に分けたうちの「来歴」。証拠が、今回のツールの版と今回の
  仕様の本文に対して作られたものであり、どれも仕様の命題のどれかに対応することを表す。 -/
  | provenance
  /-- Every proposition has an accepted proof without conflict.

  意味: 検証の条件を三つの観点に分けたうちの「形式証明」。仕様の命題すべてに、矛盾のない
  受理済みの証明があることを表す。 -/
  | proof
  deriving DecidableEq, Repr

/-- 意味: 検証の条件それぞれが、三つの観点（整合・来歴・形式証明）のどれに属するかの対応。

例: 条件「来歴」と条件「証拠と命題の対応」は観点「来歴」に、条件「型」は観点「整合」に属する。 -/
def VerifyCondition.aspect : VerifyCondition → Aspect
  | .bindings | .evidenceMatched => .provenance
  | .evidenceConsistent | .obligations => .proof
  | .wellFormed | .target | .specification | .nonempty | .implementation | .environment
  | .support | .types => .consistency

/-! ## Propositions of the specification: result per proposition -/

/-- One piece of evidence for a proposition, as reported.

意味: 検証報告書の中で、一つの命題に対して提出された証拠一件を表す行。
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

* その命題の検査が形式化された意味論の中で行えないなら（`propositionPrecheck`）、どんな証拠が
  あっても「未証明」。理由は、実行環境か依存閉包が対応範囲外なら「対応範囲外」、実装の版の入力が
  使えないか命題の文が対象テーブルに合わないなら「入力が使えない」。
* 判定「証明済み」の証明があり、確認済みの反例も仮定の矛盾も無ければ「証明済み」。
* 判定「証明済み」の証明があるのに、確認済みの反例または仮定の矛盾もあれば「未証明」（理由: 証拠の
  食い違い）。
* 判定「証明済み」の証明は無いが、検査と監査を通り明示された前提だけを使う証明（充足可能性の
  証人が無いもの、明示された前提の矛盾が示されているもの。`HasCheckedProof`）があり、確認済みの
  反例もあれば「未証明」（理由: 証拠の食い違い）。充足可能性の証人の有無によらず、証明と反例の
  両方があることは検証の仕組みの異常であり、反例の側を結果にしない。
* 検査と監査を通り明示された前提だけを使う証明が無く、確認済みの反例があれば「反例あり」。
* 証拠が一件も無ければ「未証明」（理由: 証拠なし）。
* それ以外は「未証明」で、理由は出された証拠それぞれの判定から決まる理由を並べたもの。

例: 要件の事後条件に証明が一件だけ提出され、それが受理されたなら、結果は「証明済み」で
理由は無い。時間切れの証拠が一件だけなら、結果は「未証明」で理由は「不明」。更新方式に意味が
定められていない（例: `insert_overwrite`）増分更新のノードを含むパイプラインなら、証明が提出
されていても「未証明」で、理由は「対応範囲外」。増分更新の宣言に不整合がある（増分クエリが
自分のテーブルを読むのに依存グラフにその参照が無い、キーの無い「キーによる更新と追加」など）
なら、定義と依存の照合に通らないので、理由は「入力が使えない」。 -/
def rowOutcome (c : Checkers) (r : Request) (p : PropSpec) : Result × List NotProvedReason :=
  match propositionPrecheck c r p with
  | some x => (.notProved, [x])
  | none =>
    if HasVerdict c r p .proved then
      if HasVerdict c r p .refuted ∨ HasVerdict c r p .invalidAssumptions
      then (.notProved, [.conflictingEvidence]) else (.proved, [])
    else if HasVerdict c r p .refuted then
      if HasCheckedProof c r p then (.notProved, [.conflictingEvidence]) else (.refuted, [])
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
theorem rowResult_proved_precheck (c : Checkers) (r : Request) (p : PropSpec) :
    rowResult c r p = .proved ↔
      propositionPrecheck c r p = none ∧ HasVerdict c r p .proved ∧ ¬ HasVerdict c r p .refuted ∧
        ¬ HasVerdict c r p .invalidAssumptions := by
  unfold rowResult rowOutcome
  cases hg : propositionPrecheck c r p with
  | some x => simp
  | none =>
    by_cases hp : HasVerdict c r p .proved <;>
      by_cases hr : HasVerdict c r p .refuted <;>
      by_cases hi : HasVerdict c r p .invalidAssumptions <;>
      by_cases hcp : HasCheckedProof c r p <;>
      by_cases he : (attemptsOf r p).isEmpty = true <;> simp [hp, hr, hi, hcp, he]

/-- 変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 結果を出す対象の、要件の命題。例: 要件の事後条件「売上金額は負にならない」 -/
theorem rowResult_refuted_precheck (c : Checkers) (r : Request) (p : PropSpec) :
    rowResult c r p = .refuted ↔
      propositionPrecheck c r p = none ∧ HasVerdict c r p .refuted ∧ ¬ HasCheckedProof c r p := by
  have hpc := hasVerdict_proved_checkedProof c r p
  unfold rowResult rowOutcome
  cases hg : propositionPrecheck c r p with
  | some x => simp
  | none =>
    by_cases hp : HasVerdict c r p .proved <;>
      by_cases hr : HasVerdict c r p .refuted <;>
      by_cases hi : HasVerdict c r p .invalidAssumptions <;>
      by_cases hcp : HasCheckedProof c r p <;>
      by_cases he : (attemptsOf r p).isEmpty = true <;> simp [hp, hr, hi, hcp, he]
    all_goals exact absurd (hpc hp) hcp

/-- **「反例あり」と報告された命題には、判定「証明済み」の証拠は無い。** 検査と監査を通り明示
された前提だけを使う証明が無いという条件は、判定「証明済み」の証拠が無いという条件を含む。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 結果が「反例あり」と報告された、要件の命題。例: 要件の事後条件「売上金額は負にならない」 -/
theorem rowResult_refuted_not_proved (c : Checkers) (r : Request) (p : PropSpec)
    (h : rowResult c r p = .refuted) : ¬ HasVerdict c r p .proved :=
  fun hp => ((rowResult_refuted_precheck c r p).1 h).2.2 (hasVerdict_proved_checkedProof c r p hp)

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
  rw [rowResult_proved_precheck, propositionPrecheck_none_iff, provedNoConflict_hasVerdict, and_assoc,
    and_assoc]

/-- **「反例あり」と報告されるのは、その命題の検査が形式化された意味論の中で行われ、確認済みの
反例があり、検査と監査を通り明示された前提だけを使う証明が無いとき、かつそのときに限る。** 実装の
版が検査済みでない、対応範囲外である、命題の文が定義されていない、といった場合に「反例あり」とは
報告されない。充足可能性の証人の無い証明や、明示された前提の矛盾が示された証明であっても、検査と
監査を通り明示された前提だけを使うものが出されていれば、「反例あり」とは報告されない（証拠の矛盾
として扱う。`HasConflict`）。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 結果を出す対象の、要件の命題。例: 要件の事後条件「売上金額は負にならない」 -/
theorem rowResult_refuted_iff (c : Checkers) (r : Request) (p : PropSpec) :
    rowResult c r p = .refuted ↔
      VersionValid c r.spec.target r.impl.version r.closureOrder ∧
      closureStatus c r.impl.version = .supported ∧ ReqTypeValid c r p ∧
      HasVerdict c r p .refuted ∧ ¬ HasCheckedProof c r p := by
  rw [rowResult_refuted_precheck, propositionPrecheck_none_iff, and_assoc, and_assoc]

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
  obtain ⟨hpre, ⟨e, _, _, hv⟩, _⟩ := (rowResult_refuted_precheck c r p).1 h
  exact refuted_semantics E c hc hpre hv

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
  cases hg : propositionPrecheck c r p with
  | some x => rfl
  | none => by_cases he : (attemptsOf r p).isEmpty = true <;> simp [hnp, hnr, he]

/-- **検査が形式化された意味論の中で行えない命題は「未証明」で、理由はその行えない理由
ただ一つである。** どんな証拠が出されていても、証明済みにも反例ありにもならない。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 結果を出す対象の、要件の命題。例: 要件の事後条件「売上金額は負にならない」
* `x` — 検査が行えない理由。例: 「対応範囲外」 -/
theorem rowOutcome_prechecked (c : Checkers) (r : Request) (p : PropSpec) (x : NotProvedReason)
    (h : propositionPrecheck c r p = some x) :
    rowResult c r p = .notProved ∧ rowReasons c r p = [x] := by
  simp [rowResult, rowReasons, rowOutcome, h]

/-- **実行環境か依存閉包が対応範囲外なら、どの命題も「未証明」で、理由は「対応範囲外」である。**
実装の版の入力は使えるが、書込みが不可分でない、対応していない種別のノードがある、方言や
エンジンが違う、依存閉包が翻訳できない（意味の定められていない更新方式の増分更新のノードが
ある場合を含む）、のいずれかの場合である。どんな証拠が出されていても、証明済みにも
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
  refine rowOutcome_prechecked c r p _ ?_
  unfold propositionPrecheck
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
  rowOutcome_prechecked c r p _ (by simp [propositionPrecheck, hid])

/-- **未証明の結果には必ず理由があり、理由があるのは未証明の結果だけである。**

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 結果を出す対象の、要件の命題。例: 要件 REQ-SALES-01 の事後条件「売上金額は負にならない」 -/
theorem rowReasons_nil_iff (c : Checkers) (r : Request) (p : PropSpec) :
    rowReasons c r p = [] ↔ rowResult c r p ≠ .notProved := by
  unfold rowReasons rowResult rowOutcome
  cases hg : propositionPrecheck c r p with
  | some x => simp
  | none =>
  by_cases hp : HasVerdict c r p .proved <;>
    by_cases hr : HasVerdict c r p .refuted <;>
    by_cases hi : HasVerdict c r p .invalidAssumptions <;>
    by_cases hcp : HasCheckedProof c r p <;>
    by_cases he : (attemptsOf r p).isEmpty = true <;> simp [hp, hr, hi, hcp, he]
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
      propositionPrecheck c r p = none ∧ ∀ e ∈ r.evidence, e.key ≠ p.key := by
  have hemp : (attemptsOf r p).isEmpty = true ↔ ∀ e ∈ r.evidence, e.key ≠ p.key := by
    simp [attemptsOf, List.isEmpty_iff, List.filter_eq_nil_iff]
  have hnone : (∀ e ∈ r.evidence, e.key ≠ p.key) → ∀ v, ¬ HasVerdict c r p v :=
    fun h v ⟨e, he, hk, _⟩ => h e he hk
  have hreason : ∀ e : ProofEvidence,
      (evidenceVerdict c r.spec r.impl.version p e).reason ≠ some .noEvidence :=
    fun e => (Verdict.reason_of_evidence _).1
  unfold rowReasons rowOutcome
  cases hg : propositionPrecheck c r p with
  | none =>
    by_cases he : (attemptsOf r p).isEmpty = true
    · have hall := hemp.1 he
      simpa [he, hnone hall] using hall
    · have hall : ¬ ∀ e ∈ r.evidence, e.key ≠ p.key := fun h => he (hemp.2 h)
      by_cases hp : HasVerdict c r p .proved <;>
        by_cases hr : HasVerdict c r p .refuted <;>
        by_cases hi : HasVerdict c r p .invalidAssumptions <;>
        by_cases hcp : HasCheckedProof c r p <;>
        simp [hp, hr, hi, hcp, he, hall, hreason]
  | some x => rcases propositionPrecheck_some c r p x hg with rfl | rfl <;> simp

/-- **「証拠の食い違い」が理由に挙がるのは、検査と監査を通り明示された前提だけを使う証明と確認
済みの反例の両方が出されているとき（証拠の矛盾）、または判定「証明済み」の証明と仮定の矛盾の両方が
出されているとき、かつそのときに限る**（その命題の検査は形式化された意味論の中で行える）。前者は
検証の仕組みの異常で、検証は「処理エラー」（終了コード 5）で終わる（`exit_failure_iff`）。後者は
そうではなく、命題が未証明であるにとどまる（`assumption_contradiction_not_conflict`）。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 理由を出す対象の、要件の命題。例: 要件 REQ-SALES-01 の事後条件「売上金額は負にならない」 -/
theorem rowReasons_conflicting_iff (c : Checkers) (r : Request) (p : PropSpec) :
    .conflictingEvidence ∈ rowReasons c r p ↔
      HasConflict c r p ∨
        (propositionPrecheck c r p = none ∧ HasVerdict c r p .proved ∧
          HasVerdict c r p .invalidAssumptions) := by
  have hpc := hasVerdict_proved_checkedProof c r p
  have hreason : ∀ e : ProofEvidence,
      (evidenceVerdict c r.spec r.impl.version p e).reason ≠ some .conflictingEvidence :=
    fun e => (Verdict.reason_of_evidence _).2.1
  unfold HasConflict rowReasons rowOutcome
  cases hg : propositionPrecheck c r p with
  | some x => rcases propositionPrecheck_some c r p x hg with rfl | rfl <;> simp
  | none =>
    by_cases hp : HasVerdict c r p .proved <;>
      by_cases hr : HasVerdict c r p .refuted <;>
      by_cases hi : HasVerdict c r p .invalidAssumptions <;>
      by_cases hcp : HasCheckedProof c r p <;>
      by_cases he : (attemptsOf r p).isEmpty = true <;> simp [hp, hr, hi, hcp, he, hreason]
    all_goals exact absurd (hpc hp) hcp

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

/-! ### Conflicting evidence: the diagnostics -/

/-- 意味: 証拠の矛盾の診断一件。対象の命題（識別、文、明示された前提）と、食い違っている証拠
（検査と監査を通り明示された前提だけを使う証明の行と、確認済みの反例の行）を持つ。どちらが
正しいかは述べない。証明の行には、充足可能性の証人の無いもの（判定「不明」）や、明示された前提の
矛盾が示されたもの（判定「前提が矛盾」）も含まれる。

例: 要件 REQ-SALES-01 の事後条件について、検査を通った証明一件と、確認済みの反例一件。 -/
structure Conflict where
  /-- 意味: 対象の命題の識別（要件 ID と保証の種類の組）。 -/
  key : String × ObligationKind
  /-- 意味: 対象の命題の文を指す識別子。 -/
  statement : Digest
  /-- 意味: 対象の命題に対して仕様が明示している前提の一覧。証明も反例も、この前提のもとでの
  ものである。 -/
  assumptions : AssumptionSet
  /-- 意味: その命題に出された証拠のうち、検査と監査を通り明示された前提だけを使う証明の行
  （`Observation.checkedProof`）。判定は「証明済み」「不明」「前提が矛盾」のどれかである。 -/
  proofs : List AttemptRow
  /-- 意味: その命題に出された証拠のうち、判定が「反証」のものの行。 -/
  counterexamples : List AttemptRow
  deriving DecidableEq, Repr

/-- 意味: 報告書の命題の行から読み取る、証拠の矛盾の診断。その行の証拠に、検査と監査を通り明示
された前提だけを使う証明（検査器が確かめた事実から分かる。充足可能性の証人の有無は見ない）と、
判定が「反証」のものの両方があるときだけ、診断がある。行にある情報だけから決まる。

例: 証明済みの証拠一件と、時間切れの証拠一件だけの行には、診断は無い。充足可能性の証人の無い
証明一件と、確認済みの反例一件の行には、診断がある。 -/
def ObligationRow.conflict (row : ObligationRow) : Option Conflict :=
  if (row.attempts.filter (·.observation.checkedProof)).isEmpty ||
      (row.attempts.filter (·.verdict == .refuted)).isEmpty then none
  else some ⟨row.key, row.statement, row.assumptions,
    row.attempts.filter (·.observation.checkedProof),
    row.attempts.filter (·.verdict == .refuted)⟩

/-- 変数:
* `c` — 信頼する検査器一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 要件の命題。例: 要件 REQ-SALES-01 の事後条件
* `v` — 判定「証明済み」または「反証」。例: 「証明済み」
* `a` — その命題の行に載る証拠の行。例: 検査を通った証明の行 -/
theorem attempt_decisive_iff (c : Checkers) (r : Request) (p : PropSpec) (v : Verdict)
    (hv : v = .proved ∨ v = .refuted) :
    (∃ a ∈ (obligationRow c r p).attempts, a.verdict = v) ↔
      propositionPrecheck c r p = none ∧ HasVerdict c r p v := by
  constructor
  · rintro ⟨a, ha, hav⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    obtain ⟨hev, hk⟩ := List.mem_filter.1 he
    have hreq : requirementVerdict c r p e = v := hav
    obtain ⟨hg, heq⟩ := requirementVerdict_decisive c r p e (by
      rcases hv with rfl | rfl
      · exact Or.inl hreq
      · exact Or.inr hreq)
    exact ⟨hg, e, hev, by simpa using hk, by rw [← heq]; exact hreq⟩
  · rintro ⟨hg, e, hev, hk, hve⟩
    refine ⟨attemptRow c r p e, List.mem_map.2 ⟨e, List.mem_filter.2 ⟨hev, by simpa using hk⟩, rfl⟩, ?_⟩
    show requirementVerdict c r p e = v
    rw [requirementVerdict_checked c r p e hg]
    exact hve

/-- **命題の行に、検査と監査を通り明示された前提だけを使う証明の行があるのは、その命題にそのような
証明が出されているとき、かつそのときに限る。**

変数:
* `c` — 信頼する検査器一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 要件の命題。例: 要件 REQ-SALES-01 の事後条件
* `a` — その命題の行に載る証拠の行。例: 検査を通った証明の行 -/
theorem attempt_checkedProof_iff (c : Checkers) (r : Request) (p : PropSpec) :
    (∃ a ∈ (obligationRow c r p).attempts, a.observation.checkedProof = true) ↔
      HasCheckedProof c r p := by
  constructor
  · rintro ⟨a, ha, hav⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    obtain ⟨hev, hk⟩ := List.mem_filter.1 he
    exact ⟨e, hev, by simpa using hk, hav⟩
  · rintro ⟨e, hev, hk, hve⟩
    exact ⟨attemptRow c r p e,
      List.mem_map.2 ⟨e, List.mem_filter.2 ⟨hev, by simpa using hk⟩, rfl⟩, hve⟩

/-- **命題の行に証拠の矛盾の診断があるのは、その命題について検査器の答えが矛盾しているとき、
かつそのときに限る。** 診断は、対象の命題の識別・文・明示された前提と、その命題に出された証拠の
うち、検査と監査を通り明示された前提だけを使う証明のすべて、判定が「反証」のものすべてを持つ。
どちらも空でない。

変数:
* `c` — 信頼する検査器一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 要件の命題。例: 要件 REQ-SALES-01 の事後条件
* `d` — その命題の行から読み取った、証拠の矛盾の診断。例: 証明一件と反例一件を持つ診断 -/
theorem rowConflict_iff (c : Checkers) (r : Request) (p : PropSpec) :
    (HasConflict c r p ↔ ∃ d, (obligationRow c r p).conflict = some d) ∧
    ∀ d, (obligationRow c r p).conflict = some d →
      d.key = p.key ∧ d.statement = p.statement ∧ d.assumptions = r.spec.statedFor p ∧
      d.proofs = (obligationRow c r p).attempts.filter (·.observation.checkedProof) ∧
      d.counterexamples = (obligationRow c r p).attempts.filter (·.verdict == .refuted) ∧
      d.proofs ≠ [] ∧ d.counterexamples ≠ [] := by
  have hp : (obligationRow c r p).attempts.filter (·.observation.checkedProof) ≠ [] ↔
      HasCheckedProof c r p := by
    rw [← attempt_checkedProof_iff c r p, ne_eq, List.filter_eq_nil_iff]
    simp
  have hr : (obligationRow c r p).attempts.filter (·.verdict == .refuted) ≠ [] ↔
      propositionPrecheck c r p = none ∧ HasVerdict c r p .refuted := by
    rw [← attempt_decisive_iff c r p .refuted (Or.inr rfl), ne_eq, List.filter_eq_nil_iff]
    simp
  have hcond : (((obligationRow c r p).attempts.filter (·.observation.checkedProof)).isEmpty ||
      ((obligationRow c r p).attempts.filter (·.verdict == .refuted)).isEmpty) = true ↔
      ¬ HasConflict c r p := by
    rw [Bool.or_eq_true, List.isEmpty_iff, List.isEmpty_iff]
    unfold HasConflict
    constructor
    · rintro (h | h) ⟨hg, h1, h2⟩
      · exact hp.2 h1 h
      · exact hr.2 ⟨hg, h2⟩ h
    · intro hn
      by_cases h1 : (obligationRow c r p).attempts.filter (·.observation.checkedProof) = []
      · exact Or.inl h1
      · by_cases h2 : (obligationRow c r p).attempts.filter (·.verdict == .refuted) = []
        · exact Or.inr h2
        · exact absurd ⟨(hr.1 h2).1, hp.1 h1, (hr.1 h2).2⟩ hn
  unfold ObligationRow.conflict
  by_cases hb : (((obligationRow c r p).attempts.filter (·.observation.checkedProof)).isEmpty ||
      ((obligationRow c r p).attempts.filter (·.verdict == .refuted)).isEmpty) = true
  · simp only [hb, ↓reduceIte]
    have hn := hcond.1 hb
    exact ⟨⟨fun h => absurd h hn, fun ⟨d, hd⟩ => by cases hd⟩, fun d hd => by cases hd⟩
  · simp only [hb]
    have hc : HasConflict c r p := Classical.not_not.1 fun hn => hb (hcond.2 hn)
    have h1 := hp.2 hc.2.1
    have h2 := hr.2 ⟨hc.1, hc.2.2⟩
    refine ⟨⟨fun _ => ⟨_, rfl⟩, fun _ => hc⟩, fun d hd => ?_⟩
    cases hd
    exact ⟨rfl, rfl, rfl, rfl, rfl, h1, h2⟩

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
（対応する命題が無いので、検査する証明目標が無い）。このような証拠が一件でもあれば、条件「証拠と
命題の対応」が成り立たず、検証は成立しない。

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

/-- **どの命題にも対応しない証拠の一覧が空であるのは、証拠がどれも仕様の命題のどれかに対応する
とき、かつそのときに限る。** 一覧は、条件「証拠と命題の対応」が成り立たない理由の診断である。

変数:
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem unmatched_nil_iff (r : Request) : unmatchedEvidence r = [] ↔ EvidenceMatched r := by
  simp only [unmatchedEvidence, List.map_eq_nil_iff, List.filter_eq_nil_iff, EvidenceMatched]
  constructor
  · intro h e he
    have := h e he
    simpa using this
  · intro h e he
    obtain ⟨p, hp, hk⟩ := h e he
    simpa using ⟨p, hp, hk⟩

/-! ### Evidence that was not used: declared for another goal -/

/-- 意味: 証拠が検査に使われなかった理由。証拠が申告する証明目標が、現在の仕様と実装の版から今回
生成した証明目標と違うとき、その違い方を表す。

例: 一つ前の実装の版について作られた証明は「別の実装の版」。 -/
inductive UnusedReason where
  /-- 意味: 証拠が申告する証明目標が、検証している実装の版とは別の実装の版についてのものである。 -/
  | otherImplementation
  /-- 意味: 証拠が申告する証明目標が、実装の版は同じだが、今回生成した証明目標と違う（命題の文、
  保証の種類、対象テーブル、前提のどれかが違う）。 -/
  | otherGoal
  deriving DecidableEq, Repr

/-- 意味: 証拠 `e` が申告する証明目標が、命題 `p` について現在の仕様 `s` と実装の版 `v` から今回
生成した証明目標と違うかどうかを調べ、違うならその理由を返す。証明は、証明が使った前提について
生成した目標と比べる。反例は、明示された前提について生成した目標と比べる。時間切れなどの申告は
証明目標を使わないので、ここでは「違わない」（結果なし）とする。違う証拠は、現在の実装についての
証明や反例としては使われない（`unused_error`）。

例: 実装の版 v11 の証明目標を申告した証明を、実装の版 v12 の検証に添えると「別の実装の版」。 -/
def declaredGoalMismatch (s : SpecIdentity) (v : VersionIdentity) (p : PropSpec)
    (e : ProofEvidence) : Option UnusedReason :=
  match e.artifact with
  | .proof _ used =>
    if e.goal = genGoal s v p used then none
    else if e.goal.impl = v then some .otherGoal else some .otherImplementation
  | .counterexample _ =>
    if e.goal = genGoal s v p (s.statedFor p) then none
    else if e.goal.impl = v then some .otherGoal else some .otherImplementation
  | _ => none

/-- **申告する証明目標が今回生成した証明目標と違う証拠の判定は「エラー」である。** そのような証拠は、
別の実装の版についてのものであっても、現在の実装についての証明（証明済み）にも、反例（反証）にも、
証拠の矛盾を作る「検査と監査を通った証明」にもならない。検査器の答えにも、充足可能性の証人にも
依らない。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `s` — 検証する現在の仕様の識別情報。例: sales_daily の現在の仕様
* `v` — 検証する実装の版。例: 実装の版 v12
* `p` — 要件の命題 1 つ。例: 「売上金額は負にならない」という命題
* `e` — その命題についての証拠 1 件。例: 実装の版 v11 の証明目標を申告した証明
* `x` — 使われなかった理由。例: 「別の実装の版」 -/
theorem unused_error (c : Checkers) (s : SpecIdentity) (v : VersionIdentity) (p : PropSpec)
    (e : ProofEvidence) (x : UnusedReason) (h : declaredGoalMismatch s v p e = some x) :
    evidenceVerdict c s v p e = .error ∧ checkedProof c s v p e = false := by
  unfold declaredGoalMismatch at h
  unfold evidenceVerdict checkedProof
  cases ha : e.artifact with
  | proof prf used =>
    rw [ha] at h
    by_cases hg : e.goal = genGoal s v p used
    · simp [hg] at h
    · simp [observeWith, hg, classify, Observation.checkedProof]
  | counterexample w =>
    rw [ha] at h
    by_cases hg : e.goal = genGoal s v p (s.statedFor p)
    · simp [hg] at h
    · simp [observeWith, hg, classify, Observation.checkedProof]
  | timeout | exhausted | unsupported | toolFailure => rw [ha] at h; cases h

/-- 意味: 検証報告書の中で、検査に使われなかった証拠一件を表す行。仕様の命題に対応するが、申告
する証明目標が、現在の仕様と実装の版から今回生成した証明目標と違う証拠である。どの命題のものか、
使われなかった理由、申告された証明目標、来歴、証拠そのものを持つ。このような証拠は命題の結果を
変えず、検証の成立も妨げない。命題の行にも判定「エラー」の証拠として現れる。

例: 要件 REQ-SALES-01 の事後条件に対する、実装の版 v11 の証明目標を申告した証明一件（理由: 別の
実装の版）。 -/
structure UnusedEvidence where
  /-- 意味: この証拠が対応する命題の識別（要件 ID と保証の種類の組）。 -/
  key : String × ObligationKind
  /-- 意味: 使われなかった理由（別の実装の版、または別の証明目標）。 -/
  reason : UnusedReason
  /-- 意味: この証拠が申告している証明目標。どの実装の版・どの文・どの前提についての証拠かが
  分かる。 -/
  declared : Goal
  /-- 意味: この証拠の来歴。どのツールの版と、どの仕様の本文に対して作られた証拠かの記録。 -/
  binding : EvidenceBinding
  /-- 意味: この証拠の来歴が、今回の実行のものと一致するかどうか。 -/
  provenanceCurrent : Bool
  /-- 意味: 提出された証拠そのもの（証明や反例などの成果物）。 -/
  artifact : Artifact
  deriving DecidableEq, Repr

/-- 意味: 依頼に添えられた証拠のうち、仕様の命題に対応するが、申告する証明目標が今回生成した証明
目標と違うために使われなかったものの一覧。命題の順、提出された順に並ぶ。

例: 仕様の命題 REQ-SALES-01 の事後条件に、実装の版 v12 についての証明と、実装の版 v11 についての
証明が添えられていれば、後者の一件。 -/
def unusedEvidence (r : Request) : List UnusedEvidence :=
  r.spec.propositions.flatMap fun p =>
    (attemptsOf r p).filterMap fun e =>
      (declaredGoalMismatch r.spec r.impl.version p e).map fun x =>
        ⟨p.key, x, e.goal, e.binding, e.binding == genBinding r.spec r.impl, e.artifact⟩

/-- **使われなかった証拠として並ぶのは、仕様の命題に対応し、申告する証明目標が今回生成した証明
目標と違う証拠だけである。** その証拠の判定は「エラー」であり、現在の実装についての証明としても
反例としても数えられていない。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `u` — 使われなかった証拠として並んだ行の一つ。例: 実装の版 v11 の証明目標を申告した証明の行
* `p` — その証拠が対応する仕様の命題。例: 要件 REQ-SALES-01 の事後条件
* `e` — その行のもとになった、依頼に添えられた証拠。例: 実装の版 v11 の証明目標を申告した証明 -/
theorem unused_sound (c : Checkers) (r : Request) (u : UnusedEvidence)
    (hu : u ∈ unusedEvidence r) :
    ∃ p ∈ r.spec.propositions, ∃ e ∈ r.evidence, e.key = p.key ∧ u.key = p.key ∧
      u.artifact = e.artifact ∧ u.declared = e.goal ∧ u.binding = e.binding ∧
      declaredGoalMismatch r.spec r.impl.version p e = some u.reason ∧
      evidenceVerdict c r.spec r.impl.version p e = .error ∧
      checkedProof c r.spec r.impl.version p e = false := by
  simp only [unusedEvidence, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at hu
  obtain ⟨p, hp, e, he, x, hx, rfl⟩ := hu
  obtain ⟨hev, hk⟩ := List.mem_filter.1 he
  exact ⟨p, hp, e, hev, by simpa using hk, rfl, rfl, rfl, rfl, hx,
    unused_error c r.spec r.impl.version p e x hx⟩

/-- **申告する証明目標が今回生成した証明目標と違う証拠は、使われなかった証拠の一覧に、理由と
ともに並ぶ。**

変数:
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題。例: 要件 REQ-SALES-01 の事後条件
* `e` — 依頼に添えられた、その命題への証拠。例: 実装の版 v11 の証明目標を申告した証明
* `x` — 使われなかった理由。例: 「別の実装の版」
* `u` — 一覧に並ぶ行。例: その証明の行 -/
theorem unused_listed (r : Request) (p : PropSpec) (hp : p ∈ r.spec.propositions)
    (e : ProofEvidence) (he : e ∈ r.evidence) (hk : e.key = p.key) (x : UnusedReason)
    (hx : declaredGoalMismatch r.spec r.impl.version p e = some x) :
    ∃ u ∈ unusedEvidence r, u.key = e.key ∧ u.reason = x ∧ u.artifact = e.artifact ∧
      u.declared = e.goal ∧ u.binding = e.binding := by
  refine ⟨⟨p.key, x, e.goal, e.binding, e.binding == genBinding r.spec r.impl, e.artifact⟩, ?_,
    hk.symm, rfl, rfl, rfl, rfl⟩
  simp only [unusedEvidence, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff]
  exact ⟨p, hp, e, List.mem_filter.2 ⟨he, by simpa using hk⟩, x, hx, rfl⟩

/-! ## Support: the nodes of the closure -/

inductive NodeSupport where
  /-- 意味: このノードの定義は形式化の範囲内にある（解決でき、更新方式に意味が定められており、
  どのクエリも順序に依存せず、呼び出す関数はすべて登録簿に使える項目がある）。 -/
  | supported
  /-- The compiled definition of the node does not resolve.

  意味: このノードのコンパイル済みの定義を解決できない（構文や参照を解釈できない）ため、範囲外。 -/
  | unresolved
  /-- ORDER BY or LIMIT: no formal semantics.

  意味: このノードのクエリ（作成のクエリまたは増分クエリ）が ORDER BY や LIMIT のように行の
  順序に依存し、形式的な意味を与えられないため、範囲外。 -/
  | orderDependent
  /-- The calls — function, `SAFE.` flag and resolved signature — without a usable
  registry entry.

  意味: このノードのクエリが、関数の登録簿に使える項目のない関数呼び出しを含むため、範囲外。
  該当する呼び出し（関数と、解決された引数・戻り値の型）の一覧 `calls` を持つ。
  例: 登録簿に項目のない `REGEXP_EXTRACT(STRING, STRING)` の呼び出し。 -/
  | unsupportedCalls (calls : List (FnRef × Signature))
  /-- The update method of the incremental node has no formal meaning; `method` is the
  name the artifact gives it.

  意味: この増分更新のノードの更新方式に意味が定められていない（追加、キーによる更新と追加の
  どちらでもない）ため、範囲外。成果物に書かれている方式の名前 `method` を持つ。
  例: `insert_overwrite`。 -/
  | unsupportedUpdate (method : String)
  deriving DecidableEq, Repr

/-- 意味: パイプラインのノード一つ（コンパイル済みの定義）が形式化の範囲内かどうか、範囲外なら
その理由を決める関数。定義を解決できなければ「未解決」、更新方式に意味が定められていなければ
その方式の名前、どれかのクエリが行の順序に依存すれば「順序依存」、登録簿に使える項目のない
関数呼び出しがあればその一覧、どれでもなければ「対応」。

例: `SELECT ... ORDER BY amount LIMIT 10` を含むノードは「順序依存」。更新方式が
`insert_overwrite` の増分更新のノードは「更新方式が対応範囲外（insert_overwrite）」。 -/
def nodeSupport (c : Checkers) (sql : Digest) : NodeSupport :=
  match c.resolve sql with
  | none => .unresolved
  | some P =>
    match P.unsupportedMethod with
    | some name => .unsupportedUpdate name
    | none =>
      if ∀ q ∈ P.queries, q.OrderFree then
        match (P.queries.flatMap (·.calls)).filter fun x => (c.registry.entry x.1 x.2).isNone with
        | [] => .supported
        | x :: xs => .unsupportedCalls (x :: xs)
      else .orderDependent

/-- A node definition lowers exactly if every one of its queries does. -/
theorem lowerP_isSome_iff (g : Registry) (P : NodeProgram Query) :
    (lowerP g P).isSome = true ↔ ∀ q ∈ P.queries, (lowerQ g q).isSome = true := by
  constructor
  · intro h q hq
    obtain ⟨P', hP'⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨p, hp⟩ := NodeProgram.mapM_queries hP' q hq
    simp [hp]
  · intro h
    cases hl : lowerP g P with
    | some _ => rfl
    | none =>
      obtain ⟨q, hq, hn⟩ := NodeProgram.mapM_none hl
      have := h q hq
      rw [hn] at this
      cases this

/-- **The classification is total and exact**: a node is reported as supported exactly
when its definition resolves, its update method has a formal meaning, and every one of
its queries lowers.

変数:
* `c` — 信頼する検査器一式（SQL の解決と関数の登録簿を含む）。例: 製品に組み込まれた検査器
* `sql` — ノードのコンパイル済みの定義を指す識別子（ダイジェスト）。例: ノード stg_orders の定義のダイジェスト
* `P` — その定義を解決して得られたノードの定義。例: `SELECT order_id, amount FROM raw_orders` を解釈したクエリだけを持つ定義
-/
theorem nodeSupport_supported_iff (c : Checkers) (sql : Digest) :
    nodeSupport c sql = .supported ↔
      ∃ P, c.resolve sql = some P ∧ P.methodSupported = true ∧
        (lowerP c.registry P).isSome = true := by
  unfold nodeSupport
  cases hq : c.resolve sql with
  | none => simp
  | some P =>
    simp only [Option.some.injEq, exists_eq_left', lowerP_isSome_iff, lowerQ_isSome_iff,
      NodeProgram.methodSupported]
    cases hm : P.unsupportedMethod with
    | some name => simp
    | none =>
      simp only [Option.isNone_none, true_and]
      by_cases hof : ∀ q ∈ P.queries, q.OrderFree
      · rw [ite_eq_left hof]
        cases hf : (P.queries.flatMap (·.calls)).filter
            fun x => (c.registry.entry x.1 x.2).isNone with
        | nil =>
          simp only [true_iff]
          intro q hq'
          refine ⟨hof q hq', fun x hx => ?_⟩
          have hx' := List.filter_eq_nil_iff.1 hf x (List.mem_flatMap.2 ⟨q, hq', hx⟩)
          cases he : c.registry.entry x.1 x.2 with
          | none => simp [he] at hx'
          | some _ => rfl
        | cons y ys =>
          simp only [reduceCtorEq, false_iff]
          intro hall
          have hy : y ∈ (P.queries.flatMap (·.calls)).filter
              fun x => (c.registry.entry x.1 x.2).isNone := by
            rw [hf]; exact List.mem_cons_self
          obtain ⟨hy1, hy2⟩ := List.mem_filter.1 hy
          obtain ⟨q, hq', hyq⟩ := List.mem_flatMap.1 hy1
          rw [Option.isNone_iff_eq_none] at hy2
          have := (hall q hq').2 y hyq
          rw [hy2] at this
          cases this
      · rw [ite_eq_right hof]
        simp only [reduceCtorEq, false_iff]
        exact fun hall => hof fun q hq' => (hall q hq').1

/-- The calls reported for a node are exactly the calls of its queries without a usable
entry.

変数:
* `c` — 信頼する検査器一式（SQL の解決と関数の登録簿を含む）。例: 製品に組み込まれた検査器
* `sql` — ノードのコンパイル済みの定義を指す識別子（ダイジェスト）。例: ノード stg_orders の定義のダイジェスト
* `calls` — そのノードについて「対応していない呼び出し」として報告された一覧。例: `REGEXP_EXTRACT(STRING, STRING)` の呼び出し一件
* `P` — その定義を解決して得られたノードの定義。例: `SELECT REGEXP_EXTRACT(code, '[0-9]+') FROM raw_orders` を解釈したクエリを持つ定義
* `q` — そのノードの定義に含まれるクエリ（作成のクエリまたは増分クエリ）。例: その作成のクエリ
* `x` — 任意の関数呼び出し（関数と、解決された引数・戻り値の型の組）。例: `REGEXP_EXTRACT(STRING, STRING)`
-/
theorem mem_unsupportedCalls (c : Checkers) (sql : Digest) (calls : List (FnRef × Signature))
    (h : nodeSupport c sql = .unsupportedCalls calls) :
    ∃ P, c.resolve sql = some P ∧ P.methodSupported = true ∧ (∀ q ∈ P.queries, q.OrderFree) ∧
      ∀ x, x ∈ calls ↔ (∃ q ∈ P.queries, x ∈ q.calls) ∧ c.registry.entry x.1 x.2 = none := by
  unfold nodeSupport at h
  cases hq : c.resolve sql with
  | none => simp [hq] at h
  | some P =>
    simp only [hq] at h
    cases hm : P.unsupportedMethod with
    | some name => simp [hm] at h
    | none =>
      simp only [hm] at h
      by_cases hof : ∀ q ∈ P.queries, q.OrderFree
      · rw [ite_eq_left hof] at h
        cases hf : (P.queries.flatMap (·.calls)).filter
            fun x => (c.registry.entry x.1 x.2).isNone with
        | nil => simp [hf] at h
        | cons y ys =>
          simp only [hf, NodeSupport.unsupportedCalls.injEq] at h
          refine ⟨P, rfl, by simp [NodeProgram.methodSupported, hm], hof, fun x => ?_⟩
          rw [← h, ← hf, List.mem_filter, Option.isNone_iff_eq_none, List.mem_flatMap]
      · rw [ite_eq_right hof] at h
        cases h

theorem nodeSupport_unresolved_iff (c : Checkers) (sql : Digest) :
    nodeSupport c sql = .unresolved ↔ c.resolve sql = none := by
  unfold nodeSupport
  cases c.resolve sql with
  | none => simp
  | some P =>
    simp only [reduceCtorEq, iff_false]
    split
    · simp
    · split
      · split <;> simp
      · simp

/-- A node is reported with an unsupported update method exactly when its definition
resolves and its update method has no formal meaning; the name is the one the artifact
gives.

変数:
* `c` — 信頼する検査器一式（SQL の解決と関数の登録簿を含む）。例: 製品に組み込まれた検査器
* `sql` — ノードのコンパイル済みの定義を指す識別子（ダイジェスト）。例: ノード sales_daily の定義のダイジェスト
* `name` — 成果物に書かれている更新方式の名前。例: "insert_overwrite"
* `P` — その定義を解決して得られたノードの定義。例: 更新方式が `insert_overwrite` の増分更新のノードの定義 -/
theorem nodeSupport_unsupportedUpdate_iff (c : Checkers) (sql : Digest) (name : String) :
    nodeSupport c sql = .unsupportedUpdate name ↔
      ∃ P, c.resolve sql = some P ∧ P.unsupportedMethod = some name := by
  unfold nodeSupport
  cases c.resolve sql with
  | none => simp
  | some P =>
    simp only [Option.some.injEq, exists_eq_left']
    cases hm : P.unsupportedMethod with
    | some name' => simp
    | none =>
      simp only [reduceCtorEq, iff_false]
      split
      · split <;> simp
      · simp

/-- 意味: 検証報告書の中で、パイプラインのノード一つを表す行。ノードの名前、コンパイル済みの
定義の識別子、形式化の範囲内かどうか（範囲外ならその理由）を持つ。

例: ノード `stg_orders` が ORDER BY を含むため「順序依存」と報告される行。 -/
structure NodeRow where
  name : String
  sql : Digest
  /-- 意味: このノードが形式化の範囲内かどうか。範囲外なら、未解決・順序依存・対応していない
  関数呼び出し・意味の定められていない更新方式のどれが理由か。 -/
  support : NodeSupport
  deriving DecidableEq, Repr

/-- 意味: 実装の版一つについて、最終テーブルが依存するすべてのノード（依存閉包）それぞれの行を
作る関数。

例: sales_daily が stg_orders と raw_orders に依存していれば、それらのノードごとに一行ずつ。 -/
def nodeRows (c : Checkers) (v : VersionIdentity) : List NodeRow :=
  v.closure.map fun nd => ⟨nd.1, nd.2, nodeSupport c nd.2⟩

theorem pipelineNodes_cons {α : Type} (resolve : Digest → Option α) (nd : String × Digest)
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

theorem pipelineNodes_none {α : Type} (resolve : Digest → Option α) :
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

theorem pipelineNodes_some {α : Type} (resolve : Digest → Option α) :
    ∀ (cl : List (String × Digest)) (ns : List (String × α)),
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

theorem lowerDag_none (g : Registry) :
    ∀ ns : List (String × NodeProgram Query), lowerDag g ns = none →
      ∃ np ∈ ns, lowerP g np.2 = none
  | [], h => by simp [lowerDag] at h
  | (n, q) :: rest, h => by
    cases hq : lowerP g q with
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
* `v` — 実装の版（コンパイル済み成果物と、最終テーブルが依存する全ノードの定義を特定するもの）。例: sales_daily の実装の版 v12
* `row` — その版について報告されるノードの行の任意の一つ。例: ノード stg_orders の行
-/
theorem closure_supported_nodes (c : Checkers) (v : VersionIdentity)
    (h : closureStatus c v = .supported) : ∀ row ∈ nodeRows c v, row.support = .supported := by
  obtain ⟨ns, plans, _, hns, hlow, _, hms⟩ := (closureStatus_supported_iff c v).1 h
  intro row hrow
  obtain ⟨nd, hnd, rfl⟩ := List.mem_map.1 hrow
  obtain ⟨P, hq, hm⟩ := (pipelineNodes_some c.resolve v.closure ns hns).1 nd hnd
  refine (nodeSupport_supported_iff c nd.2).2 ⟨P, hq, hms _ hm, ?_⟩
  refine (lowerP_isSome_iff _ _).2 fun q hq' => ?_
  obtain ⟨p, hp⟩ := lowerDag_mem hlow (nd.1, P) hm q hq'
  simp [hp]

/-- **An unsupported closure is located**: if the closure does not resolve, a node is
reported as unresolved; if it does not lower, a node is reported as order dependent or
with the calls that have no usable entry; if an update method has no formal meaning, a
node is reported with the name of that method.

変数:
* `c` — 信頼する検査器一式（SQL の解決と関数の登録簿を含む）。例: 製品に組み込まれた検査器
* `v` — 実装の版（コンパイル済み成果物と、最終テーブルが依存する全ノードの定義を特定するもの）。例: sales_daily の実装の版 v12
* `row` — 「未解決」と報告されるノードの行。例: SQL を解釈できなかったノード stg_orders の行
* `row#2` — 「順序依存」または「対応していない呼び出しあり」と報告されるノードの行。例: ORDER BY を含むノード top_customers の行
* `calls` — そのノードについて報告される、対応していない関数呼び出しの一覧。例: `REGEXP_EXTRACT(STRING, STRING)` の呼び出し一件
* `row#3` — 「更新方式が対応範囲外」と報告されるノードの行。例: 更新方式が `insert_overwrite` の増分更新のノード sales_daily の行
* `name` — そのノードについて報告される、成果物に書かれた更新方式の名前。例: "insert_overwrite"
-/
theorem closure_unsupported_located (c : Checkers) (v : VersionIdentity) :
    (closureStatus c v = .unresolved → ∃ row ∈ nodeRows c v, row.support = .unresolved) ∧
    (closureStatus c v = .notLowerable →
      ∃ row ∈ nodeRows c v, row.support = .orderDependent ∨
        ∃ calls, row.support = .unsupportedCalls calls) ∧
    (closureStatus c v = .unsupportedUpdate →
      ∃ row ∈ nodeRows c v, ∃ name, row.support = .unsupportedUpdate name) := by
  unfold closureStatus
  cases hns : pipelineNodes c.resolve v.closure with
  | none =>
    refine ⟨fun _ => ?_, fun h => (by cases h), fun h => (by cases h)⟩
    obtain ⟨nd, hnd, hq⟩ := pipelineNodes_none c.resolve v.closure hns
    exact ⟨⟨nd.1, nd.2, nodeSupport c nd.2⟩, List.mem_map.2 ⟨nd, hnd, rfl⟩,
      by simp [nodeSupport, hq]⟩
  | some ns =>
    by_cases hm : ns.all (fun np => np.2.methodSupported) = false
    · refine ⟨fun h => (by simp [hm] at h), fun h => (by simp [hm] at h), fun _ => ?_⟩
      have hex : ∃ np ∈ ns, np.2.methodSupported = false := by
        have := List.all_eq_false.1 hm
        obtain ⟨np, hnp, hf⟩ := this
        exact ⟨np, hnp, by simpa using hf⟩
      obtain ⟨np, hnp, hf⟩ := hex
      obtain ⟨nd, hnd, _, hq⟩ := (pipelineNodes_some c.resolve v.closure ns hns).2 np hnp
      cases hu : np.2.unsupportedMethod with
      | none => simp [NodeProgram.methodSupported, hu] at hf
      | some name =>
        exact ⟨⟨nd.1, nd.2, nodeSupport c nd.2⟩, List.mem_map.2 ⟨nd, hnd, rfl⟩, name,
          (nodeSupport_unsupportedUpdate_iff c nd.2 name).2 ⟨np.2, hq, hu⟩⟩
    · have hm' : ns.all (fun np => np.2.methodSupported) = true := by simpa using hm
      have hall : ∀ np ∈ ns, np.2.methodSupported = true := List.all_eq_true.1 hm'
      cases hl : lowerDag c.registry ns with
      | some plans =>
        cases ht : typeDag c.registry (c.catalog v.compiledArtifact) ns <;> simp [hm', hl, ht]
      | none =>
        refine ⟨fun h => (by simp [hm', hl] at h), fun _ => ?_, fun h => (by simp [hm', hl] at h)⟩
        obtain ⟨np, hnp, hlq⟩ := lowerDag_none c.registry ns hl
        obtain ⟨nd, hnd, _, hq⟩ := (pipelineNodes_some c.resolve v.closure ns hns).2 np hnp
        refine ⟨⟨nd.1, nd.2, nodeSupport c nd.2⟩, List.mem_map.2 ⟨nd, hnd, rfl⟩, ?_⟩
        have hnot : nodeSupport c nd.2 ≠ .supported := by
          intro hsup
          obtain ⟨P, hq', _, hsome⟩ := (nodeSupport_supported_iff c nd.2).1 hsup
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
        | unsupportedUpdate name =>
          obtain ⟨P, hq', hu⟩ := (nodeSupport_unsupportedUpdate_iff c nd.2 name).1 hsup
          rw [hq] at hq'
          cases hq'
          have := hall np hnp
          simp [NodeProgram.methodSupported, hu] at this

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
  specification. It is shown, not dropped. A report with such evidence is not established
  (condition `evidenceMatched`); its provenance still enters the condition about the
  provenance of the evidence.

  意味: 依頼に添えられた証拠のうち、仕様のどの命題にも対応しないものの一覧。捨てずに並べる。
  一件でもあれば、条件「証拠と命題の対応」が成り立たず、検証は成立しない。これらの証拠の来歴も、
  条件「来歴」の成否に入る。 -/
  unmatched : List UnmatchedEvidence
  /-- Evidence that matches a proposition but declares another goal than the one generated
  for the current specification and implementation (e.g. a proof about another
  implementation version). It is shown with the reason; it is counted neither as a proof
  nor as a counterexample of the current implementation (`unused_sound`), and it does not
  keep the verification from being established (`unused_evidence_no_effect`).

  意味: 依頼に添えられた証拠のうち、仕様の命題に対応するが、申告する証明目標が今回生成した証明
  目標と違うために使われなかったものの一覧（別の実装の版についての証拠など）。理由とともに並べる。
  現在の実装についての証明としても反例としても数えず、検証の成立も妨げない。 -/
  unused : List UnusedEvidence
  /-- 意味: 形式モデル上の反例の一覧。証拠に矛盾のある命題（検査を通った証明もある命題）の
  反例は、ここには並ばず、矛盾の診断にだけ現れる。 -/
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
    unused := unusedEvidence r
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

例: 並んだ条件がすべて成立なら真、一つでも不成立なら偽。 -/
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

/-- The reason of the exit class: the first condition that fails, in the order of the
report. `none` when the verification is established.

意味: 報告書から読み取る、終了の大分類の理由。報告書の並び順で最初に成り立たない条件である。
すべて成り立てば「なし」。終了の大分類はこの条件に付く分類である（`Report.exitClass_reason`）。
「命題が 1 つ以上ある」（`nonempty`）なら、検証する形式命題が無いことが理由であり、「証拠と命題の
対応」（`evidenceMatched`）なら、仕様のどの命題にも対応しない証拠が添えられていることが理由である。

例: 命題が一つも無く証拠も無い仕様の検証の理由は「命題が 1 つ以上ある」。 -/
def Report.exitReason (x : Report) : Option VerifyCondition := firstFailed x.conditions

/-- The conflicts of the evidence, read off the rows of the report: per proposition with
both an accepted proof and an accepted counterexample, the proposition and the conflicting
pieces of evidence. Diagnostic information; neither side is preferred.

意味: 報告書から読み取る、証拠の矛盾の診断の一覧。命題の行のうち、証拠に、検査と監査を通り明示
された前提だけを使う証明と、判定「反証」のものの両方がある行それぞれについて、対象の命題と、食い違っている証拠を並べる。
報告書の行にある情報だけから決まり、別に保持する項目ではない。

例: 命題 5 件のうち 1 件に証明と反例の両方が出されていれば、その 1 件の診断。 -/
def Report.conflicts (x : Report) : List Conflict := x.obligations.filterMap (·.conflict)

/-- The exit class of a decided requirement verification: success if no condition fails,
otherwise the class of the first failed condition in the fixed order of the report.

意味: 報告書から決まる終了の大分類。成り立たない条件が無ければ「成功」。あれば、報告書の並び順で
最初に成り立たない条件の分類になる。証拠に矛盾が無いことが最初、入力が使えるかの条件（仕様、
対象、入力の仕様との一致、来歴、証拠と命題の対応、実装の版）が次、対応範囲の条件（実行環境、
依存閉包）、文と対象テーブルの整合、最後に証明についての条件（命題が 1 つ以上あること、すべて
証明済みであること）、という決まった優先順である。

例: 証拠の来歴が今回の実行のものでなく、未証明の命題もある報告書の分類は「入力が使えない」。
そのうえ、ある命題に検査を通った証明と確認済みの反例の両方があれば、分類は「処理エラー」。 -/
def Report.exitClass (x : Report) : ExitClass :=
  exitClassOf VerifyCondition.exitClass x.conditions

/-- **終了の大分類は、理由である条件に付く分類である。** 理由が無ければ「成功」。

変数:
* `x` — 要件検証の報告書。例: 条件「来歴」が不成立と並んだ報告書 -/
theorem Report.exitClass_reason (x : Report) :
    x.exitClass = match x.exitReason with
      | none => ExitClass.success
      | some k => k.exitClass := by
  unfold Report.exitClass exitClassOf Report.exitReason
  cases firstFailed x.conditions <;> rfl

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
    (mkReport c r).aspect .provenance = (bindingsOk r && evidenceMatchedOk r) ∧
    (mkReport c r).aspect .proof = obligationsOk c r ∧
    (mkReport c r).aspect .consistency =
      (decide r.spec.WellFormed && r.spec.target == r.target &&
        c.spec r.spec.specDigest r.target == some r.spec && !r.spec.propositions.isEmpty &&
        versionOk c r.spec.target r.impl.version r.closureOrder &&
        (closureStatus c r.impl.version == .supported) && typesOk c r) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Report.aspect, mkReport, verifyConditions, VerifyCondition.aspect]
  · show [(VerifyCondition.evidenceConsistent, evidenceConsistentOk c r),
      (.obligations, obligationsOk c r)].all (·.2) = obligationsOk c r
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    exact (obligationsOk_split c r).symm
  · simp only [Report.aspect, mkReport, verifyConditions, VerifyCondition.aspect, versionOk_split]
    cases decide r.spec.WellFormed <;> cases (r.spec.target == r.target) <;>
      cases (c.spec r.spec.specDigest r.target == some r.spec) <;>
      cases (!r.spec.propositions.isEmpty) <;>
      cases identityOk c r.spec.target r.impl.version r.closureOrder <;>
      cases environmentOk c r.impl.version r.closureOrder <;>
      cases (closureStatus c r.impl.version == .supported) <;> cases typesOk c r <;> rfl

/-- **どの命題にも対応しない証拠がある報告書は、成立していない。** 成立した報告書の「どの命題にも
対応しない証拠」の一覧は空である。したがって、そのような証拠が一件でも添えられた依頼の検証は、
ほかの命題がすべて証明済みでも成立せず、その証拠は一覧に並ぶ（`evidence_reported`）。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem established_no_unmatched (c : Checkers) (r : Request)
    (h : (mkReport c r).established = true) : (mkReport c r).unmatched = [] := by
  rw [mkReport_established] at h
  exact (unmatched_nil_iff r).2 (verify_sound c r h).matched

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
    cases evidenceMatchedOk r <;>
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
    !r.spec.propositions.isEmpty && bindingsOk r && evidenceMatchedOk r &&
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
    show [(VerifyCondition.evidenceConsistent, evidenceConsistentOk c r),
      (.wellFormed, decide r.spec.WellFormed),
      (.target, r.spec.target == r.target),
      (.specification,
        read r.spec.specDigest r.target == some { r.spec with unformalized := u }),
      (.bindings, bindingsOk r), (.evidenceMatched, evidenceMatchedOk r),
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

/-- A report never has the class of a wrong invocation: that is an outcome without a
report.

変数:
* `x` — 要件検証の報告書。例: 条件「来歴」が不成立と並んだ報告書 -/
theorem Report.exitClass_not_usage (x : Report) : x.exitClass ≠ .usage := by
  unfold Report.exitClass exitClassOf
  cases firstFailed x.conditions with
  | none => simp
  | some k => cases k <;> simp [VerifyCondition.exitClass]

/-- **報告書の終了の大分類が「処理エラー」になるのは、並び順で最初に成り立たない条件が「証拠に
矛盾が無い」であるとき、かつそのときに限る。** どの報告書についても成り立つ。

変数:
* `x` — 要件検証の報告書。例: 条件「証拠に矛盾が無い」が不成立と並んだ報告書 -/
theorem Report.exitClass_failure_iff (x : Report) :
    x.exitClass = .failure ↔ firstFailed x.conditions = some .evidenceConsistent := by
  unfold Report.exitClass exitClassOf
  cases firstFailed x.conditions with
  | none => simp
  | some k => cases k <;> simp [VerifyCondition.exitClass]

/-- **証拠の矛盾は、すべて診断に並ぶ。** 仕様の命題について検査器の答えが矛盾しているなら
（検査を通った証明と確認済みの反例の両方がある）、報告書の診断の一覧に、その命題の識別・文・明示
された前提と、食い違っている証拠（検査と監査を通り明示された前提だけを使う証明のすべてと、判定が
「反証」のものすべて。どちらも空でない）を持つ診断がある。逆に、診断の一覧にあるのは、そのような命題についての診断だけである。
どちらの証拠が正しいかは述べない。

変数:
* `c` — 信頼する検査器一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題。例: 要件 REQ-SALES-01 の事後条件
* `d` — 報告書の診断の一覧にある診断。例: 証明一件と反例一件を持つ診断 -/
theorem conflict_reported (c : Checkers) (r : Request) :
    (∀ p ∈ r.spec.propositions, HasConflict c r p →
      ∃ d ∈ (mkReport c r).conflicts, d.key = p.key ∧ d.statement = p.statement ∧
        d.assumptions = r.spec.statedFor p ∧
        d.proofs = (obligationRow c r p).attempts.filter (·.observation.checkedProof) ∧
        d.counterexamples = (obligationRow c r p).attempts.filter (·.verdict == .refuted) ∧
        d.proofs ≠ [] ∧ d.counterexamples ≠ []) ∧
    ∀ d ∈ (mkReport c r).conflicts,
      ∃ p ∈ r.spec.propositions, HasConflict c r p ∧ d.key = p.key ∧
        d.statement = p.statement := by
  constructor
  · intro p hp hc
    obtain ⟨d, hd⟩ := (rowConflict_iff c r p).1.1 hc
    exact ⟨d, List.mem_filterMap.2 ⟨obligationRow c r p, List.mem_map.2 ⟨p, hp, rfl⟩, hd⟩,
      (rowConflict_iff c r p).2 d hd⟩
  · intro d hd
    obtain ⟨row, hrow, hdr⟩ := List.mem_filterMap.1 hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hrow
    have := (rowConflict_iff c r p).2 d hdr
    exact ⟨p, hp, (rowConflict_iff c r p).1.2 ⟨d, hdr⟩, this.1, this.2.1⟩

/-- **証拠に矛盾が無ければ、診断の一覧は空であり、その逆も成り立つ。**

変数:
* `c` — 信頼する検査器一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem conflicts_nil_iff (c : Checkers) (r : Request) :
    (mkReport c r).conflicts = [] ↔ ∀ p ∈ r.spec.propositions, ¬ HasConflict c r p := by
  constructor
  · intro h p hp hc
    obtain ⟨d, hd, _⟩ := (conflict_reported c r).1 p hp hc
    rw [h] at hd
    cases hd
  · intro h
    cases hcs : (mkReport c r).conflicts with
    | nil => rfl
    | cons d ds =>
      obtain ⟨p, hp, hc, _⟩ := (conflict_reported c r).2 d (by rw [hcs]; exact List.mem_cons_self)
      exact absurd hc (h p hp)

/-- The usability and support conditions of a report, as propositions.

変数:
* `c` — 信頼する検査器一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem inputConditions_iff (c : Checkers) (r : Request) :
    [(VerifyCondition.wellFormed, decide r.spec.WellFormed),
        (.target, r.spec.target == r.target),
        (.specification, c.spec r.spec.specDigest r.target == some r.spec),
        (.bindings, bindingsOk r), (.evidenceMatched, evidenceMatchedOk r),
        (.implementation, identityOk c r.spec.target r.impl.version r.closureOrder),
        (.environment, environmentOk c r.impl.version r.closureOrder),
        (.support, closureStatus c r.impl.version == .supported),
        (.types, typesOk c r)].all (·.2) = true ↔
      r.spec.WellFormed ∧ r.spec.target = r.target ∧
      c.spec r.spec.specDigest r.target = some r.spec ∧ BindingsValid r ∧
      EvidenceMatched r ∧
      VersionValid c r.spec.target r.impl.version r.closureOrder ∧
      closureStatus c r.impl.version = .supported ∧ TypesValid c r := by
  rw [← bindingsOk_iff, ← evidenceMatchedOk_iff, ← versionOk_iff, ← typesOk_iff, versionOk_split]
  simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq, beq_iff_eq,
    Bool.and_eq_true]
  constructor
  · rintro ⟨h1, h2, h3, h4, hm, h5, h6, h7, h8⟩
    exact ⟨h1, h2, h3, h4, hm, ⟨h5, h6⟩, h7, h8⟩
  · rintro ⟨h1, h2, h3, h4, hm, ⟨h5, h6⟩, h7, h8⟩
    exact ⟨h1, h2, h3, h4, hm, h5, h6, h7, h8⟩

/-- **報告書の終了の大分類が「処理エラー」（終了コード 5）になるのは、ある命題に検査を通った証明と
確認済みの反例の両方が出されているとき、かつそのときに限る。** 検査を通った証明とは、今回生成した
証明目標について証明検査と監査を通り、明示された前提だけを使う証明であり、充足可能性の証人の
有無は問わない（`checkedProof`）。 ほかの条件（来歴、証拠と命題の
対応、ほかの命題の文の型など）が成り立つかどうかには依らない。検証の仕組みの技術的な異常であり、
どちらの証拠も優先しない: その命題は証明済みにも反例ありにもならず（`rowReasons_conflicting_iff`）、
食い違った証拠は診断に並ぶ（`conflict_reported`）。入力の不備や未証明の命題がほかにあっても、
それらとしては報告されない。

「検査を通った証明」「確認済みの反例」があると言えるのは、その命題の検査が形式化された意味論の
中で行えるときだけである（`HasConflict`）: 実装の版が検査済みで対応範囲内になく、または命題の文が
対象テーブルに合わなければ、有効な証拠は無く、矛盾も無い。

変数:
* `c` — 信頼する検査器一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 証明と反例の両方が検査を通った、仕様の命題。例: 要件 REQ-SALES-01 の事後条件 -/
theorem exit_failure_iff (c : Checkers) (r : Request) :
    (mkReport c r).exitClass = .failure ↔ ∃ p ∈ r.spec.propositions, HasConflict c r p := by
  show exitClassOf VerifyCondition.exitClass
      ([] ++ (.evidenceConsistent, evidenceConsistentOk c r) ::
       [(.wellFormed, decide r.spec.WellFormed),
        (.target, r.spec.target == r.target),
        (.specification, c.spec r.spec.specDigest r.target == some r.spec),
        (.bindings, bindingsOk r), (.evidenceMatched, evidenceMatchedOk r),
        (.implementation, identityOk c r.spec.target r.impl.version r.closureOrder),
        (.environment, environmentOk c r.impl.version r.closureOrder),
        (.support, closureStatus c r.impl.version == .supported), (.types, typesOk c r),
        (.nonempty, !r.spec.propositions.isEmpty), (.obligations, obligationsOk c r)]) =
    .failure ↔ _
  refine (exitClass_single_split VerifyCondition.exitClass _ _ _ _ _ (by decide) ?_ rfl ?_).trans ?_
  · simp
  · simp [VerifyCondition.exitClass]
  rw [evidenceConsistentOk_false_iff]
  simp

/-- **「成立しない」（終了コード 1）と報告されるのは、証拠に矛盾が無く、入力が使え、処理が対応
範囲内にあり、それでも証明が足りないとき、かつそのときに限る。** すなわち、どの命題にも検査を
通った証明と確認済みの反例の両方が出されていることが無く、仕様が整い、対象テーブルが一致し、
依頼の仕様が入力の仕様から読んだ内容そのもので、証拠がどれもこの依頼のもので、どれも仕様の命題の
どれかに対応し、実装の版が検査済みで実行設定が対応範囲内にあり、依存閉包の全体が翻訳でき、文が
対象テーブルの型に合っていて、そのうえで、仕様に命題が一つも無いか、結果が「証明済み」でない
命題がある。証拠の矛盾、入力の不備、対応範囲外が、証明の不足として報告されることは無い。

検証する命題が一つも無い場合は「成立しない」であり、「成功」ではない: 入力は使え、処理は対応
範囲内にあり、何も失敗していないので、ほかの分類には当たらず、証明された命題が無いので成功でも
ない。そのとき成り立たない条件は「命題が 1 つ以上ある」（`nonempty`）であり、理由は未証明の命題
ではなく、命題が無いことである。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題のうち、結果が「証明済み」でないもの。例: 証明が時間切れで終わった要件 REQ-SALES-02 の事後条件 -/
theorem exit_notEstablished_iff (c : Checkers) (r : Request) :
    (mkReport c r).exitClass = .notEstablished ↔
      (∀ p ∈ r.spec.propositions, ¬ HasConflict c r p) ∧
      r.spec.WellFormed ∧ r.spec.target = r.target ∧
      c.spec r.spec.specDigest r.target = some r.spec ∧ BindingsValid r ∧
      EvidenceMatched r ∧
      VersionValid c r.spec.target r.impl.version r.closureOrder ∧
      closureStatus c r.impl.version = .supported ∧ TypesValid c r ∧
      (r.spec.propositions = [] ∨ ∃ p ∈ r.spec.propositions, rowResult c r p ≠ .proved) := by
  show exitClassOf VerifyCondition.exitClass
      (([(VerifyCondition.evidenceConsistent, evidenceConsistentOk c r)] ++
        [(.wellFormed, decide r.spec.WellFormed),
        (.target, r.spec.target == r.target),
        (.specification, c.spec r.spec.specDigest r.target == some r.spec),
        (.bindings, bindingsOk r), (.evidenceMatched, evidenceMatchedOk r),
        (.implementation, identityOk c r.spec.target r.impl.version r.closureOrder),
        (.environment, environmentOk c r.impl.version r.closureOrder),
        (.support, closureStatus c r.impl.version == .supported), (.types, typesOk c r)]) ++
       [(.nonempty, !r.spec.propositions.isEmpty), (.obligations, obligationsOk c r)]) =
    .notEstablished ↔ _
  refine (exitClass_notEstablished_split VerifyCondition.exitClass _ _ ?_ ?_).trans ?_
  · simp [VerifyCondition.exitClass]
  · simp [VerifyCondition.exitClass]
  rw [List.all_append, Bool.and_eq_true, inputConditions_iff]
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
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_false_iff,
    Bool.not_eq_false', List.isEmpty_iff, evidenceConsistentOk_iff]
  constructor
  · rintro ⟨⟨h0, h1, h2, h3, h4, hm, h5, h6, h7⟩, h9⟩
    exact ⟨h0, h1, h2, h3, h4, hm, h5, h6, h7, h9.imp id (hobl h5 h6 h7).1⟩
  · rintro ⟨h0, h1, h2, h3, h4, hm, h5, h6, h7, h9⟩
    exact ⟨⟨h0, h1, h2, h3, h4, hm, h5, h6, h7⟩, h9.imp id (hobl h5 h6 h7).2⟩

/-- **仕様のどの命題にも対応しない証拠を含む依頼は、証拠の矛盾が無ければ、「入力が使えない」
（終了コード 3）で終わる。** 未証明の命題がほかにあっても、対応範囲外の処理があっても、それらと
しては報告されない。証拠の矛盾があれば「処理エラー」である（`exit_failure_iff`）。

変数:
* `c` — 信頼する検査器一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 仕様に無い命題への証拠が 1 件まざっている依頼
* `p` — 仕様の命題の任意の一つ。例: 要件 REQ-SALES-01 の事後条件 -/
theorem unmatched_unusable (c : Checkers) (r : Request)
    (hnc : ∀ p ∈ r.spec.propositions, ¬ HasConflict c r p) (h : ¬ EvidenceMatched r) :
    (mkReport c r).exitClass = .unusableInput := by
  have h0 : evidenceConsistentOk c r = true := (evidenceConsistentOk_iff c r).2 hnc
  have hm : evidenceMatchedOk r = false := by
    cases hb : evidenceMatchedOk r with
    | false => rfl
    | true => exact absurd ((evidenceMatchedOk_iff r).1 hb) h
  show exitClassOf VerifyCondition.exitClass (verifyConditions c r) = _
  simp only [verifyConditions, h0, hm]
  cases decide r.spec.WellFormed <;> cases (r.spec.target == r.target) <;>
    cases (c.spec r.spec.specDigest r.target == some r.spec) <;> cases bindingsOk r <;> rfl

/-- **終了の大分類が「処理エラー」でない報告書には、証拠の矛盾が無く、その逆も成り立つ。** 成功・
成立しない・入力が使えない・対応範囲外のどれで終わった報告書にも、検査を通った証明と確認済みの
反例の両方が出された命題は無く、矛盾の診断の一覧は空である。証拠の矛盾が、ほかの分類の陰に
隠れることは無い。

変数:
* `c` — 信頼する検査器一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題の任意の一つ。例: 要件 REQ-SALES-01 の事後条件 -/
theorem decided_consistent (c : Checkers) (r : Request) :
    (mkReport c r).exitClass ≠ .failure ↔
      (mkReport c r).conflicts = [] ∧ ∀ p ∈ r.spec.propositions, ¬ HasConflict c r p := by
  rw [conflicts_nil_iff, and_self, Ne, exit_failure_iff]
  simp

/-! ### The owner's rules on conflicting evidence, empty specifications and unused evidence -/

/-- **検査と監査を通り明示された前提だけを使う証明と、確認済みの反例が、同じ命題に両方出された
検証は、「処理エラー」（終了コード 5）で終わる。** 証明に充足可能性の証人が添えられているか
どうか、明示された前提の矛盾が示されているかどうかには依らない（仮定に現れない）。その命題は
「証明済み」にも「反例あり」にもならず、結果は「未証明」、理由は「証拠の食い違い」だけで、食い違った
証拠は診断に並ぶ。その命題の検査が形式化された意味論の中で行えることが前提である。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題。例: 要件 REQ-SALES-01 の事後条件
* `e₁` — 検査と監査を通り、明示された前提だけを使う証明を添えた証拠。例: 充足可能性の証人の無い証明
* `e₂` — 確認済みの反例を添えた証拠。例: 負の売上金額の行ができる入力
* `d` — 報告書の診断の一覧にある、その命題についての診断。例: 証明一件と反例一件を持つ診断 -/
theorem checked_proof_counterexample_failure (c : Checkers) (r : Request) (p : PropSpec)
    (hp : p ∈ r.spec.propositions) (hpre : propositionPrecheck c r p = none)
    (e₁ : ProofEvidence) (h₁ : e₁ ∈ r.evidence) (hk₁ : e₁.key = p.key)
    (hc₁ : checkedProof c r.spec r.impl.version p e₁ = true)
    (e₂ : ProofEvidence) (h₂ : e₂ ∈ r.evidence) (hk₂ : e₂.key = p.key)
    (hv₂ : evidenceVerdict c r.spec r.impl.version p e₂ = .refuted) :
    (mkReport c r).exitClass = .failure ∧ rowResult c r p = .notProved ∧
      rowReasons c r p = [.conflictingEvidence] ∧
      ∃ d ∈ (mkReport c r).conflicts, d.key = p.key ∧ d.statement = p.statement := by
  have hcp : HasCheckedProof c r p := ⟨e₁, h₁, hk₁, hc₁⟩
  have hr : HasVerdict c r p .refuted := ⟨e₂, h₂, hk₂, hv₂⟩
  have hcf : HasConflict c r p := ⟨hpre, hcp, hr⟩
  obtain ⟨d, hd, hdk, hds, _⟩ := (conflict_reported c r).1 p hp hcf
  refine ⟨(exit_failure_iff c r).2 ⟨p, hp, hcf⟩, ?_, ?_, d, hd, hdk, hds⟩
  · unfold rowResult rowOutcome
    by_cases hpv : HasVerdict c r p .proved <;> simp [hpre, hpv, hr, hcp]
  · unfold rowReasons rowOutcome
    by_cases hpv : HasVerdict c r p .proved <;> simp [hpre, hpv, hr, hcp]

/-- **明示された前提の矛盾は、証拠の矛盾（終了コード 5）ではない。** どの命題にも確認済みの反例が
出されていない検証は、検査を通った証明と、明示された前提の矛盾を示す証拠の両方が出されていても、
「処理エラー」では終わらない。その命題は「証明済み」にならず（結果は「未証明」）、検証は成立
しない。入力が使え、処理が対応範囲内にあれば、終了の大分類は「成立しない」（終了コード 1）である。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 前提の矛盾を示す証拠が出された、仕様の命題。例: 要件 REQ-SALES-01 の事後条件
* `q` — 仕様の命題の任意の一つ。例: 要件 REQ-SALES-02 の事後条件 -/
theorem assumption_contradiction_not_conflict (c : Checkers) (r : Request) (p : PropSpec)
    (hp : p ∈ r.spec.propositions) (hi : HasVerdict c r p .invalidAssumptions)
    (hno : ∀ q ∈ r.spec.propositions, ¬ HasVerdict c r q .refuted) :
    (mkReport c r).exitClass ≠ .failure ∧ (mkReport c r).exitClass ≠ .success ∧
      rowResult c r p = .notProved ∧
      (r.spec.WellFormed → r.spec.target = r.target →
        c.spec r.spec.specDigest r.target = some r.spec → BindingsValid r → EvidenceMatched r →
        VersionValid c r.spec.target r.impl.version r.closureOrder →
        closureStatus c r.impl.version = .supported → TypesValid c r →
        (mkReport c r).exitClass = .notEstablished) := by
  have hnc : ∀ q ∈ r.spec.propositions, ¬ HasConflict c r q := fun q hq hc => hno q hq hc.2.2
  have hnp : rowResult c r p ≠ .proved := fun h => ((rowResult_proved_precheck c r p).1 h).2.2.2 hi
  have hnr : rowResult c r p ≠ .refuted := fun h => hno p hp ((rowResult_refuted_precheck c r p).1 h).2.1
  refine ⟨fun h => ?_, fun h => ?_, ?_, fun h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
  · obtain ⟨q, hq, hc⟩ := (exit_failure_iff c r).1 h
    exact hnc q hq hc
  · rw [Report.exitClass_success_iff] at h
    exact hnp ((mkReport_pass c r h).2.2 _ (List.mem_map.2 ⟨p, hp, rfl⟩))
  · cases hres : rowResult c r p with
    | proved => exact absurd hres hnp
    | refuted => exact absurd hres hnr
    | notProved => rfl
  · exact (exit_notEstablished_iff c r).2 ⟨hnc, h1, h2, h3, h4, h5, h6, h7, h8, Or.inr ⟨p, hp, hnp⟩⟩

/-- **成り立たない条件に「命題が 1 つ以上ある」が挙がるのは、仕様に形式命題が一つも無いとき、
かつそのときに限る。** 検証する形式命題が無いことは、この条件の名前で報告書に明示される。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 形式命題を一つも持たない仕様を指定した依頼 -/
theorem failed_nonempty_iff (c : Checkers) (r : Request) :
    .nonempty ∈ (mkReport c r).failed ↔ r.spec.propositions = [] := by
  simp [Report.failed, mkReport, verifyConditions, List.isEmpty_iff]

/-- **成り立たない条件に「証拠と命題の対応」が挙がるのは、どの命題にも対応しない証拠の一覧が空で
ないとき、かつそのときに限る。** 仕様のどの命題にも対応しない証拠が添えられていることは、この条件の
名前と、その証拠の一覧で報告書に明示される。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 仕様に無い命題への証拠が 1 件まざっている依頼 -/
theorem failed_evidenceMatched_iff (c : Checkers) (r : Request) :
    .evidenceMatched ∈ (mkReport c r).failed ↔ (mkReport c r).unmatched ≠ [] := by
  have h : (mkReport c r).unmatched = unmatchedEvidence r := rfl
  rw [h, ne_eq, unmatched_nil_iff, ← evidenceMatchedOk_iff]
  simp [Report.failed, mkReport, verifyConditions]

/-- **形式命題が一つも無く、証拠も添えられていない検証は、成功では終わらず、成り立たない条件に
「命題が 1 つ以上ある」が挙がり、「証拠と命題の対応」は挙がらない。** 入力が使え、処理が対応範囲内に
あれば、終了の大分類は「成立しない」（終了コード 1）で、その理由（最初に成り立たない条件）は
「命題が 1 つ以上ある」、すなわち検証する形式命題が無いことである。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 形式命題を一つも持たず、証拠も添えられていない依頼 -/
theorem empty_spec_no_evidence (c : Checkers) (r : Request) (he : r.spec.propositions = [])
    (hev : r.evidence = []) :
    (mkReport c r).exitClass ≠ .success ∧ .nonempty ∈ (mkReport c r).failed ∧
      .evidenceMatched ∉ (mkReport c r).failed ∧ (mkReport c r).unmatched = [] ∧
      (r.spec.WellFormed → r.spec.target = r.target →
        c.spec r.spec.specDigest r.target = some r.spec →
        VersionValid c r.spec.target r.impl.version r.closureOrder →
        closureStatus c r.impl.version = .supported → TypesValid c r →
        (mkReport c r).exitClass = .notEstablished ∧
          (mkReport c r).exitReason = some .nonempty) := by
  have hm : EvidenceMatched r := by intro e hmem; rw [hev] at hmem; cases hmem
  have hb : BindingsValid r := by intro e hmem; rw [hev] at hmem; cases hmem
  have hun : (mkReport c r).unmatched = [] := (unmatched_nil_iff r).2 hm
  refine ⟨fun h => ?_, (failed_nonempty_iff c r).2 he, ?_, hun, fun h1 h2 h3 h6 h7 h8 => ?_⟩
  · rw [Report.exitClass_success_iff, mkReport_established] at h
    exact (verify_sound c r h).nonempty he
  · rw [failed_evidenceMatched_iff]
    exact fun h => h hun
  · have hcls : (mkReport c r).exitClass = .notEstablished :=
      (exit_notEstablished_iff c r).2
        ⟨fun q hq => (by rw [he] at hq; cases hq), h1, h2, h3, hb, hm, h6, h7, h8, Or.inl he⟩
    refine ⟨hcls, ?_⟩
    have hcons : evidenceConsistentOk c r = true :=
      (evidenceConsistentOk_iff c r).2 fun q hq => by rw [he] at hq; cases hq
    have hin := (inputConditions_iff c r).2 ⟨h1, h2, h3, hb, hm, h6, h7, h8⟩
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hin
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hin
    show firstFailed (verifyConditions c r) = some .nonempty
    simp [verifyConditions, firstFailed, hcons, a1, a2, a3, a4, a5, a6, a7, a8, a9, he]

/-- **形式命題が一つも無いのに証拠が添えられている検証は、「入力が使えない」（終了コード 3）で
終わる。** 成り立たない条件には「証拠と命題の対応」と「命題が 1 つ以上ある」の両方が挙がり、添え
られた証拠は一件残らず「どの命題にも対応しない証拠」の一覧に並ぶ。理由（最初に成り立たない条件）は
「証拠と命題の対応」か、それより前に並ぶ入力の条件（仕様、対象、入力の仕様との一致、来歴）で
あり、どれも「入力が使えない」に分類される。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 形式命題を一つも持たない仕様に、証明の証拠が 1 件添えられた依頼 -/
theorem empty_spec_with_evidence (c : Checkers) (r : Request) (he : r.spec.propositions = [])
    (hev : r.evidence ≠ []) :
    (mkReport c r).exitClass = .unusableInput ∧ .evidenceMatched ∈ (mkReport c r).failed ∧
      .nonempty ∈ (mkReport c r).failed ∧
      (mkReport c r).unmatched.map (·.artifact) = r.evidence.map (·.artifact) := by
  have hnm : ¬ EvidenceMatched r := by
    intro h
    cases hl : r.evidence with
    | nil => exact hev hl
    | cons e es =>
      obtain ⟨q, hq, _⟩ := h e (by rw [hl]; exact List.mem_cons_self)
      rw [he] at hq
      cases hq
  have hall : (mkReport c r).unmatched.map (·.artifact) = r.evidence.map (·.artifact) := by
    show (unmatchedEvidence r).map (·.artifact) = _
    have hf : (r.evidence.filter fun _ => true) = r.evidence :=
      List.filter_eq_self.2 fun _ _ => rfl
    simp [unmatchedEvidence, he, Function.comp_def, hf]
  refine ⟨unmatched_unusable c r (fun q hq => by rw [he] at hq; cases hq) hnm, ?_,
    (failed_nonempty_iff c r).2 he, hall⟩
  rw [failed_evidenceMatched_iff]
  exact fun h => hnm ((unmatched_nil_iff r).1 h)

/-- **報告書の「使われなかった証拠」は、申告する証明目標が今回生成した証明目標と違う証拠の一覧で
ある。**

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem mkReport_unused (c : Checkers) (r : Request) :
    (mkReport c r).unused = unusedEvidence r := rfl

/-- **依頼に添えられた証拠は、一件残らず、次の三つのどれかとして報告書に現れる。** (1) 仕様のどの
命題にも対応しない証拠は「どの命題にも対応しない証拠」の一覧に現れる。(2) 仕様の命題に対応し、
申告する証明目標が今回生成した証明目標と違わない証拠は、その命題の行に、検証が使う判定とともに
現れる。(3) 仕様の命題に対応するが、申告する証明目標が今回生成した証明目標と違う証拠（別の実装の
版についての証拠など）は、その命題の行に現れるうえ、「使われなかった証拠」の一覧に理由とともに現れ、
その判定は「エラー」である: 現在の実装についての証明としても反例としても数えられない。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `e` — 依頼に添えて提出された証拠の任意の一件。例: 実装の版 v11 の証明目標を申告した証明
* `u` — どの命題にも対応しない証拠として載る行。例: 仕様に無い要件 ID への証拠の行
* `p` — その証拠が対応する仕様の命題。例: 要件 REQ-SALES-01 の事後条件
* `a` — その命題の行に載る、証拠の行。例: 上の証明を「エラー」と報告する行
* `u#2` — 使われなかった証拠として載る行。例: 理由「別の実装の版」の行 -/
theorem evidence_accounted (c : Checkers) (r : Request) (e : ProofEvidence)
    (he : e ∈ r.evidence) :
    (∃ u ∈ (mkReport c r).unmatched, u.key = e.key ∧ u.artifact = e.artifact ∧
      u.binding = e.binding) ∨
    ∃ p ∈ r.spec.propositions, e.key = p.key ∧
      (∃ a ∈ (obligationRow c r p).attempts, a.verdict = requirementVerdict c r p e ∧
        a.artifact = e.artifact ∧ a.binding = e.binding) ∧
      (declaredGoalMismatch r.spec r.impl.version p e = none ∨
        (evidenceVerdict c r.spec r.impl.version p e = .error ∧
          ∃ u ∈ (mkReport c r).unused, u.key = e.key ∧ u.artifact = e.artifact ∧
            u.declared = e.goal ∧ u.binding = e.binding ∧
            declaredGoalMismatch r.spec r.impl.version p e = some u.reason)) := by
  rcases evidence_reported c r e he with ⟨p, hp, hk, a, ha, hav, haa, hab, _⟩ | ⟨u, hu, h1, h2, h3, _⟩
  · refine Or.inr ⟨p, hp, hk, ⟨a, ha, hav, haa, hab⟩, ?_⟩
    cases hx : declaredGoalMismatch r.spec r.impl.version p e with
    | none => exact Or.inl rfl
    | some x =>
      obtain ⟨u, hu, h1, h2, h3, h4, h5⟩ := unused_listed r p hp e he hk x hx
      exact Or.inr ⟨(unused_error c r.spec r.impl.version p e x hx).1, u, hu, h1, h3, h4, h5,
        by rw [h2]⟩
  · exact Or.inl ⟨u, hu, h1, h2, h3⟩

/-- An item whose verdict is ERROR whenever it is relevant changes nothing about the
acceptance pattern "a proof and no conflict". -/
theorem provedNoConflict_cons_error {α : Type} (x : α) (xs : List α) (rel : α → Bool)
    (v : α → Verdict) (h : rel x = true → v x = .error) :
    provedNoConflict (x :: xs) rel v = provedNoConflict xs rel v := by
  unfold provedNoConflict
  rw [List.any_cons, List.all_cons]
  cases hr : rel x with
  | false => rfl
  | true =>
    rw [h hr]
    rfl

/-- **使われなかった証拠は、検証の成否を変えない。** 仕様の命題に対応し、来歴が今回の実行の
もので、対応するどの命題についても申告する証明目標が今回生成した証明目標と違う証拠（別の実装の
版についての証拠など）を依頼に足しても、検証が成立するかどうかは同じである。したがって、現在の
実装に対する有効な証明がそろっていれば、別の実装の版についての証拠が添えられていても検証は
成立する。その証拠が現在の実装の証明として数えられることは無い（`unused_error`）。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `e` — 依頼に足す証拠。例: 実装の版 v11 の証明目標を申告した証明
* `p` — その証拠が対応する仕様の命題。例: 要件 REQ-SALES-01 の事後条件 -/
theorem unused_evidence_no_effect (c : Checkers) (r : Request) (e : ProofEvidence)
    (hb : e.binding = genBinding r.spec r.impl)
    (hm : ∃ p ∈ r.spec.propositions, e.key = p.key)
    (hu : ∀ p ∈ r.spec.propositions, e.key = p.key →
      (declaredGoalMismatch r.spec r.impl.version p e).isSome = true) :
    verify c { r with evidence := e :: r.evidence } = verify c r := by
  have h1 : bindingsOk { r with evidence := e :: r.evidence } = bindingsOk r := by
    show (e :: r.evidence).all (fun e => e.binding == genBinding r.spec r.impl) = _
    simp [bindingsOk, hb]
  have h2 : evidenceMatchedOk { r with evidence := e :: r.evidence } = evidenceMatchedOk r := by
    show (e :: r.evidence).all (fun e => r.spec.propositions.any fun p => e.key == p.key) = _
    obtain ⟨p, hp, hk⟩ := hm
    have : (r.spec.propositions.any fun p => e.key == p.key) = true :=
      List.any_eq_true.2 ⟨p, hp, by simpa using hk⟩
    simp [evidenceMatchedOk, this]
  have h3 : obligationsOk c { r with evidence := e :: r.evidence } = obligationsOk c r := by
    show (r.spec.propositions.all fun p =>
      provedNoConflict (e :: r.evidence) (fun e => e.key == p.key)
        (evidenceVerdict c r.spec r.impl.version p)) = _
    unfold obligationsOk
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine forall_congr' fun p => forall_congr' fun hp => ?_
    have heq : provedNoConflict (e :: r.evidence) (fun e => e.key == p.key)
        (evidenceVerdict c r.spec r.impl.version p) =
        provedNoConflict r.evidence (fun e => e.key == p.key)
          (evidenceVerdict c r.spec r.impl.version p) := by
      refine provedNoConflict_cons_error _ _ _ _ fun hrel => ?_
      have hk : e.key = p.key := by simpa using hrel
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hu p hp hk)
      exact (unused_error c r.spec r.impl.version p e x hx).1
    rw [heq]
  show (decide r.spec.WellFormed && r.spec.target == r.target &&
    c.spec r.spec.specDigest r.target == some r.spec && !r.spec.propositions.isEmpty &&
    bindingsOk { r with evidence := e :: r.evidence } &&
    evidenceMatchedOk { r with evidence := e :: r.evidence } &&
    versionOk c r.spec.target r.impl.version r.closureOrder &&
    closureStatus c r.impl.version == .supported && typesOk c r &&
    obligationsOk c { r with evidence := e :: r.evidence }) = _
  rw [h1, h2, h3]
  rfl

end Flowtract
