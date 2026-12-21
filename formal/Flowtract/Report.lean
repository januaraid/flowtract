import Flowtract.ReviewModel
import Flowtract.Schema
import Flowtract.Columns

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
  (`evidence_accounted`). The evidence of the product declares no goal of its own, so this
  list is empty in every run of the product whose specification repeats no proposition key
  (`Verify.unused_nil`); a specification that repeats one is not well formed, and the run
  ends as unusable input with that reason. The reports for users do not print the list.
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
* **Outside premises** — `outsidePremises`, `expectedTables`, `outsideWriters`: what the
  report names as to be confirmed outside, about the world outside the verified closure
  and about the fidelity of the model, and that Flowtract cannot establish. They are
  report content: none of them is a hypothesis of a generated proof goal today
  (`Verification.genGoal` does not mention them), so the report does not say that a proof
  used them; it says that the results describe the real pipeline only if they hold. They
  are: that nothing outside the dependency closure (an action or
  hook outside it, another project, a manual change) interferes with the tables of the
  closure; that the statements which create and update the tables are the standard ones
  of the framework for the declared update; and, for every incremental table of the
  closure, that the table that already exists has the expected schema — the report names
  the table and the concrete schema, derived from the creation query (`expectedTables`,
  `Pipeline.expectedTables_derived`); if the closure is not well typed the expected tables
  are "not available" (`none`), never a partial list, and no schema premise is listed.
  They are premises, not results: no condition reads
  them, they change no verdict and no exit class (`Report.established` and
  `Report.exitClass` are computed from `conditions` alone, by definition), and nothing
  in the report says that one of them was checked — in particular never that the schema of
  a real table was compared. `outsideWriters` lists, as information, the nodes of the
  graph outside the closure that are not supported nodes (operations, hooks, tables with
  statements around their query): candidates that could write a table of the closure.
  Their presence does not reject the target. An unsupported write that is part of the
  processing of a node of the closure itself is different: it makes that node, and with
  it the verification, unsupported (`Adapter.declared_unsupported_rejected`,
  `Adapter.unsupported_node_rejected`). What the product prints of this: the report of `verify`
  (`Flowtract.Verify.Render`) gives the declared schema of every external input table, the
  premise that nothing outside the closure writes its tables, and the nodes outside the
  closure that were not analysed. The lists `expectedTables` and `outsideWriters` of this
  model are printed by no operation (an expected table exists only for an incremental node,
  and the product refuses a closure with one); the viewer is E5.

**The exit class.** A report that is not established says which kind of failure it is,
by the first condition that fails in a fixed order (`Report.exitClass`,
`verifyConditions`):

1. `evidenceConsistent` — no proposition has both an accepted proof and an accepted
   counterexample, and for no assumption set both a satisfiability witness and a proof of
   contradiction were judged valid; class `failure` (5).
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
is not such a proof: next to a counterexample the row is "counterexample" (1). The second
anomaly (owner decisions 2026-12-12, fifth directive, and 2026-12-13, sixth directive) is
about assumption sets: a satisfiability witness for a set and a proof of contradiction for
a set contained in it — the same set or a strict subset, as sets of assumption identities
— were both judged valid, whichever satisfiability artifact of a piece of evidence carries
them (about the stated set or about the set the proof uses) and whichever proposition's
evidence carries them (`SatConflict`, `satConflict_iff`, `witness_contradiction_failure`).
Only artifacts that come with a proof that passes the checks for the goal generated in
this run and uses only stated assumptions are counted, so only sets within the stated
assumptions take part (`carriesSat_within`, `carriesSat_current_goal`); what comes with a
proof that uses an assumption the specification does not state takes part in neither
anomaly and, unless a valid contradiction of the stated set makes its verdict "invalid
assumptions", changes no exit class and no result (`unstated_evidence_no_anomaly`,
`unstated_evidence_no_effect`); it stays in the report, in the row of its proposition
(`evidence_accounted`). A shown contradiction of assumptions without a valid witness for
that set or a set containing it anywhere is not an anomaly: the proposition is not proved
(1), `assumption_contradiction_not_conflict`. A contradiction of a set next to a witness
of a strict subset of it is not an anomaly either. owner. A report that ends as (5) is, as a whole, the report of a technical failure: under
an anomaly the checkers are not sound (`hasAnomaly_unsound`), so no row of that report —
including a row shown as "proved" — is a result to rely on.) "Not established for lack of proof" is reported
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

open Flowtract.GoogleSql Flowtract.Pipeline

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
証人があるかどうかは問わない。同じく、ある前提の集合の充足可能性の証人と、その集合に含まれる
集合（並び順と重複を除いて、同じ集合か真部分集合）の矛盾の証明の両方が有効と判定されていれば、
ほかの条件がどうであっても 5 である（二つ目の異常。証人と矛盾の証明は、同じ命題の証拠に添えられて
いても別々の命題の証拠に添えられていてもよく、明示された前提の集合についてのものでも証明が使った
前提の集合についてのものでもよい。数えるのは、検査と監査を通り明示された前提だけを使う証明に
添えられたものだけである。ある集合の矛盾の証明と、その真部分集合の証人が並ぶことは、異常では
ない）。命題の検査が
その意味論の中で行えないときは、どの証拠も有効と数えないので、証明と反例の両方、証人と矛盾の証明の
両方が出されていても 5 にはならない。5 で終わった報告は、全体として技術的な失敗の報告である: 異常が
あるとき検査器は健全でない（`hasAnomaly_unsound`）ので、その報告のどの行も、「証明済み」と示された
行を含めて、依拠してよい結果ではない。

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
  反例の両方がある。または、ある前提の集合の充足可能性の証人と、その集合に含まれる集合（同じ集合を
  含む）の矛盾の証明の両方が有効と判定されている）。要件が成り立たないことも、反例があることも意味しない。技術的な異常で終わった
  報告では、検査器が健全でないことが分かっているので（`hasAnomaly_unsound`）、「証明済み」と
  示された行を含めて、どの行も依拠してよい結果ではない。証拠を作った側が申告した探索の失敗や
  時間切れは、ここには入らない（その命題が未証明であるにとどまる）。 -/
  | failure
  deriving DecidableEq, Repr

/-- 意味: 終了の大分類それぞれに付くプロセスの終了コード。成功は 0、成立しないは 1、呼び出し方の
誤りは 2、入力が使えないは 3、対応範囲外は 4、処理エラー（失敗、中断、証拠の矛盾、前提の充足
可能性についての検査器の答えの食い違い）は 5。

例: 「対応範囲外」の終了コードは 4。 -/
def ExitClass.code : ExitClass → Nat
  | .success => 0
  | .notEstablished => 1
  | .usage => 2
  | .unusableInput => 3
  | .unsupported => 4
  | .failure => 5

/-- 題名: 終了の大分類が違えば終了コードも違い、その逆も成り立つ

**終了コードが違えば終了の大分類も違い、大分類が違えば終了コードも違う。** 六つの分類は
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

/-- 題名: 「成功」以外の大分類について、条件の並びでその大分類を持つ条件がちょうど 1 つなら、大分類がそれになるのは、前の条件がすべて成り立ちその条件が成り立たないとき、かつそのときに限る

When exactly one condition of the list has the class `x` (which is not "success"), the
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

/-- 意味: 仕様のどの命題にも、検証の仕組みの技術的な異常（`HasAnomaly`: 検査を通った証明と
確認済みの反例の両方がある、またはその命題の証拠が、前提の集合の充足可能性の証人と、その集合に
含まれる集合（同じ集合を含む）の矛盾の証明の食い違いに加わっている）が無いことを計算する。どの
命題にも後者が無いことは、依頼の全体で、ある集合の証人と、その集合に含まれる集合の矛盾の証明の
両方が有効と判定されていることが無いことと同じである（`satConflict_iff`）。

例: 命題 5 件のうち 1 件に、検査を通った証明と確認済みの反例の両方が出されていれば false。 -/
def evidenceConsistentOk (c : Checkers) (r : Request) : Bool :=
  r.spec.propositions.all fun p => !decide (HasAnomaly c r p)

/-- 題名: 証拠の整合の検査が真になるのは、仕様のどの命題にも技術的な異常が無いとき、かつそのときに限る

変数:
* `c` — 信頼する検査器一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題の任意の一つ。例: 要件 REQ-SALES-01 の事後条件 -/
theorem evidenceConsistentOk_iff (c : Checkers) (r : Request) :
    evidenceConsistentOk c r = true ↔ ∀ p ∈ r.spec.propositions, ¬ HasAnomaly c r p := by
  simp [evidenceConsistentOk]

/-- 題名: 証拠の整合の検査が偽になるのは、仕様のある命題に技術的な異常があるとき、かつそのときに限る

変数:
* `c` — 信頼する検査器一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題のうち、技術的な異常のあるもの。例: 証明と反例の両方が検査を通った、要件 REQ-SALES-01 の事後条件 -/
theorem evidenceConsistentOk_false_iff (c : Checkers) (r : Request) :
    evidenceConsistentOk c r = false ↔ ∃ p ∈ r.spec.propositions, HasAnomaly c r p := by
  rw [← Bool.not_eq_true, evidenceConsistentOk_iff]
  simp only [Classical.not_forall, Classical.not_not, exists_prop]

/-- 題名: 証明についての条件が成り立つなら、証拠の整合の条件も成り立つ

**The condition about the proofs implies the consistency of the evidence**: where
every proposition has an accepted proof, no accepted counterexample and no accepted
contradiction of assumptions, no proposition has an anomaly. The consistency is therefore
not a further condition of the verification; it is the part of the condition about the
proofs that is reported on its own, and first.

変数:
* `c` — 信頼する検査器一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem obligationsOk_evidenceConsistent (c : Checkers) (r : Request) (h : obligationsOk c r = true) :
    evidenceConsistentOk c r = true := by
  rw [evidenceConsistentOk_iff]
  have hall : ∀ p ∈ r.spec.propositions,
      ProvedNoConflict r.evidence (fun e => e.key == p.key)
        (evidenceVerdict c r.spec r.impl.version p) :=
    fun p hp => (provedNoConflict_iff _ _ _).1 (List.all_eq_true.1 h p hp)
  rintro p hp (⟨_, _, e, he, hk, hv⟩ | hs)
  · exact ((hall p hp).2 e he (by simpa using hk)).1 hv
  · exact (obligations_no_satConflict c r hall).2 p hp hs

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
  （充足可能性の証人の有無は問わない）と確認済みの反例の両方が出されていることが無く
  （`HasConflict`）、依頼の証拠のどこにも、ある前提の集合の充足可能性の証人と、その集合に
  含まれる集合の矛盾の証明の両方が有効と判定されていることが無い（`SatConflict`。証人と矛盾の
  証明が別々の命題の証拠に添えられている場合、証明が使った前提についてのものである場合を含む。
  含まれるとは、並び順と重複を除いて、矛盾の証明の側の前提の識別がどれも証人の側の集合にある
  こと: 同じ集合でも真部分集合でもよい。数えるのは、検査と監査を通り明示された前提だけを使う
  証明に添えられたものだけで、仕様に無い前提を使う証明に添えられたものは数えない）。成り立たなければ、
  検証の仕組みの技術的な異常である
  （`HasAnomaly`）。ほかのどの条件よりも先に並ぶ。 -/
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
  /-- 意味: 実行設定が対応範囲内である（意味論のダイジェストがツールのものと同じ、不可分な書込み、SQL の方言、実行エンジン、
  ノードの種類）。 -/
  | environment
  /-- 意味: 依存閉包の全体が翻訳できる。 -/
  | support
  /-- 意味: 命題の文が対象テーブルの列の型に合い、前提がすべて定義されていて、どの前提も検証
  対象の正当な入力（閉包が読むソース、閉包の増分更新のノードの更新前の状態）だけを対象に宣言して
  いる。 -/
  | types
  /-- 意味: どの命題の文が述べる最終テーブルの列も、実装の SQL の出力の列と、数・順序・名前・型の
  すべてで一致する。成り立たなければ、実装が仕様の述べる列を持っていない。 -/
  | outputColumns
  /-- 意味: 仕様に命題が 1 つ以上ある。成り立たなければ、検証する命題が無いので、成立としない。 -/
  | nonempty
  /-- 意味: 仕様のどの命題も証明済みで、確認済みの反例も前提の矛盾も出されていない。これが
  成り立てば、条件「証拠に矛盾が無い」も成り立つ（`obligationsOk_evidenceConsistent`）: 二つ目の
  異常（前提の充足可能性についての食い違い）に数える矛盾の証明を持つ証拠の判定は「前提の矛盾」
  だからである。 -/
  | obligations
  deriving DecidableEq, Repr

/-- Every condition of the requirement verification, with its value, in the order that
decides the exit class.

意味: 要件検証の条件すべてと、それぞれが成り立つかどうかの一覧。証拠に矛盾が無いことの条件、
入力が使えるかの条件（仕様、対象、入力の仕様との一致、来歴、証拠と命題の対応、実装の版）、対応
範囲の条件（実行環境、依存閉包）、文と対象テーブルの整合の条件、出力の列の条件、証明についての条件（命題が
1 つ以上あること、すべて証明済みであること）の順に並ぶ。

例: 13 個の条件のうち「来歴」だけが不成立、という一覧。 -/
def verifyConditions (c : Checkers) (r : Request) : List (VerifyCondition × Bool) :=
  [(.evidenceConsistent, evidenceConsistentOk c r),
   (.wellFormed, decide r.spec.WellFormed), (.target, r.spec.target == r.target),
   (.specification, c.spec r.spec.specDigest r.target == some r.spec),
   (.bindings, bindingsOk r), (.evidenceMatched, evidenceMatchedOk r),
   (.implementation, identityOk c r.spec.target r.impl.version r.closureOrder),
   (.environment, environmentOk c r.impl.version r.closureOrder),
   (.support, closureStatus c r.impl.version == .supported), (.types, typesOk c r),
   (.outputColumns, columnsOk c r), (.nonempty, !r.spec.propositions.isEmpty),
   (.obligations, obligationsOk c r)]

/-- 題名: 検証が成立するのは、並べた成立の条件がすべて成り立つとき、かつそのときに限る

The verification is established exactly when every listed condition holds. The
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
    cases (closureStatus c r.impl.version == .supported) <;> cases typesOk c r <;> cases columnsOk c r <;>
    cases evidenceConsistentOk c r <;> cases obligationsOk c r <;> rfl

/-- 意味: 条件が成り立たないときの終了の大分類。証拠に矛盾が無いことの条件は「処理エラー」、
仕様・対象・入力の仕様との一致・来歴・証拠と命題の対応・実装の版・型の条件は「入力が使えない」、
実行環境と依存閉包の対応の条件は「対応範囲外」、出力の列の条件、命題の有無と証明の条件は「成立しない」。

例: 条件「来歴」が成り立たないときの大分類は「入力が使えない」。条件「証拠に矛盾が無い」が
成り立たないときは「処理エラー」。 -/
def VerifyCondition.exitClass : VerifyCondition → ExitClass
  | .wellFormed | .target | .specification | .bindings | .evidenceMatched | .implementation
  | .types => .unusableInput
  | .environment | .support => .unsupported
  | .evidenceConsistent => .failure
  | .outputColumns | .nonempty | .obligations => .notEstablished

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
  | .support | .types | .outputColumns => .consistency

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

/-- 題名: 命題についての成立の条件は、判定「証明済み」の証拠があり、「反証」と「前提が矛盾」の証拠が無いことと同じである

The acceptance condition of the verification for one proposition, in terms of the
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
* 検証の仕組みに技術的な異常があれば（`HasAnomaly`）「未証明」で、理由は「証拠の食い違い」だけ。
  異常とは、検査と監査を通り明示された前提だけを使う証明（充足可能性の証人の有無は問わない）と
  確認済みの反例の両方があること、または、この命題の証拠が有効な充足可能性の証人を持ち、その
  集合に含まれる集合（同じ集合を含む）の矛盾の証明も依頼の証拠のどこかで（ほかの命題の証拠でも
  よい）有効と判定されていること、あるいは、有効な矛盾の証明を持ち、その集合を含む集合の証人も
  どこかで有効と判定されていること。どちらの側も結果にしない。証人と矛盾の証明は、検査と監査を通り明示
  された前提だけを使う証明に添えられたものだけを数える。
* 異常が無く、判定「証明済み」の証明があり、仮定の矛盾を示す証拠が無ければ「証明済み」。ただし、
  SQL の出力の列が文の述べる列と違うなら「未証明」で、理由は「出力の列が仕様と違う」。出力の列の
  違いが取り消すのは「証明済み」だけで、反例も、ほかの理由も、違いが無いときと変わらない。
* 異常が無く、判定「証明済み」の証明があるが、仮定の矛盾を示す証拠もあれば「未証明」（理由:
  仮定の矛盾）。異常が無いので、その矛盾は、異常に数えられない矛盾である: その集合を含む集合
  （同じ集合を含む）についての、数えられる有効な証人がどこにも無い矛盾か、仕様に無い前提を使う
  証明に添えられていて数えられない矛盾（この場合は、有効な証人がどこかにあっても、ここに入る）。
* 異常が無く、判定「証明済み」の証明が無く、確認済みの反例があれば「反例あり」。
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
    if HasAnomaly c r p then (.notProved, [.conflictingEvidence])
    else if HasVerdict c r p .proved then
      if HasVerdict c r p .invalidAssumptions then (.notProved, [.invalidAssumptions])
      else if outputColumnsOk c r p then (.proved, [])
      else (.notProved, [.outputColumns])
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
theorem rowResult_proved_precheck (c : Checkers) (r : Request) (p : PropSpec) :
    rowResult c r p = .proved ↔
      propositionPrecheck c r p = none ∧ OutputColumnsValid c r p ∧
        HasVerdict c r p .proved ∧ ¬ HasVerdict c r p .refuted ∧ ¬ HasVerdict c r p .invalidAssumptions ∧ ¬ HasSatConflict c r p := by
  have hpc := hasVerdict_proved_checkedProof c r p
  unfold rowResult rowOutcome
  cases hg : propositionPrecheck c r p with
  | some x => simp
  | none =>
    have hA : HasAnomaly c r p ↔
        (HasCheckedProof c r p ∧ HasVerdict c r p .refuted) ∨ HasSatConflict c r p := by
      simp [HasAnomaly, HasConflict, hg]
    by_cases hp : HasVerdict c r p .proved <;>
      by_cases hr : HasVerdict c r p .refuted <;>
      by_cases hi : HasVerdict c r p .invalidAssumptions <;>
      by_cases hcp : HasCheckedProof c r p <;>
      by_cases hsc : HasSatConflict c r p <;>
      cases hco : outputColumnsOk c r p <;>
      by_cases he : (attemptsOf r p).isEmpty = true <;>
      simp [hA, hp, hr, hi, hcp, hsc, he, hco, ← outputColumnsOk_iff]
    all_goals exact absurd (hpc hp) hcp

/-- 変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 結果を出す対象の、要件の命題。例: 要件の事後条件「売上金額は負にならない」 -/
theorem rowResult_refuted_precheck (c : Checkers) (r : Request) (p : PropSpec) :
    rowResult c r p = .refuted ↔
      propositionPrecheck c r p = none ∧ HasVerdict c r p .refuted ∧ ¬ HasCheckedProof c r p ∧
        ¬ HasSatConflict c r p := by
  have hpc := hasVerdict_proved_checkedProof c r p
  unfold rowResult rowOutcome
  cases hg : propositionPrecheck c r p with
  | some x => simp
  | none =>
    have hA : HasAnomaly c r p ↔
        (HasCheckedProof c r p ∧ HasVerdict c r p .refuted) ∨ HasSatConflict c r p := by
      simp [HasAnomaly, HasConflict, hg]
    by_cases hp : HasVerdict c r p .proved <;>
      by_cases hr : HasVerdict c r p .refuted <;>
      by_cases hi : HasVerdict c r p .invalidAssumptions <;>
      by_cases hcp : HasCheckedProof c r p <;>
      by_cases hsc : HasSatConflict c r p <;>
      cases outputColumnsOk c r p <;>
      by_cases he : (attemptsOf r p).isEmpty = true <;>
      simp [hA, hp, hr, hi, hcp, hsc, he]
    all_goals exact absurd (hpc hp) hcp

/-- 題名: 結果が「反例あり」の命題には、判定「証明済み」の証拠が無い

**「反例あり」と報告された命題には、判定「証明済み」の証拠は無い。** 検査と監査を通り明示
された前提だけを使う証明が無いという条件は、判定「証明済み」の証拠が無いという条件を含む。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 結果が「反例あり」と報告された、要件の命題。例: 要件の事後条件「売上金額は負にならない」 -/
theorem rowResult_refuted_not_proved (c : Checkers) (r : Request) (p : PropSpec)
    (h : rowResult c r p = .refuted) : ¬ HasVerdict c r p .proved :=
  fun hp => ((rowResult_refuted_precheck c r p).1 h).2.2.1 (hasVerdict_proved_checkedProof c r p hp)

/-- 題名: 命題の結果が「証明済み」になるのは、検査が形式化された意味論の中で行え、検査を通った証明があり、食い違う証拠が無いとき、かつそのときに限る

**「証明済み」と報告されるのは、その命題の検査が形式化された意味論の中で行われ、検査を
通った証明があり、食い違う証拠が無いとき、かつそのときに限る。** 形式化された意味論の中で
行われるとは、実装の版が検査済みで実行設定が対応範囲内にあり、依存閉包の全体が翻訳でき、命題の
文が対象テーブルとその列の型に合うことである。食い違う証拠が無いとは、その命題に確認済みの反例も
前提の矛盾を示す証拠も無く、その命題の証拠が、前提の充足可能性についての検査器の答えの食い違い
（ある前提の集合の有効な証人と、その集合に含まれる集合の有効な矛盾の証明。相手はほかの命題の証拠でもよい）に
加わっていないことである。これは検証がその命題に課す条件そのものである。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 結果を出す対象の、要件の命題。例: 要件の事後条件「売上金額は負にならない」 -/
theorem rowResult_proved_iff (c : Checkers) (r : Request) (p : PropSpec) :
    rowResult c r p = .proved ↔
      VersionValid c r.spec.target r.impl.version r.closureOrder ∧
      closureStatus c r.impl.version = .supported ∧ ReqTypeValid c r p ∧
      OutputColumnsValid c r p ∧
      ProvedNoConflict r.evidence (fun e => e.key == p.key)
        (evidenceVerdict c r.spec r.impl.version p) ∧
      ¬ HasSatConflict c r p := by
  rw [rowResult_proved_precheck, propositionPrecheck_none_iff, provedNoConflict_hasVerdict]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, hc, h4, h5, h6, h7⟩
    exact ⟨h1, h2, h3, hc, ⟨h4, h5, h6⟩, h7⟩
  · rintro ⟨h1, h2, h3, hc, ⟨h4, h5, h6⟩, h7⟩
    exact ⟨⟨h1, h2, h3⟩, hc, h4, h5, h6, h7⟩

/-- 題名: 命題の結果が「反例あり」になるのは、検査が形式化された意味論の中で行え、確認済みの反例があり、検査を通った証明も前提の食い違いも無いとき、かつそのときに限る

**「反例あり」と報告されるのは、その命題の検査が形式化された意味論の中で行われ、確認済みの
反例があり、検査と監査を通り明示された前提だけを使う証明が無いとき、かつそのときに限る。** 実装の
版が検査済みでない、対応範囲外である、命題の文が定義されていない、といった場合に「反例あり」とは
報告されない。充足可能性の証人の無い証明や、明示された前提の矛盾が示された証明であっても、検査と
監査を通り明示された前提だけを使うものが出されていれば、「反例あり」とは報告されない（証拠の矛盾
として扱う。`HasConflict`）。証拠が前提の充足可能性についての食い違いに加わっている命題
（`HasSatConflict`: その証拠が持つ有効な証人の集合に含まれる集合の矛盾の証明か、その証拠が持つ
有効な矛盾の証明の集合を含む集合の証人も、依頼の証拠のどこかで有効と判定されている）も、「反例
あり」とは報告されない。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 結果を出す対象の、要件の命題。例: 要件の事後条件「売上金額は負にならない」 -/
theorem rowResult_refuted_iff (c : Checkers) (r : Request) (p : PropSpec) :
    rowResult c r p = .refuted ↔
      VersionValid c r.spec.target r.impl.version r.closureOrder ∧
      closureStatus c r.impl.version = .supported ∧ ReqTypeValid c r p ∧
      HasVerdict c r p .refuted ∧ ¬ HasCheckedProof c r p ∧ ¬ HasSatConflict c r p := by
  rw [rowResult_refuted_precheck, propositionPrecheck_none_iff, and_assoc, and_assoc]

/-- 意味: 検査器一式の、SQL の出力の列の読み取りだけを `f` に替えたもの。 -/
def Checkers.withOutputColumns (c : Checkers) (f : Digest → String → Option (List OutputColumn)) :
    Checkers := { c with outputColumns := f }

/-- 題名: SQL の出力の列が何であっても、命題の結果が「反例あり」かどうかは変わらない

**A difference of the output columns hides no counterexample.** The result "counterexample" is the
same whatever columns the SQL gives; the difference is reported beside it and withholds only "proved".

変数:
* `c` — 信頼する検査器一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily についての依頼
* `p` — 要件の命題。例: 要件の事後条件「売上金額は負にならない」
* `f` — SQL の出力の列の、別の読み取り結果。例: 2 つの列の名前を入れ替えたもの -/
theorem outputColumns_hide_no_counterexample (c : Checkers) (r : Request) (p : PropSpec)
    (f : Digest → String → Option (List OutputColumn)) :
    rowResult (c.withOutputColumns f) r p = .refuted ↔ rowResult c r p = .refuted := by
  rw [rowResult_refuted_precheck, rowResult_refuted_precheck]
  exact Iff.rfl

/-- 題名: （検査器が健全なら）結果が「証明済み」の命題は、その証明目標が明示された前提のもとで成り立ち、前提は同時に成り立ちうる

**「証明済み」と報告された命題は、検査した実装について証明されている。** 検査器が健全な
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
      OutputColumnsValid c r p ∧
    (genGoal r.spec r.impl.version p (r.spec.statedFor p)).denote E ∧
    satDenote E (r.spec.statedFor p) := by
  obtain ⟨hver, hs, hty, hcol, ⟨⟨e, _, _, hv⟩, _⟩, _⟩ := (rowResult_proved_iff c r p).1 h
  exact ⟨hver, hs, hty, hcol, proved_semantics E c hc hv⟩

/-- 題名: （検査器が健全なら）結果が「反例あり」の命題は、その証明目標が明示された前提のもとで成り立たない

**「反例あり」と報告された命題は、形式モデルの上で成り立たない。** 検査器が健全なとき:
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

/-- 題名: （検査器が健全なら）結果が「反例あり」の命題は、文が定義され、検査した版の意味論のもとで要件そのものが成り立たない

**「反例あり」は、文の定義が無いことからは生じない。** 検査器が健全なとき: 「反例あり」と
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

/-- 題名: 命題に出された証拠がどれもツールの失敗・対応範囲外・時間切れ・打ち切りなら（証拠が無い場合を含む）、結果は「未証明」である

**技術的な失敗、対応範囲外、時間切れ、探索の打ち切りだけからは、証明済みにも反例ありにも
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
  have hna : ¬ HasAnomaly c r p := by
    rintro (⟨_, _, hr⟩ | ⟨⟨e, he, hk, S, _, hs⟩, _⟩)
    · exact hnr hr
    · have hun : statedSatOf c r.spec r.impl.version p e = .unchecked ∧
          usedSatOf c r.spec r.impl.version p e = .unchecked := by
        unfold statedSatOf usedSatOf
        rcases h e he hk with h' | h' | h' | h' <;> rw [h'] <;> exact ⟨rfl, rfl⟩
      rcases hs with ⟨⟨_, hs⟩ | ⟨_, hs⟩, _⟩ | ⟨⟨_, hs⟩ | ⟨_, hs⟩, _⟩ <;>
        simp [hun.1, hun.2] at hs
  unfold rowResult rowOutcome
  cases hg : propositionPrecheck c r p with
  | some x => rfl
  | none =>
    by_cases he : (attemptsOf r p).isEmpty = true <;> simp [hna, hnp, hnr, he]

/-- 題名: 検査を形式化された意味論の中で行えない命題は「未証明」で、理由はその行えない理由だけである

**検査が形式化された意味論の中で行えない命題は「未証明」で、理由はその行えない理由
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

/-- 題名: 実装の版の入力は使えるが、実行環境か依存閉包が対応範囲外なら、どの命題も「未証明」で、理由は「対応範囲外」だけである

**実行環境か依存閉包が対応範囲外なら、どの命題も「未証明」で、理由は「対応範囲外」である。**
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

/-- 題名: 実装の版の入力が使えないなら、どの命題も「未証明」で、理由は「入力が使えない」だけである

**実装の版の入力が使えないなら、どの命題も「未証明」で、理由は「入力が使えない」である。**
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

/-- 題名: 命題の行に理由が 1 つも無いのは、その結果が「未証明」でないとき、かつそのときに限る

**未証明の結果には必ず理由があり、理由があるのは未証明の結果だけである。**

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 結果を出す対象の、要件の命題。例: 要件 REQ-SALES-01 の事後条件「売上金額は負にならない」 -/
theorem rowReasons_nil_iff (c : Checkers) (r : Request) (p : PropSpec) :
    rowReasons c r p = [] ↔ rowResult c r p ≠ .notProved := by
  by_cases ha : HasAnomaly c r p
  · have hg := hasAnomaly_precheck c r p ha
    simp [rowReasons, rowResult, rowOutcome, hg, ha]
  unfold rowReasons rowResult rowOutcome
  cases hg : propositionPrecheck c r p with
  | some x => simp
  | none =>
  by_cases hp : HasVerdict c r p .proved <;>
    by_cases hr : HasVerdict c r p .refuted <;>
    by_cases hi : HasVerdict c r p .invalidAssumptions <;>
    cases outputColumnsOk c r p <;>
    by_cases he : (attemptsOf r p).isEmpty = true <;> simp [ha, hp, hr, hi, he]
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

/-- 題名: 理由「証拠なし」が挙がるのは、検査が形式化された意味論の中で行え、その命題への証拠が 1 件も無いとき、かつそのときに限る

**「証拠なし」が理由に挙がるのは、その命題の検査が形式化された意味論の中で行え、その命題への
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
      have hna : ¬ HasAnomaly c r p := by
        rintro (⟨_, _, hr⟩ | ⟨⟨e, hev, hk, _⟩, _⟩)
        · exact hnone hall _ hr
        · exact hall e hev hk
      simpa [he, hna, hnone hall] using hall
    · have hall : ¬ ∀ e ∈ r.evidence, e.key ≠ p.key := fun h => he (hemp.2 h)
      by_cases ha : HasAnomaly c r p <;>
        by_cases hp : HasVerdict c r p .proved <;>
        by_cases hr : HasVerdict c r p .refuted <;>
        by_cases hi : HasVerdict c r p .invalidAssumptions <;>
        cases outputColumnsOk c r p <;>
        simp [ha, hp, hr, hi, he, hall, hreason]
  | some x => rcases propositionPrecheck_some c r p x hg with rfl | rfl <;> simp

/-- 題名: 理由「証拠の食い違い」が挙がるのは、その命題に技術的な異常があるとき、かつそのときに限る

**「証拠の食い違い」が理由に挙がるのは、その命題に検証の仕組みの技術的な異常があるとき、
かつそのときに限る。** 異常とは、検査と監査を通り明示された前提だけを使う証明と確認済みの反例の
両方が出されていること（証拠の矛盾）、または、その命題の証拠が前提の充足可能性についての食い
違いに加わっていること（有効な証人を持ち、その集合に含まれる集合の矛盾の証明も依頼の証拠の
どこかで有効と判定されている。または、有効な矛盾の証明を持ち、その集合を含む集合の証人もどこかで
有効と判定されている。相手はほかの命題の証拠でもよい）（`HasAnomaly`）。この理由が挙がる検証は
「処理エラー」（終了コード 5）で終わる（`exit_failure_iff`）。前提の矛盾だけが示されていて、その
集合を含む集合（同じ集合を含む）についての有効な証人がどこにも無い場合は、この理由ではなく「仮定の矛盾」が挙がり、命題が未証明であるに
とどまる。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 理由を出す対象の、要件の命題。例: 要件 REQ-SALES-01 の事後条件「売上金額は負にならない」 -/
theorem rowReasons_conflicting_iff (c : Checkers) (r : Request) (p : PropSpec) :
    .conflictingEvidence ∈ rowReasons c r p ↔ HasAnomaly c r p := by
  have hreason : ∀ e : ProofEvidence,
      (evidenceVerdict c r.spec r.impl.version p e).reason ≠ some .conflictingEvidence :=
    fun e => (Verdict.reason_of_evidence _).2.1
  by_cases ha : HasAnomaly c r p
  · have hg := hasAnomaly_precheck c r p ha
    simp [rowReasons, rowOutcome, hg, ha]
  unfold rowReasons rowOutcome
  cases hg : propositionPrecheck c r p with
  | some x => rcases propositionPrecheck_some c r p x hg with rfl | rfl <;> simp [ha]
  | none =>
    by_cases hp : HasVerdict c r p .proved <;>
      by_cases hr : HasVerdict c r p .refuted <;>
      by_cases hi : HasVerdict c r p .invalidAssumptions <;>
      cases outputColumnsOk c r p <;>
      by_cases he : (attemptsOf r p).isEmpty = true <;> simp [ha, hp, hr, hi, he, hreason]

/-! ### The stated assumptions the accepted proofs use

A proof artifact names the assumptions it uses (`Artifact.proof prf used`), and the goal
the kernel checks is generated from exactly that set (`genGoal s v p used`). The checked
statement therefore has the used assumptions, and no others, as its hypotheses. "Used" in
the report means: **a hypothesis of the goal that an accepted proof proves**. This is an
upper bound of what the proof logically depends on: a hypothesis of the checked goal may be
unnecessary for the proof. Declaring fewer assumptions than the proof needs is not possible
— the goal generated from the smaller set would not be proved by it, and anything else the
proof relies on must itself be proved or is rejected by the audit of axioms
(`CheckersSound.kernel`). How the engine extracts the set from a proof is part of the
implementation; whether it minimizes the set is not decided.

A proof may refer to a theorem about an upstream table by Lean's ordinary reference. Such a
theorem can be applied only if its hypotheses are available inside the proof: derived from
the hypotheses of the checked goal — the used, stated assumptions of this specification —
or proved. So the outside assumptions an upstream theorem rests on reach the report as
used assumptions of this verification, or the proof does not check
(`proved_goal_generated`, `rowUsed_checked_goal`). -/

/-- 意味: 命題 `p` について、今回受理された証明が使っている、明示された前提の一覧。命題の結果が
「証明済み」のとき、その命題の証拠のうち判定が「証明済み」の証明のどれかが使う前提（その命題に
明示された前提のうちのもの）。結果が「証明済み」でなければ空: 受理された証明が無いので、何が
使われたとも言わない。「使う」とは、検査された証明目標の仮定に入っていることである。

例: 明示された前提が A1 と A2 で、受理された証明が A1 だけを仮定に持つ目標を証明していれば、A1。 -/
def rowUsed (c : Checkers) (r : Request) (p : PropSpec) : AssumptionSet :=
  if rowResult c r p = .proved then
    (r.spec.statedFor p).filter fun a => (attemptsOf r p).any fun e =>
      evidenceVerdict c r.spec r.impl.version p e == .proved && e.artifact.used.contains a
  else []

/-- 題名: 命題の「受理された証明が使う前提」にあるのは、結果が「証明済み」の命題で、判定「証明済み」の証明のどれかが使うと申告した前提である

**受理された証明が使う前提の一覧にあるのは、結果が「証明済み」の命題について、判定が
「証明済み」の証明のどれかが使う前提であり、それに限る。**

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題。例: 要件 REQ-SALES-01 の事後条件
* `a` — 前提。例: 前提 A1
* `e` — その命題に出された証拠のうち、判定が「証明済み」のもの。例: A1 だけを使う証明
* `prf` — その証明の識別子。例: 提出された証明ファイルの識別子
* `used` — その証明が使う前提の一覧。例: A1 -/
theorem mem_rowUsed_iff (c : Checkers) (r : Request) (p : PropSpec) (a : String × Digest) :
    a ∈ rowUsed c r p ↔ rowResult c r p = .proved ∧
      ∃ e ∈ r.evidence, e.key = p.key ∧ evidenceVerdict c r.spec r.impl.version p e = .proved ∧
        ∃ prf used, e.artifact = .proof prf used ∧ a ∈ used := by
  unfold rowUsed
  by_cases hr : rowResult c r p = .proved
  · simp only [hr, ↓reduceIte, List.mem_filter, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      List.contains_iff_mem, true_and]
    constructor
    · rintro ⟨_, e, he, hv, hu⟩
      obtain ⟨hev, hk⟩ := List.mem_filter.1 he
      obtain ⟨prf, used, ha, _⟩ := observeWith_proved hv
      refine ⟨e, hev, by simpa using hk, hv, prf, used, ha, ?_⟩
      simpa [ha, Artifact.used] using hu
    · rintro ⟨e, hev, hk, hv, prf, used, ha, hu⟩
      obtain ⟨prf', used', ha', _, _, _, hw, _⟩ := observeWith_proved hv
      rw [ha] at ha'
      cases ha'
      exact ⟨withinStated_sub hw a hu, e, List.mem_filter.2 ⟨hev, by simpa using hk⟩, hv,
        by simp [ha, Artifact.used, hu]⟩
  · simp [hr]

/-- 題名: 命題の「受理された証明が使う前提」は、どれもその命題に明示された前提である

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題。例: 要件 REQ-SALES-01 の事後条件
* `a` — 受理された証明が使う前提。例: 前提 A1 -/
theorem rowUsed_sub_stated (c : Checkers) (r : Request) (p : PropSpec) :
    ∀ a ∈ rowUsed c r p, a ∈ r.spec.statedFor p := by
  intro a ha
  unfold rowUsed at ha
  split at ha
  · exact (List.mem_filter.1 ha).1
  · cases ha

/-- 題名: 「使われた」と報告される前提は、カーネルと監査を通った証明の、今回生成した証明目標の仮定である

**「使われた」と報告される前提は、検査された証明目標の仮定である。** 受理された証明が使う
前提の一覧にある前提それぞれについて、その命題に出された証明で、次を満たすものがある: その証明は
その前提を使うと申告し、申告した証明目標は、申告した前提の一覧から今回生成した証明目標であり、
カーネルの検査と依存の監査を通っており、その目標の仮定は申告した前提の一覧そのもので、どれも
命題に明示された前提である。目標の仮定に入っていることは、証明が論理的にその前提を必要とする
ことまでは意味しない（上界である）。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題。例: 要件 REQ-SALES-01 の事後条件
* `a` — 受理された証明が使う前提。例: 前提 A1
* `e` — その前提を使う、受理された証明の証拠。例: A1 だけを使う証明
* `prf` — その証明の識別子。例: 提出された証明ファイルの識別子
* `used` — その証明が使う前提の一覧。例: A1
* `x` — その一覧の中の前提。例: A1 -/
theorem rowUsed_checked_goal (c : Checkers) (r : Request) (p : PropSpec) (a : String × Digest)
    (h : a ∈ rowUsed c r p) :
    ∃ e ∈ r.evidence, e.key = p.key ∧ ∃ prf used, e.artifact = .proof prf used ∧ a ∈ used ∧
      e.goal = genGoal r.spec r.impl.version p used ∧
      c.kernel (genGoal r.spec r.impl.version p used) prf = true ∧ c.audit prf = true ∧
      (genGoal r.spec r.impl.version p used).assumptions = used ∧
      ∀ x ∈ used, x ∈ r.spec.statedFor p := by
  obtain ⟨_, e, he, hk, hv, prf, used, ha, hu⟩ := (mem_rowUsed_iff c r p a).1 h
  obtain ⟨prf', used', ha', hg, hker, haud, hw, _⟩ := observeWith_proved hv
  rw [ha] at ha'
  cases ha'
  exact ⟨e, he, hk, prf, used, ha, hu, hg, hker, haud, rfl, withinStated_sub hw⟩

/-- 題名: （検査器が健全なら）結果が「証明済み」の命題の証明目標は、受理された証明が使う前提だけを仮定にしても成り立つ

**「証明済み」の命題は、受理された証明が使う前提だけのもとで成り立つ。** 検査器が健全な
とき: 結果が「証明済み」の命題について、今回生成した証明目標は、受理された証明が使う前提の一覧
だけを仮定にしても成り立つ。その命題に明示されているが、どの受理された証明も使っていない前提は、
この結果には要らない。それらの前提が成り立つことが示されたわけではない。

変数:
* `E` — 信頼される翻訳（コンパイル済み SQL と要件ライブラリが表す意味）。例: 要件の文の識別子を条件に対応づける翻訳
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 結果が「証明済み」の命題。例: 要件 REQ-SALES-01 の事後条件 -/
theorem rowUsed_sufficient (E : Elab) (c : Checkers) (hc : CheckersSound E c) (r : Request)
    (p : PropSpec) (h : rowResult c r p = .proved) :
    (genGoal r.spec r.impl.version p (rowUsed c r p)).denote E := by
  obtain ⟨_, _, ⟨e, he, hk, hv⟩, _⟩ := (rowResult_proved_precheck c r p).1 h
  obtain ⟨prf, used, ha, _, hker, haud, _, _⟩ := observeWith_proved hv
  exact denote_weaken E (genGoal r.spec r.impl.version p used) _
    (fun x hx => (mem_rowUsed_iff c r p x).2 ⟨h, e, he, hk, hv, prf, used, ha, hx⟩)
    (hc.kernel _ _ hker haud)

/-- 意味: 明示された前提が、今回の検証でどう使われたかの区分。「外部確認が必要」「今回の証明では
未使用」「使用状況が確定していない」のどれか一つ。「証明によって解消された」という区分は無い。

例: 受理された証明のどれかが仮定に持つ前提は「外部確認が必要」。 -/
inductive AssumptionUse where
  /-- 意味: 外部確認が必要。今回受理された証明のどれかが、この前提を仮定に持つ証明目標を証明して
  いる。その証明の結果は、この前提のもとでのものであり、前提が実データで成り立つかどうかは
  Flowtract の外で確かめる。 -/
  | needsConfirmation
  /-- 意味: 今回の証明では未使用。検証が成立していて（仕様のどの命題にも受理された証明があり）、
  その証明のどれもこの前提を仮定に持たない。この前提が成り立つことが示されたという意味ではない。
  検証の成立を妨げない。要件の見直しに使える補助情報である。 -/
  | unused
  /-- 意味: 使用状況が確定していない。この前提を使う受理された証明は無いが、検証が成立して
  いないので、未使用とは言えない。 -/
  | undetermined
  deriving DecidableEq, Repr

/-- 意味: 明示された前提 `a` の、今回の検証での使用の区分を決める。どれかの命題の受理された証明が
使っていれば「外部確認が必要」。そうでなく、検証が成立していれば「今回の証明では未使用」。
それ以外は「使用状況が確定していない」。

例: 命題が 2 件とも証明済みで検証が成立し、どちらの証明も前提 A2 を使っていなければ、A2 は
「今回の証明では未使用」。1 件が未証明なら、A2 は「使用状況が確定していない」。 -/
def assumptionUse (c : Checkers) (r : Request) (a : String × Digest) : AssumptionUse :=
  if r.spec.propositions.any (fun p => (rowUsed c r p).contains a) then .needsConfirmation
  else if verify c r then .unused
  else .undetermined

/-- 題名: 前提の使用の区分（外部確認が必要・今回の証明では未使用・確定していない）が決まる条件

**前提の使用の区分は、次のとおりに決まる。** 「外部確認が必要」は、どれかの命題の受理された
証明がその前提を使うとき。「今回の証明では未使用」は、どの命題の受理された証明もその前提を使わず、
かつ検証が成立しているとき。「使用状況が確定していない」は、どの受理された証明もその前提を
使わず、かつ検証が成立していないとき。それぞれ、かつそのときに限る。検証が成立していないときに、
前提が未使用と報告されることは無い。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `a` — 明示された前提。例: 前提 A2
* `p` — 仕様の命題。例: 要件 REQ-SALES-01 の事後条件 -/
theorem assumptionUse_iff (c : Checkers) (r : Request) (a : String × Digest) :
    (assumptionUse c r a = .needsConfirmation ↔ ∃ p ∈ r.spec.propositions, a ∈ rowUsed c r p) ∧
    (assumptionUse c r a = .unused ↔
      (∀ p ∈ r.spec.propositions, a ∉ rowUsed c r p) ∧ verify c r = true) ∧
    (assumptionUse c r a = .undetermined ↔
      (∀ p ∈ r.spec.propositions, a ∉ rowUsed c r p) ∧ verify c r ≠ true) := by
  have hu : r.spec.propositions.any (fun p => (rowUsed c r p).contains a) = true ↔
      ∃ p ∈ r.spec.propositions, a ∈ rowUsed c r p := by
    simp [List.any_eq_true]
  unfold assumptionUse
  by_cases h1 : r.spec.propositions.any (fun p => (rowUsed c r p).contains a) = true
  · have h1' := hu.1 h1
    simp only [h1, ↓reduceIte, true_iff, reduceCtorEq, false_iff]
    refine ⟨h1', fun h => ?_, fun h => ?_⟩ <;>
      (obtain ⟨p, hp, hm⟩ := h1'; exact h.1 p hp hm)
  · have h1' : ∀ p ∈ r.spec.propositions, a ∉ rowUsed c r p := fun p hp hm => h1 (hu.2 ⟨p, hp, hm⟩)
    cases h2 : verify c r with
    | true =>
      simp only [h1, ↓reduceIte, Bool.false_eq_true, reduceCtorEq, false_iff, true_iff]
      exact ⟨fun ⟨p, hp, hm⟩ => h1' p hp hm, ⟨h1', trivial⟩, fun h => h.2 rfl⟩
    | false =>
      simp only [h1, ↓reduceIte, Bool.false_eq_true, reduceCtorEq, false_iff, true_iff]
      exact ⟨fun ⟨p, hp, hm⟩ => h1' p hp hm, fun h => h.2, h1', Bool.false_ne_true⟩

/-- 意味: 明示された前提 `a` が、依頼の対象テーブルに対して何についての前提か（初期状態、更新前の
状態、ほかの入力）。前提の定義の宣言から決まる（`AssumptionDef.about`）。定義が無ければ「なし」。

例: 対象 `sales_daily` を内容を読むテーブルに宣言した前提は「更新前の状態」。 -/
def aboutOf (c : Checkers) (r : Request) (a : String × Digest) : Option AssumptionAbout :=
  (c.lib.assume a).map (·.about r.spec.target)

/-- 意味: 命題の行に載る、受理された証明が使う前提一件。前提と、それが対象テーブルに対して何に
ついての前提かの区分を持つ。

例: 前提 A1（ほかの入力について）。前提「更新前の `sales_daily` の注文 ID は重複しない」（更新前の
状態について）。 -/
structure UsedAssumption where
  /-- 意味: 受理された証明が使う前提（名前と定義の識別子）。 -/
  assumption : String × Digest
  /-- 意味: その前提が対象テーブルに対して何についての前提か。定義が無ければ「なし」。 -/
  about : Option AssumptionAbout
  deriving DecidableEq, Repr

/-! ### An incremental target: which runs a row speaks about

For a target that is an incremental node, the state of the table before the run is part of
the input, and a proposition may be proved under an assumption about that state. The
report says, per row, for which runs the accepted proofs of the row establish the
proposition — the runs from the absent table (first creation) and the runs on an existing
table (incremental run or, where allowed, full refresh) — as far as that follows from the
**declarations** of the assumptions the accepted proofs use (`AssumptionDef.about`). The
predicates of the assumptions are not read: where the answer depends on them, the report
says so (`RunCoverage.underPreState`) and never claims more
(`AssumptionDef.preState_scope_undetermined`). "Uses" is the conservative notion of this
file: being a hypothesis of the goal an accepted proof proves; an assumption so used need
not be logically necessary for the proposition, so a row may be reported as covering less
than what is in fact true of the SQL — never more. -/

/-- 意味: 増分更新の対象テーブルについて、命題の行の受理された証明が、ある種類の実行（テーブルが
無い状態からの実行、またはテーブルが既にある実行）のどこまでに及ぶか。受理された証明が使う前提の
宣言だけから決まり、前提の条件の中身は読まない。総合評価ではない。

例: 「ほかの入力」の前提だけを使う証明は、どちらの種類の実行についても「すべて」。 -/
inductive RunCoverage where
  /-- 意味: その種類の実行のすべてに及ぶ。受理された証明が使う前提（外部で確かめる前提）を満たす
  入力である限り、その種類のどの実行についても、命題が成り立つことが証明されている。 -/
  | every
  /-- 意味: その種類の実行のうち、入力が、受理された証明が使う「更新前の状態」の前提を満たす
  ものに限って及ぶ。その前提がどの状態で成り立つか（テーブルが無い状態で成り立つか、テーブルが
  あるどの状態で成り立つか、成り立つ状態があるか）は、宣言からは決まらないので、ここでは述べ
  ない。保存についての証明は、テーブルが既にある実行について、この形になる。 -/
  | underPreState
  /-- 意味: この行は、その種類の実行について何も確立していない。結果が「証明済み」でないか、
  受理された証明が使う「初期状態」の前提によって、証明がテーブルの無い状態からの実行に限られて
  いる。その種類の実行で命題が成り立たない、という意味ではない。 -/
  | nothing
  /-- 意味: 確定していない。受理された証明が使う前提に、定義が得られないものがあり、何についての
  前提かが分からない。 -/
  | undetermined
  deriving DecidableEq, Repr

/-- 意味: 増分更新の対象テーブルについての、命題の行の受理された証明が及ぶ範囲。テーブルがまだ
無い状態からの実行（初回の作成）についてと、テーブルが既にある実行（増分実行と、許されていれば
全件更新）についての二つ。

例: 「初期状態」の前提に依る証明は、初期状態について「すべて」、既にある実行について「何も確立
していない」。 -/
structure PreStateCoverage where
  /-- 意味: 対象テーブルがまだ無い状態からの実行（初回の作成）について。 -/
  initial : RunCoverage
  /-- 意味: 対象テーブルが既にある実行（増分実行と、宣言が許していれば全件更新）について。 -/
  update : RunCoverage
  deriving DecidableEq, Repr

/-- 意味: 命題の結果 `result` と、受理された証明が使う前提それぞれの区分 `abouts`（定義が無ければ
「なし」）から、証明が及ぶ範囲を決める。

* 結果が「証明済み」でなければ、どちらの種類の実行についても「何も確立していない」。
* 区分が分からない前提があれば、どちらも「確定していない」。
* 「初期状態」の前提があれば、既にある実行については「何も確立していない」。初期状態については、
  「更新前の状態」の前提もあれば「その前提を満たすものに限る」、無ければ「すべて」。
* 「初期状態」の前提が無く「更新前の状態」の前提があれば、どちらも「その前提を満たすものに限る」。
* 「ほかの入力」の前提だけなら（前提が無い場合を含む）、どちらも「すべて」。

例: 結果が「証明済み」で、使う前提が「ほかの入力」の A1 と「更新前の状態」の A2 なら、どちらの
種類の実行についても「その前提を満たすものに限る」。 -/
def coverageOf (result : Result) (abouts : List (Option AssumptionAbout)) : PreStateCoverage :=
  if result ≠ .proved then ⟨.nothing, .nothing⟩
  else if none ∈ abouts then ⟨.undetermined, .undetermined⟩
  else if some .initialState ∈ abouts then
    ⟨if some .preState ∈ abouts then .underPreState else .every, .nothing⟩
  else if some .preState ∈ abouts then ⟨.underPreState, .underPreState⟩
  else ⟨.every, .every⟩

/-- 題名: 証明が及ぶ実行の範囲の区分は、結果と、使う前提の区分から、次のとおり決まる

**証明が及ぶ範囲の区分は、結果と、使う前提の区分に、次のとおり対応する。**

(1) 結果が「証明済み」でなければ、どちらの種類の実行についても「何も確立していない」。
(2) 既にある実行について「すべて」になるのは、結果が「証明済み」で、使う前提がどれも「ほかの
入力」についてのものであるとき、かつそのときに限る。そのとき、初期状態についても「すべて」である。
(3) 初期状態について「すべて」になるのは、結果が「証明済み」で、使う前提のどれも区分が分かり、
「更新前の状態」についてのものが無いとき、かつそのときに限る。
(4) 結果が「証明済み」のとき、既にある実行について「何も確立していない」になるのは、使う前提の
どれも区分が分かり、「初期状態」についてのものがあるとき、かつそのときに限る。

変数:
* `result` — 命題の結果。例: 「証明済み」
* `abouts` — 受理された証明が使う前提それぞれの区分。例: 「ほかの入力」と「更新前の状態」
* `u` — その区分の一つ。例: 「ほかの入力」 -/
theorem coverageOf_spec (result : Result) (abouts : List (Option AssumptionAbout)) :
    (result ≠ .proved → coverageOf result abouts = ⟨.nothing, .nothing⟩) ∧
    ((coverageOf result abouts).update = .every ↔
      result = .proved ∧ ∀ u ∈ abouts, u = some .otherInputs) ∧
    ((coverageOf result abouts).update = .every → (coverageOf result abouts).initial = .every) ∧
    ((coverageOf result abouts).initial = .every ↔
      result = .proved ∧ none ∉ abouts ∧ some .preState ∉ abouts) ∧
    (result = .proved → ((coverageOf result abouts).update = .nothing ↔
      none ∉ abouts ∧ some .initialState ∈ abouts)) := by
  have hall : none ∉ abouts → some AssumptionAbout.initialState ∉ abouts →
      some AssumptionAbout.preState ∉ abouts → ∀ u ∈ abouts, u = some .otherInputs := by
    intro h0 h1 h2 u hu
    match u, hu with
    | none, hu => exact absurd hu h0
    | some .initialState, hu => exact absurd hu h1
    | some .preState, hu => exact absurd hu h2
    | some .otherInputs, _ => rfl
  unfold coverageOf
  by_cases hr : result = .proved <;> by_cases h0 : none ∈ abouts <;>
    by_cases h1 : some AssumptionAbout.initialState ∈ abouts <;>
    by_cases h2 : some AssumptionAbout.preState ∈ abouts <;>
    simp only [hr, h0, h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
      reduceCtorEq, false_iff, true_iff, false_and, true_and, and_true, and_false, imp_self,
      false_imp_iff, and_self, iff_false] <;>
    first
      | exact hall h0 h1 h2
      | exact fun h => by first | (have := h _ h0; cases this) | (have := h _ h1; cases this) | (have := h _ h2; cases this)
      | trivial

/-- 意味: 依頼の対象テーブルが増分更新のノードかどうか。検証する実装の版の依存閉包の記録で、
対象テーブルの名前を持つノードの定義を解決し、それが増分実行のための宣言を持てば真。対象の
ノードが依存閉包の記録に無いか、定義を解決できなければ偽（そのとき、どの命題も「証明済み」には
ならない）。

例: `sales_daily` の定義が、作成のクエリと、方式「追加」の増分クエリを持てば真。table や view なら偽。 -/
def targetIncremental (c : Checkers) (r : Request) : Bool :=
  match (r.impl.version.closure.lookup r.spec.target).bind c.resolve with
  | some P => P.incremental.isSome
  | none => false

/-- 意味: 命題 `p` の行に載る、受理された証明が及ぶ範囲。対象テーブルが増分更新のノードであれば、
命題の結果と、受理された証明が使う前提の区分から決まる範囲（`coverageOf`）。増分更新のノードで
なければ「なし」: 更新前の状態という考えが無いので、この項目そのものが無い。

例: 増分更新の `sales_daily` について、「初期状態」の前提に依る証明済みの命題は、初期状態に
ついて「すべて」、既にある実行について「何も確立していない」。 -/
def rowCoverage (c : Checkers) (r : Request) (p : PropSpec) : Option PreStateCoverage :=
  if targetIncremental c r then
    some (coverageOf (rowResult c r p) ((rowUsed c r p).map (aboutOf c r)))
  else none

/-- 意味: 検証報告書の中で、仕様の命題一つを表す行。命題の識別、命題の文、その命題に明示された
前提、利用者に示す結果、未証明のときの理由、提出された証拠の一覧、受理された証明が使う前提の
一覧を持つ。対象テーブルが増分更新のノードなら、受理された証明が及ぶ範囲も持つ。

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
  these. Which of them the accepted proofs use is in `used`.

  意味: この命題に対して仕様が明示している前提の一覧（全命題に共通の前提と、この命題だけの
  前提）。結果が「証明済み」のとき、命題はこれらの前提のもとで証明されている。そのうち受理された
  証明が実際に仮定に持つものは `used` に並ぶ。 -/
  assumptions : AssumptionSet
  /-- 意味: この命題について利用者に示す結果（証明済み、未証明、反例あり）。 -/
  result : Result
  /-- 意味: 結果が「未証明」である理由の一覧。結果が証明済みまたは反例ありなら空。 -/
  reasons : List NotProvedReason
  /-- 意味: この命題に対して提出された証拠それぞれの行。 -/
  attempts : List AttemptRow
  /-- The stated assumptions the accepted proofs of the proposition use (`rowUsed`), each
  with what it is about relative to the target table. Empty unless the result is "proved".

  意味: この命題の受理された証明が使う前提の一覧。前提それぞれに、対象テーブルに対して何についての
  前提か（初期状態、更新前の状態、ほかの入力）を添える。結果が「証明済み」でなければ空。増分更新の
  対象テーブルでは、ここから証明の種類が読める: 「初期状態」の前提に依る証明は、テーブルがまだ
  無い状態からの実行だけについての証明。「更新前の状態」の前提に依る証明は、更新前の状態がその
  前提を満たすときに限った証明（保存についての証明は、この形である）で、それだけでは過去のすべての
  実行の後に性質が成り立つことの証明にはならない（`Pipeline.invariant_after_runs`、
  `Pipeline.preservation_alone_insufficient`）。どちらの前提にも依らない証明は、どの更新前の状態に
  ついても成り立つ。「ほかの入力」の前提は、外部で確かめる通常の前提である。 -/
  used : List UsedAssumption
  /-- For an incremental target: for which runs — from the absent table, on an existing
  table — the accepted proofs of the row establish the proposition, as far as the
  declarations of the used assumptions determine it. Absent for any other target.

  意味: 対象テーブルが増分更新のノードのとき、この命題の受理された証明が及ぶ範囲。テーブルが
  まだ無い状態からの実行についてと、テーブルが既にある実行についての二つを、「すべて」「使う
  『更新前の状態』の前提を満たすものに限る」「何も確立していない」「確定していない」のどれかで
  示す。使う前提の宣言だけから機械的に決まる。対象テーブルが増分更新のノードでなければ「なし」。
  「すべて」「限る」は、受理された証明が使う前提（`used`。外部で確かめる）のもとでのことである。
  どちらの種類の実行についても範囲が示されていても、それだけでは、繰り返し実行した後に性質が
  成り立つことの証明にはならない（`goals_invariant_after_runs` が要る関係を述べる）。 -/
  coverage : Option PreStateCoverage
  deriving DecidableEq, Repr

/-- 意味: 検証の依頼と命題一つから、報告書のその命題の行を作る関数。命題の識別・文・前提を
そのまま写し、結果と理由と、その命題に提出された証拠すべての行を付ける。

例: 要件 REQ-SALES-01 の事後条件に証明が二件提出されていれば、証拠の行を二つ持つ行ができる。 -/
def obligationRow (c : Checkers) (r : Request) (p : PropSpec) : ObligationRow :=
  ⟨p.key, p.statement, r.spec.statedFor p, rowResult c r p, rowReasons c r p,
    (attemptsOf r p).map (attemptRow c r p),
    (rowUsed c r p).map (fun a => ⟨a, aboutOf c r a⟩), rowCoverage c r p⟩

/-- 題名: 命題の行の「使う前提」は、受理された証明が使う前提それぞれに、宣言から決まる区分を添えたものである

**命題の行の「受理された証明が使う前提」は、受理された証明が使う前提それぞれに、その前提の
宣言から決まる区分を添えたものである。**

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題。例: 要件 REQ-SALES-01 の事後条件
* `u` — 行に載る前提一件。例: 前提 A1（ほかの入力について） -/
theorem row_used_iff (c : Checkers) (r : Request) (p : PropSpec) (u : UsedAssumption) :
    u ∈ (obligationRow c r p).used ↔
      u.assumption ∈ rowUsed c r p ∧ u.about = aboutOf c r u.assumption := by
  simp only [obligationRow, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ha, rfl⟩
  · rintro ⟨ha, hab⟩
    exact ⟨u.assumption, ha, by cases u; simp_all⟩

/-- 題名: （検査器が健全なら）使う前提がどれも「ほかの入力」についてなら、その前提が満たされるかは、対象テーブルの更新前の状態を差し替えても変わらない

**（検査器が健全なとき）対象テーブルの更新前の状態についての前提に依らない証明は、どの更新前の状態にも及ぶ。**
検査器が健全なとき: 命題の行の「受理された証明が使う前提」がどれも「ほかの入力」についての前提
なら、その前提の一覧が満たされるかどうかは、入力データベースの対象テーブルの更新前の状態を
どう差し替えても（テーブルが無い場合を含む）変わらない。その一覧を仮定に持つ証明目標は成り立つ
（`rowUsed_sufficient`）ので、この証明は初回の実行にも、テーブルが既にある実行にも当てはまる。

変数:
* `E` — 信頼される翻訳。例: 前提の識別子を条件に対応づける翻訳
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題。例: 要件 REQ-SALES-01 の事後条件
* `u` — 行に載る前提一件。例: 前提 A1（ほかの入力について）
* `db` — 入力データベース。例: `raw.orders` に 3 行、`sales_daily` に 2 行
* `pre` — 差し替える更新前の状態。例: テーブルが無い -/
theorem row_covers_every_prestate (E : Elab) (c : Checkers) (hc : CheckersSound E c)
    (r : Request) (p : PropSpec)
    (h : ∀ u ∈ (obligationRow c r p).used, u.about = some .otherInputs)
    (db : Database) (pre : PreState) :
    asDenote E (rowUsed c r p) (withPre db r.spec.target pre) ↔ asDenote E (rowUsed c r p) db := by
  refine asDenote_any_prestate E _ _ (fun a ha d hd => ?_) db pre
  have := h ⟨a, aboutOf c r a⟩ ((row_used_iff c r p _).2 ⟨ha, rfl⟩)
  simp only [aboutOf, hc.lib, hd, Option.map_some, Option.some.injEq] at this
  exact this

/-- 題名: （検査器が健全なら）使う前提に「初期状態」の前提があれば、使う前提をすべて満たすどの入力にも対象テーブルは無い

**「初期状態」の前提に依る証明は、対象テーブルがまだ無い状態からの実行だけについての証明で
ある。** 検査器が健全なとき: 命題の行の「受理された証明が使う前提」に「初期状態」の前提があれば、
その前提の一覧を満たすどの入力でも、対象テーブルは存在しない。テーブルが既にある実行については、
この証明は何も述べない。

変数:
* `E` — 信頼される翻訳。例: 前提の識別子を条件に対応づける翻訳
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題。例: 要件 REQ-SALES-01 の事後条件
* `u` — 行に載る「初期状態」の前提。例: `sales_daily` を存在しないと宣言した前提
* `db` — 受理された証明が使う前提を満たす入力データベース。例: `sales_daily` が無い入力 -/
theorem row_initial_state_only (E : Elab) (c : Checkers) (hc : CheckersSound E c)
    (r : Request) (p : PropSpec) (u : UsedAssumption) (hu : u ∈ (obligationRow c r p).used)
    (hi : u.about = some .initialState) (db : Database) (h : asDenote E (rowUsed c r p) db) :
    db r.spec.target = none := by
  obtain ⟨hm, hab⟩ := (row_used_iff c r p u).1 hu
  rw [hi] at hab
  cases hd : c.lib.assume u.assumption with
  | none => simp [aboutOf, hd] at hab
  | some d =>
    simp only [aboutOf, hd, Option.map_some, Option.some.injEq] at hab
    exact asDenote_initialState E _ _ u.assumption hm d (hc.lib ▸ hd) hab.symm db h

/-- 題名: 行の範囲がどちらかの種類の実行について「何も確立していない」以外なら、その命題は「証明済み」である

**結果が「証明済み」でない命題の行は、どの種類の実行についても、何も確立していないと示す。**
対象テーブルが増分更新のノードのとき: 行の範囲が、初期状態についてか既にある実行についてかの
どちらかで「何も確立していない」以外であれば、その命題の結果は「証明済み」である。未証明の行や
反例のある行が、どれかの実行を覆うと示されることは無い。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 増分更新の対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題。例: 要件 REQ-SALES-01 の事後条件
* `cv` — その命題の行に載る範囲。例: 初期状態について「すべて」、既にある実行について「何も確立していない」 -/
theorem coverage_only_proved (c : Checkers) (r : Request) (p : PropSpec) (cv : PreStateCoverage)
    (h : rowCoverage c r p = some cv) (hne : cv.initial ≠ .nothing ∨ cv.update ≠ .nothing) :
    rowResult c r p = .proved := by
  unfold rowCoverage at h
  split at h
  · cases h
    apply Classical.byContradiction
    intro hr
    rw [(coverageOf_spec _ _).1 hr] at hne
    rcases hne with h | h <;> exact h rfl
  · cases h

/-- 題名: （検査器が健全なら）既にある実行について「すべて」と示された事後条件の命題は、受理された証明が使う前提を満たす入力で、対象テーブルのどの更新前の状態からの成功した実行についても成り立つ

**既にある実行について「すべて」と示された事後条件の命題は、対象テーブルのどの更新前の状態
から始まる実行についても成り立つ。** 検査器が健全なとき: 行の範囲が、既にある実行について
「すべて」であれば、命題の文の定義と実装の版の意味が得られ、受理された証明が使う前提を満たす
どの入力についても、その入力の対象テーブルの更新前の状態をどう差し替えても（テーブルが無い場合を
含む）、成功した実行の結果は要件の条件を満たす。受理された証明が使う前提はどれも「ほかの入力」に
ついてのもので、更新前の状態を差し替えても成否が変わらないからである。使う前提（外部で確かめる）の
もとでのことであり、初回の作成、増分実行、許されていれば全件更新のどの実行にも当てはまる。

変数:
* `E` — 信頼される翻訳（コンパイル済み SQL と要件ライブラリが表す意味）。例: 要件の文の識別子を条件に対応づける翻訳
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 増分更新の対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題（事後条件）。例: 要件 REQ-SALES-01 の事後条件
* `cv` — その命題の行に載る範囲。例: どちらの種類の実行についても「すべて」
* `rd` — 命題の文の定義。例: `sales_daily` の「金額は負にならない」の定義
* `sem` — 実装の版の、対象テーブルについての意味。例: 依存閉包の定義が定める入力と結果の関係
* `db` — 受理された証明が使う前提を満たす入力データベース。例: `raw.orders` に 3 行ある入力
* `pre` — 差し替える、対象テーブルの更新前の状態。例: テーブルが無い、または 2 行ある
* `t` — 成功した実行の結果のテーブル。例: 3 行 -/
theorem coverage_every_prestate (E : Elab) (c : Checkers) (hc : CheckersSound E c)
    (r : Request) (p : PropSpec) (hk : p.kind = .post) (cv : PreStateCoverage)
    (h : rowCoverage c r p = some cv) (hu : cv.update = .every) :
    ∃ rd sem, E.lib.req p.statement = some rd ∧ rd.target = r.spec.target ∧
      versionSem E r.impl.version r.spec.target = some sem ∧
      ∀ (db : Database) (pre : PreState) (t : Table), asDenote E (rowUsed c r p) db →
        sem (withPre db r.spec.target pre) (.success t) →
        rd.post (withPre db r.spec.target pre) t := by
  have hpr := coverage_only_proved c r p cv h (Or.inr (by rw [hu]; decide))
  unfold rowCoverage at h
  split at h
  · cases h
    have hall := ((coverageOf_spec _ _).2.1.1 hu).2
    have hg := rowUsed_sufficient E c hc r p hpr
    simp only [Goal.denote, genGoal, hk] at hg
    obtain ⟨rd, sem, h1, h2, h3, hpc⟩ := hg
    refine ⟨rd, sem, h1, h2, h3, fun db pre t ha hr => hpc _ _ ?_ hr⟩
    refine (row_covers_every_prestate E c hc r p (fun u hu' => ?_) db pre).2 ha
    obtain ⟨hm, hab⟩ := (row_used_iff c r p u).1 hu'
    rw [hab]
    exact hall _ (List.mem_map.2 ⟨_, hm, rfl⟩)
  · cases h

/-- 題名: （検査器が健全なら）証明済みで、既にある実行について「何も確立していない」行の証明は、対象テーブルが無い入力だけについて述べる

**結果が「証明済み」で、既にある実行について「何も確立していない」と示された行の証明は、
対象テーブルがまだ無い状態からの実行だけについての証明である。** 検査器が健全なとき:
受理された証明が使う前提を満たすどの入力でも、対象テーブルは存在しない。テーブルが既にある実行
（増分実行、全件更新）については、この行は何も述べていない。

変数:
* `E` — 信頼される翻訳。例: 前提の識別子を条件に対応づける翻訳
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 増分更新の対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 結果が「証明済み」の命題。例: 要件 REQ-SALES-01 の事後条件
* `cv` — その命題の行に載る範囲。例: 初期状態について「すべて」、既にある実行について「何も確立していない」
* `db` — 受理された証明が使う前提を満たす入力データベース。例: `sales_daily` が無い入力 -/
theorem coverage_update_nothing (E : Elab) (c : Checkers) (hc : CheckersSound E c)
    (r : Request) (p : PropSpec) (hpr : rowResult c r p = .proved) (cv : PreStateCoverage)
    (h : rowCoverage c r p = some cv) (hu : cv.update = .nothing)
    (db : Database) (ha : asDenote E (rowUsed c r p) db) : db r.spec.target = none := by
  unfold rowCoverage at h
  split at h
  · cases h
    obtain ⟨a, hm, hab⟩ := List.mem_map.1 (((coverageOf_spec _ _).2.2.2.2 hpr).1 hu).2
    exact row_initial_state_only E c hc r p ⟨a, aboutOf c r a⟩
      ((row_used_iff c r p _).2 ⟨hm, rfl⟩) hab db ha
  · cases h

/-! ### An incremental target: the rows of one statement together

The same statement may be given to several propositions of a specification: typically one
proved under an assumption "the table does not exist" (the initial state) and one proved
under an assumption about the state before the run (preservation). The summary below puts
the rows of one statement and kind side by side: which rows establish it for the runs from
the absent table, which for the runs on an existing table, and on which used assumptions
each rests. It is derived from the rows, holds no judgement of its own and no rating, and
does not exist for a target that is not incremental. -/

/-- 意味: 文ごとのまとめに載る、命題の行一件。命題の識別、その種類の実行に及ぶ範囲（「すべて」
「使う『更新前の状態』の前提を満たすものに限る」「確定していない」のどれか）、受理された証明が
使う前提の一覧を持つ。

例: 要件 REQ-SALES-02 の事後条件、「その前提を満たすものに限る」、使う前提は「更新前の
`sales_daily` の注文 ID は重複しない」と A1。 -/
structure CoveringRow where
  /-- 意味: 命題の識別（要件 ID と保証の種類の組）。 -/
  key : String × ObligationKind
  /-- 意味: その行の受理された証明が、その種類の実行に及ぶ範囲。「何も確立していない」の行は
  載らない。 -/
  coverage : RunCoverage
  /-- 意味: その行の受理された証明が使う前提の一覧（区分つき）。この範囲は、これらの前提の
  もとでのものである。 -/
  used : List UsedAssumption
  deriving DecidableEq, Repr

/-- 意味: 増分更新の対象テーブルについての、文ごとのまとめ一件。命題の文と保証の種類、その文と
種類を持つ命題の行のうち、テーブルがまだ無い状態からの実行について何かを確立している行の一覧と、
テーブルが既にある実行について何かを確立している行の一覧を持つ。一覧が空なら、その種類の実行に
ついて、この文を確立している証明は今回の検証に無い。評価や点数は持たない。

例: 文「注文 ID は重複しない」（事後条件）について、初期状態の側に REQ-SALES-01 の行（「すべて」）、
既にある実行の側に REQ-SALES-02 の行（「その前提を満たすものに限る」）。 -/
structure StatementCoverage where
  /-- 意味: 命題の文を指す識別子。 -/
  statement : Digest
  /-- 意味: 保証の種類（事後条件か、実行成功の保証か）。 -/
  kind : ObligationKind
  /-- 意味: この文と種類を持つ命題の行のうち、対象テーブルがまだ無い状態からの実行について、
  範囲が「何も確立していない」でないもの。 -/
  initial : List CoveringRow
  /-- 意味: この文と種類を持つ命題の行のうち、対象テーブルが既にある実行について、範囲が「何も
  確立していない」でないもの。 -/
  update : List CoveringRow
  deriving DecidableEq, Repr

/-- 意味: 命題の行の並びから、文 `st`・種類 `k` を持ち、範囲を持ち、`sel` が選ぶ種類の実行に
ついての範囲が「何も確立していない」でない行を、まとめの行にして集める。

例: `sel` が「既にある実行について」なら、保存についての証明済みの行が集まる。 -/
def coveringRows (rows : List ObligationRow) (st : Digest) (k : ObligationKind)
    (sel : PreStateCoverage → RunCoverage) : List CoveringRow :=
  rows.filterMap fun row =>
    match row.coverage with
    | some cv =>
      if row.statement = st ∧ row.key.2 = k ∧ sel cv ≠ .nothing
      then some ⟨row.key, sel cv, row.used⟩ else none
    | none => none

/-- 意味: 命題の行の並びから読み取る、文ごとのまとめの一覧。範囲を持つ行（対象テーブルが増分更新の
ノードであるときの行）に現れる文と種類の組それぞれ（同じ組は一度だけ）について、まとめ一件を
作る。行にある情報だけから決まる。範囲を持つ行が無ければ空。

例: 同じ文を持つ命題が 2 件（初期状態についてと保存について）あれば、その文についてのまとめ一件。 -/
def statementCoverageOf (rows : List ObligationRow) : List StatementCoverage :=
  (((rows.filter (·.coverage.isSome)).map fun row => (row.statement, row.key.2)).eraseDups).map
    fun sk => ⟨sk.1, sk.2, coveringRows rows sk.1 sk.2 (·.initial),
      coveringRows rows sk.1 sk.2 (·.update)⟩

/-- 題名: 文と種類について集めた行に並ぶのは、その文と種類を持ち、選んだ種類の実行について何かを確立している命題の行である

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 増分更新の対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `st` — 命題の文の識別子。例: 「注文 ID は重複しない」の識別子
* `k` — 保証の種類。例: 事後条件
* `sel` — 範囲のうち、どの種類の実行についてのものを見るか。例: 既にある実行について
* `w` — まとめの行。例: REQ-SALES-02 の事後条件の行
* `p` — その行の命題。例: 要件 REQ-SALES-02 の事後条件
* `cv` — その命題の行に載る範囲。例: どちらも「その前提を満たすものに限る」 -/
theorem mem_coveringRows_iff (c : Checkers) (r : Request) (st : Digest) (k : ObligationKind)
    (sel : PreStateCoverage → RunCoverage) (w : CoveringRow) :
    w ∈ coveringRows (r.spec.propositions.map (obligationRow c r)) st k sel ↔
      ∃ p ∈ r.spec.propositions, p.statement = st ∧ p.kind = k ∧
        ∃ cv, rowCoverage c r p = some cv ∧ sel cv ≠ .nothing ∧
          w = ⟨p.key, sel cv, (obligationRow c r p).used⟩ := by
  simp only [coveringRows, List.mem_filterMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩
    cases hcv : rowCoverage c r p with
    | none =>
      have : (obligationRow c r p).coverage = none := hcv
      simp [this] at h
    | some cv =>
      have hcv' : (obligationRow c r p).coverage = some cv := hcv
      simp only [hcv'] at h
      split at h
      · rename_i hc
        cases h
        exact ⟨p, hp, hc.1, hc.2.1, cv, hcv, hc.2.2, rfl⟩
      · cases h
  · rintro ⟨p, hp, hs, hk, cv, hcv, hne, rfl⟩
    refine ⟨obligationRow c r p, ⟨p, hp, rfl⟩, ?_⟩
    have hcv' : (obligationRow c r p).coverage = some cv := hcv
    have hc : (obligationRow c r p).statement = st ∧ (obligationRow c r p).key.2 = k ∧
        sel cv ≠ .nothing := ⟨hs, hk, hne⟩
    simp only [hcv']
    split
    · rfl
    · rename_i hn
      exact absurd hc hn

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

/-- 題名: 命題の行に判定「証明済み」（または「反証」）の証拠の行があるのは、検査が形式化された意味論の中で行え、その判定の証拠があるとき、かつそのときに限る

変数:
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

/-- 題名: 命題の行に証拠の矛盾の診断があるのは、その命題で証明と確認済みの反例が食い違うとき、かつそのときに限り、診断はその両方の証拠を持つ

**命題の行に証拠の矛盾の診断があるのは、その命題について検査器の答えが矛盾しているとき、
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

/-! ### Witness of an assumption set and contradiction of a subset: the diagnostics -/

/-- 意味: 前提の充足可能性についての食い違いに加わる証拠一件。どの命題に出された証拠か（命題の
識別）と、その証拠の行を持つ。

例: 要件 REQ-SALES-01 の事後条件に出された、前提を満たす実例を添えた証明の行。 -/
structure SatEvidence where
  /-- 意味: その証拠が出された命題の識別（要件 ID と保証の種類の組）。 -/
  key : String × ObligationKind
  /-- 意味: その証拠の行（判定、検査器が確かめた事実、来歴、成果物）。 -/
  attempt : AttemptRow
  deriving DecidableEq, Repr

/-- 意味: 前提の充足可能性についての食い違いの診断一件。充足可能性の証人が有効と判定された前提の
集合、その集合に含まれ（同じ集合でも真部分集合でもよい）矛盾の証明が有効と判定された前提の集合、
食い違っている証拠（前者の集合の証人が有効と判定された証拠すべてと、後者の集合の矛盾の証明が
有効と判定された証拠すべて）を、それぞれが出された命題の識別とともに持つ。証拠は、別々の命題に
出されたものでもよい。どちらが正しいかは述べない。

例: 証人の側の集合が A1・A2、矛盾の証明の側の集合が A1 で、要件 REQ-SALES-01 の事後条件に出された、
A1・A2 を満たす実例を添えた証明一件と、要件 REQ-SALES-02 の事後条件に出された、A1 の矛盾の証明を
添えた証明一件。 -/
structure AssumptionConflict where
  /-- 意味: 充足可能性の証人が有効と判定された、前提の集合。証拠が持つ集合は、これと並び順や
  重複が違っていてもよい（集合として同じ）。 -/
  assumptions : AssumptionSet
  /-- 意味: 矛盾の証明が有効と判定された、前提の集合。`assumptions` に含まれる（同じ集合でも、
  真部分集合でもよい）。証拠が持つ集合は、これと並び順や重複が違っていてもよい。 -/
  contradicted : AssumptionSet
  /-- 意味: 依頼の証拠のうち、前提の集合 `assumptions` についての充足可能性の証人が有効と判定
  されたものすべて。それぞれ、出された命題の識別を添える。 -/
  witnesses : List SatEvidence
  /-- 意味: 依頼の証拠のうち、前提の集合 `contradicted` についての矛盾の証明が有効と判定された
  ものすべて。それぞれ、出された命題の識別を添える。 -/
  contradictions : List SatEvidence
  deriving DecidableEq, Repr

/-- 意味: 命題の行 `row` の証拠の行 `a` が、前提の集合 `S` についての充足可能性の検査結果 `x` を
持つかどうか。行にある情報だけから決まる。行の判定が、検査器が確かめた事実から決まる判定その
ものであり（その命題の検査が形式化された意味論の中で行えたとき、検査を通った証明の行はそうなる）、
かつ、`S` が行の明示された前提の集合と同じで明示された前提についての検査結果が `x` であるか、`S` が
その証拠の証明が使った前提の集合と同じで使った前提についての検査結果が `x` である。

例: 検査を通った証明に、明示された前提 A1・A2 を満たす実例が添えられて有効と判定された行は、集合
A2・A1 について「確認済み」を持つ。 -/
def ObligationRow.carriesSat (row : ObligationRow) (a : AttemptRow) (S : AssumptionSet)
    (x : SatResult) : Bool :=
  ((sameAssumptions row.assumptions S && a.observation.statedSat == x) ||
      (sameAssumptions a.artifact.used S && a.observation.usedSat == x)) &&
    a.verdict == classify a.observation

/-- 意味: 報告書の命題の行の並びから読み取る、前提の集合 `S` についての充足可能性の検査結果 `x` を
持つ証拠の一覧。それぞれ、出された命題の識別を添える。

例: `x` が「矛盾」なら、`S` の矛盾の証明が有効と判定された証拠の一覧。 -/
def satEvidence (rows : List ObligationRow) (S : AssumptionSet) (x : SatResult) :
    List SatEvidence :=
  rows.flatMap fun row => (row.attempts.filter (row.carriesSat · S x)).map (⟨row.key, ·⟩)

/-- 意味: 報告書の命題の行の並びに現れる前提の集合の一覧。行ごとの明示された前提の集合と、証拠
ごとの、証明が使った前提の集合。充足可能性の検査は、このどれかについて行われる。

例: 命題 2 件の明示された前提がどちらも A1・A2 で、A1 だけを使う証明が 1 件あれば、A1・A2、A1、
A1・A2 の三つ。 -/
def satCandidates (rows : List ObligationRow) : List AssumptionSet :=
  rows.flatMap fun row => row.assumptions :: row.attempts.map (·.artifact.used)

/-- 意味: 前提の集合の並びから、集合として同じもの（並び順や重複だけが違うもの）の二つ目以降を
除いた並び。同じ集合についての診断を繰り返さないために使う。

例: A1・A2、A1、A2・A1 の並びからは、A1・A2 と A1 が残る。 -/
def distinctAssumptionSets : List AssumptionSet → List AssumptionSet
  | [] => []
  | S :: rest => S :: (distinctAssumptionSets rest).filter fun T => !sameAssumptions S T

/-- 題名: 前提の集合の一覧から重複を除いた一覧は、元の一覧のどの集合とも集合として同じものを持ち、元の一覧にある集合だけからなる

変数:
* `l` — 前提の集合の並び。例: A1・A2、A1、A2・A1
* `T` — その並びにある前提の集合。例: A2・A1
* `S` — 残った並びにある、`T` と集合として同じもの。例: A1・A2 -/
theorem distinctAssumptionSets_covers (l : List AssumptionSet) :
    (∀ T ∈ l, ∃ S ∈ distinctAssumptionSets l, sameAssumptions S T = true) ∧
      ∀ S ∈ distinctAssumptionSets l, S ∈ l := by
  induction l with
  | nil => exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | cons A rest ih =>
    constructor
    · intro T hT
      rcases List.mem_cons.1 hT with rfl | hT
      · exact ⟨T, List.mem_cons_self, sameAssumptions_refl T⟩
      · obtain ⟨S, hS, hST⟩ := ih.1 T hT
        by_cases hA : sameAssumptions A S = true
        · exact ⟨A, List.mem_cons_self, sameAssumptions_trans hA hST⟩
        · exact ⟨S, List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hS, by simpa using hA⟩), hST⟩
    · intro S hS
      rcases List.mem_cons.1 hS with rfl | hS
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih.2 S (List.mem_filter.1 hS).1)

/-- 意味: 報告書の命題の行の並びから読み取る、前提の充足可能性についての食い違いの診断の一覧。行に
現れる前提の集合（集合として同じものは一度だけ）の組 `W`・`C` のうち、`C` が `W` に含まれ（同じ
集合を含む）、`W` の証人が有効と判定された証拠と、`C` の矛盾の証明が有効と判定された証拠の両方が
あるものそれぞれについて、診断一件を作る。行にある情報だけから決まる。

例: 命題 P1 の証拠に前提 A1・A2 を満たす実例が、命題 P2 の証拠に A1 の矛盾の証明が添えられ、
どちらも有効と判定されていれば、証人の側が A1・A2、矛盾の証明の側が A1 である診断一件。 -/
def assumptionConflictsOf (rows : List ObligationRow) : List AssumptionConflict :=
  (distinctAssumptionSets (satCandidates rows)).flatMap fun W =>
    (distinctAssumptionSets (satCandidates rows)).filterMap fun C =>
      if subAssumptions C W && !(satEvidence rows W .witnessed).isEmpty &&
          !(satEvidence rows C .contradictory).isEmpty
      then some ⟨W, C, satEvidence rows W .witnessed, satEvidence rows C .contradictory⟩
      else none

/-- 題名: 要件の判定が「前提が矛盾」なら、その命題の検査は形式化された意味論の中で行える

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 要件の命題。例: 要件 REQ-SALES-01 の事後条件
* `e` — その命題についての証拠。例: 矛盾の証明を添えた証明 -/
theorem requirementVerdict_invalid_precheck (c : Checkers) (r : Request) (p : PropSpec)
    (e : ProofEvidence) (h : requirementVerdict c r p e = .invalidAssumptions) :
    propositionPrecheck c r p = none := by
  unfold requirementVerdict at h
  cases hg : propositionPrecheck c r p with
  | none => rfl
  | some x => cases x <;> simp [hg] at h

/-- 題名: 証拠の行が前提の集合について有効な証人（または矛盾の証明）を持つのは、検査が意味論の中で行え、元の証拠がそれを持つとき、かつそのときに限る

**命題の行の証拠の行が、前提の集合についての有効な証人（または有効な矛盾の証明）を持つのは、
その命題の検査が形式化された意味論の中で行え、もとの証拠がその集合についてその検査結果を持つとき、
かつそのときに限る。** 報告書の行から読み取ることと、検査器の答えから決まることが一致する。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 要件の命題。例: 要件 REQ-SALES-01 の事後条件
* `e` — その命題についての証拠。例: 充足可能性の証人を添えた証明
* `S` — 前提の集合。例: A1・A2
* `x` — 充足可能性の検査結果（「確認済み」か「矛盾」）。例: 「確認済み」 -/
theorem attemptRow_carriesSat_iff (c : Checkers) (r : Request) (p : PropSpec)
    (e : ProofEvidence) (S : AssumptionSet) (x : SatResult) (hx : x ≠ .unchecked) :
    (obligationRow c r p).carriesSat (attemptRow c r p e) S x = true ↔
      CarriesSat c r p e S x ∧ propositionPrecheck c r p = none := by
  have hcar : ((sameAssumptions (r.spec.statedFor p) S &&
        (attemptRow c r p e).observation.statedSat == x) ||
      (sameAssumptions e.artifact.used S && (attemptRow c r p e).observation.usedSat == x)) =
        true ↔ CarriesSat c r p e S x := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact Iff.rfl
  show (((sameAssumptions (r.spec.statedFor p) S &&
        (attemptRow c r p e).observation.statedSat == x) ||
      (sameAssumptions e.artifact.used S && (attemptRow c r p e).observation.usedSat == x)) &&
    requirementVerdict c r p e == classify (attemptRow c r p e).observation) = true ↔ _
  rw [Bool.and_eq_true, hcar, beq_iff_eq]
  refine and_congr_right fun hc => ?_
  have hne : (attemptRow c r p e).observation.statedSat ≠ .unchecked ∨
      (attemptRow c r p e).observation.usedSat ≠ .unchecked := by
    rcases hc with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl (fun h' => hx (h ▸ h'))
    · exact Or.inr (fun h' => hx (h ▸ h'))
  obtain ⟨_, hne1, hne2⟩ := Observation.sat_checked _ hne
  unfold requirementVerdict
  cases hg : propositionPrecheck c r p with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some y =>
    cases y <;> simp only [reduceCtorEq, iff_false] <;>
      first | exact fun h => hne1 h.symm | exact fun h => hne2 h.symm

/-- 題名: 報告書から読み取る、前提の集合について有効な検査結果（「確認済み」か「矛盾」）を持つ証拠の一覧は、仕様の命題に出され、その命題の検査が形式化された意味論の中で行え、その集合についてその検査結果を持つ証拠の行すべてであり、それだけである

**報告書から読み取る「前提の集合 `S` についての有効な証人（または有効な矛盾の証明）を持つ証拠」の
一覧にあるのは、仕様の命題に出され、その命題の検査が形式化された意味論の中で行え、`S` について
その検査結果を持つ証拠の行すべてであり、それだけである。**

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `S` — 前提の集合。例: A1・A2
* `x` — 充足可能性の検査結果（「確認済み」か「矛盾」）。例: 「矛盾」
* `w` — 一覧にある証拠一件。例: 要件 REQ-SALES-02 の事後条件に出された、矛盾の証明を添えた証明の行
* `p` — その証拠が出された仕様の命題。例: 要件 REQ-SALES-02 の事後条件
* `e` — もとの証拠。例: 矛盾の証明を添えた証明 -/
theorem mem_satEvidence_iff (c : Checkers) (r : Request) (S : AssumptionSet) (x : SatResult)
    (hx : x ≠ .unchecked) (w : SatEvidence) :
    w ∈ satEvidence (r.spec.propositions.map (obligationRow c r)) S x ↔
      ∃ p ∈ r.spec.propositions, ∃ e ∈ r.evidence, e.key = p.key ∧
        CarriesSat c r p e S x ∧ propositionPrecheck c r p = none ∧
        w = ⟨p.key, attemptRow c r p e⟩ := by
  simp only [satEvidence, List.mem_flatMap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, a, ⟨ha, hcar⟩, rfl⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    obtain ⟨hev, hk⟩ := List.mem_filter.1 he
    obtain ⟨hc, hpre⟩ := (attemptRow_carriesSat_iff c r p e S x hx).1 hcar
    exact ⟨p, hp, e, hev, by simpa using hk, hc, hpre, rfl⟩
  · rintro ⟨p, hp, e, he, hk, hc, hpre, rfl⟩
    exact ⟨obligationRow c r p, ⟨p, hp, rfl⟩, attemptRow c r p e,
      ⟨List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simpa using hk⟩, rfl⟩,
        (attemptRow_carriesSat_iff c r p e S x hx).2 ⟨hc, hpre⟩⟩, rfl⟩

/-- 変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `S` — 前提の集合。例: A1・A2
* `x` — 充足可能性の検査結果（「確認済み」か「矛盾」）。例: 「矛盾」 -/
theorem satEvidence_ne_nil_iff (c : Checkers) (r : Request) (S : AssumptionSet) (x : SatResult)
    (hx : x ≠ .unchecked) :
    satEvidence (r.spec.propositions.map (obligationRow c r)) S x ≠ [] ↔
      HasSatClaim c r S x := by
  constructor
  · intro h
    cases hl : satEvidence (r.spec.propositions.map (obligationRow c r)) S x with
    | nil => exact absurd hl h
    | cons w ws =>
      obtain ⟨p, hp, e, he, hk, hc, hpre, _⟩ :=
        (mem_satEvidence_iff c r S x hx w).1 (by rw [hl]; exact List.mem_cons_self)
      exact ⟨p, hp, ⟨e, he, hk, hc⟩, hpre⟩
  · rintro ⟨p, hp, ⟨e, he, hk, hc⟩, hpre⟩ hnil
    have := (mem_satEvidence_iff c r S x hx ⟨p.key, attemptRow c r p e⟩).2
      ⟨p, hp, e, he, hk, hc, hpre, rfl⟩
    rw [hnil] at this
    cases this

/-- 題名: 有効と判定された充足可能性の検査結果を持つ前提の集合は、報告書の行から集めた候補の集合のどれかと集合として同じである

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `S` — 前提の集合。例: A2・A1
* `x` — 充足可能性の検査結果（「確認済み」か「矛盾」）。例: 「矛盾」
* `S'` — 診断に使う集合の並びにある、`S` と集合として同じもの。例: A1・A2 -/
theorem satClaim_candidate (c : Checkers) (r : Request) (S : AssumptionSet) (x : SatResult)
    (h : HasSatClaim c r S x) :
    ∃ S' ∈ distinctAssumptionSets (satCandidates (r.spec.propositions.map (obligationRow c r))),
      sameAssumptions S' S = true ∧ HasSatClaim c r S' x := by
  obtain ⟨p, hp, ⟨e, he, hk, hc⟩, hpre⟩ := h
  obtain ⟨T, hT, hTS, _⟩ := carriesSat_own_set hc
  have hcand : T ∈ satCandidates (r.spec.propositions.map (obligationRow c r)) := by
    simp only [satCandidates, List.mem_flatMap, List.mem_map]
    refine ⟨obligationRow c r p, ⟨p, hp, rfl⟩, ?_⟩
    rcases List.mem_cons.1 hT with rfl | hT
    · exact List.mem_cons_self
    · have hT' : T = e.artifact.used := by simpa using hT
      subst hT'
      exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨attemptRow c r p e,
        List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simpa using hk⟩, rfl⟩, rfl⟩)
  obtain ⟨S', hS', hS'T⟩ := (distinctAssumptionSets_covers _).1 T hcand
  have hsame : sameAssumptions S' S = true := sameAssumptions_trans hS'T hTS
  exact ⟨S', hS', hsame,
    HasSatClaim.congr (sameAssumptions_symm hsame) ⟨p, hp, ⟨e, he, hk, hc⟩, hpre⟩⟩

/-- 題名: 命題の行から読み取る前提の充足可能性の診断は、食い違いのすべてであり、食い違いだけである

**前提の充足可能性についての食い違いは、すべて診断に並び、診断にあるのは食い違いだけである。**

(1) 報告書の命題の行から読み取る診断それぞれについて: 矛盾の証明の側の集合は、証人の側の集合に
含まれる（同じ集合を含む）。証人の側の証拠の一覧も、矛盾の証明の側の証拠の一覧も空でない。証人の
側にあるのは、仕様の命題に出され、その命題の検査が形式化された意味論の中で行え、診断の証人の側の
集合についての充足可能性の証人が有効と判定された証拠の行すべてであり、それだけである。矛盾の
証明の側にあるのは、同じ条件で、診断の矛盾の証明の側の集合についての矛盾の証明が有効と判定された
証拠の行すべてであり、それだけである。どの証拠にも、出された命題の識別が添えられる。証人の側の
証拠と矛盾の証明の側の証拠は、別々の命題に出されたものでもよい。

(2) 前提の集合 `W` の充足可能性の証人と、`W` に含まれる集合 `C` の矛盾の証明の両方が依頼の証拠の
どこかで有効と判定されているなら、証人の側が `W` と、矛盾の証明の側が `C` と集合として同じである
診断がある。

どちらの証拠が正しいかは述べない。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `d` — 診断の一覧にある診断。例: 証人の側が A1・A2、矛盾の証明の側が A1 で、証拠を一件ずつ持つ診断
* `w` — 診断にある証拠一件。例: 要件 REQ-SALES-01 の事後条件に出された、実例を添えた証明の行
* `p` — その証拠が出された仕様の命題。例: 要件 REQ-SALES-01 の事後条件
* `e` — もとの証拠。例: 実例を添えた証明
* `W` — 証人が有効と判定された前提の集合。例: A1・A2
* `C` — `W` に含まれる、矛盾の証明が有効と判定された前提の集合。例: A1 -/
theorem assumptionConflictsOf_spec (c : Checkers) (r : Request) :
    (∀ d ∈ assumptionConflictsOf (r.spec.propositions.map (obligationRow c r)),
      subAssumptions d.contradicted d.assumptions = true ∧
      d.witnesses ≠ [] ∧ d.contradictions ≠ [] ∧
      (∀ w, w ∈ d.witnesses ↔ ∃ p ∈ r.spec.propositions, ∃ e ∈ r.evidence, e.key = p.key ∧
        CarriesSat c r p e d.assumptions .witnessed ∧ propositionPrecheck c r p = none ∧
        w = ⟨p.key, attemptRow c r p e⟩) ∧
      (∀ w, w ∈ d.contradictions ↔ ∃ p ∈ r.spec.propositions, ∃ e ∈ r.evidence,
        e.key = p.key ∧ CarriesSat c r p e d.contradicted .contradictory ∧
        propositionPrecheck c r p = none ∧ w = ⟨p.key, attemptRow c r p e⟩)) ∧
    ∀ W C, subAssumptions C W = true → HasSatClaim c r W .witnessed →
      HasSatClaim c r C .contradictory →
      ∃ d ∈ assumptionConflictsOf (r.spec.propositions.map (obligationRow c r)),
        sameAssumptions d.assumptions W = true ∧ sameAssumptions d.contradicted C = true := by
  constructor
  · intro d hd
    obtain ⟨W, _, hd⟩ := List.mem_flatMap.1 hd
    obtain ⟨C, _, hS⟩ := List.mem_filterMap.1 hd
    by_cases hb : (subAssumptions C W &&
        !(satEvidence (r.spec.propositions.map (obligationRow c r)) W .witnessed).isEmpty &&
        !(satEvidence (r.spec.propositions.map (obligationRow c r)) C
          .contradictory).isEmpty) = true
    · simp only [hb, ↓reduceIte, Option.some.injEq] at hS
      subst hS
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hb
      exact ⟨hb.1.1, hb.1.2, hb.2, mem_satEvidence_iff c r W .witnessed (by decide),
        mem_satEvidence_iff c r C .contradictory (by decide)⟩
    · simp [hb] at hS
  · intro W C hsub hw hcn
    obtain ⟨W', hW', hWs, hw'⟩ := satClaim_candidate c r W _ hw
    obtain ⟨C', hC', hCs, hcn'⟩ := satClaim_candidate c r C _ hcn
    have hsub' : subAssumptions C' W' = true :=
      subAssumptions_trans ((sameAssumptions_iff_sub C' C).1 hCs).1
        (subAssumptions_trans hsub ((sameAssumptions_iff_sub W' W).1 hWs).2)
    have h1 := (satEvidence_ne_nil_iff c r W' .witnessed (by decide)).2 hw'
    have h2 := (satEvidence_ne_nil_iff c r C' .contradictory (by decide)).2 hcn'
    refine ⟨⟨W', C', satEvidence (r.spec.propositions.map (obligationRow c r)) W' .witnessed,
      satEvidence (r.spec.propositions.map (obligationRow c r)) C' .contradictory⟩,
      List.mem_flatMap.2 ⟨W', hW', List.mem_filterMap.2 ⟨C', hC', ?_⟩⟩, hWs, hCs⟩
    simp [h1, h2, hsub']

/-- 題名: 命題に出された証拠は、その命題の行に、検証が使う判定・提出物・来歴とともに載る

Every piece of evidence presented for a proposition is reported with it, with the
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

/-- 題名: 実装の版が検査済みで対応範囲内、文が型に合い、出力の列が仕様と一致するとき、証明の条件が成り立つのは、どの命題も「証明済み」と報告されるとき、かつそのときに限る

The verification's obligation condition holds exactly when every proposition of the
specification is reported as proved, provided the implementation version is checked and
supported, the closure translates, the statements are typed for the target and the output has
the columns they state.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題の任意の一つ。例: 要件の事後条件「売上金額は負にならない」 -/
theorem obligations_all_proved (c : Checkers) (r : Request)
    (hv : VersionValid c r.spec.target r.impl.version r.closureOrder)
    (hs : closureStatus c r.impl.version = .supported) (ht : TypesValid c r)
    (hcol : ∀ p ∈ r.spec.propositions, OutputColumnsValid c r p) :
    obligationsOk c r = true ↔ ∀ p ∈ r.spec.propositions, rowResult c r p = .proved := by
  simp only [obligationsOk, List.all_eq_true, provedNoConflict_iff]
  constructor
  · intro h p hp
    exact (rowResult_proved_iff c r p).2
      ⟨hv, hs, ht.1 p hp, hcol p hp, h p hp, (obligations_no_satConflict c r h).2 p hp⟩
  · intro h p hp
    exact ((rowResult_proved_iff c r p).1 (h p hp)).2.2.2.2.1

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

/-- 題名: 「どの命題にも対応しない証拠」に並ぶ証拠は、仕様のどの命題にも対応しない

**仕様のどの命題にも対応しない証拠として並ぶのは、本当にどの命題にも対応しないものだけで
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

/-- 題名: 「どの命題にも対応しない証拠」の一覧が空であるのは、どの証拠も仕様のどれかの命題に対応するとき、かつそのときに限る

**どの命題にも対応しない証拠の一覧が空であるのは、証拠がどれも仕様の命題のどれかに対応する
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
  /-- 意味: 証拠が申告する証明目標が、検証している実装の版とは別の意味論のダイジェストを持つ。
  別の意味論（Flowtract の別の版や、意味論に関わる定義を変えたあとのツール）のもとで作られた
  証拠であり、いまの意味論についての証拠としては使えない。 -/
  | otherSemantics
  /-- 意味: 証拠が申告する証明目標が、意味論のダイジェストは同じだが、検証している実装の版とは
  別の実装の版（成果物、依存閉包、実行設定、ソースの版のどれかが違う）についてのものである。 -/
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
def mismatchReason (declared v : VersionIdentity) : UnusedReason :=
  if declared = v then .otherGoal
  else if declared.semanticsDigest = v.semanticsDigest then .otherImplementation
  else .otherSemantics

def declaredGoalMismatch (s : SpecIdentity) (v : VersionIdentity) (p : PropSpec)
    (e : ProofEvidence) : Option UnusedReason :=
  match e.artifact with
  | .proof _ used =>
    if e.goal = genGoal s v p used then none else some (mismatchReason e.goal.impl v)
  | .counterexample _ =>
    if e.goal = genGoal s v p (s.statedFor p) then none else some (mismatchReason e.goal.impl v)
  | _ => none

/-- 題名: 証拠が使われない理由が「別の意味論」になるのは、証明か反例の申告する目標の意味論のダイジェストが検証中の実装の版のものと違うとき、かつそのときに限る

**使われなかった理由が「別の意味論」になるのは、証拠（証明か反例）が申告する証明目標の意味論の
ダイジェストが、検証している実装の版のものと違うとき、ちょうどそのときである。** そのような証拠は
必ず使われなかった証拠になる（ダイジェストは証明目標の一部なので、今回生成した証明目標と一致
しえない）。

変数:
* `s` — 検証する現在の仕様の識別情報。例: sales_daily の現在の仕様
* `v` — 検証する実装の版。例: 実装の版 v12（意味論のダイジェスト A）
* `p` — 要件の命題 1 つ。例: 「売上金額は負にならない」という命題
* `e` — その命題についての証拠 1 件。例: 意味論のダイジェスト B のもとの証明目標を申告した証明 -/
theorem declaredGoalMismatch_otherSemantics_iff (s : SpecIdentity) (v : VersionIdentity)
    (p : PropSpec) (e : ProofEvidence) :
    declaredGoalMismatch s v p e = some .otherSemantics ↔
      ((∃ prf used, e.artifact = .proof prf used) ∨ (∃ w, e.artifact = .counterexample w)) ∧
        e.goal.impl.semanticsDigest ≠ v.semanticsDigest := by
  have reason : mismatchReason e.goal.impl v = .otherSemantics ↔
      e.goal.impl.semanticsDigest ≠ v.semanticsDigest := by
    unfold mismatchReason
    by_cases h1 : e.goal.impl = v
    · simp [h1]
    · by_cases h2 : e.goal.impl.semanticsDigest = v.semanticsDigest <;> simp [h1, h2]
  unfold declaredGoalMismatch
  cases ha : e.artifact with
  | proof prf used =>
    by_cases hg : e.goal = genGoal s v p used
    · simp [hg, genGoal]
    · simp [hg, reason]
  | counterexample w =>
    by_cases hg : e.goal = genGoal s v p (s.statedFor p)
    · simp [hg, genGoal]
    · simp [hg, reason]
  | timeout | exhausted | unsupported | toolFailure => simp

/-- 題名: 申告する証明目標が今回生成した目標と違う証拠の判定はエラーで、検査を通った証明にも数えられない

**申告する証明目標が今回生成した証明目標と違う証拠の判定は「エラー」である。** そのような証拠は、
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
  /-- 意味: 使われなかった理由（別の意味論、別の実装の版、または別の証明目標）。 -/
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

/-- 題名: 未使用の証拠の一覧に並ぶのは、仕様の命題に対応し、申告する目標が今回生成した目標と違う証拠だけで、その判定はエラーである

**使われなかった証拠として並ぶのは、仕様の命題に対応し、申告する証明目標が今回生成した証明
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

/-- 題名: 仕様の命題に対応し、申告する目標が今回生成した目標と違う証拠は、理由とともに未使用の証拠の一覧に並ぶ

**申告する証明目標が今回生成した証明目標と違う証拠は、使われなかった証拠の一覧に、理由と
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

/-- 題名: ノードが対応済みと報告されるのは、その定義を解決でき、更新方式に意味があり、そのクエリをすべて変換できるとき、かつそのときに限る

**The classification is total and exact**: a node is reported as supported exactly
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

/-- 題名: ノードの報告が「定義の無い関数呼び出し」なら、挙げられた呼び出しは、そのノードのクエリにあって登録簿に定義の無い呼び出しのちょうど全体である

The calls reported for a node are exactly the calls of its queries without a usable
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
/-- 題名: ノードが「解決できない」と報告されるのは、その SQL の定義を解決できないとき、かつそのときに限る -/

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

/-- 題名: ノードが「対応していない更新方式」と報告されるのは、その定義を解決でき、意味の定められていない更新方式を宣言しているとき、かつそのときに限る

A node is reported with an unsupported update method exactly when its definition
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
  /-- The reason why the typing of the closure fails at this node, if the closure is ill
  typed and this is the first node, in dependency order, at which typing fails.

  意味: 依存閉包の型が合わないとき、このノードが、依存の順で最初に型付けに失敗するノードであれば、
  その理由（作成のクエリに型が付かない、増分クエリの出力の列が作成のクエリと違う、キーが列でない）。
  そうでなければ「なし」。「なし」は、このノードの型が合っているという意味ではない: 原因のノード
  より後のノードは、型付けを行っていない。 -/
  typeFault : Option TypeFault
  /-- 意味: 成果物がこのノードについて宣言している機能のうち、形式的な意味を定めていないものの
  一覧（名前と内容）。一つでもあれば、このノードは対応範囲外である。依存グラフを読めない、または
  グラフにこのノードが無いときは空。 -/
  declaredUnsupported : List (String × String)
  deriving DecidableEq, Repr

/-- 意味: 依存閉包の型が合わない（状態が「型が合わない」）とき、依存の順で最初に型付けに失敗する
ノードの名前と、その理由。状態がそれ以外なら「なし」。ノードは、`typeDag` と同じ順、同じカタログの
更新でたどる。

例: `stg.orders` は型が付き、`mart.sales` の増分クエリの列が作成のクエリと違えば、
（`mart.sales`、「増分クエリ」）。 -/
def closureTypeCulprit (c : Checkers) (v : VersionIdentity) : Option (String × TypeFault) :=
  if closureStatus c v = .illTyped then
    (pipelineNodes c.resolve v.closure).bind fun ns =>
      typeCulprit c.registry (c.catalog v.compiledArtifact) ns
  else none

/-- 意味: 依存閉包の項目一つ（ノード名と定義の識別子）から、報告のノードの行を作る。

例: （`stg_orders`、`h0`）から、その対応状況・型付けの失敗の理由・意味を定めていない宣言を持つ行。 -/
def nodeRow (c : Checkers) (v : VersionIdentity) (nd : String × Digest) : NodeRow :=
  { name := nd.1, sql := nd.2, support := nodeSupport c nd.2
    typeFault := (closureTypeCulprit c v).bind fun x => if x.1 = nd.1 then some x.2 else none
    declaredUnsupported :=
      match (c.graph v.compiledArtifact).bind (·.find? nd.1) with
      | some n => n.declaredUnsupported
      | none => [] }

/-- 意味: 実装の版一つについて、最終テーブルが依存するすべてのノード（依存閉包）それぞれの行を
作る関数。

例: sales_daily が stg_orders と raw_orders に依存していれば、それらのノードごとに一行ずつ。 -/
def nodeRows (c : Checkers) (v : VersionIdentity) : List NodeRow :=
  v.closure.map (nodeRow c v)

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

/-- 題名: 依存閉包が対応範囲内なら、報告のノードの行はどれも対応済みである

A supported closure has no node reported as unsupported.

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

/-- 題名: 依存閉包が解決できない、変換できない、更新方式に意味が無いという状態なら、それぞれ、その原因の種類を持つノードの行が報告にある

**An unsupported closure is located**: if the closure does not resolve, a node is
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
    exact ⟨nodeRow c v nd, List.mem_map.2 ⟨nd, hnd, rfl⟩,
      by simp [nodeRow, nodeSupport, hq]⟩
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
        exact ⟨nodeRow c v nd, List.mem_map.2 ⟨nd, hnd, rfl⟩, name,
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
        refine ⟨nodeRow c v nd, List.mem_map.2 ⟨nd, hnd, rfl⟩, ?_⟩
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
        | orderDependent => exact Or.inl hsup
        | unsupportedCalls calls => exact Or.inr ⟨calls, hsup⟩
        | unsupportedUpdate name =>
          obtain ⟨P, hq', hu⟩ := (nodeSupport_unsupportedUpdate_iff c nd.2 name).1 hsup
          rw [hq] at hq'
          cases hq'
          have := hall np hnp
          simp [NodeProgram.methodSupported, hu] at this

/-- The closure is "ill typed" exactly when it resolves and its typing fails. -/
theorem closureStatus_illTyped (c : Checkers) (v : VersionIdentity)
    (h : closureStatus c v = .illTyped) :
    ∃ ns, pipelineNodes c.resolve v.closure = some ns ∧
      typeDag c.registry (c.catalog v.compiledArtifact) ns = none := by
  unfold closureStatus at h
  cases hns : pipelineNodes c.resolve v.closure with
  | none => simp [hns] at h
  | some ns =>
    simp only [hns] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i ht
          exact ⟨ns, rfl, by simpa using ht⟩
        · cases h

/-- 題名: 依存閉包の型が合わないのは原因のノードがあるとき、かつそのときに限り、原因のノードとその型の誤りは、報告のノードの行のうち型の誤りを持つただ 1 つの行に示される

**A closure that is not well typed is located**: the report names the first node, in
dependency order, at which typing fails, with the reason. The closure has the status "ill
typed" exactly if there is such a node. Then a row of that node is among the node rows and
carries the reason, no row of another node carries one, every node before it in the
closure is well typed with respect to the catalogue of the compiled artifact, and the node
itself fails for the stated reason under the catalogue extended by the columns of the
nodes before it.

**型が合わない依存閉包では、原因のノードが理由とともに報告される。** 依存閉包の状態が「型が
合わない」であるのは、依存の順で最初に型付けに失敗するノードがあるとき、ちょうどそのときで
ある。そのとき、(1) 報告のノードの行に、そのノードの名前の行があり、その行が理由を持つ。
(2) 理由を持つ行は、その名前の行だけである。(3) 解決したノードの並びは「前のノード・原因の
ノード・後のノード」に分けられ、前のノードは、コンパイル成果物のカタログから始めてすべて型が
付き、原因のノードは、前のノードの出力の列を加えたカタログのもとで、その理由で型が付かない。
理由は、作成のクエリに型が付かない、増分クエリの出力の列が作成のクエリと違う、キーが列でない、
のいずれかである。原因のノードより後のノードについては何も述べない（型付けを行っていない）。

変数:
* `c` — 信頼する検査器一式（SQL の解決、関数の登録簿、カタログの読取りを含む）。例: 製品に組み込まれた検査器
* `v` — 実装の版。例: sales_daily の実装の版 v12
* `x` — 原因のノードの名前と理由の組。例: （`mart.sales`、「増分クエリ」）
* `n` — 原因のノードの名前。例: `mart.sales`
* `f` — 型付けに失敗した理由。例: 「増分クエリ」
* `row` — 報告のノードの行。例: `mart.sales` の行
* `ns` — 依存閉包を解決して得たノードの並び。例: `stg.orders`、`mart.sales` とそれぞれの定義
* `pre` — 原因のノードより前のノードの並び。例: `stg.orders`
* `P` — 原因のノードの定義。例: 作成のクエリと増分の宣言
* `post` — 原因のノードより後のノードの並び。例: 空
* `cat'` — 前のノードの出力の列を加えたカタログ。例: `stg.orders` の列を加えたカタログ -/
theorem closure_illTyped_located (c : Checkers) (v : VersionIdentity) :
    (closureStatus c v = .illTyped ↔ ∃ x, closureTypeCulprit c v = some x) ∧
    ∀ n f, closureTypeCulprit c v = some (n, f) →
      (∃ row ∈ nodeRows c v, row.name = n ∧ row.typeFault = some f) ∧
      (∀ row ∈ nodeRows c v, row.typeFault.isSome = true →
        row.name = n ∧ row.typeFault = some f) ∧
      ∃ ns pre P post cat', pipelineNodes c.resolve v.closure = some ns ∧
        ns = pre ++ (n, P) :: post ∧
        typeDag c.registry (c.catalog v.compiledArtifact) pre = some cat' ∧
        typeNode c.registry cat' n P = .error f := by
  refine ⟨⟨fun h => ?_, fun ⟨x, hx⟩ => ?_⟩, fun n f hc => ?_⟩
  · obtain ⟨ns, hns, ht⟩ := closureStatus_illTyped c v h
    obtain ⟨x, hx⟩ := (typeDag_none_iff_culprit c.registry ns _).1 ht
    exact ⟨x, by simp [closureTypeCulprit, h, hns, hx]⟩
  · unfold closureTypeCulprit at hx
    by_cases hs : closureStatus c v = .illTyped
    · exact hs
    · simp [hs] at hx
  · have hs : closureStatus c v = .illTyped := by
      by_cases hs : closureStatus c v = .illTyped
      · exact hs
      · simp [closureTypeCulprit, hs] at hc
    obtain ⟨ns, hns, _⟩ := closureStatus_illTyped c v hs
    have hcul : typeCulprit c.registry (c.catalog v.compiledArtifact) ns = some (n, f) := by
      simpa [closureTypeCulprit, hs, hns] using hc
    obtain ⟨pre, P, post, cat', hsplit, hpre, hfail⟩ :=
      typeCulprit_spec c.registry ns _ n f hcul
    have hmem : (n, P) ∈ ns := by rw [hsplit]; simp
    obtain ⟨nd, hnd, hname, _⟩ := (pipelineNodes_some c.resolve v.closure ns hns).2 (n, P) hmem
    refine ⟨⟨nodeRow c v nd, List.mem_map.2 ⟨nd, hnd, rfl⟩, hname, ?_⟩, fun row hrow hsome => ?_,
      ns, pre, P, post, cat', hns, hsplit, hpre, hfail⟩
    · have : nd.1 = n := hname
      simp [nodeRow, hc, this]
    · obtain ⟨nd', _, rfl⟩ := List.mem_map.1 hrow
      by_cases hn' : n = nd'.1
      · simp [nodeRow, hc, hn']
      · simp [nodeRow, hc, hn'] at hsome

/-- 題名: 依存閉包のノードが形式的な意味の無い機能を宣言していれば、そのノードは対応している種類でなく、報告のそのノードの行にその機能が挙がる

**A declared feature without formal meaning is located**: the row of the node lists
it. Together with `declared_unsupported_kind` (such a node is never supported) the report
gives the place — the node — and the reason — the declared feature — of the rejection.

**成果物が宣言している、形式的な意味を定めていない機能は、そのノードの行に並ぶ。** そのノードは
対応しているノードにならない（`declared_unsupported_kind`）ので、対応範囲外で終わった検証の
報告には、場所（ノード）と理由（宣言された機能の名前と内容）が現れる。

変数:
* `c` — 信頼する検査器一式（依存グラフの読取りを含む）。例: 製品に組み込まれた検査器
* `v` — 実装の版。例: sales_daily の実装の版 v12
* `g` — コンパイル済み成果物から読んだ依存グラフ。例: stg_orders、sales_daily とその依存関係
* `nd` — 依存閉包の項目（ノード名と定義の識別子）。例: （`sales_daily`、`h1`）
* `node` — グラフの中でその名前を持つノード。例: 述語つきの MERGE を宣言した増分更新のノード
* `f` — 宣言されている、意味を定めていない機能。例: （`incremental_predicates`、述語の文）
* `row` — 報告のノードの行。例: `sales_daily` の行 -/
theorem declared_unsupported_located (c : Checkers) (v : VersionIdentity) (g : Dependency.Graph)
    (hg : c.graph v.compiledArtifact = some g) (nd : String × Digest) (hnd : nd ∈ v.closure)
    (node : Dependency.Node) (hf : g.find? nd.1 = some node) (f : String × String)
    (hd : f ∈ node.declaredUnsupported) :
    supportedKind g nd.1 = false ∧
      ∃ row ∈ nodeRows c v, row.name = nd.1 ∧ f ∈ row.declaredUnsupported :=
  ⟨declared_unsupported_kind g nd.1 node f hf hd,
    nodeRow c v nd, List.mem_map.2 ⟨nd, hnd, rfl⟩, rfl, by simpa [nodeRow, hg, hf] using hd⟩

/-! ## The report of a requirement verification -/

/-- 意味: 報告書に載る、明示された前提一件の行。前提、その前提が宣言したテーブル、対象テーブルに
対して何についての前提か、今回の検証での使用の区分を持つ。

例: 前提 A1、宣言したテーブル `raw.orders`、「ほかの入力」について、「外部確認が必要」。 -/
structure AssumptionRow where
  /-- 意味: 明示された前提（名前と定義の識別子）。 -/
  assumption : String × Digest
  /-- 意味: その前提が対象として宣言したテーブルの名前の一覧（内容を読むテーブルと、存在しないと
  述べるテーブル）。定義が無ければ空。 -/
  declared : List String
  /-- 意味: その前提が対象テーブルに対して何についての前提か（初期状態、更新前の状態、ほかの
  入力）。定義が無ければ「なし」。 -/
  about : Option AssumptionAbout
  /-- 意味: 今回の検証での使用の区分（外部確認が必要、今回の証明では未使用、使用状況が確定して
  いない）。 -/
  use : AssumptionUse
  deriving DecidableEq, Repr

/-- 意味: 明示された前提 `a` の、報告書の行を作る。

例: 前提 A1 について、宣言したテーブル `raw.orders`、区分「ほかの入力」「外部確認が必要」の行。 -/
def assumptionRow (c : Checkers) (r : Request) (a : String × Digest) : AssumptionRow :=
  ⟨a, ((c.lib.assume a).map (·.declared)).getD [], aboutOf c r a, assumptionUse c r a⟩

/-- Something the report names as to be confirmed outside: about the world outside the
verified closure or about the fidelity of the model. Flowtract cannot establish it. It is
report content, not a hypothesis of a generated proof goal.

意味: 報告書が外部で確認する事項として挙げる、検証した依存閉包の外の世界、またはモデルの忠実性に
ついての事項。Flowtract は確かめられない。仕様が明示する前提（`assumptions`）とは別のもので、
利用者が書くのではなく、報告書が常に挙げる。生成される証明目標の仮定ではない（証明がこれを
使うことは無い）。結果が実際のパイプラインについて述べていると言えるための条件である。

例: 「`mart.orders_current` の既にあるテーブルは、列（INT64、INT64）のテーブルである」。 -/
inductive OutsidePremise where
  /-- 意味: 依存閉包の外の処理（閉包の外のアクションやフック、ほかのプロジェクト、手作業の変更）が、
  挙げたテーブル（依存閉包のノード）に書き込まず、変更しないこと。 -/
  | noInterference (tables : List String)
  /-- 意味: テーブルを作る・更新する処理が、宣言された更新方式についての、枠組みの標準のもので
  あること（作成と全件更新はクエリの結果での置換、追加は挿入、キーによる更新と追加は MERGE）。
  Flowtract が検証するのは、この更新のモデルのもとでのコンパイル済みのクエリであり、枠組みが
  生成する文そのものではない。 -/
  | standardUpdate
  /-- 意味: 増分更新のノードの既にあるテーブルが、期待するスキーマ（どのテーブルか、種別、列の
  並び）に合っていること。実際のテーブルのスキーマは、Flowtract は読まない。 -/
  | existingSchema (expected : ExpectedTable)
  /-- 意味: 依存閉包が読む外部入力テーブルが、Lean で宣言されたスキーマ（どのテーブルか、列の名前・
  型・モード、列の並び）のとおりであること。実際のテーブルのスキーマは、Flowtract は読まない。
  変換（`Flowtract.Translate`）は、このスキーマを解析器に渡し、形式モデルの入力のテーブルの型を
  ここから作る。検証の依頼（`Request`）は宣言されたスキーマをまだ持たないので、`mkReport` はこの
  事項をまだ挙げない（変換の答えが、同じ内容を自分の `outsidePremises` に挙げる）。 -/
  | inputSchema (expected : Schema.Table)
  deriving DecidableEq, Repr

/-- The expected tables of the closure of an implementation version: one for every
incremental node, with the schema derived from its creation query. Not available (`none`)
if the closure cannot be resolved or is not well typed. Column names are not provided until the SQL analysis delivers them.

意味: 実装の版の依存閉包の、増分更新のノードそれぞれについて、既にあるテーブルに期待するスキーマの
一覧（`Pipeline.expectedTables`）。閉包のノードを解決できないとき、型付けに失敗するノードがある
ときは「提供できない」（`none`。途中までの一覧や空の一覧を、全部であるかのように返さない）。列の名前は、SQL の解析（E2）が
与えるまで「提供されていない」とする（作らない）。 -/
def closureExpectedTables (c : Checkers) (v : VersionIdentity) : Option (List ExpectedTable) :=
  match pipelineNodes c.resolve v.closure with
  | some ns => expectedTables c.registry (fun _ => none) (c.catalog v.compiledArtifact) ns
  | none => none

/-- The nodes of the graph outside the closure that are not supported nodes, each with its
declared features without formal meaning. Information only.

意味: 依存グラフのノードのうち、依存閉包の外にあって、対応しているノードでないもの（種別が
テーブル・ビュー・増分更新でない、または意味を定めていない機能を宣言している）の名前と、宣言された
機能の一覧。閉包のテーブルに書き込みうる候補として、情報として挙げるだけで、対象を拒否する理由には
しない。依存グラフを読めなければ空（その場合、検証は別の条件で成立しない）。 -/
def outsideWriters (c : Checkers) (v : VersionIdentity) : List (String × List (String × String)) :=
  match c.graph v.compiledArtifact with
  | some g =>
    (g.nodes.filter fun n =>
      !(v.closure.map (·.1)).contains n.name &&
        (!(n.kind == .table || n.kind == .view || n.kind == .incremental) ||
          !n.declaredUnsupported.isEmpty)).map fun n => (n.name, n.declaredUnsupported)
  | none => []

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
  現在の実装についての証明としても反例としても数えず、検証の成立も妨げない。製品の証拠は証明目標を
  申告しないので、命題のキーに重複の無い仕様（整っている仕様）の製品の実行では空であり（`Verify.unused_nil`）、
  利用者向けの報告には書かない。重複のある仕様は整っておらず、検証は成り立たない（多くは入力が使えないもの）。 -/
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
  /-- Every assumption the specification states. Which of them the accepted proofs use —
  those are to be confirmed outside — is in `assumptionRows`.

  意味: 仕様が明示している前提の全部。証明済みの命題はこれらの前提のもとで成り立つ。実データで
  成り立つかどうかは Flowtract の外で確認する。今回受理された証明がどれを使ったかは
  `assumptionRows` に並ぶ。 -/
  assumptions : AssumptionSet
  /-- Every stated assumption with the tables it declares, what it is about relative to the
  target, and how the accepted proofs of this verification use it: needs outside
  confirmation, not used by the proofs of this verification, or usage not determined.

  意味: 仕様が明示している前提それぞれの行。前提が宣言したテーブル、対象テーブルに対して何に
  ついての前提か、今回の検証での使用の区分（外部確認が必要、今回の証明では未使用、使用状況が確定
  していない）を持つ。「未使用」は、その前提が成り立つことが示されたという意味ではない。 -/
  assumptionRows : List AssumptionRow
  /-- The conditions stated in words without a formal proposition. Nothing is claimed
  for them.

  意味: 仕様に言葉で書かれているが形式命題の無い条件の一覧。「形式化されていない条件」として
  並べるだけで、これらについては何も主張しない。検証の成否にも終了コードにも影響しない。 -/
  unformalized : List String
  /-- For every incremental table of the closure: the table and the concrete schema its
  existing table is expected to have. To be confirmed outside; never compared with a real
  table by Flowtract.

  意味: 依存閉包の増分更新のテーブルそれぞれについて、どのテーブルが、どのスキーマ（種別、列の
  並び）を持っていなければならないか。作成のクエリの出力から導出したもの。実際のテーブルがこの
  とおりであることは外部で確認する事項で、Flowtract が実際のスキーマを確かめたという意味では
  ない。「なし」は「提供できない」（閉包を解決できない、または型が合わない）であり、「増分更新の
  テーブルが無い」（空の一覧）とは別である。検証の成否にも終了コードにも影響しない。現在、生成
  される証明目標の仮定には入っていない（報告書の内容であり、モデルの忠実性についての前提）。 -/
  expectedTables : Option (List ExpectedTable) := none
  /-- 意味: 報告書が、外部で確認する事項として挙げる、依存閉包の外の世界とモデルの忠実性に
  ついての事項の一覧（閉包の外からの干渉が無いこと、更新の処理が標準のものであること、増分更新の
  テーブルごとの期待するスキーマ — 期待するテーブルが提供できないときは挙げない）。結果が実際の
  パイプラインについて述べていると言えるのは、これらが成り立つときである。証明目標の仮定では
  なく、検証の成否にも終了コードにも影響しない。 -/
  outsidePremises : List OutsidePremise := []
  /-- 意味: 依存閉包の外にあって、対応しているノードでないもの（閉包のテーブルに書き込みうる候補）の
  一覧。情報であり、検証の成否にも終了コードにも影響しない。 -/
  outsideWriters : List (String × List (String × String)) := []
  /-- 意味: 仕様が述べる、最終テーブルの出力の列（名前と型、順序どおり）。SQL の出力の列と一致しない文があれば、その
  最初の文の述べる列。文を読めなければ「なし」。 -/
  statedColumns : Option (List OutputColumn) := none
  /-- 意味: この実行の SQL が最終テーブルに与える出力の列（名前と型、順序どおり）。決まらなければ「なし」。 -/
  sqlColumns : Option (List OutputColumn) := none
  deriving DecidableEq, Repr

/-- 意味: 検証の依頼の仕様が述べる、最終テーブルの出力の列。SQL の出力の列と一致しない命題の文があれば、その最初の
文から、無ければ最初の命題の文から取る。 -/
def statedColumnsOf (c : Checkers) (r : Request) : Option (List OutputColumn) :=
  ((r.spec.propositions.find? fun p => !outputColumnsOk c r p).or r.spec.propositions.head?).bind
    fun p => (c.lib.req p.statement).map (·.columns)

/-- 意味: 報告書から読み取る、出力の列の食い違いの一覧。仕様の列か SQL の列のどちらかが分からなければ空（その場合は
`statedColumns` か `sqlColumns` が「なし」であることで見分けられる）。 -/
def Report.columnDifferences (x : Report) : List ColumnDifference :=
  match x.statedColumns, x.sqlColumns with
  | some s, some a => Flowtract.columnDifferences s a
  | _, _ => []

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
    assumptionRows := r.spec.allAssumptions.map (assumptionRow c r)
    unformalized := r.spec.unformalized
    expectedTables := closureExpectedTables c r.impl.version
    outsidePremises :=
      .noInterference (r.impl.version.closure.map (·.1)) :: .standardUpdate ::
        ((closureExpectedTables c r.impl.version).getD []).map .existingSchema
    outsideWriters := outsideWriters c r.impl.version
    statedColumns := statedColumnsOf c r
    sqlColumns := c.outputColumns r.impl.version.compiledArtifact r.spec.target }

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

/-- The conflicts about the satisfiability of assumption sets, read off the rows of the
report: per pair of a set for which a witness was judged valid and a set contained in it
for which a contradiction was judged valid anywhere in the evidence, the two sets and
every piece of evidence on either side, each with the proposition it was presented for.

意味: 報告書から読み取る、前提の充足可能性についての食い違いの診断の一覧。命題の行に現れる前提の
集合（行の明示された前提の集合と、証拠の証明が使った前提の集合。集合として同じものは一度だけ）の
うち、充足可能性の証人が有効と判定された証拠のある集合と、それに含まれ（同じ集合を含む）、矛盾の
証明が有効と判定された証拠のある集合の組それぞれについて、証人の側の集合、矛盾の証明の側の集合、
食い違っている証拠のすべてを、それぞれが出された命題の識別とともに並べる。証人の側と矛盾の証明の
側の証拠は、別々の命題の行のものでもよい。報告書の行にある情報だけから決まり、別に保持する項目
ではない。

例: 命題 P1 の証明に前提 A1・A2 を満たす実例が、命題 P2 の証明に A1 の矛盾の証明が添えられ、
どちらも有効と判定されていれば、証人の側の集合が A1・A2、矛盾の証明の側の集合が A1 である診断
一件（証人の側に P1 の証拠、矛盾の証明の側に P2 の証拠）。 -/
def Report.assumptionConflicts (x : Report) : List AssumptionConflict :=
  assumptionConflictsOf x.obligations

/-- The summary per statement for an incremental target, read off the rows of the report.

意味: 報告書から読み取る、増分更新の対象テーブルについての文ごとのまとめの一覧。命題の文と保証の
種類の組ごとに、その文を、テーブルがまだ無い状態からの実行について確立している行と、テーブルが
既にある実行について確立している行を、それぞれの範囲と、受理された証明が使う前提とともに並べる。
必要な証明が成立しているかを読み取るための並びであり、評価ではない: どちらの側にも行があっても、
それだけでは、繰り返し実行した後に性質が成り立つことの証明にはならない（初期状態の証明が与える
性質と、保存の証明が更新前の状態に仮定する性質が噛み合うことが要る。`goals_invariant_after_runs`）。
報告書の行にある情報だけから決まり、別に保持する項目ではない。対象テーブルが増分更新のノードで
なければ空で、この考えそのものが無い。

例: 文「注文 ID は重複しない」について、初期状態の側に REQ-SALES-01 の行（使う前提は「`sales_daily`
は存在しない」）、既にある実行の側に REQ-SALES-02 の行（使う前提は「更新前の `sales_daily` の注文
ID は重複しない」と A1）。 -/
def Report.statementCoverage (x : Report) : List StatementCoverage :=
  statementCoverageOf x.obligations

/-- 題名: 増分更新の対象について、文ごとのまとめに並ぶのは、その文と種類の命題の行のうち、何かを確立しているもののすべてであり、それだけである

**増分更新の対象テーブルについての文ごとのまとめに並ぶのは、その文と種類を持つ命題の行の
うち、その種類の実行について何かを確立しているもののすべてであり、それだけである。**

(1) まとめそれぞれについて: 初期状態の側にあるのは、仕様の命題のうち、まとめの文と種類を持ち、
行の範囲が初期状態について「何も確立していない」でないもの（したがって結果は「証明済み」。
`coverage_only_proved`）の行すべてであり、それだけである。行には、その範囲と、受理された証明が使う
前提が添えられる。既にある実行の側も同じである。

(2) 対象テーブルが増分更新のノードなら、仕様の命題それぞれについて、その文と種類のまとめがある
（どちらの側も空でありうる: その文を確立している証明が今回の検証に無い、と読める）。

(3) 対象テーブルが増分更新のノードでなければ、まとめの一覧は空で、どの命題の行も範囲を持たない。

まとめは、どの行が何を確立しているかを並べるだけである。初期状態の側と既にある実行の側の両方に
行があることは、繰り返し実行した後に性質が成り立つことを意味しない。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 増分更新の対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `sc` — 報告書のまとめの一覧にあるまとめ。例: 文「注文 ID は重複しない」（事後条件）についてのまとめ
* `w` — まとめの行。例: REQ-SALES-02 の事後条件の行
* `p` — 仕様の命題。例: 要件 REQ-SALES-02 の事後条件
* `cv` — その命題の行に載る範囲。例: どちらも「その前提を満たすものに限る」 -/
theorem statementCoverage_reported (c : Checkers) (r : Request) :
    (∀ sc ∈ (mkReport c r).statementCoverage,
      (∀ w, w ∈ sc.initial ↔ ∃ p ∈ r.spec.propositions, p.statement = sc.statement ∧
        p.kind = sc.kind ∧ ∃ cv, rowCoverage c r p = some cv ∧ cv.initial ≠ .nothing ∧
          w = ⟨p.key, cv.initial, (obligationRow c r p).used⟩) ∧
      (∀ w, w ∈ sc.update ↔ ∃ p ∈ r.spec.propositions, p.statement = sc.statement ∧
        p.kind = sc.kind ∧ ∃ cv, rowCoverage c r p = some cv ∧ cv.update ≠ .nothing ∧
          w = ⟨p.key, cv.update, (obligationRow c r p).used⟩)) ∧
    (targetIncremental c r = true → ∀ p ∈ r.spec.propositions,
      ∃ sc ∈ (mkReport c r).statementCoverage,
        sc.statement = p.statement ∧ sc.kind = p.kind) ∧
    (targetIncremental c r = false → (mkReport c r).statementCoverage = [] ∧
      ∀ p ∈ r.spec.propositions, (obligationRow c r p).coverage = none) := by
  refine ⟨fun sc hsc => ?_, fun hinc p hp => ?_, fun hinc => ?_⟩
  · obtain ⟨sk, _, rfl⟩ := List.mem_map.1 hsc
    exact ⟨mem_coveringRows_iff c r _ _ _, mem_coveringRows_iff c r _ _ _⟩
  · refine ⟨_, List.mem_map.2 ⟨(p.statement, p.kind), List.mem_eraseDups.2
      (List.mem_map.2 ⟨obligationRow c r p, List.mem_filter.2
        ⟨List.mem_map.2 ⟨p, hp, rfl⟩, ?_⟩, rfl⟩), rfl⟩, rfl, rfl⟩
    show (rowCoverage c r p).isSome = true
    simp [rowCoverage, hinc]
  · have hnone : ∀ p, (obligationRow c r p).coverage = none := fun p => by
      show rowCoverage c r p = none
      simp [rowCoverage, hinc]
    refine ⟨?_, fun p _ => hnone p⟩
    show statementCoverageOf (r.spec.propositions.map (obligationRow c r)) = []
    have : (r.spec.propositions.map (obligationRow c r)).filter (·.coverage.isSome) = [] := by
      rw [List.filter_eq_nil_iff]
      intro row hrow
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hrow
      simp [hnone p]
    simp [statementCoverageOf, this]

/-- 意味: 報告書から読み取る、使用の区分が `u` である明示された前提の一覧。

例: `u` が「外部確認が必要」なら、今回受理された証明が使っている前提の一覧。 -/
def Report.assumptionsWith (x : Report) (u : AssumptionUse) : AssumptionSet :=
  (x.assumptionRows.filter fun row => row.use == u).map (·.assumption)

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

/-- 題名: 報告書の終了の大分類は、理由（最初に満たされない条件）に付く分類で、理由が無ければ「成功」である

**終了の大分類は、理由である条件に付く分類である。** 理由が無ければ「成功」。

変数:
* `x` — 要件検証の報告書。例: 条件「来歴」が不成立と並んだ報告書 -/
theorem Report.exitClass_reason (x : Report) :
    x.exitClass = match x.exitReason with
      | none => ExitClass.success
      | some k => k.exitClass := by
  unfold Report.exitClass exitClassOf Report.exitReason
  cases firstFailed x.conditions <;> rfl

/-! ### The report agrees with the verification result -/

/-- 題名: 報告書が「成立」と記すのは、検証が成立するとき、かつそのときに限る

**The report is established exactly when the verification is.**

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem mkReport_established (c : Checkers) (r : Request) :
    (mkReport c r).established = verify c r :=
  (verify_eq_conditions c r).symm

/-- 題名: 報告書は、依頼の対象テーブル、仕様の本文の識別値、実装の識別情報の全体を持つ

**The report identifies what it is about**: the target, the digest of the
specification and the whole implementation identity (revision, compiled artifact,
closure, configuration, semantics and tool versions) of the request it was made for.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem report_identifies (c : Checkers) (r : Request) :
    (mkReport c r).target = r.target ∧ (mkReport c r).specDigest = r.spec.specDigest ∧
      (mkReport c r).impl = r.impl :=
  ⟨rfl, rfl, rfl⟩

/-- 題名: 成立した報告書では、どの証拠の来歴も、報告書の仕様の識別値とツールの版に一致する

**An established report is about one specification and one implementation**: every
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

/-- 題名: 報告書の 3 つの観点（来歴・証明・整合）は、それぞれ検証の対応する部分の検査の結果である

**Each aspect is exactly its part of the verification.**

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
        (closureStatus c r.impl.version == .supported) && typesOk c r &&
        columnsOk c r) := by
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
      cases (closureStatus c r.impl.version == .supported) <;> cases typesOk c r <;> cases columnsOk c r <;> rfl

/-- 題名: 成立した報告書には、どの命題にも対応しない証拠が無い

**どの命題にも対応しない証拠がある報告書は、成立していない。** 成立した報告書の「どの命題にも
対応しない証拠」の一覧は空である。したがって、そのような証拠が一件でも添えられた依頼の検証は、
ほかの命題がすべて証明済みでも成立せず、その証拠は一覧に並ぶ（`evidence_reported`）。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem established_no_unmatched (c : Checkers) (r : Request)
    (h : (mkReport c r).established = true) : (mkReport c r).unmatched = [] := by
  rw [mkReport_established] at h
  exact (unmatched_nil_iff r).2 (verify_sound c r h).matched

/-- 題名: 報告書が「成立」と記すのは、整合・来歴・証明の 3 つの観点がすべて成り立つとき、かつそのときに限る

The verification is established exactly when all three aspects hold. A proved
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
    cases (closureStatus c r.impl.version == .supported) <;> cases typesOk c r <;> cases columnsOk c r <;>
    cases obligationsOk c r <;> rfl

/-- 題名: 報告書に載る反例は、どれも範囲が「形式モデル上」である

Counterexamples in the report are counterexamples of the formal model only.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `x` — 報告書に載った反例の任意の一件。例: 要件の事後条件に対する、形式モデル上の反例 -/
theorem mkReport_counterexamples (c : Checkers) (r : Request) :
    ∀ x ∈ (mkReport c r).refutations, x.scope = .formalModel :=
  fun x hx => Review.refutation_formal_only c r x hx

/-- 題名: 依頼のどの証拠も、命題の行か「どの命題にも対応しない証拠」の一覧に、来歴と今回のものかどうかとともに載る

**依頼に添えられた証拠は、一件残らず報告書に現れる。** 仕様の命題に対応する証拠は、その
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

/-- 題名: 報告書の満たされない条件の一覧が空であるのは、検証が成立するとき、かつそのときに限る

The failed conditions are empty exactly when the verification is established.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem mkReport_failed_nil (c : Checkers) (r : Request) :
    (mkReport c r).failed = [] ↔ verify c r = true := by
  rw [← mkReport_established c r]
  simp [Report.failed, Report.established, List.filter_eq_nil_iff, List.all_eq_true]

/-- 題名: 報告書の行の識別は仕様の命題の識別と同じ順に並び、仕様のどの命題の行も報告書にある

The keys of the rows of the report are the keys of the propositions of the
specification, in the same order, and the row of every proposition is in the report. So
the report has no row whose key is not the key of a proposition of the specification:
nothing is reported as proved that is not a proposition of the specification.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 依頼の仕様の命題の任意の一つ。例: 要件 REQ-SALES-01 の事後条件「売上金額は負にならない」 -/
theorem mkReport_obligations (c : Checkers) (r : Request) :
    (mkReport c r).obligations.map (·.key) = r.spec.propositions.map (·.key) ∧
    ∀ p ∈ r.spec.propositions, obligationRow c r p ∈ (mkReport c r).obligations := by
  refine ⟨?_, fun p hp => List.mem_map.2 ⟨p, hp, rfl⟩⟩
  simp [mkReport, obligationRow, Function.comp_def]

/-- 題名: （検査器が健全なら）報告書で「証明済み」の行は仕様の命題の行で、その証明目標は行に並ぶ前提のもとで成り立ち、前提は同時に成り立ちうる

**報告書で「証明済み」とされた行は、証明である。** 検査器が健全なとき: その行は仕様の命題の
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
  exact ⟨p, hpm, rfl, rfl, rfl, (rowResult_proved_sound E c hc r p hp).2.2.2.2⟩

/-- 題名: （検査器が健全なら）報告書で「反例あり」の行は仕様の命題の行で、その証明目標は行に並ぶ前提のもとで成り立たない

**報告書で「反例あり」とされた行は、形式モデルの上の反例である。** 検査器が健全なとき:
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

/-- 題名: 成立した報告書には満たされない条件が無く、依存閉包は対応範囲内で、どの命題の行も「証明済み」である

An established report has no failed condition, a supported closure and every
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
    ⟨hv.version, hv.support, hv.types.1 p hp, hv.columns p hp, hv.obligations p hp,
      (obligations_no_satConflict c r hv.obligations).2 p hp⟩

/-- 題名: 報告書の前提の一覧は、仕様が明示した前提の全体である

Every stated assumption is listed: an established verification never removes an
assumption from the report.

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 前提を 2 件明示した仕様についての、sales_daily の実装の版 v12 の依頼 -/
theorem mkReport_assumptions (c : Checkers) (r : Request) :
    (mkReport c r).assumptions = r.spec.allAssumptions := rfl

/-- 題名: 明示された前提は一件残らず、使用の区分・対象テーブルに対する区分・宣言したテーブルとともに報告書に並ぶ

**明示された前提は、一件残らず、使用の区分と宣言したテーブルとともに報告に並ぶ。** 前提の
行の並びは、仕様が明示した前提の並びそのものである。行の使用の区分は `assumptionUse`、対象
テーブルに対する区分は宣言から決まる区分（`aboutOf`）、宣言したテーブルは前提の定義のものである。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `row` — 報告書の前提の行。例: 前提 A1 の行
* `d` — その前提の定義。例: `raw.orders` を宣言した定義 -/
theorem mkReport_assumptionRows (c : Checkers) (r : Request) :
    (mkReport c r).assumptionRows.map (·.assumption) = r.spec.allAssumptions ∧
    ∀ row ∈ (mkReport c r).assumptionRows,
      row.use = assumptionUse c r row.assumption ∧ row.about = aboutOf c r row.assumption ∧
      ∀ d, c.lib.assume row.assumption = some d → row.declared = d.declared := by
  refine ⟨by simp [mkReport, assumptionRow, Function.comp_def], fun row hrow => ?_⟩
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hrow
  exact ⟨rfl, rfl, fun d hd => by
    have hd' : c.lib.assume a = some d := hd
    simp [assumptionRow, hd']⟩

/-- 題名: 使用の区分ごとの前提の一覧に並ぶのは、明示された前提のうち、その区分を持つものである

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `u` — 使用の区分。例: 「今回の証明では未使用」
* `a` — 前提。例: 前提 A2 -/
theorem mem_assumptionsWith_iff (c : Checkers) (r : Request) (u : AssumptionUse)
    (a : String × Digest) :
    a ∈ (mkReport c r).assumptionsWith u ↔ a ∈ r.spec.allAssumptions ∧ assumptionUse c r a = u := by
  simp only [Report.assumptionsWith, mkReport, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨row, ⟨⟨a', ha', rfl⟩, hu⟩, rfl⟩
    exact ⟨ha', hu⟩
  · rintro ⟨ha, hu⟩
    exact ⟨assumptionRow c r a, ⟨⟨a, ha, rfl⟩, hu⟩, rfl⟩

/-- 題名: 検証が成立したとき、明示された前提は「外部確認が必要」と「今回の証明では未使用」のちょうど一方に並び、「確定していない」ものは無い

**検証が成立したとき、明示された前提は「外部確認が必要」と「今回の証明では未使用」の二つに
分かれ、「使用状況が確定していない」ものは無い。** 「外部確認が必要」に並ぶのは、どれかの命題の
受理された証明が仮定に持つ前提、「今回の証明では未使用」に並ぶのは、どの命題の受理された証明も
仮定に持たない前提であり、明示された前提はどれも、ちょうど一方に並ぶ。未使用の前提があっても
検証は成立している。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `a` — 明示された前提。例: 前提 A2
* `p` — 仕様の命題。例: 要件 REQ-SALES-01 の事後条件 -/
theorem established_assumptions_partition (c : Checkers) (r : Request)
    (h : (mkReport c r).established = true) :
    (mkReport c r).assumptionsWith .undetermined = [] ∧
    ∀ a ∈ r.spec.allAssumptions,
      (a ∈ (mkReport c r).assumptionsWith .needsConfirmation ↔
        ∃ p ∈ r.spec.propositions, a ∈ rowUsed c r p) ∧
      (a ∈ (mkReport c r).assumptionsWith .unused ↔
        ∀ p ∈ r.spec.propositions, a ∉ rowUsed c r p) ∧
      (a ∈ (mkReport c r).assumptionsWith .needsConfirmation ↔
        a ∉ (mkReport c r).assumptionsWith .unused) := by
  rw [mkReport_established] at h
  have hnu : ∀ a, assumptionUse c r a ≠ .undetermined := fun a hu =>
    ((assumptionUse_iff c r a).2.2.1 hu).2 h
  refine ⟨?_, fun a ha => ?_⟩
  · cases hl : (mkReport c r).assumptionsWith .undetermined with
    | nil => rfl
    | cons a as =>
      have : a ∈ (mkReport c r).assumptionsWith .undetermined := by rw [hl]; exact List.mem_cons_self
      exact absurd ((mem_assumptionsWith_iff c r _ a).1 this).2 (hnu a)
  · have h1 := (assumptionUse_iff c r a).1
    have h2 := (assumptionUse_iff c r a).2.1
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_assumptionsWith_iff, h1]
      exact ⟨fun x => x.2, fun x => ⟨ha, x⟩⟩
    · rw [mem_assumptionsWith_iff, h2]
      exact ⟨fun x => x.2.1, fun x => ⟨ha, x, h⟩⟩
    · rw [mem_assumptionsWith_iff, mem_assumptionsWith_iff]
      constructor
      · rintro ⟨_, hn⟩ ⟨_, hu⟩
        rw [hn] at hu
        cases hu
      · intro hn
        refine ⟨ha, ?_⟩
        cases hu : assumptionUse c r a with
        | needsConfirmation => rfl
        | unused => exact absurd ⟨ha, hu⟩ hn
        | undetermined => exact absurd hu (hnu a)

/-- 題名: 「今回の証明では未使用」の前提があるなら、検証は成立し、どの命題も証明済みで、判定「証明済み」のどの証明もその前提を使うと申告していない

**「今回の証明では未使用」と報告された前提は、どの受理された証明の仮定にも無く、検証は
成立している。** 仕様のどの命題の結果も「証明済み」であり、その命題に出された、判定が「証明済み」の
証明のどれも、その前提を使うと申告していない。検証が成立していなければ、どの前提も未使用とは
報告されない。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `a` — 「今回の証明では未使用」と報告された前提。例: 前提 A2
* `p` — 仕様の命題。例: 要件 REQ-SALES-01 の事後条件
* `e` — その命題に出された証拠のうち、判定が「証明済み」のもの。例: A1 だけを使う証明
* `prf` — その証明の識別子。例: 提出された証明ファイルの識別子
* `used` — その証明が使う前提の一覧。例: A1 -/
theorem unused_sound_usage (c : Checkers) (r : Request) (a : String × Digest)
    (h : a ∈ (mkReport c r).assumptionsWith .unused) :
    verify c r = true ∧ ∀ p ∈ r.spec.propositions, rowResult c r p = .proved ∧
      ∀ e ∈ r.evidence, e.key = p.key → evidenceVerdict c r.spec r.impl.version p e = .proved →
        ∀ prf used, e.artifact = .proof prf used → a ∉ used := by
  obtain ⟨hno, hv⟩ := (assumptionUse_iff c r a).2.1.1 ((mem_assumptionsWith_iff c r _ a).1 h).2
  have hall : ∀ p ∈ r.spec.propositions, rowResult c r p = .proved := fun p hp =>
    (mkReport_pass c r ((mkReport_established c r).trans hv)).2.2 _ (List.mem_map.2 ⟨p, hp, rfl⟩)
  refine ⟨hv, fun p hp => ⟨hall p hp, fun e he hk hv' prf used hart hu => ?_⟩⟩
  exact hno p hp ((mem_rowUsed_iff c r p a).2 ⟨hall p hp, e, he, hk, hv', prf, used, hart, hu⟩)

/-- 題名: （検査器が健全なら）検証が成立したとき、どの命題の証明目標も、「外部確認が必要」の前提だけを仮定にして成り立つ

**検証が成立したとき、仕様のどの命題も、「外部確認が必要」と報告された前提だけのもとで
成り立つ。** 検査器が健全なとき: 仕様の命題それぞれについて、今回生成した証明目標は、報告書の
「外部確認が必要」の前提の一覧だけを仮定にしても成り立つ。「今回の証明では未使用」の前提は、
この検証の結果には要らない。未使用の前提が成り立つことが示されたわけではなく、外部確認が必要な
前提が実データで成り立つことも、ここでは確かめられない。

変数:
* `E` — 信頼される翻訳（コンパイル済み SQL と要件ライブラリが表す意味）。例: 要件の文の識別子を条件に対応づける翻訳
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題。例: 要件 REQ-SALES-01 の事後条件 -/
theorem established_holds_under_confirmed (E : Elab) (c : Checkers) (hc : CheckersSound E c)
    (r : Request) (h : (mkReport c r).established = true) :
    ∀ p ∈ r.spec.propositions,
      (genGoal r.spec r.impl.version p
        ((mkReport c r).assumptionsWith .needsConfirmation)).denote E := by
  intro p hp
  have hpr : rowResult c r p = .proved :=
    (mkReport_pass c r h).2.2 _ (List.mem_map.2 ⟨p, hp, rfl⟩)
  refine denote_weaken E (genGoal r.spec r.impl.version p (rowUsed c r p)) _ (fun x hx => ?_)
    (rowUsed_sufficient E c hc r p hpr)
  exact (mem_assumptionsWith_iff c r _ x).2
    ⟨statedFor_sub_all r.spec p hp x (rowUsed_sub_stated c r p x hx),
      (assumptionUse_iff c r x).1.2 ⟨p, hp, hx⟩⟩

/-- 題名: 形式命題の無い条件の一覧だけが違う 2 つの検証の成否は同じである

**形式化されていない条件は、検証の結果を変えない。** 入力の仕様から読まれる内容が「形式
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
    closureStatus c r.impl.version == .supported && typesOk c r && columnsOk c r &&
    obligationsOk c r) = _
  rw [hb]
  rfl

/-- 題名: 形式命題の無い条件の一覧だけが違う 2 つの検証の報告書は、その一覧を除いて同じである

**形式化されていない条件は、報告書の中でその一覧にだけ現れる。** 入力の仕様から読まれる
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
      (.outputColumns, columnsOk c r), (.nonempty, !r.spec.propositions.isEmpty), (.obligations, obligationsOk c r)] = _
    rw [hb]
    rfl
  have hrow : assumptionRow { c with spec := read }
      { r with spec := { r.spec with unformalized := u } } = assumptionRow c r := by
    funext a
    show (⟨a, ((c.lib.assume a).map (·.declared)).getD [], aboutOf c r a,
      if r.spec.propositions.any (fun p => (rowUsed c r p).contains a) then .needsConfirmation
      else if verify { c with spec := read } { r with spec := { r.spec with unformalized := u } }
        then .unused
      else .undetermined⟩ : AssumptionRow) = _
    rw [verify_ignores_unformalized c r u read hread]
    rfl
  show ({ mkReport c r with
    conditions := verifyConditions { c with spec := read }
      { r with spec := { r.spec with unformalized := u } }
    assumptionRows := r.spec.allAssumptions.map (assumptionRow { c with spec := read }
      { r with spec := { r.spec with unformalized := u } })
    unformalized := u } : Report) = _
  rw [hc, hrow]
  rfl

/-- 題名: 検証報告の対応表は登録簿の対応表そのもので、どの行も製品の実装済み・対応済みと示さず、関数を完全対応と示すのはレビューの記録があるときだけである

The support tables of the report are the tables of the registry. No entry is shown as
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

/-- 題名: 報告書の大分類が「成功」になるのは、報告書が成立しているとき、かつそのときに限る

**終了の大分類が「成功」になるのは、報告書が成立しているとき、かつそのときに限る。** どの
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

/-- 題名: 報告書の大分類が「呼び出しの誤り」になることは無い

A report never has the class of a wrong invocation: that is an outcome without a
report.

変数:
* `x` — 要件検証の報告書。例: 条件「来歴」が不成立と並んだ報告書 -/
theorem Report.exitClass_not_usage (x : Report) : x.exitClass ≠ .usage := by
  unfold Report.exitClass exitClassOf
  cases firstFailed x.conditions with
  | none => simp
  | some k => cases k <;> simp [VerifyCondition.exitClass]

/-- 題名: 報告書の大分類が「処理エラー」になるのは、最初に満たされない条件が「証拠に矛盾が無い」であるとき、かつそのときに限る

**報告書の終了の大分類が「処理エラー」になるのは、並び順で最初に成り立たない条件が「証拠に
矛盾が無い」であるとき、かつそのときに限る。** どの報告書についても成り立つ。

変数:
* `x` — 要件検証の報告書。例: 条件「証拠に矛盾が無い」が不成立と並んだ報告書 -/
theorem Report.exitClass_failure_iff (x : Report) :
    x.exitClass = .failure ↔ firstFailed x.conditions = some .evidenceConsistent := by
  unfold Report.exitClass exitClassOf
  cases firstFailed x.conditions with
  | none => simp
  | some k => cases k <;> simp [VerifyCondition.exitClass]

/-- 題名: 証明と確認済みの反例が食い違う命題は、すべて報告書の診断に並び、診断にあるのはそのような命題だけである

**証拠の矛盾は、すべて診断に並ぶ。** 仕様の命題について検査器の答えが矛盾しているなら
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

/-- 題名: 証拠の矛盾の診断の一覧が空であるのは、仕様のどの命題でも証明と確認済みの反例が食い違わないとき、かつそのときに限る

**証拠に矛盾が無ければ、診断の一覧は空であり、その逆も成り立つ。**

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

/-- 題名: 報告書の入力と対応範囲の条件の計算がすべて真であることは、それらの条件が命題として成り立つことと同じである

The usability and support conditions of a report, as propositions.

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

/-- 題名: 報告書の大分類が「処理エラー」になるのは、ある命題に技術的な異常があるとき、かつそのときに限る

**報告書の終了の大分類が「処理エラー」（終了コード 5）になるのは、ある命題に検証の仕組みの
技術的な異常があるとき、かつそのときに限る。** 異常とは、(1) 検査を通った証明と確認済みの反例の
両方が出されていること、または (2) その命題の証拠が、前提の充足可能性についての検査器の答えの
食い違いに加わっていること（`HasAnomaly`）。(2) がどれかの命題にあるのは、依頼の証拠の全体で、
ある前提の集合の充足可能性の証人と、その集合に含まれる集合の矛盾の証明の両方が有効と判定されて
いるとき、かつそのときに限る（`satConflict_iff`）: 証人と矛盾の証明が同じ命題の証拠に添えられて
いても、別々の命題の証拠に添えられていてもよく、明示された前提についてのものでも、証明が使った
前提についてのものでもよい。含まれるとは、並び順と重複を除いて、矛盾の証明の側の前提の識別が
どれも証人の側の集合にあることである（同じ集合でも、真部分集合でもよい）。
数えるのは、検査と監査を通り明示された前提だけを使う証明に添えられた証人と矛盾の証明だけであり、
したがって、明示された前提の範囲内の集合だけである（`carriesSat_within`）。仕様に無い前提を使う
証明に添えられたものは数えない（`unstated_evidence_no_anomaly`）。
ある集合の矛盾の証明と、その真部分集合の証人が並ぶ場合は、(2) に当たらない。
検査を通った証明とは、今回生成した証明目標に
ついて証明検査と監査を通り、明示された前提だけを使う証明であり、充足可能性の証人の有無は問わない
（`checkedProof`）。ほかの条件（来歴、証拠と命題の対応、ほかの命題の文の型など）が成り立つか
どうかには依らない。どちらの証拠も優先しない: その命題は証明済みにも反例ありにもならず
（`rowReasons_conflicting_iff`）、食い違った証拠は診断に並ぶ（`conflict_reported`、
`assumptionConflict_reported`）。入力の不備や未証明の命題がほかにあっても、それらとしては報告
されない。検査器が健全なら、この異常は起こらない（`hasAnomaly_unsound`）。

異常があると言えるのは、その命題の検査が形式化された意味論の中で行えるときだけである
（`hasAnomaly_precheck`）: 実装の版が検査済みで対応範囲内になく、または命題の文が対象テーブルに
合わなければ、有効な証拠は無く、異常も無い。対応範囲外の設定のもとでは、対応範囲外として終わる。

変数:
* `c` — 信頼する検査器一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 技術的な異常のある、仕様の命題。例: 証明と反例の両方が検査を通った、要件 REQ-SALES-01 の事後条件 -/
theorem exit_failure_iff (c : Checkers) (r : Request) :
    (mkReport c r).exitClass = .failure ↔ ∃ p ∈ r.spec.propositions, HasAnomaly c r p := by
  show exitClassOf VerifyCondition.exitClass
      ([] ++ (.evidenceConsistent, evidenceConsistentOk c r) ::
       [(.wellFormed, decide r.spec.WellFormed),
        (.target, r.spec.target == r.target),
        (.specification, c.spec r.spec.specDigest r.target == some r.spec),
        (.bindings, bindingsOk r), (.evidenceMatched, evidenceMatchedOk r),
        (.implementation, identityOk c r.spec.target r.impl.version r.closureOrder),
        (.environment, environmentOk c r.impl.version r.closureOrder),
        (.support, closureStatus c r.impl.version == .supported), (.types, typesOk c r),
        (.outputColumns, columnsOk c r), (.nonempty, !r.spec.propositions.isEmpty), (.obligations, obligationsOk c r)]) =
    .failure ↔ _
  refine (exitClass_single_split VerifyCondition.exitClass _ _ _ _ _ (by decide) ?_ rfl ?_).trans ?_
  · simp
  · simp [VerifyCondition.exitClass]
  rw [evidenceConsistentOk_false_iff]
  simp

/-- 題名: 報告書の大分類が「成立しない」になるのは、異常が無く入力が使え対応範囲内で、命題が無いか証明済みでない命題があるとき、かつそのときに限る

**「成立しない」（終了コード 1）と報告されるのは、証拠に矛盾が無く、入力が使え、処理が対応
範囲内にあり、それでも証明が足りないとき、かつそのときに限る。** すなわち、どの命題にも検査を
通った証明と確認済みの反例の両方が出されていることが無く、どの命題の証拠も、前提の集合の充足
可能性の証人と、その集合に含まれる集合の矛盾の証明の食い違いに加わっておらず、仕様が整い、対象テーブルが一致し、
依頼の仕様が入力の仕様から読んだ内容そのもので、証拠がどれもこの依頼のもので、どれも仕様の命題の
どれかに対応し、実装の版が検査済みで実行設定が対応範囲内にあり、依存閉包の全体が翻訳でき、文が
対象テーブルの型に合っていて、明示された前提がどれも定義され、検証対象の正当な入力だけを宣言
していて、そのうえで、仕様に命題が一つも無いか、結果が「証明済み」でない命題がある。技術的な
異常、入力の不備、対応範囲外が、証明の不足として報告されることは無い。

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
      (∀ p ∈ r.spec.propositions, ¬ HasAnomaly c r p) ∧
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
       [(.outputColumns, columnsOk c r), (.nonempty, !r.spec.propositions.isEmpty), (.obligations, obligationsOk c r)]) =
    .notEstablished ↔ _
  refine (exitClass_notEstablished_split VerifyCondition.exitClass _ _ ?_ ?_).trans ?_
  · simp [VerifyCondition.exitClass]
  · simp [VerifyCondition.exitClass]
  rw [List.all_append, Bool.and_eq_true, inputConditions_iff]
  have hobl : VersionValid c r.spec.target r.impl.version r.closureOrder →
      closureStatus c r.impl.version = .supported → TypesValid c r →
      ((columnsOk c r = false ∨ obligationsOk c r = false) ↔
        ∃ p ∈ r.spec.propositions, rowResult c r p ≠ .proved) := by
    intro hv hs ht
    cases hcb : columnsOk c r with
    | false =>
      refine ⟨fun _ => Classical.byContradiction fun hno => ?_, fun _ => .inl rfl⟩
      have : columnsOk c r = true := (columnsOk_iff c r).2 fun p hp =>
        ((rowResult_proved_iff c r p).1
          (Classical.byContradiction fun hne => hno ⟨p, hp, hne⟩)).2.2.2.1
      rw [hcb] at this
      cases this
    | true =>
    have hcol := (columnsOk_iff c r).1 hcb
    simp only [Bool.true_eq_false, false_or]
    constructor
    · intro hf
      refine Classical.byContradiction fun hno => ?_
      have : obligationsOk c r = true := (obligations_all_proved c r hv hs ht hcol).2 fun p hp =>
        Classical.byContradiction fun hne => hno ⟨p, hp, hne⟩
      rw [hf] at this
      cases this
    · rintro ⟨p, hp, hne⟩
      cases hob : obligationsOk c r with
      | false => rfl
      | true => exact absurd ((obligations_all_proved c r hv hs ht hcol).1 hob p hp) hne
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_false_iff,
    Bool.not_eq_false', List.isEmpty_iff, evidenceConsistentOk_iff]
  constructor
  · rintro ⟨⟨h0, h1, h2, h3, h4, hm, h5, h6, h7⟩, h9⟩
    refine ⟨h0, h1, h2, h3, h4, hm, h5, h6, h7, ?_⟩
    rcases h9 with h | h | h
    · exact .inr ((hobl h5 h6 h7).1 (.inl h))
    · exact .inl h
    · exact .inr ((hobl h5 h6 h7).1 (.inr h))
  · rintro ⟨h0, h1, h2, h3, h4, hm, h5, h6, h7, h9⟩
    refine ⟨⟨h0, h1, h2, h3, h4, hm, h5, h6, h7⟩, ?_⟩
    rcases h9 with h | h
    · exact .inr (.inl h)
    · exact ((hobl h5 h6 h7).2 h).imp id .inr

/-- 題名: 検証が成立した報告では、仕様が述べる出力の列と SQL の出力の列がどちらも分かっていて、同じであり、食い違いは 0 件である

変数:
* `c` — 信頼する検査器一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: `mart.valid_orders` についての依頼 -/
theorem established_columns (c : Checkers) (r : Request) (h : (mkReport c r).established = true) :
    ∃ cs, (mkReport c r).statedColumns = some cs ∧ (mkReport c r).sqlColumns = some cs ∧
      (mkReport c r).columnDifferences = [] := by
  have hv := (verify_iff c r).1 ((mkReport_established c r).symm.trans h)
  obtain ⟨p, ps, hps⟩ := List.exists_cons_of_ne_nil hv.nonempty
  have hf : r.spec.propositions.find? (fun p => !outputColumnsOk c r p) = none := by
    rw [List.find?_eq_none]
    intro q hq
    simp [(outputColumnsOk_iff c r q).2 (hv.columns q hq)]
  obtain ⟨rd, hrd, hc⟩ := hv.columns p (by rw [hps]; exact List.mem_cons_self)
  have h1 : (mkReport c r).statedColumns = some rd.columns := by
    show statedColumnsOf c r = _
    unfold statedColumnsOf
    rw [hf, hps]
    simp [hrd]
  have h2 : (mkReport c r).sqlColumns = some rd.columns := hc
  refine ⟨rd.columns, h1, h2, ?_⟩
  unfold Report.columnDifferences
  rw [h1, h2]
  exact (columnDifferences_nil_iff _ _).2 rfl

/-- 題名: SQL の出力の列が仕様の述べる列と一致せず、どちらの列も分かっている報告には、食い違いが 1 件以上挙がっている

変数:
* `c` — 信頼する検査器一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 同じ型の 2 つの列の名前を入れ替えた SQL についての依頼
* `s`、`a` — 報告の、仕様が述べる列と SQL の出力の列 -/
theorem columns_differences_listed (c : Checkers) (r : Request) (h : columnsOk c r = false)
    (s a : List OutputColumn) (hs : (mkReport c r).statedColumns = some s)
    (ha : (mkReport c r).sqlColumns = some a) : (mkReport c r).columnDifferences ≠ [] := by
  have hd : (mkReport c r).columnDifferences = Flowtract.columnDifferences s a := by
    unfold Report.columnDifferences; rw [hs, ha]
  rw [hd]
  intro hn
  have he := (columnDifferences_nil_iff s a).1 hn
  have hs' : statedColumnsOf c r = some s := hs
  have ha' : c.outputColumns r.impl.version.compiledArtifact r.spec.target = some a := ha
  unfold statedColumnsOf at hs'
  cases hf : r.spec.propositions.find? (fun p => !outputColumnsOk c r p) with
  | none =>
    rw [List.find?_eq_none] at hf
    have : columnsOk c r = true := by
      simp only [columnsOk, List.all_eq_true]
      intro p hp; simpa using hf p hp
    rw [h] at this; cases this
  | some p =>
    rw [hf] at hs'
    have hp := List.find?_some hf
    simp only [Option.some_or, Option.bind_some, Option.map_eq_some_iff] at hs'
    obtain ⟨rd, hrd, rfl⟩ := hs'
    simp [outputColumnsOk, hrd, ha', he] at hp

/-- 題名: 入力が使え、対応範囲内で、型が合うのに、SQL の出力の列が仕様の述べる列と違えば、「成立しない」（終了コード 1）で終わり、理由は出力の列が違うことである

**A difference of the output columns is its own reason.** Where the input is usable, the closure
is in the supported range and the types agree, and the output of the SQL does not have the columns
some statement states, the report ends with "not established", and the first condition that fails
is the one about the output columns — not a missing proof, whatever evidence exists.

変数:
* `c` — 信頼する検査器一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 列 `order_id` を `id` と名付けて出力する SQL についての依頼 -/
theorem output_columns_reason (c : Checkers) (r : Request)
    (hnc : ∀ p ∈ r.spec.propositions, ¬ HasAnomaly c r p) (h1 : r.spec.WellFormed)
    (h2 : r.spec.target = r.target) (h3 : c.spec r.spec.specDigest r.target = some r.spec)
    (h4 : BindingsValid r) (h5 : EvidenceMatched r)
    (h6 : VersionValid c r.spec.target r.impl.version r.closureOrder)
    (h7 : closureStatus c r.impl.version = .supported) (h8 : TypesValid c r)
    (h : columnsOk c r = false) :
    (mkReport c r).exitClass = .notEstablished ∧
      (mkReport c r).exitReason = some .outputColumns := by
  have h0 := (evidenceConsistentOk_iff c r).2 hnc
  have hin := (inputConditions_iff c r).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hin
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hin
  constructor
  · show exitClassOf VerifyCondition.exitClass (verifyConditions c r) = _
    simp only [verifyConditions, h0, a1, a2, a3, a4, a5, a6, a7, a8, a9, h]
    rfl
  · show firstFailed (verifyConditions c r) = _
    simp only [verifyConditions, h0, a1, a2, a3, a4, a5, a6, a7, a8, a9, h]
    rfl

/-- 題名: 技術的な異常が無く、どの命題にも対応しない証拠を含む依頼は、「入力が使えない」（終了コード 3）で終わる

**仕様のどの命題にも対応しない証拠を含む依頼は、技術的な異常が無ければ、「入力が使えない」
（終了コード 3）で終わる。** 未証明の命題がほかにあっても、対応範囲外の処理があっても、それらと
しては報告されない。技術的な異常（証拠の矛盾、前提の充足可能性についての矛盾）があれば
「処理エラー」である（`exit_failure_iff`）。

変数:
* `c` — 信頼する検査器一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 仕様に無い命題への証拠が 1 件まざっている依頼
* `p` — 仕様の命題の任意の一つ。例: 要件 REQ-SALES-01 の事後条件 -/
theorem unmatched_unusable (c : Checkers) (r : Request)
    (hnc : ∀ p ∈ r.spec.propositions, ¬ HasAnomaly c r p) (h : ¬ EvidenceMatched r) :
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

/-- 題名: 技術的な異常が無く、実装の版が確かめられ閉包が対応範囲内なら、正当な入力でないテーブルを宣言した前提を持つ依頼は入力が使えない（終了コード 3）で終わる

**正当な入力でないテーブルを宣言した前提を持つ仕様の検証は、「入力が使えない」（終了
コード 3）で終わる。** 技術的な異常が無く、実装の版が検査済みで実行設定が対応範囲内にあり、依存
閉包の全体が翻訳できるとき: 明示された前提のどれかが、検証対象の正当な入力（閉包が読むソース、
閉包の増分更新のノードの更新前の状態）でないテーブルを宣言していれば、終了の大分類は「入力が
使えない」である。未証明の命題がほかにあっても、未証明としては報告されない。どの前提のどの
テーブルかは、診断（`assumptionScopeViolations`）が示す。

変数:
* `c` — 信頼する検査器一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 閉包の読まない `raw.customers` を宣言した前提を持つ仕様の依頼
* `p` — 仕様の命題の任意の一つ。例: 要件 REQ-SALES-01 の事後条件 -/
theorem assumption_scope_unusable (c : Checkers) (r : Request)
    (hnc : ∀ p ∈ r.spec.propositions, ¬ HasAnomaly c r p)
    (hv : VersionValid c r.spec.target r.impl.version r.closureOrder)
    (hs : closureStatus c r.impl.version = .supported) (h : ¬ AssumptionsScoped c r) :
    (mkReport c r).exitClass = .unusableInput := by
  have h0 : evidenceConsistentOk c r = true := (evidenceConsistentOk_iff c r).2 hnc
  have hvo := (versionOk_iff c _ _ _).2 hv
  rw [versionOk_split, Bool.and_eq_true] at hvo
  have hs' : (closureStatus c r.impl.version == .supported) = true := by simp [hs]
  have ht : typesOk c r = false := by
    cases hb : typesOk c r with
    | false => rfl
    | true => exact absurd ((typesOk_iff c r).1 hb).2.2 h
  show exitClassOf VerifyCondition.exitClass (verifyConditions c r) = _
  simp only [verifyConditions, h0, hvo.1, hvo.2, hs', ht]
  cases decide r.spec.WellFormed <;> cases (r.spec.target == r.target) <;>
    cases (c.spec r.spec.specDigest r.target == some r.spec) <;> cases bindingsOk r <;>
    cases evidenceMatchedOk r <;> rfl

/-- 題名: 前提の集合の充足可能性の証人と、その部分集合の矛盾の証明との食い違いは、すべて診断に並び、診断にあるのは食い違いだけである

**前提の充足可能性についての食い違いは、すべて診断に並び、診断にあるのは食い違いだけである。**

(1) 報告書の診断それぞれについて: 矛盾の証明の側の集合は、証人の側の集合に含まれる（同じ集合を
含む）。証人の側の証拠の一覧も、矛盾の証明の側の証拠の一覧も空でない。証人の側にあるのは、仕様の
命題に出され、その命題の検査が形式化された意味論の中で行え、診断の証人の側の集合についての充足
可能性の証人が有効と判定された証拠の行すべてであり、それだけである。矛盾の証明の側にあるのは、
同じ条件で、診断の矛盾の証明の側の集合についての矛盾の証明が有効と判定された証拠の行すべてで
あり、それだけである。どの証拠にも、出された命題の識別が添えられる。証人の側の証拠と矛盾の証明の
側の証拠は、別々の命題に出されたものでもよい。

(2) 前提の集合 `W` の充足可能性の証人と、`W` に含まれる集合 `C`（`W` と同じ集合でも真部分集合
でもよい）の矛盾の証明の両方が依頼の証拠のどこかで有効と判定されているなら、証人の側が `W` と、
矛盾の証明の側が `C` と集合として同じ（並び順と重複を除いて同じ）である診断がある。

(3) 証拠が食い違いに加わっている仕様の命題それぞれについて、その命題に出された証拠を、証人の側か
矛盾の証明の側に持つ診断がある。

どちらの証拠が正しいかは述べない。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `d` — 報告書の診断の一覧にある診断。例: 証人の側が A1・A2、矛盾の証明の側が A1 で、証拠を一件ずつ持つ診断
* `w` — 診断にある証拠一件。例: 要件 REQ-SALES-01 の事後条件に出された、実例を添えた証明の行
* `p` — その証拠が出された仕様の命題。例: 要件 REQ-SALES-01 の事後条件
* `e` — もとの証拠。例: 実例を添えた証明
* `W` — 証人が有効と判定された前提の集合。例: A1・A2
* `C` — `W` に含まれる、矛盾の証明が有効と判定された前提の集合。例: A1 -/
theorem assumptionConflict_reported (c : Checkers) (r : Request) :
    (∀ d ∈ (mkReport c r).assumptionConflicts,
      subAssumptions d.contradicted d.assumptions = true ∧
      d.witnesses ≠ [] ∧ d.contradictions ≠ [] ∧
      (∀ w, w ∈ d.witnesses ↔ ∃ p ∈ r.spec.propositions, ∃ e ∈ r.evidence, e.key = p.key ∧
        CarriesSat c r p e d.assumptions .witnessed ∧ propositionPrecheck c r p = none ∧
        w = ⟨p.key, attemptRow c r p e⟩) ∧
      (∀ w, w ∈ d.contradictions ↔ ∃ p ∈ r.spec.propositions, ∃ e ∈ r.evidence,
        e.key = p.key ∧ CarriesSat c r p e d.contradicted .contradictory ∧
        propositionPrecheck c r p = none ∧ w = ⟨p.key, attemptRow c r p e⟩)) ∧
    (∀ W C, subAssumptions C W = true → HasSatClaim c r W .witnessed →
      HasSatClaim c r C .contradictory →
      ∃ d ∈ (mkReport c r).assumptionConflicts,
        sameAssumptions d.assumptions W = true ∧ sameAssumptions d.contradicted C = true) ∧
    ∀ p ∈ r.spec.propositions, HasSatConflict c r p →
      ∃ d ∈ (mkReport c r).assumptionConflicts,
        (∃ w ∈ d.witnesses, w.key = p.key) ∨ ∃ w ∈ d.contradictions, w.key = p.key := by
  obtain ⟨h1, h2⟩ := assumptionConflictsOf_spec c r
  refine ⟨h1, h2, ?_⟩
  rintro p hp ⟨⟨e, he, hk, S, _, h⟩, hpre⟩
  rcases h with ⟨hc, hcl⟩ | ⟨hc, hcl⟩
  · obtain ⟨C, hsub, hcn⟩ := (hasSubContradiction_iff c r S).1 hcl
    obtain ⟨d, hd, hsame, _⟩ := h2 S C hsub ⟨p, hp, ⟨e, he, hk, hc⟩, hpre⟩ hcn
    exact ⟨d, hd, Or.inl ⟨⟨p.key, attemptRow c r p e⟩, ((h1 d hd).2.2.2.1 _).2
      ⟨p, hp, e, he, hk, hc.congr (sameAssumptions_symm hsame), hpre, rfl⟩, rfl⟩⟩
  · obtain ⟨W, hsub, hw⟩ := (hasSuperWitness_iff c r S).1 hcl
    obtain ⟨d, hd, _, hsame⟩ := h2 W S hsub hw ⟨p, hp, ⟨e, he, hk, hc⟩, hpre⟩
    exact ⟨d, hd, Or.inr ⟨⟨p.key, attemptRow c r p e⟩, ((h1 d hd).2.2.2.2 _).2
      ⟨p, hp, e, he, hk, hc.congr (sameAssumptions_symm hsame), hpre, rfl⟩, rfl⟩⟩

/-- 題名: 前提の充足可能性の診断の一覧が空であるのは、どの命題の証拠も食い違いに加わっていないとき、かつそのときに限る

**前提の充足可能性についての診断の一覧が空であるのは、仕様のどの命題の証拠も食い違いに加わって
いないとき、かつそのときに限る。**

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題の任意の一つ。例: 要件 REQ-SALES-01 の事後条件 -/
theorem assumptionConflicts_nil_iff (c : Checkers) (r : Request) :
    (mkReport c r).assumptionConflicts = [] ↔
      ∀ p ∈ r.spec.propositions, ¬ HasSatConflict c r p := by
  constructor
  · intro h p hp hc
    obtain ⟨d, hd, _⟩ := (assumptionConflict_reported c r).2.2 p hp hc
    rw [h] at hd
    cases hd
  · intro h
    cases hcs : (mkReport c r).assumptionConflicts with
    | nil => rfl
    | cons d ds =>
      obtain ⟨hsub, hw, hcn, hwi, hci⟩ :=
        (assumptionConflict_reported c r).1 d (by rw [hcs]; exact List.mem_cons_self)
      cases hws : d.witnesses with
      | nil => exact absurd hws hw
      | cons w ws =>
        cases hcns : d.contradictions with
        | nil => exact absurd hcns hcn
        | cons w' ws' =>
          obtain ⟨p, hp, e, he, hk, hc, hpre, _⟩ :=
            (hwi w).1 (by rw [hws]; exact List.mem_cons_self)
          obtain ⟨q, hq, e', he', hk', hc', hpre', _⟩ :=
            (hci w').1 (by rw [hcns]; exact List.mem_cons_self)
          exact absurd (hasSatConflict_intro c r p hpre e he hk _
            (Or.inl ⟨hc, _, hsub, q, hq, ⟨e', he', hk', hc'⟩, hpre'⟩)) (h p hp)

/-- 題名: 終了の大分類が「処理エラー」でないのは、2 つの診断の一覧が空で、どの命題にも技術的な異常が無いとき、かつそのときに限る

**終了の大分類が「処理エラー」でない報告書には、技術的な異常が無く、その逆も成り立つ。** 成功・
成立しない・入力が使えない・対応範囲外のどれで終わった報告書にも、検査を通った証明と確認済みの
反例の両方が出された命題は無く、証拠が、前提の集合の充足可能性の証人と、その集合に含まれる集合の
矛盾の証明の食い違いに加わっている命題も無く、二つの診断の一覧はどちらも空である。異常が、ほかの分類の陰に隠れることは
無い。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 仕様の命題の任意の一つ。例: 要件 REQ-SALES-01 の事後条件 -/
theorem decided_consistent (c : Checkers) (r : Request) :
    (mkReport c r).exitClass ≠ .failure ↔
      (mkReport c r).conflicts = [] ∧ (mkReport c r).assumptionConflicts = [] ∧
        ∀ p ∈ r.spec.propositions, ¬ HasAnomaly c r p := by
  rw [conflicts_nil_iff, assumptionConflicts_nil_iff, Ne, exit_failure_iff]
  constructor
  · intro h
    exact ⟨fun p hp hc => h ⟨p, hp, Or.inl hc⟩, fun p hp hc => h ⟨p, hp, Or.inr hc⟩,
      fun p hp hc => h ⟨p, hp, hc⟩⟩
  · rintro ⟨_, _, h⟩ ⟨p, hp, hc⟩
    exact h p hp hc

/-! ### The owner's rules on conflicting evidence, empty specifications and unused evidence -/

/-- 題名: （検査が意味論の中で行える命題で）同じ命題に検査を通った証明と確認済みの反例が両方あれば、検証は処理エラーで終わり、その命題は理由「証拠の食い違い」で未証明になる

**検査と監査を通り明示された前提だけを使う証明と、確認済みの反例が、同じ命題に両方出された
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
  have han : HasAnomaly c r p := Or.inl hcf
  refine ⟨(exit_failure_iff c r).2 ⟨p, hp, han⟩, ?_, ?_, d, hd, hdk, hds⟩
  · simp [rowResult, rowOutcome, hpre, han]
  · simp [rowReasons, rowOutcome, hpre, han]

/-- 題名: （検査が意味論の中で行える命題で）前提の集合の充足可能性の証人と、その部分集合の矛盾の証明が両方有効なら、検証は処理エラーで終わり、関わる命題は理由「証拠の食い違い」で未証明になる

**ある前提の集合の充足可能性の証人と、その集合に含まれる集合の矛盾の証明の両方が有効と判定
された検証は、「処理エラー」（終了コード 5）で終わる。** 含まれる集合は、同じ集合でも真部分集合
でもよい（並び順と重複を除いて、矛盾の証明の側の前提の識別がどれも証人の側の集合にある）。証人と
矛盾の証明が、証拠のどちらの成果物（明示された前提についてのもの、証明が使った前提についての
もの）として出されたか、同じ命題の証拠に添えられたか別々の命題の証拠に添えられたかには依らない
（`CarriesSat`）。証人も矛盾の証明も、今回生成した証明目標について検査と監査を通り明示された前提
だけを使う証明に添えられたものであること（仮定の `CarriesSat` が含む。`carriesSat_within`、
`carriesSat_current_goal`）が前提である。証人を持つ証拠の命題も、矛盾の証明を持つ証拠の命題も、
「証明済み」にも「反例あり」にもならず、結果は「未証明」、理由は「証拠の食い違い」だけである。
食い違った二つの証拠は、証人の側の集合と矛盾の証明の側の集合、それぞれが出された命題の識別と
ともに、同じ診断に並ぶ。それぞれの命題の検査が形式化された意味論の中で行えることが前提である
（対応範囲外の設定のもとでは、対応範囲外として終わる）。検査器が健全ならこの状況は起こらない
（`satConflict_unsound`）。逆向き（ある集合の矛盾の証明と、その真部分集合の証人）は、この定理の
範囲に無く、異常ではない。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `W` — 証人が有効と判定された前提の集合。例: A1・A2
* `C` — `W` に含まれる、矛盾の証明が有効と判定された前提の集合。例: A1
* `p₁` — 証人を持つ証拠が出された仕様の命題。例: 要件 REQ-SALES-01 の事後条件
* `e₁` — `W` の充足可能性の証人が有効と判定された証拠。例: 前提を満たす実例を添えた証明
* `p₂` — 矛盾の証明を持つ証拠が出された仕様の命題（`p₁` と同じでもよい）。例: 要件 REQ-SALES-02 の事後条件
* `e₂` — `C` の矛盾の証明が有効と判定された証拠。例: 矛盾の証明を添えた証明
* `d` — 報告書の診断の一覧にある、その二つの集合についての診断。例: 証人の証拠一件と矛盾の証明の証拠一件を持つ診断 -/
theorem witness_contradiction_failure (c : Checkers) (r : Request) (W C : AssumptionSet)
    (hsub : subAssumptions C W = true)
    (p₁ : PropSpec) (hp₁ : p₁ ∈ r.spec.propositions)
    (hpre₁ : propositionPrecheck c r p₁ = none)
    (e₁ : ProofEvidence) (h₁ : e₁ ∈ r.evidence) (hk₁ : e₁.key = p₁.key)
    (hs₁ : CarriesSat c r p₁ e₁ W .witnessed)
    (p₂ : PropSpec) (hp₂ : p₂ ∈ r.spec.propositions)
    (hpre₂ : propositionPrecheck c r p₂ = none)
    (e₂ : ProofEvidence) (h₂ : e₂ ∈ r.evidence) (hk₂ : e₂.key = p₂.key)
    (hs₂ : CarriesSat c r p₂ e₂ C .contradictory) :
    (mkReport c r).exitClass = .failure ∧
      rowResult c r p₁ = .notProved ∧ rowReasons c r p₁ = [.conflictingEvidence] ∧
      rowResult c r p₂ = .notProved ∧ rowReasons c r p₂ = [.conflictingEvidence] ∧
      ∃ d ∈ (mkReport c r).assumptionConflicts, sameAssumptions d.assumptions W = true ∧
        sameAssumptions d.contradicted C = true ∧
        ⟨p₁.key, attemptRow c r p₁ e₁⟩ ∈ d.witnesses ∧
        ⟨p₂.key, attemptRow c r p₂ e₂⟩ ∈ d.contradictions := by
  have hw : HasSatClaim c r W .witnessed := ⟨p₁, hp₁, ⟨e₁, h₁, hk₁, hs₁⟩, hpre₁⟩
  have hcn : HasSatClaim c r C .contradictory := ⟨p₂, hp₂, ⟨e₂, h₂, hk₂, hs₂⟩, hpre₂⟩
  have han₁ : HasAnomaly c r p₁ :=
    Or.inr (hasSatConflict_intro c r p₁ hpre₁ e₁ h₁ hk₁ W (Or.inl ⟨hs₁, C, hsub, hcn⟩))
  have han₂ : HasAnomaly c r p₂ :=
    Or.inr (hasSatConflict_intro c r p₂ hpre₂ e₂ h₂ hk₂ C (Or.inr ⟨hs₂, W, hsub, hw⟩))
  obtain ⟨d, hd, hsW, hsC⟩ := (assumptionConflict_reported c r).2.1 W C hsub hw hcn
  obtain ⟨_, _, _, hwi, hci⟩ := (assumptionConflict_reported c r).1 d hd
  refine ⟨(exit_failure_iff c r).2 ⟨p₁, hp₁, han₁⟩, ?_, ?_, ?_, ?_, d, hd, hsW, hsC,
    (hwi _).2 ⟨p₁, hp₁, e₁, h₁, hk₁, hs₁.congr (sameAssumptions_symm hsW), hpre₁, rfl⟩,
    (hci _).2 ⟨p₂, hp₂, e₂, h₂, hk₂, hs₂.congr (sameAssumptions_symm hsC), hpre₂, rfl⟩⟩
  · simp [rowResult, rowOutcome, hpre₁, han₁]
  · simp [rowReasons, rowOutcome, hpre₁, han₁]
  · simp [rowResult, rowOutcome, hpre₂, han₂]
  · simp [rowReasons, rowOutcome, hpre₂, han₂]

/-- 題名: 結果が「証明済み」の命題に明示された前提の集合とその部分集合について、数えられる矛盾の証明は依頼のどこにも無い

**結果が「証明済み」と報告される命題に明示された前提の集合についても、その部分集合についても、
矛盾の証明が有効と判定された証拠は、依頼のどこにも無い。** 同じ命題の証拠にも、ほかの命題の証拠
にも無い。あれば、その命題は「証明済み」ではなく「未証明」（理由: 証拠の食い違い）と報告され、
検証は処理エラーで終わる（`witness_contradiction_failure`）。

述べているのは次の範囲だけである。(1) 明示された前提の集合に含まれる集合（同じ集合を含む）に
ついてだけ: 明示された前提に、ほかの前提を足した集合の矛盾の証明がほかの命題の証拠で有効と判定
されていても、この命題は「証明済み」と報告されうる（足した集合の矛盾は、もとの集合の矛盾では
ない）。(2) 数えられる矛盾の証明についてだけ（`HasSatClaim`）: 検査と監査を通り明示された前提
だけを使う証明に添えられたもの。仕様に無い前提を使う証明に添えられた矛盾の証明は、ここには
数えない（その証拠が同じ命題のもので、明示された集合の矛盾の証明なら、その判定「前提の矛盾」に
よって、命題は「証明済み」にならない。ほかの命題のものなら、この命題は「証明済み」と報告されうる。
その証拠は、出された命題の行に、検査器が確かめた事実とともに並ぶ）。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 結果が「証明済み」と報告された命題。例: 要件 REQ-SALES-01 の事後条件（明示された前提は A1・A2）
* `C` — その命題に明示された前提の集合に含まれる、任意の前提の集合。例: A1 -/
theorem proved_row_no_contradiction (c : Checkers) (r : Request) (p : PropSpec)
    (h : rowResult c r p = .proved) (C : AssumptionSet)
    (hsub : subAssumptions C (r.spec.statedFor p) = true) :
    ¬ HasSatClaim c r C .contradictory := by
  obtain ⟨hpre, _, hpr, _, _, hns⟩ := (rowResult_proved_precheck c r p).1 h
  exact fun hcl => hns (hasSatConflict_of_proved c r p hpre hpr ⟨C, hsub, hcl⟩)

/-- 題名: 反例も前提の充足可能性の食い違いも無ければ、前提の矛盾を示す証拠があっても処理エラーにはならず、その命題は未証明で検証は成立しない

**明示された前提の矛盾だけでは、処理エラー（終了コード 5）にならない。** どの命題にも確認
済みの反例が出されておらず、前提の充足可能性についての検査器の答えの食い違いが（`SatConflict` でない: ある集合の有効な証人と、その集合に含まれる集合の有効な矛盾の
証明が、依頼の証拠のどこにも並んでいない）検証は、前提の矛盾を示す証拠が出されていても、「処理
エラー」では終わらない。その命題は「証明済み」にならず（結果は「未証明」）、検証は成立しない。
入力が使え、処理が対応範囲内にあれば、終了の大分類は「成立しない」（終了コード 1）である。ある
集合の有効な証人と、その集合に含まれる集合（同じ集合を含む）の有効な矛盾の証明がともに、検査と
監査を通り明示された前提だけを使う証明に添えられている場合は、処理エラーである
（`witness_contradiction_failure`）。`SatConflict` が数えるのは、そのような証明に添えられたもの
だけである: 矛盾の証明が、仕様に無い前提を使う証明に添えられたものであれば、有効な証人が出されて
いても、処理エラーにはならず、この定理の範囲に入る。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `p` — 前提の矛盾を示す証拠が出された、仕様の命題。例: 要件 REQ-SALES-01 の事後条件
* `q` — 仕様の命題の任意の一つ。例: 要件 REQ-SALES-02 の事後条件 -/
theorem assumption_contradiction_not_conflict (c : Checkers) (r : Request) (p : PropSpec)
    (hp : p ∈ r.spec.propositions) (hi : HasVerdict c r p .invalidAssumptions)
    (hno : ∀ q ∈ r.spec.propositions, ¬ HasVerdict c r q .refuted)
    (hnw : ¬ SatConflict c r) :
    (mkReport c r).exitClass ≠ .failure ∧ (mkReport c r).exitClass ≠ .success ∧
      rowResult c r p = .notProved ∧
      (r.spec.WellFormed → r.spec.target = r.target →
        c.spec r.spec.specDigest r.target = some r.spec → BindingsValid r → EvidenceMatched r →
        VersionValid c r.spec.target r.impl.version r.closureOrder →
        closureStatus c r.impl.version = .supported → TypesValid c r →
        (mkReport c r).exitClass = .notEstablished) := by
  have hnc : ∀ q ∈ r.spec.propositions, ¬ HasAnomaly c r q := by
    rintro q hq (hc | hc)
    · exact hno q hq hc.2.2
    · exact hnw ((satConflict_iff c r).2 ⟨q, hq, hc⟩)
  have hnp : rowResult c r p ≠ .proved :=
    fun h => ((rowResult_proved_precheck c r p).1 h).2.2.2.2.1 hi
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

/-- 題名: 満たされない条件に「命題が 1 つ以上ある」が挙がるのは、仕様に命題が 1 つも無いとき、かつそのときに限る

**成り立たない条件に「命題が 1 つ以上ある」が挙がるのは、仕様に形式命題が一つも無いとき、
かつそのときに限る。** 検証する形式命題が無いことは、この条件の名前で報告書に明示される。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 形式命題を一つも持たない仕様を指定した依頼 -/
theorem failed_nonempty_iff (c : Checkers) (r : Request) :
    .nonempty ∈ (mkReport c r).failed ↔ r.spec.propositions = [] := by
  simp [Report.failed, mkReport, verifyConditions, List.isEmpty_iff]

/-- 題名: 満たされない条件に「証拠と命題の対応」が挙がるのは、どの命題にも対応しない証拠があるとき、かつそのときに限る

**成り立たない条件に「証拠と命題の対応」が挙がるのは、どの命題にも対応しない証拠の一覧が空で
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

/-- 題名: 命題も証拠も無い検証は成功せず、「命題が 1 つ以上ある」が満たされない条件に挙がり、入力が使え、対応範囲内で、型の検査に通れば「成立しない」で終わる

**形式命題が一つも無く、証拠も添えられていない検証は、成功では終わらず、成り立たない条件に
「命題が 1 つ以上ある」が挙がり、「証拠と命題の対応」は挙がらない。** 入力が使え、処理が対応範囲内に
あり、型の検査に通れば、終了の大分類は「成立しない」（終了コード 1）で、その理由（最初に成り立たない条件）は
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
    simp [verifyConditions, firstFailed, hcons, a1, a2, a3, a4, a5, a6, a7, a8, a9, he, columnsOk]

/-- 題名: 命題が無いのに証拠がある検証は「入力が使えない」で終わり、どの証拠も「どの命題にも対応しない証拠」に並ぶ

**形式命題が一つも無いのに証拠が添えられている検証は、「入力が使えない」（終了コード 3）で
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

/-- 題名: 報告書の「使われなかった証拠」は、申告した証明目標が今回の目標と違う証拠の一覧である

**報告書の「使われなかった証拠」は、申告する証明目標が今回生成した証明目標と違う証拠の一覧で
ある。**

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼 -/
theorem mkReport_unused (c : Checkers) (r : Request) :
    (mkReport c r).unused = unusedEvidence r := rfl

/-- 題名: 依頼の証拠は一件残らず報告に現れる: どの命題にも対応しない証拠の一覧か命題の行に並び、目標が違う証拠は判定がエラーで未使用の一覧にも並ぶ

**依頼に添えられた証拠は、一件残らず、次の三つのどれかとして報告書に現れる。** (1) 仕様のどの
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

/-- **前提の集合について何の検査結果も持たない証拠を依頼に足しても、前提の充足可能性についての
食い違いは変わらない。** 足す証拠が、対応するどの命題についても、どの前提の集合についても「確認
済み」も「矛盾」も持たないなら、どの命題についても、証拠が食い違いに加わっているかどうかは同じで
ある。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `e` — 依頼に足す証拠。例: 仕様に無い前提 A9 を使い、矛盾の証明を添えた証明
* `q` — その証拠が対応する仕様の命題。例: 要件 REQ-SALES-01 の事後条件
* `S` — 前提の集合。例: A1・A9
* `x` — 充足可能性の検査結果（「確認済み」か「矛盾」）。例: 「矛盾」
* `p` — 仕様の命題の任意の一つ。例: 要件 REQ-SALES-02 の事後条件 -/
theorem hasSatConflict_cons_noClaim (c : Checkers) (r : Request) (e : ProofEvidence)
    (hcar : ∀ q ∈ r.spec.propositions, e.key = q.key → ∀ S x, x ≠ SatResult.unchecked →
      ¬ CarriesSat c r q e S x) (p : PropSpec)
    (hp : p ∈ r.spec.propositions) :
    HasSatConflict c { r with evidence := e :: r.evidence } p ↔ HasSatConflict c r p := by
  have hclaim : ∀ S x, x ≠ SatResult.unchecked →
      (HasSatClaim c { r with evidence := e :: r.evidence } S x ↔ HasSatClaim c r S x) := by
    intro S x hx
    constructor
    · rintro ⟨q, hq, ⟨e', he', hk, hc⟩, hpre⟩
      rcases List.mem_cons.1 he' with rfl | he'
      · exact absurd hc (hcar q hq hk S x hx)
      · exact ⟨q, hq, ⟨e', he', hk, hc⟩, hpre⟩
    · rintro ⟨q, hq, ⟨e', he', hk, hc⟩, hpre⟩
      exact ⟨q, hq, ⟨e', List.mem_cons_of_mem _ he', hk, hc⟩, hpre⟩
  have hsub : ∀ S, HasSubContradiction c { r with evidence := e :: r.evidence } S ↔
      HasSubContradiction c r S := fun S =>
    (hasSubContradiction_iff c _ S).trans ((exists_congr fun C =>
      and_congr_right fun _ => hclaim C _ (by decide)).trans (hasSubContradiction_iff c r S).symm)
  have hsup : ∀ S, HasSuperWitness c { r with evidence := e :: r.evidence } S ↔
      HasSuperWitness c r S := fun S =>
    (hasSuperWitness_iff c _ S).trans ((exists_congr fun W =>
      and_congr_right fun _ => hclaim W _ (by decide)).trans (hasSuperWitness_iff c r S).symm)
  constructor
  · rintro ⟨⟨e', he', hk, S, hS, h⟩, hpre⟩
    have h' : (CarriesSat c r p e' S .witnessed ∧ HasSubContradiction c r S) ∨
        (CarriesSat c r p e' S .contradictory ∧ HasSuperWitness c r S) :=
      h.imp (fun h => ⟨h.1, (hsub S).1 h.2⟩) (fun h => ⟨h.1, (hsup S).1 h.2⟩)
    rcases List.mem_cons.1 he' with rfl | he'
    · rcases h' with ⟨hc, _⟩ | ⟨hc, _⟩
      · exact absurd hc (hcar p hp hk S _ (by decide))
      · exact absurd hc (hcar p hp hk S _ (by decide))
    · exact ⟨⟨e', he', hk, S, hS, h'⟩, hpre⟩
  · rintro ⟨⟨e', he', hk, S, hS, h⟩, hpre⟩
    exact ⟨⟨e', List.mem_cons_of_mem _ he', hk, S, hS,
      h.imp (fun h => ⟨h.1, (hsub S).2 h.2⟩) (fun h => ⟨h.1, (hsup S).2 h.2⟩)⟩, hpre⟩

/-- 題名: 判定が「エラー」になる証拠を依頼に足しても、どの命題についても前提の充足可能性の食い違いは変わらない

**判定が「エラー」になる証拠を依頼に足しても、前提の充足可能性についての食い違いは変わらない。**
足す証拠が、対応するどの命題についても判定「エラー」（申告する証明目標が今回生成した証明目標と違う
など）なら、その証拠に添えられた充足可能性の証人も矛盾の証明も読まれないので、どの命題についても、
証拠が食い違いに加わっているかどうかは同じである。使われない証拠に添えられた証人や矛盾の証明は、
食い違いを作ることも、隠すことも無い。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `e` — 依頼に足す証拠。例: 実装の版 v11 の証明目標を申告し、矛盾の証明を添えた証明
* `q` — その証拠が対応する仕様の命題。例: 要件 REQ-SALES-01 の事後条件
* `p` — 仕様の命題の任意の一つ。例: 要件 REQ-SALES-02 の事後条件 -/
theorem hasSatConflict_cons_inert (c : Checkers) (r : Request) (e : ProofEvidence)
    (hin : ∀ q ∈ r.spec.propositions, e.key = q.key →
      evidenceVerdict c r.spec r.impl.version q e = .error) (p : PropSpec)
    (hp : p ∈ r.spec.propositions) :
    HasSatConflict c { r with evidence := e :: r.evidence } p ↔ HasSatConflict c r p := by
  refine hasSatConflict_cons_noClaim c r e (fun q hq hk S x hx hc => ?_) p hp
  have hne : statedSatOf c r.spec r.impl.version q e ≠ .unchecked ∨
      usedSatOf c r.spec r.impl.version q e ≠ .unchecked := by
    rcases hc with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl (fun h' => hx (h ▸ h'))
    · exact Or.inr (fun h' => hx (h ▸ h'))
  exact (Observation.sat_checked _ hne).2.1 (hin q hq hk)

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

/-- 題名: 今回の来歴を持ち、対応する命題の目標と申告が違う証拠を依頼に足しても、検証が成立するかどうかは変わらない

**使われなかった証拠は、検証の成否を変えない。** 仕様の命題に対応し、来歴が今回の実行の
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
    columnsOk c r && obligationsOk c { r with evidence := e :: r.evidence }) = _
  rw [h1, h2, h3]
  rfl

/-! ### Evidence whose proof uses an assumption the specification does not state

Such a proof is rejected as a proof of the requirement ("not proved, unstated assumption").
What is attached to it takes part in no anomaly, and — unless a valid proof of
contradiction of the *stated* assumptions is attached, which makes its verdict "invalid
assumptions" as before — adding it changes neither the exit class nor the result of any
proposition. -/

/-- 変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `e` — 依頼に足す証拠。例: 要件 REQ-SALES-01 の事後条件に対する証明
* `p` — 仕様の命題。例: 要件 REQ-SALES-01 の事後条件
* `v` — 判定。例: 「証明済み」 -/
theorem hasVerdict_cons (c : Checkers) (r : Request) (e : ProofEvidence) (p : PropSpec)
    (v : Verdict) :
    HasVerdict c { r with evidence := e :: r.evidence } p v ↔
      (e.key = p.key ∧ evidenceVerdict c r.spec r.impl.version p e = v) ∨ HasVerdict c r p v := by
  constructor
  · rintro ⟨e', he', hk, hv⟩
    rcases List.mem_cons.1 he' with rfl | he'
    · exact Or.inl ⟨hk, hv⟩
    · exact Or.inr ⟨e', he', hk, hv⟩
  · rintro (⟨hk, hv⟩ | ⟨e', he', hk, hv⟩)
    · exact ⟨e, List.mem_cons_self, hk, hv⟩
    · exact ⟨e', List.mem_cons_of_mem _ he', hk, hv⟩

/-- 変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `e` — 依頼に足す証拠。例: 要件 REQ-SALES-01 の事後条件に対する証明
* `p` — 仕様の命題。例: 要件 REQ-SALES-01 の事後条件 -/
theorem hasCheckedProof_cons (c : Checkers) (r : Request) (e : ProofEvidence) (p : PropSpec) :
    HasCheckedProof c { r with evidence := e :: r.evidence } p ↔
      (e.key = p.key ∧ checkedProof c r.spec r.impl.version p e = true) ∨
        HasCheckedProof c r p := by
  constructor
  · rintro ⟨e', he', hk, hv⟩
    rcases List.mem_cons.1 he' with rfl | he'
    · exact Or.inl ⟨hk, hv⟩
    · exact Or.inr ⟨e', he', hk, hv⟩
  · rintro (⟨hk, hv⟩ | ⟨e', he', hk, hv⟩)
    · exact ⟨e, List.mem_cons_self, hk, hv⟩
    · exact ⟨e', List.mem_cons_of_mem _ he', hk, hv⟩

/-- **仕様に無い前提を使う証明は、検査と監査を通り明示された前提だけを使う証明ではなく、その判定は
「証明済み」にも「反証」にもならない。**

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `s` — 検証する現在の仕様の識別情報。例: sales_daily の現在の仕様
* `v` — 検証する実装の版。例: 実装の版 v12
* `p` — 要件の命題。例: 要件 REQ-SALES-01 の事後条件
* `e` — その命題についての証拠。例: 仕様に無い前提 A9 を使う証明 -/
theorem unstated_not_decisive (c : Checkers) (s : SpecIdentity) (v : VersionIdentity)
    (p : PropSpec) (e : ProofEvidence)
    (hu : withinStated (s.statedFor p) e.artifact.used = false) :
    checkedProof c s v p e = false ∧ evidenceVerdict c s v p e ≠ .proved ∧
      evidenceVerdict c s v p e ≠ .refuted := by
  have hcp : checkedProof c s v p e = false := by
    cases hb : checkedProof c s v p e with
    | false => rfl
    | true =>
      obtain ⟨prf, used, ha, _, _, _, hw⟩ := (checkedProof_iff c s v p e).1 hb
      rw [ha] at hu
      exact absurd (hu.symm.trans hw) Bool.false_ne_true
  refine ⟨hcp, fun h => ?_, fun h => ?_⟩
  · rw [proved_checkedProof c h] at hcp
    cases hcp
  · obtain ⟨w, ha, _⟩ := observeWith_refuted h
    rw [ha] at hu
    cases hu

/-- 題名: 仕様に無い前提を使う証明を依頼に足しても、どの命題の技術的な異常の有無も変わらない

**仕様に無い前提を使う証明を依頼に足しても、どの命題についても、検証の仕組みの技術的な異常の
有無は変わらない。** 足す証拠が、対応するどの命題についても、その命題に明示されていない前提を使う
証明であるなら、その証拠は、検査を通った証明と確認済みの反例の食い違いにも、前提の充足可能性に
ついての検査器の答えの食い違いにも加わらない。その証拠に添えられた充足可能性の証人や矛盾の証明が
検査器に有効と判定されていても同じであり、添えられたものが、証明の使った集合についてのものでも、
命題に明示された集合についてのものでも同じである。仕様に無い前提についての証拠が、ほかの正しい
証明を「証拠の食い違い」にすることは無く、異常を作ることも隠すことも無い。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `e` — 依頼に足す証拠。例: 仕様に無い前提 A9 を使い、A1・A9 の矛盾の証明を添えた証明
* `q` — その証拠が対応する仕様の命題。例: 要件 REQ-SALES-01 の事後条件
* `p` — 仕様の命題の任意の一つ。例: 要件 REQ-SALES-02 の事後条件 -/
theorem unstated_evidence_no_anomaly (c : Checkers) (r : Request) (e : ProofEvidence)
    (hu : ∀ q ∈ r.spec.propositions, e.key = q.key →
      withinStated (r.spec.statedFor q) e.artifact.used = false) (p : PropSpec)
    (hp : p ∈ r.spec.propositions) :
    HasAnomaly c { r with evidence := e :: r.evidence } p ↔ HasAnomaly c r p := by
  have hsc := hasSatConflict_cons_noClaim c r e
    (fun q hq hk S x hx => unstated_carries_nothing c r q e S x hx (hu q hq hk)) p hp
  have hcp : HasCheckedProof c { r with evidence := e :: r.evidence } p ↔
      HasCheckedProof c r p := by
    rw [hasCheckedProof_cons]
    refine ⟨fun h => h.elim (fun h => ?_) id, Or.inr⟩
    rw [(unstated_not_decisive c _ _ p e (hu p hp h.1)).1] at h
    cases h.2
  have hrf : HasVerdict c { r with evidence := e :: r.evidence } p .refuted ↔
      HasVerdict c r p .refuted := by
    rw [hasVerdict_cons]
    exact ⟨fun h => h.elim
      (fun h => absurd h.2 (unstated_not_decisive c _ _ p e (hu p hp h.1)).2.2) id, Or.inr⟩
  exact or_congr (and_congr Iff.rfl (and_congr hcp hrf)) hsc

/-- An item whose verdict is neither PROVED nor REFUTED nor INVALID_ASSUMPTIONS whenever it
is relevant changes nothing about the acceptance pattern "a proof and no conflict". -/
theorem provedNoConflict_cons_indecisive {α : Type} (x : α) (xs : List α) (rel : α → Bool)
    (v : α → Verdict)
    (h : rel x = true → v x ≠ .proved ∧ v x ≠ .refuted ∧ v x ≠ .invalidAssumptions) :
    provedNoConflict (x :: xs) rel v = provedNoConflict xs rel v := by
  unfold provedNoConflict
  rw [List.any_cons, List.all_cons]
  cases hr : rel x with
  | false => rfl
  | true =>
    obtain ⟨h1, h2, h3⟩ := h hr
    cases hv : v x <;> first | rfl | simp_all

/-- 題名: 今回の実行の、仕様のある命題に対応し、明示されていない前提を使う証明で、判定が「前提の矛盾」でない証拠を足しても、終了の大分類、検証の成否、各命題の異常の有無と結果は変わらない

**仕様に無い前提を使う証明は、検証の結果を変えない。** 仕様の命題に対応し、来歴が今回の実行の
もので、対応するどの命題についても、その命題に明示されていない前提を使う証明であり、判定が「前提が
矛盾」でない証拠を依頼に足しても、(1) 終了の大分類は同じであり、(2) 検証が成立するかどうかは同じで
あり、(3) 仕様のどの命題についても、技術的な異常の有無と、利用者に示す結果（証明済み、未証明、
反例あり）は同じである。その証拠に添えられた充足可能性の証人や、証明の使った集合の矛盾の証明が
検査器に有効と判定されていても同じである。したがって、仕様に無い前提についての証拠が、ほかの
正しい証明を「証拠の食い違い」にすることも、成立している検証を成立しなくすることも、処理エラーに
することも無い。

判定が「前提が矛盾」でない、という仮定が外しているのは、その証明に、命題に明示された前提の集合の
矛盾の証明が添えられ、検査器がそれを有効と判定した場合だけである（仕様に無い前提を使う証明の判定が
「前提が矛盾」になるのはそのときだけ。`classify_invalidAssumptions_iff`）。その場合は、従前どおり、
その命題は「証明済み」にならない（未証明、理由は前提の矛盾）。その場合も、技術的な異常には数えない
（`unstated_evidence_no_anomaly`）。足した証拠に対応する命題の、未証明の理由の一覧は変わりうる
（「明示されていない仮定の使用」などが加わる）。

変数:
* `c` — 信頼する検査器一式（証明の再検査、SQL の解決などを行う部品）。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 対象テーブル sales_daily について、現在の仕様と実装の版 v12 を指定した依頼
* `e` — 依頼に足す証拠。例: 仕様に無い前提 A9 を使い、A1・A9 の矛盾の証明を添えた証明
* `p` — 仕様の命題。例: 要件 REQ-SALES-01 の事後条件 -/
theorem unstated_evidence_no_effect (c : Checkers) (r : Request) (e : ProofEvidence)
    (hb : e.binding = genBinding r.spec r.impl)
    (hm : ∃ p ∈ r.spec.propositions, e.key = p.key)
    (hu : ∀ p ∈ r.spec.propositions, e.key = p.key →
      withinStated (r.spec.statedFor p) e.artifact.used = false)
    (hni : ∀ p ∈ r.spec.propositions, e.key = p.key →
      evidenceVerdict c r.spec r.impl.version p e ≠ .invalidAssumptions) :
    (mkReport c { r with evidence := e :: r.evidence }).exitClass = (mkReport c r).exitClass ∧
    verify c { r with evidence := e :: r.evidence } = verify c r ∧
    ∀ p ∈ r.spec.propositions,
      (HasAnomaly c { r with evidence := e :: r.evidence } p ↔ HasAnomaly c r p) ∧
      rowResult c { r with evidence := e :: r.evidence } p = rowResult c r p := by
  have han := unstated_evidence_no_anomaly c r e hu
  have hV : ∀ p ∈ r.spec.propositions, ∀ v, (v = .proved ∨ v = .refuted ∨ v = .invalidAssumptions) →
      (HasVerdict c { r with evidence := e :: r.evidence } p v ↔ HasVerdict c r p v) := by
    intro p hp v hv
    rw [hasVerdict_cons]
    refine ⟨fun h => h.elim (fun h => ?_) id, Or.inr⟩
    obtain ⟨_, h1, h2⟩ := unstated_not_decisive c r.spec r.impl.version p e (hu p hp h.1)
    rcases hv with rfl | rfl | rfl
    · exact absurd h.2 h1
    · exact absurd h.2 h2
    · exact absurd h.2 (hni p hp h.1)
  have hCP : ∀ p ∈ r.spec.propositions,
      (HasCheckedProof c { r with evidence := e :: r.evidence } p ↔ HasCheckedProof c r p) := by
    intro p hp
    rw [hasCheckedProof_cons]
    refine ⟨fun h => h.elim (fun h => ?_) id, Or.inr⟩
    rw [(unstated_not_decisive c _ _ p e (hu p hp h.1)).1] at h
    cases h.2
  have hSC : ∀ p ∈ r.spec.propositions,
      (HasSatConflict c { r with evidence := e :: r.evidence } p ↔ HasSatConflict c r p) :=
    hasSatConflict_cons_noClaim c r e
      (fun q hq hk S x hx => unstated_carries_nothing c r q e S x hx (hu q hq hk))
  have h0 : evidenceConsistentOk c { r with evidence := e :: r.evidence } =
      evidenceConsistentOk c r := by
    rw [Bool.eq_iff_iff, evidenceConsistentOk_iff, evidenceConsistentOk_iff]
    exact forall_congr' fun p => forall_congr' fun hp => not_congr (han p hp)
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
      refine provedNoConflict_cons_indecisive _ _ _ _ fun hrel => ?_
      have hk : e.key = p.key := by simpa using hrel
      obtain ⟨_, h1, h2⟩ := unstated_not_decisive c r.spec r.impl.version p e (hu p hp hk)
      exact ⟨h1, h2, hni p hp hk⟩
    rw [heq]
  have hcond : verifyConditions c { r with evidence := e :: r.evidence } =
      verifyConditions c r := by
    show [(VerifyCondition.evidenceConsistent,
          evidenceConsistentOk c { r with evidence := e :: r.evidence }),
        (.wellFormed, decide r.spec.WellFormed), (.target, r.spec.target == r.target),
        (.specification, c.spec r.spec.specDigest r.target == some r.spec),
        (.bindings, bindingsOk { r with evidence := e :: r.evidence }),
        (.evidenceMatched, evidenceMatchedOk { r with evidence := e :: r.evidence }),
        (.implementation, identityOk c r.spec.target r.impl.version r.closureOrder),
        (.environment, environmentOk c r.impl.version r.closureOrder),
        (.support, closureStatus c r.impl.version == .supported), (.types, typesOk c r),
        (.outputColumns, columnsOk c r), (.nonempty, !r.spec.propositions.isEmpty),
        (.obligations, obligationsOk c { r with evidence := e :: r.evidence })] = _
    rw [h0, h1, h2, h3]
    rfl
  refine ⟨?_, ?_, fun p hp => ⟨han p hp, ?_⟩⟩
  · show exitClassOf VerifyCondition.exitClass
      (verifyConditions c { r with evidence := e :: r.evidence }) = _
    rw [hcond]
    rfl
  · rw [verify_eq_conditions, verify_eq_conditions, hcond]
  · have hpv : rowResult c { r with evidence := e :: r.evidence } p = .proved ↔
        rowResult c r p = .proved := by
      rw [rowResult_proved_precheck, rowResult_proved_precheck]
      exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr (hV p hp _ (Or.inl rfl))
        (and_congr (not_congr (hV p hp _ (Or.inr (Or.inl rfl))))
          (and_congr (not_congr (hV p hp _ (Or.inr (Or.inr rfl)))) (not_congr (hSC p hp))))))
    have hrf : rowResult c { r with evidence := e :: r.evidence } p = .refuted ↔
        rowResult c r p = .refuted := by
      rw [rowResult_refuted_precheck, rowResult_refuted_precheck]
      exact and_congr Iff.rfl (and_congr (hV p hp _ (Or.inr (Or.inl rfl)))
        (and_congr (not_congr (hCP p hp)) (not_congr (hSC p hp))))
    cases h1 : rowResult c r p <;>
      cases h2 : rowResult c { r with evidence := e :: r.evidence } p <;> simp_all

end Flowtract
