import Flowtract.Verify.Named
import Flowtract.Verify.Saved
import Flowtract.Verify.ModelConditions
import Flowtract.Catalog

/-!
# Flowtract.Verify.Status — the state of proof of requirements, and what it is not

The catalog shows, for a requirement and for each of its conditions, the state of proof that
a saved verification result gives (`Flowtract.Verify.Saved`). This module states the rules
by which that state is put together, so that the page only draws what is computed here:

* **a proposition** is *proved*, *not proved* or *has a counterexample* (`Verdict`), as the
  saved result records it;
* **a condition** is *unformalized* when it has no proposition, and otherwise takes the
  worst state of its propositions (`conditionStatus`);
* **a requirement** is *proved* (every condition has propositions and all are proved),
  *proved, with unformalized conditions* (all propositions proved, some condition without a
  proposition), *not proved* (no counterexample, some proposition not proved), *has a
  counterexample* (some confirmed counterexample) or *unformalized* (no proposition at all)
  (`requirementStatus`, with the theorems `requirementStatus_*_iff`), and the count of its
  conditions by state goes with it (`breakdown`), so that a mixed requirement is never
  shown by its main state alone;
* **a goal or purpose** gets no state of its own: only the count of the conditions below
  it, by mark (`Mark`), the conditions of each requirement once however many means lead to it
  (`goalBreakdown`, `goalBreakdown_total`). Nothing here says that a goal or a purpose is achieved, and no
  definition has such a value.

**Which proposition a recorded result belongs to.** The states are put on the structure of
the present requirement system, so a recorded result is attached to a present proposition
only when the saved result records it with the same identifier, kind, requirement and condition,
the same statement by name and by digest, and the same assumptions by name and digest
(`Recorded.matches`, `verdictFor_matches`); a requirement gets a state only when its
propositions, grouped by the condition they belong to and in order, are the ones the saved result
records (`structureMatches`). A condition is told by the propositions it has (its group), never by
its text and never by its position among all the conditions: a proposition moved to another
condition is a difference; a reworded condition, and a condition without a proposition written
before it, are none (`PresentProp.of_withoutDisplay`). A condition without a proposition has no
record to be compared: it is counted as not formalized, as it is now. Every state given
rests on such records (`statesOf_recorded`); otherwise the requirement system gets no state
(`statesOf_incomplete`): a proposition whose identification differs, or could not be
computed, is never counted as proved or as not proved.

**The common requirement** of normal execution, which Flowtract adds to every requirement system
(`Spec.System.commonRequirement`), gets its state by the same rules as a requirement of the
author, from the record of normal execution (`Spec.System.verifiedRequirements`). It belongs to no
goal: the goal counts never hold it (`requirementsBelow_common`).

Two further axes are kept apart and never folded into these states:

* **the kind of end of the saved run** (`RunKind`): only a run that ended with exit code 0
  or 1 has states of proof; a run that ended with wrong use (2), invalid input (3), an
  unsupported feature (4), conflicting evidence, an interruption or another failure of
  processing (5), or with an exit code Flowtract does not give, gives no state of proof at
  all (`statesOf_anomaly`), and the kind of its end is shown instead (`runKind_five`: a kind
  that speaks of exit code 5 only for 5);
* **the provenance** of the saved result: whether it is about the present object
  (`Saved.Correspondence`), with a short text that names which identifications differ and
  which could not be compared (`provenanceText`). Only a saved result that corresponds gives
  present states: of any other result every requirement the file records is carried apart, as it
  was recorded and computed from the file alone (`recordedRequirements`, `targetJson`), and the goal counts take states from corresponding results only
  (`presentKnown_corresponds`, `stateOf_present`).

Nothing here is a verification, and none of it changes a verdict or an exit code: it is
computed from a saved result after the fact, for display.
-/

namespace Flowtract.Verify.Status

open Flowtract.Adapter (Json)
open Flowtract.Translate (strs nat)

/-! ## A proposition -/

/-- **The result of one proposition**, as a verification records it.

意味: 形式命題 1 つの結果。証明済み、未証明、反例あり（確認済みの反例）。 -/
inductive Verdict where
  | proved
  | notProved
  | counterexample
  deriving DecidableEq, Repr

def Verdict.name : Verdict → String
  | .proved => "proved"
  | .notProved => "notProved"
  | .counterexample => "counterexample"

/-- 意味: 保存した結果に書かれた名前から、結果を読む。報告と同じ名前（`Render.resultName`）。 -/
def Verdict.ofName? : String → Option Verdict
  | "proved" => some .proved
  | "notProved" => some .notProved
  | "counterexample" => some .counterexample
  | _ => none

theorem Verdict.ofName_name (v : Verdict) : Verdict.ofName? v.name = some v := by
  cases v <;> rfl

/-! ## A condition and a requirement -/

/-- **The state of a condition** from the results of its propositions.

意味: 条件の証明状況。命題が無ければ未形式化。反例のある命題があれば反例あり。なければ、未証明の命題が
あれば未証明。すべて証明済みなら証明済み。

例: 命題 2 つの一方が未証明なら未証明。 -/
def conditionStatus (vs : List Verdict) : State :=
  if vs = [] then .unformalized
  else if .counterexample ∈ vs then .counterexample
  else if .notProved ∈ vs then .notProved
  else .proved

/-- **The state of a requirement** from the results of the propositions of each of its
conditions, in order.

意味: 要件の証明状況。条件ごとの命題の結果の並びから求める。命題が 1 つも無ければ未形式化。反例のある
命題があれば反例あり。なければ、未証明の命題があれば未証明。すべて証明済みで、命題の無い条件があれば
証明済み・未形式化あり。どの条件にも命題があり、すべて証明済みなら証明済み。

例: 条件 3 つのうち 2 つに証明済みの命題があり、1 つには命題が無ければ、証明済み・未形式化あり。 -/
def requirementStatus (cs : List (List Verdict)) : State :=
  if cs.flatten = [] then .unformalized
  else if .counterexample ∈ cs.flatten then .counterexample
  else if .notProved ∈ cs.flatten then .notProved
  else if [] ∈ cs then .provedWithUnformalized
  else .proved

private theorem all_proved_iff (vs : List Verdict) :
    (∀ v ∈ vs, v = .proved) ↔ .counterexample ∉ vs ∧ .notProved ∉ vs := by
  constructor
  · intro h
    exact ⟨fun hm => absurd (h _ hm) (by decide), fun hm => absurd (h _ hm) (by decide)⟩
  · rintro ⟨hc, hn⟩ v hv
    cases v
    · rfl
    · exact absurd hv hn
    · exact absurd hv hc

/-- 題名: 要件が「証明済み」になるのは、形式命題が 1 つ以上あり、命題の無い条件が無く、すべての命題が証明済みのとき、かつそのときに限る

**A requirement is proved exactly when it has a proposition, no condition is without a
proposition, and every proposition is proved.** In particular a requirement with a condition
without a proposition is never shown as proved.

**要件が「証明済み」になるのは、形式命題が 1 つ以上あり、命題の無い条件が無く、すべての命題が証明済みの
とき、かつそのときに限る。** 命題の無い条件を持つ要件は、「証明済み」にはならない。

変数:
* `cs` — 条件ごとの命題の結果の並び。例: [[証明済み], [証明済み, 証明済み]] -/
theorem requirementStatus_proved_iff (cs : List (List Verdict)) :
    requirementStatus cs = .proved ↔
      cs.flatten ≠ [] ∧ [] ∉ cs ∧ ∀ v ∈ cs.flatten, v = .proved := by
  rw [all_proved_iff]
  unfold requirementStatus
  by_cases h1 : cs.flatten = [] <;> by_cases h2 : Verdict.counterexample ∈ cs.flatten <;>
    by_cases h3 : Verdict.notProved ∈ cs.flatten <;> by_cases h4 : ([] : List Verdict) ∈ cs <;>
    simp [h1, h2, h3, h4]

/-- 題名: 要件が「証明済み・未形式化あり」になるのは、命題が 1 つ以上あってすべて証明済みで、命題の無い条件があるとき、かつそのときに限る

**A requirement is proved with unformalized conditions exactly when it has a proposition,
every proposition is proved, and some condition has none.**

**要件が「証明済み・未形式化あり」になるのは、命題が 1 つ以上あってすべて証明済みで、命題の無い条件が
あるとき、かつそのときに限る。**

変数:
* `cs` — 条件ごとの命題の結果の並び。例: [[証明済み], []] -/
theorem requirementStatus_provedWithUnformalized_iff (cs : List (List Verdict)) :
    requirementStatus cs = .provedWithUnformalized ↔
      cs.flatten ≠ [] ∧ [] ∈ cs ∧ ∀ v ∈ cs.flatten, v = .proved := by
  rw [all_proved_iff]
  unfold requirementStatus
  by_cases h1 : cs.flatten = [] <;> by_cases h2 : Verdict.counterexample ∈ cs.flatten <;>
    by_cases h3 : Verdict.notProved ∈ cs.flatten <;> by_cases h4 : ([] : List Verdict) ∈ cs <;>
    simp [h1, h2, h3, h4]

/-- 題名: 要件が「反例あり」になるのは、どれかの条件の命題の結果に反例があるとき、かつそのときに限る

**A requirement has a counterexample exactly when one of its propositions has one.**

**要件が「反例あり」になるのは、その条件のどれかの命題に確認済みの反例があるとき、かつそのときに限る。**

変数:
* `cs` — 条件ごとの命題の結果の並び。例: [[反例あり], []] -/
theorem requirementStatus_counterexample_iff (cs : List (List Verdict)) :
    requirementStatus cs = .counterexample ↔ .counterexample ∈ cs.flatten := by
  unfold requirementStatus
  by_cases h1 : cs.flatten = [] <;> by_cases h2 : Verdict.counterexample ∈ cs.flatten <;>
    by_cases h3 : Verdict.notProved ∈ cs.flatten <;> by_cases h4 : ([] : List Verdict) ∈ cs <;>
    simp [h1, h2, h3, h4]

/-- 題名: 要件が「未証明」になるのは、反例のある命題が無く、未証明の命題があるとき、かつそのときに限る

**A requirement is not proved exactly when none of its propositions has a counterexample
and one of them is not proved.**

**要件が「未証明」になるのは、反例のある命題が無く、未証明の命題があるとき、かつそのときに限る。**

変数:
* `cs` — 条件ごとの命題の結果の並び。例: [[証明済み, 未証明]] -/
theorem requirementStatus_notProved_iff (cs : List (List Verdict)) :
    requirementStatus cs = .notProved ↔
      .counterexample ∉ cs.flatten ∧ .notProved ∈ cs.flatten := by
  unfold requirementStatus
  by_cases h1 : cs.flatten = [] <;> by_cases h2 : Verdict.counterexample ∈ cs.flatten <;>
    by_cases h3 : Verdict.notProved ∈ cs.flatten <;> by_cases h4 : ([] : List Verdict) ∈ cs <;>
    simp [h1, h2, h3, h4]

/-- 題名: 要件が「未形式化」になるのは、どの条件にも形式命題が無いとき（条件が無いときを含む）、かつそのときに限る

**A requirement is unformalized exactly when none of its conditions has a proposition.**

**要件が「未形式化」になるのは、どの条件にも形式命題が無いとき（条件が無いときを含む）、かつそのときに限る。**

変数:
* `cs` — 条件ごとの命題の結果の並び。例: [[], []] -/
theorem requirementStatus_unformalized_iff (cs : List (List Verdict)) :
    requirementStatus cs = .unformalized ↔ cs.flatten = [] := by
  unfold requirementStatus
  by_cases h1 : cs.flatten = [] <;> by_cases h2 : Verdict.counterexample ∈ cs.flatten <;>
    by_cases h3 : Verdict.notProved ∈ cs.flatten <;> by_cases h4 : ([] : List Verdict) ∈ cs <;>
    simp [h1, h2, h3, h4]

/-- **The count of the conditions of a requirement, by state.** A condition is never
"proved with unformalized conditions", so the four counts add up to the number of
conditions (`breakdown_total`).

意味: 要件の条件を、状況ごとに数えたもの。証明済み、未証明、反例あり、未形式化。 -/
structure Breakdown where
  proved : Nat
  notProved : Nat
  counterexample : Nat
  unformalized : Nat
  deriving DecidableEq, Repr

def breakdown (cs : List (List Verdict)) : Breakdown :=
  let ss := cs.map conditionStatus
  ⟨ss.count .proved, ss.count .notProved, ss.count .counterexample, ss.count .unformalized⟩

theorem conditionStatus_ne (vs : List Verdict) : conditionStatus vs ≠ .provedWithUnformalized := by
  unfold conditionStatus
  by_cases h1 : vs = [] <;> by_cases h2 : Verdict.counterexample ∈ vs <;>
    by_cases h3 : Verdict.notProved ∈ vs <;> simp [h1, h2, h3]

/-- 題名: 要件の条件を状況ごとに数えた 4 つの数の和は、条件の数に等しい

**Every condition is counted once.**

**条件は、どれもちょうど 1 つの状況として数えられる。** 4 つの数の和は、条件の数である。

変数:
* `cs` — 条件ごとの命題の結果の並び。例: [[証明済み], [], [未証明]] -/
theorem breakdown_total (cs : List (List Verdict)) :
    let b := breakdown cs
    b.proved + b.notProved + b.counterexample + b.unformalized = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [breakdown, List.map_cons, List.count_cons, List.length_cons] at ih ⊢
    have h := conditionStatus_ne c
    cases hc : conditionStatus c <;> simp_all <;> omega

/-! ## A goal or a purpose -/

/-- **What is shown for one condition where conditions are counted.** `formalized`: it has a
proposition and no state is known (no saved result about the present object); it says nothing
about a proof.

意味: 条件を数えるときの、条件 1 つの印。証明済み、未証明、反例あり、未形式化、形式化済み（命題はあるが、
現在の対象についての検証結果が無い）のどれか。形式化済みは、証明については何も述べない。 -/
inductive Mark where
  | proved | notProved | counterexample | unformalized | formalized
  /-- 意味: 証明済み。ただし、証明は外部の処理の契約を前提とする。 -/
  | provedUnderContracts
  deriving DecidableEq, Repr

/-- 意味: 条件の証明状況に対応する印。 -/
def Mark.of : State → Mark
  | .proved => .proved
  | .notProved => .notProved
  | .counterexample => .counterexample
  | .unformalized => .unformalized
  -- no condition has this state (`conditionStatus_ne`)
  | .provedWithUnformalized => .formalized

/-- 意味: 契約を前提とする要件の条件の印。証明済みは「契約を前提とする証明済み」になり、ほかの印は変わらない。 -/
def Mark.under : Mark → Mark
  | .proved => .provedUnderContracts
  | m => m

/-- 意味: 検証結果が無いときの条件の印。形式命題があるかどうかだけで決まる。 -/
def Mark.ofFormal (formal : Bool) : Mark := if formal then .formalized else .unformalized

/-- **The count of the conditions below a goal, by mark.** There is no value "achieved".

意味: 目的・目標・手段の下にある要件の条件を、印ごとに数えたもの。目的や目標そのものの状況（達成された
かどうか）は、ここには無い。 -/
structure GoalBreakdown where
  proved : Nat := 0
  notProved : Nat := 0
  counterexample : Nat := 0
  unformalized : Nat := 0
  formalized : Nat := 0
  /-- 意味: 証明済みの条件のうち、証明が外部の処理の契約を前提とするものの数。 -/
  underContracts : Nat := 0
  deriving DecidableEq, Repr

def GoalBreakdown.add (b : GoalBreakdown) : Mark → GoalBreakdown
  | .proved => { b with proved := b.proved + 1 }
  | .notProved => { b with notProved := b.notProved + 1 }
  | .counterexample => { b with counterexample := b.counterexample + 1 }
  | .unformalized => { b with unformalized := b.unformalized + 1 }
  | .formalized => { b with formalized := b.formalized + 1 }
  | .provedUnderContracts => { b with proved := b.proved + 1, underContracts := b.underContracts + 1 }

def GoalBreakdown.total (b : GoalBreakdown) : Nat :=
  b.proved + b.notProved + b.counterexample + b.unformalized + b.formalized

/-- 意味: 印の並びを、印ごとに数える。 -/
def countMarks (ms : List Mark) : GoalBreakdown := ms.foldl .add {}

/-- 意味: 目的・目標・手段とその下にあるもの（親をたどってそこに着くもの）の識別子。深さは目的の数まで。 -/
def subtreeIds (goals : List Catalog.Purpose) (id : String) : List String :=
  go goals.length [id]
where
  go : Nat → List String → List String
    | 0, ids => ids
    | n + 1, ids =>
      let more := goals.filter (fun g => ids.contains g.parent && !ids.contains g.id) |>.map (·.id)
      if more = [] then ids else go n (ids ++ more.eraseDups)

/-- **The requirements below a goal**, each once: those it refers to and those its
descendants refer to. The common requirement, which is no part of the author's outline, is never
among them (`requirementsBelow_common`).

意味: 目的・目標・手段とその子孫が参照する要件。同じ要件は 1 度だけ。Flowtract が加える共通の要件
（正常実行）は、名前が挙げられていても入れない。 -/
def requirementsBelow (goals : List Catalog.Purpose) (id : String) : List Catalog.ItemRef :=
  (((goals.filter fun g => (subtreeIds goals id).contains g.id).flatMap (·.requirements)).filter
    fun r => r.id != Spec.normalExecutionId).eraseDups

/-- 題名: 目的・目標・手段の下にある要件として、Flowtract が加える正常実行の要件が数えられることは無い

**The common requirement of normal execution is never below a goal.**

**正常実行の要件は、目的・目標・手段の下にある要件に入らない。** 目的のツリーに付く数は、作成者の要件だけの
数である。

変数:
* `goals` — 目的・目標・手段の一覧
* `id` — その 1 つの識別子
* `r` — 下にある要件の参照 -/
theorem requirementsBelow_common (goals : List Catalog.Purpose) (id : String) (r : Catalog.ItemRef)
    (h : r ∈ requirementsBelow goals id) : r.id ≠ Spec.normalExecutionId := by
  have := (List.mem_filter.1 (List.mem_eraseDups.1 h)).2
  simpa using this

/-- **The count of the conditions below a goal, by mark**: `marks` gives the marks of the
conditions of a requirement, and every requirement is taken once.

意味: 目的・目標・手段の下にある条件の、印ごとの数。複数の手段の下にある要件の条件も 1 度だけ数える。 -/
def goalBreakdown (marks : Catalog.ItemRef → List Mark) (refs : List Catalog.ItemRef) :
    GoalBreakdown :=
  countMarks (refs.eraseDups.flatMap marks)

private theorem add_total (b : GoalBreakdown) (m : Mark) : (b.add m).total = b.total + 1 := by
  cases m <;> simp [GoalBreakdown.add, GoalBreakdown.total] <;> omega

private theorem foldl_total (ms : List Mark) (b : GoalBreakdown) :
    (ms.foldl .add b).total = b.total + ms.length := by
  induction ms generalizing b with
  | nil => rfl
  | cons m ms ih => simp only [List.foldl_cons, ih, add_total, List.length_cons]; omega

/-- 題名: 目的・目標・手段の下の条件を印ごとに数えた数の和は、異なる要件の条件の数の和に等しい

**Every condition below a goal is counted exactly once**, however often its requirement is
listed.

**目的・目標・手段の下の条件は、その要件が何度挙げられていても、ちょうど 1 度数える。** 数の和は、異なる
要件それぞれの条件の数の和である。

変数:
* `marks` — 要件ごとの、条件の印の並び
* `refs` — 目的の下にある要件の参照。例: 2 つの手段がどちらも挙げた要件 `R-01` を含む並び -/
theorem goalBreakdown_total (marks : Catalog.ItemRef → List Mark) (refs : List Catalog.ItemRef) :
    (goalBreakdown marks refs).total = (refs.eraseDups.map fun r => (marks r).length).sum := by
  unfold goalBreakdown countMarks
  rw [foldl_total, List.length_flatMap]
  simp [GoalBreakdown.total]

/-- 題名: 並びにすでにある要件をもう一度挙げても、目的ごとの条件の数は変わらない

**Listing a requirement again changes no count.**

**同じ要件をもう一度挙げても、数は変わらない。**

変数:
* `marks` — 要件ごとの、条件の印の並び
* `refs` — 要件の参照の並び
* `r` — すでに並びにある参照。例: 別の手段の下にも挙げた `R-01` -/
theorem goalBreakdown_dup (marks : Catalog.ItemRef → List Mark) (refs : List Catalog.ItemRef)
    (r : Catalog.ItemRef) (h : r ∈ refs) :
    goalBreakdown marks (refs ++ [r]) = goalBreakdown marks refs := by
  unfold goalBreakdown
  congr 2
  rw [List.eraseDups_append]
  simp [List.removeAll, h]

/-! ## The end of the saved run, a separate axis -/

/-- What each kind of end means, for the person who reads it. Each text names the exit code
the kind is given for, and no other. -/
def RunKind.text : RunKind → String
  | .normal => "The saved run ended normally (exit code 0 or 1); the states of proof are those it recorded."
  | .invalidInput => "The saved run ended with invalid or unusable input (exit code 3). It recorded no state of proof that could be shown: this is not a result about the requirements."
  | .unsupported => "The saved run ended outside the supported range (exit code 4). It recorded no state of proof that could be shown: this is not a result about the requirements."
  | .conflictingEvidence => "The saved run found evidence that contradicts itself (exit code 5): an anomaly of the verification mechanism, not a result about the requirements."
  | .interrupted => "The saved run was interrupted by a resource limit (exit code 5). It is not a result about the requirements."
  | .technicalAnomaly => "The saved run ended with a failure of processing (exit code 5). It is not a result about the requirements."
  | .usage => "The saved run ended with wrong use of the command line (exit code 2). Nothing was verified: this is not a result about the requirements."
  | .unknownExit => "The saved result records an exit code that Flowtract does not give (or none that can be read). How the run ended is not known: this is not a result about the requirements."

/-- 意味: 終わり方の種類ごとの、読む人に向けた日本語の文（`RunKind.text` と同じ内容。その種類を与える終了コードだけを言う）。 -/
def RunKind.textJa : RunKind → String
  | .normal => "保存した実行は、通常に終わった（終了コード 0 または 1）。証明状況は、その実行が記録したもの。"
  | .invalidInput => "保存した実行は、入力の不備で終わった（終了コード 3）。示せる証明状況は記録されていない。要件についての結果ではない。"
  | .unsupported => "保存した実行は、対応範囲外で終わった（終了コード 4）。示せる証明状況は記録されていない。要件についての結果ではない。"
  | .conflictingEvidence => "保存した実行は、食い違う証拠を見つけた（終了コード 5）。検証の仕組みの異常であり、要件についての結果ではない。"
  | .interrupted => "保存した実行は、資源の上限で中断した（終了コード 5）。要件についての結果ではない。"
  | .technicalAnomaly => "保存した実行は、処理の失敗で終わった（終了コード 5）。要件についての結果ではない。"
  | .usage => "保存した実行は、コマンドの誤用で終わった（終了コード 2）。何も検証していない。要件についての結果ではない。"
  | .unknownExit => "保存した結果は、Flowtract の与えない終了コードを記録している（または読めない）。実行がどう終わったかは分からない。要件についての結果ではない。"

/-- 意味: 終了コードと理由のコードから、終わり方の種類を求める。0・1 は通常、2 は誤用、3 は入力の不備、
4 は対応範囲外、5 は理由のコードにより証拠の矛盾・中断・そのほかの失敗。それ以外の値は「分からない終わり方」。 -/
def runKind (exit : Nat) (code : String) : RunKind :=
  if exit = 0 ∨ exit = 1 then .normal
  else if exit = 2 then .usage
  else if exit = 3 then .invalidInput
  else if exit = 4 then .unsupported
  else if exit = 5 ∧ code = "evidenceConsistent" then .conflictingEvidence
  else if exit = 5 ∧ (code = "timeLimit" ∨ code = "memoryLimit") then .interrupted
  else if exit = 5 then .technicalAnomaly
  else .unknownExit

/-- 題名: 保存した実行の終わり方が「通常」になるのは、終了コードが 0 か 1 のとき、かつそのときに限る -/
theorem runKind_normal_iff (exit : Nat) (code : String) :
    runKind exit code = .normal ↔ exit = 0 ∨ exit = 1 := by
  unfold runKind
  by_cases h : exit = 0 ∨ exit = 1
  · simp [h]
  · simp only [h, ite_false, iff_false]
    repeat' split
    all_goals simp

/-- 題名: 証拠の矛盾・中断・処理の失敗という終わり方は、終了コードが 5 のときだけ与える

**A kind of end that speaks of exit code 5 is given only for exit code 5.** Wrong use (2)
and an exit code Flowtract does not give are never shown as a failure of processing.

**終了コード 5 の種類（証拠の矛盾、中断、処理の失敗）は、終了コード 5 のときだけ与える。** 誤用（2）や
Flowtract の与えない終了コードを、処理の失敗として示すことは無い。

変数:
* `exit` — 保存した実行の終了コード。例: 2
* `code` — 理由のコード。例: `usage` -/
theorem runKind_five (exit : Nat) (code : String)
    (h : runKind exit code = .conflictingEvidence ∨ runKind exit code = .interrupted ∨
      runKind exit code = .technicalAnomaly) : exit = 5 := by
  unfold runKind at h
  repeat' split at h
  all_goals simp_all

/-! ## What a saved result records about a proposition, and the present proposition -/

/-- **What a saved result records about one proposition**: its identifier and kind, the
requirement and the condition it belongs to, the name and the identification (digest) of its
statement, the assumptions stated for it (name and digest; the schema premises of the run come
first), and its result. Read from the members `propositions` and `normalExecution` of the saved
report (`recordedIn`). The proposition of normal execution names no statement.

意味: 保存した結果に記録された、命題 1 つの識別と結果。識別子、種類、属する要件と条件（条件は、要件の
識別子と保存したときの位置で決まる名前）、そのときの条件の文、同じ条件に属する命題の一覧（`group`。条件の
識別に使う）、文の名前と識別値（正常実行の命題には無い）、明示された前提
（名前と識別値。実行が置くスキーマの前提が先頭にある）、結果。 -/
structure Recorded where
  id : String
  kind : String
  requirement : String
  condition : String
  /-- 意味: 保存したときの条件の文。表示のためだけに使い、照合には使わない。 -/
  words : Option String := none
  /-- 意味: 同じ条件に属すると記録された命題（識別子と種類）。記録の順。 -/
  group : List (String × String) := []
  statement : Option (String × String)
  stated : List (String × String)
  result : Verdict
  deriving DecidableEq, Repr

/-- **The present identification of a proposition**, computed from the compiled project in
the same way the verifier computes it (`ref` is `Spec.refOf` over the constants read with
`Verifier.Facts.read`): identifier, kind, requirement, the propositions of its condition, the name and
digest of the statement, and the common and individual assumptions (name and digest) in the order
the verification states them — without the schema premises, which the identification of the schemas
compares. The proposition of normal execution states nothing of the author: its content is
Flowtract's own goal, which the identification of the semantics covers.

意味: 現在の命題 1 つの識別。検証と同じ方法で、コンパイル済みのプロジェクトから求める。識別子、種類、
属する要件、同じ条件に属する命題の一覧（条件の識別）、文の名前と識別値、共通の前提と個別の前提（名前と識別値。検証が並べる順）。
スキーマの前提は含めない（スキーマの宣言の識別で比べる）。正常実行の命題は作成者の文を持たず、その内容は
Flowtract の証明目標で、意味論の識別が覆う。 -/
structure PresentProp where
  id : String
  kind : String
  requirement : String
  group : List (String × String)
  statement : Option (String × String)
  assumptions : List (String × String)
  deriving DecidableEq, Repr

/-- **What tells a condition from the others**: its propositions, by identifier and kind, in order. No
proposition belongs to two conditions, so the list names the condition wherever it stands.

意味: 条件の識別。条件に属する命題の、識別子と種類の一覧（書かれた順）。条件の文にも、位置にもよらない。 -/
def conditionGroup (c : Spec.Condition) : List (String × String) :=
  c.propositions.map fun p => (p.id, Verify.kindName p.kind)

/-- 意味: 要件体系 `s` の要件 `r` の条件 `c` の命題 `p` の、現在の識別。`ref` は名前から
（名前、識別値）を求める対応。 -/
def PresentProp.of (ref : Lean.Name → String × String) (s : Spec.System) (r : Spec.Requirement)
    (c : Spec.Condition) (p : Spec.Proposition) : PresentProp :=
  { id := p.id, kind := Verify.kindName p.kind, requirement := r.id, group := conditionGroup c
    statement := if Verify.isRun p then none else some (ref p.statement)
    assumptions := (s.commonAssumptions ++ p.assumptions).map ref }

/-- 題名: 命題の識別（属する条件の識別を含む）は、題名・目的・条件の文・説明を変えても同じである

**No text for people enters the identification of a proposition or of its condition**: with the
display data of the system and of the requirement taken out it is the same. So a reworded
condition is not a moved proposition.

**命題の識別（属する条件の識別を含む）には、表示用の文が入らない。** 条件の文を書き換えても、命題が別の
条件に移ったことにはならない。

変数:
* `ref` — 名前から識別を求める対応
* `s` — 要件体系
* `r` — 要件
* `c` — 条件
* `p` — 命題 -/
theorem PresentProp.of_withoutDisplay (ref : Lean.Name → String × String) (s : Spec.System)
    (r : Spec.Requirement) (c : Spec.Condition) (p : Spec.Proposition) :
    PresentProp.of ref s.withoutDisplay r.withoutDisplay c.withoutDisplay p =
      PresentProp.of ref s r c p := rfl

/-- 意味: 作成者が書いたのではなく、実行がすべての命題に置く前提（`Verify.Program.premiseRefs`）か。入力テーブルのスキーマ、内容を持ち越すテーブルの
期待するスキーマ、外部の処理の契約、実行環境の容量と実行の時点で、名前は `schema:`、`state:`、`contract:`、`environment:` で始まる。 -/
def runPremise (a : String × String) : Bool := ["schema:", "state:", "contract:", "environment:"].any fun s => a.1.startsWith s

/-- **Whether the assumptions a saved result records are the present ones**: the recorded
list is some premises of the run itself followed by exactly the present assumptions (names and digests,
in order), and every present digest could be computed.

意味: 記録された前提が、現在の前提と同じか。記録された並びが、実行そのものの前提（`runPremise`）に続いて、現在の前提
（名前と識別値、順序どおり）とちょうど同じで、現在の識別値がすべて求められていること。 -/
def assumptionsMatch (stated present : List (String × String)) : Bool :=
  let k := stated.length - present.length
  decide (present.length ≤ stated.length) && stated.drop k == present &&
    (stated.take k).all runPremise && present.all (·.2 != "")

private theorem premises_run (i : Verify.Input) : ∀ a ∈ i.premises, runPremise a = true := by
  have pre : ∀ (p t : String), p ∈ ["schema:", "state:", "contract:", "environment:"] → ∀ d, runPremise (p ++ t, d) = true := by
    intro p t hp d
    exact List.any_eq_true.2 ⟨p, hp, by simp [String.startsWith_string_iff]⟩
  intro a ha
  unfold Verify.Input.premises Verify.Program.premiseRefs at ha
  simp only [List.mem_append] at ha
  rcases ha with (((ha | ha) | ha) | ha) | ha
  · obtain ⟨t, _, rfl⟩ := List.mem_map.1 ha; exact pre _ _ (by decide) _
  · obtain ⟨t, _, rfl⟩ := List.mem_map.1 ha; exact pre _ _ (by decide) _
  · obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha; exact pre _ _ (by decide) _
  · split at ha
    · cases ha
    · rw [List.mem_singleton] at ha; subst ha; exact pre "environment:" "INT64" (by decide) _
  · split at ha
    · cases ha
    · rw [List.mem_singleton] at ha; subst ha; exact pre "environment:" "current time" (by decide) _

/-- 題名: 実行が自分で置く前提（スキーマ、契約、容量、時点）が記録に加わっていても、作成者の前提が同じなら、前提は一致と判定される

**The premises the run states itself never make a record miss the present proposition**: whatever they are — schemas,
contracts, the capacity of the execution environment, the moment of the run —, a record that lists them before the assumptions of the author agrees with these.

変数:
* `i` — 検証の入力
* `own` — その実行が自分で置く前提
* `present` — 現在の命題の、作成者の前提。例: 前提の無い命題では空 -/
theorem assumptionsMatch_run (i : Verify.Input) (own present : List (String × String)) (ho : own = i.premises)
    (h : ∀ a ∈ present, a.2 ≠ "") : assumptionsMatch (own ++ present) present = true := by
  subst ho
  simp only [assumptionsMatch, List.length_append, Nat.add_sub_cancel, List.drop_left, List.take_left, BEq.rfl, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨by omega, premises_run i⟩, fun a ha => by simpa using h a ha⟩

/-- **Whether the statement recorded is the present one**: the same name and the same digest, which
could be computed; or on neither side a statement of the author (normal execution).

意味: 記録された文が現在の文と同じか。名前と識別値が同じで、識別値が求められていること。または、
どちらにも作成者の文が無いこと（正常実行）。 -/
def statementMatches (x p : Option (String × String)) : Bool :=
  x == p && (p.all fun q => q.2 != "")

/-- **Whether a record is about the present proposition**: same identifier, kind, requirement and
condition, same statement (`statementMatches`), same assumptions.

意味: 記録が現在の命題についてのものか。識別子、種類、要件、属する条件、文、前提が、どれも同じであること。 -/
def Recorded.matches (x : Recorded) (p : PresentProp) : Bool :=
  x.id == p.id && x.kind == p.kind && x.requirement == p.requirement &&
    x.group == p.group && statementMatches x.statement p.statement &&
    assumptionsMatch x.stated p.assumptions

theorem Recorded.matches_iff (x : Recorded) (p : PresentProp) :
    x.matches p = true ↔
      x.id = p.id ∧ x.kind = p.kind ∧ x.requirement = p.requirement ∧
      x.group = p.group ∧ statementMatches x.statement p.statement = true ∧
      assumptionsMatch x.stated p.assumptions = true := by
  simp [Recorded.matches, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- **The recorded result of a proposition**: the result of a record that is about the
present proposition (`Recorded.matches`); none when no record is.

意味: 命題の記録された結果。現在の命題についての記録（識別がすべて同じ）があるときだけ、その結果。 -/
def verdictFor (recs : List Recorded) (p : PresentProp) : Option Verdict :=
  (recs.find? (·.matches p)).map (·.result)

/-- 題名: 命題に付ける記録された結果は、現在の命題と識別の等しい記録の結果である

**A result is taken only from a record whose identification equals the present one.**

**記録された結果を命題に付けるのは、記録の識別（識別子、種類、要件、属する条件、文の名前と識別値、前提）が
現在の命題の識別と等しいときだけである。**

変数:
* `recs` — 保存した結果に記録された命題
* `p` — 現在の命題の識別
* `v` — 付けた結果 -/
theorem verdictFor_matches (recs : List Recorded) (p : PresentProp) (v : Verdict)
    (h : verdictFor recs p = some v) : ∃ x ∈ recs, x.matches p = true ∧ x.result = v := by
  unfold verdictFor at h
  cases hf : recs.find? (·.matches p) with
  | none => simp [hf] at h
  | some x =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have hx := List.find?_some hf
    exact ⟨x, List.mem_of_find?_eq_some hf, hx, h⟩

/-- **How a saved run classed a stated assumption**, as its report lists it
(`Report.mkReport`): among the hypotheses of a goal a proof established in that run proved
(`used`: needing outside confirmation), stated but in the hypotheses of no such proof
(`unused`; never that it holds), or not determined. Being among the hypotheses of the proved
goal is not being logically necessary for the proof.

意味: 保存した実行の報告が、明示された前提を分けた分類。この実行で成立した証明が証明した目標の仮定に
並んでいた（外部で確かめる必要がある）、どの成立した証明の目標の仮定にも並んでいなかった（成り立つと
示されたわけではない）、確定できない、のどれか。目標の仮定に並ぶことは、証明に論理的に必要なことではない。 -/
inductive Use where
  | used
  | unused
  | undetermined
  deriving DecidableEq, Repr

/-- 意味: 分類の名前（報告の項目の名前に対応する）。 -/
def Use.name : Use → String
  | .used => "needingOutsideConfirmation"
  | .unused => "unusedInThisRun"
  | .undetermined => "undetermined"

/-- **What a saved result records about its requirement system**: the propositions with their
results, the one of normal execution after those of the author, and the conditions without a
proposition (requirement, label and words).

意味: 保存した結果に記録された、要件体系についての内容。命題とその結果（作成者の命題に続けて、正常実行の
命題）、命題の無い条件（要件、名前、条件の文）。 -/
structure RecordedSystem where
  propositions : List Recorded
  unformalized : List (String × String × String) := []
  /-- 意味: すべての命題と命題の無い条件の記録を読めたか。読めないものがあれば、要件ごとの記録は示さない。 -/
  readable : Bool := true
  /-- 意味: 報告が前提を分けた 3 つの分類（前提の名前と識別値ごと）。 -/
  uses : List ((String × String) × Use) := []
  /-- 意味: 結果が頼る、外部の処理の契約の名前（報告の `contracts.used`）。どの証明目標も、このすべてを前提とする。 -/
  contracts : List String := []
  deriving Repr

/-- **Whether the arrangement of a requirement is the recorded one**: its propositions in order, each
with the propositions of its condition. Conditions without a proposition are not compared.

意味: 要件の形が記録と同じか。命題（識別子、種類）の並びと、命題ごとの、同じ条件に属する命題の一覧が同じ。
命題の無い条件は比べない。 -/
def structureMatches (rec : RecordedSystem) (r : Spec.Requirement) : Bool :=
  (rec.propositions.filter (·.requirement == r.id)).map (fun x => (x.id, x.kind, x.group)) ==
    (r.conditions.flatMap fun c =>
      c.propositions.map fun p => (p.id, Verify.kindName p.kind, conditionGroup c))

/-! ## What became of the condition of a proposition since the result was saved -/

/-- 意味: 命題が属する条件について、保存したときと今の違いの種類。 -/
inductive ChangeKind where
  /-- 意味: 別の条件に移った（要件が違うか、条件の位置も文も違うか、今の文が、保存したときは同じ要件の別の条件の
  文だった）。 -/
  | moved
  /-- 意味: 条件の文は同じで、要件の中の位置だけが変わった。 -/
  | position
  /-- 意味: 位置は同じで、条件の文が書き換わった。 -/
  | words
  /-- 意味: 条件の位置が変わり、記録された文か今の文を読めないので、同じ条件の位置が変わったのか、別の条件に移ったのかが
  分からない。 -/
  | unread
  deriving DecidableEq, Repr

def ChangeKind.name : ChangeKind → String
  | .moved => "moved" | .position => "position" | .words => "words" | .unread => "unread"

/-- 意味: 画面に示す語。 -/
def ChangeKind.textJa : ChangeKind → String
  | .moved => "別の条件に移った"
  | .position => "条件の位置が変わった"
  | .words => "条件の文が変わった"
  | .unread => "条件の位置が変わった（条件の文を読めないので、同じ条件かどうかは分からない）"

/-- **A proposition whose condition is not recorded as it is now**: its identifier and kind, what
changed, and the condition by its label and its words, as recorded and now. It is shown for a review
by a person; it decides nothing about a proof.

意味: 属する条件が、保存したときの記録と違う命題。識別子、種類、違いの種類、記録された条件と現在の条件の、
名前と文。要件をレビューする人に示すためのもので、証明については何も決めない。 -/
structure Change where
  id : String
  kind : String
  what : ChangeKind
  recorded : String
  recordedWords : String
  present : String
  presentWords : String
  deriving DecidableEq, Repr

/-- 意味: 保存した結果が、要件 `x.requirement` の、`x` が属するものとは別の条件について記録した文。 -/
def otherWords (rec : RecordedSystem) (x : Recorded) : List String :=
  (rec.propositions.filter fun y => y.requirement == x.requirement && y.condition != x.condition).filterMap (·.words) ++
    (rec.unformalized.filter fun u => u.1 == x.requirement && u.2.1 != x.condition).map (·.2.2)

/-- 意味: 記録された条件と現在の条件の違いの種類。`others` は、保存したときの、同じ要件の別の条件の文。違いが
無ければ「なし」。条件の文が文字列として書かれていないため読めないときは、同じ文だとも、別の条件に移ったとも言わない。 -/
def changeOf (others : List String) (x : Recorded) (t : Verify.PropositionText) : Option ChangeKind :=
  let same := x.words == some t.condition
  if x.requirement != t.requirement then some .moved
  else if x.condition == t.label then
    if same then none else if t.condition != Spec.notReadText && others.contains t.condition then some .moved else some .words
  else if t.condition == Spec.notReadText || x.words == some Spec.notReadText then some .unread
  else if same then some .position
  else some .moved

/-- 意味: 要件体系の命題のうち、保存した結果が、属する条件を今と違う位置や文で記録しているもの。 -/
def changesIn (rec : RecordedSystem) (s : Spec.System) : List Change :=
  (Verify.propositionTexts s).flatMap fun t =>
    (rec.propositions.filter fun x => x.id == t.proposition.id &&
      x.kind == Verify.kindName t.proposition.kind).filterMap fun x => (changeOf (otherWords rec x) x t).map fun w =>
        ⟨x.id, x.kind, w, x.condition, x.words.getD "", t.label, t.condition⟩

/-- 題名: 命題が「別の条件に移った」と示されるのは、要件が違うか、読めた文について、条件の名前も文も違うか、今の文が別の条件の文として記録されているときだけである

**A proposition is shown as moved only when its requirement is another one, or the label of its
condition is another one and the words did not go along, or the present words are those recorded for
another condition of the requirement (two conditions exchanged their words).** Words that could not be read are never
the ground of it. A condition that only stands at another
position, with the same words, is shown as that.

**「別の条件に移った」と示すのは、属する要件が記録と違うときか、条件の名前（位置）が違い、条件の文も違うときと、条件の名前は同じでも、今の文が、保存したときは同じ要件の別の条件の文だったとき（2 つの条件の文が
入れ替わったときなど）だけである。** 読めなかった文を、移ったことの根拠にはしない。前に条件が書き加えられて位置だけがずれた条件の命題は、「別の条件に移った」とは示さない。

変数:
* `others` — 保存したときの、同じ要件の別の条件の文
* `x` — 保存した結果の記録
* `t` — 現在の命題と、それが属する条件 -/
theorem changeOf_moved (others : List String) (x : Recorded) (t : Verify.PropositionText)
    (h : changeOf others x t = some .moved) :
    x.requirement ≠ t.requirement ∨
      t.condition ≠ Spec.notReadText ∧ x.words ≠ some t.condition ∧
        (x.condition ≠ t.label ∧ x.words ≠ some Spec.notReadText ∨ t.condition ∈ others) := by
  unfold changeOf at h
  by_cases h1 : x.requirement = t.requirement
  · by_cases h2 : x.condition = t.label
    · by_cases h3 : x.words = some t.condition
      · simp [h1, h2, h3] at h
      · by_cases h4 : t.condition ∈ others <;> by_cases h5 : t.condition = Spec.notReadText <;>
          simp_all
    · by_cases h3 : x.words = some t.condition <;> by_cases h4 : t.condition = Spec.notReadText <;>
        by_cases h5 : x.words = some Spec.notReadText <;> simp_all
  · exact .inl h1

/-- 題名: 条件についての違いを示さないのは、要件、条件の位置、条件の文がどれも記録と同じときだけである

**No change of the words of a condition is passed over**: nothing is shown only when the
requirement, the label of the condition and its words are the recorded ones. So a result that
corresponds although two conditions exchanged their words is shown with that change.

**属する条件について何も示さない命題は、要件も、条件の名前（位置）も、条件の文も、記録と同じである。** 条件の文を
書き換えた場合は、証明が現在のものと一致するときも、文が変わったことを示す。

変数:
* `others` — 保存したときの、同じ要件の別の条件の文
* `x` — 保存した結果の記録
* `t` — 現在の命題と、それが属する条件 -/
theorem changeOf_none (others : List String) (x : Recorded) (t : Verify.PropositionText)
    (h : changeOf others x t = none) :
    x.requirement = t.requirement ∧ x.condition = t.label ∧ x.words = some t.condition := by
  unfold changeOf at h
  by_cases h1 : x.requirement = t.requirement <;> by_cases h2 : x.condition = t.label <;>
    by_cases h3 : x.words = some t.condition <;> by_cases h4 : t.condition = Spec.notReadText <;>
    by_cases h5 : t.condition ∈ others <;> by_cases h6 : x.words = some Spec.notReadText <;> simp_all

/-! ## The states of a requirement system from a saved result -/

/-- 意味: 条件 1 つの状況。条件の名前（`R-01#1`）、状況、命題ごとの結果。 -/
structure ConditionState where
  label : String
  state : State
  propositions : List (Spec.Proposition × Verdict)
  deriving Repr

/-- 意味: 要件 1 つの状況。識別子、状況、条件の状況ごとの数、条件ごとの状況。 -/
structure RequirementState where
  id : String
  state : State
  breakdown : Breakdown
  conditions : List ConditionState
  /-- 意味: この状況が前提とする、外部の処理の契約の名前。 -/
  contracts : List String := []
  deriving Repr

/-- The results of the propositions of one requirement, per condition; `none` when one of them
has no record about it (`verdictFor`). -/
def verdictsOf (rec : RecordedSystem) (ref : Lean.Name → String × String) (s : Spec.System)
    (r : Spec.Requirement) : Option (List (List (Spec.Proposition × Verdict))) :=
  r.conditions.mapM fun c => c.propositions.mapM fun p =>
    (verdictFor rec.propositions (PresentProp.of ref s r c p)).map (p, ·)

/-- **The state of one requirement**: only when its arrangement is the recorded one and every
one of its propositions has a record about it.

意味: 要件 1 つの状況。要件の形が記録と同じで、すべての命題に、その命題についての記録があるときだけ求める。 -/
def requirementState (rec : RecordedSystem) (ref : Lean.Name → String × String) (s : Spec.System)
    (r : Spec.Requirement) : Option RequirementState :=
  if structureMatches rec r then
    (verdictsOf rec ref s r).map fun cs =>
      let vs := cs.map (·.map (·.2))
      { id := r.id, state := requirementStatus vs, breakdown := breakdown vs
        conditions := cs.zipIdx.map fun (c, k) =>
          { label := Spec.conditionLabel r.id k, state := conditionStatus (c.map (·.2)),
            propositions := c }
        contracts := rec.contracts }
  else none

/-- 題名: 要件の状況は、保存した結果が頼る外部の処理の契約を、すべて前提として持つ

変数:
* `rec` — 保存した結果の記録
* `ref` — 名前から識別を求める対応
* `s` — 現在の要件体系
* `r` — 要件
* `x` — 求めた状況 -/
theorem requirementState_contracts (rec : RecordedSystem) (ref : Lean.Name → String × String)
    (s : Spec.System) (r : Spec.Requirement) (x : RequirementState)
    (h : requirementState rec ref s r = some x) : x.contracts = rec.contracts := by
  unfold requirementState at h
  split at h
  · obtain ⟨cs, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  · cases h

/-- **The state of a requirement is the rule applied to the recorded results of its own
propositions.**

**要件の状況は、その要件の命題について記録された結果に、集約の規則（`requirementStatus`）を当てたものである。**

変数:
* `rec` — 保存した結果の記録
* `ref` — 名前から識別を求める対応
* `s` — 現在の要件体系
* `r` — 要件
* `x` — 求めた状況 -/
theorem requirementState_state (rec : RecordedSystem) (ref : Lean.Name → String × String)
    (s : Spec.System) (r : Spec.Requirement) (x : RequirementState)
    (h : requirementState rec ref s r = some x) :
    ∃ cs, verdictsOf rec ref s r = some cs ∧ x.state = requirementStatus (cs.map (·.map (·.2))) := by
  unfold requirementState at h
  split at h
  · cases hv : verdictsOf rec ref s r with
    | none => simp [hv] at h
    | some cs =>
      simp only [hv, Option.map_some, Option.some.injEq] at h; exact ⟨cs, rfl, by rw [← h]⟩
  · cases h

private theorem mapM_some_mem {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (l' : List β), l.mapM f = some l' → ∀ y ∈ l', ∃ x ∈ l, f x = some y
  | [], l', h, y, hy => by simp at h; subst h; cases hy
  | a :: as, l', h, y, hy => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hs : as.mapM f with
      | none => simp [ha, hs] at h
      | some bs =>
        simp [ha, hs] at h
        subst h
        rcases List.mem_cons.1 hy with rfl | hm
        · exact ⟨a, List.mem_cons_self .., ha⟩
        · obtain ⟨x, hx, hfx⟩ := mapM_some_mem f as bs hs y hm
          exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

/-- **Every result a requirement state carries is taken from a record whose identification
equals the present one**, and the arrangement of the requirement is the recorded one.

**要件の状況が持つ命題の結果は、どれも、識別が現在の命題の識別と等しい記録から取ったものである。** また、
要件の形（命題の並びと、命題が属する条件）は記録と同じである。

変数:
* `rec` — 保存した結果の記録
* `ref` — 名前から識別を求める対応
* `s` — 現在の要件体系
* `r` — 要件
* `x` — 求めた状況 -/
theorem requirementState_recorded (rec : RecordedSystem) (ref : Lean.Name → String × String)
    (s : Spec.System) (r : Spec.Requirement) (x : RequirementState)
    (h : requirementState rec ref s r = some x) :
    structureMatches rec r = true ∧ x.id = r.id ∧
      ∀ c ∈ x.conditions, ∀ pv ∈ c.propositions,
        ∃ y ∈ rec.propositions, ∃ k ∈ r.conditions,
          y.matches (PresentProp.of ref s r k pv.1) = true ∧ y.result = pv.2 := by
  unfold requirementState at h
  split at h
  · rename_i hs
    cases hv : verdictsOf rec ref s r with
    | none => simp [hv] at h
    | some cs =>
      simp only [hv, Option.map_some, Option.some.injEq] at h
      subst h
      refine ⟨hs, rfl, ?_⟩
      intro c hc pv hpv
      simp only [List.mem_map] at hc
      obtain ⟨⟨ci, k⟩, hck, rfl⟩ := hc
      have hci : ci ∈ cs := List.fst_mem_of_mem_zipIdx hck
      obtain ⟨cond, hmem, hcond⟩ := mapM_some_mem _ r.conditions cs hv ci hci
      obtain ⟨p, _, hp⟩ := mapM_some_mem _ cond.propositions ci hcond pv hpv
      cases hvp : verdictFor rec.propositions (PresentProp.of ref s r cond p) with
      | none => simp [hvp] at hp
      | some v =>
        simp only [hvp, Option.map_some, Option.some.injEq] at hp
        subst hp
        obtain ⟨y, hy, hm, hr⟩ := verdictFor_matches _ _ _ hvp
        exact ⟨y, hy, cond, hmem, hm, hr⟩
  · cases h

private theorem mapM_map_eq {α β γ : Type} (f : α → Option β) (g : β → γ) (k : α → γ)
    (hf : ∀ a b, f a = some b → g b = k a) :
    ∀ (l : List α) (l' : List β), l.mapM f = some l' → l'.map g = l.map k
  | [], l', h => by simp at h; subst h; rfl
  | a :: as, l', h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hs : as.mapM f with
      | none => simp [ha, hs] at h
      | some bs =>
        simp [ha, hs] at h
        subst h
        simp [hf a b ha, mapM_map_eq f g k hf as bs hs]

/-- 題名: 要件の状況の条件は、現在の要件の条件と同じ順に並び、各条件の命題も同じ順に並ぶ

**The conditions of a requirement state are those of the present requirement, in the same
order, each with the same propositions in the same order.** So the k-th condition of the state
is the k-th condition of the requirement (`Spec.conditionLabel` names it with k), and the
catalog, which lists the conditions of a requirement system in the same order
(`Describe.Check.systemItems_conditions`), finds the state of a condition by its position
alone, with no matching of names.

**要件の状況の条件は、現在の要件の条件と同じ順に並び、それぞれの命題も同じ順に並ぶ。** 状況の k 番目の
条件は要件の k 番目の条件で、カタログは条件を同じ順に並べるので、条件の状況は位置だけで見つかる（名前で
照合しない）。

変数:
* `rec` — 保存した結果の記録
* `ref` — 名前から識別を求める対応
* `s` — 現在の要件体系
* `r` — 要件
* `x` — 求めた状況 -/
theorem requirementState_conditions (rec : RecordedSystem) (ref : Lean.Name → String × String)
    (s : Spec.System) (r : Spec.Requirement) (x : RequirementState)
    (h : requirementState rec ref s r = some x) :
    x.conditions.map (fun c => c.propositions.map (·.1)) = r.conditions.map (·.propositions) := by
  unfold requirementState at h
  split at h
  · cases hv : verdictsOf rec ref s r with
    | none => simp [hv] at h
    | some cs =>
      simp only [hv, Option.map_some, Option.some.injEq] at h
      subst h
      have hin : ∀ (c : Spec.Condition) (ci : List (Spec.Proposition × Verdict)),
          (c.propositions.mapM fun p =>
            (verdictFor rec.propositions (PresentProp.of ref s r c p)).map (p, ·)) = some ci →
          ci.map (·.1) = c.propositions := by
        intro c ci hc
        have := mapM_map_eq (fun p => (verdictFor rec.propositions (PresentProp.of ref s r c p)).map (p, ·))
          (·.1) id (by
            intro a b hab
            cases hv' : verdictFor rec.propositions (PresentProp.of ref s r c a) with
            | none => simp [hv'] at hab
            | some v => simp [hv'] at hab; subst hab; rfl) c.propositions ci hc
        simpa using this
      have hout := mapM_map_eq _ (fun ci : List (Spec.Proposition × Verdict) => ci.map (·.1))
        (·.propositions) (fun c ci hc => hin c ci hc) r.conditions cs hv
      rw [← hout, List.map_map]
      conv => rhs; rw [← List.zipIdx_map_fst 0 cs, List.map_map]
      rfl
  · cases h

/-- **What a saved result gives for a requirement system**: either the states of its
requirements, or why there are none.

意味: 保存した結果から求めた、要件体系の状況。要件ごとの状況、または、状況が無い理由（実行が通常に
終わっていない、命題の記録が現在の命題と合わない）。 -/
inductive States where
  | states (requirements : List RequirementState) (normalExecution : Option Verdict)
  | abnormal (kind : RunKind)
  | incomplete (why : String)
  deriving Repr

/-- 意味: 記録された正常実行の結果。記録が、現在の要件体系の正常実行の命題（前提は、共通の前提と命題ごとの
前提のすべて）についてのものであるときだけ。 -/
def normalFor (rec : RecordedSystem) (ref : Lean.Name → String × String) (s : Spec.System) :
    Option Verdict :=
  (s.commonRequirement.conditions.head?).bind fun c =>
    verdictFor rec.propositions (PresentProp.of ref s s.commonRequirement c s.normalExecution)

/-- The reason given when a requirement has no state. -/
def incompleteText : String :=
  "a proposition of the present requirement system has no record in the saved result with the same identifier, kind, requirement, condition, statement (name and identification) and assumptions, or a requirement has other propositions, or propositions under other conditions, than the saved result records (the requirement system is not the one the result was saved for, or it could not be compared): no state of proof is shown"

/-- **The states of a requirement system from a saved run** — of the requirements of the author and
of the common requirement of normal execution —: only for a run that ended with
0 or 1, and only when every requirement of the present system has the recorded arrangement
and every proposition a record about it.

意味: 保存した実行から求める、要件体系の状況（作成者の要件と、Flowtract が加える正常実行の要件）。終了コード 0 か 1 で終わった実行で、現在の要件体系の
すべての要件の形が記録と同じで、すべての命題にその命題についての記録があるときだけ。 -/
def statesOf (kind : RunKind) (rec : RecordedSystem) (ref : Lean.Name → String × String)
    (s : Spec.System) : States :=
  if kind ≠ .normal then .abnormal kind
  else match s.verifiedRequirements.mapM (requirementState rec ref s) with
    | some rs => .states rs (normalFor rec ref s)
    | none => .incomplete incompleteText

private theorem mapM_none_of_mem {α β : Type} (f : α → Option β) (l : List α) (x : α)
    (hx : x ∈ l) (h : f x = none) : l.mapM f = none := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.mapM_cons]
    rcases List.mem_cons.1 hx with rfl | hm
    · simp [h]
    · cases hy : f y <;> simp [ih hm]

/-- 題名: 保存した実行が通常に終わらなかったなら、要件体系の証明状況は求めず、その終わり方として示す

**A run that did not end normally gives no state of proof.** Invalid input, an unsupported
feature, conflicting evidence, an interruption and a failure of processing are shown as what
they are, never as "not proved".

**通常に終わらなかった実行からは、証明状況を求めない。** 入力の不備、対応範囲外、証拠の矛盾、中断、処理の
失敗は、その種類として示し、「未証明」として示すことは無い。

変数:
* `kind` — 保存した実行の終わり方。例: 入力の不備
* `rec` — 保存した結果の記録
* `ref` — 名前から識別を求める対応
* `s` — 現在の要件体系 -/
theorem statesOf_anomaly (kind : RunKind) (rec : RecordedSystem) (ref : Lean.Name → String × String)
    (s : Spec.System) (h : kind ≠ .normal) :
    statesOf kind rec ref s = .abnormal kind := by
  simp [statesOf, h]

/-- 題名: 状況を求められない要件が要件体系に 1 つでもあれば、要件体系の証明状況は与えない

**A requirement without a state gives no state for the system.**

**状況を求められない要件（形が記録と違う、または記録の合わない命題がある）があれば、要件体系の証明状況は
求めない。** 記録の合わない命題を、証明済みとも未証明とも数えない。

変数:
* `kind` — 保存した実行の終わり方
* `rec` — 保存した結果の記録
* `ref` — 名前から識別を求める対応
* `s` — 現在の要件体系
* `r` — 状況を求められない要件 -/
theorem statesOf_incomplete (kind : RunKind) (rec : RecordedSystem)
    (ref : Lean.Name → String × String) (s : Spec.System) (r : Spec.Requirement)
    (hr : r ∈ s.verifiedRequirements) (h : requirementState rec ref s r = none) :
    ∀ rs n, statesOf kind rec ref s ≠ .states rs n := by
  intro rs n
  unfold statesOf
  split
  · simp
  · rw [mapM_none_of_mem _ _ _ hr h]
    simp

/-- 題名: 要件体系に与える証明状況は、どれも、形が記録と同じ現在の要件と、識別が現在の命題と等しい記録の結果にもとづく

**Every state of proof given for a requirement system rests on records whose
identifications equal the present ones.** Each requirement state belongs to a requirement of
the present system with the recorded arrangement, and each result of a proposition comes from
a record with the same identifier, kind, requirement, condition, statement (name and digest) and
assumptions as the present proposition. A proposition whose identification differs or could
not be computed gets no state, so it is never shown as proved.

**要件体系に与える証明状況は、どれも、識別が現在の識別と等しい記録にもとづく。** 要件の状況は、形が記録と
同じ現在の要件のもので、命題の結果は、識別子、種類、要件、属する条件、文（名前と識別値）、前提が現在の命題と同じ記録から
取ったものである。識別が違う命題、識別を求められない命題には状況を与えず、証明済みとして示すことは無い。

変数:
* `kind` — 保存した実行の終わり方
* `rec` — 保存した結果の記録
* `ref` — 名前から識別を求める対応
* `s` — 現在の要件体系
* `rs` — 求めた要件の状況
* `n` — 正常実行の結果 -/
theorem statesOf_recorded (kind : RunKind) (rec : RecordedSystem) (ref : Lean.Name → String × String)
    (s : Spec.System) (rs : List RequirementState) (n : Option Verdict)
    (h : statesOf kind rec ref s = .states rs n) :
    ∀ x ∈ rs, ∃ r ∈ s.verifiedRequirements, structureMatches rec r = true ∧ x.id = r.id ∧
      ∀ c ∈ x.conditions, ∀ pv ∈ c.propositions,
        ∃ y ∈ rec.propositions, ∃ k ∈ r.conditions,
          y.matches (PresentProp.of ref s r k pv.1) = true ∧ y.result = pv.2 := by
  unfold statesOf at h
  split at h
  · cases h
  · split at h
    · rename_i rs' hm
      simp only [States.states.injEq] at h
      obtain ⟨h1, -⟩ := h
      intro x hx
      rw [← h1] at hx
      obtain ⟨r, hr, hrx⟩ := mapM_some_mem _ s.verifiedRequirements rs' hm x hx
      exact ⟨r, hr, requirementState_recorded rec ref s r x hrx⟩
    · cases h

/-! ## Reading the records of a saved result -/

/-- 意味: 名前と識別値の組の並び（`name`、`digest`）を読む。読めない項目があれば「なし」。 -/
def refsIn (j : Json) : Option (List (String × String)) :=
  j.items?.bind fun xs => xs.mapM fun x => do pure (← x.getStr? "name", ← x.getStr? "digest")

/-- 意味: 保存した報告の命題 1 つの記録を読む。項目が欠けていれば「なし」（その記録はどの命題とも一致しない）。
`run` は正常実行の記録かどうか（作成者の文を持たない）。 -/
def recordedOne (run : Bool) (p : Json) : Option Recorded := do
  let statement ← if run then pure none else do
    pure (some (← p.getStr? "statement", ← p.getStr? "statementDigest"))
  pure { id := ← p.getStr? "id", kind := ← p.getStr? "kind", requirement := ← p.getStr? "requirement"
         condition := ← p.getStr? "conditionLabel"
         words := p.getStr? (if run then "text" else "condition")
         statement
         stated := ← (p.get? "statedAssumptions").bind refsIn
         result := ← (p.getStr? "result").bind Verdict.ofName? }

/-- 意味: 記録の並びに、同じ要件の同じ条件に属する命題の一覧を付けたもの。 -/
def withGroups (xs : List Recorded) : List Recorded :=
  xs.map fun x =>
    let own := xs.filter fun y => y.requirement == x.requirement && y.condition == x.condition
    { x with group := own.map fun y => (y.id, y.kind) }

/-- 意味: 保存した結果の文書の内容（`Saved.Document.content`）に記録された、命題と命題の無い条件。報告と同じ
項目（`propositions`、`normalExecution`、`unformalizedConditions`）から読む。 -/
def recordedIn (content : Json) : RecordedSystem :=
  let items (k : String) := ((content.get? k).bind Json.items?).getD []
  let run := match content.get? "normalExecution" with
    | none | some .null => []
    | some x => [recordedOne true x]
  let ps := (items "propositions").map (recordedOne false) ++ run
  let us := (items "unformalizedConditions").map fun c => do
    pure (← c.getStr? "requirement", ← c.getStr? "condition", ← c.getStr? "text")
  { propositions := withGroups (ps.filterMap id)
    unformalized := us.filterMap id
    readable := ps.all (·.isSome) && us.all (·.isSome)
    uses := [Use.used, .unused, .undetermined].flatMap fun u =>
      ((((content.get? "assumptions").bind (·.get? u.name)).bind refsIn).getD []).map (·, u)
    contracts := (Saved.contractsIn content).getD [] }

/-! ## The record of one requirement, from the saved result alone -/

/-- 意味: 保存した結果が条件 1 つについて記録した内容。そのときの条件の名前と文、状況、命題ごとの記録。 -/
structure RecordedCondition where
  label : String
  words : String
  state : State
  propositions : List Recorded
  deriving Repr

/-- 意味: 保存した結果が要件 1 つについて記録した内容。識別子、状況、条件の状況ごとの数、条件ごとの記録。 -/
structure RecordedRequirement where
  id : String
  state : State
  breakdown : Breakdown
  conditions : List RecordedCondition
  deriving Repr

/-- 意味: 要件 `id` についての、命題の記録と、命題の無い条件の記録。 -/
def recordsOf (rec : RecordedSystem) (id : String) : List Recorded × List (String × String × String) :=
  (rec.propositions.filter (·.requirement == id), rec.unformalized.filter (·.1 == id))

/-- **What a saved result recorded about one requirement**, from the records of that requirement
alone: its conditions in their recorded order with their recorded words, and the states the rules
give for the recorded results. `none`: the labels of the conditions are not those of positions 1 to n.
The present requirement system is no argument: this says what was, never what is.

意味: 保存した結果が要件 1 つについて記録した内容。その要件の記録だけから作る。条件は、記録された順に、
記録された文とともに並べ、状況は、記録された結果に集約の規則を当てたものである。条件の名前が、位置 1 から順に
そろっていなければ「なし」。現在の要件体系は使わない。 -/
def recordedRequirement (rec : RecordedSystem) (id : String) : Option RecordedRequirement :=
  let (ps, us) := recordsOf rec id
  let labels := (ps.map (·.condition) ++ us.map (·.2.1)).eraseDups
  let order := (List.range labels.length).map (Spec.conditionLabel id)
  if labels = [] || order.any (!labels.contains ·) then none
  else
    let cs := order.map fun l => (l, ps.filter (·.condition == l))
    let vs := cs.map (·.2.map (·.result))
    some
      { id, state := requirementStatus vs, breakdown := breakdown vs
        conditions := cs.map fun (l, qs) =>
          { label := l, state := conditionStatus (qs.map (·.result)), propositions := qs
            words := (qs.filterMap (·.words) ++ (us.filter (·.2.1 == l)).map (·.2.2)).headD "" } }

/-- 意味: 保存した結果が記録した要件ごとの内容。通常に終わらなかった実行と、読めない記録がある文書からは作らない。 -/
def recordedRequirements (kind : RunKind) (rec : RecordedSystem) : List RecordedRequirement :=
  if kind = .normal ∧ rec.readable = true then
    ((rec.propositions.map (·.requirement) ++ rec.unformalized.map (·.1)).eraseDups).filterMap
      (recordedRequirement rec)
  else []

/-- 題名: 要件 1 つの過去の記録は、その要件について記録されたことだけで決まり、ほかの要件が変わっても失われない

**The record of a requirement depends on the records of that requirement only**: two saved results
that record the same about it give the same, whatever they record about others, and the present
requirement system is not asked at all. So a change of one statement never hides what was recorded
about the other requirements.

**2 つの保存結果が、ある要件について同じことを記録していれば、その要件の過去の記録として示す内容は同じである。**
ほかの要件の記録にも、現在の要件体系にもよらない。

変数:
* `a` — 保存した結果の記録
* `b` — もう 1 つの保存した結果の記録。例: ほかの要件の命題だけが違うもの
* `id` — 要件の識別子 -/
theorem recordedRequirement_own (a b : RecordedSystem) (id : String)
    (h : recordsOf a id = recordsOf b id) : recordedRequirement a id = recordedRequirement b id := by
  simp only [recordedRequirement, h]

/-- 題名: 要件の過去の記録が示す命題と結果は、どれも、保存した結果がその要件について記録したものである

**Nothing is added to a record**: every proposition shown in the record of a requirement is a record
of the saved result about that requirement, with its result, and the state of the requirement is the
rule applied to those results.

**過去の記録として示す命題と結果は、どれも、保存した結果がその要件について記録したものである。** 要件の状況は、
それらの結果に集約の規則（`requirementStatus`）を当てたものである。

変数:
* `rec` — 保存した結果の記録
* `id` — 要件の識別子
* `x` — その要件の過去の記録 -/
theorem recordedRequirement_records (rec : RecordedSystem) (id : String) (x : RecordedRequirement)
    (h : recordedRequirement rec id = some x) :
    x.state = requirementStatus (x.conditions.map (·.propositions.map (·.result))) ∧
      ∀ c ∈ x.conditions, ∀ p ∈ c.propositions, p ∈ rec.propositions ∧ p.requirement = id := by
  simp only [recordedRequirement] at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h
    subst h
    refine ⟨by simp [Function.comp_def], ?_⟩
    intro c hc p hp
    simp only [List.map_map, List.mem_map] at hc
    obtain ⟨l, _, rfl⟩ := hc
    have hm := (List.mem_filter.1 hp).1
    simp only [recordsOf, List.mem_filter, beq_iff_eq] at hm
    exact hm

/-- **The class the saved run gave an assumption**, found by its name and its identification
(digest) together; none when the report lists it in no class.

意味: 保存した実行が前提（名前と識別値の組）を分けた分類。名前と識別値の両方が等しい項目から取る。
報告のどの分類にも無ければ「なし」。 -/
def assumptionUse (rec : RecordedSystem) (a : String × String) : Option Use :=
  (rec.uses.find? (·.1 == a)).map (·.2)

/-- **The premises of a present proposition with the class the saved run gave each**: the common
assumptions of the system and the individual ones of the proposition, in that order (the order
in which the catalog lists them with the proposition), each with its present name and the class
recorded for the same name and identification.

意味: 現在の命題の前提（要件体系の共通の前提、命題の個別の前提の順。カタログが命題と並べる順）ごとの、
現在の名前と、名前と識別値が同じ前提に保存した実行が与えた分類。 -/
def premisesUse (rec : RecordedSystem) (ref : Lean.Name → String × String) (s : Spec.System)
    (p : Spec.Proposition) : List (String × Option Use) :=
  ((s.commonAssumptions ++ p.assumptions).map ref).map fun a => (a.1, assumptionUse rec a)

/-- 題名: 命題の前提の分類は、現在の前提と同じ順に並び、それぞれ、名前と識別値が現在の前提と等しい記録から取ったものである

**The classes of the premises of a proposition are given in the order of its present premises,
and each comes from a record of the saved run whose name and identification equal those of
that premise.** The catalog finds the class of a premise by its position alone.

**命題の前提の分類は、現在の前提（共通の前提、個別の前提）と同じ順に並ぶ。** それぞれの分類は、名前と
識別値が、その前提の現在の名前と識別値と等しい、保存した実行の記録から取ったものである。

変数:
* `rec` — 保存した結果の記録
* `ref` — 名前から識別を求める対応
* `s` — 現在の要件体系
* `p` — 命題 -/
theorem premisesUse_recorded (rec : RecordedSystem) (ref : Lean.Name → String × String)
    (s : Spec.System) (p : Spec.Proposition) :
    (premisesUse rec ref s p).map (·.1) = (s.commonAssumptions ++ p.assumptions).map (fun a => (ref a).1) ∧
      ∀ a ∈ s.commonAssumptions ++ p.assumptions, ∀ u, assumptionUse rec (ref a) = some u →
        (ref a, u) ∈ rec.uses := by
  refine ⟨by simp [premisesUse, Function.comp_def], fun a _ u h => ?_⟩
  unfold assumptionUse at h
  cases hf : rec.uses.find? (·.1 == ref a) with
  | none => simp [hf] at h
  | some x =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have hx := List.find?_some hf
    simp only [beq_iff_eq] at hx
    have hm := List.mem_of_find?_eq_some hf
    rw [← hx, ← h]; exact hm

/-- 意味: 保存した結果に記録された、実行の終わり方。終了コード（`exit`）と理由のコード（`reason.code`）から。
読めなければ「分からない終わり方」。 -/
def runKindIn (content : Json) : RunKind :=
  match (content.get? "exit").bind fun
      | .num t => t.toNat?
      | _ => none with
  | some e => runKind e (((content.get? "reason").bind (·.getStr? "code")).getD "")
  | none => .unknownExit

/-! ## Provenance, a separate axis: what was compared -/

/-- What each identification is about, in a few words. -/
def kindShort : Saved.Kind → String
  | .configuration => "the framework, SQL dialect and execution engine"
  | .otherFiles => "the files of the Lean project that are not Lean sources"
  | .specification => "the requirements (the specification)"
  | .schemas => "the declared schemas of the input tables"
  | .contracts => "the declared contracts of external processing"
  | .implementation => "the implementation (the compiled SQL of the target and its dependencies)"
  | .proofs => "the proofs"
  | .projectSemantics => "the Flowtract semantics the project is built against"
  | .toolSemantics => "the Flowtract semantics of the tool"
  | .acceptance => "the rules by which the tool accepts a proof (another version of Flowtract, or a version that did not record them)"
  | .analyzer => "the GoogleSQL analyzer"
  | .statements => "the statements of what a verification trusts (another version of Flowtract)"

/-- 意味: 種類の一覧を、読点で区切った文にしたもの。 -/
def kindsText (ks : List Saved.Kind) : String := ", ".intercalate (ks.map kindShort)

/-- **Whether the kinds `ks` are all that differs**: these differ, and every other identification is there on both sides and equal.

意味: 違うのが、挙げた種類だけか（挙げた種類はどれも違い、ほかの識別は、すべて両方にあり、等しい）。 -/
def onlyDiffer (ks : List Saved.Kind) (saved current : Saved.Identities) : Bool :=
  Saved.Kind.all.all fun k => Saved.compare (saved k) (current k) == if k ∈ ks then .different else .equal

/-- Whether the trust statements are all that differs. Then the object is the same.

意味: 違うのが、検証が信頼しているものの文だけか。 -/
def onlyStatementsDiffer (saved current : Saved.Identities) : Bool := onlyDiffer [.statements] saved current

/-- Whether the rules of acceptance differ and besides them at most the trust statements. Then the object is the same, and the
version that saved the result accepted proofs by other rules.

意味: 違うのが、証明を受理する規則だけか、それと、検証が信頼しているものの文だけか。 -/
def onlyRulesDiffer (saved current : Saved.Identities) : Bool :=
  onlyDiffer [.acceptance] saved current || onlyDiffer [.acceptance, .statements] saved current

/-- **The short text of provenance**: what a saved result has to do with the present object. It says
no more than the comparison did (`Saved.correspondence`); which identifications differ or could not
be compared is in `provenanceDetail`. A result that does not correspond is never shown as the state
of the present object (`presentKnown`, `targetJson`).

意味: 保存した結果と現在の対象との照合結果を言う短い文。違いと照合不能を区別する。違った識別などの詳細は
`provenanceDetail` に分ける。 -/
def provenanceText (saved current : Saved.Identities) : String :=
  match Saved.correspondence saved current with
  | .corresponds => "This result matches the present object. Nothing was verified again."
  | .needsReverification =>
    if onlyStatementsDiffer saved current then "Re-verification is needed. The saved result is about the present object, but its statements of the limits of a verification differ from those of this version."
    else if onlyRulesDiffer saved current then "Re-verification is needed. The saved result is about the present object, but the rules by which Flowtract accepted its proofs, or their program code, differ from those of this version."
    else "Re-verification is needed. The saved verification result does not match the present object."
  | .cannotBeConfirmed => "Whether the verification result is valid cannot be confirmed. Information needed to compare it with the present object is missing."

/-- **The detail of provenance**: the identifications that differ and those that could not be
compared, by name; empty when every identification is equal. Nothing was verified again, and a
difference is not said to be a change in either direction.

意味: 来歴の詳細。違った識別と、比べられなかった識別の名前。すべて等しければ空。違いを、どちらが新しいかの
変更としては言わない。 -/
def provenanceDetail (saved current : Saved.Identities) : String :=
  let differ := Saved.Kind.all.filter fun k => Saved.compare (saved k) (current k) == .different
  let missing := Saved.Kind.all.filter fun k => Saved.compare (saved k) (current k) == .missing
  (if differ = [] then "" else "Different: " ++ kindsText differ ++ ".") ++
    (if differ = [] ∨ missing = [] then "" else " ") ++
    (if missing = [] then "" else "Not compared (an identification is missing): " ++ kindsText missing ++ ".")

/-- 意味: 識別の種類ごとの、何を識別するかの短い日本語（`kindShort` と同じ内容）。 -/
def kindShortJa : Saved.Kind → String
  | .configuration => "フレームワーク・SQL の方言・実行エンジン"
  | .otherFiles => "Lean のプロジェクトの、Lean のソースでないファイル"
  | .specification => "要件（仕様）"
  | .schemas => "入力テーブルの宣言されたスキーマ"
  | .contracts => "外部の処理の、宣言された契約"
  | .implementation => "実装（対象と依存のコンパイル済みの SQL）"
  | .proofs => "証明"
  | .projectSemantics => "プロジェクトがビルドされた Flowtract の意味論"
  | .toolSemantics => "ツールの Flowtract の意味論"
  | .acceptance => "ツールが証明を受理する規則（Flowtract の版による。記録しない版もある）"
  | .analyzer => "GoogleSQL の解析器"
  | .statements => "検証が信頼しているものの文（Flowtract の版による）"

/-- 意味: 識別の種類の一覧を、読点で区切った日本語の文にしたもの。 -/
def kindsTextJa (ks : List Saved.Kind) : String := "、".intercalate (ks.map kindShortJa)

/-- 意味: 来歴の短い文（`provenanceText`）の日本語。画面は、これを先に示す。 -/
def provenanceTextJa (saved current : Saved.Identities) : String :=
  match Saved.correspondence saved current with
  | .corresponds => "保存された検証結果は、現在の検証対象と一致します。検証をやり直したものではありません。"
  | .needsReverification =>
    if onlyStatementsDiffer saved current then "再検証が必要です。検証対象は一致しますが、検証の限界について、保存された結果にある文と、この版の文が違います。"
    else if onlyRulesDiffer saved current then "再検証が必要です。検証対象は一致しますが、証明を受理する規則か、そのプログラムのコードが、保存された結果とこの版とで違います。"
    else "再検証が必要です。保存された検証結果は、現在の検証対象と一致しません。"
  | .cannotBeConfirmed => "検証結果の有効性を確認できません。現在の検証対象との照合に必要な情報が不足しています。"

/-- 意味: 来歴の詳細（`provenanceDetail`）の日本語。画面は、折りたたんで示す。 -/
def provenanceDetailJa (saved current : Saved.Identities) : String :=
  let differ := Saved.Kind.all.filter fun k => Saved.compare (saved k) (current k) == .different
  let missing := Saved.Kind.all.filter fun k => Saved.compare (saved k) (current k) == .missing
  (if differ = [] then "" else "違うもの: " ++ kindsTextJa differ ++ "。") ++
    (if missing = [] then "" else "比べられなかったもの: " ++ kindsTextJa missing ++ "。")

/-! ## As the catalog carries it -/

/-- **The states of one target as the catalog computes them**: the target, how its saved
result compares with the present object, and the states (or why there are none).

意味: 対象 1 つの、カタログが求めた内容。対象、保存した結果と現在の対象との照合結果、証明状況（無ければその理由）。 -/
structure TargetStates where
  target : String
  correspondence : Saved.Correspondence
  states : States

/-- **The requirement states that count as present states**: only those of targets whose saved
result corresponds to the present object. The goal counts, the requirement list and the side
navigation take states from here and from nowhere else.

意味: 現在の状況として数える要件の状況。保存した結果が現在の対象と一致する対象のものだけ。目的ごとの数、
要件一覧、サイドの表示は、ここからだけ状況を取る。 -/
def presentKnown (ts : List TargetStates) : List (String × RequirementState) :=
  ts.flatMap fun t =>
    if t.correspondence = .corresponds then
      match t.states with
      | .states rs _ => rs.map (t.target, ·)
      | _ => []
    else []

/-- 題名: 現在の状況として数える要件の状況は、保存した結果が現在の対象と一致する対象のものだけである

**Only a saved result that corresponds to the present object gives present states.**

**現在の状況として数える要件の状況は、保存した結果が現在の対象と一致する（比べた識別がすべて等しい）対象の
ものだけである。** 再検証が必要な結果、一致を確認できない結果の状況は、ここに入らない。

変数:
* `ts` — 対象ごとの内容
* `tg` — 対象
* `x` — 要件の状況 -/
theorem presentKnown_corresponds (ts : List TargetStates) (tg : String) (x : RequirementState)
    (h : (tg, x) ∈ presentKnown ts) :
    ∃ t ∈ ts, t.target = tg ∧ t.correspondence = .corresponds ∧
      ∃ rs n, t.states = .states rs n ∧ x ∈ rs := by
  simp only [presentKnown, List.mem_flatMap] at h
  obtain ⟨t, ht, hm⟩ := h
  by_cases hc : t.correspondence = .corresponds
  · simp only [hc, ite_true] at hm
    cases hs : t.states with
    | states rs n =>
      rw [hs] at hm
      simp only [List.mem_map, Prod.mk.injEq] at hm
      obtain ⟨y, hy, rfl, rfl⟩ := hm
      exact ⟨t, ht, rfl, hc, rs, n, hs, hy⟩
    | abnormal _ => rw [hs] at hm; cases hm
    | incomplete _ => rw [hs] at hm; cases hm
  · simp [hc] at hm

/-- 意味: 状況の分かった要件（対象と識別子）の、条件ごとの状況を含む記録。 -/
def stateOf (known : List (String × RequirementState)) (r : Catalog.ItemRef) :
    Option RequirementState :=
  (known.find? fun (t, x) => t == r.target && x.id == r.id).map (·.2)

/-- 題名: 目的ごとの数で要件に状況があるのは、その対象の保存した結果が現在の対象と一致するときだけである

**A goal count never takes a state from a saved result that does not correspond.** A
requirement below a goal has a state only when the saved result of its target corresponds to
the present object; otherwise its conditions are counted only as formalized or not (`marksOf`).

**目的ごとの数は、現在の対象と一致しない保存結果から状況を取らない。** 目的の下の要件に状況があるのは、
その対象の保存結果が現在の対象と一致するときだけで、そうでなければ、条件を、形式化済みか未形式化かだけで
数える。

変数:
* `ts` — 対象ごとの内容
* `r` — 要件の参照
* `st` — 求めた状況 -/
theorem stateOf_present (ts : List TargetStates) (r : Catalog.ItemRef) (st : RequirementState)
    (h : stateOf (presentKnown ts) r = some st) :
    ∃ t ∈ ts, t.target = r.target ∧ t.correspondence = .corresponds := by
  unfold stateOf at h
  cases hf : (presentKnown ts).find? (fun (t, x) => t == r.target && x.id == r.id) with
  | none => simp [hf] at h
  | some p =>
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    obtain ⟨tg, x⟩ := p
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨t, ht, htg, hc, _⟩ := presentKnown_corresponds ts tg x hm
    exact ⟨t, ht, htg.trans hp.1, hc⟩

/-- **The marks of the conditions of a requirement**: from its present state if it has one,
otherwise only whether each condition has a proposition (`formal`, in the order of the
conditions). A proved condition whose proof rests on contracts of external processing has a mark of its own.

意味: 要件の条件ごとの印。現在の対象についての状況があればそれから、無ければ、形式命題があるかどうか
だけから決める。外部の処理の契約を前提とする証明済みの条件には、別の印を付ける。 -/
def marksOf (formal : List Bool) : Option RequirementState → List Mark
  | some x => x.conditions.map fun c => if x.contracts = [] then .of c.state else (Mark.of c.state).under
  | none => formal.map .ofFormal

private theorem foldl_formal (ms : List Mark) (b : GoalBreakdown)
    (h : ∀ m ∈ ms, m = .formalized ∨ m = .unformalized) :
    (ms.foldl .add b).proved = b.proved ∧ (ms.foldl .add b).notProved = b.notProved ∧
      (ms.foldl .add b).counterexample = b.counterexample := by
  induction ms generalizing b with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons m ms ih =>
    obtain ⟨h1, h2, h3⟩ := ih (b.add m) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases h m List.mem_cons_self with rfl | rfl <;>
      exact ⟨h1.trans rfl, h2.trans rfl, h3.trans rfl⟩

/-- 題名: 現在の対象についての検証結果が無ければ、目的ごとの数に、証明済み・未証明・反例ありの条件は現れない

**Without a present result no state of proof is counted.** If no requirement below a goal has
a state taken from a saved result that corresponds (`stateOf`), the count holds no proved, no
unproved and no refuted condition: only conditions that are formalized and conditions that are
not.

**下の要件のどれにも、現在の対象と一致する保存結果による状況が無ければ、証明済み・未証明・反例ありの条件の
数は、どれも 0 である。** 検証していない条件を「未証明」と数えることは無い。

変数:
* `known` — 状況の分かった要件
* `formal` — 要件ごとの、条件に形式命題があるかどうかの並び
* `refs` — 目的の下にある要件の参照 -/
theorem goalBreakdown_unknown (known : List (String × RequirementState))
    (formal : Catalog.ItemRef → List Bool) (refs : List Catalog.ItemRef)
    (h : ∀ r ∈ refs, stateOf known r = none) :
    let b := goalBreakdown (fun r => marksOf (formal r) (stateOf known r)) refs
    b.proved = 0 ∧ b.notProved = 0 ∧ b.counterexample = 0 := by
  apply foldl_formal
  intro m hm
  obtain ⟨r, hr, hm⟩ := List.mem_flatMap.1 hm
  rw [h r (List.mem_eraseDups.1 hr)] at hm
  obtain ⟨f, _, rfl⟩ := List.mem_map.1 hm
  cases f <;> simp [Mark.ofFormal]

private theorem foldl_under (ms : List Mark) (b : GoalBreakdown) (h : .proved ∉ ms) :
    (ms.foldl .add b).proved + b.underContracts = b.proved + (ms.foldl .add b).underContracts := by
  induction ms generalizing b with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.mem_cons, not_or] at h
    have h1 := ih (b.add m) h.2
    rw [List.foldl_cons]
    cases m <;> first | exact absurd rfl h.1 | (simp only [GoalBreakdown.add] at h1 ⊢; omega)

/-- 題名: 下の要件の状況がどれも外部の処理の契約を前提とするなら、証明済みと数える条件は、すべて「契約を前提とする」とも数えられる

**No proved condition that rests on a contract is counted as one that does not.**

変数:
* `known` — 状況の分かった要件
* `formal` — 要件ごとの、条件に形式命題があるかどうかの並び
* `refs` — 目的の下にある要件の参照 -/
theorem goalBreakdown_contracts (known : List (String × RequirementState))
    (formal : Catalog.ItemRef → List Bool) (refs : List Catalog.ItemRef)
    (h : ∀ r ∈ refs, ∀ x, stateOf known r = some x → x.contracts ≠ []) :
    let b := goalBreakdown (fun r => marksOf (formal r) (stateOf known r)) refs
    b.underContracts = b.proved := by
  dsimp only; unfold goalBreakdown countMarks
  refine ((foldl_under _ {} fun hm => ?_).trans (Nat.zero_add _)).symm
  obtain ⟨r, hr, hm⟩ := List.mem_flatMap.1 hm
  cases hs : stateOf known r with
  | none =>
    rw [hs] at hm
    obtain ⟨f, _, hf⟩ := List.mem_map.1 hm
    cases f <;> simp [Mark.ofFormal] at hf
  | some x =>
    rw [hs] at hm
    obtain ⟨c, _, hc⟩ := List.mem_map.1 hm
    simp only [h r (List.mem_eraseDups.1 hr) x hs, ite_false] at hc
    cases hk : c.state <;> simp [hk, Mark.of, Mark.under] at hc

def breakdownJson (b : Breakdown) (contracts : List String) : Json :=
  .obj [("proved", nat b.proved), ("notProved", nat b.notProved),
    ("counterexample", nat b.counterexample), ("unformalized", nat b.unformalized),
    ("underContracts", nat (if contracts = [] then 0 else b.proved))]

def goalBreakdownJson (b : GoalBreakdown) : Json :=
  .obj [("proved", nat b.proved), ("notProved", nat b.notProved),
    ("counterexample", nat b.counterexample), ("unformalized", nat b.unformalized),
    ("formalized", nat b.formalized), ("underContracts", nat b.underContracts)]

def verdictJson : Option Verdict → Json
  | some v => .str v.name
  | none => .null

/-- 意味: 要件 1 つの状況のデータ。Flowtract が加えた要件（正常実行）かどうか（`addedByFlowtract`）を持つ。正常実行の結果を、要件ごとにも添える（事後条件の証明は、実行が成功した
ときについての主張なので、正常実行が証明されていないことを、要件の状況の隣に示せるように）。条件には、
要件の中の位置（1 から数える。`index`）を、命題には、条件の中の位置（`position`）を添える。カタログは
条件と命題を同じ順に並べる（`requirementState_conditions`）ので、表示はこの位置で状況を引き、名前で照合
しない。状況を持つどの記録にも、その状況が前提とする外部の処理の契約の名前（`contracts`）を添える。 -/
def requirementJson (target : String) (normal : Option Verdict) (uses : Spec.Proposition → Json)
    (r : RequirementState) : Json :=
  .obj [("key", strs [target, r.id]), ("status", .str r.state.name),
    ("addedByFlowtract", .bool (r.id == Spec.normalExecutionId)),
    ("normalExecution", verdictJson normal),
    ("breakdown", breakdownJson r.breakdown r.contracts), ("contracts", strs r.contracts),
    ("conditions", .arr (r.conditions.zipIdx.map fun (c, k) =>
      .obj [("condition", .str c.label), ("index", nat (k + 1)), ("status", .str c.state.name), ("contracts", strs r.contracts),
        ("propositions", .arr (c.propositions.zipIdx.map fun ((p, v), j) =>
          .obj [("id", .str p.id), ("position", nat (j + 1)), ("kind", .str (Verify.kindName p.kind)),
            ("statement", if r.id == Spec.normalExecutionId then .null else .str p.statement.toString),
            ("status", .str v.name), ("contracts", strs r.contracts),
            ("assumptions", uses p)]))]))]

/-- 意味: 要件 1 つの過去の記録のデータ。形は現在の状況（`requirementJson`）と同じで、条件に、記録された文
（`text`。Flowtract が加えた正常実行の条件には、保存した報告の英語の文ではなく、同じ条件の日本語の文）が付く。
前提の分類は付けない。 -/
def recordedJson (target : String) (contracts : List String) (r : RecordedRequirement) : Json :=
  .obj [("key", strs [target, r.id]), ("status", .str r.state.name),
    ("addedByFlowtract", .bool (r.id == Spec.normalExecutionId)),
    ("breakdown", breakdownJson r.breakdown contracts), ("contracts", strs contracts),
    ("conditions", .arr (r.conditions.zipIdx.map fun (c, k) =>
      .obj [("condition", .str c.label), ("text", .str (if r.id == Spec.normalExecutionId then Spec.commonConditionText else c.words)), ("index", nat (k + 1)),
        ("status", .str c.state.name), ("contracts", strs contracts),
        ("propositions", .arr (c.propositions.zipIdx.map fun (p, j) =>
          .obj [("id", .str p.id), ("position", nat (j + 1)), ("kind", .str p.kind),
            ("status", .str p.result.name), ("contracts", strs contracts)]))]))]

/-- 意味: 命題の前提ごとの分類のデータ（`premisesUse`。前提の名前と、分類の名前、分類が無ければ null）。 -/
def premisesUseJson (rec : RecordedSystem) (ref : Lean.Name → String × String) (s : Spec.System)
    (p : Spec.Proposition) : Json :=
  .arr ((premisesUse rec ref s p).map fun (n, u) =>
    .obj [("name", .str n), ("use", match u with | some u => .str u.name | none => .null)])

/-- 意味: 証明状況のデータ（要件ごとの状況と正常実行の結果）。命題ごとに、前提の分類（`uses`）を添える。 -/
def statesJson (target : String) (uses : Spec.Proposition → Json) (st : States) : List Json × Json :=
  match st with
  | .states rs n => (rs.map (requirementJson target n uses), verdictJson n)
  | _ => ([], .null)

/-! ## The one sentence of a result -/

/-- **What the overview says first about one target.** `allProved`: every condition that is
formalized is proved, normal execution included; the conditions that are not formalized are
counted beside it.

意味: 対象 1 つについて、概要で最初に示す結論。 -/
inductive Headline where
  | columnsDiffer
  | allProved
  | notProved
  | counterexample
  | nothingFormalized
  | abnormal (kind : RunKind)
  | incomplete
  | needsReverification
  | cannotBeConfirmed
  deriving DecidableEq, Repr

/-- 意味: 要件の状況の並びに現れる、命題ごとの結果。 -/
def verdictsIn (rs : List RequirementState) : List Verdict :=
  rs.flatMap fun r => r.conditions.flatMap fun c => c.propositions.map (·.2)

/-- 意味: 保存した実行が記録する、出力の列の違い。違いが無い（`agree`）、違いがある（`differ`）、型か数が違い、
そのために入力の不備として終わった（`endedRun`）。 -/
inductive ColumnsState where
  | agree
  | differ
  | endedRun
  deriving DecidableEq, Repr

/-- **The first sentence about a target**, from how its saved result compares with the present
object, whether the saved run established its verification, whether the output columns of the SQL
differ from the stated ones, and the states. A run that did not end in the ordinary way is said first; after
that a difference of the output columns. A run that ended for unusable input is headed by the difference only
where the difference is what ended it: columns of another type or number.

意味: 保存した結果と現在の対象との照合結果、保存した実行が成立したかどうか、SQL の出力の列の違い、証明状況から、最初に示す結論を決める。現在の対象と一致しない結果からは、証明についての結論を作らない。
矛盾する証拠、中断、処理の失敗などで終わった実行は、まずそのことを示す。出力の列の違いは、その次に、ほかの結論より先に
示す。入力の不備で終わった実行では、型か数の違いがその原因であるときだけ、列の違いを示す。 -/
def headline (c : Saved.Correspondence) (established : Bool) (columns : ColumnsState) : States → Headline
  | st => match c with
    | .needsReverification => .needsReverification
    | .cannotBeConfirmed => .cannotBeConfirmed
    | .corresponds => match st with
      | .abnormal k => if columns = .endedRun ∧ k = .invalidInput then .columnsDiffer else .abnormal k
      | .incomplete _ => if columns = .agree then .incomplete else .columnsDiffer
      | .states rs _ =>
        if columns ≠ .agree then .columnsDiffer
        else if verdictsIn (rs.filter (·.id != Spec.normalExecutionId)) = [] then .nothingFormalized
        else if .counterexample ∈ verdictsIn rs then .counterexample
        else if established ∧ ∀ v ∈ verdictsIn rs, v = .proved then .allProved
        else .notProved

/-- 題名: 「形式化されたすべての条件を証明済み」と示すのは、現在の対象についての成立した検証結果で、すべての命題が証明済みのときだけである

**The overview says that every formalized condition is proved only when that is so**: the saved
result corresponds to the present object, its run established the verification, the author
formalized at least one condition, and every proposition of every requirement — that of normal
execution, which Flowtract adds, among them — is recorded as proved.

**「形式化されたすべての条件を証明済み」と示すなら、保存した結果は現在の対象と一致し、その実行で検証は成立し、
作成者の要件に命題が 1 つ以上あり、正常実行を含むどの要件のどの命題も証明済みである。**

変数:
* `c` — 保存した結果と現在の対象との照合結果
* `established` — 保存した実行で検証が成立したか
* `columns` — 保存した実行が記録する、出力の列の違い
* `st` — 証明状況 -/
theorem headline_allProved (c : Saved.Correspondence) (established : Bool) (columns : ColumnsState) (st : States)
    (h : headline c established columns st = .allProved) :
    c = .corresponds ∧ established = true ∧ columns = .agree ∧ ∃ rs n, st = .states rs n ∧
      verdictsIn (rs.filter (·.id != Spec.normalExecutionId)) ≠ [] ∧
      ∀ v ∈ verdictsIn rs, v = .proved := by
  unfold headline at h
  cases c <;> simp only [reduceCtorEq] at h
  cases st with
  | abnormal k => simp only at h; split at h <;> cases h
  | incomplete w => simp only at h; split at h <;> cases h
  | states rs n =>
    by_cases hc : columns = .agree
    case neg => simp [hc] at h
    subst hc
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i hne
      split at h
      · cases h
      · split at h
        · rename_i hp
          exact ⟨rfl, hp.1, rfl, rs, n, rfl, hne, hp.2⟩
        · cases h

/-- 題名: 通常でない終わり方をした実行は、出力の列の型か数の違いがその原因でなければ、まずその終わり方を示す

**An anomaly is never hidden behind a difference of the output columns**: the first sentence about a corresponding
result whose run did not end in the ordinary way is that end — except where columns of another type or number are
what ended it.

変数:
* `established` — 保存した実行で検証が成立したか
* `columns` — 保存した実行が記録する、出力の列の違い
* `k` — 実行の終わり方。例: 証拠が互いに矛盾している -/
theorem headline_abnormal (established : Bool) (columns : ColumnsState) (k : RunKind)
    (h : columns = .endedRun → k ≠ .invalidInput) :
    headline .corresponds established columns (.abnormal k) = .abnormal k := by
  simp only [headline, ite_eq_right_iff, and_imp]
  exact fun h1 h2 => absurd h2 (h h1)

def RunKind.headlineJa : RunKind → String
  | .normal => "検証は終わっています"
  | .usage => "検証は行われていません（コマンドの指定の誤り）"
  | .invalidInput => "検証は行われていません（入力の不備）"
  | .unsupported => "検証できません（対応していない機能を使っています）"
  | .conflictingEvidence => "検証結果を判定できません（証拠が互いに矛盾しています）"
  | .interrupted => "検証は途中で中断しました（時間またはメモリの上限）"
  | .technicalAnomaly => "検証は処理の失敗で終わりました"
  | .unknownExit => "検証の終わり方が分かりません"

/-- 意味: 最初に示す結論の名前（データの中の語）。 -/
def Headline.name : Headline → String
  | .columnsDiffer => "columnsDiffer" | .allProved => "allProved" | .notProved => "notProved" | .counterexample => "counterexample"
  | .nothingFormalized => "nothingFormalized" | .abnormal _ => "abnormal" | .incomplete => "incomplete"
  | .needsReverification => "needsReverification" | .cannotBeConfirmed => "cannotBeConfirmed"

/-- 意味: 最初に示す結論の日本語の文。 -/
def Headline.textJa : Headline → String
  | .columnsDiffer => "SQL の出力の列が、仕様の述べる出力の列と一致しません"
  | .allProved => "形式化されたすべての条件を証明済み"
  | .notProved => "証明されていない条件があります"
  | .counterexample => "条件に反する反例があります"
  | .nothingFormalized => "形式化された条件が無く、何も検証していません"
  | .abnormal k => k.headlineJa
  | .incomplete => "証明状況を示せません（保存された検証結果の記録が、現在の要件と合いません）"
  | .needsReverification => "再検証が必要です。保存された検証結果は、現在の検証対象と一致しません。"
  | .cannotBeConfirmed => "検証結果の有効性を確認できません。現在の検証対象との照合に必要な情報が不足しています。"

/-- **The headline with the contracts the saved results rest on.** "All proved" is never said without them.

意味: 最初に示す結論の文に、結果が頼る外部の処理の契約を添えたもの。すべて証明済みという結論を、契約に頼るときに無条件の
ものとしては言わない。ほかの結論は変わらない。 -/
def Headline.textWith (contracts : List String) : Headline → String
  | .allProved =>
    if contracts = [] then Headline.allProved.textJa
    else "形式化されたすべての条件を、外部の処理の契約のもとで証明済み（契約: " ++ "、".intercalate contracts ++ "）"
  | h => h.textJa

/-- 意味: 保存した文書が記録する、検証が成立したかどうか（項目が無ければ、成立していない）。 -/
def establishedIn (content : Json) : Bool :=
  match content.get? "established" with
  | some (.bool b) => b
  | _ => false

/-- 意味: 保存した文書が記録する、出力の列の違い。型か数の違いが実行を終わらせた（`endedRun`）と読むのは、
記録された理由が型の不一致（`types`）で、食い違いの中に型か数の違いがあるときだけである。 -/
def columnsIn (content : Json) : ColumnsState :=
  let type (d : Json) (side : String) := ((d.get? side).bind (·.get? "type")).bind (·.str?)
  match ((content.get? "outputColumns").bind (·.get? "differences")).bind (·.items?) with
  | some (d :: ds) =>
    if ((content.get? "reason").bind (·.get? "code")).bind (·.str?) = some (conditionName .types) ∧
        (d :: ds).any (fun d => type d "stated" != type d "sql") then .endedRun
    else .differ
  | _ => .agree

/-- 意味: 列 1 つの違いを記録した、終了の理由 `code` の文書の例。 -/
private def oneDifference (code stated sql : String) : Json :=
  .obj [("reason", .obj [("code", .str code)]), ("outputColumns", .obj [("differences", .arr [.obj
    [("stated", .obj [("name", .str "client_id"), ("type", .str stated)]),
      ("sql", .obj [("name", .str "customer_id"), ("type", .str sql)])]])])]

#guard columnsIn (oneDifference "types" "BOOL" "INT64") == .endedRun
-- only a name differs: another defect of the input ended the run
#guard columnsIn (oneDifference "types" "INT64" "INT64") == .differ
#guard headline .corresponds false (columnsIn (oneDifference "types" "INT64" "INT64")) (.abnormal .invalidInput)
  == .abnormal .invalidInput
#guard columnsIn (oneDifference "wellFormed" "BOOL" "INT64") == .differ
#guard columnsIn (.obj []) == .agree

/-- **The state of one target as the catalog carries it**: the states of proof (or why there
are none), the end of the saved run, and the provenance — members that are never merged. The
states are in `requirements` and `normalExecution` only when the saved result corresponds to
the present object; otherwise `requirements` is empty and what the saved run recorded about each
requirement is in `recorded` (`recordedRequirements`), so that no reader of the data takes it for
present states. `changes`: the propositions whose condition is not recorded as it is now
(`changesIn`), also of a result that corresponds.

意味: カタログのデータに入れる、対象 1 つの状況。証明状況（無ければその理由）、保存した実行の終わり方、
来歴（一致するかどうかと、何を比べたかの文）を、別々の項目として持つ。保存した結果が現在の対象と一致するときだけ、
状況を `requirements` と `normalExecution` に入れる。一致しないときは `requirements` を空にし、保存した実行が
要件ごとに記録した内容を `recorded` に入れる。属する条件の位置や文が記録と違う命題は、一致するときも
`changes` に入れる。 -/
def targetJson (file : String) (t : TargetStates) (saved current : Saved.Identities)
    (uses : Spec.Proposition → Json := fun _ => .arr []) (changes : List Change := [])
    (content : Json := .null) : Json :=
  let kind := match t.states with
    | .abnormal k => k
    | _ => .normal
  let (rs, n) := statesJson t.target uses t.states
  let present := t.correspondence = .corresponds
  let contracts := (Saved.contractsIn content).getD []
  let first := headline t.correspondence (establishedIn content) (columnsIn content) t.states
  .obj [("target", .str t.target), ("file", .str file),
    ("headline", .str first.name), ("headlineJa", .str (if first = .needsReverification then provenanceTextJa saved current else first.textWith contracts)),
    -- the contracts of external processing the saved results rest on
    ("contracts", strs contracts),
    -- the conditions of the author's requirements by mark; null without present states
    ("breakdown", if present then
        match t.states with
        | .states xs _ => goalBreakdownJson (countMarks
            ((xs.filter (·.id != Spec.normalExecutionId)).flatMap fun x => marksOf [] (some x)))
        | _ => .null
      else .null),
    ("run", .str kind.name), ("runText", .str kind.text), ("runTextJa", .str kind.textJa),
    ("correspondence", .str t.correspondence.name),
    ("provenanceText", .str (provenanceText saved current)),
    ("provenanceTextJa", .str (provenanceTextJa saved current)),
    ("provenanceDetail", .str (provenanceDetail saved current)),
    ("provenanceDetailJa", .str (provenanceDetailJa saved current)),
    ("changes", .arr (changes.map fun m => .obj [("id", .str m.id), ("kind", .str m.kind),
      ("change", .str m.what.name), ("textJa", .str m.what.textJa),
      ("recorded", .str m.recorded), ("recordedText", .str m.recordedWords),
      ("present", .str m.present), ("presentText", .str m.presentWords)])),
    ("incomplete", match t.states with
      | .incomplete why => .str why
      | _ => .null),
    ("normalExecution", if present then n else .null),
    -- which requirement of the catalog that is: there may be others that Flowtract adds
    ("normalExecutionOf", .str Spec.normalExecutionId),
    -- what has to be confirmed of the real environment, each fact once (of the saved run)
    ("modelConditions", ModelConditions.json content),
    ("requirements", .arr (if present then rs else [])),
    ("recorded", if present then .null else
      match recordedRequirements (runKindIn content) (recordedIn content) with
      | [] => .null
      | xs => .obj [("requirements", .arr (xs.map (recordedJson t.target contracts)))])]

/-- **A file that names an earlier or later version of the format**: it is one file that cannot be
used. Nothing is read from it but the target it names; it is listed with the reason, the target is
shown as not confirmed if no other file is about it, and the other results are shown.

意味: 別の版の形式で書かれたファイル 1 つ。使えないファイルとして、理由とともに示す。そこからは、書かれた対象の
名前だけを読む。 -/
structure Unusable where
  file : String
  target : Option String
  why : String

def Unusable.toJson (u : Unusable) : Json :=
  .obj [("file", .str u.file), ("target", match u.target with | some t => .str t | none => .null),
    ("text", .str u.why),
    ("textJa", .str "この版の Flowtract が読まない形式で保存された検証結果です。足りない情報は推測で補いません。flowtract verify --save-result で保存し直してください。")]

/-- 意味: 使えないファイルが名前を挙げた対象の状況。状況は無く、有効性は確認できない。 -/
def Unusable.states (u : Unusable) (target : String) : TargetStates :=
  ⟨target, .cannotBeConfirmed, .incomplete u.why⟩

/-- 題名: 使えないファイルの対象は、いつも「有効性を確認できない」とだけ示される

**A file of another format never gives a state of proof**: its target is headed as not confirmed and
adds nothing to the present states.

変数:
* `u` — 使えないファイル
* `target` — そのファイルが名前を挙げた対象 -/
theorem Unusable.states_nothing (u : Unusable) (target : String) (established : Bool) (columns : ColumnsState) :
    headline (u.states target).correspondence established columns (u.states target).states = .cannotBeConfirmed ∧
      presentKnown [u.states target] = [] := by
  constructor <;> rfl

/-- 意味: 要件体系の要件ごとの、条件に形式命題があるかどうかの並び（条件の順）。同じ対象と識別子の要件が
無ければ空。 -/
def formalOf (systems : List Spec.System) (r : Catalog.ItemRef) : List Bool :=
  (systems.filter (·.target == r.target)).flatMap fun s =>
    (s.requirements.filter (·.id == r.id)).flatMap fun q => q.conditions.map (!·.propositions.isEmpty)

/-- **The goals as the catalog carries them**: per goal the count of the conditions below it,
by mark, the states taken from corresponding saved results only (`stateOf_present`); no
state of the goal itself. `notCounted`: requirements below it that belong to no requirement
system of the verification; their conditions are not in the count, and the page says so.

意味: カタログのデータに入れる、目的・目標・手段ごとの、下にある条件の印ごとの数。状況は、現在の対象と
一致する保存結果からだけ取る。目的そのものの状況は持たない。検証の要件体系に無い要件は数に入れず、その
件数を別に持つ。 -/
def goalsJson (goals : List Catalog.Purpose) (systems : List Spec.System) (ts : List TargetStates) :
    Json :=
  .arr (goals.map fun g =>
    let refs := requirementsBelow goals g.id
    let known := presentKnown ts
    .obj [("id", .str g.id),
      ("notCounted", nat (refs.filter fun r => !systems.any fun s =>
        s.target == r.target && s.requirements.any (·.id == r.id)).length),
      ("breakdown", goalBreakdownJson
        (goalBreakdown (fun r => marksOf (formalOf systems r) (stateOf known r)) refs))])

/-- **The same counts without any saved result**, over the requirements the catalog lists: per
goal, and per requirement in the order listed, how many conditions have a proposition.

意味: 検証結果によらない、条件の数。目的・目標・手段ごとと、カタログに並ぶ要件ごとに、形式命題のある条件と
無い条件を数える。 -/
def formalCounts (goals : List Catalog.Purpose) (items : List Catalog.GeneralItem) : Json :=
  let marks (g : Catalog.GeneralItem) : List Mark := g.parts.map fun p => .ofFormal !p.statements.isEmpty
  .obj [("goals", .arr (goals.map fun g => .arr [.str g.id, goalBreakdownJson
      (goalBreakdown (fun r => (items.filter r.names).flatMap marks) (requirementsBelow goals g.id))])),
    ("requirements", .arr (items.map fun g => goalBreakdownJson (countMarks (marks g))))]

/-- **Why the requirements below the goals are not counted by state**, in English and in
Japanese: the constant of the purposes and goals (`[catalog] goals`) could not be read from the
compiled modules `docs --results` loaded (`why`). The catalog draws the tree from the same
constant; the counts are left out, and this text says so, rather than leaving them out silently.

意味: 目的・目標・手段ごとに、下の要件を状況ごとに数えなかった理由（英語と日本語）。目的と目標の定数を、
読み込んだコンパイル済みのモジュールから読めなかった。数は出さず、出さないことと理由を示す。 -/
def goalsUnreadText (constant why : String) : String × String :=
  ("The purposes and goals (" ++ constant ++ ") could not be read from the compiled modules of the project (" ++
    why ++ "): the conditions below them are not counted by state.",
   "目的と目標（" ++ constant ++ "）を、プロジェクトのコンパイル済みのモジュールから読めなかった（" ++ why ++
    "）。その下の条件は、状況ごとに数えていない。")

/-- **The goals of the catalog data and why they are not counted**: the counts by state of the
purposes and goals read (`goalsJson`), or, when the constant named could not be read, no counts
and the reason (`goalsUnreadText`). A project that names no constant has no goals and no reason.

意味: カタログのデータに入れる目的・目標の数と、数えなかったときの理由。定数を読めなければ、数は空で、
理由を添える。 -/
def goalsSection (constant : Option String) (goals : Except String (List Catalog.Purpose))
    (systems : List Spec.System) (ts : List TargetStates) : Json × Json :=
  match constant, goals with
  | none, _ => (goalsJson [] systems ts, .null)
  | some _, .ok gs => (goalsJson gs systems ts, .null)
  | some c, .error why =>
    let (en, ja) := goalsUnreadText c why
    (goalsJson [] systems ts, .obj [("text", .str en), ("textJa", .str ja)])

/-- The note that goes with every state of proof shown. -/
def note : String :=
  "States of proof come from saved verification results, as they recorded them; reading them verified nothing again. A state is given to a proposition only when the saved result records it with the same identifier, kind, requirement, condition, statement and assumptions as now, and to a requirement only when its propositions, grouped by their conditions, are the ones recorded. Only a saved result whose identifications all equal those of the present object gives present states; the results of any other saved result are shown only as the record of that run. A goal or purpose has no state of its own: only the count of the conditions below it, each once. How a saved run ended (normally, or with invalid input, an unsupported feature, conflicting evidence, an interruption, a failure, wrong use) and whether the result is about the present object are shown apart from the states."

end Flowtract.Verify.Status
