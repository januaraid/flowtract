import Flowtract.Verify.Saved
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
* **a goal or purpose** gets no state of its own: only the count of the requirements below
  it, by state, each requirement once however many means lead to it (`goalBreakdown`,
  `goalBreakdown_total`). Nothing here says that a goal or a purpose is achieved, and no
  definition has such a value.

Two further axes are kept apart and never folded into these states:

* **the kind of end of the saved run** (`RunKind`): only a run that ended with exit code 0
  or 1 has states of proof; a run that ended with invalid input (3), an unsupported feature
  (4), conflicting evidence, an interruption or another failure of processing (5) gives no
  state of proof at all (`statesOf_anomaly`), and the kind of its end is shown instead;
* **the provenance** of the saved result: whether it is about the present object
  (`Saved.Correspondence`), with a short text that names what was compared and which
  identifications differ or could not be compared (`provenanceText`). A saved result that
  does not correspond keeps its states: they are about the object it was made for, and the
  page must show them with this text.

A requirement whose propositions are not all in the saved result (the requirement system
was changed after the result was saved) gets no state either (`statesOf_incomplete`): a
proposition without a recorded result is never counted as proved or as not proved.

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

/-- **The state of proof of a condition or of a requirement.**

意味: 条件または要件の証明状況。証明済み、証明済み・未形式化あり（要件のみ）、未証明、反例あり、未形式化。 -/
inductive State where
  | proved
  | provedWithUnformalized
  | notProved
  | counterexample
  | unformalized
  deriving DecidableEq, Repr

def State.name : State → String
  | .proved => "proved"
  | .provedWithUnformalized => "provedWithUnformalized"
  | .notProved => "notProved"
  | .counterexample => "counterexample"
  | .unformalized => "unformalized"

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

/-- **A requirement is proved exactly when it has a proposition, no condition is without a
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

/-- **A requirement is proved with unformalized conditions exactly when it has a proposition,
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

/-- **A requirement has a counterexample exactly when one of its propositions has one.**

**要件が「反例あり」になるのは、その条件のどれかの命題に確認済みの反例があるとき、かつそのときに限る。**

変数:
* `cs` — 条件ごとの命題の結果の並び。例: [[反例あり], []] -/
theorem requirementStatus_counterexample_iff (cs : List (List Verdict)) :
    requirementStatus cs = .counterexample ↔ .counterexample ∈ cs.flatten := by
  unfold requirementStatus
  by_cases h1 : cs.flatten = [] <;> by_cases h2 : Verdict.counterexample ∈ cs.flatten <;>
    by_cases h3 : Verdict.notProved ∈ cs.flatten <;> by_cases h4 : ([] : List Verdict) ∈ cs <;>
    simp [h1, h2, h3, h4]

/-- **A requirement is not proved exactly when none of its propositions has a counterexample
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

/-- **A requirement is unformalized exactly when none of its conditions has a proposition.**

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

/-- **Every condition is counted once.**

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

/-- **The count of the requirements below a goal, by state.** `noState`: requirements whose
state is not known (no saved result for their target, a run that ended abnormally, or a
result that does not cover them). There is no value "achieved".

意味: 目的・目標・手段の下にある要件を、証明状況ごとに数えたもの。状況の分からない要件も数える。目的や
目標そのものの状況（達成されたかどうか）は、ここには無い。 -/
structure GoalBreakdown where
  proved : Nat := 0
  provedWithUnformalized : Nat := 0
  notProved : Nat := 0
  counterexample : Nat := 0
  unformalized : Nat := 0
  noState : Nat := 0
  deriving DecidableEq, Repr

def GoalBreakdown.add (b : GoalBreakdown) : Option State → GoalBreakdown
  | some .proved => { b with proved := b.proved + 1 }
  | some .provedWithUnformalized => { b with provedWithUnformalized := b.provedWithUnformalized + 1 }
  | some .notProved => { b with notProved := b.notProved + 1 }
  | some .counterexample => { b with counterexample := b.counterexample + 1 }
  | some .unformalized => { b with unformalized := b.unformalized + 1 }
  | none => { b with noState := b.noState + 1 }

def GoalBreakdown.total (b : GoalBreakdown) : Nat :=
  b.proved + b.provedWithUnformalized + b.notProved + b.counterexample + b.unformalized + b.noState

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
descendants refer to.

意味: 目的・目標・手段とその子孫が参照する要件。同じ要件は 1 度だけ。 -/
def requirementsBelow (goals : List Catalog.Purpose) (id : String) : List Catalog.ItemRef :=
  ((goals.filter fun g => (subtreeIds goals id).contains g.id).flatMap (·.requirements)).eraseDups

/-- **The count of the requirements below a goal, by state**, each requirement once.

意味: 目的・目標・手段の下にある要件の、状況ごとの数。複数の手段の下にある要件も 1 度だけ数える。 -/
def goalBreakdown (state : Catalog.ItemRef → Option State) (refs : List Catalog.ItemRef) :
    GoalBreakdown :=
  refs.eraseDups.foldl (fun b r => b.add (state r)) {}

private theorem add_total (b : GoalBreakdown) (s : Option State) : (b.add s).total = b.total + 1 := by
  rcases s with _ | s
  · simp [GoalBreakdown.add, GoalBreakdown.total]; omega
  · cases s <;> simp [GoalBreakdown.add, GoalBreakdown.total] <;> omega

private theorem foldl_total (state : Catalog.ItemRef → Option State) (rs : List Catalog.ItemRef)
    (b : GoalBreakdown) :
    (rs.foldl (fun b r => b.add (state r)) b).total = b.total + rs.length := by
  induction rs generalizing b with
  | nil => rfl
  | cons r rs ih => simp only [List.foldl_cons, ih, add_total, List.length_cons]; omega

/-- **Every requirement below a goal is counted exactly once**, however often it is listed.

**目的・目標・手段の下の要件は、何度挙げられていても、ちょうど 1 度数える。** 数の和は、異なる要件の数である。

変数:
* `state` — 要件ごとの状況（分からなければ「なし」）
* `refs` — 目的の下にある要件の参照。例: 2 つの手段がどちらも挙げた要件 `R-01` を含む並び -/
theorem goalBreakdown_total (state : Catalog.ItemRef → Option State) (refs : List Catalog.ItemRef) :
    (goalBreakdown state refs).total = refs.eraseDups.length := by
  unfold goalBreakdown
  rw [foldl_total]
  simp [GoalBreakdown.total]

/-- **Listing a requirement again changes no count.**

**同じ要件をもう一度挙げても、数は変わらない。**

変数:
* `state` — 要件ごとの状況
* `refs` — 要件の参照の並び
* `r` — すでに並びにある参照。例: 別の手段の下にも挙げた `R-01` -/
theorem goalBreakdown_dup (state : Catalog.ItemRef → Option State) (refs : List Catalog.ItemRef)
    (r : Catalog.ItemRef) (h : r ∈ refs) :
    goalBreakdown state (refs ++ [r]) = goalBreakdown state refs := by
  unfold goalBreakdown
  congr 1
  rw [List.eraseDups_append]
  simp [List.removeAll, h]

/-! ## The end of the saved run, a separate axis -/

/-- **How the saved run ended**, apart from the states of proof.

意味: 保存した実行の終わり方。証明状況とは別の軸。終了コード 0 と 1 だけが通常の終わり方で、そのときだけ
証明状況がある。 -/
inductive RunKind where
  /-- 意味: 終了コード 0 または 1。証明状況がある。 -/
  | normal
  /-- 意味: 入力の不備（終了コード 3）。 -/
  | invalidInput
  /-- 意味: 対応範囲外（終了コード 4）。 -/
  | unsupported
  /-- 意味: 証拠どうしの矛盾（終了コード 5）。検証の仕組みの異常。 -/
  | conflictingEvidence
  /-- 意味: 時間・メモリの上限による中断（終了コード 5）。 -/
  | interrupted
  /-- 意味: そのほかの処理の失敗や異常（終了コード 5）、またはコマンドの誤用（終了コード 2）。 -/
  | technicalAnomaly
  deriving DecidableEq, Repr

def RunKind.name : RunKind → String
  | .normal => "normal"
  | .invalidInput => "invalidInput"
  | .unsupported => "unsupported"
  | .conflictingEvidence => "conflictingEvidence"
  | .interrupted => "interrupted"
  | .technicalAnomaly => "technicalAnomaly"

/-- What each kind of end means, for the person who reads it. -/
def RunKind.text : RunKind → String
  | .normal => "The saved run ended normally (exit code 0 or 1); the states of proof are those it recorded."
  | .invalidInput => "The saved run ended with invalid or unusable input (exit code 3). It recorded no state of proof that could be shown: this is not a result about the requirements."
  | .unsupported => "The saved run ended outside the supported range (exit code 4). It recorded no state of proof that could be shown: this is not a result about the requirements."
  | .conflictingEvidence => "The saved run found evidence that contradicts itself (exit code 5): an anomaly of the verification mechanism, not a result about the requirements."
  | .interrupted => "The saved run was interrupted by a resource limit (exit code 5). It is not a result about the requirements."
  | .technicalAnomaly => "The saved run ended with a failure of processing (exit code 5). It is not a result about the requirements."

/-- 意味: 終了コードと理由のコードから、終わり方の種類を求める。 -/
def runKind (exit : Nat) (code : String) : RunKind :=
  if exit = 0 ∨ exit = 1 then .normal
  else if exit = 3 then .invalidInput
  else if exit = 4 then .unsupported
  else if exit = 5 ∧ code = "evidenceConsistent" then .conflictingEvidence
  else if exit = 5 ∧ (code = "timeLimit" ∨ code = "memoryLimit") then .interrupted
  else .technicalAnomaly

theorem runKind_normal_iff (exit : Nat) (code : String) :
    runKind exit code = .normal ↔ exit = 0 ∨ exit = 1 := by
  unfold runKind
  by_cases h : exit = 0 ∨ exit = 1
  · simp [h]
  · simp only [h, ite_false, iff_false]
    repeat' split
    all_goals simp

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
  deriving Repr

/-- The results of the propositions of one requirement, per condition; `none` when one of them
has no recorded result. -/
def verdictsOf (verdict : String × ObligationKind → Option Verdict) (r : Spec.Requirement) :
    Option (List (List (Spec.Proposition × Verdict))) :=
  r.conditions.mapM fun c => c.propositions.mapM fun p => (verdict (p.id, p.kind)).map (p, ·)

/-- **The state of one requirement**, from the result of every one of its propositions;
`none` when a proposition has no recorded result.

意味: 要件 1 つの状況。すべての命題に記録された結果があるときだけ求める。 -/
def requirementState (verdict : String × ObligationKind → Option Verdict) (r : Spec.Requirement) :
    Option RequirementState :=
  (verdictsOf verdict r).map fun cs =>
    let vs := cs.map (·.map (·.2))
    { id := r.id, state := requirementStatus vs, breakdown := breakdown vs
      conditions := cs.zipIdx.map fun (c, k) =>
        { label := Spec.conditionLabel r.id k, state := conditionStatus (c.map (·.2)),
          propositions := c } }

/-- **The state of a requirement is the rule applied to the recorded results of its own
propositions.**

**要件の状況は、その要件の命題について記録された結果に、集約の規則（`requirementStatus`）を当てたものである。**

変数:
* `verdict` — 命題ごとの記録された結果
* `r` — 要件
* `x` — 求めた状況 -/
theorem requirementState_state (verdict : String × ObligationKind → Option Verdict)
    (r : Spec.Requirement) (x : RequirementState) (h : requirementState verdict r = some x) :
    ∃ cs, verdictsOf verdict r = some cs ∧ x.state = requirementStatus (cs.map (·.map (·.2))) := by
  unfold requirementState at h
  cases hv : verdictsOf verdict r with
  | none => simp [hv] at h
  | some cs => simp only [hv, Option.map_some, Option.some.injEq] at h; exact ⟨cs, rfl, by rw [← h]⟩

/-- **What a saved result gives for a requirement system**: either the states of its
requirements, or why there are none.

意味: 保存した結果から求めた、要件体系の状況。要件ごとの状況、または、状況が無い理由（実行が通常に
終わっていない、命題の結果が記録に無い）。 -/
inductive States where
  | states (requirements : List RequirementState) (normalExecution : Option Verdict)
  | abnormal (kind : RunKind)
  | incomplete (why : String)
  deriving Repr

/-- **The states of a requirement system from a saved run**: only for a run that ended with
0 or 1, and only when every proposition of the present system has a recorded result.

意味: 保存した実行から求める、要件体系の状況。終了コード 0 か 1 で終わった実行で、現在の要件体系の
すべての命題に記録された結果があるときだけ。 -/
def statesOf (kind : RunKind) (verdict : String × ObligationKind → Option Verdict)
    (normal : Option Verdict) (s : Spec.System) : States :=
  if kind ≠ .normal then .abnormal kind
  else match s.requirements.mapM (requirementState verdict) with
    | some rs => .states rs normal
    | none => .incomplete "a proposition of the present requirement system has no result in the saved result (the requirement system was changed after the result was saved): no state of proof is shown"

private theorem mapM_none_of_mem {α β : Type} (f : α → Option β) (l : List α) (x : α)
    (hx : x ∈ l) (h : f x = none) : l.mapM f = none := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.mapM_cons]
    rcases List.mem_cons.1 hx with rfl | hm
    · simp [h]
    · cases hy : f y <;> simp [ih hm]

/-- **A run that did not end normally gives no state of proof.** Invalid input, an unsupported
feature, conflicting evidence, an interruption and a failure of processing are shown as what
they are, never as "not proved".

**通常に終わらなかった実行からは、証明状況を求めない。** 入力の不備、対応範囲外、証拠の矛盾、中断、処理の
失敗は、その種類として示し、「未証明」として示すことは無い。

変数:
* `kind` — 保存した実行の終わり方。例: 入力の不備
* `verdict` — 命題ごとの記録された結果
* `normal` — 正常実行の命題の結果
* `s` — 現在の要件体系 -/
theorem statesOf_anomaly (kind : RunKind) (verdict : String × ObligationKind → Option Verdict)
    (normal : Option Verdict) (s : Spec.System) (h : kind ≠ .normal) :
    statesOf kind verdict normal s = .abnormal kind := by
  simp [statesOf, h]

/-- **A proposition without a recorded result gives no state for the system.**

**記録された結果の無い命題があれば、要件体系の証明状況は求めない。** 結果の無い命題を、証明済みとも
未証明とも数えない。

変数:
* `kind` — 保存した実行の終わり方
* `verdict` — 命題ごとの記録された結果
* `normal` — 正常実行の命題の結果
* `s` — 現在の要件体系
* `r` — 結果の無い命題を持つ要件 -/
theorem statesOf_incomplete (kind : RunKind) (verdict : String × ObligationKind → Option Verdict)
    (normal : Option Verdict) (s : Spec.System) (r : Spec.Requirement) (hr : r ∈ s.requirements)
    (h : requirementState verdict r = none) :
    ∀ rs n, statesOf kind verdict normal s ≠ .states rs n := by
  intro rs n
  unfold statesOf
  split
  · simp
  · rw [mapM_none_of_mem _ _ _ hr h]
    simp


/-! ## Reading the recorded results of a saved result -/

/-- 意味: 保存した結果の文書の内容（`Saved.Document.content`）に記録された、命題（識別子と種類）の結果。
報告と同じ項目 `propositions` の `id`、`kind`、`result` から読む。記録が無ければ「なし」。 -/
def verdictIn (content : Json) : String × ObligationKind → Option Verdict := fun (id, k) =>
  ((content.get? "propositions").bind Json.items?).bind fun ps =>
    (ps.find? fun p => p.getStr? "id" == some id && p.getStr? "kind" == some (Verify.kindName k)).bind
      fun p => (p.getStr? "result").bind Verdict.ofName?

/-- 意味: 保存した結果に記録された、正常実行の命題の結果。無ければ「なし」。 -/
def normalIn (content : Json) : Option Verdict :=
  ((content.get? "normalExecution").bind (·.getStr? "result")).bind Verdict.ofName?

/-- 意味: 保存した結果に記録された、実行の終わり方。終了コード（`exit`）と理由のコード（`reason.code`）から。
読めなければ「そのほかの異常」。 -/
def runKindIn (content : Json) : RunKind :=
  match (content.get? "exit").bind fun
      | .num t => t.toNat?
      | _ => none with
  | some e => runKind e (((content.get? "reason").bind (·.getStr? "code")).getD "")
  | none => .technicalAnomaly

/-! ## Provenance, a separate axis: what was compared -/

/-- What each identification is about, in a few words. -/
def kindShort : Saved.Kind → String
  | .configuration => "the framework, SQL dialect and execution engine"
  | .sources => "the source files of the Lean project"
  | .specification => "the requirements (the specification)"
  | .schemas => "the declared schemas of the input tables"
  | .implementation => "the implementation (the compiled SQL of the target and its dependencies)"
  | .proofs => "the proofs"
  | .projectSemantics => "the Flowtract semantics the project is built against"
  | .toolSemantics => "the Flowtract semantics of the tool"
  | .analyzer => "the GoogleSQL analyzer"

/-- 意味: 種類の一覧を、読点で区切った文にしたもの。 -/
def kindsText (ks : List Saved.Kind) : String := ", ".intercalate (ks.map kindShort)

/-- **The short text of provenance**: what a saved result has to do with the present object,
naming what differs or could not be compared. It says no more than the comparison did
(`Saved.correspondence`): nothing was verified again.

意味: 保存した結果と現在の対象との対応を、何と何を比べたかが分かるように言う短い文。違った識別、比べられ
なかった識別の名前を挙げる。再検証したとは言わない。 -/
def provenanceText (saved current : Saved.Identities) : String :=
  let differ := Saved.Kind.all.filter fun k => Saved.compare (saved k) (current k) == .different
  let missing := Saved.Kind.all.filter fun k => Saved.compare (saved k) (current k) == .missing
  match Saved.correspondence saved current with
  | .corresponds =>
    "This result matches the requirements, the implementation and the proofs as they were found when this catalog was generated (every identification compared is equal). Nothing was verified again."
  | .needsReverification =>
    "Changed since this result was saved: " ++ kindsText differ ++
      ". The states shown are about the object the result was made for; for the present one, run flowtract verify again."
  | .cannotBeConfirmed =>
    "A saved result exists, but whether it is about the present object cannot be confirmed: not compared: " ++
      kindsText missing ++ "."

/-! ## As the catalog carries it -/

def breakdownJson (b : Breakdown) : Json :=
  .obj [("proved", nat b.proved), ("notProved", nat b.notProved),
    ("counterexample", nat b.counterexample), ("unformalized", nat b.unformalized)]

def goalBreakdownJson (b : GoalBreakdown) : Json :=
  .obj [("proved", nat b.proved), ("provedWithUnformalized", nat b.provedWithUnformalized),
    ("notProved", nat b.notProved), ("counterexample", nat b.counterexample),
    ("unformalized", nat b.unformalized), ("noState", nat b.noState)]

def requirementJson (target : String) (r : RequirementState) : Json :=
  .obj [("key", strs [target, r.id]), ("status", .str r.state.name),
    ("breakdown", breakdownJson r.breakdown),
    ("conditions", .arr (r.conditions.map fun c =>
      .obj [("condition", .str c.label), ("status", .str c.state.name),
        ("propositions", .arr (c.propositions.map fun (p, v) =>
          .obj [("id", .str p.id), ("kind", .str (Verify.kindName p.kind)),
            ("statement", .str p.statement.toString), ("status", .str v.name)]))]))]

/-- **The state of one target as the catalog carries it**: the states of proof (or why there
are none), the end of the saved run, and the provenance — three members that are never
merged.

意味: カタログのデータに入れる、対象 1 つの状況。証明状況（無ければその理由）、保存した実行の終わり方、
来歴（対応と、何を比べたかの文）を、別々の項目として持つ。 -/
def targetJson (file target : String) (st : States) (saved current : Saved.Identities) : Json :=
  let kind := match st with
    | .abnormal k => k
    | _ => .normal
  .obj [("target", .str target), ("file", .str file),
    ("run", .str kind.name), ("runText", .str kind.text),
    ("correspondence", .str (Saved.correspondence saved current).name),
    ("provenanceText", .str (provenanceText saved current)),
    ("incomplete", match st with
      | .incomplete why => .str why
      | _ => .null),
    ("normalExecution", match st with
      | .states _ (some v) => .str v.name
      | _ => .null),
    ("requirements", match st with
      | .states rs _ => .arr (rs.map (requirementJson target))
      | _ => .arr [])]

/-- 意味: 状況の分かった要件（対象と識別子）。 -/
def stateOf (known : List (String × RequirementState)) (r : Catalog.ItemRef) : Option State :=
  (known.find? fun (t, x) => t == r.target && x.id == r.id).map (·.2.state)

/-- **The goals as the catalog carries them**: per goal the count of the requirements below it,
by state; no state of the goal itself.

意味: カタログのデータに入れる、目的・目標・手段ごとの、下にある要件の状況ごとの数。目的そのものの状況は
持たない。 -/
def goalsJson (goals : List Catalog.Purpose) (known : List (String × RequirementState)) : Json :=
  .arr (goals.map fun g =>
    let refs := requirementsBelow goals g.id
    .obj [("id", .str g.id), ("requirements", nat refs.length),
      ("breakdown", goalBreakdownJson (goalBreakdown (stateOf known) refs))])

/-- The note that goes with every state of proof shown. -/
def note : String :=
  "States of proof come from saved verification results, as they recorded them; reading them verified nothing again. A goal or purpose has no state of its own: only the count of the requirements below it, each once. How a saved run ended (normally, or with invalid input, an unsupported feature, conflicting evidence, an interruption or a failure) and whether the result is about the present object are shown apart from the states."

end Flowtract.Verify.Status
