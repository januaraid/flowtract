/-!
# Flowtract.Core.Outcome

Execution outcomes, contracts and the two separate guarantees:

* `PartialCorrect`: every *successful* outcome of an admissible input satisfies the
  postcondition (says nothing about failure or divergence).
* `TotalSuccess`: every admissible input has at least one successful outcome and no
  failing or diverging outcome.

Executions are a *relation* (`Semantics`) so that nondeterminism is modelled as
several permitted outcomes for one input. A requirement must hold for **all** permitted
successful outcomes; one good outcome is not enough.

Status: definitions = abstract specification; theorems in this file = machine-checked.
-/

namespace Flowtract

/-- Result of one permitted execution. `failure` is an engine/runtime error (including
type-bound overflow); `divergence` is non-termination or absence of a result.

意味: パイプラインを1回実行したときに許される結果の1つ。成功（結果つき）、失敗（実行時エラー）、停止しない・結果が得られない、のいずれか。

例: 最終テーブル `sales_daily` の内容を返して成功した、あるいは INT64 の桁あふれで失敗した。 -/
inductive Outcome (S : Type) where
  /-- 意味: 実行が成功し、結果 `s`（たとえば出力テーブルの内容）が得られたこと。 -/
  | success (s : S)
  | failure
  | divergence
  deriving DecidableEq, Repr

/-- Semantics as a relation from input to permitted outcomes.

意味: 実行の意味。入力ごとに、どの結果（`Outcome`）が許されるかを定める関係。1つの入力に複数の結果が許されることがある（非決定性）。

例: 入力のテーブル群に対し、行の順序だけが違う複数の出力テーブルがどれも許される、という SQL クエリの意味。 -/
abbrev Semantics (I S : Type) := I → Outcome S → Prop

/-- A stated contract. `admissible` = stated assumptions `A(D,C)`,
`post` = stated postcondition `P(D,C,O)`, `requireSuccess` = whether the stated
requirement additionally demands the success guarantee.

意味: 要件として述べられた契約。対象とする入力の条件（前提）、成功した結果が満たすべき条件（事後条件）、成功そのものまで求めるかどうか、の3つから成る。

例: 「入力の `orders` に重複キーが無い」を前提に、「出力の `sales_daily` の売上合計が入力の合計と一致する」を事後条件とし、成功も求める契約。 -/
structure Contract (I S : Type) where
  admissible : I → Prop
  post : I → S → Prop
  requireSuccess : Bool

variable {I S : Type}

/-- 意味: 部分正当性。前提を満たすどの入力についても、成功した結果はすべて事後条件を満たすこと。失敗や停止しない場合については何も述べない。

例: 前提を満たす入力でクエリが成功したなら、出力の `sales_daily` は必ず合計一致の条件を満たす。失敗することがあるかどうかは別の話。 -/
def PartialCorrect (run : Semantics I S) (c : Contract I S) : Prop :=
  ∀ i s, c.admissible i → run i (.success s) → c.post i s

/-- 意味: 成功の保証。前提を満たすどの入力についても、成功する結果が少なくとも1つあり、失敗する結果も停止しない結果も許されないこと。

例: 前提を満たす入力では、桁あふれなどのエラーが起こらず、必ず出力テーブルが得られる。 -/
def TotalSuccess (run : Semantics I S) (c : Contract I S) : Prop :=
  ∀ i, c.admissible i →
    (∃ s, run i (.success s)) ∧ (∀ o, run i o → ∃ s, o = .success s)

def Correct (run : Semantics I S) (c : Contract I S) : Prop :=
  PartialCorrect run c ∧ (c.requireSuccess = true → TotalSuccess run c)

/-- Non-vacuity of the assumptions. Existence of a witness only; it does not
establish business adequacy of the assumptions. -/
def Satisfiable (c : Contract I S) : Prop :=
  ∃ i, c.admissible i

/-- Counterexample to partial correctness: an admissible input with a permitted
successful outcome that violates the postcondition.

意味: 部分正当性への反例があること。前提を満たす入力と、その入力で許される成功した結果のうち、事後条件を破るものが存在する。

例: 重複キーの無い `orders` を入力にして成功したのに、出力の売上合計が入力と一致しない実行がある。 -/
def PostViolation (run : Semantics I S) (c : Contract I S) : Prop :=
  ∃ i s, c.admissible i ∧ run i (.success s) ∧ ¬ c.post i s

/-- Counterexample to the success guarantee: an admissible input that may fail, may
diverge, or has no successful outcome.

意味: 成功の保証への反例があること。前提を満たす入力で、成功する結果が1つも無いか、失敗が許されるか、停止しないことが許されるものが存在する。

例: 前提を満たす入力のうち、金額の合計が INT64 の範囲を超えて失敗しうるものがある。 -/
def SuccessViolation (run : Semantics I S) (c : Contract I S) : Prop :=
  ∃ i, c.admissible i ∧
    ((¬ ∃ s, run i (.success s)) ∨ run i .failure ∨ run i .divergence)

/-- 題名: 実行が契約の事後条件について部分正当であることと、事後条件の反例が無いことは同値である

変数:
* `I` — 入力の型。例: 入力データベース（名前つきテーブルの集まり）
* `S` — 成功したときの結果の型。例: 出力テーブル
* `run` — 検証対象の実行の意味（入力ごとに許される結果）。例: `sales_daily` を作る SQL クエリの意味
* `c` — 要件として述べられた契約。例: 重複キーが無いことを前提に、売上合計の一致を求める契約 -/
theorem partialCorrect_iff_no_postViolation (run : Semantics I S) (c : Contract I S) :
    PartialCorrect run c ↔ ¬ PostViolation run c := by
  constructor
  · intro h ⟨i, s, ha, hr, hn⟩
    exact hn (h i s ha hr)
  · intro h i s ha hr
    exact Classical.byContradiction fun hn => h ⟨i, s, ha, hr, hn⟩

/-- 題名: 実行が契約のもとで必ず成功することと、正常終了の反例が無いことは同値である

変数:
* `I` — 入力の型。例: 入力データベース（名前つきテーブルの集まり）
* `S` — 成功したときの結果の型。例: 出力テーブル
* `run` — 検証対象の実行の意味（入力ごとに許される結果）。例: `sales_daily` を作る SQL クエリの意味
* `c` — 要件として述べられた契約。例: 重複キーが無いことを前提に、必ず成功することを求める契約 -/
theorem totalSuccess_iff_no_successViolation (run : Semantics I S) (c : Contract I S) :
    TotalSuccess run c ↔ ¬ SuccessViolation run c := by
  constructor
  · intro h ⟨i, ha, hv⟩
    obtain ⟨hex, hall⟩ := h i ha
    rcases hv with hno | hf | hd
    · exact hno hex
    · obtain ⟨s, hs⟩ := hall _ hf
      cases hs
    · obtain ⟨s, hs⟩ := hall _ hd
      cases hs
  · intro h i ha
    refine ⟨?_, ?_⟩
    · exact Classical.byContradiction fun hno => h ⟨i, ha, Or.inl hno⟩
    · intro o ho
      cases o with
      | success s => exact ⟨s, rfl⟩
      | failure => exact absurd ⟨i, ha, Or.inr (Or.inl ho)⟩ h
      | divergence => exact absurd ⟨i, ha, Or.inr (Or.inr ho)⟩ h

theorem correct_no_postViolation {run : Semantics I S} {c : Contract I S}
    (h : Correct run c) : ¬ PostViolation run c :=
  (partialCorrect_iff_no_postViolation run c).1 h.1

/-- 題名: 前提を満たす入力が無ければ、どんな実行の意味も、その契約について部分正当でも全成功でもある

Why `Satisfiable` is a separate obligation: with unsatisfiable assumptions every
pipeline is vacuously partially correct *and* totally successful. -/
theorem vacuous_of_unsatisfiable (run : Semantics I S) (c : Contract I S)
    (h : ¬ Satisfiable c) : PartialCorrect run c ∧ TotalSuccess run c := by
  refine ⟨fun i _ ha _ => absurd ⟨i, ha⟩ h, fun i ha => absurd ⟨i, ha⟩ h⟩

/-- 題名: 成功の結果を 1 つも許さない実行は、どの契約についても部分正当である

Partial correctness says nothing about failures: a refutation of the success
guarantee is never a refutation of partial correctness.

変数:
* `I` — 入力の型。例: 入力データベース（名前つきテーブルの集まり）
* `S` — 成功したときの結果の型。例: 出力テーブル
* `run` — 検証対象の実行の意味（入力ごとに許される結果）。例: どの入力でも必ず失敗するクエリの意味
* `c` — 要件として述べられた契約。例: 売上合計の一致を事後条件とする契約
* `i` — 仮定の中で任意にとる入力。例: `orders` に3行を持つ入力データベース
* `s` — 仮定の中で任意にとる成功した結果。例: 2行から成る出力テーブル -/
theorem partialCorrect_of_noSuccess (run : Semantics I S) (c : Contract I S)
    (h : ∀ i s, ¬ run i (.success s)) : PartialCorrect run c :=
  fun i s _ hr => absurd hr (h i s)

/-- 題名: 契約で正しい実行は、前提を強めた契約でも（事後条件と成功の要求が同じなら）正しい

Assumption weakening: a proof under weaker assumptions (a subset of the stated
ones) is a proof under the stated assumptions. Justifies classifying a proof that uses
only stated assumptions as PROVED (`Flowtract.Verdict`). -/
theorem correct_of_stronger_assumptions {run : Semantics I S} {c c' : Contract I S}
    (hadm : ∀ i, c'.admissible i → c.admissible i) (hpost : c'.post = c.post)
    (hsucc : c'.requireSuccess = c.requireSuccess) (h : Correct run c) : Correct run c' := by
  refine ⟨fun i s ha hr => hpost ▸ h.1 i s (hadm i ha) hr, fun hs => ?_⟩
  have ht := h.2 (hsucc ▸ hs)
  exact fun i ha => ht i (hadm i ha)

end Flowtract
