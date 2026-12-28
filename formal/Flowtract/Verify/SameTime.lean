import Flowtract.Verify

/-!
# Flowtract.Verify.SameTime — two runs of one moment give the same rows

`run_unique` asks that the environments of the two runs are the same, with the values of the functions whose value is not fixed. A pipeline that calls no
such function needs only the same moment. One whose functions rest on their arguments alone needs the same moment and that both runs use the same functions.
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql.Core

variable {m : Model} {all : List GoogleSql.Core.Contract} {as : List AssumptionDef} {E : RunWorld} {db : Database} {st : Nat → Step}

/-- 題名: 結果がエンジンの選択によらない形で、値を定めきっていない組み込み関数を使わないパイプラインでは、正常実行が証明されていれば、どのノードも同じ時刻に始まる 2 回の実行の結果は、行の順序を除いて同じ入力テーブルに対して、行の順序を除いて同じである

変数:
* `h` — 計画に、エンジンの選択によって結果の行が変わる処理が無いこと
* `hu` — どの計画も、値を定めきっていない組み込み関数を呼び出さないこと
* `ht` — どのノードの実行が始まる時刻も、2 回の実行で同じであること
* `hg` — 正常実行の証明目標の証明
* `hr`、`hr'` — 2 回の実行が、証明の対象になる実行であること
* `hd` — 2 回の実行の入力テーブルが、行の順序を除いて同じであること -/
theorem run_unique_sameTime {E' : RunWorld} {db' : Database} {st' : Nat → Step} (h : Closure.fixed m.nodes m.target = true)
    (hu : Closure.plans (fun q => !q.uses Fn.isOpen) m.nodes m.target = true) (ht : ∀ n, E.day n = E'.day n)
    (hg : runGoal m all as) (hr : Runs m all as E db st) (hr' : Runs m all as E' db' st') (hd : db.BagEq db') :
    (m.run E db st).rows.Perm (m.run E' db' st').rows :=
  run_unique_same h hu (fun n _ hf => Fn.app_env (.inr (ht n)) (.inl hf)) hg hr hr' hd

/-- 意味: 値を定めきっていない組み込み関数のうち、値が、引数と、前提で固定した既定のタイムゾーンのほかにも依りうるもの。例: SESSION_USER。 -/
def restsElsewhere : Fn → Bool
  | .builtin f => !f.varies.isEmpty
  | _ => false

/-- 題名: 結果がエンジンの選択によらない形で、値を定めきっていない組み込み関数は、引数だけで値の決まるものしか使わないパイプラインでは、正常実行が証明されていれば、どのノードも同じ時刻に始まる 2 回の実行の結果は、行の順序を除いて同じ入力テーブルに対して、行の順序を除いて同じである

述べていないこと: SESSION_USER のように、引数のほかにも依る関数を使う SQL の結果が同じであること。

変数:
* `h` — 計画に、エンジンの選択によって結果の行が変わる処理が無いこと
* `hu` — どの計画も、引数のほかにも依りうる関数を呼び出さないこと
* `ht` — どのノードの実行が始まる時刻も、2 回の実行で同じであること
* `hF` — 引数だけで値の決まる関数は、2 回の実行で同じ関数であること。その値が何であるかは問わない
* `hg` — 正常実行の証明目標の証明
* `hr`、`hr'` — 2 回の実行が、証明の対象になる実行であること
* `hd` — 2 回の実行の入力テーブルが、行の順序を除いて同じであること -/
theorem run_unique_sameFunctions {E' : RunWorld} {db' : Database} {st' : Nat → Step} (h : Closure.fixed m.nodes m.target = true)
    (hu : Closure.plans (fun q => !q.uses restsElsewhere) m.nodes m.target = true) (ht : ∀ n, E.day n = E'.day n) (hF : E.fns = E'.fns)
    (hg : runGoal m all as) (hr : Runs m all as E db st) (hr' : Runs m all as E' db' st') (hd : db.BagEq db') :
    (m.run E db st).rows.Perm (m.run E' db' st').rows := by
  refine run_unique_same h hu (fun n f hf => ?_) hg hr hr' hd
  cases f with
  | builtin f =>
    funext vs
    have hl : f.lasting vs = true := by
      cases hl : f.lasting vs with
      | true => rfl
      | false =>
        obtain ⟨r, -, hr⟩ := BuiltinFn.varies_of_not_lasting hl
        simp only [restsElsewhere, Bool.not_eq_eq_eq_not, Bool.not_false, List.isEmpty_iff] at hf
        rw [hf] at hr
        cases hr
    simp only [Fn.app, RunWorld.env, Fns.mix_value, hl, ite_true, hF]
  | _ => exact Fn.app_env (.inr (ht n)) (.inl rfl)

end Flowtract.Verify
