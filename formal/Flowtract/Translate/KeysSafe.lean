import Flowtract.Translate.KeysMeanwhile

/-!
# Flowtract.Translate.KeysSafe — where no run of the target fails, no script on the way fails

`Expiring.safe` asks that no permitted run of the statements of one script ends with an error. An established verification says it of the target (`Verify.verified_run`). Here is the step between the two: a run in
which the nodes before a script succeed and the script fails is a run of the whole in which the target ends with an error.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Err Value)

variable {H : String → Tables} {M : String → Meaning}

/-- What fails behind nodes that succeeded lets the whole fail. -/
theorem Doings.EvAt.behind {ps qs : List Doing} {e : Err} {its its' : List (String × Item)} {res} (h : Doings.EvAt H M its ps res) (e0 : res = .ok its') (h' : Doings.EvAt H M its' qs (.error e)) :
    Doings.EvAt H M its (ps ++ qs) (.error e) := by
  induction h with
  | nil => cases e0; exact h'
  | query a _ ih => exact .query a (ih e0)
  | asks a _ ih => exact .asks a (ih e0)
  | script a b _ ih => exact .script a b (ih e0)
  | queryErr | asksErr | scriptErr => cases e0

/-- 題名: 対象がエラーで終わりえないなら、前のノードが終わった後の、どのスクリプトの実行も、エラーで終わらない

変数:
* `H`、`M` — 文の名前ごとの、外の内容と、関数の意味
* `pre`、`post` — スクリプトの前と後のノードのすること
* `target` — 対象
* `its` — 前のノードの残した内容
* `start`、`outs`、`run` — スクリプト
* `st`、`e` — エラーで終わった状態と、そのエラー -/
theorem Doings.script_safe {pre post : List Doing} {start : Names} {outs run} {target : String} (safe : ∀ e, ¬ Doings.LeavesAt H M (pre ++ .script start outs run :: post) target (.error e))
    {its : List (String × Item)} (hp : Doings.EvAt H M [] pre (.ok its)) (st : State) (e : Err) : ¬ run (fun m => before (H m) its start (M m)) (st, some e) :=
  fun h => safe e (.fail (hp.behind rfl (.scriptErr h)))

end Flowtract.GoogleSql.Tree
