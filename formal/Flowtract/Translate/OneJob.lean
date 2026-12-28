import Flowtract.Translate.BranchesRun
import Flowtract.Translate.Noted

/-!
# Flowtract.Translate.OneJob — the nodes that send several jobs are named in the answer

The theorem that begins with the script as it is written (`Translate.step_told_run`) speaks of one job, and of several where the script of every one has a form of `Told`, which nothing computes yet. `step_one_job`: every node that can send
several is named by the answer (`jobsWarning`), so that nobody takes the theorem for more than it says. The count is made from what the artifact declares, before any answer of the analyzer (`Adapter.RawNode.manyJobs`).
-/

namespace Flowtract.Translate

open Adapter (RawNode)

variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}

theorem jobsOf_one {n : RawNode} (h : n.manyJobs = false) {columns : List String} {path : Adapter.RunPath} {texts : List String} (ht : jobsOf n columns path = .ok texts) : texts.length ≤ 1 := by
  unfold jobsOf at ht
  split at ht
  · cases ht
  · split at ht
    · rename_i js hj; cases ht; exact Adapter.RawNode.jobs_one h hj
    · cases ht

theorem OfJobs.one {desk : String → Desk} {ages tables : List Schema.Table} {moved : List String} {n : RawNode} {b : GoogleSql.Core.Branch} {t before texts cs w}
    (h : OfJobs desk ages tables moved n b t before texts cs w) (hn : n.manyJobs = false) : texts.length ≤ 1 := by
  cases h with
  | operation _ _ hj => exact jobsOf_one hn hj
  | script hc => cases hc <;> exact jobsOf_one hn ‹_›

/-- 題名: 渡された変換のノードのスクリプトは、どの場合にも多くて 1 つのジョブで送られる。そうでないことがありうるノードは、答えの警告が名前を挙げる

述べていないこと: 警告が名前を挙げたノードが、実際に 2 つ以上のジョブを送ること。文字列の無いジョブも数える。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `n` — 渡されたノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `b` — 場合（作成、更新、全件更新）
* `texts` — ジョブの文字列 -/
theorem step_one_job (h : step sha i = .done format toFile d) : ∃ rep, i.reading.report = some rep ∧ ∀ n ∈ d.nodes, jobsWarning n.name ∉ d.warnings →
    ∀ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name → ∀ {desk ages tables moved b t before texts cs w}, OfJobs desk ages tables moved raw b t before texts cs w → texts.length ≤ 1 := by
  obtain ⟨f, ds, done, hf, -, hd⟩ := run_noted (step_done h)
  refine ⟨_, hf.report, fun n hn quiet raw hraw hname _ _ _ _ _ _ _ _ _ _ hj => ?_⟩
  obtain ⟨e, he, e1⟩ := hd.named n hn
  obtain ⟨sql, hm, -⟩ := hd.read e he
  obtain ⟨-, -, -, -, -, -, -, -, hcons, -⟩ := Adapter.delivered_target _ _ _ hf.delivered hf.report hf.target
  have h1 := Adapter.find_by_name _ hcons.unique e.raw (hf.nodes (e.raw, sql) hm).1
  have h2 := Adapter.find_by_name _ hcons.unique raw hraw
  rw [hname, ← e1, h1] at h2
  cases h2
  refine hj.one ?_
  cases hc : e.raw.manyJobs with
  | false => rfl
  | true => exact absurd (e1 ▸ hd.jobs e he hc) quiet

end Flowtract.Translate
