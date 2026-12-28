import Flowtract.Translate.StepSound
import Flowtract.Translate.CopiesRun

/-!
# Flowtract.Translate.CopiesRead — the statements written for copy jobs, as they were read

With `copy_partitions` dbt sends copy jobs, and Flowtract writes statements in their place (`Adapter.DbtUpdate.jobs`). Nothing about how the analyzer reads them is
taken for granted: a translation is delivered only if they were read in the one form `GoogleSql.Tree.copyForm?` knows, and those replace the partitions as the jobs do.
-/

namespace Flowtract.Translate

open Flowtract.Proto (Descriptors)
open Flowtract.GoogleSql.Tree (copyForm? ReplacesParts)

/-- What the check of `Script.Ends` says of the job in place of the copy jobs, for the declarations `D` it was read with. -/
theorem Script.Ends.replaces {w : Script} {desk : String → Desk} {ns s k source} (h : w.Ends desk ns s) (hk : w.asked = some k) (hs : w.source = some source)
    {D : GoogleSql.Tree.Decls} (hd : (desk w.path).env = D.env) :
    ∃ before seen copies after key, Jobs (desk w.path) 0 w.before (w.texts.take (k + 1)) before seen ∧ Jobs (desk w.path) (k + 1) seen ((w.texts.drop (k + 1)).take 1) copies after ∧
      copyForm? D.env w.before.target source copies = some key ∧ ReplacesParts D w.before.target source copies key ∧
      ∃ x, seen.table? w.before.target = some x ∧ key.divides x = true := by
  obtain ⟨before, seen, copies, after, key, h1, h2, h3, h4⟩ := h.copyForm hk hs
  rw [hd] at h3
  exact ⟨before, seen, copies, after, key, h1, h2, h3, GoogleSql.Tree.copies_run h3, h4⟩

section
variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d)
include h

/-- 題名: 渡された変換で、dbt の複製のジョブの代わりに書いた文は、どれも、中間テーブルの行の分割だけを丸ごと置き換える文として読めている

`copy_partitions` を使う更新では、中間テーブルを作るジョブの次の 1 つのジョブの文字列から読んだ文が、`copyForm?` の形であり、エラー無く終わるどの実行でも、分割を 1 つずつ複製で置き換えたときと
同じ行を残す（`ReplacesParts`）。その分割は、対象のテーブルを作った文の、分割の句のものと同じである（`CopyKey.divides`）。別の形に読めるか、分割が違えば、変換は断る。

述べていないこと: BigQuery の複製のジョブが、`copyAll` の 1 段のように働くこと。中間テーブルが、その前のジョブの後に、実行の状態に在ること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `ds` — 記述子
* `cs` — 渡された契約の全体
* `n` — 変換したノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `c`、`u`、`refresh` — 作成、更新、全件更新の文の並び
* `k` — 中間テーブルを作るジョブより前に送るジョブの数。例: `pre-hook` が 1 つなら 1
* `source` — 複製の元の中間テーブルの名前
* `tables` — 解析のときに宣言した表
* `own` — 作成の後のテーブル
* `texts` — 更新で送るジョブの文字列
* `before`、`seen` — 中間テーブルを作るジョブまでの文と、その後に見えるもの
* `copies`、`after` — 複製の代わりのジョブから読んだ文と、その後に見えるもの
* `key` — 行の分割の決まり方。例: 日時の列を日に切り捨てた値
* `x` — 複製の代わりの文を始める前に見える、対象のテーブル -/
theorem step_copies_read : ∃ rep ds cs, i.reading.report = some rep ∧
    Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
    ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧
      ∀ c u refresh k source, n.source = .update c u refresh → raw.asked .incremental = some k → raw.copySource = some source →
      ∃ tables own texts, jobsOf raw (own.cols.map (·.1)) .incremental = .ok texts ∧ ∃ before seen copies after key,
        Jobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw "incremental") 0 (.start raw.name (some own) (aroundTables raw tables)) (texts.take (k + 1)) before seen ∧
        Jobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw "incremental") (k + 1) seen ((texts.drop (k + 1)).take 1) copies after ∧
        copyForm? (d.treeDecls cs).env raw.name source copies = some key ∧ ReplacesParts (d.treeDecls cs) raw.name source copies key ∧
        ∃ x, seen.table? raw.name = some x ∧ key.divides x = true := by
  obtain ⟨rep, ds, cs, -, h2, h3, h4, hn⟩ := node_facts h
  refine ⟨rep, ds, cs, h2, h3, h4, fun n hn' => ?_⟩
  obtain ⟨raw, a1, snap, -, a2, -, -, -, -, sql, tables, -, ⟨-, a5⟩, -⟩ := hn n hn'
  refine ⟨raw, a1, a2, fun c u refresh k source hs hk hc => ?_⟩
  obtain ⟨_, a5⟩ := a5
  generalize n.source = s at hs a5
  cases a5 with
  | query | view =>
    rcases stageOf_forms snap raw.kind _ with e | e | e | e <;> rw [e] at hs <;> cases hs
  | shown =>
    rcases stageOf_forms snap .view _ with e | e | e | e <;> rw [e] at hs <;> cases hs
  | script | only | operation | outer => cases hs
  | update _ _ _ _ _ ht hu hcols _ _ =>
    cases hs
    subst hcols
    obtain ⟨s2, hu⟩ := hu
    exact ⟨tables, _, _, ht, hu.replaces hk hc rfl⟩
  | keeps _ _ hi => simp [Adapter.RawNode.asked, hi] at hk

end

end Flowtract.Translate
