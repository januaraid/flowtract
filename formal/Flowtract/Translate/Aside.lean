import Flowtract.Translate.Noted

/-!
# Flowtract.Translate.Aside — a table written beside the pipeline, in what the conversion delivers

`Core.Stages.aside_run` asks that no node reads the table but where it writes it. For every node that does not write the table the conversion has checked that
(`Delivered.keepsBeside`), and `step_aside` starts from there. What is left is about the nodes that write the table themselves, and can be computed from the
delivered pipeline; a node for which it fails is named in the warnings of the answer (`step_aside_told`). It is no formality: `INSERT INTO target SELECT max(run) FROM log` before the statement that writes the log makes the target depend on the log.
-/

namespace Flowtract.Translate

open GoogleSql.Core (RunWorld Database Branch Step Closure)

variable {sha : ByteArray → String} {i : StepInput}

/-- **What is in a log before the run has no influence on the target.**

題名: 前後の文が書くほかのテーブルを、書くノード自身が、それを書く文のほかで読まなければ、渡された変換のどの場合の実行でも、対象の行は、実行の前にそのテーブルに何があるかによらない

書かないノードがそれを読まないことは、仮定でなく、変換が確かめている。残る仮定 `own` は、書くノードについてだけのもので、渡された変換から計算して決まる
（`Core.Stage.keepsOut`）。書く前の内容を読んで対象の行を求めるノードでは成り立たず、そのとき対象の行は、実際にその内容による。

述べていないこと: エラー。書く文が前の内容を読むなら、エラーが起こるかどうかは、その内容によって変わりうる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `n` — 変換したノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `w` — その前後の文が書くほかのテーブル。例: `p.log.audit`
* `m`、`raw'` — 証明目標のノードと、成果物から読み取った、同じ名前のノード
* `c` — ノードごとの場合（作成、更新、全件更新）
* `E` — 実行の世界
* `st` — 実行の途中の選択
* `db`、`db'` — そのテーブルのほかでは同じ 2 つの入力 -/
theorem step_aside {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep, i.reading.report = some rep ∧ ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∀ w ∈ raw.beside,
      (∀ m ∈ d.goal.nodes, (∃ raw' ∈ rep.reading.extraction.content.nodes, raw'.name = m.name ∧ w ∈ raw'.beside) → m.stage.keepsOut (d.besideNames w) = true) →
      ∀ (c : String → Branch) (E : RunWorld) (st : Nat → Step) (db db' : Database), (∀ t, t ∉ d.besideNames w → db t = db' t) →
        (Closure.run E (d.goal.stages.closure c) (d.goal.stages.final d.target) st db).errs = [] →
        (Closure.run E (d.goal.stages.closure c) (d.goal.stages.final d.target) st db').errs = [] →
        (Closure.run E (d.goal.stages.closure c) (d.goal.stages.final d.target) st db').rows =
          (Closure.run E (d.goal.stages.closure c) (d.goal.stages.final d.target) st db).rows := by
  obtain ⟨f, ds, done, hf, -, hd⟩ := run_noted (step_done h)
  refine ⟨_, hf.report, fun n hn => ?_⟩
  obtain ⟨e, he, hname⟩ := hd.named n hn
  obtain ⟨sql, hm, -⟩ := hd.read e he
  refine ⟨e.raw, (hf.nodes (e.raw, sql) hm).1, hname, fun w hw own c E st db db' heq he1 he2 => ?_⟩
  obtain ⟨ht, ha⟩ := Delivered.keepsBeside_ok hd.beside (List.mem_map.2 ⟨e, he, rfl⟩) hw
  refine GoogleSql.Core.Stages.aside_run (W := d.besideNames w) (fun x hx => ?_) c ht heq he1 he2
  obtain ⟨m, hm', rfl⟩ := List.mem_map.1 hx
  refine (ha m hm').elim (fun ⟨vs, h1, h2⟩ => own m hm' ?_) id
  obtain ⟨e', he', h3⟩ := List.mem_map.1 h1
  obtain ⟨h4, h5⟩ := Prod.mk.inj h3
  obtain ⟨sql', hm2, -⟩ := hd.read e' he'
  exact ⟨e'.raw, (hf.nodes (e'.raw, sql') hm2).1, h4, h5 ▸ h2⟩

/-- **Where the answer does not name the table, the target does not depend on what it held.** The converse is not claimed: a node that is named can read the table without any effect on the target.

題名: 前後の文が書くほかのテーブルについて、渡された変換が「前の内容を読む」と警告していなければ、対象の行は、実行の前にそのテーブルに何があるかによらない

`step_aside` の仮定 `own` が成り立たないノードは、どれも、ノードとテーブルの名前とともに警告に載る（`heldWarning`）。

述べていないこと: エラー。警告に載ったとき、対象の行が実際に前の内容によること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `n` — 変換したノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `w` — その前後の文が書くほかのテーブル。例: `p.log.audit`
* `v` — 警告に載りうるノードの名前
* `c` — ノードごとの場合（作成、更新、全件更新）
* `E` — 実行の世界
* `st` — 実行の途中の選択
* `db`、`db'` — そのテーブルのほかでは同じ 2 つの入力 -/
theorem step_aside_told {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep, i.reading.report = some rep ∧ ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∀ w ∈ raw.beside,
      (∀ v, heldWarning v w ∉ d.warnings) →
      ∀ (c : String → Branch) (E : RunWorld) (st : Nat → Step) (db db' : Database), (∀ t, t ∉ d.besideNames w → db t = db' t) →
        (Closure.run E (d.goal.stages.closure c) (d.goal.stages.final d.target) st db).errs = [] →
        (Closure.run E (d.goal.stages.closure c) (d.goal.stages.final d.target) st db').errs = [] →
        (Closure.run E (d.goal.stages.closure c) (d.goal.stages.final d.target) st db').rows =
          (Closure.run E (d.goal.stages.closure c) (d.goal.stages.final d.target) st db).rows := by
  obtain ⟨f, ds, done, hf, -, hd⟩ := run_noted (step_done h)
  refine ⟨_, hf.report, fun n hn => ?_⟩
  obtain ⟨e, he, hname⟩ := hd.named n hn
  obtain ⟨sql, hm, -⟩ := hd.read e he
  refine ⟨e.raw, (hf.nodes (e.raw, sql) hm).1, hname, fun w hw quiet c E st db db' heq he1 he2 => ?_⟩
  obtain ⟨ht, ha⟩ := Delivered.keepsBeside_ok hd.beside (List.mem_map.2 ⟨e, he, rfl⟩) hw
  refine GoogleSql.Core.Stages.aside_run (W := d.besideNames w) (fun x hx => ?_) c ht heq he1 he2
  obtain ⟨m, hm', rfl⟩ := List.mem_map.1 hx
  refine (ha m hm').elim (fun ⟨vs, h1, h2⟩ => ?_) id
  obtain ⟨e', he', h3⟩ := List.mem_map.1 h1
  obtain ⟨h4, h5⟩ := Prod.mk.inj h3
  exact (hd.held e' he' w (h5 ▸ h2) m hm' h4.symm).resolve_right (quiet _)

end Flowtract.Translate
