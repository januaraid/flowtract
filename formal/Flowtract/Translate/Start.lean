import Flowtract.Translate.StepSound

/-!
# Flowtract.Translate.Start — the table from which an update starts

An update is read as if the table were there that the creation leaves. `madeAs` compares the rows that the creation makes with that table; here it is said of every node of a
delivered translation that keeps its content.
-/

namespace Flowtract.Translate

open Flowtract.Proto (Descriptors)

variable {sha : ByteArray → String} {i : StepInput}

/-- **The update reads the table with the types that the creation gives its rows.**

題名: 渡された変換にある、前の内容を持ち越すノードでは、作成の文が作る行の列の型は、更新の文を読むときに在るとしたテーブルの列の型と、順序のとおりに同じである

更新の文は、作成の文を読んだ後に見えるテーブル `own` が在るとして読む。その列の型が、作成の文が本当に作る行の型と違えば、更新は、モデルの前の実行が残さないテーブルを読むことになる。

述べていないこと: 列の名前。`own` の列の名前は、更新の文字列を作るのに使う（`step_update_shape`）。値の意味を持たない型の列は、どちらの並びにも現れない。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `ds`、`cs` — 記述子と、渡された契約の全体
* `n` — 変換したノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `c`、`u`、`refresh` — 作成、更新、全件更新の文の並び
* `fading` — 操作の文が、分割の期限を設定するテーブル。操作の SQL を、期限を知らずに一度読んで求める（`x0`、`s0`）。操作のほかでは空
* `tables` — 解析のときに宣言した表
* `own` — 作成の後のテーブル
* `creation`、`texts` — 成果物から組み立てた、作成と更新で送るジョブの文字列。操作では、どちらも同じ
* `s1`、`s2` — 作成と更新の、最後の文の後に見えるもの
* `y` — 作成の文の並びのうち、ノードのテーブルの最後の版を作るもの -/
theorem step_update_start {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep ds cs, i.reading.report = some rep ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
      ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∀ c u refresh, n.source = .update c u refresh →
        ∃ fading tables own creation texts s1 s2,
          (fading = [] ∨ raw.kind = .operation ∧ ∃ x0 s0, Jobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw "create") 0
            (.start raw.name none (startOf raw (movedBefore (d.trees.before n.name)) tables).there) creation x0 s0 ∧ fading = s0.fading) ∧
          (∀ t ∈ tables, t.table ∈ raw.declaredDeps) ∧ ShownTables i (d.trees.before n.name) tables ∧ jobsOf raw [] .create = .ok creation ∧
          (if raw.incremental.isSome then jobsOf raw (own.cols.map (·.1)) .incremental = .ok texts else texts = creation) ∧
          (createScript (fadingNode fading raw) (startOf raw (movedBefore (d.trees.before n.name)) tables) creation).Ends (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) c s1 ∧ s1.table? raw.name = some own ∧
          (updateScript (fadingNode fading raw) (startOf raw (movedBefore (d.trees.before n.name)) tables) own texts).Ends (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) u s2 ∧
          ∀ y ∈ c, y.name = GoogleSql.Core.after raw.name → y.stmt.types = own.cols.filterMap (·.2.sql?) := by
  obtain ⟨rep, ds, cs, -, h2, h3, h4, hn⟩ := node_facts h
  refine ⟨rep, ds, cs, h2, h3, h4, fun n hn' => ?_⟩
  obtain ⟨raw, a1, snap, -, a2, -, -, -, -, sql, tables, -, ⟨aw, a5⟩, -, a6, -⟩ := hn n hn'
  refine ⟨raw, a1, a2, fun c u refresh hs => ?_⟩
  have made {own} (hm : madeAs raw.name own c = true) : ∀ y ∈ c, y.name = GoogleSql.Core.after raw.name → y.stmt.types = own.cols.filterMap (·.2.sql?) := fun y hy e => by
    have := List.all_eq_true.1 hm y hy
    simpa [e] using this
  generalize n.source = s at hs a5
  obtain ⟨_, a5⟩ := a5
  cases a5 with
  | query | view =>
    rcases stageOf_forms snap raw.kind _ with e | e | e | e <;> rw [e] at hs <;> cases hs
  | shown => rcases stageOf_forms snap .view _ with e | e | e | e <;> rw [e] at hs <;> cases hs
  | script | only | operation | outer => cases hs
  | update hi hj hc ho hm hj' hu e _ _ =>
    cases hs
    obtain ⟨s2, hu⟩ := hu
    exact ⟨[], tables, _, _, _, _, s2, .inl rfl, fun t ht => a6 _ (List.mem_map_of_mem ht), aw, hj, by rw [hi, ← e]; exact hj', hc, ho, hu, made hm⟩
  | keeps _ hk hi hj hc ho hm hu _ _ hf =>
    cases hs
    exact ⟨_, tables, _, _, _, _, _, .inr ⟨hk, hf⟩, fun t ht => a6 _ (List.mem_map_of_mem ht), aw, hj, by rw [hi]; rfl, hc, ho, hu, made hm⟩

end Flowtract.Translate
