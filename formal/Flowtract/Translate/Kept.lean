import Flowtract.Translate.Noted

/-!
# Flowtract.Translate.Kept — what is known of the materialized views of a delivered translation

`cachedFault?_sound`, `cachedFault?_reading` and `cachedFault?_stale` say what follows where the check for materialized views found nothing. Here they are said
of the translation that `step` hands over, about the nodes of the artifact.
-/

namespace Flowtract.Translate

section
variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d)
include h

/-- **The check for materialized views was passed by the nodes that are delivered.**

題名: 渡された変換のノードは、成果物のノードを読んだものの並びとして、マテリアライズドビューのための検査を通っている

検査を通ったものの性質は、`cachedFault?_sound`、`cachedFault?_reading`、`cachedFault?_stale` が述べる。そこで `done` と呼ぶ並びは、渡されたノードと、名前、種別、読むもの、解析木が、順も同じである。

検査は、変換が書き加える前の計画（`Done.plain`）も見る。それが、ノード自身の SQL への解析器の答えを読んだ文の計画であることは、`ReadInTurn` が述べる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `ds` — 記述子
* `ks` — 渡された契約の全体
* `sources` — 外部の入力テーブル。渡された変換の入力（`Delivered.inputs`）は、これか、操作が作る外部テーブルのファイルを表すもの（`Done.outer`）である。それぞれ、読み取った対象のソースか、宣言された、テーブルの過去の版である
* `done` — 読み終えたノードの並び
* `cs` — その変換の並び -/
theorem step_kept_checked : ∃ rep ds ks tr, ∃ sources : List Schema.Table, ∃ done cs, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok ks ∧ ReadInTurn i d ds ks done ∧ rep.target = some tr ∧ (∀ t ∈ d.inputs, t ∈ sources ∨ ∃ e ∈ done, t ∈ e.outer) ∧ (∀ t ∈ sources, t.table ∈ tr.sources ∨ GoogleSql.Tree.current t.table ≠ t.table) ∧ (∀ e ∈ done, e.raw ∈ rep.reading.extraction.content.nodes) ∧
    d.nodes.map (fun n => (n.name, n.kind, n.reads)) = done.map (fun e => (e.raw.name, Adapter.kindName e.raw.kind, e.reads)) ∧
    d.trees = done.map (fun e => (e.raw.name, e.source)) ∧ d.nodes.map (fun n => (n.name, n.stage)) = cs.map (fun x => (x.name, x.stage)) ∧
    cachedFault? (sources.map (·.table)) done cs = none := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  obtain ⟨cs, -, hs, hc, ht, hi⟩ := hd.fits
  obtain ⟨vs, hv, -, hv'⟩ := hf.sources
  refine ⟨_, ds, _, _, f.static.sources, done, cs, hf.report, hds, hf.contracts, hd.inTurn hf, hf.target, hi, fun t hm => ?_, fun e he => (hd.read e he).elim fun _ h => (hf.nodes _ h.1).1, by simpa [Function.comp_def] using congrArg (List.map fun x => (x.1, x.2.1, x.2.2.1)) hd.same, ht, hs, hc⟩
  have hm := List.mem_map_of_mem (f := Schema.Table.table) hm
  rw [show f.static.sources.map Schema.Table.table = _ from hv] at hm
  rcases List.mem_append.1 hm with hm | hm
  · exact .inl (List.mem_filter.1 hm).1
  · exact .inr (hv' _ hm).1

/-- **A materialized view with old rows is never read inside the closure.**

題名: 渡された変換にある、対象でないマテリアライズドビューは、古い行を返してよいと宣言されていない

列の型については `step_cached` が、ほかの性質については `step_kept_checked` と `cachedFault?_sound` が述べる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `n` — 変換したノード
* `q`、`cols` — マテリアライズドビューの問い合わせの計画と、列の型
* `raw` — 成果物から読み取った、同じ名前のノード -/
theorem step_kept_current : ∃ rep, i.reading.report = some rep ∧ ∀ n ∈ d.nodes, ∀ q cols, n.stage = .cached q cols →
    ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ raw.serves = .current := by
  obtain ⟨rep, -, -, -, sources, done, cs, hr, -, -, -, -, -, -, hm, h1, -, h2, hc⟩ := step_kept_checked h
  refine ⟨rep, hr, fun n hn q cols hq => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hn
  have hl : done.length = d.nodes.length := by simpa using (congrArg List.length h1).symm
  have hs : cs.length = d.nodes.length := by simpa using (congrArg List.length h2).symm
  have e1 : d.nodes[k].name = (done[k]'(hl ▸ hk)).raw.name := by
    have := congrArg (fun l => (l[k]?).map (·.1)) h1
    simpa [hk, hl] using this
  have e2 : d.nodes[k].stage = (cs[k]'(hs ▸ hk)).stage := by
    have := congrArg (fun l => (l[k]?).map (·.2)) h2
    simpa [hk, hs] using this
  obtain ⟨-, -, -, c⟩ := cachedFault?_sound hc (List.getElem?_eq_getElem (hl ▸ hk)) (List.getElem?_eq_getElem (hs ▸ hk)) (e2.symm.trans hq)
  exact ⟨_, hm _ (List.getElem_mem _), e1.symm, c⟩

end

end Flowtract.Translate
