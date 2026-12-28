import Flowtract.Translate.Told
import Flowtract.Verify.Run

/-!
# Flowtract.Verify.Before — an accepted assumption is about rows from before the run

`Translate.step_unwritten` speaks about a name for which no writer is recorded; `fault_none_given` says that every name of an assumption is such a name wherever `verify`, `instruct` or `check` go on. Here
the two are one statement about the translation of the run.
-/

namespace Flowtract.Verify

open Flowtract.Translate

/-- **No premise about rows this run may have written.** It makes no difference who writes (an operation, a hook before or after all models, the hook of a model, a node outside the closure), what (rows of a
table, or a table or view as a whole), and whether the write is certain to come first or only possible.

題名: 検証、証明目標の作成、証拠の検査のどれかが先へ進むなら、作成者の前提が挙げる入力に書きうると SQL から分かるものは、その入力を読むノードより必ず後に動き、実行をまたいで内容を持つテーブルに書きうる閉包の外の要素は、それを作るノードより必ず後に動く

結論の 1 つ目は、前提の挙げる名前 `t` の指す読み取り `y` のそれぞれについてである。閉包のほかのノードでは、書くノードが読むノード `e` を待つ。閉包の外の要素では、宣言された依存から後と決まる（`Adapter.After`）。
同じノードの前の文も書かない。`steady` の入力では書くが、名前は、その前からある行だけを指す（書いた行は、SQL から導く）。

述べていないこと: SQL からは書くと分からない要素（`Translate.step_told` が、警告が挙げることを述べる）。決まった過去の時点の版。`t (before)` の形の名前（`Adapter.past_sound` が述べる）。

変数:
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `i` — 検証の入力
* `a` — 作成者の前提。例: `Shop.logHasIds`
* `ts` — それが宣言する名前。例: `p.raw.log`
* `rep` — 成果物の読み取りの報告
* `n` — 宣言する名前の 1 つ
* `t` — 入力のテーブル。例: `p.raw.log`
* `y`、`e` — その読み取りと、読むノード
* `c` — 閉包のノード
* `x` — 閉包のどのノードのものでもない要素。例: `INSERT INTO p.raw.log` を送る操作 -/
theorem accepted_before {sha : ByteArray → String} {si : StepInput} {format : Cli.Format} {toFile : Bool} (i : Input) (hstep : step sha si = .done format toFile i.translation) (h : fault i = none)
    {a : Lean.Name} (ha : a ∈ i.system.assumptions) {c : Spec.ConstInfo} (hc : Spec.lookup i.consts a = some c) {ts : List String} (hs : c.shape = .assumption ts) :
    ∃ rep, si.reading.report = some rep ∧ ∀ n ∈ ts,
      (∀ t ∈ i.translation.inputs.map (·.table), varies i.translation.steady (i.translation.inputs.map (·.table)) t = true ∨ i.translation.steady.contains t = true →
        ∀ y ∈ namedReadings t (inputReaders i.translation.around i.translation.trees i.translation.target t),
          n = t ∨ (varies i.translation.steady (i.translation.inputs.map (·.table)) t = true ∧ y.1 = n) →
          ∃ e ∈ i.translation.trees.withReader i.translation.target, y.2.node = wordOf (i.translation.trees.withReader i.translation.target) i.translation.target e.1 ∧
            (varies i.translation.steady (i.translation.inputs.map (·.table)) t = true → y.2.statement.written.own = false) ∧
            (∀ c ∈ i.translation.trees.withReader i.translation.target, c.1 ≠ e.1 → changesTable c.1 c.2 t = true → e.1 ≠ GoogleSql.Tree.readerName ∧ e.1 ∈ i.translation.waits c.1) ∧
            ∀ x ∈ rep.reading.writers, (∀ m ∈ rep.reading.extraction.content.nodes, m.name ∈ i.translation.nodes.map (·.name) → m.origin ≠ x.name) → x.writes (GoogleSql.Tree.current t) = true →
              ∃ m ∈ rep.reading.extraction.content.nodes, m.name = e.1 ∧ Adapter.After rep.reading.extraction.content.nodes m x) ∧
      ∀ m ∈ rep.reading.extraction.content.nodes, m.name ∈ i.translation.nodes.map (·.name) → m.name = n →
        ∀ x ∈ rep.reading.writers, (∀ m ∈ rep.reading.extraction.content.nodes, m.name ∈ i.translation.nodes.map (·.name) → m.origin ≠ x.name) → x.writes n = true →
          Adapter.After rep.reading.extraction.content.nodes m x := by
  obtain ⟨rep, hrep, hk⟩ := step_unwritten hstep
  exact ⟨rep, hrep, fun n hn => hk n (fault_none_given i h ha hc hs n hn).2⟩

end Flowtract.Verify
