import Flowtract.Translate.Told
import Flowtract.Verify.Run

/-!
# Flowtract.Verify.Before — an accepted assumption is about rows from before the run

`Translate.step_written_later` speaks about a name for which no writer is recorded; `fault_none_given` says that every name of an assumption is such a name wherever `verify`, `instruct` or `check` go on. Here
the two are one statement about the translation of the run.
-/

namespace Flowtract.Verify

open Flowtract.Translate

/-- **No premise about rows this run may have written.** It makes no difference who writes (an operation, a hook before or after all models, the hook of a model, a node outside the closure), what (rows of a
table, or a table or view as a whole), and whether the write is certain to come first or only possible. An entry that runs after the reading is no obstacle, but only where it stores rows: a view or an external table
that it makes shows a later run what that run has itself written.

題名: 検証、証明目標の作成、証拠の検査のどれかが先へ進むなら、作成者の前提が挙げる入力に見える形で書きうるものは、どれも、その入力を読んだ後に、行を書く（ビューや外部テーブルにはしない）

ノードが実行をまたいで持つ自身のテーブルを前提が挙げるなら、閉包の外の要素は、そのノードより後に、行を書く。閉包のほかのノードがそのテーブルを書く対象は、ここに来る前に断る。

述べていないこと: 文からは書くと分からない要素（`Translate.step_told` が、警告が挙げることを述べる）。プロジェクトの外でそこに作られたビュー。選んだ要素だけの実行で、間の要素を省いたとき。版の決まった過去の内容。`t (before)` の形の名前（`Adapter.past_sound` が述べる）。

変数:
* `sha`、`si`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `i` — 検証の入力
* `a` — 作成者の前提。例: `Shop.logHasIds`
* `c` — その定数の項目
* `ts` — それが宣言する名前。例: `p.raw.log`
* `rep` — 成果物の読み取りの報告
* `n` — 宣言する名前の 1 つ
* `t` — 入力のテーブル。例: `p.raw.log`
* `y` — その読み取りの名前と場所 -/
theorem accepted_before {sha : ByteArray → String} {si : StepInput} {format : Cli.Format} {toFile : Bool} (i : Input) (hstep : step sha si = .done format toFile i.translation) (h : fault i = none)
    {a : Lean.Name} (ha : a ∈ i.system.assumptions) {c : Spec.ConstInfo} (hc : Spec.lookup i.consts a = some c) {ts : List String} (hs : c.shape = .assumption ts) :
    ∃ rep, si.reading.report = some rep ∧ ∀ n ∈ ts, (∀ t y, i.translation.PointsTo n t y → i.translation.WrittenLater rep.reading t y.2) ∧ i.translation.KeptLater rep.reading n := by
  obtain ⟨rep, hrep, hk⟩ := step_written_later hstep
  exact ⟨rep, hrep, fun n hn => hk n (fault_none_given i h ha hc hs n hn).2⟩

end Flowtract.Verify
