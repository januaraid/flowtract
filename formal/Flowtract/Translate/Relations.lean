import Flowtract.Adapter.Relations
import Flowtract.Translate.Followed

/-!
# Flowtract.Translate.Relations — the name a tool writes for the table of a delivered node
-/

namespace Flowtract.Translate

/-- **The table a tool writes is the node that was read.**

題名: 渡された変換のどのノードでも、ツールが送る文にテーブルの名前として書く文字列は、BigQuery で、読み取ったノードの名前を表す

Dataform では、名前の全体を逆引用符で囲んだもので、それが名前そのものを表すことは `step_names_denote` が述べる。dbt では、名前の 3 つの部分をそれぞれ逆引用符で囲み、点でつないだものである。

述べていないこと: 文字列の無い操作が、テーブルを作らないこと。出力を宣言した Dataform の操作に文字列があることは `Dataform.relation_written` が述べる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `raw` — 読み取ったノードのうち、依存閉包にあるもの -/
theorem step_relations {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep, i.reading.report = some rep ∧ ∀ raw ∈ rep.reading.extraction.content.nodes, raw.name ∈ d.nodes.map (·.name) → raw.RelationNames := by
  obtain ⟨hd, rep, hr, -, -, hu⟩ := step_closure h
  obtain ⟨inv, rep', -, -, hr', hrec, -⟩ := Adapter.read_delivered _ ((Adapter.read_exit_zero_iff _).2 hd)
  cases hr.symm.trans hr'
  exact ⟨rep, hr, fun raw hraw hn => Adapter.settled_relation hrec hraw (hu raw hraw hn).1⟩

end Flowtract.Translate
