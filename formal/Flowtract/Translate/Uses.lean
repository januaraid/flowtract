import Flowtract.GoogleSql.Tree.Called
import Flowtract.Translate.StepSound

/-!
# Flowtract.Translate.Uses — every call and every table of a delivered translation is accounted for
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Used Fn NamedAt Col)
open Flowtract.GoogleSql.Core (Branch)

section
variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d)
include h

/-- What the conversion of the pipeline of one case says of what its statements use. -/
theorem step_uses {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (p : String → Branch) {before after : List GoogleSql.Tree.Node} {x : GoogleSql.Tree.Node}
    (hx : d.trees.nodes p = before ++ x :: after) : ∀ u ∈ x.stmt.uses (d.caseDecls cs p), (d.caseDecls cs p).ServesAfter before u := by
  have := step_converts h hc p
  rw [hx] at this
  exact GoogleSql.Tree.Pipeline.conv_uses this

/-- **No call without a meaning or a contract is translated.**

題名: 渡された変換の、どの場合のどの文の、どの呼び出しも、変換が契約なしで意味を与える関数の呼び出しか、プロジェクトが宣言した契約の関数の呼び出しである

呼び出しは、副問い合わせや集約関数の引数の中も含めて、文のどの深さにあるものも数える。両方に当たる呼び出しは無い（`meant_no_contract`）。表関数の呼び出しは、契約のある関数に限るので、ここには入れない（`tvf_registered`）。

契約なしで意味を与えるとは、変換が、契約の結び付かない呼び出しとして、形式モデルの計算に直したことである（`Fn.Meant`）。直した先の意味が、その関数の公式の仕様のとおりであることは述べない。

述べていないこと: GROUPING SETS や PIVOT のように、別の書き方に書き直して読む部分では、書き直した後の呼び出しについて述べる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `cs` — 渡された契約の全体
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `x` — その場合に実行する文の 1 つ
* `f` — 文が呼び出す関数。例: `GoogleSQL:upper` -/
theorem step_calls_known {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) (p : String → Branch) :
    ∀ x ∈ d.trees.nodes p, ∀ f, .fn f ∈ x.stmt.uses (d.caseDecls cs p) → f.Meant ∨ ∃ c ∈ cs, c.callee.model = none ∧ IsCallOf cs f.name f.sig c := by
  intro x hx f hf
  obtain ⟨before, after, hx⟩ := List.append_of_mem hx
  rcases step_uses h hc p hx _ hf with h | h
  · exact .inl h
  · obtain ⟨c, h⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨c, h1, -, h2, h3⟩ := extern_registered (D := d.caseDecls cs p) rfl h
    exact .inr ⟨c, h1, h2, h3⟩

/-- **A statement reads the columns the table has.**

題名: 渡された変換の、どの場合のどの文が読むどのテーブルも、宣言された表か、それより前の文が作るもので、読む列の名前は、そのテーブルの、同じ位置の列の名前である

前の文が作るものの列は、その文の解析木の出力の列である。ノードのテーブルを作る文の出力の列は、示したノードの列と同じである（`step_outputs`）。型については `delivered_typed` が述べる。

述べていないこと: 値の意味を持たない型の列。再帰する問い合わせが自分自身を読む作業テーブル。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `x` — その場合に実行する文の 1 つ
* `before`、`after` — その前と後に実行する文
* `n` — 読むテーブルの名前。例: `p.stg.orders`
* `cols`、`places` — 読む列と、テーブルの中でのそれぞれの位置。数は同じである -/
theorem step_scans_named (p : String → Branch) {before after : List GoogleSql.Tree.Node} {x : GoogleSql.Tree.Node} (hx : d.trees.nodes p = before ++ x :: after) :
    ∃ cs, contractsOf sha i = .ok cs ∧ ∀ (n : String) (cols : List Col) (places : List Nat), .table n cols places ∈ x.stmt.uses (d.caseDecls cs p) →
      n = GoogleSql.Core.workName ∨ (∃ t ∈ d.inputs ++ d.present p, t.table = n ∧ NamedAt (t.columns.map (·.name)) cols places) ∨
        ∃ y ∈ before, y.name = n ∧ NamedAt (y.stmt.output.map (·.1)) cols places := by
  obtain ⟨cs, hc, -⟩ := step_contracts h
  refine ⟨cs, hc, fun n cols places hu => ?_⟩
  rcases step_uses h hc p hx _ hu with h | ⟨l, h1, h2⟩ | h
  · exact .inl h
  · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h1
    exact .inr (.inl ⟨t, List.mem_of_find?_eq_some ht, by simpa using List.find?_some ht, h2⟩)
  · exact .inr (.inr h)

end

end Flowtract.Translate
