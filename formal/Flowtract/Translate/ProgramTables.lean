import Flowtract.Translate.StepSound

/-!
# Flowtract.Translate.ProgramTables — what a delivered translation hands to the contract of a program

`step_hands`: for every table a program makes, in every delivered translation, the statement that is verified hands every row of every declared dependency to the contract,
unchanged and as often as it is there, and its rows are the answer of the contract.
-/

namespace Flowtract.Translate

open Flowtract.Proto (Descriptors)
open Flowtract.GoogleSql.Tree (HandedRows)

variable {sha : ByteArray → String} {i : StepInput}

/-- 題名: 渡された変換では、プログラムが作るどのテーブルでも、宣言された依存先のすべての行が、変わらずに同じ数だけ契約に渡り、テーブルの行は、契約の答えの行そのものである

`ps` は、渡る行の、依存先ごとの出どころである。初めの列は依存先の名前、契約の入力の列のうちその依存先のものは、宣言された列の値そのもの（契約の型は、列の型と同じ。`takenFrom_same`）、ほかの依存先のものは NULL になる（`handedParts`）。
実行の前の状態を持つ依存先は、実行の後の内容（`now`）が渡る。

述べていないこと: プログラムが契約を満たすこと。依存先の読み取りが失敗した実行。渡る行の順序。依存先の行かこのテーブルの行が期限で消えうるとき（`loses`）の、消えうる行を書き加えた後の文について。そのときは、
書き加える前の文について、同じことを述べる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `cs` — 渡された契約の全体
* `n` — 変換したノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `c` — そのプログラムの契約
* `tables` — 解析のときに宣言した表
* `moved` — 実行の前の状態を持つテーブル
* `s` — 契約から書いた問い合わせの、解析木
* `r` — ノードの文
* `D` — 変換が使う宣言
* `E` — 実行の環境。外部の処理の答えを含む
* `T` — 読むテーブルの内容
* `t` — 結果の行 -/
theorem step_hands {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep cs, i.reading.report = some rep ∧ contractsOf sha i = .ok cs ∧
      ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ (raw.external.isSome = true →
        ∃ c ∈ cs, c.callee = nodeCallee n.name ∧ ∃ tables moved s r, (∀ t ∈ tables.map (·.table), t ∈ raw.declaredDeps) ∧ n.source = .single false r ∧
          (loses raw tables = true → ∃ q, r = reading moved q (losing raw tables s)) ∧
          ∀ x, x = (if loses raw tables then (s, id) else (r, now moved)) → ∃ ps, handedParts x.2 c raw.declaredDeps tables = some ps ∧
            ∀ (D : GoogleSql.Tree.Decls) (E : GoogleSql.Core.RunWorld) T t, D.externs = externs cs → GoogleSql.Tree.Stmt.Ev (GoogleSql.Tree.meaning D (E.at n.name) n.name) T x.1 (.ok t) →
              ∃ rows given site u, HandedRows T ps rows ∧ given.Perm rows ∧ E.ext site (nodeCallee n.name) ⟨[], given⟩ = .ok u ∧ t.Perm u) := by
  obtain ⟨rep, ds, cs, -, h2, -, h4, hn⟩ := node_facts h
  refine ⟨rep, cs, h2, h4, fun n hn' => ?_⟩
  obtain ⟨raw, a1, snap, a3, a2, -, -, -, -, sql, tables, hsql, ⟨-, a5⟩, -, a6, -⟩ := hn n hn'
  refine ⟨raw, a1, a2, fun hx => ?_⟩
  obtain ⟨-, -, -, -, hk, hq, -⟩ := queryOf_contract hx hsql
  have hsnap : snap = false := by
    cases snap with
    | false => rfl
    | true => rcases (a3 rfl).2.1 with e | e <;> rw [hk] at e <;> cases e
  subst hsnap
  generalize movedBefore (d.trees.before n.name) = moved at a5
  generalize n.source = source at a5 ⊢
  obtain ⟨_, a5⟩ := a5
  cases a5 with
  | @query s q _ _ hh =>
    obtain ⟨c, c1, c2, ⟨ps, c3, c4⟩, c5⟩ := handsOver_ok hh hx
    rw [a2] at c2 c4 c5
    refine ⟨c, c1, c2, tables, _, s, _, a6, by rw [hk]; rfl, fun _ => ⟨q, rfl⟩, ?_⟩
    rintro _ rfl
    cases hl : loses raw tables with
    | true => exact ⟨ps, c3, fun D E T t hD ht => handedOver c4 hD ht⟩
    | false =>
      obtain ⟨ps', c6, c7⟩ := c5 hl
      exact ⟨ps', c6, fun D E T t hD ht => handedOver c7 hD ht⟩
  | view hq' | script hq' | only hq' | operation hq' | keeps hq' | outer hq' | shown hq' => rw [hq] at hq'; cases hq'
  | update hi => exact absurd hq (by simp [queryOnly, hi])

end Flowtract.Translate
