import Flowtract.Translate.StepSound

/-!
# Flowtract.Translate.Written — the tables that an operation of a delivered translation writes
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Names Command)

/-- 意味: 操作 `n` の文の並び `cs` が、テンポラリでないテーブルとして作るか、変えるか、消すどのテーブルも、操作の自分のテーブルか、操作の後に残る
`left` に入っているか、文の後に最後の版が在ると言えないものであること。`t` は、文の後に翻訳が知っていること。 -/
def AllListed (n : String) (cs : List Command) (left : List String) (t : Names) : Prop :=
  ∀ w ∈ GoogleSql.Tree.Script.outside [] cs, w = n ∨ w ∈ left ∨ t.cur.lookup w ≠ some (GoogleSql.Core.after w) ∨ t.has.lookup w = some false

/-- **No table an operation writes is left out.**

題名: 渡された変換のどの操作でも、その文が作るか、変えるか、消すテーブルは、テンポラリのもののほかは、操作の自分のテーブルか、操作が残すテーブルに数えたものか、文の後に残っていると言えないものである

操作の文の並びを読んで、書くテーブルを文から数える。どれにも当たらないテーブルを書く文があれば、変換は渡されない。残すテーブルについては `step_operations` が述べる。

述べていないこと: 自分のテーブルの前の内容を持ち越す操作。そこでは、一時テーブルでないほかのテーブルを書く文があれば、変換が断る。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `n` — 操作のノード
* `rep` — 成果物の読み取りの報告
* `raw` — 成果物から読み取った、同じ名前のノード
* `ns`、`outs` — 操作の文を直したモデルのノードと、残るテーブル
* `texts` — 操作として送る SQL
* `cs`、`s` — それを読んだ文の並びと、最後の文の後に見えるもの
* `t` — 文の後に、テーブルについて知っていること -/
theorem step_operation_writes {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}
    (h : step sha i = .done format toFile d) : ∃ rep ds cs₀, i.reading.report = some rep ∧ contractsOf sha i = .ok cs₀ ∧
    ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧
      (queryOnly raw = false → raw.kind = .operation → n.source.isUpdate = false → ∃ tables texts cs s t, jobsOf raw [] .create = .ok texts ∧
        Jobs (deskOf ds i.responses cs₀ (d.treeDecls cs₀).env tables raw "create") 0 (.start raw.name none (aroundTables raw tables)) texts cs s ∧
        AllListed n.name cs ((n.source.others n.name).map (·.1)) t) := by
  obtain ⟨rep, ds, cs₀, h1, -, h3, hn⟩ := step_origin h
  refine ⟨rep, ds, cs₀, h1, h3, fun n hm => ?_⟩
  obtain ⟨raw, hr, e, snap, -, -, sql, tables, moved, -, -, ho⟩ := hn n hm
  refine ⟨raw, hr, e, fun hq hk hu => ?_⟩
  generalize n.source = src at ho hu ⊢
  cases ho with
  | query hc => rw [hq] at hc; cases hc
  | view _ hc => rw [hk] at hc; cases hc
  | script _ _ _ _ _ hc | only _ _ _ _ _ hc => exact absurd hk hc
  | update | keeps => cases hu
  | @operation texts cs s ws ns ms t _ _ hi hj hjobs ht hown hall =>
    refine ⟨tables, texts, cs, s, t, hj, hjobs, fun w hw => ?_⟩
    by_cases hx : t.cur.lookup w = some (GoogleSql.Core.after w) ∧ t.has.lookup w ≠ some false
    · rcases hall w hw with h | h
      · refine .inl ?_
        unfold ownName? at h; split at h <;> cases h; exact e
      · by_cases hne : w = n.name
        · exact .inl hne
        · refine .inr (.inl ?_)
          refine List.mem_map.2 ⟨(w, GoogleSql.Core.after w), List.mem_filter.2 ⟨List.mem_filter.2 ⟨?_, ?_⟩, by simpa using hne⟩, rfl⟩
          · exact List.mem_append_right _ (List.mem_map_of_mem h)
          · simpa using hx
    · exact .inr (.inr (by by_cases h : t.cur.lookup w = some (GoogleSql.Core.after w) <;> simp_all))

end Flowtract.Translate
