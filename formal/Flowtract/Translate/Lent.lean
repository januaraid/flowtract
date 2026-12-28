import Flowtract.Translate.ColumnsBefore
import Flowtract.GoogleSql.Tree.Script.Handed

/-!
# Flowtract.Translate.Lent — a taken-over default value that a script uses is among the premises of the delivered translation

`GoogleSql.Tree.item_lent` says it of one statement; here it is carried to what `translate` and `verify` print (`step_lent`).
-/

namespace Flowtract.Translate

variable {sha : ByteArray → String} {i : StepInput}

theorem lent_toConfirm (n o : String) (cs : List String) : GoogleSql.Tree.toConfirm (GoogleSql.Tree.lentNote n o cs) = true := by
  refine GoogleSql.Tree.letter_toConfirm (c := 'T') ?_ rfl
  simp only [GoogleSql.Tree.lentNote, String.toList_append, List.append_assoc]; rfl

/-- **What a statement takes from a table made with LIKE, COPY or CLONE is asked for.**

題名: 届いた変換のスクリプトの文が、LIKE、COPY、CLONE で引き継いだ既定の値を使うなら、その列の既定の値が引き継がれることを、外で確認する前提に挙げる

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep`、`ds`、`cs` — 成果物の読み取りの報告と、記述子と、渡された契約の全体
* `n`、`raw` — 変換したノードと、成果物から読み取った、同じ名前のノード
* `tables` — 解析のときに宣言した表
* `path`、`before`、`texts` — 実行の種類と、最初の文の前に見えるものと、送るジョブの文字列
* `z` — 読んだ文の 1 つ。例: `INSERT INTO w (id) VALUES (1)`
* `ddl`、`columns` — テーブルを作るか消す文かどうかと、契約の結果の列
* `r`、`vars` — 読み取った文と、ソースの行に値を足す変数
* `t` — 文が行を書くテーブル。例: `w`
* `u`、`x` — その列と、それについて分かっていること
* `used` — 前提に挙がる列 -/
theorem step_lent {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep ds cs, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
      ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ (queryOnly raw = false →
        ∃ tables, Scripted i d ds cs raw tables ∧
          ∀ path before texts, Sent (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (aroundTables raw tables) raw path before texts →
            ∀ z, JobIn (deskOf ds i.responses cs (d.treeDecls cs).env tables raw path) 0 before texts z →
              ((∃ ddl, z.item.kind = .statement ddl) ∨ ∃ columns, z.item.kind = .refill columns) →
              ∀ r vars t, z.item.raw (d.treeDecls cs).env z.before z.answer = .ok (r, vars) → r.wrote = some t →
                ∃ u x, z.before.targetOf t = .ok (u, x) ∧ (x.lent (r.defaulted u) ≠ [] → ∃ used, (∀ c, c ∈ used ↔ c ∈ x.lent (r.defaulted u)) ∧
                  (n.name, GoogleSql.Tree.lentNote x.name ((x.handed.map (·.1)).getD "") used) ∈ d.statementPremises)) := by
  obtain ⟨rep, ds, cs, h1, h2, h3, hn⟩ := step_passed h
  refine ⟨rep, ds, cs, h1, h2, h3, fun n hn' => ?_⟩
  obtain ⟨raw, hm, he, hq⟩ := hn n hn'
  refine ⟨raw, hm, he, fun h => ?_⟩
  obtain ⟨tables, hs, ha⟩ := hq h
  refine ⟨tables, hs, fun path before texts hsent z hz hk r vars t hr ht => ?_⟩
  obtain ⟨u, x, h4, h5⟩ := GoogleSql.Tree.item_lent hz.does hk hr ht
  refine ⟨u, x, h4, fun hl => ?_⟩
  obtain ⟨used, h6, h7⟩ := h5 hl
  exact ⟨used, h6, (ha path before texts hsent).2 z hz _ h7 (lent_toConfirm _ _ _)⟩

end Flowtract.Translate
