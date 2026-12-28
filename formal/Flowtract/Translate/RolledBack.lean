import Flowtract.Translate.Copied
import Flowtract.Translate.Branches
import Flowtract.Translate.Rollback

/-!
# Flowtract.Translate.RolledBack — every ROLLBACK of a delivered translation

`Written.job` finds the statements of every job of a script that was read, outside every transaction, and `WrittenItems.rollback` says what a ROLLBACK among them does.
Here the two are said together, of the scripts of the translation that `step` hands over.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Meaning Original State Tables VarTypes Saved Plain)

/-- 意味: ジョブの文 `its` を読んだもの `vs` の、どの `ROLLBACK` にも、その前に、間に別の始まりも終わりも無いトランザクションの始まりが在り、文 `its` が正常に終わるどの実行でも、`ROLLBACK` の後の
テーブルの内容が、始まりのときと同じであること。除くのは、変数のテーブルと、このトランザクションの行を控えるために Flowtract が名前を付けたテーブル
（`Saved.nameAt`）である。控える文は、始まりの所に在り、元に戻すテーブルは、始まりの文が挙げる `ts` のとおりである。 -/
def PutsBack (its : List GoogleSql.Tree.Script.Item) (vs : List (VarTypes × Original)) : Prop :=
  ∀ pre e rest u, its = pre ++ e :: rest → e.kind = .transaction false (some u) → ∀ ws : List (Meaning × VarTypes × Original), ws.map (·.2) = vs →
    ∀ (E : String → Option Bool) (S : Meaning → Tables) (st st' : State), Original.Ev E S st ws (st', none) →
      ∃ (p : List GoogleSql.Tree.Script.Item) (a : GoogleSql.Tree.Script.Item) (q : List GoogleSql.Tree.Script.Item) (ts : List String) (ss : List Saved)
        (before inside after : List (Meaning × VarTypes × Original)) (st0 st1 : State), pre = p ++ a :: q ∧ a.kind = .transaction true (some ts) ∧ (∀ it ∈ q, Plain it) ∧
        ws = before ++ (inside ++ after) ∧
        Original.Ev E S st before (st0, none) ∧ Original.Ev E S st0 inside (st1, none) ∧ Original.Ev E S st1 after (st', none) ∧
        (∃ saves rest, inside = saves ++ rest ∧ saves.map (·.2.2) = ss.map fun x => .other x.save) ∧ Saved.Made ts ss ∧
        (∀ x ∈ ss, ∃ w ∈ inside, ∃ K, x.target.Holds (st0.tables (S w.1)) K ∧ st1.lookup x.target.name = some (some K)) ∧
        ∀ n, n ∉ ts → n ∉ (List.range ts.length).map Saved.nameAt → GoogleSql.Tree.ofVariable n = false → st1.lookup n = st0.lookup n

/-- **Every ROLLBACK of a delivered translation puts back what its transaction changed.**

題名: 渡された変換のどのスクリプトの、どのジョブの、どの `ROLLBACK` も、正常に終わる実行では、トランザクションの始まりのときのテーブルの内容に戻す

述べる実行は、変数と関数の呼び出しを残したまま読んだ文の並びの実行である。それと、変数と呼び出しを書き直した後の文の並びとの関係は、`Jobs.reads` が述べる。

述べていないこと: どの文が `ROLLBACK` か。それは、文の切り出しが付けた印（`.transaction`）による。`COMMIT` で終わるトランザクションの内容。それは、文を順に実行した結果そのものである。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `ds`、`cs`、`raw` — 記述子と、渡された契約の全体と、成果物から読み取ったノード
* `tables` — 解析のときに宣言した表
* `path` — 実行の種類。例: `create`
* `start` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `j`、`text` — ジョブの番号と、その文字列
* `r`、`m` — 解析器への要求と、その答え
* `its` — ジョブの文字列から切り出した文
* `s0` — ジョブの最初の文の前に見えるもの
* `vs` — 変数と関数の呼び出しを残したまま読んだ、ジョブの文 -/
theorem step_rollbacks {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d fun ds cs raw => queryOnly raw = false → ∃ tables, Sending (deskOf i.ages ds i.responses cs (d.treeDecls cs).env tables raw) (aroundTables raw tables) raw ∧
      ∀ path start texts, Sent (deskOf i.ages ds i.responses cs (d.treeDecls cs).env tables raw) (aroundTables raw tables) raw path start texts →
        ∀ j text, texts[j]? = some text → ∃ r m its s0 vs, (deskOf i.ages ds i.responses cs (d.treeDecls cs).env tables raw path).parse j text = .ok r ∧ Answered ds i.responses r m ∧
          GoogleSql.Tree.Script.items (deskOf i.ages ds i.responses cs (d.treeDecls cs).env tables raw path).served ((deskOf i.ages ds i.responses cs (d.treeDecls cs).env tables raw path).joined j) text m = .ok its ∧
          WrittenItems (deskOf i.ages ds i.responses cs (d.treeDecls cs).env tables raw path) j 0 s0 its vs ∧ PutsBack its vs := by
  obtain ⟨rep, ds, cs, h1, h2, h3, hn⟩ := step_passes h
  refine ⟨rep, ds, cs, h1, h2, h3, fun n hn' => ?_⟩
  obtain ⟨raw, a1, a2, hp⟩ := hn n hn'
  refine ⟨raw, a1, a2, fun hq => ?_⟩
  obtain ⟨tables, hs, hp⟩ := hp hq
  refine ⟨tables, hs.2.1, fun path start texts ht j text hj => ?_⟩
  obtain ⟨commands, s, own, hjobs, -, -⟩ := hp path start texts ht
  obtain ⟨ws, hw⟩ := hjobs.written
  have hu : start.undoing = none := by cases ht <;> rfl
  obtain ⟨r, m, its, s0, vs, _, _, b1, b2, b3, b4, b5, -⟩ := hw.job hu hj
  rw [Nat.zero_add] at b1 b3 b4
  refine ⟨r, m, its, s0, vs, b1, b2, b3, b4, ?_⟩
  rintro pre e rest u rfl he xs rfl E S st st' hr
  obtain ⟨p, a, q, ts, ss, x, y, z, st0, st1, c1, c2, c3, c4, -, c5⟩ := b4.rollback b5 he hr
  exact ⟨p, a, q, ts, ss, x, y, z, st0, st1, c1, c2, c3, c4, c5⟩

end Flowtract.Translate
