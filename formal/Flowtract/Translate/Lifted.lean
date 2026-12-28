import Flowtract.GoogleSql.Tree.Script.Fields
import Flowtract.GoogleSql.Tree.Script.Refilled
import Flowtract.Translate.Copied
import Flowtract.Translate.Names

/-!
# Flowtract.Translate.Lifted — what is proved of one statement, said of a delivered translation

The theorems about reading one statement have the reading as their hypothesis. In a delivered translation every statement of every script was read (`step_reads`). Here the
hypothesis is gone, for the functions a script makes, the contracts that stand for functions in another language, the rows a contract puts into a table, and the variable that
takes the one row of a query.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

/-- 題名: 読めた CREATE FUNCTION の文が作る関数の名前は、その後に見える、作った関数の一覧に入っている

変数:
* `s` — 文の前に見えるもの
* `f` — CREATE FUNCTION の写し
* `x` — 実行する文と、文の後に見えるもの -/
theorem functionOf_listed {s : Scope} {f : RawFunction} {x : List Command × Scope} (h : s.functionOf f = .ok x) : pathName f.1.2.1 ∈ x.2.functions := by
  have key : LeavesAll Scope.functions [pathName f.1.2.1] (s.functionOf f) := by
    unfold Scope.functionOf
    dsimp only
    retains
    all_goals exact retains_ok fun _ h => List.mem_singleton.1 h ▸ .head _
  exact key x h (List.mem_singleton.2 rfl)

/-- A statement that makes a temporary JavaScript function is read only where a contract answers for it. -/
theorem item_coded {env : Env} {s : Scope} {it : Script.Item} {ddl : Bool} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) (hk : it.kind = .statement ddl)
    {f : RawFunction} {joined : List (Col × String)} (hr : it.raw env s m = .ok (.function f, joined)) (hj : isJavaScript f.2.2.2.2.2.2.1 = true) (ht : f.1.2.2.1 = "CREATE_TEMP") :
    ∃ c ts call, f.2.2.2.2.2.2.2.1.bind (codeKey? f.2.2.2.1 f.2.2.2.2.2.2.2.2.2.2.1) = some c ∧ parameterTypes? f.2.2.2.2.1.msg = some ts ∧ env.codes s.target (pathName f.1.2.1) c ts f.2.2.1 (saysVaries f.2.2.2.2.2.2.2.2.2.2.2.2.1) = some call := by
  obtain ⟨x, h1, -, -⟩ := item_steps h
  unfold Script.Item.steps at h1
  simp only [hk] at h1
  obtain ⟨a, e1, h1⟩ := bind_ok.1 h1
  cases hr.symm.trans e1
  obtain ⟨b, e2, -⟩ := bind_ok.1 h1
  obtain ⟨cs, e2, -⟩ := told_commands e2
  have hg : ∃ g, (RawStmt.function f).coded env s.target = .function g := by
    unfold RawStmt.coded
    dsimp only
    split
    · split <;> exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨g, hg⟩ := hg
  rw [hg] at e2
  exact coded_accepted hg hj ht e2

end Flowtract.GoogleSql.Tree

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode)
open Flowtract.Proto (Descriptors Msg)
open Flowtract.GoogleSql.Tree (Scope)

variable {sha : ByteArray → String} {i : StepInput}

/-! ## Functions that a script makes -/

/-- 題名: 渡された変換のどのスクリプトの、どの文でも、その文が作った関数の本体は、書かれた本体の中の呼び出しだけを置き換えたものだと確かめてあり、書かれたとおりの本体に許される結果は、どれも、置き換えた本体に許される。本体が SQL でない関数は、契約の相手を、すべての引数で呼び出すだけである

述べていないこと: 引数の型が書かれていない関数と、本体に問い合わせのある関数。それらの本体は、解析器が展開する。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — 文が作った関数
* `kept` — 書かれた本体。中の呼び出しは、呼び出しのまま残る
* `call` — 契約の相手の名前と番号 -/
theorem step_bodies {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d (OfScripts i d (OfStatements fun t z => ∀ f ∈ z.does.2.funs, f ∉ z.before.funs →
      (∃ kept, GoogleSql.Tree.functionBody? (z.before.withCalls t.env (GoogleSql.Tree.unplaced (z.before.placed z.item.sql z.answer))).1 = some kept ∧
        f.Follows t.env t.env.withVariables kept (z.before.withCalls t.env (GoogleSql.Tree.unplaced (z.before.placed z.item.sql z.answer))).2) ∨
      (GoogleSql.Tree.functionBody? (z.before.withCalls t.env (GoogleSql.Tree.unplaced (z.before.placed z.item.sql z.answer))).1 = none ∧
        ∃ call, f.body = GoogleSql.Tree.codeBody call (f.params.map (·.1)) (f.params.map (·.2)) f.type))) :=
  step_every_statement (fun _ _ hr _ _ hf hn => GoogleSql.Tree.item_inner hr hf hn) h

/-- **No JavaScript function has a meaning that nobody stated.**

題名: 渡された変換のどのスクリプトでも、JavaScript の一時的な関数を作る文には、その名前と、本体と、読み込むファイルの場所の関数を相手とし、書かれた引数の型と結果の型で宣言された契約がある

述べていないこと: 関数が契約を満たすこと。外部で確認する。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `ds`、`cs`、`raw` — 記述子と、渡された契約の全体と、成果物から読み取ったノード
* `tables` — 解析のときに宣言した表
* `path` — 実行の種類。例: `create`
* `before` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `z` — 読んだ文
* `ddl` — テーブルを作るか消す文かどうか
* `f` — CREATE FUNCTION の写し
* `joined` — ソースの行に値を足す変数のテーブル
* `code` — 書かれた本体と、引数の名前と、読み込むファイルの場所（`GoogleSql.Tree.codeKey?`）
* `ts` — 書かれた引数の型
* `c` — 契約
* `is`、`o` — 契約の引数の型と、結果の型 -/
theorem step_coded {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d fun ds cs raw => queryOnly raw = false → ∃ tables, Scripted i d ds cs raw tables ∧
      ∀ path before texts, Sent (deskOf i.ages ds i.responses cs (d.treeDecls cs).env tables raw) (aroundTables raw tables) raw path before texts →
        ∀ z, JobIn (deskOf i.ages ds i.responses cs (d.treeDecls cs).env tables raw path) 0 before texts z → ∀ ddl f joined, z.item.kind = .statement ddl →
          z.item.raw (d.treeDecls cs).env z.before z.answer = .ok (.function f, joined) → GoogleSql.Tree.isJavaScript f.2.2.2.2.2.2.1 = true → f.1.2.2.1 = "CREATE_TEMP" →
          ∃ code ts, f.2.2.2.2.2.2.2.1.bind (GoogleSql.Tree.codeKey? f.2.2.2.1 f.2.2.2.2.2.2.2.2.2.2.1) = some code ∧ GoogleSql.Tree.parameterTypes? f.2.2.2.2.1.msg = some ts ∧
            ∃ c ∈ cs, c.callee = GoogleSql.Tree.tempCallee z.before.target (GoogleSql.Tree.pathName f.1.2.1) code ∧ (GoogleSql.Tree.saysVaries f.2.2.2.2.2.2.2.2.2.2.2.2.1 = true → c.same = none) ∧
              ∃ is o, c.form = .scalar is o ∧ ts.map GoogleSql.Tree.Ty.sql? = is.map some ∧ f.2.2.1.sql? = some o := by
  obtain ⟨rep, ds, cs, h1, h2, h3, hn⟩ := step_reads h
  refine ⟨rep, ds, cs, h1, h2, h3, fun n hn' => ?_⟩
  obtain ⟨raw, a1, a2, hp⟩ := hn n hn'
  refine ⟨raw, a1, a2, fun hq => ?_⟩
  obtain ⟨tables, hs, hp⟩ := hp hq
  refine ⟨tables, hs, fun path before texts ht z hz ddl f joined hk hr hj hc => ?_⟩
  obtain ⟨code, ts, call, e1, e2, e3⟩ := GoogleSql.Tree.item_coded ((hp path before texts ht).2 z hz) hk hr hj hc
  exact ⟨code, ts, e1, e2, code_declared (tables := d.inputs) e3⟩

/-- **The reading looks for functions in the text; a script cannot make one that it did not find.**

題名: 渡された変換のどのスクリプトでも、読み終えた文が作った、ジョブの後にも残る関数は、どれも、読み取りが見つけた、ノードの定義する関数（`RawNode.defines`）か、呼ばれる関数を定義する SQL としてノードの文の前に置いた文字列に、読み取りが見つけた関数である

`EXECUTE IMMEDIATE` で実行する文字列の文も、読み終えた文に入る。`step_functions` は、定義するノードが多くても 1 つであることを述べる。

述べていないこと: 残る関数とは、読み取りが覚えたもの（`s.functions`）である。関数を作る文の名前がそこに入ることは `functionOf_listed` が述べ、後の文がそれを除かないことは述べない。閉包の外の処理が、同じ関数を定義しないことも述べない。クエリ 1 つだけを送るノードは、関数を作らない。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `ds`、`cs`、`raw` — 記述子と、渡された契約の全体と、成果物から読み取ったノード
* `tables` — 解析のときに宣言した表
* `path` — 実行の種類。例: `create`
* `before` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `commands`、`s` — 読んだ文の並びと、最後の文の後に見えるもの
* `f` — 残る関数の名前。例: `p.d.f`
* `x` — 前に置いた文字列 -/
theorem step_lasting {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d fun ds cs raw => queryOnly raw = false → ∃ tables, Scripted i d ds cs raw tables ∧
      ∀ path before texts, Sent (deskOf i.ages ds i.responses cs (d.treeDecls cs).env tables raw) (aroundTables raw tables) raw path before texts →
        ∃ commands s, Jobs (deskOf i.ages ds i.responses cs (d.treeDecls cs).env tables raw path) 0 before texts commands s ∧
          ∀ f ∈ s.functions, (GoogleSql.Tree.lastingParts? f).isSome = true →
            f ∈ raw.defines ∨ ∃ x ∈ raw.runs.sqls, x.1 = .library ∧ f ∈ Adapter.definedFunctions x.2 := by
  obtain ⟨rep, ds, cs, h1, h2, h3, hn⟩ := step_passes h
  refine ⟨rep, ds, cs, h1, h2, h3, fun n hn' => ?_⟩
  obtain ⟨raw, a1, a2, hp⟩ := hn n hn'
  refine ⟨raw, a1, a2, fun hq => ?_⟩
  obtain ⟨tables, hs, hp⟩ := hp hq
  refine ⟨tables, hs, fun path before texts ht => ?_⟩
  obtain ⟨commands, s, own, hj, ⟨e, extra, scopes, -, hm, hc⟩, -⟩ := hp path before texts ht
  refine ⟨commands, s, hj, fun f hf hl => ?_⟩
  obtain ⟨x, hx, hd⟩ := checkScopes_functions hc hm hf hl
  by_cases hy : x.1 = .library
  · exact .inr ⟨x, hx, hy, hd⟩
  · refine .inl (List.mem_eraseDups.2 (List.mem_append_right _ (List.mem_flatMap.2 ⟨x.2, List.mem_eraseDups.2 (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hx, ?_⟩))), hd⟩)))
    simpa using hy

/-! ## What a contract puts into a table, and what a query puts into a variable -/

/-- 題名: 渡された変換のどのスクリプトでも、処理が行だけを変えると契約が述べるテーブルでは、列、NOT NULL、長さ、桁数、既定の値、丸め方、分割、クラスタ化、期限について文の前に分かっていたことが、そのまま後の文に渡る

いまの行をすべて除いてから、契約の関数の結果の行を、テーブルの制限を当てはめて入れる。結果の列の名前には、テーブルのすべての列がある。

述べていないこと: どの文が、契約の行を入れる文か。それは、書き直しが付けた印（`.refill`）による。処理が本当に行だけを変えること。外部で確認する前提（`GoogleSql.Tree.effectNote`）である。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `columns` — 契約の関数の結果の列。例: `id` と `s`
* `x` — 文がすることと、文の後に見えるもの
* `t`、`z` — 読み取りに渡すものと、読んだ文
* `u` — 書くテーブル
* `ss` — 入れる行を作る問い合わせ
* `late` — 宣言されたキーを確かめる文
* `y` — 文の前に見えていたテーブル
* `c` — テーブルの列 -/
theorem step_refilled {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d (OfScripts i d (OfStatements fun t z => ∀ columns, z.item.kind = .refill columns →
      z.does.2.tables = z.before.unzoned.tables ∧
        ∃ x u ss late y, z.item.steps t.env z.before z.answer (z.item.raw t.env z.before) = .ok x ∧
          x.1 = ((.dml u .truncate :: .dml u (.insert ss) :: late).map .other) ∧
          z.before.table? u.name = some y ∧ u.limits = y.limits ∧ ∀ c ∈ u.cols, ∃ n ∈ columns, GoogleSql.Tree.sameColumn c.name n = true)) :=
  step_every_statement (fun _ _ hr _ _ hk => GoogleSql.Tree.item_refilled hr hk) h

/-- 題名: 渡された変換のどのスクリプトでも、EXECUTE IMMEDIATE … INTO の文は、どれも、書いたとおりの形で、変数と同じ型の列を持つ問い合わせとして読まれている

述べていないこと: どの文が INTO の文か。それは、書き直しが付けた印（`.into`）による。書いた形の問い合わせが、元の文のとおりの値を変数に入れること。`GoogleSql.Tree.picks_permits` と `held_permits` が、形についての仮定の下で述べる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `n` — 変数の名前
* `p` — 控えたテーブルの場所。値が無ければ、元の問い合わせそのもの
* `q` — 読んだ問い合わせ
* `joined` — ソースの行に値を足す変数のテーブル -/
theorem step_into {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d (OfScripts i d (OfStatements fun t z => ∀ n p, z.item.kind = .into n p →
      ∃ q joined, z.item.raw t.env z.before z.answer = .ok (.query q, joined) ∧ q.picks p = true ∧ z.before.sameTypes [n] q = true)) :=
  step_every_statement (fun _ _ hr _ _ _ hk => GoogleSql.Tree.item_into hr hk) h

end Flowtract.Translate
