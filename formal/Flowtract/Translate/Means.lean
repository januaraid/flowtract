import Flowtract.GoogleSql.Tree.Say.Meant
import Flowtract.Translate.Sends

/-!
# Flowtract.Translate.Means — a query of a translation, without the scans the reader wrote

`GoogleSql.Tree.Stmt.Ev.of_meant` compares two meanings of a query under conditions on the tree and on the declarations. Here both come from the product: the tree is one that was read (`read_as_written`), the declarations are those of a case of a translation (`case_bodies`).
-/

namespace Flowtract.Translate

open GoogleSql.Core (Value World Err)
open GoogleSql.Tree

/-- 題名: 読み取りが書き直した走査に使う関数は、変換のどの場合にも、外部の処理として宣言されていない

変数:
* `d` — 渡された変換
* `cs` — 契約の一覧
* `p` — 場合 -/
theorem case_bodies (d : Delivered) (cs : List ContractDecl) (p : String → GoogleSql.Core.Branch) : (d.caseDecls cs p).Bodies :=
  ⟨case_keys d cs p, case_flags d cs p, case_totals d cs p, case_marks d cs p⟩

/-- 題名: 解析器の答えから読んだ問い合わせは、読み取りが書き直した走査を使わずに述べた意味で許される結果を、変換のどの場合にも、すべて許す

**前提は、文を読んだことと、計算し直しうる項目のある結合を書き直していないことだけである。** 書き直した走査がどこに幾つ重なっていてもよい。

述べていないこと:
* 逆の向き。書き直した形は、余分な結果を許しうる
* 計算し直しうる項目のある結合を書き直した文（前提 `hn`）。その結合 1 つについては `againJoin_all` が述べる
* テーブルの過去の版の意味と、条件の付いた式の引数にある WITH 式の中の副問い合わせが、必要とされない行で失敗しうること
* 読んだ後に木を変えた文。関数の呼び出しを本体に置き換えることは、別の命題が述べる

変数:
* `env` — 読み取りが木の外に尋ねること
* `sql` — 解析した文
* `m` — 解析器の答え
* `s` — 読んだ問い合わせ
* `d` — 渡された変換
* `cs` — 契約の一覧
* `p` — 場合
* `w` — 外部の処理の答えと、実行の環境
* `node` — ノードの名前
* `tables` — テーブルの内容
* `res` — 結果 -/
theorem read_means {env : Env} {sql : String} {m : Proto.Msg} {s : Stmt} (h : read env sql m = .ok s) (hn : ∀ v, env.varies = some v → s.scan.original = s.scan)
    (d : Delivered) (cs : List ContractDecl) (p : String → GoogleSql.Core.Branch) {w : World} {node : String} {tables : Tables} {res : Except Err (List (List Value))}
    (hr : Meant.Stmt.Ev (meaning (d.caseDecls cs p) w node) tables s res) : Stmt.Ev (meaning (d.caseDecls cs p) w node) tables s res :=
  .of_meant (case_bodies d cs p) (read_as_written h) hn hr

end Flowtract.Translate
