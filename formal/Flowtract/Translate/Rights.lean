import Flowtract.GoogleSql.Tree.Script.Rights
import Flowtract.Translate.Followed

/-!
# Flowtract.Translate.Rights — the rights that the scripts of a delivered translation give

What the reading demands of a GRANT and of an ALTER of settings (`GoogleSql.Tree.RawStmt.RightsClear`), said of every statement of every script that the product
translated.
-/

namespace Flowtract.Translate

variable {sha : ByteArray → String} {i : StepInput}

/-- 題名: 渡された変換のどのスクリプトにも、REVOKE は無い。GRANT が与える役割は、見える行と値を変えないと文書から分かるものか、組織かプロジェクトが定義したものだけで、GRANT と設定だけを変える ALTER は、無いと分かっているテーブルも、プロジェクトの分からない名前も、名指さない

プロジェクトから種類の分かる対象を、違う種類で呼ばないことは、`step_kinds` が述べる。

述べていないこと: 役割の一覧（`roleTable`）が、公式文書のとおりであること。組織かプロジェクトが定義した役割が、見える行と値を変える権限を含まないことと、文が成功すること（どちらも、外部で確認する前提に挙げる）。
変換の外で与えたり取り消したりした権限。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_rights {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d (OfScripts i d (OfStatements fun t z => ∀ ddl st joined, z.item.kind = .statement ddl →
      z.item.raw t.env z.before z.answer = .ok (st, joined) → st.RightsClear z.before)) :=
  step_every_statement (fun _ _ hd _ _ _ _ hk hr => GoogleSql.Tree.item_rights hd hk hr) h

end Flowtract.Translate
