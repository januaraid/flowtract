import Flowtract.GoogleSql.Core.Rel

/-!
# Flowtract.GoogleSql.Tree.Tables — the tables of one call as one table

An external table function answers for one table of arguments (`Core.Args`). A function of several
tables, or of none, gets one table with the rows of all of them (`Core.Form.unite`): the number of the
table, then the columns of all tables, where those of the other tables are NULL. `uniteRel` is the
plan that gives this table.
-/

namespace Flowtract.GoogleSql.Tree

open Core (SqlType Rel Form)

/-- 意味: 表 `i` の行を、1 つにまとめた表の行にする式。`b` は前の表の列の型、`ts` はこの表の列の型、`rest` は後の表の列の型。 -/
def uniteRow (i : Nat) (b ts rest : List SqlType) : List Core.Expr :=
  .lit .int64 (some (.int i)) :: (b.map (.lit · none) ++ ((List.range ts.length).map .col ++ rest.map (.lit · none)))

/-- 意味: 表 `qs` を 1 つにまとめる実行計画。 -/
def uniteRel : (i : Nat) → (b : List SqlType) → List (List SqlType) → List (Rel × Nat) → Rel
  | i, b, ts :: tss, q :: qs => .union (.project (uniteRow i b ts tss.flatten) q.1) (uniteRel (i + 1) (b ++ ts) tss qs)
  | _, b, tss, _ => .values (.int64 :: (b ++ tss.flatten)) []

/-- 意味: 呼び出しに渡された表 `qs`（実行計画と列の数）から作る、外部の処理が受け取る 1 つの表。契約の形に合わなければ「なし」。 -/
def handedRel : Form → List (Rel × Nat) → Option (Rel × Nat)
  | .tables is _, qs => if qs.map (·.2) = is.map (·.length) then some (uniteRel 0 [] is qs, (Form.united is).length) else none
  | _, [q] => some q
  | _, _ => none

end Flowtract.GoogleSql.Tree
