import Flowtract.GoogleSql.Registry

/-!
# Flowtract.GoogleSql.Resolved.Syntax — the consumed fragment of the GoogleSQL Resolved AST

A typed model of the part of the Resolved AST (the output of the GoogleSQL analyzer) that
Flowtract gives a meaning to. It keeps the form of the analyzer's tree: columns are
identified by **column ids**, a table scan lists the columns it provides with their
position in the **full** declared schema, and a scan node refers to the columns of the
scan below it by id. Nothing here is positional in the sense of `Flowtract.GoogleSql.Query`;
the conversion into that positional model is `Flowtract.GoogleSql.Resolved.convert`, and that the
conversion keeps the meaning is a theorem (`Flowtract.GoogleSql.Resolved.convert_preserves`).

| Here | Resolved AST |
|---|---|
| `Scan.table` | `ResolvedTableScan` (`column_list`, `column_index_list`, `table`) |
| `Scan.filter` | `ResolvedFilterScan` (`input_scan`, `filter_expr`) |
| `Scan.project` | `ResolvedProjectScan` (`column_list`, `expr_list`, `input_scan`) |
| `Expr.colRef` | `ResolvedColumnRef` |
| `Expr.lit` | `ResolvedLiteral` |
| `Expr.call` | `ResolvedFunctionCall`, resolved to an entry of the function registry |
| `QueryStmt` | `ResolvedQueryStmt` (`output_column_list`, `query`) |

Every other node kind and every field that is not represented has no place in this model;
reading the analyzer's output into this model, and refusing what has no place, is not
part of this file.
-/

namespace Flowtract.GoogleSql.Resolved

open Flowtract.GoogleSql (SqlType Value FnRef Signature)

/-- 意味: 解析器が列に付ける識別番号。1 つの文の中で、列（テーブルの列、計算した列）を
名前ではなくこの番号で指す。

例: `raw.orders` の走査が出す `order_id` に 1、`amount_cents` に 3。 -/
abbrev ColId := Nat

/-- 意味: 走査が出す列の型。値の意味論が扱える型か、扱えない型（解析器の型の種類名つき）か。

例: INT64 の列は `known .int64`。TIMESTAMP の列は `noValue "TIMESTAMP"`。 -/
inductive Ty where
  | known (t : SqlType)
  /-- A type the value semantics does not cover; `kind` is the analyzer's name for it. -/
  | noValue (kind : String)
  deriving DecidableEq, Repr

/-- Resolved scalar expression.

意味: 名前解決を終えた式。列の参照（識別番号で指す）、定数、関数（演算子や AND・OR を含む）の
呼び出しのいずれか。

例: `0 < amount_cents`（定数 `0` と、識別番号 3 の列の参照を引数にした `<` の呼び出し）。 -/
inductive Expr where
  | colRef (c : ColId) (t : SqlType)
  | lit (t : SqlType) (v : Value)
  | call (f : FnRef) (sig : Signature) (args : List Expr)

/-! ### Decidable equality (the derive handler does not cover the nested list) -/

mutual
def Expr.beq : Expr → Expr → Bool
  | .colRef c t, .colRef c' t' => c == c' && t == t'
  | .lit t v, .lit t' v' => t == t' && v == v'
  | .call f o as, .call g o' bs => f == g && o == o' && Expr.beqList as bs
  | _, _ => false
def Expr.beqList : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => a.beq b && Expr.beqList as bs
  | _, _ => false
end

mutual
theorem Expr.beq_iff : ∀ a b : Expr, a.beq b = true ↔ a = b
  | .colRef c t, b => by cases b <;> simp [Expr.beq]
  | .lit t v, b => by cases b <;> simp [Expr.beq]
  | .call f o as, b => by
    cases b with
    | call g o' bs => simp [Expr.beq, Expr.beqList_iff as bs, and_assoc]
    | _ => simp [Expr.beq]
theorem Expr.beqList_iff : ∀ as bs : List Expr, Expr.beqList as bs = true ↔ as = bs
  | [], bs => by cases bs <;> simp [Expr.beqList]
  | a :: as, bs => by
    cases bs with
    | nil => simp [Expr.beqList]
    | cons b bs => simp [Expr.beqList, Expr.beq_iff a b, Expr.beqList_iff as bs]
end

instance : DecidableEq Expr := fun a b => decidable_of_iff _ (Expr.beq_iff a b)

/-- 意味: 式の型（解析器が決めたもの）。列の参照と定数はそこに書かれた型、関数の呼び出しは
解決済みのシグネチャの結果の型。

例: `0 < amount_cents` の型は BOOL。 -/
def Expr.type : Expr → SqlType
  | .colRef _ t => t
  | .lit t _ => t
  | .call _ sig _ => sig.ret

/-- 意味: テーブルの走査が出す列 1 つ。識別番号、宣言されたテーブル全体での位置（0 始まり）、
列名、型から成る。

例: 識別番号 3、位置 2、名前 `amount_cents`、型 INT64。 -/
structure ScanCol where
  id : ColId
  /-- Position of the column in the full declared schema of the table. -/
  index : Nat
  name : String
  type : Ty
  deriving DecidableEq, Repr

/-- 意味: 走査（行の集まりを作る処理）の木。テーブルの走査、条件による絞り込み、列の選択と
計算のいずれか。

例: `SELECT order_id FROM raw.orders WHERE NOT is_cancelled` は、テーブルの走査の上に
絞り込み、その上に列の選択が載った木になる。 -/
inductive Scan where
  /-- Reads the table: the listed columns, each bound to its id. -/
  | table (name : String) (cols : List ScanCol)
  /-- Keeps the rows of `input` on which `pred` is TRUE. -/
  | filter (input : Scan) (pred : Expr)
  /-- Computes the columns `computed` on every row of `input` and passes on the columns
  `out` (ids of `input` or of `computed`). -/
  | project (input : Scan) (out : List ColId) (computed : List (ColId × Expr))
  deriving DecidableEq

/-- 意味: 解析を終えた問い合わせ文 1 つ。走査の木と、出力する列（名前と識別番号）を出力の順に
並べたもの。

例: `SELECT order_id, customer_id, amount_cents FROM raw.orders WHERE ...` では、出力の列は
（`order_id`、1）、（`customer_id`、2）、（`amount_cents`、3）。 -/
structure QueryStmt where
  /-- The output columns in order: name and the id of the column of `scan` it shows. -/
  output : List (String × ColId)
  scan : Scan
  deriving DecidableEq

end Flowtract.GoogleSql.Resolved
