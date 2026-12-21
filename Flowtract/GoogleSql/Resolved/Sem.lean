import Flowtract.Core.Outcome
import Flowtract.GoogleSql.Resolved.Syntax

/-!
# Flowtract.GoogleSql.Resolved.Sem — the meaning of the consumed Resolved AST fragment

A denotational semantics of `Flowtract.GoogleSql.Resolved.QueryStmt`, stated **on the tree itself**:
a scan denotes rows that are *bindings from column ids to cells*, over tables that carry
**every declared column**, also the columns whose type the value semantics does not cover.
A cell is a value (`Cell.v`) or an opaque content of such a type (`Cell.o`); the carrier
`U` of opaque contents is a parameter, so nothing can be computed from an opaque cell.

This semantics does not mention `Flowtract.GoogleSql.Query`, positions in a value-model row or
the conversion. It shares with `Flowtract.GoogleSql.Source` only the meaning of a function call
(`Registry.Apply`, the function registry), the reading of a value as BOOL
(`Value.asBool`) and the types of values, results and outcomes.

## Meaning of the nodes

* `Scan.table name cols` — one binding per row of the table: column id ↦ the cell at the
  column's position in the full row.
* `Scan.filter input pred` — the rows of `input` on which `pred` is TRUE (FALSE and NULL
  drop the row).
* `Scan.project input out computed` — every row of `input`, extended by the values of the
  computed columns (each computed on the row of `input`), restricted to the ids `out`.
* `QueryStmt` — the rows of its scan, each shown as the values of the output columns in
  order; any permutation of them (a bag; nothing in the fragment orders rows).

## Error and evaluation-freedom model (explicit modelling decision)

GoogleSQL does not fix the order in which the expressions of a statement are evaluated,
nor that an expression is evaluated only on rows that reach it: an engine may evaluate a
select expression before the filter. The model states this freedom as follows.

* **Success** is the strict reading of the tree: the filter has a value on every row of
  its input, and the computed columns have values on every row that reaches the
  projection.
* **Failure is permitted** (`Scan.MayFail`) when the table is absent, or when an
  expression of a scan node has an error on a row that *may be evaluated* at that node
  (`Scan.Spec`): a row of the node's input **before any filter below it is applied**.
  So `SELECT 1/x FROM t WHERE x != 0` may fail on a row with `x = 0`, and may also
  succeed.
* An expression has one result per row per node: a computed column is computed once and
  every use of its id sees that value.
* What has no meaning has **every** result: a reference to a column id that is not bound
  to a value cell, a call without a usable registry entry. Nothing can be proved from it;
  the conversion refuses such a tree.

Both success and failure can be permitted for the same input. A requirement must hold for
every permitted outcome, so permitting more outcomes than an engine shows is the safe
direction. That the outcomes of BigQuery for these nodes lie within this relation is not
proved here and cannot be: it is a trust boundary, as is the step from the SQL text to
the Resolved AST (the GoogleSQL analyzer).

Divergence is not a permitted outcome of this fragment.
-/

namespace Flowtract.GoogleSql.Resolved

open Flowtract
open Flowtract.GoogleSql (Value Res Env SqlError okAll Pointwise Row Table)

/-- 意味: 宣言されたテーブルの 1 つのマスの中身。値の意味論が扱える型の列なら値（`v`）、
扱えない型の列なら中身の分からないもの（`o`）。`U` は後者の中身の型で、何であってもよい。

例: `amount_cents` のマスは値 `120`。`ordered_at`（TIMESTAMP）のマスは中身の分からないもの。 -/
inductive Cell (U : Type) where
  | v (x : Value)
  | o (u : U)

/-- 意味: 宣言されたテーブルの 1 行。宣言されたすべての列のマスを、表の順に並べたもの。

例: `raw.orders` の 1 行は 6 つのマス（値 4 つと、TIMESTAMP の 2 つ）。 -/
abbrev FullRow (U : Type) := List (Cell U)

/-- 意味: 入力のデータベース（宣言されたすべての列を持つ形）。テーブル名ごとに、その行の
集まり（無ければ「存在しない」）を与える。

例: `flowtract-fixture.raw.orders` に 3 行があるデータベース。 -/
abbrev FullDb (U : Type) := String → Option (List (FullRow U))

/-- 意味: 走査が出す 1 行。列の識別番号ごとに、その列のマス（その番号の列が無ければ「なし」）を
与える対応。

例: 識別番号 1 に値 `7`、識別番号 3 に値 `120` を与える対応。 -/
abbrev Binding (U : Type) := ColId → Option (Cell U)

variable {U : Type}

/-- 意味: テーブルの 1 行から、走査が出す行（識別番号からマスへの対応）を作る。走査が挙げた
列ごとに、その列の位置のマスを、その列の識別番号に結び付ける。

例: 位置 2 の列に識別番号 3 が付いていれば、識別番号 3 は行の 3 番目のマスを指す。 -/
def bindRow : List ScanCol → FullRow U → Binding U
  | [], _ => fun _ => none
  | col :: rest, r => fun c => if col.id = c then r[col.index]? else bindRow rest r c

/-- 意味: 行に、計算した列を足す。識別番号 `ids` に値 `vs` を順に結び付け、それ以外の番号は
元の行のまま。

例: 識別番号 9 に計算結果 `121` を結び付ける。 -/
def extend (ρ : Binding U) : List ColId → List Value → Binding U
  | c :: cs, x :: xs => fun k => if c = k then some (.v x) else extend ρ cs xs k
  | _, _ => ρ

/-- 意味: 行のうち、識別番号が `out` に挙がっている列だけを残す。 -/
def restrict (out : List ColId) (ρ : Binding U) : Binding U :=
  fun c => if c ∈ out then ρ c else none

/-! ## Expressions -/

mutual
/-- `res` is a permitted result of the expression on the row `ρ`.

意味: 式の意味。走査が出す行の上で式を評価したとき、どの結果（値またはエラー）が許されるかを
定める関係。列の参照は、その識別番号に結び付いた値。値に結び付いていない番号の参照には
意味が無く、どの結果も許されるものとして扱う。関数呼び出しの意味は関数レジストリだけで決まる。

例: 識別番号 3 が値 `120` に結び付いた行の上で、`0 < #3` の許される結果は TRUE。 -/
def Expr.Sem (env : Env) (ρ : Binding U) : Expr → Res → Prop
  | .colRef c _, res =>
    match ρ c with
    | some (.v x) => res = .ok x
    | _ => True
  | .lit _ v, res => res = .ok v
  | .call f sig args, res =>
    ∃ rs, Expr.SemAll env ρ args rs ∧ env.reg.Apply env.ctx f sig rs res
/-- The expressions have the results `rs`, position by position. -/
def Expr.SemAll (env : Env) (ρ : Binding U) : List Expr → List Res → Prop
  | [], rs => rs = []
  | a :: as, rs => ∃ x rest, a.Sem env ρ x ∧ Expr.SemAll env ρ as rest ∧ rs = x :: rest
end

/-! ## Scan nodes, row by row -/

/-- What a filter makes of one row: `some ρ` — the row is kept; `none` — dropped. -/
def FilterStep (env : Env) (pred : Expr) (ρ : Binding U) (x : Option (Binding U)) : Prop :=
  ∃ v, pred.Sem env ρ (.ok v) ∧
    ((v.asBool = .ok (some true) ∧ x = some ρ) ∨ (∃ b, v.asBool = .ok b ∧ b ≠ some true ∧ x = none))

/-- The filter condition has the error `e` on the row, or a value that is not BOOL. -/
def FilterErr (env : Env) (pred : Expr) (ρ : Binding U) (e : SqlError) : Prop :=
  pred.Sem env ρ (.error e) ∨ ∃ v, pred.Sem env ρ (.ok v) ∧ v.asBool = .error e

/-- What a projection makes of one row: all computed columns have values, and the row is
extended by them and restricted to `out`. -/
def ProjectStep (env : Env) (out : List ColId) (computed : List (ColId × Expr))
    (ρ ρ' : Binding U) : Prop :=
  ∃ vs, Expr.SemAll env ρ (computed.map (·.2)) (okAll vs) ∧
    ρ' = restrict out (extend ρ (computed.map (·.1)) vs)

/-- A computed column has the error `e` on the row. -/
def ProjectErr (env : Env) (computed : List (ColId × Expr)) (ρ : Binding U) (e : SqlError) :
    Prop :=
  ∃ rs, Expr.SemAll env ρ (computed.map (·.2)) rs ∧ .error e ∈ rs

/-! ## Scans -/

/-- 意味: 走査が成功したときに出す行の並び（テーブルの行の順のまま）。絞り込みは条件が TRUE の
行だけを残し、列の計算は届いたすべての行で値を持つ。

例: 3 行のテーブルのうち、条件が TRUE の 2 行。 -/
def Scan.Rows (env : Env) (db : FullDb U) : Scan → List (Binding U) → Prop
  | .table name cols, bs => ∃ rows, db name = some rows ∧ bs = rows.map (bindRow cols)
  | .filter input pred, bs =>
    ∃ bs₀ xs, input.Rows env db bs₀ ∧ Pointwise (FilterStep env pred) bs₀ xs ∧
      bs = xs.filterMap id
  | .project input out computed, bs =>
    ∃ bs₀, input.Rows env db bs₀ ∧ Pointwise (ProjectStep env out computed) bs₀ bs

/-- 意味: 走査の上で式が評価されうる行。下にある絞り込みを**適用する前**の行で、実行エンジンは
絞り込みで落ちる行の上でも式を評価してよい、という自由を表す。

例: `WHERE x != 0` で落ちる `x = 0` の行も、その上の SELECT の式が評価されうる行である。 -/
def Scan.Spec (env : Env) (db : FullDb U) : Scan → Binding U → Prop
  | .table name cols, ρ => ∃ rows, db name = some rows ∧ ∃ r ∈ rows, ρ = bindRow cols r
  | .filter input _, ρ => input.Spec env db ρ
  | .project input out computed, ρ =>
    ∃ ρ₀, input.Spec env db ρ₀ ∧ ProjectStep env out computed ρ₀ ρ

/-- 意味: 走査がエラー `e` で失敗してよいこと。テーブルが存在しないか、走査のどこかの式が、
評価されうる行（`Scan.Spec`）の上でエラーになる。

例: `SELECT 1/x FROM t WHERE x != 0` は、`t` に `x = 0` の行があれば失敗してよい。 -/
def Scan.MayFail (env : Env) (db : FullDb U) : Scan → SqlError → Prop
  | .table name _, e => db name = none ∧ e = .unknownTable
  | .filter input pred, e =>
    input.MayFail env db e ∨ ∃ ρ, input.Spec env db ρ ∧ FilterErr env pred ρ e
  | .project input _ computed, e =>
    input.MayFail env db e ∨ ∃ ρ, input.Spec env db ρ ∧ ProjectErr env computed ρ e

/-! ## Statements -/

/-- The value shown for one output column: the value its id is bound to. An output column
whose id is not bound to a value cell has no meaning (every value is permitted). -/
def OutCell (ρ : Binding U) (oc : String × ColId) (x : Value) : Prop :=
  match ρ oc.2 with
  | some (.v v) => x = v
  | _ => True

/-- The output row of one row of the scan: the values of the output columns in order. -/
def OutRow (output : List (String × ColId)) (ρ : Binding U) (row : Row) : Prop :=
  Pointwise (OutCell ρ) output row

/-- 意味: 問い合わせ文の意味（解析器の木の側）。宣言されたすべての列を持つ入力データベース
ごとに、許される実行結果（成功して得られるテーブル、または失敗）を定める。成功は、走査の行を
出力の列の値に直したものの任意の並び順。失敗は `Scan.MayFail` が許すとき。

例: `SELECT order_id FROM raw.orders WHERE NOT is_cancelled` は、取り消されていない注文の
`order_id` を、任意の並び順で返して成功する。 -/
def QueryStmt.sem (env : Env) (q : QueryStmt) : Semantics (FullDb U) Table := fun db o =>
  (∃ bs rows t, q.scan.Rows env db bs ∧ Pointwise (OutRow q.output) bs rows ∧
      o = .success t ∧ List.Perm rows t) ∨
  (o = .failure ∧ ∃ e, q.scan.MayFail env db e)

end Flowtract.GoogleSql.Resolved
