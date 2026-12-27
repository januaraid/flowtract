import Flowtract.GoogleSql.Tree.Pipeline

/-!
# Flowtract.GoogleSql.Tree.Script.Syntax — statements that are no queries

The resolved trees of the statements a script is made of. Their expressions and scans are those of a query (`Expr`, `Scan`,
`Stmt`). Three things are written out here that the analyzer writes in a shorter way; the reader fills them in.

* A new row has **one expression for every column of the table**, in the order of the table: a column that INSERT leaves out has
  the constant NULL, a column that UPDATE leaves alone has none (`UPDATE`) or itself (`MERGE`).
* Every source of an INSERT is a scan with the expressions of its new rows. `VALUES (1, 'a'), (2, 'b')` has two sources, each a
  scan of one row without columns.
* A clause of a MERGE without a condition has the constant TRUE, and `UPDATE … FROM` is a MERGE with the condition of its WHERE
  and one clause for a target row with a partner.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value)

/-- What a declared column accepts, beside its type.

意味: 列に書き込める値の制限。`required` は NULL を受け付けない列、`length` は STRING(L) と BYTES(L) の L。`digits` は NUMERIC(P, S) と
BIGNUMERIC(P, S) の P と S で、値を断るのではなく丸めるので、書く式のほうに当てはめる（`Limit.rounded`）。`even` は、`digits` のある列の、
書かれた丸め方が ROUND_HALF_EVEN かどうか。どこにも書かれていなければ「なし」で、ちょうど中間の値は 0 から遠いほうに丸める。
`inside` は、配列や STRUCT の列の、要素や欄に書かれた制限。これも、書く式のほうに当てはめる。`unsaid` は、その中で、桁数の指定があり、丸め方がどこにも書かれていない所。 -/
structure Limit where
  required : Bool := false
  length : Option Nat := none
  digits : Option (Int × Option Int) := none
  even : Option Bool := none
  inside : Option Core.Conv := none
  unsaid : List String := []
  deriving DecidableEq, Repr

/-- The table a statement changes.

意味: 文が変えるテーブル。`cols` は、文の中でのテーブルの列で、宣言のすべての列を、宣言の順に持つ。`limits` は、列ごとの、
書き込める値の制限（書かれていない列には制限が無い）。 -/
structure Target where
  name : String
  cols : List Col
  limits : List Limit := []

/-- 意味: テーブルの列の識別番号。 -/
def Target.ids (t : Target) : List ColId := t.cols.map (·.id)

/-- 意味: テーブルのすべての行を、すべての列とともに読む走査。 -/
def Target.scan (t : Target) : Scan := .table ⟨t.cols, false, []⟩ t.name "" (List.range t.cols.length)

/-- 意味: MERGE の結合の結果の行が、どの行からできたか。`both` は対応する組、`target` は、対応するソースの行が無いテーブルの行
（NOT MATCHED BY SOURCE）、`source` は、対応するテーブルの行が無いソースの行（NOT MATCHED BY TARGET）。 -/
inductive Side where
  | both | target | source
  deriving DecidableEq, Repr

/-- 意味: MERGE の WHEN の句 1 つ。`side` の行のうち、`cond` が TRUE のものに当てはまる。`act` は、行の新しい値の式（列ごとに 1 つ。
UPDATE か INSERT）。無ければ DELETE。 -/
structure Clause where
  side : Side
  cond : Expr
  act : Option (List Expr)

/-- **A statement that changes the rows of a table.**

意味: テーブルの行を変える文。

* `insert` — 行を加える。`sources` は、行を作る走査と、その行ごとの新しい行の式（列ごとに 1 つ）。
* `update` — `cond` が TRUE の行の値を変える。`sets` は、列ごとの新しい値の式。変えない列では「なし」。
* `delete` — `cond` が TRUE の行を除く。
* `truncate` — すべての行を除く。
* `merge` — ソースの行と結合し、結果の行ごとに、最初に当てはまる句を行う。 -/
inductive Dml where
  | insert (sources : List (Scan × List Expr))
  | update (cond : Expr) (sets : List (Option Expr))
  | delete (cond : Expr)
  | truncate
  | merge (source : Scan) (on : Expr) (clauses : List Clause)

/-- 意味: 同じ名前のテーブルが既にあるときの、CREATE TABLE の働き。`new` はエラー、`replace` は置き換え、`keep` は何もしない
（IF NOT EXISTS）。 -/
inductive CreateMode where
  | new | replace | keep
  deriving DecidableEq, Repr

/-- **One statement of a script.**

意味: スクリプトの文 1 つ。

* `dml` — テーブルの行を変える文。
* `create` — 問い合わせの結果からテーブルを作る。`temp` は、スクリプトの間だけのテーブル。列の名前は、問い合わせの出力の名前。
* `empty` — 列だけを書いて、空のテーブルを作る。
* `drop` — テーブルを消す。`quiet` は IF EXISTS。
* `set` — 変数に値を入れる。DECLARE も同じ。`query` は、変数の数だけの列を持つ 1 行を返す問い合わせ。変数は、1 行 1 列の
  テーブルとして持ち、変数を読む式は、そのテーブルを読むサブクエリである。
* `assert` — `query` は、条件の値だけの 1 行を返す問い合わせ。TRUE でなければエラー。
* `query` — 結果を誰も読まない問い合わせ。エラーにはなりうる。`beside` なら、書かれた文ではなく、次の文の一部である計算（`Target.beside`）。次の文と同じ時点の内容を読む。
* `gated` — 変数 `flag` が TRUE のときだけ行う文。スクリプトの `IF` と `CASE` の分岐の中の文である。行を変える文、変数に値を入れる文、ASSERT、結果を誰も読まない
  問い合わせだけが、この形になる。 -/
inductive Command where
  | dml (target : Target) (change : Dml)
  | create (name : String) (mode : CreateMode) (temp : Bool) (query : Stmt)
  | empty (name : String) (mode : CreateMode) (temp : Bool) (cols : List Col)
  | drop (name : String) (quiet : Bool)
  | set (names : List String) (query : Stmt)
  | assert (query : Stmt)
  | query (beside : Bool) (query : Stmt)
  | gated (flag : String) (c : Command)

/-- 意味: 文が内容を書くテーブルと変数の名前。 -/
def Command.writes : Command → List String
  | .dml t _ => [t.name]
  | .create n .. | .empty n .. => [n]
  | .set ns _ => ns
  | .gated _ c => c.writes
  | .drop .. | .assert _ | .query .. => []

/-- **What stays as it is where the statement is not run.** No case for the rest: a new kind of statement has to say here whether it can stand under a condition.

意味: 条件の付いた文を行わないときに、いまの内容のまま残すテーブルと変数。`Command.writes` と同じ順。変数は、1 列のテーブルとして書く。条件を付けられない文では「なし」。 -/
def Command.kept : Command → Option (List Target)
  | .dml t _ => some [t]
  | .set ns q => some ((ns.zip q.output).map fun p => ⟨p.1, [p.2.2], []⟩)
  | .assert _ | .query .. => some []
  | .create .. | .empty .. | .drop .. | .gated .. => none

/-- 意味: 書かれた文ではなく、次の文の一部であること。 -/
def Command.isBeside : Command → Bool
  | .query b _ => b
  | .gated _ c => c.isBeside
  | .dml .. | .create .. | .empty .. | .drop .. | .set .. | .assert _ => false

/-- 意味: 文が消すテーブルの名前。DROP のほかの文では、空。 -/
def Command.dropped : Command → List String
  | .drop n .. => [n]
  | .gated _ c => c.dropped
  | .dml .. | .create .. | .empty .. | .set .. | .assert _ | .query .. => []

end Flowtract.GoogleSql.Tree
