import Flowtract.GoogleSql.Tree.Script.Sem
import Flowtract.LetterCase

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceAlter — ALTER TABLE on columns, as it is written

What ADD COLUMN, DROP COLUMN, RENAME COLUMN and ALTER COLUMN SET DATA TYPE do to a table, for the reference meaning of a script (Reference.lean). Nothing here knows that Flowtract writes the table anew.

**Sources**: docs.cloud.google.com/bigquery/docs/reference/standard-sql/data-definition-language, the pages of the four statements (read in December 2026).

| Rule | Ground |
|---|---|
| ADD COLUMN of a column that is there fails; with IF NOT EXISTS nothing happens. The other rows get NULL, or an empty array | ADD COLUMN |
| ADD COLUMN with NOT NULL fails | ADD COLUMN: "You cannot add a REQUIRED column to an existing table schema" |
| DROP, RENAME and SET DATA TYPE of a column that is not there fail; with IF EXISTS nothing happens | the three pages |
| a new name cannot be that of another column; several RENAME COLUMN are "interpreted and validated in order" | RENAME COLUMN |
| INT64 becomes NUMERIC, BIGNUMERIC or FLOAT64, NUMERIC becomes BIGNUMERIC or FLOAT64; a length can only grow or go | SET DATA TYPE |

**Where the pages are silent**, each of these is permitted by a definition:
* Whether two names that differ in the case of other letters than A to Z are one column (`Naming`).
* Several actions in one statement, unless a page shows it: ADD with ADD, DROP with DROP, RENAME with RENAME (`shown`). The others run in their order, or the statement fails.
* A new precision or scale, and a new type of a field: the conversion or an error (`widens`, `loosens`).

That the columns before are `before` belongs to the reading of the statement, like the columns in every other command: a statement is resolved for a table with these columns. Of a table whose rows have others nothing is said.
What decides outside of this, such as permissions, streaming, policies and the columns of keys, partitions and clusters, is `World.refuses`.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)

/-- 意味: テーブルの列について、文の前に分かっていること。`length` は、STRING か BYTES の長さの制限。`detailed` は、桁数か、要素やフィールドの制限があること。 -/
structure HeldColumn where
  name : String
  type : Ty
  length : Option Nat := none
  detailed : Bool := false

/-- 意味: 文の途中か後の列。`origin` は、値の元の、文の前の列の位置（先頭が 0）で、加えた列では「なし」。`casts` は、その値を順に変える型の変換。 -/
structure Column extends HeldColumn where
  origin : Option Nat
  casts : List (Ty × Ty) := []

/-- 意味: 列を変える `ALTER TABLE` の操作 1 つ。`quiet` は、`IF EXISTS` か `IF NOT EXISTS` が書かれていること。

* `add` — 列を加える。`required` は、NOT NULL が書かれていること
* `drop` — 列を消す
* `rename` — 列の名前を `name` から `new` に変える
* `retype` — 列の型を変える -/
inductive Alteration where
  | add (quiet : Bool) (column : HeldColumn) (required : Bool)
  | drop (quiet : Bool) (name : String)
  | rename (quiet : Bool) (name new : String)
  | retype (quiet : Bool) (column : HeldColumn)

/-- 意味: 2 つの名前が同じ列を指すことの、1 つの決め方。 -/
abbrev Naming := String → String → Bool

/-- 意味: 決め方が、A から Z の大文字と小文字だけが違う名前を同じとし、どの文字の大文字と小文字を無視しても違う名前を、違うとすること。その間は、どちらでもよい。 -/
def Naming.Fair (E : Naming) : Prop := ∀ a b, (a.map Char.toLower = b.map Char.toLower → E a b = true) ∧ (E a b = true → LetterCase.letterKey a = LetterCase.letterKey b)

/-- 意味: 型 `t` の列を型 `u` にできるか。`DOUBLE` は、FLOAT64 の、構文木での名前。「なし」は、文書が述べないこと（STRUCT のフィールドの型など）。 -/
def widens (t u : Ty) : Option Bool :=
  if t = u then some true else match t, u with
    | .simple "INT64", .simple "NUMERIC" | .simple "INT64", .simple "BIGNUMERIC" | .simple "INT64", .simple "DOUBLE" => some true
    | .simple "NUMERIC", .simple "BIGNUMERIC" | .simple "NUMERIC", .simple "DOUBLE" => some true
    | .simple _, .simple _ => some false
    | _, _ => none

/-- 意味: 列の制限を、`a` のものから `b` のものにできるか。「なし」は、桁数か、中の制限が関わり、ここでは決めないこと。型を変えるときの長さは、問わない。 -/
def loosens (a b : HeldColumn) : Option Bool :=
  if a.detailed || b.detailed then none else if a.type ≠ b.type then some true else match a.length, b.length with
    | _, none => some true
    | some x, some y => some (decide (x ≤ y))
    | none, some _ => some false

/-- 意味: 列 `c` を、`b` の型と制限にした結果。失敗なら「なし」。 -/
def Retyped (b : HeldColumn) (c : Column) (r : Option Column) : Prop :=
  (widens c.type b.type ≠ some false ∧ loosens c.toHeldColumn b ≠ some false ∧
    r = some { c with type := b.type, length := b.length, detailed := b.detailed, casts := if c.type = b.type then c.casts else c.casts ++ [(c.type, b.type)] }) ∨
  ((widens c.type b.type ≠ some true ∨ loosens c.toHeldColumn b ≠ some true) ∧ r = none)

/-- 意味: 操作 1 つの後の列か、失敗（「なし」）。 -/
def Alteration.Does (E : Naming) (cs : List Column) : Alteration → Option (List Column) → Prop
  | .add quiet b required, r =>
    if cs.any (fun c => E c.name b.name) then r = if quiet then some cs else none
    else r = if required then none else some (cs ++ [{ b with origin := none }])
  | .drop quiet n, r =>
    r = if cs.any (fun c => E c.name n) then some (cs.filter fun c => !E c.name n) else if quiet then some cs else none
  | .rename quiet n new, r =>
    if cs.any (fun c => E c.name n) then
      (cs.any (fun c => E c.name new) = true ∧ r = none) ∨
        ((E n new = true ∨ cs.any (fun c => E c.name new) = false) ∧ r = some (cs.map fun c => if E c.name n then { c with name := new } else c))
    else r = if quiet then some cs else none
  | .retype quiet b, r =>
    if cs.any (fun c => E c.name b.name) then ∃ xs, Each (fun c x => if E c.name b.name then Retyped b c x else x = some c) cs xs ∧ r = xs.mapM id
    else r = if quiet then some cs else none

/-- 意味: 操作を書かれた順に行った後の列か、失敗。 -/
def Reshapes (E : Naming) : List Alteration → List Column → Option (List Column) → Prop
  | [], cs, r => r = some cs
  | a :: as, cs, r => ∃ x, a.Does E cs x ∧ match x with
    | some ds => Reshapes E as ds r
    | none => r = none

/-- 意味: 1 つの文に並べてよいと、文書が示す操作の並びであること。 -/
def shown (as : List Alteration) : Bool := decide (as.length ≤ 1) ||
  as.all (fun | .add .. => true | _ => false) || as.all (fun | .drop .. => true | _ => false) || as.all fun | .rename .. => true | _ => false

/-- 意味: 文の前の列。 -/
def starting (before : List HeldColumn) : List Column := before.zipIdx.map fun (b, i) => { b with origin := some i }

/-- 意味: 列が `before` のテーブルについての文の後の列か、失敗。列の無いテーブルは無いので、すべてを消す文は、失敗しうる。 -/
def Alters (before : List HeldColumn) (as : List Alteration) (r : Option (List Column)) : Prop := ∃ E : Naming, E.Fair ∧
  (Reshapes E as (starting before) r ∨ (Reshapes E as (starting before) (some []) ∧ r = none) ∨ (shown as = false ∧ r = none))

/-- 意味: 値を、型の変換で順に変えた、許される結果。 -/
def Through (M : Meaning) : List (Ty × Ty) → Value → Except Err Value → Prop
  | [], v, r => r = .ok v
  | (t, u) :: cs, v, r => ∃ x, M.cast t u false v x ∧ match x with
    | .ok w => Through M cs w r
    | .error e => r = .error e

/-- 意味: 文の前の行 `row` からの、文の後の列 `c` の値か、エラー。加えた列の値は NULL で、テーブルに置くと、配列の列では空の配列になる。 -/
def Column.Gives (M : Meaning) (row : Stored) (c : Column) (r : Except Err Value) : Prop := ∃ v, (match c.origin with
  | some i => row i = some v
  | none => v = none) ∧ Through M c.casts v r

/-- 意味: 列の、テーブルの中での型。 -/
def heldTypes (cs : List Column) : List Core.SqlType := cs.filterMap (·.type.sql?)

/-- 意味: 列の名前、型、値のどれも、文の前と同じであること。長さの制限だけは、変わってよい。 -/
def Unchanged (before : List HeldColumn) (cs : List Column) : Prop :=
  cs.map (fun c => (c.name, c.type, c.origin, c.casts)) = (starting before).map fun c => (c.name, c.type, c.origin, c.casts)

/-- **ALTER TABLE on the columns of a table.** Rows are neither made nor lost, and a value that stays is the value that was there.

意味: 列が `before` のテーブル `name` を変える文の、後のテーブルか、エラー。`T` は、スクリプトの前のテーブルの内容、`st` は、文の前にスクリプトが書いていたもの。 -/
def Altered (M : Meaning) (T : Tables) (name : String) (before : List HeldColumn) (as : List Alteration) (st : State) (r : Except Err State) : Prop :=
  (∃ e, st.tables T name (.error e) ∧ r = .error e) ∨ (Alters before as none ∧ r = .error .argument) ∨ ∃ cs, Alters before as (some cs) ∧
    ((Unchanged before cs ∧ r = .ok st) ∨
      ¬ Unchanged before cs ∧ ∃ rows, st.tables T name (.ok rows) ∧ (∀ row ∈ rows, ∀ i < before.length, (row i).isSome = true) ∧
        ((∃ news out out', Each (fun row new => Each (fun c v => c.Gives M row (.ok v)) cs new) rows news ∧ stored (heldTypes cs) news = .ok out ∧ out'.Perm out ∧ r = .ok ((name, some out') :: st)) ∨
          ∃ row ∈ rows, ∃ c ∈ cs, ∃ e, c.Gives M row (.error e) ∧ r = .error e))

end Flowtract.GoogleSql.Tree.Reference
