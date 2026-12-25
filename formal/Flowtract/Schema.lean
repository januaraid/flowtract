/-!
# Flowtract.Schema — declared schemas of external input tables

The schema of an external input table is declared in Lean (owner decision, eighth
directive §3): column names, types, column order, mode (NULLABLE / REQUIRED / REPEATED)
and nested structure. A declaration is **data about the shape of a table** and nothing
else: this file contains no proposition about the rows of a table. What is required of
the values of an input (uniqueness of a key, a range, ...) is an assumption of a
requirement system and is stated there, never here.

Three classes of column type are kept apart (eighth directive §4):

* the core of the GoogleSQL semantics has values of it (`Translate.columnType?`);
* a type this enumeration knows but the core has no values of (NUMERIC, GEOGRAPHY, a collated
  column, ...): the declaration keeps it in full, the value model leaves the column out
  (`Translate.modelColumns`, `Translate.leftOut`);
* a type name this enumeration does not know (`ColType.other`).

Nothing of a declaration is dropped: the value model is derived from the declaration, and
the declaration itself stays the content of the outside premise "the real table has this
schema". That a column left out of the value model cannot influence the result of a translated
query is a theorem (`Tree.Realize`, used by `Verify.inputs_realized`), not a premise the user writes.

Names are compared without regard to ASCII letter case (`nameKey`). Letters outside ASCII
are compared as written; how BigQuery folds them was not examined.

Not in this file: a serialised form (JSON) of a declaration and the reading of a
declaration from a compiled Lean project.
-/

namespace Flowtract.Schema

/-- 意味: BigQuery の列のモード。NULL を許す（NULLABLE）、NULL を許さない（REQUIRED）、
同じ型の値の並び（REPEATED、つまり配列）のいずれか。

例: `order_id INT64 NOT NULL` の列は `required`。 -/
inductive Mode where
  | nullable
  | required
  | repeated
  deriving DecidableEq, Repr

mutual
/-- 意味: 宣言された列の型。値の意味論がまだ扱わない型（TIMESTAMP、STRING、STRUCT など）も
そのまま書ける。この一覧が知らない型名は `other` に名前のまま入れる。

例: `ordered_at TIMESTAMP` の型は `timestamp`。`STRUCT<city STRING, zip STRING>` は、
2 つの項目を持つ `struct`。 -/
inductive ColType where
  | bool
  | int64
  | float64
  | numeric
  | bignumeric
  | string
  | bytes
  | date
  | time
  | datetime
  | timestamp
  | interval
  | json
  | geography
  /-- `RANGE<elem>`. -/
  | range (elem : ColType)
  /-- `STRUCT<...>`: the fields in their order. -/
  | struct (fields : List Field)
  /-- A type name this enumeration does not know, as written. -/
  | other (name : String)
/-- 意味: STRUCT 型の項目 1 つ。名前、型、モードから成る。

例: `STRUCT<city STRING, zip STRING>` の 1 つ目の項目は、名前 `city`、型 STRING、モード NULLABLE。 -/
inductive Field where
  | mk (name : String) (type : ColType) (mode : Mode)
end

/-! ### Decidable equality (the type is nested and mutual; written by hand)

No `Repr` instance: the derive handler makes a `partial` function for a nested type,
which the audit of the specification rejects. -/

mutual
def ColType.beq : ColType → ColType → Bool
  | .bool, .bool => true
  | .int64, .int64 => true
  | .float64, .float64 => true
  | .numeric, .numeric => true
  | .bignumeric, .bignumeric => true
  | .string, .string => true
  | .bytes, .bytes => true
  | .date, .date => true
  | .time, .time => true
  | .datetime, .datetime => true
  | .timestamp, .timestamp => true
  | .interval, .interval => true
  | .json, .json => true
  | .geography, .geography => true
  | .range a, .range b => a.beq b
  | .struct fs, .struct gs => Field.beqList fs gs
  | .other a, .other b => a == b
  | _, _ => false
def Field.beq : Field → Field → Bool
  | .mk n t m, .mk n' t' m' => n == n' && t.beq t' && m == m'
def Field.beqList : List Field → List Field → Bool
  | [], [] => true
  | a :: as, b :: bs => a.beq b && Field.beqList as bs
  | _, _ => false
end

mutual
theorem ColType.beq_iff : ∀ a b : ColType, a.beq b = true ↔ a = b
  | .bool, b => by cases b <;> simp [ColType.beq]
  | .int64, b => by cases b <;> simp [ColType.beq]
  | .float64, b => by cases b <;> simp [ColType.beq]
  | .numeric, b => by cases b <;> simp [ColType.beq]
  | .bignumeric, b => by cases b <;> simp [ColType.beq]
  | .string, b => by cases b <;> simp [ColType.beq]
  | .bytes, b => by cases b <;> simp [ColType.beq]
  | .date, b => by cases b <;> simp [ColType.beq]
  | .time, b => by cases b <;> simp [ColType.beq]
  | .datetime, b => by cases b <;> simp [ColType.beq]
  | .timestamp, b => by cases b <;> simp [ColType.beq]
  | .interval, b => by cases b <;> simp [ColType.beq]
  | .json, b => by cases b <;> simp [ColType.beq]
  | .geography, b => by cases b <;> simp [ColType.beq]
  | .range a, b => by
    cases b with
    | range b => simp [ColType.beq, ColType.beq_iff a b]
    | _ => simp [ColType.beq]
  | .struct fs, b => by
    cases b with
    | struct gs => simp [ColType.beq, Field.beqList_iff fs gs]
    | _ => simp [ColType.beq]
  | .other a, b => by cases b <;> simp [ColType.beq]
theorem Field.beq_iff : ∀ a b : Field, a.beq b = true ↔ a = b
  | .mk n t m, .mk n' t' m' => by simp [Field.beq, ColType.beq_iff t t', and_assoc]
theorem Field.beqList_iff : ∀ as bs : List Field, Field.beqList as bs = true ↔ as = bs
  | [], bs => by cases bs <;> simp [Field.beqList]
  | a :: as, bs => by
    cases bs with
    | nil => simp [Field.beqList]
    | cons b bs => simp [Field.beqList, Field.beq_iff a b, Field.beqList_iff as bs]
end

instance : DecidableEq ColType := fun a b => decidable_of_iff _ (ColType.beq_iff a b)
instance : DecidableEq Field := fun a b => decidable_of_iff _ (Field.beq_iff a b)

/-- 意味: STRUCT の項目の名前。 -/
def Field.name : Field → String
  | .mk n _ _ => n

/-- 意味: 型の名前（診断の文に使う表記）。入れ子の中身は書かない。

例: `timestamp` は `"TIMESTAMP"`、`other "FOO"` は `"FOO"`。 -/
def ColType.name : ColType → String
  | .bool => "BOOL"
  | .int64 => "INT64"
  | .float64 => "FLOAT64"
  | .numeric => "NUMERIC"
  | .bignumeric => "BIGNUMERIC"
  | .string => "STRING"
  | .bytes => "BYTES"
  | .date => "DATE"
  | .time => "TIME"
  | .datetime => "DATETIME"
  | .timestamp => "TIMESTAMP"
  | .interval => "INTERVAL"
  | .json => "JSON"
  | .geography => "GEOGRAPHY"
  | .range _ => "RANGE"
  | .struct _ => "STRUCT"
  | .other n => n

/-- 意味: 宣言された列 1 つ。名前、型、モードのほか、型の引数（`STRING(10)` の 10 など）と
照合順序を、書かれたとおりに持つ。`pseudo` は、疑似列（`_PARTITIONTIME`、`_TABLE_SUFFIX` など）であること。疑似列は、
名前を書いた式からは読めるが、`SELECT *` には現れない。

例: `amount_cents INT64` は、名前 `amount_cents`、型 `int64`、モード `nullable` の列。 -/
structure Column where
  name : String
  type : ColType
  mode : Mode := .nullable
  /-- Type parameters such as the length of `STRING(n)`; carried as declared. -/
  params : List Nat := []
  /-- Collation, if one is declared. A collated column has no value semantics. -/
  collation : Option String := none
  /-- A pseudo column: `SELECT *` leaves it out, and an expression can read it by its name. -/
  pseudo : Bool := false
  deriving DecidableEq

/-- 意味: 宣言されたテーブル 1 つ。SQL が参照するとおりの完全な名前と、列を表の順に並べたもの。

例: `flowtract-fixture.raw.orders` と、その 6 つの列。 -/
structure Table where
  /-- The full name as the SQL refers to it (`project.dataset.table`). -/
  table : String
  /-- The columns in the order of the table. -/
  columns : List Column
  deriving DecidableEq

/-- How a declared column is shown when a value is printed for inspection: its name, the
name of its type (`ColType.name`; the fields of a STRUCT are not shown), its mode, its
parameters, its collation, and whether it is a pseudo column. Written by hand (see the note above on `Repr`); nothing in
the specification depends on it. -/
instance : Repr Column where
  reprPrec c _ := repr (c.name, c.type.name, c.mode, c.params, c.collation, c.pseudo)

instance : Repr Table where
  reprPrec t _ := repr (t.table, t.columns)

/-- 意味: 名前を比べるときの形。文字の並びにして、ASCII の英字を小文字にそろえたもの
（大文字と小文字を区別しないで比べるため）。

例: `Order_ID` と `order_id` は同じ形になる。 -/
def nameKey (s : String) : List Char := s.toList.map Char.toLower

/-- 意味: ワイルドカードテーブルの宣言であること。名前が `*` で終わる（`p.raw.events_*`）。その 1 つの宣言が、名前の始まりが合う
すべてのテーブルの行を表す。 -/
def Table.wildcard (t : Table) : Bool := t.table.toList.getLast? = some '*'

/-- 意味: ワイルドカードテーブルの宣言が、その名前のテーブルの行も表すこと。英字の大文字と小文字は区別しない。

例: `p.raw.events_*` は `p.raw.events_20240101` の行も表す。 -/
def Table.covers (t : Table) (name : String) : Bool := t.wildcard && (nameKey t.table).dropLast.isPrefixOf (nameKey name)

example : Table.covers ⟨"p.raw.events_*", []⟩ "p.raw.events_20240101" = true ∧ Table.covers ⟨"p.raw.events_*", []⟩ "p.raw.orders" = false := by decide +kernel

/-! ## Well-formedness of a declaration -/

/-- No empty name and no two names that differ only in ASCII letter case. -/
def namesOk (names : List String) : Bool :=
  names.all (· ≠ "") && decide (names.map nameKey).Nodup

mutual
/-- The fields of every STRUCT inside the type have well-formed names. -/
def ColType.wellFormed : ColType → Bool
  | .range e => e.wellFormed
  | .struct fs => namesOk (Field.names fs) && Field.wellFormedList fs
  | _ => true
def Field.wellFormedList : List Field → Bool
  | [] => true
  | .mk _ t _ :: rest => t.wellFormed && Field.wellFormedList rest
def Field.names : List Field → List String
  | [] => []
  | .mk n _ _ :: rest => n :: Field.names rest
end

/-- Every part of a name between dots has a character that is not white space; `seen`
says whether the part being read has one. An empty name has one part, which is blank. -/
def partsNotBlank : List Char → Bool → Bool
  | [], seen => seen
  | c :: cs, seen =>
    if c = '.' then seen && partsNotBlank cs false
    else partsNotBlank cs (seen || !c.isWhitespace)

/-- 意味: テーブルの宣言が形として正しいこと。テーブル名を `.` で区切ったどの部分も、空でも空白
だけでもなく、列が 1 つ以上あり、列名（STRUCT の項目名も）が空でなく、大文字と小文字の違いだけの
重複が無い。

例: `order_id` と `ORDER_ID` の 2 列を持つ宣言は正しくない。テーブル名 `p. .t` の宣言は正しくない。 -/
def Table.wellFormed (t : Table) : Bool :=
  partsNotBlank t.table.toList false && !t.columns.isEmpty && namesOk (t.columns.map (·.name)) &&
    t.columns.all (·.type.wellFormed)

/-- 意味: 宣言の一覧が形として正しいこと。どのテーブルの宣言も正しく、同じテーブル名の宣言が
2 つ無い。テーブル名は、ASCII の英字の大文字と小文字を区別しないで比べる（解析器のカタログが
テーブルを大文字と小文字の区別なしに引くので、その違いだけの 2 つの名前を、別のテーブルとして
解析器に渡すことはできない）。

例: `raw.orders` を 2 回宣言した一覧は正しくない。`raw.orders` と `raw.Orders` を宣言した一覧も
正しくない。 -/
def wellFormed (ts : List Table) : Bool :=
  ts.all (·.wellFormed) && decide (ts.map fun t => nameKey t.table).Nodup

/-- The text that says what `wellFormed` requires, for a refusal. -/
def wellFormedRule : String :=
  "a table name with an empty or blank part, a table without columns, an empty column name, two columns of one table or two tables whose names differ at most in letter case"

end Flowtract.Schema
