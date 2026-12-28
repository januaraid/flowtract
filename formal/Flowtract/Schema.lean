import Flowtract.LetterCase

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

Names are compared without regard to ASCII letter case (`nameKey`). So does a query of
BigQuery. The schema of a table has the stricter rule that no two of its columns differ only in the case of letters of
any language (`LetterCase.letterKey`), and a declaration that breaks it is refused.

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
/-- 意味: 宣言された列の型。値の意味論が無い型も、そのまま書ける。この一覧が知らない型名は `other` に名前のまま入れる。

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

/-- 意味: 型の別名 1 つ。`declares` は、スクリプトの `DECLARE` と手続きの引数に書く型の中でも、BigQuery がその名前を受け付けること。 -/
structure TypeAlias where
  name : String
  type : ColType
  declares : Bool

/-- "SQL aliases" in the documentation (data-types, read 2026-12-26). FLOAT64 has none there. Everything that reads the name of a type uses this table; the analyzer gets it with every
request (`Translate.namedTypes`), because it has only a part of the names itself. The documentation does not name the exception for DECLARE; BigQuery answered "Type not found" there and for
parameters of a procedure for names of INT64, also inside STRUCT and ARRAY (observed, 2026-12-26).

意味: 型の、公式文書にある別名の一覧。

例: `INTEGER` は INT64 で、`DECLARE` と手続きの引数には書けない。`DECIMAL` は NUMERIC で、どこにでも書ける。 -/
def typeAliases : List TypeAlias :=
  ["INT", "SMALLINT", "INTEGER", "BIGINT", "TINYINT", "BYTEINT"].map (⟨·, .int64, false⟩) ++
    [⟨"DECIMAL", .numeric, true⟩, ⟨"BIGDECIMAL", .bignumeric, true⟩, ⟨"BOOLEAN", .bool, true⟩]

/-- 意味: 大文字で書かれた名前 `s` が型の別名なら、その型。 -/
def aliased? (s : String) : Option ColType := (typeAliases.find? (·.name == s)).map (·.type)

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

/-- BigQuery has `TIMESTAMP(12)`, whose values have 12 digits after the point of a second; the model holds whole microseconds.

意味: 列が、マイクロ秒より細かい値を持てる TIMESTAMP の列であること。 -/
def Column.tooFine (c : Column) : Bool := c.type == .timestamp && c.params.any (6 < ·)

/-- 意味: テーブルを、時刻で分割する単位。時、日、月、年。 -/
inductive PartitionUnit where
  | hour
  | day
  | month
  | year
  deriving DecidableEq, Repr

/-- 意味: 分割の単位の名前（BigQuery の表記）。 -/
def PartitionUnit.name : PartitionUnit → String
  | .hour => "HOUR"
  | .day => "DAY"
  | .month => "MONTH"
  | .year => "YEAR"

/-- 意味: 分割の単位の名前から、単位。英字の大文字と小文字は区別しない。知らない名前は「なし」。 -/
def PartitionUnit.ofName? (s : String) : Option PartitionUnit :=
  [PartitionUnit.hour, .day, .month, .year].find? (·.name == s.toUpper)

/-- **Which rows of a table go by age.** When BigQuery deletes the rows of an expired partition is not known, and the documentation does not agree on where the time is counted
from: "calculated from the partition boundary in UTC", with a partition that goes some hours after its day is over, against "the partition's date plus the
integer value" of the command line tool. So the earlier moment is taken: a row can be gone when the time has passed since the start of its partition, in UTC,
and nothing ever says that it is gone.

意味: テーブルのどの行が、古さによって、いつとは分からない時点で消えうるか。

* `never` — 消えない
* `anyRow` — 分割か期限が分からないので、どの行も消えうる
* `partitions` — 列 `column` の値の時刻を `unit` で区切った分割が、その始まり（UTC）から `ms` ミリ秒を過ぎると消えうる

例: `day` 列の日ごとの分割で、期限が 30 日なら、`partitions "day" .day 2592000000`。 -/
inductive Expiry where
  | never
  | anyRow
  | partitions (column : String) (unit : PartitionUnit) (ms : Nat)
  deriving DecidableEq, Repr

/-- 意味: 行が古さによって消えることがあること。 -/
def Expiry.loses (e : Expiry) : Bool := e != .never

/-- A number of days written with digits and at most one point, in milliseconds, rounded down: a shorter time lets more rows go.

意味: 数字だけか、小数点を 1 つ持つ数字で書かれた日数を、ミリ秒にしたもの（端数は切り捨て）。ほかの書き方と、30 文字を超えるものは「なし」。

例: `30` は 2592000000。`0.5` は 43200000。`1e2` は「なし」。 -/
def daysMs? (text : String) : Option Nat :=
  let value (l : List Char) : Nat := l.foldl (fun n c => n * 10 + (c.toNat - 48)) 0
  let l := text.toList
  let whole := l.takeWhile Char.isDigit
  if whole = [] || l.length > 30 then none
  else match l.drop whole.length with
    | [] => some (value whole * 86400000)
    | '.' :: part => if part ≠ [] && part.all Char.isDigit then some (value (whole ++ part) * 86400000 / 10 ^ part.length) else none
    | _ => none

/-- 意味: 分割の列と単位、書かれた日数から、消えうる行。どちらかが分からなければ、どの行も消えうる。 -/
def Expiry.ofDays (partition : Option (String × PartitionUnit)) (days : Option String) : Expiry :=
  match partition, days.bind daysMs? with
  | some (c, u), some ms => .partitions c u ms
  | _, _ => .anyRow

/-- 意味: 宣言されたテーブル 1 つ。SQL が参照するとおりの完全な名前と、列を表の順に並べたもの。

例: `flowtract-fixture.raw.orders` と、その 6 つの列。 -/
structure Table where
  /-- The full name as the SQL refers to it (`project.dataset.table`). -/
  table : String
  /-- The columns in the order of the table. -/
  columns : List Column
  /-- The rows the table loses by age, at a time nobody knows: it has a partition expiration, or it is a wildcard table whose tables have an
  expiration. Every scan of the table can then lack any of these rows (`Translate.losing`).

  意味: どの行が、古さによって、いつとは分からない時点で消えうるか。分割の期限があるか、ワイルドカードテーブルで、名前の合うテーブルに期限があるとき。 -/
  expires : Expiry := .never
  /-- The rows are read from files or another system by every statement, and BigQuery stores none of them (an external table).

  意味: 外部テーブルであること。行は BigQuery に保存されておらず、読む文のたびに、ファイルかほかのシステムから読まれる。 -/
  external : Bool := false
  deriving DecidableEq

/-- How a declared column is shown when a value is printed for inspection: its name, the
name of its type (`ColType.name`; the fields of a STRUCT are not shown), its mode, its
parameters, its collation, and whether it is a pseudo column. Written by hand (see the note above on `Repr`); nothing in
the specification depends on it. -/
instance : Repr Column where
  reprPrec c _ := repr (c.name, c.type.name, c.mode, c.params, c.collation, c.pseudo)

instance : Repr Table where
  reprPrec t _ := repr (t.table, t.columns, t.expires, t.external)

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

example : Table.covers { table := "p.raw.events_*", columns := [] } "p.raw.events_20240101" = true ∧
    Table.covers { table := "p.raw.events_*", columns := [] } "p.raw.orders" = false := by decide +kernel

/-- Between backquotes GoogleSQL reads a backslash as the start of an escape: `` `order\x73` `` is the name `orders`. Dataform and dbt write a name there as it is.

意味: 名前の中の、逆引用符の間にそのまま書ける文字であること。逆引用符、`\`、制御文字（改行、U+0080 から U+009F も）でない。 -/
def quotedChar (c : Char) : Bool := c != '`' && c != '\\' && 0x20 ≤ c.toNat && !(0x7f ≤ c.toNat && c.toNat < 0xa0)

/-- 意味: テーブルの名前の中で、その文字だけを表す文字であること。逆引用符の間にそのまま書けて（`quotedChar`）、`$`（後がパーティションの指定）でも `*`（ワイルドカード）でもない。 -/
def plainChar (c : Char) : Bool := quotedChar c && c != '$' && c != '*'

/-- What an escape stands for is not decided, so what is certain of a name is what stands before its first character that is not plain.

意味: 名前 `written`（小文字）が、名前 `name`（小文字）を表しうること。`written` の、`plainChar` でない最初の文字より後は、何を表してもよい。`name` の `*` には、何が続いてもよい。

例: `p.raw.order\x73` は `p.raw.orders` を表しうるが、`p.raw.customers` は表しえない。 -/
def mayStandFor : (written name : List Char) → Bool
  | [], [] => true
  | [], c :: _ => c == '*'
  | c :: _, [] => !plainChar c
  | c :: r, d :: s => !plainChar c || d == '*' || c == d && mayStandFor r s

/-- **Whatever stands for the rest, a name that begins like the written one is not excluded.** The name a text denotes begins with the characters before the first one that is not plain; `rest` is
arbitrary, so nothing is supposed about how the rest is read.

題名: `plainChar` でない文字より前が同じ名前は、その文字から後が何を表すとしても、書かれた名前が表しうるものとされる

変数:
* `before` — その文字より前の部分。例: `p.raw.order`
* `c` — 初めての、その文字だけを表すのでない文字。例: `\`
* `after` — 書かれた名前の、残りの部分。例: `x73`
* `rest` — 名前の、残りの部分。例: `s` -/
theorem mayStandFor_begins {c : Char} (h : plainChar c = false) (after rest : List Char) : ∀ before : List Char, mayStandFor (before ++ c :: after) (before ++ rest) = true
  | [] => by cases rest <;> simp [mayStandFor, h]
  | x :: before => by simp [mayStandFor, mayStandFor_begins h after rest before]

/-- What GoogleSQL makes of an escape is not described here. All that is said is that the characters before it are read as they are written.

意味: 逆引用符の間に書かれた名前（左）が、名前（右）を表しうること。
* 別の文字を表しうる文字（`quotedChar` でないもの）が無ければ、書かれたとおりの名前だけを表す
* あれば、その文字より前が同じ、どの名前でもありうる -/
inductive Denotes : List Char → List Char → Prop
  | plain {w : List Char} (h : ∀ c ∈ w, quotedChar c = true) : Denotes w w
  | hidden (before : List Char) {c : Char} (h : quotedChar c = false) (after rest : List Char) : Denotes (before ++ c :: after) (before ++ rest)

theorem quotedChar_toLower {c : Char} (h : quotedChar c = false) : quotedChar c.toLower = false := by
  by_cases hc : 65 ≤ c.toNat ∧ c.toNat ≤ 90
  · refine absurd h (Bool.not_eq_false _ ▸ ?_)
    have h1 : c ≠ '`' := by rintro rfl; revert hc; decide
    have h2 : c ≠ '\\' := by rintro rfl; revert hc; decide
    unfold quotedChar
    simp only [bne_iff_ne, ne_eq, h1, h2, not_false_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, true_and]
    omega
  · have e : c.toLower = c := by
      unfold Char.toLower
      split
      · rename_i h3
        exact absurd ⟨h3.1, h3.2⟩ hc
      · rfl
    rw [e]; exact h

theorem mayStandFor_self : ∀ l : List Char, mayStandFor l l = true
  | [] => rfl
  | c :: l => by simp [mayStandFor, mayStandFor_self l]

/-- **No name that a written one can denote is excluded.**

題名: 書かれた名前が表しうる、どの名前についても、その書かれた名前は、それを表しうるものと判定される（大文字と小文字は区別しない）

変数:
* `written` — 書かれた名前。例: `p.raw.order\x73`
* `name` — それが表しうる名前。例: `p.raw.orders` -/
theorem mayStandFor_denotes {written name : List Char} (h : Denotes written name) : mayStandFor (written.map Char.toLower) (name.map Char.toLower) = true := by
  cases h with
  | plain _ => exact mayStandFor_self _
  | hidden before hc after rest =>
    rw [List.map_append, List.map_append, List.map_cons]
    refine mayStandFor_begins ?_ _ _ _
    unfold plainChar
    rw [quotedChar_toLower hc]; rfl

/-- 意味: 名前に、その文字だけを表すのでない文字（`plainChar` でないもの）があること。 -/
def unsure (name : String) : Bool := name.toList.any (!plainChar ·)

#guard let may (a b : String) := mayStandFor a.toList b.toList
  may "p.raw.order\\x73" "p.raw.orders" && may "p.raw.order\\x73" "p.raw.*" && !may "p.raw.order\\x73" "p.raw.customers" && !may "p.mart.order\\x73" "p.raw.orders" && !may "p.a" "p.ab"

/-- 意味: 読むテーブルの、点でつないだ名前として使える文字だけからなること。逆引用符の間にそのまま書けて（`quotedChar`）、`$` を含まず、`*` は最後の 1 文字（ワイルドカードテーブル）だけにある。

例: `p.raw.orders`、`p.raw.events_*` は当たる。`p.raw.order\x73`、`p.raw.t$20240101`、`p.raw.a*b` は当たらない。 -/
def readableName (name : String) : Bool :=
  name.toList.all (fun c => quotedChar c && c != '$') && !name.toList.dropLast.contains '*'

#guard readableName "p.raw.events_*" && readableName "p.raw. 注文" && !["p.raw.order\\x73", "p.raw.a\nb", "p.raw.a*b", "p.raw.t$1", "p.raw.`t"].any readableName

/-- 意味: テーブルやジョブについての情報を BigQuery が答える名前（`INFORMATION_SCHEMA` のビュー、`__TABLES__`、`__TABLES_SUMMARY__`）であること。`.` で
区切った部分のどれかが `INFORMATION_SCHEMA` であるか、`__TABLES` で始まる。英字の大文字と小文字は区別しない。その行は、パイプラインがテーブルを書くと変わる。

例: `p.raw.INFORMATION_SCHEMA.TABLES`、`p.raw.__TABLES__`。 -/
def metadataName (name : String) : Bool :=
  (name.splitOn ".").any fun p => nameKey p == "information_schema".toList || "__tables".toList.isPrefixOf (nameKey p)

/-- 意味: 情報を答える名前のうち、入力として宣言できる形であること。3 つの部分から成るか、4 つの部分から成って 3 つ目が `INFORMATION_SCHEMA` である。

例: `p.raw.INFORMATION_SCHEMA.TABLES`、`p.region-us.INFORMATION_SCHEMA.JOBS`、`p.raw.__TABLES__`。`INFORMATION_SCHEMA.TABLES` は、どのプロジェクトの
ものかが決まらないので、当たらない。 -/
def metadataNameOk (name : String) : Bool :=
  let ps := name.splitOn "."
  metadataName name && ps.all (· ≠ "") && readableName name && !name.toList.contains '*' &&
    (ps.length == 3 || ps.length == 4 && nameKey (ps.getD 2 "") == "information_schema".toList)

#guard ["p.raw.INFORMATION_SCHEMA.TABLES", "p.region-us.information_schema.JOBS", "p.INFORMATION_SCHEMA.SCHEMATA", "p.raw.__TABLES__"].all metadataNameOk
#guard metadataName "INFORMATION_SCHEMA.TABLES" && !metadataNameOk "INFORMATION_SCHEMA.TABLES" && !metadataName "p.raw.tables"

/-! ## Well-formedness of a declaration -/

/-- No empty name, none that cannot stand between backquotes as it is (`quotedChar`), and no two names that differ only in letter case, in letters of any language (`É` and `é`): BigQuery refuses such a table. -/
def namesOk (names : List String) : Bool :=
  names.all (fun n => n ≠ "" && n.toList.all quotedChar) && decide (names.map nameKey).Nodup && decide (names.map LetterCase.letterKey).Nodup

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

/-- Signs outside ASCII that are neither letters, digits, marks, connectors nor dashes: control and formatting characters, and the punctuation and
symbols of Latin-1, of general punctuation, of CJK and of the full-width forms. It is not a complete list of such signs.

意味: BigQuery が列の名前に使わせない、ASCII の外の記号の、文字の番号の範囲（両端を含む）。日本語の文でよく使う記号（`、`、`。`、`・`、`（`、`）`、`％`、`～` など）を含む。
使えない文字のすべてではない: ここに無い記号を含む名前は断らない。その名前を BigQuery が受け付けることは、SQL が BigQuery で有効であるという外部の前提に含まれる。 -/
def signRanges : List (Nat × Nat) :=
  [(0x80, 0x9f), (0xa1, 0xa9), (0xab, 0xb1), (0xb4, 0xb4), (0xb6, 0xb8), (0xbb, 0xbb), (0xbf, 0xbf), (0xd7, 0xd7), (0xf7, 0xf7),
    (0x200b, 0x200f), (0x2016, 0x2027), (0x202a, 0x202e), (0x2030, 0x203e), (0x2041, 0x2053), (0x2055, 0x205e), (0x2060, 0x206f),
    (0x3001, 0x3004), (0x3008, 0x301b), (0x301d, 0x3020), (0x3036, 0x3037), (0x303d, 0x303f), (0x309b, 0x309c), (0x30fb, 0x30fb),
    (0xff01, 0xff0c), (0xff0e, 0xff0f), (0xff1a, 0xff20), (0xff3b, 0xff3e), (0xff40, 0xff40), (0xff5b, 0xff65), (0xffe0, 0xffe6), (0xffe8, 0xffef)]

/-- The rule of the documentation of BigQuery ("Specify a schema", flexible column names): letters and digits of any language, marks, connectors, dashes,
the signs `& % = + : ' < > # |` and white space. Not permitted are `! " $ ( ) * , . / ; ? @ [ \ ] ^ `` ` `` { } ~`. Of white space only the space is taken.

意味: 列の名前に使える文字であること。ASCII では、英数字、`_`、`-`、`&`、`%`、`=`、`+`、`:`、`'`、`<`、`>`、`#`、`|`、空白。ASCII の外では、`signRanges` にある記号のほかの文字。

例: `注`、`é`、`-` は使える。`.`、`(`、`（`、`・` は使えない。 -/
def columnChar (c : Char) : Bool :=
  if c.toNat < 128 then c.isAlphanum || "_-&%=+:'<>#| ".toList.contains c
  else !signRanges.any fun r => r.1 ≤ c.toNat && c.toNat ≤ r.2

/-- 意味: BigQuery のテーブルの列の名前として書ける文字だけからなる、空でない 300 文字までの名前であること。ASCII の英字か `_` で始まらない名前は、SQL の中では逆引用符で囲む。

例: `注文番号`、`order-id`、`2024年` は当たる。`売上(円)` と空の名前は当たらない。 -/
def columnName (n : String) : Bool := n != "" && decide (n.length ≤ 300) && n.toList.all columnChar

example : columnName "注文番号" = true ∧ columnName "2024年 売上" = true ∧ columnName "売上（円）" = false ∧ columnName "a.b" = false ∧ columnName "" = false := by
  decide +kernel

/-- 意味: 列の名前に使える文字だけの名前は、逆引用符の中に、そのまま書ける: 逆引用符も `\` も改行も含まない。 -/
theorem columnName_quotable {n : String} (h : columnName n = true) : '`' ∉ n.toList ∧ '\\' ∉ n.toList ∧ '\n' ∉ n.toList := by
  simp only [columnName, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun hm => absurd (h.2 _ hm) (by decide +kernel), fun hm => absurd (h.2 _ hm) (by decide +kernel), fun hm => absurd (h.2 _ hm) (by decide +kernel)⟩

/-- 意味: BigQuery が予約していて、テーブルの列の名前にできない名前の、初めの部分（小文字で書く）。 -/
def reservedPrefixes : List String :=
  ["_partition", "_table_", "_file_", "_row_timestamp", "__root__", "_colidentifier", "_change_sequence_number", "_change_type", "_change_timestamp"]

/-- 意味: BigQuery が予約している名前であること。英字の大文字と小文字は区別しない。

例: `_PARTITIONTIME` と `_table_suffix`。`_id` はそうでない。 -/
def reservedName (n : String) : Bool :=
  let k := nameKey n
  reservedPrefixes.any fun p => p.toList.isPrefixOf k

/-- 意味: 宣言できる疑似列の名前と型。 -/
def pseudoTypes : List (String × ColType) :=
  [("_PARTITIONTIME", .timestamp), ("_PARTITIONDATE", .date), ("_TABLE_SUFFIX", .string), ("_FILE_NAME", .string)]

/-- 意味: 列の名前と、疑似列であるという印が合っていること。印のある列は、`pseudoTypes` にある名前と型を持ち、配列でなく、`_TABLE_SUFFIX` は
ワイルドカードテーブル（`wild`）だけにある。印の無い列は、予約された名前を持たない。 -/
def Column.markOk (wild : Bool) (c : Column) : Bool :=
  if c.pseudo then
    pseudoTypes.any (fun p => decide (nameKey p.1 = nameKey c.name ∧ p.2 = c.type)) &&
      (decide (c.mode ≠ .repeated) && (wild || decide (nameKey c.name ≠ nameKey "_TABLE_SUFFIX")))
  else !reservedName c.name

mutual
/-- 意味: 型の中の、REQUIRED と宣言された項目の一覧。項目ごとに、外側からの名前の並び。STRUCT でない型には無い。 -/
def ColType.requiredPaths : ColType → List (List String)
  | .struct fs => Field.requiredPaths fs
  | _ => []
/-- 意味: STRUCT の項目の並びの中の、REQUIRED と宣言された項目の一覧（入れ子の中を含む）。 -/
def Field.requiredPaths : List Field → List (List String)
  | [] => []
  | .mk n t m :: fs =>
    (if m = .required then [[n]] else []) ++ t.requiredPaths.map (n :: ·) ++ Field.requiredPaths fs
end

/-- 意味: 行がファイルかほかのシステムから読まれると、宣言が述べていること。`external` と書いてあるか、外部テーブルにしか無い疑似列 `_FILE_NAME` がある。 -/
def Table.fromOutside (t : Table) : Bool := t.external || t.columns.any fun c => c.pseudo && decide (nameKey c.name = nameKey "_FILE_NAME")

/-- 意味: BigQuery が保存する行の約束を、外部テーブルの宣言（`Table.fromOutside`）が述べていないこと。REQUIRED の列も、STRUCT の中の REQUIRED の項目も無い。ファイルの行について、BigQuery は
それを保証しないからである。値が NULL でないことが証明に要るなら、前提として書く。名前は `*` で終わらない。ワイルドカードは、外部テーブルを読めないからである。 -/
def Table.filesOk (t : Table) : Bool :=
  !t.fromOutside || (!t.wildcard && t.columns.all fun c => decide (c.mode ≠ .required) && c.type.requiredPaths.isEmpty)

/-- 意味: テーブルの宣言が形として正しいこと。テーブル名を `.` で区切ったどの部分も、空でも空白
だけでもなく、名前は逆引用符の間にそのまま書けて（`readableName`）、列が 1 つ以上あり、列名（STRUCT の項目名も）が空でなく、大文字と小文字の違いだけの
重複が無い。BigQuery が予約している名前の列は、疑似列として宣言され、ほかの列はそうでない（`Column.markOk`）。外部テーブルの宣言は、REQUIRED を持たない
（`Table.filesOk`）。

例: `order_id` と `ORDER_ID` の 2 列を持つ宣言も、`É` と `é` の 2 列を持つ宣言も正しくない。テーブル名 `p. .t` の宣言は正しくない。 -/
def Table.wellFormed (t : Table) : Bool :=
  (partsNotBlank t.table.toList false && readableName t.table) && !t.columns.isEmpty && namesOk (t.columns.map (·.name)) &&
    t.columns.all (·.type.wellFormed) && t.columns.all (·.markOk t.wildcard) && t.filesOk

#guard let ok (table column : String) := Table.wellFormed { table, columns := [{ name := column, type := .int64 }] }
  ok "p.raw.orders" "id" && ok "p.raw.events_*" "注文 id" && !ok "p.raw.order\\x73" "id" && !ok "p.raw.orders" "i\\x64" && !ok "p.raw.orders" "i\nd"

/-- 意味: 宣言の一覧が形として正しいこと。どのテーブルの宣言も正しく、同じテーブル名の宣言が
2 つ無い。テーブル名は、ASCII の英字の大文字と小文字を区別しないで比べる（解析器のカタログが
テーブルを大文字と小文字の区別なしに引くので、その違いだけの 2 つの名前を、別のテーブルとして
解析器に渡すことはできない）。

例: `raw.orders` を 2 回宣言した一覧は正しくない。`raw.orders` と `raw.Orders` を宣言した一覧も
正しくない。 -/
def wellFormed (ts : List Table) : Bool :=
  ts.all (·.wellFormed) && decide (ts.map fun t => nameKey t.table).Nodup

theorem Column.markOk_pseudo {wild : Bool} {c : Column} (h : c.markOk wild = true) : c.pseudo = reservedName c.name := by
  unfold Column.markOk at h
  split at h
  · rename_i hp
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨p, hm, hk, -⟩, -⟩ := h
    have hall : ∀ p ∈ pseudoTypes, reservedName p.1 = true := by decide +kernel
    have hr := hall p hm
    unfold reservedName at hr ⊢
    rw [hk] at hr
    rw [hp, hr]
  · rename_i hp
    simp only [Bool.not_eq_true', Bool.not_eq_true] at h hp
    rw [hp, h]

/-- 題名: 受け入れた宣言では、疑似列と印を付けた列は、BigQuery が予約している名前の列の全部であり、それだけである

変数:
* `ts` — 宣言の一覧
* `t` — その 1 つ。例: `raw.ev`
* `c` — その列。例: `_PARTITIONTIME` -/
theorem wellFormed_pseudo {ts : List Table} (h : wellFormed ts = true) : ∀ t ∈ ts, ∀ c ∈ t.columns, c.pseudo = reservedName c.name := by
  intro t ht c hc
  unfold wellFormed at h
  have h1 := List.all_eq_true.1 ((Bool.and_eq_true_iff.1 h).1) t ht
  unfold Table.wellFormed at h1
  exact Column.markOk_pseudo (List.all_eq_true.1 ((Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h1).1).2) c hc)

/-- 題名: 受け入れた宣言では、外部テーブルであると書いたものにも、疑似列 `_FILE_NAME` を持つものにも、REQUIRED の列も、STRUCT の中の REQUIRED の項目も無い

**No proof takes a value of an external table to be not NULL because of its declaration**: BigQuery wrote no such row.

変数:
* `ts` — 宣言の一覧
* `t` — その 1 つで、外部テーブル。例: `p.raw.rates`
* `c` — その列。例: `rate` -/
theorem wellFormed_external {ts : List Table} (h : wellFormed ts = true) :
    ∀ t ∈ ts, t.fromOutside = true → ∀ c ∈ t.columns, c.mode ≠ .required ∧ c.type.requiredPaths = [] := by
  intro t ht he c hc
  unfold wellFormed at h
  have h1 := List.all_eq_true.1 ((Bool.and_eq_true_iff.1 h).1) t ht
  unfold Table.wellFormed at h1
  have h2 := (Bool.and_eq_true_iff.1 h1).2
  unfold Table.filesOk at h2
  simp only [he, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h2
  exact h2.2 c hc

/-- The text that says what `wellFormed` requires, for a refusal. -/
def wellFormedRule : String :=
  "a table name with an empty or blank part, a table or column name with a backquote, a backslash or a control character, a table name with $ or with * before its end, a table without columns, an empty column name, two columns of one table whose names differ at most in letter case (in any language: É and é), two tables whose names differ at most in the case of ASCII letters, or a column whose name and mark as a pseudo column do not agree: a name BigQuery reserves (it begins with _PARTITION, _TABLE_, _FILE_, _ROW_TIMESTAMP, __ROOT__, _COLIDENTIFIER, _CHANGE_SEQUENCE_NUMBER, _CHANGE_TYPE or _CHANGE_TIMESTAMP) is only possible for the pseudo columns _PARTITIONTIME (TIMESTAMP), _PARTITIONDATE (DATE), _FILE_NAME (STRING) and, in a wildcard table, _TABLE_SUFFIX (STRING), declared with pseudo := true, and no other column may have that mark; or a table with external := true, or with the pseudo column _FILE_NAME, that has a REQUIRED column or field (BigQuery does not ensure it of rows it reads from files; state it as an assumption where a proof needs it) or a name that ends with * (a wildcard does not read external tables)"

end Flowtract.Schema
