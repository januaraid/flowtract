import Flowtract.GoogleSql.Value

/-!
# Flowtract.Schema — declared schemas of external input tables

The schema of an external input table is declared in Lean (owner decision, eighth
directive §3): column names, types, column order, mode (NULLABLE / REQUIRED / REPEATED)
and nested structure. A declaration is **data about the shape of a table** and nothing
else: this file contains no proposition about the rows of a table. What is required of
the values of an input (uniqueness of a key, a range, ...) is an assumption of a
requirement system and is stated there, never here.

Three classes of column type are kept apart (eighth directive §4):

* the value semantics covers it (`Column.sem? = some _`; today BOOL and INT64, not
  repeated, not collated);
* a type this enumeration knows but the value semantics does not cover (TIMESTAMP,
  STRING, STRUCT, a repeated column, ...): the declaration keeps it in full, the value
  model leaves the column out (`Table.kept`, `Table.modelSchema`);
* a type name this enumeration does not know (`ColType.other`).

Nothing of a declaration is dropped: the value model is derived from the declaration, and
the declaration itself stays the content of the outside premise "the real table has this
schema". That a column left out of the value model cannot influence the result of a
converted query is a theorem (`Flowtract.GoogleSql.Resolved.unread_irrelevant`), not a premise the
user writes.

Names are compared without regard to ASCII letter case (`nameKey`). Letters outside ASCII
are compared as written; how BigQuery folds them was not examined.

Not in this file: a serialised form (JSON) of a declaration and the reading of a
declaration from a compiled Lean project.
-/

namespace Flowtract.Schema

open Flowtract.GoogleSql (SqlType)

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
照合順序を、書かれたとおりに持つ。

例: `amount_cents INT64` は、名前 `amount_cents`、型 `int64`、モード `nullable` の列。 -/
structure Column where
  name : String
  type : ColType
  mode : Mode := .nullable
  /-- Type parameters such as the length of `STRING(n)`; carried as declared. -/
  params : List Nat := []
  /-- Collation, if one is declared. A collated column has no value semantics. -/
  collation : Option String := none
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
parameters and its collation. Written by hand (see the note above on `Repr`); nothing in
the specification depends on it. -/
instance : Repr Column where
  reprPrec c _ := repr (c.name, c.type.name, c.mode, c.params, c.collation)

instance : Repr Table where
  reprPrec t _ := repr (t.table, t.columns)

/-- Value-level type of the column, if the value semantics covers it.

意味: この列の値を、値の意味論（`Flowtract.GoogleSql.Value`）が扱えるなら、その型。扱えない型、
REPEATED の列、照合順序つきの列は「なし」。

例: `amount_cents INT64` は INT64。`ordered_at TIMESTAMP` は「なし」。 -/
def Column.sem? (c : Column) : Option SqlType :=
  match c.type, c.mode, c.collation with
  | .bool, .nullable, none => some .bool
  | .bool, .required, none => some .bool
  | .int64, .nullable, none => some .int64
  | .int64, .required, none => some .int64
  | _, _, _ => none

/-- The columns the value model keeps, from position `n` on: position in the declared
table and value type. -/
def keptFrom : Nat → List Column → List (Nat × SqlType)
  | _, [] => []
  | n, c :: cs =>
    match c.sem? with
    | some s => (n, s) :: keptFrom (n + 1) cs
    | none => keptFrom (n + 1) cs

/-- 意味: 値のモデルに残す列の一覧。宣言されたテーブルでの位置（0 始まり）と値の型の組を、
表の順に並べたもの。値の意味論が扱える列はすべて残り、扱えない列だけが外れる（クエリが
読むかどうかには依らない）。

例: 列が（INT64、TIMESTAMP、BOOL）なら、（0、INT64）と（2、BOOL）。 -/
def Table.keptTyped (t : Table) : List (Nat × SqlType) := keptFrom 0 t.columns

/-- 意味: 値のモデルに残す列の、宣言されたテーブルでの位置（0 始まり）を表の順に並べたもの。

例: 列が（INT64、TIMESTAMP、BOOL）なら、0 と 2。 -/
def Table.kept (t : Table) : List Nat := t.keptTyped.map (·.1)

/-- 意味: 値のモデルでのテーブルのスキーマ。残した列の型を順に並べたもの。

例: 列が（INT64、TIMESTAMP、BOOL）なら、（INT64、BOOL）。 -/
def Table.modelSchema (t : Table) : Flowtract.GoogleSql.Schema := t.keptTyped.map (·.2)

/-- 意味: 値のモデルの位置（0 始まり）のうち、宣言のモードが REQUIRED の列に当たるものの一覧。値の
モデルに残らない列（値の意味論が扱わない型、REPEATED、照合順序つき）は、REQUIRED と宣言されていても、
ここには現れない。STRUCT の項目の REQUIRED も同じである（STRUCT の列は値のモデルに残らない）。

例: 列が（INT64 REQUIRED、TIMESTAMP REQUIRED、BOOL、INT64 REQUIRED）なら、値のモデルは（INT64、BOOL、
INT64）で、この一覧は 0 と 2。 -/
def Table.modelRequired (t : Table) : List Nat :=
  (List.range t.kept.length).filter fun p =>
    match t.kept[p]? with
    | some i => (t.columns[i]?).any fun c => decide (c.mode = .required)
    | none => false

/-- 題名: 値のモデルの位置が REQUIRED の一覧にあるのは、その位置の宣言の列が REQUIRED のとき、かつそのときに限る

**The listed positions are exactly the kept columns declared REQUIRED.**

**この一覧は、値のモデルに残る REQUIRED の列を、過不足なく挙げる。** 値のモデルの位置 `p` が一覧にある
のは、その位置に当たる宣言の列のモードが REQUIRED であるとき、かつそのときに限る。

変数:
* `t` — テーブルの宣言。例: 6 列の `raw.orders` の宣言
* `p` — 値のモデルの位置。例: 2
* `i` — その列の、宣言での位置。例: 2
* `c` — その宣言の列。例: `amount_cents INT64 NOT NULL` -/
theorem Table.mem_modelRequired {t : Table} {p : Nat} :
    p ∈ t.modelRequired ↔
      ∃ i c, t.kept[p]? = some i ∧ t.columns[i]? = some c ∧ c.mode = .required := by
  simp only [Table.modelRequired, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨-, h⟩
    cases hk : t.kept[p]? with
    | none => simp [hk] at h
    | some i =>
      simp only [hk, Option.any_eq_true, decide_eq_true_eq] at h
      obtain ⟨c, hc, hm⟩ := h
      exact ⟨i, c, rfl, hc, hm⟩
  · rintro ⟨i, c, hk, hc, hm⟩
    exact ⟨(List.getElem?_eq_some_iff.1 hk).1, by simp [hk, hc, hm]⟩

/-- The names of the columns whose declared mode REQUIRED the proof goals rely on.

意味: 宣言のモード REQUIRED が証明目標の前提になっている列（値のモデルに残る REQUIRED の列）の名前。
報告が、実際のテーブルで確認する列として挙げる。 -/
def Table.requiredNames (t : Table) : List String :=
  t.modelRequired.filterMap fun p => (t.kept[p]?).bind fun i => (t.columns[i]?).map (·.name)

/-- 題名: 報告が挙げる REQUIRED の列の名前は、値のモデルに残る列のうち、REQUIRED と宣言されたものの名前とちょうど一致する

変数:
* `t` — 外部入力テーブルの宣言。例: `raw.orders`
* `n` — 列の名前。例: `order_id`
* `p` — 値のモデルの中での列の位置。例: 0
* `i` — 宣言の中での列の位置。例: 0
* `c` — その位置の列の宣言。例: `order_id INT64 REQUIRED` -/
theorem Table.mem_requiredNames (t : Table) (n : String) : n ∈ t.requiredNames ↔
    ∃ (p i : Nat) (c : Column), t.kept[p]? = some i ∧ t.columns[i]? = some c ∧
      c.mode = .required ∧ c.name = n := by
  simp only [Table.requiredNames, List.mem_filterMap, Table.mem_modelRequired]
  constructor
  · rintro ⟨p, ⟨i, c, hk, hc, hm⟩, h⟩
    simp [hk, hc] at h
    exact ⟨p, i, c, hk, hc, hm, h⟩
  · rintro ⟨p, i, c, hk, hc, hm, rfl⟩
    exact ⟨p, ⟨i, c, hk, hc, hm⟩, by simp [hk, hc]⟩

/-- Position in the list and type of the entry for declared position `i`. -/
def posIn (i : Nat) : List (Nat × SqlType) → Option (Nat × SqlType)
  | [] => none
  | (j, s) :: rest =>
    if j = i then some (0, s)
    else
      match posIn i rest with
      | some (p, s') => some (p + 1, s')
      | none => none

/-- 意味: 宣言されたテーブルの位置 `i` の列が、値のモデルの何番目の列になるかと、その型。
値のモデルに残らない列（と、存在しない位置）は「なし」。

例: 列が（INT64、TIMESTAMP、BOOL）なら、位置 2 は（1、BOOL）、位置 1 は「なし」。 -/
def Table.modelPos (t : Table) (i : Nat) : Option (Nat × SqlType) := posIn i t.keptTyped

theorem posIn_get : ∀ {l : List (Nat × SqlType)} {i p : Nat} {s : SqlType},
    posIn i l = some (p, s) → l[p]? = some (i, s)
  | [], _, _, _, h => by cases h
  | (j, s₀) :: rest, i, p, s, h => by
    simp only [posIn] at h
    by_cases hj : j = i
    · simp only [hj, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [hj]
    · simp only [hj, ↓reduceIte] at h
      cases hr : posIn i rest with
      | none => simp [hr] at h
      | some x =>
        obtain ⟨p', s'⟩ := x
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simpa using posIn_get hr

/-- A model position found for a declared position is that column's place in `kept` and
in `modelSchema`. -/
theorem Table.modelPos_spec {t : Table} {i p : Nat} {s : SqlType}
    (h : t.modelPos i = some (p, s)) : t.kept[p]? = some i ∧ t.modelSchema[p]? = some s := by
  have := posIn_get h
  simp [Table.kept, Table.modelSchema, this]

theorem keptFrom_mem : ∀ (cs : List Column) (n i : Nat) (s : SqlType),
    (i, s) ∈ keptFrom n cs → n ≤ i ∧ ∃ c, cs[i - n]? = some c ∧ c.sem? = some s
  | [], _, _, _, h => by simp [keptFrom] at h
  | c :: cs, n, i, s, h => by
    have tail : (i, s) ∈ keptFrom (n + 1) cs →
        n ≤ i ∧ ∃ c', (c :: cs)[i - n]? = some c' ∧ c'.sem? = some s := by
      intro h'
      obtain ⟨hle, c', hc', hs'⟩ := keptFrom_mem cs (n + 1) i s h'
      refine ⟨by omega, c', ?_, hs'⟩
      have : i - n = (i - (n + 1)) + 1 := by omega
      rw [this, List.getElem?_cons_succ]
      exact hc'
    simp only [keptFrom] at h
    cases hc : c.sem? with
    | none =>
      simp only [hc] at h
      exact tail h
    | some s₀ =>
      simp only [hc, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · exact ⟨Nat.le_refl _, c, by simp, hc⟩
      · exact tail h

/-- Every kept position is a declared column whose type the value semantics covers. -/
theorem Table.keptTyped_mem {t : Table} {i : Nat} {s : SqlType} (h : (i, s) ∈ t.keptTyped) :
    ∃ c, t.columns[i]? = some c ∧ c.sem? = some s := by
  obtain ⟨-, c, hc, hs⟩ := keptFrom_mem t.columns 0 i s h
  exact ⟨c, by simpa using hc, hs⟩

/-! ## Well-formedness of a declaration -/

/-- 意味: 名前を比べるときの形。文字の並びにして、ASCII の英字を小文字にそろえたもの
（大文字と小文字を区別しないで比べるため）。

例: `Order_ID` と `order_id` は同じ形になる。 -/
def nameKey (s : String) : List Char := s.toList.map Char.toLower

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
