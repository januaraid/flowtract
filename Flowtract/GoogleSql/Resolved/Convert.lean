import Flowtract.Schema
import Flowtract.GoogleSql.Source
import Flowtract.GoogleSql.Resolved.Sem

/-!
# Flowtract.GoogleSql.Resolved.Convert — from the Resolved AST to the positional query model

`convert schemas r` turns a statement of the Resolved AST model into a `Flowtract.GoogleSql.Query`
over the **value model** of its source table (the columns whose type the value semantics
covers, `Schema.Table.kept`), or refuses with a reason (`Refusal`). Accepted is exactly
the shape

    ProjectScan (FilterScan? (TableScan T))

with the conditions below; everything else is refused, never approximated.

* The table is declared, and every column the scan lists agrees with the declaration at
  its position (name, and whether the value semantics covers its type and with which
  type). A disagreement is a fault of the analyzer's output (`RefusalKind.toolFailure`),
  not an unsupported feature.
* A column whose type has no value semantics may be *listed* by the table scan (the
  analyzer always lists the full schema) but must not be read by an expression
  (`noValueRead`) and must not be an output column (`noValueOutput`).
* Computed columns of the projection must appear in the output exactly once and in the
  order of the projection's list (`computedNotInSelectOrder`). The positional model
  writes the expression at the place of the output column; an expression that is output
  twice or not at all would be evaluated twice or never there, which is a different
  meaning when an expression may fail or is not deterministic.
* A projection without a filter scan below it is converted with the condition TRUE.
* A statement without any output column is refused (`noOutputColumn`): no statement of
  GoogleSQL has none.

`erase` is the corresponding map on databases: from tables with every declared column to
tables of the value model. `derivedColumns` is the output schema of the statement, names
and types in order, computed from the tree alone.

That `convert` keeps the meaning, that the columns left out cannot influence the result
and that the derived types are the types of the converted query are the theorems of
`Flowtract.GoogleSql.Resolved.Preserve`.
-/

namespace Flowtract.GoogleSql.Resolved

open Flowtract
open Flowtract.GoogleSql (SqlType Value Row Table)

/-- 意味: 解析器の木そのものの不整合の種類。対応していない機能ではなく、解析結果が壊れている
（道具の側の失敗である）ことを表す。

例: テーブルの走査が、宣言に無い位置の列を挙げている。 -/
inductive ScopeFault where
  /-- A table scan lists a position the declared table does not have. -/
  | indexOutOfRange (table : String) (index : Nat)
  /-- A listed column disagrees with the declaration at its position (name or type). -/
  | columnDisagrees (table : String) (index : Nat)
  /-- A column id is bound by more than one column. -/
  | idBoundTwice
  /-- A column id is used that no column in scope binds. -/
  | unboundColumn (id : ColId)
  /-- A column reference states another type than the column it refers to. -/
  | refTypeDisagrees (id : ColId)
  /-- An output column is not among the columns the top projection passes on. -/
  | outputNotProjected (id : ColId)
  deriving DecidableEq, Repr

/-- 意味: 変換を断る理由。データとして持ち、文字列の解釈には頼らない。

例: TIMESTAMP の列 `ordered_at` を式が読んでいる（`noValueRead`）。 -/
inductive Refusal where
  /-- The scan tree is not `ProjectScan (FilterScan? (TableScan))`. -/
  | unsupportedShape
  /-- The statement has no output column. No statement of GoogleSQL has none, so this is a
  fault of the analyzer's output. -/
  | noOutputColumn
  /-- A computed column is not output exactly once, in the order of the projection. -/
  | computedNotInSelectOrder (id : ColId)
  /-- An expression reads a column whose type has no value semantics. -/
  | noValueRead (table column kind : String)
  /-- An output column has a type without value semantics. -/
  | noValueOutput (table column kind : String)
  /-- An output column has an analyzer-internal name (`$col1`) or no name. -/
  | outputNameInternal (name : String)
  /-- An output column name is not of the form letter or `_`, then letters, digits, `_`. -/
  | outputNameUnsupported (name : String)
  /-- An output column name begins like a name BigQuery reserves in tables. -/
  | outputNameReserved (name : String)
  /-- Two output columns have the same name up to ASCII letter case. -/
  | outputNameDuplicate (name : String)
  /-- The scanned table has no declared schema. -/
  | tableNotDeclared (table : String)
  /-- The tree is inconsistent in itself or with the declared schema. -/
  | illScoped (fault : ScopeFault)
  deriving DecidableEq, Repr

/-- 意味: 断る理由の大きな分類。対応範囲外（終了コード 4 に当たる）か、道具の失敗（解析結果の
不整合。終了コード 5 に当たる）か。 -/
inductive RefusalKind where
  | unsupported
  | toolFailure
  deriving DecidableEq, Repr

/-- 意味: 断る理由がどちらの分類に入るか。宣言の無いテーブルの走査と木の不整合は道具の失敗、
それ以外は対応範囲外。 -/
def Refusal.kind : Refusal → RefusalKind
  | .tableNotDeclared _ => .toolFailure
  | .illScoped _ => .toolFailure
  | .noOutputColumn => .toolFailure
  | _ => .unsupported

/-! ## Scope: what a column id stands for in the value model -/

/-- 意味: 走査が出す列が、値のモデルで何に当たるか。値のモデルの位置と型か、値の意味論が
扱わない型の列（列名と型の種類名つき）か。 -/
inductive Slot where
  | value (pos : Nat) (type : SqlType)
  | noValue (column kind : String)
  deriving DecidableEq, Repr

/-- Column ids in scope with what they stand for. -/
abbrev Scope := List (ColId × Slot)

/-- The first entry for the id. -/
def lookupId {β : Type} (c : ColId) : List (ColId × β) → Option β
  | [] => none
  | (k, b) :: rest => if k = c then some b else lookupId c rest

/-- The name of the type kind the analyzer states for a declared column that the request
shows it (`GoogleSql.Analyzer.typeProto?`): `ARRAY` for a REPEATED column, `DOUBLE` for FLOAT64,
otherwise the name of the declared type.

意味: 宣言された列について、解析器が走査の列に書く型の種類の名前。REPEATED の列は `ARRAY`、
FLOAT64 は `DOUBLE`、それ以外は宣言された型の名前。

例: `ordered_at TIMESTAMP` は `TIMESTAMP`。REPEATED の `tags STRING` は `ARRAY`。 -/
def declaredKind (c : Schema.Column) : String :=
  if c.mode = .repeated then "ARRAY"
  else
    match c.type with
    | .float64 => "DOUBLE"
    | t => t.name

/-- What one listed column of a table scan stands for, checked against the declaration:
the name, and the type — for a column with value semantics the value type, for a column
without it the name of the type kind (`declaredKind`), so that a scan cannot call a
declared TIMESTAMP column a STRING. -/
def slotOf (table : String) (t : Schema.Table) (col : ScanCol) : Except Refusal Slot :=
  match t.columns[col.index]? with
  | none => .error (.illScoped (.indexOutOfRange table col.index))
  | some c =>
    if c.name = col.name then
      match col.type, t.modelPos col.index with
      | .known s, some (p, s') =>
        if s = s' then .ok (.value p s) else .error (.illScoped (.columnDisagrees table col.index))
      | .noValue kind, none =>
        if kind = declaredKind c then .ok (.noValue c.name kind)
        else .error (.illScoped (.columnDisagrees table col.index))
      | _, _ => .error (.illScoped (.columnDisagrees table col.index))
    else .error (.illScoped (.columnDisagrees table col.index))

/-- The scope a table scan provides. -/
def scopeOf (table : String) (t : Schema.Table) : List ScanCol → Except Refusal Scope
  | [] => .ok []
  | col :: rest =>
    match slotOf table t col, scopeOf table t rest with
    | .ok s, .ok sc => .ok ((col.id, s) :: sc)
    | .error e, _ => .error e
    | _, .error e => .error e

/-- Consistency of the column ids of the accepted shape: no id bound twice, the projected
ids are in scope, the output columns are projected. -/
def scopeFault? (cols : List ScanCol) (out : List ColId) (computed : List (ColId × Expr))
    (output : List (String × ColId)) : Option ScopeFault :=
  let bound := cols.map (·.id) ++ computed.map (·.1)
  if bound.Nodup then
    match out.find? (fun c => decide (c ∉ bound)) with
    | some c => some (.unboundColumn c)
    | none =>
      match (output.map (·.2)).find? (fun c => decide (c ∉ out)) with
      | some c => some (.outputNotProjected c)
      | none => none
  else some .idBoundTwice

/-! ## Expressions -/

mutual
/-- 意味: 式の変換。列の参照を、識別番号から値のモデルの位置に置き換える。値の意味論が
扱わない型の列を読む式と、範囲に無い識別番号を使う式は断る。

例: 識別番号 3 が値のモデルの 3 列目（位置 2）なら、`0 < #3` は `0 < （位置 2 の列）` になる。 -/
def Expr.toSql (table : String) (sc : Scope) : Expr → Except Refusal GoogleSql.Expr
  | .colRef c t =>
    match lookupId c sc with
    | some (.value p s) =>
      if s = t then .ok (.col p) else .error (.illScoped (.refTypeDisagrees c))
    | some (.noValue column kind) => .error (.noValueRead table column kind)
    | none => .error (.illScoped (.unboundColumn c))
  | .lit t v => .ok (.lit t v)
  | .call f sig args =>
    match Expr.toSqlList table sc args with
    | .ok as => .ok (.call f sig as)
    | .error e => .error e
def Expr.toSqlList (table : String) (sc : Scope) : List Expr → Except Refusal (List GoogleSql.Expr)
  | [] => .ok []
  | a :: as =>
    match a.toSql table sc, Expr.toSqlList table sc as with
    | .ok a', .ok as' => .ok (a' :: as')
    | .error e, _ => .error e
    | _, .error e => .error e
end

/-- The model position of an output column that is a column of the table. -/
def passSlot (table : String) (sc : Scope) (id : ColId) : Except Refusal Nat :=
  match lookupId id sc with
  | some (.value p _) => .ok p
  | some (.noValue column kind) => .error (.noValueOutput table column kind)
  | none => .error (.illScoped (.unboundColumn id))

/-- The SELECT list of the positional model: for every output column, in order, the
expression of the computed column, or the position of the table column. The computed
columns are consumed in their order. -/
def selectOf (table : String) (sc : Scope) :
    List (String × ColId) → List (ColId × Expr) → Except Refusal (List GoogleSql.Expr)
  | [], [] => .ok []
  | [], (cid, _) :: _ => .error (.computedNotInSelectOrder cid)
  | (_, id) :: os, [] =>
    match passSlot table sc id, selectOf table sc os [] with
    | .ok p, .ok sel => .ok (.col p :: sel)
    | .error e, _ => .error e
    | _, .error e => .error e
  | (_, id) :: os, (cid, e) :: comp =>
    if id = cid then
      if id ∈ os.map (·.2) then .error (.computedNotInSelectOrder id)
      else
        match e.toSql table sc, selectOf table sc os comp with
        | .ok e', .ok sel => .ok (e' :: sel)
        | .error r, _ => .error r
        | _, .error r => .error r
    else if id ∈ comp.map (·.1) then .error (.computedNotInSelectOrder id)
    else
      match passSlot table sc id, selectOf table sc os ((cid, e) :: comp) with
      | .ok p, .ok sel => .ok (.col p :: sel)
      | .error r, _ => .error r
      | _, .error r => .error r

/-! ## Statements -/

/-- The condition TRUE, used when the tree has no filter scan. -/
def litTrue : Expr := .lit .bool (Value.bool true)

/-- Conversion of `ProjectScan (FilterScan (TableScan name cols) pred) out computed`. -/
def convertCore (schemas : List Schema.Table) (output : List (String × ColId)) (name : String)
    (cols : List ScanCol) (pred : Expr) (out : List ColId) (computed : List (ColId × Expr)) :
    Except Refusal GoogleSql.Query :=
  match schemas.find? (·.table == name) with
  | none => .error (.tableNotDeclared name)
  | some t =>
    match scopeOf name t cols with
    | .error e => .error e
    | .ok sc =>
      match scopeFault? cols out computed output with
      | some f => .error (.illScoped f)
      | none =>
        match pred.toSql name sc, selectOf name sc output computed with
        | .ok f, .ok sel => .ok { source := name, select := sel, filter := f }
        | .error e, _ => .error e
        | _, .error e => .error e

/-- 意味: 解析器の木から、位置で列を指すクエリのモデル（`Flowtract.GoogleSql.Query`）への変換。
受け付けるのは「列の選択・計算 ←（絞り込み）← テーブルの走査」の形だけで、それ以外と、
値の意味論が扱わない型の列を読む・出力する文は、理由をつけて断る。

例: `SELECT order_id, customer_id, amount_cents FROM raw.orders WHERE NOT is_cancelled AND
0 < amount_cents` は、値のモデルの位置 0・1・2 を選び、位置 3 と位置 2 を条件に使うクエリに
なる。 -/
def convert (schemas : List Schema.Table) (r : QueryStmt) : Except Refusal GoogleSql.Query :=
  if r.output = [] then .error .noOutputColumn
  else
    match r.scan with
    | .project (.filter (.table name cols) pred) out computed =>
      convertCore schemas r.output name cols pred out computed
    | .project (.table name cols) out computed =>
      convertCore schemas r.output name cols litTrue out computed
    | _ => .error .unsupportedShape

/-! ## From full tables to the value model -/

/-- 意味: テーブルごとに、値のモデルに残す列の位置（宣言されたテーブルでの位置、0 始まり）を
並べたもの。

例: `raw.orders` は位置 0・1・2・3 を残す（TIMESTAMP の位置 4・5 は残さない）。 -/
structure Layout where
  kept : List (String × List Nat)
  deriving DecidableEq, Repr

/-- The kept positions of the table, if the layout has the table. -/
def Layout.find (L : Layout) (name : String) : Option (List Nat) :=
  (L.kept.find? (·.1 == name)).map (·.2)

/-- 意味: 宣言の一覧から決まるレイアウト。各テーブルについて、値の意味論が扱える列の位置。 -/
def layoutOf (schemas : List Schema.Table) : Layout :=
  ⟨schemas.map fun t => (t.table, t.kept)⟩

variable {U : Type}

/-- The values at the kept positions; `none` if a kept position is missing or does not
hold a value cell. -/
def eraseRow : List Nat → FullRow U → Option Row
  | [], _ => some []
  | i :: is, r =>
    match r[i]?, eraseRow is r with
    | some (.v x), some rest => some (x :: rest)
    | _, _ => none

def eraseRows (kept : List Nat) : List (FullRow U) → Option Table
  | [] => some []
  | r :: rs =>
    match eraseRow kept r, eraseRows kept rs with
    | some a, some b => some (a :: b)
    | _, _ => none

/-- 意味: 宣言されたすべての列を持つデータベースから、値のモデルのデータベースを作る。
各テーブルの各行から、残す位置の値だけを順に取り出す。行の数と順序は変えない。レイアウトに無い
テーブルと、残す位置に値が無い行を持つテーブルは「存在しない」になる（宣言に合うデータベースでは
後者は起こらない）。

例: `raw.orders` の 6 列の行（`7`、`3`、`120`、FALSE、…、…）は、4 列の行（`7`、`3`、`120`、
FALSE）になる。 -/
def erase (L : Layout) (db : FullDb U) : GoogleSql.Database := fun name =>
  match L.find name, db name with
  | some kept, some rows => eraseRows kept rows
  | _, _ => none

/-- 意味: 1 行が宣言に合っていること。マスの数が宣言の列の数と同じで、値の意味論が扱える列の
位置には、その型の値が入っている。扱わない型の列のマスの中身は問わない。

例: `raw.orders` の宣言に対し、（`7`、`3`、`120`、FALSE、…、…）の 6 マスの行。 -/
def RowConforms (t : Schema.Table) (r : FullRow U) : Prop :=
  r.length = t.columns.length ∧
    ∀ (i : Nat) (c : Schema.Column) (s : SqlType), t.columns[i]? = some c → c.sem? = some s →
      ∃ x : Value, r[i]? = some (Cell.v x) ∧ Value.HasType x s

/-- 意味: データベースが宣言の一覧に合っていること。宣言されたテーブルが存在するなら、その
すべての行が宣言に合っている（存在しなくてもよい）。これは「実際のテーブルが宣言どおりの
スキーマを持つ」という外部の前提の、モデルの中での形である。

例: `raw.orders` のどの行も 6 マスで、INT64 と BOOL の列に値が入っているデータベース。 -/
def FullConforms (schemas : List Schema.Table) (db : FullDb U) : Prop :=
  ∀ t ∈ schemas, ∀ rows, db t.table = some rows → ∀ r ∈ rows, RowConforms t r

/-! ## Output schema -/

/-- 意味: 問い合わせの出力の列 1 つ。名前と値の型。

例: 名前 `amount_cents`、型 INT64。 -/
structure DerivedColumn where
  name : String
  type : SqlType
  deriving DecidableEq, Repr

/-- The type of an output column, from the tree alone: the type of the computed
expression, or the type the table scan states for the column. -/
def outType (table : String) (cols : List ScanCol) (computed : List (ColId × Expr))
    (id : ColId) : Except Refusal SqlType :=
  match lookupId id computed with
  | some e => .ok e.type
  | none =>
    match cols.find? (·.id == id) with
    | some col =>
      match col.type with
      | .known s => .ok s
      | .noValue kind => .error (.noValueOutput table col.name kind)
    | none => .error (.illScoped (.unboundColumn id))

def derivedTypes (table : String) (cols : List ScanCol) (computed : List (ColId × Expr)) :
    List (String × ColId) → Except Refusal (List DerivedColumn)
  | [] => .ok []
  | (n, id) :: os =>
    match outType table cols computed id, derivedTypes table cols computed os with
    | .ok s, .ok rest => .ok (⟨n, s⟩ :: rest)
    | .error e, _ => .error e
    | _, .error e => .error e

/-- A name of the form: an ASCII letter or `_`, then ASCII letters, digits or `_`. -/
def classicName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all fun d => d.isAlphanum || d == '_'

/-- Beginnings of names BigQuery reserves in tables, in lower case. -/
def reservedPrefixes : List String :=
  ["_partition", "_table_", "_file_", "_row_timestamp", "__root__", "_colidentifier"]

/-- No name, or a name that begins with `$` (the analyzer's names of anonymous columns). -/
def internalName (s : String) : Bool :=
  match s.toList with
  | [] => true
  | c :: _ => c == '$'

/-- The first reason to refuse the output column names, if there is one. `seen` holds the
names before, in the form used for comparison. -/
def nameFault? : List String → List (List Char) → Option Refusal
  | [], _ => none
  | n :: ns, seen =>
    if internalName n then some (.outputNameInternal n)
    else if !classicName n then some (.outputNameUnsupported n)
    else if reservedPrefixes.any (fun p => p.toList.isPrefixOf (Schema.nameKey n)) then
      some (.outputNameReserved n)
    else if Schema.nameKey n ∈ seen then some (.outputNameDuplicate n)
    else nameFault? ns (Schema.nameKey n :: seen)

def derivedCore (output : List (String × ColId)) (table : String) (cols : List ScanCol)
    (computed : List (ColId × Expr)) : Except Refusal (List DerivedColumn) :=
  match nameFault? (output.map (·.1)) [] with
  | some e => .error e
  | none => derivedTypes table cols computed output

/-- 意味: 問い合わせの出力スキーマ。出力の列の名前と型を、出力の順に並べたもの。解析器の木だけ
から決める。名前が無い列・解析器が内部で付けた名前（`$col1` など）の列、英数字と `_` 以外を
含む名前、BigQuery がテーブルで予約している名前、大文字と小文字の違いだけの重複、値の意味論が
扱わない型の列は、理由をつけて断る。

例: `SELECT order_id, customer_id, amount_cents FROM ...` は、3 つとも INT64 の
`order_id`、`customer_id`、`amount_cents`。 -/
def derivedColumns (r : QueryStmt) : Except Refusal (List DerivedColumn) :=
  if r.output = [] then .error .noOutputColumn
  else
    match r.scan with
    | .project (.filter (.table name cols) _) _ computed => derivedCore r.output name cols computed
    | .project (.table name cols) _ computed => derivedCore r.output name cols computed
    | _ => .error .unsupportedShape

end Flowtract.GoogleSql.Resolved
