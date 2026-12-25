import Flowtract.GoogleSql.Core.ViewReads
import Flowtract.Adapter
import Flowtract.Schema.Json
import Flowtract.Schema.Nested
import Flowtract.GoogleSql.Tree.ConvViews
import Flowtract.GoogleSql.Tree.Script.Apart
import Flowtract.GoogleSql.Analyzer.Pinned
import Flowtract.Translate.Document
import Flowtract.Translate.ReadNames

/-!
# Flowtract.Translate.Delivered — what a translation hands to the verification

One value, `Delivered`, holds everything the verification takes from the conversion of the
compiled SQL: what every node of the closure runs, in every case, as plans of the core with their column types, the declared
inputs, the contracts that the closure calls, the sizes that need a premise and where they come
from, and what was identified on the way.

A contract contains propositions of the project's author, so a run of the tool cannot hold it as
a value. What it holds is the part that is data (`ContractDecl`) and the position in the constant
the project names. The goals refer to the constant itself; `Delivered.ContractsOk` is the statement
that the two agree, and it is to be checked by the kernel with the goals.

`Delivered.Checked` is what the conversion checks of its own result; it is decidable. The rest is evidence of the author.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql
open Flowtract.GoogleSql.Core (Rel SqlType Closure Callee Form RowCount Same SizeKind Views Stage Stages Segment Branch)

/-! ## Inputs -/

mutual
/-- 意味: 宣言された列の型の、値の意味。解析器の知らない型と、DATE、DATETIME、TIMESTAMP のほかの RANGE は「なし」。 -/
def valueType? : Schema.ColType → Option SqlType
  | .bool => some .bool
  | .int64 => some .int64
  | .float64 => some .float64
  | .string => some .string
  | .date => some .date
  | .timestamp => some .timestamp
  | .json => some .json
  | .numeric => some .numeric
  | .bignumeric => some .bignumeric
  | .bytes => some .bytes
  | .time => some .time
  | .datetime => some .datetime
  | .interval => some .interval
  | .geography => some .geography
  | .range .date => some (.range .date)
  | .range .datetime => some (.range .datetime)
  | .range .timestamp => some (.range .timestamp)
  | .struct fs => (fieldTypes? fs).map .struct
  | _ => none
/-- The fields of a STRUCT; none if one of them has no value semantics. -/
def fieldTypes? : List Schema.Field → Option (List (String × SqlType))
  | [] => some []
  | .mk n t m :: fs => do
    let t ← valueType? t
    let fs ← fieldTypes? fs
    pure ((n, if m = .repeated then .array t else t) :: fs)
end

/-- 意味: 列 1 つの、値の意味。照合順序を持つ列には無い。REPEATED の列は配列。 -/
def columnType? (c : Schema.Column) : Option SqlType :=
  if c.collation.isSome then none
  else (valueType? c.type).map fun t => if c.mode = .repeated then .array t else t

/-- 意味: モデルに入る列。値の意味を持つ列だけを、宣言の順に並べる。モデルの行での列の位置は、この並びでの位置。 -/
def modelColumns (t : Schema.Table) : List (Schema.Column × SqlType) :=
  t.columns.filterMap fun c => (columnType? c).map (c, ·)

/-- 意味: モデルに入らない列。文が読んでいれば、変換は断る。 -/
def leftOut (t : Schema.Table) : List Schema.Column := t.columns.filter fun c => (columnType? c).isNone

/-- 意味: NULL にならないと宣言された列の、モデルの行での位置。REPEATED の列も、NULL にはならない。 -/
def requiredColumns (t : Schema.Table) : List Nat :=
  (modelColumns t).zipIdx.filterMap fun x => if x.1.1.mode = .nullable then none else some x.2

/-! ### What is said of an input table outside -/

/-- 意味: NULL にならないことが証明の前提になる、REQUIRED と宣言された列と、列の STRUCT の中の REQUIRED の項目。どれも、列から
その場所までの名前の並びで表す。モデルに入る列だけを数える。

例: `order_id INT64 REQUIRED` は `order_id` だけの並び。`address STRUCT<city STRING REQUIRED>` は `address`、`city` の並び。 -/
def requiredNames (t : Schema.Table) : List (List String) :=
  Schema.Field.requiredPaths ((modelColumns t).map fun x => .mk x.1.name x.1.type x.1.mode)

/-- 題名: 外部で確認する前提に挙げる REQUIRED の場所は、モデルに入る列のうち REQUIRED のものと、その列の STRUCT の中の REQUIRED の項目の全部であり、それだけである

列については、証明の前提で NULL にならないとする REQUIRED の列と、過不足なく同じである。REPEATED の列も NULL にならない。それは、宣言された
型とモードを実際のテーブルが持つことの一部である。

変数:
* `t` — 宣言されたテーブル。例: `raw.orders`
* `p` — 列からの名前の並び。例: `order_id` だけの並び、`address` と `city` の並び
* `i` — モデルの行での列の位置。例: 0
* `x` — 宣言された列とその値の型
* `fs` — 列の STRUCT の項目の宣言
* `q` — その STRUCT の中の、項目までの名前の並び -/
theorem mem_requiredNames (t : Schema.Table) (p : List String) : p ∈ requiredNames t ↔
    (∃ i ∈ requiredColumns t, ∃ x, (modelColumns t)[i]? = some x ∧ x.1.mode = .required ∧ p = [x.1.name]) ∨
      ∃ x ∈ modelColumns t, ∃ fs q, x.1.type = .struct fs ∧ Schema.RequiredAt fs q ∧ p = x.1.name :: q := by
  rw [requiredNames, Schema.mem_requiredPaths]
  constructor
  · intro h
    cases h with
    | here h =>
      obtain ⟨x, hx, he⟩ := List.mem_map.1 h
      simp only [Schema.Field.mk.injEq] at he
      obtain ⟨rfl, -, hm⟩ := he
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      exact .inl ⟨i, List.mem_filterMap.2 ⟨((modelColumns t)[i], i), by simp [List.mem_zipIdx_iff_getElem?, hi], by simp [hm]⟩,
        _, List.getElem?_eq_getElem hi, hm, rfl⟩
    | inside h hq =>
      obtain ⟨x, hx, he⟩ := List.mem_map.1 h
      simp only [Schema.Field.mk.injEq] at he
      obtain ⟨rfl, ht, -⟩ := he
      exact .inr ⟨x, hx, _, _, ht, hq, rfl⟩
  · rintro (⟨i, -, x, hx, hm, rfl⟩ | ⟨x, hx, fs, q, ht, hq, rfl⟩)
    · exact .here (t := x.1.type) (List.mem_map.2 ⟨x, List.mem_of_getElem? hx, by simp [hm]⟩)
    · exact .inside (m := x.1.mode) (List.mem_map.2 ⟨x, hx, by simp [ht]⟩) hq

/-- 意味: REQUIRED の場所についての文の、名前と「NULL を持たない」の後に続く部分。 -/
def requiredText : String :=
  " is a premise of every proof goal Flowtract generates from this model, taken from the declared mode REQUIRED: confirm that the column of the real table has the mode REQUIRED (an enforced constraint of BigQuery; PRIMARY KEY and other constraints that are not enforced are not such a premise), and that no data masking shows the account of the run a NULL in it."

/-- 意味: STRUCT の中の REQUIRED の項目を挙げたときに加える文。 -/
def nestedRequiredText : String :=
  " A name with a dot is a field inside a STRUCT, written after the names of the column and of the fields around it: it holds no NULL in any STRUCT that is there, also where the STRUCT is an element of an array; where the STRUCT itself is NULL, nothing is asked of it. Confirm that such a field of the real table has the mode REQUIRED."

/-- What the mode REQUIRED of the declared columns and of the fields inside a STRUCT means for the proofs, in words; empty for
a table without one in the value model.

意味: 宣言のモード REQUIRED が証明の前提になっている列と STRUCT の中の項目（値のモデルに残るもの）を挙げ、実際のテーブルが
そのモードを持つことを外部で確認する必要があることを述べた文。そのようなものが無ければ空。 -/
def requiredStatement (t : Schema.Table) : String :=
  let names := requiredNames t
  if names.isEmpty then "" else
    " That " ++ ", ".intercalate (names.map (".".intercalate ·)) ++
      (if names.length == 1 then " holds" else " hold") ++ " no NULL" ++ requiredText ++
      (if names.any (·.length > 1) then nestedRequiredText else "")

/-- 意味: 疑似列、ワイルドカードテーブル、行が期限で消えるテーブルについて、宣言が述べていることの文。どれも無ければ空。 -/
def pseudoStatement (t : Schema.Table) : String :=
  (if t.columns.any (·.pseudo) then
    " The columns marked as pseudo columns are the exception: BigQuery itself gives them to the table, SELECT * leaves them out, and the schema of the real table does not list them. Confirm that the table has them, and that one with the mode REQUIRED here is never NULL, which is always so for _TABLE_SUFFIX of a wildcard table. Nothing else is assumed of their values beyond the type." else "") ++
  (if t.wildcard then
    " The name ends with *: the table stands for all tables whose names begin with what is before it, at the moment a query reads it. Its rows are the rows of all of them, a column that one of them lacks is NULL there, and _TABLE_SUFFIX is the rest of the name of the table of the row. BigQuery takes the columns from the newest of these tables: confirm the columns listed here with that one, and that every column, and every field inside a STRUCT, of the mode REQUIRED here is in all of them with that mode. Confirm as well that a column has the same type in every one of these tables that has it, that every REPEATED column listed here is in all of them (the model has no NULL array in the rows of an input), that no view has such a name, and that the tables may be read together with their partitioning and clustering. BigQuery reads all of them for this, also those that a condition on _TABLE_SUFFIX leaves out, and otherwise the query can fail or give NULL for an array." else "") ++
  match t.expires with
  | .never => ""
  | .anyRow =>
    " The table loses rows by age: BigQuery deletes the rows of old partitions, or, if the name ends with *, old tables of that name, at a time that is not known. The formal model allows that any of its rows are gone, for every place that reads the table different ones; nothing is assumed of the number of days. If the name ends with *, confirm that at least one of the tables is there at every read. Where this table is declared without an expiration, or with a narrower one, the expiration is that of another declaration of the same rows: a wildcard table that stands for this table, or a table that this wildcard table stands for."
  | .partitions c u ms =>
    " The table loses rows by age: BigQuery deletes the rows of old partitions, at a time that is not known. Declared is that the table is partitioned by the column " ++ c ++ " by " ++ u.name ++
      ", in UTC, and that a partition expires " ++ toString ms ++ " milliseconds after its start, the earlier of the two readings of the documentation. The formal model allows that the rows whose partition can have reached that age are gone, also the rows without a value in that column and those outside the years 1960 to 2159, for every place that reads the table different ones; if the declared column is no DATE, DATETIME or TIMESTAMP column of the table, any rows. Confirm that the table has this partitioning, and that its expiration is and was never shorter."

/-- 意味: 入力テーブルのスキーマの前提のうち、列の照合順序についての文。 -/
def noCollationText : String :=
  " A column listed without a collation has none, also not through a default collation of its table or dataset."

/-- 意味: STRUCT の列があるときに加える文。項目の名前、型、モード、順序が挙げたとおりであることと、項目に照合順序が無いこと。項目の照合順序は、
宣言に書く場所が無いので、無いことが前提になる。 -/
def structText : String :=
  " The fields inside a STRUCT, at any depth, are exactly the ones listed with it, in this order, with these types and modes. No field inside a STRUCT has a collation, through a default or of its own: a declaration has no place to state one there, and the model compares such texts by their characters."

/-- 意味: 宣言に、STRUCT の列（STRUCT の配列を含む）があるか。 -/
def hasStruct (t : Schema.Table) : Bool :=
  t.columns.any fun c => match c.type with | .struct _ => true | _ => false

/-- 意味: 入力テーブルのスキーマの前提のうち、BigQuery が強制しない制約についての文と、実際のテーブルを読んでいないという文。 -/
def schemaEndText : String :=
  " If the real table declares constraints BigQuery does not enforce (PRIMARY KEY, FOREIGN KEY), its data do not violate them: by the documentation of BigQuery a query over data that violate them may return incorrect results, which is outside the formal model. Flowtract read no real table: the schema is the one declared in Lean."

/-- **What the premise about an input table says beside its columns.** Both forms of it end with this value, so that neither
can leave out a part of the premise.

意味: 外部入力テーブルの前提のうち、列の一覧のほかに確認すること。列を別の項目に並べる文（`inputSchemaStatement`）も、列を書き出す文
（`inputSchemaText`）も、これで終わる。 -/
def schemaRest (t : Schema.Table) : String :=
  noCollationText ++ (if hasStruct t then structText else "") ++ requiredStatement t ++ pseudoStatement t ++ schemaEndText

/-- 意味: 列を別の項目に並べる文で、テーブルの名前の後に続く部分。 -/
def schemaListedText : String :=
  " of the environment in which the pipeline runs has exactly the columns listed here, in this order, with these types and modes."

/-- The premise stated for one external input table, where a document lists the columns beside it.

意味: 外部入力テーブル 1 つについての、外部で確認する前提の文。列は、文書の別の項目に並ぶ。 -/
def inputSchemaStatement (t : Schema.Table) : String := "The table " ++ t.table ++ schemaListedText ++ schemaRest t

/-- The same premise with the columns written out, for a report that is only text.

意味: 外部入力テーブル 1 つについての、外部で確認する前提を、列を書き出して述べた文。どの列が何であると期待しているかを、
名前、型（STRUCT の中の項目とそのモードまで）、モード、照合順序で並べる。 -/
def inputSchemaText (t : Schema.Table) : String :=
  "The table " ++ t.table ++
    " of the environment in which the pipeline runs has exactly these columns, in this order: " ++
    ", ".intercalate (t.columns.map (·.text)) ++ "." ++ schemaRest t

/-- What the model lets the rows of an existing table hold; the statements that write the table may be stricter.

意味: 内容を持ち越すテーブルに実行の前からある行について、モデルが何を許すかを述べる文。NOT NULL や長さの制限は、前からある行には置かれない。 -/
def existingRowsText : String :=
  "The model lets a row that is there before the run hold NULL in every column that is not an array, and a text or BYTES value of any length, also where the statements that write the table demand NOT NULL or a length. An array of such a row is taken to be not NULL and to have no NULL element, as BigQuery documents it of stored tables. A proof that needs more of these rows needs it as a stated assumption about the table."

/-- What is expected of the columns of an existing table beside their names and types.

意味: 前からあるテーブルの列について、名前と型のほかに確かめることを述べる文。 -/
def existingColumnsText : String :=
  "This is what the SQL of the node makes; the real table was not looked at. Every column is NULLABLE, and an array is REPEATED; no column has a length, a precision or a scale of its own. No column, and no field inside a STRUCT, has a collation: a table keeps the one it was made with, also when its dataset has no default collation any more. Excepted are the limits that the statements creating the table write: where there are any, a further premise of this report lists them. " ++ existingRowsText

/-- The premise about an input that one statement refers to several times. Between two statements the content may be another one; inside one statement the model has
one content. BigQuery reads a table it stores as of one moment; of an external table the documents do not say so. Whether an input is one, the artifact does not say.

意味: 1 つの文が何度も参照する外部の入力の行が、その文の中では同じであるという、外部で確認する前提の文。文と文の間では、変わってよい。 -/
def inputsUnchangedText : String :=
  "One statement refers to each external input listed here more than once, a view of the pipeline counted with what it refers to. The model gives all references of one statement the same rows, as BigQuery does for a table it stores. Confirm that each of them is such a table, or at least does not change while one statement runs: the references of one statement can find different rows in an external table over files, and in a view whose rows differ from one evaluation to the next. Between two statements of a run the rows may change; the model covers that, and nothing is asked here."

/-- **What the content of a table is, where access rules hide rows or values.** In the model it is what the account of the run gets to see. For
an external input this is a matter of meaning and needs no premise. For a table the pipeline itself wrote it is one: the model gives a later
statement the rows that were written. BigQuery drops the row access policies of a table that is replaced; so the premise is about the tables that keep their rows.

意味: 行を持ち越すテーブルの行と値が、実行するアカウントから隠されていないという、外部で確認する前提の文。モデルでは、テーブルの内容は、実行するアカウントに見えるものである。
後の文は、パイプラインが書いた行をそのまま読む。 -/
def rowsVisibleText : String :=
  "The account that runs the pipeline sees every row of each table listed here, with its real values: no row access policy hides a row of it from this account, and no data masking changes a value. These tables keep their rows between runs, so such a rule can be on them, while a table that is replaced loses its row access policies. A policy or masking of columns, set outside the project on a table that is replaced, is meant too, if it stays. A later statement that reads the table would silently work on fewer rows or on other values than the pipeline wrote. Of an external input the model has what this account gets to see, which may be other rows for every statement. What a reader of the target table with fewer rights sees is no subject of this report."

/-- What an assumption about a table that keeps its content is about.

意味: 内容を持ち越すテーブルについて作成者が述べた前提に、必ず添える文。前提は、実行の前からある行についてのものである。 -/
def stateBeforeRunText : String :=
  "This is an assumption about rows that are there before the run. It has to hold before every run the result is used for, not only before this one. A proof that uses it says nothing about runs that start from other rows. This report does not determine whether a run leaves rows that satisfy it again: that needs a proved proposition whose statement contains the property (the theorem Flowtract.Verify.Program.after_every_run states what then follows)."

/-- What an assumption that names the moment of the run may do.

意味: 実行の時点を名指しする前提に、必ず添える文。前提は入力と時点の両方についてのもので、時点の範囲を狭めることがある。 -/
def momentAssumptionText : String :=
  "This assumption names the moment at which the statement that makes the final table begins (of a view: the statement that reads it). It has to hold of the input data together with that moment, in every run the result is used for. It may restrict the moment itself: a proof that uses it says nothing about a run that begins at a moment for which it does not hold. This report sees that the definition mentions the moment, not in which way it depends on it."

/-- What a statement that names the moment of the run is about.

意味: 実行の時点を名指しする要件の文に添える文。文が、どの時点を基準にするかを述べる。 -/
def momentStatementText : String :=
  "This statement names the moment at which the statement that makes the final table begins (of a view: the statement that reads it). What it says is relative to that moment of each run; as time passes afterwards, nothing is said."

/-- How the summary of the runs a proof covers is to be read.

意味: 証明がどの実行に及ぶかのまとめの読み方を述べる文。 -/
def runsCoveredText : String :=
  "For every statement about a target that keeps its content: the propositions proved for the runs that find no table (tableAbsent) and for the runs that find it (tablePresent), each with what its accepted proofs cover and the assumptions they use about rows before the run, of the target or of a table upstream that keeps its content. Entries on both sides do not say that the statement holds after repeated runs: for that, the rows one run leaves must satisfy what the next one assumes (Flowtract.Verify.Program.after_every_run)."

/-- 意味: 対象の論理ビューの行の値が、何のことか。 -/
def viewRowsText : String :=
  " The rows of a logical view are the values another statement gets when it reads the view: an array that is NULL is NULL there, and not an empty array. A query that returns the rows of the view directly shows the same array as an empty one."

/-- What a verification says of a target that is a logical view over tables of the pipeline, or a materialized view.

意味: 対象が、パイプラインのテーブルを読む論理ビューか、マテリアライズドビューであるとき、検証が何を述べ、何を述べないか。 -/
def settledViewScope : String :=
  "The target is a logical view over tables of the pipeline, or a materialized view. What is verified is the view's own query, evaluated once after one run of the dependency closure built the tables of the pipeline it reads: the rows it yields then, for every input that satisfies the premises. That the view is read so is listed as an outside premise; the external inputs it reads itself may have changed since that run; for a materialized view that may answer with older rows, the premise is about the contents of the base tables one answer rests on, whatever their moments. Who reads it, and when, may differ from the run: a value such as SESSION_USER in the view is that of the reader. A query outside the dependency closure that reads the view is not part of the model: nothing is said about what such a reader returns, and a proposition of the kind success says that the run and the view's own query cannot fail, not that a reader of the view cannot fail (BigQuery may evaluate a reader's expressions also on rows that the filter of the view drops)." ++ viewRowsText

/-- 意味: 対象が、テーブルの上の論理ビューであるとき、外部で確認する前提の文。 -/
def viewReadingPremise : String :=
  "The target is a logical view that is read after the tables it depends on were built. When it is read, these tables hold what one run of the dependency closure left. An external input that the view itself reads may hold other rows than during that run: the reading by the reader of the view is one of the readings listed in this report, and has the plain name only where no other statement reads the input. The time of reading, the user who reads and all else that a result does not take from its arguments alone (SESSION_USER, the rules of a named time zone, keys in Cloud KMS) belong to the reading and may differ from the run - all but the default time zone, which a premise of its own fixes where the view uses it -, and so may the result of an external function. What the view shows while the tables are being rebuilt is not part of the model. The absence of a run-time error is proved for a reading of the view as it is, by a query without a condition or a join of its own. A query that filters the view or joins it may compute an expression of the view also on rows it drops, for example on a row of a LEFT JOIN filled with NULL although it has a partner; whether that can fail is not verified."

/-- 意味: 対象が、いつも最新の行を返すマテリアライズドビューであるとき、外部で確認する前提の文。 -/
def materializedReadingPremise : String :=
  "The target is a materialized view. What is verified are the rows of its query when it is read after a run: the tables of the pipeline it depends on then hold what one run of the dependency closure left. An external input it reads itself may hold other rows than during that run. The time of reading, the user who reads and the results of external functions may differ from the run. No table it reads was deleted or replaced since the view was created, by whoever writes it: BigQuery then refuses every read until the view is created again. What it shows while tables are being rebuilt is not part of the model. The absence of a run-time error is proved for a reading of the view as it is, by a query without a condition or a join of its own. A query that filters the view or joins it may compute an expression of the view also on rows it drops, for example on a row of a LEFT JOIN filled with NULL although it has a partner; whether that can fail is not verified."

/-- What the documentation of BigQuery permits for `max_staleness` is wider than "the result of the last refresh", and the premise covers all of it.

意味: 対象が、もとのテーブルより古い行を返してよいマテリアライズドビューであるとき、外部で確認する前提の文。1 回の答えは、公式文書が許すどの内容にもとづいてもよい。 -/
def staleReadingPremise : String :=
  "The materialized view may answer with rows older than its base tables. By the documentation of BigQuery an answer is what a refresh stored, or that combined with later changes, and either may lag behind the base tables within the declared interval. It need not show the base tables as they were at one moment: several base tables, and the partitions of a partitioned view, can contribute contents of different moments, and rows streamed into a base table can be missing. What is verified are the rows of the query on the contents one answer rests on, whichever these are; that they are the latest is not verified. The time of reading, the user who reads and the results of external functions may differ from the run. To be confirmed: these contents have the declared schemas and satisfy the stated assumptions, also where they come from different moments or lack streamed rows; and where the view reads a table of the pipeline, its content was left by a complete run of the present SQL on inputs that satisfy the stated premises (after a change of the SQL: once no answer can rest on an earlier content). An assumption about single rows that is true at every moment holds of such contents. An assumption about several rows or tables (a key that exists in another table, a total) can fail on contents of different moments: where one is stated, set no max_staleness, or do not rely on this result. A view that was not refreshed for more than three days can make a query on it fail. No table it reads was deleted or replaced since the view was created, by whoever writes it: BigQuery then refuses every read until the view is created again. The absence of a run-time error is proved for a reading of the view as it is, by a query without a condition or a join of its own. A query that filters the view or joins it may compute an expression of the view also on rows it drops, for example on a row of a LEFT JOIN filled with NULL although it has a partner; whether that can fail is not verified."

/-- The reader of a view runs a statement of their own, possibly in another project and with a session of their own. What default time zone it has cannot be
known from the artifacts, and the model evaluates the view in UTC.

意味: 対象のビューの値が既定のタイムゾーンによりうるとき、ビューを読む側について、外部で確認する前提の文。 -/
def zoneReadingPremise : String :=
  "The target is a view, and its value depends, or may depend, on the default time zone. That default is the one of the statement that reads the view, not of the statement that created it. Every query that reads the view, and for a materialized view every refresh whose rows an answer can rest on, earlier ones included, runs or ran with the default time zone UTC as well: neither the project it runs in nor its organization has the option default_time_zone with another zone, and nobody sets another one for its job, session or script (SET @@time_zone). For a reader with another default nothing is proved. A view whose SQL names the time zone needs no such premise."

/-- 意味: 対象のビューを読む時点についての前提の文のすべて。`targetPremise` は、このどれかを答える。 -/
def readingTexts : List String := [viewReadingPremise, materializedReadingPremise, staleReadingPremise]

/-- The premise stated for the SQL of an operation of the closure.

意味: 閉包の中の操作について、外部で確認する前提の文。 -/
def operationPremise : String :=
  "The SQL of this operation is part of the model. Five things about it are not checked. First: the framework sends the SQL as it stands in the artifact, as one job. Second: the job is not sent again after a run of it that stopped part way; a part of the statements may have been carried out then. Third: under the name of a table that the operation creates or drops there is no logical view and nothing else that CREATE OR REPLACE TABLE cannot replace or DROP TABLE cannot drop. Fourth: no view, external table or other declared input that the closure reads shows rows of a table that the operation writes, unless the reader waits for the operation; Flowtract compares only names and wildcards. Fifth: a table that the operation leaves with an expiration time (expiration_timestamp) is still there when the last node of the closure that depends on it reads it. An expiration of partitions that the statements set is no such premise: in the model any row of that table can be gone, wherever it is read. Of a declared table that the operation leaves beside a table of its own name nothing is assumed for the time before the run: it is no input of the model, its declared columns were compared with the columns that the operation makes, by name, type and order, and no node of the closure reads what it held before."

/-- 意味: SQL がテーブルを過去の時点の内容で読むときの、外部で確認する前提の文。 -/
def versionPremise : String :=
  "The SQL reads a table as it was at an earlier point in time (FOR SYSTEM_TIME AS OF). In the model such a version is an input table of its own, named after the table with @past, and with the microseconds since 1970-01-01 00:00:00 UTC where the point in time is written as a constant that the model can compute. The point in time is the one BigQuery computes: in this clause a text without a time zone is a time of America/Los_Angeles, not of UTC, unless SET @@time_zone stands before it in the script. The documentation does not say whether the option default_time_zone changes this default too: where the point in time is such a text, neither the project nor the organization has this option set. To be confirmed outside: the point in time can be computed, is not NULL, does not lie in the future and lies inside the time travel window of the table; and what is read was a table at that time, not a view, with the columns declared for the version. The model states no relation between the rows of a version and the rows the table holds during the run, and nothing that is assumed of the table is assumed of a version of it. The rows of a version named with @past only are those of the moment at which the one statement of the run that reads it is run."

mutual
/-- 意味: 型が STRING か、要素か項目に STRING を持つこと。 -/
def _root_.Flowtract.GoogleSql.Core.SqlType.hasText : GoogleSql.Core.SqlType → Bool
  | .string => true
  | .array a => a.hasText
  | .struct fs => anyText fs
  | _ => false
/-- 意味: STRUCT の項目 `fs` のどれかの型が、STRING を持つこと。 -/
def anyText : List (String × GoogleSql.Core.SqlType) → Bool
  | [] => false
  | f :: fs => f.2.hasText || anyText fs
end

/-- **Only the warehouse knows the default collation of a dataset.** A new table takes it over for each of its STRING columns ("ALTER
SCHEMA SET DEFAULT COLLATE" in the reference of the definition language), and what reads these columns then compares without letter case.
Nothing in an artifact says that a dataset has one.

意味: パイプラインが、文字列の列を持つテーブルを作るときに、外部で確認する前提の文。後で消すテーブルについても述べる。テンポラリテーブルが作られるデータセットに
既定の照合順序がありうるかは、公式文書に書かれていないので、除かない。 -/
def defaultCollationPremise : String :=
  "No dataset in which the pipeline creates a table has a default collation (DEFAULT COLLATE). A new table takes it over for every STRING column that is written without one: comparisons, joins, groups and orders of these columns then ignore letter case, which the formal model does not. A clustering column cannot have a collation at all."

/-- The premise stated for the table of a node that keeps its content between the runs.

意味: 実行の前の状態を持つテーブル 1 つについての、外部で確認する前提の文。 -/
def stateSchemaStatement (t : Schema.Table) : String :=
  "If the table " ++ t.table ++
    " is there before the run, it has exactly the columns listed here, in this order, with these types: the columns that the statements creating it give it. It gives none of them a limit that the statements creating the table do not write: no NOT NULL (REQUIRED), and no shorter length or smaller precision or scale, because a write such a limit refuses fails. No column, and no field inside a STRUCT, has a collation: a table keeps the one it was made with, also when its dataset has no default collation any more." ++
    " " ++ existingRowsText ++ " Flowtract read no real table: the schema is derived from the SQL."

/-- Why a declared column is not part of the model table.

意味: 宣言された列が、値のモデルのテーブルに入らない理由。 -/
def droppedReason (c : Schema.Column) : String :=
  if c.collation.isSome then "a column with a collation has no value semantics"
  else "the type " ++ c.type.name ++ " has no value semantics"

/-! ## Contracts -/

/-- **The part of a contract that is data**, and where the contract is.

意味: 契約のうち、値として読み取れる部分。
* `index` — プロジェクトが名前を挙げた定数（`List Core.Contract`）の中での位置（先頭が 0）。
* `inputs` — 表関数の入力の列の名前。型の並びと同じ順。
* `placement` — 行ごとの表関数の新しい列が、入力の列の前に来るか後に来るか。契約に書かれていなければ「なし」。
* `options` — 表関数の定数の引数の名前。`consts` と同じ順。
* `digest` — 契約の全体（条項の命題と、それが参照する定義を含む）の識別値。
* `effect` — 契約が、スクリプトの呼び出す処理の効果を述べるなら、その処理と、結果の行き先。 -/
structure ContractDecl where
  index : Nat
  callee : Callee
  form : Form
  inputs : List String := []
  placement : Option Core.Placement := none
  consts : List SqlType
  options : List String := []
  rows : RowCount
  same : Option Same
  digest : String
  effect : Option Core.OutsideEffect := none
  deriving DecidableEq

/-- 意味: 契約 `c` のデータの部分が、読み取ったとおりであること。 -/
def ContractDecl.Describes (d : ContractDecl) (c : Core.Contract) : Prop :=
  c.callee = d.callee ∧ c.form = d.form ∧ c.inputs = d.inputs ∧ c.placement = d.placement ∧ c.consts = d.consts ∧ c.options = d.options ∧ c.rows = d.rows ∧ c.same = d.same.map Same.declared ∧ c.effect = d.effect

instance {d : ContractDecl} {c : Core.Contract} : Decidable (d.Describes c) := inferInstanceAs (Decidable (_ ∧ _))

/-- The contract with the same data and nothing promised. It has the same place in the typing of a plan. -/
def ContractDecl.contract (d : ContractDecl) : Core.Contract :=
  { callee := d.callee, form := d.form, inputs := d.inputs, placement := d.placement, consts := d.consts, options := d.options, rows := d.rows, effect := d.effect }

/-- 意味: 契約 `c` のデータを、ノード `reader` が実行の後の読み取りである証明目標に置く形にしたもの。そのようなノードが無ければ、そのまま。 -/
def ContractDecl.apart (reader : Option String) (c : ContractDecl) : ContractDecl :=
  match reader with
  | none => c
  | some n => { c with same := c.same.map (·.apart n) }

/-- **The contract a goal speaks about**: the one of the project, whose promise about a whole run does not reach a reading after the run.

意味: プロジェクトの契約 `x` を、証明目標に置く形にしたもの。対象が、テーブルを読むビューでなければ、`x` のまま。そうであれば、1 回の実行の全体に
ついての約束だけが、実行の後の読み取りを除いたものになる（`Scope.apart`）。 -/
def ContractDecl.seen (d : ContractDecl) (x : Core.Contract) : Core.Contract :=
  match d.same with
  | some ⟨.apart n, _⟩ => x.apart n
  | _ => x

theorem ContractDecl.seen_data (d : ContractDecl) (x : Core.Contract) : (d.seen x).callee = x.callee ∧ (d.seen x).form = x.form ∧ (d.seen x).consts = x.consts ∧
    (d.seen x).rows = x.rows ∧ (d.seen x).allows = x.allows ∧ (d.seen x).fails = x.fails := by
  unfold ContractDecl.seen; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### The types of a plan depend on the data of the contracts only -/

/-- 意味: 2 つの宣言が、同じ型の表と、同じ形と定数の契約を持つこと。条項は違ってよい。 -/
structure SameData (D D' : Core.Decls) : Prop where
  tables : D.tables = D'.tables
  contracts : ∀ f, (D.contract? f).map (fun c => (c.form, c.consts)) = (D'.contract? f).map fun c => (c.form, c.consts)

section
variable {D D' : Core.Decls} (h : SameData D D')
include h

theorem SameData.cases (f : Callee) : (D.contract? f = none ∧ D'.contract? f = none) ∨
    ∃ c c', D.contract? f = some c ∧ D'.contract? f = some c' ∧ c'.form = c.form ∧ c'.consts = c.consts := by
  have := h.contracts f
  cases h1 : D.contract? f <;> cases h2 : D'.contract? f <;> simp_all

theorem SameData.agg (a : Core.AggFn) (ts : List SqlType) : a.type? D ts = a.type? D' ts := by
  induction a generalizing ts with
  | of m a ih => simp only [Core.AggFn.type?, ih]
  | ext f consts =>
    rcases h.cases f with ⟨h1, h2⟩ | ⟨c, c', h1, h2, h3, h4⟩ <;> simp [Core.AggFn.type?, *]
  | _ => rfl

theorem SameData.win (f : Core.WinFn) (ts : List SqlType) : f.type? D ts = f.type? D' ts := by
  cases f <;> try rfl
  case whole a => exact h.agg a ts
  case frame a n fr ds => simp only [Core.WinFn.type?, h.agg]
  case ext f consts =>
    rcases h.cases f with ⟨h1, h2⟩ | ⟨c, c', h1, h2, h3, h4⟩ <;> simp [Core.WinFn.type?, *]

theorem SameData.aggs (os ts : List SqlType) : ∀ l, Core.aggTypes? D os ts l = Core.aggTypes? D' os ts l
  | [] => rfl
  | a :: l => by simp only [Core.aggTypes?, SameData.aggs os ts l, h.agg]

end

theorem SameData.set {D D' : Core.Decls} (h : SameData D D') (n : String) (cols : List SqlType) : SameData (D.set n cols) (D'.set n cols) :=
  ⟨congrArg (fun (T : String → Option (List SqlType)) m => @ite _ (m = n) (Core.nameEq m n) (some cols) (T m)) h.tables, h.contracts⟩

theorem SameData.left {D D' : Core.Decls} (h : SameData D D') (n : String) : ∀ d : Core.Delivery, SameData (D.left n d) (D'.left n d)
  | ⟨ts, false⟩ => h.set n ts
  | ⟨_, true⟩ => ⟨congrArg (fun (T : String → Option (List SqlType)) m => @ite _ (m = n) (Core.nameEq m n) none (T m)) h.tables, h.contracts⟩

theorem SameData.type {D D' : Core.Decls} (h : SameData D D') : ∀ (q : Rel) (os : List SqlType), q.type? D os = q.type? D' os
  | .scan n, _ => by simp [Rel.type?, h.tables]
  | .values .., _ => rfl
  | .filter p q, os | .project es q, os | .unnest e o q, os | .distinct q, os | .limit o n q, os => by
    simp only [Rel.type?, SameData.type h q os]
  | .join k a b on l r, os | .union l r, os => by simp only [Rel.type?, SameData.type h l os, SameData.type h r os]
  | .agg keys aggs q, os => by simp only [Rel.type?, SameData.type h q os, h.aggs]
  | .window part order f args q, os => by
    simp only [Rel.type?, SameData.type h q os, show f.type? D = f.type? D' from funext (h.win f)]
  | .apply k n sub q, os => by simp only [Rel.type?, SameData.type h q os, SameData.type h sub]
  | .call f consts args q, os | .rowwise f consts is n q, os | .table f consts q, os => by
    rcases h.cases f with ⟨h1, h2⟩ | ⟨c, c', h1, h2, h3, h4⟩ <;>
      simp only [Rel.type?, SameData.type h q os, h1, h2] <;>
      cases q.type? D' os <;> simp only [h3, h4]
  | .recur d b st, os => by
    simp only [Rel.type?, SameData.type h b os]
    cases b.type? D' os with
    | none => rfl
    | some ts => simp only [SameData.type (h.set Core.workName ts) st os]

theorem SameData.typed : ∀ {D D' : Core.Decls} (_ : SameData D D') (vs : Views) (nodes : Closure),
    Closure.typed D vs nodes = Closure.typed D' vs nodes
  | _, _, _, _, [] => rfl
  | _, _, h, vs, (n, .view q cols) :: rest => by simp only [Closure.typed, h.type, SameData.typed h _ rest]
  | _, _, h, vs, (n, .result q d) :: rest => by simp only [Closure.typed, h.type, SameData.typed (h.left n d) vs rest]

theorem SameData.segment {D D' : Core.Decls} (h : SameData D D') (vs : Views) (outs : List (String × List SqlType)) (s : Segment) :
    s.ok D vs outs = s.ok D' vs outs := by simp only [Segment.ok, SameData.typed h]

theorem SameData.sets : ∀ (outs : List (String × List SqlType)) {D D' : Core.Decls}, SameData D D' → SameData (D.sets outs) (D'.sets outs)
  | [], _, _, h => h
  | o :: outs, _, _, h => SameData.sets outs (h.set o.1 o.2)

theorem SameData.stages : ∀ {D D' : Core.Decls} (_ : SameData D D') (vs : Views) (es : Stages), Stages.typed D vs es = Stages.typed D' vs es
  | _, _, _, _, [] => rfl
  | _, _, h, vs, (n, .view q cols) :: rest => by simp only [Stages.typed, h.type, SameData.stages h _ rest]
  | _, _, h, vs, (n, .result q d) :: rest => by simp only [Stages.typed, h.type, SameData.stages (h.left n d) vs rest]
  | _, _, h, vs, (n, .cached q cols) :: rest => by simp only [Stages.typed, h.type, SameData.stages h _ rest]
  | _, _, h, vs, (n, .script s outs) :: rest => by
    simp only [Stages.typed, h.segment, SameData.stages (SameData.sets (outs.map Core.Output.told) h) vs rest]
  | _, _, h, vs, (n, .update u) :: rest => by
    simp only [Stages.typed, h.segment, (h.set n u.cols).segment, SameData.stages (h.set (Core.after n) u.cols) vs rest]

/-! ## The output of a node, as a table for the nodes after it -/

mutual
def colType : SqlType → Schema.ColType
  | .bool => .bool | .int64 => .int64 | .float64 => .float64 | .string => .string
  | .date => .date | .timestamp => .timestamp | .json => .json
  | .numeric => .numeric | .bignumeric => .bignumeric | .bytes => .bytes | .time => .time | .datetime => .datetime | .interval => .interval | .geography => .geography
  | .range .date => .range .date | .range .datetime => .range .datetime | .range .timestamp => .range .timestamp
  | .array t => colType t
  | .struct fs => .struct (colFields fs)
def colFields : List (String × SqlType) → List Schema.Field
  | [] => []
  | (n, t) :: fs => .mk n (colType t) (modeOf t) :: colFields fs
def modeOf : SqlType → Schema.Mode
  | .array _ => .repeated
  | _ => .nullable
end

/-- 意味: ノードの出力を、それを読む文の解析のために宣言した表。増分更新のテーブルでは、実行の前の状態の、期待するスキーマでもある。 -/
def outputTable (name : String) (cols : List (String × SqlType)) : Schema.Table :=
  { table := name, columns := cols.map fun c => { name := c.1, type := colType c.2, mode := modeOf c.2 } }

/-! ## Tables at an earlier point in time (`Tree.Past`) -/

/-- 意味: ノードの 1 回の実行で送りうる、問い合わせの並び。マテリアライズドビューは、作成と更新のときと、読まれるときに計算される。状態で処理の変わるノードでは、作成、更新、全件更新のどれか 1 つが実行される。 -/
def runsOf : GoogleSql.Core.Stage → List (List Rel)
  | .result q _ | .view q _ => [[q]]
  | .cached q _ => [[q, q]]
  | .script s _ => [s.map (·.2.1)]
  | .update u => [u.create.map (·.2.1), u.update.map (·.2.1), (u.refresh.getD []).map (·.2.1)]

/-- 意味: ノードの問い合わせに書かれた、過去の版の名前。 -/
def pastReads (x : GoogleSql.Core.Stage) : List String :=
  (((runsOf x).flatten.flatMap (·.tables)).filter fun n => GoogleSql.Tree.current n != n).eraseDups

/-! ## What a node writes beside its own table -/

/-- 意味: ノード `n` の処理が、`n` のほかに後のノードへ残すテーブルと、その最後の版の名前。操作のほかには無い。 -/
def _root_.Flowtract.GoogleSql.Tree.Stage.others (n : String) : GoogleSql.Tree.Stage → List (String × String)
  | .script _ outs => outs.filter (·.1 != n)
  | _ => []

/-- 意味: スクリプトが作る版 `v` の、列の名前と型。その版が無ければ空。 -/
def _root_.Flowtract.GoogleSql.Tree.Stage.columnsOf (v : String) : GoogleSql.Tree.Stage → List (String × SqlType)
  | .script ns _ => match ns.find? (·.name == v) with
    | some n => n.stmt.output.filterMap fun c => c.2.type.sql?.map (c.1, ·)
    | none => []
  | _ => []

/-- 意味: 処理の並び `es` の操作が、自分の名前のほかに後のノードへ残すテーブルの名前。 -/
def _root_.Flowtract.GoogleSql.Tree.Stages.leaves (es : GoogleSql.Tree.Stages) : List String := es.flatMap fun x => (x.2.others x.1).map (·.1)

/-- 意味: `waiters` の 1 段。`x` は、ノードの名前と、宣言された依存先。 -/
def waiterStep (acc : List String) (x : String × List String) : List String := if x.2.any acc.contains then acc ++ [x.1] else acc

/-- 意味: 依存の順に並べたノードの一覧 `l` のうち、ノード `n` が終わるのを待つものの名前。`n` 自身を含む。 -/
def waiters (n : String) (l : List (String × List String)) : List String := l.foldl waiterStep [n]

/-- 意味: ノード `m` が、宣言された依存をたどって、ノード `n` が終わるのを待つこと。`l` は、ノードの名前と、宣言された依存先の組。 -/
inductive Waits (l : List (String × List String)) (n : String) : String → Prop
  | self : Waits l n n
  | step {m ds a} : (m, ds) ∈ l → a ∈ ds → Waits l n a → Waits l n m

theorem waiters_waits {n : String} {l : List (String × List String)} : ∀ m ∈ waiters n l, Waits l n m := by
  have h : ∀ (k : List (String × List String)) (acc : List String), (∀ x ∈ k, x ∈ l) → (∀ m ∈ acc, Waits l n m) →
      ∀ m ∈ k.foldl waiterStep acc, Waits l n m := by
    intro k
    induction k with
    | nil => intro acc _ h2; exact h2
    | cons x k ih =>
      intro acc h1 h2
      refine ih _ (fun y hy => h1 y (List.mem_cons_of_mem _ hy)) fun m hm => ?_
      unfold waiterStep at hm
      split at hm
      · rename_i h3
        rcases List.mem_append.1 hm with h4 | h4
        · exact h2 m h4
        · cases List.mem_singleton.1 h4
          obtain ⟨a, h5, h6⟩ := List.any_eq_true.1 h3
          exact .step (h1 x List.mem_cons_self) h5 (h2 a (List.contains_iff_mem.1 h6))
      · exact h2 m hm
  exact h l [n] (fun _ hx => hx) fun m hm => by cases List.mem_singleton.1 hm; exact .self

/-! ## The result -/

/-- 意味: 閉包のノード 1 つ。
* `stage` — ノードの処理。1 つの問い合わせか、順に実行する文の並びか、実行の前の状態に応じた処理。上流のビューは名前で読む。
* `columns` — 出力の列の名前と型。書かれた順。
* `dependencies` — 成果物が宣言した依存先の全部。問い合わせが読まないものも含む（順序だけの依存である `ordering` は含まない）。
* `reads` — 処理が読む、ほかの表とビュー。過去の版（`p.raw.orders@past`）は、もとの名前で入る。
* `versions` — 文が名前で挙げる、過去の版。
* `calls` — 処理が呼ぶ、契約のある相手。
* `source` — 変換のもとになった解析木。答えの文書には書かない。 -/
structure CoreNode where
  name : String
  definitionDigest : String
  kind : String
  stage : Stage
  columns : List (String × SqlType)
  dependencies : List String
  reads : List String
  versions : List String
  calls : List Callee
  source : GoogleSql.Tree.Stage

/-- 意味: 論理ビューのノードか。 -/
def CoreNode.view (n : CoreNode) : Bool := n.stage.isView

/-- 意味: `reads` を読み、過去の版 `versions` を名前で挙げ、`left` を書くノードの文が、テーブル `t` を名前で挙げること。`t` が過去の版なら、文がその版を挙げ、
もとのテーブルを、ノードの読むものとして記録しているか、ノード自身が書いていること。 -/
def usesTable (reads versions left : List String) (t : String) : Bool :=
  reads.contains t || versions.contains t && (reads.contains (GoogleSql.Tree.current t) || left.contains (GoogleSql.Tree.current t))

theorem usesTable_reads {reads versions left : List String} {t : String} (h : t ∈ reads) : usesTable reads versions left t = true := by
  simp [usesTable, h]

/-- 意味: ノードの文が、テーブル `t` を名前で挙げること（`usesTable`）。 -/
def CoreNode.uses (n : CoreNode) (t : String) : Bool := usesTable n.reads n.versions (n.name :: (n.source.others n.name).map (·.1)) t

/-- 意味: 実行の前の状態に応じて処理が変わるノードか。 -/
def CoreNode.hasState (n : CoreNode) : Bool := n.stage.state?.isSome

/-- 意味: 宣言された依存先のうち、文が名前で挙げもせず、呼びもしないもの。実行の順序だけを決める。テーブルかビューなら、閉包のノードとして変換され、
外部の入力なら、入力テーブルに入らず、それについての前提も無い。 -/
def CoreNode.unread (n : CoreNode) : List String :=
  n.dependencies.eraseDups.filter fun d => !n.reads.contains d && !n.calls.any fun c => c.fn = d || c.model = some d

/-- 意味: 実行の順序だけを決める依存のうち、依存先の処理が形式モデルの外にあるもの。Dataform のアサーションへの依存で、ノード `node` はその結果を読まない。アサーションが
成り立ったことは、前提にも結論にも使わない。 -/
structure OrderingDependency where
  node : String
  assertion : String
  deriving DecidableEq, Repr

/-- 意味: 利用者のプロジェクトの中の、宣言を持つ定数の名前と、その内容の識別値。契約の定数は、無くてもよい。 -/
structure ProjectConstants where
  schemas : String
  schemasSha256 : String
  contracts : Option String := none
  contractsSha256 : Option String := none
  deriving DecidableEq, Repr

/-- **What the verification takes from a translation.**

意味: 成功した変換の結果。
* `nodes` — 依存の順に並べた閉包。
* `inputs` — 閉包の文が名前で挙げる、宣言された外部の入力テーブル。順序のためだけに宣言されたものは入らない。値の意味を持たない列も、宣言のまま残す。
  閉包の操作が残すテーブルは、宣言されていても、入力ではない。実行の前の内容について、何も仮定しない。
* `contracts` — 閉包が呼ぶ相手の契約。プロジェクトにあっても、閉包が呼ばないものは `unusedContracts` に入り、前提にならない。
* `ordering` — 順序だけの依存。
* `readings` — 入力ごとの、読み取りの名前。
* `apart` — 名前を分けた読み取りがあるとき、証明目標に置くノードと入力（`goal`）。無ければ `nodes` と `inputs` をそのまま置く。
残りは、出所と識別、報告に載せる警告と外部の前提で、証明の対象には入らない。 -/
structure Delivered where
  framework : String
  target : String
  nodes : List CoreNode
  inputs : List Schema.Table
  contracts : List ContractDecl
  unusedContracts : List ContractDecl
  constants : ProjectConstants
  ordering : List OrderingDependency
  bundle : Bundle
  settings : GoogleSql.Analyzer.Settings
  artifacts : List (String × String × String)
  exchanges : List Exchange
  warnings : List Adapter.Warning
  readingPremises : List String
  /-- The statements that were passed over, as they change neither rows nor columns: the node, and what to confirm. -/
  statementPremises : List (String × String)
  notAnalysed : List (String × String × String)
  /-- The names of the readings of every input. -/
  readings : List InputNames := []
  /-- Where a reading has a name of its own: the nodes and the inputs of the goals, and the names of the readings of each input that has several. `nodes` and
  `inputs` are those of the project. -/
  apart : Option (List CoreNode × List Schema.Table × List (String × List String)) := none
  /-- The tables to which the statements of an operation of the closure give an expiration of partitions: any of their rows may be gone. -/
  fading : List String := []

/-- 意味: 変換の結果に書かれたノードの種別を、依存グラフの種別にする。`table`、`view`、`incremental`、`materialized view`、`operation` 以外は
「その他」（対応する種類として扱われない）。 -/
def kindOfName (kind : String) : Dependency.NodeKind :=
  if kind = "table" then .table else if kind = "view" then .view else if kind = "incremental" then .incremental else
    if kind = "materialized view" then .materializedView else if kind = "operation" then .operation else .other kind

/-- 題名: 対応している種別（テーブル、ビュー、マテリアライズドビュー、増分更新、操作）は、報告に書く名前を経ても、同じ種別に戻る

変数:
* `k` — ノードの種別。例: 増分更新 -/
theorem kindOfName_kindName {k : Dependency.NodeKind} (h : Adapter.supportedNodeKind k = true) : kindOfName (Adapter.kindName k) = k := by
  cases k with
  | table => simp [kindOfName, Adapter.kindName]
  | view => simp [kindOfName, Adapter.kindName]
  | incremental => simp [kindOfName, Adapter.kindName]
  | materializedView => simp [kindOfName, Adapter.kindName]
  | operation => simp [kindOfName, Adapter.kindName]
  | other n => simp [Adapter.supportedNodeKind] at h

namespace Delivered

/-- **What the goals are about.** The same translation, where every reading of an input that may change during the run has a name of its own.

意味: 証明目標に置く変換。読み取りの名前を分けていなければ、渡された変換そのもの。 -/
def goal (d : Delivered) : Delivered := match d.apart with
  | none => d
  | some (ns, is, _) => { d with nodes := ns, inputs := is, apart := none }

/-- 意味: 証明目標での、複数の文が読む入力と、その読み取りの名前の一覧。テーブル名だけの名前は、このどれかを指す。 -/
def among (d : Delivered) : List (String × List String) := (d.apart.map (·.2.2)).getD []

theorem goal_same (d : Delivered) : d.goal.target = d.target ∧ d.goal.contracts = d.contracts ∧ d.goal.constants = d.constants ∧ d.goal.bundle = d.bundle ∧
    d.goal.artifacts = d.artifacts ∧ d.goal.framework = d.framework := by
  unfold goal; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 意味: 宣言されていて、SQL が読みも呼びもしない依存先。ノードの名前と依存先の名前の組。閉包のノードの順。 -/
def unread (d : Delivered) : List (String × String) := d.nodes.flatMap fun n => n.unread.map (n.name, ·)

/-- 意味: 渡された変換の、解析木のパイプライン。 -/
def trees (d : Delivered) : GoogleSql.Tree.Stages := d.nodes.map fun n => (n.name, n.source)

/-- 意味: 証明の対象になるパイプライン。 -/
def stages (d : Delivered) : Stages := d.nodes.map fun n => (n.name, n.stage)

/-- 意味: ノードの問い合わせの計画の並び。 -/
def plansOf : Stage → List Rel
  | .result q _ | .view q _ | .cached q _ => [q]
  | .script s _ => s.map (·.2.rel)
  | .update u => (u.create ++ u.update ++ u.refresh.getD []).map (·.2.rel)

/-- 意味: 計画が参照するテーブルの名前。参照するたびに並ぶ。ビュー `vs` は、それが参照するものに開く。 -/
def refers (vs : List (String × List String)) (q : Rel) : List String := q.tables.flatMap fun n => (vs.lookup n).getD [n]

/-- 意味: 閉包のビューのそれぞれの、参照するテーブルの名前。 -/
def viewRefers (d : Delivered) : List (String × List String) :=
  d.nodes.foldl (fun vs n => match n.stage with | .view q _ | .cached q _ => (n.name, refers vs q) :: vs | _ => vs) []

/-- **The inputs that one statement refers to more than once**, a view counted as what it refers to. The version of a table at a fixed moment has one content anyway.

意味: 1 つの文が 2 度以上参照する入力の名前。過去の決まった時点の版は除く。 -/
def repeated (d : Delivered) : List String :=
  (d.inputs.map (·.table)).filter fun t => !((t.splitOn "@past:").length > 1) &&
    d.nodes.any fun n => (plansOf n.stage).any fun q => 1 < (refers d.viewRefers q).count t

/-- 意味: `l` の名前のうち、どの名前も 2 つまでを残した並び。 -/
def upToTwice (l : List String) : List String := l.foldr (fun x acc => if acc.count x < 2 then x :: acc else acc) []

/-- 題名: 2 つまで残した並びでも、2 度以上あるかどうかは変わらない -/
theorem upToTwice_count (t : String) : ∀ l : List String, (upToTwice l).count t = min 2 (l.count t)
  | [] => rfl
  | x :: l => by
    have ih := upToTwice_count t l
    simp only [upToTwice, List.foldr_cons] at ih ⊢
    by_cases h : x = t
    · subst h
      split
      · rw [List.count_cons_self, List.count_cons_self, ih]; omega
      · rw [List.count_cons_self, ih]; omega
    · split <;> simp only [List.count_cons_of_ne h, ih]

/-- 意味: 2 つの一覧が、どのビューについても、どの名前も 2 度以上挙げるかどうかまで同じであること。 -/
def SameTwice (ms vs : List (String × List String)) : Prop :=
  ∀ n t, min 2 (((ms.lookup n).getD [n]).count t) = min 2 (((vs.lookup n).getD [n]).count t)

theorem SameTwice.refers {ms vs : List (String × List String)} (h : SameTwice ms vs) (q : Rel) (t : String) :
    min 2 ((Delivered.refers ms q).count t) = min 2 ((Delivered.refers vs q).count t) := by
  unfold Delivered.refers
  induction q.tables with
  | nil => rfl
  | cons n ns ih => simp only [List.flatMap_cons, List.count_append]; have := h n t; omega

/-- 意味: `viewRefers` と同じ一覧で、どの名前も 2 つまでに詰めたもの。 -/
def viewRefersBy (d : Delivered) : List (String × List String) :=
  d.nodes.foldl (fun vs n => match n.stage with | .view q _ | .cached q _ => (n.name, upToTwice (refers vs q)) :: vs | _ => vs) []

theorem viewRefersBy_same (d : Delivered) : SameTwice d.viewRefersBy d.viewRefers := by
  unfold viewRefersBy viewRefers
  suffices ∀ (ns : List CoreNode) (ms vs : List (String × List String)), SameTwice ms vs → SameTwice
      (ns.foldl (fun vs n => match n.stage with | .view q _ | .cached q _ => (n.name, upToTwice (refers vs q)) :: vs | _ => vs) ms)
      (ns.foldl (fun vs n => match n.stage with | .view q _ | .cached q _ => (n.name, refers vs q) :: vs | _ => vs) vs) from
    this d.nodes [] [] fun _ _ => rfl
  intro ns
  induction ns with
  | nil => exact fun _ _ h => h
  | cons n ns ih =>
    intro ms vs h
    refine ih _ _ ?_
    have one (q : Rel) : SameTwice ((n.name, upToTwice (refers ms q)) :: ms) ((n.name, refers vs q) :: vs) := by
      intro m t
      simp only [List.lookup_cons]
      split
      · have := h.refers q t; simp only [Option.getD_some, upToTwice_count]; omega
      · exact h m t
    simp only
    cases n.stage <;> first | exact one _ | exact h

/-- 意味: `repeated` と同じ一覧。ビューの一覧は 1 回だけ作り、どの名前も 2 つまでを覚える。 -/
def repeatedBy (d : Delivered) : List String :=
  let vs := d.viewRefersBy
  (d.inputs.map (·.table)).filter fun t => !((t.splitOn "@past:").length > 1) &&
    d.nodes.any fun n => (plansOf n.stage).any fun q => 1 < (refers vs q).count t

/-- 題名: 実行するときの、1 つの文が 2 度以上参照する入力の一覧は、名前を 2 つまで覚えて得たものである

**Compiled code remembers at most two references to a name.** Without it, views that read each other twice double the list per level. -/
@[csimp] theorem repeated_run : @repeated = @repeatedBy := by
  funext d
  have h (q : Rel) (t : String) : decide (1 < (refers d.viewRefers q).count t) = decide (1 < (refers d.viewRefersBy q).count t) := by
    have := (viewRefersBy_same d).refers q t
    exact decide_eq_decide.2 (by omega)
  simp only [repeated, repeatedBy, h]

/-- **The schema every table with a state is expected to have before a run**: the columns of its node.

意味: 実行の前の状態を持つテーブルの、期待するスキーマ。列は、そのノードの出力の列。実際のテーブルがこのとおりであることは、外部で確認する。 -/
def states (d : Delivered) : List Schema.Table := (d.nodes.filter (·.hasState)).map fun n => outputTable n.name n.columns

/-- 意味: 場合 `p` に、実行の前に在るテーブル。 -/
def present (d : Delivered) (p : String → Branch) : List Schema.Table := d.states.filter fun t => (p t.table).present

/-- 意味: 対象が、パイプラインのテーブルを読む論理ビューか、マテリアライズドビューであるときの、その名前。実行の後に読むノードである（`Translate.settled`）。 -/
def reader (d : Delivered) : Option String :=
  if d.nodes.any fun n => n.name = d.target && (n.kind = Adapter.kindName .view || n.kind = Adapter.kindName .materializedView) && !n.view then some d.target else none

/-- 意味: 閉包が呼ぶ相手の契約のデータを、証明目標に置く形にしたもの。 -/
def goalContracts (d : Delivered) : List ContractDecl := d.contracts.map (·.apart d.reader)

/-- 意味: 契約の定数 `all` のうち、閉包が呼ぶ相手の契約を、証明目標に置く形にしたもの。 -/
def contractsOf (d : Delivered) (all : List Core.Contract) : List Core.Contract := d.goalContracts.filterMap fun c => (all[c.index]?).map c.seen

/-- 意味: 名前 `t` のテーブルを作るノード。閉包の操作が、自分の名前のほかに `t` を残すなら、その操作。ほかの名前は、そのまま。 -/
def maker (d : Delivered) (t : String) : String :=
  ((d.nodes.find? fun n => ((n.source.others n.name).map (·.1)).contains t).map (·.name)).getD t

/-- 意味: 変換したノードの、依存グラフでの種別。実行の前の内容を持ち越すノードは、成果物での種別が操作でも、増分更新とする。検証が問うのは、実行の前の自分の
テーブルを読んでよいかどうかと、後のノードがどちらの内容を読むかで、どちらも処理から決まるからである。 -/
def _root_.Flowtract.Translate.CoreNode.graphKind (n : CoreNode) : Dependency.NodeKind := if n.source.isUpdate then .incremental else kindOfName n.kind

/-- 意味: ノード `n` の文が名前で挙げる過去の版（`p.raw.orders@past`）のうち、入力テーブルであるもの。もとのテーブルを操作が書き換えても、版は入力テーブルのままである。 -/
def versionsOf (d : Delivered) (n : CoreNode) : List String := n.versions.filter (d.inputs.map (·.table)).contains

/-- A node of the dependency graph: its declared dependencies that are tables or views, the tables its translated query reads as its
references (`Translate.step` has already compared what each query reads with the dependency information of the
artifact). A node that keeps its content (`CoreNode.graphKind`) also has the references of its update: the tables the node reads and, if a statement of the update reads
it, the node itself, which is its state before the run. A table an operation leaves beside its own stands for this operation wherever a
node depends on it or reads it (`maker`), also where the project declares the table; `leftDeps` keeps which of these tables the node itself
declares, `standIns` which operations stand there only for such a table. `sqlRefs` never has the node itself, so a creation that reads the own table is refused. A version of a table at an earlier point in time (`Tree.Past`) is an input
of its own, both a dependency and a reference, so that an assumption may be about it.

意味: 変換したノード `n` の、依存グラフでの記録。成果物が宣言した依存先のうち、入力テーブルか閉包のノードで
あるものを依存先に、変換したクエリが読むテーブルを参照に持つ。実行の前の内容を持ち越すノード（`CoreNode.graphKind`）は、更新の処理の参照も持ち、更新の処理が自分のテーブルの
実行の前の内容を読むときだけ、その中に自分自身を含む。操作が自分の名前のほかに残すテーブルは、依存先と参照では、それを残す操作に置き換え
（プロジェクトが宣言しているテーブルでも同じ）、どのテーブルを依存先に挙げたかは、別に残す（`leftDeps`）。操作そのものを挙げていないことも残す（`standIns`）。文が名前で挙げる過去の版は、入力テーブルとして、依存先にも参照にも入る（`versionsOf`）。 -/
def graphNode (d : Delivered) (n : CoreNode) : Dependency.Node :=
  { name := n.name, kind := n.graphKind, aliases := [],
    declaredDeps := ((n.dependencies.map d.maker).filter fun t => t != n.name && ((d.inputs.map (·.table)).contains t || (d.nodes.map (·.name)).contains t)) ++ d.versionsOf n
    sqlRefs := n.reads.map d.maker ++ d.versionsOf n, sqlDigest := n.definitionDigest
    incrementalRefs := if n.graphKind = .incremental then
      some (n.reads.map d.maker ++ d.versionsOf n ++ (Stages.readsOnUpdate n.stage).filter (· = n.name)) else none
    leftDeps := (n.dependencies.filter fun t => d.maker t != t).map fun t => (t, d.maker t)
    standIns := (n.dependencies.map d.maker).filter fun t => !n.dependencies.contains t }

/-- 意味: 変換の結果から作る、依存閉包の依存グラフ。閉包のノードと、ソースとしての、宣言された外部入力テーブル。 -/
def graph (d : Delivered) : Dependency.Graph := { nodes := d.nodes.map d.graphNode, sources := d.inputs.map (·.table) }

/-- 意味: どのノードの処理も、依存グラフでのそのノードの記録と合っていること（`stageDeclared`）。宣言された依存先だけを、決まった時点の内容で読み、
自分のテーブルの、実行の前の内容を読むのは、更新の処理だけである。 -/
def readsAgree (d : Delivered) : Bool :=
  let g := d.graph
  d.nodes.all fun n => (g.find? n.name).any fun nd => stageDeclared g nd n.stage

/-- The declarations of the goals. `all`: the constant the project names for its contracts. -/
def decls (d : Delivered) (all : List Core.Contract) : GoogleSql.Core.Decls where
  tables n := (d.inputs.find? (fun t => @decide (t.table = n) (Core.nameEq _ _))).map fun t => (modelColumns t).map (·.2)
  contracts := d.contractsOf all

def required (d : Delivered) (n : String) : List Nat := ((d.inputs.find? (·.table = n)).map requiredColumns).getD []

/-- 意味: 読み取った契約が、プロジェクトの定数にある契約と同じであること。 -/
def ContractsOk (d : Delivered) (all : List Core.Contract) : Prop :=
  ∀ c ∈ d.goalContracts, ∃ x, all[c.index]? = some x ∧ c.Describes x

/-- The declarations with contracts that promise nothing: what a run of the tool can compute with. -/
def data (d : Delivered) : Core.Decls := { d.decls [] with contracts := d.contracts.map (·.contract) }

/-- **Nothing of the closure meets a table of an operation at the wrong time.**

意味: 閉包の操作が、自分の名前のほかに残すどのテーブル `w` についても、`w` は閉包のノードの名前ではなく、`w` を依存先に宣言するどのノードも、
宣言された依存をたどってその操作を待ち、`w` を残す操作はほかに無く、操作は、`w` の前からあった行を読まず、`w` は外部の入力テーブルではなく、閉包が読むワイルド
カードテーブルの名前は `w` に合わないこと。操作が作って消すテーブルは、`others` に入らないので、ここでは
比べない。変換が、時点の決まらない別の操作があれば断る（`leftFault?`）。 -/
def Ordered (d : Delivered) : Prop :=
  ∀ n ∈ d.nodes, ∀ w ∈ (n.source.others n.name).map (·.1),
    (∀ m ∈ d.nodes, m.name ≠ w) ∧
    (∀ m ∈ d.nodes, w ∈ m.dependencies → m.name ∈ waiters n.name (d.nodes.map fun m => (m.name, m.dependencies))) ∧
    (∀ m ∈ d.nodes, w ∈ (m.source.others m.name).map (·.1) → m.name = n.name) ∧
    w ∉ n.reads ∧ ∀ t ∈ d.inputs, t.table ≠ w ∧ t.covers w = false

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 80000 in
instance (d : Delivered) : Decidable d.Ordered := by unfold Ordered; infer_instance

/-- **What the conversion guarantees of its result.** Every part is computed.

意味: 変換が、自分の結果について確かめること。どの場合の、どの問い合わせにも、書かれた列の型が付く。対象は閉包のノードである。ビューが
対象なら、閉包にテーブルは無い。契約の相手は、互いに異なる。実行の前の状態に期待するスキーマは、そのノードが作るテーブルの列と同じである。
操作が残すテーブルを、それを依存先に宣言するノードが早すぎる時点で読むことは無く、残す操作はほかに無い（`Ordered`）。
どの文も、ほかのノードのスクリプトの途中のテーブルを読まず、途中のテーブルは再帰の作業テーブルの名前を持たない。どのノードも、宣言された依存先だけを読む（`readsAgree`）。検証は、解決し直した
定義について、同じことをもう一度確かめる。 -/
structure Checked (d : Delivered) : Prop where
  typed : Stages.WellTyped d.data d.stages
  target : d.target ∈ d.nodes.map (·.name)
  view : ∀ n ∈ d.nodes, n.name = d.target → n.view = true → ∀ m ∈ d.nodes, m.view = true
  distinct : (d.contracts.map (·.callee)).Nodup
  states : d.states.map (fun t => (t.table, (modelColumns t).map (·.2))) = d.stages.states.map fun x => (x.1, x.2.cols)
  ordered : d.Ordered
  apart : d.trees.apart = true
  reads : d.readsAgree = true

/-- **What a goal needs of the translation it is about**: the parts of `Checked` that do not speak of the dependency graph. -/
structure Fit (d : Delivered) : Prop where
  typed : Stages.WellTyped d.data d.stages
  target : d.target ∈ d.nodes.map (·.name)
  view : ∀ n ∈ d.nodes, n.name = d.target → n.view = true → ∀ m ∈ d.nodes, m.view = true
  distinct : (d.contracts.map (·.callee)).Nodup
  states : d.states.map (fun t => (t.table, (modelColumns t).map (·.2))) = d.stages.states.map fun x => (x.1, x.2.cols)

theorem Checked.fit {d : Delivered} (h : d.Checked) : d.Fit := ⟨h.typed, h.target, h.view, h.distinct, h.states⟩

theorem fit_iff {d : Delivered} : d.Fit ↔ Stages.WellTyped d.data d.stages ∧ d.target ∈ d.nodes.map (·.name) ∧
    (∀ n ∈ d.nodes, n.name = d.target → n.view = true → ∀ m ∈ d.nodes, m.view = true) ∧ (d.contracts.map (·.callee)).Nodup ∧
    d.states.map (fun t => (t.table, (modelColumns t).map (·.2))) = (d.stages.states.map fun x => (x.1, x.2.cols)) :=
  ⟨fun h => ⟨h.typed, h.target, h.view, h.distinct, h.states⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

instance (d : Delivered) : Decidable d.Fit := decidable_of_iff _ fit_iff.symm

theorem checked_iff {d : Delivered} : d.Checked ↔ Stages.WellTyped d.data d.stages ∧ d.target ∈ d.nodes.map (·.name) ∧
    (∀ n ∈ d.nodes, n.name = d.target → n.view = true → ∀ m ∈ d.nodes, m.view = true) ∧ (d.contracts.map (·.callee)).Nodup ∧
    d.states.map (fun t => (t.table, (modelColumns t).map (·.2))) = (d.stages.states.map fun x => (x.1, x.2.cols)) ∧ d.Ordered ∧ d.trees.apart = true ∧ d.readsAgree = true :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩⟩

instance (d : Delivered) : Decidable d.Checked := decidable_of_iff _ checked_iff.symm

section
variable {d : Delivered} {all : List Core.Contract}

private theorem describes : ∀ {l : List ContractDecl}, (∀ c ∈ l, ∃ x, all[c.index]? = some x ∧ c.Describes x) →
    (l.filterMap fun c => (all[c.index]?).map c.seen).map (·.callee) = l.map (·.callee) ∧
    ∀ f, ((l.filterMap fun c => (all[c.index]?).map c.seen).find? fun c => c.callee = f).map (fun c => (c.form, c.consts)) =
      ((l.map (·.contract)).find? fun c => c.callee = f).map fun c => (c.form, c.consts)
  | [], _ => ⟨rfl, fun _ => rfl⟩
  | c :: l, hl => by
    obtain ⟨x, h1, h2, h3, -, -, h4, -⟩ := hl c List.mem_cons_self
    obtain ⟨i1, i2⟩ := describes (l := l) fun c hc => hl c (List.mem_cons_of_mem _ hc)
    obtain ⟨e1, e2, e3, -⟩ := c.seen_data x
    refine ⟨by simp [h1, h2, i1, e1], fun f => ?_⟩
    simp only [List.filterMap_cons, h1, Option.map_some, List.map_cons, List.find?_cons, ContractDecl.contract, e1, h2]
    by_cases e : c.callee = f
    · simp [e, e2, e3, h3, h4]
    · simpa [e, ContractDecl.contract, Function.comp_def] using i2 f

/-- 題名: 対象が、テーブルを読むビューであるとき、証明目標の契約では、実行の全体についての約束が、そのビューを後で読むことに及ばない

**The contracts of the goals of a view over tables**: each is one of the project, with the reading apart (`Core.RunWorld.reading_free`).

変数:
* `all` — プロジェクトの契約の定数
* `n` — 対象のビュー -/
theorem reader_contracts (ha : d.ContractsOk all) {n : String} (hr : d.reader = some n) : ∀ c ∈ d.contractsOf all, ∃ x ∈ all, c = x.apart n := by
  intro c hc
  obtain ⟨z, hz, h1⟩ := List.mem_filterMap.1 hc
  obtain ⟨x, h2, rfl⟩ := Option.map_eq_some_iff.1 h1
  refine ⟨x, List.mem_of_getElem? h2, ?_⟩
  obtain ⟨x', h3, h4⟩ := ha z hz
  obtain rfl : x = x' := Option.some.inj (h2.symm.trans h3)
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz
  have h5 := h4.2.2.2.2.2.2.2.1
  rw [hr] at h5 ⊢
  simp only [ContractDecl.apart, ContractDecl.seen] at h5 ⊢
  cases hs : y.same with
  | none => rw [hs] at h5; simp only [Option.map_none] at h5 ⊢; cases x; simp_all [Core.Contract.apart]
  | some k =>
    obtain ⟨sc, cols⟩ := k
    rw [hs] at h5
    cases sc with
    | statement => cases x; simp_all [Core.Contract.apart, Same.apart, Same.declared]
    | run => rfl
    | apart _ => rfl

theorem goalContracts_contract (d : Delivered) : d.goalContracts.map (·.contract) = d.contracts.map (·.contract) := by
  simp only [goalContracts, List.map_map]
  refine List.map_congr_left fun c _ => ?_
  simp only [Function.comp, ContractDecl.apart]; split <;> rfl

theorem goalContracts_callee (d : Delivered) : d.goalContracts.map (·.callee) = d.contracts.map (·.callee) := by
  simp only [goalContracts, List.map_map]
  refine List.map_congr_left fun c _ => ?_
  simp only [Function.comp, ContractDecl.apart]; split <;> rfl

theorem sameData (hc : d.ContractsOk all) : SameData d.data (d.decls all) := ⟨rfl, fun f => by
  have h := ((describes hc).2 f).symm
  rw [d.goalContracts_contract] at h
  exact h⟩

/-- 題名: 変換が確かめた型は、証明の対象でもそのまま成り立つ

**The part `typed` of an established verification**, for the contracts of the project.

**読み取った契約がプロジェクトの定数と一致するなら、変換が確かめた型は、証明の対象でもそのまま成り立つ。** -/
theorem Fit.wellTyped (h : d.Fit) (hc : d.ContractsOk all) : Stages.WellTyped (d.decls all) d.stages :=
  ⟨h.typed.names, h.typed.inputs, (sameData hc).stages [] _ ▸ h.typed.types, h.typed.columns⟩

theorem contractsOf_nodup (d : Delivered) {all : List Core.Contract} (h : (d.contracts.map (·.callee)).Nodup) (hc : d.ContractsOk all) :
    ((d.contractsOf all).map (·.callee)).Nodup := by
  unfold contractsOf
  rw [(describes hc).1, d.goalContracts_callee]; exact h

/-- The part `distinct` of the declarations being sound. -/
theorem Fit.contracts_distinct (h : d.Fit) (hc : d.ContractsOk all) : ((d.decls all).contracts.map (·.callee)).Nodup := d.contractsOf_nodup h.distinct hc

end

/-! ## The generated premises and where they come from -/

/-- 意味: 大きさを測る処理を持つ、書き込みを行うノードと、その大きさの種類。ビューの中の処理は、それを読むノードのものになる。どの場合の処理も
数える。 -/
def measured : Views → Stages → List (String × List SizeKind)
  | _, [] => []
  | vs, (n, .view q _) :: rest => measured ((n, vs.plan q) :: vs) rest
  | vs, (n, .result q _) :: rest => (n, ((vs.plan q).push []).sizes) :: measured vs rest
  | vs, (n, .cached q _) :: rest => (n, ((vs.plan q).push []).sizes) :: measured ((n, vs.plan q) :: vs) rest
  | vs, (n, .script s _) :: rest => (n, Stages.segmentSizes vs s) :: measured vs rest
  | vs, (n, .update u) :: rest => (n, Stages.segmentSizes vs (u.create ++ u.update ++ u.refresh.getD [])) :: measured vs rest

/-- 意味: 生成する前提の、大きさの種類。 -/
def sizes (d : Delivered) : List SizeKind := d.stages.sizes d.target

/-- 意味: 閉包が論理ビューだけからなること。対象のビューの問い合わせが、大きさを測る。 -/
def onlyViews (d : Delivered) : Bool := d.stages.states.isEmpty && (d.stages.closure fun _ => ⟨true, false⟩).all (·.2.isView)

theorem measured_sizes : ∀ (es : Stages) (vs : Views), (measured vs es).flatMap (·.2) = Stages.sizes.go vs es
  | [], _ => rfl
  | (_, .view ..) :: rest, _ => measured_sizes rest _
  | (n, .cached q _) :: rest, vs => by simp [measured, Stages.sizes.go, measured_sizes rest]
  | (_, .result ..) :: rest, vs | (_, .script ..) :: rest, vs | (_, .update ..) :: rest, vs => by
    simp [measured, Stages.sizes.go, measured_sizes rest vs]

/-- 意味: Flowtract が生成する前提の種類ごとの、そのもとになったノード。 -/
def premises (d : Delivered) : List (SizeKind × List String) :=
  d.sizes.map fun k => (k,
    if d.onlyViews then [d.target] else ((measured [] d.stages).filter (·.2.contains k)).map (·.1))

/-- 意味: 現在の日付か時刻を使う文を持つノード。1 つも無ければ、実行の時点についての前提は生成しない。 -/
def clockNodes (d : Delivered) : List String := ((d.stages.clocked d.target).map (·.1)).eraseDups

/-- `premises`, with every view looked at once (`Core.Stages.nodeKinds`). -/
def premisesBy (d : Delivered) : List (SizeKind × List String) :=
  let kinds := Stages.nodeKinds [] d.stages
  (d.stages.sizesBy d.target).map fun k => (k, if d.onlyViews then [d.target] else (kinds.filter (·.2.contains k)).map (·.1))

theorem measured_kinds (k : SizeKind) : ∀ (es : Stages) {vs : Views} {ks : Core.ViewKinds}, vs.Measure ks →
    ((Stages.nodeKinds ks es).filter (·.2.contains k)).map (·.1) = ((measured vs es).filter (·.2.contains k)).map (·.1)
  | [], _, _, _ => rfl
  | (n, .view q _) :: rest, _, _, h => measured_kinds k rest (h.cons n q)
  | (n, .result q _) :: rest, vs, ks, h => by
    have he : ((q.kinds ks).contains k) = (((vs.plan q).push []).sizes.contains k) := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]; exact (Core.Rel.placed_kinds h q).symm
    simp only [Stages.nodeKinds, measured, List.filter_cons, he]
    split <;> simp only [List.map_cons, measured_kinds k rest h]
  | (n, .cached q _) :: rest, vs, ks, h => by
    have he : ((q.kinds ks).contains k) = (((vs.plan q).push []).sizes.contains k) := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]; exact (Core.Rel.placed_kinds h q).symm
    simp only [Stages.nodeKinds, measured, List.filter_cons, he]
    split <;> simp only [List.map_cons, measured_kinds k rest (h.cons n q)]
  | (n, .script s _) :: rest, vs, ks, h | (n, .update _) :: rest, vs, ks, h => by
    simp only [Stages.nodeKinds, measured, List.filter_cons, Bool.eq_iff_iff.2 (List.contains_iff_mem.trans ((Stages.mem_segmentKinds h _ k).trans List.contains_iff_mem.symm))]
    split <;> simp only [List.map_cons, measured_kinds k rest h]

/-- 題名: どのビューも 1 回だけ調べて求めた、生成する前提の一覧は、定義どおりの一覧と同じである -/
@[csimp] theorem premises_eq_by : @premises = @premisesBy := by
  funext d
  unfold premises premisesBy sizes
  rw [Stages.sizes_eq_by]
  dsimp only
  simp only [measured_kinds _ d.stages .nil]

/-- 題名: 挙げる環境の前提の種類は、証明の対象に入る前提の種類と同じである

The premises listed are exactly those of the goal.

**挙げる前提は、証明の対象に入る前提と、過不足なく同じである。** -/
theorem premises_kinds (d : Delivered) : d.premises.map (·.1) = d.stages.sizes d.target := by
  simp [premises, sizes, Function.comp_def]

/-- 題名: 生成したどの前提にも、もとになったノードがある

Every generated premise has a node it comes from.

**生成したどの前提にも、もとになったノードがある。** -/
theorem premises_origin (d : Delivered) : ∀ p ∈ d.premises, p.2 ≠ [] := by
  intro p hp
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
  dsimp only
  split
  · simp
  · rename_i h
    have hk : k ∈ Stages.sizes.go [] d.stages := by
      unfold sizes Stages.sizes at hk
      split at hk
      · rename_i hs
        have hv : ((d.stages.closure fun _ => ⟨true, false⟩).all (·.2.isView)) = false := by simpa [onlyViews, hs] using h
        rw [Closure.sizes, hv] at hk
        exact Stages.sizes_closure _ _ k (SizeKind.mem_among.1 hk)
      · exact SizeKind.mem_among.1 hk
    rw [← measured_sizes, List.mem_flatMap] at hk
    obtain ⟨x, hx, hkx⟩ := hk
    have : x.1 ∈ ((measured [] d.stages).filter (·.2.contains k)).map (·.1) :=
      List.mem_map_of_mem (List.mem_filter.2 ⟨hx, by simpa using hkx⟩)
    exact List.ne_nil_of_mem this

end Delivered

end Flowtract.Translate
