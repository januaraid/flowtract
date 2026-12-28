import Flowtract.GoogleSql.Core.Check
import Flowtract.GoogleSql.Core.ViewReads
import Flowtract.GoogleSql.Core.Callees
import Flowtract.GoogleSql.Core.Drawn
import Flowtract.Adapter
import Flowtract.Schema.Json
import Flowtract.Schema.Nested
import Flowtract.GoogleSql.Tree.ConvViews
import Flowtract.GoogleSql.Tree.Mentions
import Flowtract.GoogleSql.Tree.Script.Apart
import Flowtract.GoogleSql.Analyzer.Pinned
import Flowtract.Translate.Document
import Flowtract.Translate.ReadNames
import Flowtract.Translate.Interface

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

mutual
/-- 意味: 型が、配列か FLOAT64 か、要素か項目にそれを持つこと。保存されたテーブルとビューとで、読める値が違いうる型である。 -/
def _root_.Flowtract.GoogleSql.Core.SqlType.viewDiffers : SqlType → Bool
  | .float64 | .array _ => true
  | .struct fs => anyViewDiffers fs
  | _ => false
/-- 意味: STRUCT の項目 `fs` のどれかの型が、`viewDiffers` であること。 -/
def anyViewDiffers : List (String × SqlType) → Bool
  | [] => false
  | f :: fs => f.2.viewDiffers || anyViewDiffers fs
end

/-- 意味: 宣言に、STRUCT の列（STRUCT の配列を含む）があるか。 -/
def hasStruct (t : Schema.Table) : Bool :=
  t.columns.any fun c => match c.type with | .struct _ => true | _ => false

/-- 意味: どの入力テーブルについても確認すること。列の一覧と、列の照合順序と、キー。 -/
def columnsAsks : List Ask :=
  [
    { en := "The table has exactly the columns listed here, in this order, with these types and modes. A column listed as TIMESTAMP is a plain TIMESTAMP, not TIMESTAMP(12)."
      ja := "表は、ちょうどここに挙げた列を、この順序で、これらの型とモードで持つ。TIMESTAMP と挙げた列は、ただの TIMESTAMP で、TIMESTAMP(12) ではない。" },
    { en := "A column listed without a collation has none, also not through a default collation of its table or dataset."
      ja := "照合順序（collation）を書いていない列は、照合順序を持たない。表やデータセットの既定の照合順序によって付くことも無い。" },
    { en := "If the table has a primary key or a foreign key that the SQL and the settings of the project do not show, its rows satisfy it whenever the table is read: the values of a primary key are unique and not NULL, and those of a foreign key occur in the table it refers to. No such foreign key refers to a table that the pipeline makes."
      ja := "プロジェクトの SQL と設定に現れない主キーか外部キーが表に在るなら、表が読まれるときには、いつも、その行はキーを守る。主キーの値には重複も NULL も無く、外部キーの値は、指すテーブルに在る。そのような外部キーは、パイプラインの作る表を指さない。"
      more := "BigQuery does not check a key, but may rely on it and then return other rows. Keys that the SQL of the project declares on the table where Flowtract can read them are listed apart."
      moreJa := "BigQuery は、キーを確かめないが、それに頼って、違う行を返すことがある。プロジェクトの SQL がこの表に宣言していて、Flowtract が読めるキーは、別に挙げる。" } ]

/-- 意味: STRUCT の列があるときに確認すること。 -/
def structAsk : Ask :=
  { en := "The fields inside a STRUCT, at any depth, are exactly the ones listed with it, in this order, with these types and modes, and none of them has a collation, through a default or of its own."
    ja := "STRUCT の中の項目は、どの深さでも、その STRUCT とともに挙げた項目とちょうど同じで、順序、型、モードも挙げたとおりである。どの項目も照合順序を持たない。既定によって付くことも無い。"
    more := "A declaration has no place to state a collation there, and the model compares such texts by their characters."
    moreJa := "宣言には、そこに照合順序を書く場所が無く、モデルはその文字列を文字のとおりに比べる。" }

/-- 意味: REQUIRED の列か項目があるときに確認すること。`names` は、その名前の一覧。 -/
def requiredAsk (names : String) : Ask :=
  { en := "What is listed with the mode REQUIRED has this mode in the real table, and holds no NULL, also as the account of the run sees it: no data masking shows it a NULL."
    ja := "モードを REQUIRED と挙げたものは、実際の表でもそのモードであり、NULL を持たない。実行するアカウントに見えるものとしても、そうである（データマスキングが、NULL に見せない）。"
    more := "This is a premise of every proof goal Flowtract generates from this model, for: " ++ names ++ ". REQUIRED is an enforced constraint of BigQuery; PRIMARY KEY and other constraints that are not enforced are not such a premise."
    moreJa := "これは、Flowtract がこのモデルから生成するどの証明目標にも入る前提である。対象：" ++ names ++ "。REQUIRED は BigQuery が強制する制約である。PRIMARY KEY のような、強制されない制約は、この前提にならない。" }

/-- 意味: STRUCT の中に REQUIRED の項目があるときに、加えて確認すること。 -/
def nestedRequiredAsk : Ask :=
  { en := "A REQUIRED field inside a STRUCT holds no NULL in any STRUCT that is there, also where the STRUCT is an element of an array; where the STRUCT itself is NULL, nothing is asked of the field."
    ja := "STRUCT の中の REQUIRED の項目は、存在するどの STRUCT でも NULL を持たない。配列の要素の STRUCT でも同じである。STRUCT そのものが NULL の場合、その項目については何も求めない。"
    more := "Its name is written after the names of the column and of the fields around it, with dots."
    moreJa := "その名前は、それを囲む列と項目の名前の後に、点でつないで書いている。" }

/-- A stored table cannot hold these values; a view can show them, and the proofs take the rows of every input to have none.

意味: 配列か FLOAT64 の列があるときに確認すること。保存されたテーブルでは、いつも成り立つ。 -/
def viewInputAsk : Ask :=
  { en := "If the table is in fact a view or an external table, no array in its rows is NULL, has a NULL element or has more elements than INT64 can count, and no FLOAT64 value in them is -0.0."
    ja := "表が実際にはビューか外部テーブルであるなら、その行のどの配列も、NULL でなく、NULL の要素を持たず、要素の数は INT64 に収まる。また、どの FLOAT64 の値も -0.0 でない。"
    more := "The proofs use this of every input. BigQuery stores none of these in a table, so of a table that is neither, nothing has to be looked at. Of the rows of a file it ensures nothing of the kind."
    moreJa := "証明は、どの入力についてもこれを使う。BigQuery は、テーブルにこれらを保存しない。だから、どちらでもないテーブルなら、何も確かめなくてよい。ファイルの行については、BigQuery は、このようなことを保証しない。" }

/-- 意味: 疑似列があるときに確認すること。 -/
def pseudoAsk : Ask :=
  { en := "The table has the columns marked as pseudo columns, though the schema of the real table does not list them, and one with the mode REQUIRED is never NULL (which is always so for _TABLE_SUFFIX of a wildcard table)."
    ja := "疑似列と書いた列は、実際の表のスキーマには載っていないが、その表はそれらの列を持つ。モードが REQUIRED のものは NULL にならない（ワイルドカードテーブルの _TABLE_SUFFIX は、常に NULL にならない）。"
    more := "BigQuery itself gives them to the table, and SELECT * leaves them out. Nothing else is assumed of their values beyond the type."
    moreJa := "BigQuery 自身が表に与える列で、SELECT * には現れない。その値については、型のほかに何も仮定していない。" }

/-- 意味: ワイルドカードテーブルについて確認すること。 -/
def wildcardAsks : List Ask :=
  [
    { en := "Where the name ends with *: the columns listed are those of the newest of the tables whose names begin with what is before it, and every column, and every field inside a STRUCT, of the mode REQUIRED is in all of these tables with that mode."
      ja := "名前が * で終わるなら、ここに挙げた列は、* の前の部分で名前が始まる表のうち、最も新しいものの列である。モードが REQUIRED の列と、STRUCT の中の REQUIRED の項目は、すべての表に同じモードで有る。"
      more := "The table stands for all of these tables, at the moment a query reads it. Its rows are the rows of all of them, a column that one of them lacks is NULL there, and _TABLE_SUFFIX is the rest of the name of the table of the row. BigQuery takes the columns from the newest one."
      moreJa := "この表は、問い合わせが読む時点での、これらの表のすべてを表す。行はそのすべての表の行であり、ある表に無い列は、その表の行では NULL である。_TABLE_SUFFIX は、行のある表の名前の残りの部分である。BigQuery は、列をそのうち最も新しい表から取る。" },
    { en := "Where the name ends with *: a column has the same type in every one of these tables that has it, every REPEATED column is in all of them, no view has such a name, and the tables may be read together with their partitioning and clustering."
      ja := "名前が * で終わるなら、列の型は、その列を持つどの表でも同じであり、REPEATED の列はすべての表に有り、そのような名前のビューは無く、表の分割とクラスタリングは、一緒に読めるものである。"
      more := "BigQuery reads all of them for this, also those that a condition on _TABLE_SUFFIX leaves out, and otherwise the query can fail or give NULL for an array, which the model has in no row of an input."
      moreJa := "BigQuery は、_TABLE_SUFFIX の条件で外れる表も含めて、これを見る。そうでなければ、問い合わせが失敗したり、配列が NULL になったりすることがある。モデルでは、入力の行に NULL の配列は無い。" } ]

/-- 意味: どの行が期限で消えていてもよいと宣言したテーブルについて確認すること。 -/
def anyRowAsk : Ask :=
  { en := "Where the name of a table that loses rows by age ends with *, at least one of the tables is there at every read."
    ja := "期限で行の消える表の名前が * で終わるなら、どの読み取りの時点にも、名前の合う表が少なくとも 1 つ有る。"
    more := "BigQuery deletes the rows of old partitions, or, if the name ends with *, old tables of that name, at a time that is not known. The formal model allows that any of the rows of this table are gone, for every place that reads the table different ones; nothing is assumed of the number of days. Where this table is declared without an expiration, or with a narrower one, the expiration is that of another declaration of the same rows: a wildcard table that stands for this table, or a table that this wildcard table stands for."
    moreJa := "BigQuery は、古いパーティションの行を、名前が * で終わるなら名前の合う古い表も、いつとは分からない時点で消す。形式モデルは、この表のどの行が消えていることも許し、消えている行は、表を読む場所ごとに違ってよい。日数については何も仮定していない。この表の宣言に期限が無いか、もっと狭い期限が書かれているなら、期限は、同じ行についての別の宣言のものである。別の宣言とは、この表を含むワイルドカードテーブルか、このワイルドカードテーブルが含む表である。" }

/-- 意味: 分割の列と期限を宣言したテーブルについて確認すること。`table` は表、`column` は分割の列、`unit` は単位、`ms` は期限のミリ秒の数。 -/
def agingAsk (table column unit ms : String) : Ask :=
  { en := "The table " ++ table ++ " is partitioned by the column " ++ column ++ " by " ++ unit ++ ", in UTC, and its partition expiration is and was never shorter than " ++ ms ++ " milliseconds."
    ja := "表 " ++ table ++ " は、列 " ++ column ++ " の値を UTC の " ++ unit ++ " で区切って分割され、パーティションの期限は、これまでも今も " ++ ms ++ " ミリ秒より短くない。"
    more := "BigQuery deletes the rows of old partitions, at a time that is not known; a partition is taken to expire that long after its start, the earlier of the two readings of the documentation. The formal model allows that the rows whose partition can have reached that age are gone, also the rows without a value in that column and those outside the years 1960 to 2159, for every place that reads the table different ones; if the declared column is no DATE, DATETIME or TIMESTAMP column of the table, any rows."
    moreJa := "BigQuery は、古いパーティションの行を、いつとは分からない時点で消す。パーティションは、始まりからその時間で期限が切れるものとする（公式の文書の 2 通りの読み方のうち、早いほう）。形式モデルは、パーティションがその古さに達しうる行と、その列に値の無い行と、1960 年から 2159 年までの外の行が消えていることを許し、消えている行は、表を読む場所ごとに違ってよい。宣言した列が、この表の DATE、DATETIME、TIMESTAMP の列でなければ、どの行が消えていることも許す。" }

/-- 意味: BigQuery が強制しない制約について確認すること。 -/
def unenforcedAsk : Ask :=
  { en := "If the real table declares constraints BigQuery does not enforce (PRIMARY KEY, FOREIGN KEY), its data do not violate them."
    ja := "実際の表が BigQuery の強制しない制約（PRIMARY KEY、FOREIGN KEY）を宣言している場合、そのデータはそれらに違反しない。"
    more := "By the documentation of BigQuery a query over data that violate them may return incorrect results, which is outside the formal model. Flowtract read no real table: the schema is the one declared in Lean."
    moreJa := "BigQuery の文書によれば、それらに違反するデータに対する問合せは誤った結果を返し得るが、それは形式モデルの外である。Flowtract は実際の表を読んでいない。スキーマは Lean で宣言されたものである。" }

/-- **What has to be confirmed of the files of an external table.** They are no table: they have no key, no constraint and no stored value of which BigQuery ensures anything.

意味: 外部テーブルのファイルの行を表す入力について、外部で確認すること。 -/
def filesAsks : List Ask :=
  [
    { en := "Read with the options of the statement that makes the external table, every row of these files has exactly the columns listed here, in this order, with values of these types, and no column has a collation, also not through a default collation of the dataset."
      ja := "これらのファイルのどの行も、外部テーブルを作る文のオプションのとおりに読めば、ちょうどここに挙げた列を、この順序で、これらの型の値で持つ。どの列も照合順序を持たない。データセットの既定の照合順序によって付くことも無い。"
      more := "Nothing else is assumed of the values: every column can be NULL, an array can be NULL or have a NULL element, a FLOAT64 can be -0.0, and rows can occur more than once."
      moreJa := "値については、ほかに何も仮定していない。どの列も NULL になりえ、配列は、NULL であることも、NULL の要素を持つこともあり、FLOAT64 の値は -0.0 でありえ、同じ行が何度もありうる。" } ]

/-- **What has to be confirmed of an external table.** The model reads the table in every statement, with rows of its own for each, and has no failure of the reading.

意味: 外部テーブルについて確認すること。 -/
def externalAsk : Ask :=
  { en := "This is an external table. Whenever a statement of the pipeline reads it, its files, or the other system behind it, can be read, every row fits the columns listed here, and nothing changes there while the statement reads."
    ja := "これは外部テーブルである。パイプラインの文が読むときには、いつも、そのファイルか、もとになるほかのシステムを読むことができ、どの行もここに挙げた列に合い、文が読んでいる間は変わらない。"
    more := "BigQuery stores no row of it. A file that is missing, or that does not fit, makes the statement fail; the formal model has no such failure. BigQuery promises no consistent result while the files change under a query. Between two statements they may change; the model covers that. If the table allows bad records or ignores unknown values, rows and values can be left out without an error, and no proof says anything about those."
    moreJa := "BigQuery は、この表の行を保存していない。ファイルが無いか、列に合わなければ、文は失敗する。形式モデルに、その失敗は無い。問い合わせの途中でファイルが変わるとき、BigQuery は、矛盾の無い結果を約束しない。文と文の間では変わってよい。モデルは、その場合を含む。表の設定が、読めない行を許すか、知らない値を無視するなら、行や値がエラーにならずに落ちうる。落ちたものについては、どの証明も何も述べない。" }

/-- 意味: 外部テーブル、疑似列、ワイルドカードテーブル、行が期限で消えるテーブルについて、確認すること。どれも無ければ空。 -/
def specialAsks (t : Schema.Table) : List Ask :=
  (if t.fromOutside then [externalAsk] else []) ++ (if t.columns.any (·.pseudo) then [pseudoAsk] else []) ++ (if t.wildcard then wildcardAsks else []) ++
  match t.expires with
  | .never => []
  | .anyRow => [anyRowAsk]
  | .partitions c u ms => [agingAsk t.table c u.name (toString ms)]

/-- **What has to be confirmed of one external input table**, beside its columns.

意味: 外部入力テーブル 1 つについて、外部で確認すること。列の一覧は、文書の別の項目に並ぶ。REQUIRED についてのことは、証明の前提になっている列と項目
（`requiredNames`）があるときに、ビューについてのことは、モデルの列に配列か FLOAT64 があるときに挙げる。 -/
def schemaAsks (t : Schema.Table) : List Ask :=
  if Core.fromFiles t.table then filesAsks ++ [externalAsk] else
  let names := requiredNames t
  columnsAsks ++ (if hasStruct t then [structAsk] else []) ++
    (if names.isEmpty then [] else requiredAsk (", ".intercalate (names.map (".".intercalate ·))) :: (if names.any (·.length > 1) then [nestedRequiredAsk] else [])) ++
    (if (modelColumns t).any (·.2.viewDiffers) then [viewInputAsk] else []) ++ specialAsks t ++ [unenforcedAsk]

/-- 題名: 外部テーブルの宣言と、疑似列 `_FILE_NAME` を持つ宣言には、ファイルを読めて行が列に合うことの確認を、いつも示す

変数:
* `t` — 宣言。例: `p.raw.rates` -/
theorem external_asked {t : Schema.Table} (h : t.fromOutside = true) : externalAsk ∈ schemaAsks t := by
  unfold schemaAsks specialAsks
  split <;> simp

/-- 意味: 入力テーブルの前提の文の、書き出し。 -/
def schemaLead (table : String) : String := "The table " ++ table ++ " of the environment in which the pipeline runs: "

/-- 意味: 外部テーブルのファイルの行を表す入力 `table` の前提の、書き出し。 -/
def filesLead (table : String) : String := "The rows of the files, named " ++ table ++ " here: "

/-- 意味: `filesLead` の日本語。 -/
def filesLeadJa (table : String) : String := "ここで " ++ table ++ " と呼ぶ、ファイルの行について。"

/-- 意味: 入力 `t` についての前提の書き出し。テーブルの環境（`schemaLead`）か、ファイル（`filesLead`）を言う。 -/
def inputLead (t : Schema.Table) : String := if Core.fromFiles t.table then filesLead t.table else schemaLead t.table

/-- 意味: `schemaLead` の日本語。 -/
def schemaLeadJa (table : String) : String := "パイプラインが実行される環境の表 " ++ table ++ " について。"

/-- The premise stated for one external input table. A document lists the columns beside it.

意味: 外部入力テーブル 1 つについての、外部で確認する前提の文。列は、文書の別の項目に並ぶ。 -/
def inputSchemaStatement (t : Schema.Table) : String := inputLead t ++ Ask.full (schemaAsks t)

/-- What the model lets the rows of an existing table hold; the statements that write the table may be stricter.

意味: 内容を持ち越すテーブルに実行の前からある行について、モデルが何を許すかを述べる文。NOT NULL、長さ、桁数の制限は、列の中の欄と要素のものも、前からある行には置かれない。 -/
def existingRowsText : String :=
  "The model lets a row that is there before the run hold NULL in every column, and in every field inside a column, that is not an array, a text or BYTES value of any length, and every number of its type, also where the statements that write the table demand NOT NULL, a length or a precision. An array of such a row is taken to be not NULL, to have no NULL element, as BigQuery documents it of stored tables, and to have no more elements than INT64 can count. A proof that needs more of these rows needs it as a stated assumption about the table."

/-- 意味: `existingRowsText` の日本語。 -/
def existingRowsJa : String :=
  "モデルは、実行の前からある行について、配列でないどの列と、列の中のどの項目にも NULL を、文字列と BYTES の値にはどんな長さも、数にはその型のどの値も許す。表に書き込む文が NOT NULL、長さ、桁数を求めるところでも、そうである。そのような行の配列は、NULL でなく、NULL の要素も持たないものとする。保存された表について BigQuery の文書が述べるとおりである。要素の数は、INT64 に収まるものとする。これらの行についてそれより多くを必要とする証明には、その表についての前提を明示する必要がある。"

/-- 意味: 実行の前からあるテーブルの列について、外部で確認すること。 -/
def existingAsks : List Ask :=
  [
    { en := "If the table is there before the run, it is a table with exactly the columns listed here, in this order, with their names in the same upper and lower case."
      ja := "表が実行の前に在るなら、それは、ちょうどここに挙げた列を、この順序で、列名の大文字と小文字も同じに、持つ表である。"
      more := "This is what the SQL of the node makes; the real table was not looked at."
      moreJa := "これは、ノードの SQL が作る列である。実際の表は見ていない。" },
    { en := "Every column of it is NULLABLE, an array is REPEATED, and so are the fields inside a column. No column, and no field or element inside one, has a length, a precision or a scale of its own. Excepted are the limits that the statements creating the table write."
      ja := "その列はどれも NULL を許し（NULLABLE）、配列の列は REPEATED である。列の中の項目も同じである。長さ、精度、位取りの制限を持つ列は無く、列の中の項目と要素にも無い。ただし、表を作る文が書く制限は除く。"
      more := "Where there are such limits, a further premise of this report lists them. " ++ existingRowsText
      moreJa := "そのような制限があれば、この報告の別の前提が挙げる。" ++ existingRowsJa },
    { en := "No column of it, and no field inside a STRUCT, has a collation."
      ja := "その列にも、STRUCT の中の項目にも、照合順序（collation）を持つものは無い。"
      more := "A table keeps the one it was made with, also when its dataset has no default collation any more."
      moreJa := "表は、データセットの既定の照合順序が後で外されても、作られたときの照合順序を持ち続ける。" },
    { en := GoogleSql.unseenKeysFact
      ja := "表に、プロジェクトの SQL と設定から見えるもののほかに、主キーも外部キーも無い。"
      more := GoogleSql.unseenKeysMore
      moreJa := "そのようなキーは、コードの前の版か、プロジェクトの外の文か、実行のときに計算される文が残したものでありうる。Flowtract は、プロジェクトの SQL と設定に見つけたキーを、行を加えるか変える文の後に確かめる。見つからないキーは確かめない。BigQuery は、キーを確かめないが、それに頼って、違う行を返すことがある。そのようなキーが在るなら、消すか、プロジェクトの文に、定数の文字列で宣言する。" } ]

/-- 意味: 前からあるテーブルの前提の文の、書き出し。`columns` は、期待する列の一覧。 -/
def existingLead (table columns : String) : String := "The table " ++ table ++ ", with the columns " ++ columns ++ ": "

/-- 意味: `existingLead` の日本語。 -/
def existingLeadJa (table columns : String) : String := "表 " ++ table ++ "（列は " ++ columns ++ "）について。"

/-- 意味: `inputsUnchangedText` が、外部で確認するよう求めること。 -/
def inputsUnchangedAsks : List Ask :=
  [
    { en := "Each input listed here is a table BigQuery stores, or at least does not change while one statement runs (an external table over files can, and so can a view whose rows differ from one evaluation to the next)."
      ja := "ここに挙げた入力は、どれも、BigQuery が保存するテーブルであるか、少なくとも 1 つの文を実行する間は変わらない（ファイルの上の外部テーブルや、評価のたびに行が変わるビューは、変わることがある）。"
      more := "The documentation of BigQuery says that a statement reads the tables BigQuery stores as of one moment, so nothing has to be done for such a table. It does not say so of an external table over files, of a view over one, of the tables behind a wildcard or of a table function, and the compiled artifact does not say what an input is. One statement refers to each input listed here more than once, or may compute the part that reads it more than once (a subquery for every row, every step of a recursion, one side of a join), or Flowtract did not rule this out; a view of the pipeline counts with what it refers to. The model gives all these readings of one statement the same rows. Between two statements of a run the rows may change; the model covers that, and nothing is asked here."
      moreJa := "BigQuery の文書によれば、1 つの文は、BigQuery が保存するテーブルを、ある 1 つの時点の内容で読むので、そのようなテーブルについては、何もしなくてよい。ファイルの上の外部テーブル、その上のビュー、ワイルドカードの指すテーブル、表関数については、文書はそう述べていない。入力がどれに当たるかは、コンパイル済み成果物からは分からない。1 つの文が、ここに挙げた入力を 2 度以上参照しているか、入力を読む部分を何度も計算しうるか（行ごとの副問い合わせ、再帰の段、結合の片側）、そのどちらでもないことを Flowtract が確かめていない。パイプラインのビューは、それが参照するものを数える。モデルでは、1 つの文の中のどの読み取りにも、同じ行が見える。実行の文と文の間では、行が変わってよい。モデルはその場合を含むので、ここでは何も求めない。" } ]

/-- The premise about an input that one statement reads, or may read, several times. Between two statements the content may be another one; inside one statement the model has
one content. BigQuery reads a table it stores as of one moment; of an external table the documents do not say so. Whether an input is one, the artifact does not say.

意味: 1 つの文が何度も読みうる外部の入力の行が、その文の中では同じであるという、外部で確認する前提の文。文と文の間では、変わってよい。 -/
def inputsUnchangedText : String := Ask.full inputsUnchangedAsks

/-- 意味: `rowsVisibleText` が、外部で確認するよう求めること。 -/
def rowsVisibleAsks : List Ask :=
  [
    { en := "The account that runs the pipeline sees every row of each table listed here with its real values: no row access policy hides a row of it from this account, and no data masking changes a value."
      ja := "パイプラインを実行するアカウントに、ここに挙げたどのテーブルも、すべての行が、本当の値で見える。行アクセスポリシーがこのアカウントから行を隠すことも、データマスキングが値を変えることも無い。"
      more := "These tables keep their rows between runs, so such a rule can be on them, while a table that is replaced loses its row access policies. A later statement that reads the table would silently work on fewer rows or on other values than the pipeline wrote."
      moreJa := "これらのテーブルは、行を次の実行に持ち越すので、そのような規則が付いていることがある（作り直されるテーブルからは、行アクセスポリシーが外れる）。規則があると、テーブルを後から読む文は、エラーにならずに、パイプラインが書いたものより少ない行や、違う値の上で働く。" },
    { en := "The same holds of a table of the pipeline that is replaced, if a policy or masking of its columns set outside the project stays on it."
      ja := "作り直されるパイプラインのテーブルに、プロジェクトの外で列のポリシーかマスキングを設定していて、それが残るなら、そのテーブルについても同じである。"
      more := "Of an external input the model has what this account gets to see, which may be other rows for every statement. What a reader of the target table with fewer rights sees is no subject of this report."
      moreJa := "外部の入力テーブルの、モデルでの内容は、このアカウントに見えるものであり、文ごとに違う行であってよい。権限の少ない利用者が対象のテーブルを読んだときに何が見えるかは、この報告の対象ではない。" } ]

/-- **What the content of a table is, where access rules hide rows or values.** In the model it is what the account of the run gets to see. For
an external input this is a matter of meaning and needs no premise. For a table the pipeline itself wrote it is one: the model gives a later
statement the rows that were written. BigQuery drops the row access policies of a table that is replaced; so the premise is about the tables that keep their rows.

意味: 行を持ち越すテーブルの行と値が、実行するアカウントから隠されていないという、外部で確認する前提の文。モデルでは、テーブルの内容は、実行するアカウントに見えるものである。
後の文は、パイプラインが書いた行をそのまま読む。 -/
def rowsVisibleText : String := Ask.full rowsVisibleAsks

/-- What an assumption about a table that keeps its content is about.

意味: 内容を持ち越すテーブルについて作成者が述べた前提に、必ず添える文。前提は、実行の前からある行についてのものである。 -/
def stateBeforeRunText : String :=
  "This is an assumption about rows that are there before the run. It has to hold before every run the result is used for, not only before this one. A proof that uses it says nothing about runs that start from other rows. This report does not determine whether a run leaves rows that satisfy it again: that needs a proved proposition whose statement contains the property (the theorem Flowtract.Verify.Program.after_every_run states what then follows)."

/-- What an assumption about rows is about, where an entry of the project may have written the table before without its text showing it.

意味: 実行するもののすべては成果物から分からない要素が、同じ実行で先に書いたかもしれない読み取りについて、作成者が述べた前提に添える文。書くことが文に見えるなら、前提は断られる。 -/
def statePerhapsWrittenText : String :=
  "This is an assumption about rows that a statement finds in a table which another entry of the project may have written before in the same run without the artifact showing it, because not all that the entry runs can be seen there. The assumption has to hold in both cases, in every run the result is used for. An assumption that excludes the rows which that entry writes is false in a run where it comes first, and a proof that uses it says nothing about such a run. Flowtract does not compare the assumption with what the run wrote."

/-- What an assumption about the rows of an earlier version of a table is about, where an entry of the project may have written the table before without its text showing it.

意味: 実行するもののすべては成果物から分からない要素が、先に書いたかもしれないテーブルの過去の版（FOR SYSTEM_TIME AS OF）の読み取りについて、作成者が述べた前提に添える文。版の時点が動く、`t@past` の名前のものである。 -/
def statePastVersionText : String :=
  "This is an assumption about the rows of a version of a table (FOR SYSTEM_TIME AS OF) that is chosen by a time computed in the run, and another entry of the project may have written the table before in the same run without the artifact showing it. Whether the version then has the rows just written depends on that time: with CURRENT_TIMESTAMP() they are normally there, with a time before the run they are not. Flowtract does not determine it. An assumption that excludes rows the version has is false in practice, and a proof that uses it says nothing about real runs. It has to hold of that version in every run the result is used for."

/-- What an assumption that names the moment of the run may do.

意味: 実行の時点を名指しする前提に、必ず添える文。前提は入力と時点の両方についてのもので、時点の範囲を狭めることがある。 -/
def momentAssumptionText : String :=
  "This assumption names the moment of the run: that at which the statement that makes the final table begins (of a view: the statement that reads it), or that of another statement of the run, which is then listed. It has to hold of the input data together with that moment, in every run the result is used for. It may restrict the moment itself: a proof that uses it says nothing about a run that begins at a moment for which it does not hold. This report sees that the definition mentions the moment, not in which way it depends on it."

/-- What a statement that names the moment of the run is about.

意味: 実行の時点を名指しする要件の文に添える文。文が、どの時点を基準にするかを述べる。 -/
def momentStatementText : String :=
  "This statement names the moment of the run: that at which the statement that makes the final table begins (of a view: the statement that reads it), or that of another statement of the run, which is then listed. What it says is relative to that moment of each run; as time passes afterwards, nothing is said."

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
  "The target is a logical view over tables of the pipeline, a logical view with statements in its closure that write another table before or after a view is made, or a materialized view. What is verified is the view's own query, evaluated once after one run of the dependency closure built the tables of the pipeline it reads: the rows it yields then, for every input that satisfies the premises. That the view is read so is listed as an outside premise; the external inputs it reads itself may have changed since that run; for a materialized view that may answer with older rows, the premise is about the contents of the base tables one answer rests on, whatever their moments. Who reads it, and when, may differ from the run: a value such as SESSION_USER in the view is that of the reader. A query outside the dependency closure that reads the view is not part of the model: nothing is said about what such a reader returns, and a proposition of the kind success says that the run and the view's own query cannot fail, not that a reader of the view cannot fail (BigQuery may evaluate a reader's expressions also on rows that the filter of the view drops, and expressions of the view on rows that a filter or a join of the reader drops, for example on a row of a LEFT JOIN filled with NULL although it has a partner). Not verified either: what the view shows while the tables are being rebuilt, and that the rows of a materialized view are the latest." ++ viewRowsText

/-- 意味: `viewReadingPremise` が、外部で確認するよう求めること。 -/
def viewReadingAsks : List Ask :=
  [
    { en := "The view is read after the tables of the pipeline it depends on were built, while they hold what one run of the dependency closure left."
      ja := "ビューは、それが依存するパイプラインの表が作られた後、その表が、依存閉包の 1 回の実行が残した内容を持つ間に読まれる。"
      more := "An external input that the view itself reads may hold other rows than during that run: the reading by the reader of the view is one of the readings listed in this report, and has the plain name only where no other statement reads the input. The time of reading, the user who reads and all else that a result does not take from its arguments alone (SESSION_USER, the rules of a named time zone, keys in Cloud KMS) belong to the reading and may differ from the run - all but the default time zone, which a premise of its own fixes where the view uses it -, and so may the result of an external function."
      moreJa := "ビュー自身が読む外部の入力テーブルは、その実行の間と違う行を持っていてよい。ビューを読む側の読み取りも、この報告が並べる読み取りの 1 つであり、テーブル名だけの名前を持つのは、ほかにその入力を読む文が無いときに限る。読む時刻、読む利用者、そのほか、結果が引数だけで決まらないもの（SESSION_USER、名前で指定したタイムゾーンの規則、Cloud KMS の鍵など）は、読むときのものであり、実行のときと違ってよい。外部の関数の結果も同じである。ただし、既定のタイムゾーンは別で、ビューがそれを使うときは、別の前提が UTC と定める。" },
    { en := "The functions of the project that the view calls, directly or through another function, still have the definitions of that run."
      ja := "ビューが、直接に、またはほかの関数を通して呼ぶプロジェクトの関数は、その実行のときの定義のままである。" } ]

/-- 意味: 対象が、テーブルの上の論理ビューであるとき、外部で確認する前提の文。 -/
def viewReadingPremise : String := Ask.full viewReadingAsks

/-- 意味: `materializedReadingPremise` が、外部で確認するよう求めること。 -/
def materializedReadingAsks : List Ask :=
  [
    { en := "The view is read after the tables of the pipeline it depends on were built, while they hold what one run of the dependency closure left."
      ja := "ビューは、それが依存するパイプラインの表が作られた後、その表が、依存閉包の 1 回の実行が残した内容を持つ間に読まれる。"
      more := "The target is a materialized view; what is verified are the rows of its query at that reading. An external input it reads itself may hold other rows than during that run. The time of reading, the user who reads and the results of external functions may differ from the run."
      moreJa := "対象はマテリアライズドビューであり、検証するのは、そのように読んだときの、問い合わせの結果の行である。このビューが直接読む外部の入力の表は、その実行の間と違う行を持っていてよい。読む時刻、読む利用者、外部の関数の結果は、実行のときと違ってよい。" },
    { en := "The functions of the project that the view calls, directly or through another function, still have the definitions of that run."
      ja := "ビューが、直接に、またはほかの関数を通して呼ぶプロジェクトの関数は、その実行のときの定義のままである。" },
    { en := "No table the view reads was deleted or replaced since the view was created, by whoever writes it."
      ja := "このビューが読むどの表も、ビューを作った後に、書くのが誰であっても、消されても置き換えられてもいない。"
      more := "BigQuery then refuses every read until the view is created again."
      moreJa := "そうなると BigQuery は、ビューが作り直されるまで、どの読み取りも断る。" } ]

/-- 意味: 対象が、いつも最新の行を返すマテリアライズドビューであるとき、外部で確認する前提の文。 -/
def materializedReadingPremise : String := Ask.full materializedReadingAsks

/-- 意味: `staleReadingPremise` が、外部で確認するよう求めること。 -/
def staleReadingAsks : List Ask :=
  [
    { en := "The contents one answer of the view rests on have the declared schemas and satisfy the stated assumptions, also where they are older than the base tables, come from different moments or lack rows just streamed in."
      ja := "ビューの 1 回の答えのもとになった内容は、もとの表より古くても、違う時点のものを含んでいても、書き込まれたばかりの行が欠けていても、宣言したスキーマと明示した前提を満たす。"
      more := "By the documentation of BigQuery an answer is what a refresh stored, or that combined with later changes, and either may lag behind the base tables within the declared interval. It need not show the base tables as they were at one moment: several base tables, and the partitions of a partitioned view, can contribute contents of different moments, and rows streamed into a base table can be missing. What is verified are the rows of the query on the contents one answer rests on, whichever these are. The time of reading, the user who reads and the results of external functions may differ from the run."
      moreJa := "BigQuery の文書によれば、答えは、更新が保存した行か、それに後の変更を合わせたもので、どちらも、宣言した期間の範囲で、もとの表より遅れることがある。ある 1 つの時点のもとの表を示すとは限らない。もとの表が複数あれば表ごとに、ビューが分割されていればパーティションごとに、違う時点の内容から作られることがあり、ストリーミングで書き込まれた行が欠けることがある。検証するのは、1 回の答えのもとになった内容が何であれ、その内容での問い合わせの結果の行である。読む時刻、読む利用者、外部の関数の結果は、実行のときと違ってよい。" },
    { en := "Where an assumption about several rows or tables is stated (a key that exists in another table, a total), the view has no max_staleness, or nobody relies on this result: such an assumption can fail on contents of different moments."
      ja := "複数の行やテーブルにわたる前提（別のテーブルにキーがあること、合計など）が明示されているなら、max_staleness を設定しないか、この結果に頼らない。そのような前提は、違う時点の内容では成り立たないことがある。"
      more := "An assumption about single rows that is true at every moment holds of such contents."
      moreJa := "1 行ごとの前提で、どの時点でも成り立つものは、この内容についても成り立つ。" },
    { en := "Where the view reads a table of the pipeline, its content was left by a complete run of the present SQL on inputs that satisfy the stated premises (after a change of the SQL: once no answer can rest on an earlier content)."
      ja := "ビューがパイプラインの表を読むなら、その内容は、明示した前提を満たす入力での、いまの SQL の、最後まで終わった 1 回の実行が残したものである（SQL を変えた後は、それより前の内容にもとづく答えがもう無くなってからのこと）。" },
    { en := "An answer rests on the present definitions of the functions of the project that the view calls, directly or through another function (after a change of a function: once no answer can rest on an earlier definition)."
      ja := "ビューの答えは、ビューが、直接に、またはほかの関数を通して呼ぶプロジェクトの関数の、いまの定義にもとづく（関数を変えた後は、それより前の定義にもとづく答えがもう無くなってからのこと）。" },
    { en := "The view does not stay without a refresh for more than three days: a query on it can then fail."
      ja := "ビューが、3 日を超えて更新されないままにならない。そうなると、問い合わせが失敗することがある。" },
    { en := "No table the view reads was deleted or replaced since the view was created, by whoever writes it."
      ja := "このビューが読むどの表も、ビューを作った後に、書くのが誰であっても、消されても置き換えられてもいない。"
      more := "BigQuery then refuses every read until the view is created again."
      moreJa := "そうなると BigQuery は、ビューが作り直されるまで、どの読み取りも断る。" } ]

/-- What the documentation of BigQuery permits for `max_staleness` is wider than "the result of the last refresh", and the premise covers all of it.

意味: 対象が、もとのテーブルより古い行を返してよいマテリアライズドビューであるとき、外部で確認する前提の文。1 回の答えは、公式文書が許すどの内容にもとづいてもよい。 -/
def staleReadingPremise : String := Ask.full staleReadingAsks

/-- 意味: `zoneReadingPremise` が、外部で確認するよう求めること。 -/
def zoneReadingAsks : List Ask :=
  [
    { en := "Every query that reads the target view, and for a materialized view every refresh whose rows an answer can rest on, earlier ones included, runs or ran with the default time zone UTC as well: neither the project it runs in nor its organization has the option default_time_zone with another zone, and nobody sets another one for its job, session or script (SET @@time_zone)."
      ja := "対象のビューを読むどのクエリも、マテリアライズドビューでは、答えのもとになりうる行を保存したどの更新も（前に行われたものを含む）、既定のタイムゾーンが UTC の環境で実行する。つまり、それを実行するプロジェクトにも組織にも別の既定（オプション default_time_zone）が無く、そのジョブ、セッション、スクリプトでも、別の既定を設定しない（SET @@time_zone）。"
      more := "The value of the view depends, or may depend, on the default time zone, and that default is the one of the statement that reads the view, not of the statement that created it. For a reader with another default nothing is proved. This matters only if the SQL of the view, or of a view it reads, takes the time zone from the default somewhere: a TIMESTAMP or a current date or time without a time zone of its own, or a DATETIME written as text."
      moreJa := "ビューの値は、既定のタイムゾーンによるか、よりうる。その既定は、ビューを作った文のものではなく、ビューを読む文のものである。別の既定で読む人については、何も証明していない。これが結果に関わるのは、このビューか、このビューの読むビューの SQL に、タイムゾーンを既定から取るところ（タイムゾーンを書かない TIMESTAMP や現在の日付・時刻、文字列で書いた DATETIME）があるときだけである。" } ]

/-- The reader of a view runs a statement of their own, possibly in another project and with a session of their own. What default time zone it has cannot be
known from the artifacts, and the model evaluates the view in UTC.

意味: 対象のビューの値が既定のタイムゾーンによりうるとき、ビューを読む側について、外部で確認する前提の文。 -/
def zoneReadingPremise : String := Ask.full zoneReadingAsks

/-- 意味: 対象のビューを読む時点についての前提の文のすべて。`targetPremise` は、このどれかを答える。 -/
def readingTexts : List String := [viewReadingPremise, materializedReadingPremise, staleReadingPremise]

/-- 意味: `operationPremise` が、外部で確認するよう求めること。 -/
def operationAsks : List Ask :=
  [
    { en := "The framework sends the SQL of this operation as it stands in the artifact, as one job."
      ja := "フレームワークは、この操作の、成果物にある SQL を、そのまま 1 つのジョブとして送る。" },
    { en := "Under the name of a table that the operation creates or drops there is no logical view and nothing else that CREATE OR REPLACE TABLE cannot replace or DROP TABLE cannot drop."
      ja := "操作が作るか消す表の名前に、論理ビューや、CREATE OR REPLACE TABLE で置き換えられず、DROP TABLE で消せないほかのものが無い。" },
    { en := "Where the operation replaces a table with CREATE OR REPLACE TABLE (without CLONE), a table of that name that is there before the run has the partitioning and the clustering that the statement writes."
      ja := "操作が CREATE OR REPLACE TABLE（CLONE を除く）で表を置き換えるところでは、その名前の表が実行の前からあれば、その分割とクラスタ化が、文に書かれたものと同じである。"
      more := "BigQuery refuses to replace a table with one that is partitioned in another way. Inside the script of the operation, and between what the nodes leave and what the next run replaces, Flowtract compares them itself; a table that the script drops before is not concerned."
      moreJa := "BigQuery は、分割の違うテーブルへの置き換えを拒む。操作のスクリプトの中のことと、どれかのノードが残す表を次の実行が置き換えられることは、Flowtract が自分で比べる。スクリプトがその前に消す表は、当たらない。" },
    { en := "No view, external table or other declared input that the closure reads shows rows of a table that the operation writes, unless the reader waits for the operation."
      ja := "依存閉包が読むビュー、外部テーブル、宣言されたほかの入力が、操作の書く表の行を見せない（操作を待ってから読むものを除く）。"
      more := "Flowtract compares only names and wildcards."
      moreJa := "Flowtract が比べるのは、名前とワイルドカードだけである。" },
    { en := "A table or an external table that the operation leaves with an expiration time (expiration_timestamp) is still there when the last node of the closure that depends on it reads it."
      ja := "操作がテーブルの期限（expiration_timestamp）を付けて残す表か外部テーブルが、それに依存する閉包の最後のノードが読むときまで残っている。"
      more := "An expiration of partitions that the statements set is no such premise: in the model any row of that table can be gone, wherever it is read. Of a declared table that the operation leaves beside a table of its own name nothing is assumed for the time before the run: it is no input of the model, its declared columns were compared with the columns that the operation makes, by name, type and order, and no node of the closure reads what it held before."
      moreJa := "文が設定する分割の期限は、この前提に入らない。モデルでは、その表のどの行も、読むどの場所でも、消えていてよい。操作が自分の名前のほかに残す、宣言された表については、実行の前のことを何も仮定しない。モデルの入力ではなく、宣言した列は、操作が作る列と、名前・型・順序を比べてある。前にあった内容を読むノードは、閉包に無い。" } ]

/-- The premise stated for the SQL of an operation of the closure.

意味: 閉包の中の操作について、外部で確認する前提の文。 -/
def operationPremise : String := Ask.full operationAsks

/-- 意味: `versionPremise` が、外部で確認するよう求めること。 -/
def versionAsks : List Ask :=
  [
    { en := "The point in time of FOR SYSTEM_TIME AS OF can be computed, is not NULL, does not lie in the future and lies inside the time travel window of the table."
      ja := "FOR SYSTEM_TIME AS OF の時点は、計算でき、NULL でも未来でもなく、テーブルのタイムトラベルの期間の中にある。"
      more := "The SQL reads a table as it was at that time. In the model such a version is an input table of its own, named after the table with @past, and with the microseconds since 1970-01-01 00:00:00 UTC where the point in time is written as a constant that the model can compute. The rows of a version named with @past only are those of the moment at which the one statement of the run that reads it is run."
      moreJa := "SQL は、テーブルを、その時点の内容で読む。モデルでは、そのような版を、別の入力テーブルとする。名前は、テーブルの名前に @past を付けたもので、時点が、モデルが計算できる定数で書かれていれば、1970-01-01 00:00:00 UTC からのマイクロ秒も付く。@past だけが付いた版の行は、それを読むただ 1 つの文を実行する時点のものである。" },
    { en := "What is read was a table at that time, not a view, with the columns declared for the version."
      ja := "読まれるものは、その時点に、ビューではなくテーブルであり、版について宣言した列を持っていた。"
      more := "The model states no relation between the rows of a version and the rows the table holds during the run, and nothing that is assumed of the table is assumed of a version of it."
      moreJa := "版の行と、実行の間のテーブルの行との関係は、モデルは何も述べない。テーブルについての前提は、その版の前提にはならない。" },
    { en := "Where the point in time is a text without a time zone (a time of America/Los_Angeles, unless SET @@time_zone stands before it in the script), neither the project nor its organization has the option default_time_zone set."
      ja := "時点がタイムゾーンの無い文字列で書かれているなら（スクリプトのその前に SET @@time_zone が無ければ、America/Los_Angeles の時刻になる）、プロジェクトにも組織にも、オプション default_time_zone が設定されていない。"
      more := "The documentation does not say whether this option changes the default of this clause too."
      moreJa := "このオプションがこの句の既定も変えるかどうかを、文書は述べていない。" } ]

/-- 意味: SQL がテーブルを過去の時点の内容で読むときの、外部で確認する前提の文。 -/
def versionPremise : String := Ask.full versionAsks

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

/-- 意味: `defaultCollationPremise` が、外部で確認するよう求めること。 -/
def defaultCollationAsks : List Ask :=
  [
    { en := "No dataset in which the pipeline creates a table has a default collation (DEFAULT COLLATE)."
      ja := "パイプラインが表を作るデータセットのどれにも、既定の照合順序（default collation）が無い。"
      more := "A new table takes it over for every STRING column that is written without one: comparisons, joins, groups and orders of these columns then ignore letter case, which the formal model does not. A clustering column cannot have a collation at all."
      moreJa := "あると、新しい表は、照合順序の書かれていない STRING の列のすべてにそれを引き継ぎ、その列の比較、結合、グループ化、並べ替えは、大文字と小文字を区別しなくなる。形式モデルは、区別する。照合順序のある列は、クラスタ化にも使えない。" } ]

/-- **Only the warehouse knows the default collation of a dataset.** A new table takes it over for each of its STRING columns ("ALTER
SCHEMA SET DEFAULT COLLATE" in the reference of the definition language), and what reads these columns then compares without letter case.
Nothing in an artifact says that a dataset has one.

意味: パイプラインが、文字列の列を持つテーブルを作るときに、外部で確認する前提の文。後で消すテーブルについても述べる。テンポラリテーブルが作られるデータセットに
既定の照合順序がありうるかは、公式文書に書かれていないので、除かない。 -/
def defaultCollationPremise : String := Ask.full defaultCollationAsks

/-- The premise stated for the table of a node that keeps its content between the runs.

意味: 実行の前の状態を持つテーブル 1 つについての、外部で確認する前提の文。 -/
def stateSchemaStatement (t : Schema.Table) : String :=
  "If the table " ++ t.table ++
    " is there before the run, it has exactly the columns listed here, in this order, with these types: the columns that the statements creating it give it. A column listed as TIMESTAMP is a plain TIMESTAMP, not TIMESTAMP(12). It gives none of them, and no field or element inside one, a limit that the statements creating the table do not write: no NOT NULL (REQUIRED), and no shorter length or smaller precision or scale, because a write such a limit refuses fails. No column, and no field inside a STRUCT, has a collation: a table keeps the one it was made with, also when its dataset has no default collation any more." ++
    " " ++ existingRowsText ++ " " ++ GoogleSql.unseenKeysFact ++ " " ++ GoogleSql.unseenKeysMore ++ " Flowtract read no real table: the schema is derived from the SQL."

/-- Why a declared column is not part of the model table.

意味: 宣言された列が、値のモデルのテーブルに入らない理由。 -/
def droppedReason (c : Schema.Column) : String :=
  if c.collation.isSome then "a column with a collation has no value semantics"
  else if c.tooFine then "a TIMESTAMP with more than 6 digits after the point of a second has no value semantics"
  else "the type " ++ c.type.name ++ " has no value semantics"

/-! ## Contracts -/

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
  | ⟨ts, false, _⟩ => h.set n ts
  | ⟨_, true, _⟩ => ⟨congrArg (fun (T : String → Option (List SqlType)) m => @ite _ (m = n) (Core.nameEq m n) none (T m)) h.tables, h.contracts⟩

theorem SameData.delivery {D D' : Core.Decls} (h : SameData D D') (d : Core.Delivery) : d.typed D = d.typed D' := by
  simp only [Core.Delivery.typed, h.tables]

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
  | _, _, h, vs, (n, .result q d) :: rest => by simp only [Closure.typed, h.type, h.delivery, SameData.typed (h.left n d) vs rest]

theorem SameData.segment {D D' : Core.Decls} (h : SameData D D') (vs : Views) (outs : List (String × List SqlType)) (s : Segment) :
    s.ok D vs outs = s.ok D' vs outs := by simp only [Segment.ok, SameData.typed h]

theorem SameData.sets : ∀ (outs : List (String × List SqlType)) {D D' : Core.Decls}, SameData D D' → SameData (D.sets outs) (D'.sets outs)
  | [], _, _, h => h
  | o :: outs, _, _, h => SameData.sets outs (h.set o.1 o.2)

theorem SameData.stages : ∀ {D D' : Core.Decls} (_ : SameData D D') (vs : Views) (es : Stages), Stages.typed D vs es = Stages.typed D' vs es
  | _, _, _, _, [] => rfl
  | _, _, h, vs, (n, .view q cols) :: rest => by simp only [Stages.typed, h.type, SameData.stages h _ rest]
  | _, _, h, vs, (n, .result q d) :: rest => by simp only [Stages.typed, h.type, h.delivery, SameData.stages (h.left n d) vs rest]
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

/-- 意味: ノードの出力を、それを読む文の解析のために宣言した表。増分更新のテーブルでは、実行の前の状態の、期待するスキーマでもある。
疑似列は、外部テーブルの `_FILE_NAME` だけである。 -/
def outputTable (name : String) (cols : List (String × SqlType)) : Schema.Table :=
  { table := name, columns := cols.map fun c => { name := c.1, type := colType c.2, mode := modeOf c.2, pseudo := c.1 == fileNameColumn } }

/-- 意味: 外部テーブル `n` を読むことの意味。列 `cols` を持つ入力テーブル（`filesName`）の、すべての行とすべての列を渡す問い合わせ。 -/
def filesQuery (n : String) (cols : List GoogleSql.Tree.Col) : GoogleSql.Tree.Stmt :=
  ⟨cols.map fun c => (c.name, c), .table ⟨cols, false, []⟩ (filesName n) "the files of an external table" (List.range cols.length), false⟩

/-- 意味: 外部テーブル `n` のファイルから読める行を表す、入力テーブルの宣言。列は、文が書いたものか、プロジェクトが宣言したもの（`filesColumns`）。どの列も、NULL であってよい。 -/
def filesTable (n : String) (cols : List GoogleSql.Tree.Col) : Schema.Table :=
  outputTable (filesName n) (cols.filterMap fun c => c.type.sql?.map (c.name, ·))

/-- 意味: ノード `n` の処理が、外部テーブルを読むこと（`filesQuery`）なら、その列。 -/
def filesOf? (n : String) : GoogleSql.Tree.Stage → Option (List GoogleSql.Tree.Col)
  | .single true ⟨_, .table h m _ _, _⟩ => if m = filesName n then some h.all else none
  | _ => none

/-- 意味: ノード `n` の処理 `s` が、問い合わせ 1 つであり、外部テーブルを読むことでないこと。操作なら、ビューを作る操作である。 -/
def oneQuery (n : String) (s : GoogleSql.Tree.Stage) : Bool := (filesOf? n s).isNone && match s with | .single .. => true | _ => false

theorem filesOf_query (n : String) (cols : List GoogleSql.Tree.Col) : filesOf? n (.single true (filesQuery n cols)) = some cols := by
  simp [filesOf?, filesQuery]

/-- 意味: `keptNote` の、テーブルの名前の後の文。 -/
def keptEnding : String :=
  " is there before the run, it has the partitioning and the clustering that the CREATE TABLE IF NOT EXISTS of the operation writes. The statement leaves such a table as it is, for example one that an older version of the operation made. The later statements are read with what the statement writes: BigQuery refuses to set partition_expiration_days of a table that is not partitioned by a date or a time, and to drop, rename or convert a column by which the table is partitioned or clustered."

/-- The operation is read as one that keeps the content of its table `t` (`Translate.keptStep`). Everywhere else CREATE TABLE IF NOT EXISTS is accepted only where the statements before it say whether the table is there.

意味: 自分のテーブル `t` を CREATE TABLE IF NOT EXISTS で作り、前の内容を持ち越す操作についての、外部で確認する前提の文。 -/
def keptNote (t : String) : String := "If the table " ++ t ++ keptEnding

/-- 意味: `takenNote` の、元の名前が最初に出た後から、もう一度出るまでの文。 -/
def takenMiddle : String := " with LIKE, COPY or CLONE, and the new table takes over the settings of "

/-- 意味: `takenNote` の、元の名前が 2 度目に出た後の文。`own` は、新しいテーブルを作る文が既定の丸め方を自分で書くこと、`filter` は、パーティションの条件の要求を引き継ぐこと。 -/
def takenEnding (own filter : Bool) : String :=
  ". Confirm outside that this is a table, that its columns have no NOT NULL, no length, precision or scale and no default value, that no field or element inside a column has a NOT NULL, a length, a precision or a scale, and that it has " ++
    (if own then "" else "no default rounding mode and ") ++ "no expiration" ++ if filter then " and demands no partition filter." else "."

/-- 意味: 前までの実行が残した内容について、外で確認する前提の文。`t` はテーブル、`begun` は、読む文より先に、無ければ作ること、`may` は、書くかもしれないほかの要素、`mid` は、順序の間に入る、閉包の外の要素。 -/
def earlierNote (t : String) (begun : Bool := false) (may mid : List String := []) : String :=
  "On " ++ Adapter.pastName t ++ ": it stands for what " ++ t ++ " holds when the run begins, written by earlier runs. In the project, what is seen to write " ++ t ++
    " is declared to wait, directly or through other elements, for the nodes that read it here. Confirm that the table has the declared columns before each run and that nothing else writes it between the beginning of the run and those nodes. " ++
    (if mid.isEmpty then "" else "This order goes through elements outside the closure. A run of selected elements may leave them out, and the order is lost with them: confirm that every run which executes the closure and one that writes " ++ t ++ " executes these as well: " ++ ", ".intercalate mid ++ ". ") ++
    (if may.isEmpty then "" else "Not all that these elements run can be seen in the artifact, and no declared order makes them wait for the reads, so that one of them may write the table first: " ++ ", ".intercalate may ++ ". ") ++
    if begun then "Before the first run there is no such table: the CREATE TABLE IF NOT EXISTS that is sure to run before every read here then makes it without rows" else "Before the first run there is no such table"

/-- 意味: 順序の決まっていない読み取りの見る内容 `n` が、たどってつながる、先の読み取りの見る内容（`Adapter.foundBefore`）。`deps` は、ノードの名前と、その読むもの。`fuel` は、くり返しの上限。 -/
def seenChain (deps : List (String × List String)) : (fuel : Nat) → String → List String
  | 0, _ => []
  | fuel + 1, n => match (deps.find? (·.1 == n)).bind (·.2.find? Adapter.isSeenName) with
    | some b => b :: seenChain deps fuel b
    | none => []

/-- 意味: 順序の決まっていないほかの読み取りの見る内容のうち、`n` の選ぶ内容と結び付けていないもの。同じテーブルを読む、互いに順序の決まっていないノードのものと、別のテーブルのもの。`deps` は、ノードの名前と、その読むもの。 -/
def untied (deps : List (String × List String)) (n : String) : List String :=
  let names := (deps.map (·.1)).filter Adapter.isSeenName
  let mine := seenChain deps names.length n
  names.filter fun m => m != n && !mine.contains m && !(seenChain deps names.length m).contains n

/-- 意味: 順序の決まっていない読み取りが見る内容 `n`（`Adapter.seenName`）について、外で確認する前提の文。`t` はテーブル、`may` は、`t` に書くかもしれないほかの要素。`begun` は、最初の実行では、読む文と作るノードのどちらよりも先に、プロジェクトの文がテーブルを行の無いものとして作ること。`split` は、ツールが、
分割かクラスタ化の違うテーブルを作る前に消すなら、`t` のノードの設定が宣言する、分割とクラスタ化の句。`untied` は、順序の決まっていないほかの読み取りの見る内容のうち、この選択と結び付けていないもの。 -/
def seenNote (n t : String) (begun : Bool := false) (may : List String := []) (split : Option String := none) (untied : List String := []) : String :=
  "On " ++ n ++ ": no declared order says whether this node reads " ++ t ++ " before or after this run makes it. So this stands for one whole contents of the table, either what earlier runs left there or what this run makes. Both are covered, and nothing says which of the two a run finds. " ++
    "Confirm that the table has the declared columns before each run and that during the run nothing writes it but the node that makes it. " ++
    (if may.isEmpty then "" else "Not all that these elements run can be seen in the artifact, so that one of them may write the table during the run: " ++ ", ".intercalate may ++ ". ") ++
    (match split with
      | none => ""
      | some c => "The tool drops the table before it makes it again if the one that is there is no table or has another partitioning or clustering than the settings of its node declare, and a reading in that gap fails. " ++
          "Confirm that what is there under this name before the run, if anything, is a table with exactly this partitioning and clustering: " ++ c ++ ". ") ++
    (if untied.isEmpty then "" else "What it finds is not tied to what these readings find, although one run ties them: " ++ ", ".intercalate untied ++
      ". So the model also permits combinations that no run has. A proof covers them as well, and a counterexample that needs such a combination does not show that a run violates the requirement. ") ++
    if begun then "Before the first run there is no such table: the CREATE TABLE IF NOT EXISTS that is sure to run before the reading and before the node that makes the table then makes it without rows, and the reading may find it so"
    else "Before the first run there is no such table, and the reading fails if it comes first"

/-- 意味: LIKE、COPY、CLONE の元 `s` が、パイプラインの外のテーブルであるときの、外部で確認する前提の文。`own` は、文が既定の丸め方を自分で書くこと。`filter` は、文がパーティションの条件の要求を外していないこと。 -/
def takenNote (s : String) (own filter : Bool) : String :=
  "A script makes a table from " ++ s ++ takenMiddle ++ s ++ takenEnding own filter

/-- 意味: `takenColumnsNote` の、元の名前の後の文。 -/
def takenColumnsMiddle : String := " with LIKE, COPY or CLONE, and the new table takes over its columns, which were taken from the declaration. The declared columns, in this order: "

/-- 意味: `takenColumnsNote` の、列の一覧の後の文。 -/
def takenColumnsEnding : String := ". Confirm outside that the real table has exactly these columns, with these names, types and modes, in this order."

/-- 意味: パイプラインの外のテーブル `t` を LIKE、COPY、CLONE の元にし、どの文もその行を読まないときの、宣言された列についての前提の文。行を読むテーブルの列は、入力の一覧（`Delivered.inputs`）が挙げる。疑似列は、引き継がれないので挙げない。 -/
def takenColumnsNote (t : Schema.Table) : String :=
  "A script makes a table from " ++ t.table ++ takenColumnsMiddle ++ ", ".intercalate ((t.columns.filter (!·.pseudo)).map (·.text)) ++ takenColumnsEnding

/-- 意味: `splitNote` の、元の名前が最初に出た後の文。`timed` は、設定が、日付か時刻での分割を求めること。 -/
def splitMiddle (timed : Bool) : String :=
  if timed then " and sets partition_expiration_days, which BigQuery accepts only for a table that is partitioned by a date or a time. Confirm outside that "
  else " and sets require_partition_filter, which BigQuery accepts only for a partitioned table. Confirm outside that "

/-- 意味: スクリプトが、パイプラインの外のテーブル `s` の分割を引き継ぐテーブルに、分割を求める設定を付けるときの、外部で確認する前提の文。 -/
def splitNote (s : String) (timed : Bool) : String :=
  "A script makes a table that takes over the partitioning of " ++ s ++ splitMiddle timed ++ s ++ if timed then " is partitioned by a date or a time." else " is partitioned."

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

/-- 意味: スクリプトが作る版 `v` の、列の名前と型。その版が無ければ空。 -/
def _root_.Flowtract.GoogleSql.Tree.Stage.columnsOf (v : String) : GoogleSql.Tree.Stage → List (String × SqlType)
  | .script ns _ => match ns.find? (·.name == v) with
    | some n => n.stmt.output.filterMap fun c => c.2.type.sql?.map (c.1, ·)
    | none => []
  | _ => []

/-- 意味: `waiters` の 1 段。`x` は、ノードの名前と、宣言された依存先。 -/
def waiterStep (acc : List String) (x : String × List String) : List String := if (Adapter.awaited x.1 x.2).any acc.contains then acc ++ [x.1] else acc

/-- 意味: 依存の順に並べたノードの一覧 `l` のうち、ノード `n` が終わるのを待つものの名前。`n` 自身を含む。 -/
def waiters (n : String) (l : List (String × List String)) : List String := l.foldl waiterStep [n]

/-- 意味: ノード `m` が、宣言された依存をたどって、ノード `n` が終わるのを待つこと。`l` は、ノードの名前と、宣言された依存先の組。 -/
inductive Waits (l : List (String × List String)) (n : String) : String → Prop
  | self : Waits l n n
  | step {m ds a} : (m, ds) ∈ l → a ∈ Adapter.awaited m ds → Waits l n a → Waits l n m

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
  starts : List String := []

/-- 意味: 論理ビューのノードか。 -/
def CoreNode.view (n : CoreNode) : Bool := n.stage.isView

/-- 意味: `reads` を読み、過去の版 `versions` を名前で挙げ、`left` を書くノードの文が、テーブル `t` を名前で挙げること。`t` が過去の版なら、文がその版を挙げ、
もとのテーブルを、ノードの読むものとして記録しているか、ノード自身が書いていること。 -/
def usesTable (reads versions left : List String) (t : String) : Bool :=
  reads.contains t || versions.contains t && (reads.contains (GoogleSql.Tree.current t) || left.contains (GoogleSql.Tree.current t))

theorem usesTable_reads {reads versions left : List String} {t : String} (h : t ∈ reads) : usesTable reads versions left t = true := by
  simp [usesTable, h]

/-- 意味: 変換したノードが、論理ビューかマテリアライズドビューであること。ビューを作る操作も入る。外部テーブルを作る操作は入らない。 -/
def CoreNode.shown (n : CoreNode) : Bool :=
  n.kind = Adapter.kindName .view || n.kind = Adapter.kindName .materializedView || n.kind = Adapter.kindName .operation && oneQuery n.name n.source

/-- 意味: ノードが外部テーブルなら、そのファイルの行を表す入力テーブルの名前。 -/
def CoreNode.files (n : CoreNode) : List String := if (filesOf? n.name n.source).isSome then [filesName n.name] else []

/-- 意味: ノードの文が、テーブル `t` を名前で挙げること（`usesTable`）。 -/
def CoreNode.uses (n : CoreNode) (t : String) : Bool := usesTable n.reads n.versions (n.name :: (n.source.others n.name).map (·.1)) t

/-- 意味: 実行の前の状態に応じて処理が変わるノードか。 -/
def CoreNode.hasState (n : CoreNode) : Bool := n.stage.state?.isSome

/-- 意味: 1 つのクエリの結果で作り直すだけのテーブルのノードか。 -/
def CoreNode.single (n : CoreNode) : Bool := match n.source with
  | .single false _ => true
  | _ => false

/-- 意味: モデルの中だけのノードか。前までの実行が残した内容を表すもの（`Adapter.pastNode`）と、順序の決まっていない読み取りが見る内容を表すもの（`Adapter.seenNode`）。 -/
def CoreNode.standIn (n : CoreNode) : Bool := Adapter.isPastName n.name || Adapter.isSeenName n.name

/-- 意味: 順序の決まっていない読み取りが見る内容を表すノードが、テーブルのいまの内容でなければ見る内容の名前（`Adapter.foundBefore`）。先の読み取りの見る内容か、前までの実行が残した内容。 -/
def CoreNode.found (n : CoreNode) : String := (n.dependencies.find? Adapter.isSeenName).getD (Adapter.pastName (Adapter.pastTable n.name))

/-- 意味: ノードの問い合わせが、`Core.Rel.drawn` の形で、1 つのテーブルの行の全体か、もう 1 つのテーブルの行の全体を、結果とすること。その 2 つのテーブル。 -/
def CoreNode.drawing? (n : CoreNode) : Option (String × String) := match n.stage with
  | .table q cols => q.drawn? cols.length
  | _ => none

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
  /-- Of the premises that speak about some nodes only: the text and the nodes. -/
  premiseNodes : List (String × List String) := []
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
  /-- The other entries of the project that write a table which a node of the closure reads, keeps or writes beside its own (`Adapter.writersBeside`): the node, and the entries by their turn. -/
  sharedBy : List (String × Adapter.BesideWriters) := []
  /-- The inputs that a node of the closure writes and that nobody else may write meanwhile (`relies`): that is an outside premise (`aloneText`). -/
  steady : List String := []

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

/-- 意味: 実行をまたいで内容を持つノード自身のテーブルに、そのノードより先に、閉包の外の要素が書くか、書いたかもしれないこと。テーブルの名前ごと。 -/
def keptWritten (d : Delivered) : List (String × WrittenInRun) :=
  (d.sharedBy.filter fun x => x.1 == x.2.table).map fun x => (x.1, { earlier := x.2.before, perhaps := x.2.perhaps, unseen := x.2.unseen })

/-- 意味: 読み取りの前提の文 `p` が、一部のノードだけについてのものなら、そのノードの名前。閉包の全体についてのものでは、空。 -/
def concerning (d : Delivered) (p : String) : List String := (d.premiseNodes.filter (·.1 == p)).flatMap (·.2)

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
  | .update u => u.every.map (·.2.rel)

/-- 意味: ノードが、1 つのテーブルを 1 度だけ読む、1 つの SELECT で作り直すテーブルであること。計画に、何度も計算されうる部分が無く（`Rel.oneLine`）、書かれた文も、
テーブルの名前を多くても 1 つしか挙げない（参照されない WITH の中も数える）。文を並べて送るノード、増分更新のノード、ビューは、含めない。 -/
def _root_.Flowtract.Translate.CoreNode.readsOnce (n : CoreNode) : Bool :=
  match n.stage, n.source with
  | .result q ⟨_, _, none⟩, .single _ s => q.oneLine && decide (s.scan.mentions.length ≤ 1)
  | _, _ => false

/-- 意味: ノードが、テーブル `t` に依存すると宣言しているか、その計画のどれかが `t` を名前で参照すること。解析器には、宣言された依存先しか渡さないので、文が名前で挙げる入力は、
どれも、宣言された依存先にある。 -/
def _root_.Flowtract.Translate.CoreNode.touches (n : CoreNode) (t : String) : Bool :=
  n.dependencies.contains t || (plansOf n.stage).any (·.tables.contains t)

/-- **The inputs that one statement may read more than once.** Every input is here unless each node that touches it reads one table once (`CoreNode.readsOnce`): what is not known to be read
once is listed. A view is listed with what it reads, because its readers open it. The version of a table at a fixed moment has one content anyway.

意味: 1 つの文が何度も読みうる入力の名前。入力に依存するどのノードも、1 つのテーブルを 1 度だけ読むと分かる場合だけを除く。過去の決まった時点の版も除く。 -/
def repeated (d : Delivered) : List String :=
  (d.inputs.map (·.table)).filter fun t => !((t.splitOn "@past:").length > 1) && d.nodes.any fun n => n.touches t && !n.readsOnce

/-- **The schema every table with a state is expected to have before a run**: the columns of its node.

意味: 実行の前の状態を持つテーブルの、期待するスキーマ。列は、そのノードの出力の列。実際のテーブルがこのとおりであることは、外部で確認する。 -/
def states (d : Delivered) : List Schema.Table := (d.nodes.filter (·.hasState)).map fun n => outputTable n.name n.columns

/-- Where the table keeps its rows from run to run, what a node reads of it before it is written and what its own statements find are the same rows.

意味: 前までの実行が残した内容の名前と、それを残したテーブルの名前。そのテーブルが閉包にあって、行を持ち越すものだけ。 -/
def tied (d : Delivered) : List (String × List String) :=
  d.states.filterMap fun t => if Adapter.isPastName t.table && d.states.any (·.table == Adapter.pastTable t.table) then some (t.table, [Adapter.pastTable t.table]) else none

theorem tied_states (d : Delivered) : ∀ x ∈ d.tied, x.1 ∈ d.states.map (·.table) ∧ x.2 ≠ [] ∧ ∀ r ∈ x.2, r ∈ d.states.map (·.table) := by
  intro x hx
  obtain ⟨t, ht, hx⟩ := List.mem_filterMap.1 hx
  split at hx
  · rename_i hc
    cases hx
    obtain ⟨u, hu, e⟩ := List.any_eq_true.1 (Bool.and_eq_true_iff.1 hc).2
    exact ⟨List.mem_map_of_mem ht, List.cons_ne_nil _ _, fun r hr => List.mem_map.2 ⟨u, hu, (beq_iff_eq.1 e).trans (List.mem_singleton.1 hr).symm⟩⟩
  · cases hx

/-- 意味: 場合 `p` に、実行の前に在るテーブル。 -/
def present (d : Delivered) (p : String → Branch) : List Schema.Table := d.states.filter fun t => (p t.table).present

/-- 意味: 対象が、パイプラインのテーブルを読む論理ビューか、マテリアライズドビューであるときの、その名前。実行の後に読むノードである（`Translate.settled`）。 -/
def reader (d : Delivered) : Option String :=
  if d.nodes.any fun n => n.name = d.target && n.shown && !n.view then some d.target else none

/-- 意味: 閉包が呼ぶ相手の契約のデータを、証明目標に置く形にしたもの。 -/
def goalContracts (d : Delivered) : List ContractDecl := d.contracts.map (·.apart d.reader)

/-- 意味: 契約の定数 `all` のうち、閉包が呼ぶ相手の契約を、証明目標に置く形にしたもの。 -/
def contractsOf (d : Delivered) (all : List Core.Contract) : List Core.Contract := d.goalContracts.filterMap fun c => (c.of? all).map c.seen

/-- 意味: 名前 `t` のテーブルを作るノード。閉包の操作が、自分の名前のほかに `t` を残すなら、その操作。ほかの名前は、そのまま。 -/
def maker (d : Delivered) (t : String) : String :=
  ((d.nodes.find? fun n => ((n.source.others n.name).map (·.1)).contains t).map (·.name)).getD t

/-- 意味: 変換したノードの、依存グラフでの種別。実行の前の内容を持ち越すノードは、成果物での種別が操作でも、増分更新とする。検証が問うのは、実行の前の自分の
テーブルを読んでよいかどうかと、後のノードがどちらの内容を読むかで、どちらも処理から決まるからである。 -/
def _root_.Flowtract.Translate.CoreNode.graphKind (n : CoreNode) : Dependency.NodeKind := if n.source.isUpdate then .incremental else kindOfName n.kind

/-- 意味: 入力テーブル `t` が、閉包の操作が作る外部テーブルの、ファイルの行を表すもの（`filesTable`）であること。その列は、CREATE EXTERNAL TABLE の文が書く列である。 -/
def isFiles (d : Delivered) (t : Schema.Table) : Bool := d.nodes.any fun n => (filesOf? n.name n.source).any fun cols => decide (t = filesTable n.name cols)

theorem isFiles_iff {d : Delivered} {t : Schema.Table} : d.isFiles t = true ↔ ∃ n ∈ d.nodes, ∃ cols, filesOf? n.name n.source = some cols ∧ t = filesTable n.name cols := by
  simp [isFiles, List.any_eq_true, Option.any_eq_true]

/-- 意味: ノード `n` の文が名前で挙げる過去の版（`p.raw.orders@past`）と、外部テーブルのノードのファイル（`CoreNode.files`）のうち、入力テーブルであるもの。もとのテーブルを
操作が書き換えても、版は入力テーブルのままである。 -/
def versionsOf (d : Delivered) (n : CoreNode) : List String := (n.versions ++ n.files).filter (d.inputs.map (·.table)).contains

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

def required (d : Delivered) (n : String) : List Nat := if Core.fromFiles n then [] else ((d.inputs.find? (·.table = n)).map requiredColumns).getD []

/-- 意味: 読み取った契約が、プロジェクトの定数にある契約と同じであること。 -/
def ContractsOk (d : Delivered) (all : List Core.Contract) : Prop :=
  ∀ c ∈ d.goalContracts, ∃ x, c.of? all = some x ∧ c.Describes x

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

/-- 意味: `n` の見る内容が、先の読み取りの見る内容（`CoreNode.found`）につながるなら、それを読むノードは、宣言された依存をたどって、`n` を読むノードより必ず先に終わること。 -/
def Follows (d : Delivered) (n : CoreNode) : Prop :=
  let t := Adapter.pastTable n.name
  Adapter.isSeenName n.found = true → Adapter.pastTable n.found = t ∧ ∃ q ∈ d.nodes, ∃ r ∈ d.nodes, n.found = Adapter.seenName t q.name ∧ n.name = Adapter.seenName t r.name ∧ q.standIn = false ∧ r.standIn = false ∧
    q.name ≠ r.name ∧ r.name ∈ waiters q.name (d.nodes.map fun m => (m.name, m.dependencies))

instance (d : Delivered) (n : CoreNode) : Decidable (d.Follows n) := by unfold Follows; infer_instance

/-- 意味: 順序の決まっていない読み取りが見る内容を表すノード `n` のテーブルを、無ければ作るノード `m` の後に、テーブルを作るノードも、`n` を読むどのノードも、宣言された順序で必ず来ること。 -/
def First (d : Delivered) (n m : CoreNode) : Prop :=
  let after := waiters m.name (d.nodes.map fun k => (k.name, k.dependencies))
  m.standIn = false ∧ (Adapter.pastTable n.name ≠ m.name ∧ Adapter.pastTable n.name ∈ after) ∧ ∀ k ∈ d.nodes, Adapter.isSeenName k.name = false → n.name ∈ k.dependencies → k.name ≠ m.name ∧ k.name ∈ after

instance (d : Delivered) (n m : CoreNode) : Decidable (d.First n m) := by unfold First; infer_instance

/-- 意味: 順序の決まっていない読み取りが見る内容を表すノード `n` が、閉包の中で、そのとおりのものであること。前の内容（`CoreNode.found`）か、いまの内容の、どちらかの行の全体を結果とし、テーブルは 1 つのクエリで作るノードのもので、
`n` を読むか依存先に挙げるのは、名前にあるノードと、後の読み取りの見る内容を表すノードだけで、前者も 1 つのクエリでテーブルを作る。テーブルを無ければ作るノード（`CoreNode.starts`）があれば、テーブルを作るノードも、`n` を読むノードも、宣言された順序で、必ずその後に来る。 -/
def Stands (d : Delivered) (n : CoreNode) : Prop :=
  let t := Adapter.pastTable n.name
  (n.drawing? = some (if Adapter.isSeenName n.found then n.found else GoogleSql.Core.after n.found, t) ∧ d.Follows n) ∧ (Adapter.isSeenName t = false ∧ Adapter.isPastName t = false ∧ Adapter.isSeenName (Adapter.pastName t) = false) ∧
    (∃ m ∈ d.nodes, m.name = n.found) ∧ (∃ m ∈ d.nodes, m.name = t ∧ m.single = true) ∧ ((t ∈ n.dependencies ∧ n.found ∈ n.dependencies) ∧ ∀ x ∈ n.dependencies, x = t ∨ x = n.found) ∧
    (∀ m ∈ d.nodes, Adapter.isSeenName m.name = false → n.name ∈ m.dependencies → n.name = Adapter.seenName t m.name ∧ m.single = true ∧ m.standIn = false) ∧
    ∀ m ∈ d.nodes, t ∈ m.starts → d.First n m

instance (d : Delivered) (n : CoreNode) : Decidable (d.Stands n) := by unfold Stands; infer_instance

/-- **What the closure needs where a table is read without a declared order.**

意味: 順序の決まっていない読み取りが見る内容を表すどのノードも、`Delivered.Stands` を満たすこと。前までの内容を表すノードは、もとのテーブルのほかに何も依存先に挙げず、`Adapter.seenName` の形の名前は、そのようなノードの名前だけであること。 -/
def Drawn (d : Delivered) : Prop :=
  (∀ n ∈ d.nodes, Adapter.isSeenName n.name = true → d.Stands n) ∧
    (∀ n ∈ d.nodes, Adapter.isPastName n.name = true → ∀ x ∈ n.dependencies, x = Adapter.pastTable n.name) ∧
    ∀ n ∈ d.nodes, (∀ w ∈ (n.source.others n.name).map (·.1), Adapter.isSeenName w = false) ∧ ∀ t ∈ n.reads, Adapter.isSeenName t = true → t ∈ d.nodes.map (·.name)

instance (d : Delivered) : Decidable d.Drawn := by unfold Drawn; infer_instance

/-- **No table of the closure has the name of a variable**, so that a statement that reads one can not be taken for one that reads the other.

意味: 閉包のノードのどの名前も、入力テーブルのどの名前も、スクリプトの変数の名前（`GoogleSql.Tree.ofVariable`）ではないこと。 -/
def namesApart (d : Delivered) : Bool := (d.trees.names ++ d.inputs.map (·.table)).all fun n => !GoogleSql.Tree.ofVariable n

/-- **What a node calls is listed.** `Done.calls` is made when a node is read; the models a node uses (`Translate.Done.usesNow`) and the contracts a result rests on are found in that list, so the
finished conversion is compared with it once more.

意味: どのノードの、どの場合のどの問い合わせが呼ぶ外部の処理も、そのノードの一覧 `calls` にあること。 -/
def callsListed (d : Delivered) : Bool := d.nodes.all fun n => ((plansOf n.stage).flatMap Rel.callees).all n.calls.contains

/-- **What the conversion guarantees of its result.** Every part is computed.

意味: 変換が、自分の結果について確かめること。どの場合の、どの問い合わせにも、書かれた列の型が付く。対象は閉包のノードである。ビューが
対象なら、閉包にテーブルは無い。契約の相手は、互いに異なる。実行の前の状態に期待するスキーマは、そのノードが作るテーブルの列と同じである。
操作が残すテーブルを、それを依存先に宣言するノードが早すぎる時点で読むことは無く、残す操作はほかに無い（`Ordered`）。
どの文も、ほかのノードのスクリプトの途中のテーブルを読まず、途中のテーブルは再帰の作業テーブルの名前を持たない。どのノードも、宣言された依存先だけを読む（`readsAgree`）。どのノードも、ほかのノードのスクリプトの文に付ける名前を使わない（`signed`）。どのノードの呼ぶ外部の処理も、そのノードの一覧にある（`callsListed`）。どのテーブルも、変数の名前を持たない（`namesApart`）。順序の決まっていない読み取りが見る
内容を表すノードは、そのとおりのものである（`Drawn`）。検証は、解決し直した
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
  signed : d.trees.signed = true
  named : d.namesApart = true
  called : d.callsListed = true
  drawn : d.Drawn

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
    d.states.map (fun t => (t.table, (modelColumns t).map (·.2))) = (d.stages.states.map fun x => (x.1, x.2.cols)) ∧ d.Ordered ∧ d.trees.apart = true ∧ d.readsAgree = true ∧ d.trees.signed = true ∧ d.namesApart = true ∧ d.Drawn ∧ d.callsListed = true :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.drawn, h.called⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ => { typed := h1, target := h2, view := h3, distinct := h4, states := h5, ordered := h6, apart := h7, reads := h8, signed := h9, named := h10, drawn := h11, called := h12 }⟩

instance (d : Delivered) : Decidable d.Checked := decidable_of_iff _ checked_iff.symm

section
variable {d : Delivered} {all : List Core.Contract}

private theorem describes : ∀ {l : List ContractDecl}, (∀ c ∈ l, ∃ x, c.of? all = some x ∧ c.Describes x) →
    (l.filterMap fun c => (c.of? all).map c.seen).map (·.callee) = l.map (·.callee) ∧
    ∀ f, ((l.filterMap fun c => (c.of? all).map c.seen).find? fun c => c.callee = f).map (fun c => (c.form, c.consts)) =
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

**The contracts of the goals of a view over tables**: each is one of the project or made by Flowtract from the documentation, with the reading apart (`Core.RunWorld.reading_free`).

変数:
* `all` — プロジェクトの契約の定数
* `n` — 対象のビュー -/
theorem reader_contracts (ha : d.ContractsOk all) {n : String} (hr : d.reader = some n) : ∀ c ∈ d.contractsOf all, ∃ x, (x ∈ all ∨ ∃ y ∈ d.goalContracts, y.made = true ∧ x = y.builtin) ∧ c = x.apart n := by
  intro c hc
  obtain ⟨z, hz, h1⟩ := List.mem_filterMap.1 hc
  obtain ⟨x, h2, rfl⟩ := Option.map_eq_some_iff.1 h1
  refine ⟨x, (ContractDecl.of?_mem h2).imp_right fun h => ⟨z, hz, h⟩, ?_⟩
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
  | vs, (n, .update u) :: rest => (n, Stages.segmentSizes vs u.every) :: measured vs rest

/-- 意味: 生成する前提の、大きさの種類。証明の対象になる形式モデル（`goal`）が測るもので、前提を挙げる所と、証明の対象とが、同じ計画から求める。 -/
def sizes (d : Delivered) : List SizeKind := d.goal.stages.sizes d.target

/-- 意味: 閉包が論理ビューだけからなること。対象のビューの問い合わせが、大きさを測る。 -/
def onlyViews (d : Delivered) : Bool := d.goal.stages.states.isEmpty && (d.goal.stages.closure fun _ => ⟨true, false⟩).all (·.2.isView)

theorem measured_sizes : ∀ (es : Stages) (vs : Views), (measured vs es).flatMap (·.2) = Stages.sizes.go vs es
  | [], _ => rfl
  | (_, .view ..) :: rest, _ => measured_sizes rest _
  | (n, .cached q _) :: rest, vs => by simp [measured, Stages.sizes.go, measured_sizes rest]
  | (_, .result ..) :: rest, vs | (_, .script ..) :: rest, vs | (_, .update ..) :: rest, vs => by
    simp [measured, Stages.sizes.go, measured_sizes rest vs]

/-- 意味: Flowtract が生成する前提の種類ごとの、そのもとになったノード。利用者の書いた名前で挙げる。 -/
def premises (d : Delivered) : List (SizeKind × List String) :=
  d.sizes.map fun k => (k,
    if d.onlyViews then [d.target] else (((measured [] d.goal.stages).filter (·.2.contains k)).map (·.1) |>.map GoogleSql.Core.ownerOf).eraseDups)

/-- 意味: 現在の日付か時刻を使う文を持つノード。1 つも無ければ、実行の時点についての前提は生成しない。 -/
def clockNodes (d : Delivered) : List String := ((d.goal.stages.clocked d.target).map (·.1) |>.map GoogleSql.Core.ownerOf).eraseDups

/-- `premises`, with every view looked at once (`Core.Stages.nodeKinds`). -/
def premisesBy (d : Delivered) : List (SizeKind × List String) :=
  let kinds := Stages.nodeKinds [] d.goal.stages
  (d.goal.stages.sizesBy d.target).map fun k => (k, if d.onlyViews then [d.target] else ((kinds.filter (·.2.contains k)).map (·.1) |>.map GoogleSql.Core.ownerOf).eraseDups)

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
  simp only [measured_kinds _ d.goal.stages .nil]

/-- 題名: 挙げる環境の前提の種類は、証明の対象に入る前提の種類と同じである

The premises listed are exactly those of the goal.

**挙げる前提は、証明の対象に入る前提と、過不足なく同じである。** -/
theorem premises_kinds (d : Delivered) : d.premises.map (·.1) = d.goal.stages.sizes d.target := by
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
    have hk : k ∈ Stages.sizes.go [] d.goal.stages := by
      unfold sizes Stages.sizes at hk
      split at hk
      · rename_i hs
        have hv : ((d.goal.stages.closure fun _ => ⟨true, false⟩).all (·.2.isView)) = false := by simpa [onlyViews, hs] using h
        rw [Closure.sizes, hv] at hk
        exact Stages.sizes_closure _ _ k (SizeKind.mem_among.1 hk)
      · exact SizeKind.mem_among.1 hk
    rw [← measured_sizes, List.mem_flatMap] at hk
    obtain ⟨x, hx, hkx⟩ := hk
    have : x.1 ∈ ((measured [] d.goal.stages).filter (·.2.contains k)).map (·.1) :=
      List.mem_map_of_mem (List.mem_filter.2 ⟨hx, by simpa using hkx⟩)
    exact List.ne_nil_of_mem (List.mem_eraseDups.2 (List.mem_map_of_mem this))

/-- The weaker of the two sentences on the default time zone asks for nothing that the stronger one does not ask for.

意味: 読み取りの前提の文のうち、報告に書くもの。既定のタイムゾーンについての 2 つの文がどちらもあるときは、弱い方（`Tree.stampPremise`）を書かない。 -/
def toldPremises (d : Delivered) : List String :=
  d.readingPremises.filter fun t => !(t == GoogleSql.Tree.stampPremise && t != GoogleSql.Tree.zonePremise && d.readingPremises.contains GoogleSql.Tree.zonePremise)

/-- 題名: 読み取りの前提の文は、既定のタイムゾーンについての弱い方の文のほかは、どれも報告に書く。それを書かないのは、強い方の文を書くときだけである -/
theorem toldPremises_all (d : Delivered) {t : String} (h : t ∈ d.readingPremises) :
    t ∈ d.toldPremises ∨ t = GoogleSql.Tree.stampPremise ∧ GoogleSql.Tree.zonePremise ∈ d.toldPremises := by
  by_cases e : (t == GoogleSql.Tree.stampPremise && t != GoogleSql.Tree.zonePremise && d.readingPremises.contains GoogleSql.Tree.zonePremise) = true
  · simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at e
    exact .inr ⟨e.1.1, List.mem_filter.2 ⟨e.2, by rw [bne_self_eq_false, Bool.and_false, Bool.false_and]; rfl⟩⟩
  · exact .inl (List.mem_filter.2 ⟨h, by rw [Bool.eq_false_iff.2 e]; rfl⟩)

theorem toldPremises_mem (d : Delivered) {t : String} (h : t ∈ d.readingPremises) (ht : t ≠ GoogleSql.Tree.stampPremise) : t ∈ d.toldPremises :=
  (d.toldPremises_all h).resolve_right fun e => ht e.1

end Delivered

end Flowtract.Translate
