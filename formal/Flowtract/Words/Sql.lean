import Flowtract.Reading.Ja
import Flowtract.Obligation
import Flowtract.Schema

/-!
# Flowtract.Words.Sql — words for SQL values, results, requirements and assumptions

The words the readings of a user's requirement system need. `Flowtract.Spec` and
`Flowtract.Verify` import this module, so that every project that states requirements has
them without naming them. The rest of the words is in `Flowtract.Words`.
-/

namespace Flowtract.Words

open Flowtract Flowtract.GoogleSql.Core Flowtract.Pipeline

/-! ## SQL values, rows, tables -/

reading_noun datum : "SQLの非NULL値" note "真偽値、整数、浮動小数点数、文字列、日付、時刻、JSON、配列、STRUCT のどれか。" := Datum
reading_noun table : "テーブルの内容" note "行のリストとして表す。同じ行が何回現れるかは区別し、行の並び順には意味を持たせない。" := GoogleSql.Core.Table
reading_noun row : "行" note "列の値を、列の順に並べたもの。" := Row
reading_noun value : "SQLの値" note "NULL、または NULL でない値。" := Value
reading_noun database : "入力データ" note "テーブル名から、そのテーブルの内容を引く。テーブルが存在しないことと、存在して 0 行であることを区別する。" := Database
reading_phrase nullValue : "NULL" := Value.null
reading_phrase nullAsValue : "SQL の値 NULL" := (none : Value)
reading_phrase sqlInt (i : Int) : "SQL の整数値 {i}" := Value.int i
reading_phrase sqlBool (b : Bool) : "SQL の真偽値 {b}" := Value.bool b
reading_phrase sqlStr (t : String) : "SQL の文字列 {t}" := Value.str t
reading_phrase datumInt (i : Int) : "NULL でない整数値 {i}" := Datum.int i
reading_phrase datumBool (b : Bool) : "NULL でない真偽値 {b}" := Datum.bool b
reading_phrase datumStr (s : String) : "NULL でない文字列{s}" := Datum.str s
reading_phrase datumDate (d : Int) : "1970-01-01 から{d}日目の日付" := Datum.date d
reading_phrase isInt (v : Value) (n : Int) : "{v}は、NULL でない整数{n}である" := v = Value.int n
reading_phrase isBool (v : Value) (b : Bool) : "{v}は、NULL でない真偽値{b}である" := v = Value.bool b
reading_phrase isStr (v : Value) (t : String) : "{v}は、NULL でない文字列{t}である" := v = Value.str t
reading_phrase isDatum (v : Value) (d : Datum) : "{v}は NULL でなく、その値は{d}である" := v = some d
reading_phrase notDatum (v : Value) (d : Datum) : "{v}は、値{d}以外である（NULL の場合も含む）" := v ≠ some d
reading_phrase isNullValue (v : Value) : "{v}は NULL である" := v = none
reading_phrase isNotNull (v : Value) : "{v}は NULL でない" := v ≠ none
reading_phrase notInt (v : Value) (n : Int) : "{v}は、整数{n}以外である（NULL の場合も含む）" := v ≠ Value.int n
reading_phrase notBool (v : Value) (b : Bool) : "{v}は、真偽値{b}以外である（NULL の場合も含む）" := v ≠ Value.bool b
reading_phrase cellNotInt (r : Row) (i : Nat) (n : Int) : "{r}の位置{i}（先頭が位置 0）の列の値は、整数{n}以外である（NULL の場合と、その位置に列が無い場合も含む）" := r[i]? ≠ some (Value.int n)
reading_phrase cellNotBool (r : Row) (i : Nat) (b : Bool) : "{r}の位置{i}（先頭が位置 0）の列の値は、真偽値{b}以外である（NULL の場合と、その位置に列が無い場合も含む）" := r[i]? ≠ some (Value.bool b)
reading_phrase cellInt (r : Row) (i : Nat) (n : Int) : "{r}の位置{i}（先頭が位置 0）の列の値は、NULL でない整数{n}である"
  note "行を、列の値を順に並べたものとして扱う。その位置に列があることも含めて述べている。" := r[i]? = some (Value.int n)
reading_phrase cellBool (r : Row) (i : Nat) (b : Bool) : "{r}の位置{i}（先頭が位置 0）の列の値は、NULL でない真偽値{b}である" := r[i]? = some (Value.bool b)
reading_phrase cellNull (r : Row) (i : Nat) : "{r}の位置{i}（先頭が位置 0）の列の値は、NULL である" := r[i]? = some (none : Value)
reading_phrase cellNotNull (r : Row) (i : Nat) : "{r}の位置{i}（先頭が位置 0）の列の値は、NULL ではない（その位置に列が無い場合も含む）" := r[i]? ≠ some (none : Value)
reading_phrase cellIs (r : Row) (i : Nat) (v : Value) : "{r}の位置{i}（先頭が位置 0）の列の値は、{v}である" := r[i]? = some v
reading_phrase cell (r : Row) (i : Nat) : "{r}の位置{i}（先頭が位置 0）の列（その位置に列が無ければ値なし）"
  note "その位置に列があれば「値あり」で、その中身が列の値（NULL のこともある）。その位置に列が無ければ「値なし」。「値あり」は NULL でないことを意味しない。" := r[i]?

/-! ### A column by its name

The same terms where the table of the row is determined by the proposition and its column names
are known: the name stands for the position (`Flowtract.Reading.posOf_nameAt`). What a position
says about a missing column is said here too. -/

reading_column colNotInt (r : Row) (i : Nat) (n : Int) : "{r}の `{i}` 列の値は、整数{n}以外である（NULL の場合と、行にその列が無い場合も含む）" at i := r[i]? ≠ some (Value.int n)
reading_column colNotBool (r : Row) (i : Nat) (b : Bool) : "{r}の `{i}` 列の値は、真偽値{b}以外である（NULL の場合と、行にその列が無い場合も含む）" at i := r[i]? ≠ some (Value.bool b)
reading_column colInt (r : Row) (i : Nat) (n : Int) : "{r}の `{i}` 列の値は、NULL でない整数{n}である" at i := r[i]? = some (Value.int n)
reading_column colBool (r : Row) (i : Nat) (b : Bool) : "{r}の `{i}` 列の値は、NULL でない真偽値{b}である" at i := r[i]? = some (Value.bool b)
reading_column colNull (r : Row) (i : Nat) : "{r}の `{i}` 列の値は、NULL である" at i := r[i]? = some (none : Value)
reading_column colNotNull (r : Row) (i : Nat) : "{r}の `{i}` 列の値は、NULL ではない（行にその列が無い場合も含む）" at i := r[i]? ≠ some (none : Value)
reading_column colIs (r : Row) (i : Nat) (v : Value) : "{r}の `{i}` 列の値は、{v}である" at i := r[i]? = some v
reading_column col (r : Row) (i : Nat) : "{r}の `{i}` 列（行にその列が無ければ値なし）" at i
  note "行にその列があれば「値あり」で、その中身が列の値（NULL のこともある）。無ければ「値なし」。「値あり」は NULL でないことを意味しない。" := r[i]?

/-! ### A value that is there, and gets a name -/

reading_intro_column introColInt (r : Row) (i : Nat) : "{r}の `{i}` 列の値は、NULL でない整数である" at i value := fun n : Int => r[i]? = some (Value.int n)
reading_intro_column introColBool (r : Row) (i : Nat) : "{r}の `{i}` 列の値は、NULL でない真偽値である" at i value := fun b : Bool => r[i]? = some (Value.bool b)
reading_intro_column introCol (r : Row) (i : Nat) : "{r}の `{i}` 列には値がある（NULL のこともある）" at i value := fun v : Value => r[i]? = some v
reading_intro introCellInt (r : Row) (i : Nat) : "{r}の位置{i}（先頭が位置 0）の列の値は、NULL でない整数である" value := fun n : Int => r[i]? = some (Value.int n)
reading_intro introCellBool (r : Row) (i : Nat) : "{r}の位置{i}（先頭が位置 0）の列の値は、NULL でない真偽値である" value := fun b : Bool => r[i]? = some (Value.bool b)
reading_intro introCell (r : Row) (i : Nat) : "{r}の位置{i}（先頭が位置 0）の列には値がある（NULL のこともある）" value := fun v : Value => r[i]? = some v
reading_intro introTable (db : Database) (n : String) : "{db}には{n}という名前のテーブルがある" content := fun t : Table => db n = some t

reading_phrase rowCount (r : Row) (t : Table) : "{t}に{r}と同じ行が現れる回数" := List.count r t
reading_phrase tableIs (db : Database) (n : String) (t : Table) : "{db}には{n}という名前のテーブルがあり、その内容は{t}である" := db n = some t
reading_phrase tableAbsent (db : Database) (n : String) : "{db}には{n}という名前のテーブルが無い" := db n = none
reading_noun sqlType : "SQLの型" := SqlType
reading_phrase int64Type : "INT64" := SqlType.int64
reading_phrase boolType : "BOOL" := SqlType.bool
reading_phrase float64Type : "FLOAT64" := SqlType.float64
reading_phrase stringType : "STRING" := SqlType.string
reading_phrase dateType : "DATE" := SqlType.date
reading_phrase timestampType : "TIMESTAMP" := SqlType.timestamp
reading_phrase jsonType : "JSON" := SqlType.json
reading_phrase numericType : "NUMERIC" := SqlType.numeric
reading_phrase bignumericType : "BIGNUMERIC" := SqlType.bignumeric
reading_phrase bytesType : "BYTES" := SqlType.bytes
reading_phrase timeType : "TIME" := SqlType.time
reading_phrase datetimeType : "DATETIME" := SqlType.datetime
reading_phrase intervalType : "INTERVAL" := SqlType.interval
reading_phrase geographyType : "GEOGRAPHY" := SqlType.geography
reading_phrase rangeType (r : RangeOf) : "{r}の RANGE" := SqlType.range r
reading_noun rangeOf : "範囲の端の型" := RangeOf
reading_phrase rangeOfDate : "DATE" := RangeOf.date
reading_phrase rangeOfDatetime : "DATETIME" := RangeOf.datetime
reading_phrase rangeOfTimestamp : "TIMESTAMP" := RangeOf.timestamp
reading_phrase arrayType (t : SqlType) : "{t}の ARRAY" := SqlType.array t
reading_noun runWorld : "実行の世界"
  note "入力テーブル以外で、実行の結果を左右するもの。ノードごとの実行の時刻、値を定めきっていない組み込み関数の値、外部の処理の答え。" := RunWorld

/-! ## Results of a run -/

reading_noun tableOutcome : "実行結果"
  note "パイプラインを 1 回実行したときの結果。成功（結果のテーブルつき）、実行時エラーによる失敗、停止しない実行（失敗とは別の、結果の得られない実行）、のどれか。" := Outcome GoogleSql.Core.Table
reading_phrase succeeded {S : Type} (s : S) : "{s}を出力する成功" := Flowtract.Outcome.success s
reading_phrase failed {S : Type} : "失敗（実行時エラー）" := @Flowtract.Outcome.failure S
reading_phrase diverged {S : Type} : "停止しない（失敗とは別に、結果が得られない）こと" := @Flowtract.Outcome.divergence S
reading_phrase isSuccess {S : Type} (o : Flowtract.Outcome S) (s : S) : "{o}は成功であり、その出力は{s}である" := o = Flowtract.Outcome.success s
reading_phrase isFailure {S : Type} (o : Flowtract.Outcome S) : "{o}は失敗（実行時エラー）である" := o = Flowtract.Outcome.failure

/-! ## Requirements and assumptions -/

reading_phrase postKind : "事後条件" note "成功した実行の結果が満たすべき条件。" := ObligationKind.post
reading_phrase successKind : "成功の保証" note "許されるどの実行も成功すること。" := ObligationKind.success
reading_noun obligationKind : "保証の種別" := ObligationKind
reading_noun propSpec : "検証対象の命題" note "要件として述べられ、検証の対象になる命題 1 つ。要件 ID、種別、文の識別値、その命題だけに付く前提からなる。" := PropSpec
reading_phrase propKind (p : PropSpec) : "{p}の種別"
  note "命題の種別。事後条件（成功した結果が満たすべきこと）か、成功の保証か。" := p.kind
reading_phrase propStatement (p : PropSpec) : "{p}の文の識別値" := p.statement
reading_phrase propId (p : PropSpec) : "{p}の要件ID" := p.id
reading_phrase propLocal (p : PropSpec) : "{p}の個別の前提" := p.localAssumptions
reading_noun specIdentity : "仕様の識別情報" note "1 つの最終テーブルについて、今回検証する命題と前提の一覧。" := SpecIdentity
reading_phrase specPropositions (s : SpecIdentity) : "{s}の命題一覧" := s.propositions
reading_phrase specCommon (s : SpecIdentity) : "{s}の共通の前提" := s.commonAssumptions
reading_phrase specTarget (s : SpecIdentity) : "{s}の対象テーブル名" := s.target
reading_phrase statedFor (s : SpecIdentity) (p : PropSpec) : "{s}が{p}に明示した前提"
  note "共通の前提と、その命題だけに付く個別の前提を合わせたもの。" := s.statedFor p

reading_noun reqDef : "要件の文" note "対象テーブル名、その列の名前と型、満たすべき条件の組。" := ReqDef
reading_phrase reqTarget (d : ReqDef) : "{d}の対象テーブル名" := d.target
reading_phrase reqColumns (d : ReqDef) : "{d}の列の一覧" := d.columns
reading_noun outputColumn : "最終テーブルの列" note "最終テーブルの列 1 つの、名前と型の組。" := OutputColumn
reading_phrase outputColumnName (c : OutputColumn) : "{c}に付いた名前" := c.name
reading_phrase outputColumnType (c : OutputColumn) : "{c}の型" := c.type
reading_phrase reqSchema (d : ReqDef) : "{d}の列の型" := d.schema
reading_noun runMoment : "実行の時点" note "最終テーブルを作る文（ビューなら、それを読む文）を始める時点と、実行のほかの文を始める時点。要件の文と作成者の前提が名指しできる。" := RunMoment
reading_phrase runMomentNow [RunMoment] : "最終テーブルを作る文を始める時点" note "1970-01-01 00:00:00 UTC からのマイクロ秒で、TIMESTAMP の値と同じ数え方。ビューなら、それを読む文を始める時点。" := RunMoment.now
reading_phrase runMomentToday [RunMoment] : "最終テーブルを作る文を始める時点の、UTC での日付" note "1970-01-01 からの日数で、DATE の値と同じ数え方。ビューなら、それを読む文を始める時点。" := RunMoment.today
reading_phrase runMomentNowOf [RunMoment] (n : String) : "文{n}を始める時点" note "1970-01-01 00:00:00 UTC からのマイクロ秒で、TIMESTAMP の値と同じ数え方。" := RunMoment.nowOf n
reading_phrase runMomentTodayOf [RunMoment] (n : String) : "文{n}を始める時点の、UTC での日付" note "1970-01-01 からの日数で、DATE の値と同じ数え方。" := RunMoment.todayOf n
reading_phrase runMomentBegins (m : RunMoment) : "文の名前から、{m}での、その文を始める時点" := m.begins
reading_phrase runMomentMk (c : GoogleSql.Core.Clock) (b : String → GoogleSql.Core.Clock) : "最終テーブルを作る文を始める時点{c}と、文ごとの始める時点{b}" := RunMoment.mk c b
reading_phrase runMomentAll (c : GoogleSql.Core.Clock) : "どの文も始まる時点{c}" := RunMoment.all c
reading_phrase reqCondition (d : ReqDef) (m : RunMoment) : "{m}を実行の時点とする、{d}の条件" := @ReqDef.post d m
reading_phrase reqPost (d : ReqDef) (m : RunMoment) (db : Database) (t : Table) : "{d}の条件は、{m}を実行の時点として、{db}と{t}の組について成り立つ" := @ReqDef.post d m db t
reading_noun assumptionSet : "前提の参照一覧" note "前提を、名前と識別値の組で指したもののリスト。" := AssumptionSet
reading_noun premise : "証明対象の前提" note "作成者の前提、入力のスキーマ、実行環境の容量、外部の処理の契約の、どれかから来る。" := Premise
reading_phrase premiseHolds (m : RunMoment) (d : Premise) (w : RunWorld) (db : Database) : "{d}が、{m}を実行の時点として、{w}と{db}で成り立つ" := @Premise.holds m d w db
reading_noun assumptionDef : "前提の定義" := AssumptionDef
reading_phrase assumptionTables (d : AssumptionDef) : "{d}の対象テーブル名一覧" := d.tables
reading_phrase assumptionCondition (d : AssumptionDef) (m : RunMoment) : "{m}を実行の時点とする、作成者の前提{d}の条件" := @AssumptionDef.pred d m
reading_phrase assumptionPred (d : AssumptionDef) (m : RunMoment) (db : Database) : "{d}の条件は、{m}を実行の時点として、{db}で成り立つ" := @AssumptionDef.pred d m db
reading_phrase assumptionHolds (m : RunMoment) (d : AssumptionDef) (db : Database) : "{d}が、{m}を実行の時点として、{db}で成り立つ"
  note "前提が「存在しない」と述べるテーブルが入力に無く、前提が挙げたテーブルだけを残した入力が、前提の条件を満たすこと。" := @AssumptionDef.holds m d db
reading_noun reqLib : "定義集" note "要件の文と前提の定義を、識別値から引く表。" := ReqLib
reading_phrase reqLookup (l : ReqLib) (d : Digest) (r : ReqDef) : "{l}には{d}の定義があり、それは{r}である" := l.req d = some r
reading_phrase assumeLookup (l : ReqLib) (us : AssumptionSet) (ds : List Premise) :
    "{l}には{us}のどれについても定義があり、順に並べると{ds}である" := us.map l.assume = ds.map some

/-! ## Declared input tables -/

reading_noun declaredTable : "入力テーブル宣言" := Schema.Table
reading_phrase declaredName (t : Schema.Table) : "{t}のテーブル名" := t.table
reading_phrase declaredColumns (t : Schema.Table) : "{t}の列一覧" := t.columns

end Flowtract.Words
