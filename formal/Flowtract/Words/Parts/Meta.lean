import Flowtract.Words.Conversion

/-!
# Flowtract.Words.Parts.Meta — words for metadata of BigQuery as an input and for tables at an earlier point in time

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

namespace Flowtract.Words

/-! ## Metadata of BigQuery -/

reading_phrase schemaMetadataName (n : String) : "{n}が、テーブルやジョブについての情報を BigQuery が答える名前であるかどうか"
  note "`.` で区切った部分のどれかが、INFORMATION_SCHEMA であるか、__TABLES で始まること。英字の大文字と小文字は区別しない。" := Schema.metadataName n
reading_phrase schemaMetadataNameOk (n : String) : "{n}が、入力として宣言できる、BigQuery の情報のビューの名前であるかどうか"
  note "3 つの部分から成るか、4 つの部分から成って 3 つ目が INFORMATION_SCHEMA である名前。" := Schema.metadataNameOk n
reading_phrase inputReaders (target : String) (held : List String) (ns : List Adapter.RawNode) :
    "{ns}のうち、{held}のどれかを読みうる文を送るノードの一覧（対象は{target}）"
  note "論理ビューを通して読むノードも含む。論理ビュー自身は、対象であるときだけ含む。" := Translate.readersOf target held ns
reading_phrase sqlReadsNoTable (s : String) : "SQL：{s}に、テーブルを読む文が無いと語だけから分かるかどうか"
  note "FROM、USING、CLONE、COPY、LIKE、GRAPH、EXECUTE、CALL のどの語も含まず、TABLE は、作るか変えるものを指すと分かる位置にだけあり、そのときは注釈が無いこと。英字の大文字と小文字は区別しない。" := Translate.readsNoTable s
reading_phrase nodeReadsOnce (n : Adapter.RawNode) : "{n}が、ほかのテーブルを読む文を、1 回の実行で 1 つだけ送るかどうか"
  note "論理ビューか、更新でないテーブルであること。テーブルの前後に SQL を送るなら、本体の文が 1 つで、クエリに ; が無く、前後の SQL にテーブルを読む文が無いこと。" := Translate.readsOnce n
reading_phrase inputOneReading (target : String) (ns : List Adapter.RawNode) (t : Schema.Table) :
    "対象{target}を作るノード{ns}の 1 回の実行で、入力テーブル{t}を読む文が多くとも 1 つであるかどうか" := Translate.oneReading target ns t
reading_phrase tablePlaces (n : String) : "解析器のカタログで、テーブル{n}を登録する場所の一覧（名前がその形でなければ値なし）"
  note "引用符の書き方ごとに 1 つずつある。" := Analyzer.placesOf? n

/-! ## Tables at an earlier point in time -/

reading_phrase pastMarkWords : "過去の版の名前の印 @past" := Tree.pastMark
reading_phrase pastBeforeMark (cs : List Char) : "文字の並び{cs}の、最初の印 @past より前の部分（印が無ければ全体）" := Tree.beforeMark cs
reading_phrase pastCurrent (n : String) : "過去の版の名前{n}の、もとのテーブルの名前" note "過去の版の名前でなければ、その名前のまま。" := Tree.current n
reading_phrase pastMomentOf (e : Tree.Expr) : "{e}が、型を書いた TIMESTAMP の定数のときの、1970-01-01 00:00:00 UTC からのマイクロ秒（そうでなければ値なし）" := Tree.momentOf e
reading_phrase pastVersionName (n : String) (e : Tree.Expr) : "テーブル{n}の、{e}の表す時点の版の名前"
  note "名前に @past が付く。時点が TIMESTAMP の定数なら、時点も名前に入る。" := Tree.versionName n e
reading_phrase pastRowless (e : Tree.Expr) : "{e}が、列も副問い合わせも含まないかどうか" := e.rowless
reading_phrase pastRowlessAll (es : List Tree.Expr) : "{es}のどれもが、列も副問い合わせも含まないかどうか" := Tree.Expr.rowlessAll es
reading_phrase pastWritten (h : Tree.Head) (n a : String) (is : List Nat) (e : Tree.Expr) :
    "{h}を渡す、テーブル{n}（別名{a}）の列{is}を時点{e}の内容で読む走査の、SQL に書かれたとおりの形" := Tree.writtenVersion h n a is e
reading_phrase pastFixedTimes (m : Proto.Msg) : "{m}の中の、テーブルの時点として直接書かれた、型を書いた定数の一覧" := Tree.fixedTimes m
reading_phrase pastFixedTimesF (fs : List (String × List Proto.Val)) : "{fs}の中の、テーブルの時点として直接書かれた、型を書いた定数の一覧" := Tree.fixedTimesF fs
reading_phrase pastFixedTimesV (vs : List Proto.Val) : "{vs}の中の、テーブルの時点として直接書かれた、型を書いた定数の一覧" := Tree.fixedTimesV vs
reading_phrase pastTimeReason (sql : String) (l : Proto.Msg) : "SQL：{sql}に書かれた時点の定数{l}を断る理由の一覧" := Tree.timeReason sql l
reading_phrase pastTimeReasons (sql : String) (m : Proto.Msg) : "SQL：{sql}についての解析器の答え{m}の、時点の定数を断る理由の一覧" := Tree.timeReasons sql m
reading_phrase pastUndeclared (n : String) : "宣言の無いテーブル{n}を読む走査を断る理由" := Tree.undeclared n
reading_phrase pastPlaceOf (l : Proto.Msg) : "{l}の書かれた、SQL の中の場所（始まりと終わり、分からなければ値なし）" := Tree.placeOf l
reading_phrase pastTextAt (sql : String) (p : Nat × Nat) : "SQL：{sql}の、場所{p}の文字（場所が SQL の外なら値なし）" := Tree.textAt sql p

reading_phrase pcVersionPremise : "過去の時点の内容を読む SQL についての、外部で確認する前提の文"
  note "時点が計算でき、タイムトラベルの期間の中にあること、読まれるものが、その時点に、ビューではなくテーブルで、宣言した列を持っていたこと。" := Translate.versionPremise
reading_phrase pcIsVersionOf (ss cl : List String) (n : String) : "{n}が、外部入力テーブル{ss}か閉包のテーブル{cl}の、過去の版の名前かどうか" := Translate.isVersionOf ss cl n
reading_phrase pcVersionsOf (ts : List Schema.Table) (ss cl : List String) :
    "宣言{ts}のうち、外部入力テーブル{ss}と閉包のテーブル{cl}の、過去の版の宣言" := Translate.versionsOf ts ss cl
reading_phrase pcRunsOf (x : Core.Stage) : "{x}の 1 回の実行で送りうる、問い合わせの並びの一覧" := Translate.runsOf x
reading_phrase pcPastReads (x : Core.Stage) : "{x}の問い合わせに書かれた、過去の版の名前の一覧" := Translate.pastReads x
reading_phrase pcReaders (r : Core.Rel → List String) (n : String) (x : Core.Stage) :
    "{x}の 1 回の実行で{n}を読む問い合わせの数の最大（問い合わせが読むテーブル：{r}）" := Translate.readers r n x
reading_phrase pcWrittenIn (n : String) (es : Core.Stages) : "{es}のうち、{n}が書かれている問い合わせの数" := Translate.writtenIn n es
reading_phrase pcReadIn (n : String) (vs : Core.Views) (es : Core.Stages) : "{es}の 1 回の実行で{n}を読む文の数（それまでのビュー：{vs}）" := Translate.readIn n vs es
reading_phrase pcOneMoment (es : Core.Stages) (n : String) : "過去の版の名前{n}が、{es}の 1 回の実行の中で、ただ 1 つの時点を指すかどうか"
  note "時点が名前に入っているか、書かれている問い合わせも、それを読む文も、1 つだけのとき。" := Translate.oneMoment es n
reading_phrase pcVersionColumns (ts : List Schema.Table) (n : String) :
    "宣言{ts}で、過去の版{n}の列の名前、型、順序が、もとのテーブルと同じかどうか" := Translate.versionColumns ts n
reading_phrase pcVersionOfView (es : Core.Stages) (n : String) : "過去の版{n}が、{es}の中の論理ビューの版かどうか" := Translate.versionOfView es n
reading_phrase pcPastFault (ts : List Schema.Table) (ns : List (String × List (String × SqlType) × Core.Stage)) :
    "入力テーブル{ts}とノード{ns}のパイプラインの、過去の版の読み方を断る理由と、そのノード（断らなければ値なし）" := Translate.pastFault? ts ns

/-! ## Names of variables -/

reading_names Flowtract.Translate.step_metadata_once : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "t" => "情報の入力テーブル", "n" => "一つ目のノード", "m" => "もう一つのノード"
reading_names Flowtract.Translate.step_versions : "sha" => "ハッシュ関数", "format" => "出力の形式", "toFile" => "ファイル出力の指定", "v" => "過去の版の名前"
reading_names Flowtract.GoogleSql.Tree.current_version : "n" => "テーブルの名前", "e" => "時点の式"
reading_names Flowtract.GoogleSql.Tree.read_times : "sql" => "解析したSQL", "m" => "解析器の答え", "l" => "時点の定数", "t" => "定数の書かれ方"

end Flowtract.Words
