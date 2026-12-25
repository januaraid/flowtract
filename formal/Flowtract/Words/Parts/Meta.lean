import Flowtract.Words.Conversion
import Flowtract.GoogleSql.Tree.Script.Fading

/-!
# Flowtract.Words.Parts.Meta — words for metadata of BigQuery as an input tables at an earlier point in time, and tables that lose rows by age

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
reading_phrase pastMisnamed (n : String) : "テーブル{n}を読む走査の列の名前が、宣言の列の名前と違うときの理由" := Tree.misnamed n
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

/-! ## Script.Lossy — tables that lose rows by age -/

reading_phrase sxScanLoseRows (s : Tree.Scan) : "{s}の行のうち、どの行が欠けていてもよい走査"
  note "1 行も欠けないことも、すべて欠けることもある。" := Tree.Scan.loseRows s
reading_phrase sxScanLossy (es : List String) (s : Tree.Scan) : "走査{s}の中で、テーブル{es}を読む走査のそれぞれを、どの行が欠けていてもよいものに替えたもの"
  note "同じテーブルを 2 か所で読めば、欠ける行はそれぞれで違ってよい。" := Tree.Scan.lossy es s
reading_phrase sxStmtLossy (es : List String) (s : Tree.Stmt) : "問い合わせ文{s}の中で、テーブル{es}を読む走査のそれぞれを、どの行が欠けていてもよいものに替えたもの"
  note "テーブルが 1 つも無ければ、同じ文。" := Tree.Stmt.lossy es s
reading_phrase scriptExprLossy (es : List String) (e : Tree.Expr) : "解析木の式{e}の副問い合わせで、テーブル{es}を読む走査のそれぞれを、どの行が欠けていてもよいものに替えたもの" := Tree.Expr.lossy es e
reading_phrase scriptExprLossyAll (es : List String) (xs : List Tree.Expr) : "解析木の式の並び{xs}の副問い合わせで、テーブル{es}を読む走査のそれぞれを、どの行が欠けていてもよいものに替えたもの" := Tree.Expr.lossyAll es xs
reading_phrase scriptAggLossy (es : List String) (a : Tree.Agg) : "集計{a}の引数で、テーブル{es}を読む走査のそれぞれを、どの行が欠けていてもよいものに替えたもの" := Tree.Agg.lossy es a
reading_phrase scriptAggLossyAll (es : List String) (as : List Tree.Agg) : "集計の並び{as}の引数で、テーブル{es}を読む走査のそれぞれを、どの行が欠けていてもよいものに替えたもの" := Tree.Agg.lossyAll es as
reading_phrase scriptWinLossy (es : List String) (w : Tree.Win) : "窓関数の計算{w}の引数で、テーブル{es}を読む走査のそれぞれを、どの行が欠けていてもよいものに替えたもの" := Tree.Win.lossy es w
reading_phrase scriptWinGroupLossy (es : List String) (g : Tree.WinGroup) : "区画と順序が同じ窓関数の組{g}の引数で、テーブル{es}を読む走査のそれぞれを、どの行が欠けていてもよいものに替えたもの" := Tree.WinGroup.lossy es g
reading_phrase scriptWinGroupLossyWins (es : List String) (ws : List (Tree.Col × Tree.Win)) : "列と窓関数の対の並び{ws}の引数で、テーブル{es}を読む走査のそれぞれを、どの行が欠けていてもよいものに替えたもの" := Tree.WinGroup.lossyWins es ws
reading_phrase scriptWinGroupLossyAll (es : List String) (gs : List Tree.WinGroup) : "窓関数の組の並び{gs}の引数で、テーブル{es}を読む走査のそれぞれを、どの行が欠けていてもよいものに替えたもの" := Tree.WinGroup.lossyAll es gs
reading_phrase scriptTvfArgLossyAll (es : List String) (as : List Tree.TvfArg) : "テーブル関数の引数の並び{as}で、テーブル{es}を読む走査のそれぞれを、どの行が欠けていてもよいものに替えたもの" := Tree.TvfArg.lossyAll es as
reading_phrase scriptExprLossyColumns (es : List String) (cs : List (Tree.Col × Tree.Expr)) : "列と式の対の並び{cs}の式で、テーブル{es}を読む走査のそれぞれを、どの行が欠けていてもよいものに替えたもの" := Tree.Expr.lossyColumns es cs
reading_phrase scriptAggLossyColumns (es : List String) (cs : List (Tree.Col × Tree.Agg)) : "列と集計の対の並び{cs}の引数で、テーブル{es}を読む走査のそれぞれを、どの行が欠けていてもよいものに替えたもの" := Tree.Agg.lossyColumns es cs
reading_phrase scriptScanLossySides (es : List String) (ss : List (Tree.Scan × List Tree.Col)) : "集合演算の入力の並び{ss}で、テーブル{es}を読む走査のそれぞれを、どの行が欠けていてもよいものに替えたもの" := Tree.Scan.lossySides es ss
reading_phrase scriptScanLossyEntries (es : List String) (xs : List (String × Tree.Scan)) : "WITH の問い合わせの並び{xs}で、テーブル{es}を読む走査のそれぞれを、どの行が欠けていてもよいものに替えたもの" := Tree.Scan.lossyEntries es xs
reading_phrase sxClauseLossy (es : List String) (c : Tree.Clause) : "MERGE の句{c}の式で、テーブル{es}を読む走査のそれぞれを、どの行が欠けていてもよいものに替えたもの" := Tree.Clause.lossy es c
reading_phrase sxDmlLossy (es : List String) (d : Tree.Dml) : "行を変える文{d}の式と走査で、テーブル{es}を読む走査のそれぞれを、どの行が欠けていてもよいものに替えたもの" := Tree.Dml.lossy es d
reading_phrase sxCommandLossy (es : List String) (c : Tree.Command) : "スクリプトの文{c}の中で、テーブル{es}を読む走査のそれぞれを、どの行が欠けていてもよいものに替えたもの"
  note "文が行を変える対象のテーブルは替えない。" := Tree.Command.lossy es c
reading_phrase sxStmtLoseRows (s : Tree.Stmt) : "{s}の結果のうち、どの行が欠けていてもよい問い合わせ文" := Tree.Stmt.loseRows s
reading_phrase sxTargetLoseRows (t : Tree.Target) : "{t}から、どの行を消してもよい DELETE の文" := Tree.Target.loseRows t
reading_phrase sxCommandLeaves (n : String) (before : Option Tree.Target) (c : Tree.Command) : "文{c}の後のテーブル{n}とその列（文の前は{before}、無ければ値なし）" := Tree.Command.leaves n before c
reading_phrase sxWithLoss (n : String) (now : Option Tree.Target) (cs : List Tree.Command) : "文の並び{cs}の、テーブル{n}が在る文のそれぞれの後に、どの行を消してもよい DELETE を挟んだもの（最初の文の前のテーブル：{now}）" := Tree.withLoss n now cs
reading_phrase sxCoin : "評価するたびに TRUE か FALSE のどちらにもなりうる条件（RAND() < 0.5）" := Tree.coin

reading_phrase pcScriptLoses (w : Translate.Script) : "{w}の、期限で行が消える対象（消えなければ値なし）"
  note "値の中身は、最初の文の前の対象とその列。前に在ると分かっていなければ、中身が値なし。" := w.loses
reading_phrase pcScriptCommands (w : Translate.Script) (t : Translate.Desk) (cs : List Tree.Command) : "文の並び{cs}に、{w}の対象と、{t}の依存先のテーブルの行が期限で消えることを書き加えたもの"
  note "期限のあるテーブルを読む走査は、対象を読むものも、どの行が欠けていてもよい。対象に期限があれば、文のそれぞれの後に、どの行を消してもよい DELETE も挟む。期限が無ければ、文の並びのまま。" := w.commands t cs
reading_phrase pcLossOf (n : Adapter.RawNode) (own : Option (List (String × Tree.Ty))) : "{n}のテーブルの行が期限で消えるときの、最初の文の前のそのテーブル（分かっている列：{own}、消えなければ値なし）" := Translate.lossOf n own
reading_phrase pcExpiring (ts : List Schema.Table) : "{ts}のうち、古い分割の行が期限で消えるテーブルの名前" := Translate.expiring ts
reading_phrase pcLoses (n : Adapter.RawNode) (ts : List Schema.Table) : "{n}が作るテーブルか、{ts}のどれかの行が期限で消えるかどうか" := Translate.loses n ts
reading_phrase pcLosing (n : Adapter.RawNode) (ts : List Schema.Table) (s : Tree.Stmt) : "{n}の問い合わせ文{s}に、期限で行が消えることを書き加えたもの（読めるテーブル：{ts}）"
  note "期限のあるテーブルを読む走査は、どの行が欠けていてもよい。ノードが自分のテーブルに期限を設定するなら、結果のどの行が欠けていてもよい。" := Translate.losing n ts s
reading_phrase pcNodeTable (n : Adapter.RawNode) (cs : List (String × SqlType)) : "{n}の出力を、それを読む文の解析のために宣言した表（列：{cs}）" := Translate.nodeTable n cs

reading_phrase rawNodeExpires (n : Adapter.RawNode) : "{n}が、古い分割の行が消える期限を、自分のテーブルに設定するか" := n.expires
reading_phrase definitionExpires (d : Adapter.Definition) : "{d}が、古い分割の行が消える期限を設定するか" := d.expires
reading_phrase tableExpiryPremiseText : "テーブルの期限について、外で確認する事実の文" := Adapter.tableExpiryPremise
reading_phrase partitionExpiryPremiseText : "分割の期限について、外で確認する事実の文" := Adapter.partitionExpiryPremise
reading_phrase dbtExpiryProblems (e : Adapter.Json) : "dbt のモデル{e}の partition_expiration_days の値のうち、数でないもの" := Adapter.Dbt.expiryProblems e
reading_phrase dataformExpiresRows (t : Adapter.Json) : "Dataform のテーブル{t}を作る文が、古い分割の行が消える期限を設定するかどうか" := Adapter.Dataform.expiresRows t

reading_names Flowtract.GoogleSql.Tree.Scan.loseRows_ok : "M" => "関数の意味", "x" => "評価の場所", "o" => "外側の行", "s" => "元の走査", "rows" => "結果の行の並び", "all" => "元の行の並び", "kept" => "残った行の並び"
reading_names Flowtract.GoogleSql.Tree.Scan.lossy_table : "es" => "期限付きテーブルの名前一覧", "h" => "渡す列", "n" => "テーブル名", "a" => "別名", "is" => "列の位置"
reading_names Flowtract.Translate.losing_same : "n" => "ノード", "tables" => "依存先テーブル", "s" => "問い合わせ文"
reading_names Flowtract.GoogleSql.Tree.Target.lose_any : "D" => "解析木の宣言", "w" => "実行の世界", "node" => "ノード名", "x" => "評価の場所", "t" => "期限付きテーブル", "ts" => "文の前の行", "ks" => "残る行", "kept" => "残る行の値", "rows" => "文の後の行"

/-! ## Aging, Script.Fading — which rows an expiration can take away -/

reading_noun agRule : "分割と期限" note "テーブルを分ける列と、分ける単位と、分割の終わりから消えうるようになるまでの長さ。" := Tree.Aging
reading_phrase agAt (a : Tree.Aging) : "{a}の、分割の列の位置（先頭が 0）" := a.at
reading_phrase agName (a : Tree.Aging) : "{a}の、分割の列の名前" := a.name
reading_phrase agType (a : Tree.Aging) : "{a}の、分割の列の型" := a.type
reading_phrase agUnit (a : Tree.Aging) : "{a}の、分ける単位" := a.unit
reading_phrase agKept (a : Tree.Aging) : "{a}の、期限の長さ（マイクロ秒）" := a.kept
reading_phrase agStays (a : Tree.Aging) (now : Int) (v : Value) : "時点{now}に始まる文が読むときに、分割の列の値が{v}の行が、{a}で消えているはずのないかどうか"
  note "分割の終わりに期限を足した時点が、文の始まりの 24 時間後より後のとき。NULL の分割と、日付で分けられない範囲の分割は、消えうるとする。" := a.stays now v
reading_phrase agFits (a : Tree.Aging) : "{a}で、消えうる行を決められるかどうか" note "列が DATE、DATETIME、TIMESTAMP で、単位が時、日、月、年のとき。" := a.fits
reading_phrase agFree (D : Tree.Decls) : "{D}が、期限の判定に使う組み込み関数の名前に、外部処理を宣言していない" := Tree.Aging.Free D
reading_phrase agTimed (v : Value) : "{v}が、DATE、DATETIME、TIMESTAMP のどれかの値である" := Tree.Aging.Timed v
reading_noun fdRule : "行を失うテーブル" note "名前と、値を持つ列の位置と、分割と期限。分割と期限が分からなければ、どの行も消えうる。" := Tree.Fading
reading_phrase fdTable (f : Tree.Fading) : "{f}の名前" := f.table
reading_phrase fdPlaces (f : Tree.Fading) : "{f}の、値を持つ列の位置" := f.places
reading_phrase fdAging (f : Tree.Fading) : "{f}の分割と期限（分からなければ値なし）" := f.aging
reading_phrase fdMay (f : Tree.Fading) (now : Int) (r : Nat → Option Value) : "時点{now}に始まる文が読むときに、{f}の行{r}が、期限で消えていてよい" := f.May now r
reading_phrase fdFull (f : Tree.Fading) (t : List (Nat → Option Value)) : "{t}のどの行も、{f}の値を持つ列のすべてに値を持ち、分割の列の値が日付か時刻である" := f.Full t
reading_phrase fdLosses (es : List Tree.Fading) : "{es}のテーブルを読む走査のそれぞれを、消えうる行が欠けていてもよいものに替えること" := Tree.losses es
reading_phrase fdFound (p : String → Bool) (f : String → String) (es : List Tree.Fading) (now : Int) (T U : Tree.Tables) :
    "条件{p}を満たす名前の場所のそれぞれが、{U}で見つけるものが、名前を{f}で戻したテーブルの{T}での内容から、{es}の消えうる行（時点{now}）のいくつかを除いたものである"
  note "失われる行は、場所ごとに違ってよい。エラーは、もとのテーブルのエラーと同じ。" := Tree.Found p f es now T U

/-! ## Names of variables -/

reading_names Flowtract.Translate.step_metadata_once : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "t" => "情報の入力テーブル", "n" => "一つ目のノード", "m" => "もう一つのノード"
reading_names Flowtract.Translate.step_versions : "sha" => "ハッシュ関数", "format" => "出力の形式", "toFile" => "ファイル出力の指定", "v" => "過去の版の名前"
reading_names Flowtract.GoogleSql.Tree.current_version : "n" => "テーブルの名前", "e" => "時点の式"
reading_names Flowtract.GoogleSql.Tree.read_times : "sql" => "解析したSQL", "m" => "解析器の答え", "l" => "時点の定数", "t" => "定数の書かれ方"

end Flowtract.Words
