import Flowtract.Words.Conversion
import Flowtract.GoogleSql.Tree.Script.Fading
import Flowtract.Translate.Losses
import Flowtract.GoogleSql.Tree.Kept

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
reading_phrase tablePlaces (n : String) : "解析器のカタログで、テーブル{n}を登録する場所の一覧（名前がその形でなければ値なし）"
  note "引用符の書き方ごとに 1 つずつある。" := Analyzer.placesOf? n

/-! ## Tables at an earlier point in time -/

reading_phrase pastMarkWords : "過去の版の名前の印 @past" := Tree.pastMark
reading_phrase pastBeforeMark (cs : List Char) : "文字の並び{cs}の、最初の印 @past より前の部分（印が無ければ全体）" := Tree.beforeMark cs
reading_phrase pastCurrent (n : String) : "過去の版の名前{n}の、もとのテーブルの名前" note "過去の版の名前でなければ、その名前のまま。" := Tree.current n
reading_phrase pastMomentOf (e : Tree.Expr) : "{e}が、値の決まる文字列か TIMESTAMP の定数のときの、1970-01-01 00:00:00 UTC からのマイクロ秒（そうでなければ値なし）" := Tree.momentOf e
reading_phrase pastVersionName (n : String) (e : Tree.Expr) : "テーブル{n}の、{e}の表す時点の版の名前"
  note "名前に @past が付く。時点が、値の決まる文字列か TIMESTAMP の定数なら、時点も名前に入る。" := Tree.versionName n e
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
reading_phrase pcNamedRuns (x : Core.Stage) : "{x}の 1 回の実行で送りうる、問い合わせとノードの名前の組の並びの一覧" := Translate.namedRuns x
reading_phrase pcReaders (r : Core.Rel → List String) (n : String) (x : Core.Stage) :
    "{x}の 1 回の実行で{n}を読む文の数の最大（問い合わせが読むテーブル：{r}）" := Translate.readers r n x
reading_phrase pcWrittenIn (n : String) (es : Core.Stages) : "{es}のうち、{n}が書かれている文の数" := Translate.writtenIn n es
reading_phrase pcReadIn (n : String) (vs : Core.Views) (es : Core.Stages) : "{es}の 1 回の実行で{n}を読む文の数（それまでのビュー：{vs}）" := Translate.readIn n vs es
reading_phrase pcOneMoment (es : Core.Stages) (n : String) : "過去の版の名前{n}が、{es}の 1 回の実行の中で、ただ 1 つの時点を指すかどうか"
  note "時点が名前に入っているか、書かれている文も、それを読む文も、1 つだけのとき。" := Translate.oneMoment es n
reading_phrase pcVersionColumns (ts : List Schema.Table) (n : String) :
    "宣言{ts}で、過去の版{n}の列の名前、型、順序が、もとのテーブルと同じかどうか" := Translate.versionColumns ts n
reading_phrase pcVersionOfView (es : Core.Stages) (n : String) : "過去の版{n}が、{es}の中の論理ビューかマテリアライズドビューの版かどうか" := Translate.versionOfView es n
reading_phrase pcPastFault (ts : List Schema.Table) (ns : List (String × List (String × SqlType) × Core.Stage)) :
    "入力テーブル{ts}とノード{ns}のパイプラインの、過去の版の読み方を断る理由と、そのノード（断らなければ値なし）" := Translate.pastFault? ts ns

reading_phrase pcUsesTable (rs vs ls : List String) (t : String) : "{rs}を読み、過去の版{vs}を挙げ、{ls}を書くノードの文が、テーブル{t}を名前で挙げるかどうか"
  note "過去の版は、もとのテーブルを読むか、書くノードの文が挙げるときに数える。" := Translate.usesTable rs vs ls t
reading_phrase pcNodeUses (n : Translate.CoreNode) (t : String) : "ノード{n}の文が、テーブルか過去の版{t}を名前で挙げるかどうか" := n.uses t
reading_phrase pcDoneUses (d : Translate.Done) (t : String) : "{d}の文が、テーブルか過去の版{t}を名前で挙げるかどうか" := d.uses t
reading_phrase pcNodeVersions (d : Translate.Delivered) (n : Translate.CoreNode) : "ノード{n}の文が挙げる過去の版のうち、{d}の入力テーブルであるもの" := d.versionsOf n
reading_phrase pcLeftTables (n : String) (s : Tree.Stage) : "ノード{n}の処理{s}が、自分の名前のほかに残すテーブル" := Translate.leftTables n s

/-! ## Expirations set by the statements of an operation -/

reading_phrase pcScopeFading (s : Tree.Scope) : "{s}までの文が分割の期限を設定したテーブルと、その写し" note "どの行も、いつ消えてもよいものとして扱う。" := s.fading
reading_phrase pcFadingExpiry (fs : List String) (t : String) (e : Schema.Expiry) : "テーブル{t}の期限（文が分割の期限を設定した{fs}にあれば、どの行も消えうるもの、ほかは{e}）" := Translate.fadingExpiry fs t e
reading_phrase pcFadingNode (fs : List String) (n : Adapter.RawNode) : "{n}のテーブルが{fs}にあれば、どの行も消えうる期限を持つとしたもの" := Translate.fadingNode fs n
reading_phrase pcOperationCommands (ages : List Schema.Table) (n : Adapter.RawNode) (ts : List Schema.Table) (fs : List String) (cs : List Tree.Command) :
    "操作{n}の文の並び{cs}に、依存先{ts}のうち期限のあるものと、文が分割の期限を設定した{fs}と、期限つきの宣言{ages}のうち文が作るものの、消えうる行が欠けていてもよいことを書き加えたもの"
  note "どれも無ければ、同じ並び。" := Translate.operationCommands ages n ts fs cs
reading_phrase pcInputAges (i : Translate.StepInput) : "{i}のスキーマの宣言のうち、行が期限で消えるもの" := i.ages
reading_phrase pcAgesOf (ts : List Schema.Table) : "宣言{ts}のうち、行が期限で消えるもの" := Translate.agesOf ts
reading_phrase pcDeclaredExpiry (ages : List Schema.Table) (t : String) : "期限つきの宣言{ages}が言う、テーブル{t}の期限"
  note "当たる宣言がワイルドカードテーブルのものか、2 つ以上あれば、どの行も消えうる。無ければ、消えない。" := Translate.declaredExpiry ages t
reading_phrase pcCopiedAges (ages : List Schema.Table) (s : Tree.Scope) : "{s}の、LIKE、COPY、CLONE の元になったテーブルのうち、期限つきの宣言{ages}が当たるもの" := Translate.copiedAges ages s
reading_phrase pcAged (ages : List Schema.Table) (t : Schema.Table) : "入力テーブル{t}に、期限つきの宣言{ages}のうち、同じ行を含みうるほかの宣言の期限も及ぼしたもの" := Translate.aged ages t
reading_phrase pcAging (i : Translate.StepInput) (ts : List Schema.Table) : "{i}の期限つきの宣言が当たるテーブルが{ts}にあれば、その期限か、どの行も消えうるという期限を持つ"
  note "同じ名前のテーブルと、ワイルドカードテーブルの名前で、含むか含まれるテーブルについて言う。" := Translate.Aging i ts
reading_phrase pcInherited (ts : List Schema.Table) (t : Schema.Table) : "作り直したテーブル{t}に、{ts}にある同じ名前のテーブルの期限を持たせたもの" := Translate.inherited ts t
reading_phrase pcKeeping (ts : List Schema.Table) (t : Schema.Table) : "{ts}に、同じ名前のテーブルがあって、入力テーブル{t}の期限か、どの行も消えうるという期限を持つ" := Translate.Keeping ts t

/-! ## One table at more than one point in time -/

reading_phrase pcHeldBy (names : List String) (n : String) : "内容の名前{n}の、もとのテーブルの名前（{names}のうち、処理の後の内容の名前がこれであるものか、過去の版の印を除いた名前）" := Translate.heldBy names n
reading_phrase pcViewsAfter (vs : Core.Views) (es : Core.Stages) : "{vs}と、処理の並び{es}が作るビューとの、開いた定義" := Translate.viewsAfter vs es
reading_phrase pcFoldsDropped (q : Rel) : "{q}のどこかで、失敗しうる集約関数か窓関数か外部の表関数が、行を落としうるか、サブクエリの値か一部の行だけからの値を足す計画の上に立つか、行を除く指定か範囲の付いた呼び出しであること"
  note "行を落としうるのは、サブクエリの中を含めて、条件、結合、DISTINCT、LIMIT、行ごとの表関数のある計画。" := Core.Rel.foldsDropped q
reading_phrase pcMayLoseRows (q : Rel) : "{q}の演算が、入力の行か行の組を落としうるか、相手の無い側を NULL で埋めうるか、サブクエリの値か、グループか区画の一部の行だけからの値を足す"
  note "条件、結合、UNNEST との結合、DISTINCT、LIMIT、サブクエリ、行を除く指定か範囲の付いた集約関数と窓関数、行ごとの表関数、UNION DISTINCT の再帰。" := Core.Rel.Loses q
reading_phrase pcFailsOnSome (q : Rel) : "{q}の演算が、引数の行の並びによっては失敗する、集約関数か窓関数か外部の表関数を計算する" := Core.Rel.FailsOnSome q
reading_phrase pcCallNarrows (q : Rel) : "{q}の演算が、行を除く指定（DISTINCT など）か範囲（ROWS、RANGE）の付いた、行の並びによっては失敗する集約関数か窓関数を計算する" := Core.Rel.CallNarrows q
reading_phrase pcKeeps (q : Rel) (w : Core.World) (db : Core.Database) (ch : Core.Choice) (s : Core.Site) (out : Core.Cells) : "{q}の演算が、外部の答え {w}、テーブル {db}、選択 {ch}、場所 {s}、外側の行 {out} のとき、入力の行、行の組、値のすべてを上に渡す" := Core.Rel.Keeps w db ch s out q
reading_phrase pcAggNarrows (a : Core.AggFn) : "集約関数の呼び出し {a} が、グループの行の一部だけを計算に使いうる" := Core.AggFn.Narrows a
reading_phrase pcWinNarrows (f : Core.WinFn) : "窓関数の呼び出し {f} が、区画のどの行でも、区画の行の一部だけを計算に使いうる" := Core.WinFn.Narrows f
reading_phrase pcWinPartial (f : Core.WinFn) : "窓関数の呼び出し {f} の値が、区画のある行について、区画の行の一部だけから計算されうる" := Core.WinFn.Partial f
reading_phrase pcUncounted (q : Rel) : "{q}で、形式モデルの数えない、集約関数か窓関数か外部の表関数の失敗が考えられる"
  note "行を落としうるか、サブクエリの値か一部の行だけからの値を足す演算の上に、失敗することのある関数が立つとき。または、その呼び出しに、行を除く指定（DISTINCT、HAVING MAX など）か範囲が付いているとき。" := Core.Rel.Uncounted q
reading_phrase pcDroppedPremise : "落とす行の上での集約の失敗について、外部で確認する前提の文"
  note "BigQuery が、関数に渡らない行、行の組、値だけから生じる、集約関数や窓関数や外部の表関数の失敗を報告しないこと。そのような実行のしかたを挙げる文書もソースも無く、起こらないと述べるページも無い。" := Translate.droppedPremise
reading_phrase pcMomentsOf (names : List String) (vs : Core.Views) (q : Rel) : "問い合わせ{q}が、ビュー{vs}を通して 2 つ以上の時点で読むテーブル（無ければ値なし、名前の一覧：{names}）" := Translate.momentsOf names vs q
reading_phrase pcMomentsIn (names : List String) (vs : Core.Views) (es : Core.Stages) : "処理の並び{es}のうち、ビュー（{vs}から始める）を通して、同じテーブルを 2 つ以上の時点で読む最初のノードと、そのテーブル（無ければ値なし、名前の一覧：{names}）" := Translate.momentsIn names vs es

reading_phrase pcLastingPlan (sha : ByteArray → String) (desk : String → Translate.Desk) (D : Tree.Decls) (ts : List Schema.Table) (n : Adapter.RawNode) (s : Translate.Start) (texts : List String) :
    "ビュー{n}の送るジョブ{texts}を、どのテーブルにも期限が無いものとして読んだ、問い合わせの計画か、まだ要る要求（読めなければ止まる理由、識別値の計算：{sha}、読み取りの材料：{desk}、宣言：{D}、依存先のテーブル：{ts}、前もって分かっている名前：{s}）" := Translate.lastingPlan sha desk D ts n s texts

/-! ## Script.Lossy — tables that lose rows by age -/

reading_phrase sxStmtLossy (es : List Tree.Fading) (s : Tree.Stmt) : "問い合わせ文{s}の中で、{es}のテーブルを読む走査のそれぞれを、消えうる行が欠けていてもよいものに替えたもの"
  note "テーブルが 1 つも無ければ、同じ文。同じテーブルを 2 か所で読めば、欠ける行はそれぞれで違ってよい。" := Tree.Stmt.lossy es s
reading_phrase sxDmlLossy (es : List Tree.Fading) (d : Tree.Dml) : "行を変える文{d}の式と走査で、{es}のテーブルを読む走査のそれぞれを、消えうる行が欠けていてもよいものに替えたもの" := Tree.Dml.lossy es d
reading_phrase sxCommandLossy (es : List Tree.Fading) (c : Tree.Command) : "スクリプトの文{c}の中で、{es}のテーブルを読む走査のそれぞれを、消えうる行が欠けていてもよいものに替えたもの"
  note "文が行を変える対象のテーブルは替えない。" := Tree.Command.lossy es c
reading_phrase sxUnitPart (u : Schema.PartitionUnit) : "分割の単位{u}" := Tree.unitPart u
reading_phrase sxFadingOf (n : String) (cs : List (String × Tree.Ty)) (e : Schema.Expiry) : "列が{cs}のテーブル{n}の、期限{e}で消えうる行（消えなければ値なし）"
  note "分割の列が無いか、日付か時刻の列でなければ、どの行も消えうる。" := Tree.Fading.of n cs e
reading_phrase sxFadingGone (f : Tree.Fading) (cs : List Tree.Col) (now : Int) (r : Tree.Asn) : "時点{now}に始まる文から見て、列{cs}の行{r}が、{f}で消えていてよい" := Tree.Fading.Gone f cs now r
reading_phrase sxFadingShown (f : Tree.Fading) (cs : List Tree.Col) (r : Tree.Asn) : "列{cs}の行{r}が、{f}の分割の列に、値（NULL でもよい）を持つ" := Tree.Fading.Shown f cs r
reading_phrase sxFadingTest (f : Tree.Fading) (cs : List Tree.Col) (b : Bool) : "列{cs}の行が、{f}で消えてはならないとき{b}、ほかのときは TRUE か FALSE のどちらにもなりうる条件" := Tree.Fading.test f cs b
reading_phrase sxScanLoseRows (f : Tree.Fading) (cs : List Tree.Col) (s : Tree.Scan) : "{s}の行から、{f}で消えうる行のいくつかが欠けていてもよい走査（テーブルの列：{cs}）" := Tree.Scan.loseRows f cs s
reading_phrase sxStmtLoseRows (e : Schema.Expiry) (s : Tree.Stmt) : "{s}の結果から、期限{e}で消えうる行のいくつかが欠けていてもよい問い合わせ文" := Tree.Stmt.loseRows e s
reading_phrase sxTargetFading (e : Schema.Expiry) (t : Tree.Target) : "{t}の、期限{e}で消えうる行（消えなければ値なし）" := Tree.Target.fading e t
reading_phrase sxTargetLoseRows (t : Tree.Target) (f : Tree.Fading) : "{t}から、{f}で消えうる行のどれを消してもよい DELETE の文" := Tree.Target.loseRows t f
reading_phrase sxCommandLeaves (n : String) (before : Option Tree.Target) (c : Tree.Command) : "文{c}の後のテーブル{n}とその列（文の前は{before}、無ければ値なし）" := Tree.Command.leaves n before c
reading_noun sxKnown : "スクリプトの途中で分かっていること" note "どのテーブルが、どの列で在ると分かっているか、どのテーブルをスクリプトが変えたか、前から在るか。" := Tree.Known
reading_phrase sxAddedFirst (ns : List String) (age : String → Schema.Expiry) (T : String → Option Tree.Target) : "テーブル{ns}のうち、最初の文の前に在ると分かっているもの{T}の、期限{age}で消えうる行" := Tree.addedFirst ns age T
reading_phrase sxPlannedOf (ws ns : List String) (age : String → Schema.Expiry) (os : List Tree.Fading) (k : Tree.Known) (cs : List Tree.Command) :
    "文の並び{cs}で、{ws}のテーブルを変える文を写しを変える文にし、{ns}のテーブルと{os}の行が消えることを書き加えたもの（期限：{age}、最初の文の前に分かっていること：{k}）"
  note "テーブルを読む走査では、消えうる行が欠けていてもよい。スクリプトのテーブルが在る間は、最初の文の前と文のそれぞれの後に、消えうる行のどれを消してもよい DELETE を挟む。" := Tree.plannedOf ws ns age os k cs
reading_phrase sxCoin : "評価するたびに TRUE か FALSE のどちらにもなりうる条件（RAND() < 0.5）" := Tree.coin

reading_phrase pcScriptExpires (w : Translate.Script) : "{w}の対象の、期限で消えうる行" := w.expires
reading_phrase pcScriptThere (w : Translate.Script) : "{w}の最初の文の前の対象とその列（前に在ると分かっていなければ値なし）" := w.there
reading_phrase pcScriptCommands (w : Translate.Script) (t : Translate.Desk) (s : Tree.Scope) (cs : List Tree.Command) : "{w}の文の並び{cs}に、初めと終わり（見える範囲：{s}）のキーの確認と、対象と{t}の依存先のテーブルの行が期限で消えることを書き加えたもの"
  note "プロジェクトのほかの要素も書くテーブルの行を変える文は、その時点の行の写しを変えるものにする。期限のあるテーブルを読む走査は、対象を読むものも、消えうる行が欠けていてもよい。対象か、このスクリプトだけが変える宣言されたテーブルに期限があれば、最初の文の前と文のそれぞれの後に、消えうる行のどれを消してもよい DELETE も挟む。期限も確認も無ければ、文の並びのまま。" := w.commands t s cs
reading_phrase pcTableOf (n : Adapter.RawNode) (cs : List (String × Tree.Ty)) : "{n}のテーブル（列：{cs}）" := Translate.tableOf n cs
reading_phrase pcExpiring (ts : List Schema.Table) : "{ts}のうち、古い分割の行が期限で消えるテーブルと、消えうる行" := Translate.expiring ts
reading_phrase pcLoses (n : Adapter.RawNode) (ts : List Schema.Table) : "{n}が作るテーブルか、{ts}のどれかの行が期限で消えるかどうか" := Translate.loses n ts
reading_phrase pcLosing (n : Adapter.RawNode) (ts : List Schema.Table) (s : Tree.Stmt) : "{n}の問い合わせ文{s}に、期限で行が消えることを書き加えたもの（読めるテーブル：{ts}）"
  note "期限のあるテーブルを読む走査では、消えうる行が欠けていてもよい。ノードが自分のテーブルに期限を設定するなら、結果からも、消えうる行が欠けていてもよい。" := Translate.losing n ts s
reading_phrase pcNodeTable (n : Adapter.RawNode) (cs : List (String × SqlType)) : "{n}の出力を、それを読む文の解析のために宣言した表（列：{cs}）" := Translate.nodeTable n cs

reading_noun expiryNoun : "期限で消えうる行" := Schema.Expiry
reading_phrase expiryNever : "どの行も消えない" := Schema.Expiry.never
reading_phrase expiryAnyRow : "どの行も消えうる" := Schema.Expiry.anyRow
reading_phrase expiryPartitions (c : String) (u : Schema.PartitionUnit) (n : Nat) : "列{c}を{u}で区切った分割の行が、分割の始まりから{n}ミリ秒を過ぎると消えうる" := Schema.Expiry.partitions c u n
reading_phrase expiryLoses (e : Schema.Expiry) : "{e}のうちに、消えうる行があるかどうか" := e.loses
reading_phrase expiryDaysMs (s : String) : "書かれた日数{s}をミリ秒にしたもの（読めなければ値なし）" := Schema.daysMs? s
reading_phrase expiryOfDays (p : Option (String × Schema.PartitionUnit)) (d : Option String) : "分割{p}と、書かれた日数{d}から、消えうる行"
  note "どちらかが分からなければ、どの行も消えうる。" := Schema.Expiry.ofDays p d
reading_noun partitionUnitNoun : "分割の単位" := Schema.PartitionUnit
reading_phrase partitionUnitHour : "時" := Schema.PartitionUnit.hour
reading_phrase partitionUnitDay : "日" := Schema.PartitionUnit.day
reading_phrase partitionUnitMonth : "月" := Schema.PartitionUnit.month
reading_phrase partitionUnitYear : "年" := Schema.PartitionUnit.year
reading_phrase partitionUnitName (u : Schema.PartitionUnit) : "分割の単位{u}の、BigQuery での名前" := u.name
reading_phrase partitionUnitOfName (s : String) : "名前{s}の分割の単位（知らない名前なら値なし）" := Schema.PartitionUnit.ofName? s
reading_phrase rawNodeExpires (n : Adapter.RawNode) : "{n}が、自分のテーブルに設定する期限で、どの行が消えうるか" := n.expires
reading_phrase definitionExpires (d : Adapter.Definition) : "{d}が設定する期限で、どの行が消えうるか" := d.expires
reading_phrase tableExpiryPremiseText : "テーブルの期限について、外で確認する事実の文" := Adapter.tableExpiryPremise
reading_phrase partitionExpiryPremiseText : "分割の期限について、外で確認する事実の文" := Adapter.partitionExpiryPremise
reading_phrase dbtGrantPremises (e : Adapter.Json) : "dbt の要素{e}の grants のために dbt が送る GRANT について、外で確認する事実（役割、相手、対象を挙げる）" := Adapter.Dbt.grantPremises e
reading_phrase dbtGranteePlain (s : String) : "grants の相手の文字列{s}に、引用符も逆斜線も制御文字も無いかどうか" := Adapter.Dbt.granteePlain s
reading_phrase dbtGranteesOf (v : Adapter.Json) : "grants の 1 つの役割に書かれた値{v}が挙げる相手の一覧（読めなければ値なし）" := Adapter.Dbt.granteesOf v
reading_phrase dbtGrantsOf (e : Adapter.Json) : "dbt の要素{e}の grants の、役割と値の組の一覧" := Adapter.Dbt.grantsOf e
reading_phrase dbtGrantKind (e : Adapter.Json) : "dbt の要素{e}の grants のために送る GRANT の、対象の種類" := Adapter.Dbt.grantKind e
reading_phrase dbtColumnDocsPremises (e : Adapter.Json) : "dbt が要素{e}の列の説明とポリシータグを書き込むことについて、外で確認する事実" := Adapter.Dbt.columnDocsPremises e
reading_phrase dbtGrantProblems (e : Adapter.Json) : "dbt の要素{e}の grants のうち、断るもの（読めない値、受け付けない役割、文書が挙げない対象の種類）" := Adapter.Dbt.grantProblems e
reading_phrase dbtExpiryProblems (e : Adapter.Json) : "dbt のモデル{e}の partition_expiration_days の値のうち、断るもの（0 より大きい数でないものと、日付か時刻で分割しないテーブルのもの）" := Adapter.Dbt.expiryProblems e
reading_phrase dataformExpirationDays (t : Adapter.Json) : "Dataform のテーブル{t}を作る文に書かれる、分割の期限の日数の並び" := Adapter.Dataform.expirationDays t
reading_phrase dataformExpiryOf (t : Adapter.Json) : "Dataform のテーブル{t}を作る文が設定する期限で、どの行が消えうるか" := Adapter.Dataform.expiryOf t
reading_phrase dataformPartitionBy (s : String) : "分割の式{s}が分割に使う列の名前と、時刻の単位（決まった形で読めなければ値なし）" := Adapter.Dataform.partitionBy? s
reading_phrase dbtExpirationDays (e : Adapter.Json) : "dbt の要素{e}の設定に書かれた、分割の期限の日数の並び" := Adapter.Dbt.expirationDays e
reading_phrase dbtFieldsRead (c : Bool) (e : Adapter.Json) : "dbt の要素{e}の設定を照らすキーの表（知らないキーを受け入れるか：{c}）" := Adapter.Dbt.fieldsRead c e
reading_phrase dbtExpiryOf (e : Adapter.Json) : "dbt のモデル{e}に設定する期限で、どの行が消えうるか" := Adapter.Dbt.expiryOf e
reading_names Flowtract.GoogleSql.Tree.Scan.loseRows_ok : "D" => "解析木の宣言", "w" => "実行の世界", "node" => "ノード名", "x" => "評価の場所", "o" => "外側の行", "f" => "消えうる行の規則", "cols" => "テーブルの列", "s" => "元の走査", "rows" => "結果の行の並び", "all" => "元の行の並び", "kept" => "残った行の並び"
reading_names Flowtract.Translate.ages_free : "D" => "解析木の宣言", "cs" => "契約の一覧"
reading_names Flowtract.Translate.expiring_full : "t" => "期限付きテーブル", "f" => "消えうる行の規則", "rows" => "テーブルの行"
reading_names Flowtract.Translate.Script.commands_same : "w" => "スクリプト", "t" => "依存先", "s" => "末尾の見える範囲", "cs" => "文の並び"
reading_names Flowtract.Translate.losing_same : "n" => "ノード", "tables" => "依存先テーブル", "s" => "問い合わせ文"
reading_names Flowtract.GoogleSql.Tree.Target.lose_some : "D" => "解析木の宣言", "w" => "実行の世界", "node" => "ノード名", "x" => "評価の場所", "f" => "消えうる行の規則", "t" => "期限付きテーブル", "ts" => "文の前の行", "ks" => "残る行", "kept" => "残る行の値", "rows" => "文の後の行"

reading_noun agRule : "分割と期限" note "テーブルを分ける列と、分ける単位と、分割の始まりから消えうるようになるまでの長さ。" := Tree.Aging
reading_phrase agAt (a : Tree.Aging) : "{a}の、分割の列の位置（先頭が 0）" := a.at
reading_phrase agName (a : Tree.Aging) : "{a}の、分割の列の名前" := a.name
reading_phrase agType (a : Tree.Aging) : "{a}の、分割の列の型" := a.type
reading_phrase agUnit (a : Tree.Aging) : "{a}の、分ける単位" := a.unit
reading_phrase agKept (a : Tree.Aging) : "{a}の、期限の長さ（マイクロ秒）" := a.kept
reading_phrase agStays (a : Tree.Aging) (now : Int) (v : Value) : "時点{now}に始まる文が読むときに、分割の列の値が{v}の行が、{a}で消えているはずのないかどうか"
  note "分割の始まりに期限を足した時点が、文の始まりの 24 時間後より後のとき。NULL の分割と、日付で分けられない範囲の分割は、消えうるとする。" := a.stays now v
reading_phrase agFits (a : Tree.Aging) : "{a}で、消えうる行を決められるかどうか" note "列が DATE、DATETIME、TIMESTAMP で、単位が時、日、月、年のとき。" := a.fits
reading_phrase agFree (D : Tree.Decls) : "{D}が、期限の判定に使う組み込み関数の名前に、外部処理を宣言していない" := Tree.Aging.Free D
reading_phrase agTimed (v : Value) : "{v}が、DATE、DATETIME、TIMESTAMP のどれかの値である" := Tree.Aging.Timed v
reading_phrase agLoose (k : Nat) : "列{k}の乱数が 0.5 より小さいことを表す式" := Tree.Aging.loose k
reading_phrase agAsked (a : Tree.Aging) (i k : Nat) : "分割の列が列{i}、乱数の列が列{k}からの 3 つのときの、{a}で消えない行に限って必ず TRUE になる式" := a.asked i k
reading_phrase agDrawn (q : Rel) : "{q}の行ごとに、決まらない乱数を 1 列足す問い合わせ" := Tree.Aging.drawn q
reading_phrase agSurvivors (a : Tree.Aging) (i k : Nat) (q : Rel) : "{q}の行のうち、{a}で消えずに読まれる行の問い合わせ（分割の列は列{i}、列の数は{k}）" := a.survivors i k q
reading_phrase agInner (ch : Choice) : "{ch}のうち、期限のあるテーブルそのものを読むところの分" := Tree.Aging.inner ch
reading_phrase agPlace (s : Site) : "{s}の中で、期限のあるテーブルそのものを読む場所" := Tree.Aging.place s
reading_names Flowtract.GoogleSql.Tree.Aging.survivors_mem : "w" => "実行の世界", "db" => "データベース", "ch" => "エンジンの選択", "s" => "場所", "o" => "外側の行", "a" => "分割の期限", "i" => "分割の列の位置", "k" => "列の数", "q" => "読む問い合わせ", "r" => "行", "v" => "分割の列の値"
reading_names Flowtract.GoogleSql.Tree.Aging.survivors_from : "w" => "実行の世界", "db" => "データベース", "ch" => "エンジンの選択", "s" => "場所", "o" => "外側の行", "a" => "分割の期限", "i" => "分割の列の位置", "k" => "列の数", "q" => "読む問い合わせ", "r" => "読まれた行"
reading_names Flowtract.GoogleSql.Tree.Aging.survivors_risks : "w" => "実行の世界", "db" => "データベース", "ch" => "エンジンの選択", "s" => "場所", "D" => "宣言", "a" => "分割の期限", "i" => "分割の列の位置", "k" => "列の数", "q" => "読む問い合わせ", "out" => "外側の行"
reading_names Flowtract.GoogleSql.Tree.Aging.stays_day : "a" => "分割の期限", "n" => "期限の日数", "c" => "文の時点", "d" => "分割の日"
reading_names Flowtract.GoogleSql.Tree.Aging.stays_before : "a" => "分割の期限", "early" => "前の時点", "late" => "後の時点", "v" => "分割の列の値"
reading_noun fdRule : "行を失うテーブル" note "名前と、値を持つ列の位置と、分割と期限。分割と期限が分からなければ、どの行も消えうる。" := Tree.Fading
reading_phrase fdTable (f : Tree.Fading) : "{f}の名前" := f.table
reading_phrase fdPlaces (f : Tree.Fading) : "{f}の、値を持つ列の位置" := f.places
reading_phrase fdAging (f : Tree.Fading) : "{f}の分割と期限（分からなければ値なし）" := f.aging
reading_phrase fdMay (f : Tree.Fading) (now : Int) (r : Nat → Option Value) : "時点{now}に始まる文が読むときに、{f}の行{r}が、期限で消えていてよい" := f.May now r
reading_phrase fdFull (f : Tree.Fading) (t : List (Nat → Option Value)) : "{t}のどの行も、{f}の値を持つ列のすべてに、そしてそれだけに、値を持つ" := f.Full t
reading_phrase fdLosses (es : List Tree.Fading) : "{es}のテーブルを読む走査のそれぞれを、消えうる行が欠けていてもよいものに替えること" := Tree.losses es
reading_phrase fdFound (p : String → Bool) (f : String → String) (es : List Tree.Fading) (now : Int) (T U : Tree.Tables) :
    "条件{p}を満たす名前の場所のそれぞれが、{U}で見つけるものが、名前を{f}で戻したテーブルの{T}での内容から、{es}の消えうる行（時点{now}）のいくつかを除いたものである"
  note "失われる行は、場所ごとに違ってよい。エラーは、もとのテーブルのエラーと同じ。" := Tree.Found p f es now T U

/-! ## Names of variables -/

reading_names Flowtract.Adapter.Dbt.expiry_carried : "c" => "作成のコンパイル結果", "i" => "増分実行のコンパイル結果", "f" => "全件更新のコンパイル結果", "m" => "マニフェスト", "kv" => "識別名つきの要素", "n" => "読み取ったノード", "s" => "対応外の種別の名前"
reading_names Flowtract.Adapter.Dataform.expiry_carried : "j" => "文書", "t" => "テーブルの要素", "n" => "読み取ったノード"
reading_names Flowtract.Translate.aged_lost : "ages" => "期限のある宣言", "t" => "入力テーブル", "cols" => "列の並び", "now" => "文の始まり", "rows" => "行の並び", "left" => "残った行"
reading_names Flowtract.Translate.step_inputs_declared : "sha" => "ハッシュの計算", "i" => "渡された入力", "format" => "出力の形式", "toFile" => "ファイル出力", "d" => "渡された変換", "declared" => "宣言の一覧", "t" => "入力テーブル"
reading_names Flowtract.Adapter.Dataform.resting_expiry_refused : "j" => "文書", "t" => "テーブルの要素", "n" => "読み取ったノード", "x" => "理由"
reading_names Flowtract.Translate.step_ages_beside : "sha" => "SHA-256の計算", "i" => "シェルの入力", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "d" => "渡された変換", "f" => "固定したもの", "ds" => "記述子", "done" => "読み終えたノード",
  "e" => "見ているノード", "w" => "作り直すテーブル", "t" => "依存先のテーブル"
reading_names Flowtract.Translate.step_ages : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "ds" => "メッセージの型の表", "cs" => "契約の一覧", "raw" => "成果物のノード", "snap" => "読んだ結果の写し取り", "tables" => "依存先テーブル", "t" => "依存先テーブルの一つ"
reading_names Flowtract.Translate.step_moments : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "pre" => "前の処理の並び", "post" => "後の処理の並び", "x" => "ノードの処理", "q" => "文の問い合わせ", "a" => "過去の版の名前", "b" => "内容の名前"
reading_names Flowtract.Translate.step_versions : "sha" => "ハッシュ関数", "format" => "出力の形式", "toFile" => "ファイル出力の指定", "v" => "過去の版の名前"
reading_names Flowtract.GoogleSql.Tree.current_version : "n" => "テーブルの名前", "e" => "時点の式"
reading_names Flowtract.GoogleSql.Tree.read_times : "sql" => "解析したSQL", "m" => "解析器の答え", "l" => "時点の定数", "t" => "定数の書かれ方"

end Flowtract.Words
