import Flowtract.Words.Conversion
import Flowtract.Translate.StepSound
import Flowtract.Verify.EndToEnd
import Flowtract.Verify.Refutation
import Flowtract.Verify.Render

/-!
# Words for pipelines whose tables keep their content between the runs, and for what is checked about them

What `Flowtract.Words.Goals`, `Flowtract.Words.Verify` and `Flowtract.Words.Conversion` leave without words: the cases of a
run, the goals over all cases, the premises a run states itself, where the statements of a script come from, the trees the kernel
compares, and the texts of a report. Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words


/-! ## Where the statements of a node come from (`Translate.Step`, `Translate.StepSound`) -/

reading_phrase pcNameFault (ns : List String) : "出力の列の名前{ns}を断る理由（断らなければ値なし）"
  note "断るのは、名前の無い列、解析器が付けた名前（$ で始まる）、BigQuery が列の名前に使わせない文字を含むか 300 文字を超える名前、BigQuery が予約している語で始まる名前、重複（大文字と小文字は区別しない。É と é のような、ASCII の外の文字も含む）。" := Translate.nameFault? ns
reading_phrase pcColumnFault (cs : List (String × SqlType)) : "名前と型の並び{cs}を、出力の列として断る理由（断らなければ値なし）"
  note "名前の決まりに反する列と、BigQuery のテーブルに保存できない型の列を断る。" := Translate.columnFault? cs
reading_noun pcScript : "変換するスクリプト"
  note "1 つのノードが 1 回の実行で送るジョブの文字列と、それを読むのに要るもの。実行の種類、最初の文から見える範囲、前もって分かっていること、書いてよいほかのテーブル、対象の最後の内容の名前。" := Translate.Script
reading_phrase pcScriptPath (w : Translate.Script) : "{w}の実行の種類" := w.path
reading_phrase pcScriptTexts (w : Translate.Script) : "{w}のジョブの文字列" := w.texts
reading_phrase pcScriptBefore (w : Translate.Script) : "{w}の最初の文から見える範囲" := w.before
reading_phrase pcScriptStart (w : Translate.Script) : "{w}の前もって分かっていること" := w.start
reading_phrase pcScriptHelpers (w : Translate.Script) : "{w}の書いてよいほかのテーブル" note "ツールが途中で使う作業用のテーブル。" := w.helpers
reading_phrase pcScriptFirst (w : Translate.Script) : "{w}の最初の文の前に置く、外部キーの確認" := w.first
reading_phrase pcScriptLate (w : Translate.Script) : "{w}の最後の文の後に行を確かめる、ほかの要素が宣言するキー" := w.late
reading_phrase pcRawLate (n : Adapter.RawNode) : "プロジェクトのほかの要素が、{n}の文の書くテーブルに宣言するキー" := n.late
reading_phrase pcRawLateOn (n : Adapter.RawNode) (ws : List String) : "{n}と、ほかに書く{ws}のテーブルに、プロジェクトのほかの要素が宣言するキー" := n.lateOn ws
reading_phrase pcRawKnownFirst (n : Adapter.RawNode) : "{n}の最初の文の前から在るかもしれないキー" := n.knownFirst
reading_phrase pcScriptFinal (w : Translate.Script) : "{w}の対象の最後の内容の名前" := w.final
reading_phrase pcScriptDynamic (w : Translate.Script) : "{w}の更新の文が EXECUTE IMMEDIATE で実行されるときに読む、途中のテーブル（そうでなければ値なし）" := w.dynamic
reading_phrase pcScriptOwn (w : Translate.Script) : "{w}の、作成の後のテーブル（作成そのもののスクリプトなら値なし）" := w.own
reading_phrase pcScriptStaged (w : Translate.Script) : "{w}で、ツールが既存のテーブルと列を比べる途中のテーブルの名前と、型も比べるかどうかの組（比べなければ値なし）" := w.staged
reading_phrase pcScriptMk (p : String) (ts : List String) (b : Tree.Scope) (s : Tree.Names) (hs : List String) (f : String) (e : Schema.Expiry) (l : Option Tree.Target) (d : Option String)
    (own : Option Tree.ScopeTable) (st : Option (String × Bool)) (lay : List Adapter.LayoutColumn) (k : Option Nat) (src : Option String) :
    "実行の種類：{p}、ジョブの文字列：{ts}、最初の文から見える範囲：{b}、前もって分かっていること：{s}、書いてよいほかのテーブル：{hs}、対象の最後の内容の名前：{f}、対象の期限で消えうる行：{e}、最初の文の前の対象：{l}、EXECUTE IMMEDIATE の文が読むテーブル：{d}、作成の後のテーブル：{own}、列を比べる途中のテーブル：{st}、分割とクラスタ化の句が挙げる列：{lay}、対象の列を読むまでのジョブの数：{k}、複製の元になる途中のテーブル：{src}からなる、変換するスクリプト" := Translate.Script.mk p ts b s hs f e l d own st lay k src
reading_phrase pcScriptLeaks (w : Translate.Script) (c : Tree.Command) : "{w}の文{c}が、EXECUTE IMMEDIATE の中から見えない変数を読むかどうか" := w.leaks c
reading_phrase pcScriptKeepsColumns (w : Translate.Script) (cs : List Tree.Command) : "{w}の文{cs}が作る途中のテーブルの列が、作成の後のテーブルの列と同じかどうか"
  note "ツールが列を比べない設定なら、真。比べる設定では、途中のテーブルを作る文が在ることと、途中のテーブルか対象を作るどの文の列も同じことを確かめる。" := w.keepsColumns cs
reading_phrase pcScriptKeepsLimits (w : Translate.Script) (s : Tree.Scope) : "{w}の最後の文の後に見える範囲{s}で、対象の列の制限と既定の丸め方が、作成の後と同じかどうか"
  note "NOT NULL と長さ。作成の後のテーブルを渡されていなければ、真。対象が無ければ、偽。" := w.keepsLimits s
reading_phrase pcScriptLayout (w : Translate.Script) : "{w}の対象を作る文の、分割とクラスタ化の句が挙げる列" := w.layout
reading_phrase pcScriptAsked (w : Translate.Script) : "{w}で、ツールが対象の列を途中で読むまでに送るジョブの数（途中で読まなければ値なし）" := w.asked
reading_phrase pcScriptReadsSame (w : Translate.Script) (t : Translate.Desk) (s : Tree.Scope) : "{w}で、ツールが対象の列を読むときに、対象が、文を書くのに使った列を持つかどうか（読み取りの材料は{t}、最後の文の後に見える範囲は{s}）"
  note "名前だけを、大文字と小文字を区別して比べる。順序は比べない。途中で読まないスクリプトでは真。dbt は、pre-hook の後に列を読む。" := w.readsSame t s
reading_phrase pcScriptReadText (w : Translate.Script) (t : Translate.Desk) (s : Tree.Scope) : "ツールが途中で読む列が、文を書くのに使った列と違うことを述べる文（スクリプト：{w}、読み取りの材料：{t}、最後の文の後に見える範囲：{s}）" := w.readText t s
reading_phrase pcScriptSource (w : Translate.Script) : "{w}で、分割を複製のジョブで置き換えるときの、複製の元になる途中のテーブル（置き換えなければ値なし）" := w.source
reading_phrase pcScriptCopiesAlike (w : Translate.Script) (t : Translate.Desk) : "{w}で、複製の元になる途中のテーブルが、対象と同じ列を持ち、対象の分割とクラスタ化が作成の後と同じで、複製の代わりの文が、決まった形に読めるかどうか（読み取りの材料は{t}）"
  note "途中のテーブルを作るジョブの後で比べる。同じ列を、同じ型と制限（NOT NULL、長さ）で、同じ順に持つこと。どちらかが無ければ偽。決まった形とは、中間テーブルの分割だけを置き換える文の並びで、その分割は、対象のテーブルの分割と同じでなければならない。複製のジョブを使わないスクリプトでは真。" := w.copiesAlike t
reading_phrase pcScriptCopiesText (w : Translate.Script) (t : Translate.Desk) : "複製の元の列が対象の列と違うか、対象の分割が作成の後と違うか、複製の代わりの文が決まった形に読めないことを述べる文（スクリプト：{w}、読み取りの材料：{t}）" := w.copiesText t
reading_phrase pcScriptMovedForm (w : Translate.Script) (t : Translate.Desk) : "スクリプト{w}の、要求のある文を読むときの、対象の分割とクラスタ化が、作成の後と違うかどうか（問い合わせ：{t}）" := w.movedForm t
reading_phrase pcScriptUnlaid (w : Translate.Script) (cs : List Tree.Command) : "{w}の文{cs}のうち、対象を作るもののどれかが作らない、句が挙げる最初の列（どの文も作るなら値なし）"
  note "句が受け付ける型の列だけを、作る列に数える。" := w.unlaid? cs
reading_phrase pcScriptEnds (w : Translate.Script) (desk : String → Translate.Desk) (ns : List Tree.Node) (s : Tree.Scope) :
    "文の並び{ns}は、{w}を文に切り、文ごとの解析の答えを読んで直したもので、最後の文の後に見える範囲は{s}である（実行の種類ごとの読み取りの材料：{desk}）"
  note "EXECUTE IMMEDIATE の文が見えない変数を読まないことと、作成の後と比べて列の制限が、ツールが列を比べるなら列も、変わらないことと、対象を作るどの文も、分割とクラスタ化の句が挙げる列を作ることを含む。" := w.Ends desk ns s
reading_phrase pcScriptGives (w : Translate.Script) (desk : String → Translate.Desk) (ns : List Tree.Node) :
    "文の並び{ns}は、{w}を文に切り、文ごとの解析の答えを読んで直したものである（実行の種類ごとの読み取りの材料：{desk}）"
  note "EXECUTE IMMEDIATE の文が見えない変数を読まないことと、作成の後と比べて列の制限が、ツールが列を比べるなら列も、変わらないことと、対象を作るどの文も、分割とクラスタ化の句が挙げる列を作ることを含む。" := w.Gives desk ns
reading_phrase pcJobsOf (n : Adapter.RawNode) (cs : List String) (p : Adapter.RunPath) :
    "実行の種類が{p}のときに{n}が送る、ジョブの文字列の一覧（既存のテーブルの列：{cs}、書けなければ止まる理由）" := Translate.jobsOf n cs p
reading_phrase pcTableScript (n : Adapter.RawNode) (s : Translate.Start) (ts : List String) :
    "{n}のテーブルを、実行の前の状態によらずに作り直すスクリプト（前もって分かっていること：{s}、ジョブの文字列：{ts}）" := Translate.tableScript n s ts
reading_phrase csOperationScript (n : Adapter.RawNode) (s : Translate.Start) (ws ts : List String) (cs : List Tree.Command) :
    "操作{n}を、スクリプトの形に書いたもの（前もって分かっていること：{s}、文の書くテーブル：{ws}、ジョブの文字列：{ts}、それを読んだ文：{cs}）" := Translate.operationScript n s ws ts cs
reading_phrase csOperationAll (n : Adapter.RawNode) (st : Translate.Start) (ws : List String) (s : Tree.Scope) (cs : List Tree.Command) :
    "操作{n}の文{cs}を、宣言されたキーの確認で前後からはさんだもの（前もって分かっていること：{st}、文の書くテーブル：{ws}、読み終えた範囲：{s}）" := Translate.operationAll n st ws s cs
reading_phrase pcCreateScript (n : Adapter.RawNode) (s : Translate.Start) (ts : List String) :
    "前の内容を持ち越すノード{n}のテーブルがまだ無いときに、それを作るスクリプト（前もって分かっていること：{s}、ジョブの文字列：{ts}）" := Translate.createScript n s ts
reading_phrase pcUpdateScript (n : Adapter.RawNode) (s : Translate.Start) (own : Tree.ScopeTable) (ts : List String) :
    "前の内容を持ち越すノード{n}のテーブルが既にあるときに、それを更新するスクリプト（前もって分かっていること：{s}、作成の後のテーブル：{own}、ジョブの文字列：{ts}）" := Translate.updateScript n s own ts
reading_phrase pcRefreshScript (n : Adapter.RawNode) (s : Translate.Start) (own : Tree.ScopeTable) (created ts : List String) :
    "増分更新のノード{n}の、全件更新のスクリプト（前もって分かっていること：{s}、作成の後のテーブル：{own}、作成のときのジョブの文字列：{created}、全件更新のジョブの文字列：{ts}）"
  note "テーブルが実行の前にあるかどうかは、分かっていないものとして扱う。2 つの文字列が同じなら、作成のときの解析の答えをそのまま使う。" := Translate.refreshScript n s own created ts
reading_phrase pcFreshScript (n : Adapter.RawNode) (s : Translate.Start) (own : Tree.ScopeTable) (created ts : List String) :
    "増分更新のノード{n}の、テーブルが実行の前に無いときの、全件更新のスクリプト（前もって分かっていること：{s}、作成の後のテーブル：{own}、作成のときのジョブの文字列：{created}、全件更新のジョブの文字列：{ts}）"
  := Translate.freshScript n s own created ts
reading_phrase pcRebuildScript (n : Adapter.RawNode) (s : Translate.Start) (own : Tree.ScopeTable) (ts : List String) :
    "増分更新のノード{n}の、テーブルが実行の前に在るときの、全件更新のスクリプト（前もって分かっていること：{s}、在るテーブル：{own}、ジョブの文字列：{ts}）"
  note "文が、テーブルの前の内容を読みうるときだけ、別に読む。" := Translate.rebuildScript n s own ts
reading_phrase pcRenews (d : String → Translate.Desk) (n : Adapter.RawNode) (s : Translate.Start) (own : Tree.ScopeTable) (created ts : List String) (r : List Tree.Node) (w : Option (List Tree.Node)) :
    "{n}の全件更新のジョブの文字列{ts}を読んだものが、文の並び{r}と、テーブルが在るときの別の文の並び{w}である（読み取りの材料：{d}、前もって分かっていること：{s}、作成の後のテーブル：{own}、作成のときのジョブの文字列：{created}）"
  note "別の文の並びが値なしなら、テーブルが在っても無くても、はじめの並びを実行する。" := Translate.Renews d n s own created ts r w
reading_phrase pcParted (n : Adapter.RawNode) (cs : List Tree.Command) : "{n}の送る文{cs}を、テーブルが実行の前に無いときと在るときに分けて読むかどうか"
  note "自分のテーブルを、まず CREATE TABLE IF NOT EXISTS で作るとき。" := Translate.parted n cs
reading_phrase pcTouches (t : String) (c : Tree.Command) : "文{c}が、テンポラリでないテーブル{t}を作るか、行を変えるか、消す" := Translate.Touches t c
reading_phrase pcMakesIfAbsent (t : String) (c : Tree.Command) : "文{c}が、テンポラリでないテーブル{t}を作るCREATE TABLE IF NOT EXISTSである" := Translate.MakesIfAbsent t c
reading_phrase pcFindsOld (t : String) (cs : List Tree.Command) : "文の並び{cs}の実行が、テーブル{t}に前の実行の残した行を見つけうる"
  note "テーブルを作るか、行を変えるか、消す最初の文が、CREATE TABLE IF NOT EXISTS であること。" := Translate.FindsOld t cs
reading_phrase pcMeetsOld (n : Adapter.RawNode) (cs : List Tree.Command) : "文の並び{cs}の実行が、{n}のテーブルに前の実行の残した行を見つけうる"
  note "ビューと、出力を宣言していない操作には、残る行が無い。" := Translate.MeetsOld n cs
reading_phrase pcKeepsOwn (d : String → Translate.Desk) (ts : List Schema.Table) (n : Adapter.RawNode) (created : List String) :
    "{n}の作成のジョブの文字列{created}の実行が、このノードのテーブルに前の実行の残した行を見つけうる（読み取りの材料：{d}、依存先のテーブル：{ts}）" := Translate.KeepsOwn d ts n created
reading_phrase pcMakesFirst (d : String → Translate.Desk) (o : Tree.Surroundings) (n : Adapter.RawNode) (created ts : List String) :
    "{n}の全件更新のジョブの文字列{ts}の実行が、このノードのテーブルに前の実行の残した行を見つけうる（読み取りの材料：{d}、前からあるほかのテーブル：{o}、作成のときのジョブの文字列：{created}）" := Translate.MakesFirst d o n created ts
reading_phrase pcKeepsFirst (n : Adapter.RawNode) (cs : List Tree.Command) : "文{cs}のうち、{n}のテーブルを作るか、変えるか、消す最初のものが、CREATE TABLE IF NOT EXISTS であるかどうか" := Translate.keepsFirst n cs
reading_phrase pcOpensWith (n : Adapter.RawNode) (p : Adapter.RunPath) : "{n}が実行の種類{p}で最初に送るのが、ツールの文であるかどうか" := Translate.opensWith n p
reading_noun pcStart : "スクリプトの前に分かっていること" note "依存先の名前と、文が書いてよい、対象のほかの、前からあるテーブル。" := Translate.Start
reading_phrase pcStartNamesOf (s : Translate.Start) : "{s}のうちの名前" := s.names
reading_phrase pcStartThere (s : Translate.Start) : "{s}のうちの、文が書いてよい、前からあるほかのテーブル" := s.there
reading_phrase pcStartOf (n : Adapter.RawNode) (moved : List String) (ts : List Schema.Table) :
    "{n}のスクリプトの前に分かっていること（増分更新で内容の変わったノード：{moved}、依存先のテーブル：{ts}）" := Translate.startOf n moved ts
reading_phrase pcAroundTables (n : Adapter.RawNode) (ts : List Schema.Table) : "{n}の文が、宣言{ts}から、対象のほかのテーブルについて見るもの" := Translate.aroundTables n ts
reading_phrase pcBesideTables (n : Adapter.RawNode) (ts : List Schema.Table) :
    "{n}の前後の文が書くほかのテーブルのうち、宣言{ts}にあって、前からあるもの" := Translate.besideTables n ts
reading_phrase pcBesideNames (o : List Tree.ScopeTable) (s : Tree.Names) : "{s}に、文が書いてよい、前からあるテーブル{o}を加えたもの" := Translate.besideNames o s
reading_phrase pcWritable (t : Schema.Table) : "宣言{t}のテーブルを文が書けるときの、文から見えるもの（書けない列があれば値なし）"
  note "どの列も、値の意味を持ち、配列を含まない型で、疑似列でも、NOT NULL の項目を持つ STRUCT でもないこと。" := Translate.writable? t
reading_phrase pcBesideFree (ts : List Schema.Table) (n : Adapter.RawNode) : "{n}の前後の文が書くほかのテーブルの宣言（{ts}にあるもの）を、どれも文から書けることの確認（書けなければ止まる理由）" := Translate.besideFree ts n
reading_phrase pcAppends (own : List String) (x : Tree.Node) : "{x}が、{own}のどれかに、それを読まずに求めた行を加えるだけの文かどうか" := Translate.appends own x
reading_phrase pcKeepsBeside (d : Translate.Done) (t : Tree.ScopeTable) : "{d}のどのスクリプトの後にも、{t}が、宣言された列と制限のまま残り、既定の値も付いていないかどうか" := d.keepsBeside t
reading_phrase pcVersionsLeft (n : String) (s : Tree.Stage) (w : String) : "ノード{n}の処理{s}の文が残す、テーブル{w}の版の名前の一覧" := Translate.versionsLeft n s w
reading_phrase pcReadsBack (n : String) (s : Tree.Stage) (w : String) : "ノード{n}の処理{s}のどれかの文が、同じノードの文が書いた後のテーブル{w}を読むかどうか"
  note "書く前の内容を 2 つ以上の文が同じものとして読む場合も含む。読んだ行によらない行を加えるだけの文と、期限のために書き加えた文は、数えない。" := Translate.readsBack n s w
reading_phrase pcOpenings (n : String) (xs : List Tree.Node) (w : String) : "ノード{n}の文の並び{xs}のうち、テーブル{w}を書く最初の文より前に、期限のために書き加えた文が残す版の名前の一覧" := Translate.openings n xs w
reading_phrase pcIsLoss (s : Tree.Stmt) : "{s}が、消えうる行のために Flowtract が書き加えた DELETE の翻訳かどうか" := s.isLoss
reading_phrase pcLossOnly (e : Tree.Expr) : "{e}が、定数と列と、消えうる行の条件に使う関数だけからできているかどうか" := e.lossOnly
reading_phrase pcRelies (n : String) (s : GoogleSql.Tree.Stage) (w : String) : "ノード{n}の処理{s}の翻訳が、テーブル{w}をほかの誰も書かないことによるかどうか"
  note "書いた後の内容を後の文が読むか、条件の付いた文が、ほかの文の読んだ内容を残すとき、そうである。" := Translate.relies n s w
reading_phrase pcAloneText (us : List String) (w : String) : "実行の間にほかの誰もテーブル{w}を書かず、行と値が実行するアカウントから隠されていないという、外部で確認する前提の文（実行するもののすべては成果物から分からない要素：{us}）" := Translate.aloneText us w
reading_phrase pcConflictText (us : List String) (w : String) : "テーブル{w}の行を変える文が、同時の変更のために失敗しないという、外部で確認する前提の文（実行するもののすべては成果物から分からない要素：{us}）" := Translate.conflictText us w
reading_phrase pcChangesRows (n : String) (s : Tree.Stage) (w : String) : "ノード{n}の処理{s}に、テーブル{w}の前からある行を、加えるのとは違うしかたで変える文があるかどうか" := Translate.changesRows n s w
reading_phrase pcMadeByNode (n : Adapter.RawNode) (t : String) : "{n}のクエリの挙げる名前{t}が、同じノードの前の文が作るテーブルか、行を書くそのノードの自分のテーブルであるかどうか" := Translate.madeByNode n t
reading_phrase pcCopiedFrom (w : String) : "名前{w}が写しなら、もとのテーブルの名前（ほかの名前なら、そのもの）" := Translate.copiedFrom w
reading_phrase pcMakesCopy (n : String) (xs : List Tree.Node) (x : Tree.Node) : "ノード{n}の文の並び{xs}の中の{x}が、次の文のために行を写し取るだけのものかどうか" := Translate.makesCopy n xs x
reading_phrase pcWriterUnclear (x : Adapter.Writer) : "{x}の実行するもののすべては、文字列から分からないかどうか"
  note "成果物に文が無いもののほか、手続きを呼ぶもの、実行時に文を作るもの、テーブルの名前を変えるもの。" := x.unclear
reading_phrase pcChangesCopy (n : String) (s : Tree.Stage) (w : String) : "ノード{n}の処理{s}に、テーブル{w}の写しの行を、加えるのとは違うしかたで変える文があるかどうか" := Translate.changesCopy n s w
reading_phrase pcOfStatements (s : Tree.Stage) : "{s}が、文の並びかどうか" := Translate.ofStatements s
reading_phrase pcSaid (d : Translate.Done) : "{d}の前後の文が書くほかのテーブルについて外で確認することが、その記録にある（操作のほかの、文の並びを送るノードについて言う）" := d.Said
reading_phrase pcDoneAlone (d : Translate.Done) (w : String) : "{d}の文が、テーブル{w}もその写しも変えず、読みもしないかどうか" := d.leavesAlone w
reading_phrase pcNodeAlone (n : Translate.CoreNode) (w : String) : "{n}の文が、テーブル{w}もその写しも変えず、読みもしないかどうか" := n.leavesAlone w
reading_phrase pcLeavesOpen (d : Translate.Done) (w : String) : "{d}のどの文も、テーブル{w}の新しい内容を、後の文に渡さないかどうか" note "ほかの要素も書くテーブルの行を変える文は、写しだけを変える。" := d.leavesOpen w
reading_phrase pcExpiringCopies (ws : List String) (ts : List Schema.Table) : "{ts}のうち、古い分割の行が期限で消えるテーブルと、消えうる行（{ws}のテーブルの写しにも、同じ期限があるとする）" := Translate.expiringCopies ws ts
reading_phrase pcScriptShared (w : Translate.Script) : "{w}が行を変えるテーブルのうち、プロジェクトのほかの要素も書くもの" := w.shared
reading_phrase pcCopyName (w : String) : "テーブル{w}の行を変える文 1 つが、代わりに変える写しの名前" := Tree.copyName w
reading_phrase pcToCopy (w n : String) : "名前{n}（{w}なら、その写しの名前）" := Tree.toCopy w n
reading_phrase pcCommandTarget (c : Tree.Command) : "文{c}が行を変えるテーブル（無ければ値なし）" := c.target?
reading_phrase pcOnCopies (ws : List String) (ps cs : List Tree.Command) : "文の並び{cs}の、{ws}のテーブルの行を変える文のそれぞれを、直前に作る写しを変えるものに替えたもの（次の文の一部である計算：{ps}）" := Tree.onCopies ws ps cs
reading_phrase pcRawShared (n : Adapter.RawNode) : "{n}の前後の文が書くほかのテーブルのうち、プロジェクトのほかの要素も書くもの" := n.shared
reading_phrase pcRawUnlike (n : Adapter.RawNode) : "{n}の前後の文が書くほかのテーブルのうち、ほかの要素が、違う分割とクラスタ化の句で作り直すもの" := n.unlike
reading_phrase pcRawUnseen (n : Adapter.RawNode) : "{n}のほかの要素のうち、実行するもののすべては成果物から分からないものの名前" := n.unseen
reading_phrase pcWriterName (x : Adapter.Writer) : "{x}の名前" := x.name
reading_phrase pcWriterHidden (x : Adapter.Writer) : "{x}の実行するもののすべては、成果物から分からないかどうか" := x.hidden
reading_phrase pcWriterWrites (x : Adapter.Writer) (w : String) : "{x}の SQL の文字列に、テーブル{w}の名前でありうるものが、読まれるだけとは分からない所にあるかどうか"
  note "成果物の要素のどれについても見る。文の種類は問わない。名前は、大文字と小文字、プロジェクトを区別せず、データセットを省いたものも数える。文字列から見つけられない書き込みは、含まない。" := x.writes w
reading_noun pcWord : "SQL の語" := Adapter.Word
reading_phrase pcWordSign (c : Char) : "記号{c}" := Adapter.Word.sign c
reading_phrase pcWordsOf (s : String) : "文字列{s}の語の並び" note "注釈は除く。" := Adapter.wordsOf s
reading_phrase pcWriterRuns (x : Adapter.Writer) : "{x}が送る SQL の文字列と、その中の定数の EXECUTE IMMEDIATE が実行する文の並び" := x.runs
reading_phrase pcWriterTexts (x : Adapter.Writer) : "{x}が送る SQL の文字列の並び" := x.texts
reading_phrase pcNames (w : String) (ws : List Adapter.Word) : "語の並び{ws}が、テーブル{w}の名前を書いたものである"
  note "テーブルだけ、データセットから、プロジェクトからのどれでもよい。大文字と小文字、逆引用符の付け方、プロジェクトは問わない。" := Adapter.Names w ws
reading_phrase pcOnlyRead (ws after : List Adapter.Word) : "前の語{ws}と後の語{after}の間の名前が、読まれるだけか、列や変数か、行を変えない文のものだと分かるかどうか"
  note "前の語は、名前に近い順に並ぶ。FROM、JOIN、SELECT、WITH などの後と、ヒントの終わりのほかの記号の後と、別の名前の後（別名）がそうである。DELETE FROM の後は、そうでない。" := Adapter.onlyRead ws after
reading_phrase pcWriterLayouts (x : Adapter.Writer) (w : String) : "{x}の、テーブル{w}を CREATE OR REPLACE TABLE で作り直す文が書く、分割とクラスタ化の句" := x.layouts w
reading_phrase pcReadingWriters (r : Adapter.Reading) : "{r}の、成果物の要素のそれぞれが送る SQL" := r.writers
reading_phrase pcRawOrigin (n : Adapter.RawNode) : "{n}を読み取った、成果物の要素の名前"
  note "ビューの前後の文だけを持つノードでは、そのビューの名前。ほかでは、ノードの名前。" := n.origin
reading_phrase pcRawSentFor (n : Adapter.RawNode) : "{n}に前後の文があるビューの名前（ほかのノードでは値なし）" := n.sentFor
reading_phrase pcRawApart (n : Adapter.RawNode) (ds : List String) : "{n}を、前後の文が書くほかのテーブルがあるビューなら、その文だけを持つノードと、ビュー（宣言された依存先：{ds}）との 2 つにしたもの"
  note "ほかのノードは、そのまま 1 つである。" := Adapter.RawNode.apart ds n
reading_phrase pcSentJobs (jobs : List (List Adapter.Piece)) : "ジョブの並び{jobs}のうち、ほかのテーブルを書くジョブと、作る文だけにしたほかのジョブ" := Adapter.sentJobs jobs
reading_phrase pcViewJobs (jobs : List (List Adapter.Piece)) : "ジョブの並び{jobs}の、ほかのテーブルを書くジョブから、作る文のほかを除いたもの" := Adapter.viewJobs jobs
reading_phrase pcRunsSent (r : Adapter.Runs) : "{r}のうち、ほかのテーブルを書くジョブと、作る文だけにしたほかのジョブ" := r.each Adapter.sentJobs
reading_phrase pcRunsView (r : Adapter.Runs) : "{r}の、ほかのテーブルを書くジョブから、作る文のほかを除いたもの" := r.each Adapter.viewJobs
reading_phrase pcReferences (d : Translate.Done) : "{d}の文が外部キーで指す、テーブルの名前、列の番号、キーの列の型、テーブルの列（分からなければ値なし）の一覧" := d.references
reading_phrase pcPrimaries (e : Translate.Done) (t : String) : "{e}が残すテーブル{t}の主キーについて、実行の種類ごとに分かること"
  note "分からなければ値なし。無いと分かっていれば、内側が値なし。" := e.primaries t
reading_phrase pcKeyFault (ds : List Translate.Done) : "ノード{ds}のどれかの文か強制される契約が、BigQuery の受け付けないキーを宣言するか、引き継いだキーの列を変えるか、外部キーを別のプロジェクトへ引き継がせるときの、断る理由（無ければ値なし）" := Translate.keyFault? ds
reading_phrase pcReferencesFault (ds : List Translate.Done) : "ノード{ds}のどれかの文の外部キーが、主キーの無いと分かるテーブルか、数か型の違う列を指すときの、断る理由（無ければ値なし）" := Translate.referenceFault? ds
reading_phrase pcReferenceFault (t : String) (cs : List (String × Option Core.SqlType)) (ps : List Int) (ts : List (Option Core.SqlType)) (k : Option (Option (List String))) :
    "型が{ts}の列の外部キーが、列が{cs}のテーブル{t}の番号{ps}の列を指せない理由（指せれば値なし、主キーについて分かること：{k}）" := Tree.referenceFault? t cs ps ts k
reading_phrase pcWritersLooked (xs : List Adapter.Writer) (n : Adapter.RawNode) : "{n}の、前後の文が書くほかのテーブルをほかにだれが書くかの記録が、{xs}の文字列を調べたとおりである" := n.Looked xs
reading_phrase pcReplaceableText (w : String) : "テーブル{w}が前から在れば、置き換えられるものであるという、外部で確認する前提の文" := Translate.replaceableText w
reading_phrase pcBesideNotes (n : Adapter.RawNode) (s : Tree.Stage) (ss : List Tree.Scope) :
    "{n}の前後の文が書くほかのテーブルについて、外部で確認する前提の文の一覧（処理：{s}、スクリプトの後に見えるもの：{ss}）" := Translate.besideNotes n s ss
reading_phrase pcBesideText (ds : List Translate.Done) (d : Translate.Done) (w : String) : "{d}の前後の文が書くほかのテーブル{w}のために、変換を断る理由の文（読み終えたノード：{ds}、無ければ値なし）" := Translate.besideText? ds d w
reading_phrase pcBesideFault (ds : List Translate.Done) : "ノード{ds}の前後の文が書くほかのテーブルのために、変換を断る理由（無ければ値なし）" := Translate.besideFault? ds
reading_phrase pcRawBeside (n : Adapter.RawNode) : "{n}の前後の文が書く、プロジェクトのどのノードも作らないテーブルの名前" := n.beside
reading_phrase pcStartNames (moved deps : List String) :
    "依存先{deps}について、スクリプトの前に分かっている名前（増分更新で内容の変わったノード：{moved}）"
  note "増分更新で内容の変わった依存先は、その実行の後の内容を読む。" := Translate.startNames moved deps
reading_phrase pcReading (moved : List String) (q : Rel) (s : Tree.Stmt) :
    "解析木{s}の中で、増分更新で内容の変わったノード{moved}を読む名前を、実行の後の内容の名前に替えたもの（その実行計画：{q}）"
  note "実行計画も解析木の走査も、そのどのノードも読まなければ、もとの解析木のまま。" := Translate.reading moved q s
reading_phrase pcDeskOf (ds : Proto.Descriptors) (rs : List Translate.Response) (cs : List Translate.ContractDecl) (e : Tree.Env) (ts : List Schema.Table) (n : Adapter.RawNode) :
    "実行の種類ごとの、{n}のスクリプトの読み取りの材料（メッセージの型の表：{ds}、解析器の答え：{rs}、契約：{cs}、解析木の読み取りの設定：{e}、依存先のテーブル：{ts}）"
  := Translate.deskOf ds rs cs e ts n
reading_phrase pcOrigin (snap : Bool) (desk : String → Translate.Desk) (ages ts : List Schema.Table) (moved : List String) (n : Adapter.RawNode) (sql : String) (s : Tree.Stage) :
    "解析木での処理{s}は、{n}と、そのコンパイル済み SQL：{sql}から作った要求への、解析器の答えを読んだものである（読み取りの材料：{desk}、依存先のテーブル：{ts}、期限つきの宣言：{ages}、増分更新で内容の変わったノード：{moved}、論理ビューかマテリアライズドビューを読んだ時点のテーブルとして扱うか：{snap}）"
  note "1 つの問い合わせのノードでは、コンパイル済み SQL への答え。ほかのノードでは、実行の種類ごとに送るジョブの、文ごとの答え。全件更新の処理は、宣言が許すときに限りある。自分のテーブルの前の内容を持ち越す操作では、テーブルが無いときも在るときも、同じ文。" := Translate.Origin snap desk ages ts moved n sql s
reading_phrase pcCaseDecls (d : Translate.Delivered) (cs : List Translate.ContractDecl) (p : String → Core.Branch) :
    "ノードごとの場合が{p}のときに、{d}の SQL の文から見える、解析木の宣言（プロジェクトの契約：{cs}）"
  note "外部の入力テーブルと、実行の前からあるノードのテーブルを読める。契約は、閉包が使うものだけ。" := d.caseDecls cs p

/-! ## One node of a step (`Translate.Step`) -/

reading_phrase pcDoneAtReading (d : Translate.Done) : "{d}の処理が論理ビューかマテリアライズドビューなら、それを、読んだ時点の結果を写し取るテーブルに替えたもの（どちらでもなければ、そのまま）" := d.atReading
reading_noun pcLooked : "ノードを 1 つ見た結果"
  note "まだ要る解析器への要求か、読み終えたノードとその出力の列とやり取りの記録。" := Translate.Looked
reading_phrase pcLookedWait (rs : List Translate.Request) : "ノードを読み終えるには、要求{rs}への答えがまだ要るという、ノードを見た結果" := Translate.Looked.wait rs
reading_phrase pcLookedDone (d : Translate.Done) (cols : List (String × SqlType)) (ex : List Translate.Exchange) :
    "ノードを読み終えて{d}を得たという、ノードを見た結果（出力の列：{cols}、解析器とのやり取りの記録：{ex}）" := Translate.Looked.done d cols ex
reading_phrase pcExchange (sha : ByteArray → String) (r : Translate.Request) (b : ByteArray) :
    "{r}と、その答え{b}の、解析器とのやり取りの記録（内容の識別値は{sha}で計算する）" := Translate.exchange sha r b
reading_phrase pcQueryStep (sha : ByteArray → String) (ds : Proto.Descriptors) (rs : List Translate.Response) (f : Translate.Fixed) (D : Tree.Decls) (moved : List String)
    (ts : List Schema.Table) (x : Translate.Mentioned) :
    "1 つの問い合わせだけのノード{x}を見た結果か、止まる理由（識別値の計算：{sha}、メッセージの型の表：{ds}、解析器の答え：{rs}、解析の前に決まること：{f}、文から見える宣言：{D}、増分更新で内容の変わったノード：{moved}、依存先のテーブル：{ts}）"
  := Translate.queryStep sha ds rs f D moved ts x
reading_phrase pcConvertedAll (n : String) (D : Tree.Decls) (ns : List Tree.Node) :
    "ノード{n}の文の並び{ns}を、宣言{D}のもとで順に変換した、文ごとの出力の列と実行計画の一覧（断る文があれば止まる理由）"
  note "後の文からは、前の文が作ったテーブルも見える。" := Translate.convertedAll n D ns
reading_phrase pcScripted (sha : ByteArray → String) (moved : List String) (ts : List Schema.Table) (x : Translate.Mentioned) (s : Tree.Stage)
    (parts : List (Tree.Decls × List Tree.Node)) (notes : List String) (ex : List Translate.Exchange) (pl : Option Rel) (fd : List String) (sc : List Tree.Scope) :
    "スクリプトを読み終えたノード{x}の文を変換して得る、ノードを見た結果か、止まる理由（処理：{s}、実行の種類ごとの宣言と文の並び：{parts}、外部で確認すること：{notes}、やり取りの記録：{ex}、依存先のテーブル：{ts}、増分更新で内容の変わったノード：{moved}、書き加える前の問い合わせ：{pl}、分割の期限を設定したテーブル：{fd}、それぞれのスクリプトの後に見えるもの：{sc}、識別値の計算：{sha}）"
  note "出力の列は、作成の文のうち、ノードのテーブルを作るもので決まる。" := Translate.scripted sha moved ts x s parts notes ex pl fd sc
reading_phrase pcWaiting {α : Type} (l : List (List Translate.Request ⊕ α)) : "スクリプトの読み取りの結果{l}のうち、まだ要る要求をすべて並べたもの" := Translate.waiting l
reading_phrase pcRefreshScripts (d : String → Translate.Desk) (n : Adapter.RawNode) (s : Translate.Start) (own : Tree.ScopeTable) (created cs : List String) (inc : Adapter.RawIncremental) :
    "{n}の増分更新の宣言{inc}が全件更新を許すときの、全件更新のスクリプト（許さなければ空の一覧、ジョブを書けなければ止まる理由、読み取りの材料：{d}、前もって分かっていること：{s}、作成の後のテーブル：{own}、作成のときのジョブの文字列：{created}、テーブルの列：{cs}）"
  note "クエリの前の文が自分のテーブルを CREATE TABLE IF NOT EXISTS で作るときは、テーブルが無いときのものと、在るときのものの 2 つ。" := Translate.refreshScripts d n s own created cs inc
reading_phrase pcUpdateStep (sha : ByteArray → String) (desk : String → Translate.Desk) (D : Tree.Decls) (moved : List String) (x : Translate.Mentioned) (s : Translate.Start)
    (created : List String) (inc : Adapter.RawIncremental) :
    "増分更新のノード{x}を見た結果か、止まる理由（増分更新の宣言：{inc}、作成のときのジョブの文字列：{created}、前もって分かっていること：{s}、読み取りの材料：{desk}、文から見える宣言：{D}、増分更新で内容の変わったノード：{moved}、識別値の計算：{sha}）"
  note "作成のスクリプトを先に読み、できたテーブルの列を使って、更新と、許されていれば全件更新のスクリプトを読む。" := Translate.updateStep sha desk D moved x s created inc
reading_phrase pcNamesFree (names columns : List String) (n : Adapter.RawNode) :
    "ツールの途中のテーブルに Flowtract が付けた名前を、{n}の SQL も、プロジェクトのテーブル{names}も使っていず、Flowtract が加える変数の名前が読むテーブルの列{columns}に無いことの確認（あれば止まる理由）" := Translate.namesFree names columns n
reading_phrase pcRequiredInside (t : Schema.ColType) : "型{t}の中の STRUCT に、NOT NULL の項目があるかどうか" := Translate.requiredInside t
reading_phrase pcRequiredField (fs : List Schema.Field) : "項目{fs}かその型の中に、NOT NULL の項目があるかどうか" := Translate.requiredField fs
reading_phrase pcCopiedLimit (n : Adapter.RawNode) (ts : List Schema.Table) (s : Tree.Scope) :
    "{s}の、LIKE、COPY、CLONE の元になったテーブルのうち、古い分割の行が期限で消えるか、宣言{ts}に NOT NULL の列か項目か、長さや桁の指定のある列を持つ最初のものと、その理由（ノード：{n}、無ければ値なし）" := Translate.copiedLimit n ts s
reading_phrase pcCheckScopes (n : Adapter.RawNode) (ts : List Schema.Table) (own : Option Tree.ScopeTable) (ss : List Tree.Scope) :
    "{n}のスクリプトの後に見えるもの{ss}で、写しの元のテーブルに制限が無く、既定の値が作成の後と同じであることの確認（依存先のテーブル：{ts}、作成の後のテーブル：{own}、違えば止まる理由）"
  := Translate.checkScopes n ts own ss
reading_phrase pcScriptStep (sha : ByteArray → String) (ds : Proto.Descriptors) (rs : List Translate.Response) (cs : List Translate.ContractDecl) (a : Translate.Around)
    (D : Tree.Decls) (moved : List String) (ts : List Schema.Table) (x : Translate.Mentioned) :
    "複数の文を送るか、テーブルを更新するノード{x}を見た結果か、止まる理由（識別値の計算：{sha}、メッセージの型の表：{ds}、解析器の答え：{rs}、契約：{cs}、ノードのまわりのもの：{a}、文から見える宣言：{D}、増分更新で内容の変わったノード：{moved}、依存先のテーブル：{ts}）"
  := Translate.scriptStep sha ds rs cs a D moved ts x

/-! ## What a node reads (`Flowtract.Verification`) -/

reading_phrase pcDependencyNames (g : Dependency.Graph) (nd : Dependency.Node) (d : String) : "{g}のノード{nd}の処理が、依存先{d}について読んでよい名前の一覧"
  note "増分更新のノードなら、実行の後のテーブルの名前。ほかの依存先なら、もとの名前のまま。操作なら、自分のテーブルの名前は、このノードが操作をその名前で挙げるときだけ入る。また、それが自分の名前のほかに残すテーブルのうち、このノードも依存先に挙げるものの、実行の後の名前も入る。" := dependencyNames g nd d
reading_phrase pcReadsDeclared (g : Dependency.Graph) (r : Digest → Option Core.Stage) (n : String) :
    "ノード{n}の読むテーブルと、実行の前の状態の扱いが、{g}の記録に合うかの判定値（識別値からノードの処理を引く対応：{r}）"
  note "読むのは宣言された依存先だけで、増分更新の依存先については実行の後の内容を読む。自分のテーブルの、実行の前の内容を読んでよいのは、依存グラフがその参照を記録しているノードの、実行の前にテーブルが在る場合の処理だけ。実行の前の状態に応じて処理が変わるのは、記録の種別が増分更新のノードだけであることも確かめる。記録に無いノードは偽、記録にあって処理が見つからないノードは真になる。" := readsDeclared g r n

/-! ## Declared rows (`Flowtract.Verify`) -/

reading_phrase pcSchemaHolds (t : Schema.Table) (db : Database) : "{db}には宣言{t}のテーブルがあり、そのどの行も、宣言どおりのテーブルが持ちうる行である"
  note "値は列の型に合い、REQUIRED の列は NULL でない。実際の環境のテーブルがそうであることは、外部で確認する。" := Verify.schemaHolds t db
reading_phrase pcModelAbsent (m : Verify.Model) : "{m}で、実行の前にはまだ無いテーブルの名前の一覧" note "増分更新のテーブルを初めて作る場合に現れる。" := m.absent

/-! ## Pipelines and their cases (`Flowtract.Verify.Cases`) -/

reading_noun pcCase : "場合の割り当て"
  note "ノードの名前ごとに、実行の前にそのテーブルがあるかどうかと、全件更新が求められているかどうかを定めたもの。" := Verify.Case
reading_noun pcProgram : "パイプラインの形式モデル"
  note "対象、外部の入力テーブルの宣言、実行の前の状態を持つテーブルの期待するスキーマ、契約、依存の順に並べたノード。増分更新のノードは、テーブルがまだ無いとき、あるとき、全件更新のときの処理をすべて持つ。" := Verify.Program
reading_phrase pcProgramTarget (P : Verify.Program) : "{P}の対象のノードの名前" := P.target
reading_phrase pcProgramInputs (P : Verify.Program) : "{P}の外部入力テーブルの宣言の一覧" := P.inputs
reading_phrase pcProgramStates (P : Verify.Program) : "{P}の、実行の前の状態を持つテーブルに期待するスキーマの一覧"
  note "列は、そのノードの出力から決まる。実際のテーブルがこのとおりであることは、外部で確認する。" := P.states
reading_phrase pcProgramContracts (P : Verify.Program) : "{P}が呼ぶ相手の契約の一覧" := P.contracts
reading_phrase pcProgramNodes (P : Verify.Program) : "{P}のノードの処理の一覧" note "依存の順に並べた、ノードの名前と処理の組。" := P.nodes
reading_phrase pcProgramMk (t : String) (i s : List Schema.Table) (c : List Translate.ContractDecl) (n : Core.Stages) :
    "対象：{t}、外部入力テーブルの宣言：{i}、実行の前の状態に期待するスキーマ：{s}、契約：{c}、ノード：{n}からなるパイプラインの形式モデル" := Verify.Program.mk t i s c n
reading_phrase pcProgramAt (P : Verify.Program) (p : Verify.Case) : "{P}の、場合{p}だけについての形式モデル"
  note "実行の前にあるテーブルは入力テーブルに加わり、まだ無いテーブルは「無い」と記録される。" := P.at p
reading_phrase pcMatches (P : Verify.Program) (p : Verify.Case) (db : Database) :
    "{P}の、実行の前の状態を持つどのテーブルも、{db}にあるかどうかが、場合{p}のとおりである" := P.Matches p db
reading_phrase pcFull (P : Verify.Program) (p : Verify.Case) : "{P}の、実行の前の状態を持つテーブルは、場合{p}ではどれも実行の前にある" := P.Full p
reading_phrase pcProgramPostGoal (P : Verify.Program) (all : List Core.Contract) (rd : ReqDef) (as : List AssumptionDef) :
    "契約{all}と前提{as}のもとで、どの場合の、証明の対象になるどの実行でも、{P}の実行が成功したときの出力は、{rd}の条件を満たす"
  note "場合とは、増分更新のテーブルが実行の前にあるかどうかと、全件更新かどうかの組み合わせ。初回の作成、更新、全件更新のすべてを含む。" := P.postGoal all rd as
reading_phrase pcProgramSuccessGoal (P : Verify.Program) (all : List Core.Contract) (rd : ReqDef) (as : List AssumptionDef) :
    "契約{all}と前提{as}のもとで、どの場合の、証明の対象になるどの実行でも、{P}の実行にはエラーが起こりえない（{rd}の条件は問わない）" := P.successGoal all rd as
reading_phrase pcProgramRunGoal (P : Verify.Program) (all : List Core.Contract) (as : List AssumptionDef) :
    "契約{all}と前提{as}のもとで、どの場合の、証明の対象になるどの実行でも、{P}の実行にはエラーが起こりえない"
  note "場合とは、増分更新のテーブルが実行の前にあるかどうかと、全件更新かどうかの組み合わせ。初回の作成、更新、全件更新のすべてを含む。" := P.runGoal all as
reading_phrase pcProgramSatGoal (P : Verify.Program) (all : List Core.Contract) (as : List AssumptionDef) :
    "実行の前の状態を持つテーブルがどれも実行の前にある場合に、契約{all}と前提{as}をすべて満たす{P}の実行が、少なくとも 1 つある" := P.satGoal all as
reading_phrase pcProgramSatShown (P : Verify.Program) (all : List Core.Contract) (as : List AssumptionDef) (k : Verify.WitnessRows) :
    "実行の前の状態を持つテーブルがどれも実行の前にある場合に、契約{all}と前提{as}は{P}で同時に満たせて、入力テーブルの行については{k}"
  note "実行の前からあるテーブルも、入力テーブルとして数える。すべての入力テーブルが空のときにしか両立しない、と述べる場合だけは、行が無いことを、どの場合のどの実行についても述べる。" := P.satShown all as k
reading_phrase pcProgramDecls (P : Verify.Program) (all : List Core.Contract) : "{P}の外部の入力テーブルの列の型と、{all}のうち使う契約とからなる宣言（実行の前の状態は含まない）" := P.decls all
reading_phrase pcProgramWellTyped (P : Verify.Program) (all : List Core.Contract) :
    "契約{all}のもとで、{P}のどの場合の問い合わせにも型が付き、期待するスキーマの一覧は、実行の前の状態を持つノードとその列に過不足なく対応する" := P.WellTyped all
reading_phrase pcStageOf (x : Core.Node) : "閉包のノード{x}を、場合によって変わらないノードの処理として見たもの" := Verify.stageOf x
reading_phrase pcModelProgram (m : Verify.Model) : "{m}を、場合によって変わらないパイプラインとして見たもの" note "実行の前の状態を持つテーブルは無い。" := m.program
reading_phrase pcLeaves (P : Verify.Program) (all : List Core.Contract) (as : List AssumptionDef) (db : Database) (t : Table) :
    "契約{all}と前提{as}を満たす、{db}に対する{P}の成功した 1 回の実行が、対象に行{t}を残しうる" := P.Leaves all as db t
reading_phrase pcReached (P : Verify.Program) (all : List Core.Contract) (as : List AssumptionDef) (n : String) (start : Table → Prop) (t : Table) :
    "契約{all}と前提{as}を満たす{P}の成功した実行を 0 回以上繰り返した後に、テーブル{n}の内容は{t}でありうる（最初の実行の前の内容についての条件：{start}）"
  note "最初の実行の前には、テーブルがまだ無いか、条件を満たす内容がある。ほかの入力は、実行のたびに変わってよく、どの実行が全件更新でもよい。" := P.Reached all as n start t
reading_phrase pcStateSatisfies (n : String) (inv : Table → Prop) : "テーブル{n}が実行の前にあれば、その内容は条件{inv}を満たすという前提"
  note "テーブルがまだ無ければ、何も求めない。" := Verify.stateSatisfies n inv

/-! ## The premises a run states itself (`Flowtract.Verify.Bridge`) -/

reading_phrase pcSchemaPremise (P : Verify.Program) (t : Schema.Table) :
    "{P}の外部の入力テーブルがあり、どの行も宣言{t}に合うという前提"
  note "複数の文が読む入力の、テーブル名だけの名前は、どれかの場合に起こる読み取りの内容を指す。" := Verify.schemaPremise P t
reading_phrase pcSeverally (P : Verify.Program) (t : String) : "{P}が、名前{t}の指すものを定めているかどうか" := P.severally t
reading_phrase pcReadingsIn (reads rs : List String) : "読み取りの名前{rs}のうち{reads}にあるもの（1 つも無ければ全部）" := Verify.readingsIn reads rs
reading_phrase pcAmongAt (P : Verify.Program) (p : Verify.Case) : "{P}の、ほかの名前のどれかを指す名前と、場合{p}に指しうる名前の一覧" := P.amongAt p
reading_phrase pcInCase (P : Verify.Program) (p : Verify.Case) (db : Database) : "{db}は、{P}の場合{p}のものである"
  note "実行の前の状態を持つテーブルの有無が、その場合のとおりで、複数の文が読む入力の、テーブル名だけの名前は、その場合に起こる読み取りのどれか 1 つの内容を指す。" := P.InCase p db
reading_phrase pcClosureAside (W : String → Prop) (vs : Core.Views) (c : Core.Closure) :
    "{c}の、{W}に当たるテーブルを作らないどの処理も、それを読まない（ビュー{vs}を通して）" := Core.Closure.Aside W vs c
reading_phrase pcClosureReads (t : String) (vs : Core.Views) (c : Core.Closure) : "{c}のどれかの処理が読むテーブルの名前の一覧（ビュー{vs}と対象{t}を通して）" := Core.Closure.reads t vs c
reading_phrase pcClosureSources (t : String) (ms : Core.ViewBases) (c : Core.Closure) : "{c}のどれかの処理が読むテーブルの名前の一覧（ビューのもとのテーブル{ms}と対象{t}を通して見る）" := Core.Closure.sources t ms c
reading_phrase pcNamedBy (m : List (String × List String)) (db : Database) : "{db}で、一覧{m}のどの名前も、それが指しうる名前のどれか 1 つと同じ内容を持つ" := Verify.NamedBy m db
reading_phrase pcAmongDeclared (m : Verify.Model) : "{m}の、ほかの名前のどれかを指す名前も、それが指しうる名前も、宣言された入力であるかどうか" := m.amongDeclared
reading_phrase pcModelAmong (m : Verify.Model) : "{m}の、ほかの名前のどれかを指す名前と、それが指しうる名前の一覧" := m.among
reading_phrase pcProgramAmong (P : Verify.Program) : "{P}の、ほかの名前のどれかを指す名前と、それが指しうる名前の一覧"
  note "複数の文が読む入力では、テーブル名だけの名前と、読み取りの名前。行を持ち越すテーブルでは、前までの実行が残した内容の名前と、そのテーブルの名前。" := P.among
reading_phrase pcDeliveredAmong (d : Translate.Delivered) : "{d}の、複数の文が読む入力と、その読み取りの名前の一覧" := d.among
reading_phrase pcStatePremise (t : Schema.Table) : "実行の前にテーブルがあれば、どの行も期待するスキーマ{t}に合うという前提"
  note "行の形だけを述べる。どの行があるか、重複があるか、値がどの範囲にあるかは述べない。" := Verify.statePremise t
reading_phrase pcHeldPremise (P : Verify.Program) (t : Schema.Table) : "{P}で、実行の前にテーブルがあれば、どの行も期待するスキーマ{t}に合うという前提"
  note "前までの実行が残した内容の名前については、行を持ち越すもとのテーブルの、実行の前の状態と同じものを指すことも述べる。" := Verify.heldPremise P t
reading_phrase pcContractPremise (all : List Core.Contract) (c : Translate.ContractDecl) : "外部の処理が、契約の定数{all}の中の{c}に従うという前提" := Verify.contractPremise all c
reading_phrase pcEnvironmentPremise (P : Verify.Program) : "{P}が測る件数や長さなどがどれも INT64 に収まる実行があるという前提"
  note "証明の対象になるのは、そのような実行だけ。外部で確認するのは、どの実行でも収まること。桁あふれや 0 除算が起こらないことは、ここに含まれない。" := P.environmentPremise
reading_phrase pcStateRef (ref : Schema.Table → String × Digest) (t : Schema.Table) :
    "実行の前の状態がスキーマ{t}に合うという前提を指す参照（スキーマの参照は{ref}で求める）" note "名前は、スキーマの参照の名前の前に state: を付けたもの。" := Verify.stateRef ref t
reading_phrase pcSizes (P : Verify.Program) : "{P}が、どれかの場合に測りうる大きさの種類の一覧" note "件数、行番号、長さのうちのどれか。" := P.sizes
reading_phrase pcEnvironmentRef (P : Verify.Program) : "{P}についての、実行環境の容量の前提を指す参照" := P.environmentRef
reading_phrase pcPremiseRefs (P : Verify.Program) (ref : Schema.Table → String × Digest) :
    "{P}について Flowtract が置く前提を指す参照の一覧（スキーマの参照は{ref}で求める）"
  note "入力テーブルのスキーマ、実行の前の状態のスキーマ、契約、実行環境の容量、実行の時点の順。容量の前提は大きさを測る処理があるときだけ、時点の前提は現在の日付や時刻を使う文があるときだけ入る。作成者の前提は含まない。" := P.premiseRefs ref
reading_phrase pcPremises (P : Verify.Program) (ref : Schema.Table → String × Digest) (all : List Core.Contract) :
    "{P}について Flowtract が置く前提と、それを指す参照の組の一覧（スキーマの参照は{ref}で求め、契約の定数は{all}）"
  note "容量の前提は大きさを測る処理があるときだけ、時点の前提は現在の日付や時刻を使う文があるときだけ入る。作成者の前提は含まない。" := P.premises ref all
reading_phrase pcAllRefs (P : Verify.Program) (ref : Schema.Table → String × Digest) (u : AssumptionSet) :
    "{P}について Flowtract が置く前提を指す参照に、作成者の前提の参照{u}を続けた一覧（スキーマの参照は{ref}で求める）" := P.allRefs ref u
reading_phrase pcOutcomes (P : Verify.Program) (E : RunWorld) : "{E}での、{P}の実行の意味"
  note "入力ごとに、テーブルの有無がそのとおりであるどの実行の結果も許す。成功しうるなら結果の行、起こりうるエラーがあるなら失敗。測る大きさが INT64 に収まる実行だけを数える。" := P.outcomes E
reading_phrase pcProgramElab (P : Verify.Program) (c : Digest → Option Core.Stage) (ref : Schema.Table → String × Digest) (L : Verify.Project) :
    "{P}の 1 回の検証で、識別値が何を指すかの対応（ノードの識別値は{c}で引き、スキーマの参照は{ref}で求め、プロジェクトの定義は{L}）" := P.elab c ref L
reading_phrase pcProgramMoment (P : Verify.Program) (E : RunWorld) : "世界{E}で、場合を持つ{P}の対象を作る文を始める時点" note "ビューなら、それを読む文を始める時点。" := P.moment E
reading_phrase pcProgramAdmissible (m : RunMoment) (P : Verify.Program) (as : List AssumptionDef) (db : Database) :
    "{db}は、{P}の入力テーブルの宣言と、実行の前にあるテーブルの期待するスキーマに合い、{m}を実行の時点として、前提{as}をすべて満たす" := @Verify.Program.Admissible m P as db
reading_phrase pcCaseOf (db : Database) : "テーブルの有無を{db}のとおりとし、どのノードにも全件更新を求めない場合" := Verify.caseOf db

/-! ## The SQL of a run (`Flowtract.Verify.EndToEnd`) -/

reading_phrase pcSqlRun {U : Type} (sha : ByteArray → String) (si : Translate.StepInput) (T : Translate.Delivered) (p : Verify.Case) (E : RunWorld)
    (F : String → Translate.FullTables U) (r : Except Core.Err Table) :
    "場合{p}と{E}のもとで、どの文も{F}の定める内容のテーブルを見つけるとき、{T}の SQL を実行した後の対象について、{r}が許される（契約は{si}から{sha}を使って読む）"
  note "各ノードの SQL の解析木の意味だけで述べ、形式モデルを使わない。結果は、対象の行かエラー。" := Verify.SqlRun sha si T p E F r
reading_phrase pcSetting {U : Type} (T : Translate.Delivered) (ts : List Schema.Table) (all : List Core.Contract) (p : Verify.Case) (E : RunWorld) (F : Translate.FullTables U) :
    "場合{p}、{E}、{F}による{T}の実行（要件の文だけが引くテーブルは{ts}）は、契約{all}のもとで、Flowtract が置く前提をすべて満たす"
  note "テーブルの有無が場合のとおりで、行が宣言に合い、外部の処理が契約に従い、件数などがどの実行でも INT64 に収まること。作成者の前提は含まない。" := Verify.Setting T ts all p E F
reading_phrase pcSqlColumns (T : Translate.Delivered) (n : String) (cs : List OutputColumn) :
    "{T}の SQL のうち、ノード{n}のテーブルを作る文の出力の列は、どの場合でも、名前、型、順序とも{cs}のとおりである" := Verify.SqlColumns T n cs

/-! ## Counterexamples to a pipeline (`Flowtract.Verify.Refutation`) -/

reading_phrase pcCxCase (cx : Verify.Counterexample) : "{cx}の実行が当たる場合"
  note "データに行の一覧があるテーブルは実行の前にあり（0 行のテーブルを含む）、挙げたノードは全件更新する。" := cx.case
reading_phrase pcCxRefreshOk (P : Verify.Program) (cx : Verify.Counterexample) : "{cx}が全件更新を求めるノードは、{P}ではどれも全件更新が許されている" := cx.RefreshOk P
reading_phrase pcCxModel (P : Verify.Program) (cx : Verify.Counterexample) : "{P}の、{cx}が示す場合だけについての形式モデル" := cx.model P
reading_phrase pcProgramPostRefutes (P : Verify.Program) (all : List Core.Contract) (rd : ReqDef) (as : List AssumptionDef) (cx : Verify.Counterexample) :
    "{cx}は、契約{all}と前提{as}のもとで、自分が示す場合の{P}の実行に、成功したのに出力が{rd}の条件を満たさないものがあることを示す"
  note "全件更新を求めるノードがどれも、全件更新を許されていることも含む。" := P.postRefutes all rd as cx
reading_phrase pcProgramRunRefutes (P : Verify.Program) (all : List Core.Contract) (as : List AssumptionDef) (cx : Verify.Counterexample) :
    "{cx}は、契約{all}と前提{as}のもとで、自分が示す場合の{P}の実行でエラーが起こりうることを示す"
  note "全件更新を求めるノードがどれも、全件更新を許されていることも含む。" := P.runRefutes all as cx
reading_phrase pcBuiltinTree (x : BuiltinValue) : "{x}の木" note "関数、引数の値、結果の値かエラー、ノードを順に並べたもの。" := Verify.builtinTree x

/-! ## The trees the kernel compares (`Flowtract.Verify.Certificate`) -/

reading_phrase pcProgramTree (P : Verify.Program) : "{P}のすべての項目を書いた木"
  note "対象、宣言、契約、ノードを、数・文字列・並びだけで書いたもの。木が同じ 2 つのモデルは同じモデルである。" := P.toTree
reading_phrase pcModsTree (m : AggMods) : "集計の指定{m}を書いた木" := Verify.modsTree m
reading_phrase pcCodeTree (c : List Nat × List SqlType) : "関数を区別する番号と型の組{c}を書いた木" := Verify.codeTree c
reading_phrase pcBndTree (b : Bnd) : "窓の範囲の端{b}を書いた木" := Verify.bndTree b
reading_phrase pcFrameTree (f : Core.Frame) : "窓の範囲{f}を書いた木" := Verify.frameTree f
reading_phrase pcSegmentTree (s : Core.Segment) : "1 つのノードの文の並び{s}を書いた木" note "文ごとに、名前、問い合わせ、列の型を並べる。" := Verify.segmentTree s
reading_phrase pcMadeTree (m : Core.Made) : "スクリプトの文が作るテーブル{m}を書いた木" := Verify.madeTree m
reading_phrase pcOutputTree (o : Core.Output) : "スクリプトの後に読めるテーブル{o}を書いた木" := Verify.outputTree o
reading_phrase pcStageTree (x : Core.Stage) : "ノードの処理{x}を書いた木" := Verify.stageTree x
reading_phrase pcNamedStageTree (x : String × Core.Stage) : "ノードの名前と処理の組{x}を書いた木" := Verify.namedStageTree x
reading_phrase pcStagePlain (x : Core.Stage) : "ノードの処理{x}を、閉包のノードとして書いたもの（1 つの問い合わせだけの処理でなければ値なし）" := x.plain?
reading_phrase pcPlainNodes (es : Core.Stages) : "{es}を、場合の区別の要らない 1 つの閉包として書いたもの（1 つの問い合わせだけでないノードがあれば値なし）" := Verify.plainNodes es
reading_phrase pcProgramPlain (P : Verify.Program) : "{P}を、場合の区別の要らない 1 つの形式モデルとして書いたもの（書けなければ値なし）"
  note "書けるのは、1 つの問い合わせで作り直すテーブルと論理ビューだけからなるとき。" := P.plain?

/-! ## Values as a report writes them (`Flowtract.Verify.DataText`) -/

reading_phrase pcTimeText (u : Int) : "0 時から{u}マイクロ秒の時刻を、報告に時:分:秒（小数 6 桁）で書いた文字列" := Verify.timeText u
reading_phrase pcDatetimeText (u : Int) : "1970-01-01 の 0 時から{u}マイクロ秒の日時を、報告に年月日と時分秒で書いた文字列" note "タイムゾーンは書かない。" := Verify.datetimeText u
reading_phrase pcFixedText (k : Nat) (n : Int) : "10 の{k}乗倍した整数{n}で表した数を、報告に 10 進の小数で書いた文字列" note "小数部の終わりの 0 は書かない。" := Verify.fixedText k n
reading_phrase pcBytesText (bs : List UInt8) : "バイトの並び{bs}を、報告に 16 進の数字で書いた文字列" := Verify.bytesText bs
reading_phrase pcIntervalText (m d u : Int) : "{m}か月、{d}日、{u}ナノ秒の INTERVAL を、報告に、年-月 日 時:分:秒の形で書いた文字列" := Verify.intervalText m d u
reading_phrase pcRangeText (a b : Option Int) : "始まりが{a}、終わりが{b}の RANGE を、報告に書いた文字列"
  note "端は、日数かマイクロ秒の数のまま書く。端が無ければ UNBOUNDED と書く。終わりは範囲に含まれないので、[始まり, 終わり) の形で書く。" := Verify.rangeText a b

/-! ## Parts of the report and of the generated module (`Flowtract.Verify.Render`) -/

reading_phrase pcAssumedValuesText : "反例が仮定した関数の値について、確認したことと確認していないことを述べる文"
  note "確認したのは、分かっている事実に合うことと、挙げていない値に結果が左右されないことだけ。実際の関数がその値を返すとは限らない。" := Verify.assumedValuesText
reading_phrase pcStatementColumns (i : Verify.Input) (p : Verify.Case) (n : String) :
    "{i}で、場合{p}に実行する文のうちテーブル{n}を作るものの、出力の列の名前の一覧と型の名前の一覧（その文が無ければ、どちらも空）" := Verify.statementColumns i p n
reading_phrase pcBuiltinValueLine (x : BuiltinValue) : "{x}を、関数、引数、結果の順に 1 行で書いた文字列" := Verify.builtinValueLine x
reading_phrase pcBuiltinValueJson (x : BuiltinValue) : "{x}を書いた JSON" := Verify.builtinValueJson x
reading_phrase pcCaseScope : "反例の実行がどの場合のものかの読み方を述べる文"
  note "行の一覧があるテーブルは実行の前にあり、挙げた行は実行の前の内容であること、全件更新はプロジェクトが許すときに限ること。" := Verify.caseScope
reading_phrase pcExistingSchemaText (e : Pipeline.ExpectedTable) : "実行の前にテーブルがあれば、{e}のとおりの列だけをその順に持つ、と報告に書く文"
  note "SQL から導いた期待であり、実際のテーブルは見ていない。" := Verify.existingSchemaText e
reading_phrase pcProgramLean (P : Verify.Program) : "{P}を書いた Lean のソース" := Verify.programLean P

end Flowtract.Words
