import Flowtract.Words.Parts.Syntax
import Flowtract.Words.Parts.ScriptRead
import Flowtract.Words.EngineArtifact
import Flowtract.Words.Conversion
import Flowtract.GoogleSql.Tree.Script.Rounding
import Flowtract.GoogleSql.Tree.Script.Asked

/-!
# Words for what is decided from the artifact instead of being asked for (`Tree.roundingNotes_iff`, `Translate.step_layout`, `Translate.step_collation`)

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql
namespace Flowtract.Words

reading_noun knLayoutColumn : "句が挙げる列" note "テーブルを作る文の、分割かクラスタ化の句が挙げる列の名前と、その句が受け付ける型。" := Adapter.LayoutColumn
reading_phrase knLayoutName (c : Adapter.LayoutColumn) : "{c}の名前" := c.name
reading_phrase knLayoutTypes (c : Adapter.LayoutColumn) : "{c}に句が受け付ける型の名前の一覧" := c.types
reading_phrase knLayoutSplits (c : Adapter.LayoutColumn) : "{c}で、日付か時刻で分割するかどうか" note "整数の範囲で分割するなら偽。クラスタ化の句の列なら値なし。" := c.splits
reading_phrase knLayoutMk (n : String) (ts : List String) (b : Option Bool) : "名前：{n}、受け付ける型：{ts}、日付か時刻での分割：{b}からなる、句が挙げる列" := Adapter.LayoutColumn.mk n ts b
reading_phrase knClauses (n : Adapter.RawNode) : "{n}のテーブルを作る文の、列の一覧の後に書かれる、分割とクラスタ化の句" := n.clauses
reading_phrase knOptions (n : Adapter.RawNode) : "{n}のテーブルかビューを作る文の OPTIONS に書く設定の、名前と値の一覧" := n.options
reading_phrase knUncompared (m : Proto.Msg) : "答え{m}から、契約と比べるために書き足した設定を除いたもの"
  note "クエリの列を契約の列と比べるための設定 dbt_query を持つ文では、OPTIONS のうち既定の丸め方のほかを除く。ほかの答えは、そのまま。" := GoogleSql.Tree.uncompared m
reading_phrase knDbtClauses (e : Adapter.Json) : "dbt のモデル{e}のテーブルを作る文の、分割とクラスタ化の句" := Adapter.Dbt.clausesOf e
reading_phrase knDataformClauses (t : Adapter.Json) : "Dataform のテーブル{t}を作る文の、分割とクラスタ化の句" := Adapter.Dataform.clausesOf t
reading_phrase knStoredAs (p : Option String) (c : List String) : "分割の句{p}、クラスタ化の句に書く文字列{c}を、テーブルを作る文に書く形につないだ文字列" := Adapter.storedAs p c
reading_phrase knParens (n : Adapter.RawNode) : "{n}のテーブルを作る文が、クエリを括弧で囲むかどうか" := n.wrapped
reading_phrase knWholeText (n : Adapter.RawNode) (q : String) : "クエリ{q}から{n}のテーブルかビューを作る文"
  note "契約の列と主キー、分割とクラスタ化の句、OPTIONS を、設定から書く。ビューも、テーブルを作る文として書く。" := n.wholeText q
reading_phrase knBareStatement (s : String) : "文{s}から、終わりの空白、注釈、セミコロンを除いたもの" := Adapter.bareStatement s
reading_phrase knCreations (n : Adapter.RawNode) : "{n}の作成と全件更新のために、ツールが設定から書く、テーブルを作る文の、解析する形と送る形の組の一覧" := n.creations
reading_phrase knSent (x : Translate.Mentioned) : "{x}について解析を求める文" := x.sent
reading_phrase knCreatedQuery (m : Proto.Msg) : "答え{m}がテーブルを作る文のものなら、その中の問い合わせ"
  note "ほかの答えと、問い合わせのほかの部分がテーブルを読む答えでは、答えのまま。" := GoogleSql.Tree.createdQuery m
reading_phrase knUndecorated (m : Proto.Msg) : "答え{m}がテーブルを作る文のものなら、既定の丸め方のほかの OPTIONS を除いたもの" := GoogleSql.Tree.undecorated m
reading_phrase knOwn (t : Translate.Desk) : "{t}で、ツールが設定から書く、テーブルを作る文の、解析する形と送る形の組の一覧" := t.own
reading_phrase knView (t : Translate.Desk) (it : GoogleSql.Tree.Script.Item) (m : Proto.Msg) : "文{it}の答え{m}のうち、文の意味として読むもの（環境は{t}）"
  note "ツールが設定から書いた文では、OPTIONS を除いたもの。" := t.view it m
reading_phrase knReads (t : Translate.Desk) (s : GoogleSql.Tree.Scope) (it : GoogleSql.Tree.Script.Item) (m : Proto.Msg) :
    "文{it}を、答え{m}から読んだ結果（環境は{t}、前に見えるものは{s}）" := t.reads s it m
reading_phrase knCarries (c : Adapter.LayoutColumn) (d : String × Core.SqlType) : "出力の列{d}が、句が挙げる列{c}と同じ名前で、句の受け付ける型を持つかどうか"
  note "名前は、大文字と小文字を区別しない。" := Translate.carries c d
reading_noun knClusterTypes : "クラスタ化の句が受け付ける型の名前の一覧" := Adapter.clusterTypes
reading_phrase knClusterColumns (ts : List String) : "クラスタ化の句に書かれる文字列{ts}が挙げる列の一覧" := Adapter.clusterColumns ts
reading_noun knPartitionArg : "分割の式で、列の後に続くもの" := GoogleSql.PartitionArg
reading_phrase knPartitionAlone : "列の後に、何も続かないこと" := GoogleSql.PartitionArg.alone
reading_phrase knPartitionUnit (us : List Schema.PartitionUnit) : "列の後に、時刻の単位{us}のどれかが続くこと" := GoogleSql.PartitionArg.unit us
reading_phrase knPartitionRange : "列の後に、整数の範囲の配列が続くこと" := GoogleSql.PartitionArg.range
reading_noun knPartitionFormNoun : "分割の式の形" := GoogleSql.PartitionForm
reading_noun knPartitionForms : "クエリから作るテーブルの分割の式として、BigQuery の文書が挙げる形の、根拠の付いた一覧" := GoogleSql.partitionForms
reading_phrase knPartitionFormOf (f : Option String) : "関数の名前{f}の、分割の式の形" note "名前なしは、列だけの式。文書が挙げなければ値なし。" := GoogleSql.partitionForm? f
reading_phrase knPartitionFormText (x : GoogleSql.PartitionForm) : "分割の式の形{x}を、理由の文に書くための文字列" := x.text
reading_noun knPartitionTexts : "分割の式の形のすべてを並べた文字列" := GoogleSql.partitionTexts
reading_noun knIngestionColumns : "取り込みの時刻による分割を表す疑似列の、根拠の付いた名前の一覧" := GoogleSql.ingestionColumns
reading_phrase knIsIngestionColumn (n : String) : "{n}が、取り込みの時刻の疑似列の名前かどうか" := GoogleSql.isIngestionColumn n
reading_noun knIngestedForms : "取り込みの時刻による分割の式を、クエリから作るテーブルについて断る、根拠の付いた理由" := GoogleSql.ingestedForms
reading_phrase knPartitionProblem (s : String) : "分割の式として読めない文字列{s}を断る理由" := Adapter.Dataform.partitionProblem s
reading_phrase knPartitionTypes (s : String) : "分割の式{s}が、列に受け付ける型の名前の一覧" := Adapter.Dataform.partitionTypes s
reading_phrase knDbtLayout (e : Adapter.Json) : "dbt のモデル{e}のテーブルを作る文の、分割とクラスタ化の句が挙げる列の一覧" := Adapter.Dbt.layoutOf e
reading_phrase knHasText (t : Core.SqlType) : "型{t}が、STRING か、STRING を要素か項目に持つ型かどうか" := t.hasText
reading_phrase knAnyText (fs : List (String × Core.SqlType)) : "項目{fs}のどれかの型が、STRING を持つかどうか" := Translate.anyText fs
reading_phrase knTextColumn (s : Tree.Stmt) : "文{s}の出力に、文字列を持つ列があるかどうか" := Translate.hasTextColumn s
reading_phrase knStoresText (s : Tree.Stage) : "処理{s}のどれかの文の結果に、文字列を持つ列があるかどうか" note "途中のテーブル、後で消すテーブル、テンポラリテーブル、変数を作る文も数える。" := s.storesText
reading_phrase knPlansOf (s : Core.Stage) : "処理{s}の問い合わせの計画の並び" := Translate.Delivered.plansOf s
reading_noun knCollationPremise : "テーブルを作るデータセットに既定の照合順序が無いという前提の文" := Translate.defaultCollationPremise
reading_phrase knToEven (t : Tree.Ty) (e : Tree.Expr) (s : Int) : "{e}の値を、型{t}のまま、小数点以下 {s} 桁に、ちょうど中間なら偶数の側へ丸める式" := Tree.roundedToEven t e s
reading_phrase knRoundingWritten (m : Proto.Msg) : "設定の値{m}に定数で書かれた丸め方が、ROUND_HALF_EVEN かどうか" note "公式文書が挙げる 2 つのどちらでもなければ値なし。" := Tree.roundingWritten m
reading_phrase knRoundingOf (n : String) (os : List Tree.RawOption) : "設定の並び{os}で、名前が{n}のものに書かれた丸め方が、ROUND_HALF_EVEN かどうか" note "書かれていなければ値なし。" := Tree.roundingOf n os
reading_phrase knColumnReasons (c : Tree.RawColumn) : "新しい列{c}の設定を断る理由の一覧" := Tree.columnReasons c

reading_noun knSettledRules : "絞り込みの値に使えると確かめた関数の名前の、根拠の付いた一覧" := Tree.settledFns
reading_noun knColumnForm : "分割の列を引数とする関数の形" := Tree.ColumnForm
reading_noun knColumnForms : "分割の列の絞り込みと認められる関数の形の、根拠の付いた一覧" := Tree.columnForms
reading_noun knColumnCast : "分割の列の絞り込みと認められる型変換の、根拠の付いた規則" := Tree.columnCast
reading_noun knDateUnits : "日付についての関数が取る単位の一覧" := Tree.dateUnits
reading_noun knTimeUnits : "TIMESTAMP_TRUNC が取る単位の一覧" := Tree.timeUnits
reading_noun knSlot : "分割の列を変える関数の、引数 1 つの形" := Tree.Slot
reading_phrase knSlotFits (t : String) (x : Tree.Slot) (e : Tree.Expr) : "{e}が、型{t}の列についての、引数の形{x}に当たるかどうか" := x.fits t e
reading_phrase knFormColumn (x : Tree.ColumnForm) (f : Tree.Fn) (as : List Tree.Expr) : "関数{f}の引数{as}での呼び出しが形{x}に当たるときの、その列の識別番号" note "当たらなければ値なし。" := x.column? f as
reading_noun knMembership : "絞り込みと認められる IN UNNEST の、根拠の付いた名前" := Tree.membership
reading_noun knComparisons : "絞り込みと認められる比べ方の、根拠の付いた一覧" := Tree.comparisons
reading_noun knSettledFns : "絞り込みの値に使えると確かめた関数の、名前の一覧" := Tree.beforehandFns
reading_phrase knSettled (e : Tree.Expr) : "{e}の値が、実行の前に決まっているかどうか" note "定数、スクリプトの変数と、それらからの簡単な計算。" := e.beforehand
reading_phrase knAllSettled (es : List Tree.Expr) : "{es}のどれもの値が、実行の前に決まっているかどうか" := Tree.Expr.allBeforehand es
reading_phrase knFixed (e : Tree.Expr) : "{e}が、NULL でない定数かどうか" := e.fixed
reading_phrase knVaries (is : List Tree.ColId) (e : Tree.Expr) : "{e}が、番号{is}の列をそのまま渡すか、定数にならないと確かめた形で計算したものかどうか" note "その形は、COALESCE、足し算、掛け算、型の変換で、NULL でない定数と合わせたもの。" := e.varies is
reading_phrase knAnyVaries (is : List Tree.ColId) (es : List Tree.Expr) : "{es}の少なくとも 1 つが、番号{is}の列をそのまま渡すか、定数にならないと確かめた形で計算したもので、残りが NULL でない定数かどうか" := Tree.Expr.anyVaries is es
reading_phrase knAggVaries (is : List Tree.ColId) (a : Tree.Agg) : "{a}が、番号{is}の列をそのまま渡すか、定数にならないと確かめた形で計算したものの、最大値かどうか" := a.varies is
reading_phrase knTableColumns (vs : List (String × Option (List String))) (ws : List (String × Option (List Bool))) (s : Tree.Scan) : "走査{s}のどの行もテーブルの行から作られるときの、テーブルの列をそのまま渡すか、定数にならないと確かめた形で計算した列の番号（WITH の名前についての同じこと：{ws}、ビューについての同じこと：{vs}）" := Tree.Scan.tableColumns vs ws s
reading_phrase knSideColumns (vs : List (String × Option (List String))) (ws : List (String × Option (List Bool))) (n : Nat) (is : List (Tree.Scan × List Tree.Col)) : "UNION ALL の{n}個の列のそれぞれが、{is}のどの側でもテーブルの列をそのまま渡すか、定数にならないと確かめた形で計算したものかどうか（WITH の名前についての同じこと：{ws}、ビューについての同じこと：{vs}）" := Tree.Scan.sideColumns vs ws n is
reading_phrase knJoined (e : Tree.Expr) : "条件{e}の AND でつないだ条件のうち、列と列が等しいというものの、2 つの列の番号の組" := e.joined
reading_phrase knTableOutput (vs : List (String × Option (List String))) (s : Tree.Stmt) : "問い合わせ文{s}の出力する列のうち、テーブルの列をそのまま渡すか、定数にならないと確かめた形で計算したものの名前（ビューについての同じこと：{vs}）" := s.tableOutput vs
reading_phrase knViewColumns (ds : List Translate.Done) : "ノード{ds}のうちのビューの名前と、その列のうち、テーブルの列をそのまま渡すか、定数にならないと確かめた形で計算したものの名前の一覧" := Translate.viewColumns ds
reading_phrase knEntryColumns (vs : List (String × Option (List String))) (ws : List (String × Option (List Bool))) (es : List (String × Tree.Scan)) : "{ws}に、WITH の問い合わせ{es}の名前と、その列がテーブルの列をそのまま渡すか、定数にならないと確かめた形で計算したものかを加えたもの（ビューについての同じこと：{vs}）" := Tree.Scan.entryColumns vs ws es
reading_phrase knPrunes (e : Tree.Expr) : "条件{e}が、実行の前に決まっている値と比べて絞る列の番号の一覧"
  note "AND でつないだ条件のうち、1 つの列だけを参照するもの。OR でつないだ条件は、どの側もが同じ列だけについての条件のときに限る。" := e.prunes
reading_phrase knOnly (e : Tree.Expr) : "条件{e}が、どの部分でも絞る列の番号の一覧" note "AND か OR でつないだ条件では、そのどれもが絞る列。" := e.restricts
reading_phrase knComparedColumn (f : Tree.Fn) (as : List Tree.Expr) : "関数{f}を引数{as}で呼ぶ条件が、1 つの列だけについての絞り込みと認める形なら、その列の番号" := Tree.Expr.compared? f as
reading_phrase knNullTests (e : Tree.Expr) : "条件{e}の部分のうち、列そのものの IS NULL、IS NOT NULL、NOT IN である部分の、列の番号の一覧" := e.nullTests
reading_noun knAlone : "観察だけによって絞り込みと認める条件の、関数の名前の一覧" := Tree.columnAlone
reading_phrase knAloneOf (f : Tree.Fn) (as : List Tree.Expr) : "関数{f}を引数{as}で呼ぶ条件が、列そのものの IS NULL、IS NOT NULL、!=、NOT IN なら、その列の番号" := Tree.Expr.columnAlone? f as
reading_phrase knGuarded (t : String) (c : Option String) (ids : List Tree.ColId) (s : Tree.Scan) :
    "走査{s}の中で、テーブル{t}を読むところが、どれも列{c}を絞っているかどうか（外側の条件が絞っている列の番号：{ids}）" := Tree.Scan.pruned t c ids s
reading_phrase knStageGuarded (t : String) (c : Option String) (s : Tree.Stage) :
    "処理{s}のどの文でも、テーブル{t}を読むところが、どれも列{c}を絞っているかどうか" := Tree.Stage.pruned t c s
reading_phrase knIsCopy (s : Tree.Scan) : "走査{s}が、COPY か CLONE の文の、元の読み取りかどうか" := s.isCopy
reading_noun knCopyAlias : "COPY と CLONE の元の読み取りに付ける別名" := Tree.copyAlias
reading_phrase knOnlyCopies (t : String) (s : Tree.Stage) : "処理{s}がテーブル{t}を読むところが、どれも COPY か CLONE の元の読み取りかどうか" := Tree.Stage.onlyCopies t s
reading_phrase knAllScans (p : Tree.Scan → Bool) (s : Tree.Stage) : "処理{s}のどの文の走査も、条件{p}に合うかどうか" := s.allScans p
reading_noun knOpenRead : "絞り込みの無い読み取り" note "テーブルを読むところのうち、上のどの条件も、分割の列を、絞り込みと認める形で絞っていないもの。" := Tree.OpenRead
reading_phrase knOpenCarried (r : Tree.OpenRead) : "{r}の分割の列を持つ列の番号" := r.carried
reading_phrase knOpenMk (c : List Tree.ColId) : "分割の列を持つ列が{c}である、絞り込みの無い読み取り" := Tree.OpenRead.mk c
reading_phrase knIsZeroCount (e : Option Tree.Expr) : "行数の指定{e}が、0 かどうか" := Tree.isZeroCount e
reading_phrase knFiltering (cs : List Tree.ColId) (e : Tree.Expr) : "条件{e}が、列{cs}のどれかを、絞り込みと認める形で絞っているかどうか" := e.filtering cs
reading_phrase knReached (f : Tree.Fn) (as : List Tree.Expr) : "関数{f}の引数{as}のそれぞれを、計算しうるかどうか" note "定数のために計算しない引数だけが、偽になる。並びが足りない分は、計算しうる。" := Tree.Expr.reached f as
reading_phrase knScanDirect (s : Tree.Scan) : "走査{s}が、テーブルの行を選ぶ、列を計算する、結合することだけで行を作り、式に副問い合わせが無いかどうか" := s.direct
reading_phrase knReachedPruned (t : String) (k : Option String) (ms : List Bool) (as : List Tree.Expr) : "式{as}のうち{ms}が計算しうるとするものの中で、テーブル{t}を読むところが、どれも列{k}を絞っているかどうか" := Tree.Expr.reachedPruned t k ms as
reading_phrase knOpenLost (r : Tree.OpenRead) : "読み取り{r}の、分割の列がどの列にも残らない段の後の形" := r.lost
reading_phrase knOpenThrough (h : Tree.Head) (cs : List (Tree.Col × Tree.Expr)) (r : Tree.OpenRead) : "読み取り{r}の、列{cs}を計算して列{h}を渡す段の後の形" := r.through h cs
reading_phrase knOpenJoined (k s : String) (e : Option Tree.Expr) (rs : List Tree.OpenRead) : "種類{k}で条件{e}の結合の片方の側（その側の行をすべて残す種類：{s}）の読み取り{rs}の、結合の後の形" := Tree.OpenRead.joined k s e rs
reading_phrase knOpenUnder (a : Tree.Expr) (rs : List Tree.OpenRead) : "読み取り{rs}のうち、条件{a}が分割の列を絞らないもの" := Tree.OpenRead.under a rs
reading_phrase knOpenRenamed (a b : List Tree.Col) (r : Tree.OpenRead) : "読み取り{r}の、列{a}を、同じ位置の{b}に置き換えた形" := r.renamed a b
reading_phrase knNestedIn (rs : List Tree.OpenRead) : "副問い合わせの読み取り{rs}を、式を計算する段の読み取りにしたもの" := Tree.nestedIn rs
reading_phrase knExprOpen (t : String) (k : Option (List String)) (ws : List (String × List Tree.Col × List Tree.OpenRead)) (e : Tree.Expr) :
    "式{e}の中の副問い合わせがテーブル{t}を読むところのうち、名前が{k}の列についての絞り込みの無いもの（WITH の名前：{ws}）" := Tree.Expr.openReads t k ws e
reading_phrase knScanOpen (t : String) (k : Option (List String)) (ws : List (String × List Tree.Col × List Tree.OpenRead)) (s : Tree.Scan) :
    "走査{s}がテーブル{t}を読むところのうち、名前が{k}の列についての絞り込みの無いもの（WITH の名前：{ws}）" := Tree.Scan.openReads t k ws s
reading_phrase knOpenColumns (t : String) (k : Option (List String)) (s : Tree.Stmt) :
    "問い合わせ{s}がテーブル{t}を読むところのうち、名前が{k}の列についての絞り込みの無いもののそれぞれの、分割の列を持つ出力の列の名前" := s.openColumns t k
reading_phrase knStmtChecksKey (s : Tree.Stmt) : "問い合わせ{s}の出力が、宣言されたキーを確かめる列の名前の列 1 つかどうか" := s.checksKey
reading_phrase knNodeKeyedIn (xs : List Tree.Node) (x : Tree.Node) : "文の並び{xs}の中の{x}が、宣言されたキーを確かめるために Flowtract が加えたものかどうか" := x.keyedIn xs
reading_phrase knCommandChecksKey (c : Tree.Command) : "文{c}が、宣言されたキーを確かめるために Flowtract が加えたものかどうか" := c.checksKey
reading_phrase knItemSent (v : Tree.Env) (s : Tree.Scope) (it : Tree.Script.Item) (m : Proto.Msg) (cs : List Tree.Command) :
    "文{it}を答え{m}から読んだ並び{cs}のうち、BigQuery に送られるもの（環境：{v}、文の前に見えるもの：{s}）" := it.sent v s m cs
reading_phrase knKeyed (t : Tree.Target) (k : Option String) : "変えるテーブル{t}の、名前が{k}の列の番号" := t.keyed k
reading_phrase knSplits (t : Tree.Target) (k : Option String) : "変えるテーブル{t}の、分割の列{k}の番号（分からなければ、どの列も）" := t.splits k
reading_phrase knLacks (t : Tree.Target) (k : Option String) (e : Tree.Expr) : "条件{e}が、FALSE でもなく、テーブル{t}の分割の列{k}を絞ってもいないかどうか" := t.lacks k e
reading_phrase knFiltered (t : Tree.Target) (k : Option String) (e : Tree.Expr) : "条件{e}が、FALSE か、テーブル{t}の分割の列{k}を絞り込みと認める形で絞っている" note "分割の列が分からなければ、どの列を絞っていてもよい。" := t.Filtered k e
reading_phrase knKindText (c : Tree.Command) : "文{c}の種類と、書き込むテーブルを示す文字列" := c.kindText
reading_phrase knUnsettled (ds : List Translate.Done) (x d : Translate.Done) :
    "ノード{x}の文のうち、{d}のテーブルを（絞らないビューを通すものも）、絞っていると分からない形で読むか変えるものを名指す文字列の一覧（すべてのノード：{ds}）" := x.unsettled ds d
reading_phrase knLeftOpen (ds : List Translate.Done) (d : Translate.Done) (a : String × Tree.Command) :
    "文とそのテーブルの名前の組{a}が、{d}のテーブルか、それを絞らずに読むビューを、絞っていると分からない形で読むか変えるかどうか（すべてのノード：{ds}）" := Translate.leftOpen ds d a
reading_phrase knOpenViews (ds : List Translate.Done) (d : Translate.Done) : "ノード{ds}のうち、{d}のテーブルを絞らずに読む、論理ビューとマテリアライズドビューの名前" := Translate.openViews ds d
reading_phrase knStatesOf (n : String) : "ノード{n}のテーブルの、モデルの中での名前のすべて" := Translate.statesOf n
reading_phrase knCountedOn (p : String → Bool) (vs : List (String × Tree.Command)) : "文の一覧{vs}のうち、テーブルの名前が条件{p}に合うものと、それが何番目かを述べる文字列" := Translate.countedOn p vs
reading_phrase knViewReads (d : Translate.Done) (ds : List Translate.Done) : "ノード{ds}のうちの論理ビューとマテリアライズドビューの名前と、それが{d}のテーブルを絞らずに読むところごとの、分割の列を持つビューの列の名前" := Translate.viewReads d ds
reading_phrase knViewPasses (d : Translate.Done) (ds : List Translate.Done) : "ノード{ds}のうちの論理ビューとマテリアライズドビューの名前と、読み手がその列だけを絞れば{d}のテーブルを絞っていると分かる、ビューの列の名前" := Translate.viewPasses d ds
reading_phrase knNarrows (ps : List (String × List String)) (x : Translate.Done) (v : String) : "ノード{x}のどの文も、ビュー{v}を、{ps}が挙げるその列のどれかで絞って読むかどうか" := x.narrows ps v
reading_phrase knBreaksDemand (ds : List Translate.Done) (d : Translate.Done) (a : String × Tree.Command) :
    "文とそのテーブルの名前の組{a}が、{d}のテーブルの要求する絞り込みを、していないかどうか（すべてのノード：{ds}）" := Translate.breaksDemand ds d a
reading_phrase knUnsettledText (ds : List Translate.Done) (d : Translate.Done) (xs : List Translate.Done) : "ノード{xs}の文のうち、{d}のテーブルの絞り込みを、していると分からないものを名指す句（すべてのノード：{ds}）" := Translate.unsettledText ds d xs
reading_phrase knDmlUnfiltered (t : Tree.Target) (k : Option String) (d : Tree.Dml) : "行を変える文{d}が、列{k}での絞り込みを要求するテーブル{t}の行を選ぶ条件に、その絞り込みが無いとみなすかどうか" := d.unfiltered t k
reading_phrase knDmlOpen (n : String) (k : Option (List String)) (d : Tree.Dml) : "行を変える文{d}が、式とソースの行の中でテーブル{n}を読むところのうち、名前が{k}の列についての絞り込みの無いもの" := d.openReads n k
reading_phrase knCommandOpen (n : String) (k : Option (List String)) (c : Tree.Command) : "文{c}がテーブルかビュー{n}を読むところのうち、名前が{k}の列についての絞り込みの無いもの" := c.openReads n k
reading_phrase knCommandUnfiltered (n : String) (k : Option String) (c : Tree.Command) :
    "文{c}が、列{k}での絞り込みを要求するテーブル{n}を、BigQuery が断るとみなす形で読むか変えるかどうか" := c.unfiltered n k
reading_phrase knCommandUngated (c : Tree.Command) : "文{c}から、一部の道でだけ実行する条件を除いたもの" := c.ungated
reading_phrase knExprNever (e : Tree.Expr) : "条件{e}が、定数 FALSE か、FALSE を AND でつないだものかどうか" := e.isNever
reading_phrase knNullOnly (cs : List Tree.ColId) (e : Tree.Expr) : "条件{e}が、列{cs}のどれかが NULL かどうかだけを調べるかどうか" := e.nullOnly cs
reading_phrase knOpenFault (ds : List Translate.Done) : "ノード{ds}のうち、絞り込みを要求するテーブルを、BigQuery が断るとみなす形で読むか変えるものと、断る理由（無ければ値なし）" := Translate.openFault? ds
reading_phrase knCompared (n : Adapter.RawNode) : "{n}を作る前に、ツールがクエリの列と比べる契約の列" := n.compared
reading_phrase knFilterReader (a t : String) : "ノード{a}が、絞り込みを要求するテーブル{t}を読むことについての警告" := Adapter.filterReader a t
reading_phrase knFilterOn (n : Adapter.RawNode) : "{n}のテーブルが読む問い合わせに絞り込みを要求するときの、分割の列" note "要求しなければ値なし。" := n.filterOn
reading_noun knFilterOutside : "検証しない問い合わせにも絞り込みが要るという前提の文" := Adapter.filterOutside
reading_phrase knUnfiltered (d : Translate.Done) (ds : List Translate.Done) : "ノード{ds}のうち、{d}のテーブルが要求する絞り込みをしていると分からないものの名前" := Translate.unfiltered d ds
reading_phrase knAddUnfiltered (d : Translate.Done) (ps : List (String × List String)) (out : List String) (x : Translate.Done) : "{d}のテーブルが要求する絞り込みをしていないノードの一覧{out}に、ノード{x}を調べて加えた結果（ビューの渡す分割の列：{ps}）" := Translate.addUnfiltered d ps out x
reading_phrase knCopies (d : Translate.Done) (t : String) : "{d}が、スクリプトの外のテーブル{t}を LIKE、COPY、CLONE の元にするかどうか" := d.copies t
reading_phrase knFilters (x d : Translate.Done) (t : String) : "ノード{x}が、テーブル{t}を、{d}の分割の列で絞ってだけ読むか、写す元としてだけ読むかどうか" := x.filters d t
reading_phrase knSplitColumns (t : Schema.Table) : "宣言{t}のテーブルのありうる分割と、それぞれで分割を表す列の名前の一覧" note "取り込みの時刻の分割には、名前が 2 つある。" := Translate.splitColumns t
reading_phrase knVisitsTo (ds : List Translate.Done) (x : Translate.Done) (t : String) : "ノード{x}の文のうち、テーブル{t}かその過去の版を読むか変えるものと、文に書かれた名前の一覧（ノード{ds}のうちほかのものか、同じスクリプトが作った後の読み取りを除く）" := x.visitsTo ds t
reading_phrase knHanded (ds : List Translate.Done) (x : Translate.Done) (t : String) : "ノード{ds}のうち、{x}のほかのもののスクリプトが、テーブル{t}を作って残すかどうか" := Translate.handed ds x t
reading_phrase knNamesOf (x : Translate.Done) (n : String) : "ノード{x}の文が、{n}という名前のテーブルかビューを名前で挙げるかどうか" := x.names n
reading_phrase knVisits (x : Translate.Done) : "ノード{x}の文が読むか変えるテーブルの、文に書かれた名前と、その文の一覧" := x.visits
reading_phrase knScopeVisits (s : Tree.Scope) : "{s}のうち、ここまでの文が読むか変える、スクリプトがそれまでに作ったものでないものと、パイプラインのテーブルの、名前と、その文の一覧" := s.visits
reading_phrase knTouched (x : Translate.Done) : "ノード{x}のスクリプトの文が書くか、作るか、消すテーブルの名前の一覧" := x.touched
reading_phrase knScopeTouched (s : Tree.Scope) : "{s}のうち、ここまでの文が書くか、作るか、消すテーブルの名前の一覧" := s.touched
reading_phrase knScopeCommands (s : Tree.Scope) : "{s}のうち、ここまでの文のすることの一覧" := s.commands
reading_phrase knCommands (x : Translate.Done) : "ノード{x}のスクリプトの文のすることの一覧" := x.commands
reading_phrase knSplitsParts (x : Translate.Done) : "ノード{x}のスクリプトの、書かれた 1 つの文を、読んだものでは 2 つ以上に分けてあるか" := x.splits
reading_phrase knSureOf (vs : List (String × Option (List String))) (ds : List Translate.Done) (x : Translate.Done) (t : Schema.Table) : "ノード{x}が、宣言{t}のテーブルを読むか変えるどの文でも、同じ 1 つのありうる分割を表す列を絞っているかどうか（すべてのノード：{ds}、ビューの列のうちテーブルから来るもの：{vs}）" note "条件の要らない文は、数えない。" := x.sureOf vs ds t
reading_phrase knSplitStated (t : Schema.Table) : "宣言{t}から、分割の列が分かるかどうか" := Translate.splitStated t
reading_phrase knTakenAs (vs : List (String × Option (List String))) (ds : List Translate.Done) (x : Translate.Done) (t : Schema.Table) : "分割の列が宣言{t}から分からないとき、条件の要るどの文でもノード{x}が絞っている、そのテーブルの列の名前（すべてのノード：{ds}、ビューの列のうちテーブルから来るもの：{vs}）" := x.takenAs vs ds t
reading_phrase knColumnPremises (fs : List String) (ds : List Translate.Done) : "分割の列が宣言から分からない入力テーブルを絞っている列についての、ノード{ds}の名前と前提の文の一覧（ファイルから作るテーブル：{fs}）" := Translate.columnPremises fs ds
reading_noun knColumnInputStart : "絞っている列が分割の列であることについての前提の文のうち、テーブルの一覧より前の部分" := Tree.columnInputStart
reading_noun knColumnInputEnding : "絞っている列が分割の列であることについての前提の文のうち、テーブルの一覧より後の部分" := Tree.columnInputEnding
reading_phrase knColumnInput (t : String) (cs : List String) : "テーブル{t}と、それを絞っている列{cs}を並べた、前提の文の 1 項目" := Tree.columnInput t cs
reading_phrase knColumnInputNote (ts : List String) : "テーブルとそれを絞っている列の一覧{ts}について、その列が分割の列であることについての前提の文" := Tree.columnInputNote ts
reading_phrase knPassesOn (x : Translate.Done) : "ノード{x}が、論理ビューかマテリアライズドビューかどうか" := x.passesOn
reading_phrase knThroughText (ds : List Translate.Done) (v : String) : "読むのに通すビュー{v}を、種類とともに名指す文字列（すべてのノード：{ds}）" := Translate.throughText ds v
reading_phrase knIsView (x : Translate.Done) : "ノード{x}が論理ビューかどうか" := x.isView
reading_phrase knAddOpen (vs : List (String × Option (List String))) (ds : List Translate.Done) (t : Schema.Table) (out : List String) (x : Translate.Done) : "絞っていると分からない形で、宣言{t}のテーブルを読むか変えるノードの一覧{out}に、ノード{x}を調べて加えた結果（すべてのノード：{ds}、ビューの列のうちテーブルから来るもの：{vs}）" := Translate.addOpen vs ds t out x
reading_phrase knOpenReaders (vs : List (String × Option (List String))) (ds : List Translate.Done) (t : Schema.Table) : "ノード{ds}のうち、宣言{t}のテーブルを、（ビューを通すものも含めて）絞っていると分からない形で読むものの名前（ビューの列のうちテーブルから来るもの：{vs}）" := Translate.openReaders vs ds t
reading_phrase knOuterTables (fs : List String) (ds : List Translate.Done) : "ノード{ds}の読む宣言されたテーブルのうち、ノードのテーブルでも、ファイルから作るテーブル{fs}でもないものの一覧" := Translate.outerTables fs ds
reading_noun knOpenInputStart : "絞り込みを要求しないことについての前提の文のうち、テーブルの一覧より前の部分" := Tree.openInputStart
reading_noun knOpenInputEnding : "絞り込みを要求しないことについての前提の文のうち、テーブルの一覧より後の部分" := Tree.openInputEnding
reading_phrase knOpenInputNote (ts : List String) : "絞っていると分からない形で読むか変えるテーブル{ts}が、絞り込みを要求しないことについての前提の文" := Tree.openInputNote ts
reading_phrase knThereTakenNote (s : String) (w : Bool) : "文が書きもする、LIKE、COPY、CLONE の元{s}に、期限が無いという前提の文（絞り込みの要求も引き継ぐか：{w}）" := Tree.thereTakenNote s w
reading_phrase knCommandMentions (c : Tree.Command) : "文{c}が読むか、その行を変えるテーブルの、文に書かれた名前の一覧" := c.mentions
reading_phrase knCommandSure (vs : List (String × Option (List String))) (n : String) (k : Option String) (c : Tree.Command) : "文{c}が、名前{n}のテーブルを読むか変えるどのところでも、列{k}についての絞り込みの要求を満たすと分かるかどうか（ビューの列のうちテーブルから来るもの：{vs}）" note "列の値が無ければ、条件が要らないと分かるかどうか。" := c.sure vs n k
reading_phrase knVisitsOf (s : Tree.Scope) (c : Tree.Command) : "文{c}が読むか変えるテーブルのうち、スクリプトがそれまでに作ったものでないものと、パイプラインのテーブルの、名前と、その文の一覧（文の前に見えるもの：{s}）" := s.visitsOf c
reading_phrase knDmlMentions (d : Tree.Dml) : "行を変える文{d}が、式とソースの行の中で名前で挙げるテーブルの一覧" := d.mentions
reading_phrase knDmlPruned (n : String) (k : Option String) (d : Tree.Dml) : "行を変える文{d}の中の式とソースの行が、名前{n}のテーブルを、列{k}を絞ってだけ読むかどうか" := d.pruned n k
reading_phrase knDmlFilters (vs : List (String × Option (List String))) (t : Tree.Target) (k : Option String) (d : Tree.Dml) : "行を変える文{d}が、変えるテーブル{t}の列{k}を、絞り込みの要求を満たすと分かる形で絞っているかどうか（ビューの列のうちテーブルから来るもの：{vs}）" := d.filters vs t k
reading_phrase knOpenInputs (os : List (String × List String)) (ds : List Translate.Done) (x : Translate.Done) : "ノード{x}の前提が挙げる、絞っていると分からない形で読む入力テーブルの名前の一覧（すべてのノード：{ds}、テーブルと、それを開いて読むノードの組：{os}）" := Translate.openInputs os ds x
reading_phrase knOpenTables (fs : List String) (ds : List Translate.Done) : "ノード{ds}の作らない、ファイル{fs}のものでもないテーブルの名前と、それを、絞っていると分からない形で読むか変えるノードの名前の組の一覧" := Translate.openTables fs ds
reading_phrase knOpenPremises (fs : List String) (ds : List Translate.Done) : "入力テーブルの絞り込みについての、ノード{ds}の名前と前提の文の一覧（ファイルから作るテーブル：{fs}）" := Translate.openPremises fs ds
reading_phrase knColumnText (d : Translate.Done) : "{d}のテーブルの分割の列を名指す句（分からなければ空）" := Translate.columnText d
reading_phrase knDemandsFilter (ds : List Translate.Done) (k : Nat) (s : String) : "ノード{ds}の作るテーブル{s}が、パーティションの条件を要求するかどうか（引き継ぎは{k}回まで）" := Translate.demandsFilter ds k s
reading_phrase knTakers (d : Translate.Done) (s : String) : "{d}のスクリプトの後に残るテーブルのうち、テーブル{s}の分割と、パーティションの条件の要求を引き継いだものの名前" := d.takers s
reading_phrase knLostFilter (ds : List Translate.Done) (d : Translate.Done) (s : Tree.Taken) : "ノード{ds}の作る元のテーブル{s}がパーティションの条件を要求し、それを引き継ぐ{d}のテーブルが残っていないときの、断る理由（無ければ値なし）" := Translate.lostFilter? ds d s
reading_phrase knFilterSettled (ds : List Translate.Done) (w : Adapter.Warning) : "読み取りの警告{w}を、変換したノード{ds}の文から分かることに合わせたもの" := Translate.filterSettled ds w

reading_phrase knAssumed (d : Translate.Done) : "{d}のスクリプトが読んだ、LIKE、COPY、CLONE の元のうち、スクリプトから見えないものの一覧" note "それぞれに、文が既定の丸め方を自分で書くかと、パーティションの条件の要求も引き継ぐなら新しいテーブルの名前と、元の分割とクラスタ化に求めることが付く。" := d.assumed
reading_phrase knReplaced (d : Translate.Done) : "{d}のスクリプトが、始まるときに在るかもしれないまま CREATE OR REPLACE TABLE で置き換えるテーブルと、文が求める分割とクラスタ化の一覧" := d.replaced
reading_phrase knOpens (d : Translate.Done) : "{d}を作る実行で、ツールが自分のテーブルを作る文より前に、何も送らないかどうか" := d.opens
reading_phrase knStaticFiles (s : Translate.Static) : "{s}のツールがファイルから行を入れるテーブルの名前の一覧" := s.files
reading_phrase knDrops (s : Translate.Static) : "{s}のツールが、分割かクラスタ化の違う自分のテーブルを、作り直す前に消すかどうか" note "dbt は消し、Dataform は消さない。" := s.drops
reading_phrase knExpects (b : Bool) (d : Translate.Done) : "{d}のスクリプトが、始まるときに在るテーブルについて求める、分割とクラスタ化の一覧（分割の違う自分のテーブルを、ツールが先に消すか：{b}）" note "前の内容を持ち越すノードでは、自分のテーブルのものも入る。ツールが先に消し、その前に何も送らないなら、自分のテーブルを置き換える文のものは入らない。" := d.expects b
reading_phrase knSplitFault (b : Bool) (ds : List Translate.Done) : "ノード{ds}のどれかが、どれかのノードが次の実行の始まりに求めるものと違うか、実行ごとに違いうる、分割かクラスタ化のテーブルを残すときの、断る理由（分割の違う自分のテーブルを、ツールが先に消すか：{b}）" note "無ければ値なし。" := Translate.splitFault? b ds
reading_phrase knKinds (d : Translate.Done) : "{d}のスクリプトの DROP、GRANT、ALTER、索引の文と、ビュー、外部テーブル、モデルを作る文の、対象の名前と、文に書かれた種類の並び" := d.kinds
reading_phrase knKindSaid (k : Dependency.NodeKind) : "種別{k}のノードが、自分の名前に残すものの種類の、文での書き方" note "種別だけからは分からなければ値なし。" := Translate.kindSaid? k
reading_phrase knBesides (r : Adapter.Reading) : "{r}の、ノードのほかにツールが作るもの（最新の版のビューと、ファイルから読み込むテーブル）の名前と種類" := r.besides
reading_phrase knKindOf (bs : List (String × String)) (ns : List Adapter.RawNode) (ms : List Adapter.Maker) (ds : List Translate.Done) (s : String) : "プロジェクトのノード{ns}と、ツールがそのほかに作るもの{bs}と、変換したノード{ds}と、作り手{ms}から分かる、{s}の種類（テーブル、ビュー、マテリアライズドビュー、外部テーブル、モデル）" note "分からなければ値なし。" := Translate.kindOf? bs ns ms ds s
reading_phrase knKindFault (bs : List (String × String)) (ns : List Adapter.RawNode) (ms : List Adapter.Maker) (ds : List Translate.Done) : "ノード{ds}のどれかが、対象を、プロジェクトのノード{ns}と、ツールがそのほかに作るもの{bs}と、作り手{ms}から分かる種類と違う種類で呼ぶ文（DROP、GRANT、ALTER など）を持つときの、断る理由" note "無ければ値なし。" := Translate.kindFault? bs ns ms ds
reading_phrase knOtherThan (bs : List (String × String)) (ns : List Adapter.RawNode) (ms : List Adapter.Maker) (ds : List Translate.Done) (m : String) : "プロジェクトのノード{ns}と、ツールがそのほかに作るもの{bs}と、変換したノード{ds}と、作り手{ms}の、テーブルとビューの名前のうち、モデルの名前{m}と同じものを指しうるもの" note "無ければ値なし。" := Translate.otherThan? bs ns ms ds m
reading_phrase knRounds (n : Adapter.RawNode) : "{n}のテーブルに、設定が既定の丸め方を付けるかどうか" := n.rounds
reading_phrase knLeaves (d : Translate.Done) : "{d}のスクリプトの後に見えるテーブルと、その制限と既定の値の一覧" := d.leaves
reading_phrase knMakes (d : Translate.Done) (s : String) : "{d}が、テーブル{s}を作るかどうか" := d.makes s
reading_phrase knHandsOn (d : Translate.Done) (s : String) (w : Bool) : "{d}の作るテーブル{s}から、LIKE、COPY、CLONE で作るテーブルが引き継ぐもの（文が既定の丸め方を自分で書くか：{w}）" note "無いか、そのノードが作らないテーブルなら、値なし。分割とクラスタ化は含まない。" := d.handsOn s w
reading_phrase knPassedOn (n : Tree.Need) (w : List Tree.Kept × List Tree.Kept) : "分割とクラスタ化{w}のほかを別のテーブルから引き継いだテーブルに求めること{n}が、その元にも及ぶなら、その求めること" note "及ばなければ値なし。" := Translate.passedOn n w
reading_phrase knBreaks (l : Tree.SplitForm) (n : Tree.Need) : "分割とクラスタ化{l}のうち分かっている部分が、求めること{n}に反するかどうか" := Translate.breaks l n
reading_phrase knLayoutBreaks (l : List Adapter.LayoutColumn) (n : Tree.Need) : "設定が宣言する分割とクラスタ化の列{l}が、求めること{n}に反するかどうか" := Translate.layoutBreaks l n
reading_phrase knBreaksNeed (d : Translate.Done) (x : String × Tree.Need) : "{d}の作るテーブルが、テーブルと求めることの組{x}に反するかどうか" := d.breaksNeed x
reading_phrase knNeedsOn (ds : List Translate.Done) (x : String × Tree.Need) : "テーブルと求めることの組{x}から、ノード{ds}が分割とクラスタ化を引き継いだ元のテーブルに及ぶものの一覧" := Translate.needsOn ds x
reading_phrase knAllNeeds (ds : List Translate.Done) (k : Nat) (l : List (String × Tree.Need)) : "求めることの一覧{l}に、ノード{ds}の引き継ぎをたどって及ぶものを、高々{k}回加えたもの" := Translate.allNeeds ds k l
reading_phrase knNeedsOf (ds : List Translate.Done) (x : Tree.Taken) : "元のテーブル{x}に求めることから、ノード{ds}の引き継ぎをたどって及ぶもののすべて" := Translate.needsOf ds x
reading_phrase knBreakText (x : String × Tree.Need) : "テーブルと求めることの組{x}に反するテーブルについての、断る理由の文" := Translate.breakText x
reading_phrase knFilesBreak (fs : List String) (x : String × Tree.Need) : "テーブルと求めることの組{x}が、ファイルから作る、分割の無いテーブル{fs}のどれかに、分割を求めるかどうか" := Translate.filesBreak fs x
reading_phrase knCopiesFit (n : Adapter.RawNode) (o : Option Tree.ScopeTable) (ss : List Tree.Scope) : "分割を複製のジョブで置き換えるノード{n}の、どのスクリプト（後に見えるもの：{ss}）も、作成の後のテーブル（{o}）と同じ、設定どおりの分割とクラスタ化のテーブルを残すと分かっているかどうか" note "複製のジョブを使わないノードでは真。" := Translate.copiesFit n o ss
reading_phrase knUnfitText (fs : List String) (ds : List Translate.Done) (x : Tree.Taken) : "元のテーブル{x}に求めることに、引き継ぎをたどった先の、ノード{ds}か、ファイルから作る{fs}のテーブルが反するときの、断る理由" note "無ければ値なし。たどり切れないときも断る。" := Translate.unfitText? fs ds x
reading_phrase knFollows (ds : List Translate.Done) (x y : String × Tree.Need) : "テーブルと求めることの組{x}が、ノード{ds}の引き継ぎを 0 回以上たどって{y}に及ぶ" := Translate.Follows ds x y
reading_phrase knTakenFault (fs : List String) (ds : List Translate.Done) : "ノード{ds}のどれかが、（ファイルから作るテーブル{fs}を含む）引き継ぐもののあるか、分割とクラスタ化が文の求めることに反するか、自分で後から作る、パイプラインのテーブルを、LIKE、COPY、CLONE の元にしているときの、断る理由" note "無ければ値なし。" := Translate.takenFault? fs ds
reading_phrase knTakenNote (s : String) (w f : Bool) : "LIKE、COPY、CLONE の元{s}に、引き継ぐものが無いという前提の文（文が既定の丸め方を自分で書くか：{w}、絞り込みの要求も引き継ぐか：{f}）" := Translate.takenNote s w f
reading_phrase knKeptNote (t : String) : "前からあるテーブル{t}の分割とクラスタ化が、操作の CREATE TABLE IF NOT EXISTS の書くものと同じであるという前提の文" := Translate.keptNote t
reading_phrase knTakenColumnsNote (t : Schema.Table) : "LIKE、COPY、CLONE の元{t}の列が、宣言のとおりであるという前提の文" := Translate.takenColumnsNote t
reading_phrase knUnlistedTaken (ds : List Translate.Done) (d : Translate.Done) : "ノード{d}が LIKE、COPY、CLONE の元にする宣言されたテーブルのうち、ノード{ds}のどれも作らず、行も読まないもの" := Translate.unlistedTaken ds d
reading_names Flowtract.Translate.taken_columns_named : files => "ファイルのテーブル", done => "変換したノード", x => "読むノード", t => "入力テーブル", cs => "絞っている列", a => "条件の要る文", ts => "前提の一覧", bs => "挙げた列"
reading_names Flowtract.Translate.open_inputs_sound : files => "ファイルのテーブル", done => "変換したノード", x => "読むノード", t => "読むテーブルの宣言", y => "ビューの読み手"
reading_names Flowtract.Translate.taken_filter : files => "ファイルのテーブル", done => "変換したノード", d => "ノード", s => "引き継ぐ元", n => "新しいテーブルの名前"
reading_names Flowtract.Translate.taken_columns : files => "ファイルのテーブル", done => "変換したノード", d => "ノード", s => "元のテーブル", t => "元の宣言", e => "読むノード"
reading_phrase knSplitMiddle (b : Bool) : "分割を引き継ぐ元のテーブルについての前提の文の、中ほど（日付か時刻での分割を求めるか：{b}）" := Translate.splitMiddle b
reading_phrase knSplitNote (s : String) (b : Bool) : "分割を引き継ぐ元{s}が分割されているという前提の文（日付か時刻での分割を求めるか：{b}）" := Translate.splitNote s b
reading_phrase knTakenPremises (ds : List Translate.Done) : "ノード{ds}の LIKE、COPY、CLONE の元のうち、どのノードも作らないものについての、ノードの名前と前提の文の一覧" := Translate.takenPremises ds
reading_names Flowtract.Translate.needs_sound : files => "ファイルのテーブル", done => "変換したノード", d => "ノード", s => "元のテーブル", n => "求める事項", y => "たどった先", e => "ほかのノード", timed => "日付分割か"
reading_names Flowtract.Translate.taken_sound : files => "ファイルのテーブル", done => "変換したノード", d => "ノード", s => "元のテーブル", e => "作るノード", "e'" => "ノード"
reading_names Flowtract.GoogleSql.Tree.altered_rounds : s => "文の前の範囲", place => "文の場所", name => "テーブルの名前", quiet => "IF_EXISTSの有無", actions => "文の操作", r => "文の結果", t => "テーブル", cs => "変更後の列", c => "列", ns => "列の並び", n => "確認の文"
reading_names Flowtract.GoogleSql.Tree.altered_taken : s => "文の前の範囲", place => "文の場所", name => "テーブルの名前", quiet => "IF_EXISTSの有無", actions => "文の操作", r => "文の結果", t => "テーブル", source => "引き継いだ元", a => "操作", n => "変える列", x => "後の確認事項"
reading_names Flowtract.Translate.step_copy_split : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", d => "渡した変換", ds => "記述子", cs => "契約", raw => "ノード", tables => "宣言した表", path => "実行の種類", before => "文の前の範囲", texts => "ジョブの文字列", commands => "読んだ文", s => "文の後の範囲", after => "残るテーブル", x => "置き換えた対象"
reading_names Flowtract.GoogleSql.Tree.optioned_needs : s => "文の前の範囲", place => "文の場所", view => "ビューの文か", name => "テーブルの名前", actions => "文の操作", quiet => "IF_EXISTSの有無", r => "文の結果", t => "テーブル", source => "引き継いだ元"
reading_names Flowtract.GoogleSql.Tree.replaced_split : s => "文の前の範囲", c => "作成の文", r => "文の結果", t => "前のテーブル", "t'" => "新しいテーブル", new => "分割方法"
reading_names Flowtract.GoogleSql.Tree.altered_split : s => "文の前の範囲", place => "文の場所", name => "テーブルの名前", quiet => "IF_EXISTSの有無", actions => "文の操作", r => "文の結果", t => "テーブル", a => "操作"
reading_names Flowtract.GoogleSql.Tree.first_split : s => "文の前の範囲", c => "作成の文", r => "文の結果", t => "新しいテーブル"
reading_phrase knMeets (s : Tree.Scope) (c : Tree.RawTable) : "{c}が、{s}で作っても消してもいないテーブルを置き換える、一時テーブルでも CLONE でもない CREATE OR REPLACE TABLE であること" := s.Meets c
reading_names Flowtract.Translate.split_sound : drops => "ツールの先消しの有無", done => "変換したノード", d => "求めるノード", "d'" => "残すノード", r => "求めるもの", t => "残るテーブル"
reading_phrase knPasses (d : Translate.Done) (t : Tree.ScopeTable) : "{t}が、{d}の前後の文の書くほかのテーブルで、始まるときに在ったまま変えていないこと" := d.passes t
reading_phrase knMade (d : Translate.Done) : "{d}の文が定義する、本体を読める関数と、手続きの名前の一覧" := d.made
reading_phrase knAnswered (d : Translate.Done) : "{d}の文のうち、契約の述べる効果で置き換えた処理の、契約を引いたときの名前の一覧" := d.answered
reading_phrase knTwofold (cs : List Translate.ContractDecl) (ds : List Translate.Done) : "契約{cs}のうちノード{ds}が呼ぶもののどれかが、同じノードのどれかの文が定義する関数か手続きについてのものでありうるときの、断る理由" note "無ければ値なし。" := Translate.twofoldFault? cs ds
reading_phrase knUnread (d : Translate.Done) : "{d}の文が作る、本体を読まない関数の、名前と、作った文の一覧" := d.unread
reading_phrase knDefinitionOf (v : String) : "契約の目印{v}が述べる、関数を作る文（述べていなければ値なし）" := Translate.definitionOf? v
reading_phrase knOtherDefinition (hs : List Translate.HookFunction) (cs : List Translate.ContractDecl) (ds : List Translate.Done) : "契約{cs}のうちノード{ds}が使うもののどれかが、同じノードのどれかの文か、フック（{hs}）が作る、本体を読まない関数のものでありうるのに、その文を述べていないときの、断る理由" note "無ければ値なし。" := Translate.otherDefinition? hs cs ds
reading_phrase knLostDefinition (hs : List Translate.HookFunction) (cs : List Translate.ContractDecl) (ds : List Translate.Done) : "契約{cs}のうちノード{ds}が使うもののどれかが、関数を作る文を述べているのに、同じノードのどの文も、フック（{hs}）も、その関数を作らないときの、断る理由" note "無ければ値なし。" := Translate.lostDefinition? hs cs ds
reading_phrase knRoutineParts (n : String) : "関数や手続きの名前{n}を部分に分けて小文字にした並び" := GoogleSql.routineParts n
reading_phrase knHiddenName (a b : List String) : "部分に分けた名前{a}と名前{b}のどちらかの値が分からず、同じものを指しうるかどうか" note "逆引用符の中の、別の文字を表しうる書き方より前だけを比べる。" := GoogleSql.hiddenName a b
reading_phrase knMayName (a b : String) : "名前{a}と名前{b}が、同じ関数、手続き、モデルを指しうるかどうか" note "プロジェクトの無い名前は、どのプロジェクトのものとも比べる。大文字と小文字は区別しない。" := GoogleSql.mayName a b
reading_phrase knResolved (p n : String) : "既定のプロジェクトが{p}のときに名前{n}が指すもの（小文字の部分の並び）" := GoogleSql.resolved p n
reading_phrase knPairRefusals (cs : List Translate.ContractDecl) : "契約{cs}の 1 つずつと、2 つずつの組について、断る理由の一覧" := Translate.pairRefusals cs
reading_phrase knProcedure (c : Translate.ContractDecl) : "{c}が効果を述べる手続きの名前" note "手続きの効果を述べていなければ値なし。" := c.procedure?
reading_names Flowtract.GoogleSql.mayName_iff : a => "一方の名前", b => "他方の名前", p => "一方の文の既定のプロジェクト", q => "他方の文の既定のプロジェクト"
reading_names Flowtract.Translate.one_spelling : cs => "プロジェクトの契約"
reading_names Flowtract.Translate.contract_apart : cs => "プロジェクトの契約", done => "変換したノード", d => "定義するノード", f => "定義される名前", p => "契約の名前の既定のプロジェクト", q => "定義の既定のプロジェクト"
reading_names Flowtract.Translate.contract_defined : hs => "フックの作る関数", cs => "プロジェクトの契約", done => "変換したノード", d => "作り手のノード", f => "関数の定義", c => "契約", e => "呼ぶノード", p => "契約の名前の既定のプロジェクト", q => "定義の既定のプロジェクト"
reading_names Flowtract.Translate.definition_present : cs => "プロジェクトの契約", done => "変換したノード", c => "契約", e => "呼ぶノード"
reading_noun knBodyNames : "本体に書かれた名前" note "構文木の節の種類と、名前の組の並び。" := Tree.BodyNames
reading_phrase knScopeBodies (s : Tree.Scope) : "{s}の、残る関数の名前と、本体に書かれた名前の一覧" := s.bodies
reading_phrase knItemBody (it : Tree.Script.Item) : "{it}が作る関数の本体に書かれた名前（分からなければ値なし）" := it.body
reading_phrase knItemWhole (it : Tree.Script.Item) : "{it}の、書かれたままの文" := it.whole
reading_phrase knItemMakes (it : Tree.Script.Item) (r : Tree.V (Tree.RawStmt × List (Tree.Col × String))) : "{it}が作る関数の名前（答えを読んだもの：{r}、関数を作らなければ値なし）" := it.makes? r
reading_phrase knDoneBodies (d : Translate.Done) : "{d}の文が作る、残る関数の、名前と、本体に書かれた名前の一覧" := d.bodies
reading_phrase knWritten (ns : List Adapter.RawNode) (ds : List Translate.Done) : "プロジェクトのノード{ns}と、変換したノード{ds}が書くテーブルとビューの名前の一覧" := Translate.writtenTables ns ds
reading_phrase knHookReached (bs : Translate.Bodies) (f g : String) : "関数{f}から、本体の呼び出しを何段でもたどって、関数{g}に着く（本体の一覧：{bs}）" note "{f}自身にも着く。" := Translate.Reached bs f g
reading_noun knWrittenType : "関数を作る文が書いた型" note "値の型、ANY TYPE、列の名前と型を書いた表のどれか。" := Translate.WrittenType
reading_noun knWrittenTypes : "関数を作る文が書いた引数と結果の型" := Translate.WrittenTypes
reading_phrase knFormFits (f : GoogleSql.Core.Form) (t : String) : "契約の形{f}が、文{t}の作る関数の種類（普通の関数、集計の関数、表関数）に合うかどうか" := Translate.formFits f t
reading_noun knHookFunction : "フックの作る関数" note "名前、作る文、本体に書かれた名前、フックの名前の組。" := Translate.HookFunction
reading_phrase knHookName (h : Translate.HookFunction) : "{h}の名前" := h.name
reading_phrase knHookText (h : Translate.HookFunction) : "{h}を作る文" := h.text
reading_phrase knHookNames (h : Translate.HookFunction) : "{h}の本体に書かれた名前の一覧" := h.names
reading_phrase knHookMaker (h : Translate.HookFunction) : "{h}を作るフックの名前" := h.hook
reading_phrase knHookFunctions (ws : List Adapter.Writer) (ns : List Adapter.RawNode) : "成果物の要素の文{ws}のうち、どのモデルよりも先に動くフックが作り、受け付ける関数の一覧（ノード：{ns}）" := Translate.hookFunctions ws ns
reading_phrase knAccepted (hs : List Translate.HookFunction) (w : Adapter.Writer) (o : Adapter.Made) : "要素{w}が、{o}でありうるものとして、受け付ける関数{hs}だけを作るかどうか" := Translate.accepted hs w o
reading_phrase knStartFunctions (w : Adapter.Writer) : "成果物の要素{w}が、どのモデルよりも先に動く、書き出されたフックなら、それが作る関数の一覧" := Translate.startFunctions w
reading_phrase knHookNote (h n : String) : "フック{h}が動いて関数{n}を作ることを、外部で確認するよう求める文" := Translate.hookNote h n
reading_phrase knBodiesOf (hs : List Translate.HookFunction) (ds : List Translate.Done) : "ノード{ds}の文と、フック（{hs}）が作る関数の、名前と、本体に書かれた名前の一覧" := Translate.bodiesOf hs ds
reading_phrase knDoneMeets (hs : List Translate.HookFunction) (d : Translate.Done) (c : Translate.ContractDecl) : "{d}の文が作る、本体を読まない関数と、契約{c}の相手を呼ぶ場合にはフック（{hs}）の作る関数の、名前と作る文の一覧" := Translate.Done.unreadFor hs d c
reading_phrase knElsewhere (ws : List Adapter.Writer) (ns : List Adapter.RawNode) (ds : List Translate.Done) : "変換したノード{ds}が契約で読む関数か手続きを、ほかの要素が作りうるときの、断る理由（成果物の要素の文：{ws}、ノード：{ns}）" note "無ければ値なし。" := Translate.elsewhereFault? ws ns ds
reading_phrase knUnclear (ns : Tree.BodyNames) : "{ns}から、本体が何を読むかを決められない理由（無ければ値なし）" := Tree.unclear? ns
reading_phrase knBodyTables (ns : Tree.BodyNames) : "{ns}のうち、テーブルかビューとして読まれる名前の一覧" := Tree.bodyTables ns
reading_phrase knRoutineNames (ns : Tree.BodyNames) : "{ns}のうち、データセットの中の関数と表関数の名前の一覧" := Tree.routineNames ns
reading_phrase knPartNames (m : Proto.Msg) : "構文木{m}の、どの深さの節も含めた、本体に書かれた名前の一覧" := Tree.partNames m
reading_phrase knMayRead (t w : String) : "本体に書かれた名前{t}が、テーブル{w}を指しうるかどうか" note "プロジェクトを省いた形、大文字と小文字の違い、ワイルドカード、分割の指定も見る。" := Translate.mayRead t w
reading_phrase knBodyFault (w : List String) (m o : String → Option String) (bs : Translate.Bodies) (f : String) : "関数{f}が、書かれるテーブル{w}のどれかを読みうるか、読むものが分からないときの、断る理由（作りうる要素の名前：{m}、そのうち閉包の外の、受け付けないもの：{o}、本体の一覧：{bs}）" note "無ければ値なし。" := Translate.bodyFault? w m o bs f
reading_phrase knTableBase (t : String) : "テーブルの名前{t}から、分割の指定を除いたもの" := Tree.tableBase t
reading_names Flowtract.Translate.reached_apart : written => "書かれるテーブル", made => "作りうる要素", outside => "閉包の外の作りうる要素", bs => "本体の一覧", f => "関数の名前", g => "着く関数", b => "着いた定義", ns => "本体の名前", t => "読むテーブル", w => "パイプラインのテーブル", h => "呼ばれる関数"
reading_names Flowtract.Translate.apart_resolved : t => "読むテーブル", w => "書かれるテーブル", p => "一方の文の既定のプロジェクト", q => "他方の文の既定のプロジェクト", a => "プロジェクトの名前", d => "データセットの名前", n => "名前の最後の部分", n' => "書かれるテーブルの最後の部分", pre => "名前の始まり"
reading_names Flowtract.Translate.step_unwritten : "sha" => "SHA-256の計算", "i" => "渡したもの", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "d" => "渡した変換", "f" => "固定の内容", "ds" => "記述子", "done" => "変換したノード", "e" => "作り手のノード", "g" => "関数の定義", "c" => "契約", "e'" => "呼ぶノード", "p" => "契約の名前の既定のプロジェクト", "q" => "定義の既定のプロジェクト", "r" => "着く関数", "b" => "本体の記録", "ns" => "本体の名前", "t" => "読むテーブル", "w" => "書かれるテーブル", "k" => "呼ばれる関数", "x" => "閉包の外の作り手"
reading_names Flowtract.Translate.step_waits : "sha" => "SHA-256の計算", "i" => "渡したもの", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "d" => "渡した変換", "f" => "固定の内容", "ds" => "記述子", "done" => "変換したノード", "e" => "呼ぶノード", "n" => "呼ばれる名前", "x" => "作り手", "e'" => "変換したノードの一つ"
reading_phrase knTypesStated (c : Translate.ContractDecl) (t : String) : "契約{c}の述べる引数と結果の型が、関数を作る文{t}の書いた型のすべてと合う" note "引数の数、表関数の列の名前と順序も比べる。ANY TYPE には、どの型も合う。文を読めなければ、合わない。" := Translate.TypesStated c t
reading_phrase knSignature (t : String) : "関数を作る文{t}の書いた、引数と結果の型" note "読めなければ値なし。" := Translate.signature? t
reading_phrase knWrittenTables (s : Translate.WrittenTypes) : "引数{s}のうち表であるものの、列の名前と型の一覧" := Translate.WrittenTypes.tables s
reading_names Flowtract.Translate.typesStated_scalar : c => "契約", text => "作る文", ps => "引数の型", r => "結果の型", s => "書かれた型", i => "引数の位置", n => "引数の名前", t => "値の型"
reading_names Flowtract.Translate.typesStated_table : c => "契約", text => "作る文", iss => "渡す表の列の型", out => "結果の列", s => "書かれた型", cols => "書かれた列"
reading_names Flowtract.Translate.contract_waits : ws => "要素の文", nodes => "プロジェクトのノード", done => "変換したノード", d => "呼ぶノード", n => "呼ばれる名前", x => "作り手", e => "変換したノードの一つ"
reading_names Flowtract.Translate.hookFunctions_alone : ws => "要素の文", nodes => "プロジェクトのノード", known => "変換の知る使うもの", models => "変換の読んだモデル", h => "フックの作る関数", w => "作るフック", x => "作り手"
reading_names Flowtract.Translate.step_hooked : "sha" => "SHA-256の計算", "i" => "渡したもの", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "d" => "渡した変換", "f" => "固定の内容", "ds" => "記述子", "done" => "変換したノード", "x" => "フックの作る関数", "c" => "契約", "e" => "呼ぶノード", "p" => "契約の名前の既定のプロジェクト", "q" => "定義の既定のプロジェクト", "t" => "読むテーブル", "w" => "書かれるテーブル", "y" => "作り手"
reading_names Flowtract.GoogleSql.Tree.names_shown : ds => "記述子", b => "本体の構文木", x => "本体の節", n => "書かれた名前の一つ", d => "節の型", f => "節の項目", u => "項目の使いみち", label => "使いみちの語", w => "項目の名前"
reading_names Flowtract.Translate.step_present : "sha" => "SHA-256の計算", "i" => "渡したもの", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "d" => "渡した変換", "f" => "固定の内容", "ds" => "記述子", "done" => "変換したノード", "c" => "契約", "e'" => "呼ぶノード", "e" => "作り手のノード", "g" => "関数の定義", "x" => "フックの作る関数"
reading_names Flowtract.Translate.step_recorded : "sha" => "SHA-256の計算", "i" => "渡したもの", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "d" => "渡した変換", "f" => "固定の内容", "ds" => "記述子", "done" => "変換したノード", "e" => "読んだノード", "path" => "実行の種類", "before" => "最初の範囲", "texts" => "ジョブの文字列", "z" => "読んだ文", "n" => "作る関数の名前", "commands" => "読んだ文の並び", "s" => "終わりの範囲"
reading_names Flowtract.Translate.definitionOf?_key : label => "目印の行の始まり", text => "定義の文"
reading_names Flowtract.Translate.kinds_sound : nodes => "プロジェクトのノード", ms => "作り手", done => "変換したノード", d => "ノード", x => "呼ばれた対象"

reading_noun knExpirationText : "閉包のテーブルが古さによって消えないという前提の文（宣言した期限に頼る事項を含む）" := Adapter.expirationPremise
reading_noun knUndeclaredText : "閉包のテーブルが古さによって消えないという前提の文（期限の宣言が無いときのもの）" := Adapter.undeclaredExpirationPremise
reading_phrase knWarningAbout (w : Adapter.Warning) : "{w}の対象の名前（依存閉包の中か外かが分かれば、それを添えたもの）" := w.about
reading_phrase knWarningJson (w : Adapter.Warning) : "{w}の種類、対象、確認する文、依存閉包の中か外かの JSON の値" := Translate.warningJson w
reading_noun knFullRefreshText : "SQL が全件更新の指定に依存しないという前提の文" := Adapter.fullRefreshPremise
reading_noun knRetryText : "途中で止まったジョブが送り直されないという前提の文" := Adapter.retryPremise
reading_noun knEmptyText : "Dataform が列を比べるために一時的に作る空のテーブルを、ほかの何も使わないという前提の文" := Adapter.emptyTablePremise
reading_noun knPlainObjectsText : "Dataform の作るテーブルとビューの名前に、ツールの知らない種類のものが無いという前提の文" := Adapter.plainObjectsPremise
reading_noun knViewOverViewText : "dbt の作る論理ビューの名前に、ビューでないものが無いという前提の文" := Adapter.viewOverViewPremise
reading_phrase knStandsByName (n : Adapter.RawNode) : "{n}が、名前に在るものをツールが見てから、テーブルか論理ビューを作るノードであるかどうか" := n.standsByName
reading_phrase knMakesEmpty (n : Adapter.RawNode) : "{n}が、Dataform が更新の前に空のテーブルを作って列を比べるノードであるかどうか" := n.makesEmpty
reading_noun knCompileStateText : "コンパイル結果が申告した状態のものであるという前提の文" := Adapter.compileStatePremise
reading_noun knCompileSameText : "SQL がコンパイルと実行の間で変わらないという前提の文" := Adapter.compileSamePremise
reading_noun knNodePremises : "一部のノードにだけ当たる前提の文の一覧" := Adapter.nodePremises
reading_phrase knConcerned (n : Adapter.RawNode) (p : String) : "前提の文{p}が{n}に当たるかどうか" := n.concerned p
reading_phrase knConcerning (d : Translate.Delivered) (p : String) : "{d}で前提の文{p}が当たるノードの名前の一覧" := d.concerning p
reading_phrase knRefreshMatters (n : Adapter.RawNode) : "{n}の SQL が全件更新の指定に依存しないことを、外で確認しなければならないかどうか"
  note "作り直しが許された増分更新のノードでだけ、要らない。" := n.refreshMatters
reading_phrase knClosurePremises (r : Adapter.Reading) (ns : List Adapter.RawNode) (b : Bool) : "{r}についての、閉包のノード{ns}に当たる前提の一覧（分割の期限の宣言の有無：{b}）" := Adapter.closurePremises r ns b

reading_names Flowtract.Translate.step_premises_kept : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "p" => "前提の文", "ds" => "メッセージの型の表", "cs" => "契約の一覧", "n" => "変換したノード", "raw" => "成果物のノード", "snap" => "読んだ結果の写し取り", "sql" => "解析したSQL", "tables" => "依存先テーブル", "moved" => "更新されたノードの一覧", "t" => "入力テーブル"
reading_names Flowtract.Translate.Script.Ends.laid : cs => "スクリプトの文の並び", c => "文", cols => "文の結果の列", l => "分割の句の列", x => "作られる列", t => "列の型", ns => "変換後の文の並び", s => "最後の文の後の範囲"
reading_names Flowtract.Translate.step_flag_warned : sha => "SHA-256の計算", format => "出力の形式", toFile => "ファイルへ書くかどうか", rep => "読み取りの報告", w => "警告", x => "変換の警告"
reading_names Flowtract.Translate.step_warned : rep => "読み取りの報告", w => "読み取りの警告", x => "変換の警告", s => "足した文字列", r => "絞り込み必須のテーブルのノード", n => "変換したノード", c => "分割の列"
reading_names Flowtract.GoogleSql.Tree.Scan.pruned_filter : t => "テーブルの名前", p => "分割の列", h => "条件の後の列", g => "テーブルの列", a => "別名", is => "列の位置", e => "条件", c => "絞られる列"
reading_names Flowtract.GoogleSql.Tree.Scan.openReads_filter : t => "テーブルの名前", p => "分割の列", h => "条件の後の列", g => "テーブルの列", a => "別名", is => "列の位置", e => "条件", c => "分割の列そのもの", v => "絞られる列"
reading_names Flowtract.GoogleSql.Tree.Expr.restricts_every : i => "列の番号", as => "条件の並び"
reading_names Flowtract.GoogleSql.Tree.Expr.prunes_or : f => "関数", ty => "型", as => "引数", i => "列の番号"

end Flowtract.Words
