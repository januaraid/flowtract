import Flowtract.Translate.Hooks
import Flowtract.Words.Parts.Followed
import Flowtract.Translate.Told
import Flowtract.Translate.MadeFirst
import Flowtract.GoogleSql.Tree.Placed
import Flowtract.GoogleSql.Tree.FormsAll
import Flowtract.Whole.EveryPart

/-!
# Flowtract.Words.Parts.Sound — words for what a node uses and who makes it, and for the order of the columns of a call

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

/-! ## Who makes what a node uses (`Adapter.Makers`) -/

reading_noun soMade : "使うもの"
  note "ノードの使う関数、手続き、モデル、ビュー。使った時に評価されるもの。" := Adapter.Made
reading_noun soTurn : "動く順"
  note "どのモデルよりも先、ノードより先、ノードより後、決まっていない、のどれか。" := Adapter.Turn
reading_noun soMaker : "作り手"
  note "成果物の要素か、ノード。送る SQL と、作るものを使うと使うことになるものを持つ。" := Adapter.Maker
reading_phrase soMadeName (o : Adapter.Made) : "{o}の名前" := o.name
reading_phrase soModel (n : String) : "モデル{n}" := Adapter.Made.model n
reading_phrase soRoutine (n : String) : "関数か手続き{n}" := Adapter.Made.routine n
reading_phrase soView (n : String) : "ビュー{n}" := Adapter.Made.view n
reading_phrase soMadeWord (o : Adapter.Made) (w : Adapter.Word) : "{w}が、{o}の種類のものの名前の前に書く語かどうか" note "モデルなら MODEL、関数と手続きなら FUNCTION か PROCEDURE。" := o.word w
reading_phrase soMadeNamed (o : Adapter.Made) (n : String) : "書かれた名前{n}が、{o}を指しうるかどうか"
  note "プロジェクトか、データセットまでを省いた名前も、指しうるとする。大文字と小文字は区別しない。" := o.named n
reading_phrase soEntry (x : Adapter.Maker) : "{x}の要素" := x.entry
reading_phrase soLists (x : Adapter.Maker) : "{x}の SQL の語の並び" := x.lists
reading_phrase soMakerUses (x : Adapter.Maker) : "{x}の作るものを使うと、使うことになるもの" := x.uses
reading_phrase soWordLists (x : Adapter.Writer) : "{x}の SQL の語の並びの一覧" note "モデル、関数、手続き、データセットに関わる語を含むもの。" := x.wordLists
reading_phrase soMakes (x : Adapter.Maker) (o : Adapter.Made) : "{x}が、{o}を作るか、変えるか、消しうること"
  note "使われるだけだと分からない所に書かれた名前を、どれも数える。ツールの作る文が定義するもの、データセットを中のものごと変える文、ビューのノード自身も数える。" := x.Makes o
reading_phrase soUses (ms : List Adapter.Maker) (own : List Adapter.Made) (o : Adapter.Made) : "{own}を直接に使うものが、{ms}の作るものを通して、{o}を使うことになりうること"
  note "使う関数の本体や、読むビューが、また使うものを、深さを問わずに数える。" := Adapter.Uses ms own o
reading_phrase soBefore (ns : List Adapter.RawNode) (n : Adapter.RawNode) (x : Adapter.Maker) : "プロジェクトのノード{ns}の宣言された依存から、{x}の処理が、{n}より先に終わると分かること"
  note "どのモデルよりも先に動く要素（dbt の on-run-start）は、先に終わるとする。順序の決まっていない読み取りは、待つことに数えない。" := Adapter.Before ns n x
reading_phrase soMakers (ws : List Adapter.Writer) (ns : List Adapter.RawNode) (k : String → List Adapter.Made) : "成果物の要素{ws}と、ノード{ns}（使うものとして{k}を加える）を合わせた、作り手の一覧"
  note "加えるものは、変換が知った、契約の答えたものである。" := Adapter.makers ws ns k
reading_phrase soViewNames (ns : List Adapter.RawNode) : "{ns}のうちビューのものの名前" := Adapter.viewNames ns
reading_phrase soUsesOf (n : Adapter.RawNode) (v : Std.HashSet String) (k : String → List Adapter.Made) : "{n}が直接に使うもの（{k}と、{v}にあるビューを含む）"
  note "SQL の字面が挙げるもの（定数だけから作る EXECUTE IMMEDIATE の文も読む）と、変換が知ったものと、読むビュー。" := n.usesOf v k
reading_phrase soProvides (ns : List Adapter.RawNode) (x : Adapter.Maker) (o : Adapter.Made) : "{x}が、{ns}のうちの自分のノードの、どの種類の実行でも{o}を作ること"
  note "作成、全件更新、増分更新のどれでも、その名前の CREATE を送り、その後に変えも消しもしない。どのモデルよりも先に動く要素で、ノードでないものは、いつも送る文による。ビューでは、問わない。" := Adapter.Provides ns x o
reading_phrase soUnclear (x : Adapter.Writer) : "{x}のすることの中に、文字列からは分からないものがありうるかどうか" note "実行時に作る文、手続きの呼び出し、成果物に無い文など。" := x.unclear
reading_phrase soWaitLinks (ns : List Adapter.RawNode) : "{ns}のそれぞれが、宣言された依存（順序だけのものを含む）で直接に待つものの表" := Adapter.waitLinks ns
reading_phrase soOthers (ms : List Adapter.Maker) (n : Adapter.RawNode) : "{ms}のうち、{n}自身のほかのもの" := Adapter.others ms n
reading_phrase soUsesShown (ws : List Adapter.Writer) (ns : List Adapter.RawNode) (n : Adapter.RawNode) : "{n}の使うもののうち、SQL の文字列から分かるもの（プロジェクトの要素：{ws}、ノード：{ns}）"
  note "文のどこかに書かれた、プロジェクトの作る関数の名前を、呼び出しの書き方によらずに数える。" := n.usesShown ws ns
reading_phrase soAmong (o : Adapter.Made) (l : List String) : "{o}が、確かに作られた関数と手続き{l}の中にあるかどうか"
  note "名前は、大文字と小文字も含めて同じ書き方でなければならない。モデルとビューは、この一覧には無い。" := o.among l
reading_phrase soAnswersOf (ds : List Translate.Done) (n : String) : "読み終えたノード{ds}のうち、名前{n}のものの、解析器の答えが挙げる使うもの" := Translate.answersOf ds n
reading_phrase soHidden (n : Adapter.RawNode) (ts : List String) (os : List Adapter.Made) (es : List String) : "要素{es}が、{n}の使う{os}かテーブル{ts}を変えうるという警告" := Adapter.hiddenWarning n ts os es
reading_phrase soMakerWarnings (ws : List Adapter.Writer) (ss : List String) (ns : List Adapter.RawNode) : "ノード{ns}の使うものとテーブルを、待たない要素{ws}が作るか書くことについての警告の一覧（外部の入力テーブルは{ss}）" := Adapter.makerWarnings ws ss ns
reading_phrase soSent (x : Adapter.Writer) : "{x}の送る文の語の並び" note "SQL の文字列のそれぞれと、その中の、定数だけから作る EXECUTE IMMEDIATE の文。" := x.sent
reading_phrase soReads (ns : List Adapter.RawNode) (n : Adapter.RawNode) (b : String) : "{n}が、{ns}の宣言された依存だけをたどって、名前{b}のものを待つこと" note "順序だけの依存（アサーションを通るもの）と、順序の決まっていない読み取りは、たどらない。待つものは、どれも一緒に検証する。" := Adapter.Reads ns n b
reading_noun soWriter : "成果物の要素" note "送る SQL と、どのモデルよりも先か後に動くかどうかを持つ。" := Adapter.Writer
reading_phrase soSenders (ws : List Adapter.Writer) : "{ws}と、その作る手続きを呼ぶ要素" note "呼ぶ要素は、呼ぶ手続きの本体の文も送るものとして数える。" := Adapter.senders ws
reading_noun soWrittenInRun : "同じ実行の書き込み" note "読む前に、だれが書くか、書いたかもしれないか。" := Translate.WrittenInRun
reading_noun soReadPlace : "読み取りの場所" note "ノード、実行の場合の番号、文。" := Translate.ReadPlace
reading_phrase soAfter (ns : List Adapter.RawNode) (n : Adapter.RawNode) (x : Adapter.Writer) : "ノード{ns}の宣言された依存から、{x}が、{n}よりも必ず後に動くと決まること"
  note "どのモデルよりも後に動く要素（dbt の on-run-end）は、後に動くとする。" := Adapter.After ns n x
reading_phrase soWrittenWarning (n : Adapter.RawNode) (t x : String) (i : Bool) (u : Adapter.Turn) (l : Bool) (b : List String) : "{n}の読むか作るテーブル{t}に、要素{x}が書きうるという警告（入力かどうかは{i}、動く順は{u}、ビューか外部テーブルにしうるかは{l}、間に入る要素は{b}）" := Adapter.writtenWarning n t x i u l b
reading_phrase soShows (x : Adapter.Writer) (w : String) : "{x}が、名前{w}を、ビューか外部テーブルにしうるかどうか" note "そこを読む文は、保存された行ではなく、読む時点で見えるものを見つける。" := x.shows w
reading_phrase soMayMake (x : Adapter.Writer) (w : String) : "{x}が、名前{w}のテーブルかビューを、無ければ作りうるかどうか" note "CREATE TABLE IF NOT EXISTS も、行を入れて作る文も数える。" := x.mayMake w
reading_phrase soNames (d : Translate.Delivered) (n t : String) (y : String × Translate.ReadPlace) : "{d}で、名前{n}が、入力{t}の読み取り{y}を指しうること"
  note "入力の名前そのものは、そのどの読み取りも指す。版の決まった過去の内容は、入力に数えない。" := d.PointsTo n t y
reading_phrase soOutside (d : Translate.Delivered) (r : Adapter.Reading) (x : Adapter.Writer) : "{r}の要素か、要素の作る手続きを呼ぶもの{x}が、{d}のどのノードのものでもないこと" := d.Outside r x
reading_phrase soWrittenLater (d : Translate.Delivered) (r : Adapter.Reading) (t : String) (p : Translate.ReadPlace) : "{d}で、入力{t}に見える形で書きうる、ノードの文か{r}の要素が、どれも、{p}の読み取りより後に、行を書くこと"
  note "同じノードの前の文、ほかのノード、どのノードのものでもない要素について言う。ビューか外部テーブルにしうる要素は、後に動いても、これを満たさない。" := d.WrittenLater r t p
reading_phrase soKeptLater (d : Translate.Delivered) (r : Adapter.Reading) (n : String) : "名前{n}が{d}のノード自身のテーブルなら、それに見える形で書きうる{r}の要素が、どれも、そのノードより後に、行を書くこと" note "閉包のノードの要素については言わない。閉包のほかのノードが書く対象は、変換が断る。ビューか外部テーブルにしうる要素は、これを満たさない。" := d.KeptLater r n
reading_phrase soMadeWarning (n : Adapter.RawNode) (o : Adapter.Made) (x : String) (t : Adapter.Turn) : "{n}の使う{o}を、要素{x}（動く順は{t}）が作るか、変えるか、消しうるという警告" := Adapter.madeWarning n o x t
reading_phrase soChanges (s : Tree.RawStmt) : "{s}が作るか、変えるか、消す関数、手続き、モデルと、その名前の前に書く語" note "テーブルとビューだけに関わる文では、無い。" := s.changes
reading_phrase soNamedIn (o : Adapter.Made) (ws : List Adapter.Word) : "{ws}のどこかに、{o}を指しうる名前か、名前かどうか読めないものが、その種類の語に続いて書かれ、使われるだけだとは分からないこと" := Adapter.NamedIn o ws
reading_phrase soOnlyUsed (ws : List Adapter.Word) : "近い順に並べた前の語{ws}から、続く名前のものが使われるだけだと分かるかどうか" := Adapter.onlyUsed ws
reading_phrase soPastIf (ws : List Adapter.Word) : "{ws}から、初めの IF、NOT、EXISTS を除いたもの" := Adapter.pastIf ws
reading_phrase soLate {ms : List Adapter.Maker} (m : Adapter.Index ms) (l : Adapter.Links) (n : Adapter.RawNode) (os : List Adapter.Made) :
    "{os}を使う{n}が使うことになりうるもののうち、そのノード自身のほかの作り手のどれかが、先に終わると決まらないものと、その作り手（作り手は表{m}、依存は表{l}で探す）" note "無ければ値なし。" := Adapter.lateMaker? m l n os
reading_phrase soDoneUses (ns : List Adapter.RawNode) (ds : List Translate.Done) (d : Translate.Done) : "プロジェクトのノード{ns}と、読み終えたノード{ds}のもとで、{d}が直接に使うもの"
  note "解析器の答えが挙げるもの、SQL の字面が挙げるもの、読むビュー。" := d.usesNow ns ds
reading_phrase soMakersOf (ws : List Adapter.Writer) (ns : List Adapter.RawNode) (ds : List Translate.Done) : "成果物の要素{ws}と、ノード{ns}を合わせた、作り手の一覧（読み終えたノード{ds}の文の答えが挙げるものを含む）" := Translate.makersOf ws ns ds
reading_phrase soMakerFault (xs : List Adapter.Writer) (ns : List Adapter.RawNode) (ds : List Translate.Done) :
    "ノード{ds}の使うことになりうるものを、成果物の要素{xs}のどれかが作りえて、先に確かに作るとは{ns}から決まらないか、ノード自身の前の文が確かに作ってはいないか、テーブルかビューと、モデルとが、1 つの名前を持つための、断る理由" note "無ければ値なし。" := Translate.makerFault? xs ns ds

reading_phrase soTablesOf (ms : List Adapter.Maker) (ns : List Adapter.RawNode) : "{ms}と{ns}が作るテーブルとビューの名前"
  note "操作でないノードの名前と、CREATE の文に書かれた名前。" := Adapter.tablesOf ms ns
reading_phrase soTablesMade (n : Adapter.RawNode) : "{n}が作るテーブルとビューの名前" note "操作では、CREATE の文に書かれたものだけ。" := n.tablesMade
reading_phrase soModelsMade (ms : List Adapter.Maker) : "{ms}が CREATE MODEL で作るモデルの名前" := Adapter.modelsMade ms
reading_phrase soAfterCreate (ws : List Adapter.Word) : "近い順に並べた前の語{ws}が、スクリプトの後にも残るものを作る CREATE の続きかどうか" := Adapter.afterCreate ws
reading_phrase soTwoKinds {ms : List Adapter.Maker} (i : Adapter.Index ms) (ts os : List String) (n : Adapter.RawNode) (own : List Adapter.Made) :
    "{own}を使う{n}に関わるモデルと、テーブルかビューで、1 つの名前を持つもの（作り手は表{i}で探し、作られるテーブルとビューは{ts}、作られるモデルは{os}）" note "無ければ値なし。" := Adapter.twoKinds? i ts os n own

reading_names Flowtract.Adapter.kinds_apart : "ms" => "作り手", "i" => "作り手の表", "nodes" => "プロジェクトのノード", "n" => "ノード", "own" => "直接使うもの", "m" => "モデルの名前", "t" => "テーブルの名前"
reading_names Flowtract.Adapter.created_listed : "ms" => "作り手", "nodes" => "プロジェクトのノード", "x" => "作り手の一つ", "a" => "前の語の並び", "w" => "種類の語", "b" => "後の語の並び", "t" => "書かれた名前", "r" => "名前の残り", "n" => "ノード"
reading_names Flowtract.Translate.step_kinds_apart : "sha" => "ハッシュ関数", "i" => "渡したもの", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "d" => "変換", "f" => "固定の内容", "ds" => "記述子", "done" => "読み終えたノード",
  "e" => "ノード", "m" => "モデルの名前", "t" => "テーブルの名前"
reading_names Flowtract.Adapter.makers_before : "ms" => "作り手", "m" => "作り手の表", "nodes" => "プロジェクトのノード", "n" => "使うノード", "own" => "直接使うもの", "o" => "使うもの", "x" => "作り手の一つ"
reading_names Flowtract.Adapter.makers_cover : "writers" => "成果物の要素", "nodes" => "プロジェクトのノード", "known" => "契約の答えたもの", "w" => "要素", "x" => "作り手の一つ", "n" => "ノード", "f" => "関数の名前"
reading_names Flowtract.Adapter.makers_told : "writers" => "成果物の要素", "sources" => "外部の入力テーブル", "nodes" => "プロジェクトのノード", "n" => "使うノード", "x" => "作り手の一つ", "o" => "使うもの", "t" => "動く順",
  "ts" => "テーブル", "os" => "使うもの一覧", "es" => "挙げる要素"
reading_names Flowtract.Translate.step_told : "sha" => "ハッシュ関数", "i" => "渡したもの", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "d" => "変換", "rep" => "読み取りの報告", "c" => "変換のノード",
  "n" => "使うノード", "x" => "作り手の一つ", "o" => "使うもの", "t" => "動く順", "ts" => "テーブル", "os" => "使うもの一覧", "es" => "挙げる要素"
reading_names Flowtract.GoogleSql.Tree.RawStmt.changes_named : "s" => "読んだ文", "kw" => "名前の前の語", "o" => "変わるもの", "a" => "前の語の並び", "b" => "後の語の並び", "r" => "名前の残り", "w" => "その語", "n" => "書かれた名前"
reading_names Flowtract.Translate.makers_ordered : "writers" => "成果物の要素", "nodes" => "プロジェクトのノード", "done" => "読み終えたノード", "d" => "使うノード", "o" => "使うもの", "x" => "作り手の一つ"
reading_names Flowtract.Translate.step_makers : "sha" => "ハッシュ関数", "i" => "渡したもの", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "d" => "変換", "f" => "固定の内容", "ds" => "記述子", "done" => "読み終えたノード",
  "e" => "使うノード", "o" => "使うもの", "x" => "作り手の一つ", "p" => "直接使うもの"

reading_phrase soRendering (i : Option Adapter.Json) (f : Option Adapter.Json) (e : Adapter.Json) (p : Adapter.RunPath) : "フック{e}を、{p}のために展開したもの（増分の状態の結果{i}、全件更新の結果{f}）"
  note "その種類の実行のコンパイル結果にある、同じ識別名の要素。結果が渡されていなければ、作成の状態の要素。" := Adapter.Dbt.renderingFor i f e p
reading_phrase soSentStatements (t : List String) : "文字列{t}の文を、送る順に並べたもの" := Adapter.sentStatements t
reading_phrase soIsOperation (e : Adapter.Json) : "{e}が、on-run-start か on-run-end のフックであること" := Adapter.Dbt.isOperation e
reading_phrase soProjectHooks (m : Adapter.Json) : "マニフェスト{m}の、プロジェクトのフックの名前の並び" := Adapter.Dbt.projectHooks m
reading_phrase soHookUnseen (i : Option Adapter.Json) (f : Option Adapter.Json) (n : List String) : "フック{n}の文を、渡されていないコンパイル結果のものと比べていないことの警告（増分の状態の結果{i}、全件更新の結果{f}）" := Adapter.Dbt.hookUnseen i f n
reading_phrase soHeld (k : String) (e : Adapter.Json) (e' : Adapter.Json) : "{e}のキー{k}に値があれば、{e'}の同じキーに、同じ値があること" := Adapter.Dbt.Held k e e'
reading_phrase soRenderedKeys (s : String) (e : Adapter.Json) : "節{s}の要素{e}のキーのうち、コンパイル結果の間で違ってもよいもの" := Adapter.Dbt.renderedKeys s e
reading_names Flowtract.Translate.step_hooks : "sha" => "SHA-256の計算", "i" => "渡されたもの", "format" => "出力の形式", "toFile" => "書き出しの有無", "d" => "渡された変換", "f" => "決まるもの", "ds" => "記述子", "done" => "読み終えたノード",
  "c" => "作成の状態の結果", "inc" => "増分の状態の結果", "fr" => "全件更新の結果", "m" => "マニフェスト", "kv" => "フックの要素", "e" => "使うノード", "o" => "使うもの", "x" => "作り手", "path" => "実行の種類", "h'" => "展開したフック", "s" => "そのコード"
reading_names Flowtract.Translate.step_hooks_named : "sha" => "SHA-256の計算", "i" => "渡されたもの", "format" => "出力の形式", "toFile" => "書き出しの有無", "d" => "渡された変換", "rep" => "読み取りの報告",
  "c" => "作成の状態の結果", "inc" => "増分の状態の結果", "fr" => "全件更新の結果", "m" => "マニフェスト", "kv" => "フックの要素"
reading_names Flowtract.Adapter.Dbt.same_facts : "c" => "作成の状態の結果", "i" => "増分の状態の結果", "f" => "全件更新の結果", "x" => "ほかの結果", "m" => "作成のマニフェスト", "m'" => "ほかのマニフェスト", "sec" => "節",
  "id" => "識別名", "e" => "作成の要素", "e'" => "ほかの結果の要素", "k" => "キー"

/-! ## What a statement uses, and what was made before it (`Translate.MadeFirst`) -/

reading_noun soNeeded : "文の使うもの" note "解析器の答えが挙げる、関数、表関数、モデル、テーブルと、解析していない本体の文字列。" := Tree.Needed
reading_phrase soItemUses (e : Tree.Env) (s : Tree.Scope) (it : Tree.Script.Item) (m : Proto.Msg) : "{it}の答え{m}が挙げる、その文の使うものの一覧（文の前に見えるもの：{s}、読み取りが木の外に尋ねること：{e}）"
  note "契約の効果で置き換えた呼び出しと、解析器が本体を展開した関数も入る。" := it.uses e s m
reading_phrase soMadeOf (v : Std.HashSet String) (u : Tree.Needed) : "{u}が指しうる、プロジェクトの作るものの一覧（ビューは{v}）"
  note "一時的な関数、組み込みの関数、ビューでないテーブルには、無い。" := Translate.madeOf v u
reading_phrase soSurelyMakes (z : Translate.ReadItem) (f : String) : "{z}が、どの道でも、関数か手続き{f}を作ること"
  note "条件が付いておらず、その名前の、IF NOT EXISTS の無い CREATE FUNCTION か、CREATE PROCEDURE である。" := Translate.SurelyMakes z f
reading_phrase soPathOrder (t : Translate.Desk) (j : Nat) (s : Tree.Scope) (texts : List String) (zs : List Translate.ReadItem) :
    "{zs}は、番号{j}からのジョブ{texts}のすべての文を、実行する順に並べたものである（最初の文の前に見えるもの：{s}、読み取りに渡すもの：{t}）" := Translate.PathOrder t j s texts zs
reading_phrase soOfGoogleSql (c : Proto.Msg) : "{c}が、GoogleSQL の組み込みの関数の呼び出しであること" := Tree.OfGoogleSql c
reading_phrase soCallee (p : Tree.Spellings) (c : Proto.Msg) : "{p}で、呼び出し{c}の相手（組み込みの関数では、空）" := Tree.calleeOf p c
reading_phrase soNeededOf (p : Tree.Spellings) (m : Proto.Msg) : "{p}で、答え{m}の挙げる、文の使うもののすべて" note "どの深さにあるものも、解析していない関数の本体の文字列も入る。" := Tree.neededOf p m
reading_phrase soModelNamed (p : Tree.Spellings) (x : Proto.Msg) : "{p}で、モデルを挙げる所{x}の、宣言した名前（宣言に無ければ、空）" := Tree.modelNamed p x
reading_names Flowtract.GoogleSql.Tree.needed_all : "spelling" => "名前の対応", "m" => "文への答え", "x" => "答えの中の所", "u" => "使うもの", "code" => "本体の文字列"
reading_names Flowtract.Translate.step_made_first : "sha" => "ハッシュ関数", "i" => "渡したもの", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "d" => "変換", "f" => "固定の内容", "ds" => "記述子", "done" => "読み終えたノード",
  "e" => "使うノード", "path" => "実行の種類", "start" => "初めの範囲", "texts" => "送る文字列", "zs" => "文の並び", "z" => "使う文", "before" => "前の文", "after" => "後の文", "u" => "文の使うもの", "p" => "直接使うもの",
  "o" => "使うもの", "x" => "作り手の一つ", "made" => "作った名前", "y" => "作る文"

/-! ## When a premise about the environment or about the rows of a function is printed (`Tree.Zone`, `Tree.NeverFails`) -/

reading_phrase soTold (d : Translate.Delivered) : "{d}の読み取りの前提のうち、報告に書くもの" note "既定のタイムゾーンについての強い方の文があるときは、弱い方を書かない。" := d.toldPremises
reading_phrase soZonePremises : "既定のタイムゾーンが UTC であるという前提の 2 つの文" := Tree.zonePremises
reading_phrase soWritesStamp (sql : String) (m : Proto.Msg) : "SQL：{sql}か、その答え{m}に、TIMESTAMP のある型の変換か、タイムゾーンまで書いた文字列 1 つの定数のほかの、TIMESTAMP の定数か語があるかどうか" := Tree.writesStamp sql m
reading_phrase soAggFails (f : Tree.Fn) : "集約関数{f}が、数や長さの大きすぎることのほかに、失敗しうるかどうか" := Tree.Fn.aggFails f
reading_phrase soPlaceFails (f : Tree.Fn) (t : Tree.Ty) (n : String) (as : List Tree.Expr) : "書かれた引数が{as}で、結果の型が{t}、NULL の扱いが{n}の、位置で決まる窓関数{f}が、行番号の大きすぎることのほかに、失敗しうるかどうか" := Tree.Fn.placeFails f t n as
reading_phrase soRowOf (as : List Tree.Expr) (r : Core.Row) : "値の並び{r}が、書かれた引数{as}の値でありうること（定数の引数の所には、その値がある）" := Tree.RowOf as r
reading_noun soFormEnv : "たどる時に見える、ビューの名前と、契約の約束" := Tree.FormEnv
reading_noun soWrittenForm : "文の書き方をたどって見つけたもの" := Tree.WrittenForm
reading_phrase soScanForm (s : Tree.Scan) (E : Tree.FormEnv) (L : List Tree.ColId) : "{s}を、{E}と、最も新しい行の列{L}のもとで、たどって見つけたもの" := Tree.Scan.form E L s
reading_phrase soFormFolds (w : Tree.WrittenForm) : "{w}に、失敗しうる集約関数、窓関数、テーブル関数のどれかの呼び出しがあるかどうか" := w.folds
reading_phrase soSameUnfailing (M : Tree.Meaning) (M' : Tree.Meaning) : "{M}と{M'}が、失敗しうる集約関数と窓関数、テーブル関数の結果のほかは、同じであること" := M.SameUnfailing M'
reading_phrase soZoneNamed (b : List Char) : "文字の並び{b}に、日付と時刻のほかに、UTC との差かタイムゾーンの名前まで書いてあるかどうか" := Tree.zoneNamed b
reading_phrase soPlacedFn (f : Tree.Fn) : "窓関数{f}の値が、行の位置で決まるかどうか" := Tree.Fn.placed f

/-! ## The order of the columns of a call (`Tree.Placed`) -/

reading_phrase soMoved (M : Tree.Meaning) (mv : Tree.Moves) : "{M}で、{mv}が並べ替えるどのテーブル関数も、もとの関数と同じ引数に、同じ行を、列だけを並べ替えて返し、同じ失敗をするという条件" := M.Moved mv
reading_phrase soPlaced (mv : Tree.Moves) (s : Tree.Stmt) : "{s}の、どの深さにあるテーブル関数の呼び出しも、{mv}で列を並べ替えた関数の呼び出しに書き直した文"
  note "呼び出しは、同じ列を、新しい位置で取り出す。ほかは変わらない。" := s.placed mv
reading_names Flowtract.GoogleSql.Tree.Stmt.placed_ev : "M" => "関数の意味", "mv" => "列の並べ替え", "tables" => "テーブル", "s" => "文", "res" => "結果"

reading_names Flowtract.Translate.step_written_told : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "n" => "読むノード", "x" => "書く要素", "t" => "書かれるテーブル",
  "m" => "ほかのノード", "input" => "入力かどうか", "live" => "ビュー化の可能性", "mid" => "途中の要素"
reading_names Flowtract.Translate.step_written_later : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "n" => "前提の挙げる名前", "t" => "入力", "y" => "読み取り"
reading_names Flowtract.Translate.step_made_alone : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "c" => "変換済みのノード", "u" => "更新", "n" => "持ち越すノード", "x" => "閉包の外の要素"
/-! ## A meaning in every part of what is accepted (`Whole.EveryPart`) -/

reading_noun soItem : "ノードの残したもの" note "テーブルなら計算した行の並び、ビューなら問い合わせ文。" := Tree.Item
reading_phrase soNodesEvAt (T : String → Tree.Tables) (M : String → Tree.Meaning) (its : List (String × Tree.Item)) (ns : List Tree.Node) (r : Except Core.Err (List (String × Tree.Item))) :
    "名前と残したものの組{its}に続けて{ns}を順に、文ごとの入力テーブル{T}とノードごとの解析木の意味{M}で実行すると、{r}が許される" := Tree.Nodes.EvAt T M its ns r
reading_phrase soSeen (T : Tree.Tables) (M : Tree.Meaning) (its : List (String × Tree.Item)) : "{T}に、名前と残したものの組{its}を加えた、文から見えるテーブルの内容（ビューを読む意味：{M}）" := Tree.seen T M its
reading_phrase soNodeWhole (E : List Tree.Extern) (M : Tree.Meaning) (T : Tree.Tables) (x : Tree.Node) :
    "{T}と{M}のもとで、{x}の文も、条件が閉じているときに代わりに読む文も、書き直して同じ結果を許し、そのどの部分にも、使うどの関数にも、結果かエラーがある（外部の関数：{E}）" := Tree.Node.Whole E M T x
reading_names Flowtract.Whole.step_whole : "sha" => "SHA-256の計算", "i" => "渡されたもの", "format" => "出力の形式", "toFile" => "書き出しの有無", "d" => "渡された変換", "cs" => "契約の一覧", "p" => "ノードの場合", "E" => "実行の世界",
  "U" => "対応外の列の中身の型", "H" => "見つける入力テーブル", "before" => "前のノード", "after" => "後のノード", "x" => "達したノード", "its" => "前のノードの残したもの", "n" => "計算するノード"

reading_noun soNodeWork : "ノードごとの処理" note "ノードが実行するものと、それを直した問い合わせのノードの組。" := Tree.NodeWork
reading_phrase soNodeWorkWork (x : Tree.NodeWork) : "{x}の実行するもの" := x.work
reading_phrase soNodeWorkNodes (x : Tree.NodeWork) : "{x}を直した問い合わせのノードの並び" := x.nodes
reading_phrase soScriptStart (T : Tree.Tables) (its : List (String × Tree.Item)) (s : Tree.Names) (M : Tree.Meaning) : "{T}と、前のノードの残したもの{its}から、{s}のスクリプトが始まるときに見えるテーブルの内容（ビューを読む意味：{M}）" := Tree.before T its s M
reading_phrase soCommandWhole (E : List Tree.Extern) (M : Tree.Meaning) (T : Tree.Tables) (c : Tree.Command) :
    "{T}と{M}のもとで、{c}に結果かエラーがあり、読むテーブルの名前を替え、書き直しても同じ結果を許し、そのどの部分にも、使うどの関数にも、結果かエラーがある（外部の関数：{E}）" := Tree.Command.Whole E M T c
reading_names Flowtract.Whole.step_statement_whole : "sha" => "SHA-256の計算", "i" => "渡されたもの", "format" => "出力の形式", "toFile" => "書き出しの有無", "d" => "渡された変換", "cs" => "契約の一覧", "p" => "ノードの場合", "rep" => "読み取りの報告",
  "ds" => "型の表", "ws" => "各ノードの実行内容", "xs" => "処理の並び", "all" => "契約の定数", "E" => "実行の世界", "U" => "対応外の列の中身の型", "F" => "全列の実行前のテーブル", "xb" => "前の処理", "xa" => "後の処理", "x" => "スクリプトの処理",
  "start" => "始まりの名前", "outs" => "残るテーブル", "cb" => "前の文", "ca" => "後の文", "c" => "達した文", "ms" => "計算ノードの並び", "its" => "前のノードの残したもの", "st" => "前の文の後の状態", "m" => "計算するノード"

end Flowtract.Words
