import Flowtract.Words.Help
import Flowtract.Words.Parts.Cases
import Flowtract.Assess.Cause

/-!
# Flowtract.Words.Parts.Assess — words of the causes that the diagnosis tells
-/

namespace Flowtract.Words

open _root_.Flowtract.Assess

/-! ## Reads of tables that are not declared -/

reading_phrase daReference (p : Project) (n : Adapter.RawNode) (part : Part) (t : String) : "{p}の{n}の{part}が、依存先に宣言されていないテーブル{t}を読むことの妨げ" := p.reference n part t
reading_phrase daReferences (p : Project) (n : Adapter.RawNode) (parts : List PartReport) : "{p}の{n}について、診断{parts}のクエリが読む、宣言の無いテーブルごとの妨げの一覧" := referenceObstacles p n parts
reading_phrase daSelfRead (later : Adapter.Writer → Bool) (ws : List Adapter.Writer) (n : Adapter.RawNode) (path : Adapter.RunPath) :
    "{path}で、{n}のクエリが自分のテーブルを読む前に、それを作るもの（要素{ws}のうち、{later}で後にしか動かないと分かるもののほかの文も調べる）" := selfRead later ws n path
reading_noun daAbsentFails : "作りうるものが無いこと" := SelfRead.absentFails
reading_phrase daTextsBefore (n : Adapter.RawNode) (path : Adapter.RunPath) : "{path}で、{n}のクエリより前に送る SQL の並び" := textsBefore n path
reading_phrase daCreates (own text : String) : "SQL {text}に、テーブル{own}を作る文があるかどうか" := createsTable own text
reading_phrase daOpen (text : String) : "SQL {text}の文のうち、何を作るかが文字列から決まらないものの一覧" := openStatements text
reading_phrase daUndeclared (n : Adapter.RawNode) (parts : List PartReport) : "診断{parts}のクエリが読む、{n}の依存先に宣言されていないテーブルと、そのクエリの組の一覧" := undeclared n parts
reading_noun daUnorderedRead : "順序を宣言せずにプロジェクトのテーブルを読むこと" := Matter.unorderedRead
reading_noun daPreviousRead : "ノードより後に作られるテーブルを読むこと" := Matter.previousRead
reading_noun daOwnMade : "前の文が作った自分のテーブルを、作成のクエリが読むこと" := Matter.ownTableMade
reading_noun daOwnAbsent : "作るものの見つからない自分のテーブルを読むこと" := Matter.ownTableAbsent
reading_noun daOwnUnsure : "ほかのものが先に作るかもしれない自分のテーブルを読むこと" := Matter.ownTableUnsure
reading_noun daMetadataView : "BigQuery がテーブルやジョブの情報を答えるビューを読むこと" := Matter.metadataView
reading_phrase daDeclareOrder (ns : List String) : "{ns}が読むテーブルとの順序を宣言すること" := NextStep.declareOrder ns
reading_phrase daFirstRun (ns : List String) : "テーブルの無い実行で{ns}が失敗しないかを確かめること" := NextStep.firstRun ns

/-! ## Causes -/

reading_phrase daCause (kind : String) (o : Obstacle) : "種別{kind}のノードの{o}の原因" := cause kind o
reading_noun daConfirmed : "確定" := Certainty.confirmed
reading_phrase daBasisSeen (b : Basis) : "{b}が、成果物の記載か、解析か、変換の結果であるかどうか" := b.seen
reading_phrase daSettled (sentFor : String → Option String) (rs : List NodeReport) :
    "診断{rs}の妨げに、もとの妨げのあるノードを書いたもの（前後の文だけのノードは{sentFor}のビューの名前で書く）" := settled sentFor rs
reading_noun daContractList : "契約の一覧が、宣言されたままでは使えないこと" := Matter.contractList
reading_names Flowtract.Assess.confirmed_seen : "kind" => "ノードの種別", "o" => "妨げ", "c" => "原因", "m" => "種類"
reading_names Flowtract.Assess.result_grounded : "sha" => "SHA-256の計算", "b" => "診断の始まり", "asked" => "送った要求の識別値", "pool" => "解析器の答え", "s" => "途中の状態", "r" => "ノードの診断", "o" => "妨げ", "x" => "起点ノードの名前", "t" => "起点ノードの診断", "p" => "起点の妨げ"

/-! ## Types that a statement of the project writes -/

reading_noun daStatedColumns : "契約の無い関数の型に頼る列で調べたこと" := Matter.statedColumns
reading_phrase daStatedObstacle (d : String) : "テーブル{d}の、契約の無い関数の型に頼る列を使って調べたことの妨げ" := statedObstacle d
reading_phrase daLeans (r : NodeReport) : "{r}のテーブルの列が、読んだテーブルを通してか、直接に、契約の無い関数の、作る文の書いた型に頼るかどうか" := r.leans
reading_noun daDeclared : "診断のために解析器に宣言する関数" := Provisional.Declared
reading_phrase daDeclaredPath (d : Provisional.Declared) : "{d}の名前の部分の並び" := d.path
reading_phrase daAllStated (ds : List Provisional.Declared) : "{ds}のどの結果の型も、関数を作る文の書いたものであるかどうか" := Provisional.allStated ds
reading_phrase daNext (ds : List Provisional.Declared) (new : Option Provisional.Declared) : "宣言{ds}で解析器が断り、新しく宣言できる関数が{new}であるときの、次に試す宣言" := Provisional.next ds new
reading_phrase daLookedBehind (D : GoogleSql.Tree.Decls) (part : Part) (node sql : String) (reads : List String) (why : List Obstacle) (ds : List Provisional.Declared) (m : Proto.Msg) :
  "ノード{node}の、種類が{part}のクエリ{sql}（テーブル{reads}を読み、元の妨げは{why}）を、関数{ds}を宣言し、宣言{D}と解析器の答え{m}で調べた診断" := lookedBehind D part node sql reads why ds m
reading_phrase daOfUnknown (part : Part) (path : List String) : "種類が{part}のクエリの呼ぶ、名前が{path}の関数を、解析器が知らないという妨げ" := ofUnknown part path
reading_phrase daTells (o u : Obstacle) : "{o}の説明が{u}の説明で始まるかどうか" := o.tells u
reading_names Flowtract.Assess.behind_told : "D" => "宣言", "part" => "クエリの種類", "node" => "ノードの名前", "sql" => "クエリ", "reads" => "読むテーブル", "why" => "元の妨げ", "ds" => "宣言した関数の一覧", "m" => "解析器の答え", "d" => "宣言した関数", "o" => "妨げ"
reading_names Flowtract.Assess.Provisional.stated_once : "ds" => "宣言した関数の一覧"
reading_names Flowtract.Assess.stated_reported : "sha" => "SHA-256の計算", "b" => "診断の始まり", "x" => "途中の状態", "r" => "渡された結果", "u" => "調べた診断", "v" => "読まれるテーブルの診断", "q" => "クエリの診断", "o" => "妨げ"

/-! ## Assumed columns -/

reading_phrase daAssumedObstacle (x : String × String) : "表と、もとのノードの組{x}について、その表の列を仮定して調べたことの妨げ" := assumedObstacle x
reading_phrase daAssuming (r : NodeReport) (ds : List (String × String)) : "{r}に、テーブル{ds}の列を仮定したことを書いたもの" := r.assuming ds
reading_names Flowtract.Assess.assumed_told : "r" => "ノードの診断", "ds" => "仮列のテーブル一覧", "x" => "仮列のテーブル"
reading_phrase daExamined (r : NodeReport) : "{r}のノードのクエリを解析器に渡したかどうか" := r.examined
reading_phrase daFromMetadata (r : NodeReport) : "{r}のテーブルの列が、SQL だけからは分からず、メタデータによるかどうか" := r.fromMetadata
reading_phrase daRests (r : NodeReport) : "{r}のテーブルの列が、読んだテーブルを通してか、直接に、メタデータによるかどうか" := r.rests
reading_phrase daEarly (r : NodeReport) : "{r}のノードを調べたときに、まだ診断が済んでおらず、メタデータの列で読んだテーブルの一覧" := r.early
reading_names Flowtract.Assess.undeclared_reported : "sha" => "SHA-256の計算", "b" => "診断の始まり", "x" => "途中の状態", "r" => "渡された結果", "u" => "調べた診断", "q" => "クエリの診断", "t" => "読むテーブル", "n" => "ノード", "earlier" => "先行診断の一覧", "part" => "クエリの種類", "o" => "妨げ"
reading_names Flowtract.Assess.early_recorded : "p" => "プロジェクト", "pool" => "解析器の答え", "done" => "済んだ診断", "n" => "ノード", "r" => "ノードの診断", "d" => "読むテーブル", "q" => "クエリの診断"
reading_names Flowtract.Assess.early_reported : "sha" => "SHA-256の計算", "b" => "診断の始まり", "x" => "途中の状態", "r" => "渡された結果", "u" => "調べた診断", "q" => "クエリの診断", "n" => "ノード", "earlier" => "先行診断の一覧", "d" => "読むテーブル", "o" => "妨げ"
reading_phrase daAsks {sha : ByteArray → String} (s : Session sha) (n : Adapter.RawNode) (earlier : List NodeReport) (q : PartReport) : "{q}は、{n}の診断が挙げるクエリのものであり、その診断は、やりとり{s}で、{earlier}がすべて済んだ直後に済んだ" := s.Asks n earlier q
reading_names Flowtract.Assess.assumed_reported : "sha" => "SHA-256の計算", "b" => "診断の始まり", "x" => "途中の状態", "r" => "渡された結果", "u" => "調べた診断", "v" => "仮列のテーブルの診断", "q" => "クエリの診断", "o" => "妨げ"

end Flowtract.Words
