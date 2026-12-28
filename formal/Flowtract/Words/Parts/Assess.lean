import Flowtract.Words.Help
import Flowtract.Words.Parts.Cases

/-!
# Flowtract.Words.Parts.Assess — words of the causes that the diagnosis tells
-/

namespace Flowtract.Words

open _root_.Flowtract.Assess

/-! ## Reads of tables that are not declared -/

reading_phrase daReference (p : Project) (n : Adapter.RawNode) (part : Part) (t : String) : "{p}の{n}の{part}が、依存先に宣言されていないテーブル{t}を読むことの妨げ" := p.reference n part t
reading_phrase daReferences (p : Project) (n : Adapter.RawNode) (parts : List PartReport) : "{p}の{n}について、診断{parts}のクエリが読む、宣言の無いテーブルごとの妨げの一覧" := referenceObstacles p n parts
reading_phrase daSelfRead (ws : List Adapter.Writer) (n : Adapter.RawNode) (path : Adapter.RunPath) :
    "{path}で、{n}のクエリが自分のテーブルを読む前に、それを作るもの（ほかの要素{ws}の文も調べる）" := selfRead ws n path
reading_noun daAbsentFails : "作るものが成果物のどこにも見つからないこと" := SelfRead.absentFails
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

end Flowtract.Words
