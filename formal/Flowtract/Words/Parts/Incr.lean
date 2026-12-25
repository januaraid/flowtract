import Flowtract.Words.Parts.Cases
import Flowtract.Words.Parts.ScriptNodes
import Flowtract.Words.Parts.TreeParts
import Flowtract.Translate.Sends
import Flowtract.Verify.ModelConditions
import Flowtract.Assess.Rests

/-!
# Words for a whole pipeline of statements (`Tree.Script.Runs`, `Translate.Sends`)

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

/-! ## A run of queries and scripts -/

reading_noun incrWork : "ノードが 1 つの場合に実行するもの" note "1 つの問い合わせか、文を順に実行するスクリプト。" := Tree.Work
reading_phrase incrWorkQuery (n : Tree.Node) : "1 つの問い合わせ{n}" := Tree.Work.query n
reading_phrase incrWorkScript (s : Tree.Names) (t f : String) (cs : List Tree.Command) (ms : List String) :
    "文{cs}を順に実行するスクリプト（前もって分かっていること：{s}、文の中での対象の名前：{t}、後のノードが読む対象の内容の名前：{f}、文ごとの関数の意味を決めるノード：{ms}）"
  := Tree.Work.script s t f cs ms
reading_phrase incrWorksEv (T : Tree.Tables) (M : String → Tree.Meaning) (its : List (String × Tree.Item)) (ws : List Tree.Work) (r : Except Core.Err (List (String × Tree.Item))) :
    "{T}と、前のノードが作った内容{its}の上で、{ws}を、ノードごとの解析木の意味{M}で順に実行した結果として、{r}が許される"
  note "スクリプトは文を 1 つずつ実行する。後のノードが読むのは、スクリプトが成功した後の対象の内容だけ。" := Tree.Works.Ev T M its ws r
reading_phrase incrWorksLeaves (T : Tree.Tables) (M : String → Tree.Meaning) (ws : List Tree.Work) (t : String) (r : Except Core.Err (List (List Value))) :
    "{T}のもとで{ws}を、ノードごとの解析木の意味{M}で、文のまま順に実行すると、対象{t}の結果として{r}が許される"
  note "スクリプトは文を 1 つずつ実行する。後のノードが読むのは、スクリプトが成功した後の対象の内容だけ。" := Tree.Works.Leaves T M ws t r

/-! ## What a node of a translation sends -/

reading_phrase incrChosen (desk : String → Translate.Desk) (ts : List Schema.Table) (moved : List String) (n : Adapter.RawNode) (b : Core.Branch) (w : Translate.Script) :
    "{w}は、場合{b}に{n}が実行するスクリプトである（読み取りの材料：{desk}、依存先のテーブル：{ts}、増分更新で内容の変わったノード：{moved}）"
  note "テーブルが無ければ作成、在れば増分更新、全件更新を求められて宣言が許せば全件更新のスクリプト。" := Translate.Chosen desk ts moved n b w
reading_phrase incrSends (desk : String → Translate.Desk) (ts : List Schema.Table) (moved : List String) (n : Adapter.RawNode) (s : Tree.Stage) (b : Core.Branch) (w : Tree.Work) :
    "{w}は、場合{b}に{n}が実行するものである（変換が渡した処理：{s}、読み取りの材料：{desk}、依存先のテーブル：{ts}、増分更新で内容の変わったノード：{moved}）"
  note "スクリプトの文は、枠組みが送るジョブの文字列から切り出した文への、解析器の答えを読んだもの。" := Translate.Sends desk ts moved n s b w
reading_phrase incrFromArtifact (i : Translate.StepInput) (d : Translate.Delivered) (rep : Adapter.ReadReport) (ds : Proto.Descriptors) (cs : List Translate.ContractDecl)
    (n : Translate.CoreNode) (b : Core.Branch) (w : Tree.Work) :
    "{w}は、場合{b}に{d}の{n}が実行するもので、{i}に含まれる解析器の答えと、成果物の読み取り{rep}にあるそのノードの SQL から来る（メッセージの型の表：{ds}、契約：{cs}）"
  := Translate.FromArtifact i d rep ds cs n b w

reading_phrase incrStored {U : Type} (F : Translate.FullTables U) : "{F}を、解析木が読むテーブルの内容として見たもの" note "値の意味を持たない列は、値なしとして見える。" := F.stored

/-! ## The checks behind the comparison -/

reading_phrase incrEvery (n : String) (x : Tree.Stage) : "ノード{n}の処理{x}の、どの場合の文も並べたもの" := Tree.Stage.every n x
reading_phrase incrHides (es : Tree.Stages) (m : String) : "{es}のどれかのノードの途中の内容の名前が{m}であるかどうか" note "そのノードの結果の名前は、途中の内容の名前に含めない。" := Tree.Stages.hides es m
reading_phrase incrApart (es : Tree.Stages) : "{es}のどの文も、ほかのノードの途中の内容を読まないかどうか" := Tree.Stages.apart es
reading_phrase incrMadeAs (n : String) (own : Tree.ScopeTable) (c : List Tree.Node) :
    "作成の文{c}がテーブル{n}を、{own}の列の型で作るかどうか" := Translate.madeAs n own c

reading_names Flowtract.Translate.step_statements : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "cs" => "契約の一覧",
  "all" => "契約の定数", "U" => "対応外の列の中身の型", "F" => "全列の実行前のテーブル", "ws" => "各ノードの実行内容", "ds" => "型の表", "t" => "結果のテーブル"

/-! ## The moment of the run -/

reading_phrase clockInService (c : Clock) : "{c}は、UTC で 2000-01-01 以後、2100-01-01 より前である" := c.InService
reading_noun clockSample : "2000-01-01 00:00:00（UTC）" := Clock.sample
reading_noun clockServiceStart : "2000-01-01 00:00:00 UTC のマイクロ秒での値" := Core.serviceStart
reading_noun clockServiceEnd : "2100-01-01 00:00:00 UTC のマイクロ秒での値" := Core.serviceEnd
reading_phrase clockReads (ns : Closure) (t : String) : "ノード{ns}から対象{t}を作るどれかの計画が、現在の日付か時刻を使うかどうか" := Core.Closure.readsClock ns t
reading_phrase clockClocked (es : Core.Stages) (t : String) : "対象{t}のための{es}の文のうち、現在の日付か時刻を使うもの（属するノードと、文の名前の組の一覧）"
  note "どの場合の文も数える。ビューの中の文は、それを読むノードのものになる。" := es.clocked t
reading_phrase clockModelClocks (m : Verify.Model) : "{m}の文のうち、現在の日付か時刻を使うものの名前の一覧" := m.clocks
reading_phrase clockProgramClocks (P : Verify.Program) : "{P}の文のうち、現在の日付か時刻を使うものの名前の一覧" note "どの場合の文も含む。" := P.clocks
reading_phrase clockFits (m : Verify.Model) (E : RunWorld) : "世界{E}で、現在の日付か時刻を使う{m}のどの文も、2000-01-01 以後、2100-01-01 より前（UTC）に始まる"
  note "そのような文が無ければ、何も求めない。入力データの中の日付や時刻については、何も述べない。" := m.ClockFits E
reading_phrase clockPremiseOf (P : Verify.Program) : "現在の日付か時刻を使う{P}のどの文も、2000-01-01 以後、2100-01-01 より前（UTC）に始まるという前提"
  note "入力データの中の日付や時刻については、何も述べない。" := P.clockPremise
reading_phrase clockRefOf (P : Verify.Program) : "{P}についての、実行の時点の前提を指す参照" := P.clockRef
reading_phrase clockAlone (m : Verify.Model) : "{m}は、場合の無いパイプラインの全体を表す"
  note "実行の前に無いテーブルが無く、時点の一覧が、文から計算したものであること。" := m.Alone
reading_phrase clockNodesOf (d : Translate.Delivered) : "{d}のノードのうち、現在の日付か時刻を使う文を持つもの" := d.clockNodes
reading_noun clockStatementText : "実行の時点についての前提の文" := Translate.clockStatement
reading_phrase clockGenerated (d : Translate.Delivered) : "{d}のために Flowtract が生成した、実行環境についての前提の一覧" note "容量についてのものと、実行の時点についてのもの。"
  := Verify.generatedPremises d
reading_phrase clockPrinted (ns : List String) : "ノード{ns}のための、実行の時点についての前提" := Verify.PrintedPremise.clock ns
reading_noun clockTopic : "現在の日付と時刻についての確認事項" := Verify.ModelConditions.Topic.currentTime
reading_phrase clockMark : "実行の時点についての前提に頼ることを示す印" := Assess.Mark.clock
reading_phrase clockRests (r : Assess.Rests) : "{r}のうち、現在の日付や時刻を使うノードの一覧" := r.clock

end Flowtract.Words
