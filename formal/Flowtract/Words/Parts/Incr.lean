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
reading_phrase incrWorkQuery (ns : List Tree.Node) : "順に実行する問い合わせ{ns}" := Tree.Work.query ns
reading_phrase incrWorkScript (s : Tree.Names) (outs : List (String × String)) (cs : List Tree.Command) (ms : List String) :
    "文{cs}を順に実行するスクリプト（前もって分かっていること：{s}、残るテーブルの、文の中での名前と後のノードが読む名前：{outs}、文ごとの関数の意味を決めるノード：{ms}）"
  := Tree.Work.script s outs cs ms
reading_phrase incrWorksEv (T : Tree.Tables) (M : String → Tree.Meaning) (its : List (String × Tree.Item)) (ws : List Tree.Work) (r : Except Core.Err (List (String × Tree.Item))) :
    "{T}と、前のノードが作った内容{its}の上で、{ws}を、ノードごとの解析木の意味{M}で順に実行した結果として、{r}が許される"
  note "スクリプトは文を 1 つずつ実行する。後のノードが読むのは、スクリプトが成功した後に残るテーブルの内容だけ。" := Tree.Works.Ev T M its ws r
reading_phrase incrWorksLeaves (T : Tree.Tables) (M : String → Tree.Meaning) (ws : List Tree.Work) (t : String) (r : Except Core.Err (List (List Value))) :
    "{T}のもとで{ws}を、ノードごとの解析木の意味{M}で、文のまま順に実行すると、対象{t}の結果として{r}が許される"
  note "スクリプトは文を 1 つずつ実行する。後のノードが読むのは、スクリプトが成功した後に残るテーブルの内容だけ。" := Tree.Works.Leaves T M ws t r

/-! ## What a node of a translation sends -/

reading_phrase incrChosen (desk : String → Translate.Desk) (ts : List Schema.Table) (moved : List String) (n : Adapter.RawNode) (b : Core.Branch) (w : Translate.Script) :
    "{w}は、場合{b}に{n}が実行するスクリプトである（読み取りの材料：{desk}、依存先のテーブル：{ts}、増分更新で内容の変わったノード：{moved}）"
  note "テーブルが無ければ作成、在れば増分更新、全件更新を求められて宣言が許せば全件更新のスクリプト。自分のテーブルの前の内容を持ち越さない操作は含まない。" := Translate.Chosen desk ts moved n b w
reading_phrase incrRan (desk : String → Translate.Desk) (ages ts : List Schema.Table) (moved : List String) (n : Adapter.RawNode) (b : Core.Branch) (w : Translate.Script) (all : List Tree.Command) :
    "{w}は、場合{b}に{n}が実行するスクリプトで、{all}は、それについて送る文の並びである（読み取りの材料：{desk}、依存先のテーブル：{ts}、期限つきの宣言：{ages}、増分更新で内容の変わったノード：{moved}）"
  note "自分のテーブルの前の内容を持ち越さない操作も含む。" := Translate.Ran desk ages ts moved n b w all
reading_phrase incrMakesView (desk : String → Translate.Desk) (ts : List Schema.Table) (n : Adapter.RawNode) :
    "操作{n}が、自分の名前のビューか外部テーブルを、1 つだけ作る（解析の設定{desk}、宣言された表{ts}）" := Translate.MakesView desk ts n
reading_phrase incrRuns (desk : String → Translate.Desk) (ts : List Schema.Table) (n : Adapter.RawNode) (w : Translate.Script) : "{w}は、どれかの場合に{n}が実行するスクリプトである（読み取りの材料：{desk}、依存先のテーブル：{ts}）" := Translate.Runs desk ts n w
reading_phrase incrSends (desk : String → Translate.Desk) (ages ts : List Schema.Table) (moved : List String) (n : Adapter.RawNode) (s : Tree.Stage) (b : Core.Branch) (w : Tree.Work) :
    "{w}は、場合{b}に{n}が実行するものである（変換が渡した処理：{s}、読み取りの材料：{desk}、依存先のテーブル：{ts}、期限つきの宣言：{ages}、増分更新で内容の変わったノード：{moved}）"
  note "スクリプトの文は、枠組みが送るジョブの文字列から切り出した文への、解析器の答えを読んだもの。古い分割の行が期限で消えるテーブルについては、行が消えることも書き加える。" := Translate.Sends desk ages ts moved n s b w
reading_phrase incrFromArtifact (i : Translate.StepInput) (d : Translate.Delivered) (rep : Adapter.ReadReport) (ds : Proto.Descriptors) (cs : List Translate.ContractDecl)
    (n : Translate.CoreNode) (b : Core.Branch) (w : Tree.Work) :
    "{w}は、場合{b}に{d}の{n}が実行するもので、{i}に含まれる解析器の答えと、成果物の読み取り{rep}にあるそのノードの SQL から来る（メッセージの型の表：{ds}、契約：{cs}）"
  := Translate.FromArtifact i d rep ds cs n b w

reading_phrase incrStored {U : Type} (F : Translate.FullTables U) : "{F}を、解析木が読むテーブルの内容として見たもの" note "値の意味を持たない列は、値なしとして見える。" := F.stored

/-! ## The checks behind the comparison -/

reading_phrase incrEvery (n : String) (x : Tree.Stage) : "ノード{n}の処理{x}の、どの場合の文も並べたもの" := Tree.Stage.every n x
reading_phrase incrLeft (n : String) (x : Tree.Stage) : "ノード{n}の処理{x}が残すテーブルかビューの、後のノードが読む名前の並び" := Tree.Stage.left n x
reading_phrase incrHides (es : Tree.Stages) (m : String) : "{es}のどれかのノードの途中の内容の名前が{m}であるかどうか" note "後のノードが読める、残るテーブルの名前は、途中の内容の名前に含めない。" := Tree.Stages.hides es m
reading_phrase incrApart (es : Tree.Stages) : "{es}のどの文も、ほかのノードの途中の内容を読まず、再帰の作業テーブルの名前を持つ途中の内容も無いかどうか" := Tree.Stages.apart es
reading_phrase incrMadeAs (n : String) (own : Tree.ScopeTable) (c : List Tree.Node) :
    "作成の文{c}がテーブル{n}を、{own}の列の型で作るかどうか" := Translate.madeAs n own c

reading_names Flowtract.Translate.step_statements : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "cs" => "契約の一覧",
  "all" => "契約の定数", "U" => "対応外の列の中身の型", "F" => "全列の実行前のテーブル", "ws" => "各ノードの実行内容", "ds" => "型の表", "t" => "結果のテーブル"

/-! ## The moment of the run -/

reading_noun incrMomentAssumptionText : "実行の時点を名指しする前提に添える文" := Translate.momentAssumptionText
reading_noun incrMomentStatementText : "実行の時点を名指しする要件の文に添える文" := Translate.momentStatementText
reading_phrase incrNamesMoment (i : Verify.Input) (n : String) : "{i}で、名前が{n}の要件の文か前提の条件が、実行の時点を名指しするかどうか" := Verify.namesMoment i n

reading_phrase clockInService (c : Clock) : "{c}は、UTC で 2000-01-01 以後、2100-01-01 より前である" := c.InService
reading_noun clockSample : "2000-01-01 00:00:00（UTC）" := Clock.sample
reading_noun clockServiceStart : "2000-01-01 00:00:00 UTC のマイクロ秒での値" := Core.serviceStart
reading_noun clockServiceEnd : "2100-01-01 00:00:00 UTC のマイクロ秒での値" := Core.serviceEnd
reading_phrase clockReads (ns : Closure) (t : String) : "ノード{ns}から対象{t}を作るどれかの計画が、現在の日付か時刻を使うかどうか" := Core.Closure.readsClock ns t
reading_phrase clockClocked (es : Core.Stages) (t : String) : "対象{t}のための{es}の文のうち、現在の日付か時刻を使うもの（属するノードと、文の名前の組の一覧）"
  note "どの場合の文も数える。ビューの中の文は、それを読むノードのものになる。" := es.clocked t
reading_phrase clockModelClocks (m : Verify.Model) : "{m}の文のうち、始まる時点が問題になるものの名前の一覧" note "現在の日付か時刻を使う文と、対象を作る文。" := m.clocks
reading_phrase clockModelOrder (m : Verify.Model) : "{m}の、始まる時点が問題になる文の、始まる順（先の文と後の文の組の一覧）" := m.order
reading_phrase clockProgramClocks (P : Verify.Program) : "{P}の文のうち、始まる時点が問題になるものの名前の一覧" note "現在の日付か時刻を使う文と、対象を作る文。どの場合の文も含む。使う文が無ければ空。" := P.clocks
reading_phrase clockProgramOrder (P : Verify.Program) : "{P}の、始まる時点が問題になる文の、始まる順（先の文と後の文の組の一覧）" := P.order
reading_phrase clockMomentsFit (cs : List String) (order : List (String × String)) (E : RunWorld) : "世界{E}で、文{cs}はどれも 2000-01-01 以後、2100-01-01 より前（UTC）に始まり、組{order}のどれでも、先の文は後の文より後には始まらない" := MomentsFit cs order E
reading_phrase clockOrderOf (ns : List String) (es : Core.Stages) : "{es}の文のうち{ns}にあるものの、始まる順（先の文と後の文の組の一覧）"
  note "1 つのノードの文は順に始まり、ノードは、読むノードの後に始まる。" := es.order ns
reading_phrase clockGoesAhead (es : Core.Stages) (a b : String) : "{es}で、文{a}は文{b}より先に進む"
  note "同じノードの同じ場合の前の文であるか、{b}のノードが直接または間接に読むノードの文であること。" := es.GoesAhead a b
reading_phrase clockFits (m : Verify.Model) (E : RunWorld) : "世界{E}で、{m}の、現在の日付か時刻を使う文と対象を作る文は、どれも 2000-01-01 以後、2100-01-01 より前（UTC）に、実行の順に始まる"
  note "そのような文が無ければ、何も求めない。入力データの中の日付や時刻については、何も述べない。" := m.ClockFits E
reading_phrase clockPremiseOf (P : Verify.Program) : "{P}の、現在の日付か時刻を使う文と対象を作る文が、どれも 2000-01-01 以後、2100-01-01 より前（UTC）に、実行の順に始まるという前提"
  note "入力データの中の日付や時刻については、何も述べない。" := P.clockPremise
reading_phrase clockRefOf (P : Verify.Program) : "{P}についての、実行の時点の前提を指す参照" := P.clockRef
reading_phrase clockAlone (m : Verify.Model) : "{m}は、場合の無いパイプラインの全体を表す"
  note "実行の前に無いテーブルが無く、時点の一覧が、文から計算したものであること。" := m.Alone
reading_phrase clockNodesOf (d : Translate.Delivered) : "{d}のノードのうち、現在の日付か時刻を使う文を持つもの" := d.clockNodes
reading_noun clockStatementText : "実行の時点についての前提の文" := Translate.clockStatement
reading_phrase clockGenerated (d : Translate.Delivered) : "{d}のために Flowtract が生成した、実行環境についての前提の一覧" note "容量についてのものと、実行の時点についてのもの。"
  := Verify.generatedPremises d
reading_phrase clockPrinted (ns : List String) : "ノード{ns}のための、実行の時点についての前提" := Verify.PrintedPremise.clock ns
reading_phrase clockMark : "文を始める時点の範囲の前提に頼ることを示す印" := Assess.Mark.clock
reading_phrase clockRests (r : Assess.Rests) : "{r}のうち、現在の日付や時刻を使うノードの一覧" := r.clock

end Flowtract.Words
