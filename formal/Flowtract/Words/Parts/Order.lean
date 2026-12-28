import Flowtract.Words.Parts.Cases
import Flowtract.Words.EngineMore
import Flowtract.Translate.Parallel
import Flowtract.Translate.Connected
import Flowtract.Translate.Begun
import Flowtract.Translate.Unordered

/-!
# Flowtract.Words.Parts.Order — words for the order of the nodes, parallel runs and the contents of earlier runs

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.Parallel
namespace Flowtract.Words

/-! ## The declared order (`Adapter.Order`, `Adapter.Past`) -/

reading_phrase orEarlier (es : List (String × String)) (a b : String) : "{es}をたどると、{a}は必ず{b}より先に終わる"
  note "依存先を 1 つ以上たどって着くこと。閉包の並びで前にあることとは違う。" := Adapter.Earlier es a b
reading_phrase orEdges (ns : List Adapter.RawNode) : "{ns}の宣言された順序"
  note "ノードと、それが待つものの組。順序だけの依存（アサーションなど）も数え、無効にされた要素を通る順序は数えない。" := Adapter.orderEdges ns
reading_phrase orImpliedNodes (ss : List String) (ns : List Adapter.RawNode) : "{ns}に、順序の決まっている依存先と宣言されたソース{ss}のうち SQL に名前があるものを加えたもの" := Adapter.impliedNodes ss ns
reading_phrase orImplied (n : Adapter.RawNode) : "{n}の依存先のうち、宣言されていないが加えたもの" := n.implied
reading_phrase orStanding (n : Adapter.RawNode) : "{n}が始まるときに必ず在るとするテーブル" := n.standing
reading_phrase orLeavesTable (n : Adapter.RawNode) : "{n}が、終わったときに自分の名前のテーブルを必ず残すかどうか" := n.leavesTable
reading_phrase orOrder (ns : List Adapter.RawNode) (ss : List String) : "{ns}とソース{ss}の順序" := Adapter.Order.of ns ss
reading_phrase orPastReads (o : Adapter.Order) (ws : List Adapter.Writer) (ns : List Adapter.RawNode) (ts : List Schema.Table) (n : Adapter.RawNode) :
    "{n}が、前までの実行の残した内容を読むテーブルと、その宣言と、読めない理由（順序：{o}、要素の SQL：{ws}、ノード：{ns}、作者の宣言：{ts}）" := n.pastReads o ws ns ts
reading_phrase orWithPast (n : Adapter.RawNode) (rs : List (String × Schema.Table × Option String)) : "{n}に、前までの実行の残した内容についての{rs}を書き加えたもの" := n.withPast rs
reading_phrase orPast (n : Adapter.RawNode) : "{n}が、前までの実行の残した内容を読むテーブル" := n.past
reading_phrase orPastName (t : String) : "前までの実行がテーブル{t}に残した内容を表す名前" := Adapter.pastName t
reading_phrase orRunsFor (ns : List Adapter.RawNode) (n : Adapter.RawNode) (x : String) : "{ns}のうち、{n}の問い合わせを文として実行しうるノードに、{x}がある"
  note "ビューでなければ、そのノード自身。ビューなら、それを直接か、ほかのビューを通して読む、ビューでないノード。" := Adapter.RunsFor ns n x
reading_phrase orFills (x : Adapter.Writer) (w : String) : "{x}の SQL に、テーブル{w}を作りうる、列の一覧だけの CREATE TABLE IF NOT EXISTS があるかどうか" := x.fills w

/-! ## Parallel runs (`Parallel`) -/

reading_phrase orStmt (V : Type) : "読むテーブルと書くテーブルの決まった文（内容の型：{V}）" note "始まったときの内容を読み、終わったときに、書いたものが一度に現れる。" := Stmt V
reading_phrase orJob (V : Type) : "文を順に送るノード（内容の型：{V}）" := Job V
reading_phrase orState (V : Type) : "並行な実行の途中の状態（内容の型：{V}）" note "いまの内容、ノードごとの終わった文の数、動いている文が始まったときの内容。" := State V
reading_phrase orNow {V : Type} (c : State V) : "{c}のいまの内容" := c.now
reading_phrase orEnded {V : Type} (c : State V) : "{c}での、ノードごとの終わった文の数" := c.ended
reading_phrase orStmts {V : Type} (j : Job V) : "{j}が送る文の並び" := j.stmts
reading_phrase orJobName {V : Type} (j : Job V) : "{j}の名前" := j.name
reading_phrase orWritesOf {V : Type} (u : Stmt V) : "{u}が書くテーブル" := u.writes
reading_phrase orWaits {V : Type} (js : List (Job V)) : "{js}の宣言された順序" := waits js
reading_phrase orReaches {V : Type} (js : List (Job V)) (s : Contents V) (c : State V) : "{js}を、宣言された順序だけを守って並行に実行すると、{s}から始めて{c}に着きうる" := Reaches js s c
reading_phrase orComplete {V : Type} (js : List (Job V)) (c : State V) : "{c}では、{js}のどのノードも終わっている" := c.complete js
reading_phrase orBreaks {V : Type} (js : List (Job V)) (c : State V) : "{c}では、{js}の動いている文のどれかが失敗しうる" := c.breaks js
reading_phrase orBegun {V : Type} (c : State V) (x : String) : "{c}では、ノード{x}が始まっている" := c.begun x
reading_phrase orInTurn {V : Type} (js : List (Job V)) : "{js}の文を、並びのとおりに 1 つずつつないだもの" := inTurn js
reading_phrase orSerial {V : Type} (us : List (Stmt V)) (s t : Contents V) : "{us}を 1 つずつ実行すると、{s}から{t}になりうる" := Serial us s t
reading_phrase orSerialFails {V : Type} (us : List (Stmt V)) (s : Contents V) : "{us}を{s}から 1 つずつ実行すると、どれかが失敗しうる" := SerialFails us s
reading_phrase orPart {V : Type} (ps js : List (Job V)) : "{js}は{ps}の一部で、ほかのノードは、その一部が読み書きするテーブルに書かない"
  note "一部のどのノードも、全体と同じ文を送り、その依存先は、全体の宣言された順序で先に来る。" := Part ps js
reading_phrase orAgrees {V : Type} (js : List (Job V)) (c d : State V) : "{c}と{d}は、{js}の進み具合と、それらが読み書きするテーブルの内容で同じである" := Agrees js c d
reading_phrase orPlayed {V : Type} (d : Translate.Delivered) (as : List (Job V)) (ns : List Translate.CoreNode) (js : List (Job V)) : "{js}は、{d}のノードの並び{ns}を、順に 1 つずつ表す（並行に動くもの：{as}）"
  note "名前と依存先が同じで、どの文も、書くのは、そのノードが残すテーブルだけ、読むのは、それと、ビューを開いて読むテーブルだけである。ほかのノードが触れないテーブルは、読んでも書いてもよい。" := d.Played as ns js

/-! ## Names in the theorems -/

reading_names Flowtract.Adapter.implied_sound : "sources" => "宣言されたソース", "nodes" => "読み取ったノード", "n" => "補ったノード", "t" => "加えたテーブル"
reading_names Flowtract.Adapter.implied_order : "sources" => "宣言されたソース", "nodes" => "読み取ったノード", "a" => "待たれるもの", "b" => "待つもの", "s" => "ソース"
reading_names Flowtract.Adapter.standing_sound : "sources" => "宣言されたソース", "nodes" => "読み取ったノード", "n" => "補ったノード", "t" => "残っているテーブル", "m" => "作るノード"
reading_names Flowtract.Adapter.past_sound : "sources" => "宣言されたソース", "writers" => "要素の送るSQL", "declared" => "作者の宣言", "nodes" => "プロジェクトのノード", "n0" => "読むノード",
  "t" => "読むテーブル", "x" => "動くノード", "w" => "書く要素", "d" => "内容の宣言"
reading_names Flowtract.Translate.past_untouched : "sources" => "宣言されたソース", "writers" => "要素の送るSQL", "declared" => "作者の宣言", "nodes" => "プロジェクトのノード", "n" => "読むノード",
  "t" => "読むテーブル", "V" => "内容の型", "f" => "内容の変え方", "js" => "実行するノード", "e" => "順序の組", "m" => "書くノード", "k" => "文の番号", "u" => "書く文", "w" => "書く要素", "j" => "読むノードの実行", "s" => "実行の前の内容", "c" => "途中の状態"
reading_names Flowtract.Translate.step_parallel : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "V" => "内容の型", "js" => "実行するノード", "s" => "実行の前の内容", "c" => "途中の状態"
reading_names Flowtract.Parallel.ended_before : "V" => "内容の型", "js" => "実行するノード", "s" => "実行の前の内容", "c" => "途中の状態", "m" => "先のノード", "x" => "始まっているノードの名前"
reading_names Flowtract.Parallel.part_reaches : "V" => "内容の型", "ps" => "プロジェクトのノード", "js" => "閉包のノード", "s" => "実行の前の内容", "c" => "全体の状態", "c'" => "閉包の状態"

reading_names Flowtract.Translate.step_shown_now : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "f" => "共通の材料", "v" => "計算するビュー", "t" => "読むもの"

reading_names Flowtract.Verify.Program.no_case_excluded : "p" => "どのテーブルもある場合", "p'" => "ほかの場合", "E" => "実行の世界", "db" => "その入力", "db'" => "ほかの場合の入力", "t" => "入力テーブル", "s" => "持ち越すテーブル", "n" => "名前"
reading_names Flowtract.Verify.Program.InCase.same : "n" => "名前", "m" => "指されるもの", "p" => "場合", "db" => "入力"

/-! ## The first run that makes its table -/

reading_phrase orSpares (c : GoogleSql.Tree.Command) (t : String) : "{c}が、テーブル{t}を読まず、変えず、作らず、消しもしないかどうか" := c.spares t
reading_phrase orSameEnd (E E' : String → Option Bool) (S S' : GoogleSql.Tree.Meaning → GoogleSql.Tree.Tables) (t : String)
    (a b : GoogleSql.Tree.State × Option GoogleSql.Core.Err) :
    "{a}と{b}は、終わり方も、テーブル{t}のほかの内容も同じで、エラーで終わったのでなければ、そのテーブルの内容も同じである（前に在るテーブル：{E}と{E'}、その内容：{S}と{S'}）"
  := GoogleSql.Tree.SameEnd E E' S S' t a b
reading_phrase orBegunBefore (done : List Translate.Done) (t x : String) : "{done}の依存をたどると、{x}が読むより前に、テーブル{t}を無ければ作る文が、必ず終わっている"
  note "その文は、読むノード自身が読む前に送るか、宣言された依存をたどって必ず先に終わるノードが送る。" := Translate.BegunBefore done t x
reading_phrase orBegins (e : GoogleSql.Tree.Env) (z : Translate.ReadItem) (t : String) : "{z}は、どの実行でも行われる CREATE TABLE IF NOT EXISTS で、テーブル{t}を作る（読み取りの環境：{e}）"
  note "問い合わせも LIKE、COPY、CLONE も無い。そのテーブルを作る最初の文なら、宣言された列だけを持つテーブルを、読む文より先に作る。" := z.Begins e t
reading_phrase orIsPastName (n : String) : "{n}が、前までの実行がテーブルに残した内容を表す名前かどうか" := Adapter.isPastName n
reading_phrase orPastTable (n : String) : "前までの実行の内容を表す名前{n}の、もとのテーブルの名前" := Adapter.pastTable n
reading_phrase orDoneBegun (d : Translate.Done) : "{d}のどのスクリプトも、読む前に、無ければ作るテーブル" := d.begun
reading_phrase orRawBegun (n : Adapter.RawNode) : "{n}が、最初の実行では行の無いテーブルを表すかどうか"
  note "前までの実行が残した内容を表すノードだけが持つ。偽なら、最初の実行では、読む文が失敗する。" := n.begun
reading_phrase orMayWrite (n : Adapter.RawNode) : "{n}のもとのテーブルに、読むノードより先に書くかもしれない要素" note "実行するもののすべてが、成果物から分からないもの。" := n.mayWrite
reading_phrase orBetween (n : Adapter.RawNode) : "{n}のもとのテーブルに書く要素が読むノードを待つ順序の、間にある要素" := n.between
reading_phrase orWritesIt (w : Adapter.Writer) (t : String) : "{w}が{t}に書くと分かるかどうか" := w.writes t
reading_phrase orFillsIt (w : Adapter.Writer) (t : String) : "{w}が、{t}を、無ければ作るだけかどうか" := w.fills t
reading_names Flowtract.Adapter.past_between : "sources" => "宣言されたソース", "writers" => "要素の送るSQL", "declared" => "作者の宣言", "nodes" => "プロジェクトのノード", "n0" => "読むノード",
  "t" => "読むテーブル", "x" => "動くノード", "w" => "書く要素", "b" => "間の要素", "k" => "書く要素のSQL", "p" => "残した内容のノード"
reading_phrase orPastNodes (ss : List String) (ws : List Adapter.Writer) (ts : List Schema.Table) (ns : List Adapter.RawNode) :
    "{ns}に、前までの実行の残した内容を表すノードを加えたもの（ソース：{ss}、要素の SQL：{ws}、作者の宣言：{ts}）" := Adapter.pastNodes ss ws ts ns
reading_names Flowtract.Adapter.past_unclear : "sources" => "宣言されたソース", "writers" => "要素の送るSQL", "declared" => "作者の宣言", "nodes" => "プロジェクトのノード", "n0" => "読むノード",
  "t" => "読むテーブル", "x" => "動くノード", "w" => "書く要素", "p" => "残した内容のノード"
reading_phrase orDoneForm (d : Translate.Done) : "{d}の問い合わせの結果のテーブルの、分割とクラスタ化" := d.form
reading_names Flowtract.GoogleSql.Tree.begun_script : "E" => "前の有無", "E'" => "別の始まりの有無", "S" => "前の内容", "S'" => "別の始まりの内容", "t" => "テーブル",
  "M" => "関数の意味", "cols" => "書かれた列", "cs1" => "前の文の並び", "cs2" => "後の文の並び", "x" => "前の文", "n" => "ほかのテーブル"
reading_names Flowtract.Translate.step_begun : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "f" => "決まっているもの", "ds" => "記述子", "done" => "読み終えたノードの並び",
  "p" => "残した内容のノード", "e" => "読むか作るノード", "a" => "送るノード", "r" => "求めるもの", "t" => "作るテーブル", "tables" => "宣言した表", "path" => "実行の種類", "before" => "初めの範囲",
  "texts" => "送る文字列", "z" => "作る文"
reading_phrase orDoneTouches (d : Translate.Done) (t : String) : "ノード{d}の文が、ほかのノードのテーブル{t}を読むかどうか"
  note "結果に残らない文が読むものも数える。" := d.touches t
reading_phrase orOpening (s : GoogleSql.Tree.Scope) : "{s}のうち、前までの実行が残した内容を読むテーブル" := s.opening
reading_phrase orScopeBegun (s : GoogleSql.Tree.Scope) : "{s}のうち、無ければ作る文を、もう送ってあるテーブル" := s.begun
reading_phrase orOpeningName (o : GoogleSql.Tree.Opening) : "{o}の名前" := o.name
reading_phrase orMeantBy (o : GoogleSql.Tree.Opening) (n : String) : "{n}が、テーブル{o}か、前までの実行がそこに残した内容の名前かどうか" := o.meantBy n
reading_names Flowtract.GoogleSql.Tree.item_finds : "env" => "木の外の情報", "s" => "文の前の範囲", "it" => "読む文", "m" => "解析器の答え", "x" => "読んだ結果", "c" => "挙げる所",
  "n" => "挙げられた名前", "o" => "以前の内容の表", "k" => "読み取った文", "n'" => "読まれる名前"

/-! ## Reads without a declared order (`Adapter.Drawn`, `Translate.Unordered`) -/

reading_phrase orSeenName (t r : String) : "ノード{r}が、順序の決まっていないテーブル{t}に見る内容を表す名前" := Adapter.seenName t r
reading_phrase orIsSeenName (n : String) : "{n}が、順序の決まっていない読み取りの見る内容を表す名前かどうか" := Adapter.isSeenName n
reading_phrase orAwaited (n : String) (ds : List String) : "ノード{n}の依存先{ds}のうち、ツールが実際に終わりを待つもの"
  note "見る内容を表す名前のノードは、もとのテーブルの後に並べるが、実際の実行で、それを待つものは無い。" := Adapter.awaited n ds
reading_phrase orDrawnNodes (ss : List String) (ws : List Adapter.Writer) (ts : List Schema.Table) (ns0 ns : List Adapter.RawNode) :
    "{ns}に、順序の決まっていない読み取りの見る内容を表すノードを加えたもの（ソース：{ss}、要素の SQL：{ws}、作者の宣言：{ts}、プロジェクトのノード：{ns0}）" := Adapter.drawnNodes ss ws ts ns0 ns
reading_phrase orDrawn (n : Adapter.RawNode) : "{n}が、順序の決まっていないまま読むとして受け付けたテーブル" := n.drawn
reading_phrase orOneQuery (n : Adapter.RawNode) : "{n}が、1 つのクエリの結果を自分のテーブルに書くだけかどうか" note "前後の文も、更新も、契約も無い。" := n.oneQuery
reading_phrase orScript (V : Type) : "参照で書いた文を順に送るノード（内容の型：{V}）" := Parallel.Script V
reading_phrase orItem (V : Type) : "ノードの文か、2 つの内容の一方を選ぶ文（内容の型：{V}）" := Parallel.Item V
reading_phrase orScriptJob {V : Type} (j : Parallel.Script V) : "{j}が実際に送る文" := j.job
reading_phrase orItemStmt {V : Type} (x : Parallel.Item V) : "{x}の、読むテーブルと書くテーブルの決まった文" := x.stmt
reading_phrase orLines {V : Type} (d : Translate.Delivered) (all : List (Parallel.Script V)) (ns : List Translate.CoreNode) (js : List (Parallel.Script V)) (xs : List (Parallel.Item V)) :
    "{d}のノードの並び{ns}を、同じ順に、実際に送る文{js}と、モデルの文{xs}が表す（並行に動くもの：{all}）"
  note "前までの内容を表すノードには、文が無い。見る内容を表すノードには、前までの内容と、いまの内容の、一方を選ぶ文が 1 つある。ほかのノードの文は、どちらでも同じで、実際に送る文は、見る内容の代わりに、始まった時点のもとのテーブルを読む。" := d.Lines all ns js xs
reading_phrase orDrawnOf (t : String) (ds : List Translate.Done) (e : Translate.Done) : "{ds}に、テーブル{t}の順序の決まっていない読み取りがあり、{e}が、読むノードか、テーブルを作るノードかどうか" := Translate.drawnOf t ds e
reading_phrase orStarting (d : Translate.Delivered) (n : String) : "{d}の、名前{n}のノードが無ければ作る、順序の決まっていない読み取りのあるテーブル" := d.starting n
reading_phrase orEases {V : Type} (f : String → V → V) (ts : List String) (k j : Parallel.Job V) :
    "ノード{k}が、{ts}のそれぞれを、無ければ{f}で変えて作る文を送ることのほかは、ノード{j}と同じである"
  note "{j}では、その文の所に、何もしない文がある。" := Parallel.Eases f ts k j
reading_phrase orReadied {V : Type} (f : String → V → V) (st : String → List String) (js : List (Parallel.Job V)) (s : Parallel.Contents V) :
    "内容{s}のうち、{js}のノードが無ければ作るテーブル（{st}）を、{f}で変えたもの" := Parallel.readied f st js s
reading_names Flowtract.Parallel.begun_first : "V" => "内容の型", "js" => "替えた後のノードの並び", "g" => "実際のノード", "f" => "内容の変え方", "st" => "作るテーブル", "s" => "実行の前の内容", "c" => "途中の状態",
  "c'" => "替えた実行の状態", "m" => "作る文のノード", "j" => "読み書きするノード", "t" => "テーブル", "v" => "内容", "u" => "文"
reading_names Flowtract.Adapter.drawn_sound : "sources" => "宣言されたソース", "writers" => "要素の送るSQL", "declared" => "作者の宣言", "nodes0" => "プロジェクトのノード", "nodes" => "加えた後のノード", "n" => "読むノード",
  "t" => "読むテーブル", "m" => "作るノード", "w" => "書く要素", "d" => "内容の宣言", "s" => "見る内容のノード"
reading_names Flowtract.Translate.step_unordered : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "V" => "内容の型", "js" => "送られる文", "is" => "モデルの文", "s" => "実行の前の内容", "f" => "内容の変え方", "g" => "実際のノード", "j" => "ノード", "t" => "変えるテーブル", "v" => "変える内容",
  "c" => "途中の状態", "n" => "見る内容のノード", "e" => "モデルの終わりの内容", "x" => "テーブル"
reading_names Flowtract.Translate.step_seen : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "n" => "見る内容のノード", "q" => "問い合わせ", "cols" => "型の並び", "w" => "実行の環境", "db" => "テーブルの内容",
  "m" => "実行名", "A" => "以前の行", "B" => "今回の行", "x" => "終わり方", "t" => "残る行", "r" => "行"

end Flowtract.Words
