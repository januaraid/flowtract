import Flowtract.Words.Parts.Cases
import Flowtract.Words.EngineMore
import Flowtract.Translate.Parallel
import Flowtract.Translate.Connected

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
reading_phrase orFills (x : Adapter.Writer) (w : String) : "{x}の SQL に、テーブル{w}を作りうる、AS の無い CREATE TABLE IF NOT EXISTS があるかどうか" := x.fills w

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
reading_phrase orPlayed {V : Type} (d : Translate.Delivered) (ns : List Translate.CoreNode) (js : List (Job V)) : "{js}は、{d}のノードの並び{ns}を、順に 1 つずつ表す"
  note "名前と依存先が同じで、どの文も、書くのは、そのノードが残すテーブルだけ、読むのは、それと、ビューを開いて読むテーブルだけである。" := d.Played ns js

/-! ## Names in the theorems -/

reading_names Flowtract.Adapter.implied_sound : "sources" => "宣言されたソース", "nodes" => "読み取ったノード", "n" => "補ったノード", "t" => "加えたテーブル"
reading_names Flowtract.Adapter.implied_order : "sources" => "宣言されたソース", "nodes" => "読み取ったノード", "a" => "待たれるもの", "b" => "待つもの", "s" => "ソース"
reading_names Flowtract.Adapter.standing_sound : "sources" => "宣言されたソース", "nodes" => "読み取ったノード", "n" => "補ったノード", "t" => "残っているテーブル", "m" => "作るノード"
reading_names Flowtract.Adapter.past_sound : "sources" => "宣言されたソース", "writers" => "要素の送るSQL", "declared" => "作者の宣言", "nodes" => "プロジェクトのノード", "n0" => "読むノード",
  "t" => "読むテーブル", "x" => "動くノード", "w" => "書く要素", "d" => "内容の宣言"
reading_names Flowtract.Translate.past_untouched : "sources" => "宣言されたソース", "writers" => "要素の送るSQL", "declared" => "作者の宣言", "nodes" => "プロジェクトのノード", "n" => "読むノード",
  "t" => "読むテーブル", "V" => "内容の型", "js" => "実行するノード", "e" => "順序の組", "m" => "書くノード", "u" => "書く文", "w" => "書く要素", "j" => "読むノードの実行", "s" => "実行の前の内容", "c" => "途中の状態"
reading_names Flowtract.Translate.step_parallel : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "V" => "内容の型", "js" => "実行するノード", "s" => "実行の前の内容", "c" => "途中の状態"
reading_names Flowtract.Parallel.ended_before : "V" => "内容の型", "js" => "実行するノード", "s" => "実行の前の内容", "c" => "途中の状態", "m" => "先のノード", "x" => "始まっているノードの名前"
reading_names Flowtract.Parallel.part_reaches : "V" => "内容の型", "ps" => "プロジェクトのノード", "js" => "閉包のノード", "s" => "実行の前の内容", "c" => "全体の状態", "c'" => "閉包の状態"

reading_names Flowtract.Translate.step_shown_now : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "f" => "共通の材料", "v" => "計算するビュー", "t" => "読むもの"

reading_names Flowtract.Verify.Program.InCase.same : "n" => "名前", "m" => "指されるもの", "p" => "場合", "db" => "入力"

end Flowtract.Words
