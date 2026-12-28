import Flowtract.Words.Parts.Cases
import Flowtract.Words.Parts.Order
import Flowtract.Verify.Stopped
import Flowtract.ParallelStopped

/-! # Words for runs that stop partway (`Flowtract.Verify.Stopped`, `Flowtract.ParallelStopped`) -/

open Flowtract Flowtract.Parallel Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

reading_phrase stContents (V : Type) : "テーブルごとの内容（内容の型：{V}）" := Contents V
reading_phrase stSettled {V : Type} (js : List (Job V)) : "{js}の並びは宣言された順序を守り、読み書きの重なるどの 2 つのノードにも、宣言された順序がある"
  note "一方の書くテーブルを、他方が読むか書くとき、重なるという。ノードの名前は互いに異なる。" := Settled js
reading_phrase stFinal (es : Core.Stages) (n : String) : "{es}での、テーブル{n}の実行の後の内容の名前"
  note "実行の前の内容を持つノードでは、前の内容と区別する名前になる。ほかのノードでは、ノードの名前のまま。" := es.final n
reading_phrase stHalts (P : Verify.Program) (all : List Core.Contract) (as : List AssumptionDef) (n : String) (vers : List String) (db : Database) (t : Table) :
    "契約{all}と前提{as}を満たす、{db}に対する{P}の実行は、途中で止まって、テーブル{n}に行{t}を残しうる（書いた内容の名前：{vers}）"
  note "書いた内容の名前は、テーブルに書く文のそれぞれが作る内容の、モデルの中での名前。初めのいくつかの文を終えたところで止まる。1 つも終えずに止まることも、すべて終えることも含む。" := P.Halts all as n vers db t
reading_phrase stReached (P : Verify.Program) (all : List Core.Contract) (as : List AssumptionDef) (n : String) (vers : List String) (start : Table → Prop) (t : Table) :
    "契約{all}と前提{as}を満たす{P}の、途中で止まってもよい実行を 0 回以上繰り返した後に、テーブル{n}の内容は{t}でありうる（書いた内容の名前：{vers}、最初の実行の前の内容についての条件：{start}）"
  note "書いた内容の名前は、テーブルに書く文のそれぞれが作る内容の、モデルの中での名前。最初の実行の前には、テーブルがまだ無いか、条件を満たす内容がある。ほかの入力は、実行のたびに変わってよい。" := P.ReachedStopping all as n vers start t
reading_phrase stHaltGoal (P : Verify.Program) (all : List Core.Contract) (as : List AssumptionDef) (n : String) (vers : List String) (inv : Table → Prop) :
    "契約{all}と前提{as}を満たす{P}のどの実行も、どこで止まっても、テーブル{n}に、条件{inv}を満たす内容を残す（書いた内容の名前：{vers}）" := P.haltGoal all as n vers inv
reading_phrase stWrittenOnce (P : Verify.Program) : "{P}の対象を、最後の 1 つの文だけが書くかどうか" := P.writtenOnce
reading_phrase stPartway {V : Type} (js : List (Job V)) (ended : String → Nat) : "終えた文の数{ended}は、{js}を依存先から順に途中まで進めたものである"
  note "1 つでも文を終えたノードの依存先は、文をすべて終えている。" := Partway js ended
reading_phrase stUpTo {V : Type} (js : List (Job V)) (ended : String → Nat) : "{js}の文を、ノードごとに{ended}の数だけ、並びのとおりにつないだもの" := inTurnUpTo js ended
reading_phrase stAfter {V : Type} (runs : Contents V → List (Job V) → Prop) (between : Contents V → Contents V → Prop) (start : Contents V → Prop) (s : Contents V) :
    "途中で止まってもよい実行を 0 回以上繰り返した後に、全部のテーブルの内容は{s}でありうる（実行しうるノードの並び：{runs}、実行の間の変化：{between}、最初の内容の条件：{start}）" := After runs between start s

reading_names Flowtract.Verify.Program.after_every_stop : "n" => "テーブル名", "vers" => "書いた内容の名前", "inv" => "保たれる性質", "start" => "最初の内容の条件", "all" => "契約の一覧", "as" => "前提の一覧"
reading_names Flowtract.Verify.Program.after_every_stop_once : "inv" => "保たれる性質", "start" => "最初の内容の条件", "all" => "契約の一覧", "as" => "前提の一覧"
reading_names Flowtract.Verify.Program.halt_of_post : "inv" => "保たれる性質", "all" => "契約の一覧", "as" => "前提の一覧"
reading_names Flowtract.Parallel.stopped_serial : "V" => "内容の型", "js" => "実行するノード", "s" => "実行の前の内容", "c" => "停止時の状態"
reading_names Flowtract.Parallel.kept_across_stops : "V" => "内容の型", "runs" => "実行しうるノードの並び", "between" => "実行の間の変化", "start" => "最初の内容の条件", "inv" => "保たれる性質", "js" => "実行するノード", "s" => "前の内容", "s'" => "後の内容", "ended" => "終えた文の数"

end Flowtract.Words
