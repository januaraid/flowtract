import Flowtract.Words.Parts.Sound
import Flowtract.Verify.Lifted

/-!
# Flowtract.Words.Parts.Sizes — words for the premises on the environment, said of one run

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

namespace Flowtract.Words

reading_phrase szSameAt (E E' : RunWorld) (ran : List String) : "文{ran}のどれについても、{E}と{E'}で、実行の環境と外部の処理の答えが同じであること" := RunWorld.SameAt E E' ran
reading_phrase szClosureRan (nodes : Closure) (t : String) : "{nodes}の実行が時点を読みうる文の名前の一覧（対象：{t}）" := Closure.ran nodes t
reading_phrase szRan (P : Verify.Program) (c : Verify.Case) : "{P}で、場合{c}に実行する文の名前の一覧" note "対象の名前も入る。" := P.ran c
reading_phrase szMoments (cs : List String) (order : List (String × String)) (ran : List String) (E : RunWorld) :
    "世界{E}で、文{cs}のうち実行するもの（{ran}）は、どれも 2000-01-01 以後、2100-01-01 より前（UTC）に始まり、組{order}をたどって先と分かる文は、後の文より後には始まらないこと"
  note "実行しない文の時点については、何も述べない。" := RunMomentsFit cs order ran E
reading_phrase szRunClockFits (P : Verify.Program) (c : Verify.Case) (E : RunWorld) : "世界{E}で、{P}の場合{c}に実行する文の始まる時点が、前提を満たすこと"
  note "時点が問題になる文についてだけ述べる。" := P.RunClockFits c E
reading_phrase szLimited (l : Option Nat) : "{l}が INT64 に収まる数であること" note "LIMIT が無ければ、成り立たない。" := limited l
reading_names Flowtract.Verify.Program.world_of_run : "all" => "契約の一覧", "db" => "入力データベース", "n" => "文の名前", "m" => "この実行の文の名前", "st" => "ノード別の選択"
reading_names Flowtract.Verify.sqlRun_at : "sha" => "ハッシュ関数", "format" => "出力の形式", "toFile" => "ファイル出力の指定", "ts" => "要件だけが名前を挙げるテーブル", "res" => "実行の結果"

end Flowtract.Words
