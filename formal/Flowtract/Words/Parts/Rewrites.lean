import Flowtract.Words.Parts.ScriptVariables
import Flowtract.Words.Parts.ScriptItems
import Flowtract.Translate.Rollback

/-!
# Flowtract.Words.Parts.Rewrites — words for what a script becomes when its statements are written as other ones

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

/-! ## ROLLBACK (`GoogleSql.Tree.Script.Undone`) -/

reading_noun rwSaved : "ROLLBACK で元に戻すテーブル" note "テーブルとその列、一時テーブルかどうか、トランザクションの始まりの時の行を控えるテーブルの名前。" := Tree.Saved
reading_phrase rwSavedTarget (s : Tree.Saved) : "{s}の、元のテーブル" := s.target
reading_phrase rwSavedKept (s : Tree.Saved) : "{s}の、行を控えるテーブルの名前" := s.kept
reading_phrase rwOfVariable (n : String) : "{n}が、変数の値を持つテーブルの名前かどうか" note "`@` で始まる。条件の値も、このようなテーブルに持つ。" := Tree.ofVariable n
reading_phrase rwHolds (T : Tree.Tables) (t : Tree.Target) (K : List (List Value)) : "内容が{T}のとき、テーブル{t}を読むと、行の並び{K}になりうる" := t.Holds T K
reading_phrase rwPlain (it : Tree.Script.Item) : "{it}が、トランザクションの始まりでも終わりでもない" := Translate.Plain it
reading_phrase rwUndoing (s : Tree.Scope) : "{s}の、いまのトランザクションの ROLLBACK が元に戻すテーブル（そのようなトランザクションの中でなければ値なし）" := s.undoing
reading_phrase rwTransaction (b : Bool) (u : Option (List String)) :
    "トランザクションの始まりか終わりという種類（始まりか：{b}、ROLLBACK が元に戻すテーブル：{u}）" note "COMMIT で終わるトランザクションでは、元に戻すテーブルは値なし。" := Tree.ItemKind.transaction b u

reading_names Flowtract.Translate.WrittenItems.rollback : "t" => "読み取りの環境", "j" => "ジョブの番号", "k" => "文の番号", "s" => "見えるもの", "pre" => "ROLLBACKより前の文",
  "rest" => "ROLLBACKより後の文", "e" => "ROLLBACKの文", "u" => "名前の一覧", "ws" => "読んだ文の全部", "E" => "前からあるか", "S" => "前の内容", "st" => "最初の状態", "st'" => "最後の状態",
  "p" => "BEGINより前の文", "a" => "BEGINの文", "q" => "トランザクションの中の文", "ts" => "復元する名前", "ss" => "復元するテーブル", "before" => "BEGINより前の並び",
  "inside" => "トランザクションの並び", "after" => "ROLLBACKより後の並び", "st0" => "BEGINの時の状態", "st1" => "ROLLBACKの後の状態", "it" => "中の文", "x" => "戻すテーブル", "w" => "控えの文",
  "K" => "行の並び", "n" => "テーブル名"

/-! ## CALL of a procedure of the script (`GoogleSql.Tree.Script.Items`) -/

reading_noun rwProcCall : "スクリプトが作った手続きの呼び出し" := Tree.ProcCall
reading_phrase rwCallPieces (q : String) (st : Tree.Cutting) (g : Option Nat) (c : Tree.ProcCall) :
    "スクリプト{q}の手続きの呼び出し{c}の始まりを、引数を変数として宣言する文に書き直した結果（呼び出しの前の状態：{st}、条件：{g}）" := Tree.callPieces q st g c
reading_phrase rwKnown (st : Tree.Cutting) : "{st}で宣言されている変数" := st.known
reading_phrase rwHides (st : Tree.Cutting) : "{st}で、文に見えない変数の名前" note "手続きの本体では、呼び出し側の変数。Flowtract が条件のために作った変数は入らない。" := st.hides
reading_phrase rwIsOwn (n : String) : "{n}が、Flowtract が作る変数か一時テーブルの名前（それを途中に含む名前も）かどうか" := Tree.Dynamic.isOwn n

reading_names Flowtract.GoogleSql.Tree.visible_seen : "s" => "見えるもの", "names" => "隠した名前", "n" => "テーブル名", "t" => "型", "v" => "変数"
reading_names Flowtract.GoogleSql.Tree.call_hides : "sql" => "スクリプト", "st" => "呼び出しの前の状態", "gate" => "条件", "c" => "呼び出し", "r" => "書き直した結果", "n" => "変数の名前"

end Flowtract.Words
