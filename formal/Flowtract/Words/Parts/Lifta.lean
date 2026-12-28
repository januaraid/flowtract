import Flowtract.Words.Parts.Followed
import Flowtract.Words.Parts.ScriptItems
import Flowtract.Translate.Ends
import Flowtract.Translate.Lifted
import Flowtract.Translate.Uses
import Flowtract.Translate.Written
import Flowtract.Translate.Kept
import Flowtract.Translate.QueryNames
import Flowtract.Translate.Relations
import Flowtract.Translate.RolledBack
import Flowtract.GoogleSql.Tree.Script.InForce
import Flowtract.GoogleSql.Tree.Script.Hidden
import Flowtract.GoogleSql.Core.Builtin.Time.ZoneShown

/-! # Flowtract.Words.Parts.Lifta — words for what a delivered translation uses, writes and asks for -/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

namespace Flowtract.Words

reading_phrase liUnanswered (rs : List Translate.Response) (l : List Translate.Request) : "{l}は 1 つ以上の要求を持ち、そのどれもが、{rs}の答えを待っている" note "その要求への答えが、渡された答えに入っていないこと。" := Translate.Unanswered rs l
reading_noun liUsed : "文が使うもの" note "呼び出される関数か、読むテーブルとその列。" := Tree.Used
reading_phrase liUsedFn (f : Tree.Fn) : "{f}の呼び出し" := Tree.Used.fn f
reading_phrase liUsedTable (n : String) (cs : List (Tree.Col × Nat)) : "テーブル{n}を読むこと（読む列と、テーブルの中での位置：{cs}）" := Tree.Used.table n cs
reading_phrase liUses (D : Tree.Decls) (s : Tree.Stmt) : "{s}が使うものの一覧（どの深さにあるものも含み、宣言は{D}）"
  note "GROUPING SETS や PIVOT などを、基本の書き方に直した後の文について数える。" := s.uses D
reading_phrase liNamedAt (names : List String) (cs : List (Tree.Col × Nat)) : "読む列{cs}のどれについても、その名前は、{names}の同じ位置の名前である" := Tree.NamedAt names cs
reading_phrase liAllListed (n : String) (cs : List Tree.Command) (l : List String) (t : Tree.Names) :
    "{cs}が書く、一時テーブルのほかのどのテーブルも、{n}か、{l}に入っているか、文の後に残るか不明である（文の後に知っていることは{t}）"
  note "書くとは、作るか、行を変えるか、消すこと。不明とは、最後に書いたものが在ると言えないこと。" := Translate.AllListed n cs l t
reading_phrase liZoneAfter (z : Option Tree.ZoneSet) (k : Tree.ItemKind) : "{k}の文の後の、スクリプトが決めた既定のタイムゾーン（文の前は{z}）" := k.zoneAfter z
reading_phrase liRelationNames (n : Adapter.RawNode) : "{n}のテーブルの名前として文に書く文字列が、そのノードの名前を表す"
  note "テーブルを書く文を持たない操作には、その文字列が無い。" := n.RelationNames
reading_phrase liPutsBack (its : List Tree.Script.Item) (vs : List (Tree.VarTypes × Tree.Original)) :
    "文の並び{its}のどの ROLLBACK も、{vs}が正常に終わる実行では、トランザクションの始まりのときのテーブルの内容に戻す"
  note "変数のテーブルと、行を控えるテーブルは除く。" := Translate.PutsBack its vs

end Flowtract.Words
