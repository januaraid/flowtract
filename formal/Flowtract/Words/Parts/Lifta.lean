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
reading_phrase liUsedFn (f : Tree.Fn) : "使われる関数{f}" := Tree.Used.fn f
reading_phrase liUsedTable (n : String) (cs : List Tree.Col) (ps : List Nat) : "テーブル{n}を読むこと（読む列：{cs}、テーブルの中での位置：{ps}）" := Tree.Used.table n cs ps
reading_phrase liUses (D : Tree.Decls) (s : Tree.Stmt) : "{s}が使うものの一覧（どの深さにあるものも含み、宣言は{D}）"
  note "GROUPING SETS や PIVOT などを、基本の書き方に直した後の文について数える。" := s.uses D
reading_phrase liNamedAt (names : List String) (cs : List Tree.Col) (ps : List Nat) : "読む列{cs}の数は位置{ps}の数と同じで、どの列の名前も、{names}の、その位置の名前である" := Tree.NamedAt names cs ps
reading_phrase liTouches (w : String) (c : Tree.Command) : "{c}は{w}に内容を書くか、それを消す" := c.Touches w
reading_phrase liAssigns (w : String) (c : Tree.Command) : "{c}は変数{w}に値を入れる" note "条件の付いた文では、その中の文について言う。" := c.Assigns w
reading_phrase liMakesTemp (w : String) (c : Tree.Command) : "{c}は{w}を一時テーブルとして作る" note "条件の付いた文では、その中の文について言う。" := c.MakesTemp w
reading_phrase liEndsOpen (w : String) (cs : List Tree.Command) : "{cs}のうち{w}に触れる最後の文は、DROP TABLE か CREATE TABLE IF NOT EXISTS である"
  note "触れるとは、内容を書くか、消すこと。" := Tree.EndsOpen w cs
reading_phrase liAllListed (n : String) (cs : List Tree.Command) (l : List String) :
    "{cs}のどの実行が変えるどのテーブルも、変数と一時テーブルのほかは、{n}か、{l}に入っているか、それに触れる最後の文が DROP TABLE か CREATE TABLE IF NOT EXISTS のものである"
  note "変えるとは、実行の後の内容か有無が、前と違うこと。" := Translate.AllListed n cs l
reading_phrase liWellNamed (names : Tree.Spellings) (sql : String) (m : Proto.Msg) :
    "{m}の中の、宣言した外部の関数の呼び出しは、{sql}に、宣言したとおりの名前で書かれ、列の順序の決まっていない結果は、列の名前だけで読まれる（宣言した名前の綴り：{names}）"
  := Translate.WellNamed names sql m
reading_phrase liCastCall (a b f : String) : "種類{a}から種類{b}への書式の無い変換を、タイムゾーンの引数を持つ関数で書くと、{f}である" := Tree.CastCall a b f
reading_phrase liZoneAfter (z : Option Tree.ZoneSet) (k : Tree.ItemKind) : "{k}の文の後の、スクリプトが決めた既定のタイムゾーン（文の前は{z}）" := k.zoneAfter z
reading_phrase liRelationNames (n : Adapter.RawNode) : "{n}のテーブルの名前として文に書く文字列が、そのノードの名前を表す"
  note "テーブルを書く文を持たない操作には、その文字列が無い。" := n.RelationNames
reading_phrase liPutsBack (its : List Tree.Script.Item) (vs : List (Tree.VarTypes × Tree.Original)) :
    "文の並び{its}のどの ROLLBACK も、{vs}が正常に終わる実行では、トランザクションの始まりのときのテーブルの内容に戻す"
  note "変数のテーブルと、行を控えるテーブルは除く。" := Translate.PutsBack its vs

end Flowtract.Words
