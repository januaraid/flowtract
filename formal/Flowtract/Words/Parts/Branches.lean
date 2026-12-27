import Flowtract.Words.Parts.Whole
import Flowtract.Words.Parts.Followed
import Flowtract.Words.Parts.ScriptItems
import Flowtract.Translate.Branches

/-!
# Flowtract.Words.Parts.Branches — words for the check of the statements written for the branches of a script

Human names for the definitions in the propositions of `Translate.Branches`, written after reading each definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

reading_phrase brKept (t : Translate.Desk) (before : Tree.Scope) (texts : List String) :
    "分岐のために書いた文の並びが検査を通り、ジョブの文字列{texts}の、分岐のあるスクリプトに許される結果が、読んだ文の並びにも許されること（環境：{t}、初めに見えるもの：{before}）"
  note "分岐は、解析器の答えから読んだもの。文と条件のそれぞれは、その部分のために読んだ文から決まる。" := Translate.BranchesKept t before texts
reading_noun brKeeps : "分岐のために書いた文の並びが検査を通り、分岐のあるスクリプトに許される結果が、読んだ文の並びにも許されるという性質" := Translate.BranchesKept
reading_phrase brFollows (t : Translate.Desk) (before : Tree.Scope) (texts : List String) :
    "ジョブの文字列{texts}のスクリプトに分岐が無いか、分岐のために書いた文の並びが検査を通るかどうか（環境：{t}、初めに見えるもの：{before}）" := t.follows before texts
reading_phrase brReadJobs (t : Translate.Desk) (j : Nat) (s : Tree.Scope) (texts : List String) :
    "ジョブの文字列{texts}を順に読んだ、ジョブごとの、分岐の無い並びと、その要素ごとの、変数を残したまま読んだ文（環境：{t}、初めのジョブの番号：{j}、初めに見えるもの：{s}、読めなければ値なし）" := t.readJobs j s texts
reading_phrase brFollowed (s : Tree.Scope) (js : List (Tree.ReadJob Tree.Part)) :
    "読んだスクリプト{js}に分岐が無いか、分岐のために書いた文の並びが検査を通るかどうか（初めに見えるもの：{s}）"
  note "条件の値を入れる文、条件の付いた文、条件の下で宣言する変数に先に NULL を入れる文、ASSERT のそれぞれが、その場所で要る形をしていることを確かめる。" := Translate.followed s js
reading_phrase brAdded (js : List (Tree.ReadJob Tree.Part)) (n : String) : "{n}が、{js}のために加えた変数の名前であるかどうか" note "条件の変数か、条件の下で宣言する変数。" := Translate.addedIn js n
reading_phrase brStart (s : Tree.Scope) (js : List (Tree.ReadJob Tree.Part)) : "{js}の前のテーブルについて、仮定として使うこと（初めに見えるもの：{s}）" note "行を変えるテーブルのうち見えるものは、在って行の型が合う。見えない対象のテーブルは、最初に書くか消す文が CREATE TABLE IF NOT EXISTS なら、無い。" := Translate.startTables s js
reading_phrase brFromTexts (t : Translate.Desk) (j : Nat) (texts : List String) (ps : List (Tree.Control.Flow Tree.Part)) (js : List (Tree.ReadJob Tree.Part)) :
    "{ps}は、ジョブの文字列{texts}のそれぞれから読んだスクリプトで、{js}は、その分岐の無い並びである（環境：{t}、初めのジョブの番号：{j}）"
  note "繰り返しは、計算した回数だけ書き並べてある。" := Translate.FromTexts t j texts ps js
reading_noun brReading (α : Type) : "{α}の部分を読んだもの" note "関数の意味、読める変数、文、条件の式と、読んであるかどうか。" := Tree.Reading α
reading_phrase brReadings (α : Type) : "{α}の部分を読んだもの自身による、読んだ文と条件" := Tree.readings α
reading_phrase brJobsRead {α : Type} (M : Tree.Meaning) (Ms : List Tree.Meaning) (ps : List (Tree.Control.Flow α)) (js : List (Tree.ReadJob α)) (rs : List (Tree.Control.Flow (Tree.Reading α))) :
    "{rs}は、スクリプトの並び{ps}の文と条件を、そのために{js}で読んだものに置き換えたものである（文ごとの関数の意味：{Ms}、読まない部分の関数の意味：{M}）"
  note "分岐の中の文は、読んだ文から、並びのために付けた条件を除いたもの、条件は、そのために読んだ文の中の条件の式。必ず失敗する分岐とハンドラーの中は、読まない。ほかの並びは当てはまらない。" := Tree.JobsRead M Ms ps js rs
reading_phrase brEnds {α σ : Type} (W : Tree.Control.World α σ) (ps : List (Tree.Control.Flow α)) (s : σ) (o : Tree.Control.Out σ) :
    "状態{s}から、スクリプトの並び{ps}を順に実行した結果は、{o}でありうる（文と条件の働き：{W}）" note "失敗すれば、そこで終わる。" := Tree.endsAll W ps s o
reading_phrase brEntries (Ms : List Tree.Meaning) (es : List Tree.ReadStmt) : "読んだ文{es}のそれぞれに、関数の意味{Ms}を順に付けたもの" := Tree.entries Ms es
reading_phrase brStmts {α : Type} (js : List (Tree.ReadJob α)) : "{js}で読んだ文の全体" := Tree.stmtsOf js

reading_names Flowtract.Translate.step_branches : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Translate.Jobs.branches : "t" => "環境", "s" => "初期の可視表", "texts" => "ジョブの文字列", "cs" => "読取済み文", "s'" => "終了時の可視表",
  "js" => "読取済みジョブ", "M" => "関数の意味", "M0" => "未読部分の関数の意味", "T" => "外部テーブルの内容", "its" => "前のノードの内容", "helpers" => "補助テーブル",
  "start" => "初期の既知の変数", "target" => "対象テーブル", "final" => "対象の最終版", "ns" => "変換後のノード", "names" => "文別のノード名", "e" => "エラー", "n" => "名前", "r" => "内容",
  "x" => "テーブル", "ps" => "分岐つきスクリプト", "rs" => "読取後のスクリプト", "ms" => "文別の関数の意味", "N" => "文の意味", "W" => "文_条件の働き", "st" => "終了状態", "rows" => "対象の行", "its'" => "ノードの実行結果",
  "M'" => "文の関数の意味", "τ" => "文の変数", "w" => "失敗した文", "st'" => "失敗時の状態"

end Flowtract.Words
