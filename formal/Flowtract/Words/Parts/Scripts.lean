import Flowtract.Words.Parts.ScriptItems
import Flowtract.Words.Parts.ScriptRead
import Flowtract.GoogleSql.Tree.Script.Loops

/-!
# Flowtract.Words.Parts.Scripts — words for texts, procedures, transactions and outside processing in a script

One statement of a script that is written as several ones (`GoogleSql.Tree.Script.Items`), and the text of an EXECUTE IMMEDIATE
(`GoogleSql.Tree.Script.Dynamic`). Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

reading_noun scServed : "契約が宣言した効果"
  note "スクリプトの外の処理の効果と、それを述べる契約の関数の名前、入力の列の名前、入力のテーブルごとの列の数。" := Tree.Served
reading_phrase scServedEffect (s : Tree.Served) : "{s}の内容" := s.effect
reading_noun scCutting : "切り出しの途中の状態" note "宣言された変数、値の分かっている文字列の変数、手続きの呼び出しの前の状態。" := Tree.Cutting
reading_noun scProcedure : "スクリプトが作る手続き" := Tree.Procedure
reading_noun scAround : "文の周り" note "スクリプトが作る手続きの全部と、いま本体を読んでいる手続き。" := Tree.Around
reading_phrase scEffectPieces (d : List Tree.Served) (st : Tree.Cutting) (w s : String) (as : List String) (v : Nat → Option String) (all : Option (List String)) (k : Nat) :
    "中身の分からない処理{s}（文の種類：{w}、引数の式：{as}、結果の入る変数：{v}、INTO の変数：{all}、文の始まり：{k}、状態：{st}）を、宣言{d}によって書き直した結果"
  := Tree.effectPieces d st w s as v all k
reading_phrase scTransactions (t : String) (b : Bool) (cs : List Tree.Cut) :
    "スクリプト{t}の文{cs}のトランザクションを調べた結果（並びの前に始まっているか：{b}）" := Tree.transactions t b cs
reading_phrase scClosed (b : Bool) (bs : List Bool) :
    "始まりを真、終わりを偽とした並び{bs}は、交互で、終わりで閉じている（並びの前に始まっているか：{b}）" := Tree.Closed b bs
reading_phrase scBegins : "文からトランザクションの始まりか終わりかを取り出す関数（どちらでもなければ値なし）" := Tree.Cut.begins?
reading_phrase scHiding (s : Tree.Scope) (ns : List String) : "{s}から変数{ns}を除いたもの" := s.hiding ns
reading_phrase scFill (ps : List (Option String × String)) (a : Tree.Dynamic.At) (n : Nat) (ts : List Tree.Dynamic.Token) :
    "部分の並び{ts}のパラメーターを、値{ps}の変数で置き換えた文字の並び（{a}から、{n}番目の ? から数え、置き換えられなければ値なし）" := Tree.Dynamic.fill ps a n ts
reading_phrase scPlain : "パラメーターの印の後ではない所" := Tree.Dynamic.At.plain
reading_phrase scLex (cs : List Char) : "部分に切った{cs}" := Tree.Dynamic.lex cs

reading_names Flowtract.GoogleSql.Tree.undeclared_refused : "served" => "宣言一覧", "st" => "途中の状態", "what" => "文の種類", "statement" => "処理名",
  "args" => "引数の式", "v" => "結果用の変数", "all" => "全部の変数", "start" => "文の始まり"
reading_names Flowtract.GoogleSql.Tree.transactions_closed : "sql" => "スクリプト", "cs" => "文の並び", "inside" => "開始済みか"
reading_names Flowtract.GoogleSql.Tree.hidden_unseen : "s" => "見えるもの", "names" => "隠した名前", "n" => "変数の名前"
reading_names Flowtract.GoogleSql.Tree.Dynamic.fill_nil : "s" => "実行する文字列", "r" => "置き換えた後の文字"

/-! ## Loops (`GoogleSql.Tree.Script.Loops`) -/

reading_noun lpProg (α : Type) : "{α}を文とする、繰り返しのあるスクリプト" note "文、分岐、ハンドラー、FOR、条件で抜ける繰り返しから成る。" := Tree.Control.Prog α
reading_noun lpLoop (α : Type) : "{α}を文とする、繰り返しの検査" note "条件、条件がどちらのときに抜けるか、抜けるときの文、続けるときの文の場所。" := Tree.Control.Loop α
reading_phrase lpEnds {α σ : Type} (W : Tree.Control.World α σ) (p : Tree.Control.Prog α) (s : σ) (o : Tree.Control.Out σ) :
    "{W}のもとで、繰り返しのあるスクリプト{p}を状態{s}から実行して、{o}になりうる" := p.Ends W s o
reading_phrase lpOver {α σ : Type} (W : Tree.Control.World α σ) (p : Tree.Control.Prog α) (s : σ) :
    "{W}のもとで、{p}を状態{s}から実行して、どこかの繰り返しが、見込みの回数を超えて続きうる"
  note "終わらない実行があれば、これが成り立つ。" := p.Over W s
reading_phrase lpUnroll {α : Type} (p : Tree.Control.Prog α) : "{p}の繰り返しを、見込みの回数だけ並べて書いたスクリプト"
  note "条件で抜ける繰り返しでは、見込みより早く抜けることと、見込みを超えて続くことを、失敗として書く。" := p.unroll
reading_phrase lpClosed {α : Type} (p : Tree.Control.Prog α) :
    "{p}のどのハンドラーも、決して成功して終わらないか、条件で抜ける繰り返しと関わらないかどうか"
  note "関わらないとは、ブロックの中にもハンドラーの中にも、条件で抜ける繰り返しが無いこと。" := p.closed
reading_phrase lpLoose {α : Type} (p : Tree.Control.Prog α) : "{p}に、条件で抜ける繰り返しがあるかどうか" := p.loose
reading_phrase lpRepeats {α : Type} (p : Tree.Control.Prog α) : "{p}に、繰り返しがあるかどうか" := p.repeats
reading_phrase lpSize {α : Type} (p : Tree.Control.Prog α) : "{p}の繰り返しを並べて書いたときの、文と条件の数" := p.size
reading_phrase lpGoes {α σ : Type} (W : Tree.Control.World α σ) (d : Tree.Control.Loop α) (A B : σ → Tree.Control.Out σ → Prop) (n : Nat) (s t : σ) :
    "{W}のもとで、検査{d}の繰り返しが、状態{s}から、抜けずに{n}回終えて状態{t}になりうる（検査の前の文の結果：{A}、後の文の結果：{B}）" := d.Goes W A B n s t
reading_phrase lpStops {α σ : Type} (W : Tree.Control.World α σ) (d : Tree.Control.Loop α) (A B : σ → Tree.Control.Out σ → Prop) (s : σ) (o : Tree.Control.Out σ) :
    "{W}のもとで、検査{d}の繰り返しが、状態{s}から始めた 1 回の中で、{o}で終わりうる（検査の前の文の結果：{A}、後の文の結果：{B}）" := d.Stops W A B s o

reading_names Flowtract.GoogleSql.Tree.Control.unroll_ok : "W" => "文の働き", "p" => "スクリプト", "s" => "始まりの状態"
reading_names Flowtract.GoogleSql.Tree.Control.unroll_exact : "W" => "文の働き", "p" => "スクリプト", "s" => "始まりの状態", "o" => "結果"
reading_names Flowtract.GoogleSql.Tree.Control.loops_ok : "W" => "文の働き", "p" => "スクリプト", "ops" => "文の並び", "n" => "フラグの番号", "s" => "始まりの状態", "f" => "始まりのフラグの値"

end Flowtract.Words
