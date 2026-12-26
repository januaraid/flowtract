import Flowtract.Words.Conversion
import Flowtract.Translate.Losses

/-!
# Flowtract.Words.Parts.Answered — words for the values a materialized view gives: as stored, or as computed again
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

reading_phrase anKeptAs (t : SqlType) (v : Value) : "型{t}の値{v}を、保存した後に読んだ値"
  note "NULL の配列は空の配列に、FLOAT64 の -0.0 は 0.0 になる。ほかの値は変わらない。" := Tree.keptAs t v
reading_phrase anAnswerable (t : SqlType) : "{t}が、保存した値と計算した値の違いを列の式に書ける型かどうか"
  note "保存しても値の変わらない型、FLOAT64、保存しても値の変わらない型の配列。" := Tree.answerable t
reading_phrase anAnswerableFn : "保存した値と計算した値の違いを列の式に書ける型かどうかの判定" := Tree.answerable
reading_phrase anEitherCol (c : Tree.Col) : "列{c}の、計算した値か保存した後の値の、どちらかになる式（保存しても変わらない型なら値なし）" := Tree.eitherCol c
reading_phrase anEitherRow (cs : List (String × Tree.Col)) (vs us : List Value) : "行{us}が、行{vs}の出力の列{cs}のそれぞれを、そのままか、保存した後の値にしたものである" := Tree.EitherRow cs vs us
reading_phrase anEitherRowFn (cs : List (String × Tree.Col)) : "出力の列{cs}のそれぞれが、そのままか、保存した後の値であるという、2 つの行の関係" := Tree.EitherRow cs
reading_phrase anAnswers (cs : List (String × Tree.Col)) (r : Tree.Asn) : "行{r}の出力の列{cs}に、保存した値と計算した値の違いを書ける型の値がある" := Tree.Answers cs r
reading_phrase anSteady (s : Tree.Stmt) : "{s}の出力の列に、保存した値と計算した値の違いを書き加えるものが無いかどうか" := s.steady
reading_phrase anAnswered (s : Tree.Stmt) : "マテリアライズドビューの問い合わせ{s}を、保存した値でも計算した値でも読まれうるものにした問い合わせ"
  note "NULL の配列と空の配列、FLOAT64 の -0.0 と 0.0 の違いが、列の式として加わる。" := s.answered
reading_phrase anNames : "保存した値と計算した値の違いを書く式に使う関数の名前の一覧" := Tree.answerNames
reading_phrase anRewrites (n : Adapter.RawNode) (ts : List Schema.Table) (s : Tree.Stmt) :
    "{n}の問い合わせ{s}に、SQL に無いもの（依存先{ts}の期限で行が消えること、保存した値と計算した値の違い）を書き加えるかどうか" := Translate.rewrites n ts s

reading_names Flowtract.GoogleSql.Tree.Stmt.answered_ev : "D" => "宣言", "w" => "世界", "node" => "ノード", "T" => "読むテーブル", "s" => "マテリアライズドビューの問い合わせ", "res" => "結果", "c" => "出力の列",
  "l" => "走査の行", "r" => "読む行", "t" => "読んだ行の集まり", "t₀" => "計算した行の集まり", "e" => "エラー", "n" => "関数名"
reading_names Flowtract.Translate.answers_free : "D" => "宣言", "cs" => "契約の一覧", "n" => "関数名"
reading_names Flowtract.GoogleSql.Tree.Stmt.answered_same : "s" => "マテリアライズドビューの問い合わせ"

end Flowtract.Words
