import Flowtract.Words.Conversion
import Flowtract.Translate.KeptViews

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

reading_phrase anKeptQuery (i : Translate.StepInput) (d : Translate.Delivered) (ds : Proto.Descriptors) (cs : List Translate.ContractDecl) (n : Adapter.RawNode) (s : Tree.Stmt) :
    "{s}が、{i}で渡された変換{d}の、ノード{n}の SQL への答えを、記述子{ds}と契約{cs}で読んだ、マテリアライズドビューのもとの問い合わせである"
  note "保存した値と計算した値の違いは、まだ書き加えていない。期限で行が消えることは、書き加えてある。" := Translate.KeptQuery i d ds cs n s
reading_phrase anKeeping (m : String → Tree.Meaning) (k : String → Option Tree.Stmt) : "元の問い合わせの表{k}の挙げるマテリアライズドビューが、意味{m}で与えてよい行の決まり"
  note "もとの問い合わせの結果の値のそれぞれが、計算したままか、保存した後の値である。" := Tree.keeping m k
reading_phrase anKeptEv (k : Tree.Giving) (t : Tree.Tables) (m : String → Tree.Meaning) (its : List (String × Tree.Item)) (ns : List Tree.Node) (r : Except Err (List (String × Tree.Item))) :
    "入力{t}と意味{m}で、{its}の後に{ns}を順に実行した結果として、ビューが決まり{k}の許す行を与えるとき、{r}が許される"
  note "決まりの無いビューは、変換の渡した木の結果を与える。" := Tree.Nodes.KeptEv k t m its ns r

reading_names Flowtract.Translate.step_kept_run : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "cs" => "契約の一覧", "k" => "元の問い合わせの表", "raw" => "成果物のノード", "s" => "問い合わせ",
  "p" => "場合", "all" => "契約の定数", "U" => "対応外の列の中身の型", "F" => "全列の入力テーブル", "post" => "要件の条件", "E'" => "もう一つの実行の世界", "res" => "実行の結果", "its" => "ノードの名前の内容", "t" => "結果のテーブル"
reading_names Flowtract.GoogleSql.Tree.Stmt.answered_ev : "D" => "宣言", "w" => "世界", "node" => "ノード", "T" => "読むテーブル", "s" => "マテリアライズドビューの問い合わせ", "res" => "結果", "c" => "出力の列",
  "l" => "走査の行", "r" => "読む行", "t" => "読んだ行の集まり", "t₀" => "計算した行の集まり", "e" => "エラー", "n" => "関数名"
reading_names Flowtract.Translate.answers_free : "D" => "宣言", "cs" => "契約の一覧", "n" => "関数名"
reading_names Flowtract.GoogleSql.Tree.Stmt.answered_same : "s" => "マテリアライズドビューの問い合わせ"

end Flowtract.Words
