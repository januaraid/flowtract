import Flowtract.Words.Parts.Incr
import Flowtract.Words.Parts.Reads
import Flowtract.Words.Parts.Meta
import Flowtract.Translate.Meanwhile

/-!
# Words for a run of the statements as they were read (`Translate.Meanwhile`, `Tree.Script.Placed`)

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

/-! ## What a node does -/

reading_noun mwDoing : "ノードが、読んだとおりの文ですること" note "問い合わせの並びか、読んだとおりの文を行うスクリプト。行が期限で消えることと、ほかの者がテーブルを変えることを、実行の側で表す。" := Tree.Doing
reading_phrase mwAsRead (i : Translate.StepInput) (d : Translate.Delivered) (rep : Adapter.ReadReport) (ds : Proto.Descriptors) (cs : List Translate.ContractDecl) (p : String → Core.Branch)
    (E : Core.RunWorld) (n : Translate.CoreNode) (q : Tree.Doing) :
    "{q}は、場合{p}に{d}の{n}が、読んだとおりの文ですることであり、{i}に含まれる解析器の答えと、成果物の読み取り{rep}にあるそのノードの SQL から来る（メッセージの型の表：{ds}、契約：{cs}、文ごとの時点と外部の処理の答え：{E}）"
  note "スクリプトと操作では、変換が書き加えた文は現れない。代わりに、消えうる行が、文の中の走査のそれぞれで欠けていてよく、最初の文の前と文のそれぞれの後に消えてよい。ほかの者も書くテーブルを変える文は、その時点の内容を見つける。問い合わせ 1 つのノードでは、消えうる行のことを書き加えた木のとおり。"
  := Translate.AsRead i d rep ds cs p E n q
reading_phrase mwLeaves (H : String → Tree.Tables) (M : String → Tree.Meaning) (ps : List Tree.Doing) (t : String) (r : Except Core.Err (List (List Value))) :
    "文ごとに見つける内容{H}のもとで、{ps}を、ノードごとの解析木の意味{M}で順に行うと、対象{t}の結果として{r}が許される"
  note "後のノードが読むのは、スクリプトが成功した後に残るテーブルの内容だけ。" := Tree.Doings.LeavesAt H M ps t r

reading_names Flowtract.Translate.step_meanwhile : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "cs" => "契約の一覧", "all" => "契約の定数",
  "U" => "対応外の列の中身の型", "H" => "文別の内容", "ps" => "ノードの動作の並び", "ds" => "型の表"

/-! ## What is written for the rows that go -/

reading_noun mwFrame : "読んだ文と、書き加えたもの" := Tree.Frame
reading_phrase mwFrameWithin (f : Tree.Frame) : "{f}の、走査で行が欠けていてもよいとするテーブルの、書き加えた順の並び" := f.within
reading_noun mwBlock : "読んだ文と、書き加えたものと、その時点" := Tree.Block
reading_phrase mwBlockRead (b : Tree.Block) : "{b}の、読んだ文" := b.read
reading_phrase mwBlockWithin (b : Tree.Block) : "{b}の、走査で行が欠けていてもよいとするテーブルの、書き加えた順の並び" := b.within
reading_phrase mwBlockAfter (b : Tree.Block) : "{b}の文の後、次の文までに、行が消えることの並び" := b.after
reading_phrase mwBlockFrame (b : Tree.Block) : "{b}から時点を除いたもの" := b.frame
reading_phrase mwBlockFrameFn : "書き加えたものから時点を除く関数" := Tree.Block.frame
reading_noun mwLoss : "テーブルの行のいくつかが消えること" := Tree.Loss
reading_phrase mwLossTable (x : Tree.Loss) : "{x}が起きるテーブル" := x.table
reading_phrase mwLossFading (x : Tree.Loss) : "{x}で消えうる行" := x.fading
reading_phrase mwTrails (e : Schema.Expiry) (n : String) (t : Option Tree.Target) (fs : List Tree.Frame) :
    "{fs}のどの文にも、テーブル{n}の、期限{e}で消えうる行のことが、書き加えてある（最初の文の前のテーブル：{t}）"
  note "文の前にテーブルが在るなら、その文の走査で行が欠けていてもよいとし、文の後に在るなら、文の後に行が消えることを加える。次の文の一部である計算の後には加えない。" := Tree.Trails e n t fs
reading_phrase mwCalls (n : String) (t : Option Tree.Target) : "{t}が在れば、その名前は{n}である" := Tree.Calls n t
reading_phrase mwTracks (E : String → Option Bool) (n : String) (t : Option Tree.Target) (st : Tree.State) :
    "{t}は、状態{st}でのテーブル{n}を、正しく表す（前からあるかの情報：{E}）"
  note "スクリプトが行を残したなら、その列の型を知っている。消したなら、値なし。知っているテーブルは、確かに在る。" := Tree.Tracks E n t st
reading_phrase mwWorn (D : Tree.Decls) (E : String → Option Bool) (S : String → Tree.Tables) (st : Tree.State) (bs : List Tree.Block) (r : Tree.State × Option Err) :
    "状態{st}から、{bs}の読んだ文を、消えうる行が消えるなかで順に行った結果として、{r}が許される（宣言：{D}、前からあるかの情報：{E}、文ごとに見つける内容：{S}）"
  note "走査のそれぞれが、消えうる行の違う一部を欠いて読んでよく、文と文の間と最後の文の後に、消えうる行が消えてよい。" := Tree.Script.Worn D E S st bs r
reading_phrase mwStepWorn (D : Tree.Decls) (E : String → Option Bool) (S : String → Tree.Tables) (st : Tree.State) (b : Tree.Block) (r : Except Err Tree.State) :
    "状態{st}で、{b}の読んだ文を、走査のそれぞれが消えうる行のいくつかを欠いて読んでよいものとして行った結果として、{r}が許される（宣言：{D}、前からあるかの情報：{E}、文ごとに見つける内容：{S}）"
  := Tree.Step.Worn D E S st b r
reading_phrase mwLossyAll (es : List (List Tree.Fading)) (c : Tree.Command) : "{c}の、{es}のテーブルを読む走査で、消えうる行が欠けていてもよいことにした文" := c.lossyAll es
reading_phrase mwAssigns (n : String) (c : Tree.Command) : "{c}が、変数{n}に値を入れるかどうか" := c.assigns n
reading_phrase mwFading (e : Schema.Expiry) (t : Tree.Target) : "期限{e}で、{t}から消えうる行" := t.fading e
reading_phrase mwOperationFrames (ages : List Schema.Table) (n : Adapter.RawNode) (ts : List Schema.Table) (fs : List String) (cs : List Tree.Command) :
    "操作{n}の文{cs}のそれぞれに、変換が書き加えるもの（期限つきの宣言：{ages}、依存先のテーブル：{ts}、文が分割の期限を設定したテーブル：{fs}）" := Translate.operationFrames ages n ts fs cs

reading_names Flowtract.GoogleSql.Tree.placed_complete : "D" => "解析木の宣言", "E" => "前からあるかの情報", "S" => "文別の内容", "n" => "テーブル名", "e" => "期限", "now" => "最初の文の前のテーブル",
  "bs" => "前の文の並び", "b" => "調べる文", "rest" => "残りの文", "st" => "最初の状態", "st1" => "文の前の状態", "st2" => "文の直後の状態", "rows" => "テーブルの行", "t" => "テーブルの形", "g" => "消えうる行の規則"
reading_names Flowtract.Translate.operationFrames_complete : "ages" => "期限つきの宣言", "n" => "操作", "tables" => "依存先テーブル", "fading" => "期限つきテーブル", "cs" => "文の並び", "t" => "テーブル名",
  "g" => "消えうる行の規則", "f" => "書き加えつきの文"

end Flowtract.Words
