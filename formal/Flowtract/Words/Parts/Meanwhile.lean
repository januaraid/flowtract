import Flowtract.Words.Parts.Incr
import Flowtract.Words.Parts.Reads
import Flowtract.Words.Parts.Meta
import Flowtract.Translate.Goes

/-!
# Words for a run of the statements as they were read (`Translate.Meanwhile`, `Tree.Script.Free`, `Tree.Stmt.Asked`)

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

/-! ## What a node does -/

reading_noun mwDoing : "ノードが、読んだとおりの文ですること" note "問い合わせの並びか、読んだとおりの文を行うスクリプト。行が期限で消えることと、ほかの者がテーブルを変えることを、実行の側で表す。" := Tree.Doing
reading_phrase mwAsRead (i : Translate.StepInput) (d : Translate.Delivered) (rep : Adapter.ReadReport) (ds : Proto.Descriptors) (cs : List Translate.ContractDecl) (p : String → Core.Branch)
    (n : Translate.CoreNode) (q : Core.RunWorld → Tree.Doing) :
    "{q}は、場合{p}に{d}の{n}が、読んだとおりの文ですることであり、{i}に含まれる解析器の答えと、成果物の読み取り{rep}にあるそのノードの SQL から来る（メッセージの型の表：{ds}、契約：{cs}）"
  note "Flowtract が書き加えた文は現れず、どこに書き加えたかも使わない。消えうる行が、走査のそれぞれで欠けていてよく、最初の文の前と文のそれぞれの後に、在るどのテーブルからも消えてよい。どのテーブルがどの期限を持つかは、宣言のとおり。ほかの者も書くテーブルを変える文は、その時点の内容を見つける。期限つきのテーブルの分割の列は、宣言のとおりの内容の入力でなければ、日付か時刻を持つことを求める。ほかの文が読むビューでは、渡された木を使う。することは、文の名前ごとの時点と、外部の処理の答えによる。"
  := Translate.AsRead i d rep ds cs p n q
reading_phrase mwLeaves (H : String → Tree.Tables) (M : String → Tree.Meaning) (ps : List Tree.Doing) (t : String) (r : Except Core.Err (List (List Value))) :
    "文ごとに見つける内容{H}のもとで、{ps}を、ノードごとの解析木の意味{M}で順に行うと、対象{t}の結果として{r}が許される"
  note "後のノードが読むのは、スクリプトが成功した後に残るテーブルの内容だけ。" := Tree.Doings.LeavesAt H M ps t r

reading_names Flowtract.Translate.step_meanwhile : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "cs" => "契約の一覧", "all" => "契約の定数",
  "U" => "対応外の列の中身の型", "H" => "文別の内容", "ps" => "ノードの動作の並び", "ds" => "型の表"

reading_phrase mwQueried (D : Tree.Decls) (w : Core.World) (ts : List Schema.Table) (moved : List String) (n : Adapter.RawNode) (s : Tree.Stmt) (T : Tree.Tables) (r : Except Err (List (List Value))) :
    "テーブルの内容{T}のもとで、{n}の読んだとおりの問い合わせ{s}が残すものとして、{r}が許される（宣言：{D}、環境：{w}、依存先のテーブル：{ts}、増分更新で内容の変わったノード：{moved}）"
  note "走査のそれぞれが、消えうる行の違う一部を欠いて読んでよく、残した行からも、ノードの期限で消えうる行が消えてよい。" := Translate.Queried D w ts moved n s T r

reading_names Flowtract.Translate.Origin.view_permitted : "desk" => "読み取りの材料", "ages" => "期限つきの宣言", "tables" => "依存先テーブル", "moved" => "内容の変わったノード", "n" => "ビュー", "source" => "渡された処理",
  "D" => "解析木の宣言", "sql" => "SQL", "stmt" => "読んだ問い合わせ", "s" => "渡された木", "w" => "環境", "T" => "テーブルの内容", "r" => "読む文の受け取るもの"

reading_phrase mwViewed (D : Tree.Decls) (w : Core.World) (ts : List Schema.Table) (moved : List String) (n : Adapter.RawNode) (s : Tree.Stmt) (T : Tree.Tables) (r : Except Err (List (List Value))) :
    "テーブルの内容{T}のもとで、操作{n}の作るビューの、読んだとおりの問い合わせ{s}の結果として、{r}が許される（宣言：{D}、環境：{w}、依存先のテーブル：{ts}、増分更新で内容の変わったノード：{moved}）"
  note "走査のそれぞれが、消えうる行の違う一部を欠いて読んでよい。" := Translate.Viewed D w ts moved n s T r
reading_phrase mwShowsQuery (desk : String → Translate.Desk) (ts : List Schema.Table) (moved : List String) (n : Adapter.RawNode) (q : Tree.Stmt) :
    "操作{n}の、送る SQL を読んだ文のうち、ビューを作るものの問い合わせは{q}である（解析の設定：{desk}、依存先のテーブル：{ts}、増分更新で内容の変わったノード：{moved}）"
  note "期限で行が消えることは、何も書き加えていない。" := Translate.ShowsQuery desk ts moved n q

reading_names Flowtract.Translate.Origin.shown_permitted : "desk" => "読み取りの材料", "tables" => "依存先テーブル", "moved" => "内容の変わったノード", "n" => "操作", "source" => "渡された処理", "declared" => "宣言されたテーブル",
  "D" => "解析木の宣言", "sql" => "SQL", "q" => "ビューの問い合わせ", "s" => "渡された木", "w" => "環境", "T" => "テーブルの内容", "r" => "読む文の受け取るもの"

reading_phrase mwConforms (t : Schema.Table) (C : Except Err (List Tree.Stored) → Prop) : "テーブルの内容{C}は、宣言{t}のとおりの行である"
  note "行は、宣言された列のとおりに並び、値の意味を持つ列の値は、その型のもの。" := Translate.Conforms t C

reading_names Flowtract.Translate.declared_conforms : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "all" => "契約の定数",
  "U" => "対応外の列の中身の型", "H" => "文別の内容", "t" => "入力テーブル", "k" => "文の名前"

/-! ## A script whose rows go anywhere -/

reading_noun mwTimed : "読んだ文と、その時点の名前" := Tree.Timed
reading_noun mwWear : "スクリプトの間に行が消えるテーブルと、ほかの者も書くテーブル" := Tree.Wear
reading_noun mwShapes : "スクリプトが書いたテーブルの列" := Tree.Shapes
reading_phrase mwGap (W : String → World) (A : Tree.Wear) (C : Tree.Shapes) (x : Tree.Timed) (st st' : Tree.State) :
    "{x}の後に、状態{st}の在るテーブルから消えうる行のいくつかが消えると、状態{st'}になりうる（文ごとの環境：{W}、行が消えるテーブル：{A}、テーブルの列：{C}）"
  note "次の文の一部である計算の後では、何も変わらない。" := Tree.Wear.Gap W A C x st st'
reading_phrase mwStepFree (D : Tree.Decls) (W : String → World) (E : String → Option Bool) (S : String → Tree.Tables) (A : Tree.Wear) (st : Tree.State) (C : Tree.Shapes) (x : Tree.Timed)
    (r : Except Err (Tree.State × Tree.Shapes)) :
    "状態{st}で、{x}を、走査のそれぞれが消えうる行のいくつかを欠いて読んでよいものとして行った結果として、{r}が許される（宣言：{D}、文ごとの環境：{W}、前からあるかの情報：{E}、文ごとに見つける内容：{S}、行が消えるテーブル：{A}、テーブルの列：{C}）"
  := Tree.Step.Free D W E S A st C x r
reading_phrase mwScriptFree (D : Tree.Decls) (W : String → World) (E : String → Option Bool) (S : String → Tree.Tables) (A : Tree.Wear) (st : Tree.State) (C : Tree.Shapes) (xs : List Tree.Timed)
    (r : Tree.State × Option Err) :
    "状態{st}から、読んだ文{xs}を、消えうる行がどこで消えてもよいものとして順に行った結果として、{r}が許される（宣言：{D}、文ごとの環境：{W}、前からあるかの情報：{E}、文ごとに見つける内容：{S}、行が消えるテーブル：{A}、テーブルの列：{C}）"
  note "走査のそれぞれが、消えうる行の違う一部を欠いて読んでよく、文のそれぞれの後に、在るどのテーブルからも、消えうる行が消えてよい。ほかの者も書くテーブルは、文ごとに、そのときに外に在る内容を持つ。" := Tree.Script.Free D W E S A st C xs r

reading_names Flowtract.GoogleSql.Tree.Script.Free.carry : "D" => "解析木の宣言", "W" => "文別の環境", "E" => "前からあるかの情報", "S" => "文別の内容", "A" => "期限つきテーブル", "I" => "状態の性質", "xs" => "文の並び",
  "st" => "最初の状態", "C" => "テーブルの列", "x" => "文", "st'" => "後の状態", "C'" => "後のテーブルの列", "res" => "実行の結果"
reading_names Flowtract.GoogleSql.Tree.Script.Free.keeps : "D" => "解析木の宣言", "W" => "文別の環境", "E" => "前からあるかの情報", "S" => "文別の内容", "A" => "期限つきテーブル", "Q" => "行の性質", "xs" => "文の並び",
  "n" => "テーブル名", "rows" => "テーブルの行", "kept" => "残る行", "gone" => "消える行", "st" => "最初の状態", "C" => "テーブルの列", "x" => "文", "st'" => "後の状態", "C'" => "後のテーブルの列", "res" => "実行の結果"

/-! ## Which rows can go -/

reading_phrase mwSafe (u : Schema.PartitionUnit) (ms : Nat) (now : Int) (v : Value) : "分割の列の値{v}の行が、時点{now}に始まった文の間は、期限（{u}の分割、{ms}ミリ秒）に達しない" := Translate.Safe u ms now v
reading_phrase mwGoes (ns : List String) (now : Int) (r : Nat → Option Value) (e : Schema.Expiry) : "列{ns}のテーブルの行{r}が、時点{now}に始まった文の間に、宣言された期限{e}で消えうる"
  note "分割の列に、期限に達しない値を持つ行だけは、消えない。分割が分からなければ、どの行も消えうる。" := Translate.Goes ns now r e
reading_phrase mwWithin (e e' : Schema.Expiry) : "期限{e'}が、期限{e}と同じか、どの行も消えうるというものである" := Translate.Within e e'
reading_phrase mwSole (ts : List Schema.Table) : "{ts}に、同じテーブルについての違う宣言が無い" := Translate.Sole ts
reading_phrase mwScriptAge (w : Translate.Script) (t : Translate.Desk) (n : String) : "{w}のテーブル{n}の期限（依存先：{t}）" := w.age t n
reading_phrase mwOperationAge (ages : List Schema.Table) (n : Adapter.RawNode) (fs : List String) (x : String) : "操作{n}のテーブル{x}の期限（期限つきの宣言：{ages}、文が期限を設定するテーブル：{fs}）" := Translate.operationAge ages n fs x

reading_names Flowtract.Translate.Given.goes : "i" => "変換の入力", "d" => "渡された変換", "raw" => "成果物のノード", "n" => "変換したノード", "tables" => "依存先テーブル", "t" => "期限付きテーブル", "e" => "宣言された期限", "now" => "文の始まり", "r" => "テーブルの行", "f" => "消えうる行の規則", "a" => "期限付きの宣言"
reading_names Flowtract.GoogleSql.Tree.Target.loseRows_isLoss : "t" => "テーブル", "f" => "消えうる行の規則", "next" => "文の後の名前", "x" => "翻訳したノード"
reading_names Flowtract.Translate.goes_target : "t" => "期限付きテーブル", "e" => "期限", "now" => "文の始まり", "r" => "テーブルの行", "f" => "消えうる行の規則"
reading_names Flowtract.Translate.Script.age_found : "desk" => "読み取りの材料", "tables" => "渡した依存先", "moved" => "内容の変わったノード", "n" => "ノード", "b" => "場合", "w" => "スクリプト", "t" => "依存先", "u" => "宣言されたテーブル"
reading_names Flowtract.Translate.operationAge_found : "i" => "変換の入力", "n" => "操作", "fading" => "期限の設定先", "x" => "テーブル名", "a" => "期限付きの宣言"
reading_names Flowtract.Translate.goes_only : "n" => "テーブル名", "cols" => "テーブルの列", "c" => "分割の列名", "unit" => "分割の単位", "ms" => "期限の長さ", "now" => "文の始まり", "r" => "テーブルの行", "f" => "消えうる行の規則", "i" => "分割の列の位置", "x" => "分割の列", "v" => "分割の列の値", "j" => "列の位置", "y" => "列"

end Flowtract.Words
