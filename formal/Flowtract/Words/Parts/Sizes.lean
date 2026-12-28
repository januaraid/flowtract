import Flowtract.Words.Parts.Sound
import Flowtract.Verify.Lifted
import Flowtract.Verify.SizePremises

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
reading_names Flowtract.Verify.sqlRun_at : "sha" => "ハッシュ関数", "format" => "出力の形式", "toFile" => "ファイル出力の指定", "ts" => "要件専用のテーブル", "res" => "実行の結果"

/-! ## The names in the sentences -/

reading_phrase szFnText (f : Fn) : "{f}の SQL での名前" := Tree.fnText f
reading_phrase szAggText (a : AggFn) : "{a}の SQL での名前" note "DISTINCT などの修飾も付ける。" := Tree.aggText a
reading_phrase szAggName (a : AggFn) : "{a}の SQL での名前" note "DISTINCT などの修飾は付けない。" := Translate.aggName a
reading_phrase szPosText (f : PosFn) : "{f}の SQL での名前" := Tree.posText f
reading_phrase szWinText (f : WinFn) : "{f}の SQL での名前" := Tree.winText f
reading_phrase szFnMeasures (f : Fn) : "{f}が求める大きさの種類（無ければ値なし）" := f.measures
reading_phrase szAggSizes (a : AggFn) : "{a}が測る大きさの種類の一覧" := a.sizes
reading_phrase szPosSizes (f : PosFn) : "{f}が測る大きさの種類の一覧" := f.sizes
reading_phrase szWinSizes (f : WinFn) : "{f}が測る大きさの種類の一覧" := f.sizes
reading_phrase szNamedIn (k : SizeKind) (n : String) : "{k}についての前提の文が、英語でも日本語でも、名前{n}を含むこと" := Verify.NamedIn k n

/-! ## The row of a grand total -/

reading_phrase szTotalMark : "MIN(1)" note "行の無いグループでは NULL、行のあるグループでは 1。" := Tree.totalMark
reading_phrase szOpenKeep (c : Tree.Col) : "{c} > 0 OR RAND() < 0.5" := Tree.openKeep c
reading_phrase szTotalsOwn (D : Tree.Decls) : "{D}で、総計の行があるかどうかの判定に使う関数が、外部の処理として宣言されていないこと" := D.TotalsOwn
reading_phrase szAggEv (M : Tree.Meaning) (x : Tree.Ctx) (o : Tree.Asn) (a : Tree.Agg) (rows : List Tree.Asn) (r : Except Err Value) :
    "{M}と{x}のもとで、外側の行が{o}のとき、グループの行{rows}に対する{a}の結果として{r}が許される" := Tree.Agg.Ev M x o a rows r
reading_phrase szAggsEv (M : Tree.Meaning) (x : Tree.Ctx) (o : Tree.Asn) (as : List (Tree.Col × Tree.Agg)) (rows : List Tree.Asn) (r : Except Err (List Value)) :
    "{M}と{x}のもとで、外側の行が{o}のとき、グループの行{rows}に対する集約{as}の値の並びとして{r}が許される" := Tree.Aggs.Ev M x o as rows r
reading_phrase szAsnOf (cs : List Tree.ColId) (vs : List Value) : "列{cs}に値{vs}を順に割り当てた行" := Tree.Asn.of cs vs
reading_phrase szAsnOnly (cs : List Tree.ColId) (r : Tree.Asn) : "行{r}の、列{cs}だけを残した行" := Tree.Asn.only cs r
reading_phrase szHeadIds (h : Tree.Head) : "{h}の、値に意味のある列の識別番号の並び" := h.ids

end Flowtract.Words
