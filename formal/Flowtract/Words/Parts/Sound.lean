import Flowtract.Words.Parts.Followed
import Flowtract.GoogleSql.Tree.Placed

/-!
# Flowtract.Words.Parts.Sound — words for what a node uses and who makes it, and for the order of the columns of a call

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

/-! ## Who makes what a node uses (`Adapter.Makers`) -/

reading_noun soMade : "使うもの"
  note "ノードの使う関数、手続き、モデル、ビュー。使った時に評価されるもの。" := Adapter.Made
reading_noun soMaker : "作り手"
  note "成果物の要素か、ノード。送る SQL と、作るものを使うと使うことになるものを持つ。" := Adapter.Maker
reading_phrase soMadeName (o : Adapter.Made) : "{o}の名前" := o.name
reading_phrase soModel (n : String) : "モデル{n}" := Adapter.Made.model n
reading_phrase soRoutine (n : String) : "関数か手続き{n}" := Adapter.Made.routine n
reading_phrase soView (n : String) : "ビュー{n}" := Adapter.Made.view n
reading_phrase soMadeWord (o : Adapter.Made) (w : Adapter.Word) : "{w}が、{o}の種類のものの名前の前に書く語かどうか" note "モデルなら MODEL、関数と手続きなら FUNCTION か PROCEDURE。" := o.word w
reading_phrase soMadeNamed (o : Adapter.Made) (n : String) : "書かれた名前{n}が、{o}を指しうるかどうか"
  note "プロジェクトか、データセットまでを省いた名前も、指しうるとする。大文字と小文字は区別しない。" := o.named n
reading_phrase soEntry (x : Adapter.Maker) : "{x}の要素" := x.entry
reading_phrase soLists (x : Adapter.Maker) : "{x}の SQL の語の並び" := x.lists
reading_phrase soMakerUses (x : Adapter.Maker) : "{x}の作るものを使うと、使うことになるもの" := x.uses
reading_phrase soWordLists (x : Adapter.Writer) : "{x}の SQL の語の並びの一覧" note "モデル、関数、手続き、データセットに関わる語を含むもの。" := x.wordLists
reading_phrase soMakes (x : Adapter.Maker) (o : Adapter.Made) : "{x}が、{o}を作るか、変えるか、消しうること"
  note "使われるだけだと分からない所に書かれた名前を、どれも数える。ツールの作る文が定義するもの、データセットを中のものごと変える文、ビューのノード自身も数える。" := x.Makes o
reading_phrase soUses (ms : List Adapter.Maker) (own : List Adapter.Made) (o : Adapter.Made) : "{own}を直接に使うものが、{ms}の作るものを通して、{o}を使うことになりうること"
  note "使う関数の本体や、読むビューが、また使うものを、深さを問わずに数える。" := Adapter.Uses ms own o
reading_phrase soBefore (ns : List Adapter.RawNode) (n : Adapter.RawNode) (x : Adapter.Maker) : "プロジェクトのノード{ns}の宣言された依存から、{x}の処理が、{n}より先に終わるか、そのノード自身のものだと分かること"
  note "どのモデルよりも先に動く要素（dbt の on-run-start）は、先に終わるとする。" := Adapter.Before ns n x
reading_phrase soMakers (ws : List Adapter.Writer) (ns : List Adapter.RawNode) (k : String → List Adapter.Made) : "成果物の要素{ws}と、ノード{ns}（使うものとして{k}を加える）を合わせた、作り手の一覧"
  note "加えるものは、変換が知った、契約の答えたものである。" := Adapter.makers ws ns k
reading_phrase soViewNames (ns : List Adapter.RawNode) : "{ns}のうちビューのものの名前" := Adapter.viewNames ns
reading_phrase soUsesOf (n : Adapter.RawNode) (v : Std.HashSet String) (k : String → List Adapter.Made) : "{n}が直接に使うもの（{k}と、{v}にあるビューを含む）"
  note "SQL の字面が挙げるものと、変換が知ったものと、読むビュー。" := n.usesOf v k
reading_phrase soUnclear (x : Adapter.Writer) : "{x}のすることの中に、文字列からは分からないものがありうるかどうか" note "実行時に作る文、手続きの呼び出し、成果物に無い文など。" := x.unclear
reading_phrase soAllBefore (ns : List Adapter.RawNode) (k : Nat) (s : List String) : "{s}と、それらがノード{ns}の依存を{k}段までたどって待つものの名前" := Adapter.allBefore ns k s
reading_phrase soHidden (n : Adapter.RawNode) (ts : List String) (os : List Adapter.Made) (es : List String) : "要素{es}が、{n}の使う{os}かテーブル{ts}を変えうるという警告" := Adapter.hiddenWarning n ts os es
reading_phrase soMakerWarnings (ws : List Adapter.Writer) (ss : List String) (ns : List Adapter.RawNode) : "ノード{ns}の使うものとテーブルを、待たない要素{ws}が作るか書くことについての警告の一覧（外部の入力テーブルは{ss}）" := Adapter.makerWarnings ws ss ns
reading_phrase soLate {ms : List Adapter.Maker} (m : Adapter.Index ms) (ns : List Adapter.RawNode) (n : Adapter.RawNode) (os : List Adapter.Made) :
    "{os}を使う{n}が使うことになりうるもののうち、作り手のどれかが先に終わると、{ns}の依存から決まらないものと、その作り手（表{m}で探す）" note "無ければ値なし。" := Adapter.lateMaker? m ns n os
reading_phrase soDoneUses (ns : List Adapter.RawNode) (ds : List Translate.Done) (d : Translate.Done) : "プロジェクトのノード{ns}と、読み終えたノード{ds}のもとで、{d}が直接に使うもの"
  note "契約が答えたもの、SQL の字面が挙げるもの、読むビュー。" := d.usesNow ns ds
reading_phrase soMakersOf (ws : List Adapter.Writer) (ns : List Adapter.RawNode) (ds : List Translate.Done) : "成果物の要素{ws}と、ノード{ns}を合わせた、作り手の一覧（読み終えたノード{ds}について契約が答えたものを含む）" := Translate.makersOf ws ns ds
reading_phrase soMakerFault (xs : List Adapter.Writer) (ns : List Adapter.RawNode) (ds : List Translate.Done) :
    "ノード{ds}の使うことになりうるものを、成果物の要素{xs}のどれかが作りえて、先に終わると{ns}の依存から決まらないための、断る理由" note "無ければ値なし。" := Translate.makerFault? xs ns ds

reading_names Flowtract.Adapter.makers_before : "ms" => "作り手", "m" => "作り手の表", "nodes" => "プロジェクトのノード", "n" => "使うノード", "own" => "直接使うもの", "o" => "使うもの", "x" => "作り手の一つ"
reading_names Flowtract.Adapter.makers_cover : "writers" => "成果物の要素", "nodes" => "プロジェクトのノード", "known" => "契約の答えたもの", "w" => "要素", "x" => "作り手の一つ", "n" => "ノード", "f" => "関数の名前"
reading_names Flowtract.Adapter.hidden_named : "writers" => "成果物の要素", "sources" => "外部の入力テーブル", "nodes" => "プロジェクトのノード", "n" => "使うノード", "x" => "要素", "os" => "使うもの", "es" => "挙げる要素の名前"
reading_names Flowtract.Translate.makers_ordered : "writers" => "成果物の要素", "nodes" => "プロジェクトのノード", "done" => "読み終えたノード", "d" => "使うノード", "o" => "使うもの", "x" => "作り手の一つ"
reading_names Flowtract.Translate.step_makers : "sha" => "ハッシュ関数", "i" => "渡したもの", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "d" => "変換", "f" => "固定の内容", "ds" => "記述子", "done" => "読み終えたノード",
  "e" => "使うノード", "o" => "使うもの", "x" => "作り手の一つ"

/-! ## The order of the columns of a call (`Tree.Placed`) -/

reading_phrase soMoved (M : Tree.Meaning) (mv : Tree.Moves) : "{M}で、{mv}が並べ替えるどのテーブル関数も、もとの関数と同じ引数に、同じ行を、列だけを並べ替えて返し、同じ失敗をするという条件" := M.Moved mv
reading_phrase soPlaced (mv : Tree.Moves) (s : Tree.Stmt) : "{s}の、どの深さにあるテーブル関数の呼び出しも、{mv}で列を並べ替えた関数の呼び出しに書き直した文"
  note "呼び出しは、同じ列を、新しい位置で取り出す。ほかは変わらない。" := s.placed mv
reading_names Flowtract.GoogleSql.Tree.Stmt.placed_ev : "M" => "関数の意味", "mv" => "列の並べ替え", "tables" => "テーブル", "s" => "文", "res" => "結果"

end Flowtract.Words
