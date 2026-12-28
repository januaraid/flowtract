import Flowtract.Words.Parts.Added

/-!
# Flowtract.Words.Parts.Ops — words for operations that make something else than a table
-/

namespace Flowtract.Words

open Flowtract

reading_phrase opMakesTable (n : Adapter.RawNode) : "{n}が、テーブルかビューを作ると宣言されたノードであるかどうか"
  note "Dataform の操作では、出力の宣言（hasOutput）で決まる。" := Assess.makesTable n
reading_noun opApart : "テーブル以外に作るものの種類"
  note "外部テーブル、モデル、索引のどれか。" := Assess.Apart
reading_phrase opReportApart (r : Assess.NodeReport) : "{r}で、テーブルもビューも残さないと分かった操作の、作るものの種類（ほかのノードでは値なし）"
  note "操作の送る文のすべての種類を構文から読んで決める。1 つでも、テーブルを残しうる文か、種類の分からない文があれば、値なし。" := r.apart
reading_phrase opCollecting (p : Assess.Project) : "{p}について、対象を診断せず、解析器の答えを集めるだけかどうか" := p.collecting

reading_phrase opApartOf (ks : List String) : "文の種類が{ks}のすべてである操作が、テーブルもビューも残さないと分かるなら、作るものの種類（分からなければ値なし）"
  note "いくつもの種類を作るなら、外部テーブル、モデル、索引の順で、最初のもの。" := Assess.apartOf ks
reading_phrase opTableless : "テーブルもビューも作らず行も変えないと分かっている文の種類の一覧" := Assess.tableless
reading_phrase opMakers (a : Assess.Apart) : "{a}を作る文の種類の一覧" := a.makers

reading_names Flowtract.Assess.apartOf_tableless : "kinds" => "操作の文の種類", "a" => "作るもの", "k" => "文の種類", "b" => "別の種類"
reading_names Flowtract.Assess.left_out_apart : "b" => "始まり", "asked" => "要求の識別値", "pool" => "答え", "s" => "状態", "n" => "ノード", "t" => "対象", "r" => "診断", "a" => "種類"

end Flowtract.Words
