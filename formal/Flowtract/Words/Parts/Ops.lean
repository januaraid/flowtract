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

reading_noun opCol : "解析木の列" := GoogleSql.Tree.Col
reading_phrase opFilesOf (n : String) (s : GoogleSql.Tree.Stage) : "名前{n}の外部テーブルを作る処理{s}が持つ、ファイルの列（ほかの処理では値なし）" := Translate.filesOf? n s
reading_phrase opFilesTable (n : String) (cs : List GoogleSql.Tree.Col) : "外部テーブル{n}のファイルの行を表す、列が{cs}の入力テーブル"
  note "名前は、外部テーブルの名前に @@files を付けたもの。" := Translate.filesTable n cs
reading_phrase opFilesQuery (n : String) (cs : List GoogleSql.Tree.Col) : "外部テーブル{n}のファイルの行から、列{cs}をそのまま取り出す問い合わせ" := Translate.filesQuery n cs
reading_phrase opFilesColumns (ds : List Schema.Table) (n : String) (w : List GoogleSql.Tree.Col) (p : Nat) :
  "外部テーブル{n}の列を、宣言{ds}と、文が書いた列{w}（終わりの{p}個は WITH PARTITION COLUMNS の列）から決めた結果" note "両方が在って違えば、入力の誤りとして止まる。どちらも無いか、分割の列が在って宣言が無ければ、対応範囲外として止まる。" := Translate.filesColumns ds n w p
reading_phrase opWithFileName (n : String) (b : Bool) (cs : List GoogleSql.Tree.Col) : "外部テーブル{n}の列{cs}に、{b}なら疑似列 _FILE_NAME を加えた列の一覧" := Translate.withFileName n b cs
reading_phrase opDeclared (i : Translate.StepInput) : "{i}が運ぶ、プロジェクトのスキーマの宣言" := i.declared
reading_phrase opModels (n : Translate.CoreNode) : "{n}の文が作るモデルの名前の一覧" := n.models
reading_phrase opMayShow (n : Adapter.RawNode) : "{n}がビューでありうるかどうか"
  note "ビュー、マテリアライズドビューか、VIEW という語を含む文を送る操作。" := n.mayShow
reading_phrase opWaiters (n : String) (l : List (String × List String)) : "依存{l}をたどって{n}に着くノードの名前の一覧（そのノード自身を含む）" := Translate.waiters n l

reading_names Flowtract.Translate.step_files : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "n" => "操作のノード", "cols" => "外部テーブルの列", "written" => "書かれた列", "named" => "ファイル名の列の有無", "given" => "決まった列"
reading_names Flowtract.Translate.step_models : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "a" => "作る操作", "b" => "ノード", "m" => "モデル", "c" => "呼び出し", "k" => "使うモデル", "x" => "閉包のノード"

reading_phrase opOneQuery (n : String) (s : GoogleSql.Tree.Stage) : "名前{n}のノードの処理{s}が、問い合わせ 1 つで、外部テーブルのファイルの行を渡すものでないかどうか"
  note "操作のノードでは、ビューを作る操作であるかどうかになる。" := Translate.oneQuery n s
reading_phrase opShown (n : Translate.CoreNode) : "{n}が、論理ビューかマテリアライズドビューであるかどうか"
  note "ビューを作る操作も入る。" := n.shown
reading_phrase opDoneShown (d : Translate.Done) : "{d}が、論理ビューかマテリアライズドビューであるかどうか"
  note "ビューを作る操作も入る。" := d.shown

reading_names Flowtract.Translate.step_shown : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "成果物の読み取りの報告", "n" => "ノード", "raw" => "成果物のノード", "s" => "ビューの問い合わせ"

end Flowtract.Words
