import Flowtract.Words.Parts.Added
import Flowtract.GoogleSql.Tree.Script.Objects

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
reading_phrase opGoneOf (n : Translate.CoreNode) : "{n}の文が作るモデルのうち、文の後に無いものの名前の一覧" := n.gone
reading_phrase opAlteredOf (n : Translate.CoreNode) : "{n}の文が変えるか書き出すモデルの名前の一覧" := n.altered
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

/-! ## What is there after a statement that makes something without rows (`GoogleSql.Tree.Script.Objects`) -/

reading_noun opObjectKind : "行を保存しないものの種類" note "外部テーブル、ビュー、モデル、データセットのどれか。" := GoogleSql.Tree.ObjectKind
reading_phrase opKindFiles (cs : List GoogleSql.Tree.Col) (p : Nat) (b : Bool) : "外部テーブル（列：{cs}、終わりの分割の列の数：{p}、ファイル名の疑似列の有無：{b}）" := GoogleSql.Tree.ObjectKind.files cs p b
reading_noun opKindView : "ビュー" := GoogleSql.Tree.ObjectKind.view
reading_noun opKindModel : "モデル" := GoogleSql.Tree.ObjectKind.model
reading_noun opKindSchema : "データセット" := GoogleSql.Tree.ObjectKind.schema
reading_phrase opKindSaid (k : GoogleSql.Tree.ObjectKind) : "{k}の種類を表す SQL の語" := k.said
reading_phrase opKindApart (k : GoogleSql.Tree.ObjectKind) : "{k}がデータセットであるかどうか" := k.apart
reading_noun opScopeObject : "行を保存しないものについての記録" note "名前と、種類と、文の後に在るかどうか。" := GoogleSql.Tree.ScopeObject
reading_phrase opObjectName (o : GoogleSql.Tree.ScopeObject) : "{o}の名前" := o.name
reading_phrase opObjectKindOf (o : GoogleSql.Tree.ScopeObject) : "{o}の種類" := o.kind
reading_phrase opObjectThere (o : GoogleSql.Tree.ScopeObject) : "{o}が、文の後に在るとするかどうか" := o.there
reading_phrase opScopeObjects (s : GoogleSql.Tree.Scope) : "{s}に残る、行を保存しないものについての記録（新しい順）" := s.objects
reading_phrase opObjectOf (s : GoogleSql.Tree.Scope) (n : String) (d : Bool) : "{s}で、名前{n}について、いちばん後の文が残した記録（データセットの名前であること：{d}）"
  note "前のどの文も、その名前について何も言っていなければ、値なし。" := s.object? n d
reading_phrase opPresent (s : GoogleSql.Tree.Scope) : "{s}に在る、外部テーブル、ビュー、モデルの記録" := s.present
reading_phrase opAlias (s : GoogleSql.Tree.Scope) (n : String) (d : Bool) : "{s}の記録のうち、{n}とは違う書き方で、同じものを指しうる名前（データセットの名前であること：{d}）" := s.alias? n d
reading_phrase opMakeFault (s : GoogleSql.Tree.Scope) (k : GoogleSql.Tree.ObjectKind) (n m : String) : "{s}の後で、種類{k}の{n}を作り方{m}で作る文を断る理由" note "断らなければ、値なし。" := s.makeFault? k n m
reading_phrase opMake (s : GoogleSql.Tree.Scope) (o : GoogleSql.Tree.ScopeObject) (m : String) : "{s}の後で、{o}のとおりのものを作り方{m}で作った後の記録" := s.make o m
reading_phrase opOtherwise (s : GoogleSql.Tree.Scope) (k n : String) (d q : Bool) :
  "{s}の後で、種類{k}の{n}を変えるか書き出す文が、いつも失敗することの理由（データセットの名前であること：{d}、IF EXISTS：{q}）" note "失敗すると決まっていなければ、値なし。" := s.otherwise? k n d q
reading_phrase opGoneModels (s : GoogleSql.Tree.Scope) : "{s}で、消されていて無いと分かっているモデルの名前の一覧" := s.goneModels
reading_phrase opGone (d : Translate.Done) : "{d}の文の後に、無いと分かっているモデルの名前の一覧" := d.gone

reading_phrase opAltered (s : GoogleSql.Tree.Scope) : "{s}で、文が変えるか書き出したモデルの名前の一覧" := s.altered
reading_phrase opAlteredDone (d : Translate.Done) : "{d}の文が変えるか書き出すモデルの名前の一覧" := d.altered
reading_phrase opAsideModels (x : GoogleSql.Tree.RawAside) : "{x}が、在るものとして変えるか書き出すモデルの名前の一覧" := x.models
reading_phrase opObjectNote (s : GoogleSql.Tree.Scope) (x : GoogleSql.Tree.RawObject) : "{s}の後で{x}を作る文について、外部で確認する前提の文" := s.objectNote x

reading_noun opThings : "BigQuery に在る、行を保存しないものの一覧" note "データセットかどうかと、名前ごとに、その種類。外部テーブルなら、その列も言う。ビューの問い合わせと、モデルの学んだことは、言わない。" := GoogleSql.Tree.Script.Things
reading_phrase opCreated (k : GoogleSql.Tree.ObjectKind) (m : String) (v : Option GoogleSql.Tree.ObjectKind) : "作り方{m}で{k}のとおりのものを作る文の後に、その名前で在るもの（文の前に在るもの：{v}）"
  note "公式文書のとおりに、この仕様で定める。文が失敗するなら、値なし。" := GoogleSql.Tree.Script.created k m v
reading_phrase opDropped (k : GoogleSql.Tree.ObjectKind) (q : Bool) (v : Option GoogleSql.Tree.ObjectKind) : "{k}と同じ種類のものを消す文の後に、その名前で在るもの（IF EXISTS：{q}、文の前に在るもの：{v}）"
  note "公式文書のとおりに、この仕様で定める。文が失敗するなら、値なし。" := GoogleSql.Tree.Script.dropped k q v
reading_phrase opEffect (st : GoogleSql.Tree.RawStmt) : "{st}が作るか消すものと、その名前と、同じ名前で在るものに対してすること"
  note "外部テーブル、ビュー、モデルを作るか消す文のほかでは、値なし。" := GoogleSql.Tree.Script.effect? st
reading_phrase opKnows (w : GoogleSql.Tree.Script.Things) (s : GoogleSql.Tree.Scope) : "{s}に残る記録は、どの名前についても、{w}のとおりである" := GoogleSql.Tree.Script.Knows w s
reading_phrase opPut (w : GoogleSql.Tree.Script.Things) (d : Bool) (n : String) (v : Option GoogleSql.Tree.ObjectKind) : "{w}のうち、名前{n}で在るものだけを{v}に替えたもの（データセットの名前であること：{d}）" := GoogleSql.Tree.Script.put w d n v

reading_names Flowtract.GoogleSql.Tree.Script.object_followed : "w" => "文の前の状態", "s" => "文の前の範囲", "st" => "文", "place" => "文の場所", "joined" => "文の外の列", "r" => "読んだ結果", "kind" => "種類",
  "name" => "名前", "f" => "文の効果", "v" => "文の後の状態"
reading_names Flowtract.GoogleSql.Tree.Script.present_known : "w" => "後の状態", "s" => "スクリプトの後の範囲", "o" => "在るもの"

/-! ## Options of external tables, models and datasets -/

reading_noun opRawFiles : "CREATE EXTERNAL TABLE の文の写し" := GoogleSql.Tree.RawFiles
reading_noun opRawModel : "CREATE MODEL の文の写し" := GoogleSql.Tree.RawModel
reading_phrase opFilesRead (s : GoogleSql.Tree.Scope) (c : GoogleSql.Tree.RawFiles) : "{s}の後で、外部テーブルを作る文{c}を読んだ結果" note "読めなければ、断る理由。" := s.filesOf c
reading_phrase opModelRead (s : GoogleSql.Tree.Scope) (c : GoogleSql.Tree.RawModel) : "{s}の後で、モデルを作る文{c}を読んだ結果" note "読めなければ、断る理由。" := s.modelOf c
reading_phrase opAsideRead (s : GoogleSql.Tree.Scope) (x : GoogleSql.Tree.RawAside) : "{s}の後で、テーブルの行にも列にも関わらない文{x}を読んだ結果" note "読めなければ、断る理由。" := s.asideOf x
reading_noun opFilesOptions : "外部テーブルに書かれていてもよい設定の名前の一覧" := GoogleSql.Tree.filesOptions
reading_noun opModelOptions : "モデルに書かれていてもよい設定の名前の一覧" := GoogleSql.Tree.modelOptions
reading_phrase opAsideOptions (x : GoogleSql.Tree.RawAside) : "{x}に書かれていてもよい設定の名前の一覧" note "後の文の結果に関わらないと決めたものだけ。" := x.options
reading_phrase opSaysFalse (o : GoogleSql.Tree.RawOption) : "設定{o}の値が、定数の FALSE であるかどうか" := GoogleSql.Tree.saysFalse o

reading_names Flowtract.GoogleSql.Tree.filesOf_options : "s" => "文の前の範囲", "c" => "外部テーブルの文", "r" => "読んだ結果", "o" => "設定"
reading_names Flowtract.GoogleSql.Tree.modelOf_options : "s" => "文の前の範囲", "c" => "モデルの文", "r" => "読んだ結果", "o" => "設定"
reading_names Flowtract.GoogleSql.Tree.asideOf_options : "s" => "文の前の範囲", "x" => "文", "r" => "読んだ結果", "os" => "設定の並び", "o" => "設定", "c" => "データセットの文", "k" => "対象の種類", "a" => "変更"

/-! ## Rows of files -/

reading_phrase opFromFiles (n : String) : "入力テーブル{n}の行が、外部テーブルのファイルの行であるかどうか" note "名前に @@files のあるもの。" := GoogleSql.Core.fromFiles n

end Flowtract.Words
