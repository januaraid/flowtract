import Flowtract.Words.Conversion

/-!
# Flowtract.Words.Parts.Viewrows — words for the rows a node hands on: stored in a table, or as another statement reads them from a view
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

reading_noun vrDelivery : "結果の行の渡し方" note "列の型の並び、行を保存するか、読まれるときの値のまま渡すかの別と、あれば、文を実行する条件。" := Core.Delivery
reading_phrase vrDeliveryTypes (d : Core.Delivery) : "{d}の列の型" := d.types
reading_phrase vrDeliveryAsRead (d : Core.Delivery) : "{d}が、行を値を変えずに渡すものかどうか" note "そうでなければ、行はテーブルに保存される。" := d.asRead
reading_phrase vrDeliveryMk (ts : List SqlType) (b : Bool) (g : Option Core.Gate) :
    "列の型{ts}の行の渡し方（値を変えずに渡すか：{b}、文を実行する条件：{g}）" := Core.Delivery.mk ts b g
reading_phrase vrDeliveryGate (d : Core.Delivery) : "{d}の、文を実行する条件（無ければ値なし）" := d.gate
reading_phrase vrGive (r : Row) (d : Core.Delivery) : "{r}を{d}で渡した行（渡せなければ値なし）"
  note "保存するときは、NULL の配列は空の配列に、-0.0 は 0.0 になる。値を変えずに渡すときは、どちらもそのままである。NULL の要素を持つ配列があれば、どちらでも渡せない。" := r.give d
reading_phrase vrDelivered (r : Row) (d : Core.Delivery) : "{r}は、{d}で渡された行の形をしている" := r.Delivered d
reading_phrase vrDeclsLeft (D : Core.Decls) (n : String) (d : Core.Delivery) : "ノード{n}が{d}で行を渡した後の{D}"
  note "保存されたテーブルだけが宣言に加わる。" := D.left n d
reading_phrase vrNodeResult (q : Rel) (d : Core.Delivery) : "{q}の結果を{d}で渡すノード" := Core.Node.result q d
reading_phrase vrNodeReading (q : Rel) (ts : List SqlType) : "{q}の結果を、値を変えずに渡す論理ビューの読み取り（列の型は{ts}）" := Core.Node.reading q ts
reading_phrase vrNodeDelivery (n : Core.Node) : "{n}の、結果の行の渡し方" := n.delivery
reading_phrase vrStageResult (q : Rel) (d : Core.Delivery) : "{q}の結果を{d}で渡す処理" := Core.Stage.result q d
reading_phrase vrStageReading (q : Rel) (ts : List SqlType) : "{q}の結果を、値を変えずに渡す論理ビューの読み取りの処理（列の型は{ts}）" := Core.Stage.reading q ts
reading_phrase vrDeliveryOf (c : Closure) (t : String) : "{c}の中のノード{t}の、結果の行の渡し方" := c.deliveryOf t
reading_phrase vrDenDeliver (d : Core.Delivery) (r : Core.Den) : "{r}の行を{d}で渡した実行の結果" := r.deliver d

reading_phrase vrStmtAsRead (s : Tree.Stmt) : "{s}が、結果の行を値を変えずに渡すものかどうか" note "論理ビューの読み取りのときに、そうなる。" := s.asRead
reading_phrase vrStmtDelivery (s : Tree.Stmt) : "{s}の、結果の行の渡し方" := s.delivery
reading_phrase vrStmtRead (s : Tree.Stmt) : "問い合わせ{s}を定義とする論理ビューの読み取り"
  note "行は、ほかの文がビューを読んだときに得る値のままである。NULL の配列は NULL のままで、空の配列にはならない。" := s.read
reading_phrase vrStmtSaved (s : Tree.Stmt) : "{s}の結果を保存する文" := s.saved
reading_phrase vrStageAsRead (x : Tree.Stage) : "{x}が、結果の行を値を変えずに渡すものかどうか" := x.asRead
reading_phrase vrLeaveTable (C : Core.Decls) (n : String) (d : Core.Delivery) : "ノード{n}が{d}で行を渡した後の、保存されたテーブルの宣言{C}" := Tree.leaveTable C n d
reading_phrase vrStores (x : Tree.Node) : "{x}は、結果をテーブルに保存する" := x.Stores

reading_phrase vrReadingReason (d : Translate.Done) (ts : List SqlType) :
    "最後に読むマテリアライズドビュー{d}を、列の型{ts}のために断る理由（断らなければ値なし）" := Translate.readingReason? d ts
reading_phrase vrStoredDiffers : "保存した値と計算した値が違いうる列を持つマテリアライズドビューを断る理由の文" := Translate.storedDiffers
reading_phrase vrViewRowsText : "論理ビューの行の値についての説明の文" := Translate.viewRowsText

reading_noun vrTypeAlias : "型の別名" note "公式文書にある、型の別の名前。INTEGER は INT64 のこと。" := Schema.TypeAlias
reading_phrase vrTypeAliases : "公式文書にある型の別名の一覧" := Schema.typeAliases
reading_phrase vrTypeAliasName (x : Schema.TypeAlias) : "{x}の名前" := x.name
reading_phrase vrTypeAliasType (x : Schema.TypeAlias) : "{x}が指す型" := x.type
reading_phrase vrTypeOfName (s : String) : "メタデータに書かれた型の名前{s}が表す、宣言上の列型" := Schema.typeOfName s
reading_phrase vrTypeProto (t : Schema.ColType) : "解析器へのメッセージでの、型{t}（書けなければ値なし）" := Analyzer.typeProto? t
reading_phrase vrAsk (s : Analyzer.Settings) (ts : List Schema.Table) (cs : List Translate.ContractDecl) (q : String) :
    "テーブル{ts}と契約{cs}を宣言し、設定{s}で文{q}の解析を求める要求（作れなければ、その理由）" := Translate.ask s ts cs q

reading_names Flowtract.Translate.cachedFault?_reading : "inputs" => "外部の入力テーブルの名前", "done" => "読み終えたノード", "cs" => "変換の結果", "k" => "並びの中の位置", "d" => "その位置のノード", "x" => "その変換", "q" => "問い合わせの計画", "r" => "行の渡し方"
reading_names Flowtract.Translate.step_view_rows : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "ds" => "型の表", "cs" => "契約の一覧", "raw" => "成果物のノード", "sql" => "解析したSQL", "tables" => "依存先のテーブル", "moved" => "内容の変わったノード", "s" => "ビューの問い合わせ"

end Flowtract.Words
