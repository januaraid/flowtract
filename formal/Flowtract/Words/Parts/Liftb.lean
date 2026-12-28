import Flowtract.Words.Parts.Connected
import Flowtract.Verify.SameTime
import Flowtract.Translate.Called
import Flowtract.Adapter.SettingsShown
import Flowtract.SelfDescription.Shown
import Flowtract.Verify.Lifted
import Flowtract.Verify.ReportParts
import Flowtract.Verify.ExpectedSchema
import Flowtract.Verify.PackageShown
import Flowtract.Viewer.CounterexampleShown
import Flowtract.Viewer.ColumnsShown

/-!
# Flowtract.Words.Parts.Liftb — words for what is said of the delivered result: the report, the work package, the pages, the refusals

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

/-! ## Refusals, settings, the lists of `describe` -/

reading_phrase lbPlaced (i : Translate.StepInput) (n f : String) : "理由の名指しする{n}（見出し：{f}）が、{i}の対象の依存閉包のノードか、宣言されたスキーマか契約の文書である" := i.Placed n f
reading_phrase lbSettingsIn (t : List Adapter.Field) (p : String) (o : Adapter.Json) : "{o}に書かれた設定を、表{t}で読んだ一覧（名前の前に付ける文字：{p}）"
  note "何も設定していない値の項目と、ほかの項目をまとめるだけの項目は、入らない。" := Adapter.settingsIn t p o
reading_phrase lbQueryParts (b : Bool) : "問い合わせの部分の呼び方の一覧（{b}が真なら読む部分、偽ならどの書き方でも断る部分）" := SelfDescription.queryParts b
reading_phrase lbElsewhere (f : GoogleSql.Core.Fn) : "関数{f}の値が、引数のほかにも依りうるかどうか" := Verify.restsElsewhere f
reading_phrase lbSupported : "対応している関数として見せる言葉の一覧" := SelfDescription.supportedFunctions
reading_phrase lbReaderNames : "読み取りだけが書き加える関数の名前の一覧" := Tree.readerNames
reading_phrase lbFunctionWord (n : String) : "関数{n}の、SQL での呼び方" := GoogleSql.functionWord n
reading_phrase lbPlainWords : "ノードの種類と、その呼び方の組の一覧" := GoogleSql.plainWords
reading_phrase lbCallees (q : Core.Rel) : "計画{q}が呼ぶ外部の処理の一覧" := q.callees

reading_names Flowtract.Verify.run_unique_sameTime : "db" => "入力データベース", "all" => "契約の一覧", "as" => "前提の一覧", "st" => "一回目の各ノードの選択", "st'" => "二回目の各ノードの選択", "db'" => "二回目の入力データ", "E'" => "二回目の実行の環境"
reading_names Flowtract.Verify.run_unique_sameFunctions : "db" => "入力データベース", "all" => "契約の一覧", "as" => "前提の一覧", "st" => "一回目の各ノードの選択", "st'" => "二回目の各ノードの選択", "db'" => "二回目の入力データ", "E'" => "二回目の実行の環境"
reading_names Flowtract.Translate.step_outside : "sha" => "SHA-256の計算", "w" => "断った結果", "t" => "理由の文", "ds" => "理由の一覧", "d" => "理由"
reading_names Flowtract.Translate.step_contracted : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "p" => "場合", "x" => "形式モデルのノード",
  "q" => "問い合わせの計画", "f" => "外部の処理", "c" => "契約の宣言"
reading_names Flowtract.Adapter.setting_shown : "table" => "設定の表", "pre" => "接頭辞", "obj" => "設定の入れ物", "kv" => "書かれた項目", "f" => "表の項目"
reading_names Flowtract.Adapter.Dataform.settings_answered : "j" => "成果物の値", "info" => "ノードの説明", "s" => "使っている設定", "table" => "設定の表", "f" => "表の項目", "pre" => "接頭辞"
reading_names Flowtract.Adapter.Dbt.settings_answered : "c" => "作成のコンパイル結果", "i" => "増分のコンパイル結果", "fr" => "全件更新のコンパイル結果", "info" => "ノードの説明",
  "s" => "使っている設定", "table" => "設定の表", "f" => "表の項目", "pre" => "接頭辞", "k" => "作った設定の名前"
reading_names Flowtract.SelfDescription.supported_iff : "w" => "見せる言葉", "name" => "関数の名前"
reading_names Flowtract.SelfDescription.parts_shown : "w" => "部分の呼び方", "n" => "種類の名前", "env" => "読み取りの環境", "k" => "残りの深さ", "m" => "答えのノード", "b" => "読んだ式", "c" => "読んだ走査"

/-! ## The report -/

reading_phrase lbRowReason (i : Verify.Input) (row : ObligationRow) (w : NotProvedReason) : "{row}の理由{w}を述べる文（{i}で読む）" := Verify.rowReasonText i row w
reading_phrase lbDifference (d : ColumnDifference) : "列の違い{d}を述べる文" := Verify.differenceText d
reading_phrase lbColumnList (cs : Option (List OutputColumn)) : "列の一覧{cs}を書いた JSON の値" := Verify.columnListJson cs
reading_phrase lbNotes (i : Verify.Input) : "{i}の報告の、反例についての注意の行の一覧" := Verify.counterexampleNotes i

reading_names Flowtract.Verify.columns_printed : "g" => "出どころの記録", "s" => "仕様の述べる列", "a" => "SQLの列", "l" => "違いのJSONの一覧", "d" => "列の違い", "x" => "違いのJSONの値"
reading_names Flowtract.Verify.conflict_printed : "p" => "対象の命題", "row" => "報告の行", "a" => "食い違う証明", "a'" => "受理された証明", "b" => "食い違う反例", "b'" => "確認された反例",
  "used" => "使った前提", "e" => "証拠", "x" => "報告の項目", "es" => "証拠のJSONの一覧"
reading_names Flowtract.Verify.confirmed_printed_anyway : "en" => "対象の証拠", "p" => "対象の命題", "row" => "報告の行"
reading_names Flowtract.Verify.reasons_printed : "row" => "報告の行", "x" => "報告の項目", "l" => "理由のJSONの一覧", "w" => "理由"
reading_names Flowtract.Verify.unformalized_printed : "x" => "命題の無い条件"
reading_names Flowtract.Verify.required_named : "t" => "入力テーブル", "p" => "列の名前の並び", "l" => "確認事項のJSONの一覧", "x" => "確認事項のJSONの値", "before" => "前の文字", "after" => "後の文字"
reading_names Flowtract.Verify.read_twice_listed : "t" => "入力テーブル", "n" => "ノード", "q" => "問い合わせの計画", "l" => "確認事項のJSONの一覧"
reading_names Flowtract.Verify.notes_scope : "en" => "対象の証拠", "cx" => "反例"
reading_names Flowtract.coverage_success_creation : "p" => "対象の命題", "cv" => "証明の及ぶ範囲", "rd" => "要件の文", "w" => "実行の環境", "sem" => "実装の版の意味"

/-! ## What an established verification gives -/

reading_phrase lbNullAt (fs : List Schema.Field) (vs : List Schema.Shape) (p : List String) : "フィールド{fs}の STRUCT の値{vs}で、NULL を許さない場所{p}が NULL である" := Schema.NullAt fs vs p
reading_phrase lbRequiredAt (fs : List Schema.Field) (p : List String) : "フィールド{fs}の中の場所{p}が、NULL を許さないと宣言されている" := Schema.RequiredAt fs p
reading_phrase lbShapeOf (d : Datum) : "値{d}の、NULL の有無と入れ子の形" := Verify.shapeOf d
reading_phrase lbSqlColumns (T : Translate.Delivered) (t : String) (cs : List OutputColumn) : "{T}で、テーブル{t}を作るどの文の列も、名前・型・順序が{cs}である" := Verify.SqlColumns T t cs

reading_names Flowtract.Verify.expected_schema_of_run : "L" => "読み取ったプロジェクト", "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか",
  "es" => "期待するスキーマの一覧", "e" => "期待するスキーマ", "cs" => "SQLの列"
reading_names Flowtract.Verify.InputRow.inside_notNull : "t" => "入力テーブル", "r" => "テーブルの行", "i" => "列の位置", "x" => "型つきの列", "fs" => "フィールドの一覧", "d" => "列の値",
  "ws" => "中の値の形の一覧", "es" => "要素の形の一覧", "p" => "フィールドの名前の並び"
reading_names Flowtract.Schema.NullAt.not_admitted : "fs" => "フィールドの一覧", "vs" => "値の形の一覧", "p" => "フィールドの名前の並び", "m" => "列のモード", "es" => "要素の形の一覧"
reading_names Flowtract.Schema.NullAt.requiredAt : "fs" => "フィールドの一覧", "vs" => "値の形の一覧", "p" => "フィールドの名前の並び"
reading_names Flowtract.Verify.names_reported : "x" => "問題のある名前", "r" => "理由の文", "a" => "前の文字", "b" => "後の文字"
reading_names Flowtract.Verify.outcome_zero_iff : "L" => "読み取ったプロジェクト"

/-! ## The work package and the pages -/

reading_names Flowtract.Verify.package_texts : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "c" => "検査器の一式", "imports" => "読み込むモジュールの一覧", "library" => "配布物の定義の一覧", "text" => "定義の本文の検索",
  "deps" => "依存の検索", "limit" => "たどる上限", "g" => "パッケージの証明目標", "n" => "パッケージのノード", "t" => "Leanの文"
reading_names Flowtract.Verify.package_printed : "p" => "作業パッケージ", "ns" => "名前空間", "file" => "ファイルの名前", "source" => "モジュールの内容", "outside" => "範囲外の定義の一覧",
  "l" => "証明目標のJSONの一覧", "g" => "パッケージの証明目標"
reading_names Flowtract.Viewer.columns_there : "c" => "ページの内容", "name" => "検証対象の名前", "title" => "検証対象の題名", "x" => "カタログの列"
reading_names Flowtract.GoogleSql.Core.Closure.good_view : "E" => "実行の環境", "vs" => "ビューの一覧", "n" => "ビューの名前", "q" => "ビューの計画", "rest" => "後のノード", "db" => "入力データ",
  "cols" => "列の型", "inv" => "実行の後の性質"

end Flowtract.Words
