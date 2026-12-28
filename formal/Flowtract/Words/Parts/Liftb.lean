import Flowtract.Words.Parts.Connected
import Flowtract.Verify.SameTime
import Flowtract.Translate.CalledContracts
import Flowtract.Adapter.SettingsShown
import Flowtract.Translate.OutsideRange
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
reading_phrase lbDfHolds (own : List Adapter.Field) (t : Adapter.Json) (fs : List Adapter.Field) (p : String) (o : Adapter.Json) : "{o}が、Dataform のテーブルか操作{t}の、設定の書かれる場所（名前の前に付ける文字：{p}、キーの表：{fs}、全体のキーの表：{own}）のオブジェクトである" := Adapter.Dataform.Holds own t fs p o
reading_phrase lbDfAction (j : Adapter.Json) (n : String) (fs : List Adapter.Field) (t : Adapter.Json) : "{t}が、成果物{j}の、名前{n}のテーブルか操作である（その種類のキーの表：{fs}）" := Adapter.Dataform.ActionOf j n fs t
reading_phrase lbDbtHolds (b : Bool) (e : Adapter.Json) (fs : List Adapter.Field) (p : String) (o : Adapter.Json) : "{o}が、dbt のモデル{e}の、設定の書かれる場所（名前の前に付ける文字：{p}、キーの表：{fs}）のオブジェクトである（利用者の決めたキーの受け入れ：{b}）" := Adapter.Dbt.Holds b e fs p o
reading_phrase lbQueryParts (b : Bool) : "問い合わせの部分の呼び方の一覧（{b}が真なら読む部分、偽ならどの書き方でも断る部分）" := SelfDescription.queryParts b
reading_phrase lbElsewhere (f : GoogleSql.Core.Fn) : "関数{f}の値が、引数のほかにも依りうるかどうか" := Verify.restsElsewhere f
reading_phrase lbSupported : "対応している関数として見せる言葉の一覧" := SelfDescription.supportedFunctions
reading_phrase lbReaderNames : "読み取りだけが書き加える関数の名前の一覧" := Tree.readerNames
reading_phrase lbFunctionWord (n : String) : "関数{n}の、SQL での呼び方" := GoogleSql.functionWord n
reading_phrase lbPlainWords : "ノードの種類と、その呼び方の組の一覧" := GoogleSql.plainWords
reading_phrase lbCallees (q : Core.Rel) : "計画{q}が呼ぶ外部の処理の一覧" := q.callees

reading_phrase lbAgedFn (ages : List Schema.Table) : "宣言に、期限つきの宣言{ages}の期限も及ぼす関数" := Translate.aged ages
reading_phrase lbElsewhereFn : "関数の値が、引数のほかにも依りうるかどうかの判定" := Verify.restsElsewhere
reading_phrase lbOpenFn : "関数の値を定めきっていないかどうかの判定" := Core.Fn.isOpen
reading_phrase lbStagesClosure (es : Core.Stages) (p : String → Core.Branch) : "ノードの並び{es}の、ノードごとの場合が{p}のときの閉包" := es.closure p
reading_phrase lbSettingMk (k : String) (c : Adapter.SettingClass) (w : String) : "宣言された設定（場所つきのキー：{k}、影響の区分：{c}、理由：{w}）" := Adapter.DeclaredSetting.mk k c w
reading_phrase lbReadingInfo (r : Adapter.Reading) : "{r}の、ノードの付帯情報の一覧" := r.info
reading_phrase lbJsonKeys (j : Adapter.Json) : "{j}に書かれたキーの一覧" := j.keys
reading_phrase lbCombinationError (k : Cli.Combination) : "処理しない組合せ{k}" := Cli.UnsupportedError.combination k

reading_names Flowtract.Verify.restsElsewhere : "f" => "組み込み関数"
reading_names Flowtract.Verify.run_unique_sameTime : "db" => "入力データベース", "all" => "契約の一覧", "as" => "前提の一覧", "st" => "一回目の各ノードの選択", "st'" => "二回目の各ノードの選択", "db'" => "二回目の入力データ", "E'" => "二回目の実行の環境"
reading_names Flowtract.Verify.run_unique_sameFunctions : "db" => "入力データベース", "all" => "契約の一覧", "as" => "前提の一覧", "st" => "一回目の各ノードの選択", "st'" => "二回目の各ノードの選択", "db'" => "二回目の入力データ", "E'" => "二回目の実行の環境"
reading_names Flowtract.Translate.step_outside : "sha" => "SHA-256の計算", "w" => "断った結果", "t" => "理由の文", "ds" => "理由の一覧", "d" => "理由"
reading_names Flowtract.Translate.step_unused_uncalled : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "c" => "契約", "p" => "場合", "x" => "形式モデルのノード", "q" => "問い合わせの計画"
reading_names Flowtract.Translate.step_contracted : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "p" => "場合", "x" => "形式モデルのノード",
  "q" => "問い合わせの計画", "f" => "外部の処理", "c" => "契約の宣言"
reading_names Flowtract.Adapter.setting_shown : "table" => "設定の表", "pre" => "接頭辞", "obj" => "設定の入れ物", "kv" => "書かれた項目", "f" => "表の項目"
reading_names Flowtract.Adapter.Dataform.settings_answered : "j" => "成果物の値", "info" => "ノードの説明", "s" => "使っている設定", "table" => "設定の表", "f" => "表の項目", "pre" => "接頭辞"
reading_names Flowtract.Adapter.Dbt.settings_answered : "c" => "作成のコンパイル結果", "i" => "増分のコンパイル結果", "fr" => "全件更新のコンパイル結果", "info" => "ノードの説明",
  "s" => "使っている設定", "table" => "設定の表", "f" => "表の項目", "pre" => "接頭辞", "k" => "利用者のキーの名前", "kv" => "モデルの項目", "obj" => "設定の入れ物"
reading_names Flowtract.Adapter.Dataform.written_shown : "j" => "成果物の値", "info" => "ノードの説明", "t" => "テーブルか操作の値", "fields" => "種類のキーの表", "table" => "設定の表", "pre" => "接頭辞", "obj" => "設定の入れ物", "kv" => "書かれた項目", "f" => "表の項目"
reading_names Flowtract.Adapter.Dbt.written_shown : "c" => "作成のコンパイル結果", "i" => "増分のコンパイル結果", "fr" => "全件更新のコンパイル結果", "kv" => "モデルの項目", "info" => "ノードの説明",
  "table" => "設定の表", "pre" => "接頭辞", "obj" => "設定の入れ物", "x" => "書かれた項目", "f" => "表の項目"
reading_names Flowtract.Translate.reading_outside : "sha" => "SHA-256の計算", "w" => "断った結果", "k" => "対象外の組合せ", "ds" => "理由の一覧", "d" => "理由", "rep" => "読み取りの報告", "tr" => "対象の報告"
reading_names Flowtract.Translate.done_in_range : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "tr" => "対象の報告", "n" => "ノード"
reading_names Flowtract.SelfDescription.supported_iff : "w" => "見せる言葉", "name" => "関数の名前"
reading_names Flowtract.SelfDescription.parts_shown : "w" => "部分の呼び方", "n" => "種類の名前", "env" => "読み取りの環境", "k" => "残りの深さ", "m" => "答えのノード", "b" => "読んだ式", "c" => "読んだ走査"

/-! ## The report -/

reading_phrase lbRowReason (i : Verify.Input) (row : ObligationRow) (w : NotProvedReason) : "{row}の理由{w}を述べる文（{i}で読む）" := Verify.rowReasonText i row w
reading_phrase lbDifference (d : ColumnDifference) : "列の違い{d}を述べる文" := Verify.differenceText d
reading_phrase lbColumnList (cs : Option (List OutputColumn)) : "列の一覧{cs}を書いた JSON の値" := Verify.columnListJson cs
reading_phrase lbNotes (i : Verify.Input) : "{i}の報告の、反例についての注意の行の一覧" := Verify.counterexampleNotes i

reading_names Flowtract.Verify.columns_printed : "g" => "出どころの記録", "s" => "仕様の述べる列", "a" => "SQLの列", "l" => "違いのJSONの一覧", "d" => "列の違い", "x" => "違いのJSONの値"
reading_names Flowtract.Verify.conflict_printed : "p" => "対象の命題", "a" => "食い違う証明", "a'" => "受理された証明", "b" => "食い違う反例", "b'" => "確認された反例",
  "used" => "使った前提", "en" => "対象の証拠", "q" => "同じ文の命題"
reading_names Flowtract.Verify.confirmed_in_row : "L" => "読み取ったプロジェクト", "en" => "対象の証拠"
reading_names Flowtract.Verify.unread_printed : "row" => "報告の行", "x" => "要件体系の文", "t" => "未使用のテーブル", "c" => "文の定数", "note" => "書かれる文", "ts" => "書かれるテーブルの名前"
reading_phrase lbInRow (i : Verify.Input) (r : Report) (k : String × ObligationKind) (en : Verify.Entry) : "証拠{en}が、報告{r}の、命題{k}の行に、JSON の報告でも文の報告でも並ぶ（{i}で読む）" := Verify.InRow i r k en
reading_phrase lbReadAt (d : Translate.Delivered) (t : String) (q : Core.Rel) (p : List Nat) : "{d}の計画{q}が、場所{p}で、テーブル{t}の内容を読む（ビューは、その問い合わせに開く）" := d.ReadAt t q p
reading_names Flowtract.Verify.confirmed_printed_anyway : "en" => "対象の証拠", "p" => "対象の命題", "row" => "報告の行"
reading_names Flowtract.Verify.reasons_printed : "row" => "報告の行", "x" => "報告の項目", "l" => "理由のJSONの一覧", "w" => "理由"
reading_phrase lbUnformalizedLabel (x : Verify.UnformalizedCondition) : "{x}の識別名" := x.label
reading_phrase lbUnformalizedText (x : Verify.UnformalizedCondition) : "{x}の文面" := x.text
reading_phrase lbUnformalizedReason (x : Verify.UnformalizedCondition) : "{x}に命題が無い理由" := x.reason
reading_phrase lbEntryLines (i : Verify.Input) (en : Verify.Entry) : "文の報告での、証拠{en}の行の一覧（{i}で読む）" := Verify.entryLines i en
reading_phrase lbCxScope : "反例が何を確認したものかを述べる、報告の決まった文" := Verify.counterexampleScope
reading_phrase lbDeliverable (i : Verify.Input) : "{i}の変換が、変換の段の検査を通り、入力テーブルがプロジェクトの宣言どおりか" := Verify.deliverable i
reading_phrase lbExpected (c : Checkers) (v : VersionIdentity) : "版{v}の増分更新のテーブルに期待するスキーマの一覧（{c}で求め、導けなければ値なし）" := closureExpectedTables c v
reading_phrase lbOptStr (s : Option String) : "文字列{s}を書いた JSON の値（無ければ null）" := Verify.optStr s
reading_phrase lbUnavailable (u : Assist.Unavailable) : "欠けている情報{u}を書いた JSON の値" := Verify.unavailableJson u

reading_phrase lbFindText (s : Spec.System) (k : String × ObligationKind) : "{s}の命題のうち、名前と種類が{k}のものについて表示する文章（無ければ値なし）" := Verify.findText s k
reading_phrase lbConstName (c : Spec.ConstInfo) : "{c}の定数名" := c.name
reading_phrase lbUnformalizedItem (c : Verify.UnformalizedCondition) : "命題の無い条件{c}の、報告の項目" := Verify.ReportItem.unformalized c
reading_phrase lbTypeText (t : Core.SqlType) : "{t}の、SQL での書き方" := t.text
reading_phrase lbTypeTextFn : "SQL の型から、その書き方を求める関数" := Core.SqlType.text
reading_names Flowtract.Verify.unformalized_printed : "x" => "命題の無い条件"
reading_names Flowtract.Verify.required_named : "t" => "入力テーブル", "p" => "列の名前の並び", "l" => "確認事項のJSONの一覧", "before" => "前の文字", "after" => "後の文字"
reading_phrase lbReadsOnce (n : Translate.CoreNode) : "{n}が、1 つのテーブルを 1 度だけ読む、1 つの SELECT で作り直すテーブルかどうか" := n.readsOnce
reading_phrase lbWithin (q : Core.Rel) (s : Core.Site) (r : Core.Rel) (s' : Core.Site) (b : Bool) : "場所{s}にある計画{q}の中の、場所{s'}に、計画{r}がある（上で行が落ちうるか: {b}）" := Core.Rel.Within q s r s' b
reading_names Flowtract.Verify.read_twice_listed : "p" => "一つ目の場所", "p'" => "二つ目の場所", "t" => "入力テーブル", "n" => "ノード", "q" => "問い合わせの計画", "l" => "確認事項のJSONの一覧"
reading_names Flowtract.Verify.read_again_listed : "part" => "副問い合わせの追加処理か再帰", "again" => "何度も計算されうる問い合わせ", "s" => "問い合わせの場所", "s'" => "部分の場所", "b" => "行の脱落の有無", "k" => "副問い合わせの種類", "m" => "列の数", "rows" => "外側の行の計画", "u" => "重複除去の有無", "base" => "再帰の最初の問い合わせ", "p" => "読む場所", "t" => "入力テーブル", "n" => "ノード", "q" => "問い合わせの計画", "l" => "確認事項のJSONの一覧"
reading_names Flowtract.Verify.written_twice_listed : "v" => "ビューかどうか", "s" => "問い合わせ文", "t" => "入力テーブル", "n" => "ノード", "l" => "確認事項のJSONの一覧"
reading_names Flowtract.Verify.notes_scope : "en" => "対象の証拠", "cx" => "確認した反例"
reading_phrase lbElabMoment (E : Elab) (w : RunWorld) : "{E}が世界{w}について決める実行の時点" := E.moment w
reading_names Flowtract.coverage_success_creation : "p" => "対象の命題", "cv" => "証明の及ぶ範囲", "rd" => "要件の文", "w" => "実行の環境", "sem" => "実装の版の意味", "db" => "入力データベース"

/-! ## What an established verification gives -/

reading_phrase lbFits (m : Verify.Model) (E : Core.RunWorld) (db : Core.Database) (st : Nat → Core.Step) : "{m}の、入力{db}と選択{st}による実行（環境：{E}）で、INT64 に収まらない大きさが測られない" := m.Fits E db st
reading_phrase lbRestates (T : Translate.Delivered) : "{T}の、実行の前の内容を使うテーブルの一覧" := T.stages.states
reading_phrase lbNameFault (x : Verify.NameFault) : "名前の問題{x}を述べる文" := x.text
reading_phrase lbSystemFault (cs : List Spec.ConstInfo) (s : Spec.System) : "要件体系{s}と、それが挙げる定数{cs}の形だけで決まる問題（無ければ値なし）" := Verify.systemFault? cs s
reading_phrase lbCertificateFailure (c : Verify.Certificates) : "実行のデータについてのカーネルの答え{c}のうち、項を確かめられなかった最初の答えの説明（すべて確かめられたら値なし）" := Verify.certificateFailure c

reading_phrase lbNullAt (fs : List Schema.Field) (vs : List Schema.Shape) (p : List String) : "フィールド{fs}の STRUCT の値{vs}で、NULL を許さない場所{p}が NULL である" := Schema.NullAt fs vs p
reading_phrase lbShapeOf (d : Datum) : "値{d}の、NULL の有無と入れ子の形" := Verify.shapeOf d

reading_phrase lbFinds (d : Translate.Delivered) (p : String → Core.Branch) (k : String) : "{k}は、場合{p}に{d}のパイプラインが実行する文の名前である" note "対象がビューなら、パイプラインの後にそれを読む文も数え、その名前は対象の名前。" := d.Finds p k
reading_phrase lbExpectedColumn (n : Option String) (t : Core.SqlType) : "既にあるテーブルに期待する列（名前：{n}、型：{t}）" := Pipeline.ExpectedColumn.mk n t
reading_phrase lbExpectedColumnName (c : Pipeline.ExpectedColumn) : "{c}の期待する名前（提供されていなければ値なし）" := c.name

reading_names Flowtract.Verify.expected_schema_of_run : "L" => "読み取ったプロジェクト", "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか",
  "es" => "期待するスキーマの一覧", "e" => "期待するスキーマ", "cs" => "SQLの列"
reading_names Flowtract.Verify.known_schema_of_run : "L" => "読み取ったプロジェクト", "path" => "実行の種類", "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか",
  "es" => "期待するスキーマの一覧", "e" => "期待するスキーマ"
reading_names Flowtract.Translate.step_columns_before : "sha" => "SHA-256の計算", "path" => "実行の種類", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Verify.InputRow.inside_notNull : "t" => "入力テーブル", "r" => "テーブルの行", "i" => "列の位置", "x" => "型つきの列", "fs" => "フィールドの一覧", "d" => "列の値",
  "ws" => "中の値の形の一覧", "es" => "要素の形の一覧", "p" => "フィールドの名前の並び"
reading_names Flowtract.Schema.NullAt.not_admitted : "fs" => "フィールドの一覧", "vs" => "値の形の一覧", "p" => "フィールドの名前の並び", "m" => "列のモード", "es" => "要素の形の一覧"
reading_names Flowtract.Schema.NullAt.requiredAt : "fs" => "フィールドの一覧", "vs" => "値の形の一覧", "p" => "フィールドの名前の並び"
reading_names Flowtract.Verify.names_reported : "x" => "問題のある名前", "r" => "理由の文", "a" => "前の文字", "b" => "後の文字"
reading_names Flowtract.Verify.outcome_zero_iff : "L" => "読み取ったプロジェクト"

reading_names Flowtract.Verify.history_database : "si" => "変換の段の入力", "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "ts" => "未使用のテーブル", "all" => "契約の一覧",
  "H" => "文別の入力", "F" => "統合した入力", "chosen" => "選んだ読み取り", "E" => "実行の環境", "E'" => "二回目の実行の環境", "st" => "ノード別の選択"
reading_names Flowtract.Verify.verified_schemas_all : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "L" => "読み取ったプロジェクト",
  "t" => "証明目標の入力テーブル", "u" => "宣言された入力テーブル"
reading_names Flowtract.Verify.counterexample_whole_input : "si" => "変換の段の入力", "cx" => "確認した反例", "base" => "反例の実行の状況", "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "L" => "読み取ったプロジェクト", "en" => "対象の証拠",
  "ds" => "前提の定義の一覧", "st" => "ノード別の選択", "F" => "完全な入力", "H" => "文別の入力", "u" => "埋める中身"
reading_names Flowtract.Verify.row_proved_holds : "L" => "読み取ったプロジェクト", "p" => "対象の命題", "user" => "証明の使う前提", "as" => "証明の使う前提の定義", "rd" => "要件の文",
  "all" => "明示された前提", "ds" => "明示された前提の定義"
reading_names Flowtract.Verify.row_refuted_holds : "cx" => "確認した反例", "base" => "反例の実行の状況", "L" => "読み取ったプロジェクト", "p" => "対象の命題", "en" => "対象の証拠", "ds" => "前提の定義の一覧", "st" => "ノード別の選択"
reading_names Flowtract.Viewer.counterexample_notice : "sr" => "検証結果"
reading_names Flowtract.Viewer.counterexample_output : "sr" => "検証結果"
reading_names Flowtract.Viewer.counterexample_error : "sr" => "検証結果", "error" => "エラーの記録", "out" => "出力の記録"

/-! ## The work package and the pages -/

reading_phrase lbPackageContext (i : Verify.Input) (imports : List String) (library : List Digest) (text : Digest → Option String) (deps : Digest → Option (List Digest)) (limit : Nat) :
  "{i}の作業パッケージの材料（読み込むモジュール：{imports}、配布物の定義：{library}、定義の本文：{text}、依存：{deps}、たどる上限：{limit}）" := Verify.contextOf i imports library text deps limit
reading_noun lbOutsideDefinition : "作業パッケージに入れていない定義" := Verify.OutsideDefinition
reading_phrase lbPackageJson (i : Verify.Input) (p : Assist.Package) (ns : Lean.Name) (file : String) (source : String) (outside : List Verify.OutsideDefinition) :
  "{i}の作業パッケージ{p}を書いた JSON の値（生成したモジュールの名前空間：{ns}、ファイル：{file}、内容：{source}、入れていない定義：{outside}）" := Verify.workPackageJson i p ns file source outside
reading_phrase lbUnavailableFn : "欠けている情報を JSON の値に書く関数" := Verify.unavailableJson
reading_phrase lbJaText (sr : Adapter.Json) (t : String) : "検証結果{sr}の英語の文章{t}の、画面での表示" note "対になる日本語があれば日本語、無ければ英語のまま。" := Viewer.jaText sr t
reading_phrase lbCatalogColumns (j : Adapter.Json) : "カタログの列の一覧{j}から読んだ、名前と型と NULL の扱いの一覧" := Viewer.cols j
reading_phrase lbTargetOf (P : Viewer.Project) (n : String) : "{P}のカタログにある、名前{n}の検証対象" := Viewer.targetOf P n

reading_names Flowtract.Verify.package_texts : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "c" => "検査器の一式", "imports" => "読み込むモジュールの一覧", "library" => "配布物の定義の一覧", "text" => "定義の本文の検索",
  "deps" => "依存の検索", "limit" => "たどる上限", "g" => "パッケージの証明目標", "n" => "パッケージのノード", "t" => "Leanの文"
reading_names Flowtract.Verify.package_printed : "m" => "前提の一覧", "x" => "前提", "p" => "作業パッケージ", "ns" => "名前空間", "file" => "ファイルの名前", "source" => "モジュールの内容", "outside" => "範囲外の定義の一覧",
  "l" => "証明目標のJSONの一覧", "g" => "パッケージの証明目標"
reading_names Flowtract.Viewer.columns_there : "c" => "ページの内容", "name" => "検証対象の名前", "title" => "検証対象の題名", "x" => "カタログの列", "cs" => "出力の列の一覧", "i" => "番号"
reading_names Flowtract.Verify.verified_history : "chosen" => "入力別の文の選び方", "res" => "実行の結果", "sha" => "ハッシュ関数", "st" => "ノード別の選択", "toFile" => "ファイル出力の指定", "k" => "読む文の名前",
  "n" => "文の名前", "m" => "この実行の文の名前"
reading_names Flowtract.GoogleSql.Core.Closure.good_view : "E" => "実行の環境", "vs" => "ビューの一覧", "n" => "ビューの名前", "q" => "ビューの計画", "rest" => "後のノード", "db" => "入力データベース",
  "cols" => "列の型", "inv" => "実行の後の性質"

end Flowtract.Words
