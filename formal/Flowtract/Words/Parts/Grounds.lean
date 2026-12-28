import Flowtract.GoogleSql.Core.Grounds
import Flowtract.Studied
import Flowtract.GoogleSql.Tree.Limits
import Flowtract.Words.Parts.Fix1
import Flowtract.Words.Parts.WindowsJson
import Flowtract.Words.Parts.Texts

/-! # Flowtract.Words.Parts.Grounds — words for the grounds on which a function is taken not to fail, and for the limits on data -/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

namespace Flowtract.Words

reading_noun grGround : "外部の製品のふるまいについての規則の根拠" := Ground
reading_phrase grNever (p : String) : "公式文書のページ{p}が、失敗しないと述べていること" := Ground.never p
reading_phrase grNamed (p : String) : "公式文書のページ{p}が、失敗する場合を挙げていること" note "ページが、すべての場合を挙げているとは限らない。" := Ground.named p
reading_phrase grSource (f : String) (v : String) : "公開されている{v}のファイル{f}のとおりであること（失敗しないことの根拠としては、挙げた場合のほかに失敗する経路が無いこと）" note "GoogleSQL の実装が、BigQuery の実装と同じとは限らない。" := Ground.source f v
reading_phrase grSeen (w : String) : "実際の製品で観測したこと（{w}）" note "有限回の観測である。" := Ground.seen w
reading_phrase grConcluded (p : String) (t : Inferred) : "公式文書のページ{p}が近い場合について述べていて、そこから推し量ったこと（利用者には{t}と述べる）" note "規則そのものは、どのページにも書かれていない。" := Ground.concluded p t
reading_phrase grConservative (w : String) : "根拠が無いか、足りないか、食い違うので、広く許す側か断る側をとったこと（{w}）" := Ground.conservative w
reading_phrase grGrounded (α : Type) : "根拠の付いた規則（{α}）" := Grounded α
reading_phrase grRule {α : Type} (g : Grounded α) : "{g}の規則" := g.rule
reading_phrase grGrounds {α : Type} (g : Grounded α) : "{g}の根拠の一覧" := g.grounds
reading_phrase grFresh (f : FreshFn) : "{f}の返しうる値についての、根拠の付いた規則" := f.allowed
reading_phrase grInterval (f : IntervalFn) : "{f}の計算についての、根拠の付いた規則" := f.calculation
reading_noun grTold : "利用者に述べてある、推し量った規則" := Inferred
reading_noun grToldArray : "UNNEST の配列を 1 行について 1 度だけ計算すること" := Inferred.array
reading_noun grToldArguments : "行ごとに呼ぶ関数が引数を 1 度だけ読むこと" := Inferred.arguments
reading_noun grToldRecursion : "再帰する問い合わせの外側の条件を出来上がった行に当てはめること" := Inferred.recursion
reading_noun grToldJoins : "外部結合の片側に書いた結合を先に行うこと" := Inferred.joins
reading_noun grToldSubqueries : "行を変える文のサブクエリが文の前のテーブルを読むこと" := Inferred.subqueries
reading_noun grToldAll : "利用者に述べてある、推し量った規則の全部" := Inferred.all
reading_phrase grToldText (t : Inferred) : "{t}を述べる言葉" := t.text
reading_noun stSourceVersion : "調べた GoogleSQL のソースの版" := GoogleSql.studiedVersion
reading_noun stSource : "調べた GoogleSQL のソースの、製品の名前と版" := GoogleSql.studiedSource
reading_noun stProduct : "ソースか成果物を調べた製品" := Studied.Product
reading_noun stDataform : "Dataform core" := Studied.Product.dataform
reading_noun stDbtCore : "dbt-core" := Studied.Product.dbtCore
reading_noun stDbtAdapters : "dbt-adapters" := Studied.Product.dbtAdapters
reading_noun stDbtBigquery : "dbt-bigquery" := Studied.Product.dbtBigquery
reading_noun stGoogleSql : "GoogleSQL" := Studied.Product.googleSql
reading_noun stLean : "Lean（Lake と leantar を含む）" := Studied.Product.lean
reading_phrase stName (p : Studied.Product) : "{p}の名前" := p.name
reading_phrase stVersion (p : Studied.Product) : "{p}の、調べた版" := p.version
reading_phrase stText (p : Studied.Product) : "{p}の名前と、調べた版" := p.text
reading_noun grText : "公開されている GoogleSQL の文字列の関数のソース" := Ground.textSource
reading_noun grStrings : "文字列の関数のページが失敗する場合を挙げていること" := Ground.strings
reading_noun grTimes : "公開されている GoogleSQL の日付と時刻の関数のソース" := Ground.timeSource
reading_noun grMaths : "数学の関数のページが失敗する場合を挙げていること" := Ground.maths
reading_noun grMathSource : "公開されている GoogleSQL の数学の関数のソース" := Ground.mathSource
reading_noun grOperators : "演算子のページが失敗する場合を挙げていること" := Ground.operators
reading_noun grJson : "JSON の関数のページが失敗する場合を挙げていること" := Ground.json
reading_noun grJsonSource : "公開されている GoogleSQL の JSON の関数のソース" := Ground.jsonSource
reading_noun grEngine : "公開されている GoogleSQL の参照実装のソース" := Ground.engine
reading_noun grCasts : "型変換のページが失敗する場合を挙げていること" := Ground.casts

reading_phrase grFn (f : Core.Fn) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grBuiltin (f : BuiltinFn) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grLib (f : LibFn) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grTextFn (f : TextFn) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grTimeFn (f : TimeFn) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grIntervalFn (f : IntervalFn) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grRangeFn (f : RangeFn) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grNumberFn (f : NumberFn) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grArrFn (f : ArrFn) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grCastFn (f : CastFn) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grNestedFn (f : NestedFn) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grHashFn (f : HashFn) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grOtherFn (f : OtherFn) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grTextFact (f : TextFact) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grNumberFact (f : NumberFact) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grArrFact (f : ArrFact) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grTimeFact (f : TimeFact) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grCastFact (f : CastFact) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grJsonFact (f : JsonFact) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grOtherFact (f : OtherFact) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grTypedKind (f : TypedKind) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grGeoFact (f : GeoFact) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grCryptFact (f : CryptFact) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grSketchFact (f : SketchFact) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grSketch (f : Sketch) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grAggLib (f : AggLib) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grAggFn (f : AggFn) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds
reading_phrase grPosFn (f : PosFn) : "{f}が失敗しないとみなす根拠の一覧" := f.grounds

/-! ## Limits on data that a proof has to deal with -/

reading_noun dlLimit : "データによって失敗しうる呼び出しの種類" := Tree.DataLimit
reading_noun dlJsonText : "STRING に書いた JSON を読むこと（入れ子が 1,000 段を超えると失敗しうる）" := Tree.DataLimit.jsonText
reading_noun dlJsonValue : "JSON の値を作ること（入れ子が 500 段を超えると失敗する）" := Tree.DataLimit.jsonValue
reading_noun dlPattern : "定数でないパターンの LIKE（非常に長いパターンでは失敗しうる）" := Tree.DataLimit.pattern
reading_phrase dlStage (D : Tree.Decls) (s : Tree.Stage) : "{s}の文が持つ、データによって失敗しうる呼び出しの種類の一覧（宣言は{D}）" := s.dataLimits D

reading_names Flowtract.GoogleSql.Core.Fn.grounded : "f" => "呼び出す関数", "b" => "組み込み関数", "vs" => "引数"
reading_names Flowtract.GoogleSql.Core.BuiltinFn.grounded : "f" => "組み込み関数", "vs" => "引数"
reading_names Flowtract.GoogleSql.Core.AggFn.grounded : "a" => "集約関数"
reading_names Flowtract.GoogleSql.Core.PosFn.grounded : "f" => "窓関数"
reading_names Flowtract.GoogleSql.Core.deepText_short : "s" => "文字列"
reading_names Flowtract.GoogleSql.Core.deepText_brackets : "s" => "文字列"
reading_names Flowtract.GoogleSql.Core.tooDeep_typed : "extra" => "外側の段の数", "vs" => "値の並び", "ts" => "型の並び"
reading_names Flowtract.GoogleSql.Core.JsonFact.valueDeep_typed : "vs" => "引数", "ts" => "引数の型"
reading_names Flowtract.GoogleSql.Core.JsonFact.changeDeep_one : "grows" => "要素追加", "j" => "変更前のJSON", "v" => "書き込む値", "p" => "場所", "n" => "値の深さの上限", "rest" => "残りの引数"
reading_names Flowtract.GoogleSql.Core.TextFact.like_succeeds : "r" => "LIKEの計算", "vs" => "引数", "v" => "結果"

/-! ## NULL -/

reading_phrase grStates (p : String) : "公式文書のページ{p}に、そのまま書かれていること" := Ground.states p
reading_noun grCallRule : "公式文書の、NULL の引数には NULL を返すという、すべての関数に共通の規則" := Ground.callRule
reading_phrase grStrictTextFact (f : TextFact) : "{f}が NULL の引数に NULL を返すとみなす根拠の一覧" := f.strictGrounds
reading_phrase grNonNullTextFact (f : TextFact) : "{f}が NULL でない引数に NULL を返さないとみなす根拠の一覧" := f.nonNullGrounds
reading_phrase grStrictNumberFact (f : NumberFact) : "{f}が NULL の引数に NULL を返すとみなす根拠の一覧" := f.strictGrounds
reading_phrase grNonNullNumberFact (f : NumberFact) : "{f}が NULL でない引数に NULL を返さないとみなす根拠の一覧" := f.nonNullGrounds
reading_phrase grStrictArrFact (f : ArrFact) : "{f}が NULL の引数に NULL を返すとみなす根拠の一覧" := f.strictGrounds
reading_phrase grNonNullArrFact (f : ArrFact) : "{f}が NULL でない引数に NULL を返さないとみなす根拠の一覧" := f.nonNullGrounds
reading_phrase grStrictTimeFact (f : TimeFact) : "{f}が NULL の引数に NULL を返すとみなす根拠の一覧" := f.strictGrounds
reading_phrase grNonNullTimeFact (f : TimeFact) : "{f}が NULL でない引数に NULL を返さないとみなす根拠の一覧" := f.nonNullGrounds
reading_phrase grStrictCastFact (f : CastFact) : "{f}が NULL の引数に NULL を返すとみなす根拠の一覧" := f.strictGrounds
reading_phrase grNonNullCastFact (f : CastFact) : "{f}が NULL でない引数に NULL を返さないとみなす根拠の一覧" := f.nonNullGrounds
reading_phrase grStrictJsonFact (f : JsonFact) : "{f}が NULL の引数に NULL を返すとみなす根拠の一覧" := f.strictGrounds
reading_phrase grNonNullJsonFact (f : JsonFact) : "{f}が NULL でない引数に NULL を返さないとみなす根拠の一覧" := f.nonNullGrounds
reading_phrase grStrictOtherFact (f : OtherFact) : "{f}が NULL の引数に NULL を返すとみなす根拠の一覧" := f.strictGrounds
reading_phrase grNonNullOtherFact (f : OtherFact) : "{f}が NULL でない引数に NULL を返さないとみなす根拠の一覧" := f.nonNullGrounds
reading_phrase grStrictTypedKind (f : TypedKind) : "{f}が NULL の引数に NULL を返すとみなす根拠の一覧" := f.strictGrounds
reading_phrase grNonNullTypedKind (f : TypedKind) : "{f}が NULL でない引数に NULL を返さないとみなす根拠の一覧" := f.nonNullGrounds
reading_phrase grStrictGeoFact (f : GeoFact) : "{f}が NULL の引数に NULL を返すとみなす根拠の一覧" := f.strictGrounds
reading_phrase grNonNullGeoFact (f : GeoFact) : "{f}が NULL でない引数に NULL を返さないとみなす根拠の一覧" := f.nonNullGrounds
reading_phrase grStrictCryptFact (f : CryptFact) : "{f}が NULL の引数に NULL を返すとみなす根拠の一覧" := f.strictGrounds
reading_phrase grNonNullCryptFact (f : CryptFact) : "{f}が NULL でない引数に NULL を返さないとみなす根拠の一覧" := f.nonNullGrounds
reading_phrase grStrictSketchFact (f : SketchFact) : "{f}が NULL の引数に NULL を返すとみなす根拠の一覧" := f.strictGrounds
reading_phrase grNonNullSketchFact (f : SketchFact) : "{f}が NULL でない引数に NULL を返さないとみなす根拠の一覧" := f.nonNullGrounds
reading_phrase grStrictTwofoldFact (f : TwofoldFact) : "{f}が NULL の引数に NULL を返すとみなす根拠の一覧" := f.strictGrounds
reading_phrase grNonNullTwofoldFact (f : TwofoldFact) : "{f}が NULL でない引数に NULL を返さないとみなす根拠の一覧" := f.nonNullGrounds
reading_phrase grStrictBuiltinFn (f : BuiltinFn) : "{f}が NULL の引数に NULL を返すとみなす根拠の一覧" := f.strictGrounds
reading_phrase grNonNullBuiltinFn (f : BuiltinFn) : "{f}が NULL でない引数に NULL を返さないとみなす根拠の一覧" := f.nonNullGrounds
reading_names Flowtract.GoogleSql.Core.BuiltinFn.nulls_grounded : "f" => "組み込み関数"

end Flowtract.Words
