import Flowtract.Traceability

/-! # Flowtract.Words.Examples — words for the constants of the worked examples

The examples (`formal/Flowtract/Examples/`) are small, made-up data that supporting theorems
compute with. Each name below is the example constant itself, read before it was named; the
words say "例の" so that a reader never takes it for a definition of the product. -/

namespace Flowtract.Words
open Flowtract Flowtract.GoogleSql
open Flowtract.GoogleSql.Core (RunWorld Database Table Row SqlType)

/-! ## The end-to-end example (`Flowtract.Examples.EndToEnd`) -/

reading_noun exEStmt : "例の要件の文の識別値（mart.sales の注文の保存）" := Examples.EndToEnd.stmt
reading_noun exEANN : "例の前提（raw.orders の amount は NULL でない）の参照" := Examples.EndToEnd.aNN
reading_noun exENodes : "例のノードの並び（stg.orders、mart.sales）" := Examples.EndToEnd.nodes
reading_noun exECat : "例のスキーマ（raw.orders は INT64 の列 1 つ）" := Examples.EndToEnd.cat
reading_phrase exEPost (db : Database) (t : Table) : "{db}に raw.orders があり、{t}はその行を並べ替えたものである"
  note "例の要件 ORDERS-PRESERVED。行の並びは問わない。" := Examples.EndToEnd.post db t
reading_phrase exENN (db : Database) : "{db}に raw.orders があり、どの行も INT64 の値 1 つで、NULL でない"
  note "例の明示された前提。" := Examples.EndToEnd.nn db
reading_noun exEWorld : "例の世界（外部の処理を呼ばない）" := Examples.EndToEnd.world
reading_noun exEPE : "例の検証対象の命題 ORDERS-PRESERVED（事後条件、個別の前提なし）" := Examples.EndToEnd.pE
reading_noun exEE : "例の SQL の解釈環境" note "例の 2 つのノードの意味と、その定義の解決表、例の要件ライブラリ。" := Examples.EndToEnd.E
reading_noun exEC : "例の検査器の一式"
  note "決まった 1 つの証明だけを、決まった 1 つの証明目標の証明として受理する。監査はいつも通り、反例は受理しない。" := Examples.EndToEnd.c
reading_noun exEReq : "例の検証の依頼（mart.sales、証拠 1 件）" := Examples.EndToEnd.req

/-! ## Fixtures shared by the examples (`Flowtract.Examples`) -/

reading_noun exQStg0 : "例の文（raw.orders の全行を返す、INT64 の列 1 つの文）" := Examples.qStg₀
reading_noun exRes0 : "例の定義の解決表（h0 と h1）" := Examples.res₀
reading_noun exG0 : "例の依存グラフ（共通の例）" := Examples.g₀

/-! ## Incremental updates (`Flowtract.Examples.Incremental`) -/

reading_noun exFixedFn : "例のクエリの意味の与え方（クエリを結果のテーブルそのもので表す）" := Examples.Incremental.fixed
reading_noun exSpecPre : "更新前の状態についての前提を明示した例の仕様" := Examples.Incremental.specPre
reading_noun exLibI : "更新前の状態の前提を加えた例の要件ライブラリ" := Examples.Incremental.libI
reading_noun exEvOtherSemantics : "別の意味論のダイジェストの目標を申告した例の証拠" := Examples.Incremental.evOtherSemantics

/-! ## Reports, the catalog and the command line -/

reading_noun exEstablished : "例の、成立する報告書" := Examples.ReportExample.established
reading_noun exNoEvidence : "例の、証拠の無い依頼の報告書" := Examples.ReportExample.noEvidence
reading_noun exReviewNow : "例の抽出結果" note "要件 1 件（条件 2 件、うち 1 件は形式命題なし）と、その文と、文が使う定義。" := Examples.ReviewExample.now
reading_noun exReviewEarlier : "例の、以前の抽出結果" note "要件が 1 件多く、残る要件の条件は 1 件少ない。" := Examples.ReviewExample.earlier
reading_noun exReviewIncomplete : "文が使う定義の欠けた、例の抽出結果" := Examples.ReviewExample.incomplete
reading_noun exReviewStmtView : "例の要件の文の表示" := Examples.ReviewExample.stmtView
reading_noun exReviewFirstColView : "例の、説明コメントの無い定義の表示" := Examples.ReviewExample.firstColView
reading_noun exReviewStmtEntry : "例の要件の文の宣言の中身" := Examples.ReviewExample.stmtEntry
reading_noun exReviewOutsideNames : "例の文が使う、プロジェクトの外の名前の一覧" := Examples.ReviewExample.outsideNames
reading_phrase exReviewOwn (e : Catalog.Entry) : "{e}を持つ例の宣言" := Examples.ReviewExample.own e
reading_noun exVerifyRaw : "例の verify の打たれたままの入力" := Examples.Interface.verifyRaw
reading_phrase exErrorOf (r : Cli.Raw) : "{r}の呼び出し方の誤り（誤りが無ければ値なし）" := Examples.Interface.errorOf r
reading_phrase exRawIncremental (k : Dependency.NodeKind) (q : Option String) : "種別：{k}、増分クエリ：{q}の例の読み取り結果" := Examples.Interface.rawIncremental k q
reading_phrase exReadInput (f : String) (x : List (String × Adapter.Json)) : "枠組み：{f}、追加の項目：{x}の、例の read への引き渡し" := Examples.Interface.readInput f x

reading_noun exEPostFn : "例の要件 ORDERS-PRESERVED の条件" := Examples.EndToEnd.post
reading_noun exENNFn : "例の前提の条件（raw.orders があり、どの行も INT64 の値 1 つで、NULL でない）" := Examples.EndToEnd.nn

end Flowtract.Words
