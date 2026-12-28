import Flowtract.Traceability

/-! # Flowtract.Words.Verify — words for the definitions of a verification run, its counterexamples, certificates and saved results -/

namespace Flowtract.Words
open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core Flowtract.Pipeline

/-! ## Counterexamples (`Flowtract.Verify.Counterexample`) -/

reading_phrase vvCxDb (cx : Verify.Counterexample) : "{cx}が表す入力データ"
  note "名前で挙げたテーブルはその内容を持ち、挙げていない名前のテーブルは存在しない。" := cx.db
reading_phrase vvCxInputs (cx : Verify.Counterexample) : "{cx}が挙げる入力テーブルの名前と内容の一覧"
  note "宣言された外部入力テーブルそれぞれの名前と内容。内容は値のモデルでの行（値の意味を持つ型の列だけを宣言の順に並べたもの）。" := cx.inputs
reading_phrase vvCxDays (cx : Verify.Counterexample) : "{cx}が挙げる、ノードごとの実行日" := cx.days
reading_phrase vvCxTimes (cx : Verify.Counterexample) : "{cx}が挙げる、ノードごとの実行が始まる時刻" := cx.times
reading_phrase vvCxClock (cx : Verify.Counterexample) (n : String) : "{cx}が述べる、ノード{n}の実行が始まる時刻（述べていなければ値なし）" := cx.clock n
reading_phrase vvCxBuiltins (cx : Verify.Counterexample) : "{cx}が仮定する、値を定めきっていない組み込み関数の値の一覧"
  note "分かっていることに合うかだけを確かめる。実際の関数がその値を返すことは述べない。" := cx.builtins
reading_phrase vvCxAnswers (cx : Verify.Counterexample) : "{cx}が仮定する、外部の処理の答えの一覧"
  note "どのノードのどの場所の、どの呼び出しに、何が返ると仮定したか。契約が許すことだけを確かめる。実際の処理がそう答えることは述べない。" := cx.answers
reading_phrase vvCxShown (cx : Verify.Counterexample) : "{cx}が示す、実行の結末" note "できあがった対象の行、またはエラーの種類。" := cx.shown
reading_phrase vvCxCause (cx : Verify.Counterexample) : "{cx}が述べる失敗の原因（述べていなければ値なし）"
  note "書いた場合、その内容は反例の命題の一部になり、カーネルが確かめる。書かなければ、原因については何も主張しない。" := cx.cause
reading_phrase vvCxNote (cx : Verify.Counterexample) : "{cx}の作成者の覚え書き"
  note "説明のための文。Flowtract はその内容を確かめない。" := cx.note
reading_phrase vvCxMk (i : List (String × Table)) (d : List (String × Int)) (a : List Verify.ExternalAnswer) (o : Verify.Shown) (n : String) (c : Option NodeCause) (r : Verify.Reference) (t : List (String × Int)) (b : List BuiltinValue) :
    "入力：{i}、実行日：{d}、時刻：{t}、関数の値：{b}、外部の処理の答え：{a}、結末：{o}、覚え書き：{n}、原因：{c}、条件の評価：{r}からなる反例のデータ" := Verify.Counterexample.mk i d a o n c r t b
reading_phrase vvCxReference (cx : Verify.Counterexample) : "{cx}が述べる、条件の評価の位置"
  note "書かれた位置で評価しても同じことが示される、という主張か、早い評価に頼るか。前者はカーネルが確かめる。" := cx.reference
reading_noun vvReference : "条件の評価の位置" := Verify.Reference
reading_noun vvRowChange : "行の違い" note "1 つのテーブルの、実行の前と後の内容の違い。残った行、現れた行、無くなった行からなる。同じ行の回数も数える。" := Verify.RowChange
reading_phrase vvRowChangeKept (c : Verify.RowChange) : "{c}のうち、残った行" := c.kept
reading_phrase vvRowChangeAdded (c : Verify.RowChange) : "{c}のうち、現れた行" := c.added
reading_phrase vvRowChangeRemoved (c : Verify.RowChange) : "{c}のうち、無くなった行" := c.removed
reading_phrase vvRowChangeMk (k a r : Table) : "残った行：{k}、現れた行：{a}、無くなった行：{r}からなる行の違い" := Verify.RowChange.mk k a r
reading_phrase vvRowChangeOf (old new : Table) : "前の内容{old}と後の内容{new}から計算した行の違い"
  note "行が同じとは、どの列の値も同じこと。値を 1 つ書き換えた行は、無くなった 1 行と、現れた 1 行になる。" := Verify.rowChange old new
reading_phrase vvCxChange (P : Verify.Program) (cx : Verify.Counterexample) : "{cx}の実行での、{P}の最終テーブルの行の違い（前に無いか、失敗を示すなら値なし）"
  note "データから計算したもので、作成者が述べるものではない。どの行が要件の文に反するかは述べない。" := cx.change P
reading_names Flowtract.Verify.rowChange_split : "old" => "前の内容", "new" => "後の内容", "r" => "行"
reading_names Flowtract.Verify.Program.postRefutes_change : "all" => "契約の一覧", "as" => "前提の定義一覧", "c" => "行の違い", "before" => "実行の前の内容", "t" => "実行の後の内容", "E" => "実行の世界", "st" => "各ノードの選択", "r" => "行"
reading_names Flowtract.Verify.Program.case_data : "all" => "契約の一覧", "as" => "前提の定義一覧", "p" => "場合", "db" => "与えられた入力データ", "inputs" => "テーブルの内容の並び", "refresh" => "全件更新の対象ノードの並び", "a" => "前提", "n" => "テーブルの名前", "t" => "テーブルの宣言"
reading_noun vvReferenceWritten : "書かれた位置" note "どの条件も問い合わせに書かれた位置で評価しても、同じことが示される。" := Verify.Reference.written
reading_noun vvReferenceEarly : "早い評価に頼る" note "エンジンが条件や式を早く評価してよい、または、囲む IF などが必要としない副問い合わせも計算してよいという、モデルの決まりに頼ることがある。書かれた位置での評価については主張しない。" := Verify.Reference.early
reading_phrase vvModelWritten (m : Verify.Model) (E : RunWorld) (db : Database) (st : Nat → Step) :
    "{m}を、世界{E}、入力{db}、選択{st}で、条件を書かれた位置のまま評価した実行" := m.written E db st
reading_phrase vvCxWrittenOrder (m : Verify.Model) (cx : Verify.Counterexample) :
    "{m}への{cx}の示すことが、書かれた順の評価でも起こるかどうか（起こるなら真、早い評価などだけが許すなら偽、決まらなければ値なし）" := cx.writtenOrder m
reading_names Flowtract.Verify.errors_apart : "all" => "契約の一覧", "as" => "前提の定義一覧", "E" => "実行の世界", "db" => "入力", "st" => "エンジンの選択"
reading_names Flowtract.Verify.writtenOrder_fact : "all" => "契約の一覧", "as" => "前提の定義一覧", "base" => "元の世界", "st" => "エンジンの選択", "other" => "別の世界", "st'" => "別の選択"
reading_phrase vvCxWorld (cx : Verify.Counterexample) (base : RunWorld) : "{cx}が挙げる実行日や時刻、関数の値、答えはそのとおりで、挙げていないことは{base}に従う世界" := cx.world base
reading_phrase vvCxPresents (m : Verify.Model) (all : List GoogleSql.Core.Contract) (as : List AssumptionDef) (cx : Verify.Counterexample) (base : RunWorld) (st : Nat → Step) :
    "{cx}は、{base}と選択{st}による{m}の実行として、契約{all}と前提{as}のもとで反例の候補が満たすべき条件をすべて満たす"
  note "(1) 挙げるテーブルが宣言された外部入力テーブルで、同じ名前を 2 回挙げていない。(2) 入力が宣言と前提に合い、挙げた答えが契約に合い、行数などが INT64 に収まる。(3) その実行の結末が、示したものである。挙げていない答え、日や時刻、関数の値をどう変えても、そうである。(4) 失敗の原因を述べていれば、それも成り立つ。(5) 書かれた位置での評価も同じことを示すと述べていれば、それも成り立つ。(6) 失敗を示し、スクリプトの分岐の文があるなら、通らない分岐の文のソースを計算しなくても、同じ失敗が起こりうる。" := cx.Presents m all as base st
reading_phrase vvCxWrittenShows (m : Verify.Model) (cx : Verify.Counterexample) (E : RunWorld) (st : Nat → Step) :
    "世界{E}と選択{st}で条件を書かれた位置のまま評価した{m}の実行も、{cx}の示すことを示す"
  note "成功を示すデータでは、結果の行も同じであること。失敗を示すデータでは、書かれた位置のままの評価が結果を持たず、示したエラーと、述べた原因が、どちらもその理由の 1 つであること。それに加えて、式の中の副問い合わせや行ごとの外部の処理（IN の左の式も）が、どれも失敗しないこと。それらは、囲む IF などが必要としない行でも計算するためである。さらに、失敗の原因が、Flowtract がスクリプトから計算したことの確認の失敗でないこと。" := cx.WrittenShows m E st
reading_phrase vvIsGuess (n : String) : "ノード{n}が、Flowtract がスクリプトから計算したことを確かめるものであるかどうか"
  note "計算するのは、EXECUTE IMMEDIATE の文字列、LIMIT や OFFSET の数、繰り返しの回数である。確かめることが失敗しても、スクリプトそのものは、失敗するとは限らない。" := isGuess n
reading_phrase vvIsKeyed (n : String) : "ノード{n}が、宣言されたキーを行が守ることを確かめるものであるかどうか"
  note "BigQuery は、宣言されたキーを確かめない。確かめることが失敗しても、失敗する文は無いが、BigQuery は、キーに頼って、違う行を返しうる。" := GoogleSql.Tree.isKeyed n
reading_phrase vvShownFails (o : Verify.Shown) : "{o}が失敗かどうか" := o.fails
reading_phrase vvShownOfSql (o : Verify.Shown) : "{o}が、実行計画の不備を表す種類のエラーでないかどうか" := o.ofSql
reading_phrase vvCxCauseHolds (m : Verify.Model) (cx : Verify.Counterexample) (E : RunWorld) (st : Nat → Step) :
    "{cx}が述べる失敗の原因は、世界{E}と選択{st}による{m}の実行のエラーの 1 つである"
  note "どのデータでも、原因のエラーの種類は、データが示すエラーの種類と同じである。書かれた位置での評価について述べるデータでは、場所は WrittenShows が確かめる。原因を述べていないデータについては、何も求めない（そのとき常に成り立つ）。" := cx.CauseHolds m E st
reading_phrase vvCxToTree (cx : Verify.Counterexample) : "{cx}を書いた木"
  note "テーブルの名前、すべての行のすべての値、実行日、外部の処理の答え、結末、覚え書き、述べた原因を、数・文字列・並びだけで書いたもの。木が同じ 2 つのデータは同じデータである（toTree_injective）。" := cx.toTree
reading_phrase vvPostRefutes (m : Verify.Model) (all : List GoogleSql.Core.Contract) (rd : ReqDef) (as : List AssumptionDef) (cx : Verify.Counterexample) :
    "{cx}は、契約{all}と前提{as}のもとでの、{m}の{rd}についての事後条件への反例である"
  note "反例の候補が満たすべき条件（Presents）がすべて成り立つ実行があり、結末が成功で、そのテーブルが要件の文の条件を満たさないこと。形式モデルの上の反例であり、実際の BigQuery で再現したことは述べない。" := Verify.postRefutes m all rd as cx
reading_phrase vvRunRefutes (m : Verify.Model) (all : List GoogleSql.Core.Contract) (as : List AssumptionDef) (cx : Verify.Counterexample) :
    "{cx}は、契約{all}と前提{as}のもとでの、{m}の正常実行への反例である"
  note "反例の候補が満たすべき条件（Presents）がすべて成り立つ実行があり、その実行でエラーが起こりうること。形式モデルの上の反例である。" := Verify.runRefutes m all as cx
reading_phrase vvCertPostRefutes (all : List GoogleSql.Core.Contract) (T : Verify.Tree) (rd : ReqDef) (as : List AssumptionDef) (C : Verify.Tree) :
    "木が{T}に等しいどのモデルと木が{C}に等しいどの反例のデータについても、そのデータは契約{all}と前提{as}のもとでの{rd}についての事後条件への反例である"
  note "検査のプログラムがカーネルに問う形の命題。木が同じモデルもデータも高々 1 つなので、モデルとデータの木について述べれば、事後条件への反例の命題そのものである。" := Verify.certPostRefutes all T rd as C
reading_phrase vvCertRunRefutes (all : List GoogleSql.Core.Contract) (T : Verify.Tree) (as : List AssumptionDef) (C : Verify.Tree) :
    "木が{T}に等しいどのモデルと木が{C}に等しいどの反例のデータについても、そのデータは契約{all}と前提{as}のもとでの正常実行への反例である"
  note "検査のプログラムがカーネルに問う形の命題。木が同じモデルもデータも高々 1 つなので、モデルとデータの木について述べれば、正常実行への反例の命題そのものである。" := Verify.certRunRefutes all T as C
reading_noun vvExternalAnswer : "外部の処理の仮定した答え"
  note "ノード、その中の場所、呼び出しの相手、定数の引数、入力の行、答え（結果の行、または失敗）。" := Verify.ExternalAnswer
reading_phrase vvAnswerKey (x : Verify.ExternalAnswer) : "{x}の、場所と呼び出しの相手と引数" := x.key
reading_phrase vvAnswerResult (x : Verify.ExternalAnswer) : "{x}が述べる答え（結果の行か、失敗）" := x.result
reading_noun vvShownWord : "反例が示す実行の結末" := Verify.Shown
reading_phrase vvShownSuccess (t : Table) : "成功して、対象が{t}になるという結末" := Verify.Shown.success t
reading_phrase vvShownFailure (e : Err) : "{e}が起こりうるという結末" := Verify.Shown.failure e

/-! ## The cause of a failing run -/

reading_noun vvCause : "失敗の原因" note "どのノードの、どの場所の、どの計算が、どの値で、どの種類のエラーになるか。ほかの箇所が失敗しないことは述べない。" := NodeCause
reading_phrase vvCauseNode (c : NodeCause) : "{c}のノードの名前" := c.node
reading_phrase vvCauseAt (c : NodeCause) : "{c}の、ノードの中の箇所とエラー" := c.at_

reading_phrase vvPlaceOf (ns : Closure) (c : NodeCause) : "{ns}の中で{c}の指す演算と式（式のエラーでなければ値なし）" := Closure.placeOf ns c
reading_noun vvFailingCall : "失敗する呼び出し" note "関数、オペランドの式、その行での値。" := Verify.FailingCall
reading_phrase vvFailingFn (k : Verify.FailingCall) : "{k}で失敗する関数" := k.fn
reading_phrase vvFailingOperands (k : Verify.FailingCall) : "{k}のオペランドの式" := k.operands
reading_phrase vvFailingValues (k : Verify.FailingCall) : "{k}のオペランドの値" := k.values
reading_phrase vvFailingMk (f : Core.Fn) (es : List Core.Expr) (vs : List Value) : "関数：{f}、オペランド：{es}、値：{vs}からなる失敗する呼び出し" := Verify.FailingCall.mk f es vs
reading_phrase vvCallOf (m : Verify.Model) (cx : Verify.Counterexample) (c : NodeCause) : "{m}での反例{cx}について{c}から計算した、失敗する呼び出し（示せなければ値なし）" := cx.callOf m c
reading_phrase vvSourceOf (m : Verify.Model) (cx : Verify.Counterexample) (c : NodeCause) : "{m}での反例{cx}について{c}の行を持つ入力テーブルの名前（入力テーブルの行でなければ値なし）" := cx.sourceOf m c
reading_noun vvMergeSides : "失敗した MERGE の内容" note "MERGE の規則、MERGE の前のテーブルの行、ソースの行、ON の条件。" := Verify.MergeSides
reading_phrase vvSidesRules (s : Verify.MergeSides) : "{s}のうちの規則" := s.rules
reading_phrase vvSidesOld (s : Verify.MergeSides) : "{s}のうちの、テーブルの行" := s.old
reading_phrase vvSidesSource (s : Verify.MergeSides) : "{s}のうちの、ソースの行" := s.source
reading_noun vvMergeClash : "MERGE を失敗させる行" note "テーブルの行、それに対応するソースの行、失敗が確かかどうか、ON が比べる列の値。" := Verify.MergeClash
reading_phrase vvClashRow (k : Verify.MergeClash) : "{k}のうちの、テーブルの行" := k.row
reading_phrase vvClashPartners (k : Verify.MergeClash) : "{k}のうちの、ソースの行" := k.partners
reading_phrase vvClashCertain (k : Verify.MergeClash) : "{k}による失敗が確かであることの印" := k.certain
reading_phrase vvMergeSidesOf (m : Verify.Model) (cx : Verify.Counterexample) (c : NodeCause) : "{m}での反例{cx}について{c}から計算した、失敗した MERGE の内容（示せなければ値なし）"
  note "エンジンが何も選ばない実行で求める。その実行がデータの示すとおりに失敗しなければ、値なし。" := cx.mergeSides m c
reading_phrase vvMergeClashOf (m : Verify.Model) (cx : Verify.Counterexample) (c : NodeCause) : "{m}での反例{cx}について{c}から計算した、MERGE を失敗させる行（示せなければ値なし）" := cx.mergeClash m c
reading_noun vvMergeRules : "MERGE の規則" note "どの行が対応し、どの句が当てはまり、何を書くか。" := Core.Merge.Rules
reading_phrase vvRulesOn (M : Core.Merge.Rules) (a b : Row) : "{M}で、テーブルの行{a}とソースの行{b}が対応することの印" := M.on a b
reading_phrase vvRulesBoth (M : Core.Merge.Rules) (a b : Row) : "{M}で、対応する行{a}と行{b}に当てはまる句の番号と、句の書く行" note "当てはまる句が無ければ、番号は 0。" := M.both a b
reading_phrase vvRulesWrites (M : Core.Merge.Rules) (n : Int) : "{M}で、番号{n}の句が行を書くことの印" := M.writes n
reading_phrase vvRulesSingle (M : Core.Merge.Rules) (old src : Table) : "{M}で、{old}のどの行にも、対応する{src}の行が高々 1 つであるか、どの対応する行にも句が当てはまらない" := M.Single old src
reading_phrase vvPlanOf (m : Verify.Model) (cx : Verify.Counterexample) (n : String) : "反例{cx}の原因の場所を読むための、{m}のノード{n}の実行計画"
  note "書かれた順の評価について述べる反例では、条件を書かれた位置に置いたもの。そうでなければ、条件を評価される場所に移したもの。" := cx.planOf m n
reading_phrase vvPlaceIn (p : Option Rel) (c : Core.Cause) : "実行計画{p}の中で{c}の指す演算と式（計画が無いか、式のエラーでなければ値なし）" := Closure.placeIn p c
reading_phrase vvPlainWorld : "どのノードの実行日も 2000-01-01 で、どの外部の呼び出しも失敗する世界" := Verify.plainWorld
reading_phrase vvErrorFree (m : Verify.Model) (E : RunWorld) (db : Database) : "世界{E}と入力{db}での{m}の実行には、起こりうるエラーが無い"
  note "エンジンがどう選んでも、外部の処理の答えが同じノードの呼び出しの間で入れ替わっても、エラーが起こりえないこと。" := Verify.ErrorFree m E db

/-! ## Trees (`Flowtract.Verify.Tree`) -/

reading_noun vvTree : "検査用の木"
  note "数・文字列・並びだけで書いた値。モデル、要件体系、反例のデータを、Lean の項として書き下ろすのが自明な形に写した先。" := Verify.Tree
reading_phrase vvTreeNode (cs : List Verify.Tree) : "{cs}を順に並べた木" := Verify.Tree.node cs
reading_phrase vvTreeStr (s : String) : "文字列{s}だけからなる木" := Verify.Tree.str s
reading_phrase vvTreeOfList {α : Type} (f : α → Verify.Tree) (xs : List α) : "{xs}の各要素を{f}で書いて順に並べた木" := Verify.Tree.ofList f xs
reading_phrase vvTreeOfOption {α : Type} (f : α → Verify.Tree) (o : Option α) : "{o}を{f}で書いた木（値なしなら空の並び）" := Verify.Tree.ofOption f o
reading_phrase vvCauseTree (c : NodeCause) : "失敗の原因{c}の木"
  note "ノードの名前と、箇所、値、エラーの種類を並べたもの。" := Verify.causeTree c

/-! ## The facts and the input of a run (`Flowtract.Verify.Run`) -/

reading_phrase vvInputSystem (i : Verify.Input) : "{i}の要件体系" := i.system
reading_phrase vvInputStated (i : Verify.Input) : "{i}の要件体系が名前で挙げた前提すべての参照"
  note "共通の前提と、すべての命題の前提の、検証での参照（名前と識別値）。" := i.stated
reading_phrase vvInputCertificates (i : Verify.Input) : "{i}の、木の照合についてのカーネルの答え"
  note "プログラムが項として書いたモデル、要件体系、証拠について、その木がプログラムの読み取った値の木と等しいことをカーネルが認めたかの答え。" := i.certificates
reading_phrase vvCertificatesModel (c : Verify.Certificates) : "{c}のうち、モデルの木についての答え"
  note "プログラムが組み立てたモデルの項について、その木が今回の実行のモデルの木のリテラルと等しいという定理をカーネルが受理したか。" := c.model
reading_phrase vvCertificatesSystems (c : Verify.Certificates) : "{c}のうち、要件体系の木についての答え" := c.systems
reading_phrase vvCertificatesEvidence (c : Verify.Certificates) : "{c}のうち、証拠の木についての答え" := c.evidence
reading_noun vvCheckYes : "肯定の答え（はい）"
  note "検査のプログラムが 1 つの問いに返す答えのうち「はい」。ほかは「いいえ」と、検査そのものの失敗。" := Verify.Check.yes

reading_phrase vvEntryEvidence (e : Verify.Entry) : "{e}のもとになった証拠の宣言"
  note "プロジェクトが書いた証拠 1 件（命題、種類、定理の名前、使う前提、反例のデータの名前など）。" := e.evidence
reading_phrase vvEntryFact (e : Verify.Entry) : "{e}について検査のプログラムが確かめた事実（問いが無ければ値なし）" := e.fact
reading_phrase vvEntryExpected (e : Verify.Entry) : "{e}の定理が持つべき型の組（対応する命題が無ければ値なし）" := e.expected
reading_phrase vvEntryRefutes (e : Verify.Entry) : "{e}の反例は、確認されたと記録されている"
  note "証拠が反例の証拠で、データを名前の定数から読み取れ、挙げた定理が在り、今回の実行の反例の命題の証明としてカーネルに受理され、認められた公理だけに依存すると、事実の表が述べていること。" := e.refutes = true
reading_phrase vvEntryRefutesValue (e : Verify.Entry) : "{e}の反例が確認されたと記録されているかの判定" := e.refutes
reading_phrase vvEntryNotAccepted (e : Verify.Entry) : "{e}の証明は、今回の証明目標の証明として受理されたとは記録されていない"
  note "記録とは、検証プログラムが Lean のカーネルに問うて作った事実の表のこと。反例の証拠もこれにあたる。" := e.proofAccepted = false
reading_noun vvEvidenceFact : "証拠の定理の確認事実"
  note "証拠 1 件が挙げた定理（証明、充足可能性、使う前提の充足可能性）について確かめた事実と、反例の証拠なら読み取ったデータ。" := Verify.EvidenceFact
reading_phrase vvEvidenceFactCounterexample (f : Verify.EvidenceFact) : "{f}にある、読み取った反例のデータ（読めなければ値なし）"
  note "検査のプログラムが、反例のデータの定数からリテラルとして読み取った値。" := f.counterexample
reading_phrase vvEvidenceFactProof (f : Verify.EvidenceFact) : "{f}のうち、証明の定理についての事実"
  note "反例の証拠では、反例の定理についての事実。" := f.proof
reading_phrase vvTheoremFactAccepted (f : Verify.TheoremFact) (t : Verify.GoalTerm) :
    "{f}は、その定理が目標{t}の定理として受理されたことを表している"
  note "定理が在り、型を比べた相手が目標で、型が一致し、カーネルが受理したこと。" := f.accepted t = true
reading_phrase vvTheoremFactAcceptedValue (f : Verify.TheoremFact) (t : Verify.GoalTerm) :
    "{f}が目標{t}の定理として受理されたことを表すかの判定" := f.accepted t
reading_phrase vvTheoremFactClean (f : Verify.TheoremFact) : "{f}の定理は、認められた公理だけに依存すると記録されている"
  note "認められた公理は propext、Classical.choice、Quot.sound の 3 つ。" := f.clean = true
reading_phrase vvTheoremFactCleanValue (f : Verify.TheoremFact) : "{f}の定理が認められた公理だけに依存するかの判定" := f.clean
reading_noun vvExpected : "証拠の定理が持つべき型の組"
  note "証明の定理の目標、明示された前提の充足可能性の目標、（挙げていれば）使う前提の充足可能性の目標。" := Verify.Expected
reading_phrase vvExpectedProof (x : Verify.Expected) : "{x}のうち、証明の定理が持つべき型"
  note "反例の証拠では、反例の定理が持つべき型。" := x.proof
reading_phrase vvPropositionOf (s : Spec.System) (e : Spec.Evidence) : "{s}の中で{e}が指す命題（無ければ値なし）"
  note "識別子と種類が同じ、検証の対象になる最初の命題。作成者の命題と、Flowtract が加える正常実行の命題から探す。" := Verify.propositionOf s e
reading_phrase vvAllCertified (i : Verify.Input) : "{i}では、モデル・要件体系・証拠・入力テーブルの宣言の木の照合と、契約と型付けの確認のどれについても、カーネルの答えが肯定である"
  := i.certificates = ⟨.yes, .yes, .yes, .yes, .yes⟩
reading_phrase vvCertificatesMk (a b c d e : Verify.Check) :
    "モデルの木について：{a}、要件体系の木について：{b}、証拠の木について：{c}、契約と型付けについて：{d}、入力テーブルの宣言について：{e}というカーネルの答えの組" := Verify.Certificates.mk a b c d e
reading_phrase vvCertificatesDeclared (c : Verify.Certificates) : "{c}のうち、契約と型付けについての答え" := c.declared
reading_phrase vvCertificatesSchemas (c : Verify.Certificates) : "{c}のうち、入力テーブルの宣言についての答え" := c.schemas
reading_phrase vvEntryRefutationHolds (i : Verify.Input) (L : Verify.Project) (e : Verify.Entry) :
    "{i}が{e}に求めた反例の命題は、{L}のもとで実際に成り立つ"
  note "今回の実行がその証拠に求める反例の命題を、今回の実行のモデルの木と、プログラムが読み取ったデータの木で述べた形が成り立つこと。カーネルの答えが正しいという仮定にあたる。" := e.RefutationHolds i L
reading_phrase vvGoalTermRefuted (cs : List Spec.ConstInfo) (L : Verify.Project) (T : Verify.Tree) (C : Verify.Tree) (g : Verify.GoalTerm) :
    "{cs}と{L}で名前を解決したとき、モデルの木：{T}とデータの木：{C}について{g}が述べる反例の命題が成り立つ"
  note "項が挙げる文と前提を定義集で定義に解決し、木で述べた反例の命題（certPostRefutes か certRunRefutes）が成り立つこと。反例の項でなければ成り立たない。" := g.Refuted cs L T C
reading_phrase vvCheckers (i : Verify.Input) (L : Verify.Project) : "{i}の、{L}を使う検査器の一式"
  note "証明の受理、公理の監査、充足可能性、反例の確認を、事実の表から答える。前提の矛盾の証明は受理しない。定義集は L に、実行が自分で置く前提（スキーマ、契約、容量）を加えたもの。" := Verify.checkers i L
reading_phrase vvFactsHold (i : Verify.Input) (L : Verify.Project) : "{i}について、{L}のもとで、カーネルの答えはどれも正しい"
  note "受理した証明と充足可能性の定理が、問うた目標を証明していることと、契約と型付けの確認、入力テーブルの宣言の木の照合の答えが正しいこと。証明の検査に置く信頼の全部である。" := Verify.FactsHold i L
reading_noun vvProject : "プロジェクトの定義の全体" note "要件の文と前提の定義集に、契約の定数を加えたもの。" := Verify.Project
reading_phrase vvProjectContracts (L : Verify.Project) : "{L}の契約の定数" := L.contracts
reading_phrase vvProjectLib (L : Verify.Project) : "{L}から作る、要件の文と前提の定義集" := L.toReqLib

/-! ## The runs of the SQL (`Flowtract.Verify.EndToEnd`) -/

reading_phrase vvModelOf (t : Translate.Delivered) (ts : List Schema.Table) : "変換の結果{t}から作った形式モデル（要件の文だけが引くテーブル{ts}も入力とする）" := Verify.modelOf t ts
reading_phrase vvReadModel (t : Translate.Delivered) : "変換の結果{t}から作った、SQL の読む入力だけの形式モデル" := Verify.readModel t

/-! ## The elaboration of a run (`Flowtract.Verify.Bridge`) -/

reading_phrase vvWithPremises (L : ReqLib) (ps : List ((String × Digest) × Premise)) :
    "{L}に、実行が自分で置く前提{ps}を加えた定義集"
  note "前提の一覧にある参照はその前提を、それ以外の参照は元の定義集の定義を指す。" := Verify.withPremises L ps


/-! ## Reports (`Flowtract.Verify.Render`) -/

reading_noun vvSummary : "報告の要約"
  note "報告の条件（並び順のまま）と、命題ごとの識別子、正常実行の命題かどうか、結果。報告の最初の行と機械可読の理由は、これから決まる。" := Verify.Summary
reading_phrase vvSummaryConditions (s : Verify.Summary) : "{s}の検証の条件とその成否の並び" := s.conditions
reading_phrase vvSummaryEstablished (s : Verify.Summary) : "{s}から読み取る検証の成否"
  note "条件がすべて成り立つときに真。" := s.established
reading_phrase vvSummaryExitCode (s : Verify.Summary) : "{s}から決まる終了コード"
  note "最初に成り立たない条件の分類のコード。すべて成り立てば 0。" := s.exitCode
reading_phrase vvVerifiedReason (s : Verify.Summary) : "{s}から作る機械可読の理由" := Verify.verifiedReason s
reading_noun vvTrustStatements : "検証の信頼境界の文の一覧"
  note "検証が拠って立ち、検証自身では確かめられないこと。変換の信頼境界の文に続けて、どの報告にも書く。" := Verify.trustStatements

/-! ## Saved results (`Flowtract.Verify.Saved`) -/

reading_noun vvSavedIdentities : "種類ごとの識別"
  note "1 つの対象の識別。比べる識別の種類ごとに、識別の値、または値なし。空の文字列も値なしとして扱う。" := Verify.Saved.Identities
reading_noun vvSavedKind : "比べる識別の種類"
  note "実行設定、Lean のソースでないファイル、仕様（表示用の文を除く）、スキーマ、実装、証明、プロジェクトの意味論、ツールの意味論、解析器、契約と、結果に添える決まった文の 11 種類。これ以外は比べない。" := Verify.Saved.Kind
reading_noun vvSavedKindAll : "比べる識別の種類の全一覧" := Verify.Saved.Kind.all
reading_noun vvSavedKindConfiguration : "実行設定の識別の種類" note "フレームワーク、SQL の方言、実行エンジンの組。" := Verify.Saved.Kind.configuration
reading_noun vvSavedKindOtherFiles : "Lean のソースでないファイルの識別の種類"
  note "プロジェクトと、ローカルのパスで指定されたパッケージのファイルのうち、Lean のソースでないもの（flowtract.toml を除く）の、パスと中身の SHA-256 の一覧。" := Verify.Saved.Kind.otherFiles
reading_noun vvSavedKindSchemas : "スキーマの識別の種類" := Verify.Saved.Kind.schemas
reading_noun vvSavedKindProofs : "証明の識別の種類" note "証拠と、それが挙げる定理（証明の中身を含む）。" := Verify.Saved.Kind.proofs
reading_noun vvSavedKindProjectSemantics : "プロジェクトの意味論の識別の種類" := Verify.Saved.Kind.projectSemantics
reading_noun vvSavedKindToolSemantics : "ツールの意味論の識別の種類" := Verify.Saved.Kind.toolSemantics
reading_noun vvSavedKindAnalyzer : "解析器の識別の種類" := Verify.Saved.Kind.analyzer
reading_noun vvSavedKindStatements : "結果に添える決まった文の識別の種類"
  note "読み手への注意と、検証が信頼しているものの文。保存した側は文書に書かれている文、現在の側はこの版の文から計算する。" := Verify.Saved.Kind.statements
reading_noun vvSavedStatements : "結果に添える決まった文" note "読み手への注意と、検証が信頼しているもの（信頼境界）の文。" := Verify.Saved.Statements
reading_noun vvSavedStatementsPresent : "この版の Flowtract が結果に添える決まった文" := Verify.Saved.Statements.present
reading_phrase vvSavedStatementsTree (x : Verify.Saved.Statements) : "決まった文{x}の木" := x.tree
reading_phrase vvSavedStatementsDigest (sha : ByteArray → String) (x : Verify.Saved.Statements) : "{sha}で計算した、決まった文{x}の識別" := x.digest sha
reading_phrase vvSavedStatementsIn (j : Adapter.Json) : "{j}に書かれている決まった文（読めなければ値なし）" := Verify.Saved.statementsIn j
reading_noun vvSavedMembers : "保存結果の形式が決める項目の名前と形の一覧" := Verify.Saved.members
reading_noun vvSavedKindImplementation : "実装の識別の種類"
  note "対象と、その依存閉包のノードの名前、種別、コンパイル済みの SQL、依存先。" := Verify.Saved.Kind.implementation
reading_phrase vvSavedCompare (a : Option String) (b : Option String) : "識別{a}と{b}を比べた結果"
  note "どちらも空でない値があり等しければ等しい、違えば違う。どちらかに値が無いか空なら比べられない。" := Verify.Saved.compare a b
reading_noun vvSavedComparisonDifferent : "識別が違うという比較の結果" := Verify.Saved.Comparison.different
reading_noun vvSavedComparisonMissing : "識別を比べられないという比較の結果"
  note "どちらかに識別が無いか、空であること。" := Verify.Saved.Comparison.missing
reading_phrase vvSavedCorrespondence (saved : Verify.Saved.Identities) (current : Verify.Saved.Identities) :
    "保存した識別：{saved}と現在の識別：{current}の対応の判定"
  note "1 つでも違う識別があれば再検証が必要、違うものは無いが比べられない識別があれば一致を確認できない、すべて両方にあり等しいときだけ一致する。検証の結果とは別の情報である。" := Verify.Saved.correspondence saved current
reading_noun vvSavedCorresponds : "一致するという判定"
  note "比べる識別が、すべて両方にあり、すべて等しい。検証をし直したことは意味しない。" := Verify.Saved.Correspondence.corresponds
reading_noun vvSavedNeedsReverification : "再検証が必要という判定"
  note "両方にある識別のうち、違うものがある。保存した結果は別の対象についてのものである。" := Verify.Saved.Correspondence.needsReverification
reading_noun vvSavedCannotBeConfirmed : "一致を確認できないという判定"
  note "違うものは無いが、どちらかに無い識別がある。" := Verify.Saved.Correspondence.cannotBeConfirmed

reading_noun vvSavedSourceFile : "ソースファイルの記録"
  note "ソースファイル 1 つの置き場所（プロジェクトか、プロジェクトの外のローカルのパッケージ）、そのディレクトリからのパス、中身の SHA-256。絶対パスは持たない。" := Verify.Saved.SourceFile
reading_phrase vvSavedFilesDigest (sha : ByteArray → String) (xs : List Verify.Saved.SourceFile) :
    "{sha}で計算した、ファイルの一覧{xs}の Lean のソースでないファイルの識別"
  note "flowtract.toml も除く。置き場所、パス、中身のハッシュ値を並べた一覧全体を、与えた関数でハッシュした値。ファイルの変更、追加、削除、移動のどれでも一覧は変わる（識別値が変わるかはハッシュ関数による）。" := Verify.Saved.filesDigest sha xs
reading_phrase vvSavedOtherFiles (xs : List Verify.Saved.SourceFile) : "ファイルの一覧{xs}から選んだ、Lean のソースでないファイル"
  note "flowtract.toml も除く。" := Verify.Saved.otherFiles xs
reading_phrase vvSavedLeanSources (xs : List Verify.Saved.SourceFile) : "ファイルの一覧{xs}から選んだ Lean のソース" := Verify.Saved.leanSources xs
reading_phrase vvSavedFilesTree (xs : List Verify.Saved.SourceFile) : "ソースファイルの記録一覧{xs}の木" := Verify.Saved.filesTree xs
reading_phrase vvUtf8 (s : String) : "{s}の UTF-8 のバイト列" := s.toUTF8
reading_phrase vvTreeBytes (t : Verify.Tree) : "{t}のバイト列" note "木を、要約関数に渡すバイト列にしたもの。違う木は違うバイト列になる。" := t.bytes
reading_noun vvSavedObject : "対象の記述"
  note "実行設定、ファイルの一覧、仕様（読み取った定数と要件体系）、スキーマ、実装、証明、プロジェクトとツールの意味論、解析器。それぞれ、そのもの、または、無い理由。" := Verify.Saved.Object
reading_phrase vvSavedObjectFiles (o : Verify.Saved.Object) : "対象の記述{o}が持つファイルの一覧（無ければ理由）" := o.files
reading_phrase vvSavedObjectSpecification (o : Verify.Saved.Object) : "対象の記述{o}が持つ仕様（無ければ理由）"
  note "読み取った定数と要件体系の組。" := o.specification
reading_phrase vvSavedObjectImplementation (o : Verify.Saved.Object) : "対象の記述{o}が持つ実装（無ければ理由）" := o.implementation
reading_phrase vvSavedObjectCurrent (sha : ByteArray → String) (o : Verify.Saved.Object) : "{sha}で計算した、対象の記述{o}の識別（無ければ理由）"
  note "比べる識別の種類ごとの値、または、無い理由。" := o.current sha
reading_phrase vvSavedObjectCurrentAt (sha : ByteArray → String) (o : Verify.Saved.Object) (k : Verify.Saved.Kind) : "{sha}で計算した、対象の記述{o}の、種類{k}の識別（無ければ理由）" := o.current sha k
reading_phrase vvSavedCurrentIdentities (c : Verify.Saved.Current) : "{c}から理由を除いた識別"
  note "値の無い種類は、値なしになる。" := c.identities
reading_phrase vvSavedObjectHashed (o : Verify.Saved.Object) : "対象の記述{o}を要約するときのバイト列の一覧"
  note "仕様、実装、Lean のソースでないファイル。" := o.hashed
reading_noun vvSavedCompiledType : "コンパイル済みのモジュールについて確かめた事実の組" := Verify.Saved.Compiled
reading_phrase vvSavedCompiledUpToDate (c : Verify.Saved.Compiled) : "{c}のうち、最新だという lake の答え" := c.upToDate
reading_phrase vvSavedCompiledDirectories (c : Verify.Saved.Compiled) : "{c}のうち、読んだ場所が lake の場所だという事実" := c.directories
reading_phrase vvSavedCompiledUnchanged (c : Verify.Saved.Compiled) : "{c}のうち、読む間にファイルが変わっていないという事実" := c.unchanged
reading_phrase vvSavedCompiledIsPresent (was : List Verify.Saved.SourceFile) (files : Except String (List Verify.Saved.SourceFile)) (texts : List (Verify.Saved.SourceFile × String)) (up : Verify.Saved.Compiled) :
    "記録されたファイル{was}、現在のファイル{files}、現在の Lean のソースの内容{texts}、コンパイル済みのモジュールについて確かめた事実{up}から決まる、コンパイル済みの内容を使えるかの判断"
  note "コンパイル済みのモジュールが最新だと lake が答え、読んだ場所が lake の場所で、読む間に変わらず、しかも、Lean のソースと flowtract.toml が記録とバイト単位で同じか、どのソースもコンパイル中にファイルを読まないと言えるときだけ使える。" := Verify.Saved.compiledIsPresent was files texts up
reading_phrase vvSavedReadsNothing (texts : List (Verify.Saved.SourceFile × String)) (now : List Verify.Saved.SourceFile) :
    "内容{texts}から見て、ファイルの一覧{now}のどの Lean のソースもコンパイル中にファイルを読まないと言えるかの判定値"
  note "内容が分からないソースと、ファイルを読む手段になりうる語（include_str、IO、elab など）を含むソースは、読むかもしれないとする。" := Verify.Saved.readsNothing texts now
reading_phrase vvSavedViaCompiled (xs : List Verify.Saved.SourceFile) : "ファイルの一覧{xs}から選んだ、Lean のソースと flowtract.toml" := Verify.Saved.viaCompiled xs
reading_phrase vvSavedObjectGate (o : Verify.Saved.Object) (k : Except String Unit) : "対象の記述{o}のコンパイル済みの内容を、判断{k}に応じて残した記述"
  note "コンパイル済みのプロジェクトから求めた内容（仕様、スキーマ、証明、プロジェクトの意味論）を、それが現在のソースのものだと分かっているときだけ残す。分かっていなければ、理由に置き換える。" := o.gate k
reading_phrase vvSavedSourcesJson (xs : List Verify.Saved.SourceFile) : "ソースファイルの記録一覧{xs}を書いた JSON の値" := Verify.Saved.sourcesJson xs
reading_phrase vvSavedSourcesIn (j : Adapter.Json) : "{j}が挙げるソースファイルの記録一覧（読めなければ値なし）" := Verify.Saved.sourcesIn j
reading_phrase vvSavedSourceIn (j : Adapter.Json) : "{j}から読んだソースファイルの記録 1 つ（読めなければ値なし）"
  note "ちょうど place、path、sha256 の 3 項目を持つオブジェクトだけを読む。" := Verify.Saved.sourceIn j

reading_noun vvSavedImplementation : "保存した実装の記録"
  note "対象の名前、依存の順に並べた依存閉包のノード（名前、種別、依存先、コンパイル済みの SQL、定義の識別）、閉包が読む外部入力テーブル。" := Verify.Saved.Implementation
reading_phrase vvSavedImplementationTarget (x : Verify.Saved.Implementation) : "{x}に書かれた対象の名前" := x.target
reading_phrase vvSavedImplementationToJson (x : Verify.Saved.Implementation) : "実装の記録{x}を書いた JSON の文書" := x.toJson
reading_phrase vvSavedImplementationTree (x : Verify.Saved.Implementation) : "実装の記録{x}の木" := x.tree
reading_phrase vvSavedImplementationDigest (sha : ByteArray → String) (x : Verify.Saved.Implementation) :
    "{sha}で計算した、実装の記録{x}全体の識別"
  note "対象、外部入力テーブル、ノードの名前、種別、定義の識別、依存先、SQL の全体のハッシュ値。" := x.digest sha

reading_noun vvSavedDocument : "読み取った保存結果"
  note "保存された検証結果から読み取った、対象、記録されている識別、実装の記録、文書の項目。本物であること（Flowtract が書いたこと）は分からない。" := Verify.Saved.Document
reading_phrase vvSavedDocumentTarget (d : Verify.Saved.Document) : "{d}が名指す対象" := d.target
reading_phrase vvSavedDocumentSources (d : Verify.Saved.Document) : "{d}に記録されたファイルの一覧" := d.sources
reading_phrase vvSavedDocumentIdentities (d : Verify.Saved.Document) : "{d}の記録された識別" := d.identities
reading_phrase vvSavedDocumentImplementation (d : Verify.Saved.Document) : "{d}に記録された実装の記録" := d.implementation
reading_noun vvSavedFormat : "保存結果の形式の名前と版" note "flowtract-saved-result/6。" := Verify.Saved.format
reading_phrase vvSavedRead (hash : ByteArray → String) (text : String) (j : Adapter.Json) :
    "{hash}を使い、ファイルの本文：{text}と JSON の値：{j}から保存結果を読み取った結果"
  note "形式名、最初の行のハッシュによる改変の検出、項目の形、実装とソースの識別、検証の 13 個の条件、自己矛盾の無さを順に確かめ、最初に満たさなかったものを理由として断る。ハッシュは本文について、ほかの検査は JSON の値について行い、この定義は両者の関係を確かめない（製品は同じ本文を読んだ JSON の値を渡す。それはこの定義の外のこと）。" := Verify.Saved.read hash text j
reading_phrase vvSavedLineFeeds (s : String) : "{s}の改行 CR LF を LF にそろえた文字列" := Verify.Saved.lineFeeds s
reading_phrase vvSavedFeeds (cs : List Char) : "文字の並び{cs}の CR LF を LF にした並び" := Verify.Saved.feeds cs
reading_noun vvSavedConditionOrder : "検証の 13 個の条件の決まった並び"
  note "どの報告も、検証の条件をこの順に並べる。" := Verify.Saved.conditionOrder
reading_phrase vvSavedSummaryIn (j : Adapter.Json) : "{j}が述べる報告の要約（読めなければ値なし）" := Verify.Saved.summaryIn j
reading_phrase vvSavedConditionsClosed (j : Adapter.Json) : "{j}が述べる条件は、検証の条件の決まった並びのとおりであると判定される"
  note "欠け、重複、追加、順の違いが無いこと。" := Verify.Saved.conditionsClosed j = true
reading_phrase vvSavedConditionsClosedValue (j : Adapter.Json) : "{j}が述べる条件が検証の条件の決まった並びのとおりかの判定" := Verify.Saved.conditionsClosed j
reading_phrase vvSavedExpected (j : Adapter.Json) : "{j}の残りの内容から計算した、文書が持つべき項目の値（計算できなければ値なし）"
  note "成立したか、終了コード、理由、最初の行、出力の列の違い。要約と対象と契約から計算する。読み手への注意と信頼境界の文は入らない。" := Verify.Saved.expected j
reading_phrase vvSavedConsistent (j : Adapter.Json) : "{j}は、確かめる範囲で自分自身と矛盾しないと判定される"
  note "持つべき項目がどれも残りの内容から計算したとおりに書かれ、成立と書いた文書では命題が 1 つ以上あり、命題と正常実行がすべて証明済みで反例の一覧が空であること。読み手への注意と信頼境界の文がこの版のものと違うことは、矛盾に数えない。" := Verify.Saved.consistent j = true
reading_phrase vvSavedConsistentValue (j : Adapter.Json) : "{j}が自分自身と矛盾しないかの判定" := Verify.Saved.consistent j
reading_phrase vvSavedSameJson (a : Adapter.Json) (b : Adapter.Json) : "{a}と{b}が、オブジェクトの項目の順を除いて同じ書き方かの判定" := Verify.Saved.sameJson a b
reading_phrase vvSavedCanonical (j : Adapter.Json) : "{j}のオブジェクトの項目を、どの深さでも名前の順に並べ直した値" := Verify.Saved.canonical j
reading_phrase vvSavedRowsProvedValue (j : Adapter.Json) : "{j}に命題が少なくとも 1 つあり、命題と正常実行の各結果が証明済みで、反例の一覧が空であるかの判定"
  note "命題の一覧が無いか空なら偽。反例の一覧が書かれていなければ偽。" := Verify.Saved.rowsProved j
reading_noun vvSavedNotice : "保存結果の読み手への注意の文"
  note "保存結果は検証ではなく、検証の根拠にならず、誰が書いたかを示さず、機密でありうる内容を含むこと。" := Verify.Saved.notice

/-! ## The examples of the limit on rows the filter drops (`Flowtract.Verify.Example`) -/

/-! ## Round 2 (E5-C2) -/

reading_phrase vvCxDbAt (cx : Verify.Counterexample) (n : String) : "{cx}が表す入力データで名前{n}のテーブル（無ければ値なし）" := cx.db n
reading_noun obligationWord : "証明義務" note "Rust の項目が、Lean の参照定義と同じ値を計算する、または働きかけが許可の範囲内であるという義務。" := Obligations.Obligation
reading_phrase obligationId (o : Obligations.Obligation) : "{o}の識別子" := o.id
reading_noun obligationCatalog : "証明義務の一覧" := Obligations.catalog
reading_phrase stmtCli001 (f : Cli.Raw → Except Cli.UsageError Cli.Invocation) : "{f}はどの入力でもコマンドラインの構文解析の定義と同じ結果を返す" := Obligations.Stmt.CLI_001 f
reading_phrase stmtCli002 (f : Cli.Outcome → Nat) : "{f}はどの操作の結果にも、定義どおりの終了コードを返す" := Obligations.Stmt.CLI_002 f
reading_phrase stmtCli005 (f : Cli.Invocation → Cli.Limits) : "{f}はどの呼び出しにも、定義どおりの資源の上限を返す" := Obligations.Stmt.CLI_005 f
reading_phrase stmtCli006 (f : Checkers → Flowtract.Request → Cli.Outcome) : "{f}はどの検査器と依頼にも、定義が報告から作る検証の結果を返す" := Obligations.Stmt.CLI_006 f
reading_phrase stmtEffect002 {ι : Type} (f : Effects.Grant → ι → List Effects.Effect) : "{f}が行う働きかけは、どの許可の根拠と入力でも、どれも許されている" := Obligations.Stmt.EFFECT_002 f

end Flowtract.Words
