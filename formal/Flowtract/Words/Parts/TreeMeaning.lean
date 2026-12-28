import Flowtract.Words.Trees
import Flowtract.GoogleSql.Tree.Stages
import Flowtract.GoogleSql.Tree.Support
import Flowtract.Obligation
import Flowtract.Translate.Faithful

/-!
# Words for the meaning of the resolved trees, the table of supported functions and the scripts

What `Flowtract.Words.Trees` and `Flowtract.Words.Conversion` leave without words. Each entry was written after
reading its definition. Definitions that occur in proofs only have none.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words


/-! ## Values as the analyzer writes them (`GoogleSql.Tree.Syntax`, `GoogleSql.Tree.Sem`) -/

reading_noun tgEncodedWord : "解析器の書き方の値"
  note "NUMERIC、BYTES、TIMESTAMP などの値を、解析器が自分の書き方で表したもの。どの項目に書かれていたかと、書かれていたとおりの中身を持つ。" := Tree.Encoded
reading_phrase tgEncodedMk (f : String) (v : Proto.Val) : "項目{f}に中身{v}として書かれた、解析器の書き方の値" := Tree.Encoded.mk f v
reading_phrase tgEncodedField (e : Tree.Encoded) : "{e}の書かれた項目" := e.field
reading_phrase tgEncodedValue (e : Tree.Encoded) : "{e}の書かれたとおりの中身" := e.value
reading_phrase tgEncodedDatum (e : Tree.Encoded) : "{e}が表す SQL の値（書き方に合わなければ値なし）"
  note "GEOGRAPHY は、中身の決まりを定めていないので、いつも値なしになる。1 マイクロ秒より細かい時刻も値なしになる。INTERVAL は、ナノ秒まで読む。" := e.datum?
reading_phrase tgLittleEndian (bs : List UInt8) : "バイト列{bs}を、下の桁から順に並んだ 0 以上の整数として読んだ値" := Tree.littleEndian bs
reading_phrase tgSignedLittleEndian (bs : List UInt8) : "バイト列{bs}を、下の桁から順に並んだ、2 の補数による符号付きの整数として読んだ値" := Tree.signedLittleEndian bs
reading_phrase tgPackedSeconds (n : Nat) : "数{n}に詰められた時・分・秒が表す、0 時からの秒数（時刻として正しくなければ値なし）"
  note "下のビットから、秒が 6 ビット、分が 6 ビット、時が 5 ビット。それより上のビットは見ない。" := Tree.packedSeconds n
reading_phrase tgMicrosOfNanos (n : Int) : "ナノ秒の数{n}を、マイクロ秒に直した数（0 以上 1 秒未満でない数と、1000 で割り切れない数では値なし）" := Tree.microsOfNanos n
reading_phrase tgIntField (fs : List (String × List Proto.Val)) (f : String) : "項目の一覧{fs}にある、項目{f}の整数（項目が書かれていなければ 0、中身が整数 1 つでなければ値なし）" := Tree.intField fs f
reading_phrase tgLitBound (l : Tree.Lit) : "定数{l}を、RANGE 型の値の片方の端として読んだもの（端として読めなければ値なし）"
  note "NULL は、端が無いことを表す。DATE は日数、DATETIME と TIMESTAMP はマイクロ秒で表す。" := l.bound?

/-! ## What an aggregate function reads (`GoogleSql.Tree.Sem`) -/

reading_phrase tgWithoutNulls (n : String) (rows : List (List Value)) : "NULL の扱いの指定{n}に従って、引数の行{rows}から NULL の行を除いたもの"
  note "指定が IGNORE NULLS のときだけ、1 つ目の引数が NULL の行を除く。ほかの指定では何も除かない。" := Tree.withoutNulls n rows
reading_phrase tgKeysBefore (is : List Tree.OrderItem) (a b : List Value) : "並べ替えの項目{is}のもとで、キーの値の並び{a}は、{b}より必ず前に来る" := Tree.KeysBefore is a b
reading_phrase tgExtreme (kind : String) (k : Nat) (rows : List (List Value)) (r : List Value) :
    "行{r}の位置{k}の値は NULL でなく、行{rows}の同じ位置の値についての{kind}に等しい"
  note "位置は 0 から数える。MAX か MIN についての条件。どれかの行のその位置の値が NaN なら、成り立たない。NULL は比べる相手に入れない。" := Tree.Extreme kind k rows r
reading_phrase tgChosenRows (h : Option String) (k : Nat) (rows : List (List Value)) : "行{rows}のうち、位置{k}の値が指定{h}に合うもの（指定が無ければ全部）"
  note "位置は 0 から数える。HAVING MAX と HAVING MIN では、値が最大、最小の行。PIVOT の意味を述べるときの指定 WHERE では、値が TRUE の行。" := Tree.chosenRows h k rows

/-! ## Window frames (`GoogleSql.Tree.Sem`) -/

reading_phrase tgOffsetOf (r : Bool) (is : List Tree.OrderItem) (e : Tree.Expr) : "順序{is}のもとで、窓の範囲の端に書かれた式{e}が表す距離（RANGE か：{r}、意味を持たない書き方なら値なし）"
  note "ROWS では、0 以上の INT64 の定数で、行の数。RANGE では、ただ 1 つの並べ替えのキーと同じ型の、0 以上の数の定数。FLOAT64 では、2 の 970 乗より小さいものに限る。NUMERIC は 10 の 9 乗倍、BIGNUMERIC は 10 の 38 乗倍した整数、FLOAT64 は 64 ビットの表現で持つ。" := Tree.offsetOf r is e
reading_phrase tgBoundOf (s r : Bool) (is : List Tree.OrderItem) (b : Tree.Bound) : "順序{is}のもとで、書き方{b}が表す窓の範囲の端（始まりの端か：{s}、RANGE か：{r}、意味を持たなければ値なし）" := Tree.boundOf s r is b
reading_phrase tgBeyond (o : Tree.Asn) (is : List Tree.OrderItem) (p : List Tree.Asn) (s : Bool) (k : Int) (i j : Nat) :
    "外側の行{o}と順序{is}のもとで、並んだ区画{p}の{j}番目の行のキーは、{i}番目の行のキーを{k}だけ進めた端の外側にある（始まりの端か：{s}）"
  note "番号は 0 から数える。外側とは、始まりの端ではそれより前、終わりの端ではそれより後ろ。進める向きは順序の先の方で、負の数では戻す。NULL のキーは、進めても NULL のまま。並べ替えの項目が 1 つでなければ、成り立たない。" := Tree.Beyond o is p s k i j
reading_phrase tgFrameRead (is : List Tree.OrderItem) (b : Option (String × Tree.Bound × Tree.Bound)) (f : Option Core.Frame) :
    "順序{is}のもとで、窓の範囲の指定{b}は、範囲{f}と読める" note "指定が無ければ、範囲も値なしになる。意味を持たない書き方は、どの範囲とも読めない。" := Tree.FrameRead is b f

/-! ## Pipelines of trees (`GoogleSql.Tree.Stages`) -/

reading_noun tgStageWord : "解析木のノードの処理"
  note "1 つの問い合わせで作り直すテーブルか論理ビュー、マテリアライズドビュー、複数の文で作り直すテーブル、実行の前の状態に応じて処理が変わるテーブルのどれか。" := Tree.Stage
reading_phrase tgStageSingle (v : Bool) (s : Tree.Stmt) : "1 つの問い合わせ{s}で作り直す処理（論理ビューか：{v}）" := Tree.Stage.single v s
reading_phrase tgStageScript (s : List Tree.Node) (outs : List (String × String)) :
    "文の並び{s}を順に実行する処理（後のノードが読めるテーブルの名前と、最後の内容の名前：{outs}）"
  note "後のノードが読めるテーブルが無ければ、文が成功することだけに意味がある。" := Tree.Stage.script s outs
reading_phrase tgReadsOf (x : Core.Stage) : "処理{x}の、作成と全件更新の文が、それまでの文の作っていないテーブルとして読む名前" note "更新の処理が読む名前は含まない。" := Core.Stages.readsOf x
reading_phrase tgStageOwn (n : String) (x : Tree.Stage) : "ノード{n}の処理{x}が作る、ノードの名前のテーブルかビューが、文の並びの中で持つ名前（作らなければ値なし）" := x.own? n
reading_phrase tgStageUpdate (c u : List Tree.Node) (r : Option (List Tree.Node)) :
    "実行の前の状態に応じて変わる処理（テーブルが無いとき：{c}、あるとき：{u}、全件更新のとき：{r}）"
  note "全件更新が許されていなければ、その処理は値なしになる。" := Tree.Stage.update c u r
reading_noun tgStagesWord : "解析木のパイプライン" note "ノードの名前と、解析木で書いた処理の組を、依存の順に並べたもの。" := Tree.Stages
reading_phrase tgStageNodes (n : String) (b : Core.Branch) (x : Tree.Stage) : "場合{b}に、ノード{n}の処理{x}が実行する文の並び"
  note "場合とは、実行の前にテーブルがあるかと、全件更新が求められているか。全件更新が許されていなければ、求められても、求められていないときと同じ文を実行する。" := x.nodes n b
reading_phrase tgStagesNodes (es : Tree.Stages) (p : String → Core.Branch) : "ノードごとの場合が{p}のときに、{es}が実行する文の並び"
  note "場合とは、実行の前にテーブルがあるかと、全件更新が求められているか。" := es.nodes p
reading_phrase tgStageMade (n : String) (x : Tree.Stage) : "ノード{n}の処理{x}が作るテーブルとビューの名前の一覧" := x.made n
reading_phrase tgStageNames (n : String) (x : Tree.Stage) : "ノード{n}の処理{x}が使う名前の一覧（実行の前の状態の名前を含む）" := x.names n
reading_phrase tgStagesMade (es : Tree.Stages) : "{es}のどれかのノードが作るテーブルとビューの名前の一覧" := es.made
reading_phrase tgStagesNames (es : Tree.Stages) : "{es}のどれかのノードが使う名前の一覧（実行の前の状態の名前を含む）" := es.names
reading_phrase tgStageIsView (x : Tree.Stage) : "{x}が論理ビューのものかどうか" := x.isView
reading_phrase tgStageIsUpdate (x : Tree.Stage) : "{x}が、実行の前の状態に応じて変わるものかどうか" := x.isUpdate
reading_phrase tgStagesStateNames (es : Tree.Stages) : "{es}のうち、実行の前の状態に応じて処理が変わるノードの名前の一覧" := es.stateNames
reading_phrase tgStagesFinal (es : Tree.Stages) (n : String) : "{es}のノード{n}の結果が、文の並びの中で持つ名前"
  note "実行の前の状態に応じて処理が変わるノードでは、もとの名前は実行の前の状態を指し、結果は別の名前を持つ。ほかのノードでは、もとの名前のまま。" := es.final n
reading_noun tgConvertedWord : "解析木のノードの変換結果" note "名前、出力の列の名前と型、形式モデルでの処理。" := Tree.Converted
reading_phrase tgConvertedMk (n : String) (cs : List (String × SqlType)) (outs : List (String × List (String × SqlType))) (s : Core.Stage) :
    "名前：{n}、出力の列：{cs}、後のノードが読める名前と列：{outs}、形式モデルでの処理：{s}からなる、ノードの変換結果" := Tree.Converted.mk n cs outs s
reading_phrase tgConvertedName (x : Tree.Converted) : "{x}がどのノードのものかを表す名前" := x.name
reading_phrase tgConvertedCols (x : Tree.Converted) : "{x}の、出力の列の名前と型" := x.cols
reading_phrase tgConvertedOuts (x : Tree.Converted) : "{x}の、後のノードが読める名前と、その列の名前と型" := x.outs
reading_phrase tgDeclsGrow (d : Tree.Decls) (outs : List (String × List (String × SqlType))) : "{d}に、名前と列の組{outs}のテーブルを順に加えた宣言" := d.grow outs
reading_phrase tgGrowTables (C : Core.Decls) (outs : List (String × List (String × SqlType))) :
    "形式モデルの宣言{C}に、名前と列の組{outs}のテーブルを、列の型だけにして順に加えた宣言" := Tree.growTables C outs
reading_phrase tgConvertedStage (x : Tree.Converted) : "{x}の、形式モデルでの処理" := x.stage
reading_phrase tgConvertedTypes (x : Tree.Converted) : "{x}の、出力の列の型の並び" := x.types
reading_phrase tgConvertedHasState (x : Tree.Converted) : "{x}が、実行の前の状態に応じて処理が変わるノードのものかどうか" := x.hasState
reading_phrase tgStagesConv (d : Tree.Decls) (es : Tree.Stages) (t : String) : "{d}のもとで、対象が{t}の{es}を、ノードごとに変換した結果（変換できなければ断る理由）" := es.conv d t
reading_phrase tgStagesOf (cs : List Tree.Converted) : "ノードの変換結果{cs}からなる、形式モデルのパイプライン" := Tree.stagesOf cs
reading_phrase tgCaseDecls (d : Tree.Decls) (cs : List Tree.Converted) (p : String → Core.Branch) :
    "{d}に、ノードごとの場合が{p}のときに実行の前からある、{cs}のテーブルを加えた宣言"
  note "加えるのは、実行の前の状態に応じて処理が変わるノードのテーブルだけ。列は、そのノードの出力の列。" := Tree.caseDecls d cs p

/-! ## Which functions are meant by which name (`GoogleSql.Tree.Table`, `GoogleSql.Tree.Syntax`) -/

reading_phrase tgSumOf (t : SqlType) : "結果の型が{t}の SUM の意味（定めていなければ値なし）" := Tree.sumOf t
reading_phrase tgAvgOf (t : SqlType) : "結果の型が{t}の AVG の意味（定めていなければ値なし）" := Tree.avgOf t
reading_phrase tgExtremeOf (m : Bool) (t : SqlType) : "結果の型が{t}の、最大値か最小値を求める集計の意味（最大値か：{m}）" := Tree.extremeOf m t
reading_phrase tgTextJoinOf (t : SqlType) : "結果の型が{t}の STRING_AGG の意味（定めていなければ値なし）" := Tree.textJoinOf t
reading_phrase tgFreshNames : "呼び出すたびに新しい値を返す関数の、解析器での名前と意味の組の一覧" := Tree.freshNames
reading_phrase tgGroupKeyName : "まとめのキーに Flowtract が付け加える関数の名前"
  note "FLOAT64 や配列のように、等しいとされる値どうしが同じ値とは限らない型のキーを、組を表す文字列に変える。SQL の文には現れない。" := Tree.groupKeyName
reading_phrase tgSqlNames : "意味を定めた関数のうち、SQL の文に現れうるものの、解析器での名前の一覧"
  note "AND、IF、CASE のように引数をすべては評価しない関数は、別の一覧にあり、含まない。" := Tree.sqlNames

/-! ## The table of supported functions (`GoogleSql.Tree.Support`) -/

reading_phrase tgPlainTy (t : SqlType) : "値のモデルの型{t}に当たる、解析器の型" := Tree.plainTy t
reading_phrase tgPlainTys (fs : List (String × SqlType)) : "STRUCT の欄{fs}の型を、どれも解析器の型にしたもの" := Tree.plainTys fs
reading_phrase tgWholeBounds : "区画の全体を表す、窓の範囲の書き方" := Tree.wholeBounds
reading_phrase tgAggType (a : AggFn) (d : Bool) (ts : List SqlType) : "契約の無い宣言のもとで、引数の型が{ts}であるときの集計関数{a}の結果の型（DISTINCT の指定：{d}、受け付けない組なら値なし）" := Tree.aggType a d ts
reading_phrase tgWinType (n : String) (s : SqlType) (f d : Bool) (ts : List SqlType) :
    "解析器での名前が{n}、解析器の答えた型が{s}である窓関数の、引数の型が{ts}であるときの結果の型（範囲を取るか：{f}、DISTINCT の指定：{d}、受け付けない組なら値なし）" := Tree.winType n s f d ts
reading_phrase tgBasicTypes : "引数が 3 つか 4 つの呼び出しを総当たりで調べるときに、対応表が使う型の一覧" := Tree.basicTypes
reading_phrase tgGroupOnly (n : String) : "解析器での名前が{n}の関数が、DISTINCT も OVER も取らない集約関数かどうか" := Tree.groupOnly n
reading_phrase tgFnForms (f : Core.Fn) : "関数{f}の定義に挙げてある、引数の型の並びの一覧（挙げていなければ値なし）" := Tree.fnForms? f
reading_phrase tgNumberTypes : "個数や重みのような引数について、対応表が調べる数の型の一覧" note "INT64、NUMERIC、BIGNUMERIC、FLOAT64。" := Tree.numberTypes
reading_phrase tgCallForms : "集約関数と窓関数について、対応表が調べる引数の型の並びの一覧" := Tree.callForms
reading_phrase tgCallFormForms (x : Tree.CallForm) : "{x}を SQL で呼ぶときの、引数の型の並びの一覧（挙げていなければ値なし）"
  note "現在の時刻を受け取る関数では、SQL に書かないその引数を除く。" := x.forms?
reading_phrase tgOpForms (o : Tree.Op) : "行ごとの関数の意味{o}について挙げてある、引数の型の並びの一覧（挙げていなければ値なし）" := o.forms?
reading_phrase tgFormsOf (n : String) (u : Tree.Use) : "解析器での名前が{n}の関数の、使い方{u}について挙げてある、引数の型の並びの一覧（挙げていなければ値なし）" := Tree.formsOf n u
reading_phrase tgResultsOf (n : String) : "解析器での名前が{n}の関数について、対応表が調べる結果の型の一覧" := Tree.resultsOf n

/-! ## What a premise says of the presence of tables (`Flowtract.Obligation`) -/

reading_noun tgPresenceWord : "テーブルの有無の扱い" note "前提が、対象のテーブルの有無について何を述べるか。" := Flowtract.Presence
reading_noun tgPresenceThere : "対象のどのテーブルもあることの要求" := Flowtract.Presence.there
reading_noun tgPresenceIfThere : "対象のどのテーブルもあるときに限った要求" note "対象のテーブルが 1 つでも無ければ、前提は何も求めない。" := Flowtract.Presence.ifThere
reading_noun tgPresenceEither : "テーブルの有無の不問" note "前提は、テーブルの有無について何も述べない。" := Flowtract.Presence.either
reading_phrase tgPremisePresence (d : Flowtract.Premise) : "{d}での、対象のテーブルの有無の扱い" := d.presence

/-! ## The result of the translation (`Translate.Delivered`, `Translate.Faithful`) -/

reading_phrase tgStateSchemaStatement (t : Schema.Table) : "実行の前にテーブルがあれば宣言{t}のとおりの列を持つ、という外部で確認する前提の文" := Translate.stateSchemaStatement t
reading_phrase tgCoreNodeStage (n : Translate.CoreNode) : "{n}を変換した、形式モデルでの処理" := n.stage
reading_phrase tgCoreNodeSource (n : Translate.CoreNode) : "{n}の、変換のもとになった解析木での処理" := n.source
reading_phrase tgCoreNodeHasState (n : Translate.CoreNode) : "{n}が、実行の前の状態に応じて処理が変わるノードかどうか" := n.hasState
reading_phrase tgDeliveredStages (d : Translate.Delivered) : "{d}のうち証明の対象になる、形式モデルのパイプライン" := d.stages
reading_phrase tgDeliveredStates (d : Translate.Delivered) : "{d}で、実行の前の状態に応じて処理が変わるテーブルに期待する、スキーマの一覧"
  note "列は、そのノードの出力の列。実際のテーブルがこのとおりであることは、外部で確認する。" := d.states
reading_phrase tgDeliveredPresent (d : Translate.Delivered) (p : String → Core.Branch) : "ノードごとの場合が{p}のときに、{d}のノードのテーブルのうち実行の前からあるものの宣言の一覧"
  note "実行の前の状態に応じて処理が変わるノードのテーブルだけを挙げる。毎回作り直すテーブルは含まない。" := d.present p
reading_phrase tgDeliveredContractsOf (d : Translate.Delivered) (all : List Core.Contract) : "契約の定数{all}のうち、{d}の閉包が呼ぶ相手の契約" := d.contractsOf all
reading_phrase tgDeliveredOnlyViews (d : Translate.Delivered) : "{d}の閉包が、論理ビューだけからなるかどうか" := d.onlyViews
reading_phrase tgDeliveredDeclsAt (d : Translate.Delivered) (all : List Core.Contract) (p : String → Core.Branch) :
    "ノードごとの場合が{p}のときに{d}の SQL から見えるテーブルの列の型と、契約の定数{all}のうち使うものとからなる宣言"
  note "見えるテーブルは、外部の入力テーブルと、実行の前からあるテーブル。" := d.declsAt all p
reading_phrase tgDeliveredEv {U : Type} (d : Translate.Delivered) (cs : List Translate.ContractDecl) (p : String → Core.Branch) (E : RunWorld) (F : Translate.FullTables U)
    (r : Except Core.Err Table) :
    "契約{cs}、{E}、ノードごとの場合{p}のもとで、入力{F}に対して{d}の SQL を解析木の意味のとおり順に実行した結果として、対象について{r}が許される" := d.Ev cs p E F r

/-! ## The judgement of the translation (`Translate.Phases`) -/

reading_phrase tgRequestLimit : "1 回の変換が解析器に求める答えの数の上限" note "100 万。" := Translate.requestLimit
reading_phrase tgQueryOnly (n : Adapter.RawNode) : "{n}の実行が、クエリの結果を作ることだけからなるかどうか"
  note "増分更新でなく、前後に実行する SQL も、強制される列の契約も、ほかの要素がそのテーブルに宣言するキーも、最初に確かめるキー（読むだけのテーブルの、パイプラインの作るテーブルを指す外部キー）も無いこと。" := Translate.queryOnly n

/-! ## Reading the statements of a script (`Translate.Scripts`) -/

reading_phrase tgPathName (p : Adapter.RunPath) : "実行の種類{p}を、解析器への要求の名前に書く語" := Translate.pathName p
reading_phrase tgParseId (n p : String) (j : Nat) : "ノード{n}の実行の種類{p}の、{j}番目のジョブの構文木を求める要求の名前" note "番号は 0 から数える。" := Translate.parseId n p j
reading_phrase tgStatementId (n p : String) (j k : Nat) : "ノード{n}の実行の種類{p}の、{j}番目のジョブの{k}番目の文の解析を求める要求の名前" note "番号は 0 から数える。" := Translate.statementId n p j k
reading_noun tgDeskWord : "スクリプトの読み取りの材料"
  note "解析器の答えの読み方、これまでの答え、依存先のテーブルの宣言、契約、ノードの名前、実行の種類。" := Translate.Desk
reading_phrase tgDeskDs (t : Translate.Desk) : "{t}の、メッセージの型の表" := t.ds
reading_phrase tgDeskResponses (t : Translate.Desk) : "{t}の、解析器のこれまでの答え" := t.responses
reading_phrase tgDeskTables (t : Translate.Desk) : "{t}の、依存先のテーブルの宣言" := t.tables
reading_phrase tgDeskContracts (t : Translate.Desk) : "{t}の、プロジェクトの契約" := t.contracts
reading_phrase tgDeskEnv (t : Translate.Desk) : "{t}の、解析木の読み取りの設定" := t.env
reading_phrase tgDeskNode (t : Translate.Desk) : "{t}の、読むスクリプトのノードの名前" := t.node
reading_phrase tgDeskPath (t : Translate.Desk) : "{t}の、実行の種類" := t.path
reading_phrase tgDeskParse (t : Translate.Desk) (j : Nat) (s : String) : "{t}から作る、{j}番目のジョブの文字列{s}の構文木を求める要求（作れなければ止まる理由）" note "番号は 0 から数える。" := t.parse j s
reading_phrase tgDeskStatement (t : Translate.Desk) (j k : Nat) (s : Tree.Scope) (it : Tree.Script.Item) :
    "{t}から作る、{j}番目のジョブの{k}番目の文{it}の解析を求める要求（文の前に見えるもの：{s}、作れなければ止まる理由）" note "番号は 0 から数える。" := t.statement j k s it
reading_noun tgReplayWord : "スクリプトの読み取りの結果" note "まだ要る要求の一覧か、読み終えた文の一覧。" := Translate.Replay
reading_phrase tgReplayWait (rs : List Translate.Request) : "スクリプトを読み終えるには、要求{rs}への答えがまだ要るという結果" := Translate.Replay.wait rs
reading_phrase tgReplayRead (cs : List Tree.Command) (s : Tree.Scope) (ex : List (Translate.Request × ByteArray × List (String × String))) :
    "スクリプトを読み終えた結果（読んだ文：{cs}、最後の文の後に見えるもの：{s}、使った要求と答え：{ex}）" := Translate.Replay.read cs s ex
reading_phrase tgDeskJobs (t : Translate.Desk) (j : Nat) (s : Tree.Scope) (texts : List String) :
    "{t}によって、{j}番目からのジョブの文字列{texts}を順に読んだ結果（最初の文の前に見えるもの：{s}、読めなければ止まる理由）" note "番号は 0 から数える。" := t.jobs j s texts
reading_phrase tgItems (t : Translate.Desk) (j k : Nat) (s : Tree.Scope) (its : List Tree.Script.Item) (cs : List Tree.Command) (u : Tree.Scope) :
    "{cs}は、{t}のもとで、{j}番目のジョブの{k}番目からの文{its}を、それぞれの解析の答えから順に読んだものである（見えるものは、最初の文の前が{s}、最後の文の後が{u}）"
  note "番号は 0 から数える。見えるものとは、読み書きできるテーブルや変数など。" := Translate.Items t j k s its cs u
reading_phrase tgJobs (t : Translate.Desk) (j : Nat) (s : Tree.Scope) (texts : List String) (cs : List Tree.Command) (u : Tree.Scope) :
    "{cs}は、{t}のもとで、{j}番目からのジョブの文字列{texts}を文に切り、それぞれの解析の答えから順に読んだものである（見えるものは、最初の文の前が{s}、最後の文の後が{u}）"
  note "番号は 0 から数える。見えるものとは、読み書きできるテーブルや変数など。" := Translate.Jobs t j s texts cs u

end Flowtract.Words
