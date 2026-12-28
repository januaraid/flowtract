import Flowtract.Verify
import Flowtract.Words.Sql

/-!
# Flowtract.Words.Goals — words for the proof goals and what they are made of

A catalog of a user's project loads what the project imports, and not `Flowtract.Words`. The words the
goal of normal execution is read with are here, and `Flowtract.Spec`, which every requirement system
imports, imports them.
-/

namespace Flowtract.Words
open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core Flowtract.Pipeline

/-! ## The goals -/

reading_noun pipelineModelWords : "このパイプラインの形式モデル" note "最終テーブルのコンパイル済み SQL と、それが読む上流の SQL から、検証のたびに作る形式モデル。" := Verify.pipelineModel
reading_noun pipelineContractsWords : "このプロジェクトの契約の一覧" note "SQL が呼ぶ外部の処理について、プロジェクトが宣言した契約。宣言が無ければ空。" := Verify.pipelineContracts
reading_names Verify.runGoal : as => "前提の一覧"
reading_names Verify.postGoal : rd => "要件の文", as => "前提の一覧"
reading_names Verify.successGoal : as => "前提の一覧"
reading_names Verify.satGoal : as => "前提の一覧"
reading_phrase runGoalWords (m : Verify.Model) (all : List Core.Contract) (as : List AssumptionDef) :
    "契約{all}と前提{as}のもとで証明の対象になるどの実行でも、{m}の実行にはエラーが起こりえない"
  note "外部の処理は契約に従い、入力は宣言に合って前提をすべて満たし、件数などは INT64 に収まる。このとき実行は成功する。契約が許す外部の処理の失敗も、エラーに数える。" := Verify.runGoal m all as
reading_phrase postGoalWords (m : Verify.Model) (all : List Core.Contract) (rd : ReqDef) (as : List AssumptionDef) :
    "契約{all}と前提{as}のもとで証明の対象になるどの実行でも、{m}の実行が成功したときの出力は、{rd}の条件を満たす"
  note "外部の処理は契約に従い、入力は宣言に合って前提をすべて満たし、件数などは INT64 に収まる。" := Verify.postGoal m all rd as
reading_phrase successGoalWords (m : Verify.Model) (all : List Core.Contract) (rd : ReqDef) (as : List AssumptionDef) :
    "契約{all}と前提{as}のもとで証明の対象になるどの実行でも、{m}の実行にはエラーが起こりえない（{rd}の条件は問わない）" := Verify.successGoal m all rd as
reading_phrase satGoalWords (m : Verify.Model) (all : List Core.Contract) (as : List AssumptionDef) :
    "契約{all}と前提{as}をすべて満たす{m}の実行が、少なくとも 1 つある"
  note "契約、入力テーブルの宣言、前提、件数などが INT64 に収まることの全部を、同時に満たす実行。" := Verify.satGoal m all as

reading_noun contractWord : "外部の処理の契約"
  note "呼び出し先、引数と結果の型、結果の行数、同じ入力に同じ結果を返すかどうか、結果についての約束からなる。書いていない性質は使えない。" := Core.Contract
reading_phrase contractForm (c : Core.Contract) : "{c}の呼び出しの形" := c.form
reading_phrase contractConsts (c : Core.Contract) : "{c}の定数の引数の型" := c.consts
reading_phrase contractOptions (c : Core.Contract) : "{c}の定数の引数の名前" := c.options
reading_phrase contractInputs (c : Core.Contract) : "{c}の入力の列名" := c.inputs
reading_phrase contractPlacement (c : Core.Contract) : "{c}の新しい列の置き場所（書かれていなければ値なし）" := c.placement
reading_noun placementWord : "新しい列の置き場所" note "行ごとの表関数の結果で、新しい列が入力の表の列の前に来るか、後に来るか。" := Placement
reading_phrase contractEffect (c : Core.Contract) : "{c}がスクリプトの文について述べる効果（述べていなければ値なし）" := c.effect
reading_noun outsideEffectWord : "外部の処理の効果"
  note "スクリプトが呼び出す、中身の分からない処理がすること 1 つ。処理の名前か文、読むテーブル、結果の行き先からなる。" := Core.OutsideEffect
reading_noun givesWord : "結果の行き先" note "処理が行だけを変えるテーブルか、処理が作るか作り直すテーブルか、値を受け取る変数の順番。" := Gives
reading_phrase effectStatementWords (e : Core.OutsideEffect) : "{e}の処理の名前か文" := e.statement
reading_phrase effectReadsWords (e : Core.OutsideEffect) : "{e}の読むテーブル" := e.reads
reading_phrase effectGivesWords (e : Core.OutsideEffect) : "{e}の結果の行き先" := e.gives
reading_phrase effectIgnoresWords (e : Core.OutsideEffect) : "{e}が、結果に影響しないと述べる列" := e.ignores
reading_phrase effectMkWords (s : String) (r : List String) (g : Gives) (n : List (String × String)) : "処理：{s}、読むテーブル：{r}、結果の行き先：{g}、結果に影響しない列：{n}からなる効果" := Core.OutsideEffect.mk s r g n
reading_phrase givesTableWords (t : String) : "処理が行だけを変えるテーブル{t}" := Gives.table t
reading_phrase givesNewTableWords (t : String) : "処理が作るか作り直すテーブル{t}" := Gives.newTable t
reading_phrase givesNothingWords : "テーブルも変数も変えないこと" := Gives.nothing
reading_phrase givesResultWords (i : Nat) : "{i}番目（先頭が 0 番目）の変数" := Gives.result i
reading_phrase contractRows (c : Core.Contract) : "{c}の結果の行数の範囲" := c.rows
reading_phrase contractSame (c : Core.Contract) : "{c}の同じ引数の約束" := c.same
reading_phrase contractAllows (c : Core.Contract) (a : Core.Args) (t : Table) : "{c}の約束では、引数{a}に結果{t}を返しうる" := c.allows a t
reading_phrase contractFails (c : Core.Contract) (a : Core.Args) : "{c}の約束では、引数{a}で失敗しうる" := c.fails a
reading_phrase contractPermits (c : Core.Contract) (a : Core.Args) (o : Except Core.Err Table) : "{c}は、引数{a}への答え{o}を許す" := c.Permits a o
reading_phrase contractShape (c : Core.Contract) (a : Core.Args) (t : Table) : "引数{a}への結果{t}は、{c}の型と行数に合う" := c.Shape a t
reading_phrase contractRealizable (c : Core.Contract) : "{c}は、型の合うどの引数にも答えを 1 つは許す" note "同じ引数には同じ結果を返すと約束しているなら、同じとみなす引数のすべてに共通する答えがあること。" := c.Realizable
reading_phrase contractAlike (c : Core.Contract) (k : Core.Same) (a b : Core.Args) : "{c}の約束{k}では、引数{a}と引数{b}を同じとみなす" := c.Alike k a b
reading_noun sameWord : "結果同一の約束" note "約束の及ぶ範囲（1 つの文の中か、実行の全体か）と、同じかどうかを決める引数の列。" := Core.Same
reading_phrase sameScope (k : Core.Same) : "{k}の及ぶ範囲" := k.scope
reading_phrase sameColumns (k : Core.Same) : "{k}の判定の列の位置" := k.columns
reading_phrase sameMk (s : Scope) (c : Option (List Nat)) : "範囲：{s}、引数の列：{c}についての約束" := Same.mk s c
reading_phrase sameKey (k : Core.Same) (r : Row) : "{k}で比べる、{r}の列の値" := k.key r
reading_phrase scopeStatement : "1 つの文の中" := Scope.statement
reading_phrase scopeRun : "1 回の実行の全体" := Scope.run
reading_phrase scopeApart (n : String) : "実行の後に読むノード{n}の中と、それを除いた 1 回の実行の全体の、それぞれ" := Scope.apart n
reading_phrase rowCountMin (n : RowCount) : "{n}の最小の行数" := n.min
reading_phrase rowCountMax (n : RowCount) : "{n}の最大の行数（値なしなら上限は無い）" := n.max
reading_phrase rowCountHas (n : RowCount) (k : Nat) : "{k}行は、範囲{n}に入る" := n.has k
reading_phrase rowCountMk (a : Nat) (b : Option Nat) : "{a}行以上、上限は{b}" := RowCount.mk a b
reading_phrase clauseNever (a : Core.Args) : "引数{a}で失敗しうることは無い（どの引数でも偽）" := Clause.never a
reading_phrase clauseEachRow (p : Row → Prop) (a : Core.Args) (t : Table) : "引数{a}に対する結果{t}のどの行も、条件{p}を満たす" := Clause.eachRow p a t
reading_phrase clauseNotNull (i : Nat) (r : Row) : "{r}の位置{i}の値は NULL でない" := Clause.notNull i r
reading_phrase clauseFloatBetween (i : Nat) (lo hi : Float.Model) (r : Row) : "{r}の位置{i}の値は、NULL でなければ、{lo}以上{hi}以下である" note "NaN ではない。" := Clause.floatBetween i lo hi r
reading_phrase clauseIntBetween (i : Nat) (lo hi : Int) (r : Row) : "{r}の位置{i}の値は、NULL でなければ、{lo}以上{hi}以下である" := Clause.intBetween i lo hi r
reading_phrase clauseNoNullElement (i : Nat) (r : Row) : "{r}の位置{i}の値が配列なら、NULL の要素が無い" := Clause.noNullElement i r
reading_phrase clauseAnyNull (is : List Nat) (a : Core.Args) : "引数{a}の行のどれかに、位置{is}のどれかの値が NULL のものがある" := Clause.anyNull is a
reading_phrase clauseRowsPaired (ws : List Nat) (q b : Nat) (a : Core.Args) (t : Table) :
    "結果{t}のどの行も、引数{a}（列の数{ws}）の表{q}の行 1 つの全体を最初の列に、表{b}の行 1 つの全体を次の列に持つ" note "表の番号は 0 から数える。" := Clause.rowsPaired ws q b a t
reading_phrase clauseAtMostPerRow (ws : List Nat) (q k : Nat) (a : Core.Args) (t : Table) :
    "引数{a}（列の数{ws}）の表{q}の 1 行に対する結果{t}の行は、多くても{k}行である" note "同じ内容の行が表に 2 つ以上あれば、その数を掛けた数まで。" := Clause.atMostPerRow ws q k a t
reading_phrase clauseBoth (p p' : Core.Args → Table → Prop) (a : Core.Args) (t : Table) : "条項{p}と条項{p'}の両方が、引数{a}と結果{t}について成り立つ" := Clause.both p p' a t
reading_phrase argsTable (ws : List Nat) (i : Nat) (a : Core.Args) : "引数{a}（列の数{ws}）の表のうち、番号{i}のものの行" note "番号は 0 から数える。" := a.table ws i
reading_noun formWord : "外部の処理の呼び出しの形" note "スカラー関数、集計関数、ウィンドウ関数、行ごとの表関数、テーブル全体を受け取る表関数、2 つ以上のテーブルを受け取るか、どれも受け取らない表関数の別と、入力と結果の型。" := Form
reading_phrase formScalar (ts : List SqlType) (t : SqlType) : "引数の型が{ts}、結果の型が{t}のスカラー関数" := Form.scalar ts t
reading_phrase formAggregate (ts : List SqlType) (t : SqlType) : "引数の型が{ts}、結果の型が{t}の集計関数" := Form.aggregate ts t
reading_phrase formWindow (ts : List SqlType) (t : SqlType) : "引数の型が{ts}、結果の型が{t}のウィンドウ関数" := Form.window ts t
reading_phrase formRowwise (ts : List SqlType) (cs : List (String × SqlType)) : "入力の列の型が{ts}で、行ごとに列{cs}を加えた行を返す表関数" := Form.rowwise ts cs
reading_phrase formTable (ts : List SqlType) (cs : List (String × SqlType)) : "列の型が{ts}のテーブル全体から、列{cs}のテーブルを返す表関数" := Form.table ts cs
reading_phrase formTables (is : List (List SqlType)) (cs : List (String × SqlType)) : "列の型が{is}のテーブルのすべてから、列{cs}のテーブルを返す表関数" := Form.tables is cs
reading_phrase formOutput (f : Form) : "{f}の結果の行の型" := f.output
reading_phrase formOrdered (f : Form) : "{f}で、引数の行の順序が意味を持つかどうか" := f.ordered
reading_phrase runWorldConforms (w : RunWorld) (cs : List Core.Contract) :
    "{w}での外部の処理の答えは、どのノードでも契約{cs}が許すものである" := w.Conforms cs
reading_noun coreClosureWord : "形式モデルの閉包"
  note "ノードを依存の順に並べたもの。各ノードは、名前と、テーブルかビューとしての実行計画と、出力の列の型を持つ。" := Core.Closure
reading_noun sizeKindWord : "容量種類"
  note "件数（COUNT）、行番号（ROW_NUMBER など）、長さのどれか。INT64 に収まることが前提になる。" := SizeKind
reading_phrase closureSizes (c : Core.Closure) (t : String) : "{c}の対象{t}の計算に要る、容量の前提の種類の一覧" := c.sizes t
reading_phrase sizeFitsWords (E : RunWorld) (c : Core.Closure) (t : String) (db : Database) (st : Nat → Step) (k : SizeKind) :
    "閉包{c}の対象{t}を、世界{E}と選択{st}のもとで入力{db}に対して計算するときの大きさ（種類{k}）は、どれも INT64 に収まる" := Core.Closure.SizeFits E c t db st k

/-! ## The model of a run (`Flowtract.Verify`) -/

reading_phrase vvModelInputs (m : Verify.Model) : "{m}が宣言する外部入力テーブルの一覧"
  note "外部入力テーブルごとの、宣言されたスキーマ（列の名前、型、モードなど）。" := m.inputs
reading_phrase vvModelNodes (m : Verify.Model) : "{m}の依存閉包のノード一覧"
  note "依存の順に並べた、ノードの名前と、テーブルまたは論理ビューとしての定義の組。" := m.nodes
reading_phrase vvModelTarget (m : Verify.Model) : "{m}の対象の名前"
  note "検証の対象のテーブル、または論理ビューの名前。" := m.target
reading_phrase vvModelContracts (m : Verify.Model) : "{m}の閉包が呼ぶ相手の契約の一覧"
  note "契約の、値として読み取れる部分と、プロジェクトの契約の定数の中での位置。" := m.contracts
reading_phrase vvModelMk (t : String) (i : List Schema.Table) (c : List Translate.ContractDecl) (n : Closure) :
    "対象：{t}、外部入力テーブルの宣言：{i}、契約：{c}、ノード：{n}からなる形式モデル" := Verify.Model.mk t i c n
reading_phrase vvContractsOf (m : Verify.Model) (all : List GoogleSql.Core.Contract) : "{all}のうち、{m}の閉包が呼ぶ相手の契約" := m.contractsOf all
reading_phrase vvDecls (m : Verify.Model) (all : List GoogleSql.Core.Contract) : "{m}の入力テーブルの列の型と、{all}のうち閉包が呼ぶ相手の契約からなる宣言" := m.decls all
reading_phrase vvRequired (m : Verify.Model) (n : String) : "{m}の入力テーブル{n}の、REQUIRED と宣言された列の位置" := m.required n
reading_phrase vvRequiredFn (m : Verify.Model) : "{m}の入力テーブルごとの、REQUIRED と宣言された列の位置" := m.required
reading_phrase vvDescribes (m : Verify.Model) (all : List GoogleSql.Core.Contract) : "{m}に載るどの契約も、{all}の中の、対応する契約と同じ内容である" := m.Describes all
reading_phrase vvModelRun (m : Verify.Model) (E : RunWorld) (db : Database) (st : Nat → Step) :
    "世界{E}と選択{st}のもとで、入力{db}に対して{m}を実行した結果"
  note "できあがった対象の行、成功したかどうか、起こりうるエラーの 3 つ。選択は、行の並び方、同順位の扱い、早く計算する箇所など、エンジンに任されていることを決める。" := m.run E db st
reading_phrase vvRuns (m : Verify.Model) (all : List GoogleSql.Core.Contract) (as : List AssumptionDef) (E : RunWorld) (db : Database) (st : Nat → Step) :
    "世界{E}、入力{db}、選択{st}による{m}の実行は、契約{all}と前提{as}のもとで証明の対象になる"
  note "外部の処理が契約に従い、入力が宣言に合って前提をすべて満たし、数えた行数などが INT64 に収まり、現在の日付や時刻を使う文が 2000 年から 2099 年まで（UTC）に始まる実行。" := Verify.Runs m all as E db st
reading_phrase vvAdmissible (c : RunMoment) (m : Verify.Model) (as : List AssumptionDef) (db : Database) : "{db}は、{m}の入力テーブルの宣言に合い、{c}を実行の時点として、前提{as}をすべて満たす" := @Verify.Admissible c m as db
reading_phrase vvInputsConform (m : Verify.Model) (db : Database) : "{db}は、{m}のどの入力テーブルの宣言にも合う" := Verify.inputsConform m db
reading_phrase vvSatShown (m : Verify.Model) (all : List GoogleSql.Core.Contract) (as : List AssumptionDef) (k : Verify.WitnessRows) :
    "契約{all}と前提{as}は{m}で同時に満たせて、入力テーブルの行については{k}" := Verify.satShown m all as k
reading_phrase vvAssumeOf (m : Verify.Model) (as : List AssumptionDef) : "入力が{m}の宣言に合い、前提{as}をすべて満たすという条件"
  note "現在の日付や時刻を使う文があれば、それが 2000 年から 2099 年まで（UTC）に始まることも含む。" := Verify.assumeOf m as
reading_phrase vvPostOf (rd : ReqDef) (n : String) : "ノード{n}の文を始める時点を実行の時点として、対象が{rd}の条件を満たすという条件" := Verify.postOf rd n
reading_phrase vvMoment (m : Verify.Model) (E : RunWorld) : "世界{E}で{m}の対象を作る文を始める時点" note "ビューなら、それを読む文を始める時点。" := m.moment E
reading_noun vvWitnessRows : "両立の証明が、入力テーブルの行について述べていること" := Verify.WitnessRows

end Flowtract.Words
