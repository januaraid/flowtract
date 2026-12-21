import Flowtract.Words.Engine
import Flowtract.GoogleSql.Lowering
import Flowtract.GoogleSql.Typing
import Flowtract.GoogleSql.CoreSem
import Flowtract.GoogleSql.Examples
import Flowtract.Pipeline.Inline
import Flowtract.GoogleSql.Analyzer.Request
import Flowtract.Adapter.Read
import Flowtract.Adapter.Dataform
import Flowtract.Translate.Sound
import Flowtract.Proto.Faithful
import Flowtract.Proto.WireSound
import Flowtract.Schema.Import
import Flowtract.Schema.Nested
import Flowtract.GoogleSql.Resolved.Examples
import Flowtract.GoogleSql.Resolved.Read
import Flowtract.Translate

/-!
# Flowtract.Words.EngineMore — more words for the definitions of the verification engine

The second part of `Flowtract.Words.Engine`: the names that the readings of the propositions
listed under requirements still showed as Lean names after the first round. Each entry was
written after reading its definition, as in `Flowtract.Words.Engine`; the words say what the
definition means as far as a reader needs it to follow a sentence.
-/

namespace Flowtract.Words

open Flowtract Flowtract.GoogleSql Flowtract.Pipeline

/-! ## The SQL model: functions, signatures, the registry -/

reading_noun fnIdWord : "関数名" := FnId
reading_phrase ctxNow (c : Ctx) : "{c}の現在時刻" := c.currentTimestamp
reading_phrase ctxZone (c : Ctx) : "{c}の既定のタイムゾーン" := c.timeZone
reading_phrase ctxUser (c : Ctx) : "{c}の実行ユーザー" := c.sessionUser
reading_phrase ctxParams (c : Ctx) : "{c}のクエリのパラメータ" := c.params
reading_phrase ctxMk (now : Int) (tz user : String) (ps : String → Option Value) :
    "現在時刻：{now}、既定のタイムゾーン：{tz}、実行ユーザー：{user}、クエリのパラメータ：{ps}の実行環境" := Ctx.mk now tz user ps
reading_phrase fnSpecId (s : FnSpec) : "{s}の関数名" := s.id
reading_phrase registryMk (specs : List FnSpec) : "定義の一覧：{specs}からなる関数登録簿" := Registry.mk specs
reading_phrase registryFind (g : Registry) (f : FnId) : "{g}の中の、関数名が{f}のただ 1 つの定義（ただ 1 つに決まらなければ値なし）"
  note "同じ関数名で 2 つ以上の定義が登録されていれば、どれにも決めない。" := g.find f
reading_phrase fnSpecResolve (s : FnSpec) (o : Signature) :
    "{s}の中で{o}を受け持つただ 1 つのシグネチャの定義（ただ 1 つに決まらなければ値なし）"
  note "同じシグネチャを 2 つ以上の定義が受け持てば、どれにも決めない。" := s.resolve o
reading_phrase onlyOf {α : Type} (p : α → Bool) (l : List α) : "{l}のうち{p}が真になるただ 1 つの要素（ちょうど 1 つでなければ値なし）" := only? p l
reading_phrase sigParams (o : Signature) : "{o}の引数の型の並び" := o.params
reading_phrase sigRet (o : Signature) : "{o}の戻り値の型" := o.ret
reading_phrase sigBody (s : SigSpec) : "{s}の評価の規則" := s.body
reading_phrase sigCovers (s : SigSpec) (o : Signature) : "{s}が{o}を受け持つかどうか" := s.covers o
reading_phrase sigStatus (s : SigSpec) : "{s}の意味の形式化の度合い" := s.status
reading_phrase fnRefSafe (f : FnRef) : "{f}が SAFE. 付きかどうか" := f.safe
reading_phrase fnRefMk (f : FnId) (b : Bool) : "関数名{f}の参照（SAFE. 付きかどうかは{b}）" := FnRef.mk f b
reading_noun safeSpecWord : "SAFE. 版の定め"
  note "SAFE. 付きで呼んだときに NULL に変わるエラーの種類の一覧。ほかのエラーはエラーのまま残る。" := SafeSpec
reading_phrase safeCatches (sp : SafeSpec) : "{sp}で NULL に変わるエラーの種類の一覧" := sp.catches
reading_phrase safeRel (R : List Value → Res → Prop) (sp : SafeSpec) (vs : List Value) (res : Res) :
    "{res}は、{R}が引数の値{vs}に許す結果のどれかに{sp}を当てはめたものである"
  note "SAFE. 付きの呼び出しに許される結果。元の関数の結果が、捕まえるエラーなら NULL に、そうでなければそのまま。" := SafeRel R sp vs res
reading_noun fnSemWord : "決定性の区別つきの関数の意味"
  note "引数だけで決まる関数、実行時の文脈と引数で決まる関数、許される結果の関係、のどれか。" := FnSem
reading_phrase fnSemRel (s : FnSem) (c : Ctx) (vs : List Value) (res : Res) :
    "{res}は、{c}のもとで引数の値{vs}について{s}が許す結果である" := s.Rel c vs res
reading_phrase fnSemDeterminism (s : FnSem) : "{s}の決定性" := s.determinism
reading_phrase deterministicWord : "引数だけで決まること" := Determinism.deterministic
reading_phrase eagerLiftOf (R : List Value → Res → Prop) (rs : List Res) (res : Res) :
    "{res}は、引数を先に評価する呼び方で{R}を呼び、引数の結果が{rs}のときに許される結果である"
  note "引数がどれも値なら、その値について関係が許す結果。引数のどれかがエラーなら、そのエラー。" := eagerLift R rs res
reading_phrase okAllOf (vs : List Value) : "{vs}の各値を成功とした評価結果の並び" := okAll vs
reading_phrase fnBodyEager (sem : Signature → FnSem) : "引数を先に評価し、{sem}で意味を定める評価の規則" := FnBody.eager sem
reading_phrase fnBodyForm (rule : Signature → Ctx → List Res → Res → Prop) (f : Signature → List Value → Res) :
    "独自の規則{rule}による評価の規則（引数が失敗しなければ{f}を計算する）" := FnBody.form rule f
reading_phrase fnBodyRule (b : FnBody) (o : Signature) (c : Ctx) (rs : List Res) (res : Res) :
    "{res}は、{c}のもとで{b}を{o}で呼び、引数の結果が{rs}のときに許される結果である"
  note "集約関数には、スカラーの呼び出しとしての意味を定めていない（どの結果も許す）。" := b.Rule o c rs res
reading_phrase fnBodyScalar (b : FnBody) : "{b}がスカラー関数の規則かどうか" := b.isScalar
reading_phrase scalarConsistent (s : SigSpec) : "{s}は、スカラー関数の定義としての整合の条件を満たす"
  note "結果が結果の型を持つこと、型の合う呼び出しには必ず許される結果があること、NULL の扱いとエラーの宣言を守ること、など。" := s.ScalarConsistent
reading_phrase exactFnOf (s : SigSpec) (o : Signature) : "{s}の、{o}についての決定的で決して失敗しない関数（無ければ値なし）" := s.exactFn o
reading_phrase resTyped (rs : List Res) (ts : List SqlType) : "{rs}のうち値である評価結果は、{ts}の同じ位置の型を持つ（並びの長さも等しい）" := ResTyped rs ts
reading_phrase argsTyped (vs : List Value) (ts : List SqlType) : "{vs}の各値は、{ts}の同じ位置の型を持つ（並びの長さも等しい）" := ArgsTyped vs ts
reading_phrase valueHasType (v : Value) (t : SqlType) : "{v}は型{t}を持つ"
  note "NULL はどの型も持つ。NULL でない値は、その中身の型を持つ（INT64 なら範囲内の整数）。" := v.HasType t
reading_phrase absSigWord : "ABS の INT64 のシグネチャ" := absSig
reading_phrase int64MinWord : "INT64 の最小値" := int64Min
reading_phrase intIntSig (ret : SqlType) : "INT64 の引数 2 つで結果が{ret}のシグネチャ" := intInt ret

/-! ## The support table -/

reading_phrase functionTableOf (g : Registry) : "{g}の、関数名ごとの対応状況の表" := g.functionTable
reading_phrase supportTableOf (g : Registry) : "{g}の、シグネチャごとの対応状況の表" := g.supportTable
reading_phrase sigSupport (fn : FnId) (s : SigSpec) : "関数{fn}の{s}から作った、対応状況の表の行" := SigSpec.support fn s
reading_noun supportRecordWord : "シグネチャ別の対応状況の表の行" := SupportRecord
reading_phrase safeRelOf (R : List Value → Res → Prop) (sp : SafeSpec) : "{R}に{sp}を当てはめた SAFE. 版の結果の関係" := SafeRel R sp
reading_phrase fnSemRelWith (s : FnSem) (c : Ctx) : "{c}のもとで{s}が許す結果の関係" := s.Rel c
reading_phrase recImplemented (r : SupportRecord) : "{r}の、製品がそのシグネチャを実装しているかどうか" := r.implemented
reading_phrase recShown (r : SupportRecord) : "{r}を対応済みと示してよいかどうか"
  note "度合いが完全で、形式仕様があり、変換が証明済みで、製品が実装し、その実装が形式的に証明されているときだけ、よい。" := r.shownSupported
reading_phrase recAssurance (r : SupportRecord) : "{r}の、実装の正しさの確かめ方（無ければ値なし）" := r.implAssurance
reading_phrase recLevel (r : SupportRecord) : "{r}の対応の度合い" := r.level
reading_phrase recFormalSpec (r : SupportRecord) : "{r}の、形式仕様があるかどうか" := r.hasFormalSpec
reading_phrase recLowering (r : SupportRecord) : "{r}の、変換が証明済みかどうか" := r.loweringProved
reading_noun fnSupportWord : "関数名別の対応状況の表の行" := FnSupport
reading_phrase fnSupFn (r : FnSupport) : "{r}の関数名" := r.fn
reading_phrase fnSupLevel (r : FnSupport) : "{r}の、利用者に示す対応の度合い" := r.level
reading_phrase fnSupRegistered (r : FnSupport) : "{r}の、登録したシグネチャについての対応の度合い" := r.registered
reading_phrase fnSupCompleteness (r : FnSupport) : "{r}の、シグネチャの一覧が公式リファレンスの全部かどうかの状態" := r.completeness
reading_phrase fnSupImplemented (r : FnSupport) : "{r}の、製品がその関数のどのシグネチャも実装しているかどうか" := r.implemented
reading_phrase fnSupProved (r : FnSupport) : "{r}の、実装が全部形式的に証明されているかどうか" := r.implProved
reading_phrase fnSpecLevel (s : FnSpec) : "{s}について利用者に示す対応の度合い"
  note "シグネチャの一覧が全部だと申告され、その申告がレビュー済みで、どのシグネチャの意味も完全なときだけ「完全」。" := s.level
reading_phrase fnSpecSignaturesComplete (s : FnSpec) : "{s}の、シグネチャの一覧が全部だという申告" := s.signaturesComplete
reading_phrase fnSpecReview (s : FnSpec) : "{s}の、全部だという申告のレビュー記録（無ければ値なし）" := s.completenessReview
reading_phrase fnSpecCompleteness (s : FnSpec) : "{s}の、シグネチャの一覧が全部かどうかの状態" := s.completeness
reading_phrase completenessReviewed (rec : String) : "全部だと申告され、レビュー記録{rec}でレビュー済みの状態" := Completeness.reviewed rec
reading_phrase completenessIncomplete : "全部だという申告の無い状態"
  note "公式リファレンスには、登録したもののほかにもシグネチャがあるという状態。" := Completeness.incomplete
reading_phrase completenessUnreviewed : "全部だと申告されたが未レビューの状態" := Completeness.declaredUnreviewed
reading_phrase assuranceProof : "形式的な証明" := Assurance.formalProof
reading_phrase semanticsFull : "意味が完全に形式化されていること" := SemanticsKind.full
reading_phrase supportPartial : "一部の範囲だけ意味が形式化されている" := SupportLevel.partialDomain

/-! ## Expressions and queries -/

reading_phrase exprCol (i : Nat) : "位置{i}（先頭が位置 0）の列の参照" := GoogleSql.Expr.col i
reading_phrase exprCall (f : FnRef) (sig : Signature) (args : List GoogleSql.Expr) : "{f}を{sig}で引数{args}に適用する式" := GoogleSql.Expr.call f sig args
reading_phrase exprConn (c : Conn) (a b : GoogleSql.Expr) : "{a}と{b}を{c}で結んだ式" := GoogleSql.Expr.conn c a b
reading_noun connWord : "ANDかORかの区別" := Conn
reading_phrase connAbsorbing (c : Conn) : "{c}が単独で決める真偽値（AND では FALSE、OR では TRUE）" := c.absorbing
reading_phrase connOut (c : Conn) (ra rb res : Res) : "{res}は、オペランドの評価結果{ra}と{rb}を{c}で結んだときに許される結果である"
  note "オペランドのエラーはそのまま出てよい。結果を単独で決める値のオペランドがあれば、その値になってよい。一方が NULL で他方がエラーなら NULL になってもよい。どちらも値なら 3 値論理で結ぶ。" := Conn.Out c ra rb res
reading_phrase exprSupported (g : Registry) (e : GoogleSql.Expr) : "{e}のどの関数呼び出しにも{g}に使える定義があるかどうか" := e.supported g
reading_phrase exprSupportedList (g : Registry) (es : List GoogleSql.Expr) : "{es}のどの式のどの関数呼び出しにも{g}に使える定義があるかどうか" := GoogleSql.Expr.supportedList g es
reading_phrase exprTypeOf (g : Registry) (s : GoogleSql.Schema) (e : GoogleSql.Expr) : "{g}のもとで列の型{s}に照らした{e}の型（型が付かなければ値なし）" := e.typeOf g s
reading_phrase exprTypesOf (g : Registry) (s : GoogleSql.Schema) (es : List GoogleSql.Expr) : "{g}のもとで列の型{s}に照らした{es}の型の並び（一部に型が付かなければ値なし）" := GoogleSql.Expr.typesOf g s es
reading_phrase exprCalls (e : GoogleSql.Expr) : "{e}の関数呼び出しの一覧（関数と解決済みのシグネチャの組）" := e.calls
reading_phrase queryCalls (q : Query) : "{q}の関数呼び出しの一覧（WHERE の条件と SELECT の式から集めたもの）" := q.calls
reading_phrase exprRuns (g : Registry) (c : Ctx) (r : Row) (es : List GoogleSql.Expr) : "{g}と{c}を使って{es}を{r}の上で位置ごとに計算した結果（一部を計算しなければ値なし）" := GoogleSql.Expr.runs g c r es
reading_phrase exprExact (g : Registry) (e : GoogleSql.Expr) : "{e}のどの関数呼び出しも、SAFE. 付きでなく、{g}の中に決定的で決して失敗しない定義を持つかどうか" := e.exact g
reading_phrase exprEvalX (g : Registry) (r : Row) (e : GoogleSql.Expr) : "{g}を使って{e}を{r}の上で計算した値（関数が登録簿に無いか厳密な定義を持たないか、行にその位置の列が無いか、計算がエラーになれば値なし）"
  note "SAFE. 付きかどうかは見ない。" := e.evalX g r
reading_phrase queryExactIn (g : Registry) (q : Query) (s : GoogleSql.Schema) : "{q}は、{g}のもとで、列の型が{s}のテーブルを読む厳密な断片のクエリである"
  note "ORDER BY と LIMIT が無く、WHERE の条件は BOOL 型で、どの式にも型が付き、どの関数呼び出しも SAFE. 付きでなく、決定的で決して失敗しない定義を持つ。" := q.ExactIn g s
reading_phrase queryOutSchema (g : Registry) (q : Query) (s : GoogleSql.Schema) : "{g}のもとで、列の型が{s}のテーブルを読む{q}の出力の列の型（選択リストに型が付かなければ値なし）"
  note "選択リストの式の型だけから求め、WHERE の条件の型は見ない。" := q.outSchema g s
reading_phrase queryFails (env : Env) (q : Query) (db : Database) (e : SqlError) : "{q}は、{env}のもとで{db}に対して、エラー{e}で失敗しうる"
  note "読むテーブルが無いか、どれかの行で WHERE の条件か SELECT の式がエラーになりうること。" := q.Fails env db e
reading_phrase queryRowSem (env : Env) (q : Query) (r : Row) (x : Option Row) :
    "{x}は、{env}のもとで{q}が{r}について許す扱いである（値ありなら残して計算した行、値なしなら落とすこと）" := q.RowSem env r x
reading_phrase rowResultOf (g : Registry) (q : Query) (r : Row) : "{g}を使って{q}が{r}から作る出力の行（落とすなら値なし）" := GoogleSql.rowResult g q r
reading_phrase rowResultWith (g : Registry) (q : Query) : "{g}を使って{q}が各行から作る出力の行を求める関数" := GoogleSql.rowResult g q
reading_phrase shapedOf (db : Database) (q : Query) (s : GoogleSql.Schema) : "{db}には{q}が読むテーブルがあり、その各行は{s}の各位置にその型の値を持つ" := Shaped db q s
reading_phrase queryMk (src : String) (sel : List GoogleSql.Expr) (w : GoogleSql.Expr) (ob : List GoogleSql.Expr) (lim : Option Nat) :
    "テーブル{src}を読み、SELECT の式：{sel}、WHERE の条件：{w}、ORDER BY のキー：{ob}、LIMIT：{lim}からなるクエリ" := Query.mk src sel w ob lim
reading_phrase envMk (reg : Registry) (c : Ctx) : "関数登録簿を{reg}、実行の文脈を{c}とする評価環境" := Env.mk reg c
reading_phrase badLowerWord : "IS NULL の条件を誤って変換する例の変換" := GoogleSql.Examples.badLowerQ
reading_noun env0Word : "例に使う評価環境（中核の関数登録簿、時刻 0、UTC）" := GoogleSql.Examples.env₀

/-! ## The intermediate representation -/

reading_noun iexprWord : "中間表現の式" := GoogleSql.IR.IExpr
reading_phrase iexprTypeOf (g : Registry) (s : GoogleSql.Schema) (e : GoogleSql.IR.IExpr) : "{g}のもとで列の型{s}に照らした中間表現の式{e}の型（型が付かなければ値なし）" := e.typeOf g s
reading_phrase iEval (env : Env) (r : Row) (e : GoogleSql.IR.IExpr) (res : Res) : "{res}は、{env}のもとで中間表現の式{e}を{r}の上で評価したときに許される結果である" := GoogleSql.IR.IEval env r e res
reading_phrase irRuns (env : Env) (p : GoogleSql.IR.Plan) (db : Database) (o : Outcome GoogleSql.Table) :
    "{o}は、{env}のもとで実行計画{p}を{db}に対して実行したときに許される結果である" := GoogleSql.IR.irSem env p db o
reading_phrase planFails (env : Env) (p : GoogleSql.IR.Plan) (db : Database) (e : SqlError) : "実行計画{p}は、{env}のもとで{db}に対して、エラー{e}で失敗しうる" := GoogleSql.IR.Plan.Fails env p db e
reading_phrase lowerQWith (g : Registry) : "{g}で SQL クエリを実行計画に変換する関数" := lowerQ g
reading_phrase irSemWith (env : Env) : "実行計画を{env}のもとで実行したときの意味" := GoogleSql.IR.irSem env
reading_phrase lowerCoreOf (g : Registry) (q : Query) : "{g}で{q}の WHERE と SELECT を変換した実行計画（ORDER BY と LIMIT は見ず、変換できなければ値なし）" := lowerCore g q

/-! ## Statements that write a table -/

reading_phrase dmlStmtOf (α : Type) : "テーブルを書く文（クエリの型は{α}）" := Dml.Stmt α
reading_phrase stmtCreateOrReplace {α : Type} (t : String) (q : α) : "{q}の結果で{t}を作るか置き換える文（CREATE OR REPLACE TABLE … AS）" := Dml.Stmt.createOrReplaceTableAs t q
reading_phrase stmtInsertSelect {α : Type} (t : String) (q : α) (row : Row → Row) :
    "{q}の結果の各行から{row}で作った行を{t}に足す文（INSERT … SELECT）" := Dml.Stmt.insertSelect t q row
reading_phrase stmtMerge {α : Type} (t : String) (s : α) (c : Dml.MergeClauses) : "{t}を{s}の結果と句{c}で更新・挿入する文（MERGE）" := Dml.Stmt.merge t s c
reading_phrase sourceColumnsWith (w : Nat) : "先頭から{w}個の列を並べた行（不足の列は NULL）を作る関数" := Dml.sourceColumns w
reading_phrase sourceColumnsOf (w : Nat) (s : Row) : "{s}の先頭から{w}個の列を並べた行（不足の列は NULL）" := Dml.sourceColumns w s
reading_phrase keyMergeOf (keys : List Nat) (w : Nat) : "{keys}の位置の列をキーとし、{w}個の列を書く、キーによる MERGE の句" := Dml.keyMerge keys w
reading_phrase insertOnlyOf (row : Row → Row) : "どの行も一致させず、ソースの各行を{row}で作った行として挿入する MERGE の句" := Dml.insertOnly row
reading_phrase mergeApplied (c : Dml.MergeClauses) (tgt src : GoogleSql.Table) (o : Outcome GoogleSql.Table) :
    "{o}は、句{c}を対象の行：{tgt}とソースの行：{src}に適用したときに許される結果である"
  note "更新する句があり、対象の 1 行にソースの 2 行以上が一致すれば、失敗だけが許される。" := c.Applied tgt src o
reading_phrase mergeRowsOf (c : Dml.MergeClauses) (tgt src : GoogleSql.Table) : "句{c}を対象の行：{tgt}とソースの行：{src}に適用して成功したときの、文の後の対象の行" := c.rows tgt src
reading_phrase nodeStmtsOf {α : Type} (n : String) (w : Nat) (P : NodeProgram α) (db : Database) : "{db}に対する実行で、フレームワークが名前{n}のノード{P}（書く列は{w}個）について送りうる文の一覧" := Dml.nodeStmts n w P db

/-! ## The model of a pipeline -/

reading_phrase typeNodeOf (g : Registry) (cat : Pipeline.Catalog) (n : String) (P : NodeProgram Query) :
    "{g}のもとで{cat}に照らした、名前{n}のノード{P}の出力の列の型（型が付かなければその理由）" := typeNode g cat n P
reading_noun typeFaultWord : "型付けの失敗の理由" := TypeFault
reading_phrase faultCreate : "作成のクエリに型が付かないこと" := TypeFault.createQuery
reading_phrase faultIncremental : "増分クエリに型が付かないか、その出力の列が作成のクエリの出力の列と合わないこと" := TypeFault.incrementalQuery
reading_phrase faultKey (key : Nat) : "キー{key}が列の位置の外にあること" := TypeFault.keyOutOfRange key
reading_phrase typeCulpritOf (g : Registry) (cat : Pipeline.Catalog) (nodes : List (String × NodeProgram Query)) :
    "{g}のもとで{cat}から始めて{nodes}を順に型付けしたとき、最初に型付けに失敗するノードの名前と理由（全部に型が付けば値なし）" := typeCulprit g cat nodes
reading_phrase incrementalTypedOf (g : Registry) (cat : Pipeline.Catalog) (n : String) (os : GoogleSql.Schema) (inc : Incremental Query) :
    "{inc}が、{g}のもとで{cat}に照らして、名前{n}の作成のクエリの出力の列{os}に合うかどうか"
  note "増分クエリを、自分のテーブルに列を与えて型付けした出力の列が同じであり、キーによる更新と追加ならキーがどれも列の位置であること。" := incrementalTyped g cat n os inc
reading_phrase refreshTypedOf (g : Registry) (cat : Pipeline.Catalog) (os : GoogleSql.Schema) (inc : Incremental Query) :
    "{inc}の全件更新専用のクエリが、{g}のもとで{cat}に照らして出力の列{os}に合うかどうか（そのクエリが無ければ合う）" := refreshTyped g cat os inc
reading_phrase incrementalFaultOf (g : Registry) (cat : Pipeline.Catalog) (n : String) (os : GoogleSql.Schema) (inc : Incremental Query) :
    "{inc}が、{g}のもとで{cat}に照らして名前{n}の作成のクエリの出力の列{os}に合わない理由（合えば値なし）" := incrementalFault g cat n os inc
reading_phrase catalogSet (cat : Pipeline.Catalog) (n : String) (s : GoogleSql.Schema) : "{cat}で、テーブル{n}の列の型を{s}にしたもの（既にあれば置き換える）" := cat.set n s
reading_phrase catalogSetAt (cat : Pipeline.Catalog) (n : String) (s : GoogleSql.Schema) (x : String) :
    "{cat}でテーブル{n}の列の型を{s}にしたうえでの、テーブル{x}の列の型（無ければ値なし）" := cat.set n s x
reading_phrase keepAllOf (src : String) : "{src}の各行の先頭の列を取り出す例のクエリ" := keepAll src
reading_phrase typeClosureOf (g : Registry) (cat : Pipeline.Catalog) (nodes : List (String × ClosureNode Query)) :
    "{g}のもとで、{cat}から始めて閉包{nodes}のノードを順に型付けしたあとのテーブルごとの列の型（型が付かなければ値なし）" := typeClosure g cat nodes
reading_phrase exactDagOf (g : Registry) (cat : Pipeline.Catalog) (nodes : List (String × Query)) :
    "{g}のもとで{cat}から始めて、{nodes}のどのクエリも、その時点の列の型に照らして厳密な断片にあるかどうか" := exactDag g cat nodes
reading_phrase stepExactOf (g : Registry) (q : Query) (db : Database) : "{g}を使って厳密な断片の{q}を{db}に対して計算した結果の行" := stepExact g q db
reading_phrase runExactOf (g : Registry) (nodes : List (String × Query)) (db : Database) : "{g}を使って厳密な断片の{nodes}を{db}に対して順に計算したあとの入力" := runExact g nodes db
reading_phrase programQueries {α : Type} (P : NodeProgram α) : "{P}のクエリの一覧（作成のクエリと、あれば増分クエリと全件更新専用のクエリ）" := P.queries
reading_phrase programUnsupportedMethod {α : Type} (P : NodeProgram α) : "{P}の、意味が未定義の更新方式の名前（無ければ値なし）" := P.unsupportedMethod
reading_phrase methodSupportedB {α : Type} (P : NodeProgram α) : "{P}の更新方式に意味が定められているかどうか" := P.methodSupported
reading_phrase lowerPOf (g : Registry) (P : NodeProgram Query) : "{g}で{P}の各クエリを実行計画に変換したノードの定義（変換できなければ値なし）" := lowerP g P
reading_phrase updateOther (name : String) : "成果物での名前が{name}の、意味が未定義の更新方式" := UpdateMethod.other name
reading_phrase keyMatchesB (keys : List Nat) (t s : Row) : "{t}と{s}が、{keys}の位置の列のキーで一致するかどうか"
  note "キーのどの列も両方の行にあって NULL でなく、値が等しいときだけ一致とする（NULL はどの値とも一致しない）。キーの列が 1 つも無ければ一致とする。" := matchesKey keys t s
reading_phrase mergeConflictB (keys : List Nat) (pre src : GoogleSql.Table) : "{pre}の中に、{keys}の位置の列のキーで{src}の 2 行以上と一致する行があるかどうか" := mergeConflict keys pre src
reading_phrase keyUnique (keys : List Nat) (t : GoogleSql.Table) : "{t}の中に、{keys}の位置の列のキーで一致する 2 行は無い"
  note "キーの列のどれかが NULL の行は、どの行とも一致しない。キーの列の並びが空なら、どの 2 行も一致する。" := KeyUnique keys t
reading_phrase runDagOf {α : Type} (sem : String → α → Semantics Database Table) (nodes : List (String × α)) (db : Database) (o : Outcome Database) :
    "{o}は、{sem}で解釈した{nodes}を{db}に対して順に実行したときの、データベースについて許される結果である" := RunDag sem nodes db o
reading_phrase runsOf (sem : Semantics Database Table) (target : String) (adm : Database → Prop) (s : PreState) (dbs : List Database) (s2 : PreState) :
    "{target}の状態{s}から、入力の列{dbs}で順に成功した実行（クエリの意味は{sem}、各回の、更新前の状態を差し込んだ入力は{adm}を満たす）を重ねた後の状態は{s2}である"
  note "成功した実行だけを数学的に並べたもの。実在の実行の履歴ではない。" := Runs sem target adm s dbs s2
reading_phrase dbEq (a b : Database) : "{a}と{b}は、各テーブルの行の並び順のほかは等しい" := DbEq a b
reading_phrase closureNodeOf (α : Type) : "閉包のノード（クエリは{α}）" := ClosureNode α
reading_phrase closureSemOf {α : Type} (sem : α → Semantics Database Table) (reads : α → List String) (unf : α → α)
    (nodes : List (String × ClosureNode α)) (target : String) :
    "閉包{nodes}を順に実行したときの{target}の意味（クエリの解釈は{sem}、読むテーブル名は{reads}、絞り込みの除去は{unf}で求める）" := closureSem sem reads unf nodes target
reading_phrase withViewsOf {α : Type} (sem : α → Semantics Database Table) (reads : α → List String) (unf : α → α)
    (views : List (String × α)) (a : α) :
    "ビュー{views}のもとで{a}を読むときの意味（クエリの解釈は{sem}、読むテーブル名は{reads}、絞り込みの除去は{unf}で求める）" := withViews sem reads unf views a
reading_phrase closureIsView {α : Type} (x : ClosureNode α) : "{x}が論理ビューのノードかどうか" := x.isView
reading_phrase viewTargetOf {α : Type} (views : List (String × α)) (nodes : List (String × ClosureNode α)) (target : String) :
    "閉包{nodes}で対象{target}が論理ビューのときの、それより前のビューの一覧とそのクエリ（ここまでのビューは{views}、対象がテーブルか閉包に無ければ値なし）" := viewTarget? views nodes target
reading_phrase targetSupportedOf {α : Type} (nodes : List (String × ClosureNode α)) (target : String) :
    "閉包{nodes}の、対象{target}についての意味が定義されている形かどうか"
  note "対象がテーブルであるか、対象が論理ビューで閉包のノードがどれも論理ビューであること。" := targetSupported nodes target
reading_phrase exactOutOf (g : Registry) (cat : Pipeline.Catalog) (views : List (String × Query)) (a : Query) :
    "{a}の出力の列の型（ビューの定義：{views}、データを持つテーブルの列の型：{cat}、関数登録簿：{g}のもとで、読むビューも含めて厳密な断片の外なら値なし）" := exactOut g cat views a
reading_phrase inexactViewOf (g : Registry) (typed cat : Pipeline.Catalog) (views : List (String × Query)) (nodes : List (String × ClosureNode Query)) :
    "閉包{nodes}の中で、クエリが失敗しうる最初の論理ビューの名前（{g}のもとで、型付け後の列の型：{typed}、データを持つテーブルの列の型：{cat}、定義済みのビュー{views}に照らし、無ければ値なし）" := inexactView? g typed cat views nodes
reading_phrase colsBelowOf (n : Nat) (e : GoogleSql.Expr) : "{e}が読む列の位置が全部{n}より小さいかどうか" := colsBelow n e
reading_phrase colsBelowListOf (n : Nat) (es : List GoogleSql.Expr) : "{es}のどの式も、読む列の位置が{n}より小さいかどうか" := colsBelowList n es
reading_phrase inlineQueryOf (qv a : Query) : "ビューのクエリ{qv}を読む{a}を、ビューが読むテーブルの上の 1 つの文に書き直したクエリ" := inlineQuery qv a
reading_phrase exampleEnv (ctx : Ctx) : "中核の関数登録簿と{ctx}からなる、例の評価環境" := Pipeline.Example.env ctx
reading_noun exampleViewQuery : "例のビューのクエリ（SELECT c0 FROM t WHERE c1）" := Pipeline.Example.viewQuery
reading_noun exampleReader : "例のビューを読むクエリ（SELECT ABS(c0) FROM v）" := Pipeline.Example.reader
reading_noun exampleDb : "例の入力（テーブル t に 1 行）" := Pipeline.Example.db
reading_noun expectedTableWord : "既存のテーブルの期待されるスキーマ" := ExpectedTable
reading_phrase expectedSchema (e : ExpectedTable) : "{e}の列の型の並び" := e.schema
reading_phrase expectedName (e : ExpectedTable) : "{e}のテーブル名" := e.table
reading_phrase expectedKind (e : ExpectedTable) : "{e}のリレーションの種別" := e.kind
reading_phrase relationTable : "リレーションの種別としてのテーブル" := RelationKind.table
reading_phrase expectedTableOf (n : String) (names : Option (List String)) (os : GoogleSql.Schema) : "ノード{n}の、列の型：{os}と列名：{names}から作った期待するスキーマ" := expectedTable n names os
reading_phrase expectedTablesOf (g : Registry) (names : String → Option (List String)) (cat : Pipeline.Catalog) (nodes : List (String × NodeProgram Query)) :
    "{nodes}の増分更新のノードの、既にあるテーブルに期待するスキーマの一覧（{g}のもとで{cat}から型付けし、列名は{names}から求め、型が付かなければ値なし）" := expectedTables g names cat nodes
reading_phrase preConformsOf (E : List ExpectedTable) (db : Database) : "{db}で、{E}のどのテーブルも、あればその各行は期待する列の型の各位置にその型の値を持つ"
  note "テーブルが無いときは何も求めない。型のほかには行の内容について何も述べない。" := PreConforms E db

/-! ## The dependency graph -/

reading_phrase nodeAllRefs (nd : Dependency.Node) : "{nd}の SQL の中の参照の全部（作成のクエリと、あれば増分クエリ）" := nd.allRefs
reading_phrase nodeDeclaredUnsupported (nd : Dependency.Node) : "{nd}の未定義の宣言機能の一覧" := nd.declaredUnsupported
reading_phrase nodeAliases (nd : Dependency.Node) : "{nd}のノードの別名の一覧" := nd.aliases
reading_noun nodeKindWord : "ノードの種別" := Dependency.NodeKind
reading_phrase graphMk (ns : List Dependency.Node) (ss : List String) : "ノード：{ns}とソース名：{ss}からなる依存グラフ" := Dependency.Graph.mk ns ss
reading_phrase depNodeMk (name : String) (k : Dependency.NodeKind) (al deps refs : List String) (dg : String) (inc : Option (List String)) (du : List (String × String)) :
    "名前：{name}、種別：{k}、別名：{al}、宣言された依存先：{deps}、作成のクエリ（と、別に持つ全件更新のクエリ）の参照：{refs}、実装の識別値：{dg}、増分クエリの参照：{inc}、未定義の宣言機能：{du}の依存グラフのノード" :=
  Dependency.Node.mk name k al deps refs dg inc du
reading_phrase nodeSqlDigest (nd : Dependency.Node) : "{nd}の実装の識別値" := nd.sqlDigest
reading_phrase graphCandidates (g : Dependency.Graph) (ref : String) : "{g}で参照{ref}が指しうる名前の一覧" := g.candidates ref
reading_phrase closureIdentityOf (g : Dependency.Graph) (S : List String) :
    "{g}の中の{S}の各ノードに、コンパイル済み SQL の識別値を添えた一覧（グラフに無い名前があれば値なし）" := Dependency.closureIdentity g S
reading_phrase edgeOf (g : Dependency.Graph) (a b : String) : "{g}で、{a}は{b}に依存すると宣言されている" := Dependency.Edge g a b

/-! ## The request to the analyzer -/

reading_phrase tableProtoOf (t : Schema.Table) (n : String) : "{t}を解析器のカタログに名前{n}で登録するメッセージ（断るときは理由）" := GoogleSql.Analyzer.tableProto t n
reading_phrase entryResponseType (e : GoogleSql.Analyzer.Entry) : "入口{e}の答えのメッセージの型" := e.responseType
reading_phrase entryAnalyze : "文を解析する入口" := GoogleSql.Analyzer.Entry.analyze

/-! ## The reading of compiled artifacts -/

reading_phrase extractionMk (fw : Cli.Framework) (pr : String × String) (c : Adapter.Content) :
    "フレームワーク：{fw}、作成ツール：{pr}、検証対象の内容：{c}からなる読み取り結果" := Adapter.Extraction.mk fw pr c
reading_phrase contentMk (nodes : List Adapter.RawNode) (sources : List String) : "ノード：{nodes}とソース名：{sources}からなる検証対象の内容" := Adapter.Content.mk nodes sources
reading_phrase contentNames (c : Adapter.Content) : "{c}のノードの名前の一覧" := c.names
reading_phrase contentCandidates (c : Adapter.Content) (ref : String) : "{c}の中で名前{ref}が指しうるものの一覧" := c.candidates ref
reading_phrase contentDepsOf (c : Adapter.Content) (name : String) : "{c}の中の名前{name}のノードの宣言された依存先（そのノードが無ければ空）" := c.depsOf name
reading_phrase rawAliases (n : Adapter.RawNode) : "{n}の別名の一覧" := n.aliases
reading_phrase rawNodeMk (name : String) (k : Dependency.NodeKind) (al : List String) (deps : List String) (sql : Option String)
    (inc : Option Adapter.RawIncremental) (du : List (String × String)) :
    "名前{name}、種別{k}、別名{al}、依存先{deps}、コンパイル済みSQL{sql}、増分更新の宣言{inc}、意味未定義の機能{du}の読み取ったノード" :=
  Adapter.RawNode.mk name k al deps sql inc du
reading_phrase rawDefinition (n : Adapter.RawNode) : "{n}のコンパイル済みの定義" := n.definition
reading_phrase rawUpdateUnsupported (n : Adapter.RawNode) : "{n}の更新の宣言に意味が未定義であることを表す項目（それ以外では空）" := n.updateUnsupported
reading_phrase rawStrategy (r : Adapter.RawIncremental) : "{r}の宣言された方式名（宣言が無ければ値なし）" := r.strategy
reading_phrase rawUniqueKey (r : Adapter.RawIncremental) : "{r}の宣言された一意キー" := r.uniqueKey
reading_phrase rawUpdate (r : Adapter.RawIncremental) : "{r}の表す更新" := r.update
reading_phrase rawFullRefresh (r : Adapter.RawIncremental) : "{r}の全件更新可否の宣言" := r.fullRefresh
reading_phrase rawRefresh (r : Adapter.RawIncremental) : "{r}の全件更新専用クエリのSQL" := r.refresh
reading_phrase rawIncrementalMk (q : Option String) (st : Option String) (k : Adapter.DeclaredKey) (u : Adapter.DeclaredUpdate) (fr : Pipeline.FullRefresh) (rf : Option String) :
    "増分クエリのSQL：{q}、方式名：{st}、一意キー：{k}、表す更新：{u}、全件更新可否：{fr}、全件更新専用クエリのSQL：{rf}の増分更新の宣言" :=
  Adapter.RawIncremental.mk q st k u fr rf
reading_phrase definitionCreateSql (d : Adapter.Definition) : "{d}の作成のSQL" := d.createSql
reading_phrase definitionKind (d : Adapter.Definition) : "{d}の種別" := d.kind
reading_phrase definitionIncremental (d : Adapter.Definition) : "{d}の増分更新の宣言" := d.incremental
reading_phrase definitionUnsupported (d : Adapter.Definition) : "{d}の意味未定義の機能の一覧" := d.declaredUnsupported
reading_phrase definitionMk (k : Dependency.NodeKind) (sql : Option String) (inc : Option Adapter.RawIncremental) (du : List (String × String)) :
    "種別：{k}、作成のSQL：{sql}、増分更新の宣言：{inc}、意味未定義の機能：{du}からなるコンパイル済みの定義" := Adapter.Definition.mk k sql inc du
reading_phrase keyAbsent : "一意キーの宣言なし" := Adapter.DeclaredKey.absent
reading_phrase keyText (w : String) : "文字列{w}として書かれた一意キー" := Adapter.DeclaredKey.text w
reading_phrase keyOfJson (o : Option Adapter.Json) : "成果物のキーの項目の値{o}から読んだ一意キー" := Adapter.DeclaredKey.ofJson o
reading_phrase plainColumnOf (s : String) : "{s}がそのまま列名として読める識別子かどうか" := Adapter.plainColumn s
reading_phrase dataformKeyedWord : "キーの有無で更新が決まる Dataform の方式名の一覧" := Adapter.dataformKeyed
reading_phrase dataformByKeyOf (k : Adapter.DeclaredKey) : "Dataform でキーの宣言{k}が表す更新" := Adapter.dataformByKey k
reading_phrase dbtByKeyOf (k : Adapter.DeclaredKey) : "dbt で方式が merge のとき、キーの宣言{k}が表す更新" := Adapter.dbtByKey k
reading_phrase dataformFullRefreshOf (b : Option Bool) : "Dataform の protected の宣言{b}から決まる全件更新の宣言" := Adapter.dataformFullRefresh b
reading_phrase dbtFullRefreshOf (b : Option Bool) : "dbt の full_refresh の設定{b}から決まる全件更新の宣言" := Adapter.dbtFullRefresh b
reading_phrase supportedNodeKindOf (k : Dependency.NodeKind) : "{k}が対応している種別（テーブル、ビュー、増分更新）かどうか" := Adapter.supportedNodeKind k
reading_phrase toGraphOf (refs : String → List String) (h : Adapter.Definition → Digest) (e : Adapter.Content) :
    "{e}を写した共通の依存グラフ（SQL の参照は{refs}、定義の識別値は{h}で求める）" := Adapter.toGraph refs h e
reading_phrase adapterConsistent (e : Adapter.Content) : "{e}は、読み取った内容として整合している"
  note "対応している種別のどのノードにもコンパイル済み SQL があり、ノード名に重複が無く、依存先はノードかソースで、ノードでもソースでもある名前が無く、増分更新の宣言に欠落が無く、依存に循環が無い。" := Adapter.Consistent e
reading_phrase problemsOf (e : Adapter.Content) : "{e}の欠陥の一覧" := Adapter.problems e
reading_phrase incrementalProblemOf (n : Adapter.RawNode) : "{n}の増分更新の宣言についての欠陥（無ければ値なし）" := Adapter.incrementalProblem n
reading_phrase errMissingIncQuery (node : String) : "ノード{node}の増分更新の宣言に増分クエリが無いこと" := Adapter.AdapterError.missingIncrementalQuery node
reading_phrase errIncOnOther (node : String) : "増分更新以外の種別のノード{node}に増分更新の宣言が付いていること" := Adapter.AdapterError.incrementalOnOtherKind node
reading_phrase errNoOrder (stuck : List String) : "依存を並べられないこと（並べられなかったノードは{stuck}）" := Adapter.AdapterError.noDependencyOrder stuck
reading_phrase dependencyOrderOf (e : Adapter.Content) : "{e}のノードを依存先が先に来る順に並べたもの（並べられなければ値なし）" := Adapter.dependencyOrder e
reading_phrase resolveTargetOf (e : Adapter.Content) (name : String) : "{e}の中で対象の名前{name}が指すノードかソースの名前（ちょうど 1 つに決まらなければ誤り）" := Adapter.resolveTarget e name
reading_phrase targetClosureOf (e : Adapter.Content) (target : String) : "{e}の中の{target}の、宣言された依存についての依存閉包（依存先が先の順、得られなければ値なし）" := Adapter.targetClosure e target
reading_phrase closureSourcesOf (e : Adapter.Content) (C : List String) : "{e}の中の閉包{C}のノードが依存先と宣言する外部の入力の一覧" := Adapter.closureSources e C
reading_phrase closureUnsupportedOf (e : Adapter.Content) (C : List String) : "{e}の中の閉包{C}で、読み取りの時点で対応範囲の外と分かる項目の一覧" := Adapter.closureUnsupported e C
reading_phrase closureMissingOf (e : Adapter.Content) (C : List String) : "{e}の中の閉包{C}で、必要なコンパイル結果の欠けたノードの一覧" := Adapter.closureMissing e C
reading_phrase outsideUnanalysedOf (e : Adapter.Content) (C : List String) : "{e}の中で閉包{C}の外にある、未対応のノードの一覧" := Adapter.outsideUnanalysed e C

/-! ### JSON values and the tables of keys -/

reading_phrase jsonNull : "JSON の null" := Adapter.Json.null
reading_phrase jsonNum (t : String) : "文字{t}で書かれた JSON の数" := Adapter.Json.num t
reading_phrase jsonSame (a b : Adapter.Json) : "{a}と{b}が同じ JSON の値かどうか（オブジェクトの組の順序は問わない）" := Adapter.Json.same a b
reading_phrase jsonSameWith (a : Adapter.Json) : "{a}と同じ JSON の値かどうかの判定" := Adapter.Json.same a
reading_phrase jsonBoolFn : "JSON の値から真偽値を取り出す関数" := Adapter.Json.bool?
reading_phrase jsonRender (j : Adapter.Json) : "{j}を 1 行の JSON の文字として書いたもの" := Adapter.Json.render j
reading_phrase jsonBoolOf (j : Adapter.Json) : "{j}の真偽値（真偽値でなければ値なし）" := Adapter.Json.bool? j
reading_phrase jsonIsObj (j : Adapter.Json) : "{j}がオブジェクトかどうか" := Adapter.Json.isObj j
reading_phrase fieldCls (f : Adapter.Field) : "{f}の扱い" := f.cls
reading_phrase fieldFeature (defaults : List Adapter.Json) : "意味未定義の機能を宣言するキー（既定値は{defaults}）" := Adapter.FieldClass.feature defaults
reading_phrase findFieldOf (table : List Adapter.Field) (k : String) : "{table}の中の名前{k}のキーの定義（無ければ値なし）" := Adapter.findField table k
reading_phrase classifyOf (table : List Adapter.Field) (pre : String) (obj : Adapter.Json) :
    "{obj}を{table}に照らした、対応範囲の外にある理由の一覧（場所の接頭辞は{pre}）"
  note "表に無いキーと、既定値でない値を持つ機能のキーを、すべて挙げる。" := Adapter.classify table pre obj
reading_phrase classifyAtOf (table : List Adapter.Field) (pre : String) (parent : Adapter.Json) (key : String) :
    "{parent}のキー{key}の値を{table}に照らした、対応範囲の外にある理由の一覧（場所の接頭辞は{pre}）" := Adapter.classifyAt table pre parent key

/-! ### The reading of Dataform -/

reading_phrase dataformRead (j : Adapter.Json) : "Dataform のコンパイル結果{j}の読み取り結果の全体" := Adapter.Dataform.read j
reading_phrase dataformEntries (j : Adapter.Json) (k : String) : "{j}の、名前{k}の配列の要素（無いか配列でなければ空）" := Adapter.Dataform.entries j k
reading_phrase dataformNameOf (a : Adapter.Json) : "Dataform のアクション{a}の名前" := Adapter.Dataform.nameOf a
reading_phrase dataformKindOf (t : Adapter.Json) : "Dataform のテーブル{t}の種別" := Adapter.Dataform.kindOf t
reading_phrase dataformDepsOf (a : Adapter.Json) : "Dataform のアクション{a}の宣言された依存先の一覧" := Adapter.Dataform.depsOf a
reading_phrase dataformTableNode (t : Adapter.Json) : "Dataform の tables の要素{t}から読み取ったノード" := Adapter.Dataform.tableNode t
reading_phrase dataformIsJit (t : Adapter.Json) : "Dataform のテーブル{t}が実行時にコンパイルされるもの（JiT）かどうか" := Adapter.Dataform.isJit t
reading_phrase dataformJitKind : "実行時にコンパイルされるテーブルの種別の名前" := Adapter.Dataform.jitKind
reading_phrase dataformConfirmed : "規則を作るときに調べた Dataform Core の版の一覧" := Adapter.Dataform.confirmedVersions
reading_phrase dataformVersion (j : Adapter.Json) : "{j}に書かれた Dataform Core の版（書かれていないか文字列でなければ空の文字列）" := Adapter.Dataform.version j
reading_phrase dataformFieldsFor (k : Dependency.NodeKind) : "Dataform のテーブルの種別{k}に応じたキーの表" := Adapter.Dataform.fieldsFor k
reading_phrase dataformNested (a : Adapter.Json) : "Dataform のアクション{a}の中のオブジェクトについての、対応範囲の外にある理由の一覧" := Adapter.Dataform.nestedUnsupported a

/-! ### The reading of dbt -/

reading_phrase dbtRead (c : Adapter.Dbt.Compiled) (i f : Option Adapter.Dbt.Compiled) :
    "dbt のコンパイル結果（作成の状態：{c}、増分の状態：{i}、全件更新：{f}）の読み取り結果の全体" := Adapter.Dbt.read c i f
reading_phrase dbtEntries (m : Adapter.Json) (sec : String) : "マニフェスト{m}の、節{sec}の要素（識別名と値、無ければ空）" := Adapter.Dbt.entries m sec
reading_phrase dbtKindOf (e : Adapter.Json) : "dbt の要素{e}が宣言する種別" := Adapter.Dbt.kindOf e
reading_phrase dbtNodeKind (inc fr : Option Adapter.Json) (e : Adapter.Json) :
    "dbt の要素{e}を読み取り結果に入れるときの種別（増分の状態のマニフェストは{inc}、全件更新のものは{fr}）"
  note "要素が宣言する種別。ただし、増分更新のモデルは、必要なコンパイル結果が与えられていなければ「その他」。" := Adapter.Dbt.nodeKind inc fr e
reading_phrase dbtModelNode (map : List (String × String)) (inc fr : Option Adapter.Json) (e : Adapter.Json) :
    "dbt の nodes の要素{e}から読み取ったノード（識別名の対応表は{map}、増分の状態のマニフェストは{inc}、全件更新のものは{fr}）" := Adapter.Dbt.modelNode map inc fr e
reading_phrase dbtNameOf (leaf : String) (e : Adapter.Json) : "dbt の要素{e}の名前（relation_name があり、データベース・スキーマ・テーブル名がそろえばそれらを連結した名前、そうでなければ識別名、テーブル名は名前{leaf}の項目から）" := Adapter.Dbt.nameOf leaf e
reading_phrase dbtIdOf (e : Adapter.Json) : "dbt の要素{e}の識別名（unique_id）" := Adapter.Dbt.idOf e
reading_phrase dbtConfigOf (e : Adapter.Json) : "dbt の要素{e}の設定（config）" := Adapter.Dbt.configOf e
reading_phrase dbtDepsOf (map : List (String × String)) (e : Adapter.Json) : "dbt の要素{e}の宣言された依存先の名前の一覧（識別名の対応表は{map}）" := Adapter.Dbt.depsOf map e
reading_phrase dbtIdMap (m : Adapter.Json) : "マニフェスト{m}の、識別名から名前への対応表" := Adapter.Dbt.idMap m
reading_phrase dbtNeverRebuilt (e : Adapter.Json) : "dbt のモデル{e}が作り直さないと宣言されているかどうか（full_refresh が false）" := Adapter.Dbt.neverRebuilt e
reading_phrase dbtMetadata (m : Adapter.Json) : "マニフェスト{m}の metadata" := Adapter.Dbt.metadata m
reading_phrase dbtRunArgs (rr : Adapter.Json) : "run_results.json{rr}の args" := Adapter.Dbt.runArgs rr
reading_phrase dbtRunProblems (label : String) (want : Bool) (m rr : Adapter.Json) :
    "run_results.json{rr}をマニフェスト{m}に照らした検査の問題の一覧（全件更新の指定は{want}であるべきもの、名前は{label}）" := Adapter.Dbt.runProblems label want m rr
reading_phrase dbtArgTable : "run_results.json の args のうち確かめる引数と、受け付ける値の一覧" := Adapter.Dbt.argTable
reading_phrase dbtRunResults (c : Adapter.Dbt.Compiled) : "{c}の run_results.json の値（無ければ値なし）" := c.runResults
reading_phrase dbtIncrementalCode (inc : Option Adapter.Json) (id : String) : "マニフェスト{inc}にある、識別名{id}のノードのコンパイル済みコード（無ければ値なし）" := Adapter.Dbt.incrementalCode inc id
reading_phrase dbtAuxSections : "その他の種別のノードとして運ぶマニフェストの節の一覧" := Adapter.Dbt.auxSections
reading_phrase dbtNoIncremental : "増分の状態のコンパイル結果が無い増分更新のモデルの種別の名前" := Adapter.Dbt.noIncrementalResult
reading_phrase dbtNoFullRefresh : "全件更新のコンパイル結果が無い増分更新のモデルの種別の名前" := Adapter.Dbt.noFullRefreshResult
reading_phrase dbtFlagDependence (inc fr : Option Adapter.Json) (e : Adapter.Json) :
    "dbt の要素{e}の、全件更新の指定に依存して形式モデルが表せないコードの一覧（増分の状態のマニフェストは{inc}、全件更新のものは{fr}）" := Adapter.Dbt.flagDependence inc fr e
reading_phrase dbtIsTableOrView (e : Adapter.Json) : "dbt の要素{e}がテーブルかビューのモデルかどうか" := Adapter.Dbt.isTableOrView e
reading_phrase dbtIsIncremental (e : Adapter.Json) : "dbt の要素{e}が増分更新のモデルかどうか" := Adapter.Dbt.isIncrementalModel e
reading_phrase dbtNodeFields : "対応している種別の dbt のモデルのキーの表" := Adapter.Dbt.nodeFields
reading_phrase dbtConfigFieldsOf (k : Dependency.NodeKind) : "種別{k}の dbt のモデルの設定のキーの表" := Adapter.Dbt.configFields k
reading_phrase dbtNested (e : Adapter.Json) : "dbt のモデル{e}の中のオブジェクトについての、対応範囲の外にある理由の一覧" := Adapter.Dbt.nestedUnsupported e
reading_phrase dbtIsBuiltinMacro (e : Adapter.Json) : "マクロの要素{e}が組み込みのパッケージのものかどうか" := Adapter.Dbt.isBuiltinMacro e
reading_phrase dbtReplacesBuiltin (bases : List String) (name : Option String) : "名前{name}のマクロが、組み込みのマクロの名前{bases}から見て、組み込みのマクロに取って代わりうるかどうか" := Adapter.Dbt.replacesBuiltin bases name
reading_phrase dbtBuiltinBases (m : Adapter.Json) : "マニフェスト{m}の組み込みのマクロの、接頭辞を除いた名前の一覧" := Adapter.Dbt.builtinBases m

/-! ### The operation `read` -/

reading_noun warningWord : "読み取りの警告" := Adapter.Warning
reading_phrase warningCode (w : Adapter.Warning) : "{w}の種類の語" := w.code
reading_phrase warningSubject (w : Adapter.Warning) : "{w}の対象の名前" := w.subject
reading_phrase readingWarnings (r : Adapter.Reading) : "{r}の警告の一覧" := r.warnings
reading_phrase readingUnsupported (r : Adapter.Reading) : "{r}の対応範囲外の理由の一覧" := r.unsupported
reading_phrase readingSameBranches (r : Adapter.Reading) : "{r}の作成と増分が同じSQLのノードの一覧" := r.sameBranches
reading_phrase readingVersionConfirmed (r : Adapter.Reading) : "{r}のツールの版の確認済みの別" := r.versionConfirmed
reading_phrase readingConfig (r : Adapter.Reading) : "{r}の実行先から決まる実行設定" := r.config
reading_noun readInputWord : "シェルの渡すreadの入力" := Adapter.ReadInput
reading_phrase readInputOperation (i : Adapter.ReadInput) : "{i}の操作名" := i.operation
reading_phrase readInputOptions (i : Adapter.ReadInput) : "{i}のオプションの並び" := i.options
reading_noun answerWord : "操作 read の答え" := Adapter.Answer
reading_phrase answerOutcome (a : Adapter.Answer) : "{a}の判定結果" := a.outcome
reading_phrase answerReport (a : Adapter.Answer) : "{a}の読み取り報告" := a.report
reading_noun readReportWord : "読み取りの報告" := Adapter.ReadReport
reading_phrase readReportReading (r : Adapter.ReadReport) : "{r}の読み取ったもの" := r.reading
reading_phrase readReportOrder (r : Adapter.ReadReport) : "{r}の依存の順" := r.order
reading_phrase readReportProblems (r : Adapter.ReadReport) : "{r}の内容の欠陥" := r.problems
reading_phrase readReportTarget (r : Adapter.ReadReport) : "{r}の対象についての報告（対象が決まらなければ値なし）" := r.target
reading_phrase targetReportName (t : Adapter.TargetReport) : "{t}の対象の名前" := t.name
reading_phrase targetReportClosure (t : Adapter.TargetReport) : "{t}の対象の依存閉包" := t.closure
reading_phrase targetReportSources (t : Adapter.TargetReport) : "{t}の外部の入力" := t.sources
reading_phrase targetReportUnsupported (t : Adapter.TargetReport) : "{t}の閉包の対応範囲外の項目" := t.unsupported
reading_phrase targetReportOutside (t : Adapter.TargetReport) : "{t}の閉包外の未解析のノード" := t.outside
reading_phrase targetReportSame (t : Adapter.TargetReport) : "{t}の、閉包の中で 2 つのコンパイル結果のコードが同じ増分更新のノードの一覧" := t.sameBranches
reading_noun targetReportWord : "対象についての読み取りの報告" := Adapter.TargetReport
reading_phrase targetReportMk (name : String) (closure sources : List String) (uns outside : List (String × String × String)) (same : List String) :
    "対象{name}についての読み取りの報告（依存閉包：{closure}、外部の入力：{sources}、対応範囲外の項目：{uns}、閉包外の未解析のノード：{outside}、2 つのコンパイル結果のコードが同じ増分更新のノード：{same}）" :=
  Adapter.TargetReport.mk name closure sources uns outside same
reading_phrase readAnswerOf (i : Adapter.ReadInput) : "{i}についての操作 read の答え" := Adapter.readAnswer i
reading_phrase recogniseOf (i : Adapter.ReadInput) (wi wf : Bool) :
    "{i}の成果物を見分けて読んだ結果（増分の状態の要否は{wi}、全件更新の要否は{wf}）" := Adapter.recognise i wi wf
reading_phrase readKindOf (o : Cli.Outcome) : "{o}が操作 read の出しうる種類の結果かどうか" := Adapter.readKind o
reading_phrase judgeOf (inv : Cli.Invocation) (r : Adapter.Reading) : "{r}に対する{inv}の判定（結果と、あれば対象の報告の組）" := Adapter.judge inv r
reading_phrase judgeTargetOf (e : Adapter.Content) (same : List String) (t : String) :
    "{e}の中の対象{t}の判定と、あれば報告の組（2 つのコンパイル結果のコードが同じ増分更新のノードの一覧は{same}）" := Adapter.judgeTarget e same t

/-! ## The conversion of the analyzer's answer -/

reading_noun colIdWord : "列の識別番号" note "解析器が 1 つの文の中で列に付ける番号。列を名前でなくこの番号で指す。" := GoogleSql.Resolved.ColId
reading_phrase readOf (m : Proto.Msg) : "解析器の答え{m}から読んだ問い合わせ文（読めなければ理由）"
  note "表に無い項目、期待と違う値、知らない種類のノード、値の意味論が扱わない型の式、登録簿に無い関数は、理由をつけて断る。" := GoogleSql.Resolved.read m
reading_phrase derivedColumnsOf (r : GoogleSql.Resolved.QueryStmt) : "{r}の出力の列（名前と型を出力の順に並べ、断るときは理由）" := GoogleSql.Resolved.derivedColumns r
reading_noun derivedColumnWord : "出力の列の名前及び型" := GoogleSql.Resolved.DerivedColumn
reading_phrase derivedName (c : GoogleSql.Resolved.DerivedColumn) : "{c}の列名" := c.name
reading_phrase derivedType (c : GoogleSql.Resolved.DerivedColumn) : "{c}の値の型" := c.type
reading_phrase derivedMk (n : String) (t : SqlType) : "名前：{n}、型：{t}の出力の列" := GoogleSql.Resolved.DerivedColumn.mk n t
reading_phrase stmtSem {U : Type} (env : Env) (q : GoogleSql.Resolved.QueryStmt) (db : GoogleSql.Resolved.FullDb U) (o : Outcome GoogleSql.Table) :
    "{o}は、解析済みの文{q}を{env}のもとで全列の{db}に対して実行したときに許される結果である" := q.sem env db o
reading_phrase scanMayFail {U : Type} (env : Env) (db : GoogleSql.Resolved.FullDb U) (sc : GoogleSql.Resolved.Scan) (e : SqlError) :
    "走査の木{sc}は、{env}のもとで{db}に対して、エラー{e}で失敗しうる" := GoogleSql.Resolved.Scan.MayFail env db sc e
reading_noun rawStmtWord : "読んだ問い合わせ文" note "型つきモデルの文に、is_value_table が既定値で書かれていたかどうかを加えたもの。" := GoogleSql.Resolved.RawStmt
reading_phrase rawStmtForget (r : GoogleSql.Resolved.RawStmt) : "{r}から作った型つきモデルの文" := r.forget
reading_phrase rawStmtErase (r : GoogleSql.Resolved.RawStmt) : "{r}から型つきモデルに残らない情報を消した文" := r.erase
reading_phrase rawStmtOfStmt (q : GoogleSql.Resolved.QueryStmt) : "{q}から、残らない情報を全部既定の値にした読んだ文" := GoogleSql.Resolved.RawStmt.ofStmt q
reading_phrase answerRuleWord : "解析器の答えの読み書きの規則" := GoogleSql.Resolved.answerRule
reading_phrase ruleParse {α β : Type} (r : GoogleSql.Resolved.Rule α β) : "{r}の読む向き" := r.parse
reading_phrase ruleUnparse {α β : Type} (r : GoogleSql.Resolved.Rule α β) : "{r}の書き戻す向き" := r.unparse
reading_phrase ignorableOf (a b : Proto.Msg) : "{a}と{b}は、どちらも規則が書き戻した答えで、型つきモデルに残らない情報だけが違う" := GoogleSql.Resolved.Ignorable a b
reading_phrase builtinsWord : "意味を定めている解析器の組み込み関数の表" := GoogleSql.Resolved.builtins
reading_noun builtinWord : "組み込み関数の表の行" := GoogleSql.Resolved.Builtin
reading_phrase builtinFn (b : GoogleSql.Resolved.Builtin) : "{b}の対応する登録簿の関数" := b.fn
reading_phrase builtinNameF (b : GoogleSql.Resolved.Builtin) : "{b}の解析器での関数名" := b.name
reading_phrase builtinContext (b : GoogleSql.Resolved.Builtin) : "{b}のシグネチャの番号" := b.contextId
reading_phrase builtinOf (name : String) (cid : Int) : "解析器の関数名：{name}とシグネチャの番号：{cid}に対応する登録簿の関数（表に無ければ値なし）" := GoogleSql.Resolved.builtin? name cid
reading_phrase builtinNameOf (f : FnId) : "登録簿の関数{f}の、解析器での関数名とシグネチャの番号" := GoogleSql.Resolved.builtinName f
reading_phrase builtinFnsWord : "組み込み関数の表が指す登録簿の関数の一覧" := GoogleSql.Resolved.builtinFns
reading_phrase rExprColRef (c : GoogleSql.Resolved.ColId) (t : SqlType) : "型{t}の、識別番号{c}の列の参照" := GoogleSql.Resolved.Expr.colRef c t
reading_phrase rExprLit (t : SqlType) (v : Value) : "型{t}の定数{v}" := GoogleSql.Resolved.Expr.lit t v
reading_phrase rExprCall (f : FnRef) (sig : Signature) (args : List GoogleSql.Resolved.Expr) : "{f}を{sig}で引数{args}に適用する、解析済みの式" := GoogleSql.Resolved.Expr.call f sig args
reading_phrase scanTable (name : String) (cols : List GoogleSql.Resolved.ScanCol) : "テーブル{name}を読み、列{cols}を出す走査" := GoogleSql.Resolved.Scan.table name cols
reading_phrase scanFilter (input : GoogleSql.Resolved.Scan) (pred : GoogleSql.Resolved.Expr) : "{input}の行のうち{pred}が真の行を残す走査" := GoogleSql.Resolved.Scan.filter input pred
reading_phrase scanColMk (id : GoogleSql.Resolved.ColId) (i : Nat) (n : String) (t : GoogleSql.Resolved.Ty) : "識別番号：{id}、位置：{i}、名前：{n}、型：{t}の走査の列" := GoogleSql.Resolved.ScanCol.mk id i n t
reading_phrase scanColId (c : GoogleSql.Resolved.ScanCol) : "{c}の識別番号" := c.id
reading_phrase scanColIndex (c : GoogleSql.Resolved.ScanCol) : "{c}の宣言上の位置" := c.index
reading_phrase scanColName (c : GoogleSql.Resolved.ScanCol) : "{c}の列名" := c.name
reading_phrase scanColType (c : GoogleSql.Resolved.ScanCol) : "{c}の解析器上の型" := c.type
reading_phrase tyKnown (t : SqlType) : "値の意味を扱う型{t}" := GoogleSql.Resolved.Ty.known t
reading_phrase tyNoValue (kind : String) : "値の意味論が扱わない型（解析器での名前は{kind}）" := GoogleSql.Resolved.Ty.noValue kind
reading_phrase refusalKind (r : GoogleSql.Resolved.Refusal) : "{r}の分類（対応範囲外か道具の失敗か）" := r.kind
reading_phrase refusalIllScoped (f : GoogleSql.Resolved.ScopeFault) : "木の不整合{f}" := GoogleSql.Resolved.Refusal.illScoped f
reading_phrase refusalNoValueRead (t c k : String) : "テーブル{t}の列{c}（型：{k}）を式が読むこと" := GoogleSql.Resolved.Refusal.noValueRead t c k
reading_phrase refusalNoValueOutput (t c k : String) : "テーブル{t}の列{c}（型：{k}）を出力すること" := GoogleSql.Resolved.Refusal.noValueOutput t c k
reading_phrase refusalInternalName (n : String) : "出力の列の名前{n}が解析器の内部の名前であること" := GoogleSql.Resolved.Refusal.outputNameInternal n
reading_phrase refusalNoOutput : "出力の列が無いこと" := GoogleSql.Resolved.Refusal.noOutputColumn
reading_phrase scopeColumnDisagrees (t : String) (i : Nat) : "テーブル{t}の位置{i}の列が宣言と食い違うこと" := GoogleSql.Resolved.ScopeFault.columnDisagrees t i
reading_phrase refusalToolFailure : "道具の側の失敗（解析結果の不整合）" := GoogleSql.Resolved.RefusalKind.toolFailure
reading_noun readRefusalWord : "解析器の答えの読み取りの拒否理由" := GoogleSql.Resolved.ReadRefusal
reading_phrase fRuleOf (β : Type) : "メッセージの項目の先頭を読む規則（結果は{β}）" := GoogleSql.Resolved.FRule β
reading_phrase messageRule {β : Type} (t : String) (allowed : List String) (f : GoogleSql.Resolved.FRule β) :
    "型の名前が{t}で、項目が{allowed}にあるメッセージを{f}で読む規則" := GoogleSql.Resolved.message t allowed f

/-! ### Examples of the conversion -/

reading_noun exInputs : "例の入力テーブル宣言の一覧（raw.orders だけ）" := GoogleSql.Resolved.Examples.inputs
reading_noun exOrdersScan : "例の raw.orders の走査（6 列、識別番号 1 から 6）" := GoogleSql.Resolved.Examples.ordersScan
reading_noun exEvents : "例の架空のテーブル raw.events の宣言（INT64 と BOOL のほか、値の意味論が扱わない型の列を持つ）" := GoogleSql.Resolved.Examples.events
reading_noun exEventsStmt : "例の文 SELECT n FROM raw.events WHERE flag の解析済みの形" := GoogleSql.Resolved.Examples.eventsStmt
reading_noun exStgItem : "例の変換したノード staging.stg_open" := GoogleSql.Resolved.Examples.stgItem
reading_noun exMartItem : "例の変換したノード mart.open_orders" := GoogleSql.Resolved.Examples.martItem
reading_noun exValidOrders : "例の mart.valid_orders の解析済みの文" := GoogleSql.Resolved.Examples.validOrders
reading_noun exValidOrdersQuery : "例の mart.valid_orders の変換後に期待するクエリ" := GoogleSql.Resolved.Examples.validOrdersQuery
reading_phrase exOrdersDb (stamp : String) : "例の入力（raw.orders の行、時刻の列の値は{stamp}）" := GoogleSql.Resolved.Examples.ordersDb stamp

/-! ## Declared schemas -/

reading_noun schemaModeWord : "列のモード" := Schema.Mode
reading_phrase modeRequired : "REQUIRED" := Schema.Mode.required
reading_phrase modeNullable : "NULLABLE" := Schema.Mode.nullable
reading_phrase modeRepeated : "REPEATED" := Schema.Mode.repeated
reading_noun colTypeWord : "宣言上の列型" := Schema.ColType
reading_phrase colTypeStruct (fs : List Schema.Field) : "項目{fs}の STRUCT 型" := Schema.ColType.struct fs
reading_phrase colTypeOther (name : String) : "知らない型名{name}の型" := Schema.ColType.other name
reading_phrase colTypeRange (elem : Schema.ColType) : "要素の型が{elem}の RANGE 型" := Schema.ColType.range elem
reading_phrase colTypeInt64 : "宣言の型 INT64" := Schema.ColType.int64
reading_phrase colTypeString : "宣言の型 STRING" := Schema.ColType.string
reading_phrase colTypeNumeric : "宣言の型 NUMERIC" := Schema.ColType.numeric
reading_phrase colTypeDate : "宣言の型 DATE" := Schema.ColType.date
reading_noun schemaFieldWord : "STRUCT 型の項目" := Schema.Field
reading_phrase schemaFieldMk (n : String) (t : Schema.ColType) (m : Schema.Mode) : "名前：{n}、型：{t}、モード：{m}の STRUCT の項目" := Schema.Field.mk n t m
reading_noun schemaColumnWord : "宣言された列" := Schema.Column
reading_phrase columnName (c : Schema.Column) : "{c}の列名" := c.name
reading_phrase columnType (c : Schema.Column) : "{c}の宣言された型" := c.type
reading_phrase columnMode (c : Schema.Column) : "{c}のモード" := c.mode
reading_phrase columnParams (c : Schema.Column) : "{c}の型の引数" := c.params
reading_phrase columnCollation (c : Schema.Column) : "{c}の照合順序（宣言が無ければ値なし）" := c.collation
reading_phrase columnMk (n : String) (t : Schema.ColType) (m : Schema.Mode) (ps : List Nat) (co : Option String) :
    "名前：{n}、型：{t}、モード：{m}、型の引数：{ps}、照合順序：{co}の宣言された列" := Schema.Column.mk n t m ps co
reading_phrase tableMk (n : String) (cs : List Schema.Column) : "名前：{n}、列：{cs}の入力テーブル宣言" := Schema.Table.mk n cs
reading_phrase tableKept (t : Schema.Table) : "{t}のうち値のモデルに残す列の位置の一覧" := t.kept
reading_noun valueShapeWord : "値の形" note "NULL、値、STRUCT、配列のどれか。" := Schema.Shape
reading_phrase shapeNull : "NULL の形" := Schema.Shape.null
reading_phrase shapeStruct (fs : List Schema.Shape) : "項目の値の形が{fs}の STRUCT の形" := Schema.Shape.struct fs
reading_phrase admitsOf (m : Schema.Mode) (t : Schema.ColType) (v : Schema.Shape) : "値の形{v}が、モード{m}・型{t}の宣言に許されるかどうか"
  note "REQUIRED は NULL を許さず、REPEATED は配列だけを許し、STRUCT は項目ごとにその宣言が値を許すこと。" := Schema.admits m t v
reading_phrase nullCauseOf (pm : Schema.Mode) (fs : List Schema.Field) (parent : Schema.Shape) (i : Nat) :
    "モード{pm}の親{parent}（項目の宣言は{fs}）の位置{i}の項目に値が無い理由（無ければ値なし）" := Schema.nullCause pm fs parent i
reading_phrase causeRequiredField : "REQUIRED と宣言された項目が NULL であること（違反）" := Schema.NullCause.requiredFieldNull
reading_phrase causeParentNull : "NULLABLE の親の STRUCT が NULL であること" := Schema.NullCause.parentNull
reading_phrase causeParentRequired : "REQUIRED と宣言された親の STRUCT が NULL であること（違反）" := Schema.NullCause.parentRequiredNull
reading_phrase schemaWellFormed (ts : List Schema.Table) : "{ts}が形として正しいかどうか"
  note "どのテーブルの宣言も正しく、英字の大文字と小文字を区別せずに比べて同じテーブル名の宣言が 2 つ無いこと。" := Schema.wellFormed ts
reading_phrase schemaOfJson (j : Adapter.Json) : "受け渡しの文書{j}から読んだ宣言の一覧（読めなければ理由）" := Schema.ofJson j
reading_phrase schemaToJson (ts : List Schema.Table) : "{ts}を書いた受け渡しの文書" := Schema.toJson ts
reading_phrase schemaOfBq (j : Adapter.Json) : "BigQuery のテーブルのメタデータ{j}から作ったテーブルの宣言（作れなければ理由）" := Schema.ofBigQueryTableJson j
reading_noun schemaExpectedMetadata : "受け付けるメタデータの形を述べる文" := Schema.expectedMetadata
reading_phrase colTypeOfJson (fuel : Nat) (j : Adapter.Json) : "受け渡しの形式の{j}から読んだ型（入れ子の深さの残りは{fuel}、読めなければ理由）" := Schema.ColType.ofJson fuel j
reading_phrase fieldOfJsonOf (fuel : Nat) (j : Adapter.Json) : "メタデータの項目{j}から読んだ名前・型・モード・型の引数・照合順序（入れ子の深さの残りは{fuel}、読めなければ理由）" := Schema.fieldOfJson fuel j
reading_phrase schemaMaxDepth : "型の入れ子の深さの上限" := Schema.maxDepth
reading_phrase schemasFormatWord : "宣言の受け渡しの形式の名前" := Schema.schemasFormat
reading_phrase schemaIsOk {α : Type} [DecidableEq α] (r : Except String α) (x : α) : "{r}が値{x}であるかどうか" := Schema.isOk r x
reading_phrase schemaIsError {α : Type} (r : Except String α) (e : String) : "{r}が文{e}の拒否であるかどうか" := Schema.isError r e
reading_noun exampleTablesWord : "例に使う宣言の一覧" := Schema.exampleTables
reading_noun exampleMetadataWord : "例に使う架空のメタデータ" := Schema.exampleMetadata

/-! ## The translation -/

reading_phrase catalogOfDecl (schemas : List Schema.Table) : "{schemas}が与える、値のモデルのテーブルごとの列の型" := Translate.catalogOf schemas
reading_phrase translatedOf (S : List Schema.Table) (items : List Translate.Item) : "{items}は、宣言{S}のもとで順に変換されたものである"
  note "どのノードも、変換に使った宣言はその時点の宣言の中のもので、変換がその文を受け付けてそのクエリを返し、出力の列はその文から導出したもの。次のノードからは、このノードの宣言が加わる。" := Translate.Translated S items
reading_phrase translateModel (items : List Translate.Item) : "{items}の、全件置換のノードからなる形式モデル" := Translate.model items
reading_phrase translateStmts (items : List Translate.Item) : "{items}の解決済みの文の並び" := Translate.stmts items
reading_phrase nodeMeaningOf (env : Env) : "{env}のもとでのクエリの意味によるノードの実行の意味" := Translate.nodeMeaning env
reading_phrase closureStmtsSemOf {U : Type} (env : Env) (L : GoogleSql.Resolved.Layout) (stmts : List (String × Translate.Stmt)) (target : String) :
    "{env}のもとで、テーブルとビューを作る文{stmts}の、{target}についての意味（取り出す配置は{L}）" := Translate.closureStmtsSem (U := U) env L stmts target
reading_phrase stmtsSemRuns {U : Type} (env : Env) (L : GoogleSql.Resolved.Layout) (stmts : List (String × GoogleSql.Resolved.QueryStmt)) (target : String)
    (db : GoogleSql.Resolved.FullDb U) (o : Outcome GoogleSql.Table) :
    "{o}は、{env}のもとで{stmts}を{db}に対して順に実行し、{target}を配置{L}で値のモデルに取り出したときに許される結果である" := Translate.stmtsSem env L stmts target db o
reading_phrase closureStmtsRuns {U : Type} (env : Env) (L : GoogleSql.Resolved.Layout) (stmts : List (String × Translate.Stmt)) (target : String)
    (db : GoogleSql.Resolved.FullDb U) (o : Outcome GoogleSql.Table) :
    "{o}は、{env}のもとで{stmts}（テーブルとビューを作る文）を{db}に対して実行したときの、{target}について許される結果である（取り出す配置は{L}）" := Translate.closureStmtsSem env L stmts target db o
reading_phrase runStmtsOf {U : Type} (env : Env) (stmts : List (String × GoogleSql.Resolved.QueryStmt)) (db : GoogleSql.Resolved.FullDb U) (o : Outcome (GoogleSql.Resolved.FullDb U)) :
    "{o}は、{env}のもとで{stmts}を{db}に対して順に実行したときに許される結果である" := Translate.RunStmts env stmts db o
reading_phrase eraseOutcomeOf {U : Type} (L : GoogleSql.Resolved.Layout) (o : Outcome (GoogleSql.Resolved.FullDb U)) : "{o}を配置{L}で値のモデルのデータベースの結果にしたもの" := Translate.eraseOutcome L o
reading_phrase itemStmt (it : Translate.Item) : "{it}の解決済みの文" := it.stmt
reading_phrase itemTables (it : Translate.Item) : "{it}の変換に使った宣言" := it.tables
reading_phrase scanTablesOf (sc : GoogleSql.Resolved.Scan) : "走査の木{sc}が読むテーブルの名前" := Translate.scanTables sc
reading_phrase closureStmtsOf (items : List Translate.Item) : "{items}の、テーブルとビューを作る文の並び" := Translate.closureStmts items
reading_phrase translationItems (t : Translate.Translation) : "{t}の変換したノードの並び" := t.items
reading_phrase translationStmts (t : Translate.Translation) : "{t}のテーブルとビューを作る文の並び" := t.stmts
reading_phrase translationNodes (t : Translate.Translation) : "{t}のノードごとの答えの並び" := t.nodes
reading_noun nodeOutWord : "変換の答えのノード" := Translate.NodeOut
reading_phrase nodeOutName (n : Translate.NodeOut) : "{n}のノード名" := n.name
reading_phrase nodeOutStmt (n : Translate.NodeOut) : "{n}の解決済みの文" := n.stmt
reading_phrase establishedOf (i : Translate.StepInput) (t : Translate.Translation) : "{t}は、{i}について、渡す前に確かめる性質をすべて満たす"
  note "意味保存の定理の前提のすべてと、渡す前の検査と、各ノードの文の出どころ。その変換結果がその入力から実際に渡されたことまでは述べない。" := Translate.Established i t
reading_noun finalWord : "実行の終わりの出力" := Translate.Final
reading_phrase finalExit (f : Translate.Final) : "{f}の出す終了コード" := f.exit
reading_phrase finalStdout (f : Translate.Final) : "{f}の標準出力" := f.stdout
reading_phrase finalFile (f : Translate.Final) : "{f}の書くファイル" := f.file
reading_phrase interruptedFinalOf (limits : Cli.Limits) (k : Cli.LimitKind) (s : Cli.LimitSeen) : "{k}の上限に達した実行の終わり（上限の一式は{limits}、分かっていることは{s}）" := Translate.interruptedFinal limits k s
reading_noun stepOutputWord : "変換の1段の答え" := Translate.StepOutput
reading_phrase stepFinal (o : Translate.StepOutput) (rm : Adapter.Answer → String) : "{o}をシェルが出す形にした実行の終わり（読み取りの答えの文は{rm}で作り、まだ終わらなければ値なし）" := o.final? rm
reading_noun responseWord : "以前の段の要求への答え" := Translate.Response
reading_phrase responseId (r : Translate.Response) : "{r}の要求の識別名" := r.id
reading_phrase responseReply (r : Translate.Response) : "{r}の中身" := r.reply
reading_phrase replyAnswer (status : Nat) (payload : ByteArray) : "状態：{status}、内容：{payload}の解析器の答え" := Translate.Reply.answer status payload
reading_phrase stepResponses (i : Translate.StepInput) : "{i}の以前の要求への答えの一覧" := i.responses
reading_phrase stepDescriptor (i : Translate.StepInput) : "{i}の記述の集まりのバイト列" := i.descriptor
reading_phrase analyzeIdOf (node : String) : "ノード{node}の解析の要求の識別名" := Translate.analyzeId node
reading_phrase staticOf (sha : ByteArray → String) (i : Translate.StepInput) : "{i}についての判定の 1 から 5 までの結果（SHA-256 は{sha}で求める）" := Translate.static sha i

/-! ## Protocol buffers -/

reading_phrase decodeOf (ds : Proto.Descriptors) (type : String) (b : ByteArray) : "{ds}に照らして{b}を型{type}のメッセージとして読んだもの（読めなければ理由）" := Proto.decode ds type b
reading_phrase wireEquivOf (ds : Proto.Descriptors) (type : String) (a b : ByteArray) : "{a}と{b}は、{ds}の型{type}のメッセージとして同じ内容を運ぶ"
  note "違ってよいのは、可変長整数の長さ、番号の異なるレコードの前後、繰り返しの数値フィールドを packed で書くかどうかだけ。" := Proto.WireEquiv ds type a b
reading_phrase encodesOf (ds : Proto.Descriptors) (type : String) (m : Proto.Msg) (b : ByteArray) : "{b}は、{ds}の型{type}のメッセージ{m}の 1 つの符号化である" := Proto.Encodes ds type m b
reading_phrase ofFileDescriptorSetOf (b : ByteArray) : "直列化された FileDescriptorSet{b}から作った型の表（作れなければ理由）" := Proto.Descriptors.ofFileDescriptorSet b
reading_phrase descriptorsWf (ds : Proto.Descriptors) : "{ds}は、名前と番号で取り違えの起きない形かどうか" := ds.wf
reading_phrase descriptorsMessages (ds : Proto.Descriptors) : "{ds}のメッセージ型の記述の並び" := ds.messages
reading_phrase messageIndexOf (ds : Proto.Descriptors) (name : String) : "{ds}の中の、名前{name}のメッセージ型の位置（無ければ値なし）" := ds.messageIndex? name
reading_noun msgDescWord : "メッセージ型の記述" := Proto.MsgDesc
reading_phrase msgDescShape (md : Proto.MsgDesc) (number : Nat) : "{md}の番号{number}のレコードの読み方の種類" := md.shape number
reading_phrase protoShapeMessage (i : Nat) : "レコード 1 つを表の{i}番目の型の入れ子のメッセージ 1 つとして読む読み方" := Proto.Shape.message i
reading_phrase protoShapeElements (sh : Proto.Shape) (ws es : List Proto.Wire.WireVal) : "読み方{sh}のレコードの並び{ws}が運ぶ要素の並びは{es}である" := sh.elements ws es
reading_phrase occurrencesOf (fs : List (Nat × Proto.Wire.WireVal)) (k : Nat) : "{fs}の中の番号{k}のレコードの値を現れた順に並べたもの" := Proto.occurrences fs k
reading_phrase msgFields (m : Proto.Msg) : "{m}の現れたフィールドの並び" := m.fields
reading_noun wireValWord : "ワイヤ形式のフィールドの値" := Proto.Wire.WireVal
reading_noun wireItemWord : "読み取り途中のフィールドの値" := Proto.Wire.Item
reading_phrase wireParse (b : ByteArray) : "{b}を読んだフィールド（番号と値）の並び（読めなければ理由）" := Proto.Wire.parse b
reading_phrase wireParseRange (b : ByteArray) (start stop : Nat) : "{b}の範囲{start}から{stop}までを読んだフィールドの並び（読めなければ理由）" := Proto.Wire.parseRange b start stop
reading_phrase wireIsFields (fs : List (Nat × Proto.Wire.WireVal)) (bs : List UInt8) : "{bs}は、フィールドの並び{fs}のレコードを隙間なく並べたものである" := Proto.Wire.IsFields fs bs
reading_phrase wireItemToVal (b : ByteArray) (it : Proto.Wire.Item) : "{b}から中身を取り出した{it}の値" := it.toVal b
reading_phrase wireSeg (b : ByteArray) (start stop : Nat) : "{b}の範囲{start}から{stop}までのバイトの並び" := Proto.Wire.seg b start stop

end Flowtract.Words
