import Flowtract.Words.Engine
import Flowtract.GoogleSql.Analyzer.Request
import Flowtract.Adapter.Read
import Flowtract.Adapter.Dataform
import Flowtract.Proto.Faithful
import Flowtract.Proto.WireSound
import Flowtract.Schema.Import
import Flowtract.Schema.Nested
import Flowtract.GoogleSql.Tree.Examples
import Flowtract.Translate

/-!
# Flowtract.Words.EngineMore — more words for the definitions of the verification engine

The second part of `Flowtract.Words.Engine`: the names that the readings of the propositions
listed under requirements still showed as Lean names after the first round. Each entry was
written after reading its definition, as in `Flowtract.Words.Engine`; the words say what the
definition means as far as a reader needs it to follow a sentence.
-/

namespace Flowtract.Words

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core Flowtract.Pipeline

/-! ## The SQL model: functions, signatures, the registry -/

reading_phrase valueHasType (v : Value) (t : SqlType) : "{v}は型{t}を持つ"
  note "NULL はどの型も持つ。NULL でない値は、その中身の型を持つ（INT64 なら範囲内の整数）。" := v.HasType t
reading_phrase int64MinWord : "INT64 の最小値" := int64Min

/-! ## Statements that write a table -/


/-! ## The model of a pipeline -/

reading_noun expectedTableWord : "既存のテーブルの期待されるスキーマ" := ExpectedTable
reading_phrase expectedName (e : ExpectedTable) : "{e}のテーブル名" := e.table

/-! ## The dependency graph -/

reading_phrase graphDeclare (g : Dependency.Graph) (n d : String) : "{g}で、ノード{n}の依存先の宣言に{d}を加えたもの" := g.declare n d
reading_phrase nodeAllRefs (nd : Dependency.Node) : "{nd}の SQL の中の参照の全部（作成のクエリと、あれば増分クエリ）" := nd.allRefs
reading_phrase nodeDeclaredUnsupported (nd : Dependency.Node) : "{nd}の未定義の宣言機能の一覧" := nd.declaredUnsupported
reading_phrase nodeAliases (nd : Dependency.Node) : "{nd}のノードの別名の一覧" := nd.aliases
reading_noun nodeKindWord : "ノードの種別" := Dependency.NodeKind
reading_phrase graphMk (ns : List Dependency.Node) (ss : List String) : "ノード：{ns}、ソース名：{ss}からなる依存グラフ" := Dependency.Graph.mk ns ss
reading_phrase depNodeMk (name : String) (k : Dependency.NodeKind) (al deps refs : List String) (dg : String) (inc : Option (List String)) (du ld : List (String × String)) (si : List String) :
    "名前：{name}、種別：{k}、別名：{al}、宣言された依存先：{deps}、作成のクエリ（と、別に持つ全件更新のクエリ）の参照：{refs}、実装の識別値：{dg}、増分クエリの参照：{inc}、未定義の宣言機能：{du}、依存先に挙げる、操作が残すテーブルとその操作の組：{ld}、そのテーブルの代わりに入っているだけの操作：{si}の依存グラフのノード" :=
  Dependency.Node.mk name k al deps refs dg inc du ld si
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
    (inc : Option Adapter.RawIncremental) (du : List (String × String)) (od : List String) :
    "名前{name}、種別{k}、別名{al}、依存先{deps}、順序だけの依存先{od}、コンパイル済みSQL{sql}、増分更新の宣言{inc}、意味未定義の機能{du}の読み取ったノード" :=
  Adapter.RawNode.mk name k al deps sql inc du od
reading_phrase rawDefinition (n : Adapter.RawNode) : "{n}のコンパイル済みの定義" := n.definition
reading_phrase rawIdentityText (n : Adapter.RawNode) : "{n}の識別値を計算する文字列（名前とコンパイル済みの定義）" := n.identityText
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
reading_phrase definitionServes (d : Adapter.Definition) : "{d}のマテリアライズドビューが返してよい行の新しさ" := d.serves
reading_phrase rawServes (n : Adapter.RawNode) : "{n}のマテリアライズドビューが返してよい行の新しさ" := n.serves
reading_noun freshnessWord : "マテリアライズドビューが返してよい行の新しさ" := Adapter.Freshness
reading_noun freshnessCurrent : "読んだ時点の行だけ" := Adapter.Freshness.current
reading_noun freshnessOlder : "もとのテーブルより古い行でもよい" := Adapter.Freshness.older
reading_noun freshnessOlderByPartition : "もとのテーブルより古い行でもよく、パーティションごとに時点が違ってもよい" := Adapter.Freshness.olderByPartition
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
reading_phrase supportedNodeKindOf (k : Dependency.NodeKind) : "{k}が対応している種別（テーブル、ビュー、マテリアライズドビュー、増分更新、操作）かどうか" := Adapter.supportedNodeKind k
reading_phrase toGraphOf (refs : String → List String) (h : Adapter.Definition → Digest) (e : Adapter.Content) :
    "{e}を写した共通の依存グラフ（SQL の参照は{refs}、定義の識別値は{h}で求める）" := Adapter.toGraph refs h e
reading_phrase adapterConsistent (e : Adapter.Content) : "{e}は、読み取った内容として整合している"
  note "対応している種別のどのノードにもコンパイル済み SQL があり（テーブルは、それを作るプログラムでもよい）、ノード名に重複が無く、依存先はノードかソースで、ノードでもソースでもある名前が無く、増分更新の宣言に欠落が無く、依存に循環が無い。" := Adapter.Consistent e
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
reading_phrase outsideUnanalysedOf (e : Adapter.Content) (C : List String) : "{e}の中で閉包{C}の外にあって、中身を確かめていないものの一覧" := Adapter.outsideUnanalysed e C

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
reading_phrase dataformIsJitTable (t : Adapter.Json) : "Dataform のテーブル{t}が、実行時にプログラムがクエリを作る通常のテーブルかどうか" := Adapter.Dataform.isJitTable t
reading_phrase dataformJitText (j t : Adapter.Json) : "文書{j}のテーブル{t}のクエリを作るプログラムと、その入力の設定" := Adapter.Dataform.jitText j t
reading_phrase dataformJitReasons (t : Adapter.Json) : "実行時にコンパイルされるテーブル{t}の、対応範囲の外にある理由の一覧" := Adapter.Dataform.jitReasons t
reading_phrase dataformAtRun (j t : Adapter.Json) (n : Adapter.RawNode) : "{n}を、文書{j}のテーブル{t}がプログラムの作るものなら、そのプログラムを持つテーブルに直したもの" := Adapter.Dataform.atRun j t n
reading_phrase dataformTableKind (t : Adapter.Json) : "Dataform のテーブル{t}を読み取り結果に入れるときの種別" := Adapter.Dataform.tableKind t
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
reading_phrase dbtIsProgramTable (e : Adapter.Json) : "dbt の要素{e}が、プログラムによってテーブルを作るモデルかどうか" := Adapter.Dbt.isProgramTable e
reading_phrase dbtProgramText (e : Adapter.Json) : "dbt のモデル{e}のテーブルを作るプログラムと、モデルの設定の全体" := Adapter.Dbt.programText e
reading_phrase dbtProgramReasons (ctx : Adapter.Dbt.Context) (inc fr : Option Adapter.Json) (e : Adapter.Json) :
    "プログラムがテーブルを作るモデル{e}の、対応範囲の外にある理由の一覧（文脈は{ctx}、増分の状態のマニフェストは{inc}、全件更新のものは{fr}）" := Adapter.Dbt.programReasons ctx inc fr e
reading_phrase dbtProgramAt (ctx : Adapter.Dbt.Context) (inc fr : Option Adapter.Json) (e : Adapter.Json) (n : Adapter.RawNode) :
    "{n}を、dbt の要素{e}がプログラムによってテーブルを作るモデルなら、そのプログラムを持つテーブルに直したもの（文脈は{ctx}、増分の状態のマニフェストは{inc}、全件更新のものは{fr}）" := Adapter.Dbt.programAt ctx inc fr e n
reading_phrase dbtReadKind (inc fr : Option Adapter.Json) (e : Adapter.Json) :
    "dbt の要素{e}を読み取ったノードの種別（増分の状態のマニフェストは{inc}、全件更新のものは{fr}）"
  note "プログラムがテーブルを作るモデルはテーブル。ほかは、読み取り結果に入れるときの種別のまま。" := Adapter.Dbt.kindRead inc fr e
reading_phrase dbtModelNode (ctx : Adapter.Dbt.Context) (inc fr : Option Adapter.Json) (e : Adapter.Json) :
    "dbt の nodes の要素{e}から読み取ったノード（文脈は{ctx}、増分の状態のマニフェストは{inc}、全件更新のものは{fr}）" := Adapter.Dbt.modelNode ctx inc fr e
reading_phrase dbtIsSnapshot (e : Adapter.Json) : "dbt の要素{e}が snapshot かどうか" := Adapter.Dbt.isSnapshot e
reading_phrase dbtSnapshotNode (ctx : Adapter.Dbt.Context) (inc fr : Option Adapter.Json) (e : Adapter.Json) :
    "dbt の snapshot{e}から読み取ったノード（文脈は{ctx}、増分の状態のマニフェストは{inc}、全件更新のものは{fr}）" := Adapter.Dbt.snapshotNode ctx inc fr e
reading_phrase dbtSnapshotOf (e : Adapter.Json) : "dbt の snapshot{e}の、作成と更新の文を書くもとになる宣言（読めなければ値なし）" := Adapter.Dbt.snapshotOf e
reading_phrase dbtSnapshotFields : "dbt の snapshot の設定のキーの表" := Adapter.Dbt.snapshotFields
reading_phrase dbtSnapshotFacts : "どの snapshot についても外で確認する事実の一覧" := Adapter.Dbt.snapshotFacts
reading_phrase snapshotCreation (u : Adapter.SnapshotUpdate) (q : String) : "クエリ{q}の行に、宣言{u}に従って dbt の列を加えたクエリ" := Adapter.SnapshotUpdate.creation u q
reading_phrase snapshotStatement (u : Adapter.SnapshotUpdate) : "snapshot の宣言{u}から書く更新の文" := Adapter.UpdateStatement.snapshot u
reading_noun snapshotUpdateWord : "snapshot の宣言" := Adapter.SnapshotUpdate
reading_phrase dbtNameOf (leaf : String) (e : Adapter.Json) : "dbt の要素{e}の名前（relation_name があり、データベース・スキーマ・テーブル名がそろえばそれらを連結した名前、そうでなければ識別名、テーブル名は名前{leaf}の項目から）" := Adapter.Dbt.nameOf leaf e
reading_phrase dbtIdOf (e : Adapter.Json) : "dbt の要素{e}の識別名（unique_id）" := Adapter.Dbt.idOf e
reading_phrase dbtConfigOf (e : Adapter.Json) : "dbt の要素{e}の設定（config）" := Adapter.Dbt.configOf e
reading_phrase dbtStrategyOf (e : Adapter.Json) : "dbt の要素{e}に書かれた、増分更新の方式の名前（書かれていないか、空の文字列なら、値なし）" := Adapter.Dbt.strategyOf e
reading_phrase dbtDepsOf (ctx : Adapter.Dbt.Context) (e : Adapter.Json) : "dbt の要素{e}の宣言された依存先の名前の一覧（文脈は{ctx}）" := Adapter.Dbt.depsOf ctx e
reading_phrase dbtIdMap (m : Adapter.Json) : "マニフェスト{m}の、識別名から名前への対応表" := Adapter.Dbt.idMap m
reading_phrase dbtAlwaysRebuilt (e : Adapter.Json) : "dbt のモデル{e}が、どの実行でも、作成のクエリの結果で作り直されるかどうか"
  note "full_refresh が true で、方式が、書かれていないか merge か insert_overwrite のとき。" := Adapter.Dbt.alwaysRebuilt e
reading_phrase dbtNodeNames (m : Adapter.Json) : "マニフェスト{m}の nodes の要素の名前の一覧" := Adapter.Dbt.nodeNames m
reading_phrase dbtSourceName (names : List String) (e : Adapter.Json) : "dbt のソース{e}を運ぶ名前（ノードの名前の一覧{names}に同じ名前があれば識別名）" := Adapter.Dbt.sourceName names e
reading_phrase dbtIsSeed (e : Adapter.Json) : "dbt の要素{e}がシード（CSV のファイルから行を読み込むテーブル）かどうか" := Adapter.Dbt.isSeed e
reading_phrase dbtProblemsOfSeed (e : Adapter.Json) : "dbt のシード{e}が対応範囲の外にある理由の一覧" := Adapter.Dbt.problemsOfSeed e
reading_phrase dbtSeedTable (e : Adapter.Json) : "dbt のシード{e}のテーブルについて成果物に書かれていること" := Adapter.Dbt.seedTable e
reading_phrase dbtSeedPremise (e : Adapter.Json) : "dbt のシード{e}の読み込みについて確認を求める文" := Adapter.Dbt.seedPremise e
reading_noun fileTableWord : "ファイルから読み込まれるテーブル" := Adapter.FileTable
reading_phrase fileTableName (t : Adapter.FileTable) : "{t}の名前" := t.name
reading_phrase dbtOtherEntry (o : Option Adapter.Json) (id : String) : "ほかのコンパイル結果のマニフェスト{o}にある、識別名{id}のノード（無ければ値なし）" := Adapter.Dbt.otherEntry o id
reading_phrase dbtHeaderOf (e : Adapter.Json) : "dbt のモデル{e}の sql_header（無ければ値なし）" := Adapter.Dbt.headerOf e
reading_phrase dbtChangedSettings (e o : Adapter.Json) : "dbt の同じモデルの、2 つのコンパイル結果の要素{e}と{o}で値が違う設定のキーの一覧（効果が無いキーと sql_header を除く）" := Adapter.Dbt.changedSettings e o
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
    "dbt の要素{e}の、コンパイル結果どうしの違いのうち、形式モデルが表せないものの一覧（増分の状態のマニフェストは{inc}、全件更新のものは{fr}）" := Adapter.Dbt.flagDependence inc fr e
reading_phrase dbtIsTableOrView (e : Adapter.Json) : "dbt の要素{e}がテーブルかビューのモデルかどうか" := Adapter.Dbt.isTableOrView e
reading_phrase dbtIsIncremental (e : Adapter.Json) : "dbt の要素{e}が増分更新のモデルかどうか" := Adapter.Dbt.isIncrementalModel e
reading_phrase dbtNodeFields : "対応している種別の dbt のモデルのキーの表" := Adapter.Dbt.nodeFields
reading_phrase dbtConfigFieldsOf (k : Dependency.NodeKind) : "種別{k}の dbt のモデルの設定のキーの表" := Adapter.Dbt.configFields k
reading_phrase dbtNested (custom : Bool) (e : Adapter.Json) : "dbt のモデル{e}の中のオブジェクトについての、対応範囲の外にある理由の一覧（規則が知らないキーを受け入れるか：{custom}）" := Adapter.Dbt.nestedUnsupported custom e
reading_phrase dbtIsBuiltinMacro (e : Adapter.Json) : "マクロの要素{e}が組み込みのパッケージのものかどうか" := Adapter.Dbt.isBuiltinMacro e
reading_phrase dbtReplacesBuiltin (bases : List String) (name : Option String) : "名前{name}のマクロが、組み込みのマクロの名前{bases}から見て、組み込みのマクロに取って代わりうるかどうか" := Adapter.Dbt.replacesBuiltin bases name
reading_phrase dbtBuiltinBases (m : Adapter.Json) : "マニフェスト{m}の組み込みのマクロの、接頭辞を除いた名前の一覧" := Adapter.Dbt.builtinBases m

/-! ### The operation `read` -/

reading_noun warningWord : "読み取りの警告" := Adapter.Warning
reading_phrase warningCode (w : Adapter.Warning) : "{w}の種類の語" := w.code
reading_phrase warningSubject (w : Adapter.Warning) : "{w}の対象の名前" := w.subject
reading_phrase readingWarnings (r : Adapter.Reading) : "{r}の警告の一覧" := r.warnings
reading_phrase readingFileTables (r : Adapter.Reading) : "{r}の、ファイルから読み込まれるテーブルの一覧" := r.fileTables
reading_phrase readingRestingTables (r : Adapter.Reading) : "{r}の、無効にされていて実行が書き込まないテーブルの名前の一覧" := r.restingTables
reading_phrase readingPointers (r : Adapter.Reading) : "{r}の、ノードのほかにツールが書くビューの名前と、もとのノードの名前の一覧" := r.pointers
reading_phrase readingLinked (r : Adapter.Reading) (ts : List Schema.Table) : "{r}のノードに、順序の決まっている依存先と、{ts}で宣言された前までの実行の内容と、関数の定義と、名前の重なりによる理由を加えたもの" := r.linked ts
reading_phrase readingProjectInputs (r : Adapter.Reading) : "{r}の、入力として読む dbt のシードと Dataform の無効なテーブルの名前の一覧" := r.projectInputs
reading_phrase dataformIsResting (j t : Adapter.Json) : "成果物{j}のテーブル{t}を、ノードではなく入力テーブルとして読むかどうか"
  note "無効にされたテーブルか増分テーブルで、キーと名前についてほかに対応範囲外の理由が無く、名前が文書に一度だけ現れるもの。実行しても何も書き込まれない。" := Adapter.Dataform.isResting j t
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
reading_phrase columnMk (n : String) (t : Schema.ColType) (m : Schema.Mode) (ps : List Nat) (co : Option String) (p : Bool) :
    "名前：{n}、型：{t}、モード：{m}、型の引数：{ps}、照合順序：{co}、疑似列であるか：{p}の宣言された列" := Schema.Column.mk n t m ps co p
reading_phrase columnPseudo (c : Schema.Column) : "{c}が疑似列であるか" := c.pseudo
reading_phrase tableWildcard (t : Schema.Table) : "{t}がワイルドカードテーブルの宣言であるか" := t.wildcard
reading_phrase tableMk (n : String) (cs : List Schema.Column) (x : Schema.Expiry) (o : Bool) : "名前：{n}、列：{cs}、期限で消えうる行：{x}、外部テーブルであるか：{o}の入力テーブル宣言" := Schema.Table.mk n cs x o
reading_phrase tableExternal (t : Schema.Table) : "{t}が外部テーブルの宣言であるか" := t.external
reading_phrase tableFilesOk (t : Schema.Table) : "{t}が、行をファイルかほかのシステムから読むテーブルの宣言なら、REQUIRED を持たず、ワイルドカードでもないかどうか" := t.filesOk
reading_phrase tableFromOutside (t : Schema.Table) : "{t}が、行をファイルかほかのシステムから読むテーブルの宣言であるかどうか" := t.fromOutside
reading_phrase tableExpires (t : Schema.Table) : "{t}の、期限で消えうる行" := t.expires
reading_noun valueShapeWord : "値の形" note "NULL、値、STRUCT、配列のどれか。" := Schema.Shape
reading_phrase shapeNull : "NULL の形" := Schema.Shape.null
reading_phrase shapeStruct (fs : List Schema.Shape) : "項目の値の形が{fs}の STRUCT の形" := Schema.Shape.struct fs
reading_phrase admitsOf (m : Schema.Mode) (t : Schema.ColType) (v : Schema.Shape) : "値の形{v}が、モード{m}・型{t}の宣言に許されるかどうか"
  note "REQUIRED は NULL を許さず、REPEATED は配列だけを許し、STRUCT は項目ごとにその宣言が値を許すこと。" := Schema.admits m t v
reading_phrase requiredAtOf (fs : List Schema.Field) (p : List String) : "項目{fs}の STRUCT の中で、名前の並び{p}が指す項目が REQUIRED と宣言されている"
  note "並びは、外側の項目から順に、その項目までの名前。" := Schema.RequiredAt fs p
reading_phrase requiredPathsOf (fs : List Schema.Field) : "項目{fs}の STRUCT の中で REQUIRED と宣言された項目の、外側からの名前の並びの一覧" := Schema.Field.requiredPaths fs
reading_phrase nullCauseOf (pm : Schema.Mode) (fs : List Schema.Field) (parent : Schema.Shape) (i : Nat) :
    "モード{pm}の親{parent}（項目の宣言は{fs}）の位置{i}の項目に値が無い理由（無ければ値なし）" := Schema.nullCause pm fs parent i
reading_phrase causeRequiredField : "REQUIRED と宣言された項目が NULL であること（違反）" := Schema.NullCause.requiredFieldNull
reading_phrase causeParentNull : "NULLABLE の親の STRUCT が NULL であること" := Schema.NullCause.parentNull
reading_phrase causeParentRequired : "REQUIRED と宣言された親の STRUCT が NULL であること（違反）" := Schema.NullCause.parentRequiredNull
reading_phrase schemaWellFormed (ts : List Schema.Table) : "{ts}が形として正しいかどうか"
  note "どのテーブルの宣言も正しく、英字の大文字と小文字を区別せずに比べて同じテーブル名の宣言が 2 つ無いこと。" := Schema.wellFormed ts
reading_phrase schemaOfJson (j : Adapter.Json) : "受け渡しの文書{j}から読んだ宣言の一覧（読めなければ理由）" := Schema.ofJson j
reading_phrase schemaToJson (ts : List Schema.Table) : "{ts}を書いた受け渡しの文書" := Schema.toJson ts
reading_noun sourceMembersWord : "外部のソースの説明の、公式の項目の一覧と扱い" := Schema.sourceMembers
reading_noun namingFormatsWord : "疑似列 _FILE_NAME を持つファイルの形式の一覧" := Schema.namingFormats
reading_phrase unknownSourceOf (j : Adapter.Json) : "メタデータ{j}の、外部のソースの説明にある、知らない項目" := Schema.unknownSource j
reading_noun viewNoteWord : "入力がビューであるときの注記" := Schema.viewNote
reading_phrase sourceFormatOf (j : Adapter.Json) : "メタデータ{j}が述べるファイルの形式" := Schema.sourceFormat? j
reading_phrase namesFilesOf (j : Adapter.Json) : "メタデータ{j}が、疑似列 _FILE_NAME を持つ外部テーブルのものであるか" := Schema.namesFiles j
reading_phrase fileColumnsOf (j : Adapter.Json) : "メタデータ{j}の外部テーブルの疑似列（形式が _FILE_NAME を持つときだけ）" := Schema.fileColumns j
reading_phrase columnsOfMeta (j : Adapter.Json) : "メタデータ{j}の、列を述べる項目" := Schema.columnsOf j
reading_phrase columnsMissingOf (j : Adapter.Json) : "メタデータ{j}が列を述べないことを断る理由" := Schema.columnsMissing j
reading_phrase demandsFilterOf (j : Adapter.Json) : "メタデータ{j}のテーブルを、分割の列で絞らずに読むと失敗するか" := Schema.demandsFilter j
reading_phrase notesOfSourceOf (j : Adapter.Json) : "外部テーブルのメタデータ{j}が、行の読み方について述べることのうち、確かめるべきもの" := Schema.notesOfSource j
reading_phrase noFileNameOf (s : Option String) : "形式{s}の外部テーブルに、疑似列 _FILE_NAME を宣言しないことの注記" := Schema.noFileName s
reading_phrase saysOf (j : Adapter.Json) (k : String) : "{j}の項目{k}が真であるか" := Schema.says j k
reading_phrase tableDeclaredOf (t : Schema.Table) : "読み取ったテーブル{t}から作る宣言（作れなければ理由）" := t.declared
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

/-! ## Protocol buffers -/

reading_phrase decodeOf (ds : Proto.Descriptors) (type : String) (b : ByteArray) : "{ds}に照らして{b}を型{type}のメッセージとして読んだもの（読めなければ理由）" := Proto.decode ds type b
reading_phrase wireEquivOf (ds : Proto.Descriptors) (type : String) (a b : ByteArray) : "{a}と{b}は、{ds}の型{type}のメッセージとして同じ内容を運ぶ"
  note "違ってよいのは、可変長整数の長さ、番号の異なるレコードの前後、繰り返しの数値フィールドを packed で書くかどうかだけ。" := Proto.WireEquiv ds type a b
reading_phrase encodesOf (ds : Proto.Descriptors) (type : String) (m : Proto.Msg) (b : ByteArray) : "{b}は、{ds}の型{type}のメッセージ{m}の 1 つの符号化である" := Proto.Encodes ds type m b
reading_phrase ofFileDescriptorSetOf (b : ByteArray) : "直列化された FileDescriptorSet{b}から作った型の表（作れなければ理由）" := Proto.Descriptors.ofFileDescriptorSet b
reading_phrase descriptorsOrder (ds : Proto.Descriptors) (l : List String) : "型{l}のそれぞれの、{ds}での、項目が互いに排他かどうかと、項目の名前の並び" := ds.orderOf l
reading_noun pinnedOrderWords : "読み取りの規則が拠る、メッセージの型の項目の順の一覧" note "型の名前と、項目が互いに排他かどうかと、項目の名前。" := GoogleSql.Analyzer.pinnedOrder
reading_phrase checkBundleWords (sha : ByteArray → String) (i : Translate.StepInput) : "{i}の解析器・ランタイム・型の表が、この版のためのものかどうかの検査の結果（SHA-256 は{sha}で求める）" := Translate.checkBundle sha i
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

/-! ### The trees of the examples -/

reading_phrase exTreeColumn (i : Nat) (t : String) : "識別番号{i}、型{t}の例の列" := GoogleSql.Tree.Examples.c i t
reading_phrase exTreeHead (cs : List GoogleSql.Tree.Col) : "列{cs}を出力する例の先頭部" := GoogleSql.Tree.Examples.hd cs
reading_phrase exTreeRow (vs : List GoogleSql.Core.Value) : "どの列にも値がある例の行{vs}" := GoogleSql.Tree.Examples.st vs
reading_noun exTreeTables : "例のテーブルの内容" note "テーブル a は 10 と 20 の 2 行、b は FALSE と NULL の 2 行、e は空。" := GoogleSql.Tree.Examples.tables
reading_noun exTreeA : "例のテーブル a の走査" := GoogleSql.Tree.Examples.a
reading_noun exTreeB : "例のテーブル b の走査" := GoogleSql.Tree.Examples.b
reading_noun exTreeE : "例の空のテーブル e の走査" := GoogleSql.Tree.Examples.e

/-! ## The settings of materialized views -/

reading_noun dataformMaterializedOptionFields : "additionalOptions に書けるマテリアライズドビューのオプションの表" := Adapter.Dataform.materializedOptionFields
reading_phrase dataformOptionsOf (a : Adapter.Json) : "Dataform のアクション{a}の additionalOptions に使うオプションの表" := Adapter.Dataform.optionsOf a
reading_phrase dataformMaterializedProblems (t : Adapter.Json) : "Dataform のビューかマテリアライズドビュー{t}の設定のうち、文を失敗させるものの一覧" := Adapter.Dataform.materializedProblems t
reading_phrase dataformDescribedColumns (t : Adapter.Json) : "Dataform のテーブル{t}の列の記述の一覧" := Adapter.Dataform.describedColumns t
reading_phrase dataformDescribedProblems (t : Adapter.Json) : "Dataform のマテリアライズドビュー{t}の列の記述のうち、BigQuery が断るもの" := Adapter.Dataform.describedProblems t
reading_phrase dataformOddBlank (s : String) : "{s}が、空白だけではないが、目に見える ASCII の文字を含まないかどうか" := Adapter.Dataform.oddBlank s
reading_phrase dataformOddTexts (o : Adapter.Json) (ks : List String) : "{o}の{ks}に書かれた SQL のうち、目に見える ASCII の文字を含まないもの" := Adapter.Dataform.oddTexts o ks
reading_phrase dataformAroundKeys : "Dataform のテーブルの前後に送る SQL の書かれるキー" := Adapter.Dataform.aroundKeys
reading_phrase dataformViewPremises (t : Adapter.Json) : "Dataform の論理ビュー{t}の列のポリシータグについて、外で確認する事実の一覧" := Adapter.Dataform.viewPremises t
reading_phrase dataformMaterializedPremises (t : Adapter.Json) : "Dataform のマテリアライズドビュー{t}について、外で確認する事実の一覧" := Adapter.Dataform.materializedPremises t
reading_phrase dbtMaterializedPremises (e : Adapter.Json) : "dbt のマテリアライズドビュー{e}について、外で確認する事実の一覧" := Adapter.Dbt.materializedPremises e
reading_phrase dbtOutsideHookProblems (e : Adapter.Json) : "dbt のマテリアライズドビュー{e}の、transaction が false なので扱えないフックの一覧" := Adapter.Dbt.outsideHookProblems e
reading_phrase dbtSentHeader (e : Adapter.Json) : "dbt のモデル{e}のテーブルを作る文と同じジョブで送る sql_header（無ければ値なし）" := Adapter.Dbt.sentHeader e

end Flowtract.Words
