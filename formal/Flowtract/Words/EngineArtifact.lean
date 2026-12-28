import Flowtract.Words.EngineNames
import Flowtract.Translate.BatchWindow

/-!
# Flowtract.Words.EngineArtifact — words for the propositions that tie a translation to its artifact

The definitions named by the propositions of `Flowtract.Translate.Refusal` and of the reading of
artifacts, and the names of their variables. Written after reading each definition, as in `Flowtract.Words.Engine`.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core Flowtract.Pipeline

namespace Flowtract.Words

/-! ## A translation and its artifact -/

reading_phrase stepReading (i : Translate.StepInput) : "{i}の成果物についての、操作 read の答え"
  note "translate と verify は、成果物を必ずこの答えを通して読む。" := i.reading
reading_phrase stepReadInput (i : Translate.StepInput) : "{i}の成果物とコマンドライン" := i.read
reading_phrase readOptionsOf (o : List (String × String)) : "{o}のうち、操作 read が使うもの" := Translate.readOptions o
reading_phrase requestId (r : Translate.Request) : "{r}の識別名" := r.id
reading_phrase extractionProducer (e : Adapter.Extraction) : "{e}を書いたツールの名前と版" := e.producer

reading_phrase translateStepOf (sha : ByteArray → String) (i : Translate.StepInput) : "{i}についての変換の 1 段の答え（SHA-256 は{sha}で求める）"
  note "解析器への次の要求か、実行の終わりのどちらか。" := Translate.step sha i
reading_noun analyzerRequestWord : "解析器への要求" := Translate.Request

/-! ## The reading rules -/

reading_noun noInterferenceText : "依存閉包の外からの干渉が無いという前提の文" := Adapter.noInterferencePremise
reading_noun readingOnlyText : "読み取りだけが成功したことを述べる最初の文" := Adapter.readingOnlySentence
reading_phrase deliveredMessageOf (r : Adapter.ReadReport) : "{r}を届けるときの文" := r.deliveredMessage
reading_phrase outsidePremisesOf (r : Adapter.Reading) : "{r}についての、外部で確認する前提の一覧" := Adapter.outsidePremises r
reading_phrase unacceptedOf (table : List Adapter.Field) (v : Adapter.Json) :
    "{v}に、キーの表{table}に照らして受け付けられないものがある"
  note "オブジェクトでないか、表に無いキーを持つか、意味を定めていない機能のキーが既定値以外の値を持つ。"
  := Adapter.Unaccepted table v
reading_phrase dataformNestedObjects (t : Adapter.Json) : "Dataform のテーブル{t}の中の、キーを調べるオブジェクトの一覧（キーの表と値の組）"
  note "target、canonicalTarget、dependencyTargets の要素、actionDescriptor、その columns の要素、bigquery、その additionalOptions。"
  := Adapter.Dataform.nestedObjects t
reading_phrase dbtNestedObjects (custom : Bool) (e : Adapter.Json) : "dbt のモデル{e}の中の、キーを調べるオブジェクトの一覧（キーの表、場所、値の組、規則が知らないキーを受け入れるか：{custom}）"
  note "depends_on、columns の各列の記述、設定の contract・フック・partition_by。" := Adapter.Dbt.nestedObjects custom e
reading_phrase dataformWithVersion (j : Adapter.Json) (v : String) : "{j}のツールの版の値だけを{v}に置き換えた文書"
  := Adapter.Dataform.withVersion j v
reading_phrase namesVersionOf (s : String) : "{s}が版の表記として読めるか（数字を含むか）の判定値" := Adapter.namesVersion s
reading_phrase dbtVersionOf (m : Adapter.Json) : "dbt のマニフェスト{m}に書かれた版" := Adapter.Dbt.version m
reading_noun dbtConfirmedVersions : "調べた dbt の版の一覧" := Adapter.Dbt.confirmedVersions

reading_noun dataformAllFields : "Dataform の読み取りが使うキーの表のすべて" := Adapter.Dataform.allFields
reading_noun dbtAllFields : "dbt の読み取りが使うキーの表のすべて" := Adapter.Dbt.allFields
reading_phrase fieldKeyOf (f : Adapter.Field) : "{f}のキーの名前" := f.key
reading_phrase fieldTypedOf (f : Adapter.Field) : "{f}が、規則が値を読むキーなら、違う型の値を断るかどうか" := f.typed
reading_noun dbtJudgedApart : "型を別の関数が確かめる、dbt のキーの名前の一覧" := Adapter.Dbt.judgedApart
reading_phrase fieldRecordOf (f : Adapter.Field) : "{f}がツールの記録（設定ではないもの）かどうか" := f.record
reading_phrase fieldWhyOf (f : Adapter.Field) : "{f}の分類の理由" := f.why
reading_phrase fieldSettingOf (f : Adapter.Field) : "{f}の分類（影響なし・結果・実行・拒否のどれか）" := f.setting
reading_phrase dataformTablePremises (t : Adapter.Json) : "Dataform のテーブル{t}の設定が伴う、確認する事実の一覧（設定と文）" := Adapter.Dataform.tablePremises t
reading_phrase dataformOperationPremises (a : Adapter.Json) : "Dataform の操作{a}の設定が伴う、確認する事実の一覧（設定と文）" := Adapter.Dataform.operationPremises a
reading_phrase dataformDeclarationPremises (d : Adapter.Json) : "Dataform のソースの宣言{d}の設定が伴う、確認する事実の一覧（設定と文）" := Adapter.Dataform.declarationPremises d
reading_phrase dataformRequiresFilter (t : Adapter.Json) : "Dataform のテーブル{t}を読むクエリに、パーティションの列での絞り込みが必須かどうか" := Adapter.Dataform.requiresFilter t
reading_phrase dataformBigqueryOf (t : Adapter.Json) : "Dataform のテーブル{t}の bigquery の設定（無ければ空）" := Adapter.Dataform.bigqueryOf t
reading_phrase dataformPartitionColumn (s : String) : "分割の式{s}が分割に使う列の名前（決まった形で読めなければ値なし）" := Adapter.Dataform.partitionColumn s
reading_noun dataformSchemaPolicies : "意味の分かっている onSchemaChange の値の一覧" := Adapter.Dataform.schemaPolicies
reading_phrase adapterClauseColumns (s : String) : "句の文字列{s}が並べる列の名前の一覧（列の名前の並びとして読めなければ値なし）" := Adapter.clauseColumns s
reading_phrase dataformUsesUpdateOperations (v : String) : "Dataform Core の版{v}の文書で、更新の前後に、更新用の前後の処理を実行するかどうか" := Adapter.Dataform.usesUpdateOperations v
reading_phrase dbtModelPremises (custom : Bool) (e : Adapter.Json) : "dbt のモデル{e}の設定が伴う、確認する事実の一覧（設定と文、規則が知らないキーを受け入れるか：{custom}）" := Adapter.Dbt.modelPremises custom e
reading_noun dbtCustomKeyPremise : "規則の知らないキーについて確認を求める文" := Adapter.Dbt.customKeyPremise
reading_phrase dbtCustomAllowed (m : Adapter.Json) : "マニフェスト{m}の版が1.x の系列で、規則が知らない設定を受け入れてよいか" := Adapter.Dbt.customAllowed m
reading_phrase dbtIsLineOne (v : String) : "dbt の版{v}が、1.x の系列のものか" := Adapter.Dbt.isLineOne v
reading_phrase dbtContextCustom (c : Adapter.Dbt.Context) : "{c}で、規則が知らない設定を受け入れてよいか" := c.custom
reading_phrase dbtContextOf (m : Adapter.Json) (r : Option Adapter.Json) : "マニフェスト{m}から作った、ノードを読むときの文脈（作成の状態の実行結果は{r}）" := Adapter.Dbt.contextOf m r
reading_phrase warningNode (w : Adapter.Warning) : "{w}が関わるノードの名前" := w.node
reading_phrase warningConfirm (w : Adapter.Warning) : "{w}が確認を求める文" := w.confirm
reading_phrase dataformTextsOf (t : Adapter.Json) (k : String) : "{t}のキー{k}に書かれた文字列の一覧" := Adapter.Dataform.textsOf t k
reading_phrase blankTextOf (s : String) : "{s}が空白だけかどうか" := Adapter.blankText s
reading_phrase dataformOperationNode (a : Adapter.Json) : "Dataform の operations の要素{a}から読み取ったノード" := Adapter.Dataform.operationNode a
reading_phrase dataformSourceProblems (j : Adapter.Json) (ds : List String) : "依存先{ds}にある宣言のうち規則に合わないものの理由の一覧（文書は{j}）" := Adapter.Dataform.sourceProblems j ds
reading_phrase dataformDeclarationProblems (d : Adapter.Json) : "Dataform の宣言{d}が規則に合わない理由の一覧" := Adapter.Dataform.declarationProblems d
reading_noun dataformOtherSections : "ノートブックなど、そのほかのアクションの節の名前と種別の名前の一覧" := Adapter.Dataform.otherSections
reading_phrase dataformTargetName (x : Adapter.Json) : "対象の記述{x}が表す名前（読めなければ値なし）" := Adapter.Dataform.targetName x
reading_phrase rawNodeWithReasons (reasons : List (String × String)) (n : Adapter.RawNode) : "{n}に、対応範囲外の理由{reasons}を加えたもの" := Adapter.RawNode.withReasons reasons n
reading_phrase rawNodeRuns (n : Adapter.RawNode) : "{n}の、実行の種類ごとに送るジョブ" := n.runs
reading_phrase rawNodeLayout (n : Adapter.RawNode) : "{n}のテーブルを作る文の、分割とクラスタ化の句が挙げる列の一覧" := n.layout
reading_phrase runsCreate (r : Adapter.Runs) : "{r}のうち、作成の実行のジョブの一覧" := r.create
reading_phrase runsRefresh (r : Adapter.Runs) : "{r}のうち、全件更新の実行のジョブの一覧" := r.refresh
reading_phrase runsIncremental (r : Adapter.Runs) : "{r}のうち、増分更新の実行のジョブの一覧" := r.incremental
reading_phrase runsOn (r : Adapter.Runs) (p : Adapter.RunPath) : "{r}のうち、{p}の実行のジョブの一覧" := r.on p
reading_phrase runsSqls (r : Adapter.Runs) : "{r}が本体の文のほかに送る SQL の一覧（役割と文字列）" := r.sqls
reading_noun pieceMain : "本体の文" := Adapter.Piece.main
reading_phrase pieceSql (role : Adapter.Role) (s : String) : "{role}として送る SQL {s}" := Adapter.Piece.sql role s
reading_phrase pieceSqlFn (role : Adapter.Role) : "SQL を{role}として送る部分にする関数" := Adapter.Piece.sql role
reading_noun runPathWord : "実行の種類" := Adapter.RunPath
reading_noun roleBefore : "クエリの前の SQL" := Adapter.Role.before
reading_noun roleAfter : "クエリの後の SQL" := Adapter.Role.after
reading_noun roleHeader : "sql_header" := Adapter.Role.header
reading_noun roleOperation : "操作の本体" := Adapter.Role.operation
reading_noun roleLibrary : "ノードが呼ぶ関数を定義する、別の操作の SQL" := Adapter.Role.library
reading_phrase nodeDefines (n : Adapter.RawNode) : "{n}が自分で定義する、ジョブの後にも残る関数の名前の一覧" := n.defines
reading_phrase definedFunctionsOf (s : String) : "SQL の文字列{s}が CREATE FUNCTION で定義する、ジョブの後にも残る関数の名前の一覧" := Adapter.definedFunctions s
reading_phrase calledPathsOf (s : String) : "SQL の文字列{s}に、括弧を続けて書いてある名前の一覧" := Adapter.calledPaths s
reading_phrase dbtRunsOf (c : Adapter.Dbt.Context) (fr : Option Adapter.Json) (e : Adapter.Json) : "dbt のモデル{e}の、実行の種類ごとに送るジョブ（文脈は{c}、全件更新のマニフェストは{fr}）" := Adapter.Dbt.runsOf c fr e
reading_phrase dbtHookSql (c : Adapter.Dbt.Context) (key : String) (e : Adapter.Json) : "dbt のモデル{e}の、名前{key}のフックのうち実行されるものの SQL の一覧（書かれた順、文脈は{c}）" := Adapter.Dbt.hookSql c key e
reading_phrase dbtHooksOf (key : String) (e : Adapter.Json) : "dbt のモデル{e}に書かれた、名前{key}のフックの一覧" := Adapter.Dbt.hooksOf key e
reading_phrase dbtHookRuns (h : Adapter.Json) : "フック{h}が実行されるか（transaction が false でないか）" := Adapter.Dbt.hookRuns h
reading_phrase hookTextOf (n : Adapter.HookNames) (raw : String) : "フックの SQL {raw}の、名前を{n}の値に置き換えた文字列（値の決まらない Jinja があれば値なし）" := Adapter.hookText n raw
reading_phrase trimmedText (s : String) : "{s}の両端から、Python が空白とみなす文字を除いたもの" := Adapter.trimmed s
reading_phrase dbtHookSent (c : Adapter.Dbt.Context) (e : Adapter.Json) (raw : String) : "dbt のモデル{e}のフックの SQL {raw}の、名前を値に置き換え、両端の空白を除いた、送られる文字列（値の決まらない Jinja があれば値なし、文脈は{c}）" := Adapter.Dbt.hookSent c e raw
reading_noun hookNamesWord : "フックの中で使える名前" note "自分のテーブルを表す this、モデルを指す ref、ソースを指す source と、それぞれの値。" := Adapter.HookNames
reading_phrase dbtHookNames (c : Adapter.Dbt.Context) (e : Adapter.Json) : "dbt のモデル{e}のフックの中で使える名前（文脈は{c}）" := Adapter.Dbt.hookNames c e
reading_phrase hookNamesValue (n : Adapter.HookNames) (x : Adapter.HookName) : "{n}での、{x}の値（決まらなければ値なし）" := n.value x
reading_noun hookNameWord : "フックの中の名前" := Adapter.HookName
reading_phrase hookNameThis (part : Option String) : "自分のテーブル（部分の指定は{part}）" := Adapter.HookName.own part
reading_phrase hookNameRef (g : Option String) (name : String) : "モデル{name}への ref（パッケージの指定は{g}）" := Adapter.HookName.ref g name
reading_phrase hookNameTarget (k : String) : "実行先の設定の項目{k}" := Adapter.HookName.target k
reading_phrase hookNameModel (k : String) : "モデル自身の記述の項目{k}" := Adapter.HookName.model k
reading_phrase hookNameRun : "実行ごとに違う識別の値（invocation_id）" := Adapter.HookName.run
reading_phrase hookPieceIsRun (p : Adapter.HookPiece) : "部分{p}が invocation_id の値かどうか" := p.isRun
reading_phrase withRunIdOf (cs : List Char) : "文字の並び{cs}の、invocation_id の値を変数に替えた SQL（替えられなければ値なし）" := Adapter.withRunId cs
reading_phrase hookNameSource (g name : String) : "ソース{g}のテーブル{name}への source" := Adapter.HookName.source g name
reading_phrase isRenderedWords (cs : List Char) : "文字の並び{cs}に、Jinja の始まりか終わりの印があるかどうか" := Adapter.isRendered cs
reading_noun hookPieceWord : "フックの SQL の部分" note "そのまま送る 1 文字、二重の波括弧の中身、注釈の中身のどれか。" := Adapter.HookPiece
reading_phrase hookPieceWritten (p : Adapter.HookPiece) : "部分{p}の、フックに書かれた形の文字の並び" := p.written
reading_phrase hookPieceSent (n : Adapter.HookNames) (p : Adapter.HookPiece) : "部分{p}の代わりに送る文字列（名前の値は{n}、決まらなければ値なし）" := p.sent n
reading_phrase hookPiecesOf (n : Nat) (cs : List Char) : "フックの文字の並び{cs}を部分に分けたもの（繰り返しは{n}回まで、読めなければ値なし）" := Adapter.hookPieces n cs
reading_phrase hookPieceTableName (p : Adapter.HookPiece) : "部分{p}が指すテーブルの名前（読めなければ値なし）" := p.tableName
reading_phrase hookPieceBatched (n : Adapter.HookNames) (p : Adapter.HookPiece) : "部分{p}の、コンパイル結果での文字列とバッチごとの展開での文字列の組（名前の値は{n}、決まらなければ値なし）" := p.batched n
reading_phrase hookNamesEventTime (n : Adapter.HookNames) (x : Adapter.HookName) : "{n}での、{x}が指すテーブルの event_time の書き方（宣言が無ければ値なし）" := n.eventTime x
reading_phrase dbtBatchFilter (t f : String) : "テーブル{t}を、列{f}の時刻がバッチの期間にある行だけに絞る問い合わせ" note "期間の始まりを含み、終わりを含まない。" := Adapter.batchFilter t f
reading_phrase dbtBatchCode (n : Adapter.HookNames) (raw code : String) : "microbatch のモデルの本文{raw}の、バッチごとの展開（名前の値は{n}、コンパイル結果のコードは{code}、決められなければ値なし）" := Adapter.batchCode n raw code
reading_phrase dbtLineFeeds (cs : List Char) : "改行の書き方を LF にそろえた文字の並び{cs}" := Adapter.lineFeeds cs
reading_phrase dbtTrimSpace (cs : List Char) : "両端の空白を除いた文字の並び{cs}" := Adapter.trimSpace cs
reading_phrase dbtMicrobatch (e : Adapter.Json) : "dbt のモデル{e}が、期間ごとに分けて実行される（方式が microbatch の）増分更新のモデルであるかどうか" := Adapter.Dbt.microbatch e
reading_phrase dbtBatchedQuery (c : Adapter.Dbt.Context) (e : Adapter.Json) (code : String) : "dbt のモデル{e}のコンパイル済みコード{code}に、バッチの期間の条件を付けたもの（文脈は{c}）" note "microbatch でないモデルでは、何も付けない。" := Adapter.Dbt.batchedQuery c e code
reading_phrase dbtBatchedQueryFn (c : Adapter.Dbt.Context) (e : Adapter.Json) : "dbt のモデル{e}のコンパイル済みコードに、バッチの期間の条件を付ける関数（文脈は{c}、microbatch でなければ何も付けない）" := Adapter.Dbt.batchedQuery c e
reading_phrase dbtBatchProblems (c : Adapter.Dbt.Context) (e : Adapter.Json) : "dbt のモデル{e}について、期間の条件を付けられない理由の一覧（文脈は{c}）" := Adapter.Dbt.batchProblems c e
reading_phrase hexNumber (cs : List Char) : "文字の並び{cs}が 16 進法で表す数（読めなければ値なし）" := hexOf? cs
reading_phrase dbtShadowedBy (e : Adapter.Json) : "マクロ{e}が、フックと本文の中で取って代わる語（this、ref、source、config、target、model、invocation_id のうち）の一覧" := Adapter.Dbt.shadowedBy e
reading_phrase dbtRelationOf (e : Adapter.Json) : "dbt のモデル{e}のテーブルの名前（SQL に書く形）" := Adapter.Dbt.relationOf e
reading_phrase dbtOverwriteProblems (e : Adapter.Json) : "dbt のモデル{e}の、分割を置き換える文を、絞り込みの無い文として BigQuery が拒む理由の一覧" := Adapter.Dbt.overwriteProblems e
reading_phrase dbtSettingProblems (c : Adapter.Dbt.Context) (e : Adapter.Json) : "dbt のモデル{e}の設定のうち、送られる SQL を成果物から正確に決められないものと、BigQuery が拒む更新の一覧（文脈は{c}）" := Adapter.Dbt.settingProblems c e
reading_phrase dbtContextBehind (c : Adapter.Dbt.Context) : "{c}での、一時的なモデルと、それをたどった先の依存先の一覧" := c.behind
reading_phrase dbtContextSourceTexts (c : Adapter.Dbt.Context) : "{c}での、ソースの書き方と名前の一覧" := c.sourceTexts
reading_phrase dbtBasesOf (c : Adapter.Dbt.Context) (e : Adapter.Json) : "dbt のモデル{e}が直接にかビューを通して読む、プロジェクトのテーブルの識別名と要素の一覧（文脈は{c}）" := Adapter.Dbt.basesOf c e
reading_phrase dbtReplacedAlways (c : Adapter.Dbt.Context) (inc : Option Adapter.Json) (id : String) (b : Adapter.Json) : "識別名{id}の要素{b}のテーブルを、全件更新の指定が無い実行でも作り直すかどうか（文脈は{c}、増分の結果は{inc}）" := Adapter.Dbt.replacedAlways c inc id b
reading_phrase dbtViewKept (e : Adapter.Json) : "dbt の実行が、既にあるマテリアライズドビュー{e}を残すかどうか" := Adapter.Dbt.viewKept e
reading_phrase dbtContextBadSeeds (c : Adapter.Dbt.Context) : "{c}での、規則に合わないシードの名前と理由の一覧" := c.badSeeds
reading_phrase dbtNamedSources (c : Adapter.Dbt.Context) (inc fr : Option Adapter.Json) (e : Adapter.Json) : "増分更新のモデル{e}のコードに書かれているソースの名前の一覧（文脈は{c}、増分の結果は{inc}、全件更新の結果は{fr}）" := Adapter.Dbt.namedSources c inc fr e
reading_phrase dbtModelDeps (c : Adapter.Dbt.Context) (inc fr : Option Adapter.Json) (e : Adapter.Json) : "dbt のモデル{e}の依存先の一覧（文脈は{c}、増分の結果は{inc}、全件更新の結果は{fr}）" := Adapter.Dbt.modelDeps c inc fr e
reading_phrase dbtSourceProblems (c : Adapter.Dbt.Context) (inc fr : Option Adapter.Json) (e : Adapter.Json) : "dbt のモデル{e}が依存するソースとシードのうち規則に合わないものの理由の一覧（文脈は{c}、増分の結果は{inc}、全件更新の結果は{fr}）" := Adapter.Dbt.sourceProblems c inc fr e
reading_phrase dbtSentQuery (k : Dependency.NodeKind) (e : Adapter.Json) (code : String) : "種別{k}の dbt のモデル{e}の、コンパイル済みコード{code}から送られるクエリ"
  note "契約を強制するテーブルと増分更新のモデルでは、契約の列を選ぶ形に包む。" := Adapter.Dbt.sentQuery k e code
reading_phrase dbtSentQueryFn (k : Dependency.NodeKind) (e : Adapter.Json) : "コンパイル済みコードを、種別{k}の dbt のモデル{e}が送るクエリにする関数" := Adapter.Dbt.sentQuery k e
reading_phrase contractQueryFn (cs : List Adapter.ContractColumn) : "クエリを、契約の列{cs}を選ぶ形に包む関数（契約の列が無ければそのまま）" := Adapter.contractQuery cs
reading_phrase dbtContractOf (e : Adapter.Json) : "dbt のモデル{e}が強制する契約の列の一覧（強制しなければ空）" := Adapter.Dbt.contractOf e
reading_phrase dbtConfigTable (custom : Bool) (e : Adapter.Json) : "dbt のモデル{e}の設定のキーの表（規則が知らないキーを受け入れるか：{custom}）" := Adapter.Dbt.configTable custom e
reading_phrase dbtColumnEntries (e : Adapter.Json) : "dbt のモデル{e}の列の記述の一覧" := Adapter.Dbt.columnEntries e
reading_noun dbtColumnFields : "dbt の列の記述のキーの表" := Adapter.Dbt.columnFields
reading_phrase dbtKeysKnown (e : Adapter.Json) : "dbt のモデル{e}の設定と列の記述に、規則の知らないキーが無い" := Adapter.Dbt.KeysKnown e
reading_phrase dbtUnknownKeyReason (e : Adapter.Json) (x : String × String) : "{x}は、dbt のモデル{e}の設定か列の記述にある、規則の知らないキーを挙げる理由である" := Adapter.Dbt.UnknownKeyReason e x
reading_phrase dbtManifestWithVersion (m : Adapter.Json) (v : String) : "マニフェスト{m}の dbt の版の値だけを{v}に置き換えたもの" := Adapter.Dbt.withVersion m v
reading_phrase dbtStatementOf (inc : Option Adapter.Json) (e : Adapter.Json) : "dbt のモデル{e}の、更新の文を書くもとになる宣言（増分の状態のマニフェストは{inc}）" := Adapter.Dbt.statementOf inc e
reading_phrase dataformStatementOf (t : Adapter.Json) : "Dataform のテーブル{t}の、更新の文を書くもとになる宣言" := Adapter.Dataform.statementOf t
reading_phrase rawIncrementalStatement (i : Adapter.RawIncremental) : "{i}の、更新の文を書くもとになる宣言" := i.statement
reading_phrase declaredSettled (u : Adapter.DeclaredUpdate) (s : Adapter.UpdateStatement) : "{u}に、更新の文の宣言{s}のほかの部分を反映した更新" := Adapter.DeclaredUpdate.settled u s

/-! ## Accepted statements -/

reading_phrase listPrefixOf {α : Type} [BEq α] (a b : List α) : "{b}が{a}で始まるかの判定値" := a.isPrefixOf b
reading_phrase shapeArray (es : List Schema.Shape) : "要素の値の形が{es}の配列の形" := Schema.Shape.array es

reading_phrase nameKeyOf (s : String) : "{s}を、大文字・小文字を区別せずに比べる形にした文字の並び" := Schema.nameKey s

/-! ## The closure with views, the report -/

reading_phrase itemsJsonOf (i : Verify.Input) (r : Report) (k : Verify.ItemKind) : "{i}の検証の報告{r}に{k}として並ぶ項目（JSON の値）"
  := Verify.itemsJson i r k
reading_phrase inputSchemaPremise (t : Schema.Table) : "実際のテーブルが宣言{t}のとおりであるという前提" := OutsidePremise.inputSchema t
reading_phrase premiseJsonOf (p : OutsidePremise) : "前提{p}を報告に書いた JSON の値" := Verify.premiseJson p

/-! ## Names of variables -/

reading_names Flowtract.Dependency.checkClosure_disjoint : "root" => "起点の名前", "nd" => "依存グラフのノード", "S" => "依存の順", "s" => "ソースの名前"
reading_names Flowtract.Translate.step_combination_checked : "sha" => "SHA-256の計算", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "inv" => "読み取りの呼び出し"
reading_names Flowtract.Translate.step_noInterference_listed : "sha" => "SHA-256の計算", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Adapter.missing_result_judged : "inv" => "コマンドの呼び出し", "t" => "対象の指定", "x" => "ノードの名前", "C" => "依存閉包"
reading_names Flowtract.Adapter.outside_never_rejects : "same" => "増分も作成も同じSQLのノード", "t" => "対象の指定", "x" => "ノードの名前", "C" => "依存閉包"
reading_names Flowtract.Adapter.deliveredMessage_first : "rep" => "読み取りの報告", "rest" => "続きの文"
reading_names Flowtract.Adapter.Dataform.table_nested_key_unsupported : "table" => "キーの表", "t" => "テーブルの要素", "v" => "中のオブジェクト"
reading_names Flowtract.Adapter.Dbt.model_nested_key_unsupported : "ctx" => "読み取りの文脈", "inc" => "増分実行のコンパイル結果", "fr" => "全件更新のコンパイル結果", "table" => "キーの表", "e" => "モデルの要素", "v" => "中のオブジェクト"
reading_names Flowtract.Adapter.one_class : "table" => "キーの表", "f" => "キーの定義", "g" => "同じ表のキーの定義"
reading_names Flowtract.Adapter.premise_listed : "table" => "キーの表", "pre" => "場所の名前", "obj" => "設定の並び", "k" => "キーの名前", "v" => "書かれた値", "f" => "キーの定義", "defaults" => "既定値の一覧", "confirm" => "確認事項の文"
reading_names Flowtract.Adapter.batchCode_written : "n" => "使える名前", "raw" => "書かれた本文", "compiled" => "コンパイル結果のコード", "s" => "バッチの展開", "parts" => "二通りの展開つき部分の並び", "x" => "二通りの展開つき部分"
reading_names Flowtract.Adapter.HookPiece.batched_value : "n" => "使える名前", "p" => "書かれた部分", "a" => "コンパイル結果の文字列", "b" => "バッチの文字列", "x" => "指す名前", "f" => "時刻の列"
reading_names Flowtract.Adapter.Dbt.batchedQuery_other : "ctx" => "読み取りの文脈", "e" => "モデルの要素", "code" => "コンパイル済みコード"
reading_names Flowtract.Adapter.Dbt.batch_text_derived : "ctx" => "読み取りの文脈", "inc" => "増分実行のコンパイル結果", "fr" => "全件更新のコンパイル結果", "e" => "モデルの要素", "code" => "コンパイル済みコード"
reading_names Flowtract.Translate.every_hour_reached : "n" => "時間数", "s" => "UUIDの文字列"
reading_names Flowtract.Adapter.hookText_verbatim : "n" => "使える名前", "raw" => "書かれたフックの文"
reading_names Flowtract.Adapter.hookText_rendered : "n" => "使える名前", "raw" => "書かれたフックの文", "s" => "送る文", "parts" => "送信文字列つき部分の並び", "x" => "送信文字列つき部分"
reading_names Flowtract.Adapter.hookPieces_written : "n" => "繰り返しの上限", "raw" => "書かれた文字の並び", "ps" => "分けた部分の並び"
reading_names Flowtract.Adapter.Dbt.hook_names_dependency : "m" => "マニフェスト", "e" => "モデルの要素", "s" => "置き換える値", "g" => "パッケージかソースの名前", "name" => "書かれた名前", "kv" => "指される要素", "p" => "書かれたパッケージの名前"
reading_names Flowtract.Adapter.Dataform.step_disabled : "j" => "文書", "a" => "操作の要素", "x" => "対応範囲外の理由"
reading_names Flowtract.Adapter.Dataform.steps_handed_over : "j" => "文書", "a" => "アクションの要素", "x" => "依存先の名前", "d" => "引き継いだ依存先"
reading_names Flowtract.Adapter.DeclaredUpdate.settled_plain : "u" => "宣言から決めた更新", "v" => "確定した更新", "s" => "更新の文の宣言", "cols" => "キーの列名"
reading_names Flowtract.Adapter.DeclaredUpdate.settled_unknown : "u" => "宣言から決めた更新", "reason" => "拒否の理由", "r" => "答えの理由"
reading_names Flowtract.Adapter.Dataform.settings_classified : "table" => "キーの表", "f" => "キーの定義"
reading_names Flowtract.Adapter.Dataform.read_typed : "table" => "キーの表", "f" => "キーの定義"
reading_names Flowtract.Adapter.Dbt.read_typed : "table" => "キーの表", "f" => "キーの定義"
reading_names Flowtract.Adapter.Dataform.declaration_unsupported : "j" => "文書", "d" => "ソースの宣言", "ds" => "依存先の一覧", "n" => "読み取ったノード"
reading_names Flowtract.Adapter.Dataform.sends_written : "t" => "テーブルの要素", "a" => "操作の要素", "path" => "実行の種類"
reading_names Flowtract.Adapter.Dataform.premise_warned : "j" => "文書", "t" => "テーブルの要素", "x" => "確認する事実", "w" => "警告"
reading_names Flowtract.Adapter.Dataform.action_premise_warned : "j" => "文書", "a" => "操作か宣言の要素", "x" => "確認する事実", "w" => "警告"
reading_names Flowtract.Adapter.Dataform.filter_reader_warned : "j" => "文書", "t" => "絞り込み必須のテーブルの要素", "a" => "依存元の要素", "w" => "警告"
reading_names Flowtract.Adapter.Dataform.clause_text_unsupported : "t" => "テーブルの要素", "s" => "書かれた文字列"
reading_names Flowtract.Adapter.Dataform.schema_policy_unsupported : "t" => "テーブルの要素", "s" => "書かれた値"
reading_names Flowtract.Adapter.Dbt.settings_classified : "table" => "キーの表", "f" => "キーの定義"
reading_names Flowtract.Adapter.Dbt.custom_key_unsupported : "ctx" => "読み取りの文脈", "inc" => "増分実行のコンパイル結果", "fr" => "全件更新のコンパイル結果", "e" => "モデルの要素", "k" => "キーの名前", "v" => "書かれた値"
reading_names Flowtract.Adapter.Dbt.custom_key_warned : "c" => "作成のコンパイル結果", "i" => "増分実行のコンパイル結果", "f" => "全件更新のコンパイル結果", "m" => "マニフェスト", "kv" => "マニフェストのnodesの項目", "k" => "キーの名前", "v" => "書かれた値", "place" => "キーの場所", "d" => "列の記述", "w" => "警告"
reading_names Flowtract.Adapter.Dbt.unwritable_setting_unsupported : "ctx" => "読み取りの文脈", "inc" => "増分実行のコンパイル結果", "fr" => "全件更新のコンパイル結果", "e" => "モデルの要素"
reading_names Flowtract.Adapter.Dbt.sends_written : "ctx" => "読み取りの文脈", "fr" => "全件更新のコンパイル結果", "e" => "モデルの要素", "path" => "実行の種類", "job" => "ジョブ", "key" => "フックのキー", "s" => "送る文", "h" => "フックの要素", "raw" => "書かれたフックの文"
reading_names Flowtract.Adapter.Dbt.premise_warned : "c" => "作成のコンパイル結果", "i" => "増分実行のコンパイル結果", "f" => "全件更新のコンパイル結果", "m" => "マニフェスト", "kv" => "マニフェストのnodesの項目", "x" => "確認する事実", "w" => "警告"
reading_names Flowtract.Pipeline.expectedTables_complete : "ty" => "文の型付け", "names" => "列名の求め方", "nodes" => "閉包のノード", "cat" => "テーブルの列の型", "es" => "期待するスキーマの一覧"

end Flowtract.Words
