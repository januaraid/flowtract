import Flowtract.Words.EngineArtifact
import Flowtract.Words.Assess
import Flowtract.Adapter.Read
import Flowtract.Adapter.Sent
import Flowtract.Adapter.Dataform
import Flowtract.Adapter.Dbt
import Flowtract.Assess.Diagnosis

/-!
# Words for the reading of artifacts: settings, jobs, update statements

The definitions of `Flowtract.Adapter` that say how a setting is classified and what a run of a node
sends, and those of `Flowtract.Assess.Diagnosis` about the statements of a node. Written after reading
each definition, as in `Flowtract.Words.Engine`.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core Flowtract.Pipeline

namespace Flowtract.Words

/-! ## Flowtract.Adapter -/

reading_phrase rawNodeUnanalysed (n : Adapter.RawNode) : "{n}について、読み取りが中身を確かめていないものの一覧（理由の名前と内容）"
  note "対応範囲の外にある理由と、クエリの前後に実行する SQL。操作の本体の SQL は、種別が理由になるので、別には挙げない。" := n.unanalysed
reading_phrase rawNodeRelation (n : Adapter.RawNode) : "{n}のテーブルの SQL 上の名前" := n.relation
reading_phrase rawNodeContract (n : Adapter.RawNode) : "{n}の契約の列の一覧"
  note "テーブルを作る文に書かれる列。強制される dbt の契約が無ければ空。" := n.contract
reading_phrase rawNodeKeys (n : Adapter.RawNode) : "{n}の契約の主キーを、テーブルを作る文に書く形にしたもの" := n.keys

/-! ## Flowtract.Adapter.Policy -/

reading_noun fieldClassWord : "キーの扱い方"
  note "読み取る、影響しない、外で確認する事実を伴う、意味を定めていない機能を宣言する、の 4 つ。" := Adapter.FieldClass
reading_phrase fieldPremise (defaults : List Adapter.Json) (confirm : String) :
    "外で確認する事実を伴うキー（何も宣言しない値は{defaults}、確認する事実は{confirm}）"
  note "成功した実行の結果は変えないか、変えることを形式モデルが許している。そのほかに、成果物の外の事実に依ることがある。" := Adapter.FieldClass.premise defaults confirm
reading_phrase fieldRead : "読み取るキー" := Adapter.FieldClass.read
reading_phrase fieldNoEffect : "計算の内容にも更新のしかたにも影響しないキー" := Adapter.FieldClass.noEffect
reading_phrase fieldShapeOf (f : Adapter.Field) : "{f}の値の型の検査" := f.shape
reading_phrase fieldRequiredOf (f : Adapter.Field) : "{f}の必須の指定" := f.required
reading_phrase fieldInitialOf (f : Adapter.Field) : "{f}の未設定時の値の一覧"
  note "何も設定していないときにツールが書く値。空の値は、ここに無くても未設定として扱う。" := f.initial
reading_phrase fieldCarriedOf (f : Adapter.Field) : "{f}の読み取り時の影響の区分" := f.carried

reading_noun settingClassWord : "設定の影響区分"
  note "影響なし、結果への影響、正常な実行・順序・対象への影響、未対応の 4 つ。" := Adapter.SettingClass
reading_phrase settingNoEffect : "影響なし（結果・正常な実行・順序のどれも変えない）" := Adapter.SettingClass.noEffect
reading_phrase settingResult : "結果に影響する" := Adapter.SettingClass.result
reading_phrase settingExecution : "正常な実行・順序・対象のどれかに影響する" := Adapter.SettingClass.execution
reading_phrase settingRefused : "未対応（既定値のほかは断る）"
  note "影響を成果物から決められない設定を含む。" := Adapter.SettingClass.refused
reading_phrase settingClassName (c : Adapter.SettingClass) : "{c}を報告に書くときの語" := c.name

reading_noun declaredSettingWord : "宣言された設定"
  note "ノードに書かれた設定 1 つ。キー、影響の区分、その理由からなる。" := Adapter.DeclaredSetting
reading_phrase declaredSettingKey (s : Adapter.DeclaredSetting) : "{s}の場所つきのキー" := s.key
reading_phrase declaredSettingCls (s : Adapter.DeclaredSetting) : "{s}の影響の区分" := s.cls
reading_phrase declaredSettingWhy (s : Adapter.DeclaredSetting) : "{s}の区分の理由" := s.why

reading_phrase unsetValue (v : Adapter.Json) : "{v}が空の値（null、false、空の文字列・配列・オブジェクト）かどうか" := Adapter.unset v
reading_phrase fieldIdle (f : Adapter.Field) (v : Adapter.Json) : "{f}について、{v}が何も設定していないことを表す値かどうか"
  note "空の値、何も設定していないときにツールが書く値、機能が使われていないか確認が要らないことを表す値のどれか。" := f.idle v
reading_phrase settingsInOf (table : List Adapter.Field) (pre : String) (obj : Adapter.Json) :
    "{obj}に書かれた設定の、区分と理由つきの一覧（キーの表は{table}、場所の接頭辞は{pre}）"
  note "何も設定していない値、ツールの記録、表に無いキーは挙げない。" := Adapter.settingsIn table pre obj
reading_phrase premisesInOf (table : List Adapter.Field) (pre : String) (obj : Adapter.Json) :
    "{obj}に書かれた設定が伴う、外で確認する事実の一覧（キーの表は{table}、場所の接頭辞は{pre}）" := Adapter.premisesIn table pre obj
reading_phrase settingWarningsOf (node : String) (ps : List (String × String)) :
    "ノード{node}の設定が伴う確認する事実{ps}を、1 つずつ警告にした一覧" := Adapter.settingWarnings node ps

reading_noun nodeInfoWord : "ノードの付帯情報" note "成果物での識別名、書かれた列、宣言された設定。" := Adapter.NodeInfo
reading_phrase nodeInfoName (i : Adapter.NodeInfo) : "{i}の対象ノード名" := i.name
reading_phrase nodeInfoId (i : Adapter.NodeInfo) : "{i}の成果物上の識別名" := i.id
reading_phrase nodeInfoColumns (i : Adapter.NodeInfo) : "{i}の成果物上の列の一覧"
  note "利用者が書いた列の名前と型。SQL が実際に作る列とは限らない。成果物が列を持たなければ値なし。" := i.columns
reading_phrase nodeInfoSettings (i : Adapter.NodeInfo) : "{i}の宣言された設定の一覧" := i.settings

/-! ## Flowtract.Adapter.Script -/

reading_phrase pathCreate : "テーブルが無いときの作成" := Adapter.RunPath.create
reading_phrase pathRefresh : "明示的な全件更新" := Adapter.RunPath.refresh
reading_phrase pathIncremental : "既存のテーブルへの増分更新" := Adapter.RunPath.incremental
reading_noun roleWord : "SQLの役割"
  note "本体の文の前、後、ジョブの先頭（sql_header）、ツールが加える変数の宣言、操作の本体のどれか。" := Adapter.Role
reading_phrase roleDeclaration : "ツールが加える変数の宣言" := Adapter.Role.declaration
reading_phrase roleNameOf (r : Adapter.Role) : "SQL の役割{r}を報告に書くときの語" := r.name
reading_noun pieceWord : "ジョブの部分"
  note "ノードのテーブルに書く本体の文か、そのほかの SQL。" := Adapter.Piece
reading_noun runsWord : "実行別の送信ジョブ"
  note "作成、全件更新、増分更新のそれぞれで送るジョブの並び。変数の宣言と一時的な関数は、同じジョブの中でだけ有効。" := Adapter.Runs
reading_phrase runsAlways (jobs : List (List Adapter.Piece)) : "どの種類の実行でも同じ、送信ジョブの並び{jobs}" := Adapter.Runs.always jobs
reading_phrase runsOnlyMain (r : Adapter.Runs) : "{r}が、どの種類の実行でも本体の文だけかどうか" := r.onlyMain

reading_phrase lastCodeOf (cs : List Char) : "文字の並び{cs}の、注釈と空白を除いた最後の文字"
  note "引用符か /* が閉じないまま終わるときは値なし。閉じてはいるが注釈と空白のほかに文字が無いときは、最後の文字が無いという値になる。" := Adapter.lastCode cs
reading_phrase wholeTextOf (s : String) : "{s}の注釈と引用符がどれも閉じているかどうか"
  note "閉じていない SQL は、後ろに続く SQL を飲み込む。行末までの注釈は、閉じているものとして数える。" := Adapter.wholeText s
reading_phrase endsStatementOf (s : String) : "{s}の後ろに別の文を続けても、文の区切りが変わらないかどうか"
  note "注釈と空白を除いた最後の文字がセミコロンであるか、注釈と空白だけであること。引用符か /* が閉じないまま終わるときは偽。" := Adapter.endsStatement s
reading_phrase backquotedOf (s : String) : "{s}を逆引用符で囲んだ文字列" := Adapter.backquoted s
reading_phrase columnListOf (names : List String) : "列名{names}をそれぞれ逆引用符で囲み、カンマで区切った文字列" := Adapter.columnList names

reading_noun dataformMethodWord : "Dataformの更新方法" := Adapter.DataformMethod
reading_phrase dataformInsert : "Dataform の INSERT" note "クエリの行をすべて加える。" := Adapter.DataformMethod.insert
reading_phrase dataformMerge (keys : List String) : "Dataform の MERGE（キー：{keys}）"
  note "キーの等しい行を更新し、無い行を加える。キーは = で比べるので、NULL を含むキーはどの行とも対応しない。" := Adapter.DataformMethod.merge keys
reading_phrase dataformOverwrite (partitionBy : String) : "Dataform によるパーティションの置き換え（分割の式：{partitionBy}）"
  note "クエリの行が属するパーティションの行を、クエリの行で置き換える。分割の式の値が NULL である既存の行は残る。" := Adapter.DataformMethod.overwrite partitionBy

reading_noun dataformUpdateDecl : "Dataformの更新の宣言"
  note "増分テーブルの更新の文を書くのに要る設定。値はどれも書かれたまま。" := Adapter.DataformUpdate
reading_phrase dataformUpdateMethod (d : Adapter.DataformUpdate) : "{d}の書き込み方法" := d.method
reading_phrase dataformUpdateCondition (d : Adapter.DataformUpdate) : "{d}の増分クエリの絞り込み条件" note "Dataform の where。" := d.condition
reading_phrase dataformUpdatePartitionFilter (d : Adapter.DataformUpdate) : "{d}のupdatePartitionFilterの条件"
  note "更新先のテーブルの行を絞る条件。" := d.partitionFilter
reading_phrase dataformUpdatePredicates (d : Adapter.DataformUpdate) : "{d}のincrementalPredicatesの条件一覧"
  note "更新先のテーブルの行を絞る追加の条件。空白だけのものは送られない。" := d.predicates
reading_phrase dataformUpdateCompared (d : Adapter.DataformUpdate) : "{d}のonSchemaChangeの列確認の有無"
  note "真のとき、列の違いを確かめてから更新し、クエリの結果をいったん中間テーブルに置く。" := d.compared

reading_noun partitionSpecWord : "dbtのパーティション宣言"
  note "partition_by の内容。文字列の値は、dbt と同じく小文字にしてある。" := Adapter.PartitionSpec
reading_phrase partitionSpecField (p : Adapter.PartitionSpec) : "{p}が分割に使う列" := p.field
reading_phrase partitionSpecType (p : Adapter.PartitionSpec) : "{p}の分割列の型" := p.dataType
reading_phrase partitionSpecGranularity (p : Adapter.PartitionSpec) : "{p}の分割の細かさ" := p.granularity
reading_phrase partitionSpecRange (p : Adapter.PartitionSpec) : "{p}の整数の範囲" note "範囲の始まり、終わり、幅の組。" := p.range
reading_phrase partitionTruncated (p : Adapter.PartitionSpec) : "{p}で、列の値を分割の細かさに切り捨てる必要があるかどうか"
  note "型が int64 のときと、型が date で細かさが day のときは不要。" := p.truncated
reading_phrase partitionRendered (p : Adapter.PartitionSpec) (qualifier : String) :
    "{p}の分割の値を表す SQL の式（列の前に付ける文字列は{qualifier}）" := p.rendered qualifier
reading_phrase partitionWrapped (p : Adapter.PartitionSpec) (qualifier : String) :
    "{p}の分割の値を分割の境界にそろえた SQL の式（列の前に付ける文字列は{qualifier}）"
  note "整数の範囲では、値が入る区間（範囲の始まりから幅ごとに区切ったもの）の始まりに切り下げ、切り捨ての要らない date の列では date(…) で囲む。" := p.wrapped qualifier
reading_phrase partitionClause (p : Adapter.PartitionSpec) : "{p}から書いた、テーブルを作る文の partition by の句" := p.clause

reading_noun contractColumnWord : "契約の列" note "強制される dbt の契約に書かれた列。" := Adapter.ContractColumn
reading_phrase contractColumnName (c : Adapter.ContractColumn) : "{c}の契約上の名前" := c.name
reading_phrase contractColumnType (c : Adapter.ContractColumn) : "{c}の契約上の型" := c.dataType
reading_phrase contractColumnNotNull (c : Adapter.ContractColumn) : "{c}のNULL禁止の指定" := c.notNull
reading_phrase contractColumnBeside (c : Adapter.ContractColumn) : "{c}の、型の後に書かれる制約" note "NULL を許さない指定と主キー。書かれた順に並ぶ。外部キーは含まない。" := c.beside
reading_phrase contractQueryOf (cs : List Adapter.ContractColumn) (query : String) :
    "クエリ{query}を、契約の列{cs}を選ぶ形に包んだもの（契約の列が無ければそのまま）" := Adapter.contractQuery cs query
reading_phrase contractColumnsOf (cs : List Adapter.ContractColumn) (ks : List String) : "契約の列{cs}と主キー{ks}を、テーブルを作る文に書く形にした文字列"
  note "括弧の中に、列ごとの名前、型、制約（NULL を許さない指定と主キー）と、モデルの主キーを並べる。契約の列が無ければ空。外部キーは書かない。" := Adapter.contractColumns cs ks

reading_noun dbtKeyWord : "dbtのキーの使い方"
  note "キーなし、一覧で書かれたキー、文字列で書かれたキーのどれか。" := Adapter.DbtKey
reading_phrase dbtKeyNone : "dbt のキーなし" note "どの行も対応せず、クエリの行をすべて加える。" := Adapter.DbtKey.none
reading_phrase dbtKeyColumns (names : List String) : "一覧{names}で書かれた dbt のキー" note "どの要素も = で比べるので、NULL どうしは対応しない。" := Adapter.DbtKey.columns names
reading_phrase dbtKeyExpression (written : String) : "文字列{written}で書かれた dbt のキー"
  note "NULL どうしを等しいとみなすかどうかは、成果物に書かれていない dbt の設定で決まる。" := Adapter.DbtKey.expression written

reading_noun dbtMethodWord : "dbtの更新方法" := Adapter.DbtMethod
reading_phrase dbtMerge (key : Adapter.DbtKey) : "dbt の MERGE（キー：{key}）"
  note "キーの等しい行を更新し、無い行を加える。" := Adapter.DbtMethod.merge key
reading_phrase dbtOverwriteDynamic (partition : Adapter.PartitionSpec) : "クエリの行が属するパーティションの、dbt による置き換え（{partition}）"
  note "partitions を書かない insert_overwrite。分割の値が NULL である既存の行は残る。" := Adapter.DbtMethod.overwriteDynamic partition
reading_phrase dbtOverwriteStatic (partition : Adapter.PartitionSpec) (partitions : List String) :
    "指定されたパーティション{partitions}の、dbt による置き換え（{partition}）"
  note "partitions を書いた insert_overwrite。" := Adapter.DbtMethod.overwriteStatic partition partitions

reading_noun dbtUpdateDecl : "dbtの更新の宣言" note "増分更新のモデルの更新の文を書くのに要る設定。" := Adapter.DbtUpdate
reading_phrase dbtUpdateMethod (d : Adapter.DbtUpdate) : "{d}の更新方法" := d.method
reading_phrase dbtUpdatePredicates (d : Adapter.DbtUpdate) : "{d}の更新先の絞り込み条件の一覧"
  note "設定の predicates。無ければ incremental_predicates。" := d.predicates
reading_phrase dbtUpdatePartition (d : Adapter.DbtUpdate) : "{d}のパーティション宣言" := d.partition
reading_phrase dbtUpdateRequireFilter (d : Adapter.DbtUpdate) : "{d}のrequire_partition_filterの指定"
  note "分割列の条件が無いクエリを失敗させる設定。" := d.requireFilter
reading_phrase dbtUpdateColumns (d : Adapter.DbtUpdate) : "{d}のmerge_update_columnsの列" note "空なら、merge_exclude_columns の列を除くすべての列を更新する。" := d.updateColumns
reading_phrase dbtUpdateExclude (d : Adapter.DbtUpdate) : "{d}のmerge_exclude_columnsの列" note "更新から外す列。merge_update_columns が空のときだけ使う。" := d.excludeColumns
reading_phrase dbtUpdateCompared (d : Adapter.DbtUpdate) : "{d}のon_schema_changeの列確認の有無"
  note "真のとき、列の違いを確かめてから更新し、クエリの結果を、別のジョブで中間テーブルに置く。" := d.compared
reading_phrase dbtUpdateHeader (d : Adapter.DbtUpdate) : "{d}のsql_headerの文" := d.header
reading_phrase dbtUpdateContract (d : Adapter.DbtUpdate) : "{d}の強制される契約の列" := d.contract
reading_phrase dbtUpdateKeys (d : Adapter.DbtUpdate) : "{d}の強制される契約の主キーを、文に書く形にしたもの" := d.keys
reading_phrase dbtUpdateCluster (d : Adapter.DbtUpdate) : "{d}の中間テーブルのクラスタ列" := d.clusterBy
reading_phrase dbtUpdateCopied (d : Adapter.DbtUpdate) : "{d}がパーティションを複製のジョブで置き換えるか" note "設定 copy_partitions。" := d.copied
reading_phrase dbtCopyRows (p : Adapter.PartitionSpec) (temp : String) : "中間テーブル{temp}に、複製のジョブを書けない行が無いことを確かめる文についての、根拠の付いた規則（分割は{p}）" := Adapter.copyRows p temp
reading_noun dbtCopyColumns : "複製の元の中間テーブルの名前に付く語尾の、根拠の付いた規則" := Adapter.copyColumns
reading_noun dbtCopyNumbers : "整数の範囲で分割したモデルの複製を断る理由の、根拠の付いた規則" := Adapter.copyOfNumbers
reading_phrase copiesJob {α β : Type} [DecidableEq β] (part : α → β) (new : List α) : "中間テーブルの行{new}から複製するジョブについての、根拠の付いた規則（パーティションの決め方：{part}）" := Adapter.copyJob part new
reading_phrase dbtCopyable (p : Adapter.PartitionSpec) (temp : String) :
    "中間テーブル{temp}に、複製のジョブを書けない行が無いことを確かめる文（分割は{p}）" note "分割の値が NULL の行と、1000 年より前の行。" := Adapter.copyable p temp
reading_phrase copiesOne {α β : Type} [DecidableEq β] (part : α → β) (new old : List α) (p : β) :
    "既存の行{old}のパーティション{p}を、中間テーブルの行{new}の同じパーティションで置き換えた行（パーティションの決め方：{part}）" := Adapter.copyOne part new old p
reading_phrase copiesAll {α β : Type} [DecidableEq β] (part : α → β) (new old : List α) (ps : List β) :
    "既存の行{old}のパーティション{ps}を、順に、中間テーブルの行{new}の同じパーティションで置き換えた行（パーティションの決め方：{part}）" := Adapter.copyAll part new old ps

reading_noun updateStatementWord : "更新の文の宣言"
  note "既存のテーブルを更新する文を書くもとになる宣言。Dataform のもの、dbt のもの、正確に書けないもののどれか。" := Adapter.UpdateStatement
reading_phrase updateStatementDataform (d : Adapter.DataformUpdate) : "Dataform が書く更新の文（宣言は{d}）" := Adapter.UpdateStatement.dataform d
reading_phrase updateStatementDbt (d : Adapter.DbtUpdate) : "dbt が書く更新の文（宣言は{d}）" := Adapter.UpdateStatement.dbt d
reading_phrase updateStatementUnknown (reason : String) : "正確に書けない更新の文（理由は{reason}）" := Adapter.UpdateStatement.unknown reason

reading_noun destinationWord : "更新の文の書き込み先"
  note "更新の文を書くのに、宣言のほかに要るもの。対象と中間テーブルの名前、既存のテーブルの列名、NULL どうしの扱い。" := Adapter.Destination
reading_phrase destinationTable (t : Adapter.Destination) : "{t}の対象テーブルのSQL上の名前" := t.table
reading_phrase destinationTemp (t : Adapter.Destination) : "{t}の中間テーブルのSQL上の名前" := t.temp
reading_phrase destinationColumns (t : Adapter.Destination) : "{t}の既存テーブルの列名一覧" := t.columns
reading_phrase destinationNulls (t : Adapter.Destination) : "{t}のNULLどうしの一致の扱い"
  note "文字列で書かれた dbt のキーで、NULL どうしを等しいとみなすか。成果物からは分からないので、ふつうは値なしで、どちらでもありうる文を書く。" := t.nullsMatch

reading_phrase dataformRestriction (d : Adapter.DataformUpdate) : "{d}の、更新先を絞る条件を and で続けて書いた文字列" := d.restriction
reading_phrase dataformSource (d : Adapter.DataformUpdate) (query : String) : "増分クエリ{query}の行を、{d}の where の条件で絞ったクエリ"
  note "条件が無ければ、クエリのまま。" := d.source query
reading_phrase dataformStatements (d : Adapter.DataformUpdate) (t : Adapter.Destination) (query : String) :
    "Dataform が既存のテーブルを変えるために送る文の一覧（宣言は{d}、書き込み先は{t}、増分クエリは{query}）"
  note "どれも 1 つのジョブの中にある。BEGIN から END までは 1 つの文として数える。" := d.statements t query
reading_phrase maxPartitionOf (partition : Option Adapter.PartitionSpec) (table query : String) :
    "クエリ{query}が使う変数 _dbt_max_partition を、dbt が宣言する文（分割の宣言は{partition}、テーブルは{table}）"
  note "既存のテーブルの分割列の最大値を持つ変数。クエリが使っていないか、分割の宣言が無ければ値なし。" := Adapter.maxPartition partition table query
reading_phrase nullsFlagName : "NULL どうしを等しいとみなすかを表す変数の名前"
  note "文字列で書かれた dbt のキーの比べ方は成果物から分からないので、Flowtract が、値の分からない変数として文に書き加える。dbt が送る文に、この変数は無い。" := Adapter.nullsFlag
reading_phrase nullsFlagDecl : "NULL どうしを等しいとみなすかを表す変数の宣言の文"
  note "値は乱数で決めるので、TRUE も FALSE もありうる。検証は、どちらの場合にも及ぶ。" := Adapter.nullsFlagDeclaration
reading_phrase dbtMatching (d : Adapter.DbtUpdate) (key : Adapter.DbtKey) (nullsMatch : Option Bool) :
    "dbt が MERGE の on に書く条件の一覧（宣言は{d}、キーは{key}、NULL どうしの一致の扱いは{nullsMatch}）"
  note "更新先を絞る条件、分割列についてのいつも真の条件（require_partition_filter が真のとき）、キーの条件の順。キーなしなら、キーの条件は FALSE。" := d.matching key nullsMatch
reading_phrase dbtUpdated (d : Adapter.DbtUpdate) (columns : List String) : "{d}により MERGE が更新する列の一覧（既存のテーブルの列は{columns}）"
  note "merge_update_columns があればその列。無ければ、merge_exclude_columns の列を除いた全部の列。" := d.updated columns
reading_phrase dbtUpdateJobs (d : Adapter.DbtUpdate) (t : Adapter.Destination) (query : String) :
    "dbt が既存のテーブルを変えるために送るジョブの一覧（宣言は{d}、書き込み先は{t}、増分クエリは{query}）" := d.jobs t query
reading_phrase updateStatementJobs (u : Adapter.UpdateStatement) (t : Adapter.Destination) (query : String) :
    "{u}から書いた、既存のテーブルを変える文のジョブごとの一覧（書き込み先は{t}、増分クエリは{query}）"
  note "正確に書けない文では空。" := u.jobs t query
reading_phrase updateTextOf (u : Adapter.UpdateStatement) (t : Adapter.Destination) (query : String) :
    "{u}から書いた、既存のテーブルを変える文の一覧（ジョブの区切りは除く、書き込み先は{t}、増分クエリは{query}）" := Adapter.updateText u t query
reading_phrase suffixedOf (table suffix : String) : "名前{table}の最後の部分に{suffix}を付けた名前"
  note "逆引用符で終わる名前では、その内側に付ける。" := Adapter.suffixed table suffix

/-! ## Flowtract.Adapter.Sent -/

reading_phrase scriptTextOf (texts : List String) : "文の並び{texts}を 1 つのスクリプトにつないだ文字列"
  note "空白だけのものは除き、文の区切りが無いものの後にはセミコロンを置く。" := Adapter.scriptText texts
reading_names Flowtract.Adapter.creation_stored : n => "ノード", path => "実行の種類", t => "書き込み先", js => "本体のジョブの一覧", text => "作成の文", q => "クエリ"
reading_phrase rawNodeMainJobs (n : Adapter.RawNode) (t : Adapter.Destination) (path : Adapter.RunPath) :
    "{path}の実行で{n}のテーブルに書く文の、ジョブごとの一覧（書き込み先は{t}、書けなければ値なし）" := n.mainJobs t path
reading_phrase splitMainOf (ps : List Adapter.Piece) : "ジョブの部分の並び{ps}を、本体の文より前の SQL と後の部分に分けた組（本体の文が無ければ値なし）" := Adapter.splitMain ps
reading_phrase textsOfPiecesOf (ps : List Adapter.Piece) : "ジョブの部分の並び{ps}の、本体の文を除いた SQL の一覧" := Adapter.textsOfPieces ps
reading_phrase pieceFill (jobs : List (List String)) (job : List Adapter.Piece) : "ジョブ{job}の本体の文の場所に、文{jobs}を入れたジョブの一覧"
  note "入れる文が複数のジョブに分かれていれば、前の SQL は最初の、後の SQL は最後のジョブに入る。本体の文が無いジョブは、その SQL だけのジョブのまま。" := Adapter.Piece.fill jobs job
reading_phrase rawNodeJobs (n : Adapter.RawNode) (t : Adapter.Destination) (path : Adapter.RunPath) :
    "{n}について{path}の実行で送るジョブの、スクリプトとしての文字列の一覧（書き込み先は{t}、書けなければ値なし）" := n.jobs t path
reading_phrase rawNodeIntermediate (n : Adapter.RawNode) : "{n}の更新の途中で使うテーブルの名前の組"
  note "1 つ目は SQL に書く形。2 つ目はデータセットの中に作られる場合の完全な名前で、ジョブの中だけの一時テーブルなら値なし。実際の名前は実行ごとに決まるので、Flowtract が決めた名前を使う。" := n.intermediate
reading_phrase rawNodeDestination (n : Adapter.RawNode) (columns : List String) : "{n}の更新の文の書き込み先（既存のテーブルの列は{columns}）" := n.destination columns
reading_phrase rawNodeHelpers (n : Adapter.RawNode) : "{n}のスクリプトが、対象のほかに書いてよいテーブルの一覧" := n.helpers
reading_phrase rawNodeEarlier (n : Adapter.RawNode) (path : Adapter.RunPath) : "{n}について{path}の実行で、本体のジョブより前に送るジョブの文字列の一覧"
  note "dbt では、pre-hook のジョブ。空白だけのものは送らない。" := n.earlier path
reading_phrase rawNodeAsked (n : Adapter.RawNode) (path : Adapter.RunPath) : "{n}について{path}の実行で、ツールが対象の列を途中で読むまでに送るジョブの数（途中で読まなければ値なし）"
  note "dbt の増分モデルと snapshot の更新では、本体より前のジョブの数。snapshot の作成では、テーブルを作るジョブまでの数。Dataform は、実行の前に読む。" := n.asked path
reading_phrase rawNodeCopySource (n : Adapter.RawNode) : "{n}で、分割を複製のジョブで置き換えるときの、複製の元になる途中のテーブルの名前（置き換えなければ値なし）"
  note "dbt の copy_partitions のとき。" := n.copySource
reading_phrase rawNodeStaging (n : Adapter.RawNode) : "{n}の更新の前に、ツールが既存のテーブルと列を比べる途中のテーブルの名前と、型も比べるかどうかの組（比べない設定なら値なし）"
  note "Dataform は名前だけ、dbt は名前と型を比べる。" := n.staging?
reading_phrase rawNodeWritten (n : Adapter.RawNode) : "{n}の作者が書いた、問い合わせと、更新の文に書き込まれる条件や式"
  note "前後の処理の SQL は含まない。" := n.written
reading_phrase rawNodeTaken (n : Adapter.RawNode) : "{n}の SQL に現れる、ツールか Flowtract が文に書き加える名前（無ければ値なし）"
  note "現れれば取り違えるので、断る理由になる。大文字と小文字は区別しない。" := n.taken?

/-! ## Flowtract.Adapter.Update -/

reading_phrase dataformStatementFrom (strategy : Option String) (key : Adapter.DeclaredKey) (partitionBy : Option String) (rest : Adapter.DataformUpdate) :
    "Dataform の宣言から決まる更新の文（方式：{strategy}、キー：{key}、分割の式：{partitionBy}、そのほか：{rest}）" := Adapter.dataformStatement strategy key partitionBy rest
reading_phrase dbtStatementFrom (strategy : Option String) (key : Adapter.DeclaredKey) (partitions : List String) (rest : Adapter.DbtUpdate) :
    "dbt の宣言から決まる更新の文（方式：{strategy}、キー：{key}、置き換えるパーティション：{partitions}、そのほか：{rest}）" := Adapter.dbtStatement strategy key partitions rest
reading_phrase updateStatementPlain (u : Adapter.UpdateStatement) : "{u}に、方法とキーのほかに文を変える設定が無いかどうか"
  note "行や更新先を絞る条件、更新する列の限定、列の違いの確認、sql_header を調べる。正確に書けない文では偽。" := u.plain

/-! ## Flowtract.Adapter.Read -/

reading_phrase jobsJsonOf (jobs : List (List Adapter.Piece)) : "ジョブの並び{jobs}を報告に書く JSON の値" := Adapter.jobsJson jobs

/-! ## Flowtract.Adapter.Dataform -/

reading_phrase dataformOptionFields (k : Bool) : "additionalOptions に書けるテーブルのオプションの表（実行をまたいで行を保つテーブルか：{k}）" := Adapter.Dataform.optionFields k
reading_noun dataformViewOptionFields : "additionalOptions に書ける論理ビューのオプションの表" := Adapter.Dataform.viewOptionFields
reading_phrase dataformBigqueryFields (partitioned : Bool) : "Dataform の bigquery のキーの表（パーティションの式があるか：{partitioned}）"
  note "パーティションの有効期限と絞り込みの必須化は、式があるときだけ送られるので、扱いが変わる。" := Adapter.Dataform.bigqueryFields partitioned
reading_phrase dataformPartitioned (a : Adapter.Json) : "Dataform のアクション{a}にパーティションの式が書かれているかどうか" := Adapter.Dataform.partitioned a
reading_phrase settingsStandsAlone (s : String) : "文字列{s}が、文の途中にそのまま書かれても、その場所を終わらせないかどうか"
  note "引用符、注釈、括弧が中で閉じ、; が無いこと。引用符の中の逆斜線の書き方は、解析器が受け付けるものだけであること。" := GoogleSql.Lex.standsAlone s
reading_phrase lexHexDigit (c : Char) : "文字{c}の、16 進数の数字としての値" := GoogleSql.Lex.hexDigit? c
reading_phrase lexDigits (b : Nat) (cs : List Char) : "数字の並び{cs}の、{b}進数としての値" := GoogleSql.Lex.digits? b cs
reading_phrase lexPlainEscape (c : Char) : "逆斜線の後の 1 文字{c}が表す文字" := GoogleSql.Lex.plainEscape? c
reading_phrase lexCodePoint (n : Nat) : "番号{n}の文字（サロゲートと、範囲の外なら、なし）" := GoogleSql.Lex.codePoint? n
reading_phrase lexUnescaped (b : Bool) (cs : List Char) : "引用符の中に書かれた{cs}の、逆斜線で始まる書き方を直したもの（BYTES かどうかは{b}、受け付けられない書き方があれば、なし）" := GoogleSql.Lex.unescaped b cs
reading_phrase lexNewlines (cs : List Char) : "{cs}の改行を LF にそろえたもの" note "CR LF と、LF の続かない CR が、LF になる。\\ のすぐ後の文字は、そのまま。" := GoogleSql.Lex.newlines cs
reading_phrase lexPieceValue (p : GoogleSql.Lex.Piece) : "部分{p}が表す文字の並び（解析器が受け付けない書き方があれば、なし）" := GoogleSql.Lex.Piece.value? p
reading_names Flowtract.GoogleSql.Lex.alone_values : "s" => "書き入れる文字列", "p" => "文字列の部分", "v" => "表す文字の並び"
reading_phrase settingsUnstruct (b : Bool) (ps : List GoogleSql.Lex.Piece) : "部分の並び{ps}から、組の前の STRUCT と、組の中の名前を除いたもの（始まりが STRUCT の括弧の中か：{b}）" := Adapter.unstruct b ps
reading_names Flowtract.Adapter.option_labels_apart : "s" => "書かれた文字列", "o" => "開く括弧", "rest" => "残りの部分", "l" => "ラベル一覧", "p" => "ラベル"
reading_phrase settingsSealed (ps : List GoogleSql.Lex.Piece) : "部分の並び{ps}が、後に続く文字を引用符や注釈の中に入れないかどうか" := GoogleSql.Lex.isSealed ps
reading_phrase settingsDepth (n : Nat) (ps : List GoogleSql.Lex.Piece) : "{n}個の括弧が開いているところに部分の並び{ps}を続けた後で、開いている括弧の数"
  note "開いていない括弧を閉じるか、; があれば「なし」。" := GoogleSql.Lex.depth n ps
reading_phrase settingsEndsBefore (p : GoogleSql.Lex.Piece) (d : Char) : "部分{p}が、直後に文字{d}が続いてもそこで終わるかどうか" := GoogleSql.Lex.Piece.endsBefore p d
reading_phrase settingsPlaced (texts : List (String × String)) : "{texts}のうち、書き入れる場所を終わらせうるものの一覧" := Adapter.placedProblems texts
reading_phrase settingsOptionValue (s : String) : "文字列{s}が、OPTIONS の中で 1 つの値として読めるかどうか"
  note "書き入れる場所を終わらせず、語、文字列、空白と、値を書くための記号だけからなること。" := Adapter.optionValue s
reading_noun settingsOptionKind : "OPTIONS の設定が受け付ける値の種類" := Adapter.OptionKind
reading_phrase settingsOptionText : "引用符で囲んだ文字列" := Adapter.OptionKind.text
reading_phrase settingsOptionTruth : "真偽値" := Adapter.OptionKind.truth
reading_phrase settingsOptionPositive : "0 より大きい数" := Adapter.OptionKind.positive
reading_phrase settingsOptionLabels : "キーと値の組の一覧" := Adapter.OptionKind.labels
reading_phrase settingsOptionInstant : "時刻" := Adapter.OptionKind.instant
reading_phrase settingsOptionInterval : "時間の長さ" := Adapter.OptionKind.interval
reading_phrase settingsOptionKey : "暗号鍵の名前" := Adapter.OptionKind.key
reading_phrase settingsKeyText (s : String) : "文字列{s}が、暗号鍵の名前の形かどうか" := GoogleSql.keyText s
reading_phrase settingsTagKeyText (s : String) : "文字列{s}が、タグのキーの名前の形かどうか" := GoogleSql.tagKeyText s
reading_phrase settingsExpiryFits (n : Nat) : "実行の時点の{n}秒後を、テーブルの期限にできるかどうか（実行の時点によるなら、なし）" := GoogleSql.expiryFits n
reading_phrase settingsHoursFit (v : Adapter.Json) : "{v}時間後の時刻を、テーブルの期限にできるかどうか（実行の時点によるなら、なし）" := Adapter.Dbt.hoursFit v
reading_phrase settingsPartitionColumn (p : Adapter.PartitionSpec) : "分割の宣言{p}の列の名前（逆引用符を除いたもの）" := Adapter.Dbt.partitionColumn p
reading_phrase settingsComputedOption (n v : String) : "設定{n}に、BigQuery が計算する値{v}が書かれているときに、外部で確認する事実の文" := GoogleSql.computedOption n v
reading_noun settingsIntervalBreaks : "時間の長さの部分と、その後に書く文字の表" := Adapter.intervalBreaks
reading_phrase settingsSplitDigits (d : Bool) (bs s : List Char) : "文字の並び{s}が、数字の並びを文字{bs}で順に区切ったものかどうか（最後に小数点を許すかどうかは{d}）" := Adapter.splitDigits d bs s
reading_phrase settingsIntervalText (u v : String) (s : List Char) : "文字の並び{s}が、部分{u}から{v}までの時間の長さかどうか" := Adapter.intervalText u v s
reading_phrase settingsIsComputed (ps : List GoogleSql.Lex.Piece) : "部分の並び{ps}の値が、計算しないと分からないかどうか" := Adapter.isComputed ps
reading_phrase settingsOptionTakesOf (n s : String) : "文字列{s}が、設定{n}の受け付ける種類の値かどうか（計算しないと分からなければ、なし）" := Adapter.optionTakes n s
reading_phrase settingsComputedPremises (l n s : String) : "場所{l}に書かれた設定{n}の値{s}を計算しないときに、外部で確認する事実の一覧" := Adapter.computedPremises l n s
reading_phrase settingsOptionTakes (k : Adapter.OptionKind) (s : String) : "文字列{s}が、{k}を表す書き方かどうか（計算しないと分からなければ、なし）"
  note "NULL は、どの種類でもよい。BigQuery は、NULL を書いた設定を無視する。" := Adapter.OptionKind.takes k s
reading_noun settingsOptionKinds : "OPTIONS の設定の名前と、それが受け付ける値の種類の表" := Adapter.optionKinds
reading_noun settingsReservedWords : "GoogleSQL の予約語の一覧" := Adapter.reservedWords
reading_phrase settingsBareName (s : String) : "文字列{s}が、引用符の無い 1 つの名前だけかどうか" := Adapter.bareName s
reading_noun settingsBareNamed : "引用符の無い名前を書いてよい設定の一覧" := Adapter.bareNamed
reading_phrase settingsTooLong (c : Bool) (s : String) : "説明の文{s}が、BigQuery の許す長さを超えるかどうか（列の説明かどうかは{c}）" := GoogleSql.descriptionTooLong c s
reading_phrase dataformDescriptionProblems (a : Adapter.Json) : "Dataform のアクション{a}の説明のうち、長すぎるものの理由の一覧" := Adapter.Dataform.descriptionProblems a
reading_phrase settingsOptionFits (n s : String) : "文字列{s}が、OPTIONS の設定{n}に書いてよい値かどうか"
  note "一つの値として読めて、その設定の受け付けない値だとは分からないこと。" := Adapter.optionFits n s
reading_phrase settingsRangeProblem (a b i : Int) : "始まり{a}、終わり{b}、幅{i}の整数の範囲による分割を、BigQuery がどの実行でも受け付けない理由（受け付けうるならなし）" := GoogleSql.rangeProblem a b i
reading_phrase settingsRangeTextProblem (a b i : String) : "文字列{a}、{b}、{i}を始まり、終わり、幅とする整数の範囲を、BigQuery がどの実行でも受け付けない理由（受け付けうるならなし）" := Adapter.rangeTextProblem a b i
reading_phrase settingsQuotedOnce (q : Char) (s : String) : "引用符{q}の間にそのまま書いた{s}が、1 つの文字列になるかどうか" := Adapter.quotedOnce q s
reading_phrase settingsQuotedPiece (p : GoogleSql.Lex.Piece) : "部分{p}が、逆引用符で囲んだ名前で、書かれたままの名前を表すかどうか" := Adapter.quotedPiece p
reading_phrase settingsNamePieces (ps : List GoogleSql.Lex.Piece) : "部分の並び{ps}が、点かハイフンでつないだ名前だけかどうか" := Adapter.namePieces ps
reading_phrase settingsNameText (s : String) : "文字列{s}が、列かテーブルの名前だけかどうか" := Adapter.nameText s
reading_phrase settingsReferenceText (s : String) : "文字列{s}が、テーブルの名前と、括弧の中の列の名前の並びかどうか" := Adapter.referenceText s
reading_phrase dataformWrittenTexts (t : Adapter.Json) : "Dataform の増分テーブル{t}の宣言のうち、更新の文にそのまま書き入れる文字列の一覧" := Adapter.Dataform.writtenTexts t
reading_phrase dataformDoubledOptions (t : Adapter.Json) : "Dataform のテーブル{t}を作る文の OPTIONS に、2 度書かれる設定の一覧" := Adapter.Dataform.doubledOptions t
reading_phrase dataformPlainProblems (t : Adapter.Json) : "Dataform のテーブル{t}の、パーティションの期限と絞り込みの必須化のうち、数や真偽値でないものの一覧" := Adapter.Dataform.plainProblems t
reading_phrase dbtIsWhole (v : Adapter.Json) : "値{v}が、1 以上の整数か、それだけを書いた文字列かどうか" := Adapter.Dbt.isWhole v
reading_phrase dbtIsDuration (v : Adapter.Json) : "値{v}が、dbt の計算できる 0 より大きい時間の数か、読み飛ばす値かどうか" := Adapter.Dbt.isDuration v
reading_phrase dbtOptionPremises (e : Adapter.Json) : "dbt の要素{e}の OPTIONS に、計算しないと分からない値が書かれているときに、外部で確認する事実の一覧" := Adapter.Dbt.optionPremises e
reading_phrase dbtIsPositive (v : Adapter.Json) : "値{v}が、0 より大きい数か、それだけを書いた文字列かどうか" := Adapter.Dbt.isPositive v
reading_phrase dbtIsTruth (v : Adapter.Json) : "値{v}が、真偽値か、それだけを書いた文字列かどうか" := Adapter.Dbt.isTruth v
reading_phrase settingsTypeRest (n : Nat) (ps : List GoogleSql.Lex.Piece) : "開いている{n}個の括弧の後に、部分の並び{ps}が型の残りとして続くかどうか" := Adapter.typeRest n ps
reading_phrase settingsTypeText (s : String) : "文字列{s}が、1 つの型として読めるかどうか" := Adapter.typeText s
reading_phrase dbtContractTextProblems (e : Adapter.Json) : "dbt のモデル{e}の、強制される契約の列のうち、名前か型が決まった形でないものの一覧" := Adapter.Dbt.contractTextProblems e
reading_noun dbtKeysReadElsewhere : "ほかの種類のノードで dbt が読むキーの一覧" := Adapter.Dbt.keysReadElsewhere
reading_noun dbtLaterKeyPremise : "dbt 2 の定める名前のキーについて確認を求める文" := Adapter.Dbt.laterKeyPremise
reading_noun dbtLaterFields : "dbt 2 の定める名前のキーの表" := Adapter.Dbt.laterFields
reading_phrase dbtWithLater (table : List Adapter.Field) : "キーの表{table}に、dbt 2 の定める名前のキーを、対応しない設定として加えた表" := Adapter.Dbt.withLater table
reading_noun dbtElsewhereKeyPremise : "ほかの種類のノードで読まれるキーについて確認を求める文" := Adapter.Dbt.elsewhereKeyPremise
reading_phrase dbtUnknownKeyPremise (k : String) : "表に無いキー{k}について確認を求める文" := Adapter.Dbt.unknownKeyPremise k
reading_phrase dbtOptionShapes (e : Adapter.Json) : "dbt が要素{e}について OPTIONS の中にそのまま書く設定と、その形の表" := Adapter.Dbt.optionShapes e
reading_phrase dbtOptionProblems (e : Adapter.Json) : "dbt の要素{e}の、OPTIONS の中にそのまま書かれる設定のうち、決まった形でないものの一覧" := Adapter.Dbt.optionProblems e
reading_phrase dbtWrittenTexts (e : Adapter.Json) : "dbt のモデル{e}の宣言のうち、文にそのまま書き入れる文字列の一覧" := Adapter.Dbt.writtenTexts e
reading_phrase dataformOptionProblems (options : Adapter.Json) : "additionalOptions の内容{options}のうち、1 つの値として読めないものの一覧" := Adapter.Dataform.optionProblems options
reading_noun dataformPlainFields : "Dataform の増分更新をしないテーブルとビューのキーの表" := Adapter.Dataform.plainFields
reading_noun dataformOperationFields : "Dataform の操作のキーの表" := Adapter.Dataform.operationFields
reading_phrase dataformSent (texts : List String) : "{texts}から、空白だけのものを除いた SQL の一覧" note "空白だけの SQL は、ツールが送らない。" := Adapter.Dataform.sent texts
reading_phrase dataformScriptJob (before after : List String) : "前の SQL {before}、本体の文、後の SQL {after}の順に並べた 1 つのジョブ" := Adapter.Dataform.scriptJob before after
reading_phrase dataformIdleTexts (r : Adapter.Runs) : "{r}の SQL のうち、文を含まないので実行がいつも失敗するものの一覧" := Adapter.Dataform.idleTexts r
reading_phrase scriptNoStatement (s : String) : "{s}が、空白だけではないが、文を 1 つも含まないかどうか" := Adapter.noStatement s
reading_phrase scriptEmptyStatement (s : String) : "{s}が、注釈のほかに `;` しか含まないかどうか" := Adapter.emptyStatement s
reading_phrase dataformOpenTexts (r : Adapter.Runs) : "{r}の SQL のうち、注釈か引用符が閉じないまま終わるものの一覧" := Adapter.Dataform.openTexts r
reading_phrase dataformOtherNodes (kind : String) (a : Adapter.Json) : "種別{kind}の Dataform のアクション{a}から読み取ったノードの一覧"
  note "ノートブック、データ準備、プロパティグラフなど。target と targets の名前ごとに 1 つ。" := Adapter.Dataform.otherNodes kind a
reading_phrase dataformActionSettings (fs : List Adapter.Field) (t : Adapter.Json) : "Dataform のアクション{t}に宣言された設定の一覧（種類に応じたキーの表：{fs}）" := Adapter.Dataform.actionSettings fs t
reading_phrase dataformSettingsOf (j : Adapter.Json) (name : String) : "Dataform のコンパイル結果{j}の、名前が{name}のテーブルか操作に宣言された設定の一覧"
  note "ほかの種類のアクションと、無い名前では、空。" := Adapter.Dataform.settingsOf j name

/-! ## Flowtract.Adapter.Dbt -/

reading_phrase dbtContextNames (c : Adapter.Dbt.Context) : "{c}での、識別名から名前への対応表" := c.names
reading_phrase dbtContextEphemeral (c : Adapter.Dbt.Context) : "{c}での、一時的なモデルの識別名とその依存先の一覧" := c.ephemeral
reading_phrase dbtHeaderWrites (words : List String) : "語の並び{words}に、テーブルを変えうる文の語があるかどうか" := Adapter.Dbt.headerWrites words
reading_phrase dbtHeaderReads (words : List String) : "語の並び{words}に、テーブルを読む句の語 FROM があるかどうか" := Adapter.Dbt.headerReads words
reading_phrase dbtHeaderDefines (words : List String) : "語の並び{words}に、一時的な関数を作る文があるかどうか" := Adapter.Dbt.headerDefines words
reading_phrase labelRuleText : "使えないラベルについての報告が述べる、ラベルの決まりの文" := GoogleSql.labelRule
reading_noun dbtToolVariables : "dbt がクエリと同じジョブの中で宣言する変数の名前の一覧" := Adapter.Dbt.toolVariables
reading_phrase dbtRepeatProblems (what : String) (e : Adapter.Json) :
    "dbt のモデル{e}について、dbt がテーブルを書くジョブとは別にもう一度送るもののための、対応範囲外の理由の一覧（報告に添えるコンパイル結果の説明は{what}）" := Adapter.Dbt.repeatProblems what e
reading_phrase dbtSwitchedOn (key : String) (c : Adapter.Json) : "{c}に、設定{key}が、空でも偽でもない値で書かれているかどうか" := Adapter.Dbt.switchedOn key c
reading_phrase dbtDocProblems (e : Adapter.Json) : "dbt の要素{e}の説明のうち、dbt が正しく書けないか、BigQuery が受け付けないものの理由の一覧" := Adapter.Dbt.docProblems e
reading_phrase dbtLabelText (key : Bool) (s : String) : "文字列{s}が、BigQuery がラベルに許すものかどうか（キーかどうかは{key}）" := GoogleSql.labelText key s
reading_phrase dbtLabelProblems (e : Adapter.Json) : "dbt の要素{e}のラベルとタグのうち、BigQuery が受け付けないものの理由の一覧" := Adapter.Dbt.labelProblems e
reading_phrase dbtStatementWords (sql : String) : "{sql}の、注釈と文字列の外にある語の一覧" := Adapter.Dbt.statementWords sql
reading_phrase dbtTrailTrimmed (s : String) : "{s}から、末尾の空白と ASCII の外の文字を除いたもの" := Adapter.Dbt.trailTrimmed s
reading_phrase schemaQuotedChar (c : Char) : "文字{c}が、逆引用符の間にそのまま書けるかどうか" := Schema.quotedChar c
reading_phrase schemaPlainChar (c : Char) : "文字{c}が、テーブルの名前の中で、その文字だけを表すかどうか" := Schema.plainChar c
reading_phrase schemaUnsure (n : String) : "テーブルの名前{n}に、その文字だけを表すのでない文字があるかどうか" := Schema.unsure n
reading_phrase schemaMayStandFor (a b : List Char) : "書かれた名前{a}が、名前{b}を表しうるかどうか" note "書かれた名前の、別の文字を表しうる最初の文字より後は、何を表してもよいものとして比べる。" := Schema.mayStandFor a b
reading_phrase readingMade (r : Adapter.Reading) : "{r}の、プロジェクトが作るテーブルとビューの名前と、それを作るものの名前の組の一覧" := Adapter.Reading.made r
reading_phrase nodeNamesDenoted (n : Adapter.RawNode) : "{n}の名前と、それが依存するどのテーブルの名前も、逆引用符で囲めば、1 つの名前として読まれ、その名前自身を表す" := Adapter.NamesDenoted n
reading_phrase dbtEntryNode (c : Adapter.Dbt.Context) (i f : Option Adapter.Json) (e : Adapter.Json) : "文脈{c}、増分更新のマニフェスト{i}、全件更新のマニフェスト{f}のもとで、dbt の nodes の要素{e}から読み取ったノード" := Adapter.Dbt.entryNode c i f e
reading_phrase dbtQuotedRelation (p : String × String × String) : "3 つの名前{p}を、それぞれ逆引用符で囲んで点でつないだ文字列" := Adapter.Dbt.quotedRelation p
reading_phrase schemaReadableName (n : String) : "{n}が、読むテーブルの名前として使える文字だけからなるかどうか" := Schema.readableName n
reading_phrase policyPartChar (c : Char) : "文字{c}が、データベース、スキーマ、テーブルの名前に使えるかどうか" := Adapter.partChar c
reading_phrase policyPartOk (s : String) : "{s}が、名前の部分として、逆引用符の間にそのまま書けるかどうか" := Adapter.partOk s
reading_phrase policyReadPartOk (s : String) : "{s}が、読むだけのテーブルの名前の部分として、逆引用符の間にそのまま書けるかどうか" note "最後の 1 文字は、ワイルドカードの * でもよい。" := Adapter.readPartOk s
reading_phrase policyQualified (d s n : String) : "データベース{d}、スキーマ{s}、テーブル{n}を点でつないだ名前" := Adapter.qualified d s n
reading_phrase dbtRelationParts (leaf : String) (e : Adapter.Json) : "要素{e}に書かれた、データベース、スキーマ、テーブル（キー{leaf}）の名前の組" note "どれかが無ければ「なし」。" := Adapter.Dbt.relationParts leaf e
reading_phrase dbtRelationOk (leaf : String) (e : Adapter.Json) : "要素{e}の relation_name が、データベース、スキーマ、テーブル（キー{leaf}）の名前から作った文字列と同じで、どの名前もそのまま書けるかどうか" := Adapter.Dbt.relationOk leaf e
reading_phrase lexDenotes (p : GoogleSql.Lex.Piece) : "逆引用符で囲んだ名前{p}が表す名前" note "名前でないものと、\\ で始まる書き方を含むものでは「なし」。" := GoogleSql.Lex.Piece.denotes? p
reading_phrase dbtLeafOk (s : String) : "{s}が、どの引用符の間にもそのまま書ける名前の部分であるかどうか" := Adapter.Dbt.leafOk s
reading_phrase dbtPointerLeaf (e : Adapter.Json) : "dbt のモデル{e}の最新の版のために書かれるビューの、テーブル名の部分" := Adapter.Dbt.pointerLeaf e
reading_phrase dbtPointerTextProblems (e : Adapter.Json) : "dbt のモデル{e}の最新の版のために書かれるビューの名前についての、対応範囲外の理由の一覧" := Adapter.Dbt.pointerTextProblems e
reading_phrase dbtSeedTypeProblems (e : Adapter.Json) : "dbt のシード{e}の設定 column_types のうち、型一つと読めないものの一覧" := Adapter.Dbt.seedTypeProblems e
reading_phrase settingsQuotedBody (s : String) : "三重の引用符の間に dbt が書く形にした本体{s}が、1 つの文字列になるかどうか" := Adapter.quotedBody s
reading_phrase settingsArgumentType (s : String) : "{s}が、関数の引数の型として読めるかどうか" := Adapter.argumentType s
reading_phrase dbtFunctionArguments (e : Adapter.Json) : "dbt の関数の要素{e}の引数の一覧" := Adapter.Dbt.functionArguments e
reading_phrase dbtWrittenValue (v : Adapter.Json) : "設定の値{v}を、文に書く形にした文字列" := Adapter.Dbt.writtenValue v
reading_phrase dbtFunctionBodyProblems (e : Adapter.Json) : "dbt の関数の要素{e}の、本体と設定のうち、書き入れる場所を終わらせうるものの一覧" := Adapter.Dbt.functionBodyProblems e
reading_phrase dbtFunctionTextProblems (e : Adapter.Json) : "dbt の関数の要素{e}の文字列のうち、書き入れる場所を終わらせうるものの一覧" := Adapter.Dbt.functionTextProblems e
reading_phrase dbtFunctionProblems (e : Adapter.Json) : "dbt の関数の要素{e}を、関数を定義するだけのものとは扱えない理由の一覧（フックと、標準でない作り方）" := Adapter.Dbt.functionProblems e
reading_phrase dbtFunctionText (e : Adapter.Json) : "dbt の関数の要素{e}を作るために dbt の送る文（分からなければ値なし）" := Adapter.Dbt.functionText? e
reading_names Flowtract.Adapter.Dbt.function_sent : ctx => "マニフェストの文脈", inc => "増分のマニフェスト", fr => "全件更新のマニフェスト", e => "関数の要素", n => "読んだノード", text => "送る文"
reading_phrase dbtBehindEphemeral (l : List (String × List String)) (id x : String) : "一時的なモデルの一覧{l}で、識別名{id}から一時的なモデルだけを通って、一時的なモデルでない{x}にたどり着く" := Adapter.Dbt.BehindEphemeral l id x
reading_phrase dbtIsThroughEphemeral (l : List (String × List String)) (id x : String) : "一時的なモデルの一覧{l}で、識別名{id}から一時的なモデルだけを通って、一時的なモデル{x}にたどり着く"
  note "出発点が、それ自体、一時的なモデルなら、たどり着く先に入る。" := Adapter.Dbt.ThroughEphemeral l id x
reading_phrase dbtDependsOn (e : Adapter.Json) : "dbt の要素{e}の depends_on に書かれたノードの識別名の一覧" := Adapter.Dbt.dependsOn e
reading_phrase dbtThroughEphemeral (ephemeral : List (String × List String)) (n : Nat) (id : String) :
    "識別名{id}を、ephemeral のモデルならその依存先に置き換えた一覧（ephemeral のモデルと依存先は{ephemeral}、置き換えは{n}回まで）"
  note "ephemeral のモデルはテーブルを作らず、その SQL は使う側のモデルに埋め込まれる。" := Adapter.Dbt.throughEphemeral ephemeral n id
reading_phrase dbtThroughEphemeralFn (ephemeral : List (String × List String)) (n : Nat) :
    "識別名を、ephemeral のモデルならその依存先に置き換える関数（ephemeral のモデルと依存先は{ephemeral}、置き換えは{n}回まで）" := Adapter.Dbt.throughEphemeral ephemeral n
reading_noun dbtContractFields : "dbt の設定 contract のキーの表" := Adapter.Dbt.contractFields
reading_noun dbtHookFields : "dbt のフックのキーの表" := Adapter.Dbt.hookFields
reading_noun dbtPartitionFields : "dbt の設定 partition_by のキーの表" := Adapter.Dbt.partitionFields
reading_phrase dbtWithCustom (custom : Bool) (table : List Adapter.Field) (obj : Adapter.Json) :
    "キーの表{table}に、{obj}に書かれた表に無いキーを、外部で確認する事実を伴うものとして加えた表（加えるか：{custom}）"
  note "加えないときは、dbt 2 の定める名前のキーだけを、対応しない設定として加える。dbt は、利用者が決めた名前のキーを設定と列の記述に書くことを許す。" := Adapter.Dbt.withCustom custom table obj
reading_phrase dbtHookProblems (c : Adapter.Dbt.Context) (key : String) (e : Adapter.Json) :
    "dbt のモデル{e}の、名前{key}のフックのうち実行されるもので、送られる SQL を成果物から決められないものの一覧（文脈は{c}）"
  note "SQL が無いもの、値の決まらない Jinja が残るもの、注釈か引用符が閉じないまま終わるもの、文を含まないもの。" := Adapter.Dbt.hookProblems c key e
reading_phrase dbtHeaderProblems (what : String) (e : Adapter.Json) :
    "dbt のモデル{e}の sql_header が、後ろに続く文と分けられない理由の一覧（報告に添えるコンパイル結果の説明は{what}）"
  note "セミコロンで終わらないもの、文字列でないもの、注釈のほかにセミコロンしか無いもの。無いか空白だけなら空。" := Adapter.Dbt.headerProblems what e
reading_phrase dbtEnforced (e : Adapter.Json) : "dbt のモデル{e}が契約の強制を宣言しているかどうか" := Adapter.Dbt.enforced e
reading_phrase dbtHasConstraint (kind : String) (c : Adapter.Json) : "{c}の制約の一覧に、種類{kind}の制約があるかどうか" := Adapter.Dbt.hasConstraint kind c
reading_phrase dbtConstraintOk (x : Adapter.Json) : "制約{x}が、契約の意味を変えない形で書かれているかどうか"
  note "式の付かない not_null か、primary_key、foreign_key、unique、check であること。" := Adapter.Dbt.constraintOk x
reading_phrase dbtConstraintsOf (kind : String) (c : Adapter.Json) : "{c}の制約の一覧のうち、種類が{kind}で、契約の意味を変えない形のもの" := Adapter.Dbt.constraintsOf kind c
reading_phrase dbtKeysOf (e : Adapter.Json) : "dbt のモデル{e}が強制する契約の主キーを、テーブルを作る文に書く形にしたもの" := Adapter.Dbt.keysOf e
reading_phrase dbtForeignKeys (e : Adapter.Json) : "dbt のモデル{e}が強制する契約の外部キーの一覧" note "それぞれ、キーの列と制約。" := Adapter.Dbt.foreignKeys e
reading_phrase dbtForeignTarget (x : Adapter.Json) : "外部キー{x}が参照するテーブルと、名前の挙がっている列の数" := Adapter.Dbt.foreignTarget x
reading_phrase dbtForeignProblems (e : Adapter.Json) : "dbt のモデル{e}が強制する契約の制約のうち、BigQuery がどの実行でも受け付けないものの一覧" := Adapter.Dbt.foreignProblems e
reading_phrase dbtForeignOf (e : Adapter.Json) : "dbt のモデル{e}が強制する契約の外部キーの、列、参照先のテーブルとその列" := Adapter.Dbt.foreignOf e
reading_phrase dbtTwiceNamed (e : Adapter.Json) : "dbt のモデル{e}が強制する契約の外部キーのうち、同じ名前が 2 度あるもの" := Adapter.Dbt.twiceNamed e
reading_phrase dbtUnorderedProblems (x : Adapter.Dbt.Context) (e : Adapter.Json) : "{x}で読む dbt のモデル{e}が強制する契約の外部キーのうち、プロジェクトが作るテーブルを、依存先に挙げないまま参照するもの" := Adapter.Dbt.unorderedProblems x e
reading_phrase rawForeign (n : Adapter.RawNode) : "{n}の強制される契約の外部キーの一覧" := n.foreign
reading_phrase dbtBareName (s : String) : "名前{s}を、逆引用符を除いて小文字にしたもの" := Adapter.Dbt.bareName s
reading_phrase dbtContractProblems (e : Adapter.Json) : "dbt のモデル{e}が強制する契約のうち、送られる文を決められないものの一覧"
  note "列が無い、型が無い、入れ子の列がある、契約の意味を変えうる制約がある、のどれか。強制しなければ空。" := Adapter.Dbt.contractProblems e
reading_phrase dbtHookKeyProblems (x : Adapter.Dbt.Context) (e : Adapter.Json) : "{x}で読む dbt のモデル{e}の、強制される契約の外部キーのそばに置けないフックの一覧" := Adapter.Dbt.hookKeyProblems x e
reading_phrase dbtKeylessProblems (x : Adapter.Dbt.Context) (e : Adapter.Json) : "{x}で読む dbt のモデル{e}が強制する契約の外部キーのうち、主キーを宣言しない、このプロジェクトのモデルを参照するものの一覧" := Adapter.Dbt.keylessProblems x e
reading_phrase dbtPartitionDeclared (e : Adapter.Json) : "dbt のモデル{e}に、使われる partition_by が書かれているかどうか"
  note "ビューでは使われないので、偽になる。" := Adapter.Dbt.partitionDeclared e
reading_phrase dbtPartitionOf (e : Adapter.Json) : "dbt のモデル{e}から読んだパーティションの宣言（書かれていないか読めなければ値なし）" := Adapter.Dbt.partitionOf e
reading_phrase dbtPartitionTypeProblems (e : Adapter.Json) : "dbt のモデル{e}の partition_by の項目のうち、dbt が受け付けない型の値を持つものの一覧" := Adapter.Dbt.partitionTypeProblems e
reading_phrase dbtPartitionProblems (e : Adapter.Json) : "dbt のモデル{e}の partition_by が読めない理由の一覧" := Adapter.Dbt.partitionProblems e
reading_phrase dbtListOf (k : String) (e : Adapter.Json) : "dbt のモデル{e}の設定{k}に書かれた文字列の一覧（文字列の一覧が書かれていなければ空）" := Adapter.Dbt.listOf k e
reading_phrase dbtListProblems (e : Adapter.Json) : "増分更新のモデル{e}の設定のうち、文字列の一覧として読めないもの、同時に書けないもの、on_schema_change の dbt の知らない値の一覧"
  note "同時に書けないのは、merge_update_columns と merge_exclude_columns。増分更新のモデルでなければ空。" := Adapter.Dbt.listProblems e
reading_phrase dbtClusterOf (e : Adapter.Json) : "dbt のモデル{e}の cluster_by の列の一覧" := Adapter.Dbt.clusterOf e
reading_phrase dbtModelSettings (custom : Bool) (e : Adapter.Json) : "dbt のモデル{e}に宣言された設定の一覧（規則が知らないキーを受け入れるか：{custom}）" := Adapter.Dbt.modelSettings custom e
reading_phrase dbtCreationJob (e : Adapter.Json) (header code : Option String) :
    "dbt のモデル{e}のテーブルを作る文を含むジョブ（sql_header は{header}、コンパイル済みコードは{code}）"
  note "増分更新のモデルのコードが _dbt_max_partition を使えば、その変数の宣言が先頭に付く。常に作り直すモデルでも同じ。" := Adapter.Dbt.creationJob e header code
reading_phrase dbtProblemsOfSource (ns : List String) (e : Adapter.Json) : "dbt のソース{e}が対応範囲の外にある理由の一覧（ノードの名前：{ns}）"
  note "ノードと同じ名前であることも、理由になる。" := Adapter.Dbt.problemsOfSource ns e
reading_phrase dbtModelWarnings (custom : Bool) (e : Adapter.Json) : "dbt のモデル{e}についての警告の一覧（規則が知らないキーを受け入れるか：{custom}）"
  note "設定が伴う外で確認する事実と、transaction が false なので実行されないフック。" := Adapter.Dbt.modelWarnings custom e
reading_phrase dbtNodeWarnings (m : Adapter.Json) (rr : Option Adapter.Json) : "マニフェスト{m}の、対応している種別のモデルとソースについての警告の一覧（作成のときの実行結果：{rr}）" := Adapter.Dbt.nodeWarnings m rr

/-! ## Flowtract.Assess.Diagnosis -/

reading_phrase asAnswersFrom (pool : Assess.Pool) (id : Nat → String) (fuel k : Nat) :
    "番号{k}から順に、{id}が与える名前の答えを、続く限り{pool}から集めた一覧（多くて{fuel}個）" := Assess.answersFrom pool id fuel k
reading_phrase asScriptAnswers (pool : Assess.Pool) (n : String) : "ノード{n}が送るジョブの構文木と文についての答えを、{pool}から集めた一覧" := Assess.scriptAnswers pool n
reading_phrase asUnreadItem (t : Translate.Desk) (j k : Nat) (s : GoogleSql.Tree.Scope) (its : List GoogleSql.Tree.Script.Item) :
    "番号{j}のジョブの、番号{k}から始まる文{its}を順に読み、最初に読めなかった文についての解析器の答えと理由か、すべて読めたときに次の文から見える範囲のどちらかを与えたもの（読み取りに渡すものは{t}、最初の文から見える範囲は{s}）"
  note "番号は 0 から数える。読めなかった文の答えが無いか使えないときは、答えと理由は値なし。" := Assess.unreadItem t j k s its
reading_phrase asUnreadJob (t : Translate.Desk) (j : Nat) (s : GoogleSql.Tree.Scope) (texts : List String) :
    "番号{j}から始まるジョブ{texts}を順に読み、最初に断られた文についての解析器の答えと、断った理由（読み取りに渡すものは{t}、最初の文から見える範囲は{s}）"
  note "ジョブの番号は 0 から数える。断られた文が無いか、解析器の答えが無くて分からないときは値なし。ジョブを文に分けられないときは、ジョブの構文木の答えとその理由。" := Assess.unreadJob t j s texts
reading_phrase asRefusedStatement (D : GoogleSql.Tree.Decls) (stop : Translate.Stop) (found : Option (Proto.Msg × GoogleSql.Tree.Refusals × String)) :
    "ノードの文が断られたことによる妨げの一覧（宣言は{D}、終わり方は{stop}、断られた文についての解析器の答え、理由、場所は{found}）"
  note "断られた文が分かれば、その文の理由のすべてを挙げる。分からなければ、終わり方から分かる妨げを挙げる。" := Assess.refusedStatement D stop found
reading_noun asProgress (α : Type) : "解析器の答えを待つか終わったかのどちらか（終われば{α}を渡す）" := Assess.Progress α
reading_phrase asProgressNeed {α : Type} (requests : List Translate.Request) : "解析器への要求{requests}の答えを待つこと" := (Assess.Progress.need requests : Assess.Progress α)
reading_phrase asProgressDone {α : Type} (a : α) : "要求が残らず、{a}を得たこと" := Assess.Progress.done a
reading_phrase asDiagnoseStatements (p : Assess.Project) (pool : Assess.Pool) (done : Std.HashMap String Assess.NodeReport) (n : Adapter.RawNode) (parts : List Assess.PartReport) :
    "{n}が送る文の全体を調べた、クエリの診断と妨げ（プロジェクトは{p}、解析器の答えは{pool}、済んだ診断は{done}、クエリだけを調べた診断は{parts}）"
  note "文の並びを読めれば、クエリだけを切り出したときの妨げは挙げない。依存先の列が分からないか、クエリの SQL が分からなければ調べず、調べていないことを、その理由とともに妨げとして挙げる。" := Assess.diagnoseStatements p pool done n parts

end Flowtract.Words
