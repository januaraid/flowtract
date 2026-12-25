import Flowtract.Words.Trees
import Flowtract.SelfDescription
import Flowtract.Verify.EndToEnd
import Flowtract.Verify.Render
import Flowtract.Verify.Saved
import Flowtract.Examples.Fixtures
import Flowtract.Examples.EndToEnd

/-!
# Flowtract.Words.Rest — words for the parts around the SQL model

The typing of pipelines, the declarations of contracts as they are handed over, the certificates of a run and what a
report prints. Each entry was written after reading its definition.
-/

namespace Flowtract.Words

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

/-! ## Lists and texts -/

reading_phrase listGetD {α : Type} (xs : List α) (i : Nat) (d : α) : "{xs}の位置{i}の要素（無ければ{d}）" := xs.getD i d
reading_phrase listLookup {β : Type} (k : String) (xs : List (String × β)) : "組の一覧{xs}で最初に{k}に対応するもの（無ければ値なし）" := List.lookup k xs
reading_phrase listReplicate {α : Type} (n : Nat) (a : α) : "{a}を{n}個並べたもの" := List.replicate n a
reading_phrase listHeadOpt {α : Type} (xs : List α) : "{xs}の先頭の要素（空なら値なし）" := xs.head?
reading_phrase listZip {α β : Type} (xs : List α) (ys : List β) : "{xs}と{ys}の同じ位置の要素どうしの組" := List.zip xs ys
reading_phrase listMapMExcept {ε α β : Type} (f : α → Except ε β) (xs : List α) : "{f}を{xs}の要素に順に適用した値の並び（どれかが失敗ならその失敗）" := xs.mapM f
reading_phrase exceptBind {ε α β : Type} (x : Except ε α) (f : α → Except ε β) : "{x}の値に{f}を適用した結果（元が失敗ならその失敗）" := x >>= f
reading_phrase stringLength (s : String) : "{s}の文字数" := s.length
reading_phrase stringToUpper (s : String) : "{s}を大文字にしたもの" := s.toUpper

/-! ## Statements and pipelines -/

reading_noun statementWord : "SQLの文" note "問い合わせの実行計画と、結果の列の型。" := Statement
reading_phrase statementQuery (s : Statement) : "{s}の問い合わせ" := s.query
reading_phrase statementCols (s : Statement) : "{s}の出力の列の型" := s.cols
reading_phrase statementReads (s : Statement) : "{s}が読むテーブルの名前一覧" := s.reads
reading_phrase statementSemAt (w : World) (n : String) : "{w}のノード{n}での文の意味" := Flowtract.Verify.statementSem w n
reading_phrase statementTypeWords (cs : List Core.Contract) (cat : Pipeline.Catalog) (s : Statement) : "契約{cs}と{cat}のもとでの{s}の列の型（型が付かなければ値なし）" := Flowtract.Verify.statementType cs cat s
reading_phrase statementTypeFn (cs : List Core.Contract) : "契約{cs}のもとで文の列の型を求める関数" := Flowtract.Verify.statementType cs
reading_noun schemaWord : "ノードの列の型" := Pipeline.Schema
reading_phrase catalogSet (cat : Pipeline.Catalog) (n : String) (s : Pipeline.Schema) : "テーブル{n}の列の型を{s}にした{cat}" := cat.set n s
reading_phrase typeNodeWords {α : Type} (f : Pipeline.Catalog → α → Option Pipeline.Schema) (cat : Pipeline.Catalog) (n : String) (p : Pipeline.NodeProgram α) :
    "{f}で文に型を付けるときの、{cat}のもとでのノード{n}の定義{p}の型付けの結果" := Pipeline.typeNode f cat n p
reading_phrase typeDagWords {α : Type} (f : Pipeline.Catalog → α → Option Pipeline.Schema) (cat : Pipeline.Catalog) (ns : List (String × Pipeline.NodeProgram α)) :
    "{f}で文に型を付けるとき、{cat}から始めてノード{ns}に順に型を付けた後のカタログ（型が付かなければ値なし）" := Pipeline.typeDag f cat ns
reading_phrase typeCulpritWords {α : Type} (f : Pipeline.Catalog → α → Option Pipeline.Schema) (cat : Pipeline.Catalog) (ns : List (String × Pipeline.NodeProgram α)) :
    "{f}で文に型を付けるとき、{cat}から始めてノード{ns}のうち最初に型の付かないノード" := Pipeline.typeCulprit f cat ns
reading_phrase incrementalFaultWords {α : Type} (f : Pipeline.Catalog → α → Option Pipeline.Schema) (cat : Pipeline.Catalog) (n : String) (s : Pipeline.Schema) (i : Pipeline.Incremental α) :
    "{f}で文に型を付けるとき、{cat}のもとでの、列の型が{s}のノード{n}の増分更新{i}の誤り（無ければ値なし）" := Pipeline.incrementalFault f cat n s i
reading_phrase incrementalTypedWords {α : Type} (f : Pipeline.Catalog → α → Option Pipeline.Schema) (cat : Pipeline.Catalog) (n : String) (s : Pipeline.Schema) (i : Pipeline.Incremental α) :
    "{f}で文に型を付けるとき、{cat}のもとで、列の型が{s}のノード{n}の増分更新{i}の宣言に誤りが無いかどうか" := Pipeline.incrementalTyped f cat n s i
reading_phrase refreshTypedWords {α : Type} (f : Pipeline.Catalog → α → Option Pipeline.Schema) (cat : Pipeline.Catalog) (s : Pipeline.Schema) (i : Pipeline.Incremental α) :
    "{f}で文に型を付けるとき、{cat}のもとで、増分更新{i}の全件更新のクエリの列の型が{s}かどうか（別に持たなければ真）" := Pipeline.refreshTyped f cat s i
reading_phrase faultRefresh : "全件更新のクエリの列の型が作成のクエリの列の型でないという誤り" := Pipeline.TypeFault.refreshQuery
reading_phrase expectedTableWords (n : String) (ns : Option (List String)) (s : Pipeline.Schema) : "増分更新のノード{n}の、列名{ns}、列の型{s}から決まる、既にあるテーブルに期待するスキーマ" := Pipeline.expectedTable n ns s
reading_phrase expectedTablesWords {α : Type} (f : Pipeline.Catalog → α → Option Pipeline.Schema) (g : String → Option (List String)) (cat : Pipeline.Catalog) (ns : List (String × Pipeline.NodeProgram α)) :
    "{f}で文に型を付け、列名を{g}から得るときの、{cat}のもとでのノード{ns}の既にあるテーブルに期待するスキーマの一覧（型が付かなければ値なし）" := Pipeline.expectedTables f g cat ns
reading_phrase expectedColumns (t : Pipeline.ExpectedTable) : "{t}の期待する列の並び" := t.columns
reading_phrase expectedTableMk (n : String) (k : Pipeline.RelationKind) (cs : List Pipeline.ExpectedColumn) : "名前：{n}、種類：{k}、列：{cs}からなる期待するテーブル" := Pipeline.ExpectedTable.mk n k cs
reading_phrase expectedColType (c : Pipeline.ExpectedColumn) : "{c}の期待する型" := c.type
reading_phrase expectedColMk (n : Option String) (t : SqlType) (b : Bool) : "名前：{n}、型：{t}、NULL を持ちうるか：{b}からなる期待する列" := Pipeline.ExpectedColumn.mk n t b

/-! ## Results, assumptions, checkers -/

reading_phrase contractMkWords {I S : Type} (a : I → Prop) (p : I → S → Prop) (b : Bool) : "入力の条件：{a}、事後条件：{p}、成功まで求めるか：{b}からなる要件の契約" := Flowtract.Contract.mk a p b
reading_phrase totalSuccessWords {I S : Type} (m : Semantics I S) (c : Flowtract.Contract I S) :
    "{c}の入力の条件を満たすどの入力でも、{m}には成功する結果があり、失敗する結果も停止しない結果も無い" := TotalSuccess m c
reading_phrase assumptionDeclared (d : AssumptionDef) : "{d}の宣言する対象テーブルの名前一覧" note "内容を読むテーブルと、存在しないと述べるテーブルの両方。" := d.declared
reading_phrase assumptionRowMk (a : String × Digest) (ts : List String) (b : Option AssumptionAbout) (o : Option PremiseOrigin) (u : AssumptionUse) :
    "前提：{a}、テーブル：{ts}、対象の区分：{b}、出どころ：{o}、使用の区分：{u}からなる前提の行" := AssumptionRow.mk a ts b o u
reading_phrase usedAssumptionOrigin (u : UsedAssumption) : "{u}に書いた出どころ" := u.origin
reading_phrase usedAssumptionMkWords (a : String × Digest) (b : Option AssumptionAbout) (o : Option PremiseOrigin) : "前提：{a}、対象の区分：{b}、出どころ：{o}からなる使われた前提" := UsedAssumption.mk a b o
reading_phrase originOfWords (c : Checkers) (a : String × Digest) : "{c}で調べた前提{a}の出どころ（定義が無ければ値なし）" := originOf c a
reading_phrase checkersContracts (c : Checkers) : "{c}の外部の処理の契約の一覧" := c.contracts
reading_phrase checkersTypeOf (c : Checkers) (cat : Pipeline.Catalog) (s : Statement) : "{c}が{cat}のもとで{s}に付ける型（付かなければ値なし）" := c.typeOf cat s
reading_phrase checkersTypeFn (c : Checkers) : "{c}が文に付ける型を求める関数" := c.typeOf
reading_phrase elabLib (e : Elab) : "{e}が信頼する、要件の文と前提の定義集" := e.lib
reading_phrase elabMk (f : RunWorld → VersionIdentity → String → Option (Semantics Database Table)) (r : Digest → Option (Pipeline.NodeProgram Statement)) (l : ReqLib) :
    "実装の意味：{f}、ノードの定義：{r}、定義集：{l}からなる解釈" := Elab.mk f r l
reading_phrase rawNodeOrdering (n : Adapter.RawNode) : "{n}の順序だけの依存先の一覧" note "Dataform のアサーション。SQL はその結果を読まない。前提にも結論にも使わない。" := n.ordering
reading_phrase dataformOrderingNames (j : Adapter.Json) : "成果物{j}のアサーションと単体テストの名前の一覧" := Adapter.Dataform.orderingNames j
reading_phrase readNodesWords : "変換が読む式と走査のノードの種類の一覧" := SelfDescription.readNodes
reading_phrase ruleReadsExpr (e : GoogleSql.Tree.Env) (n : Nat) (m : Proto.Msg) : "{e}、残りの深さ{n}で、{m}を式として読んだ結果" := (GoogleSql.Tree.rules e n).1.parse m
reading_phrase ruleReadsScan (e : GoogleSql.Tree.Env) (n : Nat) (m : Proto.Msg) : "{e}、残りの深さ{n}で、{m}を走査として読んだ結果" := (GoogleSql.Tree.rules e n).2.parse m
reading_phrase exprTagWords (b : GoogleSql.Tree.Expr) : "式{b}のノードの種類" := GoogleSql.Tree.exprTag b
reading_phrase scanTagWords (c : GoogleSql.Tree.Scan) : "走査{c}のノードの種類" := GoogleSql.Tree.scanTag c
reading_phrase hasMeaningWords (n : String) : "解析器が{n}と呼ぶ関数には、変換が使う意味がある" := SelfDescription.HasMeaning n

/-! ## Declared input columns and contracts as data -/

reading_phrase columnTypeWords (c : Schema.Column) : "{c}の値の意味の型（意味を扱わない列なら値なし）" := Translate.columnType? c
reading_phrase modelColumnsWords (t : Schema.Table) : "{t}の列のうち、値の意味を扱う列と型の並び" := Translate.modelColumns t
reading_phrase requiredColumnsWords (t : Schema.Table) : "{t}の列のうち、NULL にならないと宣言された列の、モデルの行での位置" := Translate.requiredColumns t
reading_phrase requiredNamesWords (t : Schema.Table) : "{t}の列のうち、NULL にならないと宣言された列の名前" := Translate.requiredNames t
reading_phrase fullRowKept {U : Type} (r : Translate.FullRow U) : "{r}から、値の意味を扱う列だけを残した行" := r.kept
reading_phrase fullRowKeptFn {U : Type} : "値の意味を扱う列だけを残す関数" := (Translate.FullRow.kept : Translate.FullRow U → Core.Row)
reading_phrase contractDeclIndex (c : Translate.ContractDecl) : "{c}の契約の定数の中の位置" := c.index
reading_phrase contractDeclForm (c : Translate.ContractDecl) : "{c}の宣言上の呼び出しの形" := c.form
reading_phrase contractDeclInputs (c : Translate.ContractDecl) : "{c}の宣言上の入力の列名" := c.inputs
reading_phrase contractDeclPlacement (c : Translate.ContractDecl) : "{c}の宣言上の新しい列の置き場所" := c.placement
reading_phrase contractDeclConsts (c : Translate.ContractDecl) : "{c}の宣言上の定数の引数の型" := c.consts
reading_phrase contractDeclRows (c : Translate.ContractDecl) : "{c}の宣言上の結果の行数の範囲" := c.rows
reading_phrase contractDeclSame (c : Translate.ContractDecl) : "{c}の宣言上の同じ引数の約束" := c.same
reading_phrase contractDeclDigest (c : Translate.ContractDecl) : "{c}の契約の全体の識別値" := c.digest
reading_phrase contractDeclMk (i : Nat) (g : Callee) (f : Form) (ns : List String) (p : Option Core.Placement) (ks : List SqlType) (r : RowCount) (s : Option Same) (d : String) :
    "位置：{i}、相手：{g}、形：{f}、入力の列名：{ns}、新しい列の置き場所：{p}、定数の引数の型：{ks}、行数：{r}、同じ引数についての約束：{s}、識別値：{d}からなる契約の宣言" := Translate.ContractDecl.mk i g f ns p ks r s d
reading_phrase contractDeclToJson (c : Translate.ContractDecl) : "契約{c}を書いた JSON" := c.toJson
reading_phrase contractDeclOfJson (i : Nat) (j : Adapter.Json) : "{j}を{i}番目の契約として読んだ結果" := Translate.ContractDecl.ofJson i j
reading_phrase contractStatementWords (h : String) (c : Translate.ContractDecl) : "{c}について外部で確認する前提の文（{h}）" := Translate.contractStatement h c
reading_phrase contractsFormatWords : "契約の受け渡しの形式の名前" := Translate.contractsFormat
reading_phrase contractsJsonWords (cs : List Translate.ContractDecl) : "契約{cs}を書いた受け渡しの文書" := Translate.contractsJson cs
reading_phrase contractsOfJsonWords (j : Adapter.Json) : "受け渡しの文書{j}から契約の並びを読んだ結果" := Translate.contractsOfJson j
reading_phrase exampleContractsWords : "例に使う契約の並び" := Translate.exampleContracts
reading_phrase coreNodeOf (n : Translate.CoreNode) : "{n}の、形式モデルでのノード" := n.node
reading_phrase deliveredConstants (d : Translate.Delivered) : "{d}の使うプロジェクトの定数" := d.constants
reading_phrase deliveredReading (d : Translate.Delivered) : "{d}の読み取りの前提" := d.readingPremises
reading_phrase constantsContracts (c : Translate.ProjectConstants) : "{c}の契約の定数の名前" := c.contracts
reading_noun placeWord : "関数の登録の場所" note "名前空間の並びと、その中での名前。" := Translate.Place
reading_phrase placePath (p : Translate.Place) : "{p}の名前空間の並び" := p.path
reading_phrase placeName (p : Translate.Place) : "{p}の末尾の名前" := p.name
reading_phrase placeMk (ps : List String) (n : String) : "名前空間{ps}の中の{n}という登録の場所" := Translate.Place.mk ps n
reading_phrase registrationPlace (r : Translate.Registration) : "{r}の登録先" := r.place
reading_phrase registrationDecls (r : Translate.Registration) : "{r}の契約の宣言" := r.decls
reading_phrase namesWords (n : String) : "{n}という相手を登録する場所の一覧（登録できない名前なら値なし）" := Translate.names n
reading_phrase routinePlacesWords (n : String) : "ルーチン{n}を登録する場所の一覧（形が違えば値なし）" := Translate.routinePlaces n
reading_phrase namespacesWords : "契約を宣言できる名前空間の一覧" := Translate.namespaces
reading_phrase synJson (s : Translate.Syn) : "式の木{s}を書いた JSON" := s.json
reading_phrase calleeSynWords (f : Callee) : "{f}を書いた Lean の式の木" := Translate.calleeSyn f
reading_phrase sizeNameWords (k : SizeKind) : "{k}の、答えの中での名前" := Translate.sizeName k
reading_phrase sizeStatementWords (k : SizeKind) : "{k}についての前提の文" := Translate.sizeStatement k
reading_phrase sqlValidityWords : "SQL が BigQuery で有効であるという前提の文" := Translate.sqlValidityStatement
reading_phrase strsWords (xs : List String) : "{xs}を書いた JSON の配列" := Translate.strs xs
reading_phrase schemaArrOf (w k : String) (ms : List (String × Adapter.Json)) : "{w}の項目一覧{ms}の{k}を配列として読んだ結果" := Schema.arrOf w k ms
reading_phrase schemaStrOf (w k : String) (ms : List (String × Adapter.Json)) : "{w}の項目一覧{ms}の{k}を文字列として読んだ結果" := Schema.strOf w k ms
reading_phrase schemaMembersOf (w : String) (ks : List String) (j : Adapter.Json) : "{w}の値{j}を、項目がちょうど{ks}のオブジェクトとして読んだ結果" := Schema.membersOf w ks j

/-! ## A verification -/

reading_phrase inputContractsTerm (i : Verify.Input) : "{i}の、契約を指す Lean の項" := i.contractsTerm
reading_phrase inputElab (i : Verify.Input) (L : Verify.Project) : "{i}の識別値を、モデルと{L}の定義で読む解釈" := i.elab L
reading_phrase contractRefWords (c : Translate.ContractDecl) : "{c}の前提を指す参照" := Verify.contractRef c
reading_phrase originNameWords (o : PremiseOrigin) : "{o}の機械可読の名前" := Verify.originName o
reading_phrase runErrorsWords : "SQL の有効性の前提に含まれないことを述べる文" := Verify.runErrorsStatement
reading_phrase checksWords (m : Verify.Model) (c : Verify.Counterexample) (b : RunWorld) (st : Nat → Step) : "{b}と選択{st}のもとで、{c}について計算で確かめることが{m}で成り立つ" := c.Checks m b st
reading_phrase counterexampleWellFormed (m : Verify.Model) (c : Verify.Counterexample) : "{c}のデータの形は、{m}に合い整っている" note "同じテーブル、同じノードの実行日、同じ呼び出しを 2 回書いていない。示すエラーは、実行計画の不備を表す種類ではない。" := c.WellFormed m
reading_phrase showsBWords (m : Verify.Model) (c : Verify.Counterexample) (st : Nat → Step) (w : RunWorld) : "{w}と選択{st}での{m}の実行が{c}のとおりかどうか" := c.showsB m st w
reading_phrase answerNode (a : Verify.ExternalAnswer) : "{a}の呼び出し元のノード名" := a.node
reading_phrase answerPlace (a : Verify.ExternalAnswer) : "{a}の呼び出しの計画の中の位置" := a.place
reading_phrase answerCallee (a : Verify.ExternalAnswer) : "{a}の呼び出しの相手" := a.callee
reading_phrase answerConsts (a : Verify.ExternalAnswer) : "{a}の呼び出しの定数の引数" := a.consts
reading_phrase answerRows (a : Verify.ExternalAnswer) : "{a}の呼び出しの引数の行" := a.rows
reading_phrase shownOf (r : Core.Run) (s : Verify.Shown) : "{r}は、{s}のとおりである" note "成功なら、対象の行が並びも同じ。失敗なら、そのエラーが起こりうる。" := s.Of r
reading_phrase inputRowWords (t : Schema.Table) (r : Row) : "{r}は、{t}の宣言どおりのテーブルが持ちうる行である" note "値の意味を扱う列について、値は型に合い、REQUIRED の列は NULL でない。" := Verify.InputRow t r
reading_noun printedPremise : "報告の外部前提" := Verify.PrintedPremise
reading_phrase printedToJson (p : Verify.PrintedPremise) : "前提{p}を書いた JSON" := p.toJson
reading_phrase printedContract (s : String) (c : Translate.ContractDecl) : "{c}についての前提（文は{s}）" := Verify.PrintedPremise.contract s c
reading_phrase printedEnvironment (k : SizeKind) (ns : List String) : "ノード{ns}での{k}についての前提" := Verify.PrintedPremise.environment k ns
reading_phrase printedPremiseWords (p : OutsidePremise) : "検証の報告の前提{p}" := Verify.PrintedPremise.premise p
reading_phrase printedReading (s : String) : "成果物の読み取りについての前提{s}" := Verify.PrintedPremise.reading s
reading_phrase printedValidity : "SQL が BigQuery で有効であるという前提" := Verify.PrintedPremise.sqlValidity
reading_phrase printedValidityScope : "SQL の有効性の前提に含まれないことの断り" := Verify.PrintedPremise.sqlValidityScope
reading_phrase savedKindContracts : "契約の全体という比較の項目" := Verify.Saved.Kind.contracts
reading_phrase updatePermits {α : Type} (f : α → Semantics Database Table) (n : String) (p : Pipeline.NodeProgram α) (i : Pipeline.Incremental α) (db : Database) (u : Verify.Update.UpdatePath) (o : Flowtract.Outcome Table) :
    "{f}を文の意味としたとき、ノード{n}の定義{p}と増分更新{i}は、入力{db}での経路{u}の実行に結果{o}を許す" := Verify.Update.Permits f n p i db u o
reading_phrase updateViolatesPost {α : Type} (f : α → Semantics Database Table) (n : String) (p : Pipeline.NodeProgram α) (i : Pipeline.Incremental α) (q : Table → Prop) (c : Verify.Update.UpdateCounterexample) :
    "{f}を文の意味としたとき、ノード{n}の定義{p}と増分更新{i}について、{c}は、条件{q}を破る成功を示す" := Verify.Update.ViolatesPost f n p i q c
reading_phrase updateViolatesSuccess {α : Type} (f : α → Semantics Database Table) (n : String) (p : Pipeline.NodeProgram α) (i : Pipeline.Incremental α) (c : Verify.Update.UpdateCounterexample) :
    "{f}を文の意味としたとき、ノード{n}の定義{p}と増分更新{i}について、{c}は、失敗する実行を示す" := Verify.Update.ViolatesSuccess f n p i c

/-! ## The examples of a verification -/

reading_phrase exClosureOf (ns : List (String × Pipeline.NodeProgram Statement)) : "例のノード{ns}からなる形式モデルの閉包" := Examples.EndToEnd.closureOf ns
reading_phrase exDecls : "終端までの例の宣言" := Examples.EndToEnd.decls
reading_phrase exSemOf (w : RunWorld) (ns : List (String × Pipeline.NodeProgram Statement)) (t : String) : "{w}で例のノード{ns}を順に実行したときの対象{t}の意味" := Examples.EndToEnd.semOf w ns t
reading_phrase exElabOf (r : Digest → Option (Pipeline.NodeProgram Statement)) (l : ReqLib) : "ノードを順に実行した意味を実装の意味とする、定義{r}と定義集{l}の解釈" := Examples.elabOf r l

/-! ## Variables -/

reading_names Flowtract.GoogleSql.Tree.Pipeline.preserved : "nodes" => "ノードの並び", "target" => "対象テーブル名", "post" => "要件の条件", "res" => "実行の結果"
reading_names Flowtract.GoogleSql.Tree.Pipeline.run : "nodes" => "ノードの並び", "target" => "対象テーブル名", "res" => "実行の結果"
reading_names Flowtract.GoogleSql.Tree.Scan.run : "node" => "ノード名"
reading_names Flowtract.GoogleSql.Tree.TablesOk.unmodelled : "res'" => "置き換えた読み方の内容", "res" => "元の読み方の内容"
reading_names Flowtract.GoogleSql.Tree.fitted_conforms : "cs" => "契約の一覧"
reading_names Flowtract.GoogleSql.Tree.fitted_typed : "cs" => "契約の一覧"
reading_names Flowtract.Translate.FullTables.run : "ts" => "宣言されたテーブル", "cs" => "契約の一覧"
reading_names Flowtract.Translate.step_inputs : "sha" => "ハッシュ関数", "toFile" => "ファイル出力の指定"
reading_names Flowtract.Translate.registered : "cs" => "契約の宣言の一覧"
reading_names Flowtract.GoogleSql.Tree.isWritten_sound : "dated" => "日付か時刻の型か", "datetime" => "DATETIMEの型か"
reading_names Flowtract.GoogleSql.Tree.names_ok : "sql" => "SQLの文字列"
reading_names Flowtract.GoogleSql.Core.Fn.app_typed : "vs" => "引数の値"
reading_names Flowtract.GoogleSql.Core.Fn.app_total : "vs" => "引数の値"
reading_names Flowtract.GoogleSql.Core.Rel.den_typed : "os" => "外側の行の列の型", "ts" => "列の型の並び"
reading_names Flowtract.GoogleSql.Core.Rel.no_errors : "os" => "外側の行の列の型", "ts" => "列の型の並び"
reading_names Flowtract.Verify.verified_core : "bs" => "正常実行の前提一覧"
reading_names Flowtract.Verify.goals_run : "sha" => "ハッシュ関数", "toFile" => "ファイル出力の指定", "all" => "契約の一覧", "as" => "前提の定義一覧", "bs" => "正常実行の前提一覧", "res" => "実行の結果"
reading_names Flowtract.Verify.input_realizable : "sha" => "ハッシュ関数", "toFile" => "ファイル出力の指定"
reading_names Flowtract.Verify.verified_run_exists : "sha" => "ハッシュ関数", "toFile" => "ファイル出力の指定", "st" => "エンジン選択"
reading_names Flowtract.Premise.holds_congr : "db" => "一方の入力データ", "db'" => "もう一方の入力データ"
reading_names Flowtract.Verify.goals_iff : "all" => "契約の一覧", "as" => "前提の定義一覧"
reading_names Flowtract.Verify.established : "all" => "契約の一覧", "as" => "前提の定義一覧", "bs" => "正常実行の前提一覧"
reading_names Flowtract.GoogleSql.Core.Closure.Goal.tables : "nodes" => "ノード一覧", "required" => "必須列位置", "target" => "対象名", "assume" => "要件前提", "post" => "要件条件", "db" => "入力内容", "db'" => "実行後内容"
reading_names Flowtract.Verify.satGoal_nil : "all" => "契約の一覧"
reading_names Flowtract.Verify.postRefutes_written : "all" => "契約の一覧", "as" => "前提の定義一覧", "st" => "各ノードの選択"
reading_names Flowtract.Verify.runRefutes_written : "all" => "契約の一覧", "as" => "前提の定義一覧", "st" => "各ノードの選択"
reading_names Flowtract.Verify.runRefutes_placed : "all" => "契約の一覧", "as" => "前提の定義一覧", "st" => "各ノードの選択", "base" => "元の世界"
reading_names Flowtract.GoogleSql.Core.Closure.failures_told : "target" => "対象テーブル名", "st" => "各ノードの選択"
reading_names Flowtract.GoogleSql.Core.Closure.failures_place : "target" => "対象テーブル名", "db" => "入力", "rows" => "読む行", "st" => "各ノードの選択", "op" => "原因の演算", "e" => "原因の式", "db'" => "実行時の内容", "ch" => "その演算の選択", "s" => "その演算の位置"
reading_names Flowtract.GoogleSql.Core.Closure.causes_all : "target" => "対象テーブル名", "st" => "各ノードの選択"
reading_names Flowtract.GoogleSql.Core.EDen.safeCall_spec : "f" => "関数", "as" => "引数の評価結果"
reading_names Flowtract.GoogleSql.Core.Closure.causes_err : "target" => "対象テーブル名", "st" => "各ノードの選択"
reading_names Flowtract.Verify.Counterexample.Presents.answers : "all" => "契約の一覧", "as" => "前提の定義一覧", "base" => "元の世界", "st" => "各ノードの選択", "other" => "別の選択"
reading_names Flowtract.Verify.Counterexample.presents_of : "all" => "契約の一覧", "as" => "前提の定義一覧", "base" => "元の世界", "st" => "各ノードの選択", "other" => "別の選択"
reading_names Flowtract.Verify.postRefutes_of : "all" => "契約の一覧", "as" => "前提の定義一覧", "base" => "元の世界", "st" => "各ノードの選択", "other" => "別の選択"
reading_names Flowtract.Verify.runRefutes_of : "all" => "契約の一覧", "as" => "前提の定義一覧", "base" => "元の世界", "st" => "各ノードの選択", "other" => "別の選択"
reading_names Flowtract.Verify.Counterexample.world_conforms : "cs" => "契約の一覧"
reading_names Flowtract.GoogleSql.Core.Cases.Dedup.status_not_determined : "db" => "入力内容", "out" => "結果内容"
reading_names Flowtract.GoogleSql.Core.Cases.EarlyFailures.shares_refuted : "post" => "要件の条件"
reading_names Flowtract.GoogleSql.Core.Cases.EarlyFailures.running_refuted : "post" => "要件の条件"
reading_names Flowtract.GoogleSql.Core.Cases.EarlyFailures.positive_refuted : "post" => "要件の条件"
reading_names Flowtract.GoogleSql.Core.Cases.EarlyFailures.outside_refuted : "post" => "要件の条件"
reading_names Flowtract.GoogleSql.Core.EDen.conn_errs_nil : "abs" => "決め手の値", "ds" => "オペランドの評価結果"
reading_names Flowtract.Verify.typedNode_keeps_schema : "contracts" => "契約の一覧", "cat" => "スキーマの表"
reading_names Flowtract.SelfDescription.meantName_iff : "name" => "関数の名前"
reading_names Flowtract.GoogleSql.Core.World.Conforms.answer : "cs" => "契約の一覧"
reading_names Flowtract.GoogleSql.Core.permitted_failure : "cs" => "契約の一覧", "post" => "要件の条件", "node" => "ノード名"
reading_names Flowtract.GoogleSql.Core.permitted_failure_early : "cs" => "契約の一覧", "post" => "要件の条件", "node" => "ノード名"
reading_names Flowtract.GoogleSql.Core.Cases.Premises.impossible_not_established : "assume" => "要件の前提", "post" => "要件の条件"
reading_names Flowtract.GoogleSql.Core.Cases.Premises.two_not_established : "tables" => "テーブル別の列の型", "required" => "必須の列の位置", "target" => "対象テーブル名", "assume" => "要件の前提", "post" => "要件の条件"
reading_names Flowtract.GoogleSql.Core.Closure.sizes_enough : "target" => "対象テーブル名", "st" => "各ノードの選択"
reading_names Flowtract.GoogleSql.Core.Closure.sizeFits_of_not_mem : "target" => "対象テーブル名", "st" => "各ノードの選択"
reading_names Flowtract.GoogleSql.Core.World.exists_conforming : "cs" => "契約の一覧"
reading_names Flowtract.GoogleSql.Core.Cases.ChurnScore.raw_refuted : "post" => "要件の条件"
reading_names Flowtract.GoogleSql.Tree.TablesRun : "res" => "実行の結果"
reading_names Flowtract.GoogleSql.Tree.CtxRun : "node" => "ノード名"
reading_names Flowtract.GoogleSql.Tree.SRun : "res" => "実行の結果"
reading_names Flowtract.GoogleSql.Tree.fitted : "cs" => "契約の一覧"
reading_names Flowtract.Translate.names : "fn" => "相手の名前", "ns" => "名前空間の一覧"
reading_names Flowtract.GoogleSql.Tree.isWritten : "dated" => "日付か時刻の型か", "datetime" => "DATETIMEの型か"
reading_names Flowtract.GoogleSql.Tree.nameReasons : "sql" => "SQLの文字列"
reading_names Flowtract.GoogleSql.Tree.Asn.vals : "cs" => "列番号の並び"
reading_names Flowtract.GoogleSql.Core.Fn.sig : "head" => "先頭の要素の型", "fs" => "STRUCTの項目", "elem" => "配列の要素の型"
reading_names Flowtract.GoogleSql.Core.NoSize : "errs" => "エラーの一覧"
reading_names Flowtract.Translate.contractsOfJson : "fs" => "読み取った項目の一覧"
reading_names Flowtract.Translate.contractsJson : "cs" => "契約の宣言の一覧"
reading_names Flowtract.Verify.SqlRun : "sha" => "ハッシュ関数", "res" => "実行の結果", "cs" => "契約の一覧"
reading_names Flowtract.GoogleSql.Core.Closure.SizeFits : "target" => "対象テーブル名", "st" => "各ノードの選択"
reading_names Flowtract.GoogleSql.Core.Closure.Goal : "required" => "必須の列の位置", "target" => "対象テーブル名", "assume" => "要件の前提", "post" => "要件の条件", "db" => "入力データ", "st" => "各ノードの選択"
reading_names Flowtract.GoogleSql.Core.Closure.Required : "required" => "必須の列の位置"
reading_names Flowtract.GoogleSql.Core.Node.cols : "cols" => "列の型の並び"
reading_names Flowtract.GoogleSql.Core.Closure.hasTable : "target" => "対象テーブル名"
reading_names Flowtract.GoogleSql.Core.Closure.total : "target" => "対象テーブル名"
reading_names Flowtract.GoogleSql.Core.Closure.fixed : "target" => "対象テーブル名"
reading_names Flowtract.GoogleSql.Core.Closure.plans : "target" => "対象テーブル名"
reading_names Flowtract.GoogleSql.Core.Closure.total_run : "target" => "対象テーブル名", "st" => "各ノードの選択"
reading_names Flowtract.GoogleSql.Core.Closure.fixed_run : db => "入力データベース", "target" => "対象テーブル名", "st" => "一回目の各ノードの選択", "st'" => "二回目の各ノードの選択", "db'" => "二回目の入力データ", "E'" => "二回目の実行の環境"
reading_names Flowtract.Verify.run_unique : db => "入力データベース", all => "契約の一覧", as => "前提の一覧", "st" => "一回目の各ノードの選択", "st'" => "二回目の各ノードの選択", "db'" => "二回目の入力データ", "E'" => "二回目の実行の環境"
reading_names Flowtract.GoogleSql.Core.Closure.calm : "target" => "対象テーブル名"
reading_names Flowtract.Examples.EndToEnd.closureOf : "ns" => "ノードの並び"
reading_names Flowtract.Examples.EndToEnd.semOf : "ns" => "ノードの並び", "target" => "対象テーブル名", "db" => "入力データ"
reading_names Flowtract.TotalSuccess : "run" => "意味"
reading_names Flowtract.versionSem : "target" => "対象テーブル名"
reading_names Flowtract.Verify.Update.Permits : "sem" => "文の意味", "inc" => "増分更新", "db" => "入力データ", "pre" => "更新前の状態"
reading_names Flowtract.Verify.Update.ViolatesPost : "sem" => "文の意味", "inc" => "増分更新", "post" => "要件の条件"
reading_names Flowtract.Verify.Update.ViolatesSuccess : "sem" => "文の意味", "inc" => "増分更新"
reading_names Flowtract.GoogleSql.Core.Closure.causes : "target" => "対象テーブル名", "st" => "各ノードの選択"
reading_names Flowtract.GoogleSql.Core.Closure.run : "target" => "対象テーブル名", "st" => "各ノードの選択"
reading_names Flowtract.Verify.Counterexample.Checks : "st" => "各ノードの選択"
reading_names Flowtract.Verify.Counterexample.showsB : "st" => "各ノードの選択"
reading_names Flowtract.Checkers.typeOf : "cat" => "スキーマの表"
reading_names Flowtract.Pipeline.typeNode : "ty" => "文の型付け", "cat" => "スキーマの表", "os" => "列の型の並び", "inc" => "増分更新"
reading_names Flowtract.Pipeline.incrementalTyped : "ty" => "文の型付け", "cat" => "スキーマの表", "os" => "列の型の並び", "inc" => "増分更新", "keys" => "キーの列の位置"
reading_names Flowtract.Pipeline.refreshTyped : "ty" => "文の型付け", "cat" => "スキーマの表", "os" => "列の型の並び", "inc" => "増分更新"
reading_names Flowtract.Pipeline.incrementalFault : "ty" => "文の型付け", "cat" => "スキーマの表", "os" => "列の型の並び", "inc" => "増分更新", "keys" => "キーの列の位置"
reading_names Flowtract.GoogleSql.Core.Cases.Dedup.OneLatest : "out" => "結果の行", "orders" => "注文テーブルの行"
reading_names Flowtract.GoogleSql.Core.EDen.conn : "abs" => "決め手の値", "ds" => "オペランドの評価結果", "errs" => "エラーの一覧"
reading_names Flowtract.Verify.statementType : "contracts" => "契約の一覧", "cat" => "スキーマの表"
reading_names Flowtract.Verify.statementSem : "node" => "ノード名", "db" => "入力データ"
reading_names Flowtract.Examples.elabOf : "res" => "実行の結果", "target" => "対象テーブル名", "ns" => "ノードの並び"
reading_names Flowtract.Pipeline.expectedTable : "names" => "列名の並び", "os" => "列の型の並び", "ns" => "得られた列名の並び"
reading_names Flowtract.SelfDescription.HasMeaning : "name" => "関数の名前", "parts" => "日付の部分の番号"
reading_names Flowtract.Verify.PrintedPremise.toJson : "constant" => "契約の定数名", "nodes" => "ノードの並び"
reading_names Flowtract.GoogleSql.Core.Contract.Shape : "out" => "結果の行"
reading_names Flowtract.GoogleSql.Core.Form.output : "params" => "引数の型", "input" => "入力の列の型"
reading_names Flowtract.GoogleSql.Core.Cases.ChurnScore.EveryCustomerScored : "out" => "結果の行", "customers" => "顧客テーブルの行"

/-! ## Models, meanings and the readings of artifacts -/

reading_noun verifyModelWord : "検証対象の形式モデル" note "対象テーブルの名前、入力テーブルの宣言、契約、依存閉包のノードの組。" := Verify.Model
reading_phrase versionSemWords (e : Elab) (w : RunWorld) (v : VersionIdentity) (t : String) : "解釈{e}のもとでの、世界{w}における{v}の、対象テーブル{t}についての意味（解決できなければ値なし）"
  note "解釈が識別に対して与える実行の意味そのもの。" := versionSem e w v t
reading_phrase certDeclaredWords (l : List Core.Contract) (T : Verify.Tree) : "木が{T}に等しいどの形式モデルにも、契約の宣言{l}が合う" := Verify.certDeclared l T
reading_phrase declaredWords (m : Verify.Model) (l : List Core.Contract) : "契約の宣言{l}は{m}に合う"
  note "モデルが読み取った契約は宣言と同じで、相手は互いに異なり、どのノードの問い合わせにも書かれたとおりの型が付く。" := Verify.Declared m l
reading_phrase schemasTreeWords (l : List Schema.Table) : "宣言{l}の木" := Verify.schemasTree l
reading_phrase inputDeclared (i : Verify.Input) : "{i}にある、プロジェクトから読み取った外部入力テーブルの宣言の一覧" := i.declared
reading_phrase projectSchemas (L : Verify.Project) : "{L}が宣言した外部入力テーブルの一覧" := L.schemas
reading_phrase readingWarehouse (r : Adapter.Reading) : "{r}の実行先の名前" := r.warehouse
reading_phrase readingFormatVersion (r : Adapter.Reading) : "{r}の成果物の形式の版" := r.formatVersion
reading_phrase readingNotes (r : Adapter.Reading) : "{r}に当てはまる注記の一覧" := r.notes
reading_phrase jsonStrOf (j : Adapter.Json) : "{j}の文字列の中身（文字列でなければ値なし）" := j.str?
reading_phrase savedDocumentContent (d : Verify.Saved.Document) : "{d}の、元の JSON" := d.content
reading_phrase savedHasExactly (j : Adapter.Json) (ks : List String) : "{j}の項目が、ちょうど{ks}であるかどうか" := Verify.Saved.hasExactly j ks
reading_phrase savedShapeFits (s : Verify.Saved.Shape) (j : Adapter.Json) : "{j}が{s}に合うかどうか" := s.fits j
reading_noun savedShapeWord : "項目の値の形" note "文字列、真偽値、数、配列、オブジェクトなどのどれか。" := Verify.Saved.Shape
reading_noun savedMembers : "保存結果の項目と値の形の一覧" := Verify.Saved.members
reading_phrase savedIdentitiesIn (j : Adapter.Json) : "{j}に書かれた識別" := Verify.Saved.identitiesIn j
reading_phrase savedImplementationIn (j : Adapter.Json) : "{j}に書かれた実装の記録（読めなければ値なし）" := Verify.Saved.implementationIn j
reading_phrase quoteWords (s : String) : "{s}を JSON の文字列の書き方で書いたもの" := Translate.quote s

reading_names Flowtract.Verify.counterexample_run : "U" => "対象外型", "sha" => "ハッシュ関数", "toFile" => "ファイル出力指定", "all" => "契約定数", "as" => "前提一覧", "st" => "エンジン選択", "F" => "全列入力"
reading_names Flowtract.Verify.counterexample_error_placed : "sha" => "ハッシュ関数", "toFile" => "ファイル出力指定", "all" => "契約定数", "as" => "前提一覧", "st" => "エンジン選択", "base" => "元の世界"
reading_names Flowtract.Verify.run_errors_of_sql : "sha" => "ハッシュ関数", "toFile" => "ファイル出力指定", "all" => "契約定数", "st" => "エンジン選択"
reading_names Flowtract.Verify.counterexample_run_failed : "U" => "対象外型", "sha" => "ハッシュ関数", "toFile" => "ファイル出力指定", "all" => "契約定数", "as" => "前提一覧", "st" => "エンジン選択", "F" => "全列入力", "base" => "元の世界"
reading_names Flowtract.Verify.callOf_fact : "all" => "契約定数", "as" => "前提一覧", "base" => "元の世界", "st" => "エンジン選択", "other" => "別の世界"
reading_names Flowtract.Verify.sourceOf_fact : "all" => "契約定数", "as" => "前提一覧", "base" => "元の世界", "st" => "エンジン選択"
reading_names Flowtract.Verify.postGoal_run : "U" => "対象外型", "sha" => "ハッシュ関数", "toFile" => "ファイル出力指定", "all" => "契約定数", "as" => "前提一覧", "F" => "全列入力", "res" => "実行の結果"
reading_names Flowtract.Verify.verified_post : "U" => "対象外型", "sha" => "ハッシュ関数", "toFile" => "ファイル出力指定", "as" => "前提一覧", "F" => "全列入力", "res" => "実行の結果"
reading_names Flowtract.Verify.ErrorFree : "st" => "エンジン選択"
reading_names Flowtract.GoogleSql.Core.Expr.valuesOn : "ds" => "評価結果の並び", "es" => "オペランド", "out" => "外側の列の値"
reading_names Flowtract.GoogleSql.Core.AggFn.type? : "consts" => "渡す定数", "dirs" => "並びの向き", "head" => "先頭の引数の型", "ks" => "キーの型", "limit" => "件数の上限", "ps" => "契約の引数の型", "sep" => "区切り文字", "ts" => "引数の型"
reading_names Flowtract.GoogleSql.Core.WinFn.type? : "consts" => "渡す定数", "ps" => "契約の引数の型", "ts" => "引数の型"
reading_names Flowtract.GoogleSql.Tree.partOf : "explicitType" => "型の明示", "floatId" => "浮動小数点数の番号"

reading_names Flowtract.GoogleSql.Core.EDen.conn_decided : "abs" => "決め手の値", "ds" => "オペランドの評価結果", "d" => "決め手のオペランド"
reading_names Flowtract.GoogleSql.Core.EDen.conn_null : "abs" => "決め手の値", "ds" => "オペランドの評価結果", "d" => "NULLのオペランド"
reading_names Flowtract.GoogleSql.Core.EDen.conn_fails : "abs" => "決め手の値", "ds" => "オペランドの評価結果", "d" => "失敗するオペランド"
reading_names Flowtract.GoogleSql.Tree.call_converted_iff : "D" => "宣言", "W" => "WITHの一覧", "o" => "外側の列", "cur" => "行の列", "f" => "関数", "t" => "解析器の型", "as" => "元の引数", "es" => "変換した引数", "hs" => "前出しの副問い合わせ", "hs'" => "変換後の副問い合わせ", "s" => "結果の型", "os" => "外側の型一覧", "us" => "行側の型一覧", "ts" => "引数の型"
reading_names Flowtract.GoogleSql.Tree.aggregate_converted_iff : "D" => "宣言", "f" => "関数", "t" => "解析器の型", "d" => "重複除去の有無", "es" => "変換した引数", "s" => "結果の型", "os" => "外側の型一覧", "us" => "行側の型一覧", "ts" => "引数の型"
reading_names Flowtract.GoogleSql.Tree.window_converted_iff : "D" => "宣言", "f" => "関数", "t" => "解析器の型", "d" => "重複除去の有無", "n" => "NULLの扱い", "is" => "元の順序", "fr" => "元の範囲", "g" => "変換した範囲", "es" => "変換した引数", "order" => "変換した順序", "s" => "結果の型", "os" => "外側の型一覧", "us" => "行側の型一覧", "ts" => "引数の型", "ks" => "キーの型"
reading_names Flowtract.Report.assumptionsWith : "row" => "前提の行"

end Flowtract.Words
