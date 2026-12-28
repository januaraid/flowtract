import Flowtract.Adapter

/-!
# Flowtract.Adapter.Sent — the texts of a node's jobs, whole

`RawNode.runs` says which pieces a run of a node sends, with a mark where the statement that writes the node's own table
stands (`Piece.main`). This module puts that statement in its place (`RawNode.jobs`), so that every job is one text, a script,
as the engine receives it, up to what `Adapter.Script` lists as left out.

* The statement that creates a table is written `create or replace table <name> (<columns of the contract>) <clauses> as (<query>)`, with the partitioning,
  the clustering and the options of the settings (`RawNode.clauses`, `RawNode.options`): a later statement can depend on them. The other options are not in the text. The one that
  changes rows, a partition expiration, is `RawNode.expires`; written inside the text of another clause it is refused (`Dataform.clauseProblems`).
* A text that ends inside a comment or a quotation is refused by the reading; one whose last statement has no semicolon gets one
  on a line of its own, because the text may end with a comment.
-/

namespace Flowtract.Adapter

/-- 意味: スクリプトの中での、文字列 `s`。`;` で終わらなければ、後に `;` を置く。 -/
def sentText (s : String) : String := s ++ if endsStatement s then "\n" else "\n;\n"

/-- 意味: 文の並びを、1 つのスクリプトの文字列につないだもの。空白だけの文字列は除く。`;` で終わらない文字列の後に `;` を置く。 -/
def scriptText (texts : List String) : String :=
  String.join ((texts.filter (!blankText ·)).map sentText)

/-- A table under a contract is made from a query that selects the columns of the contract, so that its columns are never too many. dbt compares the query as it was before.

意味: ノード `n` を作るクエリ `q` の列を、契約の列と比べるために、解析する文に書き足す設定（`contractOptions`）。-/
def RawNode.comparison (n : RawNode) (q : String) : List (String × String) :=
  contractOptions n.compared (contractInner n.contract q)

/-- 意味: ツールが、クエリ `q` から、ノード `n` のテーブルかビューを作る文に、設定 `added` を書き足したもの。ツールが送る文には、`added` は無い。契約の列と主キー、分割とクラスタ化の句、`OPTIONS` を、設定から書く。ビューとマテリアライズドビューも、テーブルを
作る文として書く。クエリは、dbt のモデルと `snapshot` のテーブルでは括弧で囲む。クエリを 1 行目から始めるので、解析器の述べる行の番号は、クエリの中の行の番号である。成果物に無い名前のノードでは、`q` のまま。

例: ``create or replace table `p.mart.t` partition by day as select …``。 -/
def RawNode.textWith (n : RawNode) (added : List (String × String)) (q : String) : String :=
  if n.relation == "" then q
  else "create or replace table " ++ n.relation ++ contractColumns n.contract n.keys ++ n.clauses ++ optionsText (n.options ++ added) ++ " as" ++ if n.wrapped then " (" ++ q ++ "\n)" else " " ++ q

/-- 意味: クエリ `q` から、ノード `n` のテーブルかビューを作る文の、解析する形。契約の列と比べるための設定（`RawNode.comparison`）を持つ。 -/
def RawNode.wholeText (n : RawNode) (q : String) : String := n.textWith (n.comparison q) q

/-- 意味: 文 `s` から、終わりにある空白、注釈、`;` を除いたもの。引用符の中は、そのまま。 -/
def bareStatement (s : String) : String :=
  String.ofList (((GoogleSql.Lex.lex s.toList).reverse.dropWhile fun p => p.isGap || p.is ';').reverse.flatMap (·.chars))

#guard bareStatement "select ';' ; -- a\n" == "select ';'"

/-- 意味: ノードのテーブルに書く文を、ジョブごとに並べたもの。作成と全件更新では、テーブルを作り直す文 1 つ。増分更新では、更新の宣言から
書いた文。クエリか、文を書ける宣言が無ければ「なし」。 -/
def RawNode.mainJobs (n : RawNode) (t : Destination) : RunPath → Option (List (List String))
  | .create => n.compiledSql.map fun q => [[n.wholeText q]]
  | .refresh => ((n.incremental.bind (·.refresh)).orElse fun _ => n.compiledSql).map fun q => [[n.wholeText q]]
  | .incremental => do
    let inc ← n.incremental
    let jobs := inc.statement.jobs t (← inc.query)
    if jobs.isEmpty then none else some jobs

/-- The pieces of a job before the first statement that writes the table, and those after it.

意味: ジョブの部分の並びを、`main` の前と後に分けたもの。`main` が無ければ「なし」。 -/
def splitMain : List Piece → Option (List String × List Piece)
  | [] => none
  | .main :: rest => some ([], rest)
  | .sql _ s :: rest => (splitMain rest).map fun x => (s :: x.1, x.2)

/-- 意味: 部分の並びの文字列。`main` の場所には何も無い。 -/
def textsOfPieces (ps : List Piece) : List String := ps.filterMap fun
  | .main => none
  | .sql _ s => some s

/-- 意味: 1 つのジョブを、`main` の場所に `jobs` の文を入れて、文字列の並びにしたもの。`jobs` が複数のジョブなら、前の部分は最初の、後の部分は
最後のジョブに入る。 -/
def Piece.fill (jobs : List (List String)) (job : List Piece) : List (List String) :=
  match splitMain job with
  | none => [textsOfPieces job]
  | some (before, rest) => attach before (textsOfPieces rest) jobs
where
  attach (before after : List String) : List (List String) → List (List String)
    | [] => [before ++ after]
    | [j] => [before ++ j ++ after]
    | j :: js => (before ++ j) :: attach [] after js

/-- **What a run of a node sends**, job by job, each job a script.

意味: ノードの、1 つの種類の実行で送るジョブの、スクリプトとしての文字列。送る順。テーブルに書く文を書けなければ「なし」。 -/
def RawNode.jobs (n : RawNode) (t : Destination) (path : RunPath) : Option (List String) := do
  let jobs := (n.runs.on path).flatMap (Piece.fill (← n.mainJobs t path))
  some ((jobs.map scriptText).filter (!blankText ·))

/-! ## The intermediate table -/

/-- 意味: Dataform の更新の途中のテーブルの、Flowtract が決めた名前。 -/
def dataformStaging : String := "flowtract_staging"

/-- 意味: `EXECUTE IMMEDIATE` で実行する分割の置き換えの文に、Dataform が渡す変数の名前（置き換える分割の一覧）。 -/
def dataformPassed : String := "dataform_partitions_for_replacement"

/-- Beside the variable that is passed, the script that compares the columns declares some whose names begin with one of these.
It is an error to declare a second variable with the name of one of an outer block, so an operation of the author that declares one
makes every such update fail; these declarations are not in the texts.

意味: Dataform がスクリプトの中で宣言する変数の名前か、その初めの部分。 -/
def dataformDeclared : List String :=
  [dataformPassed, "dataform_columns", "dataform_temp_table_columns", "dataform_invalid_removed_columns"]

/-- 意味: 更新の途中で使うテーブルの名前。実際の名前は実行ごとに決まるので、Flowtract が決める。1 つ目は、SQL に書く形。2 つ目は、dbt のように
データセットの中に作る場合の、完全な名前。Dataform では、ジョブの中だけの一時テーブルなので「なし」。 -/
def RawNode.intermediate (n : RawNode) : String × Option String :=
  match (n.incremental.map (·.statement) : Option UpdateStatement) with
  | some (.dbt _) | some (.snapshot _) => (suffixed n.relation "__dbt_tmp", some (n.name ++ "__dbt_tmp"))
  | _ => (backquoted dataformStaging, none)

/-- 意味: 前後の文を持つノードで、ツールが、作成と全件更新のために設定から書く、テーブルを作る文と、dbt の増分更新のモデルの、途中のテーブルを作る文。解析する形と、ツールが送る形の組で、終わりの `;` は除く。送る形は、人に見せるためだけに使う。 -/
def RawNode.creations (n : RawNode) : List (String × String) :=
  (((n.compiledSql.toList ++ (n.incremental.bind (·.refresh)).toList).map fun q => (bareStatement (n.wholeText q), bareStatement (n.textWith [] q))) ++
    match n.incremental.bind fun i => i.query.map (i.statement, ·) with
    | some (.dbt d, q) => [(bareStatement (d.temporary n.intermediate.1 q), bareStatement (d.temporaryWith [] n.intermediate.1 q))]
    | _ => []).eraseDups

/-- 意味: 更新の文を書くのに要る名前。`columns` は、既存のテーブルの列。 -/
def RawNode.destination (n : RawNode) (columns : List String) : Destination := ⟨n.relation, n.intermediate.1, columns, none⟩

/-! ### How many jobs a run of a node sends -/

/-- 意味: ノードが、実行の種類 `path` で送るジョブの数の上限。文字列の無いジョブも数える。更新の文を書けなければ 0。 -/
def RawNode.jobCount (n : RawNode) (path : RunPath) : Nat :=
  ((n.mainJobs (n.destination []) path).map fun js => ((n.runs.on path).flatMap (Piece.fill js)).length).getD 0

/-- 意味: ノードが、どれかの種類の実行で、2 つ以上のジョブを送りうること。例: dbt の `pre_hook` のあるモデルは、フックのジョブと、テーブルを書くジョブを送る。 -/
def RawNode.manyJobs (n : RawNode) : Bool := [RunPath.create, .refresh, .incremental].any fun path => 1 < n.jobCount path

/-- How many jobs an update sends does not depend on the table or the text of the query. -/
theorem UpdateStatement.jobs_count (u : UpdateStatement) (t t' : Destination) (q : String) : (u.jobs t q).length = (u.jobs t' q).length := by
  cases u with
  | dataform | unknown => rfl
  | snapshot => rfl
  | dbt d =>
    simp only [UpdateStatement.jobs, DbtUpdate.jobs]
    split <;> repeat' split
    all_goals simp

theorem Piece.fill_length {js js' : List (List String)} (h : js.length = js'.length) (job : List Piece) : (Piece.fill js job).length = (Piece.fill js' job).length := by
  have key : ∀ (b a : List String) {js js' : List (List String)}, js.length = js'.length → (Piece.fill.attach b a js).length = (Piece.fill.attach b a js').length := by
    intro b a js
    induction js generalizing b with
    | nil => intro js' h; cases js' with | nil => rfl | cons => cases h
    | cons x js ih =>
      intro js' h
      cases js' with
      | nil => cases h
      | cons y js' =>
        cases js with
        | nil => cases js' with | nil => rfl | cons => cases h
        | cons => cases js' with
          | nil => cases h
          | cons => simpa [Piece.fill.attach] using ih [] (Nat.succ.inj h)
  unfold Piece.fill
  split
  · rfl
  · exact key _ _ h

/-- 題名: 2 つ以上のジョブを送りうると言わないノードの送るジョブは、どの種類の実行でも、多くて 1 つである

変数:
* `n` — ノード
* `columns` — 既存のテーブルの列名
* `path` — 実行の種類。例: 増分更新
* `texts` — 送るジョブの文字列 -/
theorem RawNode.jobs_one {n : RawNode} (h : n.manyJobs = false) {columns : List String} {path : RunPath} {texts : List String} (ht : n.jobs (n.destination columns) path = some texts) : texts.length ≤ 1 := by
  have h1 : n.jobCount path ≤ 1 := by
    have := List.any_eq_false.1 h path (by cases path <;> simp)
    simpa using this
  unfold RawNode.jobs at ht
  cases hm : n.mainJobs (n.destination columns) path with
  | none => rw [hm] at ht; cases ht
  | some js =>
    rw [hm] at ht
    cases ht
    refine Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans (Nat.le_of_eq ?_) h1)
    have h2 : ∃ js', n.mainJobs (n.destination []) path = some js' ∧ js.length = js'.length := by
      cases path with
      | create | refresh => exact ⟨js, hm, rfl⟩
      | incremental =>
        simp only [RawNode.mainJobs, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm ⊢
        obtain ⟨inc, e1, q, e2, e3⟩ := hm
        have hl := inc.statement.jobs_count (n.destination columns) (n.destination []) q
        split at e3
        · cases e3
        · rename_i hne
          cases e3
          refine ⟨_, ⟨inc, e1, q, e2, ite_eq_right fun he => hne ?_⟩, hl⟩
          rw [List.isEmpty_iff_length_eq_zero] at he ⊢
          exact hl.trans he
    obtain ⟨js', e1, e2⟩ := h2
    simp only [RawNode.jobCount, e1, Option.map_some, Option.getD_some, List.length_map, List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left fun j _ => Piece.fill_length e2 j)

/-- 意味: 対象のほかに、ノードのスクリプトが書いてよいテーブル。 -/
def RawNode.helpers (n : RawNode) : List String := n.intermediate.2.toList

/-- With a schema change policy other than `IGNORE` Dataform sends the statement that changes the table as a text to
`EXECUTE IMMEDIATE`, which sees no variable of the script but those it is given.

意味: 更新の文が `EXECUTE IMMEDIATE` で実行されるときの、その文が読む途中のテーブルの名前。そうでなければ「なし」。
Dataform で、列の違いを確かめてから更新するとき（`onSchemaChange` が `IGNORE` 以外）だけである。 -/
def RawNode.dynamicSource (n : RawNode) : Option String :=
  match (n.incremental.map (·.statement) : Option UpdateStatement) with
  | some (.dataform d) => if d.compared then some dataformStaging else none
  | _ => none

/-- With a schema change policy other than `IGNORE` the tool puts the result of the query into an intermediate table and compares the
columns of this table with those of the existing one: Dataform the names, dbt the names and the types.

意味: ツールが列の違いを確かめてから更新するときの、列を比べる途中のテーブルの名前と、型も比べるかどうか。確かめないときは「なし」。 -/
def RawNode.staging? (n : RawNode) : Option (String × Bool) :=
  match (n.incremental.map (·.statement) : Option UpdateStatement) with
  | some (.dataform d) => if d.compared then some (dataformStaging, false) else none
  | some (.dbt d) => if d.compared then some (n.name ++ "__dbt_tmp", true) else none
  | _ => none

/-- 意味: `main` のあるジョブより前に送るジョブ（dbt では、フックのジョブ）の、スクリプトとしての文字列。空白だけのものは送らない。 -/
def RawNode.earlier (n : RawNode) (path : RunPath) : List String :=
  (((n.runs.on path).takeWhile fun job => !job.contains .main).map fun job => scriptText (textsOfPieces job)).filter (!blankText ·)

/-- **When dbt reads the columns of the table.** For an incremental model and for a snapshot it sends the pre-hooks, asks the warehouse for the columns of the
table, and writes the next statements with the answer. The staging query and the MERGE of a snapshot are written here with the columns that its own
creating statement makes, so that the table has to have these after its creation too. Dataform reads the tables before it sends anything.

意味: ツールが、対象のテーブルの列を途中で読んで文を書く実行で、対象が決まった列を持たなければならないところまでに送るジョブの数。dbt の増分モデルと `snapshot` の更新では、本体より前の
ジョブの数。`snapshot` の作成では、テーブルを作るジョブまでの数。ほかでは「なし」。 -/
def RawNode.asked (n : RawNode) (path : RunPath) : Option Nat :=
  match (n.incremental.map (·.statement) : Option UpdateStatement), path with
  | some (.dbt _), .incremental | some (.snapshot _), .incremental => some (n.earlier .incremental).length
  | some (.snapshot _), .create => some ((n.earlier .create).length + 1)
  | _, _ => none

/-- 意味: 複製のジョブの後のテーブルが列を引き継ぐテーブルの、対象のテーブルの名前に付く語尾と、その根拠。複製の元の、中間テーブルである。 -/
def copyColumns : Grounded String where
  rule := "__dbt_tmp"
  grounds := [.states "reference/rest/v2/Job#JobConfigurationTableCopy (writeDisposition: the schema of the source table)", .source "adapters/bigquery/impl.py (copy_table)" Studied.Product.dbtBigquery.text]

/-- **A copy job takes the columns of its source.** With `copy_partitions` dbt overwrites every partition with a copy job (`WRITE_TRUNCATE`), and such a job
uses the schema of the source table, whereas the MERGE that is written here names the columns of the target and converts the values.

意味: 分割を複製のジョブで置き換えるとき（`copy_partitions`）の、複製の元になる中間テーブルの名前。ほかでは「なし」。 -/
def RawNode.copySource (n : RawNode) : Option String :=
  match (n.incremental.map (·.statement) : Option UpdateStatement) with
  | some (.dbt d) => if d.copied then some (n.name ++ copyColumns.rule) else none
  | _ => none

/-! The next functions take every declaration apart field by field, without a wildcard over its fields: a field that is added to a declaration does not pass
unnoticed, and it has to be decided whether its text gets into a statement. A field whose name begins with `_` adds nothing to the list here: it puts no text
of the author into the statement, or (`_header`) its text is a statement of its own and is listed by `RawNode.updateHeader`. -/

/-- 意味: パーティションの宣言のうち、文に書き込まれるもの。 -/
def PartitionSpec.texts : PartitionSpec → List String
  | ⟨field, dataType, granularity, range⟩ => [field, dataType, granularity] ++ range.toList.flatMap fun r => [r.1, r.2.1, r.2.2]

/-- 意味: Dataform の更新の文に書き込まれる、作者の書いた条件や式。 -/
def DataformUpdate.texts : DataformUpdate → List String
  | ⟨method, condition, partitionFilter, predicates, _compared⟩ =>
    (match method with
      | .insert => []
      | .merge keys => keys
      | .overwrite partitionBy => [partitionBy]) ++ condition.toList ++ partitionFilter.toList ++ predicates

/-- 意味: dbt の増分モデルの更新の文に書き込まれる、作者の書いた条件や式。`sql_header` は、式ではなく文なので、含まない（`RawNode.updateHeader`）。
`merge_exclude_columns` の名前は、列を選ぶのに使うだけで、書き込まれない。 -/
def DbtUpdate.texts : DbtUpdate → List String
  | ⟨method, predicates, partition, _requireFilter, updateColumns, _excludeColumns, _compared, _header, contract, keys, clusterBy, _declarations, _copied⟩ =>
    (match method with
      | .merge .none => []
      | .merge (.columns names) => names
      | .merge (.expression written) => [written]
      | .overwriteDynamic p => p.texts
      | .overwriteStatic p partitions => p.texts ++ partitions) ++ predicates ++ partition.toList.flatMap (·.texts) ++ updateColumns ++
        (contract.flatMap fun c => [c.name, c.dataType]) ++ keys ++ clusterBy

/-- 意味: dbt の `snapshot` の文に書き込まれる、作者の書いた条件や式。 -/
def SnapshotUpdate.texts : SnapshotUpdate → List String
  | ⟨strategy, key, _hardDeletes, validToCurrent, names, partition, clusterBy⟩ =>
    (match strategy with
      | .timestamp updatedAt => [updatedAt]
      | .check columns updatedAt => (columns.getD []) ++ updatedAt.toList) ++ key.expressions ++ validToCurrent.toList ++
      (match names with
        | ⟨validFrom, validTo, scdId, updatedAt, isDeleted⟩ => [validFrom, validTo, scdId, updatedAt, isDeleted]) ++
      partition.toList.flatMap (·.texts) ++ clusterBy

/-- 意味: 更新の文に書き込まれる、作者の書いた条件や式。キー、行や更新先を絞る条件、パーティションの宣言と値、書き込む列の名前など。 -/
def RawNode.conditions (n : RawNode) : List String :=
  match (n.incremental.map (·.statement) : Option UpdateStatement) with
  | some (.dataform d) => d.texts
  | some (.dbt d) => d.texts
  | some (.snapshot u) => u.texts
  | some (.unknown _) | none => []

/-- 意味: 更新の文と同じジョブで送る、dbt の `sql_header`（増分のコンパイル結果のもの）。`RawNode.runs` には現れない。 -/
def RawNode.updateHeader (n : RawNode) : List String :=
  match (n.incremental.map (·.statement) : Option UpdateStatement) with
  | some (.dbt d) => d.header.toList
  | some (.dataform _) | some (.snapshot _) | some (.unknown _) | none => []

/-- 意味: dbt の `snapshot` の更新の文を、作られるテーブルの列が `columns` であるときに、正確に書けない理由。ほかのノードと、
更新でない実行では「なし」。 -/
def RawNode.snapshotFault? (n : RawNode) (columns : List String) (path : RunPath) : Option String :=
  match (n.incremental.map (·.statement) : Option UpdateStatement), path with
  | some (.snapshot u), .incremental => u.fault? columns
  | _, _ => none

/-- 意味: 作者の書いた、ノードの問い合わせと、更新の文に書き込まれる条件や式。前後の処理の SQL は含まない。 -/
def RawNode.written (n : RawNode) : List String :=
  n.compiledSql.toList ++ (n.incremental.toList.flatMap fun i => i.query.toList ++ i.refresh.toList) ++ n.conditions

/-- 意味: 作者の書いた、1 つの種類の実行の文に入る問い合わせと、更新の文に書き込まれる条件や式（`RawNode.mainJobs` の選ぶ問い合わせと同じ）。更新の無いノードでは、いつも同じ。 -/
def RawNode.writtenOn (n : RawNode) : RunPath → List String
  | .create => n.compiledSql.toList
  | .refresh => ((n.incremental.bind (·.refresh)).orElse fun _ => n.compiledSql).toList
  | .incremental => match n.incremental with
    | some i => i.query.toList ++ n.conditions
    | none => n.compiledSql.toList

/-- 意味: 作者の書いた SQL の中にある、ツールか Flowtract が文に書き加える名前。あれば、取り違えるので断る。大文字と小文字は区別しない。 -/
def RawNode.taken? (n : RawNode) : Option String :=
  let texts := n.written ++ n.runs.sqls.map (·.2) ++ n.updateHeader
  (["__dbt_tmp", dataformStaging, nullsFlag] ++ dataformDeclared).find? fun t => texts.any fun s => (s.toLower.splitOn t.toLower).length > 1

/-! ## What the texts keep -/

theorem attach_flatten (before after : List String) : ∀ {jobs : List (List String)},
    (Piece.fill.attach before after jobs).flatten = before ++ jobs.flatten ++ after
  | [] => by simp [Piece.fill.attach]
  | [j] => by simp [Piece.fill.attach]
  | j :: k :: js => by simp [Piece.fill.attach, attach_flatten [] after (jobs := k :: js)]

/-- 題名: ジョブの文字列は、書かれた前の SQL、テーブルに書く文、後の SQL の順に、過不足なく並ぶ

変数:
* `jobs` — テーブルに書く文の、ジョブごとの並び。例: `MERGE` 1 つ
* `job` — ジョブの部分の並び。例: 前処理 1 つと本体
* `before` — 本体の前の SQL
* `rest` — 本体の後の部分 -/
theorem fill_flatten {jobs : List (List String)} {job : List Piece} {before : List String} {rest : List Piece}
    (h : splitMain job = some (before, rest)) : (Piece.fill jobs job).flatten = before ++ jobs.flatten ++ textsOfPieces rest := by
  simp only [Piece.fill, h, attach_flatten]

/-- 題名: 本体の無いジョブ（フックのジョブなど）は、書かれた SQL だけを送る

変数:
* `jobs` — テーブルに書く文の、ジョブごとの並び
* `job` — ジョブの部分の並び。例: フック 1 つ -/
theorem fill_none {jobs : List (List String)} {job : List Piece} (h : splitMain job = none) :
    Piece.fill jobs job = [textsOfPieces job] := by
  simp only [Piece.fill, h]

/-- 意味: ノードの 1 つのジョブ `job` が、テーブルに書く文 `main` を入れて、ジョブ `sent` になること。
* 本体の文の無いジョブ（フックのジョブなど）は、書かれた SQL だけの、1 つのジョブのままである
* 本体の文のあるジョブは、書かれた前の SQL、`main` の文、書かれた後の SQL を、この順に、過不足なく並べたものである。`main` が複数のジョブなら、複数のジョブに分かれる -/
def Piece.Placed (main : List (List String)) (job : List Piece) (sent : List (List String)) : Prop :=
  splitMain job = none ∧ sent = [textsOfPieces job] ∨
    ∃ before rest, splitMain job = some (before, rest) ∧ sent.flatten = before ++ main.flatten ++ textsOfPieces rest

theorem splitMain_none : ∀ {job : List Piece}, job.contains .main = false → splitMain job = none
  | [], _ => rfl
  | .main :: _, h => by simp at h
  | .sql r s :: ps, h => by
    have : ps.contains .main = false := by
      simp only [List.contains_cons, Bool.or_eq_false_iff] at h
      exact h.2
    simp only [splitMain, splitMain_none this, Option.map_none]

/-- 題名: ツールが、作成と全件更新で自分のテーブルを作る文は、列の一覧の直後に、設定から作った、分割とクラスタ化の句と `OPTIONS`（`RawNode.clauses`、`RawNode.options`）を書いたものである

変数:
* `n` — ノード
* `path` — 実行の種類。作成か全件更新
* `js` — 本体のジョブの、文字列の並び
* `text` — その 1 つ
* `q` — ノードのクエリ。作成では、コンパイル済み SQL。全件更新では、全件更新のクエリが別に在れば、それ -/
theorem creation_stored {n : RawNode} {path : RunPath} (hp : path = .create ∨ path = .refresh) {t : Destination} {js : List (List String)} (h : n.mainJobs t path = some js)
    {text : String} (ht : text ∈ js.flatten) : ∃ q, text = n.wholeText q ∧
      (n.compiledSql = some q ∧ (path = .refresh → n.incremental.bind (·.refresh) = none) ∨ path = .refresh ∧ n.incremental.bind (·.refresh) = some q) := by
  have key : ∀ {o : Option String}, o.map (fun q => [[n.wholeText q]]) = some js → ∃ q, text = n.wholeText q ∧ o = some q := by
    intro o h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨q, by simpa using ht, hq⟩
  rcases hp with rfl | rfl
  · obtain ⟨q, h1, h2⟩ := key h
    exact ⟨q, h1, .inl ⟨h2, nofun⟩⟩
  · obtain ⟨q, h1, h2⟩ := key h
    refine ⟨q, h1, ?_⟩
    cases hr : n.incremental.bind (·.refresh) with
    | none => rw [hr] at h2; exact .inl ⟨h2, fun _ => rfl⟩
    | some q' => rw [hr] at h2; exact .inr ⟨rfl, h2⟩

/-- 題名: 本体のジョブより前のジョブは、書かれたフックなどだけからなり、送る文字列の並びの初めに、そのままの順で並ぶ

変数:
* `n` — ノード。例: `pre-hook` を 2 つ持つ増分更新のモデル
* `t` — 更新の文を書くのに要る名前
* `path` — 実行の種類。例: 増分更新
* `js` — 送るスクリプト
* `rest` — 本体のジョブから後のスクリプト -/
theorem jobs_earlier {n : RawNode} {t : Destination} {path : RunPath} {js : List String} (h : n.jobs t path = some js) :
    ∃ rest, js = n.earlier path ++ rest := by
  obtain ⟨main, -, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  have hp : ∀ job ∈ (n.runs.on path).takeWhile (fun job => !job.contains .main), Piece.fill main job = [textsOfPieces job] := fun job hj =>
    fill_none (splitMain_none (by simpa using List.all_eq_true.1 List.all_takeWhile job hj))
  refine ⟨((((n.runs.on path).dropWhile fun job => !job.contains .main).flatMap (Piece.fill main)).map scriptText).filter (!blankText ·), ?_⟩
  conv => lhs; rw [← List.takeWhile_append_dropWhile (p := fun job : List Piece => !job.contains .main) (l := n.runs.on path)]
  rw [List.flatMap_append, List.map_append, List.filter_append, RawNode.earlier]
  congr 2
  generalize (n.runs.on path).takeWhile _ = l at hp
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, hp a List.mem_cons_self, List.singleton_append, List.map_cons, List.map_cons, ih fun j hj => hp j (List.mem_cons_of_mem _ hj)]

/-- **Every text around the query is in the scripts that are sent, in its place.**

題名: 送るスクリプトは、ノードのジョブを順に並べ、本体の文の無いジョブは書かれた SQL だけのジョブとして、本体のあるジョブは、書かれた前の SQL、テーブルに書く文、書かれた後の SQL をこの順に置いて作ったものである

スクリプトは、1 つのジョブの文字列を、空白だけのものを除いてつないだもので、空白だけになったスクリプトは送らない。

変数:
* `n` — ノード。例: `pre-hook` を 2 つ持つ増分更新のモデル
* `t` — 更新の文を書くのに要る名前
* `path` — 実行の種類。例: 増分更新
* `js` — 送るスクリプト
* `main` — テーブルに書く文の、ジョブごとの並び
* `job` — ノードのジョブの 1 つ。例: フック 1 つ -/
theorem jobs_texts {n : RawNode} {t : Destination} {path : RunPath} {js : List String} (h : n.jobs t path = some js) :
    ∃ main, n.mainJobs t path = some main ∧ js = (((n.runs.on path).flatMap (Piece.fill main)).map scriptText).filter (!blankText ·) ∧
      ∀ job ∈ n.runs.on path, Piece.Placed main job (Piece.fill main job) := by
  obtain ⟨main, hm, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  refine ⟨main, hm, rfl, fun job _ => ?_⟩
  cases hs : splitMain job with
  | none => exact .inl ⟨hs, fill_none hs⟩
  | some x => exact .inr ⟨x.1, x.2, hs, fill_flatten hs⟩

end Flowtract.Adapter
