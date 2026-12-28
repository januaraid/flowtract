import Flowtract.GoogleSql.Roles
import Flowtract.GoogleSql.Tree.Script.Sem

/-!
# Flowtract.GoogleSql.Tree.Script.Passed — statements that are passed over

A statement that changes neither rows nor columns gives no command. It is passed over only if no later statement, no later node and no
reader depends on what it changed; otherwise it is refused. This file is the one place where that is decided, per kind of statement
and per option, from the public documentation of BigQuery (`settings`, `grantRefusal`, `revokeReason`).

That a statement that is passed over succeeds is no part of normal execution. If one fails, BigQuery runs no later statement of the
script, and the run is no successful run: `Script.Passing.done_exact` says that the successful runs are exactly those of the script
without these statements, and `Script.Passing.failed_prefix` what a failed run leaves behind outside a transaction. BigQuery rolls a
transaction back when a statement in it fails, which these definitions do not describe: they have no transactions.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Err)

/-! ## Which settings are passed over -/

/-- 意味: テーブル、ビュー、列に付ける設定 1 つ。`later` は、その設定が、後の文か、後で読む人に何を及ぼすか。「なし」なら、行にも列にも後の文にも
関わらないので、読み飛ばせる。`tableOnly` は、テーブルだけに付けられること。`ofColumns` は、列にも付けられること。 -/
structure Setting where
  name : String
  later : Option String := none
  tableOnly : Bool := false
  ofColumns : Bool := false

/-- **The options of tables, views and columns**, with what each does to later statements. An option that is not listed is refused as well.

意味: 設定の一覧。読み飛ばすのは `later` の無いものだけである。テーブルの期限と分割の期限には、読み飛ばすのとは別の規則がある
（`optionReasons`、`Scope.fades`）。 -/
def settings : List Setting :=
  [ { name := "description", ofColumns := true },
    { name := "friendly_name" },
    { name := "labels" },
    { name := "enable_change_history", tableOnly := true },
    { name := "tags", later := some "rights can depend on tags, and a query over a wildcard table fails unless all its tables have the same tags" },
    { name := "expiration_timestamp", later := some "the object is gone from that time on" },
    { name := "partition_expiration_days", later := some "the rows of old partitions disappear" },
    { name := "require_partition_filter", later := some "a later query without a filter on the partitioning column fails" },
    { name := "max_staleness", later := some "a later reader may get an older state" },
    { name := "default_rounding_mode", later := some "columns added later round the values written to them in another way" },
    { name := "rounding_mode", later := some "the values written later are rounded in another way" },
    { name := "data_policies", later := some "a later reader gets masked values, or none" },
    { name := "data_governance_tags", later := some "a later reader gets masked values, or none" },
    { name := "privacy_policy", later := some "a later query of the view is restricted" },
    { name := "kms_key_name", later := some "a later statement needs the right to use the key" } ]

/-- 意味: 書かれていても、テーブルの行と列にも、後の文の結果にも関わらない設定の名前。 -/
def describingOptions : List String := (settings.filter (·.later.isNone)).map (·.name)

/-- 意味: 設定 `n` が、テーブルだけに付けられること。ビューと列に付ける文は、失敗する。 -/
def ofTablesOnly (n : String) : Bool := (settings.find? (·.name == n)).any (·.tableOnly)

/-- The documentation lists the options of a column: of those that are passed over only `description` is one.

意味: 読み飛ばす設定のうち、列に付けられるものの名前。ほかの設定を列に付ける文は、いつも失敗する。 -/
def columnOptions : List String := (settings.filter fun s => s.later.isNone && s.ofColumns).map (·.name)

/-- 意味: 設定 `n` を断るときに、受け付けるものとして挙げる文。`n` が後の文に何を及ぼすかも述べる。 -/
def acceptedInstead (accepted : List String) (n : String) : String :=
  ", ".intercalate accepted ++ " (" ++ n ++ ": " ++
    ((settings.find? (·.name == n)).bind (·.later)).getD "what it does to later statements is not known here" ++ ")"

/-! ## Statements that are not read -/

/-- **Why a kind of DDL statement is refused, and what to write instead.** Kinds that are read are not in the list, and of one that is not in it no reason is known here.

意味: スクリプトの文の種類のうち、断るものと、その根拠。 -/
def statementGrounds : List (String × String) :=
  let policy := "it changes which rows a later statement finds in the table, and the model has no such change; keep the policies outside the pipeline"
  let routine := "a routine of this kind stays after the script, and its definition is not read; define it outside the closure and state an external contract for its calls"
  let whole := "it takes away, or brings back, every table of a dataset at once; name the tables one by one"
  [ ("CREATE MATERIALIZED VIEW", "a materialized view that an operation makes is not read yet; make it a node of its own"),
    ("DROP MATERIALIZED VIEW", "the views of the pipeline are its nodes; what a script takes away is followed for tables alone"),
    ("CREATE ROW ACCESS POLICY", policy), ("DROP ROW ACCESS POLICY", policy), ("DROP ALL ROW ACCESS POLICIES", policy), ("ALTER ALL ROW ACCESS POLICIES", policy),
    ("CREATE SNAPSHOT TABLE", "a snapshot is not read yet; where a table that can be changed will do, write CREATE TABLE … CLONE"),
    ("DROP SNAPSHOT TABLE", "whether a later statement reads the snapshot is not followed"),
    ("CREATE PROCEDURE", routine), ("CREATE TABLE FUNCTION", routine), ("DROP PROCEDURE", routine), ("DROP TABLE FUNCTION", routine), ("DROP FUNCTION", routine),
    ("DROP SCHEMA", whole), ("UNDROP", whole),
    ("LOAD DATA", "the rows it writes come from files; read the files through CREATE EXTERNAL TABLE, or load them outside into a declared input table"),
    ("CREATE EXTERNAL SCHEMA", "the tables of such a dataset come from another catalog; make it outside, and declare the tables that are read"),
    ("CREATE PROPERTY GRAPH", "graphs and the queries on them are not read"),
    ("CREATE CONNECTION", "it gives access to a system outside; make the connection outside the pipeline") ]

/-- 意味: 文の種類 `k` を断る根拠を、句点の代わりの記号に続けたもの。根拠が一覧に無ければ空。 -/
def groundOf (k : String) : String := ((statementGrounds.lookup k).map (": " ++ ·)).getD ""

/-! ## Rights

Which roles may be given: `Flowtract.GoogleSql.Roles`. -/

/-- 意味: REVOKE を断る理由。 -/
def revokeReason : String := "rights that are taken away: a later statement, or a reader of a view, can lose the access it needs"

/-! ## The sentence about a statement that is passed over -/

/-- 意味: 設定だけの文が変えるもの。 -/
def optionEffect : String := "changes what is written about it or recorded beside it"

/-- **What an index changes.** The documentation of `SEARCH` says of a search index that it makes the function faster, and of `VECTOR_SEARCH` that with a vector index the search is
approximate. The rows and the columns of the table stay. When the index is filled and used is not known; so nothing said of an approximate search may depend on it.

意味: 索引の文が変えるもの。`exact` は、索引を使っても検索の結果が変わらない種類（検索索引）であること。 -/
def indexEffect (exact : Bool) : String :=
  if exact then "changes how fast SEARCH finds rows" else
    "asks for vectors of one length without a NULL element in the column, and changes which rows an approximate search such as VECTOR_SEARCH can find"

/-- 意味: データセットを作る文がすること。 -/
def datasetEffect : String := "makes a dataset, or finds one, and changes no table"

/-- 意味: 書き出す文がすること。 -/
def exportEffect : String := "writes to a place outside the tables of the pipeline"

/-- 意味: 分割の期限を NULL にする文が変えるもの。 -/
def clearEffect : String := "takes the expiration of its partitions away"

/-- 意味: 分割の期限を設定する文についての前提の文の終わり。 -/
def fadeEnding : String :=
  " lets the rows of old partitions disappear from then on; the formal model allows for that. Confirm outside that the statement succeeds: the permission for it is given."

/-- 意味: 分割の期限を設定する文についての前提の文。引数は、文が言うことと、対象。 -/
def fadeNote (what name : String) : String := "On " ++ name ++ ": " ++ what ++ fadeEnding

/-- 意味: IF EXISTS と書かれ、対象が無いか、この実行では使わない前の実行のものである文についての、前提の文の終わり。 -/
def absentEnding : String :=
  " changes nothing that this run leaves: the statement says IF EXISTS, and at that point of the script the table is not there, or it is the one of an earlier run, \
    which no later statement of the script reads before it is made again. Confirm outside that the statement succeeds: the permission for it is given, and a table of an earlier run accepts it."

/-- 意味: IF EXISTS と書かれ、対象の無い文についての前提の文。引数は、文が言うことと、対象。 -/
def absentNote (what name : String) : String := "On " ++ name ++ ": " ++ what ++ absentEnding

/-- **A table that records its changes.** The documentation of the function CHANGES: with the option set to TRUE, data manipulation statements over
rows that were streamed recently fail.

意味: 変更の履歴を残すテーブル `name` についての前提の文。 -/
def historyNote (name : String) : String :=
  "On " ++ name ++ ": enable_change_history is TRUE, and BigQuery then refuses UPDATE, DELETE and MERGE over rows that were streamed recently. Confirm outside that no rows were streamed into the table shortly before a statement of a run changes it in this way."

/-- 意味: 列の名前も型も値も変えない ALTER が変えるもの。 -/
def alterEffect : String := "changes no more than which values its columns accept and get by default"

/-- 意味: 列を変える ALTER（`what` は、それが言うこと）が成功することについて、外で確かめることの文。`cast` は、列の型を変えること。公式文書は、行を流し込んでいる
テーブルの列の型は、それが終わって数時間は変えられないと述べる。`known` は、テーブルの分割と
クラスタ化が分かっていて、それに使われた列を文が変えないと確かめてあること。 -/
def alterNote (what name : String) (cast known : Bool) : String :=
  "On " ++ name ++ ": " ++ what ++ " changes the columns. Confirm outside that the statement succeeds: the permission is given, and no column that it drops, renames or converts is a " ++ (if known then "key column" else "partitioning, clustering or key column") ++
    " or is protected by a policy." ++
    (if cast then " No rows are being streamed into the table, nor were shortly before: BigQuery then refuses a change of a type. A converted column has the values that CAST gives." else "")

/-- **An external table stores nothing**: every statement that reads it reads the files. The documentation promises no consistency: what a statement gets
when the files change while it reads is not stated. `kept`: the statement says IF NOT EXISTS, and leaves whatever has the name. `drops`: options with which a part of a file is left out without an error.

意味: 外部テーブル `name` を作る文についての前提の文。 -/
def filesNote (name : String) (kept : Bool) (drops : List String) : String :=
  "On " ++ name ++ ": an external table stores no rows; every statement that reads it reads its files. Confirm outside that CREATE EXTERNAL TABLE succeeds, that the files can be read with the \
    columns and the types that it writes whenever a statement of the pipeline reads them, and that they do not change while one statement reads them." ++
    (if kept then " The statement says IF NOT EXISTS: confirm also that whatever has this name already is an external table with these columns, these files and these options." else "") ++
    if drops.isEmpty then "" else " With " ++ " and ".intercalate drops ++ ", rows that cannot be read, or values that no column takes, are left out without an error; no proof says anything about what is left out."

/-- 意味: モデル `name` を作る文についての前提の文。`kept` は、文が IF NOT EXISTS と言うこと。 -/
def modelNote (name : String) (kept : Bool) : String :=
  "On " ++ name ++ ": a model has no rows. Confirm outside that CREATE MODEL succeeds, with its options, its connection, its INPUT and OUTPUT, its TRANSFORM and its training. What a function answers with this model is said by the \
    external contract of the function alone." ++
    if kept then " The statement says IF NOT EXISTS: a model of this name that is there already stays, with what it learned from earlier data; the contract has to hold for that one as well." else ""

/-- 意味: 前の文が作った `name` を、もう 1 度 IF NOT EXISTS で作る文についての前提の文。`what` は、文の種類。前の文のものが残るので、この文の列や設定について確かめることは無い。 -/
def stayNote (what name : String) : String :=
  "On " ++ name ++ ": " ++ what ++ " IF NOT EXISTS makes nothing here, because a statement before it makes this name. What that statement makes stays as it is; what this one says of it (columns, files, options, query) has no effect. Confirm \
    outside that the statement succeeds."

/-- 意味: ビュー `name` を作る文についての前提の文。 -/
def viewNote (name : String) : String :=
  "On " ++ name ++ ": a view stores no rows; every statement that reads it computes its query. Confirm outside that CREATE VIEW succeeds: no table and no materialized view has this name."

/-- 意味: 行を持たないもの（モデル、外部テーブル、ビュー）を消す DROP（`what`）についての前提の文。 -/
def droppedNote (what name : String) : String :=
  "On " ++ name ++ ": " ++ what ++ " removes no rows that are stored in a table. With IF EXISTS too it fails where another kind of object has the name. Confirm outside that it succeeds, and that nothing uses the name before it is made again."

/-- Said once for every node with a part of a script that is not read. -/
def skippedNote : String :=
  "One or more parts of a script that run only in a run that ends with an error (a branch that ends with RAISE, or the handler of a block) were not read: they change nothing in a run that succeeds. What a failed run leaves in the tables is outside the model."

/-- Said once for every node with a FOR that does not turn (`Shape.unturned`). -/
def unturnedNote : String :=
  "One or more FOR loops of a script do not turn, because the query of the loop has no row. The statements in such a loop are not run and were not read: they change nothing."

/-- 意味: 文についての前提の文 `t` が、読み飛ばした文か、読まなかった部分についてのものであること。 -/
def isPassed (t : String) : Bool := passedEnding.toList.isSuffixOf t.toList || fadeEnding.toList.isSuffixOf t.toList || absentEnding.toList.isSuffixOf t.toList || t == skippedNote || t == unturnedNote

theorem passedNote_isPassed (what name effect : String) : isPassed (passedNote what name effect) = true := by
  simp only [isPassed, passedNote, String.toList_append, Bool.or_eq_true, List.isSuffixOf_iff_suffix]
  exact .inl (.inl (.inl (.inl ⟨_, rfl⟩)))

theorem fadeNote_isPassed (what name : String) : isPassed (fadeNote what name) = true := by
  simp only [isPassed, fadeNote, String.toList_append, Bool.or_eq_true, List.isSuffixOf_iff_suffix]
  exact .inl (.inl (.inl (.inr ⟨_, rfl⟩)))

theorem absentNote_isPassed (what name : String) : isPassed (absentNote what name) = true := by
  simp only [isPassed, absentNote, String.toList_append, Bool.or_eq_true, List.isSuffixOf_iff_suffix]
  exact .inl (.inl (.inr ⟨_, rfl⟩))

theorem skippedNote_isPassed : isPassed skippedNote = true := by simp only [isPassed, beq_self_eq_true, Bool.or_true, Bool.true_or]

theorem unturnedNote_isPassed : isPassed unturnedNote = true := by simp only [isPassed, beq_self_eq_true, Bool.or_true]

/-! ## What a failure of such a statement means -/

/-- **A script with the places of the statements that are passed over** (`none`). Such a statement changes nothing the model has, or it
fails for a reason outside the model and ends the script.

意味: 読み飛ばした文の場所（「なし」）も持つスクリプトの結果。読み飛ばした文は、何も変えずに終わるか、モデルの外の理由で失敗してスクリプトを終わらせる。
トランザクションは表さない。トランザクションの中で失敗すると、BigQuery は、その中の変更を取り消す。 -/
inductive Script.Passing (E : String → Option Bool) (S : Meaning → Tables) : State → List (Option (Meaning × Command)) → State × Option Err → Prop
  | done {st} : Script.Passing E S st [] (st, none)
  | next {st M c st' cs res} : Step.Ev M E (S M) st c (.ok st') → Script.Passing E S st' cs res → Script.Passing E S st (some (M, c) :: cs) res
  | stop {st M c cs e} : Step.Ev M E (S M) st c (.error e) → Script.Passing E S st (some (M, c) :: cs) (st, some e)
  | passed {st cs res} : Script.Passing E S st cs res → Script.Passing E S st (none :: cs) res
  | refused {st cs e} : Script.Passing E S st (none :: cs) (st, some e)

/-- **The successful runs of a script are those of the script without the statements that are passed over.**

題名: 読み飛ばした文を含めても、成功するスクリプトの実行は、それらの文を除いたスクリプトの成功する実行とちょうど同じである

変数:
* `E` — スクリプトの前に、どのテーブルが在るか
* `S` — スクリプトの前のテーブルの内容
* `st` — 始めの状態
* `st'` — 終わりの状態
* `cs` — 文の並び。読み飛ばした文は「なし」 -/
theorem Script.Passing.done_exact {E : String → Option Bool} {S : Meaning → Tables} {st st' : State} {cs : List (Option (Meaning × Command))} :
    Script.Passing E S st cs (st', none) ↔ Script.Ev E S st (cs.filterMap id) (st', none) := by
  constructor
  · intro h
    generalize hr : (st', (none : Option Err)) = res at h
    induction h with
    | done => cases hr; exact .done
    | next h1 _ ih => exact .next h1 (ih hr)
    | stop _ => cases hr
    | passed _ ih => exact ih hr
    | refused => cases hr
  · induction cs generalizing st with
    | nil => intro h; cases h; exact .done
    | cons c cs ih =>
      cases c with
      | none => exact fun h => .passed (ih h)
      | some x =>
        intro h
        cases h with
        | next h1 h2 => exact .next h1 (ih h2)

/-- **A script that fails has done what its statements before the failure do**, and nothing after it: the statement at the split is
one that is passed over, or it fails with this error in the state that is left. This is about scripts without transactions: a failure
inside BEGIN TRANSACTION … COMMIT TRANSACTION takes back what the transaction did.

題名: トランザクションの外で失敗したスクリプトは、失敗した文より前の文がしたことだけを残し、それより後の文は実行しない

変数:
* `E` — スクリプトの前に、どのテーブルが在るか
* `S` — スクリプトの前のテーブルの内容
* `st` — 始めの状態
* `st'` — 失敗したときの状態
* `cs` — 文の並び。読み飛ばした文は「なし」
* `e` — エラー -/
theorem Script.Passing.failed_prefix {E : String → Option Bool} {S : Meaning → Tables} {st st' : State} {cs : List (Option (Meaning × Command))} {e : Err}
    (h : Script.Passing E S st cs (st', some e)) :
    ∃ before failed after, cs = before ++ failed :: after ∧ Script.Ev E S st (before.filterMap id) (st', none) ∧
      (failed = none ∨ ∃ M c, failed = some (M, c) ∧ Step.Ev M E (S M) st' c (.error e)) := by
  generalize hr : (st', some e) = res at h
  induction h with
  | done => cases hr
  | next h1 _ ih =>
    obtain ⟨a, f, b, h2, h3, h4⟩ := ih hr
    exact ⟨some _ :: a, f, b, by rw [h2]; rfl, .next h1 h3, h4⟩
  | stop h1 => cases hr; exact ⟨[], _, _, rfl, .done, .inr ⟨_, _, rfl, h1⟩⟩
  | passed _ ih =>
    obtain ⟨a, f, b, h2, h3⟩ := ih hr
    exact ⟨none :: a, f, b, by rw [h2]; rfl, h3⟩
  | refused => cases hr; exact ⟨[], _, _, rfl, .done, .inl rfl⟩

end Flowtract.GoogleSql.Tree
