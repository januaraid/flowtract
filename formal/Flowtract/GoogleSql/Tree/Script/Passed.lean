import Flowtract.GoogleSql.Tree.Script.Sem

/-!
# Flowtract.GoogleSql.Tree.Script.Passed — statements that are passed over

A statement that changes neither rows nor columns gives no command. It is passed over only if no later statement, no later node and no
reader depends on what it changed; otherwise it is refused. This file is the one place where that is decided, per kind of statement
and per option, from the public documentation of BigQuery (`settings`, `grantReason`, `revokeReason`).

That a statement that is passed over succeeds is no part of normal execution. If one fails, BigQuery runs no later statement of the
script, and the run is no successful run: `Script.Passing.done_exact` says that the successful runs are exactly those of the script
without these statements, and `Script.Passing.failed_prefix` what a failed run leaves behind outside a transaction. BigQuery rolls a
transaction back when a statement in it fails, which these definitions do not describe: they have no transactions.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Err)

/-! ## Which settings are passed over -/

/-- 意味: テーブル、ビュー、列に付ける設定 1 つ。`later` は、その設定が、後の文か、後で読む人に何を及ぼすか。「なし」なら、行にも列にも後の文にも
関わらないので、読み飛ばせる。`tableOnly` は、テーブルだけに付けられること。 -/
structure Setting where
  name : String
  later : Option String := none
  tableOnly : Bool := false

/-- **The options of tables, views and columns**, with what each does to later statements. An option that is not listed is refused as well.

意味: 設定の一覧。読み飛ばすのは `later` の無いものだけである。テーブルの期限と分割の期限には、読み飛ばすのとは別の規則がある
（`optionReasons`、`Scope.fades`）。 -/
def settings : List Setting :=
  [ { name := "description" },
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

/-- 意味: 設定 `n` を断るときに、受け付けるものとして挙げる文。`n` が後の文に何を及ぼすかも述べる。 -/
def acceptedInstead (accepted : List String) (n : String) : String :=
  ", ".intercalate accepted ++ " (" ++ n ++ ": " ++
    ((settings.find? (·.name == n)).bind (·.later)).getD "what it does to later statements is not known here" ++ ")"

/-! ## Rights -/

/-- **The roles that may be given**: predefined roles of BigQuery that hold none of the permissions `rowAccessPolicies.getFilteredData`,
`rowAccessPolicies.overrideTimeTravelRestrictions`, `dataPolicies.maskedGet` and `dataPolicies.getRawData`, by the table of permissions in the documentation.
A role that is not listed is refused, also one that is new.

意味: 与えてよい役割の一覧。どれも、行のアクセス制御で絞られた行、行のアクセス制御のあるテーブルの過去の内容、列の保護を通した値を見せる権限を含まない。 -/
def plainRoles : List String :=
  ["dataViewer", "dataEditor", "dataOwner", "metadataViewer", "jobUser", "user", "readSessionUser", "connectionUser", "connectionAdmin",
    "resourceViewer", "resourceEditor", "resourceAdmin", "studioUser"].map ("roles/bigquery." ++ ·)

/-- 意味: GRANT を断る理由。`plainRoles` の役割だけを受け付ける。ほかの役割は、見える行と値を変えるか、変えないと分かっていないので断る。 -/
def grantReason (roles : List String) : Option String :=
  (roles.find? (!plainRoles.contains ·)).map fun r => r ++ ", which can change which rows and values a reader gets, or is not known here"

/-- 意味: REVOKE を断る理由。 -/
def revokeReason : String := "rights that are taken away: a later statement, or a reader of a view, can lose the access it needs"

/-! ## The sentence about a statement that is passed over -/

/-- 意味: 読み飛ばした文についての前提の文の終わり。 -/
def passedEnding : String :=
  ", not rows or columns. Confirm outside that the statement succeeds: the permission is given, the object exists unless the statement says IF EXISTS, and BigQuery accepts the values, for example every label and every user that is named."

/-- 意味: 読み飛ばした文 `what`（対象は `name`）についての前提の文。`effect` は、その文が変えるもの。 -/
def passedNote (what name effect : String) : String := what ++ " on " ++ name ++ " " ++ effect ++ passedEnding

/-- 意味: 列の名前も型も値も変えない ALTER が変えるもの。 -/
def alterEffect : String := "changes no more than which values its columns accept and get by default"

/-- Said once for every node with a part of a script that is not read. -/
def skippedNote : String :=
  "A part of a script that runs only in a run that ends with an error (a branch that ends with RAISE, or the handler of a block) was not read: it changes nothing in a run that succeeds. What a failed run leaves in the tables is outside the model."

/-- 意味: 文についての前提の文 `t` が、読み飛ばした文か、読まなかった部分についてのものであること。 -/
def isPassed (t : String) : Bool := passedEnding.toList.isSuffixOf t.toList || t == skippedNote

theorem passedNote_isPassed (what name effect : String) : isPassed (passedNote what name effect) = true := by
  simp only [isPassed, passedNote, String.toList_append, Bool.or_eq_true, List.isSuffixOf_iff_suffix]
  exact .inl ⟨_, rfl⟩

theorem skippedNote_isPassed : isPassed skippedNote = true := by simp only [isPassed, beq_self_eq_true, Bool.or_true]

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
