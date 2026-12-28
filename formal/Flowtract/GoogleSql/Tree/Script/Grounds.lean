import Flowtract.GoogleSql.Tree.Script.Read

/-!
# Flowtract.GoogleSql.Tree.Script.Grounds — why statements that are no queries are taken to do this

For every kind of change of a table and every kind of statement: on what the meaning of `Script.Sem` and the refusals of `Script.Read` rest. The lists go through all constructors, so a new kind has to be given its
grounds here. The rules that rest on observations only stand in `observed`, those without any ground in `assumed`.
An observation is finite and no proof; "once" is one statement. Nothing here is used by a decision.

**Statements that are passed over.** That a statement changes neither a row nor a column, nor what a later statement does, is no theorem: it is what the documentation of BigQuery says, and it is
trusted. `RawAction.grounds`, `settingGround`, `keyGround`, `quietGround`, `grantGround` and `rolesGround` name the section for every kind that is passed over; the actions of ALTER go by the forms that
are read, so that a new form does not compile without an entry. On 2026-12-28 the pages could not be opened from the place of work; what a search engine quoted from them was read instead. Where not even
that was seen, the ground says "text not compared": only that the section exists was confirmed, from the inventory of the reference
(`research/googlesql-full/inventory/data/doc-syntax.json`), and it has still to be compared with its text.
-/

namespace Flowtract.GoogleSql.Tree.Script

/-- 意味: テーブルの行を変える文の種類ごとの、意味の根拠。 -/
def _root_.Flowtract.GoogleSql.Tree.Dml.grounds : Dml → List Ground
  | .insert _ => [.states "dml-syntax#insert_statement (a column left out gets its default value or NULL)", .states "default-values"]
  | .update _ _ => [.states "dml-syntax#update_statement (a row that joins with no row is not updated, one that joins with several is a run-time error)",
      .conservative "a subquery or an external call of a new value may fail on a row that is not changed: no page excludes it"]
  | .delete _ => [.states "dml-syntax#delete_statement (rows for which the condition is TRUE)"]
  | .truncate => [.states "dml-syntax#truncate_table_statement"]
  | .merge _ _ _ => [.states "dml-syntax#merge_statement (one join; the first clause that applies; rows it inserts are not matched; several source rows for an updated row are a run-time error)",
      .conservative "where only one of the pairs meets a clause, or every clause deletes, the text can be read both ways: the error and the outcome are permitted"]

/-- 意味: どの種類の文にも、根拠が 1 つは書いてある。 -/
theorem _root_.Flowtract.GoogleSql.Tree.Dml.grounded (d : Dml) : d.grounds ≠ [] := by cases d <;> exact List.cons_ne_nil _ _

/-- 意味: 文の種類ごとの、意味の根拠。 -/
def _root_.Flowtract.GoogleSql.Tree.Command.grounds : Command → List Ground
  | .dml _ d => d.grounds
  | .create _ _ _ _ => [.states "data-definition-language#create_table_statement (names and types of the columns come from the query; OR REPLACE and IF NOT EXISTS)", .states "data-types#array_nulls (what is written of an array)"]
  | .empty _ _ _ _ => [.states "data-definition-language#create_table_statement"]
  | .drop _ _ => [.states "data-definition-language#drop_table_statement"]
  | .set _ _ => [.states "procedural-language#declare", .conservative "several names of one DECLARE: no page says that they get one value, so each has a statement of its own; bigquery-d20, V1 to V3: one value, once each", .states "procedural-language#set", .states "procedural-language#execute_immediate (INTO: NULL for no row, an error for more than one, by position)"]
  | .assert _ => [.states "debugging-statements#assert (an error if the expression is not TRUE)"]
  -- a statement of the script whose rows nobody keeps, or a query the reader puts beside a statement for the errors it permits
  | .query _ _ => [.states "multi-statement-queries (statements in a sequence with shared state)", .conservative "a new value or a condition may be evaluated on a row that does not need it"]
  | .gated _ _ => [.states "procedural-language#if (the statements of the branch whose condition is TRUE)", .states "procedural-language#case"]

/-- 意味: どの種類の文にも、根拠が 1 つは書いてある。 -/
theorem _root_.Flowtract.GoogleSql.Tree.Command.grounded (c : Command) : c.grounds ≠ [] := by
  cases c with
  | dml _ d => exact d.grounded
  | _ => exact List.cons_ne_nil _ _

/-- 意味: 絞り込みを要求するテーブルについて、BigQuery が受け付けるか断るとみなす、文の形と、その根拠。`Dml.filters`、`Expr.varies`、`Agg.varies`、`Scan.tableColumns`、`Command.unfiltered` の規則である。 -/
def filterForms : List (Grounded String) :=
  [{ rule := "INSERT and TRUNCATE need no filter; UPDATE and DELETE need one in their condition (`Dml.filters`)",
     grounds := [.seen "2026-12-26, single statements"] },
   { rule := "a filter on the target in ON is enough for a MERGE with WHEN MATCHED (`Dml.filters`)", grounds := [.seen "2026-12-26; the page using-dml-with-partitioned-tables says of this filter that it prunes, not that the demand is met"] },
   { rule := "ON FALSE without WHEN MATCHED needs no filter for the rows it inserts (`Dml.filters`)",
     grounds := [.states "dml-syntax#merge_statement (constant false predicate: no join is made)", .seen "2026-12-26"] },
   { rule := "WHEN NOT MATCHED BY SOURCE needs a filter in its own condition, whatever ON says (`Dml.filters`, `Command.unfiltered`)", grounds := [.seen "2026-12-26 and 2026-12-27, once each"] },
   { rule := "WHEN NOT MATCHED [BY TARGET] is covered by a filter in ON only where rows and join key of the source come from tables (`Dml.filters`, `Scan.tableColumns`)",
     grounds := [.seen "2026-12-26: accepted for a table, (SELECT MAX(k) AS k FROM u), SELECT DISTINCT, LEFT JOIN, UNION ALL of two reads, ROW_NUMBER with WHERE or QUALIFY, a view over a table; refused for a row of constants, also with a subquery as a value or a join, and for a view of a constant",
       .conservative "any other source leaves the premise"] },
   { rule := "a key COALESCE(u.k, 0), COALESCE(1, u.k), u.k + 1, u.k * 0 or CAST(CAST(u.k AS STRING) AS INT64) comes from a table (`Expr.varies`)",
     grounds := [.seen "2026-12-26, once each; IF(FALSE, u.k, 1) was refused", .conservative "any other computed key leaves the premise"] },
   { rule := "a filter in the condition of WHEN MATCHED is enough only where the MERGE inserts nothing (`Command.unfiltered`)", grounds := [.seen "2026-12-27, once each way", .conservative "`Dml.filters` counts it only over the one row of the variables, which is how an UPDATE or DELETE that reads variables is written"] },
   { rule := "a condition on another column than the one of the partitions, and DATETIME_TRUNC and RANGE_BUCKET with IN UNNEST, are refused (`Expr.unfiltering`)", grounds := [.seen "2026-12-27, once each"] }]

/-- 意味: 文についての規則のうち、公式文書に書かれておらず、有限回の観測だけに基づくもの。 -/
def observed : List (Grounded String) :=
  [{ rule := "a FLOAT64 -0.0 is written as 0.0, and the statement does not fail (`Core.plusZero`)", grounds := [.states "data-types#floating_point_semantics (-0.0 cannot be stored)", .seen "CREATE TABLE AS SELECT, INSERT, UPDATE, MERGE"] },
   { rule := "LIKE, COPY and CLONE give the new table the primary key and the foreign keys, with their names", grounds := [.seen "2026-12-26"] },
   { rule := "replacing or dropping a table, or dropping its primary key, removes the foreign keys to it", grounds := [.seen "2026-12-26"] },
   { rule := "CREATE OR REPLACE … CLONE replaces a table of any partitioning, COPY does not", grounds := [.seen "2026-12-26"] },
   { rule := "a column of a key cannot be dropped, renamed or converted", grounds := [.seen "2026-12-26, for a primary key"] },
   { rule := "the default rounding mode of a table holds inside its arrays (`insideLimit`)", grounds := [.states "data-definition-language#table_option_list (names columns and fields only)", .seen "a few statements"] },
   { rule := "a constant without a type of its own takes the type of its variable where `Lit.adapts` says so", grounds := [.states "conversion_rules#coercion", .seen "finitely many statements"] },
   { rule := "a SQL function computes an argument once for a call, a temporary one (`inlined`) and one that stays (stated as a premise where the argument can differ at every evaluation: `onceNote`)",
     grounds := [.seen "RAND and GENERATE_UUID, once; RAND through a function called by another, once", .seen "bigquery-d20, R1 to R3, for temporary functions: a STRUCT of two uses, a use once for each of 1,000 elements in a query, and through a second function; RAND, one run each", .seen "bigquery-d20, F1 to F4, for functions that stay: with types written, with ANY TYPE, with a query in the body; RAND, 1000 calls each, one run"] },
   { rule := "a SQL function that names no time zone uses the default at its call (`Scope.zoned`)", grounds := [.seen "a few calls"] },
   { rule := "several ALTER TABLE in one script: a name whose column was dropped or renamed can be given to another column, and what that column holds does not depend on who had the name before (`Scope.alterOf`)",
     grounds := [.seen "2026-12-28, once each, a table (k INT64, x INT64) with the row (1, 2): DROP COLUMN x then ADD COLUMN x as INT64, as STRING or with IF NOT EXISTS, x is NULL in the old row, and an INSERT behind it works; RENAME x TO y then ADD COLUMN x, the columns k, y, x with x NULL; RENAME x TO y, then y TO x, the value is kept; DROP COLUMN x then RENAME k TO x, x holds the value of k; with CREATE OR REPLACE TABLE between DROP and ADD, x is NULL"] },
   { rule := "a second action of ALTER TABLE for one column is refused where it was not tried", grounds := [.seen "SET DEFAULT twice, 2026-12-26", .conservative "the others are refused"] },
   { rule := "IF, WHILE and ASSERT decide on the settled value of the condition: a failure on a row that the query of the condition drops does not stop the script (`checkStmt`)",
     grounds := [.seen "bigquery-d20, S1 to S3, five runs each; the condition of RAISE and of CASE is read alike and was not tried"] },
   { rule := "a table made from a query has its columns in the order of the query, nullable, an array REPEATED (`Translate.modeOf`)",
     grounds := [.states "data-definition-language#create_table_statement (names and types)", .seen "bigquery-d20, S4, once"] }]

/-- No statement can try it: what a subquery reads while its statement changes the table is not visible outside.

意味: 文についての規則のうち、根拠の無いもの。 -/
def assumed : List String :=
  ["all subqueries of one statement that changes rows read the tables as they were before it (dml-syntax says it of the matching of a MERGE only)"]

/-! ## Statements that are passed over -/

/-- 意味: 節が在ることだけを確かめ、本文とは照らしていないという断り。 -/
def uncompared : String := "; text not compared"

/-- 意味: データ定義言語のページの、項目 `part` を根拠とする規則。 -/
def ddlGround (rule part : String) : Grounded String := ⟨rule, [.states ("data-definition-language#" ++ part)], List.cons_ne_nil _ _⟩

/-- 意味: 名前が `n` の設定を付ける文が、行にも列にも後の文にも関わらないとする根拠。読み飛ばさない設定には、無い。

`partition_expiration_days` の根拠は、値が NULL のときの、期限を無くすことについてのものである。値のある期限は、行を消すので、モデルに入れる（`Scope.fades`）。 -/
def settingGround (n : String) : Option (Grounded String) :=
  match n with
  | "description" => some (ddlGround "a text that describes the table, the view or the column" "table_option_list (also view_option_list, ALTER COLUMN SET OPTIONS statement)")
  | "friendly_name" => some (ddlGround "the same as the property friendlyName of the table resource" "table_option_list (also view_option_list)")
  | "labels" => some (ddlGround "the same as the property labels of the table resource; setting it replaces the labels there are" "table_option_list (also view_option_list)")
  | "enable_change_history" => some (ddlGround "turns the change history of the table on or off; FALSE is the default, and TRUE has costs" "table_option_list")
  | "partition_expiration_days" => some (ddlGround "NULL: the partitions of the table do not expire" ("table_option_list" ++ uncompared))
  | _ => none

/-- 意味: 宣言されたキーを強制しないことの根拠。 -/
def keyGround (part : String) : Grounded String :=
  ⟨"keys are declared NOT ENFORCED; BigQuery does not check them, and a query over data that violate them can give a wrong result", [.states ("data-definition-language#" ++ part), .states "primary-foreign-keys"], List.cons_ne_nil _ _⟩

/-- 意味: ALTER の操作 1 つが、テーブルに在る行の値を変えないとする根拠。列を加える、消す、名前か型を変える操作は、文として残すので、無い。設定を付ける操作では、設定ごとの根拠。

既定の値と NOT NULL は、読み飛ばすのでなく、後の文を読むときに、列について分かっていることとして使う（`Scope.alterOf`）。 -/
def _root_.Flowtract.GoogleSql.Tree.RawAction.grounds : RawAction → List (Option (Grounded String))
  | .options os | .columnOptions _ _ os => os.map fun o => settingGround o.2.1
  | .add .. | .drop .. | .rename .. | .retype .. => []
  | .dropRequired .. => [some (ddlGround "removes the constraint NOT NULL from the column" ("ALTER COLUMN DROP NOT NULL statement" ++ uncompared))]
  | .setDefault .. => [some ⟨"a default that is set on a column affects only rows inserted later; the rows there are stay as they are", [.states "default-values"], List.cons_ne_nil _ _⟩]
  | .dropDefault .. => [some (ddlGround "removes the default of the column" ("ALTER COLUMN DROP DEFAULT statement" ++ uncompared))]
  | .addKey _ (.primary ..) _ => [some (keyGround "ALTER TABLE ADD PRIMARY KEY statement")]
  | .addKey _ (.foreign ..) _ => [some (keyGround "ALTER TABLE ADD FOREIGN KEY statement")]
  | .dropKey _ none => [some (keyGround ("ALTER TABLE DROP PRIMARY KEY statement" ++ uncompared))]
  | .dropKey _ (some _) => [some (keyGround ("ALTER TABLE DROP CONSTRAINT statement" ++ uncompared))]

/-- 意味: IF EXISTS と書かれた ALTER TABLE が、対象の無いときに何もしないとする根拠。 -/
def quietGround : Grounded String := ddlGround "with IF EXISTS the statement has no effect when the table does not exist" "ALTER TABLE SET OPTIONS statement"

/-- 意味: GRANT が、権限のほかに何も変えないとする根拠。 -/
def grantGround : Grounded String := ⟨"grants roles to users on BigQuery resources (SCHEMA, TABLE, VIEW, EXTERNAL TABLE, PROJECT)", [.states "data-control-language#grant_statement"], List.cons_ne_nil _ _⟩

/-- 意味: 与えてよい役割が、見える行と値を変える権限を含まないとする根拠。行のアクセス制御で絞られた行を見せる権限については、それを含む定義済みの役割が
`roles/bigquery.filteredDataViewer` だけだという引用を見た。`sightPermissions` のほかの権限と、役割ごとの権限の表の全体は、見ていない。 -/
def rolesGround : Grounded String := ⟨"lists the permissions of every predefined role", [.states ("access-control#bigquery_predefined_iam_roles" ++ uncompared)], List.cons_ne_nil _ _⟩

/-! Every setting that is passed over has a ground, and no setting that is refused has one but the expiration of partitions, of which only the value NULL is passed over. -/

#guard describingOptions.all fun n => (settingGround n).isSome
#guard (settings.filter fun s => s.later.isSome && (settingGround s.name).isSome).map (·.name) == ["partition_expiration_days"]

end Flowtract.GoogleSql.Tree.Script
