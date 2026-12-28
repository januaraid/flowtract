import Flowtract.GoogleSql.Tree.Script.Read

/-!
# Flowtract.GoogleSql.Tree.Script.Grounds — why statements that are no queries are taken to do this

For every kind of change of a table and every kind of statement: on what the meaning of `Script.Sem` and the refusals of `Script.Read` rest. The lists go through all constructors, so a new kind has to be given its
grounds here. The rules that rest on observations only stand in `observed`, those without any ground in `assumed`.
An observation is finite and no proof; "once" is one statement. Nothing here is used by a decision.

**Statements that are passed over.** That a statement changes neither a row nor a column, nor what a later statement does, is no theorem: it is what the documentation of BigQuery says, and it is
trusted. `RawAction.grounds`, `settingGround`, `keyGround`, `quietGround`, `grantGround` and `rolesGround` name the section for every kind that is passed over; the actions of ALTER go by the forms that
are read, so that a new form does not compile without an entry. Read on the pages themselves on 2026-12-28 were the removal of NOT NULL, of a default, of a key and of an expiration, and the roles;
of the others the text was read as a search engine quotes it.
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
   { rule := "a filter on the target in ON is enough for a MERGE with WHEN MATCHED that inserts nothing, whatever its source, and beside an INSERT where the source rows come from tables (`Dml.filters`)", grounds := [.seen "2026-12-26; 2026-12-28 with a table as the source: seven conditions on a TIMESTAMP column and the one of dbt on DATE and DATETIME columns; the page using-dml-with-partitioned-tables says of this filter that it prunes, not that the demand is met", .seen "2026-12-28: the condition of dbt was refused with a row of constants as the source and an INSERT, for five kinds of columns", .seen "2026-12-28, once: with a row of constants and no INSERT, ON t.k = s.k AND t.d = a constant WHEN MATCHED THEN UPDATE was accepted", .conservative "beside an INSERT any other source leaves the premise, whatever the condition"] },
   { rule := "ON FALSE needs no filter for the rows it inserts or for WHEN MATCHED, where the source reads a table (`Dml.filters`)",
     grounds := [.states "dml-syntax#merge_statement (constant false predicate: no join is made)", .seen "2026-12-26", .conservative "a source that reads no table leaves the premise: whether one was tried is not recorded"] },
   { rule := "WHEN NOT MATCHED BY SOURCE needs a filter in its own condition, whatever ON says (`Dml.filters`, `Command.unfiltered`)", grounds := [.seen "2026-12-26 and 2026-12-27, once each"] },
   { rule := "in the condition of WHEN NOT MATCHED BY SOURCE the conditions IS NULL, IS NOT NULL and the two joined by OR count only with ON FALSE (`Dml.filters`, `Expr.nullTests`; for a table that is known to demand a filter they are refused: `Expr.nullOnly`)",
     grounds := [.seen "2026-12-28, once each (part S of bigquery-d20/partition-forms.sql): refused, also with a range in ON; accepted there were >=, =, !=, an OR of two equalities and DATE_TRUNC(d, MONTH) =; with ON FALSE the two joined by OR were accepted",
       .conservative "NOT IN, and any of these joined by AND with another filter, were not tried there and leave the premise"] },
   { rule := "for a table that is known to demand a filter, an UPDATE or a DELETE without one in its condition, and a MERGE with WHEN MATCHED without one in ON or in WHEN MATCHED, are refused, also after the statement that made the table (`Dml.unfiltered`)",
     grounds := [.seen "2026-12-28, once each, in the script that made the table (part U of bigquery-d20/partition-forms.sql): UPDATE … WHERE k = 1 and MERGE … ON s.k = t.k WHEN MATCHED were refused; with t.d > a constant in ON, and with ON FALSE, WHEN MATCHED and a filter in BY SOURCE, the MERGE was accepted",
       .conservative "a DELETE without a filter was not among them"] },
   { rule := "for a table that is known to demand a filter, a condition that is the constant FALSE, alone or as a part of AND, needs no filter, and any other condition in which no filter is recognised is refused (`Expr.isNever`, `Target.lacks`)",
     grounds := [.seen "2026-12-28, once each: accepted were DELETE … WHERE FALSE, ASSERT NOT EXISTS(SELECT 1 FROM t WHERE FALSE), and without a filter in ON the clauses WHEN MATCHED AND FALSE and WHEN NOT MATCHED BY SOURCE AND FALSE; refused were DELETE with 1 = 1 and with 1 = 1 AND k = 2, UPDATE with TRUE OR k = 1, DELETE with a BOOL variable that is TRUE, alone and with AND k = 2, the same two kinds of condition in a subquery of ASSERT, and MERGE … ON b WHEN MATCHED", .seen "2026-12-28, once each: DELETE … WHERE k = 1 AND FALSE and WHERE EXISTS(SELECT 1 FROM t) AND FALSE were accepted", .seen "2026-12-28: DELETE … WHERE b was accepted with the value FALSE, so the answer depends on the value", .conservative "other conditions that come to FALSE are refused"] },
   { rule := "for a table that is known to demand a filter, a read under which no filter is recognised is refused, wherever it stands: also inside a subquery of any kind, where the rows are only counted, on one side of a join, and in an entry of WITH beside a read with a filter (`Scan.openReads`)",
     grounds := [.seen "2026-12-28, once each: refused were ASSERT with EXISTS(SELECT 1 FROM t), (SELECT COUNT(*) FROM t) > 0, 1 IN (SELECT k FROM t), ARRAY_LENGTH(ARRAY(SELECT k FROM t)) > 0 and (SELECT MAX(d) FROM t) IS NOT NULL, IF EXISTS(SELECT 1 FROM t) THEN, INSERT INTO log (k) SELECT COUNT(*) FROM t, SELECT COUNT(*) FROM (SELECT k FROM t), COUNT(*) over UNNEST([1]) CROSS JOIN t, and an entry of WITH that reads t once with a filter and once without; accepted was ASSERT EXISTS(SELECT 1 FROM t WHERE d > a constant)", .conservative "SET, DECLARE and WHERE with EXISTS, IN or ARRAY, a subquery that uses columns of the rows around it, an unknown kind of subquery, and reads below GROUPING SETS, UNPIVOT and table functions were not tried", .conservative "a read of an earlier state (FOR SYSTEM_TIME AS OF) without a filter was not tried, and is refused like a read of the table (`Command.openly`, `Translate.readAs`)"] },
   { rule := "a condition above a LIMIT with a count above 0, or outside a recursive WITH, is no filter for the reads below it (`Scan.openReads`)",
     grounds := [.seen "2026-12-28, once each, refused with d = a constant there: LIMIT 10 between the read and the condition; a recursive WITH with the condition outside", .conservative "other counts, OFFSET, and a condition that stands in only one of the two parts of the recursion were not tried"] },
   { rule := "a condition on something computed from the partitioning column, other than by the forms of `columnForms`, is no filter, and none is a condition on the side of an outer join that can be missing (`OpenRead.through`, `OpenRead.joined`)",
     grounds := [.seen "2026-12-28, once each, refused: QUALIFY ROW_NUMBER() OVER (PARTITION BY k ORDER BY d DESC) = 1 with WHERE TRUE; GROUP BY k HAVING COUNT(DISTINCT d) > 1; r = 1 over ROW_NUMBER() OVER (ORDER BY d) AS r; a condition on MAX(d) over a GROUP BY of another column; WHERE IF(d IS NULL, 1, 0) = 1; x = 5 over EXTRACT(DAY FROM d) AS x; s LEFT JOIN t ON t.k = s.k WHERE t.d IS NULL", .conservative "other computations and other conditions on the missing side were not tried"] },
   { rule := "a statement that reads a table through a view or a materialized view of the project needs a filter on the column that the view passes on, as if the query of the view stood there (`Translate.viewReads`, `Translate.breaksDemand`)",
     grounds := [.seen "2026-12-28, once each, with the view SELECT k, v, d FROM t: SELECT 1 FROM w and … FROM w WHERE k = 1 were refused, … FROM w WHERE d = '2026-12-05' was accepted", .seen "2026-12-28, once each, with a materialized view SELECT d, k, v FROM t: it was created without a filter; SELECT k FROM it was refused, … WHERE d = a constant was accepted", .conservative "a view of a view is taken to be like that; whether the refresh of a materialized view needs a filter was not tried, so the premise about the view itself stays"] },
   { rule := "a read that a constant makes unreachable needs no filter: beside FALSE in AND, beside TRUE in OR, in the branch of IF that a constant TRUE or FALSE does not take, and below LIMIT 0 (`Expr.reached`, `isZeroCount`)",
     grounds := [.seen "2026-12-28, once each: accepted were ASSERT NOT (FALSE AND open), TRUE OR open and IF(TRUE, TRUE, open), where open is EXISTS(SELECT 1 FROM t); refused were IF(open, …), CASE WHEN open …, IFNULL(open, TRUE) and COALESCE(open, TRUE)", .seen "2026-12-28, once each: accepted were also open AND FALSE, open OR TRUE, IF(FALSE, open, TRUE), and SELECT k FROM t LIMIT 0 and SELECT MAX(k) FROM t LIMIT 0", .seen "2026-12-28, once each, accepted without any filter: LIMIT 0 inside EXISTS, and on one side of CROSS JOIN, LEFT JOIN and UNION ALL; WHERE FALSE inside EXISTS", .conservative "CASE, COALESCE and IFNULL with the read behind a constant were not tried: refused"] },
   { rule := "a filter that is recognised, but above WITH, GROUP BY, a set operation or a window function or in the ON of a join, leaves the premise, which names the statement (`Translate.unsettledText`)",
     grounds := [.seen "2026-12-28, once each, accepted with d = a constant above: a window with PARTITION BY another column and with PARTITION BY d, GROUP BY d, UNION ALL, UNION DISTINCT, PIVOT, TABLESAMPLE 100 PERCENT; and a WITH read twice, with a filter at each reading",
       .conservative "no page says that a condition outside these places meets the demand, so the premise stays"] },
   { rule := "a MERGE with WHEN NOT MATCHED [BY TARGET] and WHEN NOT MATCHED BY SOURCE counts as filtered only with ON FALSE and a filter in every BY SOURCE (`Dml.filters`); for a table that is known to demand a filter it is refused otherwise (`Command.unfiltered`, `Scope.demandFault?`)",
     grounds := [.seen "2026-12-28, once each (part S of bigquery-d20/partition-forms.sql): refused with the filter in ON, in the condition of BY SOURCE, in WHEN MATCHED, or in all of them; accepted with ON FALSE and a filter in BY SOURCE", .seen "2026-12-28, once each (part V): accepted with ON FALSE beside WHEN MATCHED, with an INSERT, and with that and a filter in BY SOURCE; and with an INSERT and BY SOURCE AND FALSE"] },
   { rule := "WHEN NOT MATCHED [BY TARGET] is covered by a filter in ON only where rows and join key of the source come from tables (`Dml.filters`, `Scan.tableColumns`)",
     grounds := [.seen "2026-12-26: accepted for a table, (SELECT MAX(k) AS k FROM u), SELECT DISTINCT, LEFT JOIN, UNION ALL of two reads, ROW_NUMBER with WHERE or QUALIFY, a view over a table; refused for a row of constants, also with a subquery as a value or a join, and for a view of a constant",
       .conservative "any other source leaves the premise"] },
   { rule := "a key COALESCE(u.k, 0), COALESCE(1, u.k), u.k + 1, u.k * 0 or CAST(CAST(u.k AS STRING) AS INT64) comes from a table (`Expr.varies`)",
     grounds := [.seen "2026-12-26, once each; IF(FALSE, u.k, 1) was refused", .conservative "any other computed key leaves the premise"] },
   { rule := "a filter in the condition of every WHEN MATCHED, or the condition FALSE there, is enough only where the MERGE inserts nothing (`Dml.filters`, `Dml.unfiltered`)", grounds := [.seen "2026-12-27, once each way; 2026-12-28 with FALSE", .seen "2026-12-28, once: accepted with a filter in the condition of BY SOURCE only, beside WHEN MATCHED without one; the premise stays"] },
   { rule := "a condition on another column than the one of the partitions, and one on the partitioning column in a form that is not recognised, such as DATETIME_TRUNC and RANGE_BUCKET with IN UNNEST, are refused where the table is known to demand a filter (`Target.lacks`, `Scan.openReads`)", grounds := [.seen "2026-12-27, once each", .conservative "forms that were not tried are refused as well"] }]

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

/-- 意味: データ定義言語のページの、項目 `part` を根拠とする規則。 -/
def ddlGround (rule part : String) : Grounded String := ⟨rule, [.states ("data-definition-language#" ++ part)], List.cons_ne_nil _ _⟩

/-- 意味: 名前が `n` の設定を付ける文が、行にも列にも後の文にも関わらないとする根拠。読み飛ばさない設定には、無い。

`partition_expiration_days` の根拠は、値が NULL のときの、テーブル自身の期限を無くすことについてのものである。値のある期限は、行を消すので、モデルに入れる（`Scope.fades`、`Scope.marked`、`Adapter.RawNode.withAlters`）。
その後に、データセットの既定の期限が効くかどうかを、文書のこの箇所は述べない。行が古さで消えないことは、外部で確認する前提（`Adapter`）に残る。 -/
def settingGround (n : String) : Option (Grounded String) :=
  match n with
  | "description" => some (ddlGround "a text that describes the table, the view or the column" "table_option_list (also view_option_list, ALTER COLUMN SET OPTIONS statement)")
  | "friendly_name" => some (ddlGround "the same as the property friendlyName of the table resource" "table_option_list (also view_option_list)")
  | "labels" => some (ddlGround "the same as the property labels of the table resource; setting it replaces the labels there are" "table_option_list (also view_option_list)")
  | "enable_change_history" => some (ddlGround "turns the change history of the table on or off; FALSE is the default, and TRUE has costs" "table_option_list")
  | "partition_expiration_days" => some ⟨"NULL clears the table's own expiration of partitions; whether a default of the dataset applies then is not said there",
      [.states "managing-partitioned-tables#update_the_partition_expiration", .states "data-definition-language#ALTER TABLE SET OPTIONS statement (NULL clears the value of the option)"], List.cons_ne_nil _ _⟩
  | "require_partition_filter" => some ⟨"a demand on later statements, never on the rows there are; FALSE and NULL take it away. A demand of the configuration is kept nevertheless, because a run may come before the statement",
      [.states "managing-partitioned-tables#update_the_partition_filter_requirement", .states "data-definition-language#table_option_list", .conservative "the demand holds in the whole of every run of the node, also before the statement"], List.cons_ne_nil _ _⟩
  | "expiration_timestamp" => some ⟨"the table disappears as a whole at that time and its rows do not change before; NULL takes the time away. That everything comes before that time is a premise (`leavesNote`)",
      [.states "managing-tables#updating_a_tables_expiration_time", .states "data-definition-language#table_option_list"], List.cons_ne_nil _ _⟩
  | _ => none

/-- 意味: 宣言されたキーを強制しないことの根拠。 -/
def keyGround (part : String) : Grounded String :=
  ⟨"keys are declared NOT ENFORCED; BigQuery does not check them, and a query over data that violate them can give a wrong result", [.states ("data-definition-language#" ++ part), .states "primary-foreign-keys"], List.cons_ne_nil _ _⟩

/-- 意味: ALTER の操作 1 つが、テーブルに在る行の値を変えないとする根拠。列を加える、消す、名前か型を変える操作は、文として残すので、無い。設定を付ける操作では、設定ごとの根拠。

既定の値と NOT NULL は、読み飛ばすのでなく、後の文を読むときに、列について分かっていることとして使う（`Scope.alterOf`）。 -/
def _root_.Flowtract.GoogleSql.Tree.RawAction.grounds : RawAction → List (Option (Grounded String))
  | .options os | .columnOptions _ _ os => os.map fun o => settingGround o.2.1
  | .add .. | .drop .. | .rename .. | .retype .. => []
  | .dropRequired .. => [some (ddlGround "removes the constraint NOT NULL from the column; an error if there is none" "ALTER COLUMN DROP NOT NULL statement")]
  | .setDefault .. => [some ⟨"a default that is set on a column affects only rows inserted later; the rows there are stay as they are", [.states "default-values"], List.cons_ne_nil _ _⟩]
  | .dropDefault .. => [some (ddlGround "removes the default of the column, which is the same as setting it to NULL; an error if there is none. Later rows without a value get NULL (`Scope.alterOf`)" "ALTER COLUMN DROP DEFAULT statement")]
  | .addKey _ (.primary ..) _ => [some (keyGround "ALTER TABLE ADD PRIMARY KEY statement")]
  | .addKey _ (.foreign ..) _ => [some (keyGround "ALTER TABLE ADD FOREIGN KEY statement")]
  | .dropKey _ none => [some (ddlGround "drops the primary key of the table" "ALTER TABLE DROP PRIMARY KEY statement")]
  | .dropKey _ (some _) => [some (ddlGround "drops a constraint of the table, a foreign key for example" "ALTER TABLE DROP CONSTRAINT statement")]

/-- 意味: IF EXISTS と書かれた ALTER TABLE が、対象の無いときに何もしないとする根拠。 -/
def quietGround : Grounded String := ddlGround "with IF EXISTS the statement has no effect when the table does not exist" "ALTER TABLE SET OPTIONS statement"

/-- 意味: GRANT が、権限のほかに何も変えないとする根拠。 -/
def grantGround : Grounded String := ⟨"grants roles to users on BigQuery resources (SCHEMA, TABLE, VIEW, EXTERNAL TABLE, PROJECT)", [.states "data-control-language#grant_statement"], List.cons_ne_nil _ _⟩

/-- What was read for each role of `roleTable` on 2026-12-28: its description and the permissions of its entry.

* `dataViewer`, `dataEditor`: `bigquery.tables.getData`; nothing on row access policies or data policies.
* `dataOwner`: the same, and all permissions on row access policies but `overrideTimeTravelRestrictions` (create, delete, get, getIamPolicy, list, setIamPolicy, update) and all on data policies
  that manage them (attach, create, delete, get, getIamPolicy, list, setIamPolicy, update). It holds none of `sightPermissions`, so that giving it shows nobody another row; but **who has it can change
  these policies**, and with them what others and they themselves see. Such a change is an act of its own outside the closure.
* `user`: metadata, and jobs when given on a project; no `tables.getData`. `jobUser`, `readSessionUser`, `connectionUser` (get, getIamPolicy, list and use of connections), `connectionAdmin`, `metadataViewer`,
  `resourceViewer`, `resourceEditor`, `resourceAdmin`: none on policies and no `tables.getData`.
* `studioUser`: a combination of BigQuery Job User, BigQuery Read Session User, Dataform Code Creator, Notebook Runtime User and Dataproc Serverless Editor; none on policies, no `tables.getData`.

Not in the table, and refused: `filteredDataViewer`, whose one permission is `getFilteredData`; `admin` and `studioAdmin`, which hold `overrideTimeTravelRestrictions`. The documentation lists `maskedGet` and
`getRawData` for two roles of data policies only. `datacatalog.categories.fineGrainedGet` was in no entry of the roles in the table; the list of the roles that hold it was not read.

意味: 与えてよい役割が、見える行と値を変える権限（`sightPermissions`）を含まないとする根拠。`roleTable` の 13 の役割の、それぞれの項を読んだ。`dataOwner` は、それらの権限を含まないが、
行のアクセス制御とデータポリシーを変えられる。 -/
def rolesGround : Grounded String :=
  ⟨"the entry of every role that may be given lists none of the permissions that show other rows or values", [.states "access-control#bigquery_predefined_iam_roles"], List.cons_ne_nil _ _⟩

/-! Every setting that is passed over has a ground, and of the others only three have one: the expiration of partitions, whose value NULL is passed over, and the demand for a filter and the expiration of the table, which are kept
as a fact about the table with a premise. -/

#guard describingOptions.all fun n => (settingGround n).isSome
#guard (settings.filter fun s => s.later.isSome && (settingGround s.name).isSome).map (·.name) == ["expiration_timestamp", "partition_expiration_days", "require_partition_filter"]

end Flowtract.GoogleSql.Tree.Script
