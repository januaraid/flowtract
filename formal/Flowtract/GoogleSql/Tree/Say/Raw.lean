import Flowtract.GoogleSql.Tree.Say.Reads
import Flowtract.GoogleSql.Tree.Script.Read

/-!
# What the analyzer's answer says of a statement of a script

`Say.raw` writes down the message that says a statement of a script as `RawStmt` has it: INSERT, UPDATE, DELETE, MERGE, TRUNCATE, CREATE TABLE, VIEW, EXTERNAL TABLE, MODEL, SCHEMA, INDEX and FUNCTION, DROP, ASSERT, GRANT and REVOKE,
ALTER, EXPORT DATA and EXPORT MODEL. It uses the official names of nodes, fields and enum values only and mentions no rule. `rawRule_says`: a statement that is read is said by its answer.

**What this does not say.** `RawStmt` mirrors the answer. What a statement does (`Command`) is made of it by definitions of the reader (`Scope.command` and what it uses), and the meaning of a default value beside its copy
(`readDefault`) is one of them. Of these the relation says nothing. The parts that stay copies (`Kept`) are said as they are.
-/

namespace Flowtract.GoogleSql.Tree

open Proto (Msg Val)

namespace Say

/-! ## Fields of the statements -/

/-- A repeated field of texts. -/
def texts (f : String) : List String → List (String × List Val)
  | [] => []
  | s :: ss => [(f, .str s :: ss.map .str)]
/-- A repeated field of enum values. -/
def names (f : String) : List String → List (String × List Val)
  | [] => []
  | s :: ss => [(f, .enum s :: ss.map .enum)]
/-- A repeated field of integers. -/
def ints (f : String) : List Int → List (String × List Val)
  | [] => []
  | s :: ss => [(f, .int s :: ss.map .int)]
/-- A truth value, a text or an enum value that can be absent, and is present also where it is the usual one. -/
def flag? (f : String) : Option Bool → List (String × List Val)
  | none => []
  | some b => [(f, [.bool b])]
def str? (f : String) : Option String → List (String × List Val)
  | none => []
  | some s => [(f, [.str s])]
def name? (f : String) : Option String → List (String × List Val)
  | none => []
  | some s => [(f, [.enum s])]
/-- A field that has one value only, if it is there. -/
def idle (f : String) (v : Val) : Option Unit → List (String × List Val)
  | none => []
  | some _ => [(f, [v])]

/-- A message without a field. -/
def empty (t : String) : Val := .msg (node t [])

/-! ## The parts of a statement -/

variable (R : List Rewrite)

/-- The table a statement changes; `serialization_id` is 0 and so is not there. -/
def target (t : RawTarget) : Msg :=
  node "ResolvedTableScanProto" (one "parent" (headOf t.1) ++ one "table" (tableRef t.2.1) ++ numbers "column_index_list" t.2.2.1 ++ text "alias" t.2.2.2.1)

/-- "This is used to represent the value DEFAULT that shows up (in place of a value expression) in INSERT and UPDATE statements" (`ResolvedDMLDefault`), or an expression. -/
def dmlValue (v : RawValue) : Msg :=
  node "ResolvedDMLValueProto" (one "value" (match v with
    | .inl t => any "AnyResolvedExprProto" "resolved_dmldefault_node" (node "ResolvedDMLDefaultProto" (one "parent" (exprOf t)))
    | .inr e => expr R e))

def insertRow (r : List RawValue) : Msg := node "ResolvedInsertRowProto" (many "value_list" (r.map (dmlValue R)))

/-- "`<target>` is an expression that evaluates to a value of the given column", "`<set_value>`" the value it gets (`ResolvedUpdateItem`). -/
def updateItem (i : Expr × RawValue) : Msg := node "ResolvedUpdateItemProto" (one "target" (expr R i.1) ++ one "set_value" (dmlValue R i.2))

/-- One WHEN clause of a MERGE (`ResolvedMergeWhen`). -/
def clause (c : RawClause) : Msg :=
  node "ResolvedMergeWhenProto" (name "match_type" c.1 ++ opt "match_expr" (c.2.1.map (expr R)) ++ name "action_type" c.2.2.1 ++ many "insert_column_list" (c.2.2.2.1.map col) ++
    opt "insert_row" (c.2.2.2.2.1.map (insertRow R)) ++ many "update_item_list" (c.2.2.2.2.2.map (updateItem R)))

/-- An option: its name and its value, which stays as it is. -/
def option (o : RawOption) : Msg :=
  node "ResolvedOptionProto" (idle "qualifier" (.str "") o.1 ++ str "name" o.2.1 ++ one "value" o.2.2.1.msg ++ idle "assignment_op" (.enum "DEFAULT_ASSIGN") o.2.2.2)

def grant (g : RawGrant) : Msg :=
  node "ResolvedGrantOrRevokeStmtProto" (many "privilege_list" (g.1.map fun a => node "ResolvedPrivilegeProto" (str "action_type" a)) ++ texts "object_type_list" g.2.1 ++ texts "name_path" g.2.2.1 ++
    many "grantee_expr_list" (g.2.2.2.map Kept.msg))

def parameters (n : TypeNumbers) : Msg := node "TypeParametersProto" (numbersOf n)

/-- The notes of a column, or of a part of it. -/
def note (n : RawNote) : Msg :=
  node "ResolvedColumnAnnotationsProto" (flag? "not_null" n.1 ++ many "option_list" (n.2.1.map option) ++ many "child_list" (n.2.2.1.map Kept.msg) ++ opt "type_parameters" (n.2.2.2.map parameters))

/-- A column of a new table. Its default value is said by the copy. -/
def column (c : RawColumn) : Msg :=
  node "ResolvedColumnDefinitionProto" (str "name" c.1 ++ one "type" (ty c.2.1) ++ opt "annotations" (c.2.2.1.map note) ++ idle "is_hidden" (.bool false) c.2.2.2.1 ++ one "column" (col c.2.2.2.2.1) ++
    opt "default_value" (c.2.2.2.2.2.map fun d => d.1.msg))

def like (l : RawLike) : Msg := node "TableRefProto" (str? "name" l.1 ++ number "serialization_id" l.2.1 ++ str? "full_name" l.2.2)

def primary (k : RawPrimary) : Msg :=
  node "ResolvedPrimaryKeyProto" (ints "column_offset_list" k.1 ++ many "option_list" (k.2.1.map option) ++ flag? "unenforced" k.2.2.1 ++ str? "constraint_name" k.2.2.2.1 ++ texts "column_name_list" k.2.2.2.2)

/-- A key a table declares. A foreign key: the columns `referencing_…` of this table, the columns `referenced_…` of the other one. -/
def keyOf : RawKey → Msg
  | .primary p o u n c => any "AnyResolvedConstraintProto" "resolved_primary_key_node" (primary (p, o, u, n, c))
  | .foreign n p t q r e o c => any "AnyResolvedConstraintProto" "resolved_foreign_key_node" (node "ResolvedForeignKeyProto"
      (str? "constraint_name" n ++ ints "referencing_column_offset_list" p ++ one "referenced_table" (like t) ++ ints "referenced_column_offset_list" q ++ name? "match_mode" r.1 ++ name? "update_action" r.2.1 ++
        name? "delete_action" r.2.2 ++ flag? "enforced" e ++ many "option_list" (o.map option) ++ texts "referencing_column_list" c))

/-- What an ALTER COLUMN does to the column `c`. -/
def ofColumn (kind type : String) (quiet : Option Bool) (c : String) (more : List (String × List Val)) : Msg :=
  any "AnyResolvedAlterColumnActionProto" kind (node type (one "parent" (node "ResolvedAlterColumnActionProto" (flag? "is_if_exists" quiet ++ str "column" c)) ++ more))

/-- The actions of ALTER COLUMN. -/
def columnAction : RawAction → Msg
  | .columnOptions q c os => ofColumn "resolved_alter_column_options_action_node" "ResolvedAlterColumnOptionsActionProto" q c (many "option_list" (os.map option))
  | .retype q c t p n => ofColumn "resolved_alter_column_set_data_type_action_node" "ResolvedAlterColumnSetDataTypeActionProto" q c (one "updated_type" (ty t) ++
      opt "updated_type_parameters" (p.map parameters) ++ opt "updated_annotations" (n.map fun n => node "ResolvedColumnAnnotationsProto" (flag? "not_null" n.1 ++ opt "type_parameters" (n.2.map parameters))))
  | .dropRequired q c => ofColumn "resolved_alter_column_drop_not_null_action_node" "ResolvedAlterColumnDropNotNullActionProto" q c []
  | .setDefault q c d => ofColumn "resolved_alter_column_set_default_action_node" "ResolvedAlterColumnSetDefaultActionProto" q c (one "default_value" d.1.msg)
  | .dropDefault q c => ofColumn "resolved_alter_column_drop_default_action_node" "ResolvedAlterColumnDropDefaultActionProto" q c []
  | _ => node "" []

def action : RawAction → Msg
  | .options os => any "AnyResolvedAlterActionProto" "resolved_set_options_action_node" (node "ResolvedSetOptionsActionProto" (many "option_list" (os.map option)))
  | .add q c => any "AnyResolvedAlterActionProto" "resolved_add_column_action_node" (node "ResolvedAddColumnActionProto" (flag? "is_if_not_exists" q ++ one "column_definition" (column c)))
  | .drop q c => any "AnyResolvedAlterActionProto" "resolved_drop_column_action_node" (node "ResolvedDropColumnActionProto" (flag? "is_if_exists" q ++ str "name" c))
  | .rename q c n => any "AnyResolvedAlterActionProto" "resolved_rename_column_action_node" (node "ResolvedRenameColumnActionProto" (flag? "is_if_exists" q ++ str "name" c ++ str "new_name" n))
  | .addKey q k t => any "AnyResolvedAlterActionProto" "resolved_add_constraint_action_node" (node "ResolvedAddConstraintActionProto"
      (flag? "is_if_not_exists" q ++ one "constraint" (keyOf k) ++ opt "table" (t.map like)))
  | .dropKey q none => any "AnyResolvedAlterActionProto" "resolved_drop_primary_key_action_node" (node "ResolvedDropPrimaryKeyActionProto" (flag? "is_if_exists" q))
  | .dropKey q (some n) => any "AnyResolvedAlterActionProto" "resolved_drop_constraint_action_node" (node "ResolvedDropConstraintActionProto" (flag? "is_if_exists" q ++ str "name" n))
  | a => any "AnyResolvedAlterActionProto" "resolved_alter_column_action_node" (columnAction a)

def alter (a : RawAlter) : Msg := node "ResolvedAlterObjectStmtProto" (texts "name_path" a.1 ++ many "alter_action_list" (a.2.1.map action) ++ flag? "is_if_exists" a.2.2)

/-- What every CREATE has: the name, TEMP or not, OR REPLACE or IF NOT EXISTS. -/
def created (c : Option Unit × List String × String × String) : Msg :=
  node "ResolvedCreateStatementProto" (idle "parent" (empty "ResolvedStatementProto") c.1 ++ texts "name_path" c.2.1 ++ name "create_scope" c.2.2.1 ++ name "create_mode" c.2.2.2)

/-- What every CREATE TABLE has. -/
def tableBase (c : RawCreate) : Msg :=
  node "ResolvedCreateTableStmtBaseProto" (one "parent" (created c.1) ++ many "option_list" (c.2.1.map option) ++ many "column_definition_list" (c.2.2.1.map column) ++ opt "primary_key" (c.2.2.2.1.map primary) ++
    idle "is_value_table" (.bool false) c.2.2.2.2.1 ++ opt "like_table" (c.2.2.2.2.2.1.map like) ++ idle "collation_name" (empty "AnyResolvedExprProto") c.2.2.2.2.2.2)

/-- CREATE TABLE, with the query of AS or without one. -/
def createTable : RawTable → Msg
  | (c, _, p, k, some (o, .inl _, q)) => any "AnyResolvedCreateTableStmtBaseProto" "resolved_create_table_as_select_stmt_base_node" (any "AnyResolvedCreateTableAsSelectStmtBaseProto" "resolved_create_table_as_select_stmt_node"
      (node "ResolvedCreateTableAsSelectStmtProto" (one "parent" (node "ResolvedCreateTableAsSelectStmtBaseProto" (one "parent" (tableBase c) ++ many "partition_by_list" (p.map Kept.msg) ++
        many "cluster_by_list" (k.map Kept.msg) ++ many "output_column_list" (o.map fun o => node "ResolvedOutputColumnProto" (str "name" o.1 ++ one "column" (col o.2))) ++ one "query" (scan R q))))))
  | (_, _, _, _, some (_, .inr _, _)) => node "" []
  | (c, l, p, k, none) => any "AnyResolvedCreateTableStmtBaseProto" "resolved_create_table_stmt_node" (node "ResolvedCreateTableStmtProto"
      (one "parent" (tableBase c) ++ opt "clone_from" (l.1.map (scan R)) ++ opt "copy_from" (l.2.map (scan R)) ++ many "partition_by_list" (p.map Kept.msg) ++ many "cluster_by_list" (k.map Kept.msg)))

/-- CREATE VIEW. The query is said twice, resolved and as the text it was written in. -/
def createView : RawView → Msg
  | (n, os, cs, o, (h, t, sec, vt, rc), q) => node "ResolvedCreateViewBaseProto" (one "parent" (created n) ++
    many "option_list" (os.map option) ++ many "output_column_list" (o.map fun o => node "ResolvedOutputColumnProto" (str "name" o.1 ++ one "column" (col o.2))) ++ flag? "has_explicit_columns" h ++
    one "query" (scan R q) ++ str "sql" t ++ idle "sql_security" (.enum "SQL_SECURITY_UNSPECIFIED") sec ++ idle "is_value_table" (.bool false) vt ++ idle "recursive" (.bool false) rc ++
    many "column_definition_list" (cs.map column))

/-- CREATE TABLE or CREATE VIEW. -/
def createStored : RawTable → Msg
  | (c, _, _, _, some (o, .inr v, q)) => any "AnyResolvedCreateStatementProto" "resolved_create_view_base_node" (any "AnyResolvedCreateViewBaseProto" "resolved_create_view_stmt_node"
      (node "ResolvedCreateViewStmtProto" (one "parent" (createView R (c.1, c.2.1, c.2.2.1, o, v, q)))))
  | c => any "AnyResolvedCreateStatementProto" "resolved_create_table_stmt_base_node" (createTable R c)

/-- CREATE EXTERNAL TABLE. The connection is said by its copy. -/
def createFiles : RawFiles → Msg
  | (n, os, cs, v, l, t, k, p) => node "ResolvedCreateExternalTableStmtProto" (one "parent" (node "ResolvedCreateTableStmtBaseProto" (one "parent" (created n) ++ many "option_list" (os.map option) ++
      many "column_definition_list" (cs.map column) ++ idle "is_value_table" (.bool false) v ++ opt "like_table" (l.map like) ++ idle "collation_name" (empty "AnyResolvedExprProto") t ++
      opt "connection_list" (k.map Kept.msg))) ++
    opt "with_partition_columns" (p.map fun cs => node "ResolvedWithPartitionColumnsProto" (many "column_definition_list" (cs.map column))))

/-- CREATE MODEL. TRANSFORM, the connection and the columns of INPUT and OUTPUT are said by their copies. -/
def createModel : RawModel → Msg
  | (n, os, o, q, a, (t1, t2, t3, t4), r, k, i, u) => node "ResolvedCreateModelStmtProto" (one "parent" (created n) ++ many "option_list" (os.map option) ++
      many "output_column_list" (o.map fun o => node "ResolvedOutputColumnProto" (str "name" o.1 ++ one "column" (col o.2))) ++ opt "query" (q.map (scan R)) ++ many "aliased_query_list" (a.map Kept.msg) ++
      many "transform_input_column_list" (t1.map Kept.msg) ++ many "transform_list" (t2.map Kept.msg) ++ many "transform_output_column_list" (t3.map Kept.msg) ++
      many "transform_analytic_function_group_list" (t4.map Kept.msg) ++ many "input_column_definition_list" (i.map Kept.msg) ++ many "output_column_definition_list" (u.map Kept.msg) ++
      flag? "is_remote" r ++ opt "connection_list" (k.map Kept.msg))

/-- CREATE SCHEMA. -/
def createSchema (c : RawSchema) : Msg :=
  any "AnyResolvedCreateSchemaStmtBaseProto" "resolved_create_schema_stmt_node" (node "ResolvedCreateSchemaStmtProto" (one "parent" (node "ResolvedCreateSchemaStmtBaseProto" (one "parent" (created c.1.1) ++
    many "option_list" (c.1.2.map option))) ++ idle "collation_name" (empty "AnyResolvedExprProto") c.2))

/-- An ALTER that changes the settings of a model, a dataset or a materialized view. -/
def alterAside (a : RawAlter) : AsideKind → Msg
  | .model => any "AnyResolvedAlterObjectStmtProto" "resolved_alter_model_stmt_node" (node "ResolvedAlterModelStmtProto" (one "parent" (alter a)))
  | .schema => any "AnyResolvedAlterObjectStmtProto" "resolved_alter_schema_stmt_node" (node "ResolvedAlterSchemaStmtProto" (one "parent" (alter a)))
  | .cached => any "AnyResolvedAlterObjectStmtProto" "resolved_alter_materialized_view_stmt_node" (node "ResolvedAlterMaterializedViewStmtProto" (one "parent" (alter a)))

/-- CREATE FUNCTION. The signature, the body and the aggregates of the body are said by their copies. -/
def createFunction : RawFunction → Msg
  | (c, x, t, ns, s, a, l, code, as, b, os, i, d, r) => node "ResolvedCreateFunctionStmtProto" (one "parent" (created c) ++ flag? "has_explicit_return_type" x ++ one "return_type" (ty t) ++ texts "argument_name_list" ns ++
      one "signature" s.msg ++ flag? "is_aggregate" a ++ str "language" l ++ str? "code" code ++ many "aggregate_expression_list" (as.map Kept.msg) ++ opt "function_expression" (b.map Kept.msg) ++
      many "option_list" (os.map option) ++ idle "sql_security" (.enum "SQL_SECURITY_UNSPECIFIED") i ++ name? "determinism_level" d ++ idle "is_remote" (.bool false) r)

/-! ## The statements -/

/-- The node of a statement, by its official name, with its message. -/
def rawNode : RawStmt → String × Msg
  | .query s => ("resolved_query_stmt_node", node "ResolvedQueryStmtProto"
      (many "output_column_list" (s.output.map fun o => node "ResolvedOutputColumnProto" (str "name" o.1 ++ one "column" (col o.2))) ++ one "query" (scan R s.scan)))
  | .insert t m c q o r a => ("resolved_insert_stmt_node", node "ResolvedInsertStmtProto" (one "table_scan" (target t) ++ name "insert_mode" m ++ many "insert_column_list" (c.map col) ++ opt "query" (q.map (scan R)) ++
      many "query_output_column_list" (o.map col) ++ many "row_list" (r.map (insertRow R)) ++ names "column_access_list" a))
  | .update t a w i f => ("resolved_update_stmt_node", node "ResolvedUpdateStmtProto" (one "table_scan" (target t) ++ names "column_access_list" a ++ one "where_expr" (expr R w) ++
      many "update_item_list" (i.map (updateItem R)) ++ opt "from_scan" (f.map (scan R))))
  | .delete t a w => ("resolved_delete_stmt_node", node "ResolvedDeleteStmtProto" (one "table_scan" (target t) ++ names "column_access_list" a ++ one "where_expr" (expr R w)))
  | .merge t a s o c => ("resolved_merge_stmt_node", node "ResolvedMergeStmtProto" (one "table_scan" (target t) ++ names "column_access_list" a ++ one "from_scan" (scan R s) ++ one "merge_expr" (expr R o) ++
      many "when_clause_list" (c.map (clause R))))
  | .truncate t => ("resolved_truncate_stmt_node", node "ResolvedTruncateStmtProto" (one "table_scan" (target t)))
  | .create c => ("resolved_create_statement_node", createStored R c)
  | .unstored (.files c) => ("resolved_create_statement_node", any "AnyResolvedCreateStatementProto" "resolved_create_table_stmt_base_node"
      (any "AnyResolvedCreateTableStmtBaseProto" "resolved_create_external_table_stmt_node" (createFiles c)))
  | .unstored (.model c) => ("resolved_create_statement_node", any "AnyResolvedCreateStatementProto" "resolved_create_model_stmt_node" (createModel R c))
  | .index (.create k) => ("resolved_create_statement_node", any "AnyResolvedCreateStatementProto" "resolved_create_index_stmt_node" k.msg)
  | .index (.alter k) => ("resolved_alter_object_stmt_node", any "AnyResolvedAlterObjectStmtProto" "resolved_alter_index_stmt_node" k.msg)
  | .index (.drop k) => ("resolved_drop_index_stmt_node", k.msg)
  | .aside (.schema c) => ("resolved_create_statement_node", any "AnyResolvedCreateStatementProto" "resolved_create_schema_stmt_base_node" (createSchema c))
  | .aside (.alter k a) => ("resolved_alter_object_stmt_node", alterAside a k)
  | .aside (.model (p, k, os)) => ("resolved_export_model_stmt_node", node "ResolvedExportModelStmtProto" (texts "model_name_path" p ++ opt "connection_list" (k.map Kept.msg) ++ many "option_list" (os.map option)))
  | .aside (.data (k, os, o, u, q)) => ("resolved_export_data_stmt_node", node "ResolvedExportDataStmtProto" (opt "connection_list" (k.map Kept.msg) ++ many "option_list" (os.map option) ++
      many "output_column_list" (o.map fun o => node "ResolvedOutputColumnProto" (str "name" o.1 ++ one "column" (col o.2))) ++ idle "is_value_table" (.bool false) u ++ one "query" (scan R q)))
  | .function f => ("resolved_create_statement_node", any "AnyResolvedCreateStatementProto" "resolved_create_function_stmt_node" (createFunction f))
  | .drop o q p m => ("resolved_drop_stmt_node", node "ResolvedDropStmtProto" (str "object_type" o ++ flag? "is_if_exists" q ++ texts "name_path" p ++ idle "drop_mode" (.enum "DROP_MODE_UNSPECIFIED") m))
  | .assert e d => ("resolved_assert_stmt_node", node "ResolvedAssertStmtProto" (one "expression" (expr R e) ++ str? "description" d))
  | .access r g => ("resolved_grant_or_revoke_stmt_node", if r then any "AnyResolvedGrantOrRevokeStmtProto" "resolved_revoke_stmt_node" (node "ResolvedRevokeStmtProto" (one "parent" (grant g)))
      else any "AnyResolvedGrantOrRevokeStmtProto" "resolved_grant_stmt_node" (node "ResolvedGrantStmtProto" (one "parent" (grant g))))
  | .alter v a => ("resolved_alter_object_stmt_node", if v then any "AnyResolvedAlterObjectStmtProto" "resolved_alter_view_stmt_node" (node "ResolvedAlterViewStmtProto" (one "parent" (alter a)))
      else any "AnyResolvedAlterObjectStmtProto" "resolved_alter_table_stmt_node" (node "ResolvedAlterTableStmtProto" (one "parent" (alter a))))
  | .options p o q => ("resolved_alter_table_set_options_stmt_node", node "ResolvedAlterTableSetOptionsStmtProto" (texts "name_path" p ++ many "option_list" (o.map option) ++ flag? "is_if_exists" q))

/-- 意味: スクリプトの文 `s` を言う、解析器の答え。書き方 `R` は、もとに戻す。 -/
def raw (s : RawStmt) : Msg := node "local_service.AnalyzeResponse" (one "resolved_statement" (any "AnyResolvedStatementProto" (rawNode R s).1 (rawNode R s).2))

end Say

/-! ## The rules say it -/

open Say

section
variable {t f : String}

theorem fIdle_says {v : Val} {nd p} : (fIdle t f v nd p).Says (Say.idle f v) :=
  (FRule.says_write _).of fun b => by rcases b with _ | ⟨⟩ <;> rfl
theorem fTexts_says {nd} : (fTexts t f nd).Says (Say.texts f) :=
  (FRule.says_write _).of fun b => by cases b <;> simp [fTexts, FRule.andThen, fMany, Rule.list, vStr, Say.texts]
theorem fEnums_says {nd} : (fEnums t f nd).Says (Say.names f) :=
  (FRule.says_write _).of fun b => by cases b <;> simp [fEnums, FRule.andThen, fMany, Rule.list, vEnum, Say.names]
theorem fInts_says {nd} : (fInts t f nd).Says (Say.ints f) :=
  (FRule.says_write _).of fun b => by cases b <;> simp [fInts, FRule.andThen, fMany, Rule.list, vInt, Say.ints]
theorem fFlag?_says {nd} : ((fOpt t f nd).andThen (Rule.opt (vBool t f))).Says (Say.flag? f) := (FRule.says_write _).of fun b => by cases b <;> rfl
theorem fStr?_says {nd} : ((fOpt t f nd).andThen (Rule.opt (vStr t f))).Says (Say.str? f) := (FRule.says_write _).of fun b => by cases b <;> rfl
theorem fName?_says {nd} : ((fOpt t f nd).andThen (Rule.opt (vEnum t f))).Says (Say.name? f) := (FRule.says_write _).of fun b => by cases b <;> rfl
end

theorem keepAll_says : keepAll.Says Kept.msg := keepAll.sound

theorem optionRule_says : optionRule.Says Say.option :=
  (message_says (and_says fIdle_says (and_says fStr_says (and_says (fMsg_says keepAll_says) fIdle_says)))).of fun _ => by simp [Say.option, List.append_assoc]

theorem parametersRule_says : parametersRule.Says Say.parameters := typeNumbersRule_says

theorem noteRule_says : noteRule.Says Say.note :=
  (message_says (and_says fFlag?_says (and_says (fMsgs_says optionRule_says) (and_says (fMsgs_says keepAll_says) (fMsg?_says parametersRule_says))))).of fun _ => by simp [Say.note, List.append_assoc]

theorem grantRule_says : grantRule.Says Say.grant :=
  (message_says (and_says (fMsgs_says (message_says fStr_says)) (and_says fTexts_says (and_says fTexts_says (fMsgs_says keepAll_says))))).of fun _ => by simp [Say.grant, List.append_assoc]

theorem likeRule_says : likeRule.Says Say.like := (message_says (and_says fStr?_says (and_says fNum_says fStr?_says))).of fun _ => by simp [Say.like, List.append_assoc]

theorem primaryRule_says : primaryRule.Says Say.primary :=
  (message_says (and_says fInts_says (and_says (fMsgs_says optionRule_says) (and_says fFlag?_says (and_says fStr?_says fTexts_says))))).of fun _ => by simp [Say.primary, List.append_assoc]

theorem keyRule_says : keyRule.Says Say.keyOf := choice_says fun a ha x b hp _ => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · obtain ⟨⟨p, o, u, n, c⟩, rfl, e⟩ := arm_says primaryRule_says hp; rw [e]; rfl
  · obtain ⟨⟨n, p, t, q, ⟨r1, r2, r3⟩, u, o, c⟩, rfl, e⟩ := arm_says (message_says (and_says fStr?_says (and_says fInts_says (and_says (fMsg_says likeRule_says) (and_says fInts_says
      (and_says (and_says fName?_says (and_says fName?_says fName?_says)) (and_says fFlag?_says (and_says (fMsgs_says optionRule_says) fTexts_says)))))))) hp
    rw [e]; simp [Say.keyOf, arm, List.append_assoc]

theorem createdRule_says : (message "ResolvedCreateStatementProto" (fIdle _ "parent" (emptyMsg "ResolvedStatementProto") ** fTexts _ "name_path" ** fEnum _ "create_scope" ** fEnum _ "create_mode")).Says Say.created :=
  (message_says (and_says fIdle_says (and_says fTexts_says (and_says fEnum_says fEnum_says)))).of fun _ => by simp [Say.created, List.append_assoc, Say.empty, node, emptyMsg]

theorem functionRule_says : functionRule.Says Say.createFunction :=
  (message_says (and_says (fMsg_says createdRule_says) (and_says fFlag?_says (and_says (fMsg_says ty_says) (and_says fTexts_says (and_says (fMsg_says keepAll_says) (and_says fFlag?_says (and_says fStr_says
    (and_says fStr?_says (and_says (fMsgs_says keepAll_says) (and_says (fMsg?_says keepAll_says) (and_says (fMsgs_says optionRule_says) (and_says fIdle_says (and_says fName?_says fIdle_says)))))))))))))).of
      fun _ => by simp [Say.createFunction, List.append_assoc]

theorem accessRule_says {R : List Rewrite} : accessRule.Says fun g => (Say.rawNode R (.access g.1 g.2)).2 := choice_says fun a ha x b hp _ => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> (obtain ⟨g, rfl, e⟩ := arm_says (message_says (fMsg_says grantRule_says)) hp; rw [e]; rfl)

theorem tableRule_says : tableRule.Says Say.target := by
  refine (message_says (and_says (fMsg_says headRule_says) (and_says (fMsg_says (s := Say.tableRef) ?_) (and_says fNats_says (and_says fText_says (and_says fOnly_says fOnly_says)))))).of
    fun _ => by simp [Say.target, List.append_assoc]
  refine build_says (s' := Say.tableRef) (build_says (s' := fun m : String × Int => node "TableRefProto" (str "name" m.1 ++ number "serialization_id" m.2 ++ str "full_name" m.1))
    (message_says (and_says fStr_says (and_says fNum_says fStr_says))) fun ⟨n, i, f⟩ b h => ?_) fun ⟨n, i⟩ b h => ?_
  · dsimp only at h
    split at h
    · rename_i hc; cases h; simp [hc]
    · cases h
  · dsimp only at h
    split at h
    · rename_i hc; cases h; simp [hc, Say.tableRef, number]
    · cases h

section
variable {R : List Rewrite} {e : Rule Msg Expr} {s : Rule Msg Scan}

theorem wordOr_says (he : e.Says (Say.expr R)) : (wordOr e).Says fun v => match v with
    | .inl t => Say.any "AnyResolvedExprProto" "resolved_dmldefault_node" (node "ResolvedDMLDefaultProto" (one "parent" (exprOf t)))
    | .inr e => Say.expr R e := fun m v h => by
  dsimp only [wordOr] at h
  split at h
  · obtain ⟨t, h1, rfl⟩ := map_ok.1 h
    have hs : defaultWord.Says fun t => Say.any "AnyResolvedExprProto" "resolved_dmldefault_node" (node "ResolvedDMLDefaultProto" (one "parent" (exprOf t))) := oneArm_says (message_says (fMsg_says exprBase_says))
    have hs := hs m t h1
    rw [Plain.eq t] at hs; rw [Plain.eq (Sum.inl t : RawValue)]; exact hs
  · obtain ⟨y, h1, rfl⟩ := map_ok.1 h
    have hs := he m y h1
    rw [Plain.eq y] at hs; rw [Plain.eq (Sum.inr y : RawValue)]; exact hs

theorem dmlValue_says (he : e.Says (Say.expr R)) : (dmlValue e).Says (Say.dmlValue R) := (message_says (fMsg_says (wordOr_says he))).of fun _ => rfl
theorem rowRule_says (he : e.Says (Say.expr R)) : (rowRule e).Says (Say.insertRow R) := message_says (fMsgs_says (dmlValue_says he))
theorem updateItem_says (he : e.Says (Say.expr R)) : (updateItem e).Says (Say.updateItem R) := message_says (and_says (fMsg_says he) (fMsg_says (dmlValue_says he)))

theorem clauseRule_says (he : e.Says (Say.expr R)) : (clauseRule e).Says (Say.clause R) :=
  (message_says (and_says fEnum_says (and_says (fMsg?_says he) (and_says fEnum_says (and_says (fMsgs_says colRule_says) (and_says (fMsg?_says (rowRule_says he)) (fMsgs_says (updateItem_says he)))))))).of
    fun _ => by simp [Say.clause, List.append_assoc]

theorem defaultRule_says : (defaultRule e).Says fun d => d.1.msg := (defaultRule e).sound

theorem columnRule_says : (columnRule e).Says Say.column :=
  (message_says (and_says fStr_says (and_says (fMsg_says ty_says) (and_says (fMsg?_says noteRule_says) (and_says fIdle_says (and_says (fMsg_says colRule_says) (fMsg?_says defaultRule_says))))))).of
    fun _ => by simp [Say.column, List.append_assoc]

theorem columnParent_says : columnParent.Says fun c => node "ResolvedAlterColumnActionProto" (Say.flag? "is_if_exists" c.1 ++ Say.str "column" c.2) := message_says (and_says fFlag?_says fStr_says)

theorem columnActionRule_says : (columnActionRule e).Says Say.columnAction := choice_says fun a ha x b hp _ => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨⟨⟨q, c⟩, os⟩, rfl, e⟩ := arm_says (message_says (and_says (fMsg_says columnParent_says) (fMsgs_says optionRule_says))) hp; rw [e]; rfl
  · obtain ⟨⟨q, c⟩, rfl, e⟩ := arm_says (message_says (fMsg_says columnParent_says)) hp; rw [e]; rfl
  · obtain ⟨⟨⟨q, c⟩, t, p, n⟩, rfl, e⟩ := arm_says (message_says (and_says (fMsg_says columnParent_says) (and_says (fMsg_says ty_says) (and_says (fMsg?_says parametersRule_says)
      (fMsg?_says (message_says (and_says fFlag?_says (fMsg?_says parametersRule_says)))))))) hp
    rw [e]; simp [Say.columnAction, ofColumn, arm, List.append_assoc]
  · obtain ⟨⟨⟨q, c⟩, d⟩, rfl, e⟩ := arm_says (message_says (and_says (fMsg_says columnParent_says) (fMsg_says defaultRule_says))) hp; rw [e]; rfl
  · obtain ⟨⟨q, c⟩, rfl, e⟩ := arm_says (message_says (fMsg_says columnParent_says)) hp; rw [e]; rfl

theorem actionRule_says : (actionRule e).Says Say.action := choice_says fun a ha x b hp tg => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨os, rfl, e⟩ := arm_says (message_says (fMsgs_says optionRule_says)) hp; rw [e]; rfl
  · obtain ⟨⟨q, c⟩, rfl, e⟩ := arm_says (message_says (and_says fFlag?_says (fMsg_says columnRule_says))) hp; rw [e]; rfl
  · obtain ⟨⟨q, c⟩, rfl, e⟩ := arm_says (message_says (and_says fFlag?_says fStr_says)) hp; rw [e]; rfl
  · obtain ⟨⟨q, c, n⟩, rfl, e⟩ := arm_says (message_says (and_says fFlag?_says (and_says fStr_says fStr_says))) hp; rw [e]; simp [Say.action, arm, List.append_assoc]
  · obtain ⟨⟨q, k, t⟩, rfl, e⟩ := arm_says (message_says (and_says fFlag?_says (and_says (fMsg_says keyRule_says) (fMsg?_says likeRule_says)))) hp; rw [e]; simp [Say.action, arm, List.append_assoc]
  · obtain ⟨q, rfl, e⟩ := arm_says (message_says fFlag?_says) hp; rw [e]; rfl
  · obtain ⟨⟨q, n⟩, rfl, e⟩ := arm_says (message_says (and_says fFlag?_says fStr_says)) hp; rw [e]; rfl
  · have h : (columnActionRule e).parse x = .ok b := hp
    have ht : Say.action b = Say.any "AnyResolvedAlterActionProto" "resolved_alter_column_action_node" (Say.columnAction b) := by
      cases b with
      | dropKey q n => cases n <;> exact absurd tg (by simp [actionTag])
      | columnOptions | retype | dropRequired | setDefault | dropDefault => rfl
      | options | add | drop | rename | addKey => exact absurd tg (by simp [actionTag])
    rw [ht, columnActionRule_says x b h, Plain.eq b]

theorem alterRule_says : (alterRule e).Says Say.alter := (message_says (and_says fTexts_says (and_says (fMsgs_says actionRule_says) fFlag?_says))).of fun _ => by simp [Say.alter, List.append_assoc]

/-- What ALTER statements say, in the three kinds `alterObject` tells apart. -/
def Say.anyAlter (R : List Rewrite) : (Bool × RawAlter) ⊕ Kept ⊕ AsideKind × RawAlter → Msg
  | .inl a => (Say.rawNode R (.alter a.1 a.2)).2
  | .inr (.inl k) => (Say.rawNode R (.index (.alter k))).2
  | .inr (.inr a) => (Say.rawNode R (.aside (.alter a.1 a.2))).2

theorem alterObject_says : (alterObject e).Says (Say.anyAlter R) := choice_says fun a ha x b hp _ => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨g, rfl, e⟩ := arm_says (message_says (fMsg_says alterRule_says)) hp; rw [e]; rfl
  · obtain ⟨g, rfl, e⟩ := arm_says (message_says (fMsg_says alterRule_says)) hp; rw [e]; rfl
  · obtain ⟨g, rfl, e⟩ := arm_says (keep_says : alterIndexRule.Says Kept.msg) hp; rw [e]; rfl
  all_goals (obtain ⟨g, rfl, e⟩ := arm_says (message_says (fMsg_says alterRule_says)) hp; rw [e]; rfl)

theorem createRule_says : (createRule e).Says Say.tableBase :=
  (message_says (and_says (fMsg_says createdRule_says) (and_says (fMsgs_says optionRule_says) (and_says (fMsgs_says columnRule_says) (and_says (fMsg?_says primaryRule_says) (and_says fIdle_says
    (and_says (fMsg?_says likeRule_says) fIdle_says))))))).of fun _ => by simp [Say.tableBase, List.append_assoc, Say.empty, node, emptyMsg]

theorem outColumns_says : (message "ResolvedOutputColumnProto" (fStr _ "name" ** fMsg _ "column" colRule)).Says fun o : String × Col => node "ResolvedOutputColumnProto" (str "name" o.1 ++ one "column" (col o.2)) :=
  message_says (and_says fStr_says (fMsg_says colRule_says))

theorem createEmpty_says (hs : s.Says (Say.scan R)) : (createEmpty e s).Says fun c => node "ResolvedCreateTableStmtProto" (one "parent" (Say.tableBase c.1) ++ opt "clone_from" (c.2.1.1.map (Say.scan R)) ++
    opt "copy_from" (c.2.1.2.map (Say.scan R)) ++ many "partition_by_list" (c.2.2.1.map Kept.msg) ++ many "cluster_by_list" (c.2.2.2.1.map Kept.msg)) :=
  build_says (message_says (and_says (fMsg_says createRule_says) (and_says (fMsg?_says hs) (and_says (fMsg?_says hs) (and_says (fMsgs_says keepAll_says) (fMsgs_says keepAll_says))))))
    fun ⟨c, l, o, p, k⟩ b h => by cases h; simp [List.append_assoc]

/-- What CREATE statements say, in the three kinds `createStatement` tells apart. -/
def Say.anyCreate (R : List Rewrite) : (RawTable ⊕ RawObject) ⊕ RawFunction ⊕ Kept ⊕ RawSchema → Msg
  | .inl (.inl c) => (Say.rawNode R (.create c)).2
  | .inl (.inr o) => (Say.rawNode R (.unstored o)).2
  | .inr (.inl f) => (Say.rawNode R (.function f)).2
  | .inr (.inr (.inl k)) => (Say.rawNode R (.index (.create k))).2
  | .inr (.inr (.inr c)) => (Say.rawNode R (.aside (.schema c))).2

/-- The answer for the query of AS. -/
def Say.asQuery (R : List Rewrite) (c : RawStored) : Msg :=
  let q := c.2.2.2.2.getD ([], none, default)
  node "ResolvedCreateTableAsSelectStmtProto" (one "parent" (node "ResolvedCreateTableAsSelectStmtBaseProto" (one "parent" (tableBase c.1) ++ many "partition_by_list" (c.2.2.1.map Kept.msg) ++
    many "cluster_by_list" (c.2.2.2.1.map Kept.msg) ++ many "output_column_list" (q.1.map fun o => node "ResolvedOutputColumnProto" (str "name" o.1 ++ one "column" (col o.2))) ++ one "query" (Say.scan R q.2.2))))

theorem createAs_says (hs : s.Says (Say.scan R)) : (createStatement.createAs e s).Says (Say.asQuery R) := by
  refine message_says (fMsg_says (build_says (message_says (and_says (fMsg_says createRule_says) (and_says (fMsgs_says keepAll_says) (and_says (fMsgs_says keepAll_says) (and_says (fMsgs_says outColumns_says)
    (fMsg_says hs)))))) fun ⟨c, p, k, o, q⟩ b h => ?_))
  cases h; simp [List.append_assoc]

theorem filesRule_says : (filesRule e).Says Say.createFiles :=
  build_says (message_says (and_says (fMsg_says (message_says (and_says (fMsg_says createdRule_says) (and_says (fMsgs_says optionRule_says) (and_says (fMsgs_says columnRule_says) (and_says fIdle_says
    (and_says (fMsg?_says likeRule_says) (and_says fIdle_says (fMsg?_says keepAll_says))))))))) (fMsg?_says (message_says (fMsgs_says columnRule_says)))))
    fun ⟨⟨n, o, c, v, l, t, k⟩, p⟩ b h => by cases h; simp [Say.createFiles, List.append_assoc, Say.empty, node, emptyMsg]

theorem createTable_says (hs : s.Says (Say.scan R)) : (createStatement.createTable e s).Says fun c => match c with
    | .inl c => Say.createTable R c.table
    | .inr f => Say.any "AnyResolvedCreateTableStmtBaseProto" "resolved_create_external_table_stmt_node" (Say.createFiles f) := choice_says fun a ha x b hp tg => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · obtain ⟨⟨c, l, p, k, q⟩, rfl, e⟩ := arm_says (createEmpty_says hs) hp
    cases q with
    | none => rw [e]; rfl
    | some q => exact absurd tg (by simp [arm])
  · obtain ⟨⟨c, l, p, k, q⟩, rfl, e⟩ := arm_says (oneArm_says (nd := by decide) (createAs_says hs)) hp
    cases q with
    | none => exact absurd tg (by simp [arm])
    | some q => rw [e]; rfl
  · obtain ⟨c, rfl, e⟩ := arm_says filesRule_says hp; rw [e]; rfl

theorem viewRule_says (hs : s.Says (Say.scan R)) : (viewRule e s).Says (Say.createView R) :=
  build_says (message_says (and_says (fMsg_says createdRule_says) (and_says (fMsgs_says optionRule_says) (and_says (fMsgs_says outColumns_says) (and_says fFlag?_says
    (and_says (fMsg_says hs) (and_says fStr_says (and_says fIdle_says (and_says fIdle_says (and_says fIdle_says (fMsgs_says columnRule_says)))))))))))
    fun ⟨p, o, out, w, q, t, sec, vt, rc, c⟩ b h => by cases h; simp [Say.createView, List.append_assoc]

theorem modelRule_says (hs : s.Says (Say.scan R)) : (modelRule s).Says (Say.createModel R) :=
  build_says (message_says (and_says (fMsg_says createdRule_says) (and_says (fMsgs_says optionRule_says) (and_says (fMsgs_says outColumns_says) (and_says (fMsg?_says hs) (and_says (fMsgs_says keepAll_says)
    (and_says (and_says (fMsgs_says keepAll_says) (and_says (fMsgs_says keepAll_says) (and_says (fMsgs_says keepAll_says) (fMsgs_says keepAll_says)))) (and_says (fMsgs_says keepAll_says)
      (and_says (fMsgs_says keepAll_says) (and_says fFlag?_says (fMsg?_says keepAll_says)))))))))))
    fun ⟨n, o, c, q, a, ⟨t1, t2, t3, t4⟩, i, u, r, k⟩ b h => by cases h; simp [Say.createModel, List.append_assoc]

theorem schemaRule_says : schemaRule.Says Say.createSchema :=
  (oneArm_says (message_says (and_says (fMsg_says (message_says (and_says (fMsg_says createdRule_says) (fMsgs_says optionRule_says)))) fIdle_says))).of
    fun _ => by simp [Say.createSchema, Say.empty, node, emptyMsg]

theorem createStatement_says (hs : s.Says (Say.scan R)) : (createStatement e s).Says (Say.anyCreate R) :=
  choice_says fun a ha x b hp _ => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨c, rfl, e⟩ := arm_says (createTable_says hs) hp
    rw [e]
    rcases c with ⟨c, l, p, k, _ | ⟨o, u, q⟩⟩ | c <;> rfl
  · obtain ⟨c, rfl, e⟩ := arm_says (oneArm_says (message_says (fMsg_says (viewRule_says hs)))) hp; rw [e]; rfl
  · obtain ⟨c, rfl, e⟩ := arm_says (modelRule_says hs) hp; rw [e]; rfl
  · obtain ⟨c, rfl, e⟩ := arm_says functionRule_says hp; rw [e]; rfl
  · obtain ⟨c, rfl, e⟩ := arm_says (keep_says : createIndexRule.Says Kept.msg) hp; rw [e]; rfl
  · obtain ⟨c, rfl, e⟩ := arm_says schemaRule_says hp; rw [e]; rfl

theorem againExprRule_says (hR : ∀ r, r ∈ R) (he : e.Says (Say.expr R)) (v : Option (Fn → Bool)) : (e.comp (againExprRule v)).Says (Say.expr R) := by
  cases v with
  | none => exact iso_says (hb := fun _ => rfl) he fun _ => rfl
  | some _ =>
    exact build_says (hb := fun a _ h => by cases h; exact Expr.original_again a []) he fun a _ h => by cases h; exact (congrArg (·.1) (Expr.view_again hR a [])).symm

set_option maxHeartbeats 1000000 in
/-- 題名: スクリプトの文の答えは、読み取った写しを、公式の名前で言うものである

**No statement is read from another part of the answer than the one with its official name**: the table a MERGE changes and the one it reads, the target and the value of an assignment, the columns of a foreign key and those they refer to. Only
what `leftOut` names is not compared; the caller drops it before the reading.

変数:
* `R` — もとに戻す書き方。すべてを含む
* `env` — 読み取りが木の外に尋ねること -/
theorem rawRule_says (hR : ∀ r, r ∈ R) (env : Env) : (rawRule env).Says (Say.raw R) := by
  have h := rules_says hR env Proto.maxDepth
  unfold rawRule
  generalize rules env Proto.maxDepth = r at h ⊢
  obtain ⟨e₀, s₀⟩ := r
  have he := againExprRule_says hR h.1 env.varies
  have hs := againScanRule_says hR h.2 env.varies
  dsimp only
  generalize e₀.comp (againExprRule env.varies) = e at he ⊢
  generalize s₀.comp (againScanRule env.varies) = s at hs ⊢
  refine message_says (fMsg_says (choice_says (say := fun c => Say.any "AnyResolvedStatementProto" (rawNode R c).1 (rawNode R c).2) fun a ha x b hp _ => ?_))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨⟨o, u, q⟩, rfl, e⟩ := arm_says (message_says (and_says (fMsgs_says outColumns_says) (and_says fOnly_says (fMsg_says hs)))) hp; rw [e]; rfl
  · obtain ⟨⟨t, m, c, q, o, r, a⟩, rfl, e⟩ := arm_says (message_says (and_says (fMsg_says tableRule_says) (and_says fEnum_says (and_says (fMsgs_says colRule_says) (and_says (fMsg?_says hs)
      (and_says (fMsgs_says colRule_says) (and_says (fMsgs_says (rowRule_says he)) fEnums_says))))))) hp
    rw [e]; simp [rawNode, arm, List.append_assoc]
  · obtain ⟨⟨t, a, w, i, f⟩, rfl, e⟩ := arm_says (message_says (and_says (fMsg_says tableRule_says) (and_says fEnums_says (and_says (fMsg_says he) (and_says (fMsgs_says (updateItem_says he)) (fMsg?_says hs)))))) hp
    rw [e]; simp [rawNode, arm, List.append_assoc]
  · obtain ⟨⟨t, a, w⟩, rfl, e⟩ := arm_says (message_says (and_says (fMsg_says tableRule_says) (and_says fEnums_says (fMsg_says he)))) hp
    rw [e]; simp [rawNode, arm, List.append_assoc]
  · obtain ⟨⟨t, a, q, o, c⟩, rfl, e⟩ := arm_says (message_says (and_says (fMsg_says tableRule_says) (and_says fEnums_says (and_says (fMsg_says hs) (and_says (fMsg_says he) (fMsgs_says (clauseRule_says he))))))) hp
    rw [e]; simp [rawNode, arm, List.append_assoc]
  · obtain ⟨t, rfl, e⟩ := arm_says (message_says (fMsg_says tableRule_says)) hp; rw [e]; rfl
  · obtain ⟨c, rfl, e⟩ := arm_says (createStatement_says hs) hp; rw [e]; rcases c with (c | c | c) | c | c | c <;> rfl
  · obtain ⟨⟨o, q, p, m⟩, rfl, e⟩ := arm_says (message_says (and_says fStr_says (and_says fFlag?_says (and_says fTexts_says fIdle_says)))) hp
    rw [e]; simp [rawNode, arm, List.append_assoc]
  · obtain ⟨⟨y, d⟩, rfl, e⟩ := arm_says (message_says (and_says (fMsg_says he) fStr?_says)) hp; rw [e]; rfl
  · obtain ⟨⟨r, g⟩, rfl, e⟩ := arm_says (accessRule_says (R := R)) hp; rw [e]; rfl
  · obtain ⟨c, rfl, e⟩ := arm_says (alterObject_says (R := R)) hp; rw [e]; rcases c with c | c | c <;> rfl
  · obtain ⟨⟨p, k, o⟩, rfl, e⟩ := arm_says (message_says (and_says fTexts_says (and_says (fMsg?_says keepAll_says) (fMsgs_says optionRule_says)))) hp
    rw [e]; simp [rawNode, arm, List.append_assoc]
  · obtain ⟨⟨k, o, c, u, q⟩, rfl, e⟩ := arm_says (message_says (and_says (fMsg?_says keepAll_says) (and_says (fMsgs_says optionRule_says) (and_says (fMsgs_says outColumns_says) (and_says fIdle_says (fMsg_says hs)))))) hp
    rw [e]; simp [rawNode, arm, List.append_assoc]
  · obtain ⟨k, rfl, e⟩ := arm_says (keep_says : dropIndexRule.Says Kept.msg) hp; rw [e]; rfl
  · obtain ⟨⟨p, o, q⟩, rfl, e⟩ := arm_says (message_says (and_says fTexts_says (and_says (fMsgs_says optionRule_says) fFlag?_says))) hp
    rw [e]; simp [rawNode, arm, List.append_assoc]

end

/-- 題名: 読めたスクリプトの文は、解析器の答えが公式の名前で言うものの写しである

**The answer, after what the reader writes into it, says the statement that was read.** Written into it before the reading, and not said here by a relation of its own: the bodies of functions in place of their calls, the tables of
the variables in place of the variables, the default time zone (`Item.readAs`, `Scope.readable`, `Scope.placed`).

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `r` — 読んだ文
* `joined` — ソースの行に値を足す変数のテーブル -/
theorem raw_says {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : RawStmt} {joined : List (Col × String)} (h : it.raw env s m = .ok (r, joined)) :
    eraseMsg (s.readable it.kind.assigns it.kind.takesFields (unplaced (s.placed it.sql m))).1 = Say.raw leftOut.rewrites r := by
  obtain ⟨r', h1, h2⟩ := map_ok.1 (withReasons_ok.1 h).2
  cases h2
  have := rawRule_says leftOut_rewrites (it.readAs env s m) _ _ h1
  rwa [Plain.eq r] at this

end Flowtract.GoogleSql.Tree
