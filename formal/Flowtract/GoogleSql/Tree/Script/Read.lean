import Flowtract.GoogleSql.Tree.Read
import Flowtract.GoogleSql.Tree.Script.Items
import Flowtract.GoogleSql.Analyzer.Request
import Flowtract.GoogleSql.Tree.Script.Nodes

/-!
# Flowtract.GoogleSql.Tree.Script.Read — reading the statements of a script

`Script.Item.read` turns the analyzer's answer for one statement into `Command`s. It works in three steps.

1. **A variable is a table.** The analyzer is told the variables as constants without a value (`Scope.extend`) and answers a
   `ResolvedConstant` where one is read. This is replaced by a scalar subquery over the variable's table, which has one row and one
   column. In the condition of a MERGE and of an UPDATE with FROM, where a subquery has no conversion, the variable's table is
   joined to the source instead; it has exactly one row, so that the rows of the source stay what they are.
2. **The answer is read by rules** (`rawRule`), as that of a query: every field is read or refused, and what was read can be written
   back (`raw_written`). So nothing is dropped silently.
3. **The raw statement becomes a `Command`** (`RawStmt.commands`): a new row gets one expression for every column of the table.

What is read and not used, with the reason:

* `column_access_list`, the alias of the target — how the statement came to its columns; the expressions say it again.
* `partition_by_list`, `cluster_by_list` — how the rows are stored, not which rows there are.
* the options of a new table in `harmlessOptions`; another option is refused, in particular the expiry of partitions.
  `expiration_timestamp` is accepted for a table that is not the target, if it is a number of hours after the current time: dbt writes
  it for its intermediate tables. That the script ends before that time is a **premise** outside the model.
* `description` of an ASSERT — the text of the error.

Refused: DEFAULT as a value, an INSERT that leaves out columns of a table the script did not make (the default value of a column
is not known), the UPDATE of a field of a STRUCT, nested changes of arrays, THEN RETURN, ON CONFLICT, ASSERT_ROWS_MODIFIED,
generated columns, constraints, LIKE, CLONE, COPY, a length or precision on a type other than STRING and BYTES or below the top
level, and `SET (a, b) = e` where `e` can be a NULL STRUCT: the documents do not say what then happens.
-/

namespace Flowtract.GoogleSql.Tree

open Proto (Msg Val)

/-! ## What is visible -/

/-- 意味: 文が書いてよいテーブルの、列と制限。`made` は、スクリプトの中で作られたこと。 -/
structure ScopeTable where
  name : String
  cols : List (String × Ty)
  limits : List Limit := []
  made : Bool := false

/-- 意味: 変数。`name` は書かれた名前、`table` は、値を持つ 1 行 1 列のテーブルの名前。 -/
structure ScopeVar where
  name : String
  type : Ty
  table : String

/-- **What a statement of a script sees.**

意味: 文の前に見えるもの。

* `target` — パイプラインのテーブルの名前
* `tables` — いま有る、文が書いてよいテーブル。最初は、対象が既にあるときの対象だけ
* `dropped` — スクリプトが消したテーブル
* `vars` — いまのジョブの変数
* `job` — ジョブの番号。変数のテーブルの名前を、ジョブごとに違うものにする -/
structure Scope where
  target : String
  tables : List ScopeTable := []
  dropped : List String := []
  vars : List ScopeVar := []
  job : Nat := 0

/-- 意味: 最初の文の前に見えるもの。`existing` は、対象のテーブルが既にあるときの、宣言の順の列と、列ごとの制限。 -/
def Scope.start (target : String) (existing : Option (List (String × Ty) × List Limit)) : Scope :=
  { target, tables := (existing.map fun x => ⟨target, x.1, x.2, false⟩).toList }

/-- 意味: 次のジョブの前に見えるもの。変数はジョブとともに終わり、テーブルは残る。 -/
def Scope.nextJob (s : Scope) : Scope := { s with vars := [], job := s.job + 1 }

def Scope.table? (s : Scope) (n : String) : Option ScopeTable := s.tables.find? (·.name == n)

def Scope.var? (s : Scope) (n : String) : Option ScopeVar := s.vars.find? fun v => variableKey v.name == variableKey n

/-- 意味: 変数のテーブルの名前。`@` で始まり、テーブルの名前とは重ならない。 -/
def Scope.varTable (s : Scope) (n : String) : String := "@" ++ toString s.job ++ ":" ++ variableKey n

/-- 意味: テーブルが作られた後に見えるもの。 -/
def Scope.withTable (s : Scope) (t : ScopeTable) : Scope :=
  { s with tables := t :: s.tables.filter (·.name != t.name), dropped := s.dropped.filter (· != t.name) }

/-- 意味: テーブルが消された後に見えるもの。 -/
def Scope.without (s : Scope) (n : String) : Scope :=
  { s with tables := s.tables.filter (·.name != n), dropped := n :: s.dropped }

/-- 意味: `Script.nodes` に渡す、スクリプトの前に分かっていること。`base` は、対象の前の内容を持つテーブルの名前。`existing` は、対象が
既にあるかどうか。 -/
def Scope.names (s : Scope) (base : String) : Names :=
  match s.table? s.target with
  | some t => { cur := [(s.target, base)], has := [(s.target, true)], types := [(s.target, t.cols.filterMap (·.2.sql?))], used := [base] }
  | none => { has := [(s.target, false)] }

/-! ## The request -/

/-- 意味: 要求が許す文の種類。 -/
def scriptKinds : List String :=
  ["RESOLVED_QUERY_STMT", "RESOLVED_INSERT_STMT", "RESOLVED_UPDATE_STMT", "RESOLVED_DELETE_STMT", "RESOLVED_MERGE_STMT", "RESOLVED_TRUNCATE_STMT",
    "RESOLVED_CREATE_TABLE_STMT", "RESOLVED_CREATE_TABLE_AS_SELECT_STMT", "RESOLVED_DROP_STMT", "RESOLVED_ASSERT_STMT"]

/-- 意味: スクリプトの文を解析するときの設定。許す文の種類だけが違う。 -/
def scriptSettings (s : Analyzer.Settings) : Analyzer.Settings := { s with statementKinds := scriptKinds }

/-- Puts values behind those of a field. -/
def addField (f : String) (vs : List Val) : List (String × List Val) → List (String × List Val)
  | [] => if vs.isEmpty then [] else [(f, vs)]
  | (g, ws) :: rest => if g = f then (g, ws ++ vs) :: rest else (g, ws) :: addField f vs rest

/-- 意味: カタログの、`path` の中のカタログに、テーブルを加える。無いカタログは作る。 -/
def catalogWith (table : Msg) : (path : List String) → Msg → Msg
  | [], .mk t fs => .mk t (addField "table" [.msg table] fs)
  | p :: ps, .mk t fs =>
    let subs := ((Msg.mk t fs).get? "catalog").getD []
    let here (v : Val) : Bool := match v with
      | .msg c => c.get? "name" == some [.str p]
      | _ => false
    if subs.any here then
      .mk t (fs.map fun (f, vs) => if f = "catalog" then (f, vs.map fun v => match v with
        | .msg c => if here (.msg c) then .msg (catalogWith table ps c) else v
        | _ => v) else (f, vs))
    else .mk t (addField "catalog" [.msg (catalogWith table ps (.mk "googlesql.SimpleCatalogProto" [("name", [.str p])]))] fs)

/-- A table for the catalog, named `inCatalog` there. -/
def ScopeTable.msg (t : ScopeTable) (inCatalog : String) : Msg :=
  .mk "googlesql.SimpleTableProto"
    [("name", [.str t.name]), ("is_value_table", [.bool false]),
     ("column", t.cols.map fun c => .msg (.mk "googlesql.SimpleColumnProto"
       [("name", [.str c.1]), ("type", [.msg (ty.write c.2)]), ("is_pseudo_column", [.bool false]), ("is_writable_column", [.bool true])])),
     ("name_in_catalog", [.str inCatalog]), ("full_name", [.str t.name])]

/-- A variable for the catalog: a constant of which only the type is said, so that no answer can depend on a value. -/
def ScopeVar.msg (v : ScopeVar) : Msg :=
  .mk "googlesql.SimpleConstantProto" [("name_path", [.str v.name]), ("type", [.msg (ty.write v.type)])]

/-- 意味: カタログに、見えるテーブルと変数を加える。名前が 3 つの部分から成るテーブルは、`Analyzer.catalog` と同じ 2 つの書き方で引ける。 -/
def Scope.catalog (s : Scope) (cat : Msg) : Msg :=
  let cat := s.tables.foldl (fun c t =>
    let c := catalogWith (t.msg t.name) [] c
    match Analyzer.nameParts? t.name with
    | some (p, d, n) => catalogWith (t.msg n) [p, d] c
    | none => c) cat
  match cat with
  | .mk t fs => .mk t (addField "constant" (s.vars.map fun v => .msg v.msg) fs)

/-- **The request for a statement of a script.** `request` is the request for its text, made with `scriptSettings`, whose
catalog has the tables the statement reads and which are not in `s.tables` (the inputs and the other nodes).

意味: 1 つの文の解析の要求 `request` に、見えるテーブルと変数を加えたもの。 -/
def Scope.extend (s : Scope) (request : Msg) : Msg :=
  match request with
  | .mk t fs => .mk t (fs.map fun (f, vs) => if f = "simple_catalog" then (f, vs.map fun
      | .msg c => .msg (s.catalog c)
      | v => v) else (f, vs))

/-! ## Variables are tables -/

mutual
/-- 意味: メッセージの中の、`f` が答えるメッセージを、その答えに置き換える。`stop` のメッセージの中には入らない。数は、これから使う
列の番号で、置き換えるたびに 1 つ使う。 -/
def swap (stop : Msg → Bool) (f : Nat → Msg → Option Msg) : Msg → Nat → Msg × Nat
  | .mk t fs, n =>
    match f n (.mk t fs) with
    | some m => (m, n + 1)
    | none => if stop (.mk t fs) then (.mk t fs, n) else
      let x := swapF stop f fs n
      (.mk t x.1, x.2)
def swapF (stop : Msg → Bool) (f : Nat → Msg → Option Msg) : List (String × List Val) → Nat → List (String × List Val) × Nat
  | [], n => ([], n)
  | (g, vs) :: rest, n =>
    let x := swapV stop f vs n
    let y := swapF stop f rest x.2
    ((g, x.1) :: y.1, y.2)
def swapV (stop : Msg → Bool) (f : Nat → Msg → Option Msg) : List Val → Nat → List Val × Nat
  | [], n => ([], n)
  | .msg m :: vs, n =>
    let x := swap stop f m n
    let y := swapV stop f vs x.2
    (.msg x.1 :: y.1, y.2)
  | v :: vs, n =>
    let y := swapV stop f vs n
    (v :: y.1, y.2)
end

mutual
/-- 意味: メッセージの中の列の番号の、最大のもの。 -/
def lastColumn : Msg → Nat
  | .mk _ fs => lastColumnF fs
def lastColumnF : List (String × List Val) → Nat
  | [] => 0
  | (f, vs) :: rest => max (lastColumnV (f == "column_id") vs) (lastColumnF rest)
def lastColumnV (id : Bool) : List Val → Nat
  | [] => 0
  | .msg m :: vs => max (lastColumn m) (lastColumnV id vs)
  | .int i :: vs => max (if id then i.toNat else 0) (lastColumnV id vs)
  | _ :: vs => lastColumnV id vs
end

/-- 意味: 式が、変数を読む `ResolvedConstant` なら、その変数。 -/
def Scope.constant? (s : Scope) (m : Msg) : Option ScopeVar :=
  match m with
  | .mk t [("resolved_constant_node", [.msg c])] =>
    if t = "googlesql.AnyResolvedExprProto" then
      match (oneMsg c "constant").bind (·.get? "name") with
      | some [.str n] => s.var? n
      | _ => none
    else none
  | _ => none

/-- The rule of the table scan of a target. -/
def tableRule : Rule Msg (Head × String × List Nat × String × Unit × Unit) :=
  message "ResolvedTableScanProto"
    (fMsg _ "parent" headRule **
      fMsg _ "table" ((refRule "TableRefProto" (id := fNum _ "serialization_id")).comp
        (Rule.build (fun (n, i) => if i = 0 then .ok n else refuse (.value "TableRefProto" "serialization_id" (toString i) "0"))
          (fun n => (n, 0)) (by
            intro ⟨n, i⟩ b h
            dsimp only at h
            split at h
            · rename_i hc; cases h; rw [hc]
            · cases h))) **
      fNats _ "column_index_list" ** fText _ "alias" ** fOnly _ "read_as_row_type" (.bool false) ** fOnly _ "name_string" (.str ""))

/-- The column of a variable's table. -/
def ScopeVar.col (v : ScopeVar) (id : Nat) : Col := ⟨id, v.table, variableKey v.name, v.type⟩

/-- 意味: 変数の値を読む式。変数のテーブルの、スカラーのサブクエリ。 -/
def ScopeVar.subquery (v : ScopeVar) (id : Nat) : Msg :=
  .mk "googlesql.AnyResolvedExprProto" [("resolved_subquery_expr_node", [.msg (.mk "googlesql.ResolvedSubqueryExprProto"
    [("parent", [.msg (.mk "googlesql.ResolvedExprProto" [("type", [.msg (ty.write v.type)])])]), ("subquery_type", [.enum "SCALAR"]),
     ("subquery", [.msg (.mk "googlesql.AnyResolvedScanProto"
       [("resolved_table_scan_node", [.msg (tableRule.write (⟨[v.col id], false, false⟩, v.table, [0], "", (), ()))])])])])])]

/-- A reference to the column of a variable that was joined. -/
def ScopeVar.ref (v : ScopeVar) (id : Nat) : Msg :=
  .mk "googlesql.AnyResolvedExprProto" [("resolved_column_ref_node", [.msg (columnRef.write (v.col id, false))])]

/-- 意味: 結合の条件を持つ文の、その条件の項目の名前。MERGE と、FROM のある UPDATE だけにある。 -/
def joinField (stmt : Msg) : Option String :=
  if stmt.type = "googlesql.ResolvedMergeStmtProto" then some "merge_expr"
  else if stmt.type = "googlesql.ResolvedUpdateStmtProto" && (stmt.get? "from_scan").isSome then some "where_expr"
  else none

/-- 意味: 文の、変数を読む式を、変数のテーブルを読む式に置き換える。ソースに結合する変数のテーブルとその列も返す。 -/
def Scope.withoutConstants (s : Scope) (stmt : Msg) : Msg × List (Col × String) :=
  if s.vars.isEmpty then (stmt, [])
  else
    let first := lastColumn stmt + 1
    let read : Nat → Msg → Option Msg := fun n m => (s.constant? m).map (·.subquery n)
    match joinField stmt, stmt with
    | some f, .mk t fs =>
      -- every variable of the scope has its number, also one that the condition does not read
      let numbered := s.vars.zipIdx first
      let ref : Nat → Msg → Option Msg := fun _ m => (s.constant? m).bind fun v =>
        (numbered.find? (·.1.table == v.table)).map fun x => x.1.ref x.2
      let isSubquery (m : Msg) : Bool := m.type == "googlesql.ResolvedSubqueryExprProto"
      let cond := (fs.filter (·.1 == f)).map fun x => (x.1, (swapV isSubquery ref x.2 first).1)
      let joined := numbered.filter fun x => cond.any fun c => mentioned x.2 c.2
      let fs' := fs.map fun x => if x.1 = f then (cond.lookup f).elim x fun vs => (f, vs) else x
      ((swap (fun _ => false) read (.mk t fs') (first + s.vars.length)).1, joined.map fun x => (x.1.col x.2, x.1.table))
    | none, _ => ((swap (fun _ => false) read stmt first).1, [])
where
  /-- The number of a column occurs. The numbers from `first` on are new, so that only a reference made here has one. -/
  mentioned (id : Nat) (vs : List Val) : Bool := (columnsV vs).contains id
  columns : Msg → List Nat
    | .mk _ fs => columnsF fs
  columnsF : List (String × List Val) → List Nat
    | [] => []
    | (f, vs) :: rest => (if f = "column_id" then vs.filterMap (fun | .int i => some i.toNat | _ => none) else columnsV vs) ++ columnsF rest
  columnsV : List Val → List Nat
    | [] => []
    | .msg m :: vs => columns m ++ columnsV vs
    | _ :: vs => columnsV vs

/-! ## The rules -/

/-- 意味: 値が `v` のほかには規則が無い項目。書かれているかどうかは結果に残す。

例: 列の `is_hidden` は、書かれていないか `false`。 -/
def fIdle (t f : String) (v : Val) (nd : defaultOf ("googlesql." ++ t) f = none := by decide) (plain : eraseVal v = v := by rfl) : FRule t (Option Unit) :=
  have _ := plain
  (fOpt t f nd).andThen (Rule.opt (vIs t f v))

/-- The texts of a repeated field. -/
def fTexts (t f : String) (nd : defaultOf ("googlesql." ++ t) f = none := by decide) : FRule t (List String) :=
  (fMany t f nd).andThen (Rule.list (vStr t f))

/-- The enum values of a repeated field. -/
def fEnums (t f : String) (nd : defaultOf ("googlesql." ++ t) f = none := by decide) : FRule t (List String) :=
  (fMany t f nd).andThen (Rule.list (vEnum t f))

/-- 意味: メッセージを、読んだとおりに残す規則。何も断らない。 -/
def keepAll : Rule Msg Kept where
  parse m := .ok ⟨eraseMsg m⟩
  write k := k.msg
  sound m k h := by cases h; rfl

/-- The parts of a target: its scan and what the statement does with its columns. -/
abbrev RawTarget := Head × String × List Nat × String × Unit × Unit

/-- The value for a column. -/
def dmlValue (e : Rule Msg Expr) : Rule Msg Expr := message "ResolvedDMLValueProto" (fMsg _ "value" e)

/-- The values of a new row. -/
def rowRule (e : Rule Msg Expr) : Rule Msg (List Expr) := message "ResolvedInsertRowProto" (fMsgs _ "value_list" (dmlValue e))

/-- A column that is given a value, as an expression, and the value. -/
def updateItem (e : Rule Msg Expr) : Rule Msg (Expr × Expr) :=
  message "ResolvedUpdateItemProto" (fMsg _ "target" e ** fMsg _ "set_value" (dmlValue e))

/-- One clause of a MERGE. -/
abbrev RawClause := String × Option Expr × String × List Col × Option (List Expr) × List (Expr × Expr)

def clauseRule (e : Rule Msg Expr) : Rule Msg RawClause :=
  message "ResolvedMergeWhenProto"
    (fEnum _ "match_type" ** fMsg? _ "match_expr" e ** fEnum _ "action_type" ** fMsgs _ "insert_column_list" colRule **
      fMsg? _ "insert_row" (rowRule e) ** fMsgs _ "update_item_list" (updateItem e))

/-- An option of a new table; its value stays as it is. -/
abbrev RawOption := Option Unit × String × Kept × Option Unit

def optionRule : Rule Msg RawOption :=
  message "ResolvedOptionProto"
    (fIdle _ "qualifier" (.str "") ** fStr _ "name" ** fMsg _ "value" keepAll ** fIdle _ "assignment_op" (.enum "DEFAULT_ASSIGN"))

/-- The length of a STRING or BYTES column. -/
abbrev RawParameters := Option Int

def parametersRule : Rule Msg RawParameters :=
  message "TypeParametersProto"
    (fMsg? _ "string_type_parameters" (message "StringTypeParametersProto" (fInt _ "max_length")))

/-- A column of a new table: name, type, limits, and the column itself. -/
abbrev RawColumn := String × Ty × Option (Option Bool × Option RawParameters) × Option Unit × Col

def columnRule : Rule Msg RawColumn :=
  message "ResolvedColumnDefinitionProto"
    (fStr _ "name" ** fMsg _ "type" ty **
      fMsg? _ "annotations" (message "ResolvedColumnAnnotationsProto"
        ((fOpt _ "not_null").andThen (Rule.opt (vBool "ResolvedColumnAnnotationsProto" "not_null")) **
          fMsg? _ "type_parameters" parametersRule)) **
      fIdle _ "is_hidden" (.bool false) ** fMsg _ "column" colRule)

/-- What CREATE TABLE says beside the query. -/
abbrev RawCreate := (Option Unit × List String × String × String) × List RawOption × List RawColumn × Option Unit × Option Unit × Option Unit

def createRule : Rule Msg RawCreate :=
  message "ResolvedCreateTableStmtBaseProto"
    (fMsg _ "parent" (message "ResolvedCreateStatementProto" (fIdle _ "parent" (emptyMsg "ResolvedStatementProto") ** fTexts _ "name_path" ** fEnum _ "create_scope" ** fEnum _ "create_mode")) **
      fMsgs _ "option_list" optionRule ** fMsgs _ "column_definition_list" columnRule ** fIdle _ "is_value_table" (.bool false) **
      fIdle _ "like_table" (emptyMsg "TableRefProto") ** fIdle _ "collation_name" (emptyMsg "AnyResolvedExprProto"))

/-- The answer for a CREATE TABLE: with a query, or without. -/
abbrev RawTable := RawCreate × List Kept × List Kept × Option (List (String × Col) × Option Unit × Scan)

/-- The parts of a CREATE TABLE without a query. -/
def createEmpty : Rule Msg RawTable :=
  (message "ResolvedCreateTableStmtProto"
    (fMsg _ "parent" createRule ** fMsgs _ "partition_by_list" keepAll ** fMsgs _ "cluster_by_list" keepAll)).comp
    (Rule.build (fun (c, p, k) => .ok (c, p, k, none)) (fun (c, p, k, _) => (c, p, k)) (by intro ⟨c, p, k⟩ b h; cases h; rfl))

/-- 意味: 解析器の答えを、そのまま写した文。文の意味に使わない項目も残す。 -/
inductive RawStmt where
  | query (s : Stmt)
  | insert (t : RawTarget) (mode : String) (cols : List Col) (query : Option Scan) (out : List Col) (rows : List (List Expr)) (access : List String)
  | update (t : RawTarget) (access : List String) (cond : Expr) (items : List (Expr × Expr)) (source : Option Scan)
  | delete (t : RawTarget) (access : List String) (cond : Expr)
  | merge (t : RawTarget) (access : List String) (source : Scan) (on : Expr) (clauses : List RawClause)
  | truncate (t : RawTarget)
  | create (c : RawTable)
  | drop (object : String) (quiet : Option Bool) (path : List String) (mode : Option Unit)
  | assert (e : Expr) (description : Option String)

def rawTag : RawStmt → String
  | .query _ => "resolved_query_stmt_node"
  | .insert .. => "resolved_insert_stmt_node"
  | .update .. => "resolved_update_stmt_node"
  | .delete .. => "resolved_delete_stmt_node"
  | .merge .. => "resolved_merge_stmt_node"
  | .truncate _ => "resolved_truncate_stmt_node"
  | .create _ => "resolved_create_statement_node"
  | .drop .. => "resolved_drop_stmt_node"
  | .assert .. => "resolved_assert_stmt_node"

def createStatement (s : Rule Msg Scan) : Rule Msg RawTable :=
  oneArm "AnyResolvedCreateStatementProto" "resolved_create_table_stmt_base_node"
    (choice "AnyResolvedCreateTableStmtBaseProto"
      [⟨"resolved_create_table_stmt_node", createEmpty⟩,
       ⟨"resolved_create_table_as_select_stmt_base_node",
        oneArm "AnyResolvedCreateTableAsSelectStmtBaseProto" "resolved_create_table_as_select_stmt_node"
          (createAs s)⟩]
      (fun c => if c.2.2.2.isSome then "resolved_create_table_as_select_stmt_base_node" else "resolved_create_table_stmt_node")
      (fun _ => []))
where
  createAs (s : Rule Msg Scan) : Rule Msg RawTable :=
    message "ResolvedCreateTableAsSelectStmtProto" (fMsg _ "parent" (asBase s))
  asBase (s : Rule Msg Scan) : Rule Msg RawTable :=
    (message "ResolvedCreateTableAsSelectStmtBaseProto"
      (fMsg _ "parent" createRule ** fMsgs _ "partition_by_list" keepAll ** fMsgs _ "cluster_by_list" keepAll **
        fMsgs _ "output_column_list" (message "ResolvedOutputColumnProto" (fStr _ "name" ** fMsg _ "column" colRule)) **
        fIdle _ "is_value_table" (.bool false) ** fMsg _ "query" s)).comp
      (Rule.build (fun (c, p, k, q) => .ok (c, p, k, some q)) (fun (c, p, k, q) => (c, p, k, q.getD ([], none, default)))
        (by intro ⟨c, p, k, q⟩ b h; cases h; rfl))

/-- 意味: スクリプトの文の答え（`AnalyzeResponse`）の規則。 -/
@[irreducible] def rawRule (env : Env) : Rule Msg RawStmt :=
  let (e, s) := rules env Proto.maxDepth
  message "local_service.AnalyzeResponse" (fMsg _ "resolved_statement"
    (choice "AnyResolvedStatementProto"
      [arm "resolved_query_stmt_node"
        (message "ResolvedQueryStmtProto"
          (fMsgs _ "output_column_list" (message "ResolvedOutputColumnProto" (fStr _ "name" ** fMsg _ "column" colRule)) **
            fOnly _ "is_value_table" (.bool false) ** fMsg _ "query" s))
        (fun (o, _, q) => .query ⟨o, q⟩) (fun | .query q => some (q.output, (), q.scan) | _ => none) (fun _ => rfl),
      arm "resolved_insert_stmt_node"
        (message "ResolvedInsertStmtProto"
          (fMsg _ "table_scan" tableRule ** fEnum _ "insert_mode" ** fMsgs _ "insert_column_list" colRule ** fMsg? _ "query" s **
            fMsgs _ "query_output_column_list" colRule ** fMsgs _ "row_list" (rowRule e) ** fEnums _ "column_access_list"))
        (fun (t, m, c, q, o, r, a) => .insert t m c q o r a)
        (fun | .insert t m c q o r a => some (t, m, c, q, o, r, a) | _ => none) (fun _ => rfl),
      arm "resolved_update_stmt_node"
        (message "ResolvedUpdateStmtProto"
          (fMsg _ "table_scan" tableRule ** fEnums _ "column_access_list" ** fMsg _ "where_expr" e **
            fMsgs _ "update_item_list" (updateItem e) ** fMsg? _ "from_scan" s))
        (fun (t, a, w, i, f) => .update t a w i f) (fun | .update t a w i f => some (t, a, w, i, f) | _ => none) (fun _ => rfl),
      arm "resolved_delete_stmt_node"
        (message "ResolvedDeleteStmtProto" (fMsg _ "table_scan" tableRule ** fEnums _ "column_access_list" ** fMsg _ "where_expr" e))
        (fun (t, a, w) => .delete t a w) (fun | .delete t a w => some (t, a, w) | _ => none) (fun _ => rfl),
      arm "resolved_merge_stmt_node"
        (message "ResolvedMergeStmtProto"
          (fMsg _ "table_scan" tableRule ** fEnums _ "column_access_list" ** fMsg _ "from_scan" s ** fMsg _ "merge_expr" e **
            fMsgs _ "when_clause_list" (clauseRule e)))
        (fun (t, a, s, o, c) => .merge t a s o c) (fun | .merge t a s o c => some (t, a, s, o, c) | _ => none) (fun _ => rfl),
      arm "resolved_truncate_stmt_node"
        (message "ResolvedTruncateStmtProto" (fMsg _ "table_scan" tableRule))
        (fun t => .truncate t) (fun | .truncate t => some t | _ => none) (fun _ => rfl),
      arm "resolved_create_statement_node" (createStatement s)
        (fun c => .create c) (fun | .create c => some c | _ => none) (fun _ => rfl),
      arm "resolved_drop_stmt_node"
        (message "ResolvedDropStmtProto"
          (fStr _ "object_type" ** (fOpt _ "is_if_exists").andThen (Rule.opt (vBool "ResolvedDropStmtProto" "is_if_exists")) **
            fTexts _ "name_path" ** fIdle _ "drop_mode" (.enum "DROP_MODE_UNSPECIFIED")))
        (fun (o, q, p, m) => .drop o q p m) (fun | .drop o q p m => some (o, q, p, m) | _ => none) (fun _ => rfl),
      arm "resolved_assert_stmt_node"
        (message "ResolvedAssertStmtProto"
          (fMsg _ "expression" e ** (fOpt _ "description").andThen (Rule.opt (vStr "ResolvedAssertStmtProto" "description"))))
        (fun (x, d) => .assert x d) (fun | .assert x d => some (x, d) | _ => none) (fun _ => rfl)]
      rawTag (inside (reasonsOf env e s))))

/-! ## The commands -/

/-- 意味: 文を断る。 -/
def notCovered {α : Type} (what found expected : String) : V α := refuse (.value "script" what found expected)

/-- 意味: 名前の部分の並びを、`.` でつないだ 1 つの名前にしたもの。 -/
def pathName (ps : List String) : String := ".".intercalate ps

/-- 意味: 書かれたテーブルを、見えるテーブルと照らし合わせる。木の中の列が、テーブルのすべての列で、宣言の順に並んでいることを確かめる。 -/
def Scope.targetOf (s : Scope) (t : RawTarget) : V (Target × Bool) :=
  match s.table? t.2.1 with
  | none => notCovered "statement" ("changes the table " ++ t.2.1) "the table of the pipeline, when it exists, or a table made before in the script"
  | some x =>
    if t.1.all.map (fun c => (c.name, c.type)) = x.cols ∧ t.2.2.1 = List.range x.cols.length then .ok (⟨x.name, t.1.all, x.limits⟩, x.made)
    else refuse (.inconsistent "ResolvedTableScanProto" ("the columns of " ++ x.name ++ " are not those that were declared"))

/-- 意味: 列に書く NULL。 -/
def nullOf (t : Ty) : Expr := .lit t .null false 0

def trueExpr : Expr := .lit (.simple "BOOL") (.bool true) false 0

/-- 意味: `values` が値を与える列にはその式を、ほかの列には `other` を置いた、新しい行の式。 -/
def newRow (t : Target) (values : List (Col × Expr)) (other : Col → Expr) : List Expr :=
  t.cols.map fun c => ((values.find? (·.1 == c)).map (·.2)).getD (other c)

/-- 意味: 新しい行に値を与える列の並びを確かめる。同じ列が 2 度なく、どれもテーブルの列で、式の型が列の型と同じで、書かれていない列には、
既定の値が無いと分かっていること。 -/
def Scope.rowOf (t : Target) (made : Bool) (cols : List Col) (values : List Expr) : V (List Expr) :=
  if cols.length ≠ values.length ∨ ¬ cols.Nodup ∨ !cols.all t.cols.contains ∨ !(cols.zip values).all (fun x => x.1.type == x.2.type) then
    refuse (.inconsistent "ResolvedInsertStmtProto" "the values do not fit the columns")
  else if !made && !t.cols.all cols.contains then
    notCovered "INSERT" ("leaves out " ++ ", ".intercalate ((t.cols.filter fun c => !cols.contains c).map (·.name)) ++ " of " ++ t.name)
      "every column of a table that the script did not make: the default value of a column is not known"
  else .ok (newRow t (cols.zip values) fun c => nullOf c.type)

/-- 意味: UPDATE の項目を、列とその新しい値の組にする。 -/
def setsOf (t : Target) (items : List (Expr × Expr)) : V (List (Col × Expr)) := do
  let sets ← mapV (fun x => match x.1 with
    | .col c false => if t.cols.contains c && c.type == x.2.type then .ok (c, x.2) else refuse (.inconsistent "ResolvedUpdateItemProto" "not a column of the table, or a value of another type")
    | _ => notCovered "UPDATE" "sets a field of a STRUCT" "whole columns") items
  if (sets.map (·.1)).Nodup then .ok sets else refuse (.inconsistent "ResolvedUpdateItemProto" "a column is set twice")

/-- 意味: ソースに、変数のテーブルを結合したもの。変数のテーブルはちょうど 1 行を持つので、ソースの行は変わらない。 -/
def joinVariables (source : Scan) : List (Col × String) → Scan
  | [] => source
  | (c, n) :: rest =>
    joinVariables (.join ⟨source.head.all ++ [c], false, false⟩ "INNER" source (.table ⟨[c], false, false⟩ n "" [0]) none false) rest

/-- 意味: MERGE の句を、規則の結果から作る。 -/
def Scope.clauseOf (t : Target) (made : Bool) (c : RawClause) : V Clause := do
  let (side, cond, action, cols, row, items) := c
  let side ← match side with
    | "MATCHED" => .ok Side.both
    | "NOT_MATCHED_BY_SOURCE" => .ok Side.target
    | "NOT_MATCHED_BY_TARGET" => .ok Side.source
    | x => refuse (.value "ResolvedMergeWhenProto" "match_type" x "MATCHED, NOT_MATCHED_BY_SOURCE and NOT_MATCHED_BY_TARGET")
  let cond := cond.getD trueExpr
  match action, cols, row, items, side with
  | "DELETE", [], none, [], .both | "DELETE", [], none, [], .target => .ok ⟨side, cond, none⟩
  | "UPDATE", [], none, items, .both | "UPDATE", [], none, items, .target => do
    let sets ← setsOf t items
    .ok ⟨side, cond, some (newRow t sets fun c => .col c false)⟩
  | "INSERT", cols, some row, [], .source => do .ok ⟨side, cond, some (← Scope.rowOf t made cols row)⟩
  | a, _, _, _, _ => refuse (.inconsistent "ResolvedMergeWhenProto" ("the action " ++ a ++ " does not fit the clause"))

/-- 意味: テーブルの行と列に関わらないので、書かれていても使わないテーブルの設定。 -/
def harmlessOptions : List String := ["description", "friendly_name", "labels", "require_partition_filter", "tags"]

/-- 意味: `TIMESTAMP_ADD(CURRENT_TIMESTAMP(), INTERVAL n HOUR)` を解析した式で、`n` が 1 以上であること。HOUR は、日付の部分の 7 番。 -/
def hoursFromNow (e : Msg) : Bool :=
  match call? e with
  | some ("GoogleSQL:timestamp_add", [now, n, part]) =>
    (match call? now with | some ("GoogleSQL:current_timestamp", []) => true | _ => false) &&
    (match literal? n >>= (·.get? "int64_value") with | some [.int i] => decide (1 ≤ i) | _ => false) &&
    (match literal? part >>= (·.get? "enum_value") with | some [.int 7] => true | _ => false)
  | _ => false
where
  call? (m : Msg) : Option (String × List Msg) := do
    let c ← oneMsg (← oneMsg (← oneMsg m "resolved_function_call_base_node") "resolved_function_call_node") "parent"
    match (← oneMsg c "function").get? "name" with
    | some [.str n] => some (n, ((c.get? "argument_list").getD []).filterMap fun | .msg x => some x | _ => none)
    | _ => none
  literal? (m : Msg) : Option Msg := do oneMsg (← oneMsg (← oneMsg m "resolved_literal_node") "value") "value"

/-- 意味: 新しいテーブルの設定を断る理由。 -/
def optionReasons (isTarget : Bool) (os : List RawOption) : List ReadRefusal :=
  os.filterMap fun (_, n, v, _) =>
    if harmlessOptions.contains n || (!isTarget && n == "expiration_timestamp" && hoursFromNow v.msg) then none
    else some (.value "ResolvedOptionProto" "name" n (", ".intercalate harmlessOptions))

/-- 意味: 新しいテーブルの列の制限。 -/
def columnLimit (c : RawColumn) : V Limit :=
  match c.2.2.1 with
  | none => .ok {}
  | some (required, parameters) =>
    match c.2.1, parameters.bind id with
    | _, none => .ok ⟨required.getD false, none⟩
    | .simple "STRING", some n | .simple "BYTES", some n =>
      if 1 ≤ n then .ok ⟨required.getD false, some n.toNat⟩ else refuse (.inconsistent "StringTypeParametersProto" "a length below 1")
    | t, some _ => notCovered "CREATE TABLE" ("a column of type " ++ t.show ++ " with a length") "a length of STRING and BYTES only"

/-- 意味: CREATE TABLE の文。制限のある列を持つ `CREATE TABLE … AS` は、空のテーブルを作って行を加える 2 つの文にする。問い合わせがその
テーブルを読むときは、2 つに分けると意味が変わるので断る。 -/
def Scope.createOf (s : Scope) (c : RawTable) : V (List Command × Scope) := do
  let ((_, path, scope, mode), options, defs, _) := c.1
  let name := pathName path
  let temp ← match scope with
    | "CREATE_TEMP" => .ok true
    | "CREATE_DEFAULT_SCOPE" => .ok false
    | x => refuse (.value "ResolvedCreateStatementProto" "create_scope" x "CREATE_TEMP and CREATE_DEFAULT_SCOPE")
  let mode ← match mode with
    | "CREATE_DEFAULT" => .ok CreateMode.new
    | "CREATE_OR_REPLACE" => .ok CreateMode.replace
    | "CREATE_IF_NOT_EXISTS" => .ok CreateMode.keep
    | x => refuse (.value "ResolvedCreateStatementProto" "create_mode" x "CREATE_DEFAULT, CREATE_OR_REPLACE and CREATE_IF_NOT_EXISTS")
  if temp ≠ (Analyzer.nameParts? name).isNone then
    notCovered "CREATE TABLE" name "a name project.dataset.table, or CREATE TEMP TABLE with a name of one part"
  withReasons (optionReasons (name == s.target) options) (.ok ())
  let limits ← mapV columnLimit defs
  let limited := limits.any (· ≠ {})
  let cols := defs.map fun d => d.2.2.2.2
  if defs.map (fun d => (d.1, d.2.1)) ≠ cols.map (fun c => (c.name, c.type)) then refuse (.inconsistent "ResolvedColumnDefinitionProto" "a column with two names or types")
  let after := if mode = .keep && (s.table? name).isSome then s else s.withTable ⟨name, defs.map fun d => (d.1, d.2.1), limits, true⟩
  match c.2.2.2 with
  | none => .ok ([.empty name mode temp cols], after)
  | some (out, _, scan) =>
    if out.map (·.2.type) ≠ cols.map (·.type) then refuse (.inconsistent "ResolvedCreateTableAsSelectStmtProto" "the query does not give the columns of the table")
    else if !limited then .ok ([.create name mode temp ⟨(cols.map (·.name)).zip (out.map (·.2)), scan⟩], after)
    else if mode = .keep then notCovered "CREATE TABLE IF NOT EXISTS" "a column with NOT NULL or a length" "no such column together with a query"
    else if !scan.only (· != name) then notCovered "CREATE TABLE" ("reads the table " ++ name ++ " that it replaces, with NOT NULL or a length") "another table"
    else .ok ([.empty name mode temp cols, .dml ⟨name, cols, limits⟩ (.insert [(scan, out.map fun o => .col o.2 false)])], after)

/-- **The commands of a statement**, and what the next one sees.

意味: 読んだ文を、`Command` の並びにする。`joined` は、ソースに結合する変数のテーブル。 -/
def RawStmt.commands (s : Scope) (joined : List (Col × String)) : RawStmt → V (List Command × Scope)
  | .query q => .ok ([.query q], s)
  | .insert t mode cols src out rows _ => do
    let (t, made) ← s.targetOf t
    if mode ≠ "OR_ERROR" then refuse (.value "ResolvedInsertStmtProto" "insert_mode" mode "OR_ERROR")
    match src, rows with
    | some q, [] => do
      let row ← Scope.rowOf t made cols (out.map fun c => .col c false)
      .ok ([.dml t (.insert [(q, row)])], s)
    | none, _ :: _ => do
      let rows ← mapV (Scope.rowOf t made cols) rows
      .ok ([.dml t (.insert (rows.map fun r => (.singleRow ⟨[], false, false⟩, r)))], s)
    | _, _ => refuse (.inconsistent "ResolvedInsertStmtProto" "neither rows nor a query, or both")
  | .update t _ cond items source => do
    let (t, _) ← s.targetOf t
    let sets ← setsOf t items
    match source with
    | none => .ok ([.dml t (.update cond (t.cols.map fun c => (sets.find? (·.1 == c)).map (·.2)))], s)
    | some q => .ok ([.dml t (.merge (joinVariables q joined) cond [⟨.both, trueExpr, some (newRow t sets fun c => .col c false)⟩])], s)
  | .delete t _ cond => do
    let (t, _) ← s.targetOf t
    .ok ([.dml t (.delete cond)], s)
  | .merge t _ source on clauses => do
    let (t, made) ← s.targetOf t
    let cs ← mapV (Scope.clauseOf t made) clauses
    .ok ([.dml t (.merge (joinVariables source joined) on cs)], s)
  | .truncate t => do
    let (t, _) ← s.targetOf t
    .ok ([.dml t .truncate], s)
  | .create c => s.createOf c
  | .drop object quiet path _ =>
    if object ≠ "TABLE" then notCovered "DROP" object "TABLE"
    else .ok ([.drop (pathName path) (quiet.getD false)], s.without (pathName path))
  | .assert e _ =>
    let c : Col := ⟨0, "$query", "holds", e.type⟩
    .ok ([.assert ⟨[("holds", c)], .project ⟨[c], false, false⟩ [(c, e)] (.singleRow ⟨[], false, false⟩)⟩], s)

/-! ## Variables -/

/-- One row for every input: no FROM, or an aggregation without GROUP BY. -/
def Scan.oneRow : Scan → Bool
  | .singleRow _ => true
  | .aggregate _ _ keys _ => keys.isEmpty
  | .project _ _ i => i.oneRow
  | _ => false

/-- **The fields of a STRUCT that is not NULL by its form.**

意味: 値が NULL でないと形から分かる STRUCT の、フィールドごとの式。いつも 1 行を渡すサブクエリの STRUCT では、フィールドごとに 1 つの
サブクエリになる。サブクエリの値が 1 つに決まらないとき、フィールドごとに別に決まる結果も許すので、許される結果は減らない。 -/
def structFields : Expr → Option (List Expr)
  | .makeStruct _ as => some as
  | .lit (.struct fs) (.struct ls) _ _ => if fs.length = ls.length then some (List.zipWith (fun f l => .lit f.2 l false 0) fs ls) else none
  | .subquery _ "SCALAR" [] none (.project h [(c, .makeStruct _ as)] i) =>
    if h.all = [c] ∧ i.oneRow then some (as.map fun a =>
      let d : Col := ⟨c.id, "$query", "field", a.type⟩
      .subquery a.type "SCALAR" [] none (.project ⟨[d], false, false⟩ [(d, a)] i))
    else none
  | _ => none

/-- 意味: `SELECT (e)` を、STRUCT の `e` のフィールドを 1 列ずつ出力する問い合わせに直す。 -/
def fieldsQuery (q : Stmt) : V Stmt :=
  match q.output, q.scan with
  | [(_, c)], .project _ [(c', e)] i =>
    if c ≠ c' then refuse (.inconsistent "ResolvedProjectScanProto" "the output is not the computed column")
    else match structFields e with
      | some as =>
        let cols := as.zipIdx.map fun (a, k) => (⟨c.id + 1 + k, "$query", "field", a.type⟩ : Col)
        .ok ⟨cols.map fun x => (x.name, x), .project ⟨cols, false, false⟩ (cols.zip as) i⟩
      | none => notCovered "SET" "several variables from a STRUCT that can be NULL" "STRUCT(…), (…, …), or (SELECT AS STRUCT …) that always gives one row"
  | _, _ => notCovered "SET" "several variables from an expression of this form" "STRUCT(…), (…, …), or (SELECT AS STRUCT …) that always gives one row"

/-- 意味: 問い合わせの出力の列に、変数の名前を付ける。変数を読む式は、この名前の列を読む。 -/
def namedQuery (names : List String) (q : Stmt) : Stmt :=
  let next := ((q.scan.head.all ++ q.output.map (·.2)).map (·.id)).foldl max 0 + 1
  let cols := (names.zip q.output).zipIdx.map fun ((n, o), k) => (⟨next + k, "$query", variableKey n, o.2.type⟩ : Col)
  ⟨cols.map fun c => (c.name, c), .project ⟨cols, false, false⟩ (cols.zip (q.output.map fun o => .col o.2 false)) q.scan⟩

/-- 意味: 変数に値を入れる文。宣言なら、変数を加える。すでにある変数では、値の型が変数の型と同じであることを確かめる。 -/
def Scope.setOf (s : Scope) (declared : Bool) (names : List String) (q : Stmt) : V (List Command × Scope) := do
  if q.output.length ≠ names.length then notCovered "SET" (toString names.length ++ " variables from " ++ toString q.output.length ++ " values") "one value for each"
  let vars := (names.zip q.output).map fun (n, o) => (⟨n, o.2.type, s.varTable n⟩ : ScopeVar)
  let set := Command.set (vars.map (·.table)) (namedQuery names q)
  if declared then .ok ([set], { s with vars := vars ++ s.vars })
  else match vars.find? fun v => (s.var? v.name).map (·.type) != some v.type with
    | some v => notCovered "SET" ("the variable " ++ v.name ++ " to a value of type " ++ v.type.show) "a value of the type of the variable"
    | none => .ok ([set], s)

/-- 意味: 問い合わせの答えだけを受け入れる。 -/
def RawStmt.asQuery : RawStmt → V Stmt
  | .query q => .ok q
  | _ => refuse (.inconsistent "local_service.AnalyzeResponse" "not a query")

/-- The answer with the variables replaced by reads of their tables. -/
def Scope.readable (s : Scope) : Msg → Msg × List (Col × String)
  | .mk t [("resolved_statement", [.msg (.mk u [(arm, [.msg stmt])])])] =>
    let x := s.withoutConstants stmt
    (.mk t [("resolved_statement", [.msg (.mk u [(arm, [.msg x.1])])])], x.2)
  | m => (m, [])

/-- 意味: 文の答えを、書かれたことを失わずに読む。定数と関数の名前の書き方は、解析した文字列について確かめる。 -/
def Script.Item.raw (env : Env) (s : Scope) (it : Script.Item) (m : Msg) : V (RawStmt × List (Col × String)) :=
  withReasons (constantReasons it.sql m ++ nameReasons env.spelling it.sql m)
    (((rawRule env).parse (s.readable (unplaced m)).1).map (·, (s.readable (unplaced m)).2))

/-- **What a statement of a script does.** `m` is the analyzer's answer to the request for `it.sql`, made with `s.extend`.

意味: スクリプトの文 1 つを、解析器の答え `m` から読む。`Command` の並び（ふつうは 1 つ）と、次の文の前に見えるものを返す。答えは文 `it` と、
見えるもの `s` と、解析器の答えだけで決まる。 -/
def Script.Item.read (env : Env) (s : Scope) (it : Script.Item) (m : Msg) : V (List Command × Scope) :=
  match it.kind with
  | .declare names false =>
    match outputColumns? m with
    | some cols =>
      let cols := cols.zipIdx.map fun (c, k) => (⟨k + 1, "$query", c.1, c.2⟩ : Col)
      s.setOf true names ⟨cols.map fun c => (c.name, c), .project ⟨cols, false, false⟩ (cols.map fun c => (c, nullOf c.type)) (.singleRow ⟨[], false, false⟩)⟩
    | none => refuse (.inconsistent "local_service.AnalyzeResponse" "no type for a variable")
  | .statement _ => do let (r, joined) ← it.raw env s m; r.commands s joined
  | .declare names true => do s.setOf true names (← (← it.raw env s m).1.asQuery)
  | .set name => do s.setOf false [name] (← (← it.raw env s m).1.asQuery)
  | .fields names => do s.setOf false names (← fieldsQuery (← (← it.raw env s m).1.asQuery))

/-! ## Nothing is lost -/

/-- 題名: 読めた文の答えは、場所と既定値の項目を除き、変数を読む式をテーブルを読む式に置き換えれば、読んだものから書き戻したものと一致する

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `r` — 読んだ文
* `joined` — ソースに結合する変数のテーブル -/
theorem raw_written {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : RawStmt} {joined : List (Col × String)}
    (h : it.raw env s m = .ok (r, joined)) : eraseMsg (s.readable (unplaced m)).1 = (rawRule env).write r := by
  obtain ⟨r', h1, h2⟩ := map_ok.1 (withReasons_ok.1 h).2
  cases h2
  have := (rawRule env).sound _ _ h1
  rwa [Plain.eq r] at this

end Flowtract.GoogleSql.Tree
