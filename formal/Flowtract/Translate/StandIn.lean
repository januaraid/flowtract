import Flowtract.Translate.Phases
import Flowtract.Translate.Declare

/-!
# Flowtract.Translate.StandIn — a table that a program makes

A dbt model in Python, a dbt model with a materialization of the project and a Dataform table compiled at run time are made by a program and not by a query
(`RawNode.external`).
Flowtract gives the program no meaning. What the rows of the table are is stated by an external contract of the form `table` whose callee
is `node:project.dataset.table`: a relation between the declared dependencies, taken together as one table, and the result.

For such a node the conversion analyses a query Flowtract writes itself, the **stand-in** (`standIn`):

    select * from `node:p.d.t`((select … from `dependency 1` union all select … from `dependency 2`))

Everything after that is the path of any other query with an external table function: the declaration for the analyzer, the check of the
columns, the goals about every result the contract permits, the report of the contract. The stand-in is no SQL of the project; that it
says what a run does is exactly the contract and the texts `externalTexts`, all of them confirmed outside.

## The input table of the contract

* The first column is `source`, of type STRING: the full name of the dependency the row comes from. So every row of every declared
  dependency is there, also of one no column is taken from.
* Every other column is `<table>__<column>`, or `<dataset>__<table>__<column>` where two dependencies have one table name (for a view of INFORMATION_SCHEMA `<dataset>__INFORMATION_SCHEMA__<view>__<column>`). It has the
  value of the column in the rows of its dependency and is NULL in the rows of the others.
* A name that can be read in two ways, or in none, is refused; the tool does not choose.

A node without declared dependencies has an empty input table.

That the resolved statement really hands over these rows is checked by the conversion (`handsOver`, HandedOver.lean) and proved of every delivered translation
(`step_hands`, ProgramTables.lean). The program reads the tables itself, so no value is converted on the way: an input column whose type is not the type of its column in the dependency is refused (4,
`typeFault?`), before anything is asked of the analyzer.

## What is refused

No contract with this callee (4); a contract of another form, with constants, or with columns that are no columns of the dependencies
(3); a dependency that is a model or a routine by a contract (4): the program may call it, and nothing in the stand-in would show it.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode)
open Flowtract.GoogleSql
open Flowtract.GoogleSql.Core (SqlType Form Callee)

/-- 意味: 名前が、契約の相手の関数かモデルであること。 -/
def isExternal (cs : List ContractDecl) (n : String) : Bool := cs.any fun c => c.callee.fn = n || c.callee.model = some n

/-- 意味: テーブル `n` を作るプログラムの、契約の相手としての名前。例: `node:shop.mart.py_order_counts`。 -/
def nodeCallee (n : String) : Callee := { fn := "node:" ++ n }

/-! ## The columns of the input -/

/-- 意味: 依存先のテーブルの列を指すときの、名前の前の部分。`<テーブル>__` と `<データセット>__<テーブル>__` の 2 通り。`INFORMATION_SCHEMA` のビューの 2 つ目は、同じデータセットの同じ名前のテーブルと区別できるように、`<データセット>__INFORMATION_SCHEMA__<ビュー>__`。 -/
def prefixesOf (t : String) : List String := match Analyzer.nameParts? t with
  | some (_, d, n) => [n ++ "__", d ++ "__" ++ n ++ "__"]
  | none => match t.splitOn "." with
    | [_, d, i, n] => [n ++ "__", d ++ "__" ++ i ++ "__" ++ n ++ "__"]
    | _ => []

/-- 意味: 依存先のテーブルの名前を、引用符の中にそのまま書けること。`project.dataset.table` の形か、`project.dataset.INFORMATION_SCHEMA.view` の形に限る。 -/
def plainSource (t : String) : Bool :=
  properTable t || (match t.splitOn "." with
    | [p, d, i, v] => isProject p && (isIdent d || isProject d) && Schema.nameKey i == "information_schema".toList && isIdent v
    | _ => false)

#guard ["p.raw.orders", "p.raw.INFORMATION_SCHEMA.TABLES", "p.region-us.information_schema.JOBS"].all plainSource &&
  !["INFORMATION_SCHEMA.TABLES", "p.raw.x.TABLES", "p.raw.INFORMATION_SCHEMA.a`b"].any plainSource

/-- 意味: 文字列から、前の部分 `p` を除いた残り。`p` で始まらなければ「なし」。 -/
def afterPrefix? (p c : String) : Option String :=
  if p.toList.isPrefixOf c.toList then some (String.ofList (c.toList.drop p.toList.length)) else none

/-- 意味: 列の名前の読み方（依存先のテーブルと、その列）の、すべて。 -/
def readings (deps : List String) (c : String) : List (String × String) :=
  deps.flatMap fun t => (prefixesOf t).filterMap fun p => ((afterPrefix? p c).filter Schema.columnName).map (t, ·)

/-- A field name with a quote or another character that ends a type is not written into the query.

意味: 型の書き方が、英数字、`_`、`<`、`>`、カンマ、空白だけからなること。 -/
def plainType (t : SqlType) : Bool := t.text.toList.all fun c => c.isAlphanum || c = '_' || c = '<' || c = '>' || c = ',' || c = ' '

/-- 意味: 契約が述べる入力の列 1 つ。名前、型、値を取るテーブル、その列。 -/
structure InputColumn where
  name : String
  type : SqlType
  table : String
  column : String
  deriving DecidableEq

/-- 意味: 契約の入力の列の 1 つが、どの依存先のどの列かを決める。読み方がちょうど 1 つで、型を書けるときに限る。 -/
def inputColumn (deps : List String) (c : String × SqlType) : Except String InputColumn :=
  if plainType c.2 = true then
    match readings deps c.1 with
    | [(t, x)] => .ok ⟨c.1, c.2, t, x⟩
    | [] => .error ("the input column " ++ c.1 ++ " names no column of a declared dependency: write <table>__<column> or <dataset>__<table>__<column>")
    | _ => .error ("the input column " ++ c.1 ++ " can be read as columns of two dependencies: write <dataset>__<table>__<column>, or <dataset>__INFORMATION_SCHEMA__<view>__<column> for a view of INFORMATION_SCHEMA")
  else .error ("the input column " ++ c.1 ++ " has a type with a field name that needs quotes")

/-! ## The query -/

/-- 意味: 依存先のテーブル 1 つの行を、契約の入力の列にそろえて読む問い合わせ。 -/
def partOf (cols : List InputColumn) (t : String) : String :=
  "select " ++ ", ".intercalate (("'" ++ t ++ "' as `source`") :: cols.map fun c =>
    (if c.table = t then "`" ++ c.column ++ "`" else "cast(null as " ++ c.type.text ++ ")") ++ " as `" ++ c.name ++ "`") ++ " from `" ++ t ++ "`"

/-- 意味: 依存先が 1 つも無いときの、行の無い入力の表。 -/
def noInput : String := "select '' as `source` limit 0"

/-- 意味: プログラムが作るテーブル `n` の代わりに解析する問い合わせ。契約 `c` の相手を、依存先 `deps` のすべての行を合わせた表に対して呼ぶ。契約の
形か入力の列が合わなければ、その理由。 -/
def standIn (c : ContractDecl) (deps : List String) (n : String) : Except String String :=
  let deps := deps.eraseDups
  let fault (m : String) : Except String String := .error ("the contract of node:" ++ n ++ ": " ++ m)
  match c.form with
  | .table input _ =>
    if properTable n = true ∧ deps.all plainSource = true then
      if c.consts = [] ∧ c.inputs.length = input.length then
        match c.inputs.zip input with
        | ("source", .string) :: cols =>
          match cols.mapM (inputColumn deps) with
          | .error m => fault m
          | .ok cols =>
            let parts := if deps = [] then [noInput] else deps.map (partOf cols)
            .ok ("select * from `node:" ++ n ++ "`((" ++ " union all ".intercalate parts ++ "))")
        | _ => fault "the first input column is source, of type STRING: the name of the table the row comes from"
      else fault "it has constant arguments, or as many names as types are missing for the input columns (inputs)"
    else fault "the name of the table or of a declared dependency is not of the form project.dataset.table (or, for a dependency, project.dataset.INFORMATION_SCHEMA.view), each part made of letters, digits, _, dashes and spaces (a project: letters, digits and dashes)"
  | _ => fault "the program that makes a table takes the rows of the dependencies as one table: write the form table"

/-- 意味: プログラムが作るテーブルに契約が無いことの、断る理由の名前。診断（`Flowtract.Assess`）は、この名前で、契約を書けばよい場合を見分ける。 -/
def programFeature : String := "program without an external contract"

/-- 意味: ノードについて解析する SQL。コンパイル済み SQL。SQL が無く、プログラムがテーブルを作るなら、契約から書いた問い合わせ（`standIn`）。
契約が無いとき、依存先が契約の相手の関数かモデルであるときは断る。 -/
def queryOf (cs : List ContractDecl) (n : RawNode) : M String :=
  match n.external with
  | none =>
    match n.compiledSql with
    | some sql => .ok sql
    | none => stopFailed ("node " ++ n.name ++ " has no compiled SQL")
  | some _ =>
    if queryOnly n = true ∧ n.kind = .table then
      match cs.find? fun c => c.callee = nodeCallee n.name with
      | none =>
        stopUnsupported n.name programFeature
          ("a program makes this table, not a query. Flowtract does not read the program; declare an external contract of the form table with the callee node:" ++
            n.name ++ " that says what the rows of the table are")
      | some c =>
        match n.declaredDeps.find? (isExternal cs) with
        | some d =>
          stopUnsupported n.name "program that depends on a model or a routine"
            ("the declared dependency " ++ d ++ " is a function or a model of an external contract. What the program does with it cannot be seen; this is not supported")
        | none =>
          match standIn c n.declaredDeps n.name with
          | .ok sql => .ok sql
          | .error m => stopInput m
    else
      stopUnsupported n.name "program with statements around it"
        "the node is made by a program and has an update, statements before or after it, or columns the artifact constrains; this is not supported"

/-- The nodes with the SQL that is analysed for them. -/
def nodeSqls (cs : List ContractDecl) (nodes : List RawNode) : M (List (RawNode × String)) :=
  nodes.mapM fun n =>
    match queryOf cs n with
    | .ok sql => .ok (n, sql)
    | .error e => .error e

/-! ## What is confirmed outside -/

/-- Handed over as facts of the node (`Delivered.statementPremises`; the kind in the report is `statementSuccess`, whose name fits
only the fourth text exactly).

意味: プログラムが作るテーブルについて、いつでも外部で確認すること。 -/
def externalTexts : List String :=
  [ "A program makes this table (a materialization of the project is one too, whatever SQL the model has), and Flowtract does not read the program. That the rows it leaves in the table satisfy the external contract node:<this table>, for every content of the declared dependencies and on every path of a run (first creation, a later run, a full refresh), and that it ends without an error wherever the contract permits no failure, is confirmed outside.",
    "The program reads nothing but the declared dependencies and values that do not change, or the contract permits every result that anything else it reads can cause (the time, a table that is not declared, the rows this table had before the run, a service, a random number). A dependency can change while the program runs, and the model gives each one content, those of all dependencies at one moment: the table then still satisfies the contract for contents that all its dependencies had together at one moment of that time. For a view that means what a query of the view would have given at that moment. A column the program reads and the contract does not name, or names with another type than the table has, is not visible to the contract as it is: the contract then permits every result its values can cause and does not state that the same input gives the same result.",
    "The program, and whatever it starts, changes no table, view, model or function that the closure of the target reads or writes, except the table of this node. The artifact does not say what a program writes.",
    "When the tool counts the node as successful, the program has ended normally (of a job on a Dataproc cluster dbt takes only the state ERROR for a failure, not a cancelled one) and the table was replaced as a whole by the result. The table then has exactly the output columns of the contract, in this order and with these types, also where a table with other columns was there before.",
    "The program that runs is the one in the artifact, with the same parameters: dbt uploads the code to <dataset>/<table>.py in a bucket, a name without the project, so that another run or another project can replace it before it is run, and Dataform runs jitCode with the jitData and the project configuration of the compile result. The libraries, the runtime and the services it uses behave as the contract says. Of a materialization of the project neither its macro nor what this macro calls is part of the identification of the implementation: after a change of them the contract is to be confirmed again." ]

/-- 意味: ノードについて、いつでも外部で確認すること。SQL から作るノードでは空。 -/
def externalNotes (n : RawNode) : List String := if n.external.isSome = true then externalTexts else []

/-! ## What is known -/

/-- 題名: SQL のあるノードでは、成果物にあるコンパイル済み SQL が、そのまま解析される

変数:
* `cs` — 契約の並び
* `n` — SQL から作るノード。例: `mart.valid_orders`
* `sql` — そのコンパイル済み SQL -/
theorem queryOf_sql (cs : List ContractDecl) (n : RawNode) (sql : String) (he : n.external = none) (hs : n.compiledSql = some sql) :
    queryOf cs n = .ok sql := by
  unfold queryOf
  simp only [he, hs]

theorem queryOf_compiled {cs : List ContractDecl} {n : RawNode} {sql : String} (h : queryOf cs n = .ok sql) (he : n.external = none) :
    n.compiledSql = some sql := by
  unfold queryOf at h
  rw [he] at h
  cases hs : n.compiledSql with
  | none => rw [hs] at h; cases h
  | some s => rw [hs] at h; cases h; rfl

/-- 題名: プログラムが作るテーブルについて解析されるのは、そのテーブルの名前を相手とする宣言された契約から書いた問い合わせだけである

**Where the artifact has a program, a query is analysed only on the ground of a declared contract whose callee is this very table**, for a
plain table without anything around it, and never where a dependency is a function or a model. The query is a function of the contract, the
declared dependencies and the name.

述べていないこと: プログラムが契約を満たすこと。それは外部で確認する。

変数:
* `cs` — 契約の並び
* `n` — プログラムが作るノード。例: Python のモデル `mart.py_order_counts`
* `sql` — 解析する問い合わせ
* `c` — このテーブルの契約 -/
theorem queryOf_contract {cs : List ContractDecl} {n : RawNode} {sql : String} (he : n.external.isSome = true) (h : queryOf cs n = .ok sql) :
    ∃ c ∈ cs, c.callee = nodeCallee n.name ∧ standIn c n.declaredDeps n.name = .ok sql ∧ n.kind = .table ∧ queryOnly n = true ∧
      ∀ d ∈ n.declaredDeps, isExternal cs d = false := by
  unfold queryOf at h
  split at h
  · rename_i hn
    simp [hn] at he
  · split at h
    · rename_i hk
      split at h
      · cases h
      · rename_i c hc
        split at h
        · cases h
        · rename_i hd
          split at h
          · rename_i s hs
            cases h
            exact ⟨c, List.mem_of_find?_eq_some hc, by simpa using List.find?_some hc, hs, hk.2, hk.1,
              fun d hm => Bool.eq_false_iff.2 (List.find?_eq_none.1 hd d hm)⟩
          · cases h
    · cases h

/-- 題名: プログラムが作るテーブルに契約が無ければ、解析する問い合わせは無く、変換は進まない

変数:
* `cs` — 契約の並び
* `n` — プログラムが作るノード。例: 契約の無い Python のモデル
* `sql` — 問い合わせ -/
theorem queryOf_missing (cs : List ContractDecl) (n : RawNode) (he : n.external.isSome = true)
    (hc : ∀ c ∈ cs, c.callee ≠ nodeCallee n.name) (sql : String) : queryOf cs n ≠ .ok sql := fun h => by
  obtain ⟨c, hm, h1, -⟩ := queryOf_contract he h
  exact hc c hm h1

/-- 題名: 解析する問い合わせは、プログラムの中身によらない

The code has no influence on the formal model; it is only identified. So nothing Flowtract reports can rest on what the code says.

変数:
* `cs` — 契約の並び
* `n` — ノード
* `a`、`b` — 2 つのプログラム -/
theorem queryOf_code (cs : List ContractDecl) (n : RawNode) (a b : String) :
    queryOf cs { n with external := some a } = queryOf cs { n with external := some b } := rfl

theorem externalNotes_of {n : RawNode} (h : n.external.isSome = true) : externalNotes n = externalTexts := ite_eq_left h

end Flowtract.Translate
