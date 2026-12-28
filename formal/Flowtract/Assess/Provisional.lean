import Flowtract.Assess.Walk
import Flowtract.Translate

/-!
# Flowtract.Assess.Provisional — looking behind a function the analyzer does not know

The analyzer rejects a statement that calls a function it does not know, and then there is no tree:
nothing else of the statement can be seen. For the diagnosis only, such a function is declared to the analyzer
beside what `translate` declares. There are two kinds of declarations:

* **with the type the project writes** (`madeIn`): a statement of the project makes the function and writes the type of its result, or the
  columns of its table. An external contract has to state the same types (`Translate.TypesStated`), so this is no guess. There is one attempt, and the output
  columns are passed on;
* **with a guess**, where no such statement is seen or it writes no type: a scalar or an aggregate function with a result type that is tried out. What
  depends on that type is not known, and the output columns are not passed on.

With a guess the arguments are not checked: any type is accepted. In the other case their number and types are those the statement writes, and only what it writes as `ANY TYPE` accepts every type.

Neither is ever a ground for "within the range". The diagnosis of such a query is never that of a
converted one, the requests have identifiers of their own, and the verdict of a target is the
conversion of `translate`, whose requests declare only what the project declares (`result_inRange_translates`). A table function of which the project
writes no columns is not declared: its columns, which the query names, are not known.
-/

namespace Flowtract.Assess.Provisional

open Flowtract.Proto (Msg Val)

/-- 意味: 仮に宣言した関数の、解析器でのグループの名前。答えの木で、仮の宣言と分かるようにする。 -/
def group : String := "flowtract_provisional"

/-- 意味: 宣言する関数の結果。

* `guess` — 型の仮定。例: `INT64`
* `value` — 関数を作る文の書いた、結果の型と、引数のそれぞれの型
* `rows` — 表関数を作る文の書いた、結果の列と、引数のそれぞれの型か、表の列 -/
inductive Outcome where
  | guess (type : String)
  | value (params : List Translate.WrittenType) (t : GoogleSql.Core.SqlType)
  | rows (params : List Translate.WrittenType) (cols : List (String × GoogleSql.Core.SqlType))
  deriving DecidableEq

/-- 意味: 結果が、仮定ではなく、関数を作る文の書いたものであること。 -/
def Outcome.stated : Outcome → Bool
  | .guess _ => false
  | _ => true

/-- 意味: 結果が表であること。 -/
def Outcome.isTable : Outcome → Bool
  | .rows .. => true
  | _ => false

/-- 意味: 解析器に宣言する関数。名前の部分の並び（引用された部分は 1 つ）、集計関数か、結果。 -/
structure Declared where
  path : List String
  aggregate : Bool := false
  result : Outcome
  deriving DecidableEq

/-- 意味: どの宣言の結果も、関数を作る文の書いたものであること。 -/
def allStated (ds : List Declared) : Bool := ds.all (·.result.stated)

/-- 意味: 結果の型として試すもの。前から順に試す。最初の INT64 は、対応している型なので、仮定が原因で
「対応していない型」が現れることが無い。 -/
def results : List String := ["INT64", "STRING", "BOOL", "DOUBLE", "TIMESTAMP", "DATE", "JSON"]

/-- The parts of a name as the analyzer writes it: separated by points outside back quotes. -/
def pathOf (name : String) : List String :=
  let step := fun (s : List String × List Char × Bool) (c : Char) =>
    if c == '`' then (s.1, s.2.1, !s.2.2)
    else if c == '.' && !s.2.2 then (s.1 ++ [String.ofList s.2.1.reverse], [], false)
    else (s.1, c :: s.2.1, s.2.2)
  let (parts, last, _) := name.toList.foldl step ([], [], false)
  parts ++ [String.ofList last.reverse]

example : pathOf "`p-1`.d.f" = ["p-1", "d", "f"] := by decide +kernel
example : pathOf "`p.d.f`" = ["p.d.f"] := by decide +kernel

/-! ## What the project writes -/

/-- 意味: SQL の文字列 `text` の中の、`fn` という名前の関数を作る文のそれぞれについて、集計関数か、表関数かと、書いた型。型を読めない文では「なし」。 -/
def madeIn (fn text : String) : List (Option (Bool × Bool × Translate.WrittenTypes)) :=
  (Translate.plainStatements text).flatMap fun s => (Adapter.suffixes (Translate.pieceWords s)).filterMap fun ws =>
    match (Adapter.afterCreateFunction ["table", "aggregate"] ws).bind Adapter.pathAt with
    | some (n, _) =>
      if !GoogleSql.mayName n fn then none else
        let only (kind : String) : Bool := (Adapter.afterCreateFunction [] ws).isNone && (Adapter.afterCreateFunction [kind] ws).isSome
        some ((Translate.signatureOf ws).map fun w => (only "aggregate", only "table", w))
    | none => none

/-- 意味: 作り手のそれぞれの SQL（`texts`）が、`fn` という名前の関数を作る文の書いたこと。どの作り手にも読める文があり、どの文も同じことを書いているときだけ。 -/
def agreed (fn : String) (texts : List (List String)) : Option (Bool × Bool × Translate.WrittenTypes) :=
  let found := texts.map fun l => l.flatMap (madeIn fn)
  if found.any (·.isEmpty) then none else
  match found.flatten.eraseDups with
  | [some x] => some x
  | _ => none

#guard (agreed "p.d.f" [["BEGIN SELECT 1; CREATE OR REPLACE FUNCTION `p.d`.f(x INT64) RETURNS FLOAT64 LANGUAGE js AS r\"\"\"return ';';\"\"\"; END"]]).map (fun x => (x.1, x.2.1, x.2.2.returns)) ==
    some (false, false, some (.type .float64)) &&
  (agreed "p.d.f" [["CREATE FUNCTION p.d.f() RETURNS INT64 AS (1)"], ["CREATE FUNCTION p.d.f() RETURNS STRING AS ('')"]]).isNone && (agreed "p.d.f" [["CREATE FUNCTION p.d.g() AS (1)"]]).isNone &&
  (agreed "p.d.f" [["CREATE TABLE FUNCTION p.d.f(t TABLE<x INT64>, k INT64) RETURNS TABLE<y DATE> AS (SELECT 1)"]]).map (fun x => (x.1, x.2.1, x.2.2.returns)) == some (false, true, some (.table [("y", .date)]))

/-- 意味: 解析器が知らない関数 `path` の宣言。`table` は、解析器が表関数として探したこと。`made` は、プロジェクトの文が書いたこと（`agreed`）。型が書いてあれば、それを結果とする。
無ければ、型を仮定する。表関数の列は仮定しないので、列が書いてなければ「なし」。 -/
def declare (made : Option (Bool × Bool × Translate.WrittenTypes)) (table : Bool) (path : List String) : Option Declared :=
  let guess (aggregate : Bool) : Option Declared := if table then none else (results.head?).map fun r => ⟨path, aggregate, .guess r⟩
  match made with
  | none => guess false
  | some (aggregate, isTable, w) =>
    if isTable != table then guess false else
    match w.returns with
    | some (.type t) => if table then none else some ⟨path, aggregate, .value (w.params.map (·.2)) t⟩
    | some (.table cols) => if table && !cols.isEmpty then some ⟨path, false, .rows (w.params.map (·.2)) cols⟩ else guess false
    | _ => guess aggregate

/-! ## Contracts on trial

A script is read statement by statement, and what one statement makes decides what the next one means. So the rest of a script is looked at by the conversion itself, with a contract that states what
the statement that makes the function writes, and promises nothing. Any contract the author can declare has the same types (`Translate.TypesStated`). -/

/-- 意味: 関数 `fn` を作る文の書いたこと `x`（`agreed`）から、診断のためだけに作る契約。何も約束せず、失敗も許す。型を書いていない引数か結果（`ANY TYPE` を含む）があるか、表でない引数の後に表があれば、契約が決まらないので「なし」。 -/
def contractOf (fn : String) (x : Bool × Bool × Translate.WrittenTypes) : Option Translate.ContractDecl :=
  let (aggregate, isTable, w) := x
  let type : Translate.WrittenType → Option GoogleSql.Core.SqlType := fun | .type t => some t | _ => none
  let table : Translate.WrittenType → Bool := fun | .table _ => true | _ => false
  let made (form : GoogleSql.Core.Form) (consts : List GoogleSql.Core.SqlType) (inputs : List String) : Translate.ContractDecl :=
    { index := 0, callee := { fn }, form, consts, inputs, rows := {}, same := none, digest := "" }
  match isTable, w.returns with
  | false, some (.type r) => (w.params.mapM (type ·.2)).map fun ps => made (if aggregate then .aggregate ps r else .scalar ps r) [] []
  | true, some (.table (c :: cols)) =>
    if ((w.params.map (table ·.2)).dropWhile id).any id then none else
    (w.values.mapM (type ·.2)).map fun vs =>
      made (match w.tables.map (·.map (·.2)) with | [is] => .table is (c :: cols) | iss => .tables iss (c :: cols)) vs (w.tables.flatten.map (·.1))
  | _, _ => none

/-- 意味: 契約の相手が `fn` と `variant` である JavaScript の一時的な関数を作る文の答え `m` から、同じように作る契約。 -/
def contractOfCode (fn variant : String) (m : Msg) : Option Translate.ContractDecl := do
  let f ← Walk.firstOf "googlesql.ResolvedCreateFunctionStmtProto" m
  let ts ← ((GoogleSql.Tree.oneMsg f "signature").bind GoogleSql.Tree.parameterTypes?).bind (·.mapM GoogleSql.Tree.Ty.sql?)
  let r ← ((GoogleSql.Tree.oneMsg f "return_type").bind (GoogleSql.Tree.ty.parse · |>.toOption)).bind GoogleSql.Tree.Ty.sql?
  some { index := 0, callee := { fn, variant }, form := .scalar ts r, consts := [], rows := {}, same := none, digest := "" }

/-- 意味: 試す契約 `cs` に `c` を加えたもの。同じ相手の契約がもうあれば「なし」。`own` は、プロジェクトの契約。加えると、契約の並びを宣言できない理由（`Translate.refusals`）が生じるなら「なし」。 -/
def withTrial (own cs : List Translate.ContractDecl) (c : Translate.ContractDecl) : Option (List Translate.ContractDecl) :=
  let faults (l : List Translate.ContractDecl) : Nat := (Translate.refusals (l.filter (!·.made))).length
  if (own ++ cs).any (·.callee == c.callee) then none else
  let cs' := cs ++ [{ c with index := own.length + cs.length }]
  if faults own < faults (own ++ cs') then none else some cs'

/-- 意味: `k` 回目の試みの要求の名前に付ける、初めの部分。ほかの要求の名前と区別する。 -/
def trialMark (k : Nat) : String := "trial:" ++ toString k ++ ":"

/-- 意味: 説明の文から、宣言の名前に付けた `group` を除いたもの。解析器の説明は、名前を大文字で書くことがある。 -/
def plainText (s : String) : String :=
  "".intercalate (("".intercalate (s.splitOn (group ++ ":"))).splitOn (group.toUpper ++ ":"))

/-- 意味: 宣言を加えた解析を解析器が断ったときの説明。断りが、宣言した関数の名前を挙げるなら、宣言のしかたによる断りかもしれないと添える。 -/
def rejectedText (s : String) : String :=
  let t := plainText s
  if t = s then s else t ++ " (For this analysis the function was declared from the types its statement writes, and an argument written as ANY TYPE takes every type. Compare the call with that statement: either can be wrong.)"

/-- **By what the reason is about, never by its words.** A reason about another function, or about anything else, is not this one, whatever names its text holds.

意味: 断る理由が、宣言した関数 `ds` のどれかに契約が無いというだけのものであること。解析器の答えの中の名前は、宣言した名前の最後の部分である。表関数のほかは、その前に `group` が付くので、
宣言した関数だと分かる。表関数には付かないので、表関数に契約が無いという形の理由だけを、名前で比べる。`known` は、契約のある関数の名前。そのどれかが同じ部分で終わるか、宣言した表関数の 2 つが同じ部分で終われば、
どの関数の理由か決まらないので、「真」としない（理由は挙がる）。 -/
def lacking (known : List String) (ds : List Declared) : GoogleSql.Tree.ReadRefusal → Bool
  | .function n _ => n.startsWith (group ++ ":")
  | .external form n => if form = "table function" then (ds.filter fun d => d.result.isTable && d.path.getLast? == some n).length == 1 && !known.any fun f => Feature.upper ((pathOf f).flatMap (·.splitOn ".") |>.getLastD "") == Feature.upper n else n.startsWith (group ++ ":")
  | _ => false

/-! ## What is given to the analyzer -/

private def argument (kind : String) (type : List (String × List Val)) (options : List (String × List Val)) (n : Int) : Val :=
  .msg (.mk "googlesql.FunctionArgumentTypeProto"
    ([("kind", [.enum kind])] ++ type ++ options ++ [("num_occurrences", [.int n])]))

/-- 意味: 関数を作る文が型 `w` を書いた引数の、解析器への書き方。`ANY TYPE` は、どの型でもよい。表は、書かれた列を持てばよく、ほかの列があってもよい。 -/
def writtenArgument : Translate.WrittenType → Msg
  | .type t => Translate.argMsg "ARG_KIND_EXPR_FIXED" "REQUIRED" (some t) []
  | .any => Translate.argMsg "ARG_KIND_EXPR_ARBITRARY" "REQUIRED" none []
  | .table cols => .mk "googlesql.FunctionArgumentTypeProto"
    [("kind", [.enum "ARG_KIND_RELATION"]), ("num_occurrences", [.int (-1)]),
      ("options", [.msg (.mk "googlesql.FunctionArgumentTypeOptionsProto" [("cardinality", [.enum "REQUIRED"]),
        ("relation_input_schema", [.msg (.mk "googlesql.TVFRelationProto" [("column", Translate.columnMsgs "googlesql.TVFRelationColumnProto" cols), ("is_value_table", [.bool false])])]),
        ("extra_relation_input_columns_allowed", [.bool true])])])]

/-- 意味: 表関数でない関数の宣言の、解析器への書き方。引数は、作る文が型を書いていれば（`params`）その型と数で、分からなければ、どの型でも、いくつでもよい。集計関数は、`OVER` と、引数の中の `ORDER BY` などを付けて呼んでもよい。
それが対応範囲にあるかは、変換が決める。BigQuery がその呼び出しを受け付けるかは、分からない。 -/
def functionProto (name : String) (aggregate : Bool) (params : Option (List Translate.WrittenType)) (type : Msg) : Msg :=
  .mk "googlesql.FunctionProto"
    ([("name_path", [.str name]), ("group", [.str group]), ("mode", [.enum (if aggregate then "AGGREGATE" else "SCALAR")]),
     ("signature", [.msg (.mk "googlesql.FunctionSignatureProto"
       [("argument", match params with
          | some ps => ps.map (.msg ∘ writtenArgument)
          | none => [argument "ARG_KIND_EXPR_ARBITRARY" []
            [("options", [.msg (.mk "googlesql.FunctionArgumentTypeOptionsProto" [("cardinality", [.enum "REPEATED"])])])] (-1)]),
        ("return_type", [argument "ARG_KIND_EXPR_FIXED"
          [("type", [.msg type])] [] 1]),
        ("context_id", [.int 1])])])] ++
      if aggregate then [("options", [.msg (.mk "googlesql.FunctionOptionsProto"
        ([("supports_over_clause", [.bool true]), ("window_ordering_support", [.enum "ORDER_OPTIONAL"])] ++
          ["supports_window_framing", "supports_order_by", "supports_limit", "supports_null_handling_modifier", "supports_having_modifier"].map (·, [.bool true])))])] else [])

/-- 意味: 表関数の宣言の、解析器への書き方。引数は、作る文の書いた型のもの（`writtenArgument`）。結果の列は `cols`。 -/
def tableProto (name : String) (params : List Translate.WrittenType) (cols : List (String × GoogleSql.Core.SqlType)) : Msg :=
  let relation (options : List (String × List Val)) : Msg := .mk "googlesql.FunctionArgumentTypeProto"
    [("kind", [.enum "ARG_KIND_RELATION"]), ("num_occurrences", [.int (-1)]),
      ("options", [.msg (.mk "googlesql.FunctionArgumentTypeOptionsProto" ([("cardinality", [.enum "REQUIRED"])] ++ options))])]
  .mk "googlesql.TableValuedFunctionProto"
    [("name_path", [.str name]), ("type", [.enum "BASIS_TVF"]),
     ("signatures", [.msg (Translate.signatureMsg
       (params.map writtenArgument)
       (relation [("relation_input_schema", [.msg (.mk "googlesql.TVFRelationProto"
         [("column", Translate.columnMsgs "googlesql.TVFRelationColumnProto" cols), ("is_value_table", [.bool false])])])]) 1)])]

/-- 意味: 宣言を置く、カタログの項目と、その書き方。 -/
def Declared.entry (d : Declared) (name : String) : String × Msg := match d.result with
  | .guess r => ("custom_function", functionProto name d.aggregate none (GoogleSql.Analyzer.simpleType ("TYPE_" ++ r)))
  | .value ps t => ("custom_function", functionProto name d.aggregate (some ps) (Translate.typeMsg t))
  | .rows ps cols => ("custom_tvf", tableProto name ps cols)

private def set (m : Msg) (field : String) (vs : List Val) : Msg :=
  .mk m.type (if (m.get? field).isSome then m.fields.map fun f => if f.1 == field then (field, vs) else f
    else m.fields ++ [(field, vs)])

/-- 意味: カタログに、名前の部分の並びのとおりの場所で関数を加える。途中のカタログが無ければ作る。 -/
def insert (d : Declared) : List String → Msg → Msg
  | [], cat => cat
  | [name], cat =>
    let (field, m) := d.entry name
    set cat field (((cat.get? field).getD []) ++ [.msg m])
  | c :: rest, cat =>
    let subs := (cat.get? "catalog").getD []
    let named : Val → Bool
      | .msg m => m.get? "name" == some [.str c]
      | _ => false
    let subs := if subs.any named then subs else subs ++ [.msg (GoogleSql.Analyzer.catalogProto c [] [] [])]
    set cat "catalog" (subs.map fun s => match s with
      | .msg m => if named s then .msg (insert d rest m) else s
      | _ => s)

/-- 意味: `translate` と同じ解析の要求に、仮の宣言だけを加えたもの。 -/
def request (tables : List Schema.Table) (cs : List Translate.ContractDecl) (sql : String) (ds : List Declared) :
    Except (List Translate.AskRefusal) Msg := do
  let m ← Translate.ask (GoogleSql.Tree.scriptSettings GoogleSql.Analyzer.settings) tables cs sql
  match m.get? "simple_catalog" with
  | some [.msg cat] => pure (set m "simple_catalog" [.msg (ds.foldl (fun c d => insert d d.path c) cat)])
  | _ => pure m

/-- 意味: 後ろから並べた宣言のうち、最初の仮定した型を、次の候補にしたもの。文の書いた型は変えない。仮定が無いか、候補が尽きれば「なし」。 -/
def advance : List Declared → Option (List Declared)
  | [] => none
  | d :: ds => match d.result with
    | .guess r => ((results.dropWhile (· != r)).tail.head?).map fun r => { d with result := .guess r } :: ds
    | _ => (advance ds).map (d :: ·)

/-- 意味: 解析器の答え 1 つの後に試す宣言。知らない関数がまた 1 つ見つかり、宣言できれば（`new`）、それを加える。そうで
なければ、最後に仮定した型を、次の候補にする（`advance`）。候補が尽きるか、どの型も文の書いたものなら「なし」。 -/
def next (ds : List Declared) (new : Option Declared) : Option (List Declared) :=
  match new with
  | some d => if ds.any (·.path == d.path) then none else some (ds ++ [d])
  | none => (advance ds.reverse).map (·.reverse)

/-- 題名: 結果の型がどれも関数を作る文の書いたものなら、別の型は試さない

**A type the project writes is the only attempt.**

変数:
* `ds` — 宣言した関数 -/
theorem stated_once {ds : List Declared} (h : allStated ds = true) : next ds none = none := by
  have key : ∀ l : List Declared, (∀ d ∈ l, d.result.stated = true) → advance l = none := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons d l ih =>
      intro h
      have hd := h d List.mem_cons_self
      have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      cases e : d.result <;> simp_all [advance, Outcome.stated]
  simp only [next, key ds.reverse fun d hd => List.all_eq_true.1 h d (List.mem_reverse.1 hd), Option.map_none]

/-! ## What the analysis shows about a call

Material for writing a contract. The types of the arguments come from the analysis. The type of the result is known only where a statement of the project
writes it; otherwise the one the analysis passed with is a guess of `results`. -/

/-- 意味: 解析器が知らない関数の呼び出し 1 つについて、解析から分かったこと。

* `path` — 関数の名前の部分の並び
* `written` — SQL に書かれている呼び出し。場所が分からなければ「なし」
* `arguments` — 引数の型。例: `INT64`。`NULL` とだけ書いた引数は、解析器の決める型になる
* `settled` — 引数の型が、仮定した型に左右されないか。知らない関数の呼び出しがほかに無いか、どの結果の型も関数を作る文の書いたものであるときだけ真
* `result` — 結果の型。`known` なら、関数を作る文の書いたもの。そうでなければ、解析が通ったときに仮定していたもので、結果の型が分かったという意味ではない -/
structure Call where
  path : List String
  written : Option String
  arguments : List String
  settled : Bool
  result : String
  known : Bool

def Call.name (c : Call) : String := ".".intercalate c.path

/-- 意味: 式の型の名前。 -/
def typeText (e : Msg) : String :=
  match ((Walk.firstOf "googlesql.ResolvedExprProto" e).bind (GoogleSql.Tree.oneMsg · "type")).bind
      (GoogleSql.Tree.ty.parse · |>.toOption) with
  | some t => (t.sql?.map GoogleSql.Core.SqlType.text).getD t.show
  | none => "not known"

/-- 意味: 宣言した関数のうち、表関数でないものの、文の中の呼び出しのすべて。最後の部分が同じ名前の関数が 2 つあると、答えからは区別できないので、挙げない。 -/
def calls (ds : List Declared) (sql : String) (m : Msg) : List Call :=
  let all := (GoogleSql.Tree.callsOf m).filter fun c =>
    (GoogleSql.Tree.calledName c).any fun x => ds.any fun d => x.1 == group ++ ":" ++ d.path.getLastD ""
  all.filterMap fun c =>
    match (GoogleSql.Tree.calledName c).map fun x => ds.filter fun d => x.1 == group ++ ":" ++ d.path.getLastD "" with
    | some [d] => some
        { path := d.path, settled := all.length == 1 || allStated ds, known := d.result.stated
          result := match d.result with
            | .guess r => r
            | .value _ t => t.text
            | .rows .. => "a table"
          written := (GoogleSql.Tree.placeOf c).bind (GoogleSql.Tree.textAt sql)
          arguments := ((c.get? "argument_list").getD []).filterMap fun
            | .msg a => some (typeText a)
            | _ => none }
    | _ => none

/-- 意味: 1 つのクエリで試す回数の上限。 -/
def attempts : Nat := 24

end Flowtract.Assess.Provisional
