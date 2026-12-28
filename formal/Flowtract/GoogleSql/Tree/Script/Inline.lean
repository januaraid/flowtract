import Flowtract.GoogleSql.Analyzer.Request
import Flowtract.GoogleSql.Tree.Read
import Flowtract.GoogleSql.Tree.Zone
import Flowtract.GoogleSql.Tree.Script.Items

/-!
# Flowtract.GoogleSql.Tree.Script.Inline — the calls of functions a script defines

A function that a script makes with `CREATE TEMP FUNCTION f(x T) AS (body)` is an abbreviation: a call of it is replaced by the body with
the arguments in the places of the parameters, before the rules read the answer (`inlined`). What an evaluation of the arguments may
do has to stay possible, whether the body needs them or not. So:

* the columns that the body makes itself (the variables of a `WITH` expression) get new numbers first (`shifted`). The analyzer counts the
  columns of every statement from 1, so the numbers of a body and those of the statement that calls it are otherwise the same ones, and a
  variable of the body would take the place of a column of the caller. `body_apart` and `bodies_apart` say that the new numbers are nobody else's;
* arguments that are columns, constants, variables or parameters of a function around it go directly into the body: they cannot fail
  and always have the same value;
* the other arguments become the variables of a `WITH` expression around the body: `WITH(x AS argument, …, body)`. Its meaning
  (`Tree.WithDirect`) computes every argument once and keeps its errors, whether the body needs it or not; and a guard around the call protects
  arguments and body as it protects a `WITH` expression. An argument may contain subqueries and other calls.

A function that stays after the script (`CREATE OR REPLACE FUNCTION p.d.f`) is replaced in the same way (`ScopeFun.lasting?`).

A call stays as it is, and is then refused as an unknown function, if it is written with SAFE or with a hint. The body may contain no query: its
scans carry lists of column numbers of their own.

What a call means is defined beside it (`FunDef.Ev`, `Script.Called`): every argument has one value in the whole body, also where it is `RAND()`.
That nothing such a call may give is lost by the form above is proved for the calls `Script.Kept` accepts; the others are refused. The documents do not say
in which order arguments and body are evaluated, or how often an argument is; that BigQuery means this by a call is trusted and stated in
the trust statements (`Translate.trustStatements`).

This file also has the functions that replace parts of an answer; `Script.Read` uses them for variables.
-/

namespace Flowtract.GoogleSql.Tree

open Proto (Msg Val)

/-! ## Replacing parts of a message -/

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

mutual
/-- 意味: `f` に当てはまるメッセージの数。`stop` のメッセージの中は数えない。 -/
def tally (stop f : Msg → Bool) : Msg → Nat
  | .mk t fs => if f (.mk t fs) then 1 + (if stop (.mk t fs) then 0 else tallyF stop f fs) else if stop (.mk t fs) then 0 else tallyF stop f fs
def tallyF (stop f : Msg → Bool) : List (String × List Val) → Nat
  | [] => 0
  | (_, vs) :: rest => tallyV stop f vs + tallyF stop f rest
def tallyV (stop f : Msg → Bool) : List Val → Nat
  | [] => 0
  | .msg m :: vs => tally stop f m + tallyV stop f vs
  | _ :: vs => tallyV stop f vs
end

mutual
/-- 意味: メッセージを、中のものから順に `f` で置き換える。`n` は、`f` が順に受け渡すもの。これから使う列の番号など。 -/
def rebuild {σ : Type} (f : σ → Msg → Msg × σ) : Msg → σ → Msg × σ
  | .mk t fs, n =>
    let x := rebuildF f fs n
    f x.2 (.mk t x.1)
def rebuildF {σ : Type} (f : σ → Msg → Msg × σ) : List (String × List Val) → σ → List (String × List Val) × σ
  | [], n => ([], n)
  | (g, vs) :: rest, n =>
    let x := rebuildV f vs n
    let y := rebuildF f rest x.2
    ((g, x.1) :: y.1, y.2)
def rebuildV {σ : Type} (f : σ → Msg → Msg × σ) : List Val → σ → List Val × σ
  | [], n => ([], n)
  | .msg m :: vs, n =>
    let x := rebuild f m n
    let y := rebuildV f vs x.2
    (.msg x.1 :: y.1, y.2)
  | v :: vs, n =>
    let y := rebuildV f vs n
    (v :: y.1, y.2)
end

/-- A scan inside an expression: the rows of a subquery, which has its own reads of variables. -/
def isScan (m : Msg) : Bool := m.type == "googlesql.AnyResolvedScanProto"

/-- 意味: 走査を、答えと同じ形で書いたもの。 -/
def scanMsg (arm type : String) (cols : List Val) (fs : List (String × List Val)) : Msg :=
  .mk "googlesql.AnyResolvedScanProto" [(arm, [.msg (.mk type
    (("parent", [.msg (.mk "googlesql.ResolvedScanProto" (if cols.isEmpty then [] else [("column_list", cols)]))]) :: fs))])]

/-- FROM is not written: one row without columns. -/
def singleRowMsg : Msg := scanMsg "resolved_single_row_scan_node" "googlesql.ResolvedSingleRowScanProto" [] []

/-- A computed column with the number `n`. -/
def columnMsg (n : Nat) (type : Msg) : Msg :=
  .mk "googlesql.ResolvedColumnProto" [("column_id", [.int n]), ("table_name", [.str "$query"]), ("name", [.str "value"]), ("type", [.msg type])]

/-- 意味: `(SELECT e FROM input)`。`params` は、外の列のうち、中で読むもの。`n` は、出力の列の番号。 -/
def valueOf (n : Nat) (type e : Msg) (params : List Val) (input : Msg) : Msg :=
  let col := columnMsg n type
  .mk "googlesql.AnyResolvedExprProto" [("resolved_subquery_expr_node", [.msg (.mk "googlesql.ResolvedSubqueryExprProto"
    ([("parent", [.msg (.mk "googlesql.ResolvedExprProto" [("type", [.msg type])])]), ("subquery_type", [.enum "SCALAR"])] ++
     (if params.isEmpty then [] else [("parameter_list", params)]) ++
     [("subquery", [.msg (scanMsg "resolved_project_scan_node" "googlesql.ResolvedProjectScanProto" [.msg col]
       [("expr_list", [.msg (.mk "googlesql.ResolvedComputedColumnProto" [("column", [.msg col]), ("expr", [.msg e])])]),
        ("input_scan", [.msg input])])])]))])]

/-! ## Functions -/

/-- 意味: 変数や関数の引数の名前は、大文字と小文字を区別しない。 -/
def sameName (a b : String) : Bool := a.map Char.toLower == b.map Char.toLower

/-- **A function of a script.**

意味: スクリプトが作った関数。`body` は、解析器の答えの中の、本体の式。中で呼ぶ関数は、もう置き換えてある。 -/
structure ScopeFun where
  name : String
  params : List (String × Ty)
  type : Ty
  body : Msg

/-- 意味: ジョブの後にも残る関数の、名前の 3 つの部分。一時的な関数では「なし」。例: `p.d.f` では `p`、`d`、`f`。 -/
def lastingParts? (name : String) : Option (String × String × String) := if ':' ∈ name.toList then none else GoogleSql.Analyzer.nameParts? name

/-- 意味: 残る関数を、パスの形（`p.d.f`）で引ける場所に登録するときのグループ名。 -/
def routineGroup (project dataset : String) : String := "FlowtractRoutine:" ++ project ++ "." ++ dataset

/-- 意味: 解析器の答えの中での、関数の名前。残る関数には、1 つの引用符で囲んだ形の呼び出しと、パスの形の呼び出しの 2 つがある。 -/
def ScopeFun.answered (f : ScopeFun) : List String :=
  (scriptGroup ++ ":" ++ f.name) :: ((lastingParts? f.name).map fun (p, d, n) => routineGroup p d ++ ":" ++ n).toList

/-- A function for the catalog of a request, under the name `name` and the group `group`. -/
def ScopeFun.msg (f : ScopeFun) (name : String := f.name) (group : String := scriptGroup) : Msg :=
  let arg (t : Ty) : Msg := .mk "googlesql.FunctionArgumentTypeProto"
    [("kind", [.enum "ARG_KIND_EXPR_FIXED"]), ("type", [.msg (ty.write t)]), ("num_occurrences", [.int 1])]
  .mk "googlesql.FunctionProto" [("name_path", [.str name]), ("group", [.str group]), ("mode", [.enum "SCALAR"]),
    ("signature", [.msg (.mk "googlesql.FunctionSignatureProto"
      ((if f.params.isEmpty then [] else [("argument", f.params.map fun p => .msg (arg p.2))]) ++
        [("return_type", [.msg (arg f.type)]), ("context_id", [.int 0])]))])]

/-! ### Functions that the analyzer puts in place

A function with a parameter of `ANY TYPE` has no body before a call gives the types, and for a body with a query the replacement by `inlineCall` is not proved. The analyzer resolves the text of the body once for every call, and its own rewriter (`REWRITE_INLINE_SQL_FUNCTIONS`)
puts `WITH(x AS argument, …, body)` in the place of the call. Nothing of it is written here again: the function is handed to the analyzer with its text, and the
answer is read like any other. That the expression means the call is trusted; for a function with typed parameters and no query in the body it is proved (`Script.Kept`), and that way stays. -/

/-- 意味: スクリプトが作った関数のうち、解析器が呼び出しごとに本体を展開するもの（`ANY TYPE` の引数があるか、本体に問い合わせがある）。`code` は、書かれた本体の文字列。型は、書かれていなければ「なし」。 -/
structure ScopeTemplate where
  name : String
  params : List (String × Option Ty)
  type : Option Ty
  code : String

/-- 意味: 解析器が本体を展開する関数 `name` を使うときに、前提として述べること。 -/
def templateNote (name : String) : String :=
  "The function " ++ name ++ " has a parameter of ANY TYPE or a query in its body. Flowtract reads a call of it as the expression that the official SQL analyzer puts in the place of the call, for the types it has there. That BigQuery computes the call as this expression is not proved."

/-- 意味: 関数 `fs` のうち、文 `sql` に名前の書かれたもの。呼び出しより広く、同じ名前の列も当たる。 -/
def namedIn (fs : List ScopeTemplate) (sql : String) : List ScopeTemplate :=
  let ts := tokensSeen sql.toList
  fs.filter fun f => [f.name, (lastingParts? f.name).elim f.name (·.2.2)].any fun n => ts.contains (.word n.toUpper)

/-- 意味: 本体を読めない、残る関数 `name` を作る文について、外部で確認する前提の文。`why` は、読めない理由。 -/
def unreadNote (name why : String) : String :=
  "CREATE FUNCTION on " ++ name ++ " defines a function whose body Flowtract does not read (" ++ why ++ "), not rows or columns. Confirm outside that the statement succeeds."

/-- 意味: 表関数 `name` を作る文について、外部で確認する前提の文。 -/
def tableFunctionNote (name : String) : String :=
  "CREATE TABLE FUNCTION on " ++ name ++ " defines a table function. Flowtract does not read its query, and a call needs an external contract. Confirm outside that the statement succeeds, and that the tables its query reads are made before the nodes that call it."

/-- 意味: 解析器が本体を展開する関数 `name` に契約があるときに、前提として述べること。 -/
def contractedNote (name : String) : String :=
  "The function " ++ name ++ " has a parameter of ANY TYPE or a query in its body, and an external contract is about it. Flowtract uses the contract and does not read the body that the script defines. Confirm outside that the body keeps the contract, that every call passes exactly the types of the contract to the parameters of ANY TYPE, and that CREATE FUNCTION succeeds. Without the contract Flowtract reads the body, where it can."

/-- 意味: 解析器が、`ScopeTemplate` の関数を呼ぶ名前の始まり。展開した答えの中には残らない。 -/
def templateGroup : String := "Templated_SQL_Function"

/-- 意味: 展開した本体が引数を読む列の、テーブルの名前の始まり。関数の名前が続く。 -/
def inlinedPrefix : String := "$inlined_"

/-- 意味: 解析の要求のカタログに載せる宣言。本体の文字列は、`text` の、`start` バイト目から始まる。 -/
def ScopeTemplate.msg (f : ScopeTemplate) (path : List String) (text : String) (start : Nat) : Msg :=
  let arg (t : Option Ty) : Msg := .mk "googlesql.FunctionArgumentTypeProto" (match t with
    | some t => [("kind", [.enum "ARG_KIND_EXPR_FIXED"]), ("type", [.msg (ty.write t)]), ("num_occurrences", [.int 1])]
    | none => [("kind", [.enum "ARG_KIND_EXPR_ARBITRARY"]), ("num_occurrences", [.int 1])])
  .mk "googlesql.FunctionProto" <| [("name_path", path.map .str), ("group", [.str templateGroup]), ("mode", [.enum "SCALAR"]),
    ("signature", [.msg (.mk "googlesql.FunctionSignatureProto"
      ((if f.params.isEmpty then [] else [("argument", f.params.map fun p => .msg (arg p.2))]) ++ [("return_type", [.msg (arg f.type)]), ("context_id", [.int 0])]))]),
    ("parse_resume_location", [.msg (.mk "googlesql.ParseResumeLocationProto" [("input", [.str text]), ("byte_position", [.int start])])])] ++
    if f.params.isEmpty then [] else [("templated_sql_function_argument_name", f.params.map (.str ·.1))]

/-- 意味: 式の中に問い合わせが無いこと。 -/
def queryFree (m : Msg) : Bool := tally (fun _ => false) isScan m == 0

/-- 意味: 解析器の答えの式の中に、テーブルを読む所が無いこと。 -/
def tableFree (m : Msg) : Bool := tally (fun _ => false) (fun x => x.type == "googlesql.ResolvedTableScanProto") m == 0

/-- 意味: 開いた括弧の中の字句と、その括弧を閉じた後の字句。`depth` は、中でまだ閉じていない括弧の数。 -/
def inParens : (depth : Nat) → List Token → List Token × List Token
  | _, [] => ([], [])
  | 0, .sign ')' :: ts => ([], ts)
  | n + 1, .sign ')' :: ts => let (a, b) := inParens n ts; (.sign ')' :: a, b)
  | n, .sign '(' :: ts => let (a, b) := inParens (n + 1) ts; (.sign '(' :: a, b)
  | n, t :: ts => let (a, b) := inParens n ts; (t :: a, b)

/-- 意味: `WITH 名前 AS (問い合わせ), …` の問い合わせの、名前と中の字句。式の `WITH(…)` と `WITH OFFSET` は入らない。 -/
def namedQueries : List Token → List (String × List Token)
  | .word "WITH" :: ts => listed ts.length (if ts.head? == some (.word "RECURSIVE") then ts.tail else ts) ++ namedQueries ts
  | _ :: ts => namedQueries ts
  | [] => []
where
  listed : Nat → List Token → List (String × List Token)
    | n + 1, .word q :: .word "AS" :: .sign '(' :: ts =>
      let (a, b) := inParens 0 ts
      (q, a) :: if b.head? == some (.sign ',') then listed n b.tail else []
    | _, _ => []

/-- 意味: 本体の文字列に、テーブルを読む問い合わせ（`FROM t`、`JOIN t`、`FROM …, t`）が書かれていること。`UNNEST(…)` と、本体の `WITH` の名前は当たらない。
`FROM UNNEST(x) AS e, e.b` の `e.b` は、本体の別名 `e` の列の配列なので当たらない。
書き方だけを見るので、見落としたテーブルは、呼び出しを読むときに断る。 -/
def readsTable (code : String) : Bool := go [] none (tokensSeen code.toList)
where
  named : List String := (namedQueries (tokensSeen code.toList)).map (·.1)
  /-- The words that can be an alias: behind AS or a closing parenthesis. -/
  aliases : List Token → List String
    | .word "AS" :: .word a :: ts | .sign ')' :: .word a :: ts => (if a == "AS" then [] else [a]) ++ aliases (.word a :: ts)
    | _ :: ts => aliases ts
    | [] => []
  /-- Whether what follows FROM, JOIN or a comma of FROM is a table. -/
  table (ts : List Token) : Bool := match ts with
    | .word w :: rest => w != "UNNEST" && !(if rest.head? == some (.sign '.') then (aliases (tokensSeen code.toList)).contains w else named.contains w)
    | .sign '(' :: _ => false
    | _ => true
  /-- `within`: of every open parenthesis 1 if a query begins behind it, 2 inside the FROM of that query, 0 for any other. -/
  go (within : List Nat) (before : Option Token) : List Token → Bool
    | [] => false
    | .sign '(' :: ts =>
      let query := [some (.word "SELECT"), some (.word "WITH"), some (.word "FROM")].contains ts.head?
      let joined := within.head? == some 2 && [some (.word "FROM"), some (.word "JOIN"), some (.sign ',')].contains before
      (joined && !query && table ts) || go ((if query then 1 else if joined then 2 else 0) :: within) (some (.sign '(')) ts
    | .sign ')' :: ts => go within.tail (some (.sign ')')) ts
    | .sign ',' :: ts => (within.head? == some 2 && table ts) || go within (some (.sign ',')) ts
    | .sign '|' :: ts => go (if within.head? == some 2 then 1 :: within.tail else within) (some (.sign '|')) ts
    | .word w :: ts =>
      let here := within.head?.getD 0
      if w == "FROM" && here != 0 && before != some (.word "DISTINCT") then table ts || go (2 :: within.tail) (some (.word w)) ts
      else if w == "JOIN" && here != 0 then table ts || go (2 :: within.tail) (some (.word w)) ts
      else if here == 2 && ["WHERE", "GROUP", "HAVING", "QUALIFY", "WINDOW", "ORDER", "LIMIT", "UNION", "INTERSECT", "EXCEPT", "SELECT"].contains w then
        go (1 :: within.tail) (some (.word w)) ts
      else go within (some (.word w)) ts
    | t :: ts => go within (some t) ts

#guard ["(SELECT MAX(v) FROM `p.d.t`)", "x + (SELECT 1 FROM UNNEST([1]) a JOIN t USING (a))", "(SELECT 1 FROM UNNEST([1, 2]) a, t)", "(SELECT 1 FROM (t JOIN UNNEST(x) y))",
  "(FROM t |> AGGREGATE MAX(v))", "(FROM UNNEST(x) y |> JOIN t USING (a))", "(WITH q AS (SELECT 1 FROM t) SELECT 1 FROM q)", "(WITH q AS (SELECT 1) SELECT 1 FROM q.t)",
  "(SELECT SUM(g) FROM UNNEST(x) AS e, d.b AS g)"].all readsTable
#guard ["(SELECT SUM(EXTRACT(YEAR FROM y)), 1 FROM UNNEST(x) AS y, UNNEST(z) WHERE y IS DISTINCT FROM NULL AND y IN (1, 2) ORDER BY 1, 2)", "EXTRACT(YEAR FROM x)",
  "(SELECT a, b FROM (SELECT 1 AS a, 2 AS b FROM UNNEST(x) u JOIN UNNEST(x) v USING (u, v)))", "(FROM UNNEST(x) y |> AGGREGATE MAX(y), MIN(y))",
  "(WITH q AS (SELECT e FROM UNNEST([1, 2]) e), r AS (SELECT e FROM q) SELECT SUM(e) FROM r, q)",
  "(SELECT SUM(g) FROM UNNEST(x) AS e, e.b AS g)", "(SELECT SUM(g) FROM UNNEST(x) e JOIN e.b g)", "(SELECT SUM((SELECT MAX(g) FROM e.b g)) FROM UNNEST(x) AS e)"].all (!readsTable ·)

/-- BigQuery refuses it in every form of function (observed, 2026-12-26: "Invalid reference to system variable @@time_zone").

意味: 本体の文字列が、システム変数（`@@…`）を読むこと。 -/
def readsSystem (code : String) : Bool := go (tokensSeen code.toList)
where
  go : List Token → Bool
    | .sign '@' :: .sign '@' :: _ => true
    | _ :: ts => go ts
    | [] => false

#guard readsSystem "x || @@time_zone" && !readsSystem "CONCAT(x, '@@time_zone') -- @@time_zone"

/-- 意味: 関数の本体 `code` を、解析器が展開できない理由と、代わりの書き方。無ければ「なし」。`params` は引数の名前。 -/
def unexpanded? (params : List String) (code : String) : Option (String × String) :=
  if readsTable code then some ("a query in the body that reads a table", "a body that reads no table; the query can stand in the statement, and its result can be an argument")
  else if (namedQueries (tokensSeen code.toList)).any fun q => params.any fun p => q.2.contains (.word p.toUpper) then
    some ("a parameter inside a WITH query of the body, which the SQL analyzer does not expand", "a subquery in FROM in place of the WITH query")
  else none

#guard (unexpanded? ["x"] "(WITH q AS (SELECT e * x AS e FROM UNNEST([1, 2]) e) SELECT SUM(e) FROM q)").isSome &&
  (unexpanded? ["x"] "(WITH q AS (SELECT e FROM UNNEST([1, 2]) e) SELECT SUM(e) + x FROM q)").isNone && (unexpanded? ["x"] "WITH(q AS (SELECT MAX(e) FROM UNNEST([1, x]) e), q + x)").isNone

/-- A function whose parameters all have types and whose body has no query stays with `ScopeFun`: the replacement of its calls is proved.

意味: CREATE FUNCTION の答えが、解析器が呼び出しごとに本体を展開して読む SQL の関数を述べていれば、その関数。型の無い引数があるか、解析された本体 `body` に、テーブルを読まない
問い合わせがあるときに限る。本体を展開できないか（`unexpanded?`）、本体の字句が決まらないか、引数が型でも `ANY TYPE` でもなければ「なし」。 -/
def template? (name language : String) (names : List String) (signature : Msg) (type : Option Ty) (code : Option String) (body : Option Msg) : Option ScopeTemplate := do
  let code ← code
  let types ← ((signature.get? "argument").getD []).mapM fun
    | .msg a => match a.get? "kind", oneMsg a "type" with
      | some [.enum "ARG_KIND_EXPR_FIXED"], some t => (ty.parse t).toOption.map some
      | some [.enum "ARG_KIND_EXPR_ARBITRARY"], none => some none
      | _, _ => none
    | _ => none
  if language = "SQL" && (types.contains none || body.any fun b => !queryFree b && tableFree b) && types.length == names.length && (tokens code.toList).isSome && (unexpanded? names code).isNone then some ⟨name, names.zip types, type, code⟩ else none

theorem template?_some {name language : String} {names : List String} {signature : Msg} {type : Option Ty} {code : Option String} {body : Option Msg} {f : ScopeTemplate}
    (h : template? name language names signature type code body = some f) : f.name = name ∧ (∃ types, f.params = names.zip types) ∧ f.type = type ∧ code = some f.code := by
  unfold template? at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨c, rfl, types, -, h⟩ := h
  split at h
  · cases h; exact ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩
  · cases h

/-- 意味: 式が、関数 `fs` のどれかの呼び出しなら、その関数と引数。 -/
def callIn? (fs : List ScopeFun) (m : Msg) : Option (ScopeFun × List Msg) :=
  match m with
  | .mk "googlesql.AnyResolvedExprProto" [("resolved_function_call_base_node", [.msg (.mk _ [("resolved_function_call_node", [.msg (.mk _ outer)])])])] => do
    let call ← oneMsg (.mk "" outer) "parent"
    let name ← (← oneMsg call "function").get? "name"
    let f ← fs.find? fun f => f.answered.any fun a => name == [.str a]
    let args := ((call.get? "argument_list").getD []).filterMap fun | .msg a => some a | _ => none
    let plain := outer.all (fun x => ["parent", "function_call_info"].contains x.1) &&
      (match call with | .mk _ gs => gs.all fun x => ["parent", "function", "signature", "argument_list", "error_mode"].contains x.1) &&
      call.get? "error_mode" == some [.enum "DEFAULT_ERROR_MODE"]
    if plain && args.length == f.params.length &&
        (args.zip f.params).all (fun a => match (typeOf 8 a.1).map ty.parse with | some (.ok t) => decide (t = a.2.2) | _ => false) then some (f, args) else none
  | _ => none

/-- 意味: 計算しても失敗せず、いつも同じ値になる式。列、定数、変数、関数の引数。 -/
def isStill : Msg → Bool
  | .mk _ [(arm, _)] => ["resolved_column_ref_node", "resolved_literal_node", "resolved_constant_node", "resolved_argument_ref_node"].contains arm
  | _ => false

mutual
/-- 意味: 式の中で読む引数の名前の、すべて。名前の読めないものは「なし」。 -/
def argumentsIn : Msg → List (Option String)
  | .mk t fs => (if t == "googlesql.ResolvedArgumentRefProto" then
      [match (Msg.mk t fs).get? "name" with | some [.str n] => some n | _ => none] else []) ++ argumentsInF fs
def argumentsInF : List (String × List Val) → List (Option String)
  | [] => []
  | (_, vs) :: rest => argumentsInV vs ++ argumentsInF rest
def argumentsInV : List Val → List (Option String)
  | [] => []
  | .msg m :: vs => argumentsIn m ++ argumentsInV vs
  | _ :: vs => argumentsInV vs
end

/-- What has to hold of a function before a call of it may be replaced by its body. It is the same for a temporary function and for one that stays.
Some of it `FunDef.Takes` asks again of every call, on the parsed form. Here it is asked where the function is made, so that the refusal names the function and not a call.

意味: 関数の本体を呼び出しの所に置いてよい形であること。引数の名前が、大文字と小文字を区別せずに互いに違い、本体の型が、宣言した結果の型と同じで（解析器が型の変換を
本体に書く）、本体に問い合わせが無く、本体が読む引数がどれもこの関数の引数であること。 -/
def ScopeFun.fits (f : ScopeFun) : Bool :=
  decide (f.params.map fun p => p.1.map Char.toLower).Nodup &&
    (match (typeOf 8 f.body).map ty.parse with | some (.ok t) => decide (t = f.type) | _ => false) &&
    queryFree f.body &&
    (argumentsIn f.body).all fun a => a.any fun n => f.params.any fun p => sameName p.1 n

/-- 意味: 式の、引数を読む所を、`args` の同じ名前の式に置き換えたもの。 -/
def withArguments (args : List (String × Msg)) (body : Msg) : Msg :=
  (swap (fun _ => false) (fun _ m => match m with
    | .mk "googlesql.AnyResolvedExprProto" [("resolved_argument_ref_node", [.msg r])] =>
      match r.get? "name" with
      | some [.str n] => (args.find? fun a => sameName a.1 n).map (·.2)
      | _ => none
    | _ => none) body 0).1

/-! ## New numbers for the columns of a body -/

/-- 意味: 列の番号を `k` だけ進めたもの。負の数は列の番号ではないので、そのまま残り、読み取りが断る。 -/
def movedId (k : Nat) (i : Int) : Int := if 0 ≤ i then i + k else i

mutual
/-- 意味: メッセージの中の列の番号を、すべて `k` だけ進めたもの。 -/
def shifted (k : Nat) : Msg → Msg
  | .mk t fs => .mk t (shiftedF k fs)
def shiftedF (k : Nat) : List (String × List Val) → List (String × List Val)
  | [] => []
  | (f, vs) :: rest => (f, shiftedV k (f == "column_id") vs) :: shiftedF k rest
def shiftedV (k : Nat) (id : Bool) : List Val → List Val
  | [] => []
  | .msg m :: vs => .msg (shifted k m) :: shiftedV k id vs
  | .int i :: vs => .int (if id then movedId k i else i) :: shiftedV k id vs
  | v :: vs => v :: shiftedV k id vs
end

mutual
/-- 意味: メッセージの中の列の番号の、すべて。 -/
def idsIn : Msg → List Int
  | .mk _ fs => idsInF fs
def idsInF : List (String × List Val) → List Int
  | [] => []
  | (f, vs) :: rest => idsInV (f == "column_id") vs ++ idsInF rest
def idsInV (id : Bool) : List Val → List Int
  | [] => []
  | .msg m :: vs => idsIn m ++ idsInV id vs
  | .int i :: vs => (if id then [i] else []) ++ idsInV id vs
  | _ :: vs => idsInV id vs
end

mutual
theorem idsIn_shifted (k : Nat) : ∀ m : Msg, idsIn (shifted k m) = (idsIn m).map (movedId k)
  | .mk t fs => by simp only [shifted, idsIn]; exact idsInF_shifted k fs
theorem idsInF_shifted (k : Nat) : ∀ fs : List (String × List Val), idsInF (shiftedF k fs) = (idsInF fs).map (movedId k)
  | [] => by simp only [shiftedF, idsInF, List.map_nil]
  | (f, vs) :: rest => by simp only [shiftedF, idsInF, List.map_append, idsInV_shifted k _ vs, idsInF_shifted k rest]
theorem idsInV_shifted (k : Nat) (id : Bool) : ∀ vs : List Val, idsInV id (shiftedV k id vs) = (idsInV id vs).map (movedId k)
  | [] => by simp only [shiftedV, idsInV, List.map_nil]
  | .msg m :: vs => by simp only [shiftedV, idsInV, List.map_append, idsIn_shifted k m, idsInV_shifted k id vs]
  | .int i :: vs => by
    simp only [shiftedV, idsInV, List.map_append, idsInV_shifted k id vs]
    cases id <;> simp
  | .nat _ :: vs => by simp only [shiftedV, idsInV, idsInV_shifted k id vs]
  | .bool _ :: vs => by simp only [shiftedV, idsInV, idsInV_shifted k id vs]
  | .enum _ :: vs => by simp only [shiftedV, idsInV, idsInV_shifted k id vs]
  | .str _ :: vs => by simp only [shiftedV, idsInV, idsInV_shifted k id vs]
  | .bytes _ :: vs => by simp only [shiftedV, idsInV, idsInV_shifted k id vs]
  | .float _ :: vs => by simp only [shiftedV, idsInV, idsInV_shifted k id vs]
  | .double _ :: vs => by simp only [shiftedV, idsInV, idsInV_shifted k id vs]
end

mutual
theorem idsIn_le : ∀ (m : Msg) {i : Int}, i ∈ idsIn m → i ≤ lastColumn m
  | .mk t fs, i, h => by simp only [idsIn] at h; simp only [lastColumn]; exact idsInF_le fs h
theorem idsInF_le : ∀ (fs : List (String × List Val)) {i : Int}, i ∈ idsInF fs → i ≤ lastColumnF fs
  | [], _, h => by simp [idsInF] at h
  | (f, vs) :: rest, i, h => by
    simp only [idsInF, List.mem_append] at h
    simp only [lastColumnF]
    rcases h with h | h
    · exact Int.le_trans (idsInV_le _ vs h) (Int.ofNat_le.2 (Nat.le_max_left ..))
    · exact Int.le_trans (idsInF_le rest h) (Int.ofNat_le.2 (Nat.le_max_right ..))
theorem idsInV_le (id : Bool) : ∀ (vs : List Val) {i : Int}, i ∈ idsInV id vs → i ≤ lastColumnV id vs
  | [], _, h => by simp [idsInV] at h
  | .msg m :: vs, i, h => by
    simp only [idsInV, List.mem_append] at h
    simp only [lastColumnV]
    rcases h with h | h
    · exact Int.le_trans (idsIn_le m h) (Int.ofNat_le.2 (Nat.le_max_left ..))
    · exact Int.le_trans (idsInV_le id vs h) (Int.ofNat_le.2 (Nat.le_max_right ..))
  | .int j :: vs, i, h => by
    simp only [idsInV, List.mem_append] at h
    simp only [lastColumnV]
    rcases h with h | h
    · cases id with
      | false => simp at h
      | true =>
        have e : i = j := by simpa using h
        subst e
        exact Int.le_trans (Int.self_le_toNat _) (Int.ofNat_le.2 (Nat.le_max_left ..))
    · exact Int.le_trans (idsInV_le id vs h) (Int.ofNat_le.2 (Nat.le_max_right ..))
  | .nat _ :: vs, _, h => by simp only [idsInV] at h; simp only [lastColumnV]; exact idsInV_le id vs h
  | .bool _ :: vs, _, h => by simp only [idsInV] at h; simp only [lastColumnV]; exact idsInV_le id vs h
  | .enum _ :: vs, _, h => by simp only [idsInV] at h; simp only [lastColumnV]; exact idsInV_le id vs h
  | .str _ :: vs, _, h => by simp only [idsInV] at h; simp only [lastColumnV]; exact idsInV_le id vs h
  | .bytes _ :: vs, _, h => by simp only [idsInV] at h; simp only [lastColumnV]; exact idsInV_le id vs h
  | .float _ :: vs, _, h => by simp only [idsInV] at h; simp only [lastColumnV]; exact idsInV_le id vs h
  | .double _ :: vs, _, h => by simp only [idsInV] at h; simp only [lastColumnV]; exact idsInV_le id vs h
end

/-- 意味: 番号を `n` 進めた本体 `b` の列の番号は、`n` 以上で、`n` に本体の最大の番号を足したもの以下である。 -/
theorem shifted_range {n : Nat} {b : Msg} {j : Int} (hj : j ∈ idsIn (shifted n b)) (h0 : 0 ≤ j) : (n : Int) ≤ j ∧ j ≤ (n + lastColumn b : Nat) := by
  rw [idsIn_shifted] at hj
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
  have := idsIn_le b hi
  unfold movedId at h0 ⊢
  split at h0 <;> split <;> omega

/-- 題名: 関数の本体を置くとき、本体の列の番号は、呼び出す側のどの列の番号とも重ならない

変数:
* `m` — 呼び出す側の答え
* `b` — 本体
* `n` — これから使う列の番号 -/
theorem body_apart {m b : Msg} {n : Nat} (hn : lastColumn m < n) {i j : Int} (hi : i ∈ idsIn m) (hj : j ∈ idsIn (shifted n b)) (h0 : 0 ≤ j) : i ≠ j := by
  have h1 := idsIn_le m hi
  have h2 := (shifted_range hj h0).1
  omega

/-- 題名: 続けて置いた 2 つの本体の列の番号は、互いに重ならない

変数:
* `b`、`b'` — 先に置いた本体と、後に置いた本体
* `n`、`n'` — それぞれを置いたときの、これから使う列の番号 -/
theorem bodies_apart {b b' : Msg} {n n' : Nat} (hn : n + lastColumn b < n') {i j : Int} (hi : i ∈ idsIn (shifted n b)) (h : 0 ≤ i)
    (hj : j ∈ idsIn (shifted n' b')) (h0 : 0 ≤ j) : i ≠ j := by
  have h1 := (shifted_range hi h).2
  have h2 := (shifted_range hj h0).1
  omega

/-! ## Replacing the calls -/

/-- The column of an argument that is computed: a variable of a `WITH` expression. -/
def argumentColumn (n : Nat) (name : String) (type : Msg) : Msg :=
  .mk "googlesql.ResolvedColumnProto" [("column_id", [.int n]), ("table_name", [.str "$with_expr"]), ("name", [.str name]), ("type", [.msg type])]

/-- An expression that reads a column of the same row. -/
def columnRead (col type : Msg) : Msg :=
  .mk "googlesql.AnyResolvedExprProto" [("resolved_column_ref_node", [.msg (.mk "googlesql.ResolvedColumnRefProto"
    [("parent", [.msg (.mk "googlesql.ResolvedExprProto" [("type", [.msg type])])]), ("column", [.msg col]), ("is_correlated", [.bool false])])])]

/-- 意味: `WITH(列 AS 式, …, e)` を、答えと同じ形で書いたもの。 -/
def withMsg (type : Msg) (vars : List (Msg × Msg)) (e : Msg) : Msg :=
  .mk "googlesql.AnyResolvedExprProto" [("resolved_with_expr_node", [.msg (.mk "googlesql.ResolvedWithExprProto"
    [("parent", [.msg (.mk "googlesql.ResolvedExprProto" [("type", [.msg type])])]),
     ("assignment_list", vars.map fun v => .msg (.mk "googlesql.ResolvedComputedColumnProto" [("column", [.msg v.1]), ("expr", [.msg v.2])])),
     ("expr", [.msg e])])])]

/-- An argument at its place: the name of the parameter, the argument, its column if it is computed, and its type. -/
structure Placed where
  name : String
  arg : Msg
  col : Msg
  type : Msg

/-- **One call is replaced.** `n`: the next free number of a column. The numbers from `n` on go to the body, those after them to the arguments.

意味: 関数の呼び出し 1 つを、本体の式に置き換える。本体の列の番号は、先に新しいものにする。計算の要る引数は、本体を囲む `WITH` の変数になる。
置き換えられない呼び出しは、そのまま残す。 -/
def inlineCall (fs : List ScopeFun) (n : Nat) (m : Msg) : Msg × Nat :=
  match callIn? fs m with
  | none => (m, n)
  | some (f, args) =>
    let next := n + lastColumn f.body + 1
    let placed : List Placed := (args.zip f.params).zipIdx.map fun x => ⟨x.1.2.1, x.1.1, argumentColumn (next + x.2) x.1.2.1 (ty.write x.1.2.2), ty.write x.1.2.2⟩
    let computed := placed.filter fun p => !isStill p.arg
    let body := withArguments (placed.map fun p => (p.name, if isStill p.arg then p.arg else columnRead p.col p.type)) (shifted n f.body)
    (if computed.isEmpty then body else withMsg (ty.write f.type) (computed.map fun p => (p.col, p.arg)) body, next + args.length)

/-- 意味: 答えの中の、関数 `fs` の呼び出しを、内側から順に置き換えたもの。 -/
def inlined (fs : List ScopeFun) (m : Msg) : Msg := if fs.isEmpty then m else (rebuild (inlineCall fs) m (lastColumn m + 1)).1

end Flowtract.GoogleSql.Tree
