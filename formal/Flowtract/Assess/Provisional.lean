import Flowtract.Assess.Walk
import Flowtract.Translate

/-!
# Flowtract.Assess.Provisional — looking behind a function the analyzer does not know

The analyzer rejects a statement that calls a function it does not know, and then there is no tree:
nothing else of the statement can be seen. For the diagnosis only, such a **scalar** function is
declared to the analyzer provisionally: any arguments, and a result type that is a guess.

What this is and is not:

* It is never a ground for "within the range". The diagnosis of such a query is never that of a
  converted one, the requests have identifiers of their own, and the verdict of a target is the
  conversion of `translate`, whose requests declare only what the project declares (`result_inRange_translates`).
* What the analysis then shows — constructs, functions, types — is what stands around the call.
  What depends on the type of its result is not known, and the output columns are not passed on.
* A table-valued function is not declared: its columns, which the query names, are not known.
-/

namespace Flowtract.Assess.Provisional

open Flowtract.Proto (Msg Val)

/-- 意味: 仮に宣言した関数の、解析器でのグループの名前。答えの木で、仮の宣言と分かるようにする。 -/
def group : String := "flowtract_provisional"

/-- 意味: 仮に宣言する関数。名前の部分の並び（引用された部分は 1 つ）と、結果の型の仮定。 -/
structure Declared where
  path : List String
  result : String
  deriving DecidableEq, Repr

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

private def argument (kind : String) (type : List (String × List Val)) (options : List (String × List Val)) (n : Int) : Val :=
  .msg (.mk "googlesql.FunctionArgumentTypeProto"
    ([("kind", [.enum kind])] ++ type ++ options ++ [("num_occurrences", [.int n])]))

/-- 意味: 仮の宣言の、解析器への書き方。引数は、どの型でも、いくつでもよい。 -/
def functionProto (name result : String) : Msg :=
  .mk "googlesql.FunctionProto"
    [("name_path", [.str name]), ("group", [.str group]), ("mode", [.enum "SCALAR"]),
     ("signature", [.msg (.mk "googlesql.FunctionSignatureProto"
       [("argument", [argument "ARG_KIND_EXPR_ARBITRARY" []
          [("options", [.msg (.mk "googlesql.FunctionArgumentTypeOptionsProto" [("cardinality", [.enum "REPEATED"])])])] (-1)]),
        ("return_type", [argument "ARG_KIND_EXPR_FIXED"
          [("type", [.msg (GoogleSql.Analyzer.simpleType ("TYPE_" ++ result))])] [] 1]),
        ("context_id", [.int 1])])])]

private def set (m : Msg) (field : String) (vs : List Val) : Msg :=
  .mk m.type (if (m.get? field).isSome then m.fields.map fun f => if f.1 == field then (field, vs) else f
    else m.fields ++ [(field, vs)])

/-- 意味: カタログに、名前の部分の並びのとおりの場所で関数を加える。途中のカタログが無ければ作る。 -/
def insert (result : String) : List String → Msg → Msg
  | [], cat => cat
  | [name], cat => set cat "custom_function" (((cat.get? "custom_function").getD []) ++ [.msg (functionProto name result)])
  | c :: rest, cat =>
    let subs := (cat.get? "catalog").getD []
    let named : Val → Bool
      | .msg m => m.get? "name" == some [.str c]
      | _ => false
    let subs := if subs.any named then subs else subs ++ [.msg (GoogleSql.Analyzer.catalogProto c [] [] [])]
    set cat "catalog" (subs.map fun s => match s with
      | .msg m => if named s then .msg (insert result rest m) else s
      | _ => s)

/-- 意味: `translate` と同じ解析の要求に、仮の宣言だけを加えたもの。 -/
def request (tables : List Schema.Table) (cs : List Translate.ContractDecl) (sql : String) (ds : List Declared) :
    Except (List Translate.AskRefusal) Msg := do
  let m ← Translate.ask (GoogleSql.Tree.scriptSettings GoogleSql.Analyzer.settings) tables cs sql
  match m.get? "simple_catalog" with
  | some [.msg cat] => pure (set m "simple_catalog" [.msg (ds.foldl (fun c d => insert d.result d.path c) cat)])
  | _ => pure m

/-- 意味: 解析器の答え 1 つの後に試す宣言。知らない関数がまた 1 つ見つかれば、それを加える。そうで
なければ、最後に加えた関数の結果の型を、次の候補にする。候補が尽きれば「なし」。 -/
def next (ds : List Declared) (unknown : Option (List String)) : Option (List Declared) :=
  match unknown with
  | some path => if ds.any (·.path == path) then none else (results.head?).map fun r => ds ++ [⟨path, r⟩]
  | none =>
    match ds.getLast? with
    | none => none
    | some d =>
      match (results.dropWhile (· != d.result)).tail with
      | r :: _ => some (ds.dropLast ++ [{ d with result := r }])
      | [] => none

/-! ## What the analysis shows about a call

Material for writing a contract. The types of the arguments come from the analysis. The type of the result is **not** known: SQL does not
state it, and the one the analysis passed with is a guess of `results`. -/

/-- 意味: 解析器が知らない関数の呼び出し 1 つについて、解析から分かったこと。

* `path` — 関数の名前の部分の並び
* `written` — SQL に書かれている呼び出し。場所が分からなければ「なし」
* `arguments` — 引数の型。例: `INT64`。`NULL` とだけ書いた引数は、解析器の決める型になる
* `settled` — 引数の型が、仮定した型に左右されないか。知らない関数の呼び出しがほかに無いときだけ真
* `assumed` — 解析が通ったときに、結果の型として仮定していたもの。結果の型が分かったという意味ではない -/
structure Call where
  path : List String
  written : Option String
  arguments : List String
  settled : Bool
  assumed : String

def Call.name (c : Call) : String := ".".intercalate c.path

/-- 意味: 式の型の名前。 -/
def typeText (e : Msg) : String :=
  match ((Walk.firstOf "googlesql.ResolvedExprProto" e).bind (GoogleSql.Tree.oneMsg · "type")).bind
      (GoogleSql.Tree.ty.parse · |>.toOption) with
  | some t => (t.sql?.map GoogleSql.Core.SqlType.text).getD t.show
  | none => "not known"

/-- 意味: 仮に宣言した関数の、文の中の呼び出しのすべて。最後の部分が同じ名前の関数が 2 つあると、答えからは区別できないので、挙げない。 -/
def calls (ds : List Declared) (sql : String) (m : Msg) : List Call :=
  let all := (GoogleSql.Tree.callsOf m).filter fun c =>
    (GoogleSql.Tree.calledName c).any fun x => ds.any fun d => x.1 == group ++ ":" ++ d.path.getLastD ""
  all.filterMap fun c =>
    match (GoogleSql.Tree.calledName c).map fun x => ds.filter fun d => x.1 == group ++ ":" ++ d.path.getLastD "" with
    | some [d] => some
        { path := d.path, assumed := d.result, settled := all.length == 1
          written := (GoogleSql.Tree.placeOf c).bind (GoogleSql.Tree.textAt sql)
          arguments := ((c.get? "argument_list").getD []).filterMap fun
            | .msg a => some (typeText a)
            | _ => none }
    | _ => none

/-- 意味: 1 つのクエリで試す回数の上限。 -/
def attempts : Nat := 24

end Flowtract.Assess.Provisional
