import Flowtract.GoogleSql.Tree.Read
import Flowtract.GoogleSql.Tree.Script.Items

/-!
# Flowtract.GoogleSql.Tree.Script.Inline — the calls of temporary functions

A function that a script makes with `CREATE TEMP FUNCTION f(x T) AS (body)` is an abbreviation: a call of it is replaced by the body with
the arguments in the places of the parameters, before the rules read the answer (`inlined`). What an evaluation of the arguments may
do has to stay possible, whether the body needs them or not. So:

* arguments that are columns, constants, variables or parameters of a function around it go directly into the body: they cannot fail
  and always have the same value;
* otherwise the call becomes `(SELECT body FROM (SELECT arguments))`: every argument is computed once, and its errors are kept.

A call stays as it is, and is then refused as an unknown function, if it is written with SAFE or with a hint, or if an argument that has
to be computed contains a subquery or another call of that kind. The body may contain no query: its columns would need new numbers.

The documents do not say in which order arguments and body are evaluated, or how often an argument is; the form above permits
an error of an argument that the body does not need.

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
/-- 意味: メッセージを、中のものから順に `f` で置き換える。数は、これから使う列の番号。 -/
def rebuild (f : Nat → Msg → Msg × Nat) : Msg → Nat → Msg × Nat
  | .mk t fs, n =>
    let x := rebuildF f fs n
    f x.2 (.mk t x.1)
def rebuildF (f : Nat → Msg → Msg × Nat) : List (String × List Val) → Nat → List (String × List Val) × Nat
  | [], n => ([], n)
  | (g, vs) :: rest, n =>
    let x := rebuildV f vs n
    let y := rebuildF f rest x.2
    ((g, x.1) :: y.1, y.2)
def rebuildV (f : Nat → Msg → Msg × Nat) : List Val → Nat → List Val × Nat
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

/-- The type of an expression, as the answer writes it. -/
def typeOf : Nat → Msg → Option Msg
  | 0, _ => none
  | fuel + 1, m =>
    if m.type = "googlesql.ResolvedExprProto" then oneMsg m "type"
    else match oneMsg m "parent", m with
      | some p, _ => typeOf fuel p
      | none, .mk _ [(_, [.msg x])] => typeOf fuel x
      | none, _ => none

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

/-- **A temporary function of a script.**

意味: スクリプトが作った関数。`body` は、解析器の答えの中の、本体の式。中で呼ぶ関数は、もう置き換えてある。 -/
structure ScopeFun where
  name : String
  params : List (String × Ty)
  type : Ty
  body : Msg

/-- The group of these functions in the catalog. It is part of the name in the answer, so no other function has such a name. -/
def scriptGroup : String := "FlowtractScript"

/-- A function for the catalog of a request. -/
def ScopeFun.msg (f : ScopeFun) : Msg :=
  let arg (t : Ty) : Msg := .mk "googlesql.FunctionArgumentTypeProto"
    [("kind", [.enum "ARG_KIND_EXPR_FIXED"]), ("type", [.msg (ty.write t)]), ("num_occurrences", [.int 1])]
  .mk "googlesql.FunctionProto" [("name_path", [.str f.name]), ("group", [.str scriptGroup]), ("mode", [.enum "SCALAR"]),
    ("signature", [.msg (.mk "googlesql.FunctionSignatureProto"
      ((if f.params.isEmpty then [] else [("argument", f.params.map fun p => .msg (arg p.2))]) ++
        [("return_type", [.msg (arg f.type)]), ("context_id", [.int 0])]))])]

/-- 意味: 式が、関数 `fs` のどれかの呼び出しなら、その関数と引数。 -/
def callIn? (fs : List ScopeFun) (m : Msg) : Option (ScopeFun × List Msg) :=
  match m with
  | .mk "googlesql.AnyResolvedExprProto" [("resolved_function_call_base_node", [.msg (.mk _ [("resolved_function_call_node", [.msg (.mk _ outer)])])])] => do
    let call ← oneMsg (.mk "" outer) "parent"
    let name ← (← oneMsg call "function").get? "name"
    let f ← fs.find? fun f => name == [.str (scriptGroup ++ ":" ++ f.name)]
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

/-- 意味: 式の中に問い合わせが無いこと。 -/
def queryFree (m : Msg) : Bool := tally (fun _ => false) isScan m == 0

/-- 意味: 式の、引数を読む所を、`args` の同じ名前の式に置き換えたもの。 -/
def withArguments (args : List (String × Msg)) (body : Msg) : Msg :=
  (swap (fun _ => false) (fun _ m => match m with
    | .mk "googlesql.AnyResolvedExprProto" [("resolved_argument_ref_node", [.msg r])] =>
      match r.get? "name" with
      | some [.str n] => (args.find? fun a => sameName a.1 n).map (·.2)
      | _ => none
    | _ => none) body 0).1

mutual
/-- 意味: 式の中で列を読む所の、すべて。 -/
def refsOf : Msg → List Msg
  | .mk t fs => if t = "googlesql.ResolvedColumnRefProto" then [.mk t fs] else refsOfF fs
def refsOfF : List (String × List Val) → List Msg
  | [] => []
  | (_, vs) :: rest => refsOfV vs ++ refsOfF rest
def refsOfV : List Val → List Msg
  | [] => []
  | .msg m :: vs => refsOf m ++ refsOfV vs
  | _ :: vs => refsOfV vs
end

/-- 意味: 式を、サブクエリの中に置いたもの。読む列は、どれも外の列になる。 -/
def asInner (e : Msg) : Msg :=
  (swap (fun _ => false) (fun _ m => match m with
    | .mk "googlesql.ResolvedColumnRefProto" fs => some (.mk "googlesql.ResolvedColumnRefProto" (fs.map fun f => if f.1 = "is_correlated" then (f.1, [.bool true]) else f))
    | _ => none) e 0).1

/-- 意味: 引数の列を 1 つずつ計算する走査。1 つの行の計算に、複数の引数を並べる。 -/
def argumentScan (cols : List (Msg × Msg)) : Msg :=
  scanMsg "resolved_project_scan_node" "googlesql.ResolvedProjectScanProto" (cols.map fun c => .msg c.1)
    [("expr_list", cols.map fun c => .msg (.mk "googlesql.ResolvedComputedColumnProto" [("column", [.msg c.1]), ("expr", [.msg (asInner c.2)])])),
     ("input_scan", [.msg singleRowMsg])]

/-- **One call is replaced.** `n`: the next free number of a column.

意味: 関数の呼び出し 1 つを、本体の式に置き換える。置き換えられない呼び出しは、そのまま残す。 -/
def inlineCall (fs : List ScopeFun) (n : Nat) (m : Msg) : Msg × Nat :=
  match callIn? fs m with
  | none => (m, n)
  | some (f, args) =>
    let names := f.params.map (·.1)
    if args.all isStill then (withArguments (names.zip args) f.body, n)
    else if !args.all queryFree then (m, n)
    else
      let cols := (args.zip f.params).zipIdx.map fun x => (columnMsg (n + x.2) (ty.write x.1.2.2), x.1.1)
      let read (c : Msg) (t : Ty) : Msg := .mk "googlesql.AnyResolvedExprProto" [("resolved_column_ref_node", [.msg (.mk "googlesql.ResolvedColumnRefProto"
        [("parent", [.msg (.mk "googlesql.ResolvedExprProto" [("type", [.msg (ty.write t)])])]), ("column", [.msg c]), ("is_correlated", [.bool false])])])]
      let reads := (cols.zip f.params).map fun x => (x.2.1, read x.1.1 x.2.2)
      let outer := (args.flatMap refsOf).foldl (fun l r => if l.any (· == r) then l else l ++ [r]) []
      (valueOf (n + args.length) (ty.write f.type) (withArguments reads f.body) (outer.map .msg) (argumentScan cols), n + args.length + 1)

/-- 意味: 答えの中の、関数 `fs` の呼び出しを、内側から順に置き換えたもの。 -/
def inlined (fs : List ScopeFun) (m : Msg) : Msg := if fs.isEmpty then m else (rebuild (inlineCall fs) m (lastColumn m + 1)).1

end Flowtract.GoogleSql.Tree
