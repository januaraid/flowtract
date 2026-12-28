import Flowtract.GoogleSql.Tree.Read
import Flowtract.GoogleSql.Tree.Script.Inline
import Flowtract.GoogleSql.Tree.Script.Zoned
import Flowtract.GoogleSql.Tree.Script.Called

/-!
# Flowtract.GoogleSql.Tree.Script.Kept — a statement with the calls of the functions of the script left in it

`Script.Inline` puts the body of a function in the place of a call. Here the call stays, as a call of a function with a name of its own, and the body becomes the
definition of that name (`CallSite`, `FunDef`). The meaning of the call is `FunDef.Ev`: the arguments first, then the body on their values. Every call has a definition of its own, because the
columns of a body have other numbers at every call; that it means what the function means is `Script.Placed`. `Script.Read` compares both forms (`Expr.readsB`).
-/

namespace Flowtract.GoogleSql.Tree

open Proto (Msg Val)

/-- 意味: 引数の無い関数 `name` の呼び出し。結果の型は `t`。 -/
def valueMsg (name : String) (t : Msg) : Msg :=
  exprMsg "resolved_function_call_base_node" (.mk "googlesql.AnyResolvedFunctionCallBaseProto" [("resolved_function_call_node",
    [.msg (.mk "googlesql.ResolvedFunctionCallProto" [("parent", [.msg (.mk "googlesql.ResolvedFunctionCallBaseProto"
      [("parent", [.msg (typedMsg t)]), ("function", [.msg (.mk "googlesql.FunctionRefProto" [("name", [.str name])])]),
       ("signature", [.msg (.mk "googlesql.FunctionSignatureProto" [("return_type", [argumentMsg t]), ("context_id", [.int 0])])]),
       ("error_mode", [.enum "DEFAULT_ERROR_MODE"])])])])])])

/-- 意味: 残した呼び出し 1 つについての、関数の定義。呼び出しの名前、引数の列、引数をその列として読む本体。`still` は、本体に置き換えたものが
`isStill` であること。`call`、`fn`、`shift`、`zone` は、どこから来たか。答えの中の呼び出し、呼ばれる関数、本体の列の番号を進めた数、書き入れたタイムゾーン。 -/
structure CallSite where
  name : String
  params : List Msg
  type : Ty
  body : Msg
  still : Bool
  call : Msg
  fn : ScopeFun
  shift : Nat
  zone : Option ZoneSet

/-- **One call is kept.** The numbers are those of `inlineCall`, so that both forms of a statement can be compared. A body depends on the default time zone as on an argument:
where the script computed the zone (`zone`), the call hands it to the body.

意味: 関数の呼び出し 1 つを、`site` に加えた定義の名前の呼び出しにする。`inlineCall` が `WITH` の変数にする引数は、ここでも `WITH` の変数にする。`zone` は、スクリプトが決めたタイムゾーンで、本体に書き入れる。
スクリプトが計算したものなら、本体の最後の引数になる。`once` は、式が列をちょうど 1 度だけ、必ず計算される所で読むこと。 -/
def keepCall (fs : List ScopeFun) (zone : Option ZoneSet) (once : Msg → Msg → Bool) (x : Nat × List CallSite) (m : Msg) : Msg × (Nat × List CallSite) :=
  match callIn? fs m with
  | none => (m, x)
  | some (f, args) =>
    let next := x.1 + lastColumn f.body + 1
    let placed : List Placed := (args.zip f.params).zipIdx.map fun y => ⟨y.1.2.1, y.1.1, argumentColumn (next + y.2) y.1.2.1 (ty.write y.1.2.2), ty.write y.1.2.2⟩
    let still (a : Msg) : Bool := isStill a || x.2.any fun s => s.still && isCallOf s.name a
    let computed := placed.filter fun p => !still p.arg
    let text := ty.write (.simple "STRING")
    let col := argumentColumn (next + args.length) "zone" text
    let body := withArguments (placed.map fun p => (p.name, columnRead p.col p.type)) (shifted x.1 f.body)
    let handed : List Msg := if zone = some .held then [ZoneSet.held.msg] else []
    let inside := match zone with
      | none => body
      | some (.named z) => inZone (ZoneSet.named z).msg body
      | some .held => inZone (columnRead col text) body
    let bound := placed.any fun p => (!still p.arg || readsWith p.arg) && !once p.col body
    let name := (if bound then boundPrefix else calledPrefix) ++ toString x.2.length
    let types := placed.map (·.type) ++ handed.map fun _ => text
    let call := if types.isEmpty then valueMsg name (ty.write f.type) else
      callMsg name types ((placed.map fun p => if still p.arg then p.arg else columnRead p.col p.type) ++ handed) (ty.write f.type) false
    (if computed.isEmpty then call else withMsg (ty.write f.type) (computed.map fun p => (p.col, p.arg)) call,
      next + args.length, x.2 ++ [⟨name, placed.map (·.col) ++ handed.map (fun _ => col), f.type, inside, computed.isEmpty && isStill body, m, f, x.1, zone⟩])
where
  /-- The call of `name`, without a `WITH` around it. -/
  isCallOf (name : String) : Msg → Bool
    | .mk "googlesql.AnyResolvedExprProto" [("resolved_function_call_base_node", [.msg (.mk _ [("resolved_function_call_node", [.msg (.mk _ [("parent", [.msg call])])])])])] =>
      (oneMsg call "function").bind (·.get? "name") == some [.str name]
    | _ => false
  /-- A variable of a `WITH` expression: `Expr.direct` may put its expression there. -/
  readsWith (a : Msg) : Bool := isStill a && tally (fun _ => false) (fun c => c.type == "googlesql.ResolvedColumnProto" && match c.get? "table_name" with
    | some [.str t] => t == "$with_expr" || inlinedPrefix.toList.isPrefixOf t.toList
    | _ => false) a != 0

/-- 意味: 答えの中の、関数 `fs` の呼び出しを、名前の付いた関数の呼び出しとして残したものと、その定義。`once` は `keepCall` に渡すもの。 -/
def keptCalls (fs : List ScopeFun) (zone : Option ZoneSet) (once : Msg → Msg → Bool) (m : Msg) : Msg × List CallSite :=
  if fs.isEmpty then (m, []) else
    let x := rebuild (keepCall fs zone once) m (lastColumn m + 1, [])
    (x.1, x.2.2)

/-- 意味: 答えの中の式が、列をちょうど 1 度だけ、必ず計算される所で読むこと。読めない式では、そうでないとする。 -/
def readsOnce (env : Env) (col body : Msg) : Bool :=
  match colRule.parse col, (rules env Proto.maxDepth).1.parse body with
  | .ok c, .ok b => b.needs c
  | _, _ => false

/-- 意味: 残した呼び出しの、名前と定義。 -/
def CallSite.definition (env : Env) (s : CallSite) : V (String × FunDef) := do
  let ps ← mapV colRule.parse s.params
  let b ← (rules env Proto.maxDepth).1.parse s.body
  .ok (s.name, ⟨ps, s.type, b⟩)

end Flowtract.GoogleSql.Tree
