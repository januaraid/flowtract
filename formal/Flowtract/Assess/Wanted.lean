import Flowtract.Assess.Walk
import Flowtract.Assess.Provisional
import Flowtract.GoogleSql.Tree.Template

/-!
# Flowtract.Assess.Wanted — what is known of a call whose meaning an external contract could give

A function Flowtract gives no meaning to can be used under an external contract, if it is called like a function. To write
the contract, an author (a person or an external AI) needs the name, the form of the call, the types and the names of the arguments
and the type of the result. This module collects what the analyzer's answer, or only the words of the SQL, say of it — and says
what they do not say. It proposes no clause: what a function promises stands in its documentation, not in the SQL.
-/

namespace Flowtract.Assess

open Flowtract.Proto (Msg Val)
open Flowtract.GoogleSql.Tree (Token Decls)

/-- 意味: 名前が `w` の関数に、契約を書けること。関数の呼び出しの形をしていて、Flowtract が意味を与えていない。SQL での大文字と小文字は区別しない。契約には、
BigQuery の関数の名前を大文字で書く。 -/
def contractible (w : String) : Bool :=
  let w := Feature.upper w
  !Translate.notCalls.contains w && (Translate.names w).isSome && !GoogleSql.Tree.hasMeaning (Translate.ownAnswered w)

/-- 題名: 大文字と小文字だけが違う 2 つの名前では、契約を書けるかどうかの判定が同じである

変数:
* `v` — SQL に書かれた名前。例: `search`
* `w` — 同じ名前の別の書き方。例: `SEARCH` -/
theorem contractible_case (v w : String) (h : Feature.upper v = Feature.upper w) : contractible v = contractible w := by
  simp only [contractible, h]

/-- 意味: 契約の候補になる引数 1 つ。名前（無ければ空）と、型か種類（分からなければ「なし」）。 -/
structure Param where
  name : String
  type : Option String
  deriving DecidableEq

/-- 意味: 契約を書けば使える呼び出し 1 つについて、分かっていること。

* `function` — 関数の名前。契約の `callee.fn` に書く。
* `form` — 呼び出しの形。
* `params` — 引数の名前と型。名前は `inputs`（表関数の定数の引数では `options`）に、型は `form`（同じく `consts`）に書く。
* `result` — 結果の型。解析器が述べたときだけ。
* `columns` — 引数の中で読む列の名前。
* `unknown` — 分かっていないこと。
* `contract` — 契約の書き出し。分からない所は `‹…›` で、何も約束しない（`Tree.Template`）。 -/
structure Wanted where
  function : String
  form : String
  params : List Param
  result : Option String
  columns : List String
  unknown : List String
  contract : String
  deriving DecidableEq

/-- 意味: 語の並びの初めに書かれた名前（大文字）。引用符の無い名前の中の `-` も含める。名前が無ければ空。 -/
def nameAt : List Token → String
  | .word w :: .sign c :: rest => if c = '.' || c = '-' then w ++ c.toString ++ nameAt rest else w
  | .word w :: _ => w
  | _ => ""

/-- 意味: 引数がモデルなら、その名前。 -/
def Param.model? (p : Param) : Option String := p.type.bind (Feature.after? "MODEL ")

/-- 意味: 呼び出しが引数に取るモデルの名前。 -/
def Wanted.models (w : Wanted) : List String := w.params.filterMap (·.model?)

namespace Wanted

/-! ## From the words of the SQL -/

/-- 意味: 括弧の中身を、一番外側のコンマで分けたもの。`depth` は、開いている括弧の数。閉じる括弧で終わる。 -/
def arguments : (depth : Nat) → List Token → List Token → List (List Token)
  | _, now, [] => [now.reverse]
  | d, now, .sign c :: ts =>
    if c = ')' && d = 0 then if now.isEmpty then [] else [now.reverse]
    else if c = ',' && d = 0 then now.reverse :: arguments d [] ts
    else arguments (if c = '(' || c = '[' then d + 1 else if c = ')' || c = ']' then d - 1 else d) (.sign c :: now) ts
  | d, now, t :: ts => arguments d (t :: now) ts

/-- 意味: 引数の語から分かること。`名前 => 値` の名前と、モデル、表、文字列の定数であること。 -/
def paramOf : List Token → Param
  | .word n :: .sign '=' :: .sign '>' :: ts => ⟨n.toLower, sort ts⟩
  | ts => ⟨"", sort ts⟩
where
  sort : List Token → Option String
    | .word "MODEL" :: ts => some ("MODEL " ++ String.join (ts.map fun | .word w => w | .sign c => c.toString | .quoted _ => ""))
    | .word "TABLE" :: _ | .sign '(' :: .word "SELECT" :: _ | .sign '(' :: .word "WITH" :: _ | .sign '(' :: .word "FROM" :: _ => some "a table"
    | [.quoted _] => some "STRING"
    | _ => none

/-- 意味: 文の中の、名前が `fn`（大文字）の呼び出しのそれぞれの引数の語。`before` は、読んだ語（後ろから）。 -/
def argsNamed (fn : String) : List Token → List Token → List (List (List Token))
  | _, [] => []
  | before, .sign '(' :: ts =>
    let n := GoogleSql.Tree.nameBefore before
    (if (Feature.after? "SAFE." n).getD n = fn then [arguments 0 [] ts] else []) ++ argsNamed fn (.sign '(' :: before) ts
  | before, t :: ts => argsNamed fn (t :: before) ts

/-- 意味: 文の中の、名前が `fn`（大文字）の呼び出しのそれぞれの引数。 -/
def callsNamed (fn : String) (before ts : List Token) : List (List Param) := (argsNamed fn before ts).map (·.map paramOf)

/-- 意味: 文の中の呼び出しが `MODEL` の後に挙げる、モデルの名前（大文字）。 -/
def modelsIn : List Token → List String
  | .sign c :: .word "MODEL" :: ts => (if c = '(' || c = ',' then [nameAt ts] else []) ++ modelsIn ts
  | _ :: ts => modelsIn ts
  | [] => []

/-- What no answer of the analyzer and no word of the SQL can say. -/
def clauses : String :=
  "whether equal arguments give equal results, which results are possible and when the call fails: a contract states of these only what the documentation or the owner of the function states"

/-- 意味: 語（後ろから）の先頭にある名前の、さらに前の語。`-` は、プロジェクトの名前の一部とみなす。 -/
def wordBehind : List Token → Option String
  | .word _ :: .sign '.' :: ts | .word _ :: .sign '-' :: ts => wordBehind ts
  | .word _ :: .word w :: _ => some w
  | _ => none

/-- 意味: 開き括弧の直前に書かれた名前（大文字）。構文の語と、呼び出しではない名前（書き込む表など。`Tokens.namesNoCall`）は除く。 -/
def calledNames : List Token → List Token → List String
  | _, [] => []
  | before, .sign '(' :: ts =>
    let n := GoogleSql.Tree.nameBefore before
    let n := (Feature.after? "SAFE." n).getD n
    (if n = "" || Tokens.notCalls.contains n || (wordBehind before).any Tokens.namesNoCall.contains then [] else [n]) ++ calledNames (.sign '(' :: before) ts
  | before, t :: ts => calledNames (t :: before) ts

/-- 意味: 直前に `SAFE.` の付いた呼び出しのうち、契約でしか意味を与えられない関数の名前（大文字）。`before` は、読んだ語（後ろから）。 -/
def safeNames : List Token → List Token → List String
  | _, [] => []
  | before, .sign '(' :: ts =>
    (match Feature.after? "SAFE." (GoogleSql.Tree.nameBefore before) with
    | some n => if contractible n then [n] else []
    | none => []) ++ safeNames (.sign '(' :: before) ts
  | before, t :: ts => safeNames (t :: before) ts

/-- 意味: 名前 `n`（大文字）が、文にどう書かれているか。引用符は除き、プロジェクトの名前の中の `-` も含める。見つからなければ `n`。 -/
def writtenIn (sql : List Char) (n : String) : String :=
  let inName (c : Char) : Bool := c.isAlphanum || c = '_' || c = '.' || c = '-'
  let runs := (sql.filter (· ≠ '`')).splitBy fun a b => inName a && inName b
  match runs.find? fun r => (String.ofList r).toUpper.endsWith n with
  | some r => if '.' ∈ n.toList && (Translate.routine? (String.ofList r)).isSome then String.ofList r
      else String.ofList (r.drop (r.length - n.toList.length))
  | none => n

/-- 意味: 名前が `fn` の、引数の語が `args` である呼び出しの、契約の書き出し。モデルか表を渡していなければ、式の中の呼び出しとみなす。 -/
def contractFor (sql : List Char) (fn : String) (args : List (List Token)) : String :=
  let ps := args.map fun a => (a, paramOf a)
  let model := ps.findSome? fun p => p.2.type.bind (Feature.after? "MODEL ")
  let tables := (ps.filter (·.2.type == some "a table")).length
  let consts := ps.filter fun p => p.2.type != some "a table" && (p.2.type.bind (Feature.after? "MODEL ")).isNone
  let value : List Token → List Token
    | .word _ :: .sign '=' :: .sign '>' :: ts => ts
    | ts => ts
  if model.isNone && tables = 0 then GoogleSql.Tree.Template.scalarText fn "" (GoogleSql.Tree.Template.hole ".scalar, .aggregate or .window")
      (ps.map (·.2.name)) (ps.map fun p => (GoogleSql.Tree.Template.constantOf (value p.1)).map (·.1)) none
  else GoogleSql.Tree.Template.tableText (fun n => writtenIn sql n) (arguments 0 []) fn (model.map (writtenIn sql)) tables (consts.map fun p => (p.2.name, value p.1))

/-- 意味: 解析できなかった文の呼び出しのうち、契約 `declared`（関数の名前）も意味も無く、契約を書けるものについて、字面だけで分かること。 -/
def ofWords (declared : List String) (sql : String) : List Wanted :=
  let ts := GoogleSql.Tree.tokensSeen sql.toList
  let fns := (calledNames [] ts).eraseDups.filter fun n =>
    contractible n && !(declared.map Feature.upper).any fun d => d = n || d.endsWith n && (Translate.routine? d).isSome
  (fns.flatMap fun up => (argsNamed up [] ts).map fun args =>
    let ps := args.map paramOf
    let fn := writtenIn sql.toList up
    let tables := (ps.filter (·.type == some "a table")).length
    let isTable := 0 < tables || ps.any fun p => (p.type.bind (Feature.after? "MODEL ")).isSome
    { function := fn, result := none, columns := [], contract := contractFor sql.toList fn args
      params := ps.map fun p => match p.type.bind (Feature.after? "MODEL ") with
        | some m => { p with type := some ("MODEL " ++ writtenIn sql.toList m) }
        | none => p
      form := if !isTable then "a function in an expression (scalar, aggregate or window), or a table function without a table (tables [])"
        else if tables = 1 then "a table function with one table: rowwise if the documentation says that it works row by row and hands the columns of the table on, table otherwise"
        else "a table function with " ++ toString tables ++ " tables (tables)"
      unknown := ["the types of the arguments whose type is not given", if isTable then "the names and types of the columns of the tables and of every column of the result, also those the SQL does not read" else "the type of the result"] ++
        (if tables = 1 then ["for a function that works row by row, the place of the new columns among those of its table (placement); without it the SQL has to read the result by column names"] else []) ++
        [clauses] }).eraseDups

/-- 意味: 契約の書き出しに、プロジェクトの文が関数を作るなら、その文（`Translate.definitionPart`）を書き足したもの。`defs` は、関数の名前と、作る文。 -/
def withDefinition (defs : List (String × String)) (w : Wanted) : Wanted :=
  match defs.find? fun d => GoogleSql.mayName w.function d.1 with
  | none => w
  | some d =>
    let said := "fn := " ++ w.function.quote
    match w.contract.splitOn said with
    | a :: b :: rest => { w with contract := a ++ said ++ Translate.definitionPart d.2 ++ said.intercalate (b :: rest) }
    | _ => w

/-! ## From the answer of the analyzer -/

private def strOf (m : Msg) (f : String) : Option String := match m.get? f with | some [.str s] => some s | _ => none
private def msgOf (m : Msg) (f : String) : Option Msg := match m.get? f with | some [.msg x] => some x | _ => none
private def msgsOf (m : Msg) (f : String) : List Msg := ((m.get? f).getD []).filterMap fun | .msg x => some x | _ => none

private def typeText (m : Msg) : Option String :=
  (GoogleSql.Tree.ty.parse m).toOption.map fun t => match t.sql? with | some s => s.text | none => t.show

private def argumentType (a : Msg) : Option String := (msgOf a "type").bind typeText

/-- 意味: シグネチャの引数のうち、呼び出しが渡すもの。 -/
private def given (a : Msg) : Bool := match a.get? "num_occurrences" with | some [.int 0] => false | _ => true

/-- 意味: 呼び出しの種類（式の中の関数、集計関数、ウィンドウ関数）。メッセージの種類から。 -/
def forms : List (String × String) :=
  [("googlesql.ResolvedFunctionCallProto", "scalar"), ("googlesql.ResolvedAggregateFunctionCallProto", "aggregate"), ("googlesql.ResolvedAnalyticFunctionCallProto", "window")]

/-- 意味: 呼び出しの名前。文に書かれた呼び出し `calls` のうち、同じ場所のものの名前（引用符を除く）。1 つに決まらなければ、答えの中の名前。 -/
private def writtenName (calls : List GoogleSql.Tree.WrittenCall) (base : Msg) (answered : String) : String :=
  let named := match (GoogleSql.Tree.placeOf base).map fun p => GoogleSql.Tree.outermost (calls.filter fun w => w.place.any (GoogleSql.Tree.insideOf · p)) with
    | some [w] => w.name
    | _ => none
  match named with
  | some n => if (Translate.names n.toUpper).isSome && (Translate.routine? n).isNone then n.toUpper else n
  | none => answered

/-- 意味: 答えの中の呼び出しのうち、契約も意味も無く、契約を書けるもの。`assumed` は、診断のために宣言した関数か。その結果の型は、プロジェクトの文の書いたもの（`stated`）でなければ、仮定なので述べない。 -/
def ofAnswer (D : Decls) (m : Msg) (stated : Bool := false) : List Wanted :=
  let calls := GoogleSql.Tree.writtenCalls m
  Walk.foldMsg (fun acc x =>
    match forms.lookup x.type, Walk.firstOf "googlesql.ResolvedFunctionCallBaseProto" x with
    | some form, some base =>
      match (msgOf base "function").bind (strOf · "name"), msgOf base "signature" with
      | some n, some s =>
        let assumed := (Feature.after? (Provisional.group ++ ":") n).isSome
        let native := (Feature.after? "GoogleSQL:" n).map Feature.upper
        if D.externs.any (·.name = n) || !(assumed || (native.map contractible).getD false) then acc else
          let args := (msgsOf s "argument").filter given
          let sqlType (a : Msg) : Option GoogleSql.Core.SqlType := ((msgOf a "type").bind fun t => (GoogleSql.Tree.ty.parse t).toOption).bind (·.sql?)
          let fn := native.getD (writtenName calls base ((Feature.after? (Provisional.group ++ ":") n).getD n))
          let w : Wanted := {
            function := fn, form
            contract := GoogleSql.Tree.Template.scalarText fn "" ("." ++ form) (args.map fun a => ((msgOf a "options").bind (strOf · "argument_name")).getD "")
              (args.map sqlType) (if assumed && !stated then none else (msgOf s "return_type").bind sqlType)
            params := ((msgsOf s "argument").filter given).map fun a => ⟨((msgOf a "options").bind (strOf · "argument_name")).getD "", argumentType a⟩
            result := if assumed && !stated then none else (msgOf s "return_type").bind argumentType
            columns := (msgsOf base "argument_list").flatMap fun a => Walk.foldMsg (fun cs y =>
              if y.type = "googlesql.ResolvedColumnRefProto" then match (msgOf y "column").bind (strOf · "name") with
                | some c => if cs.contains c then cs else cs ++ [c]
                | none => cs else cs) a []
            unknown := (if assumed then [(if stated then "" else "the type of the result; ") ++ "the types of the arguments are those of the SQL, the declared ones can differ"] else []) ++ [clauses] }
          if acc.contains w then acc else acc ++ [w]
      | _, _ => acc
    | _, _ => acc) m []

/-- 題名: 例: `F(a, b => TABLE t)` の引数は 2 つで、2 つ目は `b` という名前の表である -/
example : callsNamed "F" [] [.word "F", .sign '(', .word "A", .sign ',', .word "B", .sign '=', .sign '>', .word "TABLE", .word "T", .sign ')'] =
    [[⟨"", none⟩, ⟨"b", some "a table"⟩]] := by decide +kernel

end Wanted

end Flowtract.Assess
