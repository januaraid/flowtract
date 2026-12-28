import Flowtract.GoogleSql.Routine
import Flowtract.GoogleSql.Core.Tables
import Flowtract.GoogleSql.Tree.Table
import Flowtract.GoogleSql.Tree.Sem
import Flowtract.GoogleSql.Tree.Read
import Flowtract.GoogleSql.Tree.Fault
import Flowtract.GoogleSql.Tree.Tables

/-!
# Flowtract.GoogleSql.Tree.Convert — from the analyzer's tree to a plan of the core

The analyzer refers to columns by id, the core by position. `Scan.conv` gives for every scan a plan
(`Plan`) whose columns are exactly the columns the scan passes on, in their order.

* **Column scoping.** An occurrence of a column is accepted only where the column exists, and only
  if it is written as it was introduced (`place`). Otherwise the answer contradicts itself.
* **Subqueries and external calls** are not expressions of the core. They become operators below the
  one that uses them, which append a column (`Hoist`). So an operand of an IF branch that is not
  chosen is computed as well: its failure counts as possible.
* **Types.** After every scan the plan must have the types the analyzer states (`checked`).
* What has no counterpart is refused with a reason. Nothing is approximated.

That the plan means what the tree means is `Flowtract.GoogleSql.Tree.Preserve`.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value SqlType Rel Row Callee Contract)

/-! ## Scope -/

/-- 意味: 宣言されたテーブル。`names` は宣言での列名、`types` は値の意味を持つ列の型、`pos` は、宣言での列の位置から、その中での位置。
値の意味を持たない型の列には位置が無い。 -/
structure Layout where
  names : List String
  types : List SqlType
  pos : List (Option Nat)

/-- 意味: 契約と、解析器の答えの中での関数の対応 1 つ。

* `name` — 解析器の答えの中での関数の名前。
* `context` — 契約から解析器に宣言した関数では、宣言したシグネチャの番号。解析器が初めから知っている関数では「なし」で、番号の代わりに、引数と
  結果の型で見分ける。
* `given` — 表関数の、宣言した定数の引数のそれぞれを、契約の呼び出しが渡すかどうか。
* `spelling` — SQL での書き方。書き方が 2 通りある相手は、対応も 2 つある。
* `repeats` — プロジェクトの契約が、同じ引数に同じ結果を約束していること。`contract` は、約束を除いたものである。
* `exact` — Flowtract が 1 つの呼び出しの形から作った契約であること。その形とまったく同じ呼び出しにだけ使う（`shapeFits`）。 -/
structure Extern where
  name : String
  context : Option Int
  contract : Contract
  given : List Bool := []
  spelling : Option Spelling := some ⟨contract.callee.fn, true, true⟩
  repeats : Bool := false
  exact : Bool := false

/-- 意味: 走査を変換した結果。実行計画と、その列。 -/
structure Plan where
  rel : Rel
  cols : List Col

/-- What the conversion knows about the project. `models`: the name and the number of a model in the answer, and
the declared name of the model. `inner`: inside the recursive part of a query. -/
structure Decls where
  tables : String → Option Layout
  externs : List Extern := []
  contracts : List Contract := []
  models : List (String × Int × String) := []
  inner : Bool := false

/-- 意味: 再帰する問い合わせの、自分自身を読む部分から見える宣言。作業テーブルが、型 `ts` の列を持つ表として加わる。 -/
def Decls.bind (D : Decls) (ts : List SqlType) : Decls :=
  { D with tables := fun n => if n = Core.workName then some ⟨[], ts, (List.range ts.length).map some⟩ else D.tables n, inner := true }

def Decls.core (D : Decls) : Core.Decls := ⟨fun n => (D.tables n).map (·.types), D.contracts⟩

/-- 意味: 答えの中の名前と番号が指すモデルの、宣言した名前。 -/
def Decls.model? (D : Decls) (name : String) (id : Int) : Option String :=
  (D.models.find? fun m => decide (m.1 = name ∧ m.2.1 = id)).map (·.2.2)

/-- 意味: 契約の相手が、解析器がシグネチャ `sig` で答えた関数であること。 -/
def Extern.answers (e : Extern) (sig : Sig) : Bool := match e.context with
  | some k => decide (k = sig.context)
  | none => decide (expandedTypes sig = e.contract.form.input.map some ∧ sig.ret.type.bind Ty.sql? = e.contract.form.output.head?)
where
  expandedTypes (sig : Sig) : List (Option SqlType) := (expand sig.args []).map (·.bind Ty.sql?)

/-- 意味: 答えの中の、表関数でない関数の呼び出しに使う契約。 -/
def Decls.extern? (D : Decls) (name : String) (sig : Sig) : Option Contract :=
  (D.externs.find? fun e => decide (e.name = name ∧ e.contract.callee.model = none) && e.answers sig).map (·.contract)

/-- The names of the columns a call hands over as its table, as the call names them. -/
def relationNames (resolved : List Kept) : List (Option String) :=
  (resolved.filterMap fun k => oneMsg k.msg "relation_argument").flatMap fun r => ((r.get? "column").getD []).map fun
    | .msg c => match c.get? "name" with
      | some [.str n] => some n.toLower
      | _ => none
    | _ => none

/-- 意味: 渡された表のそれぞれの、列の、書かれたとおりの名前と型。名前の無い列と、値の意味を持たない型では、その所が「なし」。 -/
def relationColumns (resolved : List Kept) : List (List (Option String × Option SqlType)) :=
  (resolved.filterMap fun k => oneMsg k.msg "relation_argument").map fun r => ((r.get? "column").getD []).map fun
    | .msg c => ((match c.get? "name" with
        | some [.str n] => some n
        | _ => none), (oneMsg c "type").bind fun t => match ty.parse t with
        | .ok t => t.sql?
        | .error _ => none)
    | _ => (none, none)

/-- 意味: 渡された列 `names` の中での、契約の列の位置。大文字と小文字は区別しない。無い列や、2 つある列があれば「なし」。 -/
def positions (names : List (Option String)) : List String → Option (List Nat)
  | [] => some []
  | c :: cs => match (List.range names.length).filter fun i => names[i]? = some (some c.toLower) with
    | [i] => (positions names cs).map (i :: ·)
    | _ => none

/-- 意味: 行ごとの表関数の結果の行。入力の行 `r` の全体と、関数が返した列 `v` を、契約が述べる順に並べる。 -/
def placed : Core.Placement → Row → Row → Row
  | .before, r, v => v ++ r
  | .after, r, v => r ++ v

/-- The same as positions in the row `r ++ v`, for `m` columns of the input and `k` new ones. -/
def placing : Core.Placement → Nat → Nat → List Nat
  | .before, m, k => (List.range k).map (m + ·) ++ List.range m
  | .after, m, k => List.range (m + k)

mutual
/-- 意味: 定数の式の値。STRUCT の並びも定数とみなす。 -/
def constOf : Expr → Option Value
  | .lit _ l _ _ => l.value?
  | .makeStruct _ fs => (constsOf fs).map fun vs => some (.struct vs)
  | _ => none
def constsOf : List Expr → Option (List Value)
  | [] => some []
  | e :: es => do some ((← constOf e) :: (← constsOf es))
end

/-- 意味: 呼び出しが渡していない引数の代わりに、解析器の答えに入る値。宣言で、この値を既定値にする。 -/
def omitted : Value := some (.str "flowtract: this argument is not given")

/-- 意味: 答えの中の定数の引数のうち、呼び出しが実際に渡したもの。 -/
def givenOf (vs : Row) : Row := vs.filter fun v => decide (v ≠ omitted)

/-- 意味: 呼び出しが渡す列の名前が、契約の述べるとおりであること。関数は列を名前で見分ける。値と型だけを見ると、同じ型の 2 つの列を取り違えても
分からない。行ごとの関数には、契約に無い列も渡してよく、それは結果に写るだけである。結果の新しい列と同じ名前の列を渡す文は、解析器が断る（2 つの列が同じ名前になる）。 -/
def namesFit (c : Contract) (resolved : List Kept) : Bool := match c.form with
  | .rowwise .. => (positions (relationNames resolved) c.inputs).isSome
  | _ => decide (relationNames resolved = c.inputs.map fun n => some n.toLower)

/-- 意味: 呼び出しが渡す列の型が、契約の述べるとおりであること。行ごとの関数では、契約が名前を挙げた列だけを比べる。 -/
def columnsFit (c : Contract) (resolved : List Kept) : Bool :=
  let types := (relationColumns resolved).map (·.map (·.2))
  match c.form with
  | .rowwise i _ => (positions (relationNames resolved) c.inputs).any fun is => decide (is.map (fun j => (types.flatten[j]?).join) = i.map some)
  | .table i _ => decide (types.flatten = i.map some)
  | .tables is _ => decide (types = is.map (·.map some))
  | _ => true

/-- 意味: 答えの中の表関数の呼び出しの、定数の引数の型。書かれた順で、渡していない引数の分も並ぶ。 -/
def constTypes (sig : Sig) : List (Option SqlType) := sig.args.filterMap fun a => a.type.map Ty.sql?

/-- 意味: 定数の引数の値が `vs` である呼び出しが渡した引数の型が、STRUCT の項目の名前と順序も含めて、契約のとおりであること。NULL とだけ書いた引数は、どの型とも合う。 -/
def typesFit (c : Contract) (sig : Sig) (vs : Row) : Bool :=
  let given := (vs.zip (constTypes sig)).filter fun x => decide (x.1 ≠ omitted)
  decide ((constTypes sig).length = vs.length ∧ given.length = c.consts.length) && (given.zip c.consts).all fun x => decide (x.1.1 = none ∨ x.1.2 = some x.2)

/-- 意味: 呼び出しの、渡した列の名前と、渡した定数の引数の型が、契約に書いてあるものとまったく同じであること。名前の大文字と小文字も、NULL とだけ書いた引数の型も比べる。1 つの呼び出しの形から作った契約だけに求める。 -/
def shapeFits (c : Contract) (sig : Sig) (resolved : List Kept) (vs : Row) : Bool :=
  decide ((relationColumns resolved).flatten.map (·.1) = c.inputs.map some ∧
    ((vs.zip (constTypes sig)).filter fun x => decide (x.1 ≠ omitted)).map (·.2) = c.consts.map some)

/-- 意味: 答えの中の表関数の呼び出しが、契約の述べる呼び出しであること。関数の名前、番号、モデルのほか、渡した定数の引数がどれか（`vs`）、その型、契約が値を述べる引数の値、渡した列の名前と型が、
どれも契約のとおりである。`exact` の契約では、名前と型が、書いてあるものとまったく同じである（`shapeFits`）。 -/
def Extern.takes (e : Extern) (name : String) (sig : Sig) (model : Option String) (resolved : List Kept) (vs : Row) : Bool :=
  decide (e.name = name ∧ e.contract.callee.model = model ∧ e.given = vs.map fun v => decide (v ≠ omitted)) &&
    e.answers sig && namesFit e.contract resolved && columnsFit e.contract resolved && typesFit e.contract sig vs && e.contract.meets (givenOf vs) &&
    (!e.exact || shapeFits e.contract sig resolved vs)

/-- 意味: 答えの中の表関数の呼び出しに使う契約。呼び出しが 2 つ以上の契約に合えば、どれとも決めず、「なし」とする。 -/
def Decls.tvf? (D : Decls) (name : String) (sig : Sig) (model : Option String) (resolved : List Kept) (vs : Row) : Option Contract :=
  match D.externs.filter fun e => e.takes name sig model resolved vs with
  | [e] => some e.contract
  | _ => none

mutual
/-- The type of the analyzer's tree for a type of the model of values. -/
def plainTy : SqlType → Ty
  | .bool => .simple "BOOL" | .int64 => .simple "INT64" | .float64 => .simple "DOUBLE" | .string => .simple "STRING"
  | .date => .simple "DATE" | .timestamp => .simple "TIMESTAMP" | .json => .simple "JSON" | .numeric => .simple "NUMERIC"
  | .bignumeric => .simple "BIGNUMERIC" | .bytes => .simple "BYTES" | .time => .simple "TIME" | .datetime => .simple "DATETIME"
  | .interval => .simple "INTERVAL" | .geography => .simple "GEOGRAPHY"
  | .range .date => .range (.simple "DATE") | .range .datetime => .range (.simple "DATETIME") | .range .timestamp => .range (.simple "TIMESTAMP")
  | .array t => .array (plainTy t)
  | .struct fs => .struct (plainTys fs)
def plainTys : List (String × SqlType) → List (String × Ty)
  | [] => []
  | (n, t) :: rest => (n, plainTy t) :: plainTys rest
end

/-! ### Arguments handed over as a table

A contract about a function of the project may name the parameters of the function (`options`) and state no constants. The arguments need not be
constants then: the external processing receives their values as the one row of its last table. -/

/-- 意味: 契約が、引数の値を、最後の入力の表のただ 1 行として受け取ると述べていること。引数の名前（`options`）を書き、定数の引数の型（`consts`）を書かない契約である。
このとき、引数は定数でなくてよい。 -/
def byRow (c : Contract) : Bool := decide (c.options ≠ [] ∧ c.consts = [] ∧ c.callee.model = none) && c.form.whole?.isSome

/-- 意味: 名前 `name`、シグネチャ `sig` の呼び出しの、引数の値を表の 1 行として受け取る契約。その呼び出しに結び付く契約がちょうど 1 つで、それがそう述べているときだけ。 -/
def rowContract? (E : List Extern) (name : String) (sig : Sig) : Option Contract :=
  match E.filter fun e => decide (e.name = name) && e.answers sig with
  | [e] => if e.given = [] ∧ byRow e.contract = true then some e.contract else none
  | _ => none

/-- 意味: 引数の値の表の、列の名前と型。契約の最後の入力の表のものである。 -/
def rowColumns (c : Contract) : List (String × SqlType) :=
  let types := match c.form with
    | .tables is _ => is.getLast?.getD []
    | f => f.input
  (c.inputs.drop (c.inputs.length - types.length)).zip types

/-- 意味: 渡された引数を述べる部分に、引数の値の表の列を加えたもの。解析器が、その表を渡す呼び出しについて述べる形と同じに書く。 -/
def withRow (c : Contract) (resolved : List Kept) : List Kept :=
  resolved ++ [⟨.mk "googlesql.TVFArgumentProto" [("relation_argument", [.msg (.mk "googlesql.TVFRelationProto"
    [("column", (rowColumns c).map fun x => .msg (.mk "googlesql.TVFRelationColumnProto" [("name", [.str x.1]), ("type", [.msg (ty.write (plainTy x.2))])]))])])]⟩]

/-- 意味: 型のある引数（値の引数）を除いたシグネチャ。 -/
def Sig.withoutValues (sig : Sig) : Sig := { sig with args := sig.args.filter (·.type.isNone) }

def TvfArg.value? : TvfArg → Option Expr
  | .scalar e => some e
  | _ => none

def ArgVal.value? : ArgVal → Option Value
  | .scalar v => some v
  | _ => none

/-- 意味: 引数の値の、値でない引数（表とモデル）の後に、値の引数を 1 行に並べた表を置いたもの。 -/
def asRow (vs : List ArgVal) : List ArgVal := vs.filter (·.value?.isNone) ++ [.relation [vs.filterMap (·.value?)]]

/-- 題名: 表関数の呼び出しに使う契約は、プロジェクトの契約と Flowtract が呼び出しの形から作った契約の中で、その呼び出しに合うただ 1 つのものである -/
theorem Decls.tvf_only {D : Decls} {name : String} {sig : Sig} {model : Option String} {resolved : List Kept} {vs : Row} {c : Contract}
    (h : D.tvf? name sig model resolved vs = some c) : ∃ e ∈ D.externs, e.contract = c ∧ e.takes name sig model resolved vs = true ∧
      ∀ e' ∈ D.externs, e'.takes name sig model resolved vs = true → e' = e := by
  unfold Decls.tvf? at h
  split at h
  · rename_i e he
    cases h
    have h1 := List.mem_filter.1 (he ▸ List.mem_singleton_self e)
    exact ⟨e, h1.1, rfl, h1.2, fun e' h2 h3 => List.mem_singleton.1 (he ▸ List.mem_filter.2 ⟨h2, h3⟩)⟩
  · cases h

/-- **Another contract changes nothing for the calls it is not about.** The other calls are matched as without it.

題名: 契約を 1 つ加えても、その契約に合わない表関数の呼び出しに使う契約は、変わらない

変数:
* `D` — 加える前の宣言
* `a`、`b` — 加える場所の前と後の対応
* `e` — 加える契約の対応
* `name`、`sig`、`model`、`resolved`、`vs` — 呼び出し。例: `top_k => 10` を渡す呼び出しと、`top_k` が 5 の契約 -/
theorem Decls.tvf_added {D : Decls} {a b : List Extern} {e : Extern} {name : String} {sig : Sig} {model : Option String} {resolved : List Kept} {vs : Row}
    (hD : D.externs = a ++ b) (h : e.takes name sig model resolved vs = false) :
    { D with externs := a ++ e :: b }.tvf? name sig model resolved vs = D.tvf? name sig model resolved vs := by
  simp only [Decls.tvf?, hD, List.filter_append, List.filter_cons, h, Bool.false_eq_true, ↓reduceIte]

/-- 意味: 渡した定数の引数の型が、STRUCT の項目の名前も含めて、契約のとおりであること。NULL とだけ書いた引数は、どの型とも合う。 -/
def constsFit (c : Contract) (args : List TvfArg) : Bool :=
  let given := args.filterMap fun
    | .scalar x => if constOf x = some omitted then none else some (decide (constOf x = some none), x.type.sql?)
    | _ => none
  decide (given.length = c.consts.length) && (given.zip c.consts).all fun x => x.1.1 || decide (x.1.2 = some x.2)

/-- 意味: 答えの中の結果の列の名前が、契約の出力の列のとおりであること。1 つの関数に出力の違う契約が 2 つ以上あるときに、別の契約の列の名前で
結果を読むことを防ぐ。列の型は、ここではなく、計画の全体の型を調べるとき（`checked`）に確かめる。 -/
def outputsFit (c : Contract) (out : List (String × Ty)) : Bool :=
  let names := out.map (·.1.toLower)
  match c.form with
  | .rowwise _ to =>
    let new := to.map (·.1.toLower)
    decide ((if c.place = .before then names.take new.length else names.drop (names.length - new.length)) = new)
  | f => match f.whole? with
    | some (_, to) => decide (names = to.map (·.1.toLower))
    | none => false

/-- A list of names or types in a message. -/
def listed (l : List String) : String := if l = [] then "none" else ", ".intercalate l

def _root_.Flowtract.GoogleSql.Core.FixedValue.show : Core.FixedValue → String
  | .bool b => if b then "TRUE" else "FALSE"
  | .int i => toString i
  | .text s => "'" ++ s ++ "'"

/-- 意味: 契約が述べる、定数の引数の値を書いた文。例: `top_k => 5`、`argument 1 with TRUE AS flatten_json_output`。 -/
def fixedText (c : Contract) (x : Core.Fixed) : String :=
  let arg := match c.options[x.arg]? with
    | some n => if n = "" then "constant argument " ++ toString (x.arg + 1) else n
    | none => "constant argument " ++ toString (x.arg + 1)
  if x.field = "" then arg ++ " => " ++ x.value.show else arg ++ " with " ++ x.value.show ++ " AS " ++ x.field

/-- 意味: 表関数の呼び出しが、契約 `c` とどう違うかの文。入力の列の名前と、定数の引数を、呼び出しと契約とで並べる。違いが無ければ、空文字列。 -/
def difference (c : Contract) (resolved : List Kept) (args : List TvfArg) : String :=
  let cols := (relationNames resolved).map (·.getD "(without a name)")
  let consts := args.filterMap fun | .scalar x => if constOf x = some omitted then none else some x.type.show | _ => none
  "; ".intercalate
    ((if namesFit c resolved then [] else ["the columns it hands over are " ++ listed cols ++ ", the contract names " ++ listed (c.inputs.map (·.toLower))]) ++
     (if !namesFit c resolved || columnsFit c resolved then [] else ["the columns it hands over have the types " ++
        listed ((relationColumns resolved).flatten.map fun x => x.1.getD "(without a name)" ++ " " ++ (x.2.map (·.text)).getD "(a type without value semantics)") ++
        ", the contract states " ++ listed ((c.inputs.zip (match c.form with | .tables is _ => is.flatten | f => f.input)).map fun x => x.1 ++ " " ++ x.2.text)]) ++
     (if constsFit c args then [] else ["its constant arguments have the types " ++ listed consts ++ ", the contract states " ++
        listed ((c.consts.zipIdx.map fun (t, i) => (match c.options[i]? with | some n => if n = "" then "" else n ++ " => " | none => "") ++ t.text))]) ++
     (let vs := args.filterMap fun | .scalar x => if constOf x = some omitted then none else some (constOf x).join | _ => none
      if !constsFit c args || c.meets vs then [] else ["the contract is about calls with " ++ listed ((c.fixed.filter fun x => !x.met c.consts vs).map (fixedText c))]))

/-- 意味: 表関数の呼び出しに合う契約が無いことの理由。同じ関数とモデルの契約があれば、それとの違いを述べる。 -/
def Decls.noTvf (D : Decls) (name : String) (sig : Sig) (model : Option String) (resolved : List Kept) (args : List TvfArg) : ReadRefusal :=
  match D.externs.filter fun e => decide (e.name = name ∧ e.contract.callee.model = model) && e.answers sig with
  | [] => .external "table function" (name ++ (model.map (" with the model " ++ ·)).getD "")
  | es => .arguments ((es.head?.map (·.contract.callee.fn)).getD name) (match es.filter fun e => difference e.contract resolved args = "" with
    | a :: b :: _ => "two or more contracts fit it (variants " ++ listed ([a, b].map fun e => "\"" ++ e.contract.callee.variant ++ "\"") ++
        "), and none is preferred: state in the contracts the values that tell them apart (fixed); an argument written as NULL fits every type"
    | _ => match (es.map fun e => difference e.contract resolved args).filter (· ≠ "") with
      | [] => "it gives other arguments than the ones the contract names"
      | ds => " / or: ".intercalate ds.eraseDups)

/-- 意味: 外側の問い合わせから見える列と、その行での位置。`types` は、外側の行の列の型。 -/
structure Outer where
  cols : List (Col × Nat) := []
  types : List SqlType := []

/-- The columns of a row while a scan is converted; `none`: a column without an id. -/
abbrev Slots := List (Option Col)

/-- What an operator below the expression has to compute first. It appends one column.

意味: 式の中のサブクエリか外部呼び出し。下に置く演算になり、その値の列を 1 つ足す。`value` は、サブクエリの中から見える列にするために、
先に計算しておく式。`fresh` は、行ごとに新しい値を返す関数の呼び出し。 -/
inductive Hoist where
  | sub (k : Core.SubKind) (q : Rel)
  | call (f : Callee) (args : List Core.Expr)
  | value (e : Core.Expr)
  | fresh (f : Core.FreshFn)

def Hoist.over (h : Hoist) (n : Nat) (q : Rel) : Rel :=
  match h with
  | .sub k s => .apply k n s q
  | .call f as => .call f [] as q
  | .value e => .project ((List.range n).map .col ++ [e]) q
  | .fresh f => .window [] [] (.pos (.fresh f) 0 none []) [] q

/-- The hoisted operators over `q`, which has `n` columns. -/
def hoist : List Hoist → Nat → Rel → Rel
  | [], _, q => q
  | h :: hs, n, q => hoist hs (n + 1) (h.over n q)

/-- 意味: `q` の行の全体の集約と、その値の上の式。列が 1 つの、1 行だけの表になる。 -/
def over (e : Core.Expr) (aggs : List Core.AggCall) (q : Rel) : Rel := .project [e] (.agg [] aggs q)

/-- The comparison of the outer value at `n` with the value of a subquery. -/
def inEq (n : Nat) : Core.Expr := .call .eq [.outer n, .col 0]
/-- 意味: `x IN (SELECT …)` の値を、比較の結果の最大値と、比較が NULL かどうかの最大値から決める。 -/
def inPick : Core.Expr :=
  .ite (.col 0) (.lit .bool (some (.bool true))) (.ite (.col 1) (.lit .bool none) (.lit .bool (some (.bool false))))
/-- 意味: `x IN (SELECT …)` の値。`x` は、外側の行の `n` 番目の値。等しい行があれば TRUE、無くて、比べると NULL になる行があれば
NULL、そのほかは FALSE。 -/
def inSub (n : Nat) : Rel → Rel :=
  over inPick [⟨.max, [inEq n]⟩, ⟨.max, [.call .isNull [inEq n]]⟩]

/-- 意味: `ARRAY(SELECT …)` の値。行が無ければ、空の配列。 -/
def arraySub (t : SqlType) : Rel → Rel :=
  over (.ifNull (.col 0) (.lit t (some (.arr [])))) [⟨.arrayAgg, [.col 0]⟩]

/-- 意味: 行の順序に意味がある走査の計画。`rel` の行を、`order` の順に並べたものが、走査の行である。同順位の行の順は決まらない。`cur` は `rel` の列で、
走査が上に渡さない列は、番号の無い列とする。 -/
structure OrderedPlan where
  cur : Slots
  rel : Rel
  order : List (Core.Expr × Core.Dir)

/-- The columns `cols` of a row; the others stay in the row without a name. -/
def shown (cols : List Col) (cur : Slots) : Slots := cur.map fun s => s.filter fun c => cols.contains c

/-- 意味: `ARRAY(SELECT … ORDER BY …)` の値。`j` 番目の列の値を、並べた順に集める。行が無ければ、空の配列。 -/
def arrayBy (t : SqlType) (r : OrderedPlan) (j : Nat) : Rel :=
  over (.ifNull (.col 0) (.lit t (some (.arr [])))) [⟨.arrayAggBy none (r.order.map (·.2)), .col j :: r.order.map (·.1)⟩] r.rel

/-! ## Columns -/

def bad {β : Type} (what detail : String) : V β := refuse (.inconsistent what detail)

/-- 意味: 列の出現の位置。その番号の列があって、しかも同じ記述であるときだけ。 -/
def place (cur : Slots) (c : Col) : V Nat :=
  match cur.findIdx? fun s => s.any (·.id = c.id) with
  | some i => if cur[i]? = some (some c) then .ok i
      else bad "column" s!"{c.name} (id {c.id}) is not described as where it was introduced"
  | none => bad "column" s!"{c.name} (id {c.id}) does not exist where it is read"

/-- An occurrence of a column as an expression. -/
def colExpr (o : Outer) (cur : Slots) (c : Col) (correlated : Bool) : V Core.Expr :=
  if correlated then
    match o.cols.find? fun x => decide (x.1.id = c.id) with
    | some (c', i) => if c' = c then .ok (.outer i)
        else bad "column" s!"{c.name} (id {c.id}) is not described as where it was introduced"
    | none => bad "column" s!"{c.name} (id {c.id}) of an outer query does not exist where it is read"
  else do .ok (.col (← place cur c))

/-- 意味: 2 つの並びに、同じ番号の列が無いこと。1 つの並びの中では、同じ列が何度出てもよい（`SELECT a, a AS b` の列の並び）。 -/
def separateIds (p q : List Col) : Bool := decide (∀ a ∈ p.map (·.id), a ∉ q.map (·.id))

/-- The columns `cols` of a plan with the columns `cur`. One column may be passed on several times. -/
def pick (cur : Slots) (cols : List Col) (q : Rel) : V Plan := do
  let is ← cols.mapM (place cur)
  .ok ⟨if is = List.range cur.length then q else .project (is.map .col) q, cols⟩

def slots (cs : List Col) : Slots := cs.map some

/-! ## Types -/

def sqlType (t : Ty) : V SqlType :=
  match t.sql? with
  | some s => .ok s
  | none => refuse (.exprType t.show)

theorem sqlType_ok {t : Ty} {s : SqlType} (h : sqlType t = .ok s) : t.sql? = some s := by
  unfold sqlType at h
  split at h
  · cases h; assumption
  · simp [refuse] at h

/-- The plan has the types the analyzer states. -/
def checked (D : Decls) (o : Outer) (p : Plan) : V Plan := do
  let ts ← p.cols.mapM fun c => sqlType c.type
  if p.rel.type? D.core o.types = some ts then .ok p
  else refuse (.types ((relFault D.core o.types p.rel).getD "the types of the columns of a query"))

/-! ## Functions -/

/-- 意味: 関数の呼び出しを、中核の式で書く。`t` は結果の型。 -/
def Op.expr (t : SqlType) : Op → List Core.Expr → Option Core.Expr
  | .fn f, as => some (.call f as)
  | .safe f, as => some (.safe f as)
  | .atNow false f, as => some (.call f (.call .now [] :: as))
  | .atNow true f, as => some (.safe f (.call .now [] :: as))
  | .greater true, [a, b] => some (.call .lt [b, a])
  | .greater false, [a, b] => some (.call .le [b, a])
  | .notEqual, [a, b] => some (.call .not [.call .eq [a, b]])
  | .between, [x, a, b] => some (.conn false [.call .le [a, x], .call .le [x, b]])
  | .inList, x :: a :: as => some (.conn true ((a :: as).map fun b => .call .eq [x, b]))
  | .nullIf, [a, b] => some (.ite (.call .eq [a, b]) (.lit t none) a)
  | .concat, a :: as => some (as.foldl (fun x y => .call .concat [x, y]) a)
  | .dateSub, [d, n] => some (.call .dateAdd [d, .call .neg [n]])
  | _, _ => none

/-- CASE: WHEN and THEN in turn, at the end ELSE. `test` makes the condition of a WHEN. -/
def caseExpr (test : Core.Expr → Core.Expr) : List Core.Expr → Option Core.Expr
  | [e] => some e
  | w :: a :: rest => do some (.ite (test w) a (← caseExpr test rest))
  | [] => none

/-- COALESCE and IFNULL. -/
def firstExpr : List Core.Expr → Option Core.Expr
  | [] => none
  | [e] => some e
  | e :: es => do some (.ifNull e (← firstExpr es))

/-- The forms that do not evaluate all operands. -/
def lazyExpr (name : String) (as : List Core.Expr) : Option Core.Expr :=
  if name = "GoogleSQL:$and" then some (.conn false as)
  else if name = "GoogleSQL:$or" then some (.conn true as)
  else if name = "GoogleSQL:if" then
    match as with
    | [c, a, b] => some (.ite c a b)
    | _ => none
  else if name = "GoogleSQL:ifnull" ∨ name = "GoogleSQL:coalesce" then firstExpr as
  else if name = "GoogleSQL:$case_no_value" then caseExpr id as
  else if name = "GoogleSQL:$case_with_value" then
    match as with
    | x :: w :: a :: rest => caseExpr (fun w => .call .eq [x, w]) (w :: a :: rest)
    | _ => none
  else none

def orRefuse {β : Type} (r : ReadRefusal) : Option β → V β
  | some b => .ok b
  | none => refuse r

/-- The arguments of a call, as the analyzer types them. -/
def argTypes (f : Fn) : String :=
  let ts := f.sig.args.flatMap fun a => match a.type with
    | some t => List.replicate a.count.toNat t.show
    | none => []
  if ts.isEmpty then "without arguments" else "on " ++ ", ".intercalate ts

/-- 意味: 関数は表にあるが、この呼び方には意味が定まっていないという理由。`SAFE.`、DISTINCT、引数の型を述べる。 -/
def badCall (f : Fn) (distinct : Bool := false) : ReadRefusal :=
  .call f.name (argTypes f ++ (if distinct then ", with DISTINCT," else "") ++ (if f.safe then ", written with SAFE.," else "") ++ " has no meaning defined")

def bareFn (f : Fn) : ReadRefusal := badCall f

/-- 意味: 契約の対応の中で、`SAFE.` を付けた呼び出しの名前の前に付ける目印。解析器の答えの名前は、`:` で始まらない。 -/
def safeMark : String := ":SAFE:"

/-- 意味: 契約を宣言した行ごとの関数の相手。`SAFE.` を付けた呼び出しでは、それ用に作った契約（`Core.Contract.guarded`）の相手。無ければ「なし」。 -/
def scalarCallee (D : Decls) (f : Fn) : Option Callee := do
  let c ← D.extern? f.name f.sig
  let c ← if f.safe then D.extern? (safeMark ++ f.name) f.sig else some c
  match c.form with
    | .scalar .. => if c.consts = [] then some c.callee else none
    | _ => none

/-- A column a projection passes on: one of the computed columns `cs` with the expressions `es`, or one of the input. -/
def outExpr (cur : Slots) (cs : List Col) (es : List Core.Expr) (c : Col) : V Core.Expr :=
  match cs.findIdx? (·.id = c.id) with
  | some i => match es[i]? with
    | some e => if cs[i]? = some c then .ok e else bad "column" s!"{c.name} (id {c.id}) is not described as where it was introduced"
    | none => bad "ResolvedProjectScan" "computed columns"
  | none => do .ok (.col (← place cur c))

/-! ## Order, aggregates, windows -/

def dirOf (i : OrderItem) : V Core.Dir :=
  if i.nulls = "ORDER_UNSPECIFIED" ∨ i.nulls = "" then .ok { desc := i.descending }
  else if i.nulls = "NULLS_FIRST" then .ok { desc := i.descending, farNulls := i.descending }
  else if i.nulls = "NULLS_LAST" then .ok { desc := i.descending, farNulls := !i.descending }
  else refuse (.value "ResolvedOrderByItem" "null_order" i.nulls "NULLS FIRST and NULLS LAST")

def orderExprs (o : Outer) (cur : Slots) (is : List OrderItem) : V (List (Core.Expr × Core.Dir)) :=
  is.mapM fun i => do .ok (← colExpr o cur i.col i.correlated, ← dirOf i)

/-- A constant argument: of LIMIT, or an option of a table function. -/
def countOf : Expr → V Nat
  | .lit _ (.int k) _ _ => if 0 ≤ k then .ok k.toNat else refuse (.value "ResolvedLimitOffsetScan" "limit" "a negative number" "an integer literal; BigQuery itself accepts no other expression than a parameter there")
  | _ => refuse (.value "ResolvedLimitOffsetScan" "limit" "an expression" "an integer literal; BigQuery itself accepts no other expression than a parameter there")

/-- The rows LIMIT and OFFSET take.

意味: `LIMIT` と `OFFSET` の数から、取り出す行の範囲。`OFFSET` が無ければ先頭から。 -/
def limitSpan (limit offset : Option Expr) : V Core.Span := do
  let n ← orRefuse (.field "ResolvedLimitOffsetScan" "limit") limit >>= countOf
  match offset with
  | none => .ok { count := n }
  | some e => do .ok { skip := ← countOf e, count := n }

/-- Whether the call leaves out NULLs as written. RESPECT NULLS removes nothing (`Fn.respectsNulls`). -/
def ignoreOf (f : Fn) (nulls : String) : V Bool :=
  if defaultNulls nulls ∨ (nulls = "RESPECT_NULLS" ∧ f.respectsNulls = true) then .ok false
  else if nulls = "IGNORE_NULLS" then .ok true
  else refuse (.value "ResolvedAggregateFunctionCall" "null_handling_modifier" nulls "IGNORE NULLS")

def havingOf : Option String → V (Option Bool)
  | none => .ok none
  | some kind =>
    if kind = "MAX" then .ok (some true) else if kind = "MIN" then .ok (some false)
    else refuse (.value "ResolvedAggregateHavingModifier" "kind" kind "MAX and MIN")

def limitOf : Option Expr → V (Option Nat)
  | none => .ok none
  | some e => do .ok (some (← countOf e))

/-- 意味: 集約関数に付く指定を、中核の指定で書く。`width` は、行ごとに計算する式の数（関数の引数、`HAVING` の式、`ORDER BY` のキー）。`DISTINCT` の
ほかに指定が無ければ「なし」。NULL を読み飛ばす関数の `LIMIT` は、NULL を除いてから数える（`nullsRead`）。 -/
def aggMods (f : Fn) (width : Nat) (distinct : Bool) (nulls : String) (having : Option String) (order : List OrderItem) (limit : Option Expr) :
    V (Option Core.AggMods) := do
  let _ ← ignoreOf f nulls
  let ignore := decide (nullsRead f nulls limit = "IGNORE_NULLS")
  let max ← havingOf having
  let dirs ← order.mapM dirOf
  let n ← limitOf limit
  if ignore = false ∧ max = none ∧ dirs = [] ∧ n = none then .ok none
  else .ok (some ⟨width - order.length - having.toList.length, distinct, ignore, max, dirs, n⟩)

/-- 意味: 集約関数を中核の関数で書く。指定が無ければ中核の関数そのもの、あれば、指定の付いた関数。COUNT(DISTINCT x) は中核の関数の 1 つ、
指定の無い COUNTIF は、TRUE でない行を NULL にした COUNT。 -/
def aggCall (D : Decls) (f : Fn) (t : Ty) (distinct : Bool) (m : Option Core.AggMods) (as : List Core.Expr) : V Core.AggCall :=
  if f.safe then refuse (bareFn f) else
  match D.extern? f.name f.sig with
  | some c => match c.form, distinct, m with
    | .aggregate .., false, none => if c.consts = [] then .ok ⟨.ext c.callee [], as⟩ else refuse (.external "aggregate function" f.name)
    | _, _, _ => refuse (if distinct then badCall f true else .external "aggregate function" f.name)
  | none => match t.sql?.bind (aggOf f.name) with
    | none => refuse (bareFn f)
    | some a => match m, distinct with
      | some m, _ => .ok ⟨.of m a, as⟩
      | none, true => match a, as with
        | .count, [e] => .ok ⟨.countDistinct, [e]⟩
        | _, _ => .ok ⟨.of { args := as.length, distinct := true } a, as⟩
      | none, false => match a, as with
        | .lib .countIf, [e] => .ok ⟨.count, [.ite e (.lit .int64 (Value.int 1)) (.lit .int64 none)]⟩
        | _, _ => .ok ⟨a, as⟩

/-- 意味: 窓の範囲を中核の範囲で書く。 -/
def frameConv (is : List OrderItem) : Option (String × Bound × Bound) → V (Option Core.Frame)
  | none => .ok none
  | some fr => match windowFrame is fr with
    | some g => .ok (some g)
    | none => refuse (.value "ResolvedWindowFrame" "frame" (fr.1 ++ " " ++ kind fr.2.1 ++ " .. " ++ kind fr.2.2)
        "ROWS and RANGE between UNBOUNDED, CURRENT ROW and a constant that is not negative, in RANGE of the type of the one ORDER BY key (INT64, NUMERIC, BIGNUMERIC, or FLOAT64 below 2^970)")
where
  kind : Bound → String | .mk k _ => k

/-- A function of a place in the partition. The keys of the order stand after the arguments, except for the functions that have a name of their own. -/
def posCall (p : Core.PosFn) (es : List Core.Expr) (order : List (Core.Expr × Core.Dir)) (g : Option Core.Frame) : Core.WinFn × List Core.Expr :=
  match p, es, g with
  | .rowNumber, [], none => (.rowNumber, [])
  | .shift true, [a], none => (.lag, [a])
  | .shift false, [a], none => (.lead, [a])
  | p, es, g => (.pos p es.length g (order.map (·.2)), es ++ order.map (·.1))

/-- An aggregate function over a frame. -/
def frameCall (a : Core.AggCall) (order : List (Core.Expr × Core.Dir)) (g : Core.Frame) : Core.WinFn × List Core.Expr :=
  if g.lo = .free ∧ g.hi = .free then (.whole a.fn, a.args)
  else if a.fn = .sum ∧ g = ⟨false, .free, .cur⟩ then (.sumRows, a.args)
  else (.frame a.fn a.args.length g (order.map (·.2)), a.args ++ order.map (·.1))

/-- 意味: 窓関数を中核の関数と引数で書く。`is` と `order` は、窓の `ORDER BY` と、それを変換したもの。 -/
def winCall (D : Decls) (f : Fn) (t : Ty) (distinct : Bool) (nulls : String) (is : List OrderItem) (fr : Option (String × Bound × Bound))
    (as : List Core.Expr) (order : List (Core.Expr × Core.Dir)) : V (Core.WinFn × List Core.Expr) :=
  if f.safe then refuse (badCall f distinct) else
  match D.extern? f.name f.sig with
  | some c => match c.form, fr, distinct with
    | .window .., none, false => if c.consts = [] ∧ defaultNulls nulls = true then .ok (.ext c.callee [], as) else refuse (.external "window function" f.name)
    | _, _, _ => refuse (.external "window function" f.name)
  | none => match t.sql?.bind (posOf f.name · nulls), fr with
    | some p, fr => do
      let g ← frameConv is fr
      if distinct = false ∧ g.isSome = p.framed then .ok (posCall p as order g) else refuse (badCall f distinct)
    | none, none => refuse (badCall f distinct)
    | none, some fr => do
      let g ← frameConv is (some fr)
      let m ← aggMods f as.length distinct nulls none [] none
      let a ← aggCall D f t distinct m as
      match g with
      | some g => .ok (frameCall a order g)
      | none => refuse (badCall f distinct)

/-! ## The names with a meaning -/

/-- 意味: 名前 `name`（解析器の答えでの名前）の関数の、少なくともどれかの呼び出しに、Flowtract が契約なしで意味を与えていること。意味を引く表のどれか、
または `MAX_BY` と `MIN_BY` の読み替えに、名前がある。この関数の契約は断られる。 -/
def hasMeaning (name : String) : Bool :=
  lazyNames.contains name || ops.any (·.1.1 == name) || typedAll.contains name || (freshOf name).isSome || isAgg name || isPos name || (byKind name).isSome

theorem hasMeaning_called {f : Fn} {ps : List Int} {t : Option SqlType} {n : Nat} {o : Op} (h : calledFor f ps t n = some o) : hasMeaning f.name = true := by
  unfold calledFor at h
  split at h
  · rename_i g hg
    simp [hasMeaning, typedOf_name hg]
  · simp only [calledOp, Option.bind_eq_some_iff] at h
    obtain ⟨op, h, -⟩ := h
    have h := lookup_mem.1 (show (ops.lookup (f.name, ps)).isSome = true by
      obtain ⟨a, h, -⟩ := h; rw [show ops.lookup (f.name, ps) = some a from h]; rfl)
    obtain ⟨x, hx, e⟩ := List.mem_map.1 h
    have : ops.any (·.1.1 == f.name) = true := List.any_eq_true.2 ⟨x, hx, by simp [e]⟩
    simp [hasMeaning, this]

theorem hasMeaning_agg {D : Decls} {f : Fn} {t : Ty} {d : Bool} {m : Option Core.AggMods} {as : List Core.Expr} {a : Core.AggCall}
    (hD : D.extern? f.name f.sig = none) (h : aggCall D f t d m as = .ok a) : hasMeaning f.name = true := by
  unfold aggCall at h
  split at h
  · cases h
  · simp only [hD] at h
    split at h
    · cases h
    · rename_i a' ha
      obtain ⟨s, -, ha⟩ := Option.bind_eq_some_iff.1 ha
      obtain ⟨g, hg, -⟩ := Option.bind_eq_some_iff.1 ha
      simp [hasMeaning, isAgg, hg]

theorem hasMeaning_win {D : Decls} {f : Fn} {t : Ty} {d : Bool} {n : String} {is : List OrderItem} {fr : Option (String × Bound × Bound)}
    {as : List Core.Expr} {order : List (Core.Expr × Core.Dir)} {c : Core.WinFn × List Core.Expr}
    (hD : D.extern? f.name f.sig = none) (h : winCall D f t d n is fr as order = .ok c) : hasMeaning f.name = true := by
  unfold winCall at h
  split at h
  · cases h
  · simp only [hD] at h
    split at h
    · rename_i p _ hp
      obtain ⟨s, -, hp⟩ := Option.bind_eq_some_iff.1 hp
      obtain ⟨g, hg, -⟩ := Option.bind_eq_some_iff.1 hp
      simp [hasMeaning, isPos, hg]
    · cases h
    · obtain ⟨_, _, h⟩ := bind_ok.1 h
      obtain ⟨_, _, h⟩ := bind_ok.1 h
      obtain ⟨a, ha, _⟩ := bind_ok.1 h
      exact hasMeaning_agg hD ha

/-! ## The conversion -/

/-- The plans of the queries named by WITH. -/
abbrev Withs := List (String × Plan)

/-- The condition that is always TRUE. -/
abbrev yesExpr : Core.Expr := .lit .bool (Value.bool true)

/-- What stands in the way of a condition that has to be computed at its place, and what to write instead. `other` names the subqueries and external calls.

意味: 条件より先に行う計算 `hs` があるために条件を断るときの、理由と、代わりに書けるもの。TO_JSON_STRING の引数の `-0.0` のための計算があれば、それを挙げる。 -/
def heldBack (hs : List Hoist) (other : String) : String × String :=
  if hs.any fun | .fresh .zero => true | _ => false then
    ("TO_JSON_STRING of a value with a FLOAT64 inside, which BigQuery writes as 0 or as -0 if it is -0.0", "an expression without one (for a FLOAT64 x, write x + 0.0, which is never -0.0)")
  else (other, "an expression without one; the value can be computed first, as a column of a subquery in FROM, and the condition can read that column (also as the argument of a function)")

/-- The join of two plans. A condition with a subquery or an external call becomes the filter over all pairs of rows; for an outer join it is
refused. `hs` has to be evaluated before the condition `c`. -/
def joinPlan (D : Decls) (o : Outer) (h : Head) (kind : String) (j : Core.JoinKind × Plan × Plan) (c : Core.Expr) (hs : List Hoist) : V Plan :=
  let cols := j.2.1.cols ++ j.2.2.cols
  let pairs := fun c => Rel.join j.1 j.2.1.cols.length j.2.2.cols.length c j.2.1.rel j.2.2.rel
  match hs with
  | [] => do checked D o (← pick (slots cols) h.cols (pairs c))
  | _ :: _ => do
    if kind ≠ "INNER" then
      let p := heldBack hs ("a subquery or an external call in the condition of an outer join, or of a MERGE, where BigQuery itself refuses a subquery that reads a table (a WITH expression, or a call of a SQL " ++
        "function with a computed argument, counts as a subquery if a variable or parameter is read more than once or only inside IF, CASE, AND and the like)")
      refuse (.value "ResolvedJoinScan" "expression" p.1 p.2)
    let q ← checked D o (← pick (slots cols) cols (pairs yesExpr))
    checked D o (← pick (slots q.cols ++ hs.map fun _ => none) h.cols (.filter c (hoist hs q.cols.length q.rel)))

abbrev noHoist (n : Nat) (hs : List Hoist) (where_ : String) : V Unit :=
  if n = 0 ∧ hs.isEmpty then .ok () else refuse (.value where_ "expression" (heldBack hs "a subquery or an external call").1 (heldBack hs "").2)

/-- One window function after the other; every one appends its column. -/
def winsConv (D : Decls) (o : Outer) : List (List (Col × Bool) × List OrderItem × Col × Win) → List (List Core.Expr) →
    Slots → Rel → V (Slots × Rel)
  | (p, is, c, .mk f t _ d nulls fr) :: ws, as :: ass, cur, q => do
    let part ← p.mapM fun x => colExpr o cur x.1 x.2
    let order ← orderExprs o cur is
    let (fn, args) ← winCall D f t d nulls is fr as order
    if cur.any (·.any (·.id = c.id)) then bad "column" s!"id {c.id} is introduced twice"
    winsConv D o ws ass (cur ++ [some c]) (.window part order fn args q)
  | [], [], cur, q => .ok (cur, q)
  | _, _, _, _ => bad "window functions" "lengths differ"

/-- 意味: 変換が読む集合演算を述べた文。 -/
def setOperationsRead : String := "UNION ALL, UNION DISTINCT, INTERSECT DISTINCT and EXCEPT DISTINCT, of columns with value semantics"

/-- The union of the inputs, in their order. -/
def unionAll : List Rel → V Rel
  | [] => bad "ResolvedSetOperationScan" "no input"
  | [q] => .ok q
  | q :: qs => do .ok (.union q (← unionAll qs))

/-- A call of a table function with a contract, if its output has `n` columns. The table `q` has `m` columns, described by `resolved`. -/
def tvfRel (c : Contract) (consts : Row) (resolved : List Kept) (n : Nat) (q : Rel) (m : Nat) : Option Rel :=
  match c.form with
  | .rowwise _ to => match some c.place, positions (relationNames resolved) c.inputs with
    | some p, some is =>
      let r := .rowwise c.callee consts is to.length q
      if n = m + to.length then some (if placing p m to.length = List.range (m + to.length) then r else .project ((placing p m to.length).map .col) r) else none
    | _, _ => none
  | f => match f.whole? with
    | some (_, to) => if n = to.length then some (.table c.callee consts q) else none
    | none => none

/-- The elements of an array beside their row, and the condition on them. -/
def arrayRel (e : Core.Expr) (outer : Bool) (q : Rel) : Option Core.Expr → Rel
  | none => .unnest e outer q
  | some p => .filter p (.unnest e outer q)

/-- 意味: 結合の種類と、その左と右。RIGHT は、左右を入れ替えた LEFT。 -/
def joinOf (kind : String) (p q : Plan) : V (Core.JoinKind × Plan × Plan) :=
  if kind = "INNER" then .ok (.inner, p, q) else if kind = "LEFT" then .ok (.left, p, q)
  else if kind = "FULL" then .ok (.full, p, q) else if kind = "RIGHT" then .ok (.left, q, p)
  else refuse (.value "ResolvedJoinScan" "join_type" kind "INNER, LEFT, RIGHT and FULL")

def subKind (kind : String) : V Core.SubKind :=
  if kind = "SCALAR" then .ok .scalar else if kind = "EXISTS" then .ok .exists
  else refuse (.value "ResolvedSubqueryExpr" "subquery_type" kind "SCALAR, EXISTS, ARRAY, IN and EQ_ANY")

/-- The columns handed to a subquery, with their positions in the row in which it is evaluated. A column of a query two levels out is not
in that row; it is computed as one more column first, the next of which has the position `n`. -/
def handedFrom (o : Outer) (cur : Slots) : Nat → List (Col × Bool) → V (List (Col × Nat) × List Hoist)
  | _, [] => .ok ([], [])
  | n, (c, false) :: ps => do
    let i ← place cur c
    let r ← handedFrom o cur n ps
    .ok ((c, i) :: r.1, r.2)
  | n, (c, true) :: ps => do
    let e ← colExpr o cur c true
    let r ← handedFrom o cur (n + 1) ps
    .ok ((c, n) :: r.1, .value e :: r.2)

def handed (o : Outer) (cur : Slots) (n : Nat) (ps : List (Col × Bool)) : V (List (Col × Nat) × List Hoist) := do
  if !distinctIds (ps.map (·.1)) then bad "ResolvedSubqueryExpr" "a column is handed over twice"
  handedFrom o cur n ps

/-- The columns of a query two levels out that a subquery sees. -/
def outerSlots (ps : List (Col × Bool)) : Slots := (ps.filter (·.2)).map fun p => some p.1

/-- The names of the fields of a STRUCT type. -/
def structNames (t : Ty) : V (List String) := do
  match ← sqlType t with
  | .struct fs => .ok (fs.map (·.1))
  | _ => bad "ResolvedMakeStruct" "a type that is no STRUCT"

/-- The types of a row in which a subquery is evaluated. A column without an id holds another subquery or call of the same expression; the
subquery cannot read it, so its type does not matter here. The plan of the whole scan is checked again with the types it really has. -/
def rowTypes (cur : Slots) : V (List SqlType) :=
  cur.mapM fun c => match c with
    | some c => sqlType c.type
    | none => .ok .bool

/-- 意味: 副問い合わせとして書く `WITH` の検査。変数と結果の型が値の意味を持ち、変数の番号が、ほかの列の番号と紛れないこと（`ownNumbers`）。 -/
def withCheck (t : Ty) (vars : List (Col × Expr)) (result : Expr) : V Unit :=
  match if result.type = t then Expr.direct vars result else none with
  | some _ => .ok ()
  | none => do
    let _ ← sqlType t
    let _ ← vars.mapM fun w => sqlType w.1.type
    if !ownNumbers vars result then bad "ResolvedWithExpr" "a variable has the number of another column that is read"
    .ok ()

mutual

/-- The conversions between types that have a meaning, for a diagnosis. -/
def castsText : String := ", ".intercalate (casts.map fun c => c.1.1.text ++ " to " ++ c.1.2.text)

/-- 意味: 式の変換。`cur` は、式が計算される行の列。結果は、中核の式と、その前に下で計算しておくものの並び。それらは
`cur` の後ろに、順に 1 列ずつ足される。 -/
def Expr.conv (D : Decls) (W : Withs) (o : Outer) (cur : Slots) : Expr → V (Core.Expr × List Hoist)
  | .lit t l _ _ => do
    let s ← sqlType t
    match l.value? with
    | some v => if v.HasType s then .ok (.lit s v, []) else bad "ResolvedLiteral" "the value does not have the type"
    | none => refuse (.constant ("of type " ++ t.show))
  | .col c k => do .ok (← colExpr o cur c k, [])
  | .call f t as => do
    let (es, hs) ← Exprs.conv D W o cur as
    let s ← sqlType t
    if f.name ∈ lazyNames then
      if as.any (fun a => (partOf a).isSome) then refuse (bareFn f)
      let e ← orRefuse (bareFn f) (lazyExpr f.name es)
      .ok (e, hs)
    else match scalarCallee D f with
      | some c =>
        if as.any fun a => (partOf a).isSome then refuse (.external "function" f.name)
        .ok (.col (cur.length + hs.length), hs ++ [.call c es])
      | none => match freshOf f.name with
      | some g =>
        if as.length ≠ 0 ∨ g.type ≠ s then refuse (bareFn f)
        .ok (.col (cur.length + hs.length), hs ++ [.fresh g])
      | none =>
        let e ← orRefuse (bareFn f) ((calledFor f (as.filterMap partOf) (some s) es.length).bind (·.expr s es))
        .ok (e, hs)
  | .cast t a safe => do
    let (e, hs) ← a.conv D W o cur
    if a.type = t then .ok (e, hs)
    else match castOf a.type t safe with
      | some f => .ok (if safe then .safe f [e] else .call f [e], hs)
      | none => refuse (.value "ResolvedCast" "type" (a.type.show ++ " to " ++ t.show ++ if safe then " (SAFE_CAST)" else "") castsText)
  | .makeStruct t as => do
    let (es, hs) ← Exprs.conv D W o cur as
    if es.length ≠ as.length then bad "ResolvedMakeStruct" "a field without a value"
    let names ← structNames t
    if names.length ≠ es.length then bad "ResolvedMakeStruct" "the type has another number of fields"
    .ok (.call (.struct names) es, hs)
  | .getField _ a i => do
    let (e, hs) ← a.conv D W o cur
    .ok (.call (.field i) [e], hs)
  | .withExpr t vs a b => do
    withCheck t vs a
    b.conv D W o cur
  | .subquery _ kind ps (some a) s => do
    if ¬ Compares kind then refuse (.value "ResolvedSubqueryExpr" "subquery_type" kind "SCALAR, EXISTS, ARRAY, IN and EQ_ANY")
    let (e, hs) ← a.conv D W o cur
    let r ← handed o cur (cur.length + hs.length + 1) ps
    let types ← rowTypes (cur ++ hs.map fun _ => none)
    let t ← sqlType a.type
    let more ← rowTypes (outerSlots ps)
    let q ← s.conv D W ⟨r.1, types ++ t :: more⟩
    if q.cols.length ≠ 1 then bad "ResolvedSubqueryExpr" "a subquery of IN with several columns"
    .ok (.col (cur.length + (hs ++ .value e :: r.2).length), hs ++ .value e :: r.2 ++ [.sub .scalar (inSub (cur.length + hs.length) q.rel)])
  | .subquery t "ARRAY" ps none s => do
    let r ← handed o cur cur.length ps
    let types ← rowTypes (cur ++ outerSlots ps)
    let t ← sqlType t
    if s.head.ordered then
      let q ← s.sorted D W ⟨r.1, types⟩
      match s.head.cols with
      | [c] => do
        let j ← place q.cur c
        .ok (.col (cur.length + r.2.length), r.2 ++ [.sub .scalar (arrayBy t q j)])
      | _ => bad "ResolvedSubqueryExpr" "a subquery of ARRAY with several columns"
    else
    let q ← s.conv D W ⟨r.1, types⟩
    if q.cols.length ≠ 1 then bad "ResolvedSubqueryExpr" "a subquery of ARRAY with several columns"
    .ok (.col (cur.length + r.2.length), r.2 ++ [.sub .scalar (arraySub t q.rel)])
  | .subquery _ kind ps none s => do
    let k ← subKind kind
    let r ← handed o cur cur.length ps
    let types ← rowTypes (cur ++ outerSlots ps)
    let q ← s.conv D W ⟨r.1, types⟩
    if k = .scalar ∧ q.cols.length ≠ 1 then bad "ResolvedSubqueryExpr" "a scalar subquery with several columns"
    .ok (.col (cur.length + r.2.length), r.2 ++ [.sub k q.rel])

/-- 意味: 式の並びの変換。前の式のために足した列は、後の式からも数える。日付の部分などの定数は飛ばす。 -/
def Exprs.conv (D : Decls) (W : Withs) (o : Outer) (cur : Slots) : List Expr → V (List Core.Expr × List Hoist)
  | [] => .ok ([], [])
  | a :: as => do
    if (partOf a).isSome then Exprs.conv D W o cur as else
    let (e, hs) ← a.conv D W o cur
    let (es, hs') ← Exprs.conv D W o (cur ++ hs.map fun _ => none) as
    .ok (e :: es, hs ++ hs')

/-- The expressions of computed columns. -/
def Computed.conv (D : Decls) (W : Withs) (o : Outer) (cur : Slots) : List (Col × Expr) → V (List Core.Expr × List Hoist)
  | [] => .ok ([], [])
  | (_, a) :: as => do
    let (e, hs) ← a.conv D W o cur
    let (es, hs') ← Computed.conv D W o (cur ++ hs.map fun _ => none) as
    .ok (e :: es, hs ++ hs')

def Aggs.conv (D : Decls) (W : Withs) (o : Outer) (cur : Slots) : List (Col × Agg) → V (List Core.AggCall × List Hoist)
  | [] => .ok ([], [])
  | (_, .mk f t as d nulls having order limit) :: rest => do
    let m ← aggMods f as.length d nulls having order limit
    let (es, hs) ← Exprs.conv D W o cur as
    if es.length ≠ as.length then refuse (bareFn f)
    let a ← aggCall D f t d m es
    let (as', hs') ← Aggs.conv D W o (cur ++ hs.map fun _ => none) rest
    .ok (a :: as', hs ++ hs')

/-- The arguments of the window functions of one group. -/
def Wins.conv (D : Decls) (W : Withs) (o : Outer) (cur : Slots) : List (Col × Win) → V (List (List Core.Expr) × List Hoist)
  | [] => .ok ([], [])
  | (_, .mk f _ as _ _ _) :: rest => do
    let (es, hs) ← Exprs.conv D W o cur as
    if es.length ≠ as.length then refuse (bareFn f)
    let (ess, hs') ← Wins.conv D W o (cur ++ hs.map fun _ => none) rest
    .ok (es :: ess, hs ++ hs')

def Groups.conv (D : Decls) (W : Withs) (o : Outer) (cur : Slots) : List WinGroup → V (List (List Core.Expr) × List Hoist)
  | [] => .ok ([], [])
  | .mk _ _ fs :: rest => do
    let (ess, hs) ← Wins.conv D W o cur fs
    let (ess', hs') ← Groups.conv D W o (cur ++ hs.map fun _ => none) rest
    .ok (ess ++ ess', hs ++ hs')

/-- 意味: 走査の変換。結果の列は、走査が上に渡す列そのもの。 -/
def Scan.conv (D : Decls) (W : Withs) (o : Outer) : Scan → V Plan
  | .singleRow h => if h.cols = [] then .ok ⟨.values [] [[]], []⟩ else bad "ResolvedSingleRowScan" "a column"
  | .table h n _ is => do
    let l ← orRefuse (undeclared n) (D.tables n)
    if h.all.length ≠ is.length then bad "ResolvedTableScan" "column lists of different lengths"
    if h.cols.length ≠ (h.at is).length then bad "ResolvedTableScan" "column lists of different lengths"
    if !distinctIds h.cols then bad "ResolvedTableScan" "an id occurs twice"
    if !(h.cols.zip (h.at is)).all fun x => l.names[x.2]? == some x.1.name then
      refuse (misnamed n)
    let ps ← (h.cols.zip (h.at is)).mapM fun x => match l.pos[x.2]? with
      | some (some p) => .ok p
      | some none => refuse (.noValueRead n x.1.name x.1.type.show)
      | none => bad "ResolvedTableScan" s!"column {x.1.name} is not declared"
    checked D o ⟨if ps = List.range l.types.length then .scan n else .project (ps.map .col) (.scan n), h.cols⟩
  | .filter h i p => do
    let q ← i.conv D W o
    let (e, hs) ← p.conv D W o (slots q.cols)
    checked D o (← pick (slots q.cols ++ hs.map fun _ => none) h.cols (.filter e (hoist hs q.cols.length q.rel)))
  | .project h [] i => do
    let q ← i.conv D W o
    checked D o (← pick (slots q.cols) h.cols q.rel)
  | .project h cs i => do
    let q ← i.conv D W o
    let (es, hs) ← Computed.conv D W o (slots q.cols) cs
    if !distinctIds (cs.map (·.1)) then bad "ResolvedProjectScan" "an id is introduced twice"
    if !(cs.map (·.1)).all (h.cols.contains ·) then refuse (.value "ResolvedProjectScan" "expr_list" "a computed column that is not passed on" "none")
    let out ← h.cols.mapM (outExpr (slots q.cols) (cs.map (·.1)) es)
    checked D o ⟨.project out (hoist hs q.cols.length q.rel), h.cols⟩
  | .join h kind l r on _ => do
    let lr ← both (l.conv D W o) (r.conv D W o)
    let j ← joinOf kind lr.1 lr.2
    if !separateIds j.2.1.cols j.2.2.cols then bad "ResolvedJoinScan" "both sides have a column of one id"
    let (c, hs) ← On.conv D W o (slots (j.2.1.cols ++ j.2.2.cols)) on
    joinPlan D o h kind j c hs
  | .aggregate h i keys as => do
    let q ← i.conv D W o
    let (ks, hs) ← Computed.conv D W o (slots q.cols) keys
    let cur := slots q.cols ++ hs.map fun _ => none
    let (gs, hs') ← Aggs.conv D W o cur as
    let cs := keys.map (·.1) ++ as.map (·.1)
    if !distinctIds cs then bad "ResolvedAggregateScan" "an id is introduced twice"
    checked D o (← pick (slots cs) h.cols (.agg ks gs (hoist (hs ++ hs') q.cols.length q.rel)))
  | .analytic h i gs => do
    let q ← i.conv D W o
    let (ass, hs) ← Groups.conv D W o (slots q.cols) gs
    let (cur, r) ← winsConv D o (gs.flatMap WinGroup.flat) ass (slots q.cols ++ hs.map fun _ => none)
      (hoist hs q.cols.length q.rel)
    checked D o (← pick cur h.cols r)
  | .setOp h kind is => do
    if !distinctIds h.cols then bad "ResolvedSetOperationScan" "an id occurs twice"
    if is.any fun i => i.2.map (·.type.sql?.isSome) ≠ h.all.map (·.type.sql?.isSome) then
      refuse (.value "ResolvedSetOperationScan" "input_item_list" "a column that has no value semantics in one input only" "columns with value semantics")
    if kind ≠ "UNION_ALL" ∧ h.cols.length ≠ h.all.length then refuse (.value "ResolvedSetOperationScan" "op_type" kind
      "UNION ALL, for columns of a type without value semantics")
    if is.any fun i => (kept i.2).length ≠ h.cols.length then bad "ResolvedSetOperationScan" "an input with another number of columns"
    let q ← unionAll (← Inputs.conv D W o is)
    if kind = "UNION_ALL" then checked D o ⟨q, h.cols⟩
    else if kind = "UNION_DISTINCT" then checked D o ⟨.distinct q, h.cols⟩
    else refuse (.value "ResolvedSetOperationScan" "op_type" kind setOperationsRead)
  | .array h input arrays elems off on outer => do
    let q ← Input.conv D W o input
    match arrays, elems with
    | [a], [c] => do
      let (e, hs) ← a.conv D W o (slots q.cols)
      if !distinctIds (c :: off.toList) || !separateIds q.cols (c :: off.toList) then bad "ResolvedArrayScan" "an id is introduced twice"
      let cur := (slots q.cols ++ hs.map fun _ => none) ++ [some c, off]
      let p ← Cond.conv D W o cur outer on
      checked D o (← pick cur h.cols (arrayRel e outer (hoist hs q.cols.length q.rel) p))
    | _, _ => refuse (.value "ResolvedArrayScan" "array_expr_list" "several arrays" "one array; BigQuery itself does not accept several")
  -- written with other scans, where that is possible (`Tree.Plain`)
  | .pivot .. => refuse (.value "ResolvedPivotScan" "pivot_expr_list" "a call or a column of this form" "calls without HAVING, over columns with value semantics")
  | .unpivot .. => refuse (.value "ResolvedUnpivotScan" "unpivot_arg_list" "columns of this form" "columns with value semantics")
  | .sample .. => refuse (.value "ResolvedSampleScan" "method" "a sample of this form" "a sample of the rows of a table")
  | .grouping h _ _ _ _ _ b => do
    let p ← b.conv D W o
    if p.cols = h.cols then .ok p else bad "ResolvedAggregateScan" "other columns than its grouping sets"
  | .keyed h _ b => do
    let p ← b.conv D W o
    if p.cols = h.cols then .ok p else bad "ResolvedAggregateScan" "other columns than the same scan by the keys of the groups"
  | .withs h es q => do
    let W' ← Entries.conv D W es
    let p ← q.conv D W' o
    if p.cols = h.cols then .ok p else bad "ResolvedWithScan" "other columns than its query"
  | .recursive h b st => do
    if D.inner then refuse (.value "ResolvedRecursiveScan" "recursive_term" "a recursion inside a recursion" "one recursion")
    if W.any fun e => e.2.rel.tables.contains Core.workName then bad "ResolvedRecursiveScan" "a query of WITH that reads the working table"
    if !distinctIds h.cols then bad "ResolvedRecursiveScan" "an id occurs twice"
    if h.cols.length ≠ h.all.length then
      refuse (.value "ResolvedRecursiveScan" "column_list" "a column of a type without value semantics" "columns with value semantics")
    if (b ++ st).any fun i => (kept i.2).length ≠ h.cols.length then bad "ResolvedRecursiveScan" "a term with another number of columns"
    let ts ← h.cols.mapM fun c => sqlType c.type
    let p ← unionAll (← Inputs.conv D W o b)
    let q ← unionAll (← Inputs.conv (D.bind ts) W o st)
    if q.foldsOver Core.workName then
      refuse (.value "ResolvedRecursiveScan" "recursive_term" "an aggregate, a window function or a table function over the reference of the recursion to itself" "none, as the documentation asks")
    checked D o ⟨.recur false p q, h.cols⟩
  | .recursiveRef h => do
    let l ← orRefuse (.inconsistent "ResolvedRecursiveRefScan" "outside of a recursive term") (D.tables Core.workName)
    if !distinctIds h.cols then bad "ResolvedRecursiveRefScan" "an id occurs twice"
    if h.cols.length ≠ (h.at (List.range h.all.length)).length then bad "ResolvedRecursiveRefScan" "column lists of different lengths"
    if h.all.length ≠ l.types.length then bad "ResolvedRecursiveRefScan" "another number of columns than the recursive query"
    let ps ← (h.at (List.range h.all.length)).mapM fun i => match l.pos[i]? with
      | some (some p) => .ok p
      | _ => bad "ResolvedRecursiveRefScan" "a column the recursive query does not have"
    checked D o ⟨if ps = List.range l.types.length then .scan Core.workName else .project (ps.map .col) (.scan Core.workName), h.cols⟩
  | .withRef h n => do
    let p ← orRefuse (.inconsistent "ResolvedWithRefScan" s!"{n} is not defined") (W.lookup n)
    if !distinctIds h.cols then bad "ResolvedWithRefScan" "an id occurs twice"
    if h.cols.length ≠ p.cols.length then bad "ResolvedWithRefScan" "other columns than the query"
    checked D o ⟨p.rel, h.cols⟩
  | .tvf h n _ rs out args is sig => do
    let (vs, m, input) ← TvfArgs.conv D W o args
    let c ← orRefuse (D.noTvf n sig m rs args) (D.tvf? n sig m rs vs)
    if !(constsFit c args && outputsFit c out) then
      refuse (.arguments c.callee.fn (if constsFit c args then "the statement reads its result with the output columns of another contract" else difference c rs args))
    let (q, width) ← orRefuse (.arguments c.callee.fn "it hands over other tables than the contract names") (handedRel c.form input)
    if h.cols.length ≠ h.all.length then refuse (.value "ResolvedTVFScan" "column_list" "a column of a type without value semantics" "none")
    if !distinctIds h.cols then bad "ResolvedTVFScan" "an id occurs twice"
    if h.cols.length ≠ is.length then bad "ResolvedTVFScan" "column lists of different lengths"
    if c.callee.model ≠ m then bad "ResolvedTVFScan" "another model"
    let r ← orRefuse (.external "table function" n) (tvfRel c (givenOf vs) rs out.length q width)
    checked D o ⟨if is = List.range out.length then r else .project (is.map .col) r, h.cols⟩
  | .orderBy h i is => do
    let q ← i.conv D W o
    let _ ← orderExprs o (slots q.cols) is
    checked D o (← pick (slots q.cols) h.cols q.rel)
  | .limit h i c off => do
    let n ← limitSpan c off
    match i with
    | .orderBy h' i' is => do
      let q ← i'.conv D W o
      let os ← orderExprs o (slots q.cols) is
      if !h'.ordered then bad "ResolvedOrderByScan" "not ordered"
      let p ← pick (slots q.cols) h'.cols (.limit os n q.rel)
      checked D o (← pick (slots p.cols) h.cols p.rel)
    | i => do
      if i.head.ordered then do
        let r ← i.sorted D W o
        checked D o (← pick r.cur h.cols (.limit r.order n r.rel))
      else
      let q ← i.conv D W o
      checked D o (← pick (slots q.cols) h.cols (.limit [] n q.rel))

/-- 意味: 行の順序に意味がある走査の変換。`ORDER BY` と、その上の `LIMIT`、計算した列（`SELECT AS STRUCT`）。 -/
def Scan.sorted (D : Decls) (W : Withs) (o : Outer) : Scan → V OrderedPlan
  | .orderBy h i is => do
    if !h.ordered then bad "ResolvedOrderByScan" "not ordered"
    let q ← i.conv D W o
    let os ← orderExprs o (slots q.cols) is
    .ok ⟨shown h.cols (slots q.cols), q.rel, os⟩
  | .limit h i c off => do
    if !h.ordered then bad "ResolvedLimitOffsetScan" "not ordered"
    let n ← limitSpan c off
    let r ← i.sorted D W o
    .ok ⟨shown h.cols r.cur, .limit r.order n r.rel, r.order⟩
  | .project h cs i => do
    if !h.ordered then bad "ResolvedProjectScan" "not ordered"
    let r ← i.sorted D W o
    let (es, hs) ← Computed.conv D W o r.cur cs
    if !distinctIds (cs.map (·.1)) || !separateIds (r.cur.filterMap id) (cs.map (·.1)) then bad "ResolvedProjectScan" "an id is introduced twice"
    .ok ⟨shown h.cols (r.cur ++ slots (cs.map (·.1))),
      .project ((List.range r.cur.length).map .col ++ es) (hoist hs r.cur.length r.rel), r.order⟩
  | .singleRow _ | .table .. | .filter .. | .join .. | .aggregate .. | .grouping .. | .keyed .. | .pivot .. | .unpivot .. | .sample .. | .analytic .. | .setOp .. | .array .. | .withs .. | .withRef ..
  | .recursive .. | .recursiveRef _ | .tvf .. =>
    refuse (.value "ResolvedSubqueryExpr" "subquery" "an ordered query of another form" "ORDER BY, with LIMIT and computed columns above it")

/-- The condition of a join, with what has to be evaluated before it. -/
def On.conv (D : Decls) (W : Withs) (o : Outer) (cur : Slots) : Option Expr → V (Core.Expr × List Hoist)
  | none => .ok (yesExpr, [])
  | some e => e.conv D W o cur

/-- The rows UNNEST expands; without an input one row without columns. -/
def Input.conv (D : Decls) (W : Withs) (o : Outer) : Option Scan → V Plan
  | none => .ok ⟨.values [] [[]], []⟩
  | some i => i.conv D W o

/-- The condition on the elements of an array. -/
def Cond.conv (D : Decls) (W : Withs) (o : Outer) (cur : Slots) (outer : Bool) : Option Expr → V (Option Core.Expr)
  | none => .ok none
  | some p => do
    if outer then refuse (.value "ResolvedArrayScan" "join_expr" "a condition of an outer join" "none")
    let (p, hs) ← p.conv D W o cur
    noHoist 0 hs "ResolvedArrayScan"
    .ok (some p)

/-- Queries of WITH: they see the ones before them and no row outside. -/
def Entries.conv (D : Decls) (W : Withs) : List (String × Scan) → V Withs
  | [] => .ok W
  | (n, s) :: es => do
    let p ← s.conv D W {}
    Entries.conv D ((n, p) :: W) es

def Inputs.conv (D : Decls) (W : Withs) (o : Outer) : List (Scan × List Col) → V (List Rel)
  | [] => .ok []
  | (s, cs) :: is => do
    let (q, qs) ← both (s.conv D W o >>= fun q => do
      let ps ← (kept cs).mapM (place (slots q.cols))
      pure (if ps = List.range q.cols.length then q.rel else Rel.project (ps.map .col) q.rel)) (Inputs.conv D W o is)
    .ok (q :: qs)

/-- The constants, the model and the tables of a table function, each with the number of its columns. -/
def TvfArgs.conv (D : Decls) (W : Withs) (o : Outer) : List TvfArg → V (Row × Option String × List (Rel × Nat))
  | [] => .ok ([], none, [])
  | .scalar e :: as => do
    let v ← orRefuse (.value "ResolvedTVFScan" "argument_list" "an argument that is not constant" "a constant (BigQuery itself takes the top_k of VECTOR_SEARCH only as a literal or a query parameter; for the settings of other functions its pages do not say whether a variable is allowed). For a table function of a dataset, the contract can take the values as the one row of its last input table: leave consts empty and list the columns of that table in options") (constOf e)
    let (vs, m, q) ← TvfArgs.conv D W o as
    .ok (v :: vs, m, q)
  | .model n i :: as => do
    let (vs, m, q) ← TvfArgs.conv D W o as
    if m.isSome then refuse (.value "ResolvedTVFScan" "argument_list" "two models" "one model")
    let m ← orRefuse (.external "model" n) (D.model? n i)
    .ok (vs, some m, q)
  | .relation s cs :: as => do
    if (kept cs).length ≠ cs.length then refuse (.value "ResolvedTVFScan" "argument_list" "a column of a type without value semantics" "none")
    let p ← s.conv D W o
    let ps ← cs.mapM (place (slots p.cols))
    let (vs, m, q) ← TvfArgs.conv D W o as
    .ok (vs, m, (if ps = List.range p.cols.length then p.rel else .project (ps.map .col) p.rel, ps.length) :: q)
end

/-! ## A meaning without a contract -/

/-- 意味: 関数の呼び出し `f` に、変換が契約なしで意味を与えること。契約の結び付かない呼び出しとして、行ごとの式、集約関数、窓関数のどれかに変換できるか、
`MAX_BY`・`MIN_BY` のように、意味のある別の書き方に読み替えられる。 -/
def Fn.Meant (f : Fn) : Prop :=
  (∃ (D : Decls) (W : Withs) (o : Outer) (cur : Slots) (t : Ty) (as : List Expr) (r : Core.Expr × List Hoist),
    D.extern? f.name f.sig = none ∧ (Expr.call f t as).conv D W o cur = .ok r) ∨
  (∃ (D : Decls) (t : Ty) (d : Bool) (m : Option Core.AggMods) (as : List Core.Expr) (a : Core.AggCall), D.extern? f.name f.sig = none ∧ aggCall D f t d m as = .ok a) ∨
  (∃ (D : Decls) (t : Ty) (d : Bool) (n : String) (is : List OrderItem) (fr : Option (String × Bound × Bound)) (as : List Core.Expr) (order : List (Core.Expr × Core.Dir))
    (c : Core.WinFn × List Core.Expr), D.extern? f.name f.sig = none ∧ winCall D f t d n is fr as order = .ok c) ∨
  (byKind f.name).isSome = true

/-- 題名: 変換が契約なしで意味を与える呼び出しの関数の名前は、どれも、意味を与えている名前に数えられる

**No way to a meaning is left out of `hasMeaning`**: whatever call the conversion accepts without a contract, its name counts.

変数:
* `f` — 解析器の答えの中の、呼び出された関数。例: `GoogleSQL:typeof` -/
theorem Fn.Meant.known {f : Fn} (h : f.Meant) : hasMeaning f.name = true := by
  rcases h with ⟨D, W, o, cur, t, as, r, hD, h⟩ | ⟨D, t, d, m, as, a, hD, h⟩ | ⟨D, t, d, n, is, fr, as, order, c, hD, h⟩ | h
  · simp only [Expr.conv] at h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    split at h
    · rename_i hl; simp [hasMeaning, hl]
    · rw [show scalarCallee D f = none by simp [scalarCallee, hD]] at h
      dsimp only at h
      split at h
      · rename_i hg; simp [hasMeaning, hg]
      · obtain ⟨e, he, -⟩ := bind_ok.1 h
        unfold orRefuse at he
        split at he
        · rename_i hb
          obtain ⟨op, hop, -⟩ := Option.bind_eq_some_iff.1 hb
          exact hasMeaning_called hop
        · cases he
  · exact hasMeaning_agg hD h
  · exact hasMeaning_win hD h
  · simp [hasMeaning, h]

/-- The name begins with `GoogleSQL:`, or with `Flowtract:` as the ones the reader adds do (`addedNames`). -/
private def Own (n : String) : Prop := ∃ q ∈ ["GoogleSQL:", "Flowtract:"], ∃ s, n = q ++ s

private theorem own_made (s : String) : Own ("GoogleSQL:" ++ s) := ⟨_, List.mem_cons_self .., s, rfl⟩

/-- For a name that is written out. Its characters are compared: that the kernel takes a text apart by itself is slow and needs much memory. -/
private theorem own_text {l : List Char}
    (h : (['G', 'o', 'o', 'g', 'l', 'e', 'S', 'Q', 'L', ':'].isPrefixOf l || ['F', 'l', 'o', 'w', 't', 'r', 'a', 'c', 't', ':'].isPrefixOf l) = true) : Own (String.ofList l) := by
  rcases (Bool.or_eq_true _ _).mp h with h | h <;> obtain ⟨s, rfl⟩ := List.isPrefixOf_iff_prefix.1 h
  · exact ⟨"GoogleSQL:", List.mem_cons_self .., String.ofList s, String.ofList_append⟩
  · exact ⟨"Flowtract:", List.mem_cons_of_mem _ (List.mem_cons_self ..), String.ofList s, String.ofList_append⟩

private theorem ops_own : ∀ x ∈ ops, Own x.1.1 := by
  have made {α : Type} (l : List (String × α)) (f : String × α → Op) : ∀ x ∈ l.map (fun y => (("GoogleSQL:" ++ y.1, ([] : List Int)), f y)), Own x.1.1 := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact own_made _
  have parts (l : List String) (ps : Core.TimePart → Bool) (op : Core.TimePart → Op) : ∀ x ∈ perPart l ps op, Own x.1.1 := by
    intro x hx
    obtain ⟨n, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    exact own_made _
  have h1 : ∀ x ∈ textOps, Own x.1.1 := by
    unfold textOps
    repeat refine List.forall_mem_cons.2 ⟨own_text rfl, ?_⟩
    exact List.forall_mem_nil _
  have h2 : ∀ x ∈ timeOps, Own x.1.1 := by
    unfold timeOps
    repeat refine List.forall_mem_append.2 ⟨?_, parts _ _ _⟩
    refine List.forall_mem_append.2 ⟨?_, made _ _⟩
    repeat refine List.forall_mem_append.2 ⟨?_, parts _ _ _⟩
    exact parts _ _ _
  have h3 : ∀ x ∈ numberOps, Own x.1.1 := by
    unfold numberOps
    repeat refine List.forall_mem_cons.2 ⟨own_text rfl, ?_⟩
    exact List.forall_mem_nil _
  have h4 : ∀ x ∈ arrOps ++ castOps, Own x.1.1 := by
    unfold arrOps castOps
    repeat refine List.forall_mem_cons.2 ⟨own_text rfl, ?_⟩
    exact List.forall_mem_nil _
  have h5 : ∀ x ∈ otherOps, Own x.1.1 := by
    unfold otherOps
    refine List.forall_mem_append.2 ⟨made _ _, ?_⟩
    repeat refine List.forall_mem_cons.2 ⟨own_text rfl, ?_⟩
    exact List.forall_mem_nil _
  unfold ops
  rw [List.append_assoc _ arrOps castOps]
  refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2
    ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨?_, h1⟩, h2⟩, h3⟩, h4⟩, made _ _⟩, h5⟩, made _ _⟩, made _ _⟩, made _ _⟩
  repeat refine List.forall_mem_cons.2 ⟨own_text rfl, ?_⟩
  exact List.forall_mem_nil _

private theorem lists_own : (∀ n ∈ lazyNames ++ typedAll, Own n) ∧ (∀ x ∈ freshNames, Own x.1) ∧ (∀ x ∈ aggNames, Own x.1) ∧ ∀ x ∈ posNames, Own x.1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · repeat refine List.forall_mem_cons.2 ⟨own_text rfl, ?_⟩
      exact List.forall_mem_nil _

/-- The names with a meaning are names of GoogleSQL, or ones the reader adds (`addedNames`). -/
theorem hasMeaning_own {n : String} (h : hasMeaning n = true) : ∃ q ∈ ["GoogleSQL:", "Flowtract:"], ∃ s, n = q ++ s := by
  obtain ⟨hl, hf, ha, hp⟩ := lists_own
  have found {β : Type} {l : List (String × β)} (hl : ∀ x ∈ l, Own x.1) (h : (l.lookup n).isSome = true) : Own n := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (lookup_mem.1 h)
    exact hl x hx
  simp only [hasMeaning, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq] at h
  rcases h with (((((h | ⟨x, hx, rfl⟩) | h) | h) | h) | h) | h
  · exact hl n (List.mem_append_left _ h)
  · exact ops_own x hx
  · exact hl n (List.mem_append_right _ h)
  · exact found hf h
  · exact found ha h
  · exact found hp h
  · unfold byKind at h
    split at h
    · rename_i e; exact e ▸ own_text (l := "GoogleSQL:max_by".toList) (by simp)
    · split at h
      · rename_i e; exact e ▸ own_text rfl
      · cases h

/-! ## What the reader accepts -/

/-- 意味: ノード `node` のスクリプトが作る、目印が `code` の JavaScript の一時的な関数 `name` の、契約の相手としての名前。目印（`variant`）は、読み込むファイルの場所、引数の名前、本体を続けたもので（`codeKey?`）、どれが変わっても、
別の相手になる。例: `temp:shop.mart.orders:clean`。 -/
def tempCallee (node name code : String) : Callee := { fn := "temp:" ++ node ++ ":" ++ name, variant := code }

/-- **A temporary function in JavaScript stands for a call of what its contract is about.** The contract names the node, the function, and the code with its files and the names of its parameters (`codeKey?`).

意味: ノード `node` の、目印が `code` で、引数が型 `ps`、結果が型 `r` の、JavaScript の一時的な関数 `name` についての契約の、解析器の答えの中での関数の名前と番号。名前、目印、型の
どれかが違えば「なし」。`varies` は、文が、同じ引数でも結果が変わる（`NOT DETERMINISTIC`）と述べていること。そのときは、同じ結果を約束する契約も「なし」。 -/
def Decls.codeCall (D : Decls) (node name code : String) (ps : List Ty) (r : Ty) (varies : Bool) : Option (String × Int) :=
  (D.externs.find? fun e => decide (e.contract.callee = tempCallee node name code) && !(varies && e.repeats) &&
    match e.contract.form with
    | .scalar is o => decide (ps.map Ty.sql? = is.map some ∧ r.sql? = some o)
    | _ => false).bind fun e => e.context.map (e.name, ·)

theorem codeCall_some {D : Decls} {node name code : String} {ps : List Ty} {r : Ty} {v : Bool} {x : String × Int} (h : D.codeCall node name code ps r v = some x) :
    ∃ e ∈ D.externs, e.name = x.1 ∧ e.context = some x.2 ∧ e.contract.callee = tempCallee node name code ∧ (v = true → e.repeats = false) ∧
      ∃ is o, e.contract.form = .scalar is o ∧ ps.map Ty.sql? = is.map some ∧ r.sql? = some o := by
  obtain ⟨e, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
  have h4 := List.find?_some h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
  refine ⟨e, List.mem_of_find?_eq_some h1, rfl, h3, h4.1.1, fun hv => by subst hv; simpa using h4.1.2, ?_⟩
  cases hf : e.contract.form with
  | scalar is o => have h5 := h4.2; rw [hf] at h5; exact ⟨is, o, rfl, of_decide_eq_true h5⟩
  | _ => have h5 := h4.2; rw [hf] at h5; cases h5

/-- 意味: 読み取りの段階で分かる、関数を断る理由。変換と同じ表を使う。日付の部分の組み合わせなど、引数を見ないと
分からないものは、変換が断る。 -/
def Decls.callReasons (D : Decls) (kind : CallKind) (name : String) (sig : Sig) : List ReadRefusal :=
  if D.externs.any fun e => decide (e.name = name) && e.answers sig then [] else
  let known := match kind with
    | .scalar => name ∈ lazyNames || ops.any (·.1.1 == name) || (freshOf name).isSome || typedNames.contains name
    | .aggregate => isAgg name || (byKind name).isSome
    | .window => isPos name || isAgg name
    | .table => false
  if known then []
  else if kind != .table && name.startsWith "GoogleSQL:" then [.function name sig.context]
  else [.external (match kind with
    | .scalar => "function" | .aggregate => "aggregate function" | .window => "window function" | .table => "table function") name]

/-- 意味: 契約 `c` が同じ引数に同じ結果を約束していて、呼び出しが、契約に無い列 `names` も渡すときに、外部で確認する前提の文。 -/
def unnamedNote (c : Callee) (names : List String) : String :=
  "The contract of the project for " ++ c.fn ++ (match c.model with | some m => " with the model " ++ m | none => "") ++
    (if c.variant = "" then "" else " (" ++ c.variant ++ ")") ++ " promises equal results for equal arguments (same), and the SQL also hands over columns that the contract does not name: [" ++
    ", ".intercalate names ++ "]. So the promise says that the result does not depend on these columns. Confirm this outside. If it depends on one of them, name the column in the contract (inputs) or leave the promise out."

/-- **What a contract claims by leaving a column out.** The function of a row-wise contract is given the columns the contract names. Without `same` every row is a call of
its own and nothing is claimed of the others; with `same`, two rows that agree in the named columns get equal results. The contracts looked at are those of the name, the
number and the model of the call whose columns the call has; of several that differ in the constant arguments only, each is listed.

意味: 答え `m` の中の表関数の呼び出しについて、`same` を書いた行ごとの契約が名指ししていない列を挙げる、外部で確認する前提の文。 -/
def unnamedNotes (E : List Extern) (spelling : Spellings) (m : Proto.Msg) : List String :=
  ((callsOf m).flatMap fun c =>
    let resolved := (((oneMsg c "signature").bind (·.get? "argument")).getD []).filterMap fun | .msg a => some ⟨a⟩ | _ => none
    let names := relationNames resolved
    E.filterMap fun e =>
      let fits := decide ((calledName c).any (fun x => x.1 = e.name ∧ e.context = some x.2) ∧ e.contract.callee.model = (modelsOf spelling c).head?)
      match e.contract.form with
      | .rowwise .. =>
        let left := names.filter fun n => !(e.contract.inputs.map fun i => some i.toLower).contains n
        if fits && e.repeats && namesFit e.contract resolved && !left.isEmpty then
          some (unnamedNote e.contract.callee (left.map (·.getD "(without a name)")))
        else none
      | _ => none).eraseDups

/-- 意味: 1 つの行について一度計算した値を、文のどこで読んでも同じ値とみなすことと、参照ごとの計算は別であることを述べる文と、その根拠。 -/
def evaluatedOnce : Grounded String where
  rule := "A value once computed for a row, in an item of FROM, in the source of a MERGE or under an alias of the SELECT list, is the same wherever the statement reads it, and so is an operand that NULLIF, CASE, IN or BETWEEN uses more than once. Every reference to a WITH name or to a view is an evaluation of its own, whose values can differ. An item of a join that calls such a function is computed again for every row of the other item, so its values can differ from row to row, except where another premise of this node says that it is computed once."
  grounds := [.states "operators#comparison_operators (X BETWEEN Y AND Z: X is evaluated only once)", .source "docs/conditional_expressions.md (NULLIF evaluates expr only once; the page of BigQuery does not say it)",
    .source "reference_impl/algebrizer.cc", .states "subqueries#evaluation_rules_subqueries (a non-correlated, volatile subquery may be re-evaluated once per row, depending on the query plan)", .seen "a value of a row, CASE and IN: with RAND and GENERATE_UUID, in a finite number of runs",
    .states "query-syntax#with_clause (a non-recursive WITH query is executed once for each reference; the results of a recursive one are materialized)",
    .conservative "for a recursive one more is permitted here than the page says: every reference may give other values"]

/-- 意味: `evaluatedOnce` の文。 -/
def onceRule : String := evaluatedOnce.rule

/-- 意味: `evaluatedOnce` の根拠のうち、報告に書く文。 -/
def onceGround : String := "No page of BigQuery says the first in these words; it was seen with RAND and GENERATE_UUID, in a finite number of runs."

/-- 意味: `onceNote` の文の、関数の一覧の後の部分。 -/
def onceEnding : String :=
  "]. " ++ onceRule ++ " A value given to a SQL function is one value too, however often its body uses it (seen with RAND, in a finite number of runs). " ++ onceGround

/-- 意味: 文が、計算のたびに新しい値を作る組み込み関数 `names` を呼ぶときに、1 つの行の値について述べる、外部の前提の文。 -/
def onceNote (names : List String) : String := "These functions can give another value at every evaluation: [" ++ ", ".intercalate names ++ onceEnding

/-- 意味: 解析器での名前が `name` の組み込み関数が、計算のたびに新しい値を作ること。`RAND`、`GENERATE_UUID` と、`drawnNames` の関数（鍵や暗号文を作る関数など）である。 -/
def drawsAnew (name : String) : Bool :=
  decide (name ∈ drawnNames) || (match freshOf name with | some .rand | some .uuid => true | _ => false)

/-- 意味: 解析器での組み込み関数の名前を、SQL に書く名前にしたもの。例: `GoogleSQL:rand` は `RAND`。 -/
def sqlName (name : String) : String := (name.drop "GoogleSQL:".length).toString.toUpper

/-- 意味: 答え `m` の中の呼び出しのうち、計算のたびに新しい値を作る組み込み関数の名前。同じ結果を約束しない契約については、契約の前提が述べる（`Translate.onceAsk`）。 -/
def onceNames (m : Proto.Msg) : List String :=
  (((callsOf m).filterMap calledName).filterMap fun c => if drawsAnew c.1 then some (sqlName c.1) else none).eraseDups

/-- 意味: 答え `m` の中に、計算のたびに新しい値を作る組み込み関数の呼び出しがあるときの、前提の文。 -/
def onceNotes (m : Proto.Msg) : List String := match onceNames m with
  | [] => []
  | ns => [onceNote ns]

/-- 題名: 文が、計算のたびに新しい値を作る組み込み関数（RAND、GENERATE_UUID、鍵や暗号文を作る関数など）を呼ぶなら、1 つの行の値を 1 つとみなすことが、その関数の名前とともに、外部の前提に載る

変数:
* `m` — 解析器の答え
* `c` — 答えの中の呼び出し
* `n` — 呼び出された関数の名前
* `k` — シグネチャの番号 -/
theorem onceNotes_told {m c : Proto.Msg} {n : String} {k : Int} (hc : c ∈ callsOf m) (hn : calledName c = some (n, k)) (hd : drawsAnew n = true) :
    sqlName n ∈ onceNames m ∧ onceNotes m = [onceNote (onceNames m)] := by
  have h : sqlName n ∈ onceNames m :=
    List.mem_eraseDups.2 (List.mem_filterMap.2 ⟨(n, k), List.mem_filterMap.2 ⟨c, hc, hn⟩, by simp [hd]⟩)
  refine ⟨h, ?_⟩
  unfold onceNotes; split
  · rename_i he; rw [he] at h; cases h
  · rfl

/-- 意味: 契約 `a` の位置 `i` の引数と、契約 `b` の位置 `j` の引数が、1 つの引数であること。どちらにも名前があれば、名前で比べる（大文字と小文字を区別しない）。名前の無いものは、位置で比べる。
先頭の引数は、名前を書かずに渡せるので、名前が違っても位置で比べる。 -/
def sameParameter (a b : Contract) (i j : Nat) : Bool :=
  let x := (a.inputs.getD i "").toLower
  let y := (b.inputs.getD j "").toLower
  decide (i = j ∧ (i = 0 ∨ x = "" ∨ y = "") ∨ x ≠ "" ∧ x = y)

/-- 意味: 2 つの型が違い、片方の型の値が、もう片方の型の値に変換されうること。型のある値について、STRUCT とほかの型との間の変換は、GoogleSQL に無い。型の書かれていない NULL（`null`）は、どの型にも変換される。 -/
def mayConvert (null : Bool) (t u : Option SqlType) : Bool :=
  let isStruct : Option SqlType → Bool := fun | some (.struct _) => true | _ => false
  decide (t ≠ u) && (null || isStruct t == isStruct u)

/-- 意味: 式の中で呼ぶ関数 `n` について、同じ数の引数を取る契約が 2 つ以上あり、位置 `i` の引数の型が、別の契約の同じ引数の型と、変換できる形で違うこと（`mayConvert`）。`null` は、渡す値が、型の書かれていない NULL でありうるか。解析器が初めから持つ関数は、解析器が型を決めるので、含まない。
表関数の契約が挙げるのは、引数ではなく表の列の型なので、含まない。 -/
def severalTypes (E : List Extern) (n : String) (i : Nat) (null : Bool) : Bool := E.any fun a => E.any fun b =>
  decide (a.name = n ∧ b.name = n) && a.context.isSome && b.context.isSome && a.contract.form.inExpression && b.contract.form.inExpression &&
    decide (a.contract.form.input.length = b.contract.form.input.length) &&
    (List.range b.contract.form.input.length).any fun j => sameParameter a.contract b.contract i j && mayConvert null a.contract.form.input[i]? b.contract.form.input[j]?

/-- 意味: 契約の相手の、文での名前。スクリプトの作る関数と、宣言した外部の関数とモデル。 -/
def Decls.spellings (D : Decls) : Spellings :=
  ⟨fun n k => (scriptSpelling n).or ((D.externs.find? fun e => decide (e.name = n ∧ e.context = some k)).bind (·.spelling)), D.model?, severalTypes D.externs⟩

/-- 題名: 式の中で呼ぶ 1 つの関数について、同じ数の引数を取る 2 つの契約が、1 つの引数に、間で変換がありうる別々の型を書いていれば、その引数は、型の違うものとして扱われる

変数:
* `D` — 宣言の一覧
* `a`、`b` — 1 つの関数の、2 つの契約の対応
* `i`、`j` — その引数の、それぞれの契約での位置
* `null` — 渡す値が、型の書かれていない NULL でありうるか -/
theorem several_told {D : Decls} {a b : Extern} (ha : a ∈ D.externs) (hb : b ∈ D.externs) (hn : b.name = a.name) (ka : a.context.isSome = true) (kb : b.context.isSome = true)
    (fa : a.contract.form.inExpression = true) (fb : b.contract.form.inExpression = true) (hl : a.contract.form.input.length = b.contract.form.input.length)
    {i j : Nat} {null : Bool} (hj : j < b.contract.form.input.length) (hs : sameParameter a.contract b.contract i j = true) (hi : mayConvert null a.contract.form.input[i]? b.contract.form.input[j]? = true) :
    D.spellings.several a.name i null = true := by
  have h : ((List.range b.contract.form.input.length).any fun j => sameParameter a.contract b.contract i j && mayConvert null a.contract.form.input[i]? b.contract.form.input[j]?) = true :=
    List.any_eq_true.2 ⟨j, List.mem_range.2 hj, by rw [hs, hi]; rfl⟩
  refine List.any_eq_true.2 ⟨a, ha, List.any_eq_true.2 ⟨b, hb, ?_⟩⟩
  rw [h, hn, ka, kb, fa, fb, hl]
  simp

def Decls.env (D : Decls) : Env where
  call := D.callReasons
  type t := t.sql?.isSome || match t with
    | .enum _ _ => true  -- a part of a date; it is no value, and the conversion accepts it only as such
    | _ => false
  outside n g := (D.extern? n g).isSome
  spelling := D.spellings
  claims m := unnamedNotes D.externs D.spellings m ++ onceNotes m
  codes := D.codeCall
  contracted n := D.externs.any fun e => GoogleSql.mayName e.contract.callee.fn n
  varies := some fun f => drawsAnew f.name || D.externs.any fun e => decide (e.name = f.name) && !e.repeats

/-- 意味: 書き直した文の変換。結果は、出力の列の名前と、出力の列の順に並べた実行計画。文の変換は `Stmt.conv`。 -/
def Stmt.convPlain (D : Decls) (s : Stmt) : V (List (String × SqlType) × Rel) := do
  let q ← s.scan.conv D [] {}
  let ts ← s.output.mapM fun c => sqlType c.2.type
  let ps ← s.output.mapM fun c => place (slots q.cols) c.2
  let r := if ps = List.range q.cols.length then q.rel else Rel.project (ps.map .col) q.rel
  if r.type? D.core [] = some ts then .ok ((s.output.map (·.1)).zip ts, r) else bad "output" "types differ"

end Flowtract.GoogleSql.Tree
