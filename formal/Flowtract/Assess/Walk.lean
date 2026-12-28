import Flowtract.Assess.Tokens
import Flowtract.Translate

/-!
# Flowtract.Assess.Walk — what the analyzer's answer about one statement shows

Three things are read from an answer of the analyzer, also when the statement is outside the
supported range:

* **what it uses** (`features`): every node kind, function and type that occurs in the tree;
* **what stands in the way** (`reasons`): the reasons for which the reader and the conversion of the
  product refuse (`GoogleSql.Tree.read`, `Stmt.conv`, `Translate.understood`). No rule is stated here:
  every reason comes from the definitions `flowtract translate` runs. `understood_listed` states that
  no reason the conversion gives is missing;
* **its output columns** (`outputColumns?`), so that the nodes that read it can be analysed.

The conversion of the product looks at the parts of a statement it cannot read as far as its reader goes.
For the diagnosis, such a statement is examined further (`partReasons`): the parts that cannot be read are
replaced by stubs, and what remains is examined like any other tree; and every expression and scan inside
the parts that were taken out is converted on its own. So an obstacle beside, above or below a part without a
rule is seen too. Where a part cannot be examined even so, the statement is marked (`unexamined`). An obstacle
that only shows when two parts are put together can still be missing. This loses no verdict: "within the range" comes from the conversion, never from an empty list.
-/

namespace Flowtract.Assess

open Flowtract.Proto (Msg Val)
open Flowtract.GoogleSql.Tree (ReadRefusal Refusals Decls)
open Flowtract.GoogleSql.Core (SqlType)

namespace Walk

mutual
/-- 意味: メッセージと、その中に入れ子になったメッセージのすべてに、`f` を順に当てる。 -/
def foldMsg {α : Type} (f : α → Msg → α) : Msg → α → α
  | .mk t fs, acc => foldFields f fs (f acc (.mk t fs))
def foldFields {α : Type} (f : α → Msg → α) : List (String × List Val) → α → α
  | [], acc => acc
  | (_, vs) :: rest, acc => foldFields f rest (foldVals f vs acc)
def foldVals {α : Type} (f : α → Msg → α) : List Val → α → α
  | [], acc => acc
  | .msg m :: rest, acc => foldVals f rest (foldMsg f m acc)
  | _ :: rest, acc => foldVals f rest acc
end

/-- 意味: どの問い合わせにも現れ、利用者に何も伝えないノードの種類。使われているものの一覧から
除く（妨げとしては、除かずに挙げる）。 -/
def plumbing : List String :=
  ["query_stmt", "project_scan", "column_ref", "literal", "output_column", "function_call",
    "function_call_base", "computed_column", "computed_column_base", "computed_column_impl", "table_scan",
    "filter_scan", "function_argument", "expr", "scan", "column_holder", "aggregate_scan_base",
    "non_scalar_function_call_base", "order_by_item", "set_operation_item", "with_entry", "argument",
    "grouping_set_base", "window_partitioning", "window_ordering", "window_frame", "window_frame_expr",
    "analytic_function_group", "statement"]

private def enumOf (m : Msg) (field : String) : Option String :=
  match m.get? field with
  | some [.enum e] => some e
  | _ => none

private def strOf (m : Msg) (field : String) : Option String :=
  match m.get? field with
  | some [.str s] => some s
  | _ => none

private def msgOf (m : Msg) (field : String) : Option Msg :=
  match m.get? field with
  | some [.msg x] => some x
  | _ => none

/-- 意味: 解析器の答えの関数の名前から。契約が宣言した関数は、契約の相手の名前で引く。

例: 契約のある `ML.PREDICT` を、答えは登録した名前で述べる。診断は `ML.PREDICT` と述べる。 -/
def ofCalled (D : Decls) (name : String) : Feature :=
  -- a reason can add words behind the name
  let name := String.ofList (name.toList.takeWhile (· != ' '))
  match D.externs.find? (·.name = name) with
  | some e => Feature.ofSqlFunction e.contract.callee.fn
  | none =>
    if (Feature.after? "GoogleSQL:" name).isSome then Feature.ofAnalyzerFunction name
    else Feature.ofSqlFunction name

/-- 意味: 1 つのメッセージが述べる、使われているもの。ノードの種類、関数、型。 -/
def featuresOf (D : Decls) (m : Msg) : List Feature :=
  let arms := m.fields.filterMap fun f =>
    let core := Feature.armCore f.1
    if core == f.1 || plumbing.contains core || f.2.isEmpty then none else some (Feature.ofArm f.1)
  let extra := m.fields.filterMap fun f =>
    -- these three stand in every message of their kind, whether the statement uses them or not
    if f.2.isEmpty || ["recursive", "is_value_table", "null_handling_modifier"].contains f.1 then none
    else (Word.find? extraConstructNames f.1).map fun _ => Feature.ofArm f.1
  let function :=
    if m.type = "googlesql.FunctionRefProto" ∨ m.type = "googlesql.TableValuedFunctionRefProto" then
      ((strOf m "name").map (ofCalled D)).toList
    else []
  let type :=
    if m.type = "googlesql.TypeProto" then
      (((enumOf m "type_kind").bind (Feature.after? "TYPE_")).map Feature.ofType).toList
    else []
  arms ++ extra ++ function ++ type

private def addNew {α : Type} [BEq α] (acc : List α) (xs : List α) : List α :=
  xs.foldl (fun a x => if a.contains x then a else a ++ [x]) acc

mutual
/-- 意味: メッセージから、走査が並べる列（`column_list`）を除く。そこには、表の列のうち文が読まない
ものも並ぶ。読まれた列は、式と出力の列に現れる。 -/
def withoutColumnLists : Msg → Msg
  | .mk t fs => .mk t (fieldsWithout fs)
def fieldsWithout : List (String × List Val) → List (String × List Val)
  | [] => []
  | (k, vs) :: rest => if k = "column_list" then fieldsWithout rest else (k, valsWithout vs) :: fieldsWithout rest
def valsWithout : List Val → List Val
  | [] => []
  | .msg m :: rest => .msg (withoutColumnLists m) :: valsWithout rest
  | v :: rest => v :: valsWithout rest
end

/-- 意味: 文が使っている構文・関数・型。重複は除く。対応しているかどうかは述べない。文が読まない列の
型は含めない。 -/
def features (D : Decls) (m : Msg) : List Feature :=
  foldMsg (fun acc x => addNew acc (featuresOf D x)) (withoutColumnLists (GoogleSql.Tree.withoutSyntax m)) []

/-- 意味: 文の呼び出しのうち、契約が宣言した相手のもの。 -/
def underContract (D : Decls) (m : Msg) : List Feature :=
  foldMsg (fun acc x =>
    if x.type = "googlesql.FunctionRefProto" ∨ x.type = "googlesql.TableValuedFunctionRefProto" then
      match (strOf x "name").bind fun n => D.externs.find? (·.name = n) with
      | some e => addNew acc [Feature.ofSqlFunction e.contract.callee.fn]
      | none => acc
    else acc) m []

/-- 意味: 文の呼び出しのうち、シグネチャの中のメッセージ `t` が項目 `f` を持つ関数。 -/
def calledWith (D : Decls) (m : Msg) (t f : String) : List Feature :=
  let has (x : Msg) : Bool := foldMsg (fun b y => b || ((y.type = t || y.type = "googlesql." ++ t) && !((y.get? f).getD []).isEmpty)) x false
  foldMsg (fun acc x =>
    match (msgOf x "function").bind (strOf · "name"), msgOf x "signature" with
    | some n, some s => if has s then addNew acc [ofCalled D n] else acc
    | _, _ => acc) m []

/-! ## The output columns -/

/-- The declared types without parts, by the name the analyzer gives their kind. -/
def simpleTypes : List (String × Schema.ColType) :=
  [("TYPE_BOOL", .bool), ("TYPE_INT64", .int64), ("TYPE_DOUBLE", .float64), ("TYPE_NUMERIC", .numeric),
    ("TYPE_BIGNUMERIC", .bignumeric), ("TYPE_STRING", .string), ("TYPE_BYTES", .bytes),
    ("TYPE_DATE", .date), ("TYPE_TIME", .time), ("TYPE_DATETIME", .datetime),
    ("TYPE_TIMESTAMP", .timestamp), ("TYPE_INTERVAL", .interval), ("TYPE_JSON", .json),
    ("TYPE_GEOGRAPHY", .geography)]

/-- 意味: 解析器の型（読み取った木の型）を、テーブルの宣言の型にする。配列は、要素の型と「繰り返し」に
なる。知らない型は「なし」。`fuel` は入れ子の深さの残り。 -/
def colType? : (fuel : Nat) → GoogleSql.Tree.Ty → Option (Schema.ColType × Schema.Mode)
  | 0, _ => none
  | fuel + 1, t =>
    match t with
    | .simple k => (simpleTypes.lookup ("TYPE_" ++ k)).map fun t => (t, .nullable)
    | .array e =>
      match colType? fuel e with
      | some (t, .nullable) => some (t, .repeated)
      | _ => none
    | .struct fs =>
      (fs.mapM fun (f : String × GoogleSql.Tree.Ty) =>
        (colType? fuel f.2).map fun x => Schema.Field.mk f.1 x.1 x.2).map fun fs => (.struct fs, .nullable)
    | .range e =>
      match colType? fuel e with
      | some (t, .nullable) => some (.range t, .nullable)
      | _ => none
    | .enum .. => none

/-- 意味: 解析器の答えが述べる、文の出力の列（名前と型、書かれた順）。読み取りの規則が断る文に
ついても求める（`GoogleSql.Tree.outputColumns?`）。求められない型の列が 1 つでもあれば「なし」。 -/
def outputColumns? (m : Msg) : Option (List Schema.Column) := do
  (← GoogleSql.Tree.outputColumns? m).mapM fun c => do
    let (t, mode) ← colType? Schema.maxDepth c.2
    pure { name := c.1, type := t, mode := mode }

/-! ## What stands in the way -/

/-- The rules that read a part of an answer, whatever function it calls. -/
structure Parts where
  expr : GoogleSql.Tree.Rule Msg GoogleSql.Tree.Expr
  scan : GoogleSql.Tree.Rule Msg GoogleSql.Tree.Scan
  agg : GoogleSql.Tree.Rule Msg GoogleSql.Tree.Agg
  win : GoogleSql.Tree.Rule Msg GoogleSql.Tree.Win
  group : GoogleSql.Tree.Rule Msg GoogleSql.Tree.WinGroup
  answer : GoogleSql.Tree.Rule Msg GoogleSql.Tree.Stmt

/-- 意味: 呼び出す関数を問わない読み取りの規則。知らない関数は、読み取りが既に挙げている。 -/
def Parts.of (D : Decls) : Parts :=
  let env := { D.env with call := fun _ _ _ => [] }
  let (e, s) := GoogleSql.Tree.rules env Proto.maxDepth
  ⟨e, s, GoogleSql.Tree.aggRule env e, GoogleSql.Tree.winRule env e, GoogleSql.Tree.groupRule env e, GoogleSql.Tree.answerRule env⟩

private def anyExpr : String := "googlesql.AnyResolvedExprProto"
private def anyScan : String := "googlesql.AnyResolvedScanProto"

private def nothing : GoogleSql.Tree.Scan := .singleRow ⟨[], false, []⟩

/-! ### A statement with the unreadable parts taken out -/

mutual
/-- 意味: メッセージの中のどこからも、`bad` に挙げた項目（メッセージの型と項目の名前）を除く。 -/
def without (bad : List (String × String)) : Msg → Msg
  | .mk t fs => .mk t (withoutF bad t fs)
def withoutF (bad : List (String × String)) (t : String) : List (String × List Val) → List (String × List Val)
  | [] => []
  | (f, vs) :: rest =>
    if bad.any fun b => b.2 = f && ("googlesql." ++ b.1 = t || b.1 = t) then withoutF bad t rest
    else (f, withoutV bad vs) :: withoutF bad t rest
def withoutV (bad : List (String × String)) : List Val → List Val
  | [] => []
  | .msg m :: vs => .msg (without bad m) :: withoutV bad vs
  | v :: vs => v :: withoutV bad vs
end

/-- 意味: メッセージを規則で読む。規則の無い項目のために読めないなら、その項目を除いたものを返す。それでも読めなければ「なし」。 -/
def cleaned {β : Type} [GoogleSql.Tree.Erase β] (r : GoogleSql.Tree.Rule Msg β) (m : Msg) : Option Msg :=
  match r.parse m with
  | .ok _ => some m
  | .error e =>
    let m' := without (e.all.filterMap fun | .field t f => some (t, f) | _ => none) m
    if (r.parse m').toOption.isSome then some m' else none

/-- The first message of the type `t` inside. -/
def firstOf (t : String) (m : Msg) : Option Msg :=
  foldMsg (fun acc x => acc.or (if x.type = t then some x else none)) m none

/-- 意味: 読めない式を同じ型の NULL に、読めない走査を同じ列を持つ問い合わせに置き換える（変換を部分ごとに調べるときと同じ、仮の
部品）。型か列が読めなければ、そのまま。 -/
def replaced (P : Parts) (m : Msg) : Msg :=
  if m.type = anyExpr then
    if (GoogleSql.Tree.nonScalarArm? m).isSome then m
    else (cleaned P.expr m).getD <| (((firstOf "googlesql.ResolvedExprProto" m).bind (oneMsg · "type")).bind
      (GoogleSql.Tree.ty.parse · |>.toOption)).elim m fun t => P.expr.write (.lit t .null false 0)
  else if m.type = anyScan then
    (cleaned P.scan m).getD <| ((firstOf "googlesql.ResolvedScanProto" m).bind (GoogleSql.Tree.headRule.parse · |>.toOption)).elim m
      fun h => P.scan.write (.withRef h GoogleSql.Tree.stubName)
  else m
where
  oneMsg (m : Msg) (f : String) : Option Msg := match m.get? f with
    | some [.msg x] => some x
    | _ => none

/-- 意味: 集約関数・窓関数・窓の組の並びのうち、読める要素。読めない要素の中は、別に調べる（`partReasons`）。 -/
def readable (P : Parts) (f : String) (vs : List Val) : List Val :=
  let keep {β : Type} [GoogleSql.Tree.Erase β] (r : GoogleSql.Tree.Rule Msg β) : List Val :=
    vs.filterMap fun | .msg m => (cleaned r m).map .msg | v => some v
  if f = "aggregate_list" then keep (GoogleSql.Tree.computedCall GoogleSql.Tree.Agg.type P.agg)
  else if f = "analytic_function_list" then keep (GoogleSql.Tree.computedCall GoogleSql.Tree.Win.type P.win)
  else if f = "function_group_list" then keep P.group
  else vs

mutual
/-- 意味: 答えの、読めない部分だけを仮の部品に置き換えたもの。読める式と走査は、そのまま残す。 -/
def pruned (P : Parts) : Msg → Msg
  | .mk t fs =>
    if (t = anyExpr && (P.expr.parse (.mk t fs)).toOption.isSome) || (t = anyScan && (P.scan.parse (.mk t fs)).toOption.isSome) then .mk t fs
    else replaced P (.mk t (prunedF P fs))
def prunedF (P : Parts) : List (String × List Val) → List (String × List Val)
  | [] => []
  | (f, vs) :: rest => (f, readable P f (prunedV P vs)) :: prunedF P rest
def prunedV (P : Parts) : List Val → List Val
  | [] => []
  | .msg m :: vs => .msg (pruned P m) :: prunedV P vs
  | v :: vs => v :: prunedV P vs
end

/-- 意味: 読めない文を、読めない部分を仮の部品に置き換えて読んだもの。それでも読めなければ「なし」。 -/
def rest? (P : Parts) (m : Msg) : Option GoogleSql.Tree.Stmt :=
  (cleaned P.answer (pruned P (GoogleSql.Tree.unplaced m))).bind (P.answer.parse · |>.toOption)

/-- 意味: 式か走査のメッセージを、それだけで調べられる形にしたもの。中の読めない部分は仮の部品に置き換え、規則の無い項目は除く。読めるものは、
そのまま。それでも読めなければ「なし」。 -/
def examinable (P : Parts) : Msg → Option Msg
  | .mk t fs =>
    let m : Msg := .mk t (prunedF P fs)
    if t = anyExpr then
      match GoogleSql.Tree.nonScalarArm? m with
      | some "resolved_aggregate_function_call_node" => cleaned P.agg m
      | some "resolved_analytic_function_call_node" => cleaned P.win m
      | _ => cleaned P.expr m
    else if t = anyScan then cleaned P.scan m
    else none

/-- 意味: 式か走査のメッセージを、それだけで変換して、断る理由。読めなければ、理由は無い（読めないことは `partFindings` が述べる）。
集約関数と窓関数の呼び出しは、1 行を渡すだけの走査の上で変換する。文の変換（`Tree.Stmt.conv`）と同じく、先に、変換が持つ走査だけで書き直す
（`Tree.Scan.plain`）。INTERSECT、EXCEPT、PIVOT などは、書き直せば変換できる。 -/
def partObstacles (D : Decls) (P : Parts) (m : Msg) : List ReadRefusal :=
  let one (t : GoogleSql.Tree.Ty) : GoogleSql.Tree.Col := ⟨0, "", "", t⟩
  if m.type = anyExpr then
    match GoogleSql.Tree.nonScalarArm? m with
    | some "resolved_aggregate_function_call_node" =>
      ((P.agg.parse m).toOption.map fun a => GoogleSql.Tree.Aggs.obstacles D nothing.head nothing (GoogleSql.Tree.Aggs.plain D.externs [(one a.type, a)])).getD []
    | some "resolved_analytic_function_call_node" =>
      ((P.win.parse m).toOption.map fun w => GoogleSql.Tree.Wins.obstacles D nothing.head nothing none none (GoogleSql.Tree.Wins.plain D.externs [(one w.type, w)])).getD []
    | _ => ((P.expr.parse m).toOption.map fun x => if (GoogleSql.Tree.partOf x).isSome then [] else (x.plain D.externs).obstacles D).getD []
  else ((P.scan.parse m).toOption.map fun s => (s.plain D.externs).obstacles D).getD []

/-- 意味: 式か走査の種類の名前。種類は何重にも包まれていることがある。 -/
def kindsOf : (fuel : Nat) → Msg → List String
  | 0, _ => []
  | n + 1, m => match m.fields with
    | [(name, [.msg x])] => name :: kindsOf n x
    | l => l.map (·.1)

/-- 意味: 式か走査の種類そのものに、規則が無いか。読み取りが、その種類の名前を挙げて断る。 -/
def kindWithoutRule (P : Parts) (m : Msg) : Bool :=
  let found := if m.type = anyExpr then (P.expr.parse m).reasons else (P.scan.parse m).reasons
  let kinds := kindsOf 4 m
  found.any fun | .node _ arm => kinds.contains arm | _ => false

/-- What the parts of a statement show: the reasons, and whether some part was not examined. -/
structure Findings where
  reasons : List ReadRefusal := []
  missed : Bool := false

def Findings.and (a b : Findings) : Findings := ⟨a.reasons ++ b.reasons, a.missed || b.missed⟩

mutual
/-- 意味: メッセージの中の式と走査を、外側から順に調べる。読めるものは、その全体を変換する。読めないものは、中の読めない部分を仮の部品に
置き換えて変換し、その中もさらに調べる。種類そのものに規則が無いもの（それは読み取りが述べる）を除き、置き換えても読めないものがあれば、
`missed` とする。 -/
def partFindings (D : Decls) (P : Parts) : Msg → Findings
  | .mk t fs =>
    let m : Msg := .mk t fs
    if t = anyExpr || t = anyScan then
      match examinable P m with
      | some x => if x == m then ⟨partObstacles D P m, false⟩ else (⟨partObstacles D P x, false⟩ : Findings).and (fieldsFindings D P fs)
      | none => (⟨[], !kindWithoutRule P m⟩ : Findings).and (fieldsFindings D P fs)
    else fieldsFindings D P fs
def fieldsFindings (D : Decls) (P : Parts) : List (String × List Val) → Findings
  | [] => {}
  | (_, vs) :: rest => (valsFindings D P vs).and (fieldsFindings D P rest)
def valsFindings (D : Decls) (P : Parts) : List Val → Findings
  | [] => {}
  | .msg m :: vs => (partFindings D P m).and (valsFindings D P vs)
  | _ :: vs => valsFindings D P vs
end

/-- 意味: 読めない文について、変換が断る理由と、調べられなかった部分があるか。読めない部分を仮の部品に置き換えた文の、変換が断る部分の
すべてと、文の中の式と走査を 1 つずつ調べた結果。名前の挙がった関数 `known` については、2 度は述べない。 -/
def partReasons (D : Decls) (known : List String) (m : Msg) : Findings :=
  let P := Parts.of D
  let parts := partFindings D P (GoogleSql.Tree.unplaced m)
  let rest := rest? P m
  { reasons := (((rest.map fun s => (s.plain D.externs).scan.obstacles D).getD []) ++ parts.reasons).filter fun r =>
      r.kind == .unsupported && !(r.about?.map (known.contains ·)).getD false
    missed := rest.isNone || parts.missed }

/-- 意味: 文に、調べられなかった部分があること。読めない部分を置き換えても、文の全体か、その中の式か走査が読めないとき。 -/
def unexamined (D : Decls) (sql : String) (m : Msg) : Bool :=
  (GoogleSql.Tree.read D.env sql m).toOption.isNone && (partReasons D [] m).missed

/-- 意味: 出力の列のうち、値の意味を定めていない型のものを断る理由。 -/
def outputReasons (m : Msg) : List ReadRefusal :=
  ((GoogleSql.Tree.outputColumns? m).getD []).flatMap fun c => (GoogleSql.Tree.sqlType c.2).reasons

/-- 意味: 読み取りか変換が文を断る理由のすべて。断らないなら空。木の不整合は、ほかの理由が無いときだけ残す（断られた部分の
周りでは、見かけの不整合が生じる）。 -/
def reasons (D : Decls) (sql : String) (m : Msg) : List ReadRefusal :=
  let all : List ReadRefusal := match GoogleSql.Tree.read D.env sql m with
    | .error r => (GoogleSql.Tree.unreadReasons D sql m r).1.all ++ (partReasons D (r.all.filterMap (·.about?)) m).reasons ++ outputReasons m
    | .ok s => match s.conv D with
      | .error r => (s.reasons D r).all ++ outputReasons m
      | .ok _ => []
  let own := all.filter (·.kind == .unsupported)
  (if own.isEmpty then all else own).eraseDups

/-- The suffixes of a list, the list itself first. -/
def tails {α : Type} : List α → List (List α)
  | [] => []
  | a :: l => (a :: l) :: tails l

/-- 意味: 出力の列の名前を断る理由のすべて。変換が使う検査（`Translate.nameFault?`）は最初の 1 つで止まるので、列ごとに、
その列から後ろの並びに当てる。 -/
def nameFaults (names : List String) : List String := ((tails names).filterMap Translate.nameFault?).eraseDups

/-- 意味: 出力の列の名前と型を断る理由（文で述べたもの）。文が読めたときの名前と、答えが述べる出力の列の名前の両方を見る。 -/
def outputFaults (D : Decls) (sql : String) (m : Msg) : List String :=
  let stated := nameFaults (((GoogleSql.Tree.outputColumns? m).getD []).map (·.1))
  let found : List String := match GoogleSql.Tree.read D.env sql m with
    | .error r => nameFaults (GoogleSql.Tree.unreadReasons D sql m r).2
    | .ok s => nameFaults (s.output.map (·.1)) ++ match s.conv D with
      | .error _ => []
      | .ok (cols, _) => nameFaults (cols.map (·.1)) ++
        (cols.filter (!·.2.exists)).map fun c => "the output column " ++ c.1 ++ " has the type " ++ c.2.text ++ ", which BigQuery cannot store"
  (found ++ stated).eraseDups

theorem nameFault_listed {names : List String} {f : String} (h : Translate.nameFault? names = some f) : f ∈ nameFaults names := by
  cases names with
  | nil => cases h
  | cons n ns => exact List.mem_eraseDups.2 (List.mem_filterMap.2 ⟨n :: ns, List.mem_cons_self, h⟩)

private theorem own_listed {all : List ReadRefusal} {x : ReadRefusal} (hx : x ∈ all) (hk : x.kind = .unsupported) :
    x ∈ (if (all.filter (·.kind == .unsupported)).isEmpty then all else all.filter (·.kind == .unsupported)).eraseDups := by
  have h : x ∈ all.filter (·.kind == .unsupported) := List.mem_filter.2 ⟨hx, by simp [hk]⟩
  rw [List.mem_eraseDups]
  split
  · exact hx
  · exact h

private theorem stop_listed {α : Type} {node : String} {r : Refusals} {more : List String}
    {l : List (String × String × String)} {msg : String} {P : String → Prop}
    (h : (Translate.stopReasons node r more : Translate.M α) = .error (.stopped (.unsupported (.artifact l)) msg))
    (hr : ∀ x ∈ r.all, x.kind = .unsupported → P x.describe) (hm : ∀ t ∈ more, P t) : ∀ x ∈ l, P x.2.2 := by
  unfold Translate.stopReasons at h
  dsimp only at h
  split at h
  · cases h
  · rename_i t ts ht
    cases h
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    rw [← ht, List.mem_eraseDups, List.mem_append] at hu
    rcases hu with hu | hu
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hu
      obtain ⟨hy, hk⟩ := List.mem_filter.1 hy
      exact hr y hy (by simpa using hk)
    · exact hm u hu

/-- 題名: 変換が文を断る理由は、どれも、診断が挙げる理由の中にある

**No reason of the conversion is missing.** `Translate.understood` is what `flowtract translate` runs for the answer
of every node.

変数:
* `D` — 文から見えるテーブルと契約
* `node`、`sql` — ノードの名前と、その SQL
* `m` — 解析器の答え
* `l` — 変換が断るときに述べる理由（ノード、見出し、理由の文）
* `msg` — そのときの文 -/
theorem understood_listed {D : Decls} {node sql : String} {m : Msg} {l : List (String × String × String)} {msg : String}
    (h : Translate.understood D node sql m = .error (.stopped (.unsupported (.artifact l)) msg)) :
    ∀ x ∈ l, x.2.2 ∈ (reasons D sql (GoogleSql.Tree.stated D.blind sql false (GoogleSql.Tree.createdQuery m))).map (·.describe) ++ outputFaults D sql (GoogleSql.Tree.stated D.blind sql false (GoogleSql.Tree.createdQuery m)) ++
      (GoogleSql.Tree.dbtReasons sql m).map (·.describe) := by
  unfold Translate.understood at h
  generalize GoogleSql.Tree.dbtReasons sql m = ds at h ⊢
  generalize GoogleSql.Tree.stated D.blind sql false (GoogleSql.Tree.createdQuery m) = m at h ⊢
  unfold reasons outputFaults
  cases hread : GoogleSql.Tree.read D.env sql m with
  | error r =>
    simp only [hread] at h ⊢
    refine stop_listed h ?_ ?_
    · intro x hx hk
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (own_listed ?_ hk)))
      exact List.mem_append_left _ (List.mem_append_left _ hx)
    · intro t ht
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_eraseDups.2 (List.mem_append_left _ ?_)))
      exact nameFault_listed (by simpa using ht)
  | ok s =>
    simp only [hread] at h ⊢
    cases hc : s.conv D with
    | error r =>
      simp only [hc] at h ⊢
      refine stop_listed h ?_ ?_
      · intro x hx hk
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (own_listed (List.mem_append_left _ hx) hk)))
      · intro t ht
        refine List.mem_append_left _ (List.mem_append_right _ (List.mem_eraseDups.2 (List.mem_append_left _ (List.mem_append_left _ ?_))))
        exact nameFault_listed (by simpa using ht)
    | ok c =>
      obtain ⟨cols, q⟩ := c
      simp only [hc] at h ⊢
      split at h
      · rename_i f hf
        cases h
        intro x hx
        cases List.mem_singleton.1 hx
        refine List.mem_append_left _ (List.mem_append_right _ (List.mem_eraseDups.2 (List.mem_append_left _ (List.mem_append_right _ ?_))))
        unfold Translate.columnFault? at hf
        split at hf
        · rename_i f' hn
          cases hf
          exact List.mem_append_left _ (nameFault_listed hn)
        · obtain ⟨c, hq, rfl⟩ := Option.map_eq_some_iff.1 hf
          exact List.mem_append_right _
            (List.mem_map.2 ⟨c, List.mem_filter.2 ⟨List.mem_of_find?_eq_some hq, by simpa using List.find?_some hq⟩, rfl⟩)
      · split at h
        · cases h
        · rename_i r rs
          refine stop_listed h (fun x hx _ => List.mem_append_right _ (List.mem_map_of_mem hx)) (fun _ ht => by cases ht)

end Walk

end Flowtract.Assess
