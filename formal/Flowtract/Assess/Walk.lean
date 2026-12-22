import Flowtract.Assess.Tokens
import Flowtract.Translate
import Flowtract.GoogleSql.Tree.Read

/-!
# Flowtract.Assess.Walk — what the analyzer's answer about one statement shows

Three things are read from an answer of the analyzer, also when the statement is outside the
supported range:

* **what it uses** (`features`): every node kind, function and type that occurs in the tree;
* **what stands in the way** (`refusals`): the refusals of the reading rules of the product
  (`GoogleSql.Resolved.read`, `scanRule`, `builtin?`). No rule is stated here: a refusal comes
  from the same definitions `flowtract translate` runs;
* **its output columns** (`outputColumns?`), so that the nodes that read it can be analysed.

**Two readers, until the product has one.** The conversion of the product today reads with
`GoogleSql.Resolved`, which stops at its first obstacle and knows fewer kinds of nodes than the
reader `GoogleSql.Tree`, which reports every reason. The conversion decides the range, so an
obstacle for it has to be listed even where the newer reader has a rule already. Therefore
`refusals` applies the rules of the product again to every scan and expression, and `treeReasons`
adds what the newer reader finds. When the product reads with `GoogleSql.Tree`, `refusals` goes.

The list may still be incomplete: the content of a field without a rule is not read. This loses no
verdict: "within the range" comes from the conversion, never from an empty list.
-/

namespace Flowtract.Assess

open Flowtract.Proto (Msg Val)
open Flowtract.GoogleSql.Resolved (ReadRefusal)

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

/-- 意味: 1 つのメッセージが述べる、使われているもの。ノードの種類、関数、型。 -/
def featuresOf (m : Msg) : List Feature :=
  let arms := m.fields.filterMap fun f =>
    let core := Feature.armCore f.1
    if core == f.1 || plumbing.contains core || f.2.isEmpty then none else some (Feature.ofArm f.1)
  let extra := m.fields.filterMap fun f =>
    if f.2.isEmpty then none else (Word.find? extraConstructNames f.1).map fun _ => Feature.ofArm f.1
  let function :=
    if m.type = GoogleSql.Resolved.functionRefT ∨ m.type = "googlesql.TableValuedFunctionRefProto" then
      ((strOf m "name").map Feature.ofAnalyzerFunction).toList
    else []
  let type :=
    if m.type = GoogleSql.Resolved.typeT then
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
def features (m : Msg) : List Feature :=
  foldMsg (fun acc x => addNew acc (featuresOf x)) (withoutColumnLists m) []

/-- 意味: 呼び出し 1 つの引数の型と結果の型。変換が使う規則で読めるときだけ。 -/
def signature? (call : Msg) : Option GoogleSql.Signature := do
  let s ← msgOf call "signature"
  let result ← (msgOf s "return_type").bind (msgOf · "type")
  let t ← (GoogleSql.Resolved.sqlTyRule.parse result).toOption
  let read ← ((GoogleSql.Resolved.signatureRule t).parse s).toOption
  some ⟨read.1.flatMap GoogleSql.Resolved.RawArg.types, t⟩

/-- 意味: 呼び出し 1 つの関数が、意味を定めている組み込み関数の表（`builtin?`）に無いか、その引数の
型での意味をレジストリが与えていなければ、そのこと。引数か結果の型に規則が無い呼び出しも、その型での
意味は無いので挙げる（型そのものは、式の型の拒否として別に挙がる）。 -/
def callRefusal? (m : Msg) : Option ReadRefusal := do
  let f ← msgOf m "function"
  let name ← if f.type = GoogleSql.Resolved.functionRefT then strOf f "name" else none
  let id := match (msgOf m "signature").bind (·.get? "context_id") with
    | some [.int i] => i
    | _ => 0
  match GoogleSql.Resolved.builtin? name id with
  | some fn =>
    match signature? m with
    | some s =>
      if (GoogleSql.Registry.core.entry ⟨fn, false⟩ s).isSome then none
      else some (.function name id (GoogleSql.Resolved.showSignature s))
    | none => some (.function name id "(with types without a rule)")
  | none => some (.function name id (((signature? m).map GoogleSql.Resolved.showSignature).getD
      "(with types without a rule)"))

/-- 意味: メッセージ `m` の項目 `field` にある型が、変換が使う型の規則で断られるなら、その拒否。 -/
def typeRefusal? (m : Msg) (field : String) : Option ReadRefusal := do
  let t ← msgOf m field
  match GoogleSql.Resolved.sqlTyRule.parse t with
  | .ok _ => none
  | .error e => some e

/-- 意味: 式のメッセージに、変換が使う式の規則を、その式 1 段だけに当てた拒否。式の種類に規則が無い
こと、型の変換が書かれた定数などが分かる。読める列を渡さずに当てるので、木の不整合という拒否は、
この当て方が作るもので、除く。 -/
def exprRefusal? (m : Msg) : Option ReadRefusal :=
  match (GoogleSql.Resolved.exprRule [] 1).parse m with
  | .ok _ | .error (.inconsistent _ _) => none
  -- the common base of aggregate and analytic calls: the scan around it and the function say more
  | .error (.node _ "resolved_non_scalar_function_call_base_node") => none
  | .error e => some e

/-- 意味: メッセージ 1 つから分かる妨げ。走査なら、変換が使う読み取りの規則を当てた結果の拒否。式なら、
その種類に規則が無いことと、その型が値の意味論を持たないこと。関数の呼び出しなら、組み込み関数の表に無いこと。 -/
def refusalsOf (m : Msg) : List ReadRefusal :=
  (if m.type = GoogleSql.Resolved.anyScanT then
    match (GoogleSql.Resolved.scanRule Proto.maxDepth).parse m with
    | .error e => [e]
    | .ok _ => []
  else []) ++
    (if m.type = GoogleSql.Resolved.anyExprT then (exprRefusal? m).toList else []) ++
    (if m.type = GoogleSql.Resolved.exprBaseT then (typeRefusal? m "type").toList else []) ++
    (callRefusal? m).toList

/-- 意味: 同じことを述べる拒否か。関数の拒否は、名前と番号が同じなら同じとみなす。 -/
def sameRefusal : ReadRefusal → ReadRefusal → Bool
  | .function a i _, .function b j _ => a == b && i == j
  | a, b => a == b

/-- 意味: 答えから分かる妨げ。先頭は、変換（`translate`）が述べる拒否そのもの。文が読めるなら空。 -/
def refusals (m : Msg) : List ReadRefusal :=
  match GoogleSql.Resolved.read m with
  | .ok _ => []
  | .error e =>
    (foldMsg (fun acc x => acc ++ refusalsOf x) m []).foldl
      (fun acc r => if acc.any (sameRefusal r) then acc else acc ++ [r]) [e]

/-- 意味: 文の出力の列のうち、値の意味論が扱わない型のもの（型の規則の拒否）。変換は、そのような列を
出力する文を断る。 -/
def outputRefusals (m : Msg) : List ReadRefusal :=
  (foldMsg (fun acc x =>
    if x.type = GoogleSql.Resolved.outputColumnT then
      acc ++ ((msgOf x "column").bind (typeRefusal? · "type")).toList
    else acc) m []).eraseDups

/-- 題名: 読み取りの規則が文を断ったなら、その拒否は、診断が集める拒否の一覧に入っている

変数:
* `m` — 解析器が返した木
* `e` — 変換がその木を断る理由 -/
theorem refusals_first (m : Msg) (e : ReadRefusal) (h : GoogleSql.Resolved.read m = .error e) :
    e ∈ refusals m := by
  unfold refusals
  rw [h]
  have key : ∀ (l : List ReadRefusal) (acc : List ReadRefusal), e ∈ acc →
      e ∈ l.foldl (fun acc r => if acc.any (sameRefusal r) then acc else acc ++ [r]) acc := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons r rest ih =>
      intro acc h
      refine ih _ ?_
      dsimp only
      split
      · exact h
      · exact List.mem_append_left _ h
  exact key _ _ (List.mem_singleton.2 rfl)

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
    | .enum .. => none

/-- 意味: 解析器の答えが述べる、文の出力の列（名前と型、書かれた順）。読み取りの規則が断る文に
ついても求める（`GoogleSql.Tree.outputColumns?`）。求められない型の列が 1 つでもあれば「なし」。 -/
def outputColumns? (m : Msg) : Option (List Schema.Column) := do
  (← GoogleSql.Tree.outputColumns? m).mapM fun c => do
    let (t, mode) ← colType? Schema.maxDepth c.2
    pure { name := c.1, type := t, mode := mode }

/-! ## The reader that reports every obstacle -/

/-- What the reader of `Flowtract.GoogleSql.Tree` is told about functions and types: those the
conversion of the product has a meaning for today.

意味: 理由をすべて挙げる読み取り（`GoogleSql.Tree.read`）に渡す、関数と型の情報。いまの製品の変換が
意味を与えているものだけを使えるとする。 -/
def treeEnv : GoogleSql.Tree.Env where
  call kind name sig :=
    if kind = .scalar ∧ (GoogleSql.Resolved.builtin? name sig.context).isSome then []
    else [.function name sig.context]
  type t := t = .simple "BOOL" ∨ t = .simple "INT64"
  foldedCasts := false

/-- 意味: 理由をすべて挙げる読み取りが、文を断る理由。表の走査が並べる列の型は、式が読むとは限らない
ので除く（読まれた列は、式の型として挙がる）。 -/
def treeReasons (m : Msg) : List GoogleSql.Tree.ReadRefusal :=
  ((GoogleSql.Tree.read treeEnv m).reasons.filter fun
    | .noValueRead .. => false
    | _ => true).eraseDups

/-- 意味: 答えの中の、妨げをすべて調べたとは言えない場所。理由をすべて挙げる読み取りが、規則の無い
フィールドとして断ったもののうち、中にほかのメッセージを持つもの（メッセージの種類とフィールドの名前）。
読み取りはその中へ入らない。中の関数、式の種類、式の型は `refusals` が見るが、ほかの妨げは残りうる。
定数の値（`ValueProto`）は、式も走査も持たないので除く。

例: `ANY_VALUE(id HAVING MAX f(s))` の `HAVING MAX` の中。 -/
def unexamined (m : Msg) : List (String × String) :=
  let refused := (GoogleSql.Tree.read treeEnv m).reasons.filterMap fun
    | .field t f => some (t, f)
    | _ => none
  (foldMsg (fun acc x =>
    acc ++ (x.fields.filter fun f => f.2.any fun
        | .msg y => !y.fields.isEmpty
        | _ => false).filterMap fun f =>
      let place := ((Feature.after? "googlesql." x.type).getD x.type, f.1)
      if place.1 != "ValueProto" && (refused.contains place || refused.contains (x.type, f.1)) then some place
      else none) m []).eraseDups

end Walk

end Flowtract.Assess
