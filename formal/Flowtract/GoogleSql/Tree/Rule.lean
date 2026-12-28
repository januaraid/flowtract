import Flowtract.Proto.Decode
import Flowtract.GoogleSql.PlainWords
import Flowtract.GoogleSql.Analyzer.FieldOrder

/-!
# Flowtract.GoogleSql.Tree.Rule — reading rules that report every obstacle

The answer of the analyzer is read by rules that go both ways: a `Rule α β` has a reader
`parse`, a writer `write` and the proof `sound` that an accepted input is what the writer
writes from the result, except for one thing: **a field that holds the default of its field
is taken as if it were absent** (`Msg.erase`). The list `defaults` names every field, with its
value, for which this is done; there is no other place where something of the answer is dropped.

A rule does not stop at the first obstacle. `V` carries every reason of a refusal, in the
order of the tree (`Refusals`, never empty): the parts of a message that do not depend on
each other are all read (`FRule.and`, `Rule.list`). So one definition serves
every command that reports what is out of range; they cannot disagree.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)

/-! ## Reasons -/

/-- What is declared for a temporary JavaScript function that no contract fits.

意味: 名前の合う契約が無いか、在っても、どれも違うコード（引数の名前と順、読み込むファイルを含む）についてのものか、このコードについてのものが在って、型が違うか。`same` は、
このコードの契約のどれかが、同じ結果を約束すること。そのときは、`NOT DETERMINISTIC` のためかもしれない。 -/
inductive DeclaredCode where
  | none
  | otherCode
  | thisCode (same : Bool)
  deriving DecidableEq, Repr

/-- 意味: 解析器の答えを読めない理由 1 つ。対応範囲の外か、木そのものの不整合。 -/
inductive ReadRefusal where
  /-- A field that is present and has no rule. -/
  | field (message field : String)
  /-- A field with a value for which there is no rule. -/
  | value (message field found expected : String)
  /-- A statement, scan or expression kind without a rule. -/
  | node (message arm : String)
  /-- A value of a type without value semantics is computed. -/
  | exprType (kind : String)
  /-- A column of a type without value semantics is read. -/
  | noValueRead (table column kind : String)
  /-- A function, or a signature of it, that has neither a meaning nor a contract. -/
  | function (name : String) (contextId : Int)
  /-- A call that is declared to the analyzer and for which the specification states no
  usable contract. `form` says which kind of call it is. -/
  | external (form name : String)
  /-- A temporary JavaScript function without a contract. `contract` is the text to begin one with (`Tree.Template`). `variant` stands for its code. `declared`: what is declared under its name
  (`ReadRefusal.known`). -/
  | code (name variant contract : String) (declared : DeclaredCode := .none)
  /-- A constant that is not written in one of the accepted forms (`Tree.Constant`). -/
  | constant (text : String)
  /-- A constant whose value the analyzer computed from a text, and that is not known to be the value BigQuery computes (`Tree.Folded`). -/
  | folded (text : String)
  /-- A call whose name, or whose model, is not written as declared (`Tree.Named`). -/
  | spelled (name : String) (models : List String)
  /-- A table whose name is not written as it is declared or made; `written` is none where the place of the name is not known (`Tree.Named`). -/
  | written (written : Option String) (table : String)
  /-- A statement whose result can depend on the order of the output columns of a call, which its contract leaves open (`Tree.ByName`). -/
  | ordered (name : String)
  /-- A call of a function that has a meaning, in a form that has none. -/
  | call (name form : String)
  /-- An operation on types for which no meaning is defined. -/
  | types (operation : String)
  /-- A call of a table function with other input columns or constant arguments than its contract. -/
  | arguments (name difference : String)
  /-- With its common table expressions put where they are read, the statement is larger than Flowtract follows (`Tree.Stmt.span`). -/
  | tooLarge (size limit : Nat)
  /-- The columns of the query are not those of an enforced contract of dbt, or cannot be compared with them (`Tree.contractReasons`). -/
  | enforced (difference : String)
  /-- The tree contradicts itself or the descriptors. -/
  | inconsistent (message detail : String)
  deriving DecidableEq, Repr

/-- 意味: 理由の分類。対応範囲の外（終了コード 4）か、道具の側の失敗（終了コード 5）か。 -/
inductive RefusalKind where
  | unsupported
  | toolFailure
  deriving DecidableEq, Repr

/-- 意味: 理由の分類。木の不整合だけが道具の側の失敗。 -/
def ReadRefusal.kind : ReadRefusal → RefusalKind
  | .inconsistent _ _ => .toolFailure
  | _ => .unsupported

/-- 意味: 読めない理由を述べた文。 -/
def ReadRefusal.describe : ReadRefusal → String
  | .field m f =>
    "the analyzer's answer has the field " ++ f ++ " in " ++ m ++ ", for which no rule exists" ++ inSql f
  | .value m f found expected =>
    if m = "script" && f = "statement" then "a statement of the script " ++ found ++ "; Flowtract follows this only for " ++ expected else
    "the analyzer's answer has " ++ f ++ " = " ++ found ++ " in " ++ m ++
      "; only " ++ expected ++ " has a rule"
  | .node m arm => "the analyzer's answer has a node of kind " ++ arm ++ inSql arm ++ ", in " ++ m ++
      ", for which no rule exists"
  | .exprType k => "an expression of type " ++ k ++ ", which has no value semantics"
  | .noValueRead t c k =>
    "column " ++ c ++ " of table " ++ t ++ " has type " ++ k ++
      ", which has no value semantics, and the statement reads it"
  | .function n id =>
    "function " ++ n ++ inSql n ++ " (signature number " ++ toString id ++
      ") has no entry in the function registry"
  | .external form n => if "FlowtractScript:".toList.isPrefixOf n.toList then
      "the function " ++ String.ofList (n.toList.drop 16) ++ ", whose definition is in the pipeline, is called in a form that Flowtract does not replace by the body: with SAFE. before the name, or with a hint. Only a plain call has a meaning here"
    else "the " ++ form ++ " " ++ n ++ " has no usable contract in the specification"
  | .code n _ c declared =>
      "Flowtract does not read the code of the temporary JavaScript function " ++ String.ofList (n.toList.reverse.takeWhile (· != ':')).reverse ++ ", and " ++ (match declared with
          | .otherCode => "the external contract that is declared under its name has another variant: the code, the names or the order of the parameters, or the files that it loads differ. A contract written for v0.1.0-dev.6 or an earlier version has no lines for the parameters. Confirm that the function as it is now does what the contract says, and write the contract"
          | .thisCode same => "the external contract that is declared for this very code " ++ (if same then "states other types of the parameters or of the result than the function declares, or it promises equal results (`same`) and the function is NOT DETERMINISTIC" else "states other types of the parameters or of the result than the function declares") ++ ". Write the contract"
          | .none => "no external contract is declared for it. Declare one") ++ " with the callee fn := \"" ++ n ++
      "\", variant := the code (the value of the string behind AS, every space and line break included; before it one line `parameter <name>` for each parameter, in the order written, and for OPTIONS (library = …) before these one line `library <address>` for each file), and the form .scalar with the types of the parameters and of the result as the function declares them. Changed code, and other names or another order of the parameters, need a contract of their own. To begin with, promising nothing: " ++ c
  | .constant t => (if t = "" then "a constant whose place in the statement is not known" else "the constant " ++ t) ++
      " is not written in an accepted form: a constant with a date or a time may name no time zone but UTC, an offset such as +09:00," ++
      " or a name at the end of a time for which its rules are known (Asia/Tokyo from 1952 on, America/New_York from 1970 to 2026, …), and no AT TIME ZONE; and the text must not hold a backslash inside backquotes"
  | .folded t => (if t = "" then "a constant whose place in the statement is not known" else "the constant " ++ t) ++
      " has a value the analyzer computed, and BigQuery may compute another one. Write a date, a time or a number in the documented form, with at most six digits after the point of a second" ++
      " and, for a NUMERIC, without a negative exponent"
  | .spelled n ms => "a call of " ++ n ++ (if ms = [] then "" else " with the model " ++ ", ".intercalate ms) ++
      " does not write exactly this name (BigQuery tells capital and small letters apart; SAFE. before it is not accepted)"
  | .written w t => (match w with
      | some w => "the statement writes the table name " ++ w ++ ", and the table that is declared, or that the script makes, is " ++ t
      | none => "the place where the statement writes the name of the table " ++ t ++ " is not known") ++
      ": the name has to be written exactly so (BigQuery tells capital and small letters of dataset and table names apart)"
  | .ordered n => "the contract of " ++ n ++ " does not say where the new columns stand among those of its input (placement), and the result of the statement can depend on it:" ++
      " name the columns that are read from the result of the call (no SELECT *, no x.*, no query without SELECT, no pipe operator there, no use of a whole row as one value, also not of one that PIVOT or UNPIVOT made, and no STRUCT with two of these columns)," ++
      " or state the place in the contract, if it was confirmed"
  | .call n form => "the function " ++ functionWord n ++ " (" ++ n ++ ") " ++ form
  | .types op => "no meaning is defined for " ++ op
  | .arguments n d => "the call of " ++ n ++ " differs from its contract: " ++ d
  | .tooLarge n k => "with every common table expression put where it is read, and the input of grouping sets once per set, this statement has " ++ toString n ++
      " operations and columns; the limit is " ++ toString k ++ " (a limit of Flowtract, not an error of the SQL). A common table expression that is read several times" ++
      " counts once for every place. Make one that many others read a table or a view of its own"
  | .enforced d => d ++ ": dbt compares them before it creates anything, and stops where they differ"
  | .inconsistent m d => "the analyzer's answer is inconsistent: " ++ m ++ ": " ++ d

/-- 意味: 理由に、その関数について何が宣言されているかを書き入れたもの。`declared` は、名前とコードについてそれを答える。スクリプトの読み取りは契約の一覧を持たないので、理由を示すときに書き入れる。 -/
def ReadRefusal.known (declared : String → String → DeclaredCode) : ReadRefusal → ReadRefusal
  | .code n v c _ => .code n v c (declared n v)
  | r => r

/-- 意味: 断る理由の、空でない並び（木の順）。「理由なしに断る」ことは型の上であり得ない。 -/
structure Refusals where
  first : ReadRefusal
  more : List ReadRefusal
  deriving DecidableEq, Repr

/-- 意味: すべての理由。 -/
def Refusals.all (r : Refusals) : List ReadRefusal := r.first :: r.more

/-- 意味: すべての理由について、`ReadRefusal.known`。 -/
def Refusals.known (declared : String → String → DeclaredCode) (r : Refusals) : Refusals := ⟨r.first.known declared, r.more.map (·.known declared)⟩

/-- 意味: 2 つの並びをつなぐ。 -/
def Refusals.append (r s : Refusals) : Refusals := ⟨r.first, r.more ++ s.all⟩

/-- 意味: 読んだ結果か、断る理由のすべて。 -/
abbrev V := Except Refusals

/-- Refuses for one reason. -/
def refuse {β : Type} (r : ReadRefusal) : V β := .error ⟨r, []⟩

/-- The reasons of a reading; none if it succeeded. -/
def V.reasons {β : Type} : V β → List ReadRefusal
  | .ok _ => []
  | .error r => r.all

/-- 意味: 互いに独立な 2 つの読み取りを合わせる。どちらかが断れば断り、理由は両方のものを並べる。 -/
def both {α β : Type} : V α → V β → V (α × β)
  | .ok a, .ok b => .ok (a, b)
  | .error r, .ok _ => .error r
  | .ok _, .error s => .error s
  | .error r, .error s => .error (r.append s)

/-- Adds reasons that were found elsewhere. -/
def withReasons {β : Type} : List ReadRefusal → V β → V β
  | [], x => x
  | r :: rs, x => .error ⟨r, rs ++ x.reasons⟩

theorem both_ok {α β : Type} {x : V α} {y : V β} {p : α × β} :
    both x y = .ok p ↔ x = .ok p.1 ∧ y = .ok p.2 := by
  obtain ⟨a, b⟩ := p
  cases x <;> cases y <;> simp [both]

/-- 題名: 2 つの読み取りを合わせても、理由は 1 つも失われない -/
theorem both_reasons {α β : Type} (x : V α) (y : V β) :
    (both x y).reasons = x.reasons ++ y.reasons := by
  cases x <;> cases y <;> simp [both, V.reasons, Refusals.append, Refusals.all]

theorem withReasons_ok {β : Type} {rs : List ReadRefusal} {x : V β} {b : β} :
    withReasons rs x = .ok b ↔ rs = [] ∧ x = .ok b := by
  cases rs <;> simp [withReasons]

theorem bind_ok {α β : Type} {x : V α} {f : α → V β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

/-- A short text for a value, for the reasons. -/
def showVal : Val → String
  | .int i => toString i
  | .nat n => toString n
  | .bool b => if b then "true" else "false"
  | .enum e => e
  | .str s => "\"" ++ s ++ "\""
  | .bytes _ => "(bytes)"
  | .float _ => "(float)"
  | .double _ => "(double)"
  | .msg m => if m.fields.isEmpty then "nothing" else "(a specification that is given)"

/-! ## What is taken as absent -/

/-- The empty message of a type. -/
def emptyMsg (t : String) : Val := .msg (.mk ("googlesql." ++ t) [])

/-- 意味: 「書かれていても、書かれていないのと同じ」と扱う項目の全部。メッセージの型、項目の名前、
その値の組で、解析器の答えの項目がちょうどこの値を持つときに限り、無いものとして扱う。値は、記述で
定められた既定値か、項目を 1 つも持たないメッセージ。

例: 走査の `is_ordered` が `false` と書かれていても、書かれていなくても、同じ木に読む。`true` は
木に残る。 -/
def defaults : List (String × String × Val) :=
  [("ResolvedQueryStmtProto", "is_value_table", .bool false),
   ("ResolvedScanProto", "is_ordered", .bool false),
   ("ResolvedScanProto", "node_source", .str ""),
   ("ResolvedTableScanProto", "alias", .str ""),
   ("ResolvedTableScanProto", "read_as_row_type", .bool false),
   ("ResolvedTableScanProto", "name_string", .str ""),
   ("TableRefProto", "serialization_id", .int 0),
   ("ResolvedJoinScanProto", "has_using", .bool false),
   ("ResolvedJoinScanProto", "is_lateral", .bool false),
   ("ResolvedArrayScanProto", "is_outer", .bool false),
   ("ResolvedWithScanProto", "recursive", .bool false),
   ("ResolvedTVFScanProto", "alias", .str ""),
   ("ResolvedPivotColumnProto", "pivot_expr_index", .int 0),
   ("ResolvedPivotColumnProto", "pivot_value_index", .int 0),
   ("ResolvedPivotScanProto", "pivot_value_collation", emptyMsg "ResolvedCollationProto"),
   ("ResolvedUnpivotScanProto", "include_nulls", .bool false),
   ("ResolvedFunctionArgumentProto", "argument_alias", .str ""),
   ("TVFRelationProto", "is_value_table", .bool false),
   ("TVFRelationColumnProto", "is_pseudo_column", .bool false),
   ("TVFRelationColumnProto", "is_passthrough_column", .bool false),
   ("ResolvedColumnProto", "table_name", .str ""),
   ("ResolvedColumnProto", "annotation_map", emptyMsg "AnnotationMapProto"),
   ("ResolvedExprProto", "type_annotation_map", emptyMsg "AnnotationMapProto"),
   ("ValueWithTypeProto", "annotation_map", emptyMsg "AnnotationMapProto"),
   ("ResolvedLiteralProto", "has_explicit_type", .bool false),
   ("ResolvedLiteralProto", "float_literal_id", .int 0),
   ("ResolvedLiteralProto", "preserve_in_literal_remover", .bool false),
   ("ResolvedColumnRefProto", "is_correlated", .bool false),
   ("ResolvedFunctionCallProto", "function_call_info", emptyMsg "ResolvedFunctionCallInfoProto"),
   ("ResolvedAggregateFunctionCallProto", "function_call_info",
     emptyMsg "ResolvedFunctionCallInfoProto"),
   ("ResolvedNonScalarFunctionCallBaseProto", "distinct", .bool false),
   ("ResolvedCastProto", "return_null_on_error", .bool false),
   ("ResolvedCastProto", "type_modifiers", emptyMsg "TypeModifiersProto"),
   ("TypeModifiersProto", "collation", emptyMsg "CollationProto"),
   ("ResolvedGetStructFieldProto", "field_expr_is_positional", .bool false),
   ("ResolvedOrderByItemProto", "is_descending", .bool false),
   ("ResolvedOrderByItemProto", "collation", emptyMsg "ResolvedCollationProto"),
   ("ResolvedSubqueryExprProto", "in_collation", emptyMsg "ResolvedCollationProto"),
   ("FunctionSignatureOptionsProto", "is_deprecated", .bool false)]

/-- 意味: 型 `t` のメッセージの項目 `f` の既定値。一覧に無ければ「なし」。 -/
def defaultOf (t f : String) : Option Val :=
  (defaults.find? fun d => "googlesql." ++ d.1 == t && d.2.1 == f).map (·.2.2)

/-- True if no field of the message type has a default in the list. -/
def without (t : String) : Bool := defaults.all fun d => "googlesql." ++ d.1 != t

theorem defaultOf_without {t : String} (h : without t = true) (f : String) :
    defaultOf t f = none := by
  unfold defaultOf
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro d hd
  have := List.all_eq_true.mp h d hd
  simp only [bne_iff_ne] at this
  simp [this]

mutual
/-- 意味: 値の中のメッセージから、既定値の項目を除く。 -/
def eraseVal : Val → Val
  | .msg m => .msg (eraseMsg m)
  | .int i => .int i
  | .nat n => .nat n
  | .bool b => .bool b
  | .enum e => .enum e
  | .str s => .str s
  | .bytes b => .bytes b
  | .float b => .float b
  | .double b => .double b
def eraseVals : List Val → List Val
  | [] => []
  | v :: vs => eraseVal v :: eraseVals vs
/-- 意味: 型 `t` のメッセージの項目の並びから、`defaults` にある値を持つ項目を除く（値の中を先に
除いてから比べる）。 -/
def eraseFields (t : String) : List (String × List Val) → List (String × List Val)
  | [] => []
  | (f, vs) :: rest =>
    if (defaultOf t f).map ([·]) = some (eraseVals vs) then eraseFields t rest
    else (f, eraseVals vs) :: eraseFields t rest
/-- 意味: メッセージから、どの深さでも、既定値の項目を除く。 -/
def eraseMsg : Msg → Msg
  | .mk t fs => .mk t (eraseFields t fs)
end

/-- How the values of a type look once the fields with their defaults are taken as absent. -/
class Erase (α : Type) where
  erase : α → α

export Erase (erase)

/-- Types without messages inside: nothing is dropped. The instances for messages and their
containers come first. -/
instance (priority := low) instErasePlain {α : Type} : Erase α := ⟨id⟩
instance : Erase Msg := ⟨eraseMsg⟩
instance : Erase Val := ⟨eraseVal⟩
instance {α : Type} [Erase α] : Erase (List α) := ⟨List.map erase⟩
instance {α : Type} [Erase α] : Erase (Option α) := ⟨Option.map erase⟩
instance {α β : Type} [Erase α] [Erase β] : Erase (α × β) := ⟨fun p => (erase p.1, erase p.2)⟩

/-- 意味: メッセージを含まない型。除くものが無いので、`erase` は値を変えない。 -/
class Plain (α : Type) [Erase α] : Prop where
  eq : ∀ a : α, erase a = a

instance (priority := low) {α : Type} : @Plain α instErasePlain := @Plain.mk α instErasePlain fun _ => rfl
instance {α : Type} [Erase α] [Plain α] : Plain (List α) :=
  ⟨fun as => by
    have : (erase : α → α) = id := funext Plain.eq
    show List.map erase as = as
    rw [this, List.map_id]⟩
instance {α : Type} [Erase α] [Plain α] : Plain (Option α) :=
  ⟨fun o => by cases o with
    | none => rfl
    | some a => exact congrArg some (Plain.eq a)⟩
instance {α β : Type} [Erase α] [Erase β] [Plain α] [Plain β] : Plain (α × β) :=
  ⟨fun p => Prod.ext (Plain.eq p.1) (Plain.eq p.2)⟩

theorem eraseVals_eq (vs : List Val) : eraseVals vs = erase vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [eraseVals, ih, erase]

/-! ## Rules -/

/-- 意味: 双方向の読み取り規則。読む関数 `parse`、書き戻す関数 `write`、そして「読めた入力は、既定値の
項目を除けば、結果から書き戻したものと一致する」という証明 `sound` から成る。 -/
structure Rule (α β : Type) [Erase α] [Erase β] where
  parse : α → V β
  write : β → α
  sound : ∀ a b, parse a = .ok b → erase a = write (erase b)

section
variable {α β γ : Type} [Erase α] [Erase β] [Erase γ]

/-- 意味: 2 つの規則をつなぐ。`f` で読んだ結果を `g` で読む。 -/
def Rule.comp (f : Rule α β) (g : Rule β γ) : Rule α γ where
  parse a := f.parse a >>= g.parse
  write c := f.write (g.write c)
  sound a c h := by
    obtain ⟨b, h1, h2⟩ := bind_ok.mp h
    rw [f.sound a b h1, g.sound b c h2]

/-- 意味: 並びの各要素に同じ規則を当てる。どれかが断れば断り、すべての要素の理由を並べる。 -/
def mapV (f : α → V β) : List α → V (List β)
  | [] => .ok []
  | a :: as => (both (f a) (mapV f as)).map fun p => p.1 :: p.2

theorem map_ok {δ ε : Type} {x : V δ} {f : δ → ε} {e : ε} :
    x.map f = .ok e ↔ ∃ d, x = .ok d ∧ f d = e := by
  cases x <;> simp [Except.map]

/-- 意味: 並びの規則。 -/
def Rule.list (f : Rule α β) : Rule (List α) (List β) where
  parse := mapV f.parse
  write := List.map f.write
  sound := by
    intro as
    induction as with
    | nil => intro bs h; cases Except.ok.inj h; rfl
    | cons a as ih =>
      intro bs h
      obtain ⟨⟨b, bs'⟩, hb, rfl⟩ := map_ok.mp h
      obtain ⟨h1, h2⟩ := both_ok.mp hb
      have e1 := f.sound a b h1
      have e2 := ih bs' h2
      simp only [erase, List.map_cons] at e2 ⊢
      rw [e2]
      exact congrArg (· :: _) e1

/-- 意味: 「なし」かもしれない値に規則を当てる。 -/
def Rule.opt (f : Rule α β) : Rule (Option α) (Option β) where
  parse
    | none => .ok none
    | some a => (f.parse a).map some
  write := Option.map f.write
  sound o p h := by
    cases o with
    | none => cases Except.ok.inj h; rfl
    | some a =>
      obtain ⟨b, h1, rfl⟩ := map_ok.mp h
      exact congrArg some (f.sound a b h1)
end

/-- 意味: 読んだ部品を木の要素に組み立てる規則。組み立てたものから部品に戻せること（`back`）を証明して
作る。部品にはメッセージが残っていない（`Plain`）。 -/
def Rule.build {α β : Type} [Erase α] [Erase β] [Plain α] [Plain β] (to : α → V β) (back : β → α)
    (h : ∀ a b, to a = .ok b → back b = a) : Rule α β where
  parse := to
  write := back
  sound a b hp := by rw [Plain.eq, Plain.eq, h a b hp]

/-- 意味: 部品をいつでも組み立てられるときの規則。 -/
def Rule.iso {α β : Type} [Erase α] [Erase β] [Plain α] [Plain β] (to : α → β) (back : β → α)
    (h : ∀ a, back (to a) = a) : Rule α β :=
  Rule.build (fun a => .ok (to a)) back fun a b hp => by rw [← Except.ok.inj hp, h]

/-- 意味: 検査だけを足す規則。`p` が挙げる理由が 1 つも無ければ、値をそのまま返す。 -/
def Rule.check {β : Type} [Erase β] (p : β → List ReadRefusal) : Rule β β where
  parse b := withReasons (p b) (.ok b)
  write b := b
  sound a b h := by
    cases Except.ok.inj (withReasons_ok.mp h).2; rfl

/-- 意味: 木の中に、読んだとおりに残すメッセージ。中身は意味論が使わない（使わない理由は、残す場所に
書く）が、失われもしない。 -/
structure Kept where
  msg : Msg
  deriving DecidableEq

/-- 意味: メッセージをそのまま残す規則。型は `t`、項目は `allowed` にあるものだけ。 -/
def keep (t : String) (allowed : List String) : Rule Msg Kept where
  parse m :=
    if m.type ≠ "googlesql." ++ t then refuse (.inconsistent m.type ("not a " ++ t))
    else withReasons ((m.fields.filter fun f => !allowed.contains f.1).map fun f => .field t f.1)
      (.ok ⟨eraseMsg m⟩)
  write k := k.msg
  sound m k h := by
    split at h
    · cases h
    · cases Except.ok.inj (withReasons_ok.mp h).2; rfl

/-! ## Rules on the fields of a message -/

/-- The fields of a message that are still to be read, in order. -/
abbrev Fields := List (String × List Val)

/-- 意味: 型 `t` のメッセージの項目の並びの先頭を読む規則。読んだ結果（または断る理由のすべて）と、
残りの項目を返す。断ったときも残りを返すので、後の項目は続けて読める。`names` は、この規則が読む項目の
名前。 -/
structure FRule (t : String) (β : Type) [Erase β] where
  names : List String
  parse : Fields → V β × Fields
  write : β → Fields
  sound : ∀ fs b rest, parse fs = (.ok b, rest) →
    eraseFields ("googlesql." ++ t) fs =
      write (erase b) ++ eraseFields ("googlesql." ++ t) rest

section
variable {t : String} {β γ : Type} [Erase β] [Erase γ]

/-- 意味: 独立な 2 つの規則を続けて当てる。前の規則が断っても、後の規則は読む。 -/
def FRule.and (f : FRule t β) (g : FRule t γ) : FRule t (β × γ) where
  names := f.names ++ g.names
  parse fs :=
    let x := f.parse fs
    let y := g.parse x.2
    (both x.1 y.1, y.2)
  write p := f.write p.1 ++ g.write p.2
  sound fs p rest h := by
    simp only [Prod.mk.injEq] at h
    obtain ⟨h, rfl⟩ := h
    obtain ⟨h1, h2⟩ := both_ok.mp h
    rw [f.sound fs p.1 _ (Prod.ext h1 rfl), g.sound _ p.2 _ (Prod.ext h2 rfl)]
    simp [erase, List.append_assoc]

@[inherit_doc] infixr:35 " ** " => FRule.and

/-- 意味: 項目の規則で読んだ結果を、さらに規則 `g` で読む。 -/
def FRule.andThen (f : FRule t β) (g : Rule β γ) : FRule t γ where
  names := f.names
  parse fs :=
    let x := f.parse fs
    (x.1 >>= g.parse, x.2)
  write c := f.write (g.write c)
  sound fs c rest h := by
    simp only [Prod.mk.injEq] at h
    obtain ⟨h, rfl⟩ := h
    obtain ⟨b, h1, h2⟩ := bind_ok.mp h
    rw [f.sound fs b _ (Prod.ext h1 rfl), g.sound b c h2]
end

/-- The values of the field `f`, if it is the next one. -/
def next (f : String) : Fields → List Val × Fields
  | (n, vs) :: rest => if n = f then (vs, rest) else ([], (n, vs) :: rest)
  | [] => ([], [])

theorem next_eq (f : String) (fs : Fields) :
    (next f fs).1 = [] ∧ ((next f fs).2 = fs ∨ fs = (f, []) :: (next f fs).2) ∨
      fs = (f, (next f fs).1) :: (next f fs).2 := by
  cases fs with
  | nil => simp [next]
  | cons x rest =>
    obtain ⟨n, vs⟩ := x
    by_cases h : n = f
    · subst h; simp [next]
    · simp [next, h]

/-- 意味: 繰り返しの項目 `f` の値の並び。現れなければ空。 -/
def fMany (t f : String) (nodefault : defaultOf ("googlesql." ++ t) f = none := by decide) :
    FRule t (List Val) where
  names := [f]
  parse fs :=
    match fs with
    | (n, vs) :: rest =>
      if n = f then
        match vs with
        | [] => (refuse (.inconsistent t (f ++ " is listed without a value")), rest)
        | v :: vs => (.ok (v :: vs), rest)
      else (.ok [], fs)
    | [] => (.ok [], [])
  write
    | [] => []
    | v :: vs => [(f, v :: vs)]
  sound fs b rest h := by
    split at h
    · split at h
      · rename_i hn
        subst hn
        split at h
        · cases h
        · cases h
          simp [eraseFields, nodefault, eraseVals_eq, erase]
      · cases h; simp [erase]
    · cases h; simp [erase, eraseFields]

/-- 意味: 繰り返しでない項目 `f`。現れなければ「なし」。 -/
def fOpt (t f : String) (nodefault : defaultOf ("googlesql." ++ t) f = none := by decide) :
    FRule t (Option Val) where
  names := [f]
  parse fs :=
    match fs with
    | (n, vs) :: rest =>
      if n = f then
        match vs with
        | [v] => (.ok (some v), rest)
        | _ => (refuse (.inconsistent t (f ++ " does not have exactly one value")), rest)
      else (.ok none, fs)
    | [] => (.ok none, [])
  write
    | none => []
    | some v => [(f, [v])]
  sound fs b rest h := by
    split at h
    · split at h
      · rename_i hn
        subst hn
        split at h
        · cases h
          simp [eraseFields, nodefault, eraseVals, erase]
        · cases h
      · cases h; simp [erase]
    · cases h; simp [erase, eraseFields]

/-- 意味: 項目 `fs` のうちの、次に現れる 1 つ。その名前と値。どれも現れなければ「なし」。 -/
def fOne (t : String) (names : List String) (nodefault : ∀ f ∈ names, defaultOf ("googlesql." ++ t) f = none := by decide) :
    FRule t (Option (String × Val)) where
  names := names
  parse fs :=
    match fs with
    | (n, vs) :: rest =>
      if n ∈ names then
        match vs with
        | [v] => (.ok (some (n, v)), rest)
        | _ => (refuse (.inconsistent t (n ++ " does not have exactly one value")), rest)
      else (.ok none, fs)
    | [] => (.ok none, [])
  write
    | none => []
    | some (f, v) => [(f, [v])]
  sound fs b rest h := by
    split at h
    · split at h
      · rename_i hn
        split at h
        · cases h
          simp [eraseFields, nodefault _ hn, eraseVals, erase]
        · cases h
      · cases h; simp [erase]
    · cases h; simp [erase, eraseFields]

/-- 意味: 既定値を持つ項目 `f`（`defaults` にあるもの）。現れないか既定値ならば `v`、そうでなければ
書かれている値。 -/
def fDef (t f : String) (v : Val) (isdefault : defaultOf ("googlesql." ++ t) f = some v := by rfl)
    (plain : eraseVal v = v := by rfl) : FRule t Val where
  names := [f]
  parse fs :=
    match fs with
    | (n, vs) :: rest =>
      if n = f then
        match vs with
        | [x] => (.ok x, rest)
        | _ => (refuse (.inconsistent t (f ++ " does not have exactly one value")), rest)
      else (.ok v, fs)
    | [] => (.ok v, [])
  write x := if x = v then [] else [(f, [x])]
  sound fs b rest h := by
    split at h
    · split at h
      · rename_i hn
        subst hn
        split at h
        · cases h
          by_cases he : eraseVal b = v
          · simp [eraseFields, isdefault, erase, eraseVals, he]
          · simp [eraseFields, isdefault, erase, eraseVals, he, Ne.symm he]
        · cases h
      · cases h; simp [erase, plain]
    · cases h; simp [erase, plain, eraseFields]

/-! ### Rules on one value -/

/-- A value that must be present. -/
def oReq (t f : String) : Rule (Option Val) Val where
  parse
    | some v => .ok v
    | none => refuse (.inconsistent t (f ++ " is missing"))
  write := some
  sound o v h := by
    cases o with
    | none => cases h
    | some x => cases Except.ok.inj h; rfl

/-- A value that must be a message. -/
def vMsg (t f : String) : Rule Val Msg where
  parse
    | .msg x => .ok x
    | _ => refuse (.inconsistent t (f ++ " is not a message"))
  write := .msg
  sound v x h := by cases v <;> first | (cases Except.ok.inj h; rfl) | cases h

/-- A value that must be a text. -/
def vStr (t f : String) : Rule Val String where
  parse
    | .str x => .ok x
    | _ => refuse (.inconsistent t (f ++ " is not a text"))
  write := .str
  sound v x h := by cases v <;> first | (cases Except.ok.inj h; rfl) | cases h

/-- A value that must be a signed integer. -/
def vInt (t f : String) : Rule Val Int where
  parse
    | .int x => .ok x
    | _ => refuse (.inconsistent t (f ++ " is not a signed integer"))
  write := .int
  sound v x h := by cases v <;> first | (cases Except.ok.inj h; rfl) | cases h

/-- A value that must be a truth value. -/
def vBool (t f : String) : Rule Val Bool where
  parse
    | .bool x => .ok x
    | _ => refuse (.inconsistent t (f ++ " is not a truth value"))
  write := .bool
  sound v x h := by cases v <;> first | (cases Except.ok.inj h; rfl) | cases h

/-- A value that must be a floating point number, as its 64 bits. -/
def vDouble (t f : String) : Rule Val UInt64 where
  parse
    | .double x => .ok x
    | _ => refuse (.inconsistent t (f ++ " is not a floating point number"))
  write := .double
  sound v x h := by cases v <;> first | (cases Except.ok.inj h; rfl) | cases h

/-- A value that must be an enum value. -/
def vEnum (t f : String) : Rule Val String where
  parse
    | .enum x => .ok x
    | _ => refuse (.inconsistent t (f ++ " is not an enum value"))
  write := .enum
  sound v x h := by cases v <;> first | (cases Except.ok.inj h; rfl) | cases h

/-- A signed integer that is not negative, as a natural number. -/
def iNat (t what : String) : Rule Int Nat :=
  Rule.build (fun i => if i < 0 then refuse (.inconsistent t (what ++ " is negative"))
      else .ok i.toNat) (fun n => (n : Int)) (by
    intro i n h
    split at h
    · cases h
    · cases Except.ok.inj h; omega)

/-- 意味: 値がちょうど `v` であることを求める。結果には何も残さない。別の値は、その値を述べて断る。 -/
def vIs (t f : String) (v : Val) : Rule Val Unit where
  parse x := if eraseVal x = v then .ok () else refuse (.value t f (showVal x) (showVal v))
  write _ := v
  sound x _ h := by
    split at h
    · assumption
    · cases h

/-! ### The fields of the tables -/

section
variable (t f : String)

/-- A field that must be present. -/
def fReq (nd : defaultOf ("googlesql." ++ t) f = none := by decide) : FRule t Val :=
  (fOpt t f nd).andThen (oReq t f)

/-- 意味: 必ず現れるメッセージの項目を、規則 `r` で読む。 -/
def fMsg {β : Type} [Erase β] (r : Rule Msg β)
    (nd : defaultOf ("googlesql." ++ t) f = none := by decide) : FRule t β :=
  (fReq t f nd).andThen ((vMsg t f).comp r)

/-- 意味: 現れないこともあるメッセージの項目を、規則 `r` で読む。 -/
def fMsg? {β : Type} [Erase β] (r : Rule Msg β)
    (nd : defaultOf ("googlesql." ++ t) f = none := by decide) : FRule t (Option β) :=
  (fOpt t f nd).andThen (Rule.opt ((vMsg t f).comp r))

/-- 意味: メッセージの繰り返しの項目を、要素ごとに規則 `r` で読む。 -/
def fMsgs {β : Type} [Erase β] (r : Rule Msg β)
    (nd : defaultOf ("googlesql." ++ t) f = none := by decide) : FRule t (List β) :=
  (fMany t f nd).andThen (Rule.list ((vMsg t f).comp r))

/-- A text field that must be present. -/
def fStr (nd : defaultOf ("googlesql." ++ t) f = none := by decide) : FRule t String :=
  (fReq t f nd).andThen (vStr t f)

/-- An integer field that must be present. -/
def fInt (nd : defaultOf ("googlesql." ++ t) f = none := by decide) : FRule t Int :=
  (fReq t f nd).andThen (vInt t f)

/-- A field of a number that is not negative. -/
def fNat (nd : defaultOf ("googlesql." ++ t) f = none := by decide) : FRule t Nat :=
  (fInt t f nd).andThen (iNat t f)

/-- The numbers of a repeated field. -/
def fNats (nd : defaultOf ("googlesql." ++ t) f = none := by decide) : FRule t (List Nat) :=
  (fMany t f nd).andThen (Rule.list ((vInt t f).comp (iNat t f)))

/-- An enum field that must be present. -/
def fEnum (nd : defaultOf ("googlesql." ++ t) f = none := by decide) : FRule t String :=
  (fReq t f nd).andThen (vEnum t f)

/-- 意味: 真偽値の項目。現れなければ `false`。 -/
def fBool (d : defaultOf ("googlesql." ++ t) f = some (.bool false) := by rfl) : FRule t Bool :=
  (fDef t f (.bool false) d rfl).andThen (vBool t f)

/-- 意味: 文字列の項目。現れなければ空の文字列。 -/
def fText (d : defaultOf ("googlesql." ++ t) f = some (.str "") := by rfl) : FRule t String :=
  (fDef t f (.str "") d rfl).andThen (vStr t f)

/-- 意味: 整数の項目。現れなければ 0。 -/
def fNum (d : defaultOf ("googlesql." ++ t) f = some (.int 0) := by rfl) : FRule t Int :=
  (fDef t f (.int 0) d rfl).andThen (vInt t f)

/-- 意味: 必ず現れ、値がちょうど `v` である項目。 -/
def fIs (v : Val) (nd : defaultOf ("googlesql." ++ t) f = none := by decide) : FRule t Unit :=
  (fReq t f nd).andThen (vIs t f v)

/-- 意味: 既定値のほかの値には規則が無い項目。 -/
def fOnly (v : Val) (d : defaultOf ("googlesql." ++ t) f = some v := by rfl)
    (plain : eraseVal v = v := by rfl) : FRule t Unit :=
  (fDef t f v d plain).andThen (vIs t f v)
end

/-- Proves that the fields of a rule stand in the order of the descriptor (`Analyzer.placed`): both sides are computed. -/
macro "in_order" : tactic => `(tactic| first
  | rfl
  | fail "the fields of this reading rule do not stand in the order of the descriptor (Analyzer.pinnedOrder), or one of them is there twice or is no field of the message")

/-! ## Messages -/

/-- 意味: 型 `t` のメッセージ 1 つの規則。規則の無い項目をすべて挙げ、残りの項目を記述の順に `f` で読み、
読み残しがあれば断る。`f` の項目が記述子の順に並ぶことの証明を求める（`Analyzer.placed`）。 -/
def message {β : Type} [Erase β] (t : String) (f : FRule t β) (_placed : Analyzer.placed t f.names = true := by in_order) : Rule Msg β where
  parse m :=
    if m.type ≠ "googlesql." ++ t then refuse (.inconsistent m.type ("not a " ++ t))
    else
      let unknown := m.fields.filter fun x => !f.names.contains x.1
      let x := f.parse (m.fields.filter fun x => f.names.contains x.1)
      withReasons (unknown.map fun x => .field t x.1)
        (match x with
        | (.error r, _) => .error r
        | (.ok b, rest) =>
          withReasons (rest.map fun y => .inconsistent t
            ("the field " ++ y.1 ++ " is not at its place in the order of the descriptor, or occurs twice"))
            (.ok b))
  write b := .mk ("googlesql." ++ t) (f.write b)
  sound m b h := by
    obtain ⟨t', fs⟩ := m
    split at h
    · cases h
    · rename_i ht
      simp only [Msg.type, ne_eq, Decidable.not_not] at ht
      simp only [Msg.fields] at h
      obtain ⟨hu, h⟩ := withReasons_ok.mp h
      have hall : fs.filter (fun x => f.names.contains x.1) = fs := by
        rw [List.filter_eq_self]
        intro x hx
        have := List.filter_eq_nil_iff.mp (List.map_eq_nil_iff.mp hu) x hx
        simpa using this
      simp only [hall] at h
      split at h
      · cases h
      · rename_i b' rest hp
        obtain ⟨hr, h⟩ := withReasons_ok.mp h
        cases Except.ok.inj h
        have hr := List.map_eq_nil_iff.mp hr
        subst hr
        simp only [erase, eraseMsg, ht, f.sound fs b [] hp, eraseFields, List.append_nil]

/-! ## Choices of a node kind -/

/-- The one member of a message of type `t` that is a choice of node kinds. -/
def armOf (t : String) (m : Msg) : V (String × Msg) :=
  match m with
  | .mk t' [(name, [.msg x])] =>
    if t' = "googlesql." ++ t then .ok (name, x) else refuse (.inconsistent t' ("not a " ++ t))
  | .mk t' _ => refuse (.inconsistent t' "not exactly one node")

/-- 意味: 種類の選択のうちの 1 つ。種類の名前と、その種類のノードの規則。 -/
structure Arm (β : Type) [Erase β] where
  name : String
  rule : Rule Msg β

/-- 意味: 種類の選択（型 `t` のメッセージ）の規則。`tag` は読んだ結果からその種類の名前を決める。規則の
無い種類は断り、その中にある読めない所も `inner` で挙げる。 -/
def choice {β : Type} [Erase β] [Plain β] (t : String) (arms : List (Arm β)) (tag : β → String)
    (inner : Msg → List ReadRefusal) (nodefault : without ("googlesql." ++ t) = true := by decide) :
    Rule Msg β where
  parse m :=
    armOf t m >>= fun a =>
      match arms.find? (·.name == a.1) with
      | none => .error ⟨.node t a.1, inner a.2⟩
      | some arm =>
        arm.rule.parse a.2 >>= fun b =>
          if tag b = a.1 then .ok b else refuse (.inconsistent t ("not a " ++ a.1))
  write b :=
    match arms.find? (·.name == tag b) with
    | some arm => .mk ("googlesql." ++ t) [(tag b, [.msg (arm.rule.write b)])]
    | none => .mk "" []
  sound m b h := by
    obtain ⟨⟨n, x⟩, ha, h⟩ := bind_ok.mp h
    simp only at h
    split at h
    · cases h
    · rename_i arm hf
      obtain ⟨b', hp, h⟩ := bind_ok.mp h
      split at h
      · rename_i htag
        cases Except.ok.inj h
        have hs := arm.rule.sound x b hp
        have hd := defaultOf_without nodefault n
        rw [Plain.eq b] at hs
        rw [Plain.eq b, htag]
        simp only [hf]
        unfold armOf at ha
        split at ha
        · split at ha
          · rename_i ht
            cases Except.ok.inj ha
            simp only [erase] at hs
            simp [erase, eraseMsg, eraseFields, eraseVals, eraseVal, hd, hs, ht]
          · cases ha
        · cases ha
      · cases h

end Flowtract.GoogleSql.Tree
