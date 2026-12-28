import Flowtract.GoogleSql.Tree.AgainPass
import Flowtract.GoogleSql.Tree.ArrayOn
import Flowtract.GoogleSql.Tree.Grouping
import Flowtract.GoogleSql.Tree.WithExpr
import Flowtract.GoogleSql.Tree.Folded
import Flowtract.GoogleSql.Tree.Named
import Flowtract.GoogleSql.Tree.Past
import Flowtract.GoogleSql.Tree.Signed
import Flowtract.GoogleSql.Core.Rel

/-!
# Flowtract.GoogleSql.Tree.Read — from the analyzer's answer to the tree

`read env sql m` reads the decoded answer of the analyzer to the statement `sql` into a `Stmt`, or
gives the reasons why it cannot. The rules below are the whole table of what is accepted: node kinds, fields, values.
What a name or a type needs in order to be usable is asked of `env` (`Env`), so that the table itself
knows neither the function registry nor the contracts of a project.

* `read_constants`, `read_struct_constants`: every constant of an accepted answer is written in one of the forms of `Tree.Constant`.
* `read_names`: every call of a declared function writes the declared name (`Tree.Named`).
* `read_tables`: every table is written with the name it is read by.
* `read_written`: an accepted answer is what `answerRule.write` writes from the tree, up to fields
  that hold their default (`defaults`).
* `read_determines`: two answers that are read as the same tree differ in such fields only.

A refusal gives every reason that was found. A field without a rule is named, and the expressions and
scans inside it are read on their own (`completed`), so that one obstacle hides no other. What is not
looked into: the parts of a field without a rule that are neither an expression nor a scan.

The reader checks what the answer says about itself inside one node (the type of a reference is the
type of its column, the types of a signature are those of the arguments). That every occurrence of a
column agrees with its definition is checked by the conversion, which knows the scopes.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)

/-- 意味: 関数が呼ばれ方。行ごと、集約、窓、テーブル関数。 -/
inductive CallKind where
  | scalar
  | aggregate
  | window
  | table
  deriving DecidableEq, Repr

/-- 意味: 読み取りが木の外に尋ねること。どの答えも、断る理由の並び（使えるなら空）。

* `call` — この呼ばれ方の、この名前とシグネチャの関数に、意味か契約があるか。
* `type` — この型の値を扱えるか。
* `outside` — この名前とシグネチャの、表関数でない関数の呼び出しに、契約が答えるか。
* `spelling` — この名前と番号の、宣言した外部の関数とモデルの、文での名前。
* `claims` — 答えの中の呼び出しについて、契約が黙って述べることになる事と、計算のたびに変わりうる値の扱いを、外部で確認する前提の文にしたもの。読み取りには使わない。
* `codes` — スクリプトが作る JavaScript の関数（ノード、名前、本体、引数と結果の型）についての契約の、答えの中での関数の名前と番号。無ければ「なし」。
* `contracted` — この名前が指しうる関数に、契約が宣言されているか。
* `declared` — スクリプトが作る、この名前とコードの JavaScript の関数について、合わない契約として何が宣言されているか。断る理由の文にだけ使う。
* `varies` — 関数が、同じ引数に違う値を返しうるか。そのような項目のある結合は、項目を計算し直す形で読む（`Tree.AgainPass`）。無ければ、どの結合も書かれたとおりに読む。 -/
structure Env where
  call : CallKind → String → Sig → List ReadRefusal
  type : Ty → Bool
  outside : String → Sig → Bool
  spelling : Spellings := {}
  claims : Msg → List String := fun _ => []
  codes : String → String → String → List Ty → Ty → Bool → Option (String × Int) := fun _ _ _ _ _ _ => none
  contracted : String → Bool := fun _ => false
  declared : String → String → DeclaredCode := fun _ _ => .none
  varies : Option (Fn → Bool)

/-! ## Small parts -/

/-- A choice with one kind. -/
def oneArm {β : Type} [Erase β] [Plain β] (t name : String) (r : Rule Msg β)
    (nd : without ("googlesql." ++ t) = true := by decide) : Rule Msg β :=
  choice t [⟨name, r⟩] (fun _ => name) (fun _ => []) nd

/-- The name of a type kind without its prefix (`TYPE_TIMESTAMP` is `TIMESTAMP`). -/
def stripKind (k : String) : Option String :=
  if "TYPE_".toList.isPrefixOf k.toList then some (String.ofList (k.toList.drop 5)) else none

/-- A kind name that `stripKind` accepts is `TYPE_` followed by the result. -/
theorem stripKind_some {k s : String} (h : stripKind k = some s) : "TYPE_" ++ s = k := by
  unfold stripKind at h
  split at h
  · rename_i hp
    cases Option.some.inj h
    obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.mp hp
    have : k.toList.drop 5 = t := by rw [← ht]; rfl
    rw [this]
    apply String.toList_inj.mp
    simp [← ht]
  · cases h

/-- The parts of a type: kind, element type, fields, enum. -/
abbrev TyData := String × Option Ty × Option (List (String × Ty)) × Option (String × String × Option Bool) × Option Ty

/-- 意味: 列挙型のうち、解析器が「不透明」（`is_opaque`）と印を付けるもの。名前から決まるので、型の値には持たない。

例: `ROUND(n, 2, 'ROUND_HALF_EVEN')` の丸め方の型と、BYTES の `BIT_AND` などで、長さの違う値をどう扱うかの型。 -/
def opaqueEnums : List String := ["googlesql.functions.RoundingMode", "googlesql.functions.BitwiseAggEnums.BitwiseAggMode"]

/-- 意味: 列挙型の名前から決まる、不透明の印。 -/
def opaqueMark (n : String) : Option Bool := if opaqueEnums.contains n then some true else none

/-- 意味: 型の部品から型を作る。種類の名前と、書かれている中身が合わなければ不整合。 -/
def tyOf : TyData → V Ty
  | (k, some e, none, none, none) =>
    if k = "TYPE_ARRAY" then .ok (.array e) else refuse (.inconsistent "TypeProto" "not an array")
  | (k, none, some fs, none, none) =>
    if k = "TYPE_STRUCT" then .ok (.struct fs) else refuse (.inconsistent "TypeProto" "not a struct")
  | (k, none, none, some (n, f, o), none) =>
    if k = "TYPE_ENUM" ∧ o = opaqueMark n then .ok (.enum n f) else refuse (.inconsistent "TypeProto" "not an enum")
  | (k, none, none, none, some e) =>
    if k = "TYPE_RANGE" then .ok (.range e) else refuse (.inconsistent "TypeProto" "not a range")
  | (k, none, none, none, none) =>
    match stripKind k with
    | some s => .ok (.simple s)
    | none => refuse (.inconsistent "TypeProto" ("the kind " ++ k))
  | _ => refuse (.inconsistent "TypeProto" "more than one content")

/-- The parts of a type, written back. -/
def tyBack : Ty → TyData
  | .simple s => ("TYPE_" ++ s, none, none, none, none)
  | .array e => ("TYPE_ARRAY", some e, none, none, none)
  | .struct fs => ("TYPE_STRUCT", none, some fs, none, none)
  | .enum n f => ("TYPE_ENUM", none, none, some (n, f, opaqueMark n), none)
  | .range e => ("TYPE_RANGE", none, none, none, some e)

theorem tyOf_back (d : TyData) (t : Ty) (h : tyOf d = .ok t) : tyBack t = d := by
  unfold tyOf at h
  split at h
  · split at h <;> cases h; simp_all [tyBack]
  · split at h <;> cases h; simp_all [tyBack]
  · split at h <;> cases h; simp_all [tyBack]
  · split at h <;> cases h; simp_all [tyBack]
  · split at h
    · rename_i hs
      cases h
      simp [tyBack, stripKind_some hs]
    · cases h
  · cases h

/-- A rule that refuses everything: messages nested deeper than any decoded message. -/
def tooDeep {β : Type} [Erase β] : Rule Msg β where
  parse m := refuse (.inconsistent m.type "nested too deeply")
  write _ := default
  sound _ _ h := by cases h

/-- 意味: 型（`TypeProto`）の規則。 -/
def tyRule : Nat → Rule Msg Ty
  | 0 => tooDeep
  | n + 1 =>
    (message "TypeProto"
      (fEnum _ "type_kind" **
        fMsg? _ "array_type" (message "ArrayTypeProto" (fMsg _ "element_type" (tyRule n))) **
        fMsg? _ "struct_type" (message "StructTypeProto" (fMsgs _ "field"
          (message "StructFieldProto" (fStr _ "field_name" ** fMsg _ "field_type" (tyRule n))))) **
        fMsg? _ "enum_type" (message "EnumTypeProto"
          (fStr _ "enum_name" ** fStr _ "enum_file_name" **
            (fOpt _ "is_opaque").andThen (Rule.opt (vBool "EnumTypeProto" "is_opaque")))) **
        fMsg? _ "range_type" (message "RangeTypeProto" (fMsg _ "element_type" (tyRule n))))).comp
      (Rule.build tyOf tyBack tyOf_back)

/-- The rule for a type at any depth a decoded message can have. -/
def ty : Rule Msg Ty := tyRule Proto.maxDepth

/-- 意味: 列（`ResolvedColumnProto`）の規則。 -/
def colRule : Rule Msg Col :=
  (message "ResolvedColumnProto"
    (fNat _ "column_id" ** fText _ "table_name" ** fStr _ "name" ** fMsg _ "type" ty **
      fOnly _ "annotation_map" (emptyMsg "AnnotationMapProto"))).comp
    (Rule.iso (fun (i, tb, n, t, _) => (⟨i, tb, n, t⟩ : Col))
      (fun c => (c.id, c.table, c.name, c.type, ())) fun _ => rfl)

/-- 意味: 式に共通の部分（`ResolvedExprProto`）の規則。結果は式の型。 -/
def exprBase : Rule Msg Ty :=
  (message "ResolvedExprProto"
    (fMsg _ "type" ty ** fOnly _ "type_annotation_map" (emptyMsg "AnnotationMapProto"))).comp
    (Rule.iso (·.1) (fun t => (t, ())) fun _ => rfl)

/-- 意味: 計算した値の型を扱えることを確かめる `exprBase`。 -/
def valueBase (env : Env) : Rule Msg Ty :=
  exprBase.comp (Rule.check fun t => if env.type t then [] else [.exprType t.show])

/-! ## Constants -/

/-- The parts of a value: at most one is present. -/
abbrev LitData := Option Int × Option Bool × Option UInt64 × Option String × Option Int ×
  Option Int × Option (List Lit) × Option (List Lit) × Option String × Option Encoded × Option (Lit × Lit)

/-- 意味: 値の部品から定数を作る。どれも無ければ NULL、2 つ以上あれば不整合。 -/
def litOf : LitData → V Lit
  | (none, none, none, none, none, none, none, none, none, none, none) => .ok .null
  | (some i, none, none, none, none, none, none, none, none, none, none) => .ok (.int i)
  | (none, some b, none, none, none, none, none, none, none, none, none) => .ok (.bool b)
  | (none, none, some d, none, none, none, none, none, none, none, none) => .ok (.double d)
  | (none, none, none, some s, none, none, none, none, none, none, none) => .ok (.string s)
  | (none, none, none, none, some d, none, none, none, none, none, none) => .ok (.date d)
  | (none, none, none, none, none, some e, none, none, none, none, none) => .ok (.enum e)
  | (none, none, none, none, none, none, some a, none, none, none, none) => .ok (.array a)
  | (none, none, none, none, none, none, none, some a, none, none, none) => .ok (.struct a)
  | (none, none, none, none, none, none, none, none, some j, none, none) => .ok (.json j)
  | (none, none, none, none, none, none, none, none, none, some e, none) => .ok (.encoded e)
  | (none, none, none, none, none, none, none, none, none, none, some (a, b)) => .ok (.range a b)
  | _ => refuse (.inconsistent "ValueProto" "more than one value")

/-- The parts of a constant, written back. -/
def litBack : Lit → LitData
  | .null => (none, none, none, none, none, none, none, none, none, none, none)
  | .int i => (some i, none, none, none, none, none, none, none, none, none, none)
  | .bool b => (none, some b, none, none, none, none, none, none, none, none, none)
  | .double d => (none, none, some d, none, none, none, none, none, none, none, none)
  | .string s => (none, none, none, some s, none, none, none, none, none, none, none)
  | .date d => (none, none, none, none, some d, none, none, none, none, none, none)
  | .enum e => (none, none, none, none, none, some e, none, none, none, none, none)
  | .array a => (none, none, none, none, none, none, some a, none, none, none, none)
  | .struct a => (none, none, none, none, none, none, none, some a, none, none, none)
  | .json j => (none, none, none, none, none, none, none, none, some j, none, none)
  | .encoded e => (none, none, none, none, none, none, none, none, none, some e, none)
  | .range a b => (none, none, none, none, none, none, none, none, none, none, some (a, b))

/-- A theorem of its own, not a proof inside `litRule`: what a recursive definition contains is read
for the semantics digest, and this case split alone has more than a million nodes. -/
theorem litOf_back (d : LitData) (l : Lit) (h : litOf d = .ok l) : litBack l = d := by
  unfold litOf at h
  split at h <;> cases h <;> rfl

/-- 意味: 解析器の書き方のまま残す値の項目と、その値の型。 -/
def encodedFields : List (String × String) :=
  [("bytes_value", "BYTES"), ("timestamp_value", "TIMESTAMP"), ("datetime_value", "DATETIME"), ("time_value", "TIME"),
    ("geography_value", "GEOGRAPHY"), ("numeric_value", "NUMERIC"), ("bignumeric_value", "BIGNUMERIC"), ("interval_value", "INTERVAL")]

/-- A value kept as it is written, fields with their defaults left out. -/
def encodedRule : Rule (String × Val) Encoded where
  parse x := .ok ⟨x.1, eraseVal x.2⟩
  write e := (e.field, e.value)
  sound x e h := by cases Except.ok.inj h; rfl

/-- 意味: 値（`ValueProto`）の規則。 -/
def litRule : Nat → Rule Msg Lit
  | 0 => tooDeep
  | n + 1 =>
    (message "ValueProto"
      ((fOpt _ "int64_value").andThen (Rule.opt (vInt "ValueProto" "int64_value")) **
        (fOpt _ "bool_value").andThen (Rule.opt (vBool "ValueProto" "bool_value")) **
        (fOpt _ "double_value").andThen (Rule.opt (vDouble "ValueProto" "double_value")) **
        (fOpt _ "string_value").andThen (Rule.opt (vStr "ValueProto" "string_value")) **
        (fOpt _ "date_value").andThen (Rule.opt (vInt "ValueProto" "date_value")) **
        (fOpt _ "enum_value").andThen (Rule.opt (vInt "ValueProto" "enum_value")) **
        fMsg? _ "array_value" (message "ValueProto.Array" (fMsgs _ "element" (litRule n))) **
        fMsg? _ "struct_value" (message "ValueProto.Struct" (fMsgs _ "field" (litRule n))) **
        (fOpt _ "json_value").andThen (Rule.opt (vStr "ValueProto" "json_value")) **
        (fOne _ (encodedFields.map (·.1))).andThen (Rule.opt encodedRule) **
        fMsg? _ "range_value" (message "ValueProto.Range" (fMsg _ "start" (litRule n) ** fMsg _ "end" (litRule n))))).comp
      (Rule.build litOf litBack litOf_back)

mutual
/-- 意味: 定数の値が、述べられた型の値か。 -/
def Lit.fits : Ty → Lit → Bool
  | _, .null => true
  | .simple k, .bool _ => k == "BOOL"
  | .simple k, .int _ => k == "INT64"
  | .simple k, .double _ => k == "DOUBLE"
  | .simple k, .string _ => k == "STRING"
  | .simple k, .date _ => k == "DATE"
  | .simple k, .json _ => k == "JSON"
  | .simple k, .encoded e => encodedFields.lookup e.field == some k
  | .enum _ _, .enum _ => true
  | .range t, .range a b => a.fits t && b.fits t
  | .array t, .array ls => Lit.allFit t ls
  | .struct fs, .struct ls => Lit.fieldsFit fs ls
  | _, _ => false
def Lit.allFit : Ty → List Lit → Bool
  | _, [] => true
  | t, l :: ls => l.fits t && Lit.allFit t ls
def Lit.fieldsFit : List (String × Ty) → List Lit → Bool
  | [], [] => true
  | (_, t) :: fs, l :: ls => l.fits t && Lit.fieldsFit fs ls
  | _, _ => false
end

/-- 意味: 定数（`ResolvedLiteralProto`）の規則。

解析器は、定数のキャストを計算し、結果を 1 つの定数にする。どの計算を経たかは答えから分からないので、受け入れてよい定数かどうかは、
その書かれ方で決める（`constantReasons`）。`has_explicit_type` は木に残すだけで、判断には使わない。

「定数をパラメータに置き換えてはならない」という印（`preserve_in_literal_remover`）は、書き方だけの印なので、読み取りの前に取り除かれている
（`notationFields`）。 -/
def literalRule (env : Env) : Rule Msg (Ty × Lit × Bool × Int) :=
  (message "ResolvedLiteralProto"
    (fMsg _ "parent" (valueBase env) **
      fMsg _ "value" (message "ValueWithTypeProto"
        (fMsg _ "type" ty ** fOnly _ "annotation_map" (emptyMsg "AnnotationMapProto") **
          fMsg _ "value" (litRule Proto.maxDepth))) **
      fBool _ "has_explicit_type" **
      fNum _ "float_literal_id")).comp
    (Rule.build
      (fun (t, (t', _, l), e, f) =>
        if t' = t ∧ l.fits t then .ok (t, l, e, f)
        else refuse (.inconsistent "ResolvedLiteralProto" "the value is not a value of the type"))
      (fun (t, l, e, f) => (t, (t, (), l), e, f))
      (by
        intro ⟨t, ⟨t', _, l⟩, e, f⟩ b h
        dsimp only at h
        split at h
        · rename_i hc; cases h; rw [hc.1]
        · cases h))

/-- A column whose type has no value semantics cannot be read. -/
def noValue (c : Col) : List ReadRefusal :=
  if c.type.sql?.isSome then [] else [.noValueRead c.table c.name c.type.show]

/-- 意味: 列の参照（`ResolvedColumnRefProto`）の規則。式の型は列の型。値の意味が無い型の列は、読めば断る。 -/
def columnRef : Rule Msg (Col × Bool) :=
  (message "ResolvedColumnRefProto"
    (fMsg _ "parent" exprBase ** (fMsg _ "column" colRule).andThen (Rule.check noValue) ** fBool _ "is_correlated")).comp
    (Rule.build
      (fun (t, c, b) =>
        if t = c.type then .ok (c, b)
        else refuse (.inconsistent "ResolvedColumnRefProto" "the type is not the type of the column"))
      (fun (c, b) => (c.type, c, b))
      (by
        intro ⟨t, c, b⟩ r h
        dsimp only at h
        split at h
        · rename_i hc; cases h; rw [hc]
        · cases h))

/-- 意味: シグネチャの引数の `options` に現れてよい項目。どれも、解析器がその呼び出しを受け入れるか、
照合順序をどう伝えるかの規則であって、受け入れられた後の呼び出しの意味を変えない。ここに無い項目は
断る。 -/
def argOptions : List String :=
  ["cardinality", "must_be_constant", "must_be_non_null", "is_not_aggregate", "must_support_equality",
    "must_support_ordering", "min_value", "max_value", "extra_relation_input_columns_allowed",
    "relation_input_schema", "argument_name", "argument_name_is_mandatory",
    "argument_collation_mode", "uses_array_element_for_collation", "must_support_grouping",
    "array_element_must_support_equality", "array_element_must_support_ordering",
    "array_element_must_support_grouping", "named_argument_kind", "must_be_constant_expression",
    "constness_level"]

/-- 意味: シグネチャの `options` に現れてよい項目（`argOptions` と同じ理由）。`rewrite_options` は、呼び出しを解析器がほかの式に
書き換えるときの定義で、要求ではその書き換えを有効にしない。答えには呼び出しがそのまま残る。 -/
def sigOptions : List String :=
  ["rewrite_options", "is_deprecated", "required_language_feature", "is_aliased_signature", "propagates_collation",
    "uses_operation_collation", "rejects_collation"]

/-- 意味: シグネチャの引数（`FunctionArgumentTypeProto`）の規則。 -/
def sigArg : Rule Msg SigArg :=
  (message "FunctionArgumentTypeProto"
    (fEnum _ "kind" ** fMsg? _ "type" ty ** fInt _ "num_occurrences" **
      fMsg? _ "options" (keep "FunctionArgumentTypeOptionsProto" argOptions))).comp
    (Rule.iso (fun (k, t, n, o) => (⟨k, t, n, o⟩ : SigArg))
      (fun a => (a.kind, a.type, a.count, a.options)) fun _ => rfl)

/-- 意味: シグネチャ（`FunctionSignatureProto`）の規則。 -/
def sigRule : Rule Msg Sig :=
  (message "FunctionSignatureProto"
    (fMsgs _ "argument" sigArg ** fMsg _ "return_type" sigArg ** fInt _ "context_id" **
      fMsg? _ "options" (keep "FunctionSignatureOptionsProto" sigOptions))).comp
    (Rule.iso (fun (a, r, c, o) => (⟨a, r, c, o⟩ : Sig))
      (fun s => (s.args, s.ret, s.context, s.options)) fun _ => rfl)

/-- The parts of a call. -/
abbrev CallData := Ty × (String × Sig) × List Expr × String

/-- 意味: 呼び出しの部品を確かめる。シグネチャの引数と結果の型が、引数の式と呼び出しの型に一致し、
エラーモードは 2 つのどちらか。 -/
def callOf : CallData → V (Fn × Ty × List Expr)
  | (t, (n, s), args, mode) =>
    if s.ret.type ≠ some t ∨ expand s.args [] ≠ args.map (some ·.type) then
      refuse (.inconsistent "ResolvedFunctionCallBaseProto"
        ("the types of the signature of " ++ n ++ " are not the types of the call"))
    else if mode = "DEFAULT_ERROR_MODE" then .ok (⟨n, s, false⟩, t, args)
    else if mode = "SAFE_ERROR_MODE" then .ok (⟨n, s, true⟩, t, args)
    else refuse (.inconsistent "ResolvedFunctionCallBaseProto" ("the error mode " ++ mode))

/-- 意味: 呼び出しに共通の部分（`ResolvedFunctionCallBaseProto`）の規則。関数に意味か契約があるかを、
引数が読めるかどうかとは独立に確かめる。 -/
def callBase (env : Env) (kind : CallKind) (e : Rule Msg Expr) : Rule Msg (Fn × Ty × List Expr) :=
  (message "ResolvedFunctionCallBaseProto"
    (fMsg _ "parent" (valueBase env) **
      (fMsg _ "function" (message "FunctionRefProto" (fStr _ "name")) **
        fMsg _ "signature" sigRule).andThen (Rule.check fun f => env.call kind f.1 f.2) **
      fMsgs _ "argument_list" e ** fEnum _ "error_mode")).comp
    (Rule.build callOf
      (fun (f, t, args) =>
        (t, (f.name, f.sig), args, if f.safe then "SAFE_ERROR_MODE" else "DEFAULT_ERROR_MODE"))
      (by
        intro ⟨t, ⟨n, s⟩, args, mode⟩ r h
        simp only [callOf] at h
        split at h
        · cases h
        · split at h
          · rename_i hm; cases h; simp [hm]
          · split at h
            · rename_i hm; cases h; simp [hm]
            · cases h))

/-- 意味: 並べ替えの項目（`ResolvedOrderByItemProto`）の規則。照合順序の指定には規則が無い。 -/
def orderItem : Rule Msg OrderItem :=
  (message "ResolvedOrderByItemProto"
    (fMsg _ "column_ref" columnRef ** fBool _ "is_descending" ** fEnum _ "null_order" **
      fOnly _ "collation" (emptyMsg "ResolvedCollationProto"))).comp
    (Rule.iso (fun ((c, o), d, n, _) => (⟨c, o, d, n⟩ : OrderItem))
      (fun i => ((i.col, i.correlated), i.descending, i.nulls, ())) fun _ => rfl)

/-- 意味: 計算した列（`ResolvedComputedColumnProto`）の規則。列の型は式の型。 -/
def computed {β : Type} [Erase β] [Plain β] (type : β → Ty) (e : Rule Msg β) :
    Rule Msg (Col × β) :=
  (message "ResolvedComputedColumnProto" (fMsg _ "column" colRule ** fMsg _ "expr" e)).comp
    (Rule.check fun (c, x) => if c.type = type x then [] else
      [.inconsistent "ResolvedComputedColumnProto" "the type of the column is not that of the expression"])

/-- The computed column of an aggregate or analytic function, in its two wrappers. -/
def computedCall {β : Type} [Erase β] [Plain β] (type : β → Ty) (e : Rule Msg β) :
    Rule Msg (Col × β) :=
  oneArm "AnyResolvedComputedColumnBaseProto" "resolved_computed_column_impl_node"
    (oneArm "AnyResolvedComputedColumnImplProto" "resolved_computed_column_node" (computed type e))

/-! ## Expressions and scans -/

/-- The type of the value of an aggregate function call. -/
def Agg.type : Agg → Ty
  | .mk _ t .. => t

/-- The type of the value of an analytic function call. -/
def Win.type : Win → Ty
  | .mk _ t .. => t

/-- BigQuery refuses such an argument before it reads a row, so also where there is none. The core looks at the arguments of the rows
(`Core.numbersAt`, `Core.Sketch.paramsFit`, `Core.PosFn.fits`) and sees nothing in a group without rows.

意味: 定数で書く引数の範囲。関数の名前、引数の位置（0 から）、下限、上限、行ごとの値でもよいかどうか。 -/
def argumentLimits : List (String × Nat × Int × Int × Bool) :=
  [("GoogleSQL:approx_quantiles", 1, 1, 100000, false), ("GoogleSQL:approx_top_count", 1, 1, 10000, false),
   ("GoogleSQL:approx_top_sum", 2, 1, 10000, false), ("GoogleSQL:hll_count.init", 1, 10, 24, false),
   ("GoogleSQL:kll_quantiles.init_int64", 1, 1, 100000, false), ("GoogleSQL:kll_quantiles.init_int64", 2, 1, 2147483647, true),
   ("GoogleSQL:kll_quantiles.init_float64", 1, 1, 100000, false), ("GoogleSQL:kll_quantiles.init_float64", 2, 1, 2147483647, true),
   ("GoogleSQL:kll_quantiles.merge_int64", 1, 1, 100000, false), ("GoogleSQL:kll_quantiles.merge_float64", 1, 1, 100000, false),
   ("GoogleSQL:ntile", 0, 1, 9223372036854775807, true), ("GoogleSQL:nth_value", 1, 1, 9223372036854775807, true),
   ("GoogleSQL:lag", 1, 0, 9223372036854775807, true), ("GoogleSQL:lead", 1, 0, 9223372036854775807, true),
   ("GoogleSQL:kll_quantiles.merge_point_int64", 1, 0, 1, false), ("GoogleSQL:kll_quantiles.merge_point_float64", 1, 0, 1, false)]

/-- 意味: 引数が、`lo` 以上 `hi` 以下の定数であること。定数でない引数は、行ごとの値でもよいときだけ受け入れる。 -/
def argumentFits (lo hi : Int) (rowwise : Bool) : Expr → Bool
  | .lit _ (.int n) _ _ => decide (lo ≤ n ∧ n ≤ hi)
  | .lit _ (.double b) _ _ => (Float.Model.ofInt lo).le (.ofBits b) && (Float.Model.ofBits b).le (.ofInt hi)
  | .lit .. => false
  | _ => rowwise

/-- 意味: 関数 `n` の呼び出しを断る理由。範囲の外にある定数の引数。書かれていない引数は、既定の値である。 -/
def argumentReasons (n : String) (as : List Expr) : List ReadRefusal :=
  argumentLimits.flatMap fun (m, i, lo, hi, rowwise) =>
    if m = n ∧ (as[i]?).any (fun a => !argumentFits lo hi rowwise a) = true then
      [.call n ("is called with an argument " ++ toString (i + 1) ++ " that is not a constant from " ++ toString lo ++ " to " ++ toString hi)]
    else []

/-- The parts common to aggregate and analytic function calls. -/
def nonScalarBase (env : Env) (kind : CallKind) (e : Rule Msg Expr) :
    Rule Msg ((Fn × Ty × List Expr) × Bool × String) :=
  (message "ResolvedNonScalarFunctionCallBaseProto"
    (fMsg _ "parent" (callBase env kind e) ** fBool _ "distinct" ** fEnum _ "null_handling_modifier")).comp
    (Rule.check fun d => argumentReasons d.1.1.name d.1.2.2)

/-- A call of an aggregate or analytic function, in its three wrappers. -/
def nonScalar {β : Type} [Erase β] [Plain β] (arm : String) (r : Rule Msg β) :
    Rule Msg β :=
  oneArm "AnyResolvedExprProto" "resolved_function_call_base_node"
    (oneArm "AnyResolvedFunctionCallBaseProto" "resolved_non_scalar_function_call_base_node"
      (oneArm "AnyResolvedNonScalarFunctionCallBaseProto" arm r))

/-- An order key as an expression. -/
def OrderItem.expr (i : OrderItem) : Expr := .col i.col i.correlated

/-- The expressions computed for every row: the arguments, the one of HAVING, the order keys. -/
def Agg.join (as : List Expr) (h : Option (String × Expr)) (o : List OrderItem) : List Expr :=
  as ++ (h.toList.map (·.2) ++ o.map OrderItem.expr)

/-- The arguments and the expression of HAVING again. -/
def Agg.split (as : List Expr) (h : Option String) (o : List OrderItem) : List Expr × Option (String × Expr) :=
  let as := as.take (as.length - o.length)
  match h with
  | none => (as, none)
  | some k => (as.dropLast, as.getLast?.map (k, ·))

theorem Agg.split_join (as : List Expr) (h : Option (String × Expr)) (o : List OrderItem) :
    Agg.split (Agg.join as h o) (h.map (·.1)) o = (as, h) := by
  have : (Agg.join as h o).take ((Agg.join as h o).length - o.length) = as ++ h.toList.map (·.2) := by
    unfold Agg.join
    rw [← List.append_assoc, List.length_append, List.length_map, Nat.add_sub_cancel, List.take_left]
  unfold Agg.split
  simp only [this]
  cases h with
  | none => simp
  | some h => obtain ⟨k, e⟩ := h; simp

/-- 意味: `HAVING MAX`・`HAVING MIN` の規則。 -/
def havingRule (e : Rule Msg Expr) : Rule Msg (String × Expr) :=
  message "ResolvedAggregateHavingModifierProto" (fEnum _ "kind" ** fMsg _ "having_expr" e)

/-- 意味: 解析器が、書かれていない引数 `mode` を付け加える集約であること（BYTES の BIT_AND、BIT_OR、BIT_XOR）。 -/
def Agg.takesMode (f : Fn) (t : Ty) : Bool :=
  ["GoogleSQL:bit_and", "GoogleSQL:bit_or", "GoogleSQL:bit_xor"].contains f.name && t == .simple "BYTES"

/-- 意味: 引数 `mode` の型の名前。 -/
def bitModeName : String := "googlesql.functions.BitwiseAggEnums.BitwiseAggMode"
/-- 意味: 引数 `mode` の型を宣言するファイル。 -/
def bitModeFile : String := "googlesql/public/functions/bitwise_agg_mode.proto"

/-- 意味: 解析器が付け加える引数 `mode` の値。`STRICT` で、長さの違う BYTES はエラーになる。 -/
def strictMode : Expr := .lit (.enum bitModeName bitModeFile) (.enum 1) false 0

/-- The analyzer writes the default value of an argument that was left out into the call. The mode has a meaning only as STRICT, which the function of the core
has built in (`Core.bitValue`), so the argument is taken off here; any other mode is refused.

意味: 集約関数の、値としての引数。`mode` を取る集約では、それが `STRICT` であることを確かめて外す。`STRICT` でなければ「なし」。 -/
def Agg.values (f : Fn) (t : Ty) (as : List Expr) : Option (List Expr) :=
  if Agg.takesMode f t = true then
    match as with
    | [x, .lit (.enum n p) (.enum k) false i] => if n = bitModeName ∧ p = bitModeFile ∧ k = 1 ∧ i = 0 then some [x] else none
    | _ => none
  else some as

/-- `Agg.values` the other way round. -/
def Agg.written (f : Fn) (t : Ty) (as : List Expr) : List Expr := if Agg.takesMode f t = true then as ++ [strictMode] else as

theorem Agg.written_values {f : Fn} {t : Ty} {as vs : List Expr} (h : Agg.values f t as = some vs) : Agg.written f t vs = as := by
  unfold Agg.values at h
  unfold Agg.written
  split at h
  · rename_i hm
    rw [ite_eq_left hm]
    split at h
    · split at h
      · rename_i e; obtain ⟨rfl, rfl, rfl, rfl⟩ := e; cases h; rfl
      · cases h
    · cases h
  · rename_i hm
    rw [ite_eq_right hm]; cases h; rfl

/-! `MAX_BY(x, y)`: "Synonym for ANY_VALUE(x HAVING MAX y)" (page "Aggregate functions"), and `MIN_BY` with MIN. So they are read as `ANY_VALUE` with
that clause. The signature keeps its two arguments, by which the call can be written again as it was. -/

/-- 意味: `MAX_BY(x, y)` か `MIN_BY(x, y)` を、`ANY_VALUE(x HAVING MAX y)` か `ANY_VALUE(x HAVING MIN y)` として読む。ほかの関数は、そのまま。引数が 2 つでない `MAX_BY` と
`MIN_BY`、2 つの引数のシグネチャを持つ `ANY_VALUE` は、解析器の答えに現れないので、「なし」。 -/
def Agg.byRead (f : Fn) (as : List Expr) (h : Option (String × Expr)) : Option (Fn × List Expr × Option (String × Expr)) :=
  match byKind f.name with
  | some k => match as, h with
    | [x, y], none => if f.sig.args.length = 2 then some ({ f with name := anyValueName }, [x], some (k, y)) else none
    | _, _ => none
  | none => if f.name = anyValueName ∧ f.sig.args.length = 2 then none else some (f, as, h)

/-- `Agg.byRead` the other way round. -/
def Agg.byWritten (f : Fn) (as : List Expr) (h : Option (String × Expr)) : Fn × List Expr × Option (String × Expr) :=
  if f.name = anyValueName ∧ f.sig.args.length = 2 then match h with
    | some (k, y) => ({ f with name := if k = "MAX" then maxByName else minByName }, as ++ [y], none)
    | none => (f, as, h)
  else (f, as, h)

theorem Agg.byWritten_read {f g : Fn} {as bs : List Expr} {h i : Option (String × Expr)} (e : Agg.byRead f as h = some (g, bs, i)) :
    Agg.byWritten g bs i = (f, as, h) := by
  obtain ⟨n, s, b⟩ := f
  unfold Agg.byRead at e
  split at e
  · rename_i k hk
    split at e
    · split at e
      · rename_i hs
        cases e
        have : (if k = "MAX" then maxByName else minByName) = n := by
          dsimp only [byKind] at hk
          split at hk
          · cases hk; subst n; rfl
          · split at hk
            · cases hk; subst n; rfl
            · cases hk
        simp only [Agg.byWritten, hs, and_self, ↓reduceIte, this, List.cons_append, List.nil_append]
      · cases e
    · cases e
  · split at e
    · cases e
    · rename_i hn
      cases e
      simp only [Agg.byWritten, hn, ↓reduceIte]

/-- 意味: 集約関数の呼び出しの規則。条件（`where_expr`）や複数段の集約には規則が無い。`MAX_BY` と `MIN_BY` は、`HAVING` の付いた `ANY_VALUE` として読む。 -/
def aggRule (env : Env) (e : Rule Msg Expr) : Rule Msg Agg :=
  nonScalar "resolved_aggregate_function_call_node"
    ((message "ResolvedAggregateFunctionCallProto"
      (fMsg _ "parent" (nonScalarBase env .aggregate e) **
        fMsg? _ "having_modifier" (havingRule e) ** fMsgs _ "order_by_item_list" orderItem ** fMsg? _ "limit" e **
        fOnly _ "function_call_info" (emptyMsg "ResolvedFunctionCallInfoProto"))).comp
      (Rule.build
        (fun (((f, t, as), d, n), h, o, l, _) => match Agg.values f t as with
          | some vs => match Agg.byRead f vs h with
            | some (f, vs, h) => .ok (Agg.mk f t (Agg.join vs h o) d n (h.map (·.1)) o l)
            | none => refuse (.inconsistent "ResolvedAggregateFunctionCallProto" "the arguments of MAX_BY, MIN_BY or ANY_VALUE")
          | none => refuse (.value "ResolvedAggregateFunctionCallProto" "argument_list" "mode" "STRICT, which is the default"))
        (fun (.mk f t as d n h o l) =>
          let (f, vs, h) := Agg.byWritten f (Agg.split as h o).1 (Agg.split as h o).2
          (((f, t, Agg.written f t vs), d, n), h, o, l, ()))
        (by
          intro (((f, t, as), d, n), h, o, l, _) b e
          dsimp only at e
          split at e
          · rename_i vs hv
            split at e
            · rename_i hb
              cases e
              simp only [Agg.split_join, Agg.byWritten_read hb, Agg.written_values hv]
            · cases e
          · cases e)))

/-- 意味: 窓の範囲の端の規則。 -/
def boundRule (e : Rule Msg Expr) : Rule Msg Bound :=
  (message "ResolvedWindowFrameExprProto" (fEnum _ "boundary_type" ** fMsg? _ "expression" e)).comp
    (Rule.iso (fun (k, o) => Bound.mk k o) (fun (.mk k o) => (k, o)) fun _ => rfl)

/-- 意味: 窓関数の呼び出しの規則。 -/
def winRule (env : Env) (e : Rule Msg Expr) : Rule Msg Win :=
  nonScalar "resolved_analytic_function_call_node"
    ((message "ResolvedAnalyticFunctionCallProto"
      (fMsg _ "parent" (nonScalarBase env .window e) **
        fMsg? _ "window_frame" (message "ResolvedWindowFrameProto"
          (fEnum _ "frame_unit" ** fMsg _ "start_expr" (boundRule e) **
            fMsg _ "end_expr" (boundRule e))))).comp
      (Rule.build
        (fun (((f, t, as), d, n), w) => match Agg.values f t as with
          | some vs => .ok (Win.mk f t vs d n w)
          | none => refuse (.value "ResolvedAnalyticFunctionCallProto" "argument_list" "mode" "STRICT, which is the default"))
        (fun (.mk f t as d n w) => (((f, t, Agg.written f t as), d, n), w))
        (by
          intro (((f, t, as), d, n), w) b e
          dsimp only at e
          split at e
          · rename_i vs hv
            cases e
            simp only [Agg.written_values hv]
          · cases e)))

/-- 意味: 窓関数の組の規則。 -/
def groupRule (env : Env) (e : Rule Msg Expr) : Rule Msg WinGroup :=
  (message "ResolvedAnalyticFunctionGroupProto"
    (fMsg? _ "partition_by" (message "ResolvedWindowPartitioningProto"
        (fMsgs _ "partition_by_list" columnRef)) **
      fMsg? _ "order_by" (message "ResolvedWindowOrderingProto"
        (fMsgs _ "order_by_item_list" orderItem)) **
      fMsgs _ "analytic_function_list" (computedCall Win.type (winRule env e)))).comp
    (Rule.iso (fun (p, o, f) => WinGroup.mk p o f) (fun (.mk p o f) => (p, o, f)) fun _ => rfl)

/-- The values of `node_source` that say how a scan was written and nothing about its rows: the argument `TABLE t` of a table
function, and the scan by which the analyzer brings the columns of an input of BY NAME or CORRESPONDING into order. -/
def sources : List String := ["table_clause", "resolver_set_operation_corresponding"]

/-- 意味: 走査に共通の部分（`ResolvedScanProto`）の規則。 -/
def headRule : Rule Msg Head :=
  (message "ResolvedScanProto"
    (fMsgs _ "column_list" colRule ** fBool _ "is_ordered" ** fText _ "node_source")).comp
    (Rule.build
      (fun (c, o, s) =>
        if s = "" then .ok (⟨c, o, []⟩ : Head)
        else if s ∈ sources then .ok ⟨c, o, [s]⟩
        else refuse (.value "ResolvedScanProto" "node_source" s "\"\", \"table_clause\" and \"resolver_set_operation_corresponding\""))
      (fun h => (h.all, h.ordered, h.notes.headD ""))
      (by
        intro ⟨c, o, s⟩ h hp
        dsimp only at hp
        split at hp
        · rename_i hs; cases hp; simp [hs]
        · split at hp
          · cases hp; simp
          · cases hp))

/-- A reference to a table or model by a name that is written twice, with a number. -/
def refRule (t : String) (nd : defaultOf ("googlesql." ++ t) "name" = none := by decide)
    (nf : defaultOf ("googlesql." ++ t) "full_name" = none := by decide)
    (id : FRule t Int) (placed : Analyzer.placed t (fStr t "name" nd ** id ** fStr t "full_name" nf).names = true := by in_order) : Rule Msg (String × Int) :=
  (message t (fStr t "name" nd ** id ** fStr t "full_name" nf) placed).comp
    (Rule.build
      (fun (n, i, f) => if f = n then .ok (n, i) else refuse (.inconsistent t "two names"))
      (fun (n, i) => (n, i, n))
      (by
        intro ⟨n, i, f⟩ b h
        dsimp only at h
        split at h
        · rename_i hc; cases h; rw [hc]
        · cases h))

/-- An output column of a table function. A column marked as passed through (the analyzer would leave
it out of the names of the call) has no rule. -/
def outCol : Rule Msg (String × Ty) :=
  (message "TVFRelationColumnProto"
    (fStr _ "name" ** fMsg _ "type" ty ** fOnly _ "is_pseudo_column" (.bool false) **
      fOnly _ "is_passthrough_column" (.bool false))).comp
    (Rule.iso (fun (n, t, _, _) => (n, t)) (fun c => (c.1, c.2, (), ())) fun _ => rfl)

/-- The parts of an argument of a table function. -/
abbrev TvfArgData := Option Expr × Option Scan × Option (String × Int) × List Col × Unit

/-- 意味: テーブル関数の引数の部品を組み立てる。式、問い合わせ、モデルのうちちょうど 1 つ。 -/
def tvfArgOf : TvfArgData → V TvfArg
  | (some e, none, none, [], _) => .ok (.scalar e)
  | (none, some s, none, cs, _) => .ok (.relation s cs)
  | (none, none, some (n, i), [], _) => .ok (.model n i)
  | _ => refuse (.inconsistent "ResolvedFunctionArgumentProto" "not exactly one argument")

/-- 意味: テーブル関数の引数（`ResolvedFunctionArgumentProto`）の規則。 -/
def tvfArg (e : Rule Msg Expr) (s : Rule Msg Scan) : Rule Msg TvfArg :=
  (message "ResolvedFunctionArgumentProto"
    (fMsg? _ "expr" e ** fMsg? _ "scan" s **
      fMsg? _ "model" (message "ResolvedModelProto"
        (fMsg _ "model" (refRule "ModelRefProto" (id := fInt _ "serialization_id")))) **
      fMsgs _ "argument_column_list" colRule ** fOnly _ "argument_alias" (.str ""))).comp
    (Rule.build tvfArgOf
      (fun
        | .scalar e => (some e, none, none, [], ())
        | .relation s cs => (none, some s, none, cs, ())
        | .model n i => (none, none, some (n, i), [], ()))
      (by
        intro d a h
        unfold tvfArgOf at h
        split at h <;> cases h <;> rfl))

/-! ### The kinds of expressions -/

/-- As `arm`, for a constructor that not every content fits. -/
def armIf {β γ : Type} [Erase β] [Plain β] [Erase γ] [Plain γ] (name : String) (r : Rule Msg γ)
    (mk : γ → V β) (un : β → Option γ) (h : ∀ c b, mk c = .ok b → un b = some c) : Arm β where
  name := name
  rule :=
    { parse := fun m => r.parse m >>= mk
      write := fun b => match un b with
        | some c => r.write c
        | none => default
      sound := by
        intro m b hp
        obtain ⟨c, hc, hb⟩ := bind_ok.mp hp
        rw [r.sound m c hc, Plain.eq b, h c b hb, Plain.eq c] }

/-- A set operation is read as itself, or with the body that groups its rows by a text (`Tree.Keys`). -/
theorem readSetOp_eq (h : Head) (k : String) (is : List (Scan × List Col)) :
    readSetOp h k is = .setOp h k is ∨ ∃ b, readSetOp h k is = .keyed h (.setOp h k is) b := by
  unfold readSetOp; split
  · exact .inr ⟨_, rfl⟩
  · split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl

/-- The same for PIVOT. -/
theorem readPivot_eq (h : Head) (i : Scan) (ks : List (Col × Expr)) (calls : List Agg) (t : Expr) (vs : List Expr) (cs : List (Col × Int × Int)) :
    readPivot h i ks calls t vs cs = .pivot h i ks calls t vs cs ∨ ∃ b, readPivot h i ks calls t vs cs = .keyed h (.pivot h i ks calls t vs cs) b := by
  unfold readPivot; split
  · split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

/-- 意味: 集合演算の走査と、列の対応の付け方の注記。注記は、位置による対応のときは無い。値の等しさで組にできない型の列のある DISTINCT で、書き直せない入力は断る（`setApart`）。 -/
def matched : Head × String × List (Scan × List Col) × String × String → V Scan
  | (h, k, is, m, p) =>
    if h.notes ≠ [] then refuse (.value "ResolvedSetOperationScanProto" "parent" "a node_source" "none")
    else if setApart h k is = false then refuse (.value "ResolvedSetOperationScanProto" "input_item_list" "rows whose equal values differ, with columns that cannot be told apart by their numbers or have no value here" "columns with numbers of their own and with values")
    else .ok (readSetOp { h with notes := if (m, p) = ("BY_POSITION", "STRICT") then [] else [m, p] } k is)

/-- 意味: 再帰する問い合わせの走査。基底と再帰のそれぞれの部分を `UNION ALL` でつなぐもの。文書が認めるつなぎ方はこれだけである。 -/
def recursiveOf : Head × String × (Scan × List Col) × (Scan × List Col) → V Scan
  | (h, k, b, st) => if k = "UNION_ALL" then .ok (.recursive h [b] [st]) else refuse (.value "ResolvedRecursiveScanProto" "op_type" k "UNION_ALL")

/-- 意味: 種類が 1 つの構成子に当たるノードの規則を、`choice` の 1 つにする。`un` は構成子の中身を
取り出す。 -/
def arm {β γ : Type} [Erase β] [Plain β] [Erase γ] [Plain γ] (name : String) (r : Rule Msg γ)
    (mk : γ → β) (un : β → Option γ) (h : ∀ c, un (mk c) = some c) : Arm β where
  name := name
  rule :=
    { parse := fun m => (r.parse m).map mk
      write := fun b => match un b with
        | some c => r.write c
        | none => default
      sound := by
        intro m b hp
        obtain ⟨c, hc, rfl⟩ := map_ok.mp hp
        rw [Plain.eq (mk c), h c, ← Plain.eq c]
        exact r.sound m c hc }

/-- 意味: 集約関数か窓関数の呼び出しなら、その種類の名前。呼び出しは 3 重に包まれている。 -/
def nonScalarArm? (m : Msg) : Option String := do
  let a ← oneMsg m "resolved_function_call_base_node"
  let b ← oneMsg a "resolved_non_scalar_function_call_base_node"
  match b.fields with
  | [(name, _)] => some name
  | _ => none

/-- 意味: メッセージが式か走査なら、その規則で読んで、断る理由。集約関数と窓関数の呼び出しは、それぞれの規則で読む。ほかの
メッセージなら「なし」。 -/
def reasonsOf (env : Env) (e : Rule Msg Expr) (s : Rule Msg Scan) (m : Msg) : Option (List ReadRefusal) :=
  if m.type = "googlesql.AnyResolvedExprProto" then
    match nonScalarArm? m with
    | some "resolved_aggregate_function_call_node" => some ((aggRule env e).parse m).reasons
    | some "resolved_analytic_function_call_node" => some ((winRule env e).parse m).reasons
    | _ => some (e.parse m).reasons
  else if m.type = "googlesql.AnyResolvedScanProto" then some (s.parse m).reasons
  else none

mutual
/-- 意味: 規則の無いノードの中にある式と走査を、それぞれの規則で読み、断る理由を集める。 -/
def inside (r : Msg → Option (List ReadRefusal)) : Msg → List ReadRefusal
  | .mk t fs => (r (.mk t fs)).getD (insideFields r fs)
def insideFields (r : Msg → Option (List ReadRefusal)) : List (String × List Val) → List ReadRefusal
  | [] => []
  | (_, vs) :: rest => insideVals r vs ++ insideFields r rest
def insideVals (r : Msg → Option (List ReadRefusal)) : List Val → List ReadRefusal
  | [] => []
  | v :: vs => insideVal r v ++ insideVals r vs
def insideVal (r : Msg → Option (List ReadRefusal)) : Val → List ReadRefusal
  | .msg m => inside r m
  | _ => []
end

/-- The node kind of an expression. -/
def exprTag : Expr → String
  | .lit .. => "resolved_literal_node"
  | .col .. => "resolved_column_ref_node"
  | .call f .. =>
    if f.name = castFormatName ∨ f.name = typeLengthName ∨ f.name = typeDigitsName then "resolved_cast_node"
    else if f.name = jsonFieldName then "resolved_get_json_field_node"
    else "resolved_function_call_base_node"
  | .cast .. => "resolved_cast_node"
  | .makeStruct .. => "resolved_make_struct_node"
  | .getField .. => "resolved_get_struct_field_node"
  | .subquery .. => "resolved_subquery_expr_node"
  | .withExpr .. => "resolved_with_expr_node"

/-- 意味: 解析器では呼び出しでない式を、名前 `name` の呼び出しとして書いたもの。 -/
def writtenCall (name : String) (t : Ty) (args : List Expr) (safe : Bool) : Expr :=
  .call ⟨name, ⟨args.map fun a => ⟨"", some a.type, 1, none⟩, ⟨"", some t, 1, none⟩, 0, none⟩, safe⟩ t args

/-- The numbers written with a type: the length of STRING and BYTES, or the precision and the scale of NUMERIC and BIGNUMERIC. -/
abbrev TypeNumbers := Option Int × Option (Int × Option Int)

def typeNumbersRule : Rule Msg TypeNumbers :=
  message "TypeParametersProto"
    (fMsg? _ "string_type_parameters" (message "StringTypeParametersProto" (fInt _ "max_length")) **
      fMsg? _ "numeric_type_parameters" (message "NumericTypeParametersProto"
        (fInt _ "precision" ** (fOpt "NumericTypeParametersProto" "scale").andThen (Rule.opt (vInt "NumericTypeParametersProto" "scale")))))

def modifiersRule : Rule Msg (Option TypeNumbers) :=
  (message "TypeModifiersProto"
    (fMsg? _ "type_parameters" typeNumbersRule **
      fOnly _ "collation" (emptyMsg "CollationProto"))).comp (Rule.iso (·.1) (·, ()) fun _ => rfl)

/-- The parts of a cast. -/
abbrev CastData := Ty × Expr × Bool × Option Expr × Option Expr × Option TypeNumbers

/-- A number written with a type, as an argument. -/
def typeNumber (n : Int) : Expr := .lit (.simple "INT64") (.int n) false 0

/-- 意味: 型変換の部品から作る式。書式も型の引数も無ければ、ふつうの `CAST`。型の引数があれば、変換した値に制限を当てはめる呼び出し。 -/
def castExpr : CastData → V Expr
  | (t, a, safe, none, none, none) => .ok (.cast t a safe)
  | (t, a, safe, some f, none, none) => .ok (writtenCall castFormatName t [a, f] safe)
  | (t, a, safe, some f, some z, none) => .ok (writtenCall castFormatName t [a, f, z] safe)
  | (t, a, safe, none, none, some (some n, none)) => .ok (writtenCall typeLengthName t [.cast t a safe, typeNumber n] safe)
  | (t, a, safe, none, none, some (none, some (p, none))) => .ok (writtenCall typeDigitsName t [.cast t a safe, typeNumber p] safe)
  | (t, a, safe, none, none, some (none, some (p, some s))) =>
    .ok (writtenCall typeDigitsName t [.cast t a safe, typeNumber p, typeNumber s] safe)
  | _ => refuse (.inconsistent "ResolvedCastProto" "a time zone without a format, or a format with the parameters of a type")

def castParts : Expr → CastData
  | .cast t a safe => (t, a, safe, none, none, none)
  | .call f t as =>
    if f.name = castFormatName then
      match as with
      | [a, m] => (t, a, f.safe, some m, none, none)
      | [a, m, z] => (t, a, f.safe, some m, some z, none)
      | _ => default
    else
      match as with
      | [.cast _ a safe, .lit _ (.int n) _ _] =>
        (t, a, safe, none, none, some (if f.name = typeLengthName then (some n, none) else (none, some (n, none))))
      | [.cast _ a safe, .lit _ (.int p) _ _, .lit _ (.int s) _ _] => (t, a, safe, none, none, some (none, some (p, some s)))
      | _ => default
  | _ => default

theorem castParts_eq (c : CastData) (e : Expr) (h : castExpr c = .ok e) : castParts e = c := by
  unfold castExpr at h
  split at h <;> cases h <;> rfl

/-- **A function that may answer differently every time** (`drawnNames`) is a function of its arguments and of a text drawn anew at every evaluation. So
nothing says that the same arguments give the same result again, and nothing more has to be known of such a function than of the others.

意味: 関数 `f` の引数。評価のたびに違う値になりうる関数では、最後に `GENERATE_UUID()` を付け加える。TO_JSON_STRING の 1 つ目の引数は、`jsonArgument` にする。 -/
def drawnArgs (f : Fn) (as : List Expr) : List Expr :=
  if f.name ∈ drawnNames then as ++ [.call (builtin "generate_uuid") (.simple "STRING") []]
  else if f.name = jsonStringName then as.modifyHead jsonArgument else as

/-- `drawnArgs` the other way round. -/
def writtenArgs (f : Fn) (as : List Expr) : List Expr :=
  if f.name ∈ drawnNames then as.dropLast else if f.name = jsonStringName then as.modifyHead jsonWritten else as

theorem writtenArgs_drawn (f : Fn) (as : List Expr) : writtenArgs f (drawnArgs f as) = as := by
  unfold writtenArgs drawnArgs
  split
  · simp
  · split
    · cases as with
      | nil => rfl
      | cons a as => exact congrArg (· :: as) (jsonWritten_argument a)
    · rfl

/-- 意味: 式の種類の表。`e` と `s` は、中にある式と走査の規則。 -/
def exprArms (env : Env) (e : Rule Msg Expr) (s : Rule Msg Scan) : List (Arm Expr) :=
  [arm "resolved_literal_node" (literalRule env) (fun (t, l, x, f) => .lit t l x f)
      (fun | .lit t l x f => some (t, l, x, f) | _ => none) (fun _ => rfl),
    arm "resolved_column_ref_node" columnRef (fun (c, b) => .col c b)
      (fun | .col c b => some (c, b) | _ => none) (fun _ => rfl),
    arm "resolved_function_call_base_node"
      (oneArm "AnyResolvedFunctionCallBaseProto" "resolved_function_call_node"
        ((message "ResolvedFunctionCallProto"
          (fMsg _ "parent" (callBase env .scalar e) **
            fOnly _ "function_call_info" (emptyMsg "ResolvedFunctionCallInfoProto"))).comp
          (Rule.iso (·.1) (fun c => (c, ())) fun _ => rfl)))
      (fun (f, t, as) => .call f t (drawnArgs f as))
      (fun | .call f t as => some (f, t, writtenArgs f as) | _ => none) (fun (f, _, as) => by simp only [writtenArgs_drawn]),
    arm "resolved_cast_node"
      ((message "ResolvedCastProto"
        (fMsg _ "parent" (valueBase env) ** fMsg _ "expr" e ** fBool _ "return_null_on_error" **
          fMsg? _ "format" e ** fMsg? _ "time_zone" e **
          (fDef "ResolvedCastProto" "type_modifiers" (emptyMsg "TypeModifiersProto") rfl rfl).andThen ((vMsg "ResolvedCastProto" "type_modifiers").comp modifiersRule)))
      |>.comp (Rule.build castExpr castParts castParts_eq))
      id some (fun _ => rfl),
    arm "resolved_get_json_field_node"
      (message "ResolvedGetJsonFieldProto"
        (fMsg _ "parent" (valueBase env) ** fMsg _ "expr" e ** fStr _ "field_name"))
      (fun (t, a, n) => writtenCall jsonFieldName t [a, .lit (.simple "STRING") (.string n) false 0] false)
      (fun | .call _ t [a, .lit _ (.string n) _ _] => some (t, a, n) | _ => none) (fun _ => rfl),
    arm "resolved_make_struct_node"
      (message "ResolvedMakeStructProto"
        (fMsg _ "parent" (valueBase env) ** fMsgs _ "field_list" e))
      (fun (t, as) => .makeStruct t as)
      (fun | .makeStruct t as => some (t, as) | _ => none) (fun _ => rfl),
    arm "resolved_get_struct_field_node"
      (message "ResolvedGetStructFieldProto"
        (fMsg _ "parent" (valueBase env) ** fMsg _ "expr" e ** fNat _ "field_idx" **
          fOnly _ "field_expr_is_positional" (.bool false)))
      (fun (t, a, i, _) => .getField t a i)
      (fun | .getField t a i => some (t, a, i, ()) | _ => none) (fun _ => rfl),
    arm "resolved_with_expr_node"
      (message "ResolvedWithExprProto"
        (fMsg _ "parent" (valueBase env) ** fMsgs _ "assignment_list" (computed Expr.type e) ** fMsg _ "expr" e))
      (fun (t, vs, a) => .withExpr t vs a (withBody t vs a))
      (fun | .withExpr t vs a _ => some (t, vs, a) | _ => none) (fun _ => rfl),
    arm "resolved_subquery_expr_node"
      (message "ResolvedSubqueryExprProto"
        (fMsg _ "parent" (valueBase env) ** fEnum _ "subquery_type" **
          fMsgs _ "parameter_list" columnRef ** fMsg? _ "in_expr" e **
          fOnly _ "in_collation" (emptyMsg "ResolvedCollationProto") ** fMsg _ "subquery" s))
      (fun (t, k, ps, i, _, q) => .subquery t k ps i q)
      (fun | .subquery t k ps i q => some (t, k, ps, i, (), q) | _ => none) (fun _ => rfl)]

/-! ### The kinds of scans -/

/-- The node kind of a scan. -/
def scanTag : Scan → String
  | .singleRow .. => "resolved_single_row_scan_node"
  | .table .. => "resolved_table_scan_node"
  | .filter .. => "resolved_filter_scan_node"
  | .project .. => "resolved_project_scan_node"
  | .join .. => "resolved_join_scan_node"
  | .aggregate .. | .grouping .. => "resolved_aggregate_scan_base_node"
  | .keyed _ s _ => scanTag s
  | .analytic .. => "resolved_analytic_scan_node"
  | .setOp .. => "resolved_set_operation_scan_node"
  | .array .. => "resolved_array_scan_node"
  | .withs .. => "resolved_with_scan_node"
  | .withRef .. => "resolved_with_ref_scan_node"
  | .recursive .. => "resolved_recursive_scan_node"
  | .recursiveRef .. => "resolved_recursive_ref_scan_node"
  | .tvf .. => "resolved_tvfscan_node"
  | .pivot .. => "resolved_pivot_scan_node"
  | .unpivot .. => "resolved_unpivot_scan_node"
  | .sample .. => "resolved_sample_scan_node"
  | .orderBy .. => "resolved_order_by_scan_node"
  | .limit .. => "resolved_limit_offset_scan_node"

/-- 意味: グループ化のキーの列を指す規則。 -/
def keyRef : Rule Msg Col :=
  columnRef.comp (Rule.build (fun (c, b) => if b then refuse (.inconsistent "ResolvedColumnRefProto" "a key of an outer query") else .ok c)
    (fun c => (c, false)) (by
      intro ⟨c, b⟩ r h
      dsimp only at h
      split at h
      · cases h
      · rename_i hb; cases h; simp at hb; rw [hb]))

/-- 意味: `ROLLUP` と `CUBE` の、まとめて扱う列の組の規則。 -/
def multiColumn : Rule Msg (List Col) :=
  message "ResolvedGroupingSetMultiColumnProto" (fMsgs _ "column_list" keyRef)

/-- The node kind of an item of GROUP BY. -/
def groupingTag : GroupingSet → String
  | .set _ => "resolved_grouping_set_node"
  | .rollup _ => "resolved_rollup_node"
  | .cube _ => "resolved_cube_node"
  | .list _ => "resolved_grouping_set_list_node"
  | .product _ => "resolved_grouping_set_product_node"

/-- 意味: `GROUPING SETS`・`ROLLUP`・`CUBE` の 1 項目の規則。数は、入れ子の深さの残り。解析器の答えの入れ子は 3 段まで。 -/
def groupingRule : Nat → Rule Msg GroupingSet
  | 0 => tooDeep
  | n + 1 =>
    choice "AnyResolvedGroupingSetBaseProto"
      [arm "resolved_grouping_set_node" (message "ResolvedGroupingSetProto" (fMsgs _ "group_by_column_list" keyRef))
          .set (fun | .set x => some x | _ => none) (fun _ => rfl),
        arm "resolved_rollup_node" (message "ResolvedRollupProto" (fMsgs _ "rollup_column_list" multiColumn))
          .rollup (fun | .rollup x => some x | _ => none) (fun _ => rfl),
        arm "resolved_cube_node" (message "ResolvedCubeProto" (fMsgs _ "cube_column_list" multiColumn))
          .cube (fun | .cube x => some x | _ => none) (fun _ => rfl),
        arm "resolved_grouping_set_list_node" (message "ResolvedGroupingSetListProto" (fMsgs _ "elem_list" (groupingRule n)))
          .list (fun | .list x => some x | _ => none) (fun _ => rfl),
        arm "resolved_grouping_set_product_node" (message "ResolvedGroupingSetProductProto" (fMsgs _ "input_list" (groupingRule n)))
          .product (fun | .product x => some x | _ => none) (fun _ => rfl)]
      groupingTag (fun _ => [])

/-- 意味: `PIVOT` の `IN` に並べた値の規則。値は定数だけ。 -/
def pivotValue (env : Env) : Rule Msg Expr :=
  oneArm "AnyResolvedExprProto" "resolved_literal_node"
    ((literalRule env).comp (Rule.build (fun (t, l, x, f) => .ok (.lit t l x f))
      (fun | .lit t l x f => (t, l, x, f) | _ => default) (by rintro ⟨t, l, x, f⟩ b h; cases h; rfl)))

/-- 意味: `WITH` の走査と、`RECURSIVE` と書かれていることの注記。問い合わせは、先に要るものから順に並ぶ。自分自身を読む問い合わせは、別の
種類の走査で書かれるので、この語だけでは、読み方は変わらない。 -/
def withQueries : Head × List (String × Scan) × Scan × Bool → V Scan
  | (h, es, q, r) =>
    if h.notes ≠ [] then refuse (.value "ResolvedWithScanProto" "parent" "a node_source" "none")
    else .ok (.withs { h with notes := if r then ["recursive"] else [] } es q)

/-- The parts `withQueries` made the scan of. -/
def withQueries? : Scan → Option (Head × List (String × Scan) × Scan × Bool)
  | .withs h es q => some ({ h with notes := [] }, es, q, h.notes ≠ [])
  | _ => none

theorem withQueries_back : ∀ c b, withQueries c = .ok b → withQueries? b = some c := by
  rintro ⟨⟨al, o, n⟩, es, q, r⟩ b h
  unfold withQueries at h
  dsimp only at h
  split at h
  · cases h
  rename_i hn
  cases (Decidable.not_not.1 hn : n = [])
  cases h
  cases r <;> rfl

/-- 意味: `UNPIVOT` の、組の名前の規則。 -/
def unpivotLabel (env : Env) : Rule Msg Expr :=
  (literalRule env).comp (Rule.build (fun (t, l, x, f) => .ok (.lit t l x f))
    (fun | .lit t l x f => (t, l, x, f) | _ => default) (by rintro ⟨t, l, x, f⟩ b h; cases h; rfl))

/-- 意味: `PIVOT` の記述を断る理由。集約の `HAVING` と、番号や型の合わない列。 -/
def pivotReasons (calls : List Agg) (values : List Expr) (cols : List (Col × Int × Int)) : List ReadRefusal :=
  (if calls.all fun | .mk _ _ _ _ _ h _ _ => h.isNone then [] else [.value "ResolvedPivotScan" "pivot_expr_list" "a call with HAVING" "calls without HAVING"]) ++
  (if cols.all fun (c, i, j) => 0 ≤ i && 0 ≤ j && j.toNat < values.length && (calls[i.toNat]?).any (·.type = c.type) then []
    else [.inconsistent "ResolvedPivotScan" "a column that is no call for a value"])

/-- 意味: `UNPIVOT` の記述を断る理由。列の並びの長さや型が合わないもの。 -/
def unpivotReasons (values : List Col) (label : Col) (labels : List Expr) (args : List (List Col)) : List ReadRefusal :=
  if labels.length = args.length ∧ labels.all (·.type = label.type) ∧ args.all fun a => a.map (·.type) = values.map (·.type) then []
  else [.inconsistent "ResolvedUnpivotScan" "columns or labels of other types than the columns they fill"]

/-- 意味: 走査の種類の表。 -/
def scanArms (env : Env) (e : Rule Msg Expr) (s : Rule Msg Scan) : List (Arm Scan) :=
  [arm "resolved_single_row_scan_node"
      (message "ResolvedSingleRowScanProto" (fMsg _ "parent" headRule))
      (fun h => .singleRow h) (fun | .singleRow h => some h | _ => none) (fun _ => rfl),
    armIf "resolved_table_scan_node"
      (message "ResolvedTableScanProto"
        (fMsg _ "parent" headRule **
          fMsg _ "table" ((refRule "TableRefProto" (id := fNum _ "serialization_id")).comp
            (Rule.build (fun (n, i) => if n = Core.workName then refuse (.value "TableRefProto" "name" n "the name of a table") else
                if i = 0 then .ok n else refuse (.value "TableRefProto" "serialization_id" (toString i) "0"))
              (fun n => (n, 0)) (by
                intro ⟨n, i⟩ b h
                dsimp only at h
                split at h
                · cases h
                split at h
                · rename_i hc; cases h; rw [hc]
                · cases h))) **
          fMsg? _ "for_system_time_expr" e ** fNats _ "column_index_list" ** fText _ "alias" **
          fOnly _ "read_as_row_type" (.bool false) ** fOnly _ "name_string" (.str "")))
      timed timed? timed_back,
    arm "resolved_filter_scan_node"
      (message "ResolvedFilterScanProto"
        (fMsg _ "parent" headRule ** fMsg _ "input_scan" s ** fMsg _ "filter_expr" e))
      (fun (h, i, p) => .filter h i p)
      (fun | .filter h i p => some (h, i, p) | _ => none) (fun _ => rfl),
    arm "resolved_project_scan_node"
      (message "ResolvedProjectScanProto"
        (fMsg _ "parent" headRule ** fMsgs _ "expr_list" (computed Expr.type e) **
          fMsg _ "input_scan" s))
      (fun (h, c, i) => .project h c i)
      (fun | .project h c i => some (h, c, i) | _ => none) (fun _ => rfl),
    arm "resolved_join_scan_node"
      (message "ResolvedJoinScanProto"
        (fMsg _ "parent" headRule ** fEnum _ "join_type" ** fMsg _ "left_scan" s **
          fMsg _ "right_scan" s ** fMsg? _ "join_expr" e ** fBool _ "has_using" **
          fOnly _ "is_lateral" (.bool false)))
      (fun (h, k, l, r, o, u, _) => .join h k l r o u)
      (fun | .join h k l r o u => some (h, k, l, r, o, u, ()) | _ => none) (fun _ => rfl),
    arm "resolved_aggregate_scan_base_node"
      (oneArm "AnyResolvedAggregateScanBaseProto" "resolved_aggregate_scan_node"
        (message "ResolvedAggregateScanProto" (fMsg _ "parent"
          ((message "ResolvedAggregateScanBaseProto"
            (fMsg _ "parent" headRule ** fMsg _ "input_scan" s **
              fMsgs _ "group_by_list" (computed Expr.type e) **
              fMsgs _ "aggregate_list" (computedCall Agg.type (aggRule env e)) **
              fMsgs _ "grouping_set_list" (groupingRule 4) **
              fMsgs _ "grouping_call_list" (message "ResolvedGroupingCallProto"
                (fMsg _ "group_by_column" keyRef ** fMsg _ "output_column" colRule)))).comp
            (Rule.check fun (_, i, k, a, g, c) => groupingReasons i.head k a g c)))))
      (fun (h, i, k, a, g, c) => if g.isEmpty && c.isEmpty then readAggregate h i k a else .grouping h i k a g c (groupingBody h i k a g c))
      (fun
        | .aggregate h i k a | .keyed _ (.aggregate h i k a) _ => some (h, i, k, a, [], [])
        | .grouping h i k a g c _ => some (h, i, k, a, g, c)
        | _ => none)
      (by
        intro ⟨h, i, k, a, g, c⟩
        by_cases he : (g.isEmpty && c.isEmpty) = true
        · simp only [he, ↓reduceIte, readAggregate]
          simp only [Bool.and_eq_true, List.isEmpty_iff] at he; rw [he.1, he.2]
          cases k.any (·.1.inexact) <;> rfl
        · simp only [he, Bool.false_eq_true, ↓reduceIte]),
    arm "resolved_analytic_scan_node"
      ((message "ResolvedAnalyticScanProto"
        (fMsg _ "parent" headRule ** fMsg _ "input_scan" s **
          fMsgs _ "function_group_list" (groupRule env e))).comp
        (Rule.check fun (h, i, g) => apartReasons "ResolvedAnalyticScan" "function_group_list" (windowsApart h i.head g)))
      (fun (h, i, g) => readAnalytic h i g)
      (fun | .analytic h i g | .keyed _ (.analytic h i g) _ => some (h, i, g) | _ => none)
      (fun (h, i, g) => by dsimp only [readAnalytic]; cases g.any (!·.inexact.isEmpty) <;> rfl),
    -- `output_column_list` gives the columns by position in every mode; the analyzer has reordered them and filled in NULL already
    armIf "resolved_set_operation_scan_node"
      (message "ResolvedSetOperationScanProto"
        (fMsg _ "parent" headRule ** fEnum _ "op_type" **
          fMsgs _ "input_item_list" (message "ResolvedSetOperationItemProto"
            (fMsg _ "scan" s ** fMsgs _ "output_column_list" colRule)) **
          fEnum _ "column_match_mode" ** fEnum _ "column_propagation_mode"))
      matched
      (fun
        | .setOp ⟨c, o, []⟩ k is | .keyed _ (.setOp ⟨c, o, []⟩ k is) _ => some (⟨c, o, []⟩, k, is, "BY_POSITION", "STRICT")
        | .setOp ⟨c, o, [m, p]⟩ k is | .keyed _ (.setOp ⟨c, o, [m, p]⟩ k is) _ => some (⟨c, o, []⟩, k, is, m, p)
        | _ => none)
      (by
        rintro ⟨⟨c, o, n⟩, k, is, m, p⟩ b hb
        simp only [matched] at hb
        split at hb
        · cases hb
        · rename_i hn
          obtain rfl : n = [] := by simpa using hn
          split at hb
          · cases hb
          by_cases e : (m, p) = ("BY_POSITION", "STRICT")
          · cases e; cases hb
            rcases readSetOp_eq ⟨c, o, []⟩ k is with e | ⟨b, e⟩ <;> simp only [↓reduceIte, e]
          · rw [ite_eq_right e] at hb; cases hb
            rcases readSetOp_eq ⟨c, o, [m, p]⟩ k is with e | ⟨b, e⟩ <;> simp only [e]),
    arm "resolved_array_scan_node"
      (message "ResolvedArrayScanProto"
        (fMsg _ "parent" headRule ** fMsg? _ "input_scan" s ** fMsgs _ "array_expr_list" e **
          fMsgs _ "element_column_list" colRule **
          fMsg? _ "array_offset_column"
            (message "ResolvedColumnHolderProto" (fMsg _ "column" colRule)) **
          fMsg? _ "join_expr" e ** fBool _ "is_outer"))
      (fun (h, i, as, es, o, j, b) => readArray h i as es o j b)
      (fun | .array h i as es o j b | .keyed _ (.array h i as es o j b) _ => some (h, i, as, es, o, j, b) | _ => none)
      (fun (h, i, as, es, o, j, b) => by rcases readArray_eq h i as es o j b with e | ⟨_, e⟩ <;> simp only [e]),
    armIf "resolved_with_scan_node"
      (message "ResolvedWithScanProto"
        (fMsg _ "parent" headRule **
          fMsgs _ "with_entry_list" (message "ResolvedWithEntryProto"
            (fStr _ "with_query_name" ** fMsg _ "with_subquery" s)) **
          fMsg _ "query" s ** fBool _ "recursive"))
      withQueries withQueries? withQueries_back,
    arm "resolved_with_ref_scan_node"
      (message "ResolvedWithRefScanProto" (fMsg _ "parent" headRule ** fStr _ "with_query_name"))
      (fun (h, n) => .withRef h n)
      (fun | .withRef h n => some (h, n) | _ => none) (fun _ => rfl),
    armIf "resolved_recursive_scan_node"
      (message "ResolvedRecursiveScanProto"
        (fMsg _ "parent" headRule ** fEnum _ "op_type" **
          fMsg _ "non_recursive_term" (message "ResolvedSetOperationItemProto"
            (fMsg _ "scan" s ** fMsgs _ "output_column_list" colRule)) **
          fMsg _ "recursive_term" (message "ResolvedSetOperationItemProto"
            (fMsg _ "scan" s ** fMsgs _ "output_column_list" colRule))))
      recursiveOf
      (fun | .recursive h [b] [st] => some (h, "UNION_ALL", b, st) | _ => none)
      (by
        rintro ⟨h, k, b, st⟩ t ht
        simp only [recursiveOf] at ht
        split at ht
        · rename_i e; cases ht; rw [e]
        · cases ht),
    arm "resolved_recursive_ref_scan_node"
      (message "ResolvedRecursiveRefScanProto" (fMsg _ "parent" headRule))
      (fun h => .recursiveRef h) (fun | .recursiveRef h => some h | _ => none) (fun _ => rfl),
    arm "resolved_tvfscan_node"
      (message "ResolvedTVFScanProto"
        (fMsg _ "parent" headRule **
          fMsg _ "tvf" (message "TableValuedFunctionRefProto" (fStr _ "name")) **
          fMsg _ "signature" (message "TVFSignatureProto"
            (fMsgs _ "argument" (keep "TVFArgumentProto"
                ["scalar_argument", "relation_argument", "model_argument"]) **
              fMsg _ "output_schema" (message "TVFRelationProto"
                (fMsgs _ "column" outCol ** fOnly _ "is_value_table" (.bool false))))) **
          fMsgs _ "argument_list" (tvfArg e s) ** fNats _ "column_index_list" ** fText _ "alias" **
          fMsg _ "function_call_signature" sigRule)
        |>.comp (Rule.check fun d => env.call .table d.2.1 d.2.2.2.2.2.2))
      (fun (h, n, (r, o, _), as, is, a, g) => .tvf h n a r o as is g)
      (fun | .tvf h n a r o as is g => some (h, n, (r, o, ()), as, is, a, g) | _ => none)
      (fun _ => rfl),
    arm "resolved_pivot_scan_node"
      ((message "ResolvedPivotScanProto"
        (fMsg _ "parent" headRule ** fMsg _ "input_scan" s ** fMsgs _ "group_by_list" (computed Expr.type e) **
          fMsgs _ "pivot_expr_list" (aggRule env e) ** fMsg _ "for_expr" e ** fMsgs _ "pivot_value_list" (pivotValue env) **
          fMsgs _ "pivot_column_list" (message "ResolvedPivotColumnProto"
            (fMsg _ "column" colRule ** fNum _ "pivot_expr_index" ** fNum _ "pivot_value_index")) **
          fOnly _ "pivot_value_collation" (emptyMsg "ResolvedCollationProto"))).comp
        (Rule.check fun d => pivotReasons d.2.2.2.1 d.2.2.2.2.2.1 d.2.2.2.2.2.2.1 ++
          apartReasons "ResolvedPivotScan" "group_by_list" (pivotApart d.2.1.head d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2.1 d.2.2.2.2.2.2.1)))
      (fun (h, i, k, a, t, vs, cs, _) => readPivot h i k a t vs cs)
      (fun | .pivot h i k a t vs cs | .keyed _ (.pivot h i k a t vs cs) _ => some (h, i, k, a, t, vs, cs, ()) | _ => none)
      (by
        rintro ⟨h, i, k, a, t, vs, cs, ⟨⟩⟩
        rcases readPivot_eq h i k a t vs cs with e | ⟨b, e⟩ <;> simp only [e]),
    arm "resolved_unpivot_scan_node"
      ((message "ResolvedUnpivotScanProto"
        (fMsg _ "parent" headRule ** fMsg _ "input_scan" s ** fMsgs _ "value_column_list" colRule ** fMsg _ "label_column" colRule **
          fMsgs _ "label_list" (unpivotLabel env) **
          fMsgs _ "unpivot_arg_list" (message "ResolvedUnpivotArgProto" (fMsgs _ "column_list" keyRef)) **
          fMsgs _ "projected_input_column_list" (computed Expr.type e) ** fBool _ "include_nulls")).comp
        (Rule.check fun d => unpivotReasons d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2.1))
      (fun (h, i, vs, c, ls, as, ps, n) => .unpivot h i vs c ls as ps n)
      (fun | .unpivot h i vs c ls as ps n => some (h, i, vs, c, ls, as, ps, n) | _ => none) (fun _ => rfl),
    arm "resolved_sample_scan_node"
      (message "ResolvedSampleScanProto"
        (fMsg _ "parent" headRule ** fMsg _ "input_scan" s ** fStr _ "method" ** fMsg _ "size" e ** fEnum _ "unit"))
      (fun (h, i, m, z, u) => .sample h i m z u)
      (fun | .sample h i m z u => some (h, i, m, z, u) | _ => none) (fun _ => rfl),
    arm "resolved_order_by_scan_node"
      (message "ResolvedOrderByScanProto"
        (fMsg _ "parent" headRule ** fMsg _ "input_scan" s ** fMsgs _ "order_by_item_list" orderItem))
      (fun (h, i, o) => .orderBy h i o)
      (fun | .orderBy h i o => some (h, i, o) | _ => none) (fun _ => rfl),
    arm "resolved_limit_offset_scan_node"
      (message "ResolvedLimitOffsetScanProto"
        (fMsg _ "parent" headRule ** fMsg _ "input_scan" s ** fMsg? _ "limit" e **
          fMsg? _ "offset" e))
      (fun (h, i, l, o) => .limit h i l o)
      (fun | .limit h i l o => some (h, i, l, o) | _ => none) (fun _ => rfl)]

/-- A rule that is built when it is first used. It is the rule itself (`delayed_eq`). -/
def delayed {α β : Type} [Erase α] [Erase β] (r : Thunk (Rule α β)) : Rule α β where
  parse a := r.get.parse a
  write b := r.get.write b
  sound := r.get.sound

theorem delayed_eq {α β : Type} [Erase α] [Erase β] (r : Rule α β) : delayed (Thunk.mk fun _ => r) = r := rfl

/-- 意味: 式と走査の規則。数は、入れ子の深さの残り。1 段ごとの規則は、文がその深さに達したときに初めて組み立てる
（結果は変わらない。深さの上限のすべての段を文ごとに組み立てると、読む時間の大半になる）。 -/
@[irreducible] def rules (env : Env) : Nat → Rule Msg Expr × Rule Msg Scan
  | 0 => (tooDeep, tooDeep)
  | n + 1 =>
    let below : Thunk (Rule Msg Expr × Rule Msg Scan) := Thunk.mk fun _ => rules env n
    let e := delayed (Thunk.mk fun _ => below.get.1)
    let s := delayed (Thunk.mk fun _ => below.get.2)
    let inner := inside (reasonsOf env e s)
    (choice "AnyResolvedExprProto" (exprArms env e s) exprTag inner,
      choice "AnyResolvedScanProto" (scanArms env e s) scanTag inner)

/-! ## Statements -/

/-- 意味: 問い合わせ文（`ResolvedQueryStmtProto`）の規則。ほかの種類の文には規則が無い。 -/
@[irreducible] def answerRule (env : Env) : Rule Msg Stmt :=
  let (e, s) := rules env Proto.maxDepth
  message "local_service.AnalyzeResponse" (fMsg _ "resolved_statement"
    (choice "AnyResolvedStatementProto"
      [⟨"resolved_query_stmt_node",
        (message "ResolvedQueryStmtProto"
          (fMsgs _ "output_column_list" (message "ResolvedOutputColumnProto"
              (fStr _ "name" ** fMsg _ "column" colRule)) **
            fOnly _ "is_value_table" (.bool false) ** fMsg _ "query" (s.comp (againScanRule env.varies)))).comp
          (Rule.iso (fun (o, _, q) => (⟨o, q, false⟩ : Stmt)) (fun t => (t.output, (), t.scan))
            fun _ => rfl)⟩]
      (fun _ => "resolved_query_stmt_node") (inside (reasonsOf env e s))))

mutual
/-- 意味: メッセージの中の、どの深さのメッセージについても、`r` の挙げる理由を集める。 -/
def everywhere (r : Msg → Option (List ReadRefusal)) : Msg → List ReadRefusal
  | .mk t fs => (r (.mk t fs)).getD [] ++ everywhereFields r fs
def everywhereFields (r : Msg → Option (List ReadRefusal)) : List (String × List Val) → List ReadRefusal
  | [] => []
  | (_, vs) :: rest => everywhereVals r vs ++ everywhereFields r rest
def everywhereVals (r : Msg → Option (List ReadRefusal)) : List Val → List ReadRefusal
  | [] => []
  | .msg m :: vs => everywhere r m ++ everywhereVals r vs
  | _ :: vs => everywhereVals r vs
end

/-- 意味: 断られた答えの理由に、規則が中を読まなかった所（規則の無い項目の値、先に不整合が見つかった部品の残り）にある式と走査の
理由を加える。どの式と走査も、それだけを取り出して読み直し、同じ理由は 1 度だけ挙げる。読めた答えは変わらない。

例: `TABLESAMPLE` の付いた表を渡す `ML.PREDICT` の呼び出しでは、`TABLESAMPLE` と、契約の無い `ML.PREDICT` の両方を挙げる。 -/
def completed (env : Env) (m : Msg) : V Stmt → V Stmt
  | .ok s => .ok s
  | .error r =>
    let (e, s) := rules env Proto.maxDepth
    .error ⟨r.first, ((r.more ++ everywhere (reasonsOf env e s) m).eraseDups).filter (· ≠ r.first)⟩

theorem completed_ok {env : Env} {m : Msg} {x : V Stmt} {s : Stmt} : completed env m x = .ok s ↔ x = .ok s := by
  cases x <;> simp [completed]

/-- 意味: 解析器の答えを読む。読めなければ、断る理由のすべて。 -/
def read (env : Env) (sql : String) (m : Msg) : V Stmt :=
  withReasons ((constantReasons sql m ++ foldedReasons sql m) ++ (nameReasons env.spelling sql m ++ (timeReasons sql m ++ tableReasons sql m))) (completed env (unplaced m) ((answerRule env).parse (unplaced m)))

/-! ## What a statement delivers, also when it cannot be read -/

/-- The messages of a repeated or single field. -/
def msgsOf (f : String) (m : Msg) : List Msg :=
  ((m.get? f).getD []).filterMap fun | .msg x => some x | _ => none

/-- 意味: 答えが述べる、文の出力の列（名前と型、出力の順）。問い合わせの中に読めない所があっても、
出力の列が読めれば答える。下流の文の解析に使う表の形を、対応範囲とは独立に得るため。値の並びの表
（列名の無い表）と、読めない型の列を持つ文では「なし」。 -/
def outputColumns? (m : Msg) : Option (List (String × Ty)) := do
  let [any] := msgsOf "resolved_statement" (unplaced m) | none
  let [q] := msgsOf "resolved_query_stmt_node" any | none
  guard (q.get? "is_value_table" != some [.bool true])
  (msgsOf "output_column_list" q).mapM fun c => do
    let x ← ((message "ResolvedOutputColumnProto"
      (fStr _ "name" ** fMsg _ "column" colRule)).parse c).toOption
    some (x.1, x.2.type)

/-! ## Nothing is lost -/

section
variable {env : Env} {sql sql' : String} {m m' : Msg} {s : Stmt}

/-- 題名: 読めた答えの中の定数は、どれも、受け入れる書き方をしている

変数:
* `env` — 読み取りが木の外に尋ねること
* `sql` — 解析した文
* `m` — 解析器の答え
* `s` — 読んだ木 -/
theorem read_constants (h : read env sql m = .ok s) : ∀ l ∈ literals m, PermittedConstant sql m l :=
  constants_ok (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (withReasons_ok.1 h).1).1).1

/-- 題名: 読めた答えの中の `STRUCT(…)` の中の定数は、型が書かれているなら、それを変換しうる節のうち STRUCT の型が書かれているどれもが、受け入れる書き方をしている

変数:
* `env` — 読み取りが木の外に尋ねること
* `sql` — 解析した文
* `m` — 解析器の答え
* `s` — 読んだ木 -/
theorem read_struct_constants (h : read env sql m = .ok s) : ∀ l ∈ structLiterals m, StructConstant sql m l :=
  struct_constants_ok (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (withReasons_ok.1 h).1).1).1

/-- 題名: 読めた答えの中のどの定数の値も、モデルが同じ文字を読んだ値と違わないと分かっている

変数:
* `env` — 読み取りが木の外に尋ねること
* `sql` — 解析した文
* `m` — 解析器の答え
* `s` — 読んだ木 -/
theorem read_folded (h : read env sql m = .ok s) : ∀ l ∈ literals m, ValueAgrees sql m l :=
  folded_ok (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (withReasons_ok.1 h).1).1).2

/-- 題名: 読めた答えの中の `STRUCT(…)` の中の、型が書かれた定数では、それを変換しうる節のうち STRUCT の型が書かれているどれもが、解析器と BigQuery が同じに読む形の文字列と数だけを持つ

変数:
* `env` — 読み取りが木の外に尋ねること
* `sql` — 解析した文
* `m` — 解析器の答え
* `s` — 読んだ木 -/
theorem read_struct_folded (h : read env sql m = .ok s) : ∀ l ∈ typedInStruct m, ∀ t ∈ aroundTexts sql m l,
    ∃ s, t = some s ∧ (namesStruct s.toList = true → ∃ ts, atoms s = some ts ∧ allAlike (ownTypes l) ts = true) :=
  struct_folded_ok (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (withReasons_ok.1 h).1).1).2

/-- 題名: 読めた答えの中の、宣言した外部の関数の呼び出しは、どれも宣言したとおりの名前で書かれている

変数:
* `env` — 読み取りが木の外に尋ねること
* `sql` — 解析した文
* `m` — 解析器の答え
* `s` — 読んだ木 -/
theorem read_names (h : read env sql m = .ok s) : ∀ c ∈ callsOf m, Named env.spelling sql m c :=
  names_ok (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (withReasons_ok.1 h).1).2).1

/-- 題名: 読めた答えの中に、過去の版の時点として定数のまま残ったものは、どれも、SQL にタイムゾーンとともに書かれている

したがって、名前の表す時点は、BigQuery が読む時点と同じである。タイムゾーンが無ければ、BigQuery は America/Los_Angeles の時刻として読み、解析器は UTC の時刻として読むので、`Tree.pastExpr` が、先に、文字列とタイムゾーンの呼び出しに直す。

変数:
* `env` — 読み取りが木の外に尋ねること
* `sql` — 解析した文
* `m` — 解析器の答え
* `s` — 読んだ木 -/
theorem read_times (h : read env sql m = .ok s) :
    ∀ l ∈ fixedTimes m, ∃ t, (placeOf l).bind (textAt sql) = some t ∧ textDepends true t = false :=
  times_ok (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (withReasons_ok.1 h).1).2).2).1

/-- 題名: 読めた文が読むどのテーブルの名前も、解析器がその所で見つけたテーブルの名前と、大文字と小文字まで同じに書かれている

変数:
* `env` — 読み取りが木の外に尋ねること
* `sql` — 解析した文
* `m` — 解析器の答え
* `s` — 読んだ木 -/
theorem read_tables (h : read env sql m = .ok s) : ∀ c ∈ tablesOf m, TableNamed sql m c :=
  tables_ok (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (withReasons_ok.1 h).1).2).2).2

/-- 題名: 読めた答えは、文の中での場所、書き方だけを表す印、既定値の項目を除けば、読んだ木から書き戻したものと一致する

**解析器の答えを木に読めたなら、答えにあったことは、場所、書き方だけを表す印、既定値の項目を除いてすべて木にある。**

変数:
* `env` — 読み取りが木の外に尋ねること
* `sql` — 解析した文
* `m` — 解析器の答え
* `s` — 読んだ木 -/
theorem read_written (h : read env sql m = .ok s) : eraseMsg (unplaced m) = (answerRule env).write s := by
  have := (answerRule env).sound _ s (completed_ok.1 (withReasons_ok.1 h).2)
  rwa [Plain.eq s] at this

/-- 題名: 同じ木に読める 2 つの答えの違いは、文の中での場所、書き方だけを表す印、既定値の項目が書かれているかどうかだけである

変数:
* `env` — 読み取りが木の外に尋ねること
* `sql`、`sql'` — 解析した文
* `m`、`m'` — 解析器の答え
* `s` — 読んだ木 -/
theorem read_determines (h : read env sql m = .ok s) (h' : read env sql' m' = .ok s) :
    eraseMsg (unplaced m) = eraseMsg (unplaced m') :=
  (read_written h).trans (read_written h').symm

end

end Flowtract.GoogleSql.Tree
