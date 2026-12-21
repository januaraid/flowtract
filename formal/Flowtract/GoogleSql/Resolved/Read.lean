import Flowtract.GoogleSql.Resolved.Rule
import Flowtract.GoogleSql.Resolved.Builtins

/-!
# Flowtract.GoogleSql.Resolved.Read — from the analyzer's answer to the typed model

`read` turns the decoded answer of the analyzer (`googlesql.local_service.AnalyzeResponse`,
a `Flowtract.Proto.Msg`: the fields **present on the wire**, by name) into the typed model
`Flowtract.GoogleSql.Resolved.QueryStmt`. It has two steps, and both are definitions of this file:

1. `answerRule.parse` reads the answer by **rules that can be written back**
   (`Flowtract.GoogleSql.Resolved.Rule`). Its result, a `RawStmt`, holds everything that was in the
   accepted answer: the answer is recomputed from it (`answerRule.unparse`,
   `read_written`). A field without a rule, a field with another value than its rule
   states, a field out of the order of the descriptor: the answer is refused.
2. `RawStmt.forget` drops, from what was read, what the typed model has no place for.
   **Its definition is the complete list of what `read` forgets**; `RawStmt.erase` names the
   same components by resetting them.

## What is proved

* `read_written`: an accepted answer is exactly `answerRule.unparse r` for the `r` that was
  read, and the result of `read` is `r.forget`.
* `RawStmt.erase_eq`: erasing the forgotten components of `r` gives a value that is
  computed from `r.forget` alone. So **the result of `read` determines everything of the
  accepted answer except the erased components**.
* `read_determines`: two answers with the same result of `read` are `Ignorable`: they are
  written by the same writer from two values that agree after `erase`. Nothing else can
  differ between them.
* `read_refuses_unwritten`: an answer that is not written by the rules — for example one
  with a field, at any depth, that no rule writes — is refused. `message_fields_allowed`
  says it for one message.
* `builtinName_of_builtin`: the pair of function name and signature number is recovered
  from the registry function it stands for (the table of built-in functions is one-to-one).

## What `read` forgets, and why it cannot change the meaning

Everything `RawStmt.erase` resets, and nothing else:

| Forgotten | Where | Why it does not change the meaning of a statement of the supported range |
|---|---|---|
| Whether a field that has its default value was written or left out | `is_value_table` = `false` (`ResolvedQueryStmtProto`); `is_ordered` = `false`, `node_source` = `""` (`ResolvedScanProto`); `read_as_row_type` = `false`, `name_string` = `""` (`ResolvedTableScanProto`); `serialization_id` = `0` (`TableRefProto`); `is_correlated` = `false` (`ResolvedColumnRefProto`); `has_explicit_type` = `false`, `float_literal_id` = `0`, `preserve_in_literal_remover` = `false` (`ResolvedLiteralProto`); `is_deprecated` = `false` (`FunctionSignatureOptionsProto`) | In protobuf (proto2) a field that is left out is read as its default. Each value here is the default of its field in the descriptor set of the pinned module (compared by hand with that descriptor set; no machine check reads the defaults). Written with the default and left out are the same content for every reader. Any other value is refused. |
| Whether an empty message was written or left out | `type_annotation_map` (`ResolvedExprProto`), `function_call_info` (`ResolvedFunctionCallProto`) | A message without any field says nothing: no annotation, no call information. A message with a field is refused. |
| `alias` of a table scan | `ResolvedTableScanProto` | The text the statement used for the table. The names of a statement are resolved to column ids; nothing in the tree refers to the alias. |
| `uses_operation_collation` | `FunctionSignatureOptionsProto` | It says that the function would take a collation from its arguments. Every argument here is an expression of type BOOL or INT64 without annotation (`type_annotation_map`, `collation_list`), so no collation exists. |
| `table_name` of a column, where the column is defined | the columns of a table scan; the `column` of a computed column | A label. A column of the Resolved AST is identified by its `column_id`; the table a scan reads is `ResolvedTableScanProto.table`, which is kept. Every other occurrence of the column must repeat the label exactly, so it is one piece of information per column. |
| `name` of a computed column | `ResolvedComputedColumnProto.column` | A label, as above. The name of an output column of the statement is `ResolvedOutputColumnProto.name`, which is kept; the name of a table column is kept and compared with the declared schema by the conversion. |
| The parts of a type other than BOOL and INT64 (`array_type`, `struct_type`, …) | the columns of a table scan | A column of such a type has no value in the model: an expression that reads it is refused here, a statement that outputs it is refused by the conversion (`Flowtract.GoogleSql.Resolved.convert`), and the content of such a column cannot change the outcome (`Flowtract.GoogleSql.Resolved.unread_irrelevant`). The name of the kind is kept and compared with the declared schema. |
| The shape of a signature: per argument `cardinality` and `num_occurrences` | `FunctionArgumentTypeProto` of `FunctionSignatureProto.argument` | Kept is the list of argument types the shape stands for, which must be the types of the actual arguments. The shape says how the declared signature of the function was matched; the meaning of the call is the registry's meaning of the function (name and signature number) at these argument types and this result type. |

Whether each reason is right about GoogleSQL is a judgement of people; that the list is
complete is the theorem.

**Not forgotten although not stored literally** (the writer recomputes it, so two accepted
answers cannot differ in it): the description of a column at every place where it occurs
again (it must be the defining occurrence, part by part); `full_name` of a table (must be
written and equal `name`); the type of a literal's value and the result type of a signature
(must be the type of the expression); the type of a computed column (must be the type of
its expression); the column list of a filter scan (must be the column list of its input);
`kind` of a signature argument (must be written, `ARG_KIND_EXPR_FIXED`);
`extra_relation_input_columns_allowed` (must be written, `true` — its default is `false`,
and the analyzer writes `true` for every scalar argument); the name of the function and
the signature number (recovered from the registry function); the error mode.

## The rules, per message type

Fields are read in the order of the descriptor. **C** consumed; **D** default — left out
or written with exactly the stated default; **=** must be written with exactly the stated
value; **I** kept in what was read and forgotten by `forget` (table above). A field that is
not listed is refused, as is every other value of a D or = field.

| Message | Fields |
|---|---|
| `AnalyzeResponse` | `resolved_statement` C. |
| `AnyResolvedStatementProto` | `resolved_query_stmt_node` C. Every other statement kind is refused. |
| `ResolvedQueryStmtProto` | `output_column_list` C (at least one column); `is_value_table` D `false`; `query` C. |
| `ResolvedOutputColumnProto` | `name` C; `column` C — an occurrence of a column of the query's scan. |
| `ResolvedColumnProto` | `column_id` C (not negative); `table_name` C where the column occurs again, I where it is defined; `name` C; `type` C. |
| `TypeProto` | `type_kind` C, the first field, a name that begins with `TYPE_`. For `TYPE_BOOL` and `TYPE_INT64` no other field. For every other kind the other fields are I. |
| `AnyResolvedScanProto` | `resolved_table_scan_node`, `resolved_filter_scan_node`, `resolved_project_scan_node` C. Every other scan kind is refused. |
| `ResolvedScanProto` (the `parent` of each scan) | `column_list` C; `is_ordered` D `false`; `node_source` D `""`. |
| `ResolvedTableScanProto` | `parent` C; `table` C; `column_index_list` C (not negative, as many as `column_list`); `alias` I; `read_as_row_type` D `false`; `name_string` D `""`. |
| `TableRefProto` | `name` C; `serialization_id` D `0`; `full_name` = `name`. |
| `ResolvedFilterScanProto` | `parent` C — its `column_list` must be exactly the column list of its input; `input_scan` C; `filter_expr` C (type BOOL). |
| `ResolvedProjectScanProto` | `parent` C — every column of `column_list` is an occurrence of a computed column of `expr_list` or of a column of the input; `expr_list` C; `input_scan` C. |
| `ResolvedComputedColumnProto` | `column` C (its type must be the type of `expr`; `table_name` and `name` I); `expr` C. |
| `AnyResolvedExprProto` | `resolved_literal_node`, `resolved_column_ref_node`, `resolved_function_call_base_node` C. Every other expression kind is refused. |
| `ResolvedExprProto` (the `parent` of each expression) | `type` C (BOOL or INT64); `type_annotation_map` D a message without fields. |
| `ResolvedLiteralProto` | `parent` C; `value` C; `has_explicit_type` D `false`; `float_literal_id` D `0`; `preserve_in_literal_remover` D `false`. |
| `ValueWithTypeProto` | `type` = the expression's type; `value` C. |
| `ValueProto` | no field: NULL. `int64_value` C for INT64 (in the INT64 range), `bool_value` C for BOOL. |
| `ResolvedColumnRefProto` | `parent` C; `column` C — an occurrence of a column of the scan the expression is evaluated on, of a type with value semantics that is the expression's type; `is_correlated` D `false`. |
| `AnyResolvedFunctionCallBaseProto` | `resolved_function_call_node` C. Aggregate and analytic calls are refused. |
| `ResolvedFunctionCallProto` | `parent` C; `function_call_info` D a message without fields. |
| `ResolvedFunctionCallBaseProto` | `parent` C; `function` C; `signature` C; `argument_list` C; `error_mode` C (`DEFAULT_ERROR_MODE`: an ordinary call; `SAFE_ERROR_MODE`: a `SAFE.` call). |
| `FunctionRefProto` | `name` C. |
| `FunctionSignatureProto` | `argument` C; `return_type` = one REQUIRED occurrence of the call's type; `context_id` C; `options` C. |
| `FunctionSignatureOptionsProto` | `is_deprecated` D `false`; `uses_operation_collation` I. |
| `FunctionArgumentTypeProto` | `kind` = `ARG_KIND_EXPR_FIXED`; `type` C (BOOL or INT64); `num_occurrences` C; `options` C. |
| `FunctionArgumentTypeOptionsProto` | `cardinality` C (`REQUIRED` once, `OPTIONAL` at most once, `REPEATED` any number of times); `extra_relation_input_columns_allowed` = `true`. |

## One column, one description

A `ResolvedColumnProto` repeats, at every place where a column occurs, its id, its name,
the name of its table and its type. A column is **defined** in the column list of a table
scan or as the `column` of a computed column. Every other occurrence — a column reference
in an expression, a column of the `column_list` of a filter or project scan, the `column`
of an output column — is read by the rule `occurrence`: the columns in scope are searched
for the first one with the same id, and the occurrence must be exactly that column, in all
four parts (the parts of its type included); otherwise the answer contradicts itself and is
refused as an inconsistent tree. The result keeps the id only. Two different columns with
the same id in one list are refused by the conversion (`GoogleSql.Resolved.convert`, uniqueness of
ids). The `name` of a `ResolvedOutputColumnProto` is the name the statement gives the
output (an alias); it is not the name of the column and is not compared with it.

## Literals and NULL

The value of a literal is a `ValueProto` inside a `ValueWithTypeProto`. In the descriptor
set of the pinned module every field of `ValueProto` is a member of its one `oneof`, and
the message has no separate marker for NULL: **a `ValueProto` that is present and has no
member set is the NULL of the stated type** — this is how the analyzer writes a typed NULL
literal. A `ValueWithTypeProto` whose `value` field is **absent** is refused as an
inconsistent tree.

## The function of a call

The pair of `function.name` and `signature.context_id` must be in the table of built-in
functions (`Flowtract.GoogleSql.Resolved.builtin?`). The signature of the call is taken from the
analyzer's signature: every argument contributes `num_occurrences` times its type, the
result type is `return_type`. That list must be the types of the actual arguments, and the
result type the type of the call. Finally the function registry must give this function a
usable meaning for exactly this signature (`Registry.core.entry`); otherwise the call is
refused. So `a AND b AND c`, which the analyzer resolves to one call with three arguments,
is refused: the registry defines the binary connective only.

## Refusals

* **outside the supported range** (`RefusalKind.unsupported`): a field outside the tables, a
  D or = field with another value, an unknown statement, scan or expression kind, a type
  without value semantics where a value is needed, a function or signature without a
  registry entry.
* **inconsistent tree** (`RefusalKind.toolFailure`): a required field is missing, a value
  is of another kind than the field's, a message is of another type than its place states,
  a field is not at its place in the order of the descriptor or occurs twice, types that
  must agree disagree, a list has the wrong length, the nesting exceeds the bound.

What is **not** done here, because the conversion does it (`Flowtract.GoogleSql.Resolved.convert`):
the comparison of the columns of a table scan with the declared schema, the uniqueness of
column ids, and the restriction to the accepted shape of scans.

## What is not proved

* That the answer means, in GoogleSQL, what `Flowtract.GoogleSql.Resolved.QueryStmt.sem` says of the
  result: there is no semantics of the message tree. This includes the reasons of the table
  of forgotten components, the choice of the D and = values, and **the fields the
  descriptor declares and no rule names**: such a field must be absent, and what its
  absence (its default) means is part of the same trusted statement.
* That the D values are the defaults of the descriptor set: compared by hand.
* That `read` accepts what the writer writes (`read (answerRule.unparse r) = .ok r.forget`):
  false in general, because the writer also writes what a check refuses.
-/

namespace Flowtract.GoogleSql.Resolved

open Flowtract.Proto (Msg Val)
open Flowtract.GoogleSql (SqlType Value FnRef Signature Registry FnId)

/-! ## Types -/

/-- The name of a type kind without its prefix (`TYPE_TIMESTAMP` is `TIMESTAMP`); none for
a name that does not begin with `TYPE_`. -/
def stripKind (k : String) : Option String :=
  if "TYPE_".toList.isPrefixOf k.toList then some (String.ofList (k.toList.drop 5)) else none

/-- A kind name that `stripKind` accepts is `TYPE_` followed by the result. -/
theorem stripKind_some {k s : String} (h : stripKind k = some s) : k = "TYPE_" ++ s := by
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

/-- 意味: 解析器の型（`TypeProto`）を読んだもの。型の種類の名前（接頭辞 `TYPE_` を除く）と、
`type_kind` 以外の項目（配列の要素の型など。BOOL と INT64 では必ず空）。

例: INT64 は（`INT64`、空）。`ARRAY<INT64>` は（`ARRAY`、`array_type` の項目）。 -/
structure RawType where
  kind : String
  /-- The fields of the `TypeProto` other than `type_kind`, as they were. -/
  parts : Fields
  deriving DecidableEq

/-- 意味: 読んだ型を、値の意味論が扱う型（BOOL、INT64）か、扱わない型（種類の名前つき）かに分ける。 -/
def RawType.ty (r : RawType) : Ty :=
  if r.kind = "BOOL" then .known .bool
  else if r.kind = "INT64" then .known .int64
  else .noValue r.kind

/-- The `TypeProto` content of a type with value semantics. -/
def RawType.ofSql : SqlType → RawType
  | .bool => ⟨"BOOL", []⟩
  | .int64 => ⟨"INT64", []⟩

def typeT : String := "googlesql.TypeProto"

/-- 意味: 型（`TypeProto`）の規則。先頭の項目が `type_kind` で、その名前が `TYPE_` で始まること。
BOOL と INT64 はほかの項目を持たないこと。ほかの種類では、残りの項目をそのまま持つ。 -/
def tyRule : Rule Msg RawType where
  parse m :=
    match m with
    | .mk t ((n, [.enum k]) :: parts) =>
      if t ≠ typeT then .error (.inconsistent t ("not a " ++ typeT))
      else if n ≠ "type_kind" then
        .error (.inconsistent typeT "type_kind is missing or is not the first field")
      else
        match stripKind k with
        | none => .error (.inconsistent typeT ("the type kind " ++ k ++ " does not begin with TYPE_"))
        | some kind =>
          if kind = "BOOL" ∨ kind = "INT64" then
            match parts with
            | [] => .ok ⟨kind, []⟩
            | (g, _) :: _ => .error (.field typeT g)
          else .ok ⟨kind, parts⟩
    | .mk t _ => .error (.inconsistent t "type_kind is missing or is not one enum value")
  unparse r := .mk typeT (("type_kind", [.enum ("TYPE_" ++ r.kind)]) :: r.parts)
  sound m r h := by
    split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i ht hn _ kind hk
            have hk' := stripKind_some hk
            simp only [ne_eq, Decidable.not_not] at ht hn
            split at h
            · split at h
              · cases Except.ok.inj h; simp [ht, hn, hk']
              · cases h
            · cases Except.ok.inj h; simp [ht, hn, hk']
    · cases h

/-- A type that must have value semantics. -/
def knownTy : Rule RawType SqlType where
  parse r :=
    if r = ⟨"BOOL", []⟩ then .ok .bool
    else if r = ⟨"INT64", []⟩ then .ok .int64
    else .error (.exprType r.kind)
  unparse := RawType.ofSql
  sound r t h := by
    split at h
    · rename_i hr; cases Except.ok.inj h; exact hr
    · split at h
      · rename_i hr; cases Except.ok.inj h; exact hr
      · cases h

/-- 意味: 値の意味論が扱う型（BOOL、INT64）でなければならない型の規則。 -/
def sqlTyRule : Rule Msg SqlType := tyRule.comp knownTy

/-- 意味: ちょうど型 `t` でなければならない型の規則。結果には何も残さない。 -/
def exactTy (t : SqlType) (err : ReadRefusal) : Rule Msg Unit :=
  sqlTyRule.comp (Rule.exact t fun _ => err)

/-! ## Columns -/

/-- 意味: 解析器が述べる列（`ResolvedColumnProto`）。識別番号、テーブルの名前（書かれていれば）、
列の名前、型。

例: 識別番号 3、テーブル `flowtract-fixture.raw.orders`、名前 `amount_cents`、型 INT64。 -/
structure RawCol where
  id : ColId
  table : Option String
  name : String
  type : RawType
  deriving DecidableEq

def colT : String := "googlesql.ResolvedColumnProto"

/-- 意味: 列（`ResolvedColumnProto`）の規則。4 つの項目をすべて読む。 -/
def colRule : Rule Msg RawCol :=
  (message colT ["column_id", "table_name", "name", "type"]
    ((fInt colT "column_id").andThen (iNat colT "column_id") **
      (fOpt colT "table_name").andThen (Rule.opt (vStr colT "table_name")) **
      fStr colT "name" ** fMsg colT "type" tyRule)).comp
    (Rule.iso (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩) (fun c => (c.id, c.table, c.name, c.type))
      (fun _ => rfl))

/-- 意味: 列の一覧 `scope` の中で、識別番号 `id` を持つ最初の列。 -/
def findCol (scope : List RawCol) (id : ColId) : Option RawCol := scope.find? (·.id == id)

/-- The refusal of an occurrence of a column that is not the column in scope with that id,
with exactly that table name, name and type. -/
def strayRef (message : String) (c : RawCol) : ReadRefusal :=
  .inconsistent message
    ("column " ++ c.name ++ " (id " ++ toString c.id ++
      ") is not the column of the input with this id, table name, name and type")

/-- 意味: すでに定義された列が、もう一度現れる場所で、そこに書かれた列を確かめる規則。その列は、
`scope` の中で同じ識別番号を持つ最初の列と、4 つの部分すべてで一致しなければならない（`p` は
追加の検査）。結果には識別番号だけを残す: 残りは `scope` の写しなので、識別番号から書き戻せる。 -/
def inScope (scope : List RawCol) (err : RawCol → ReadRefusal) (p : RawCol → R Unit) :
    Rule RawCol ColId where
  parse c := if findCol scope c.id = some c then p c >>= fun _ => .ok c.id else .error (err c)
  unparse id := (findCol scope id).getD ⟨id, none, "", ⟨"", []⟩⟩
  sound c id h := by
    split at h
    · rename_i hf
      obtain ⟨_, _, h⟩ := bind_ok.mp h
      cases Except.ok.inj h
      simp [hf]
    · cases h

/-- 意味: すでに定義された列が、もう一度現れる場所の規則（`ResolvedColumnProto` を読み、`inScope` で
確かめる）。 -/
def occurrence (scope : List RawCol) (err : RawCol → ReadRefusal) (p : RawCol → R Unit) :
    Rule Msg ColId :=
  colRule.comp (inScope scope err p)

/-! ## Literals -/

def valueT : String := "googlesql.ValueProto"

/-- 意味: 型 `t` の定数の値（`ValueProto`）の規則。項目が無ければ NULL、`int64_value` は INT64 の値
（範囲内）、`bool_value` は BOOL の値。ほかの項目は断る。 -/
def valueRule (t : SqlType) : Rule Msg Value where
  parse m :=
    match m with
    | .mk ty fs =>
      if ty ≠ valueT then .error (.inconsistent ty ("not a " ++ valueT))
      else
        match fs with
        | [] => .ok none
        | [(n, [v])] =>
          if n = "int64_value" then
            match v, t with
            | .int i, .int64 =>
              if GoogleSql.InInt64 i then .ok (some (.int i))
              else .error (.inconsistent valueT "int64_value outside the INT64 range")
            | _, _ => .error (.inconsistent valueT "the value is of another kind than its type")
          else if n = "bool_value" then
            match v, t with
            | .bool b, .bool => .ok (some (.bool b))
            | _, _ => .error (.inconsistent valueT "the value is of another kind than its type")
          else .error (.field valueT n)
        | (n, _) :: _ =>
          if n = "int64_value" ∨ n = "bool_value" then
            .error (.inconsistent valueT "the value is of another kind than its type")
          else .error (.field valueT n)
  unparse v :=
    .mk valueT
      (match v with
        | none => []
        | some (.int i) => [("int64_value", [.int i])]
        | some (.bool b) => [("bool_value", [.bool b])])
  sound m v h := by
    obtain ⟨ty, fs⟩ := m
    simp only at h
    split at h
    · cases h
    · rename_i ht
      simp only [ne_eq, Decidable.not_not] at ht
      split at h
      · cases Except.ok.inj h; simp [ht]
      · split at h
        · rename_i hn
          split at h
          · split at h
            · cases Except.ok.inj h; simp [ht, hn]
            · cases h
          · cases h
        · split at h
          · rename_i hn
            split at h
            · cases Except.ok.inj h; simp [ht, hn]
            · cases h
          · cases h
      · split at h <;> cases h

def valueWithTypeT : String := "googlesql.ValueWithTypeProto"

/-- 意味: 型つきの値（`ValueWithTypeProto`）の規則。型は式の型 `t` でなければならない。 -/
def typedValueRule (t : SqlType) : Rule Msg Value :=
  (message valueWithTypeT ["type", "value"]
    (fMsg valueWithTypeT "type"
        (exactTy t (.inconsistent valueWithTypeT "the type of the value is not the type of the literal")) **
      fMsg valueWithTypeT "value" (valueRule t))).comp
    (Rule.iso (fun x => x.2) (fun v => ((), v)) (fun _ => rfl))

/-! ## Expressions -/

def exprBaseT : String := "googlesql.ResolvedExprProto"

/-- 意味: 式に共通の部分（`ResolvedExprProto`）の規則。式の型と、注釈の項目が（空で）書かれて
いたかどうか。 -/
def exprBaseRule : Rule Msg (SqlType × Bool) :=
  message exprBaseT ["type", "type_annotation_map"]
    (fMsg exprBaseT "type" sqlTyRule **
      fEmptyMsg exprBaseT "type_annotation_map" "googlesql.AnnotationMapProto")

/-- 意味: シグネチャの引数 1 つの形。必ず 1 回（REQUIRED）、あっても 1 回（OPTIONAL、実際に
あったかどうか）、何回でも（REPEATED、実際の回数）。

例: `a AND b` のシグネチャは、REQUIRED の BOOL と、1 回の REPEATED の BOOL。 -/
inductive RawArg where
  | required (t : SqlType)
  | optional (t : SqlType) (present : Bool)
  | repeated (t : SqlType) (n : Nat)
  deriving DecidableEq

/-- 意味: シグネチャの引数 1 つが表す、実際の引数の型の並び。 -/
def RawArg.types : RawArg → List SqlType
  | .required t => [t]
  | .optional t present => if present then [t] else []
  | .repeated t n => List.replicate n t

def argT : String := "googlesql.FunctionArgumentTypeProto"
def argOptionsT : String := "googlesql.FunctionArgumentTypeOptionsProto"
def signatureT : String := "googlesql.FunctionSignatureProto"
def signatureOptionsT : String := "googlesql.FunctionSignatureOptionsProto"

/-- The shape of an argument from its type, number of occurrences and cardinality. -/
def argShape : Rule (Unit × SqlType × Int × String × Unit) RawArg where
  parse x :=
    let t := x.2.1
    let n := x.2.2.1
    let c := x.2.2.2.1
    if c = "REQUIRED" then
      if n = 1 then .ok (.required t)
      else .error (.inconsistent signatureT "a REQUIRED argument does not occur once")
    else if c = "OPTIONAL" then
      if n = 0 then .ok (.optional t false)
      else if n = 1 then .ok (.optional t true)
      else .error (.inconsistent signatureT "an OPTIONAL argument occurs more than once")
    else if c = "REPEATED" then
      if n < 0 then
        .error (.inconsistent signatureT "a REPEATED argument occurs a negative number of times")
      else .ok (.repeated t n.toNat)
    else .error (.value signatureT "cardinality" c "REQUIRED, OPTIONAL, REPEATED")
  unparse a :=
    match a with
    | .required t => ((), t, 1, "REQUIRED", ())
    | .optional t present => ((), t, if present then 1 else 0, "OPTIONAL", ())
    | .repeated t n => ((), t, (n : Int), "REPEATED", ())
  sound x a h := by
    obtain ⟨⟨⟩, t, n, c, ⟨⟩⟩ := x
    simp only at h
    split at h
    · rename_i hc
      split at h
      · rename_i hn; cases Except.ok.inj h; simp [hc, hn]
      · cases h
    · split at h
      · rename_i hc
        split at h
        · rename_i hn; cases Except.ok.inj h; simp [hc, hn]
        · split at h
          · rename_i hn; cases Except.ok.inj h; simp [hc, hn]
          · cases h
      · split at h
        · rename_i hc
          split at h
          · cases h
          · rename_i hn
            cases Except.ok.inj h
            have : ((n.toNat : Nat) : Int) = n := by omega
            simp [hc, this]
        · cases h

/-- 意味: シグネチャの引数または結果 1 つ（`FunctionArgumentTypeProto`）の規則。種類は固定の型
（`ARG_KIND_EXPR_FIXED`）、型は BOOL か INT64。 -/
def argRule : Rule Msg RawArg :=
  (message argT ["kind", "type", "num_occurrences", "options"]
    (fIs argT "kind" (.enum "ARG_KIND_EXPR_FIXED") ** fMsg argT "type" sqlTyRule **
      fInt argT "num_occurrences" **
      fMsg argT "options"
        (message argOptionsT ["cardinality", "extra_relation_input_columns_allowed"]
          (fEnum argOptionsT "cardinality" **
            fIs argOptionsT "extra_relation_input_columns_allowed" (.bool true))))).comp
    argShape

/-- 意味: 結果の型が `t` である呼び出しのシグネチャ（`FunctionSignatureProto`）の規則。引数の形の
並び、シグネチャの番号、`is_deprecated` が書かれていたか、`uses_operation_collation` の値。 -/
def signatureRule (t : SqlType) : Rule Msg (List RawArg × Int × Bool × Option Val) :=
  (message signatureT ["argument", "return_type", "context_id", "options"]
    (fMsgs signatureT "argument" argRule **
      fMsg signatureT "return_type"
        (argRule.comp (Rule.exact (.required t) fun _ =>
          .inconsistent signatureT
            "the result does not occur exactly once, or its type is not the type of the call")) **
      fInt signatureT "context_id" **
      fMsg signatureT "options"
        (message signatureOptionsT ["is_deprecated", "uses_operation_collation"]
          (fDefault signatureOptionsT "is_deprecated" (.bool false) **
            fOpt signatureOptionsT "uses_operation_collation")))).comp
    (Rule.iso (fun x => (x.1, x.2.2.1, x.2.2.2)) (fun y => (y.1, (), y.2.1, y.2.2))
      (fun _ => rfl))

/-- Explicit presence of fields of a literal that only repeat a default. -/
structure LitAux where
  annotation : Bool := false
  explicitType : Bool := false
  floatId : Bool := false
  preserve : Bool := false
  deriving DecidableEq

/-- Explicit presence of fields of a column reference that only repeat a default. -/
structure RefAux where
  annotation : Bool := false
  correlated : Bool := false
  deriving DecidableEq

/-- What a function call carries besides its function, signature and arguments. -/
structure CallAux where
  annotation : Bool := false
  info : Bool := false
  deprecated : Bool := false
  /-- The value of `uses_operation_collation`, if written. -/
  collation : Option Val := none
  deriving DecidableEq

/-- 意味: 読んだ式。型つきモデルの式（`Expr`）と同じ木に、答えにだけある情報（`aux`、シグネチャの
引数の形）を加えたもの。

例: `0 < amount_cents`。 -/
inductive RawExpr where
  | lit (t : SqlType) (v : Value) (aux : LitAux)
  | colRef (c : ColId) (t : SqlType) (aux : RefAux)
  | call (f : FnRef) (t : SqlType) (sig : List RawArg) (args : List RawExpr) (aux : CallAux)

/-- 意味: 読んだ式の型。 -/
def RawExpr.type : RawExpr → SqlType
  | .lit t _ _ => t
  | .colRef _ t _ => t
  | .call _ t _ _ _ => t

def literalT : String := "googlesql.ResolvedLiteralProto"
def columnRefT : String := "googlesql.ResolvedColumnRefProto"
def functionRefT : String := "googlesql.FunctionRefProto"
def callBaseT : String := "googlesql.ResolvedFunctionCallBaseProto"
def callT : String := "googlesql.ResolvedFunctionCallProto"
def anyCallT : String := "googlesql.AnyResolvedFunctionCallBaseProto"
def anyExprT : String := "googlesql.AnyResolvedExprProto"

/-- The rule of a constant (`ResolvedLiteralProto`). `has_explicit_type` must be `false`
(or left out): a literal with `has_explicit_type = true` has no rule and is refused.

**That refusal is what keeps folded casts out of the supported range.** The analyzer folds
an explicit cast of a constant (`CAST('true' AS BOOL)`, `SAFE_CAST('…' AS INT64)`, a chain
of casts through TIMESTAMP or STRING) into one literal of the target type, and the literal
it writes for such a cast carries `has_explicit_type = true`. Among those folded results is
the known wrong one: `SAFE_CAST` of a text with a host-style time zone name (`localtime`
and the like) is folded to NULL without a diagnostic, where BigQuery gives a value. A
folded BOOL or INT64 literal that came from such a cast would be a value of a supported
type whose content depends on time zone data, and nothing else in this reader would see
where it came from. That every literal produced by folding an explicit cast carries
`has_explicit_type = true`, and that no implicit coercion produces a BOOL or INT64 literal
from a time-dependent literal, are properties of the analyzer that are trusted, not proved
(observed for a finite list of statements only).

**Any future rule that accepts `has_explicit_type = true` (for example to support a typed
NULL such as `CAST(NULL AS INT64)`) must first exclude folded casts by another means.**

意味: 定数（`ResolvedLiteralProto`）の規則。`has_explicit_type` は `false`（または省略）でなければ
ならず、`true` の定数には規則が無く、断られる。この拒否が、解析器が畳み込んだ明示的なキャスト
（ホスト依存のタイムゾーン名に対する `SAFE_CAST` が診断なしに NULL になる、既知の誤りを含む）を
対応範囲に入れない仕組みである。畳み込まれたキャストの定数が必ず `has_explicit_type = true` を
持つこと、暗黙の型変換が時刻に依存する定数から BOOL・INT64 の定数を作らないことは、解析器の性質
として信頼しており、証明していない。`true` を受け入れる規則を将来足すときは、先に、畳み込まれた
キャストを別の方法で排除しなければならない。

例: `WHERE CAST('true' AS BOOL)` は、解析器が `has_explicit_type = true` の BOOL の定数に畳み込む
ので、断られる。`WHERE TRUE` の定数は `false` で、読まれる。 -/
def literalRule : Rule Msg ((SqlType × Bool) × Value × Bool × Bool × Bool) :=
  message literalT ["parent", "value", "has_explicit_type", "float_literal_id",
      "preserve_in_literal_remover"]
    ((fMsg literalT "parent" exprBaseRule).seq fun p =>
      fMsg literalT "value" (typedValueRule p.1) **
        fDefault literalT "has_explicit_type" (.bool false) **
        fDefault literalT "float_literal_id" (.int 0) **
        fDefault literalT "preserve_in_literal_remover" (.bool false))

/-- 意味: 式が参照する列を確かめる規則。その列は `scope` の列（同じ識別番号を持つ最初の列と、
4 つの部分すべてで一致）で、値の意味論が扱う型でなければならない。結果は識別番号とその型。 -/
def valueInScope (scope : List RawCol) : Rule RawCol (ColId × SqlType) where
  parse c :=
    if findCol scope c.id = some c then
      match c.type.ty with
      | .noValue k => .error (.noValueRead (c.table.getD "") c.name k)
      | .known s => .ok (c.id, s)
    else .error (strayRef columnRefT c)
  unparse x := (findCol scope x.1).getD ⟨x.1, none, "", ⟨"", []⟩⟩
  sound c x h := by
    split at h
    · rename_i hf
      split at h
      · cases h
      · cases Except.ok.inj h
        simp [hf]
    · cases h

/-- 意味: 列の参照（`ResolvedColumnRefProto`）の規則。参照する列は、式を評価する走査の列
（`scope`）でなければならず、値の意味論が扱う型で、式の型はその列の型でなければならない。結果は、
列の識別番号と型、注釈の項目が書かれていたか、`is_correlated` が書かれていたか。 -/
def columnRefRule (scope : List RawCol) : Rule Msg ((ColId × SqlType) × Bool × Bool) :=
  (message columnRefT ["parent", "column", "is_correlated"]
    (fMsg columnRefT "parent" Rule.same ** fMsg columnRefT "column" colRule **
      fDefault columnRefT "is_correlated" (.bool false))).comp
    ((Rule.iso (fun x => (x.2.1, x.1, x.2.2)) (fun y => (y.2.1, y.1, y.2.2)) (fun _ => rfl)).comp
      (Rule.dep (valueInScope scope) fun cs =>
        Rule.dep
          (exprBaseRule.comp
            (Rule.fstIs cs.2 fun _ =>
              .inconsistent columnRefT "the type of the reference is not the type of the column"))
          fun _ => (Rule.same : Rule Bool Bool)))

/-- What `callRule` reads: the expression base, the name of the function, the signature,
the arguments, the error mode, and whether `function_call_info` was written. -/
abbrev CallData : Type :=
  ((SqlType × Bool) × String × (List RawArg × Int × Bool × Option Val) × List RawExpr × String) ×
    Bool

/-- 意味: 関数の呼び出し（`AnyResolvedFunctionCallBaseProto` の中の `ResolvedFunctionCallProto`）の
規則。引数は規則 `sub` で読む。 -/
def callRule (sub : Rule Msg RawExpr) : Rule Msg CallData :=
  oneArm anyCallT "resolved_function_call_node"
    (message callT ["parent", "function_call_info"]
      (fMsg callT "parent"
          (message callBaseT ["parent", "function", "signature", "argument_list", "error_mode"]
            ((fMsg callBaseT "parent" exprBaseRule).seq fun p =>
              fMsg callBaseT "function" (message functionRefT ["name"] (fStr functionRefT "name")) **
                fMsg callBaseT "signature" (signatureRule p.1) **
                fMsgs callBaseT "argument_list" sub **
                fEnum callBaseT "error_mode")) **
        fEmptyMsg callT "function_call_info" "googlesql.ResolvedFunctionCallInfoProto"))

/-- A text for a signature, for refusal messages. -/
def showSignature (s : Signature) : String :=
  let name : SqlType → String := fun t => match t with
    | .bool => "BOOL"
    | .int64 => "INT64"
  "(" ++ ", ".intercalate (s.params.map name) ++ ") -> " ++ name s.ret

/-- 意味: レジストリの関数から、解析器での名前とシグネチャの番号（組み込み関数の表の逆引き）。 -/
def builtinName (f : FnId) : String × Int :=
  match builtins.find? (·.fn == f) with
  | some b => (b.name, b.contextId)
  | none => ("", 0)

/-- 題名: 組み込み関数の表で（名前、番号）から引いた関数を逆引きすると、元の（名前、番号）に戻る

**組み込み関数の表は、名前と番号の組からレジストリの関数への対応として 1 対 1 である。**
表で関数 `f` に対応する名前と番号の組は、`f` から逆引きできる: 読んだ結果に関数だけを残しても、
答えにあった名前と番号は失われない。

変数:
* `name` — 解析器での関数の名前
* `id` — シグネチャの番号
* `f` — レジストリの関数 -/
theorem builtinName_of_builtin {name : String} {id : Int} {f : FnId}
    (h : builtin? name id = some f) : builtinName f = (name, id) := by
  unfold builtin? at h
  cases hb : builtins.find? (fun b => b.name == name && b.contextId == id) with
  | none => rw [hb] at h; cases h
  | some b =>
    rw [hb] at h
    cases Option.some.inj h
    have hp := List.find?_some hb
    have hm := List.mem_of_find?_eq_some hb
    have key : ∀ b ∈ builtins, builtinName b.fn = (b.name, b.contextId) := by decide
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rw [key b hm, hp.1, hp.2]

/-- 意味: 読んだ呼び出しの部品から、式を作る。エラーモードは 2 つのどちらか、シグネチャの引数の型は
実際の引数の型、名前と番号の組は組み込み関数の表にあり、レジストリがその関数とシグネチャに使える
意味を与えていること。 -/
def callOf (d : CallData) : R RawExpr :=
  let t := d.1.1.1
  let name := d.1.2.1
  let sg := d.1.2.2.1
  let args := d.1.2.2.2.1
  let mode := d.1.2.2.2.2
  let sig : Signature := ⟨sg.1.flatMap RawArg.types, t⟩
  if mode ≠ "DEFAULT_ERROR_MODE" ∧ mode ≠ "SAFE_ERROR_MODE" then
    .error (.value callBaseT "error_mode" mode "DEFAULT_ERROR_MODE, SAFE_ERROR_MODE")
  else if sig.params ≠ args.map RawExpr.type then
    .error (.inconsistent callBaseT
      "the argument types of the signature are not the types of the arguments")
  else
    match builtin? name sg.2.1 with
    | none => .error (.function name sg.2.1 (showSignature sig))
    | some f =>
      let ref : FnRef := ⟨f, mode == "SAFE_ERROR_MODE"⟩
      if (Registry.core.entry ref sig).isSome then
        .ok (.call ref t sg.1 args ⟨d.1.1.2, d.2, sg.2.2.1, sg.2.2.2⟩)
      else .error (.function name sg.2.1 (showSignature sig))

/-- The parts of a call, written back from the expression. -/
def callBack (f : FnRef) (t : SqlType) (sig : List RawArg) (args : List RawExpr) (aux : CallAux) :
    CallData :=
  (((t, aux.annotation), (builtinName f.id).1,
      (sig, (builtinName f.id).2, aux.deprecated, aux.collation), args,
      if f.safe then "SAFE_ERROR_MODE" else "DEFAULT_ERROR_MODE"), aux.info)

/-- A call that `callOf` accepts is a `RawExpr.call`, and its parts are the ones `callBack`
writes from it. -/
theorem callOf_ok {d : CallData} {r : RawExpr} (h : callOf d = .ok r) :
    ∃ f t sig args aux, r = .call f t sig args aux ∧ d = callBack f t sig args aux := by
  obtain ⟨⟨⟨t, an⟩, name, ⟨sg, id, dep, coll⟩, args, mode⟩, info⟩ := d
  simp only [callOf] at h
  split at h
  · cases h
  · rename_i hmode
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i f hf
        split at h
        · cases Except.ok.inj h
          refine ⟨_, _, _, _, _, rfl, ?_⟩
          have hn := builtinName_of_builtin hf
          simp only [callBack, hn]
          have : mode = "DEFAULT_ERROR_MODE" ∨ mode = "SAFE_ERROR_MODE" := by
            by_cases h1 : mode = "DEFAULT_ERROR_MODE"
            · exact .inl h1
            · by_cases h2 : mode = "SAFE_ERROR_MODE"
              · exact .inr h2
              · exact absurd ⟨h1, h2⟩ hmode
          rcases this with rfl | rfl <;> simp
        · cases h

/-- 意味: 式（`AnyResolvedExprProto`）の規則。定数、列の参照、関数の呼び出しのいずれか。`scope` は
式を評価する走査の列、`fuel` は入れ子の深さの残り。 -/
def exprRule (scope : List RawCol) : Nat → Rule Msg RawExpr
  | 0 =>
    { parse m := .error (.inconsistent m.type "nested too deeply")
      unparse _ := .mk "" []
      sound _ _ h := by cases h }
  | fuel + 1 =>
    let sub := exprRule scope fuel
    { parse m :=
        armOf anyExprT m >>= fun a =>
          if a.1 = "resolved_literal_node" then
            literalRule.parse a.2 >>= fun d =>
              .ok (.lit d.1.1 d.2.1 ⟨d.1.2, d.2.2.1, d.2.2.2.1, d.2.2.2.2⟩)
          else if a.1 = "resolved_column_ref_node" then
            (columnRefRule scope).parse a.2 >>= fun d => .ok (.colRef d.1.1 d.1.2 ⟨d.2.1, d.2.2⟩)
          else if a.1 = "resolved_function_call_base_node" then
            (callRule sub).parse a.2 >>= callOf
          else .error (.node anyExprT a.1)
      unparse r :=
        match r with
        | .lit t v aux =>
          wrap anyExprT "resolved_literal_node"
            (literalRule.unparse
              ((t, aux.annotation), v, aux.explicitType, aux.floatId, aux.preserve))
        | .colRef c t aux =>
          wrap anyExprT "resolved_column_ref_node"
            ((columnRefRule scope).unparse ((c, t), aux.annotation, aux.correlated))
        | .call f t sig args aux =>
          wrap anyExprT "resolved_function_call_base_node"
            ((callRule sub).unparse (callBack f t sig args aux))
      sound m r h := by
        obtain ⟨⟨n, x⟩, ha, h⟩ := bind_ok.mp h
        simp only at h
        rw [armOf_ok ha]
        split at h
        · rename_i hn
          obtain ⟨⟨⟨t, an⟩, v, e, f, p⟩, h1, h⟩ := bind_ok.mp h
          cases Except.ok.inj h
          simp only [hn]
          rw [← literalRule.sound _ _ h1]
        · split at h
          · rename_i hn
            obtain ⟨⟨⟨c, t⟩, an, corr⟩, h1, h⟩ := bind_ok.mp h
            cases Except.ok.inj h
            simp only [hn]
            rw [← (columnRefRule scope).sound _ _ h1]
          · split at h
            · rename_i hn
              obtain ⟨d, h1, h⟩ := bind_ok.mp h
              obtain ⟨f, t, sig, args, aux, rfl, rfl⟩ := callOf_ok h
              simp only [hn]
              rw [← (callRule sub).sound _ _ h1]
            · cases h }

/-! ## Scans -/

/-- Explicit presence of fields of a scan that only repeat a default. -/
structure ScanAux where
  ordered : Bool := false
  source : Bool := false
  deriving DecidableEq

/-- What a table scan carries besides its table and columns. -/
structure TableAux where
  ordered : Bool := false
  source : Bool := false
  serializationId : Bool := false
  /-- The value of `alias`, if written. -/
  alias : Option Val := none
  rowType : Bool := false
  nameString : Bool := false
  deriving DecidableEq

/-- 意味: 計算した列について答えが述べること。識別番号、テーブルの名前（書かれていれば）、列の名前。
型は式の型と同じでなければならないので、ここには持たない。 -/
structure CompCol where
  id : ColId
  table : Option String
  name : String
  deriving DecidableEq

/-- The column that a computed column defines, with the type of its expression. -/
def CompCol.col (c : CompCol) (e : RawExpr) : RawCol := ⟨c.id, c.table, c.name, .ofSql e.type⟩

/-- 意味: 読んだ走査。型つきモデルの走査（`Scan`）と同じ木に、答えにだけある情報を加えたもの。 -/
inductive RawScan where
  | table (name : String) (cols : List (RawCol × Nat)) (aux : TableAux)
  | filter (input : RawScan) (pred : RawExpr) (aux : ScanAux)
  | project (input : RawScan) (out : List ColId) (computed : List (RawExpr × CompCol))
      (aux : ScanAux)

/-- 意味: 走査が上に渡す列の一覧（答えの `column_list` に書かれるとおりの列）。 -/
def RawScan.cols : RawScan → List RawCol
  | .table _ cols _ => cols.map (·.1)
  | .filter input _ _ => input.cols
  | .project input out computed _ =>
    out.filterMap (findCol (computed.map (fun x => x.2.col x.1) ++ input.cols))

def scanBaseT : String := "googlesql.ResolvedScanProto"
def tableScanT : String := "googlesql.ResolvedTableScanProto"
def tableRefT : String := "googlesql.TableRefProto"
def filterScanT : String := "googlesql.ResolvedFilterScanProto"
def projectScanT : String := "googlesql.ResolvedProjectScanProto"
def computedT : String := "googlesql.ResolvedComputedColumnProto"
def anyScanT : String := "googlesql.AnyResolvedScanProto"

/-- 意味: 走査に共通の部分（`ResolvedScanProto`）の規則。列の一覧（各列は規則 `col` で読む）と、
`is_ordered`・`node_source` が既定値で書かれていたかどうか。 -/
def scanBaseRule {β : Type} (col : Rule Msg β) : Rule Msg (List β × Bool × Bool) :=
  message scanBaseT ["column_list", "is_ordered", "node_source"]
    (fMsgs scanBaseT "column_list" col ** fDefault scanBaseT "is_ordered" (.bool false) **
      fDefault scanBaseT "node_source" (.str ""))

/-- What `tableRule` reads. -/
abbrev TableData : Type :=
  (List RawCol × Bool × Bool) × (String × Bool × Unit) × List Nat × Option Val × Bool × Bool

/-- 意味: テーブルの走査（`ResolvedTableScanProto`）の規則。 -/
def tableRule : Rule Msg TableData :=
  message tableScanT
    ["parent", "table", "column_index_list", "alias", "read_as_row_type", "name_string"]
    (fMsg tableScanT "parent" (scanBaseRule colRule) **
      fMsg tableScanT "table"
        (message tableRefT ["name", "serialization_id", "full_name"]
          ((fStr tableRefT "name").seq fun name =>
            fDefault tableRefT "serialization_id" (.int 0) **
              fIs tableRefT "full_name" (.str name))) **
      (fMany tableScanT "column_index_list").andThen
        (Rule.list ((vInt tableScanT "column_index_list").comp (iNat tableScanT "a column index"))) **
      fOpt tableScanT "alias" ** fDefault tableScanT "read_as_row_type" (.bool false) **
      fDefault tableScanT "name_string" (.str ""))

/-- The table scan from its parts: as many column indexes as columns. -/
def tableOf (d : TableData) : R RawScan :=
  if d.2.2.1.length ≠ d.1.1.length then
    .error (.inconsistent tableScanT "column_index_list and column_list have different lengths")
  else
    .ok (.table d.2.1.1 (d.1.1.zip d.2.2.1)
      ⟨d.1.2.1, d.1.2.2, d.2.1.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2⟩)

/-- The parts of a table scan, written back. -/
def tableBack (name : String) (cols : List (RawCol × Nat)) (aux : TableAux) : TableData :=
  ((cols.map (·.1), aux.ordered, aux.source), (name, aux.serializationId, ()), cols.map (·.2),
    aux.alias, aux.rowType, aux.nameString)

/-- A table scan that `tableOf` accepts is a `RawScan.table`, and its parts are the ones
`tableBack` writes from it. -/
theorem tableOf_ok {d : TableData} {r : RawScan} (h : tableOf d = .ok r) :
    ∃ name cols aux, r = .table name cols aux ∧ d = tableBack name cols aux := by
  obtain ⟨⟨cols, o, s⟩, ⟨name, sid, ⟨⟩⟩, idx, al, rt, ns⟩ := d
  simp only [tableOf] at h
  split at h
  · cases h
  · rename_i hl
    simp only [ne_eq, Decidable.not_not] at hl
    cases Except.ok.inj h
    refine ⟨_, _, _, rfl, ?_⟩
    simp only [tableBack]
    rw [List.map_fst_zip (by omega), List.map_snd_zip (by omega)]

/-- 意味: 絞り込み（`ResolvedFilterScanProto`）の規則。入力の走査を `sub` で読み、条件の式は入力の
列の上で読み（型は BOOL）、列の一覧は入力の列の一覧とちょうど同じでなければならない。 -/
def filterRule (sub : Rule Msg RawScan) : Rule Msg (RawScan × RawExpr × Bool × Bool) :=
  (message filterScanT ["parent", "input_scan", "filter_expr"]
    (fMsg filterScanT "parent" (scanBaseRule colRule) ** fMsg filterScanT "input_scan" Rule.same **
      fMsg filterScanT "filter_expr" Rule.same)).comp
    ((Rule.iso (fun x => (x.2.1, x.2.2, x.1)) (fun y => (y.2.2, y.1, y.2.1)) (fun _ => rfl)).comp
      (Rule.dep sub fun input =>
        Rule.dep
          ((exprRule input.cols Proto.maxDepth).comp
            (Rule.check fun pred =>
              if pred.type ≠ .bool then
                .error (.inconsistent filterScanT "filter_expr is not of type BOOL")
              else .ok ()))
          fun _ =>
            Rule.fstIs input.cols fun _ =>
              .value filterScanT "column_list"
                "another list than the columns of the input scan"
                "exactly the columns of the input scan"))

/-- 意味: 計算した列（`ResolvedComputedColumnProto`）の規則。式を `scope` の上で読み、列の型は式の
型でなければならない。 -/
def computedRule (scope : List RawCol) : Rule Msg (RawExpr × CompCol) :=
  (message computedT ["column", "expr"]
    (fMsg computedT "column" colRule **
      fMsg computedT "expr" (exprRule scope Proto.maxDepth))).comp
    { parse x :=
        if x.1.type = .ofSql x.2.type then .ok (x.2, ⟨x.1.id, x.1.table, x.1.name⟩)
        else
          .error (.inconsistent computedT
            "the type of the column is not the type of its expression")
      unparse y := (y.2.col y.1, y.1)
      sound x y h := by
        obtain ⟨c, e⟩ := x
        simp only at h
        split at h
        · rename_i ht
          cases Except.ok.inj h
          simp [CompCol.col, ← ht]
        · cases h }

/-- The refusal of a column of the column list of a project scan that is neither the column
of a computed column nor a column of the input. -/
def strayOut (c : RawCol) : ReadRefusal :=
  .inconsistent projectScanT
    ("column " ++ c.name ++ " (id " ++ toString c.id ++
      ") of column_list is neither the column of a computed column nor a column of the input, with this id, table name, name and type")

/-- 意味: 列の選択と計算（`ResolvedProjectScanProto`）の規則。入力の走査を `sub` で読み、計算した
列を入力の列の上で読み、列の一覧の各列は、計算した列か入力の列でなければならない。 -/
def projectRule (sub : Rule Msg RawScan) :
    Rule Msg (RawScan × List (RawExpr × CompCol) × List ColId × Bool × Bool) :=
  (message projectScanT ["parent", "expr_list", "input_scan"]
    (fMsg projectScanT "parent" (scanBaseRule colRule) **
      fMsgs projectScanT "expr_list" Rule.same **
      fMsg projectScanT "input_scan" Rule.same)).comp
    ((Rule.iso (fun x => (x.2.2, x.2.1, x.1)) (fun y => (y.2.2, y.2.1, y.1)) (fun _ => rfl)).comp
      (Rule.dep sub fun input =>
        Rule.dep (Rule.list (computedRule input.cols)) fun computed =>
          Rule.dep
            (Rule.list
              (inScope (computed.map (fun x => x.2.col x.1) ++ input.cols) strayOut
                fun _ => .ok ()))
            fun _ => (Rule.same : Rule (Bool × Bool) (Bool × Bool))))

/-- What `filterRule` reads. -/
abbrev FilterData : Type := RawScan × RawExpr × Bool × Bool

/-- What `projectRule` reads. -/
abbrev ProjectData : Type := RawScan × List (RawExpr × CompCol) × List ColId × Bool × Bool

/-- The filter scan from its parts. -/
def filterOf (d : FilterData) : R RawScan := .ok (.filter d.1 d.2.1 ⟨d.2.2.1, d.2.2.2⟩)

/-- The parts of a filter scan, written back. -/
def filterBack (input : RawScan) (pred : RawExpr) (aux : ScanAux) : FilterData :=
  (input, pred, aux.ordered, aux.source)

/-- The parts of a filter scan are the ones `filterBack` writes from it. -/
theorem filterOf_ok {d : FilterData} {r : RawScan} (h : filterOf d = .ok r) :
    ∃ input pred aux, r = .filter input pred aux ∧ d = filterBack input pred aux := by
  obtain ⟨input, pred, o, s⟩ := d
  cases Except.ok.inj h
  exact ⟨_, _, _, rfl, rfl⟩

/-- The project scan from its parts. -/
def projectOf (d : ProjectData) : R RawScan :=
  .ok (.project d.1 d.2.2.1 d.2.1 ⟨d.2.2.2.1, d.2.2.2.2⟩)

/-- The parts of a project scan, written back. -/
def projectBack (input : RawScan) (out : List ColId) (computed : List (RawExpr × CompCol))
    (aux : ScanAux) : ProjectData :=
  (input, computed, out, aux.ordered, aux.source)

/-- The parts of a project scan are the ones `projectBack` writes from it. -/
theorem projectOf_ok {d : ProjectData} {r : RawScan} (h : projectOf d = .ok r) :
    ∃ input out computed aux,
      r = .project input out computed aux ∧ d = projectBack input out computed aux := by
  obtain ⟨input, computed, out, o, s⟩ := d
  cases Except.ok.inj h
  exact ⟨_, _, _, _, rfl, rfl⟩

/-- 意味: 走査（`AnyResolvedScanProto`）の規則。テーブルの走査、絞り込み、列の選択と計算の
いずれか。`fuel` は入れ子の深さの残り。 -/
def scanRule : Nat → Rule Msg RawScan
  | 0 =>
    { parse m := .error (.inconsistent m.type "nested too deeply")
      unparse _ := .mk "" []
      sound _ _ h := by cases h }
  | fuel + 1 =>
    let sub := scanRule fuel
    { parse m :=
        armOf anyScanT m >>= fun a =>
          if a.1 = "resolved_table_scan_node" then tableRule.parse a.2 >>= tableOf
          else if a.1 = "resolved_filter_scan_node" then
            (filterRule sub).parse a.2 >>= filterOf
          else if a.1 = "resolved_project_scan_node" then
            (projectRule sub).parse a.2 >>= projectOf
          else .error (.node anyScanT a.1)
      unparse r :=
        match r with
        | .table name cols aux =>
          wrap anyScanT "resolved_table_scan_node" (tableRule.unparse (tableBack name cols aux))
        | .filter input pred aux =>
          wrap anyScanT "resolved_filter_scan_node"
            ((filterRule sub).unparse (filterBack input pred aux))
        | .project input out computed aux =>
          wrap anyScanT "resolved_project_scan_node"
            ((projectRule sub).unparse (projectBack input out computed aux))
      sound m r h := by
        obtain ⟨⟨n, x⟩, ha, h⟩ := bind_ok.mp h
        simp only at h
        rw [armOf_ok ha]
        split at h
        · rename_i hn
          obtain ⟨d, h1, h⟩ := bind_ok.mp h
          obtain ⟨name, cols, aux, rfl, rfl⟩ := tableOf_ok h
          simp only [hn]
          rw [← tableRule.sound _ _ h1]
        · split at h
          · rename_i hn
            obtain ⟨d, h1, h⟩ := bind_ok.mp h
            obtain ⟨input, pred, aux, rfl, rfl⟩ := filterOf_ok h
            simp only [hn]
            rw [← (filterRule sub).sound _ _ h1]
          · split at h
            · rename_i hn
              obtain ⟨d, h1, h⟩ := bind_ok.mp h
              obtain ⟨input, out, computed, aux, rfl, rfl⟩ := projectOf_ok h
              simp only [hn]
              rw [← (projectRule sub).sound _ _ h1]
            · cases h }

/-! ## The statement -/

/-- 意味: 読んだ問い合わせ文。型つきモデルの文（`QueryStmt`）に、`is_value_table` が既定値で
書かれていたかどうかを加えたもの。 -/
structure RawStmt where
  output : List (String × ColId)
  scan : RawScan
  valueTable : Bool := false

def outputColumnT : String := "googlesql.ResolvedOutputColumnProto"
def queryStmtT : String := "googlesql.ResolvedQueryStmtProto"
def anyStatementT : String := "googlesql.AnyResolvedStatementProto"
def answerT : String := "googlesql.local_service.AnalyzeResponse"

/-- 意味: 出力の列（`ResolvedOutputColumnProto`）の規則。名前と、問い合わせの走査の列。 -/
def outputRule (scope : List RawCol) : Rule Msg (String × ColId) :=
  message outputColumnT ["name", "column"]
    ((fStr outputColumnT "name").seq fun name =>
      fMsg outputColumnT "column"
        (occurrence scope
          (fun _ =>
            .inconsistent outputColumnT
              ("output column " ++ name ++
                " is not the column of the query's scan with this id, table name, name and type"))
          fun _ => .ok ()))

/-- 意味: 問い合わせ文（`ResolvedQueryStmtProto`）の規則。走査を読み、出力の列をその走査の列の上で
読む。出力の列は 1 つ以上。 -/
def stmtRule : Rule Msg RawStmt :=
  (message queryStmtT ["output_column_list", "is_value_table", "query"]
    (fMsgs queryStmtT "output_column_list" Rule.same **
      fDefault queryStmtT "is_value_table" (.bool false) ** fMsg queryStmtT "query" Rule.same)).comp
    ((Rule.iso (fun x => (x.2.2, x.1, x.2.1)) (fun y => (y.2.1, y.2.2, y.1)) (fun _ => rfl)).comp
      ((Rule.dep (scanRule Proto.maxDepth) fun scan =>
          Rule.dep (Rule.list (outputRule scan.cols)) fun _ => (Rule.same : Rule Bool Bool)).comp
        ((Rule.check fun x =>
            if x.2.1.isEmpty then
              .error (.inconsistent queryStmtT
                "output_column_list is empty: a query statement without an output column")
            else .ok ()).comp
          (Rule.iso (fun x => ⟨x.2.1, x.1, x.2.2⟩) (fun s => (s.scan, s.output, s.valueTable))
            (fun _ => rfl)))))

/-- 意味: 解析器の答え（`AnalyzeResponse`）の規則。解析を終えた文が 1 つあり、それが問い合わせ文で
あること。 -/
def answerRule : Rule Msg RawStmt :=
  message answerT ["resolved_statement"]
    (fMsg answerT "resolved_statement" (oneArm anyStatementT "resolved_query_stmt_node" stmtRule))

/-! ## From what was read to the typed model -/

mutual
/-- 意味: 読んだ式から、型つきモデルの式を作る。落とすのは `aux` と、シグネチャの引数の形（引数の
型の並びだけを残す）。 -/
def RawExpr.forget : RawExpr → Expr
  | .lit t v _ => .lit t v
  | .colRef c t _ => .colRef c t
  | .call f t sig args _ => .call f ⟨sig.flatMap RawArg.types, t⟩ (RawExpr.forgetList args)
def RawExpr.forgetList : List RawExpr → List Expr
  | [] => []
  | e :: es => e.forget :: RawExpr.forgetList es
end

/-- 意味: 読んだ走査から、型つきモデルの走査を作る。落とすのは `aux`、テーブルの走査の列の
`table_name` と値の意味論が扱わない型の部品、計算した列の `table_name` と名前。 -/
def RawScan.forget : RawScan → Scan
  | .table name cols _ => .table name (cols.map fun x => ⟨x.1.id, x.2, x.1.name, x.1.type.ty⟩)
  | .filter input pred _ => .filter input.forget pred.forget
  | .project input out computed _ =>
    .project input.forget out (computed.map fun x => (x.2.id, x.1.forget))

/-- 意味: 読んだ文から、型つきモデルの文を作る。 -/
def RawStmt.forget (r : RawStmt) : QueryStmt := ⟨r.output, r.scan.forget⟩

/-- 意味: 解析器の答え（`AnalyzeResponse`）から、解析を終えた問い合わせ文を読む。規則
（`answerRule`）で読み、読んだものから型つきモデルを作る（`RawStmt.forget`）。表に無い項目、
期待と違う値、知らない種類のノード、値の意味論が扱わない型の式、レジストリに無い関数は、理由を
つけて断る。答えが自分自身と食い違うときは、道具の側の失敗として断る。

例: `SELECT order_id FROM t WHERE NOT is_cancelled` の答えは、テーブルの走査の上に絞り込み、
その上に列の選択が載った木と、出力の列（`order_id`）になる。 -/
def read (response : Msg) : R QueryStmt :=
  answerRule.parse response >>= fun r => .ok r.forget

/-! ## What `read` forgets -/

mutual
/-- 意味: 読んだ式から、型つきモデルに残らない情報を消す（既定の値に置き換える）。消すものは
ちょうど次のとおり: 定数・列の参照・呼び出しの `aux`、シグネチャの引数の形（引数の型の並びが同じ
なら、すべて「必ず 1 回」の形に置き換える）。 -/
def RawExpr.erase : RawExpr → RawExpr
  | .lit t v _ => .lit t v {}
  | .colRef c t _ => .colRef c t {}
  | .call f t sig args _ =>
    .call f t ((sig.flatMap RawArg.types).map .required) (RawExpr.eraseList args) {}
def RawExpr.eraseList : List RawExpr → List RawExpr
  | [] => []
  | e :: es => e.erase :: RawExpr.eraseList es
end

/-- 意味: 読んだ走査から、型つきモデルに残らない情報を消す。消すものはちょうど次のとおり: `aux`、
テーブルの走査の各列の `table_name` と型の部品（種類の名前は残す）、計算した列の `table_name` と
名前、そして中の式の、残らない情報。 -/
def RawScan.erase : RawScan → RawScan
  | .table name cols _ =>
    .table name (cols.map fun x => (⟨x.1.id, none, x.1.name, ⟨x.1.type.kind, []⟩⟩, x.2)) {}
  | .filter input pred _ => .filter input.erase pred.erase {}
  | .project input out computed _ =>
    .project input.erase out (computed.map fun x => (x.1.erase, ⟨x.2.id, none, ""⟩)) {}

/-- 意味: 読んだ文から、型つきモデルに残らない情報を消す。 -/
def RawStmt.erase (r : RawStmt) : RawStmt := ⟨r.output, r.scan.erase, false⟩

mutual
/-- 意味: 型つきモデルの式から、残らない情報をすべて既定の値にした「読んだ式」を作る。 -/
def RawExpr.ofExpr : Expr → RawExpr
  | .colRef c t => .colRef c t {}
  | .lit t v => .lit t v {}
  | .call f sig args => .call f sig.ret (sig.params.map .required) (RawExpr.ofExprs args) {}
def RawExpr.ofExprs : List Expr → List RawExpr
  | [] => []
  | e :: es => RawExpr.ofExpr e :: RawExpr.ofExprs es
end

/-- The `TypeProto` content of a type of the typed model, without parts. -/
def RawType.ofTy : Ty → RawType
  | .known t => .ofSql t
  | .noValue k => ⟨k, []⟩

/-- 意味: 型つきモデルの走査から、残らない情報をすべて既定の値にした「読んだ走査」を作る。 -/
def RawScan.ofScan : Scan → RawScan
  | .table name cols =>
    .table name (cols.map fun c => (⟨c.id, none, c.name, .ofTy c.type⟩, c.index)) {}
  | .filter input pred => .filter (RawScan.ofScan input) (RawExpr.ofExpr pred) {}
  | .project input out computed =>
    .project (RawScan.ofScan input) out
      (computed.map fun x => (RawExpr.ofExpr x.2, ⟨x.1, none, ""⟩)) {}

/-- 意味: 型つきモデルの文から、残らない情報をすべて既定の値にした「読んだ文」を作る。 -/
def RawStmt.ofStmt (s : QueryStmt) : RawStmt := ⟨s.output, RawScan.ofScan s.scan, false⟩

mutual
/-- **読んだ式から残らない情報を消したものは、型つきモデルの式だけで決まる。**

変数:
* `e` — 規則で読んだ式 -/
theorem RawExpr.erase_eq : ∀ e : RawExpr, e.erase = RawExpr.ofExpr e.forget
  | .lit _ _ _ => rfl
  | .colRef _ _ _ => rfl
  | .call f t sig args aux => by
    simp only [RawExpr.erase, RawExpr.forget, RawExpr.ofExpr, RawExpr.eraseList_eq args]
/-- `RawExpr.erase_eq` for a list of expressions. -/
theorem RawExpr.eraseList_eq :
    ∀ es : List RawExpr, RawExpr.eraseList es = RawExpr.ofExprs (RawExpr.forgetList es)
  | [] => rfl
  | e :: es => by
    simp only [RawExpr.eraseList, RawExpr.forgetList, RawExpr.ofExprs, RawExpr.erase_eq e,
      RawExpr.eraseList_eq es]
end

/-- The type of the typed model keeps the name of the kind and nothing else. -/
theorem RawType.ofTy_ty (r : RawType) : RawType.ofTy r.ty = ⟨r.kind, []⟩ := by
  unfold RawType.ty
  split
  · rename_i h; simp [RawType.ofTy, RawType.ofSql, h]
  · split
    · rename_i h; simp [RawType.ofTy, RawType.ofSql, h]
    · rfl

/-- **読んだ走査から残らない情報を消したものは、型つきモデルの走査だけで決まる。**

変数:
* `r` — 規則で読んだ走査 -/
theorem RawScan.erase_eq : ∀ r : RawScan, r.erase = RawScan.ofScan r.forget
  | .table name cols aux => by
    simp [RawScan.erase, RawScan.forget, RawScan.ofScan, RawType.ofTy_ty]
  | .filter input pred aux => by
    simp [RawScan.erase, RawScan.forget, RawScan.ofScan, RawScan.erase_eq input,
      RawExpr.erase_eq pred]
  | .project input out computed aux => by
    simp [RawScan.erase, RawScan.forget, RawScan.ofScan, RawScan.erase_eq input,
      RawExpr.erase_eq]

/-- **読んだ文から残らない情報を消したものは、型つきモデルの文だけで決まる。** したがって、型つき
モデルの文が同じなら、読んだ文は、消される情報を除いて同じである。

変数:
* `r` — 規則で読んだ文 -/
theorem RawStmt.erase_eq (r : RawStmt) : r.erase = RawStmt.ofStmt r.forget := by
  simp [RawStmt.erase, RawStmt.ofStmt, RawStmt.forget, RawScan.erase_eq]

/-- 意味: 2 つの答えが、型つきモデルに残らない情報（`RawStmt.erase` が消すもの）だけで違うこと。
どちらも規則が書き戻した答えであり、書き戻す前の「読んだ文」が、消したあとで一致する。

例: テーブルの走査の `alias` だけが違う 2 つの答え。 -/
def Ignorable (m m' : Msg) : Prop :=
  ∃ r r', m = answerRule.unparse r ∧ m' = answerRule.unparse r' ∧ r.erase = r'.erase

/-- 題名: 解析器の答えの読み取りが受け入れた答えは、規則で読んだものを書き戻した答えそのもので、結果はそこから型つきモデルに残らない情報を落としたもの

**`read` が受け入れた答えは、読んだもの `r` から規則が書き戻した答えそのものであり、`read` の
結果は `r` から残らない情報を落としたものである。** 受け入れた答えにあった情報は、すべて `r` の中に
ある。さらに、`r` から残らない情報を消したものは、`read` の結果だけで決まる。

変数:
* `m` — 解析器の答え
* `s` — `read` の結果
* `r` — 規則で読んだ文 -/
theorem read_written {m : Msg} {s : QueryStmt} (h : read m = .ok s) :
    ∃ r, answerRule.parse m = .ok r ∧ m = answerRule.unparse r ∧ r.forget = s ∧
      r.erase = RawStmt.ofStmt s := by
  obtain ⟨r, h1, h2⟩ := bind_ok.mp h
  cases Except.ok.inj h2
  exact ⟨r, h1, answerRule.sound m r h1, rfl, r.erase_eq⟩

/-- 題名: 読み取りの結果が同じ2つの答えは、型つきモデルに残らない情報だけで違う

**`read` の結果が同じ 2 つの答えは、型つきモデルに残らない情報だけで違う。** `read` が落とす
情報は `RawStmt.erase` が消すものがすべてであり、それ以外の違いがあれば、`read` の結果も違うか、
どちらかが断られる。

変数:
* `m`、`m'` — 解析器の答え
* `s` — その両方から `read` が読んだ文 -/
theorem read_determines {m m' : Msg} {s : QueryStmt} (h : read m = .ok s)
    (h' : read m' = .ok s) : Ignorable m m' := by
  obtain ⟨r, _, hm, _, he⟩ := read_written h
  obtain ⟨r', _, hm', _, he'⟩ := read_written h'
  exact ⟨r, r', hm, hm', he.trans he'.symm⟩

/-- 題名: 規則で読んだものを書き戻した形でない答えは、読み取りで必ず断られる

**規則が書き戻す形でない答えは、必ず断られる。** 書き戻す関数は、メッセージの型ごとに、規則が
名前を挙げた項目だけを書く。したがって、どの深さであれ、規則に無い項目を持つ答え、規則が定める
値と違う値を持つ答えは、この形でなく、断られる。

変数:
* `m` — 解析器の答え -/
theorem read_refuses_unwritten {m : Msg} (h : ∀ r, m ≠ answerRule.unparse r) :
    ∃ e, read m = .error e := by
  cases hr : read m with
  | error e => exact ⟨e, rfl⟩
  | ok s =>
    obtain ⟨r, _, hm, _⟩ := read_written hr
    exact absurd hm (h r)

end Flowtract.GoogleSql.Resolved
