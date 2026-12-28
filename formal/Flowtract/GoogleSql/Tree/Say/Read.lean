import Flowtract.GoogleSql.Tree.Say.Again

/-!
# Flowtract.GoogleSql.Tree.Say.Read — what is read is what the answer says

`Say.stmt` states, in the official names of the resolved AST and without a rule of the reader, which message says a tree. Here it is proved that the reader keeps to it:
a query that is read says exactly the answer of the analyzer, at every depth. What is not compared is `leftOut`, a list by name that stands in the statement.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)
open Say (node any one many str)

/-! ## What is not compared -/

namespace Omitted

variable (o : Omitted)

/-- 意味: 項目の名前が、比べない項目の一覧にあること。 -/
def named (f : String) : Bool := o.fields.any (·.1 = f)
/-- 意味: 項目が、文の中での場所を言うものとして一覧にあること。 -/
def isPlace (f : String) : Bool := o.fields.any fun x => x.1 = f && decide (x.2 = .place)

mutual
/-- 意味: 一覧の型のメッセージで、場所のほかに何も言わないこと。 -/
def holds : Msg → Bool
  | .mk t fs => o.holders.any (fun h => "googlesql." ++ h = t) && holdsF fs
def holdsF : List (String × List Val) → Bool
  | [] => true
  | (f, vs) :: rest => (o.isPlace f || (f = "parent" && holdsV vs)) && holdsF rest
def holdsV : List Val → Bool
  | [.msg m] => holds m
  | _ => false
end

mutual
/-- 意味: 名前だけで比べない項目を除いたもの。 -/
def dropFields : Msg → Msg
  | .mk t fs => .mk t (dropFieldsF fs)
def dropFieldsF : List (String × List Val) → List (String × List Val)
  | [] => []
  | (f, vs) :: rest => if o.named f || (f = "parent" && o.holdsV vs) then dropFieldsF rest else (f, dropFieldsV vs) :: dropFieldsF rest
def dropFieldsV : List Val → List Val
  | [] => []
  | .msg m :: vs => .msg (dropFields m) :: dropFieldsV vs
  | v :: vs => v :: dropFieldsV vs
end

mutual
/-- 意味: 一覧にある値をちょうど持つ項目を除いたもの。メッセージの中を先に除いてから比べる。 -/
def dropValues : Msg → Msg
  | .mk t fs => .mk t (dropValuesF t fs)
def dropValuesF (t : String) : List (String × List Val) → List (String × List Val)
  | [] => []
  | (f, vs) :: rest =>
    if o.values.any (fun d => "googlesql." ++ d.1 = t ∧ d.2.1 = f ∧ dropValuesV vs = [d.2.2.1]) then dropValuesF t rest
    else (f, dropValuesV vs) :: dropValuesF t rest
def dropValuesV : List Val → List Val
  | [] => []
  | .msg m :: vs => .msg (dropValues m) :: dropValuesV vs
  | v :: vs => v :: dropValuesV vs
end

/-- 意味: 答えのうち、木と比べるもの。 -/
def compared (m : Msg) : Msg := o.dropValues (o.dropFields m)

end Omitted

/-- 意味: 解析器の答え `m` が、`o` に挙げたものを除いて、問い合わせ文 `s` を言うこと。どの項目が木の何を言うかは、公式の名前だけで `Say.stmt` に書いてある。読み方の規則は
使わない。文をビューとして読むかどうか（`Stmt.asRead`）は、答えの言うことではない。 -/
def Says (o : Omitted) (m : Msg) (s : Stmt) : Prop := o.compared m = Say.stmt o.rewrites s

/-- 意味: 解析器の答えと、読んだ木を比べるときに、比べないもののすべて。名前だけで比べない項目は 4 つ、値が既定値のときだけ比べない項目は 39、読み取りが自分で書く
形は 13 である。 -/
def leftOut : Omitted where
  fields := [("parse_location_range", .place), ("flowtract_syntax", .beside), ("preserve_in_literal_remover", .notation), ("field_expr_is_positional", .notation)]
  holders := ["ResolvedNodeProto", "ResolvedArgumentProto"]
  values :=
    [("ResolvedQueryStmtProto", "is_value_table", .bool false, .descriptorDefault),
     ("ResolvedScanProto", "is_ordered", .bool false, .descriptorDefault),
     ("ResolvedScanProto", "node_source", .str "", .descriptorDefault),
     ("ResolvedTableScanProto", "alias", .str "", .descriptorDefault),
     ("ResolvedTableScanProto", "read_as_row_type", .bool false, .descriptorDefault),
     ("ResolvedTableScanProto", "name_string", .str "", .descriptorDefault),
     ("TableRefProto", "serialization_id", .int 0, .descriptorDefault),
     ("ResolvedJoinScanProto", "has_using", .bool false, .descriptorDefault),
     ("ResolvedJoinScanProto", "is_lateral", .bool false, .descriptorDefault),
     ("ResolvedArrayScanProto", "is_outer", .bool false, .descriptorDefault),
     ("ResolvedWithScanProto", "recursive", .bool false, .descriptorDefault),
     ("ResolvedTVFScanProto", "alias", .str "", .descriptorDefault),
     ("ResolvedPivotColumnProto", "pivot_expr_index", .int 0, .descriptorDefault),
     ("ResolvedPivotColumnProto", "pivot_value_index", .int 0, .descriptorDefault),
     ("ResolvedPivotScanProto", "pivot_value_collation", emptyMsg "ResolvedCollationProto", .emptyMessage),
     ("ResolvedUnpivotScanProto", "include_nulls", .bool false, .descriptorDefault),
     ("ResolvedFunctionArgumentProto", "argument_alias", .str "", .descriptorDefault),
     ("TVFRelationProto", "is_value_table", .bool false, .descriptorDefault),
     ("TVFRelationColumnProto", "is_pseudo_column", .bool false, .descriptorDefault),
     ("TVFRelationColumnProto", "is_passthrough_column", .bool false, .descriptorDefault),
     ("ResolvedColumnProto", "table_name", .str "", .descriptorDefault),
     ("ResolvedColumnProto", "annotation_map", emptyMsg "AnnotationMapProto", .emptyMessage),
     ("ResolvedExprProto", "type_annotation_map", emptyMsg "AnnotationMapProto", .emptyMessage),
     ("ValueWithTypeProto", "annotation_map", emptyMsg "AnnotationMapProto", .emptyMessage),
     ("ResolvedLiteralProto", "has_explicit_type", .bool false, .descriptorDefault),
     ("ResolvedLiteralProto", "float_literal_id", .int 0, .descriptorDefault),
     ("ResolvedLiteralProto", "preserve_in_literal_remover", .bool false, .descriptorDefault),
     ("ResolvedColumnRefProto", "is_correlated", .bool false, .descriptorDefault),
     ("ResolvedFunctionCallProto", "function_call_info", emptyMsg "ResolvedFunctionCallInfoProto", .emptyMessage),
     ("ResolvedAggregateFunctionCallProto", "function_call_info", emptyMsg "ResolvedFunctionCallInfoProto", .emptyMessage),
     ("ResolvedNonScalarFunctionCallBaseProto", "distinct", .bool false, .descriptorDefault),
     ("ResolvedCastProto", "return_null_on_error", .bool false, .descriptorDefault),
     ("ResolvedCastProto", "type_modifiers", emptyMsg "TypeModifiersProto", .emptyMessage),
     ("TypeModifiersProto", "collation", emptyMsg "CollationProto", .emptyMessage),
     ("ResolvedGetStructFieldProto", "field_expr_is_positional", .bool false, .descriptorDefault),
     ("ResolvedOrderByItemProto", "is_descending", .bool false, .descriptorDefault),
     ("ResolvedOrderByItemProto", "collation", emptyMsg "ResolvedCollationProto", .emptyMessage),
     ("ResolvedSubqueryExprProto", "in_collation", emptyMsg "ResolvedCollationProto", .emptyMessage),
     ("FunctionSignatureOptionsProto", "is_deprecated", .bool false, .descriptorDefault)]
  rewrites := [.groupingBody, .scanBody, .withBody, .earlierVersion, .castFormat, .typeNumbers, .jsonField, .maxBy, .strictMode, .newText, .signedZero, .matchNotes,
    .recursiveWord]

/-! ## The reader leaves out just this -/

theorem leftOut_values : leftOut.values.map (fun d => (d.1, d.2.1, d.2.2.1)) = defaults := rfl

theorem leftOut_rewrites : ∀ r, r ∈ leftOut.rewrites := by intro r; cases r <;> decide

theorem leftOut_isPlace (f : String) : leftOut.isPlace f = decide (f = "parse_location_range") := by
  simp [Omitted.isPlace, leftOut, eq_comm]

theorem leftOut_named (f : String) : leftOut.named f = (f = "parse_location_range" || f = syntaxField || notationFields.contains f) := by
  rw [Bool.eq_iff_iff]
  simp [Omitted.named, leftOut, syntaxField, notationFields, @eq_comm _ _ f, or_assoc]
  exact or_congr_right (or_congr_left decide_eq_true_iff.symm)

mutual
theorem holds_eq : ∀ m : Msg, leftOut.holds m = placeOnly m
  | .mk t fs => by
    simp only [Omitted.holds, placeOnly, holdsF_eq fs]
    congr 1
    simp [leftOut, eq_comm]
theorem holdsF_eq : ∀ fs : List (String × List Val), leftOut.holdsF fs = placeOnlyF fs
  | [] => rfl
  | (f, vs) :: rest => by simp only [Omitted.holdsF, placeOnlyF, leftOut_isPlace, holdsV_eq vs, holdsF_eq rest]
theorem holdsV_eq : ∀ vs : List Val, leftOut.holdsV vs = placeOnlyV vs
  | [] => rfl
  | [.msg m] => by simp only [Omitted.holdsV, placeOnlyV, holds_eq m]
  | .msg _ :: _ :: _ => rfl
  | .int _ :: _ | .nat _ :: _ | .bool _ :: _ | .enum _ :: _ | .str _ :: _ | .bytes _ :: _ | .float _ :: _ | .double _ :: _ => rfl
end

mutual
theorem dropFields_eq : ∀ m : Msg, leftOut.dropFields m = unplaced m
  | .mk _ fs => by simp only [Omitted.dropFields, unplaced, dropFieldsF_eq fs]
theorem dropFieldsF_eq : ∀ fs : List (String × List Val), leftOut.dropFieldsF fs = unplacedF fs
  | [] => rfl
  | (f, vs) :: rest => by simp only [Omitted.dropFieldsF, unplacedF, leftOut_named, holdsV_eq, dropFieldsF_eq rest, dropFieldsV_eq vs]
theorem dropFieldsV_eq : ∀ vs : List Val, leftOut.dropFieldsV vs = unplacedV vs
  | [] => rfl
  | .msg m :: vs => by simp only [Omitted.dropFieldsV, unplacedV, dropFields_eq m, dropFieldsV_eq vs]
  | .int _ :: vs | .nat _ :: vs | .bool _ :: vs | .enum _ :: vs | .str _ :: vs | .bytes _ :: vs | .float _ :: vs | .double _ :: vs => by
    simp only [Omitted.dropFieldsV, unplacedV, dropFieldsV_eq vs]
end

/-- No field of a type stands twice in the list. -/
theorem defaults_once : ∀ d ∈ defaults, defaultOf ("googlesql." ++ d.1) d.2.1 = some d.2.2 := by decide +kernel

theorem defaultOf_iff {t f : String} {v : Val} : defaultOf t f = some v ↔ ∃ d ∈ defaults, "googlesql." ++ d.1 = t ∧ d.2.1 = f ∧ d.2.2 = v := by
  unfold defaultOf
  constructor
  · intro h
    obtain ⟨d, hd, e⟩ := Option.map_eq_some_iff.1 h
    have := List.find?_some hd
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨d, List.mem_of_find?_eq_some hd, this.1, this.2, e⟩
  · rintro ⟨d, hd, rfl, rfl, rfl⟩
    exact defaults_once d hd

mutual
theorem dropValues_eq : ∀ m : Msg, leftOut.dropValues m = eraseMsg m
  | .mk t fs => by simp only [Omitted.dropValues, eraseMsg, dropValuesF_eq t fs]
theorem dropValuesF_eq (t : String) : ∀ fs : List (String × List Val), leftOut.dropValuesF t fs = eraseFields t fs
  | [] => rfl
  | (f, vs) :: rest => by
    have h : (leftOut.values.any (fun d => "googlesql." ++ d.1 = t ∧ d.2.1 = f ∧ eraseVals vs = [d.2.2.1])) = true ↔ (defaultOf t f).map ([·]) = some (eraseVals vs) := by
      rw [Option.map_eq_some_iff, List.any_eq_true]
      simp only [defaultOf_iff, decide_eq_true_eq, ← leftOut_values, List.mem_map]
      constructor
      · rintro ⟨d, hd, a, b, c⟩; exact ⟨_, ⟨_, ⟨d, hd, rfl⟩, a, b, rfl⟩, c.symm⟩
      · rintro ⟨v, ⟨_, ⟨d, hd, rfl⟩, a, b, rfl⟩, c⟩; exact ⟨d, hd, a, b, c.symm⟩
    simp only [Omitted.dropValuesF, eraseFields, dropValuesV_eq vs, dropValuesF_eq t rest, h]
theorem dropValuesV_eq : ∀ vs : List Val, leftOut.dropValuesV vs = eraseVals vs
  | [] => rfl
  | .msg m :: vs => by simp only [Omitted.dropValuesV, eraseVals, eraseVal, dropValues_eq m, dropValuesV_eq vs]
  | .int _ :: vs | .nat _ :: vs | .bool _ :: vs | .enum _ :: vs | .str _ :: vs | .bytes _ :: vs | .float _ :: vs | .double _ :: vs => by
    simp only [Omitted.dropValuesV, eraseVals, eraseVal, dropValuesV_eq vs]
end

theorem compared_eq (m : Msg) : leftOut.compared m = eraseMsg (unplaced m) := by rw [Omitted.compared, dropFields_eq, dropValues_eq]

/-! ## Every depth -/

section
variable {R : List Rewrite} (hR : ∀ r, r ∈ R)
include hR

omit hR in
theorem rules_zero (env : Env) : rules env 0 = (tooDeep, tooDeep) := by
  with_unfolding_all rfl

omit hR in
theorem rules_succ (env : Env) (n : Nat) : rules env (n + 1) =
    (choice "AnyResolvedExprProto" (exprArms env (rules env n).1 (rules env n).2) exprTag (inside (reasonsOf env (rules env n).1 (rules env n).2)),
      choice "AnyResolvedScanProto" (scanArms env (rules env n).1 (rules env n).2) scanTag (inside (reasonsOf env (rules env n).1 (rules env n).2))) := by
  with_unfolding_all rfl

/-- 題名: 式と走査は、どの深さの入れ子でも、公式の名前で述べたとおりに読む

変数:
* `R` — もとに戻す書き方。すべてを含む
* `env` — 読み取りが木の外に尋ねること
* `n` — 入れ子の深さの残り -/
theorem rules_says (env : Env) (n : Nat) : (rules env n).1.Says (Say.expr R) ∧ (rules env n).2.Says (Say.scan R) := by
  induction n with
  | zero =>
    have h := rules_zero env
    generalize rules env 0 = r at h ⊢
    subst h
    exact ⟨tooDeep_says, tooDeep_says⟩
  | succ n ih =>
    have h := rules_succ env n
    generalize rules env (n + 1) = r at h ⊢
    subst h
    exact ⟨exprArms_says (nd := by decide) hR ih.1 ih.2, scanArms_says (nd := by decide) hR ih.1 ih.2⟩

theorem againScanRule_says {q : Rule Msg Scan} (hq : q.Says (Say.scan R)) (v : Option (Fn → Bool)) : (q.comp (againScanRule v)).Says (Say.scan R) := by
  cases v with
  | none => exact iso_says (hb := fun _ => rfl) hq fun _ => rfl
  | some _ => exact build_says (hb := fun s _ h => by cases h; exact Scan.original_again s []) hq fun s _ h => by cases h; exact (Scan.say_again hR s []).symm

/-- What a query says, within the answer. -/
theorem answerRule_says (env : Env) : (answerRule env).Says (Say.stmt R) := by
  have hs := (rules_says hR env Proto.maxDepth).2
  unfold answerRule
  generalize rules env Proto.maxDepth = r at hs ⊢
  refine message_says (fMsg_says (choice_says (say := fun s : Stmt => any "AnyResolvedStatementProto" "resolved_query_stmt_node" (node "ResolvedQueryStmtProto"
    (many "output_column_list" (s.output.map fun o => node "ResolvedOutputColumnProto" (str "name" o.1 ++ one "column" (Say.col o.2))) ++ one "query" (Say.scan R s.scan))))
    fun a ha x b hp _ => ?_))
  cases List.mem_singleton.1 ha
  obtain ⟨⟨o, u, q⟩, hc, hb⟩ := bind_ok.mp hp
  cases hb
  rw [message_says (and_says (fMsgs_says (message_says (and_says fStr_says (fMsg_says colRule_says)))) (and_says fOnly_says (fMsg_says (againScanRule_says hR hs _)))) x _ hc, Plain.eq (o, u, q)]
  rfl
end

/-- 題名: 解析器の答えを問い合わせとして読めたなら、答えは、読んだ木を公式の名前で言うものである

**木のどの部分も、公式のノード、項目、列挙の名前で対応を述べた答えの部分から読まれている。読み方の規則が、結合の左と右のような、型の同じ 2 つの項目を取り違えていれば、この定理は成り立たない。**
比べないものは、`leftOut` に名前で挙げたものだけである。

変数:
* `env` — 読み取りが木の外に尋ねること
* `sql` — 解析した文
* `m` — 解析器の答え
* `s` — 読んだ木 -/
theorem read_says {env : Env} {sql : String} {m : Msg} {s : Stmt} (h : read env sql m = .ok s) : Says leftOut m s := by
  have a := answerRule_says leftOut_rewrites env _ s (completed_ok.1 (withReasons_ok.1 h).2)
  rw [Plain.eq s] at a
  exact (compared_eq m).trans a

end Flowtract.GoogleSql.Tree
