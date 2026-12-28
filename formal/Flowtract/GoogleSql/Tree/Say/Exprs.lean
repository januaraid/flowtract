import Flowtract.GoogleSql.Tree.Say.Calls

/-!
# Flowtract.GoogleSql.Tree.Say.Exprs — every kind of expression is read as what it says
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)
open Say (node one opt many str int name flag text number numbers any undo)

section
variable {R : List Rewrite}

/-- The kind "function call" has none of the names under which the reader writes other kinds. -/
theorem call_tag {f : Fn} {t : Ty} {as : List Expr} (h : exprTag (.call f t as) = "resolved_function_call_base_node") :
    f.name ≠ castFormatName ∧ f.name ≠ typeLengthName ∧ f.name ≠ typeDigitsName ∧ f.name ≠ jsonFieldName := by
  change (if f.name = castFormatName ∨ f.name = typeLengthName ∨ f.name = typeDigitsName then "resolved_cast_node"
    else if f.name = jsonFieldName then "resolved_get_json_field_node" else "resolved_function_call_base_node") = _ at h
  split at h
  · exact absurd h (by decide)
  · rename_i h1
    split at h
    · exact absurd h (by decide)
    · rename_i h2
      simp only [not_or] at h1
      exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩

/-- The first argument of TO_JSON_STRING, undone. -/
theorem say_jsonArgument (hR : ∀ r, r ∈ R) (a : Expr) (as : List Expr) :
    (match (jsonArgument a :: as : List Expr) with
      | .call g _ [x, _] :: _ => if g = addedFn signedName then undo R .signedZero (Say.expr R x :: (Say.exprs R (jsonArgument a :: as)).tail) else Say.exprs R (jsonArgument a :: as)
      | _ => Say.exprs R (jsonArgument a :: as)) = Say.exprs R (a :: as) := by
  by_cases h : a.isSigned = true ∨ (a.type.sql?.any (·.holdsFloat)) = true ∧ a.signless = false
  · rw [show jsonArgument a = signed a from ite_eq_left h]
    simp [signed, undo_all hR, Say.exprs]
  · rw [show jsonArgument a = a from ite_eq_right h]
    split
    · split
      · rename_i e hg
        exact absurd (.inl (by cases e; simp [Expr.isSigned, hg])) h
      · rfl
    · rfl

theorem say_drawn (hR : ∀ r, r ∈ R) (f : Fn) (t : Ty) (as : List Expr) (h : exprTag (.call f t (drawnArgs f as)) = "resolved_function_call_base_node") :
    Say.expr R (.call f t (drawnArgs f as)) = any "AnyResolvedExprProto" "resolved_function_call_base_node"
      (any "AnyResolvedFunctionCallBaseProto" "resolved_function_call_node" (node "ResolvedFunctionCallProto" (one "parent" (Say.call f t (as.map (Say.expr R)))))) := by
  obtain ⟨h1, h2, h3, h4⟩ := call_tag h
  rw [Say.expr.eq_def]
  refine (ite_eq_right h1).trans ((ite_eq_right h2).trans ((ite_eq_right h3).trans ((ite_eq_right h4).trans ?_)))
  rw [← say_exprs]
  congr 7
  unfold drawnArgs
  split
  · simp [undo_all hR, say_exprs]
  · split
    · cases as with
      | nil => rfl
      | cons a as => exact congrArg (fun as => any "AnyResolvedExprProto" "resolved_function_call_base_node" (any "AnyResolvedFunctionCallBaseProto"
        "resolved_function_call_node" (node "ResolvedFunctionCallProto" (one "parent" (Say.call f t as))))) (say_jsonArgument hR a as)
    · rfl

/-- What the numbers written with a type say. -/
def Say.numbersOf : TypeNumbers → List (String × List Val)
  | (some n, none) => Say.typeLength n
  | (none, some (p, s)) => Say.typeDigits p s
  | (some n, some (p, s)) => Say.typeLength n ++ Say.typeDigits p s
  | (none, none) => []

def Say.numbersOf? : Option TypeNumbers → List (String × List Val)
  | none => []
  | some n => Say.numbersOf n

theorem typeNumbersRule_says : typeNumbersRule.Says fun n => node "TypeParametersProto" (Say.numbersOf n) :=
  (message_says (and_says (fMsg?_says (message_says fInt_says)) (fMsg?_says (message_says (and_says fInt_says (FRule.says_write _)))))).of fun n => by
    rcases n with ⟨_ | n, _ | ⟨p, _ | s⟩⟩ <;> simp [Say.numbersOf, opt, Say.typeLength, Say.typeDigits, one, int, FRule.andThen, fOpt, Rule.opt, vInt]

theorem modifiersRule_says : modifiersRule.Says fun n => node "TypeModifiersProto" (opt "type_parameters" (n.map fun n => node "TypeParametersProto" (Say.numbersOf n))) :=
  iso_says (message_says (and_says (fMsg?_says typeNumbersRule_says) fOnly_says)) fun _ => by simp

/-- The numbers of a cast stand in a message that is absent where there are none. -/
theorem say_modifiers (c : CastData) (b : Expr) (h : castExpr c = .ok b) (d p) :
    (fDef "ResolvedCastProto" "type_modifiers" (emptyMsg "TypeModifiersProto") d p).write
        (.msg (node "TypeModifiersProto" (opt "type_parameters" (c.2.2.2.2.2.map fun n => node "TypeParametersProto" (Say.numbersOf n))))) =
      match Say.numbersOf? c.2.2.2.2.2 with
        | [] => []
        | ns => one "type_modifiers" (node "TypeModifiersProto" (one "type_parameters" (node "TypeParametersProto" ns))) := by
  unfold castExpr at h
  split at h <;> cases h <;> simp [fDef, emptyMsg, node, opt, Say.numbersOf?, Say.numbersOf, one, Say.typeLength, Say.typeDigits, int]

/-- The parts of a cast say the same as the expression that is made of them. -/
theorem say_cast (hR : ∀ r, r ∈ R) (t : Ty) (a : Expr) (safe : Bool) (f z : Option Expr) (n : Option TypeNumbers) (b : Expr) (h : castExpr (t, a, safe, f, z, n) = .ok b) :
    Say.expr R b = Say.cast t (Say.expr R a) safe (f.map (Say.expr R)) (z.map (Say.expr R)) (Say.numbersOf? n) := by
  unfold castExpr at h
  split at h <;> cases h <;> (rename_i heq; cases heq)
  · simp [Say.expr, Say.numbersOf?]
  · simp [writtenCall, Say.expr, undo_all hR, Say.numbersOf?]
  · simp [writtenCall, Say.expr, undo_all hR, Say.numbersOf?]
  · simp [writtenCall, Say.expr, undo_all hR, typeNumber, Say.numbersOf, Say.numbersOf?, show typeLengthName ≠ castFormatName by decide]
  · simp [writtenCall, Say.expr, undo_all hR, typeNumber, Say.numbersOf, Say.numbersOf?, show typeDigitsName ≠ castFormatName by decide, show typeDigitsName ≠ typeLengthName by decide]
  · simp [writtenCall, Say.expr, undo_all hR, typeNumber, Say.numbersOf, Say.numbersOf?, show typeDigitsName ≠ castFormatName by decide, show typeDigitsName ≠ typeLengthName by decide]

variable (hR : ∀ r, r ∈ R) {env : Env} {e : Rule Msg Expr} {s : Rule Msg Scan} (he : e.Says (Say.expr R)) (hs : s.Says (Say.scan R))
include hR he hs

/-- 意味: 式のどの種類も、`Say.expr` の述べるとおりに読む。 -/
theorem exprArms_says {inner} {nd} : (choice "AnyResolvedExprProto" (exprArms env e s) exprTag inner nd).Says (Say.expr R) := by
  refine choice_says fun a ha x b hp htag => ?_
  simp only [exprArms, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨⟨t, l, x, f⟩, rfl, e⟩ := arm_says (literalRule_says env) hp; rw [e, Say.expr]; rfl
  · obtain ⟨⟨c, b⟩, rfl, e⟩ := arm_says columnRef_says hp; rw [e, Say.expr]; rfl
  · obtain ⟨⟨f, t, as⟩, rfl, e⟩ := arm_says (oneArm_says (iso_says (s' := fun c => node "ResolvedFunctionCallProto" (one "parent" (Say.call c.1 c.2.1 (c.2.2.map (Say.expr R)))))
      (message_says (and_says (fMsg_says (callBase_says he)) fOnly_says)) fun _ => by simp)) hp
    rw [e]; exact say_drawn hR f t as htag
  · obtain ⟨⟨t, a, safe, f, z, n⟩, b, hc, rfl, e⟩ := arm_build_says (message_says (and_says (fMsg_says (valueBase_says env)) (and_says (fMsg_says he) (and_says fBool_says
      (and_says (fMsg?_says he) (and_says (fMsg?_says he) (andThen_says (FRule.says_write _) (vMsg_says modifiersRule_says)))))))) hp
    rw [e, say_cast hR t a safe f z n b hc]
    simp only [Say.cast, arm, List.append_assoc]
    have hm := say_modifiers _ _ hc rfl rfl
    dsimp only at hm
    rw [hm]; rfl
  · obtain ⟨⟨t, a, n⟩, rfl, e⟩ := arm_says (message_says (and_says (fMsg_says (valueBase_says env)) (and_says (fMsg_says he) fStr_says))) hp
    rw [e]
    simp [writtenCall, Say.expr, undo_all hR, show jsonFieldName ≠ castFormatName by decide, show jsonFieldName ≠ typeLengthName by decide, show jsonFieldName ≠ typeDigitsName by decide, arm]
  · obtain ⟨⟨t, as⟩, rfl, e⟩ := arm_says (message_says (and_says (fMsg_says (valueBase_says env)) (fMsgs_says he))) hp
    rw [e, Say.expr, say_exprs]; rfl
  · obtain ⟨⟨t, a, i, _⟩, rfl, e⟩ := arm_says (message_says (and_says (fMsg_says (valueBase_says env)) (and_says (fMsg_says he) (and_says fNat_says fOnly_says)))) hp
    rw [e, Say.expr]; simp [arm]
  · obtain ⟨⟨t, vs, a⟩, rfl, e⟩ := arm_says (message_says (and_says (fMsg_says (valueBase_says env)) (and_says (fMsgs_says (computed_says he)) (fMsg_says he)))) hp
    rw [e, Say.expr, say_computeds, undo_all hR]; simp [arm]
  · obtain ⟨⟨t, k, ps, i, _, q⟩, rfl, e⟩ := arm_says (message_says (and_says (fMsg_says (valueBase_says env)) (and_says fEnum_says (and_says (fMsgs_says columnRef_says)
      (and_says (fMsg?_says he) (and_says fOnly_says (fMsg_says hs))))))) hp
    rw [e, Say.expr, say_expr?]; simp [arm]
end

end Flowtract.GoogleSql.Tree
