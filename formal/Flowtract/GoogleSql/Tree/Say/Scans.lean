import Flowtract.GoogleSql.Tree.Say.Exprs

/-!
# Flowtract.GoogleSql.Tree.Say.Scans — every kind of scan is read as what it says
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)
open Say (node one opt many str int name flag text number numbers any undo)

section
variable {R : List Rewrite}

theorem say_arguments (as : List TvfArg) : Say.arguments R as = as.map fun a => match a with
    | .scalar e => Say.argument (some (Say.expr R e)) none none []
    | .relation s cs => Say.argument none (some (Say.scan R s)) none cs
    | .model n i => Say.argument none none (some (n, i)) [] := by
  induction as with
  | nil => simp [Say.arguments]
  | cons a as ih => cases a <;> simp [Say.arguments, ih]

/-- A scan beside which the reader wrote a body says what it says alone, unless it is a table of an earlier version. -/
theorem say_keyed (hR : ∀ r, r ∈ R) (h : Head) (s b : Scan) (hs : ∀ h n a is, s ≠ .table h n a is) : Say.scan R (.keyed h s b) = Say.scan R s := by
  rw [Say.scan]
  · exact undo_all hR _ _
  · intro h n a is _ _ _ _ e _; exact hs h n a is e

variable (hR : ∀ r, r ∈ R) {env : Env} {e : Rule Msg Expr} {s : Rule Msg Scan} (he : e.Says (Say.expr R)) (hs : s.Says (Say.scan R))

theorem unpivotLabel_says : (unpivotLabel env).Says Say.label :=
  build_says (literalRule_says env) fun ⟨t, l, x, f⟩ b h => by cases h; rfl

theorem pivotValue_says : (pivotValue env).Says (Say.expr R) := by
  unfold pivotValue oneArm
  exact choice_says fun a ha x b hp _ => by
    cases List.mem_singleton.1 ha
    obtain ⟨⟨t, l, i, f⟩, hc, hb⟩ := bind_ok.mp hp
    cases hb
    rw [literalRule_says env x _ hc, Say.expr]; rfl

theorem pivotColumn_says : (message "ResolvedPivotColumnProto" (fMsg _ "column" colRule ** fNum _ "pivot_expr_index" ** fNum _ "pivot_value_index")).Says Say.pivotColumn :=
  (message_says (and_says (fMsg_says colRule_says) (and_says fNum_says fNum_says))).of fun _ => by simp [Say.pivotColumn, List.append_assoc]

include hR he hs

omit hR in
theorem tvfArg_says : (tvfArg e s).Says fun a => match a with
    | .scalar e => Say.argument (some (Say.expr R e)) none none []
    | .relation s cs => Say.argument none (some (Say.scan R s)) none cs
    | .model n i => Say.argument none none (some (n, i)) [] :=
  build_says (message_says (and_says (fMsg?_says he) (and_says (fMsg?_says hs) (and_says (fMsg?_says (message_says (fMsg_says (build_says (s' := fun m : String × Int =>
      node "ModelRefProto" (str "name" m.1 ++ int "serialization_id" m.2 ++ str "full_name" m.1))
      (message_says (and_says fStr_says (and_says fInt_says fStr_says))) fun ⟨n, i, f⟩ b h => by
        dsimp only at h
        split at h
        · rename_i hc; cases h; simp [hc]
        · cases h)))) (and_says (fMsgs_says colRule_says) fOnly_says))))) fun d a h => by
    unfold tvfArgOf at h
    split at h <;> cases h <;> simp [Say.argument, opt, many]

omit hR he in
/-- An input of a set operation or of a recursive query. -/
theorem item_says : (message "ResolvedSetOperationItemProto" (fMsg _ "scan" s ** fMsgs _ "output_column_list" colRule)).Says fun i => Say.item (Say.scan R i.1) i.2 :=
  message_says (and_says (fMsg_says hs) (fMsgs_says colRule_says))

/-- 意味: 走査のどの種類も、`Say.scan` の述べるとおりに読む。 -/
theorem scanArms_says {inner} {nd} : (choice "AnyResolvedScanProto" (scanArms env e s) scanTag inner nd).Says (Say.scan R) := by
  have hp0 := headRule_says
  refine choice_says fun a ha x b hp _ => ?_
  simp only [scanArms, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h, rfl, e⟩ := arm_says (message_says (fMsg_says hp0)) hp; rw [e, Say.scan]; rfl
  · -- a table
    obtain ⟨⟨h, n, t, is, a, _, _⟩, hb, e⟩ := armIf_says (message_says (and_says (fMsg_says hp0) (and_says (fMsg_says (build_says (s' := Say.tableRef)
        (build_says (s' := fun m : String × Int => node "TableRefProto" (str "name" m.1 ++ number "serialization_id" m.2 ++ str "full_name" m.1))
          (message_says (and_says fStr_says (and_says fNum_says fStr_says))) fun ⟨n, i, f⟩ b h => by
            dsimp only at h
            split at h
            · rename_i hc; cases h; simp [hc]
            · cases h) fun ⟨n, i⟩ b h => by
          dsimp only at h
          split at h
          · cases h
          split at h
          · rename_i hc; cases h; simp [hc, Say.tableRef, number]
          · cases h))
        (and_says (fMsg?_says he) (and_says fNats_says (and_says fText_says (and_says fOnly_says fOnly_says))))))) hp
    rw [e]
    cases t with
    | none =>
      unfold timed at hb
      dsimp only at hb
      split at hb
      · cases hb
      split at hb
      · cases hb
      · cases hb; simp [Say.scan, Say.table, armIf]
    | some t =>
      unfold timed at hb
      dsimp only at hb
      split at hb
      · cases hb
      rename_i hn
      split at hb
      · cases hb
        rw [say_keyed hR _ _ _ (by intro _ _ _ _ h; cases h), writtenVersion, Say.scan, undo_all hR, Classical.not_not.1 hn]
        simp [Say.table, armIf]
      · cases hb
  · obtain ⟨⟨h, i, p⟩, rfl, e⟩ := arm_says (message_says (and_says (fMsg_says hp0) (and_says (fMsg_says hs) (fMsg_says he)))) hp
    rw [e, Say.scan]; simp [arm]
  · obtain ⟨⟨h, c, i⟩, rfl, e⟩ := arm_says (message_says (and_says (fMsg_says hp0) (and_says (fMsgs_says (computed_says he)) (fMsg_says hs)))) hp
    rw [e, Say.scan]; simp [arm, say_computeds]
  · obtain ⟨⟨h, k, l, r, o, u, _⟩, rfl, e⟩ := arm_says (message_says (and_says (fMsg_says hp0) (and_says fEnum_says (and_says (fMsg_says hs) (and_says (fMsg_says hs)
      (and_says (fMsg?_says he) (and_says fBool_says fOnly_says))))))) hp
    rw [e, Say.scan]; simp [arm, say_expr?]
  · -- grouping
    obtain ⟨⟨h, i, k, a, g, c⟩, rfl, e⟩ := arm_says (oneArm_says (message_says (fMsg_says (check_says (message_says (and_says (fMsg_says hp0) (and_says (fMsg_says hs)
      (and_says (fMsgs_says (computed_says he)) (and_says (fMsgs_says (computedCall_says (aggRule_says hR he))) (and_says (fMsgs_says (groupingRule_says 4))
        (fMsgs_says (message_says (and_says (fMsg_says keyRef_says) (fMsg_says colRule_says)))))))))))))) hp
    rw [e]
    dsimp only
    split
    · rename_i hg
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hg
      rw [hg.1, hg.2]
      have : Say.scan R (readAggregate h i k a) = Say.scan R (.aggregate h i k a) := by
        unfold readAggregate
        split
        · exact say_keyed hR _ _ _ (by intro _ _ _ _ h; cases h)
        · rfl
      rw [this, Say.scan]
      simp [arm, say_computeds, say_aggs, many]
    · rw [Say.scan, undo_all hR]
      simp [arm, say_computeds, say_aggs, say_groupings]
  · obtain ⟨⟨h, i, g⟩, rfl, e⟩ := arm_says (check_says (message_says (and_says (fMsg_says hp0) (and_says (fMsg_says hs) (fMsgs_says (groupRule_says hR he)))))) hp
    have : Say.scan R (readAnalytic h i g) = Say.scan R (.analytic h i g) := by
      unfold readAnalytic
      split
      · exact say_keyed hR _ _ _ (by intro _ _ _ _ h; cases h)
      · rfl
    rw [e]; dsimp only; rw [this, Say.scan]; simp [arm, say_groups]
  · -- a set operation
    obtain ⟨⟨⟨c, o, n⟩, k, is, m, p⟩, hb, e⟩ := armIf_says (message_says (and_says (fMsg_says hp0) (and_says fEnum_says (and_says (fMsgs_says (item_says hs))
      (and_says fEnum_says fEnum_says))))) hp
    rw [e]
    have hk : ∀ h : Head, Say.scan R (readSetOp h k is) = Say.scan R (.setOp h k is) := fun h => by
      rcases readSetOp_eq h k is with e | ⟨b, e⟩
      · rw [e]
      · rw [e]; exact say_keyed hR _ _ _ (by intro _ _ _ _ h; cases h)
    simp only [matched] at hb
    split at hb
    · cases hb
    · rename_i hn
      obtain rfl : n = [] := by simpa using hn
      split at hb <;> cases hb
      rw [hk, Say.scan, Say.setOperation, say_items]
      by_cases h : (m, p) = ("BY_POSITION", "STRICT")
      · cases h; simp [armIf]
      · rw [ite_eq_right h]; simp [armIf, undo_all hR]
  · obtain ⟨⟨h, i, as, es, o, j, b⟩, rfl, e⟩ := arm_says (message_says (and_says (fMsg_says hp0) (and_says (fMsg?_says hs) (and_says (fMsgs_says he)
      (and_says (fMsgs_says colRule_says) (and_says (fMsg?_says (message_says (fMsg_says colRule_says))) (and_says (fMsg?_says he) fBool_says))))))) hp
    have : Say.scan R (readArray h i as es o j b) = Say.scan R (.array h i as es o j b) := by
      rcases readArray_eq h i as es o j b with e | ⟨b, e⟩
      · rw [e]
      · rw [e]; exact say_keyed hR _ _ _ (by intro _ _ _ _ h; cases h)
    rw [e]; dsimp only; rw [this, Say.scan]; simp [arm, say_scan?, say_exprs, say_expr?]
  · obtain ⟨⟨⟨c, o, n⟩, es, q, r⟩, hb, e⟩ := armIf_says (message_says (and_says (fMsg_says hp0) (and_says (fMsgs_says (message_says (and_says fStr_says (fMsg_says hs))))
      (and_says (fMsg_says hs) fBool_says)))) hp
    rw [e]
    simp only [withQueries] at hb
    split at hb
    · cases hb
    · rename_i hn
      obtain rfl : n = [] := by simpa using hn
      cases hb
      cases r <;> simp [Say.scan, armIf, undo_all hR, hR, say_entries]
  · obtain ⟨⟨h, n⟩, rfl, e⟩ := arm_says (message_says (and_says (fMsg_says hp0) fStr_says)) hp; rw [e, Say.scan]; rfl
  · obtain ⟨⟨h, k, ⟨b, bs⟩, ⟨t, ts⟩⟩, hb, e⟩ := armIf_says (message_says (and_says (fMsg_says hp0) (and_says fEnum_says (and_says (fMsg_says (item_says hs))
      (fMsg_says (item_says hs)))))) hp
    rw [e]
    simp only [recursiveOf] at hb
    split at hb
    · rename_i hk; cases hb; rw [Say.scan]; simp [armIf, hk]
    · cases hb
  · obtain ⟨h, rfl, e⟩ := arm_says (message_says (fMsg_says hp0)) hp; rw [e, Say.scan]; rfl
  · obtain ⟨⟨h, n, ⟨r, o, _⟩, as, is, a, g⟩, rfl, e⟩ := arm_says (check_says (message_says (and_says (fMsg_says hp0) (and_says (fMsg_says (message_says fStr_says))
      (and_says (fMsg_says (message_says (and_says (fMsgs_says keep_says) (fMsg_says (message_says (and_says (fMsgs_says outCol_says) fOnly_says))))))
        (and_says (fMsgs_says (tvfArg_says he hs)) (and_says fNats_says (and_says fText_says (fMsg_says sigRule_says))))))))) hp
    rw [e, Say.scan]; simp [arm, say_arguments]
  · obtain ⟨⟨h, i, k, a, t, vs, cs, _⟩, rfl, e⟩ := arm_says (check_says (message_says (and_says (fMsg_says hp0) (and_says (fMsg_says hs) (and_says (fMsgs_says (computed_says he))
      (and_says (fMsgs_says (aggRule_says hR he)) (and_says (fMsg_says he) (and_says (fMsgs_says (pivotValue_says (R := R)))
        (and_says (fMsgs_says pivotColumn_says) fOnly_says))))))))) hp
    have : Say.scan R (readPivot h i k a t vs cs) = Say.scan R (.pivot h i k a t vs cs) := by
      rcases readPivot_eq h i k a t vs cs with e | ⟨b, e⟩
      · rw [e]
      · rw [e]; exact say_keyed hR _ _ _ (by intro _ _ _ _ h; cases h)
    rw [e]; dsimp only; rw [this, Say.scan]; simp [arm, say_computeds, say_calls, say_exprs]
  · obtain ⟨⟨h, i, vs, c, ls, as, ps, n⟩, rfl, e⟩ := arm_says (check_says (message_says (and_says (fMsg_says hp0) (and_says (fMsg_says hs) (and_says (fMsgs_says colRule_says)
      (and_says (fMsg_says colRule_says) (and_says (fMsgs_says unpivotLabel_says) (and_says (fMsgs_says (message_says (fMsgs_says keyRef_says)))
        (and_says (fMsgs_says (computed_says he)) fBool_says))))))))) hp
    rw [e, Say.scan]; simp [arm, say_computeds]
  · obtain ⟨⟨h, i, m, z, u⟩, rfl, e⟩ := arm_says (message_says (and_says (fMsg_says hp0) (and_says (fMsg_says hs) (and_says fStr_says (and_says (fMsg_says he) fEnum_says))))) hp
    rw [e, Say.scan]; simp [arm]
  · obtain ⟨⟨h, i, o⟩, rfl, e⟩ := arm_says (message_says (and_says (fMsg_says hp0) (and_says (fMsg_says hs) (fMsgs_says orderItem_says)))) hp
    rw [e, Say.scan]; simp [arm]
  · obtain ⟨⟨h, i, l, o⟩, rfl, e⟩ := arm_says (message_says (and_says (fMsg_says hp0) (and_says (fMsg_says hs) (and_says (fMsg?_says he) (fMsg?_says he))))) hp
    rw [e, Say.scan]; simp [arm, say_expr?]
end

end Flowtract.GoogleSql.Tree
