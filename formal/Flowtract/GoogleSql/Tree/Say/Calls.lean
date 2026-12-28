import Flowtract.GoogleSql.Tree.Say.Parts

/-!
# Flowtract.GoogleSql.Tree.Say.Calls — the rules for calls say what `Say` states

Scalar, aggregate and analytic calls, under the hypothesis that the rule for the expressions inside does.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)
open Say (node one opt many str int name flag text number numbers any undo)

section
variable {R : List Rewrite}

/-! ## Lists -/

theorem say_exprs (as : List Expr) : Say.exprs R as = as.map (Say.expr R) := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [Say.exprs, ih]; rfl
theorem say_expr? (o : Option Expr) : Say.expr? R o = o.map (Say.expr R) := by cases o <;> simp [Say.expr?]
theorem say_scan? (o : Option Scan) : Say.scan? R o = o.map (Say.scan R) := by cases o <;> simp [Say.scan?]
theorem say_computeds (as : List (Col × Expr)) : Say.computeds R as = as.map fun c => Say.computedOf c.1 (Say.expr R c.2) := by
  induction as with
  | nil => simp [Say.computeds]
  | cons a as ih => obtain ⟨c, a⟩ := a; rw [Say.computeds, ih]; rfl
theorem say_aggs (as : List (Col × Agg)) : Say.aggs R as = as.map fun c => Say.computedCallOf c.1 (Say.agg R c.2) := by
  induction as with
  | nil => simp [Say.aggs]
  | cons a as ih => obtain ⟨c, a⟩ := a; rw [Say.aggs, ih]; rfl
theorem say_calls (as : List Agg) : Say.calls R as = as.map (Say.agg R) := by
  induction as with
  | nil => simp [Say.calls]
  | cons a as ih => rw [Say.calls, ih]; rfl
theorem say_wins (as : List (Col × Win)) : Say.wins R as = as.map fun c => Say.computedCallOf c.1 (Say.win R c.2) := by
  induction as with
  | nil => simp [Say.wins]
  | cons a as ih => obtain ⟨c, a⟩ := a; rw [Say.wins, ih]; rfl
theorem say_groups (gs : List WinGroup) : Say.groups R gs = gs.map (Say.group R) := by
  induction gs with
  | nil => simp [Say.groups]
  | cons g gs ih => rw [Say.groups, ih]; rfl
theorem say_entries (es : List (String × Scan)) :
    Say.entries R es = es.map fun e => node "ResolvedWithEntryProto" (str "with_query_name" e.1 ++ one "with_subquery" (Say.scan R e.2)) := by
  induction es with
  | nil => simp [Say.entries]
  | cons e es ih => obtain ⟨n, s⟩ := e; rw [Say.entries, ih]; rfl
theorem say_items (is : List (Scan × List Col)) : Say.items R is = is.map fun i => Say.item (Say.scan R i.1) i.2 := by
  induction is with
  | nil => simp [Say.items]
  | cons i is ih => obtain ⟨s, cs⟩ := i; rw [Say.items, ih]; rfl

/-! ## Calls -/

variable (hR : ∀ r, r ∈ R) {env : Env} {e : Rule Msg Expr} (he : e.Says (Say.expr R))
include he

theorem callBase_says {k : CallKind} : (callBase env k e).Says fun c => Say.call c.1 c.2.1 (c.2.2.map (Say.expr R)) :=
  build_says (message_says (and_says (fMsg_says (valueBase_says env)) (and_says (fcheck_says (and_says (fMsg_says (message_says fStr_says)) (fMsg_says sigRule_says)))
    (and_says (fMsgs_says he) fEnum_says)))) fun ⟨t, ⟨n, s⟩, args, mode⟩ r h => by
    simp only [callOf] at h
    split at h
    · cases h
    · split at h
      · rename_i hm; cases h; simp [Say.call, hm, List.append_assoc]
      · split at h
        · rename_i hm; cases h; simp [Say.call, hm, List.append_assoc]
        · cases h

theorem nonScalarBase_says {k : CallKind} : (nonScalarBase env k e).Says fun d => Say.nonScalar d.1.1 d.1.2.1 (d.1.2.2.map (Say.expr R)) d.2.1 d.2.2 :=
  check_says ((message_says (and_says (fMsg_says (callBase_says he)) (and_says fBool_says fEnum_says))).of fun _ => by simp [Say.nonScalar, List.append_assoc])

theorem havingRule_says : (havingRule e).Says fun h => node "ResolvedAggregateHavingModifierProto" (name "kind" h.1 ++ one "having_expr" (Say.expr R h.2)) :=
  message_says (and_says fEnum_says (fMsg_says he))

omit he in
theorem nonScalar_says {β : Type} [Erase β] [Plain β] {n : String} {r : Rule Msg β} {s : β → Msg} (hr : r.Says s) :
    (nonScalar n r).Says fun b => Say.nonScalarExpr n (s b) := oneArm_says (oneArm_says (oneArm_says hr))

omit he in
theorem computed_says {β : Type} [Erase β] [Plain β] {type : β → Ty} {r : Rule Msg β} {s : β → Msg} (hr : r.Says s) :
    (computed type r).Says fun c => Say.computedOf c.1 (s c.2) := check_says (message_says (and_says (fMsg_says colRule_says) (fMsg_says hr)))

omit he in
theorem computedCall_says {β : Type} [Erase β] [Plain β] {type : β → Ty} {r : Rule Msg β} {s : β → Msg} (hr : r.Says s) :
    (computedCall type r).Says fun c => Say.computedCallOf c.1 (s c.2) := oneArm_says (oneArm_says (computed_says hr))

omit he in
theorem say_strict : Say.expr R strictMode = Say.strict := by simp [strictMode, Say.expr, Say.strict]

include hR
omit he in
theorem say_written (f : Fn) (t : Ty) (as : List Expr) :
    (if Agg.takesMode f t = true then undo R .strictMode (as.map (Say.expr R) ++ [Say.strict]) else as.map (Say.expr R)) = (Agg.written f t as).map (Say.expr R) := by
  unfold Agg.written
  split <;> simp [undo_all hR, say_strict]

omit he in
/-- An aggregate function call says the call with the arguments, the clause HAVING and the name it was read from. -/
theorem say_agg (f : Fn) (t : Ty) (as : List Expr) (d : Bool) (n : String) (h : Option String) (o : List OrderItem) (l : Option Expr) :
    Say.agg R (.mk f t as d n h o l) =
      let w := Agg.byWritten f (Agg.split as h o).1 (Agg.split as h o).2
      Say.nonScalarExpr "resolved_aggregate_function_call_node" (node "ResolvedAggregateFunctionCallProto"
        (one "parent" (Say.nonScalar w.1 t ((Agg.written w.1 t w.2.1).map (Say.expr R)) d n) ++ many "order_by_item_list" (o.map Say.order) ++
          opt "limit" (l.map (Say.expr R)) ++
          opt "having_modifier" (w.2.2.map fun h => node "ResolvedAggregateHavingModifierProto" (name "kind" h.1 ++ one "having_expr" (Say.expr R h.2))))) := by
  rw [Say.agg, say_exprs, say_expr?]
  unfold Say.aggregate Agg.split Agg.byWritten
  simp only [List.length_map, ← List.map_take]
  generalize as.take (as.length - o.length) = as
  cases h with
  | none => simp only [say_written hR]; split <;> rfl
  | some k =>
    simp only [← List.map_dropLast, List.getLast?_map]
    cases as.getLast? with
    | none => simp only [Option.map_none, say_written hR]; split <;> rfl
    | some y =>
      simp only [Option.map_some, hR, and_true]
      split
      · simp only [← List.map_singleton, ← List.map_append, say_written hR]; rfl
      · simp only [say_written hR]; rfl

theorem aggRule_says : (aggRule env e).Says (Say.agg R) := by
  refine (nonScalar_says (build_says (s' := fun a => match a with
    | .mk f t as d n h o l =>
      let w := Agg.byWritten f (Agg.split as h o).1 (Agg.split as h o).2
      node "ResolvedAggregateFunctionCallProto"
        (one "parent" (Say.nonScalar w.1 t ((Agg.written w.1 t w.2.1).map (Say.expr R)) d n) ++ many "order_by_item_list" (o.map Say.order) ++
          opt "limit" (l.map (Say.expr R)) ++
          opt "having_modifier" (w.2.2.map fun h => node "ResolvedAggregateHavingModifierProto" (name "kind" h.1 ++ one "having_expr" (Say.expr R h.2)))))
    (message_says (and_says (fMsg_says (nonScalarBase_says he)) (and_says (fMsgs_says orderItem_says)
      (and_says (fMsg?_says he) (and_says (fMsg?_says (havingRule_says he)) fOnly_says))))) ?_)).of ?_
  · rintro ⟨⟨⟨f, t, as⟩, d, n⟩, o, l, h, _⟩ b hb
    dsimp only at hb
    split at hb
    · rename_i vs hv
      split at hb
      · rename_i hy
        cases hb
        simp only [Agg.split_join, Agg.byWritten_read hy, Agg.written_values hv, List.append_assoc, List.append_nil]
      · cases hb
    · cases hb
  · rintro ⟨f, t, as, d, n, h, o, l⟩
    exact (say_agg hR f t as d n h o l).symm

omit hR in
theorem boundRule_says : (boundRule e).Says (Say.bound R) :=
  iso_says (message_says (and_says fEnum_says (fMsg?_says he))) fun _ => by simp [Say.bound, Say.boundOf, say_expr?]

theorem winRule_says : (winRule env e).Says (Say.win R) := by
  refine (nonScalar_says (build_says (s' := fun w => match w with
    | .mk f t as d n w => node "ResolvedAnalyticFunctionCallProto" (one "parent" (Say.nonScalar f t ((Agg.written f t as).map (Say.expr R)) d n) ++
        opt "window_frame" (w.map fun w => node "ResolvedWindowFrameProto" (name "frame_unit" w.1 ++ one "start_expr" (Say.bound R w.2.1) ++ one "end_expr" (Say.bound R w.2.2)))))
    (message_says (and_says (fMsg_says (nonScalarBase_says he)) (fMsg?_says (message_says (and_says fEnum_says
      (and_says (fMsg_says (boundRule_says he)) (fMsg_says (boundRule_says he)))))))) ?_)).of ?_
  · rintro ⟨⟨⟨f, t, as⟩, d, n⟩, w⟩ b hb
    dsimp only at hb
    split at hb
    · rename_i vs hv
      cases hb
      simp only [Agg.written_values hv, List.append_assoc]
    · cases hb
  · rintro ⟨f, t, as, d, n, w⟩
    rcases w with _ | ⟨u, a, b⟩ <;> simp only [Say.win, Say.analytic, say_exprs, say_written hR] <;> rfl

theorem groupRule_says : (groupRule env e).Says (Say.group R) :=
  iso_says (message_says (and_says (fMsg?_says (message_says (fMsgs_says columnRef_says))) (and_says (fMsg?_says (message_says (fMsgs_says orderItem_says)))
    (fMsgs_says (computedCall_says (winRule_says hR he)))))) fun _ => by simp [Say.group, say_wins, List.append_assoc]
end

end Flowtract.GoogleSql.Tree
