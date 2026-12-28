import Flowtract.GoogleSql.Tree.Say.Scans

/-!
# Flowtract.GoogleSql.Tree.Say.Again — a join whose items are computed anew says the same

`Scan.again` puts another body beside some joins (`Tree.AgainPass`). The join itself stands beside it as it was read, so the tree says what it said before.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)
open Say (node one opt many str int name flag text number numbers any undo)

section
variable {R : List Rewrite}

/-- What a call looks at in an argument: what it says; for a cast what is cast, and whether it is SAFE; for a constant its value; for a call with two arguments
the function and what the first one says. -/
def Say.View := Msg × Option (Msg × Bool) × Option Lit × Option (Fn × Msg)

def Say.view (R : List Rewrite) (a : Expr) : Say.View :=
  (Say.expr R a, (match a with | .cast _ x b => some (Say.expr R x, b) | _ => none), (match a with | .lit _ l _ _ => some l | _ => none),
    match a with | .call g _ [x, _] => some (g, Say.expr R x) | _ => none)

/-- What a call says, by the views of its arguments. -/
def Say.callOf (R : List Rewrite) (f : Fn) (t : Ty) (as : List Say.View) : Msg :=
  if f.name = castFormatName then undo R .castFormat (match as with
    | [a, m] => Say.cast t a.1 f.safe (some m.1) none []
    | [a, m, z] => Say.cast t a.1 f.safe (some m.1) (some z.1) []
    | _ => default)
  else if f.name = typeLengthName then undo R .typeNumbers (match as with
    | [(_, some (a, safe), _), (_, _, some (.int n), _)] => Say.cast t a safe none none (Say.typeLength n)
    | _ => default)
  else if f.name = typeDigitsName then undo R .typeNumbers (match as with
    | [(_, some (a, safe), _), (_, _, some (.int p), _)] => Say.cast t a safe none none (Say.typeDigits p none)
    | [(_, some (a, safe), _), (_, _, some (.int p), _), (_, _, some (.int s), _)] => Say.cast t a safe none none (Say.typeDigits p (some s))
    | _ => default)
  else if f.name = jsonFieldName then undo R .jsonField (match as with
    | [a, (_, _, some (.string n), _)] => any "AnyResolvedExprProto" "resolved_get_json_field_node"
        (node "ResolvedGetJsonFieldProto" (one "parent" (Say.exprOf t) ++ one "expr" a.1 ++ str "field_name" n))
    | _ => default)
  else
    let args := as.map (·.1)
    let args := if f.name ∈ drawnNames then undo R .newText args.dropLast
      else if f.name = jsonStringName then (match as with
        | (_, _, _, some (g, x)) :: _ => if g = addedFn signedName then undo R .signedZero (x :: args.tail) else args
        | _ => args)
      else args
    any "AnyResolvedExprProto" "resolved_function_call_base_node" (any "AnyResolvedFunctionCallBaseProto" "resolved_function_call_node"
      (node "ResolvedFunctionCallProto" (one "parent" (Say.call f t args))))

theorem say_call (f : Fn) (t : Ty) (as : List Expr) : Say.expr R (.call f t as) = Say.callOf R f t (as.map (Say.view R)) := by
  rw [Say.expr.eq_def]
  unfold Say.callOf
  have hm : (as.map (Say.view R)).map (·.1) = Say.exprs R as := by rw [say_exprs, List.map_map]; rfl
  dsimp only
  rw [hm]
  split
  · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, as⟩⟩⟩⟩ <;> rfl
  split
  · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, as⟩⟩⟩
    · rfl
    · cases a <;> rfl
    · cases a <;> first | rfl | (cases b <;> first | rfl | (rename_i l _ _; cases l <;> rfl))
    · cases a <;> first | rfl | (cases b <;> first | rfl | (rename_i l _ _; cases l <;> rfl))
  split
  · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, as⟩⟩⟩⟩
    · rfl
    · cases a <;> rfl
    · cases a <;> first | rfl | (cases b <;> first | rfl | (rename_i l _ _; cases l <;> rfl))
    · cases a <;> first | rfl | (cases b <;> first | rfl | (rename_i l _ _; cases l <;> first | rfl | (cases c <;> first | rfl | (rename_i l _ _; cases l <;> rfl))))
    · cases a <;> first | rfl | (cases b <;> first | rfl | (rename_i l _ _; cases l <;> first | rfl | (cases c <;> first | rfl | (rename_i l _ _; cases l <;> rfl))))
  split
  · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, as⟩⟩⟩
    · rfl
    · rfl
    · cases b <;> first | rfl | (rename_i l _ _; cases l <;> rfl)
    · cases b <;> first | rfl | (rename_i l _ _; cases l <;> rfl)
  · congr 7
    rcases as with _ | ⟨a, as⟩
    · rfl
    · cases a <;> first | rfl | (rename_i g _ bs; rcases bs with _ | ⟨x, _ | ⟨y, _ | ⟨z, bs⟩⟩⟩ <;> rfl)

variable (hR : ∀ r, r ∈ R) {vol : Fn → Bool}
include hR

set_option linter.unusedSectionVars false in
mutual
theorem Expr.view_again : ∀ (a : Expr) (V : List String), Say.view R (a.again vol V) = Say.view R a
  | .lit .., _ | .col .., _ => rfl
  | .call f t as, V => by
    have ih := Exprs.view_again as V
    have e : Say.expr R (.call f t (Exprs.again vol V as)) = Say.expr R (.call f t as) := by rw [say_call, say_call, ih]
    rw [Expr.again]
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, as⟩⟩⟩
    · rfl
    · simp only [Exprs.again] at e ⊢; exact Prod.ext e rfl
    · simp only [Exprs.again, List.map_cons, List.cons.injEq] at e ih ⊢
      simp only [Say.view, e]
      rw [show Say.expr R (a.again vol V) = Say.expr R a from congrArg (·.1) ih.1]
    · simp only [Exprs.again] at e ⊢; exact Prod.ext e rfl
  | .cast t a s, V => by
    have ih : Say.expr R (a.again vol V) = Say.expr R a := congrArg (·.1) (Expr.view_again a V)
    exact Prod.ext (by simp only [Expr.again, Say.view, Say.expr, ih]) (Prod.ext (congrArg (fun m => some (m, s)) ih) rfl)
  | .makeStruct t as, V => by
    have ih := congrArg (List.map (·.1)) (Exprs.view_again as V)
    simp only [List.map_map] at ih
    have ih : Say.exprs R (Exprs.again vol V as) = Say.exprs R as := by rw [say_exprs, say_exprs]; exact ih
    exact Prod.ext (by simp only [Expr.again, Say.view, Say.expr, ih]) rfl
  | .getField t a i, V => by
    have ih : Say.expr R (a.again vol V) = Say.expr R a := congrArg (·.1) (Expr.view_again a V)
    exact Prod.ext (by simp only [Expr.again, Say.view, Say.expr, ih]) rfl
  | .withExpr t vs a b, V => by exact Prod.ext (by simp only [Expr.again, Say.view, Say.expr]) rfl
  | .subquery t k ps none s, V => by exact Prod.ext (by simp only [Expr.again, Say.view, Say.expr, Scan.say_again s V]) rfl
  | .subquery t k ps (some a) s, V => by
    have ih : Say.expr R (a.again vol V) = Say.expr R a := congrArg (·.1) (Expr.view_again a V)
    exact Prod.ext (by simp only [Expr.again, Say.view, Say.expr, Say.expr?, ih, Scan.say_again s V]) rfl
theorem Exprs.view_again : ∀ (as : List Expr) (V : List String), (Exprs.again vol V as).map (Say.view R) = as.map (Say.view R)
  | [], _ => rfl
  | a :: as, V => by simp only [Exprs.again, List.map_cons, Expr.view_again a V, Exprs.view_again as V]
theorem Expr.say_again? : ∀ (a : Option Expr) (V : List String), Say.expr? R (Expr.again? vol V a) = Say.expr? R a
  | none, _ => rfl
  | some a, V => by
    have ih : Say.expr R (a.again vol V) = Say.expr R a := congrArg (·.1) (Expr.view_again a V)
    simp only [Expr.again?, Say.expr?, ih]
theorem Computed.say_again : ∀ (as : List (Col × Expr)) (V : List String), Say.computeds R (Computed.again vol V as) = Say.computeds R as
  | [], _ => rfl
  | (_, a) :: as, V => by
    have ih : Say.expr R (a.again vol V) = Say.expr R a := congrArg (·.1) (Expr.view_again a V)
    simp only [Computed.again, Say.computeds, ih, Computed.say_again as V]
theorem Aggs.say_again : ∀ (as : List (Col × Agg)) (V : List String), Say.aggs R (Aggs.again vol V as) = Say.aggs R as
  | [], _ => rfl
  | (_, .mk _ _ as _ _ _ _ _) :: rest, V => by
    have ih := congrArg (List.map (·.1)) (Exprs.view_again as V)
    simp only [List.map_map] at ih
    have ih : Say.exprs R (Exprs.again vol V as) = Say.exprs R as := by rw [say_exprs, say_exprs]; exact ih
    simp only [Aggs.again, Say.aggs, Say.agg, ih, Aggs.say_again rest V]
theorem Calls.say_again : ∀ (as : List Agg) (V : List String), Say.calls R (Calls.again vol V as) = Say.calls R as
  | [], _ => rfl
  | .mk _ _ as _ _ _ _ _ :: rest, V => by
    have ih := congrArg (List.map (·.1)) (Exprs.view_again as V)
    simp only [List.map_map] at ih
    have ih : Say.exprs R (Exprs.again vol V as) = Say.exprs R as := by rw [say_exprs, say_exprs]; exact ih
    simp only [Calls.again, Say.calls, Say.agg, ih, Calls.say_again rest V]
theorem Wins.say_again : ∀ (as : List (Col × Win)) (V : List String), Say.wins R (Wins.again vol V as) = Say.wins R as
  | [], _ => rfl
  | (_, .mk _ _ as _ _ w) :: rest, V => by
    have ih := congrArg (List.map (·.1)) (Exprs.view_again as V)
    simp only [List.map_map] at ih
    have ih : Say.exprs R (Exprs.again vol V as) = Say.exprs R as := by rw [say_exprs, say_exprs]; exact ih
    rcases w with _ | ⟨u, a, b⟩ <;> simp only [Wins.again, Say.wins, Say.win, ih, Wins.say_again rest V]
theorem Groups.say_again : ∀ (as : List WinGroup) (V : List String), Say.groups R (Groups.again vol V as) = Say.groups R as
  | [], _ => rfl
  | .mk _ _ fs :: rest, V => by simp only [Groups.again, Say.groups, Say.group, Wins.say_again fs V, Groups.say_again rest V]
theorem TvfArgs.say_again : ∀ (as : List TvfArg) (V : List String), Say.arguments R (TvfArgs.again vol V as) = Say.arguments R as
  | [], _ => rfl
  | .scalar a :: as, V => by
    have ih : Say.expr R (a.again vol V) = Say.expr R a := congrArg (·.1) (Expr.view_again a V)
    simp only [TvfArgs.again, Say.arguments, ih, TvfArgs.say_again as V]
  | .relation s _ :: as, V => by simp only [TvfArgs.again, Say.arguments, Scan.say_again s V, TvfArgs.say_again as V]
  | .model _ _ :: as, V => by simp only [TvfArgs.again, Say.arguments, TvfArgs.say_again as V]
theorem Entries.say_again : ∀ (es : List (String × Scan)) (V : List String), Say.entries R (Entries.again vol V es) = Say.entries R es
  | [], _ => rfl
  | (_, s) :: es, V => by simp only [Entries.again, Say.entries, Scan.say_again s V, Entries.say_again es _]
theorem Inputs.say_again : ∀ (is : List (Scan × List Col)) (V : List String), Say.items R (Inputs.again vol V is) = Say.items R is
  | [], _ => rfl
  | (s, _) :: is, V => by simp only [Inputs.again, Say.items, Scan.say_again s V, Inputs.say_again is V]
/-- 題名: 計算し直しうる項目のある結合を書き直しても、木の言うことは変わらない

変数:
* `R` — もとに戻す書き方。すべてを含む
* `vol` — 同じ引数に違う値を返しうる関数
* `s` — 走査
* `V` — 読むたびに結果が変わりうる `WITH` の名前 -/
theorem Scan.say_again : ∀ (s : Scan) (V : List String), Say.scan R (s.again vol V) = Say.scan R s
  | .singleRow _, _ | .table .., _ | .withRef .., _ | .recursiveRef _, _ => rfl
  | .filter h i p, V => by
    have ih : Say.expr R (p.again vol V) = Say.expr R p := congrArg (·.1) (Expr.view_again p V)
    simp only [Scan.again, Say.scan, Scan.say_again i V, ih]
  | .project h cs i, V => by simp only [Scan.again, Say.scan, Scan.say_again i V, Computed.say_again cs V]
  | .join h k l r on u, V => by
    simp only [Scan.again]
    split
    · exact say_keyed hR _ _ _ (by intro _ _ _ _ h; cases h)
    · simp only [Say.scan, Scan.say_again l V, Scan.say_again r V, Expr.say_again? on V]
  | .aggregate h i ks as, V => by simp only [Scan.again, Say.scan, Scan.say_again i V, Computed.say_again ks V, Aggs.say_again as V]
  | .grouping .., V => by simp only [Scan.again, Say.scan]
  | .keyed h s b, V => by
    have hb : Say.scan R (.keyed h s (b.again vol V)) = Say.scan R (.keyed h s b) := by
      cases s with
      | table h' n a is =>
        cases b with
        | project hp cs i =>
          rcases cs with _ | ⟨⟨c, e⟩, _ | ⟨⟨c', e'⟩, cs⟩⟩
          · simp only [Scan.again, Computed.again, Say.scan]
          · have ih : Say.expr R (e.again vol V) = Say.expr R e := congrArg (·.1) (Expr.view_again e V)
            simp only [Scan.again, Computed.again, Say.scan, ih]
          · simp only [Scan.again, Computed.again, Say.scan]
        | join => simp only [Scan.again]; split <;> simp only [Say.scan]
        | keyed => simp only [Scan.again]; split <;> simp only [Say.scan]
        | array h i => cases i <;> simp only [Scan.again, Say.scan]
        | _ => simp only [Scan.again, Say.scan]
      | _ => exact (say_keyed hR _ _ _ (by intro _ _ _ _ h; cases h)).trans (say_keyed hR _ _ _ (by intro _ _ _ _ h; cases h)).symm
    simp only [Scan.again]
    split
    · exact say_keyed hR _ _ _ (by intro _ _ _ _ h; cases h)
    · exact hb
  | .analytic h i gs, V => by simp only [Scan.again, Say.scan, Scan.say_again i V, Groups.say_again gs V]
  | .setOp h k is, V => by simp only [Scan.again, Say.scan, Inputs.say_again is V]
  | .array h none as es off on out, V => by
    have ih := congrArg (List.map (·.1)) (Exprs.view_again as V)
    simp only [List.map_map] at ih
    have ih : Say.exprs R (Exprs.again vol V as) = Say.exprs R as := by rw [say_exprs, say_exprs]; exact ih
    simp only [Scan.again, Say.scan, ih, Expr.say_again? on V]
  | .array h (some i) as es off on out, V => by
    have ih := congrArg (List.map (·.1)) (Exprs.view_again as V)
    simp only [List.map_map] at ih
    have ih : Say.exprs R (Exprs.again vol V as) = Say.exprs R as := by rw [say_exprs, say_exprs]; exact ih
    simp only [Scan.again, Say.scan, Say.scan?, Scan.say_again i V, ih, Expr.say_again? on V]
  | .withs h es q, V => by simp only [Scan.again, Say.scan, Entries.say_again es V, Scan.say_again q _]
  | .recursive h b st, V => by
    have hb := Inputs.say_again b V
    have hs := Inputs.say_again st V
    simp only [Scan.again]
    rcases b with _ | ⟨⟨b, bs⟩, _ | ⟨b', l⟩⟩ <;> rcases st with _ | ⟨⟨t, ts⟩, _ | ⟨t', l'⟩⟩ <;> simp only [Inputs.again, Say.scan]
    simp only [Inputs.again, Say.items, List.cons.injEq, and_true] at hb hs
    rw [hb, hs]
  | .tvf h n a rs out as is sig, V => by simp only [Scan.again, Say.scan, TvfArgs.say_again as V]
  | .pivot h i ks calls t vs cs, V => by
    have ih := congrArg (List.map (·.1)) (Exprs.view_again vs V)
    simp only [List.map_map] at ih
    have ih : Say.exprs R (Exprs.again vol V vs) = Say.exprs R vs := by rw [say_exprs, say_exprs]; exact ih
    have ht : Say.expr R (t.again vol V) = Say.expr R t := congrArg (·.1) (Expr.view_again t V)
    simp only [Scan.again, Say.scan, Scan.say_again i V, Computed.say_again ks V, Calls.say_again calls V, ht, ih]
  | .unpivot h i vs c ls as ps n, V => by simp only [Scan.again, Say.scan, Scan.say_again i V, Computed.say_again ps V]
  | .sample h i m z u, V => by simp only [Scan.again, Say.scan, Scan.say_again i V]
  | .orderBy h i is, V => by simp only [Scan.again, Say.scan, Scan.say_again i V]
  | .limit h i c d, V => by simp only [Scan.again, Say.scan, Scan.say_again i V]
end
end

end Flowtract.GoogleSql.Tree
