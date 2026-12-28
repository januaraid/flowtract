import Flowtract.GoogleSql.Tree.Say.Written

/-!
# Flowtract.GoogleSql.Tree.Say.Unique — an answer says one query

What `Say` writes of a tree tells the kinds of nodes apart and holds every part that came from the answer. So a tree whose added parts are the ones their definitions give
(`Stmt.Written`) is determined by the message it says.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)
open Core
open Say

section
variable {R : List Rewrite}

/-! ## Lists of parts -/

/-- `a` is the only written expression that says what it says. -/
def OnlyE (R : List Rewrite) (a : Expr) : Prop := ∀ b, b.Written → Say.expr R a = Say.expr R b → a = b
def OnlyS (R : List Rewrite) (a : Scan) : Prop := ∀ b, b.Written → Say.scan R a = Say.scan R b → a = b
def OnlyA (R : List Rewrite) (a : Agg) : Prop := ∀ b, b.Written → Say.agg R a = Say.agg R b → a = b
def OnlyB (R : List Rewrite) (a : Bound) : Prop := ∀ b, b.Written → Say.bound R a = Say.bound R b → a = b
def OnlyW (R : List Rewrite) (a : Win) : Prop := ∀ b, b.Written → Say.win R a = Say.win R b → a = b
def OnlyG (R : List Rewrite) (a : WinGroup) : Prop := ∀ b, b.Written → Say.group R a = Say.group R b → a = b

/-- Two lists that say the same are the same, if every element of the first is the only one that says what it says. -/
theorem map_only {α β : Type} {say : α → β} {P : α → Prop} : ∀ {as bs : List α}, (∀ a ∈ as, ∀ b, P b → say a = say b → a = b) → (∀ b ∈ bs, P b) → as.map say = bs.map say → as = bs
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp at h
  | a :: as, b :: bs, ha, hb, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [ha a (.head _) b (hb b (.head _)) h.1, map_only (fun a h => ha a (.tail _ h)) (fun b h => hb b (.tail _ h)) h.2]

theorem opt_only {α β : Type} {say : α → β} {P : α → Prop} {a b : Option α} (ha : ∀ x, a = some x → ∀ b, P b → say x = say b → x = b) (hb : ∀ x, b = some x → P x)
    (h : a.map say = b.map say) : a = b := by
  cases a <;> cases b <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at h ⊢
  exact ha _ rfl _ (hb _ rfl) h

theorem computeds_only {as bs : List (Col × Expr)} (ha : ∀ a ∈ as, OnlyE R a.2) (hb : ∀ b ∈ bs, b.2.Written) (h : Say.computeds R as = Say.computeds R bs) : as = bs := by
  rw [say_computeds, say_computeds] at h
  refine map_only (P := fun b => b.2.Written) (fun a h b hb e => ?_) hb h
  obtain ⟨c, a⟩ := a; obtain ⟨c', b⟩ := b
  obtain ⟨rfl, e⟩ := computedOf_inj e
  rw [show a = b from ha _ h b hb e]

theorem aggs_only {as bs : List (Col × Agg)} (ha : ∀ a ∈ as, OnlyA R a.2) (hb : ∀ b ∈ bs, b.2.Written) (h : Say.aggs R as = Say.aggs R bs) : as = bs := by
  rw [say_aggs, say_aggs] at h
  refine map_only (P := fun b => b.2.Written) (fun a h b hb e => ?_) hb h
  obtain ⟨c, a⟩ := a; obtain ⟨c', b⟩ := b
  obtain ⟨rfl, e⟩ := computedCallOf_inj e
  rw [show a = b from ha _ h b hb e]

theorem wins_only {as bs : List (Col × Win)} (ha : ∀ a ∈ as, OnlyW R a.2) (hb : ∀ b ∈ bs, b.2.Written) (h : Say.wins R as = Say.wins R bs) : as = bs := by
  rw [say_wins, say_wins] at h
  refine map_only (P := fun b => b.2.Written) (fun a h b hb e => ?_) hb h
  obtain ⟨c, a⟩ := a; obtain ⟨c', b⟩ := b
  obtain ⟨rfl, e⟩ := computedCallOf_inj e
  rw [show a = b from ha _ h b hb e]

theorem exprs_only {as bs : List Expr} (ha : ∀ a ∈ as, OnlyE R a) (hb : ∀ b ∈ bs, b.Written) (h : as.map (Say.expr R) = bs.map (Say.expr R)) : as = bs := map_only ha hb h

theorem expr?_only {a b : Option Expr} (ha : ∀ x, a = some x → OnlyE R x) (hb : ∀ x, b = some x → x.Written) (h : Say.expr? R a = Say.expr? R b) : a = b := by
  rw [say_expr?, say_expr?] at h
  exact opt_only ha hb h

theorem items_only {as bs : List (Scan × List Col)} (ha : ∀ a ∈ as, OnlyS R a.1) (hb : ∀ b ∈ bs, b.1.Written) (h : Say.items R as = Say.items R bs) : as = bs := by
  rw [say_items, say_items] at h
  refine map_only (P := fun b => b.1.Written) (fun a h b hb e => ?_) hb h
  obtain ⟨a, c⟩ := a; obtain ⟨b, c'⟩ := b
  rw [show a = b from ha _ h b hb (field e "scan"), map_inj col_inj (show c.map col = c'.map col from field e "output_column_list")]

theorem entries_only {as bs : List (String × Scan)} (ha : ∀ a ∈ as, OnlyS R a.2) (hb : ∀ b ∈ bs, b.2.Written) (h : Say.entries R as = Say.entries R bs) : as = bs := by
  rw [say_entries, say_entries] at h
  refine map_only (P := fun b => b.2.Written) (fun a h b hb e => ?_) hb h
  obtain ⟨n, a⟩ := a; obtain ⟨n', b⟩ := b
  rw [show a = b from ha _ h b hb (field e "with_subquery"), show n = n' from field e "with_query_name"]

/-! ## Casts -/

/-- The numbers written with a type, in their message. -/
def modifiers (ns : List (String × List Val)) : Option Msg := if ns = [] then none else some (node "TypeModifiersProto" (one "type_parameters" (node "TypeParametersProto" ns)))

theorem cast_eq (t : Ty) (a : Msg) (s : Bool) (f z : Option Msg) (n : List (String × List Val)) : Say.cast t a s f z n = any "AnyResolvedExprProto" "resolved_cast_node"
    (node "ResolvedCastProto" (one "parent" (exprOf t) ++ one "expr" a ++ flag "return_null_on_error" s ++ opt "format" f ++ opt "time_zone" z ++ opt "type_modifiers" (modifiers n))) := by
  cases n <;> rfl

theorem modifiers_inj {n n' : List (String × List Val)} (h : modifiers n = modifiers n') : n = n' := by
  unfold modifiers at h
  split at h <;> split at h <;> simp_all [node, one]

theorem numbersOf?_inj {n n' : Option TypeNumbers} (hn : n ≠ some (none, none)) (hn' : n' ≠ some (none, none)) (h : numbersOf? n = numbersOf? n') : n = n' := by
  rcases n with _ | ⟨_ | n, _ | ⟨p, _ | s⟩⟩ <;> rcases n' with _ | ⟨_ | n', _ | ⟨p', _ | s'⟩⟩ <;>
    simp_all [numbersOf?, numbersOf, typeLength, typeDigits, one, int, node]

theorem cast_inj {t t' : Ty} {a a' : Msg} {s s' : Bool} {f f' z z' : Option Msg} {n n' : List (String × List Val)} (h : Say.cast t a s f z n = Say.cast t' a' s' f' z' n') :
    t = t' ∧ a = a' ∧ s = s' ∧ f = f' ∧ z = z' ∧ n = n' := by
  rw [cast_eq, cast_eq] at h
  have h := (any_inj.1 h).2
  exact ⟨exprOf_inj _ _ (field h "parent"), field h "expr", field h "return_null_on_error", field h "format", field h "time_zone", modifiers_inj (field h "type_modifiers")⟩

/-! ## Every kind, given the parts -/

variable (hR : ∀ r, r ∈ R)
include hR

/-- What a written expression says, with its kind. -/
theorem say_json (t : Ty) (a : Expr) (n : String) : Say.expr R (writtenCall jsonFieldName t [a, .lit (.simple "STRING") (.string n) false 0] false) =
    any "AnyResolvedExprProto" "resolved_get_json_field_node" (node "ResolvedGetJsonFieldProto" (one "parent" (exprOf t) ++ one "expr" (Say.expr R a) ++ str "field_name" n)) := by
  simp [writtenCall, Say.expr, undo_all hR, show jsonFieldName ≠ castFormatName by decide, show jsonFieldName ≠ typeLengthName by decide, show jsonFieldName ≠ typeDigitsName by decide]

theorem say_withExpr (t : Ty) (vs : List (Col × Expr)) (a b : Expr) : Say.expr R (.withExpr t vs a b) = any "AnyResolvedExprProto" "resolved_with_expr_node"
    (node "ResolvedWithExprProto" (one "parent" (exprOf t) ++ many "assignment_list" (Say.computeds R vs) ++ one "expr" (Say.expr R a))) := by rw [Say.expr, undo_all hR]

omit hR in
theorem castExpr_numbers {t : Ty} {a : Expr} {s : Bool} {f z : Option Expr} {n : Option TypeNumbers} {e : Expr} (h : castExpr (t, a, s, f, z, n) = .ok e) : n ≠ some (none, none) := by
  rintro rfl; cases f <;> cases z <;> cases h

/-- Two written expressions that say the same are of the same kind; `ha` is what is known of the parts of the first. -/
theorem lit_only {t : Ty} {l : Lit} {e : Bool} {i : Int} (hl : l.Written) : OnlyE R (.lit t l e i) := fun b hb h => by
  cases hb with
  | lit hl' => simp only [Say.expr] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := literal_inj hl hl' (any_inj.1 h).2; rfl
  | col => simp [Say.expr, any_inj] at h
  | call ht _ => rw [say_drawn hR _ _ _ ht, Say.expr] at h; simp [any_inj] at h
  | cast hc _ _ _ => rw [say_cast hR _ _ _ _ _ _ _ hc, cast_eq, Say.expr] at h; simp [any_inj] at h
  | json _ => rw [say_json hR, Say.expr] at h; simp [any_inj] at h
  | makeStruct _ => simp [Say.expr, any_inj] at h
  | getField _ => simp [Say.expr, any_inj] at h
  | withExpr _ _ => rw [say_withExpr hR, Say.expr] at h; simp [any_inj] at h
  | subquery _ _ => simp [Say.expr, any_inj] at h

theorem col_only {c : Col} {o : Bool} : OnlyE R (.col c o) := fun b hb h => by
  cases hb with
  | lit _ => simp [Say.expr, any_inj] at h
  | col => simp only [Say.expr] at h; obtain ⟨rfl, rfl⟩ := colRef_inj (any_inj.1 h).2; rfl
  | call ht _ => rw [say_drawn hR _ _ _ ht, Say.expr] at h; simp [any_inj] at h
  | cast hc _ _ _ => rw [say_cast hR _ _ _ _ _ _ _ hc, cast_eq, Say.expr] at h; simp [any_inj] at h
  | json _ => rw [say_json hR, Say.expr] at h; simp [any_inj] at h
  | makeStruct _ => simp [Say.expr, any_inj] at h
  | getField _ => simp [Say.expr, any_inj] at h
  | withExpr _ _ => rw [say_withExpr hR, Say.expr] at h; simp [any_inj] at h
  | subquery _ _ => simp [Say.expr, any_inj] at h

theorem call_only {f : Fn} {t : Ty} {as : List Expr} (ht : exprTag (.call f t (drawnArgs f as)) = "resolved_function_call_base_node") (ha : ∀ a ∈ as, OnlyE R a) :
    OnlyE R (.call f t (drawnArgs f as)) := fun b hb h => by
  rw [say_drawn hR _ _ _ ht] at h
  cases hb with
  | call ht' hb =>
    rw [say_drawn hR _ _ _ ht'] at h
    obtain ⟨rfl, rfl, h'⟩ := call_inj (field (any_inj.1 (any_inj.1 h).2).2 "parent")
    rw [exprs_only ha hb h']
  | cast hc _ _ _ => rw [say_cast hR _ _ _ _ _ _ _ hc, cast_eq] at h; simp [any_inj] at h
  | json _ => rw [say_json hR] at h; simp [any_inj] at h
  | withExpr _ _ => rw [say_withExpr hR] at h; simp [any_inj] at h
  | _ => simp [Say.expr, any_inj] at h

theorem castOf_only {t : Ty} {a : Expr} {s : Bool} {f z : Option Expr} {n : Option TypeNumbers} {e : Expr} (hc : castExpr (t, a, s, f, z, n) = .ok e) (ha : OnlyE R a)
    (hf : ∀ x, f = some x → OnlyE R x) (hz : ∀ x, z = some x → OnlyE R x) : OnlyE R e := fun b hb h => by
  rw [say_cast hR _ _ _ _ _ _ _ hc] at h
  cases hb with
  | call ht _ => rw [say_drawn hR _ _ _ ht, cast_eq] at h; simp [any_inj] at h
  | cast hc' ha' hf' hz' =>
    rw [say_cast hR _ _ _ _ _ _ _ hc'] at h
    obtain ⟨rfl, h1, rfl, h2, h3, h4⟩ := cast_inj h
    cases ha _ ha' h1
    cases opt_only hf hf' h2
    cases opt_only hz hz' h3
    cases numbersOf?_inj (castExpr_numbers hc) (castExpr_numbers hc') h4
    exact Except.ok.inj (hc.symm.trans hc')
  | json _ => rw [say_json hR, cast_eq] at h; simp [any_inj] at h
  | withExpr _ _ => rw [say_withExpr hR, cast_eq] at h; simp [any_inj] at h
  | _ => rw [cast_eq] at h; simp [Say.expr, any_inj] at h

theorem json_only {t : Ty} {a : Expr} {n : String} (ha : OnlyE R a) : OnlyE R (writtenCall jsonFieldName t [a, .lit (.simple "STRING") (.string n) false 0] false) := fun b hb h => by
  rw [say_json hR] at h
  cases hb with
  | call ht _ => rw [say_drawn hR _ _ _ ht] at h; simp [any_inj] at h
  | cast hc _ _ _ => rw [say_cast hR _ _ _ _ _ _ _ hc, cast_eq] at h; simp [any_inj] at h
  | @json t' a' n' ha' =>
    rw [say_json hR] at h
    have h := (any_inj.1 h).2
    rw [exprOf_inj t t' (field h "parent"), ha a' ha' (field h "expr"), show n = n' from field h "field_name"]
  | withExpr _ _ => rw [say_withExpr hR] at h; simp [any_inj] at h
  | _ => simp [Say.expr, any_inj] at h

theorem makeStruct_only {t : Ty} {as : List Expr} (ha : ∀ a ∈ as, OnlyE R a) : OnlyE R (.makeStruct t as) := fun b hb h => by
  rw [Say.expr] at h
  cases hb with
  | call ht _ => rw [say_drawn hR _ _ _ ht] at h; simp [any_inj] at h
  | cast hc _ _ _ => rw [say_cast hR _ _ _ _ _ _ _ hc, cast_eq] at h; simp [any_inj] at h
  | json _ => rw [say_json hR] at h; simp [any_inj] at h
  | withExpr _ _ => rw [say_withExpr hR] at h; simp [any_inj] at h
  | @makeStruct t' as' hb =>
    rw [Say.expr, say_exprs, say_exprs] at h
    have h := (any_inj.1 h).2
    rw [exprOf_inj t t' (field h "parent"), exprs_only ha hb (field h "field_list")]
  | _ => simp [Say.expr, any_inj] at h

theorem getField_only {t : Ty} {a : Expr} {i : Nat} (ha : OnlyE R a) : OnlyE R (.getField t a i) := fun b hb h => by
  rw [Say.expr] at h
  cases hb with
  | call ht _ => rw [say_drawn hR _ _ _ ht] at h; simp [any_inj] at h
  | cast hc _ _ _ => rw [say_cast hR _ _ _ _ _ _ _ hc, cast_eq] at h; simp [any_inj] at h
  | json _ => rw [say_json hR] at h; simp [any_inj] at h
  | withExpr _ _ => rw [say_withExpr hR] at h; simp [any_inj] at h
  | @getField t' a' i' hb =>
    rw [Say.expr] at h
    have h := (any_inj.1 h).2
    rw [exprOf_inj t t' (field h "parent"), ha a' hb (field h "expr"), show i = i' from Int.ofNat.inj (show (i : Int) = i' from field h "field_idx")]
  | _ => simp [Say.expr, any_inj] at h

theorem withExpr_only {t : Ty} {vs : List (Col × Expr)} {a : Expr} (hv : ∀ v ∈ vs, OnlyE R v.2) (ha : OnlyE R a) : OnlyE R (.withExpr t vs a (withBody t vs a)) := fun b hb h => by
  rw [say_withExpr hR] at h
  cases hb with
  | call ht _ => rw [say_drawn hR _ _ _ ht] at h; simp [any_inj] at h
  | cast hc _ _ _ => rw [say_cast hR _ _ _ _ _ _ _ hc, cast_eq] at h; simp [any_inj] at h
  | json _ => rw [say_json hR] at h; simp [any_inj] at h
  | @withExpr t' vs' a' hv' ha' =>
    rw [say_withExpr hR] at h
    have h := (any_inj.1 h).2
    rw [exprOf_inj t t' (field h "parent"), computeds_only hv hv' (field h "assignment_list"), ha a' ha' (field h "expr")]
  | _ => simp [Say.expr, any_inj] at h

theorem subquery_only {t : Ty} {k : String} {ps : List (Col × Bool)} {i : Option Expr} {s : Scan} (hi : ∀ x, i = some x → OnlyE R x) (hs : OnlyS R s) :
    OnlyE R (.subquery t k ps i s) := fun b hb h => by
  rw [Say.expr] at h
  cases hb with
  | call ht _ => rw [say_drawn hR _ _ _ ht] at h; simp [any_inj] at h
  | cast hc _ _ _ => rw [say_cast hR _ _ _ _ _ _ _ hc, cast_eq] at h; simp [any_inj] at h
  | json _ => rw [say_json hR] at h; simp [any_inj] at h
  | withExpr _ _ => rw [say_withExpr hR] at h; simp [any_inj] at h
  | @subquery t' k' ps' i' s' hi' hs' =>
    rw [Say.expr] at h
    have h := (any_inj.1 h).2
    have hp : ps = ps' := (List.map_inj_right fun x y e => by
      obtain ⟨c, o⟩ := x; obtain ⟨c', o'⟩ := y; obtain ⟨rfl, rfl⟩ := colRef_inj e; rfl).1
      (show (ps.map fun p => colRef p.1 p.2) = ps'.map fun p => colRef p.1 p.2 from field h "parameter_list")
    rw [exprOf_inj t t' (field h "parent"), show k = k' from field h "subquery_type", hp, expr?_only hi hi' (field h "in_expr"), hs s' hs' (field h "subquery")]
  | _ => simp [Say.expr, any_inj] at h

/-! ## Aggregate and analytic functions -/

omit hR in
theorem written_only {f : Fn} {t : Ty} {as bs : List Expr} (ha : ∀ a ∈ as, OnlyE R a) (hb : ∀ b ∈ bs, b.Written)
    (h : (Agg.written f t as).map (Say.expr R) = (Agg.written f t bs).map (Say.expr R)) : as = bs := by
  unfold Agg.written at h
  split at h
  · rw [List.map_append, List.map_append] at h
    exact exprs_only ha hb (List.append_cancel_right h)
  · exact exprs_only ha hb h

/-- What an aggregate says whose order keys are the expressions of its items. -/
theorem say_joined (f : Fn) (t : Ty) (as : List Expr) (d : Bool) (n : String) (h : Option (String × Expr)) (o : List OrderItem) (l : Option Expr) :
    Say.agg R (.mk f t (Agg.join as h o) d n (h.map (·.1)) o l) =
      Say.nonScalarExpr "resolved_aggregate_function_call_node" (node "ResolvedAggregateFunctionCallProto"
        (one "parent" (Say.nonScalar (Agg.byWritten f as h).1 t ((Agg.written (Agg.byWritten f as h).1 t (Agg.byWritten f as h).2.1).map (Say.expr R)) d n) ++
          many "order_by_item_list" (o.map Say.order) ++ opt "limit" (l.map (Say.expr R)) ++
          opt "having_modifier" ((Agg.byWritten f as h).2.2.map fun h => node "ResolvedAggregateHavingModifierProto" (name "kind" h.1 ++ one "having_expr" (Say.expr R h.2))))) := by
  rw [say_agg hR, Agg.split_join]

omit hR in
theorem byWritten_plain {f : Fn} {as : List Expr} {h : Option (String × Expr)} (hf : ¬(f.name = anyValueName ∧ f.sig.args.length = 2)) : Agg.byWritten f as h = (f, as, h) := ite_eq_right hf
omit hR in
theorem byWritten_by {f : Fn} {x y : Expr} {k : String} (hf : f.name = anyValueName) (hs : f.sig.args.length = 2) :
    Agg.byWritten f [x] (some (k, y)) = ({ f with name := if k = "MAX" then maxByName else minByName }, [x, y], none) := ite_eq_left ⟨hf, hs⟩
omit hR in
theorem byKind_by (k : String) : byKind (if k = "MAX" then maxByName else minByName) ≠ none := by split <;> decide

theorem agg_only {f : Fn} {t : Ty} {as : List Expr} {d : Bool} {n : String} {h : Option (String × Expr)} {o : List OrderItem} {l : Option Expr}
    (hk : byKind f.name = none) (hf : ¬(f.name = anyValueName ∧ f.sig.args.length = 2)) (ha : ∀ a ∈ as, OnlyE R a) (hh : ∀ y, h = some y → OnlyE R y.2) (hl : ∀ x, l = some x → OnlyE R x) :
    OnlyA R (.mk f t (Agg.join as h o) d n (h.map (·.1)) o l) := fun b hb e => by
  rw [say_joined hR, byWritten_plain hf] at e
  cases hb with
  | @mk f' t' as' d' n' h' o' l' hk' hf' ha' hh' hl' =>
    rw [say_joined hR, byWritten_plain hf'] at e
    have e := (nonScalarExpr_inj e).2
    obtain ⟨⟨rfl, rfl, e1⟩, rfl, rfl⟩ := nonScalar_inj (field e "parent")
    cases written_only ha ha' e1
    cases map_inj order_inj (show o.map Say.order = o'.map Say.order from field e "order_by_item_list")
    cases opt_only hl hl' (show l.map (Say.expr R) = l'.map (Say.expr R) from field e "limit")
    have e2 := field e "having_modifier"
    have : h = h' := by
      refine opt_only (P := fun y => y.2.Written) (fun y hy y' hw e => ?_) hh' e2
      obtain ⟨k, y⟩ := y; obtain ⟨k', y'⟩ := y'
      rw [show k = k' from field e "kind", show y = y' from hh _ hy y' hw (field e "having_expr")]
    rw [this]
  | @extreme f' t' x y k d' n' o' l' hf' hs' _ _ _ _ =>
    have e : _ = Say.agg R (.mk f' t' (Agg.join [x] (some (k, y)) o') d' n' ((some (k, y) : Option (String × Expr)).map (·.1)) o' l') := e
    rw [say_joined hR, byWritten_by hf' hs'] at e
    have e := (nonScalarExpr_inj e).2
    obtain ⟨⟨rfl, _⟩, _⟩ := nonScalar_inj (field e "parent")
    exact absurd hk (byKind_by k)

theorem by_only {f : Fn} {t : Ty} {x y : Expr} {k : String} {d : Bool} {n : String} {o : List OrderItem} {l : Option Expr}
    (hf : f.name = anyValueName) (hs : f.sig.args.length = 2) (hk : k = "MAX" ∨ k = "MIN") (hx : OnlyE R x) (hy : OnlyE R y) (hl : ∀ x, l = some x → OnlyE R x) :
    OnlyA R (.mk f t (Agg.join [x] (some (k, y)) o) d n (some k) o l) := fun b hb e => by
  have e : Say.agg R (.mk f t (Agg.join [x] (some (k, y)) o) d n ((some (k, y) : Option (String × Expr)).map (·.1)) o l) = _ := e
  rw [say_joined hR, byWritten_by hf hs] at e
  cases hb with
  | @mk f' t' as' d' n' h' o' l' hk' hf' ha' hh' hl' =>
    rw [say_joined hR, byWritten_plain hf'] at e
    have e := (nonScalarExpr_inj e).2
    obtain ⟨⟨rfl, _⟩, _⟩ := nonScalar_inj (field e "parent")
    exact absurd hk' (byKind_by k)
  | @extreme f' t' x' y' k' d' n' o' l' hf' hs' hk' hx' hy' hl' =>
    have e : _ = Say.agg R (.mk f' t' (Agg.join [x'] (some (k', y')) o') d' n' ((some (k', y') : Option (String × Expr)).map (·.1)) o' l') := e
    rw [say_joined hR, byWritten_by hf' hs'] at e
    have e := (nonScalarExpr_inj e).2
    obtain ⟨⟨e0, rfl, e1⟩, rfl, rfl⟩ := nonScalar_inj (field e "parent")
    obtain ⟨m, g, s⟩ := f; obtain ⟨m', g', s'⟩ := f'
    simp only [Fn.mk.injEq] at e0 hf hf'
    obtain ⟨e0, rfl, rfl⟩ := e0
    subst hf hf'
    have hkk : k = k' := by
      rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl <;> first | rfl | exact absurd e0 (by decide)
    subst hkk
    have := written_only (as := [x, y]) (bs := [x', y']) (by simp [hx, hy]) (by simp [hx', hy']) e1
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl⟩ := this
    cases map_inj order_inj (show o.map Say.order = o'.map Say.order from field e "order_by_item_list")
    cases opt_only hl hl' (show l.map (Say.expr R) = l'.map (Say.expr R) from field e "limit")
    rfl

omit hR in
theorem bound_only {k : String} {o : Option Expr} (ho : ∀ x, o = some x → OnlyE R x) : OnlyB R (.mk k o) := fun b hb e => by
  cases hb with
  | @mk k' o' ho' =>
    rw [Say.bound, Say.bound] at e
    rw [show k = k' from field e "boundary_type", expr?_only ho ho' (field e "expression")]

/-- What an analytic function says. -/
theorem say_win (f : Fn) (t : Ty) (as : List Expr) (d : Bool) (n : String) (w : Option (String × Bound × Bound)) : Say.win R (.mk f t as d n w) =
    Say.nonScalarExpr "resolved_analytic_function_call_node" (node "ResolvedAnalyticFunctionCallProto" (one "parent" (Say.nonScalar f t ((Agg.written f t as).map (Say.expr R)) d n) ++
      opt "window_frame" (w.map fun w => node "ResolvedWindowFrameProto" (name "frame_unit" w.1 ++ one "start_expr" (Say.bound R w.2.1) ++ one "end_expr" (Say.bound R w.2.2))))) := by
  rcases w with _ | ⟨u, a, b⟩ <;> simp only [Say.win, Say.analytic, say_exprs, say_written hR] <;> rfl

theorem win_only {f : Fn} {t : Ty} {as : List Expr} {d : Bool} {n : String} {w : Option (String × Bound × Bound)} (ha : ∀ a ∈ as, OnlyE R a)
    (h1 : ∀ x, w = some x → OnlyB R x.2.1) (h2 : ∀ x, w = some x → OnlyB R x.2.2) : OnlyW R (.mk f t as d n w) := fun b hb e => by
  cases hb with
  | @mk f' t' as' d' n' w' ha' h1' h2' =>
    rw [say_win hR, say_win hR] at e
    have e := (nonScalarExpr_inj e).2
    obtain ⟨⟨rfl, rfl, e1⟩, rfl, rfl⟩ := nonScalar_inj (field e "parent")
    cases written_only ha ha' e1
    have e2 := field e "window_frame"
    have : w = w' := by
      refine opt_only (P := fun x => x.2.1.Written ∧ x.2.2.Written) (fun x hx y hy e => ?_) (fun x hx => ⟨h1' x hx, h2' x hx⟩) e2
      obtain ⟨u, a, b⟩ := x; obtain ⟨u', a', b'⟩ := y
      rw [show u = u' from field e "frame_unit", show a = a' from h1 _ hx a' hy.1 (field e "start_expr"), show b = b' from h2 _ hx b' hy.2 (field e "end_expr")]
    rw [this]

omit hR in
theorem group_only {p : Option (List (Col × Bool))} {o : Option (List OrderItem)} {fs : List (Col × Win)} (hf : ∀ f ∈ fs, OnlyW R f.2) : OnlyG R (.mk p o fs) := fun b hb e => by
  cases hb with
  | @mk p' o' fs' hf' =>
    rw [Say.group, Say.group] at e
    have e1 := field e "partition_by"
    have e2 := field e "order_by"
    have hp : p = p' := by
      refine opt_only (P := fun _ => True) (fun x _ y _ e => (List.map_inj_right fun x y e => ?_).1 (field e "partition_by_list")) (fun _ _ => trivial) e1
      obtain ⟨c, o⟩ := x; obtain ⟨c', o'⟩ := y; obtain ⟨rfl, rfl⟩ := colRef_inj e; rfl
    have ho : o = o' := opt_only (P := fun _ => True) (fun x _ y _ e => map_inj order_inj (field e "order_by_item_list")) (fun _ _ => trivial) e2
    rw [hp, ho, wins_only hf hf' (field e "analytic_function_list")]

/-! ## Scans, given the parts -/

/-- What a scan with GROUP BY says. -/
def aggregated (R : List Rewrite) (h : Head) (i : Scan) (ks : List (Col × Expr)) (as : List (Col × Agg)) (gs : List GroupingSet) (cs : List (Col × Col)) : Msg :=
  any "AnyResolvedScanProto" "resolved_aggregate_scan_base_node" (any "AnyResolvedAggregateScanBaseProto" "resolved_aggregate_scan_node" (node "ResolvedAggregateScanProto" (one "parent"
    (node "ResolvedAggregateScanBaseProto" (one "parent" (headOf h) ++ one "input_scan" (Say.scan R i) ++ many "group_by_list" (Say.computeds R ks) ++ many "aggregate_list" (Say.aggs R as) ++
      many "grouping_set_list" (Say.groupings gs) ++
      many "grouping_call_list" (cs.map fun c => node "ResolvedGroupingCallProto" (one "group_by_column" (key c.1) ++ one "output_column" (col c.2))))))))

theorem say_readAggregate (h : Head) (i : Scan) (ks : List (Col × Expr)) (as : List (Col × Agg)) : Say.scan R (readAggregate h i ks as) = aggregated R h i ks as [] [] := by
  have : Say.scan R (readAggregate h i ks as) = Say.scan R (.aggregate h i ks as) := by
    unfold readAggregate
    split
    · exact say_keyed hR _ _ _ (by intro _ _ _ _ h; cases h)
    · rfl
  rw [this, Say.scan]; simp [aggregated, Say.groupings, many]

theorem say_grouping (h : Head) (i : Scan) (ks : List (Col × Expr)) (as : List (Col × Agg)) (gs : List GroupingSet) (cs : List (Col × Col)) (b : Scan) :
    Say.scan R (.grouping h i ks as gs cs b) = aggregated R h i ks as gs cs := by rw [Say.scan, undo_all hR]; rfl

theorem say_readAnalytic (h : Head) (i : Scan) (gs : List WinGroup) : Say.scan R (readAnalytic h i gs) = any "AnyResolvedScanProto" "resolved_analytic_scan_node"
    (node "ResolvedAnalyticScanProto" (one "parent" (headOf h) ++ one "input_scan" (Say.scan R i) ++ many "function_group_list" (Say.groups R gs))) := by
  have : Say.scan R (readAnalytic h i gs) = Say.scan R (.analytic h i gs) := by
    unfold readAnalytic
    split
    · exact say_keyed hR _ _ _ (by intro _ _ _ _ h; cases h)
    · rfl
  rw [this, Say.scan]

theorem say_readSetOp {h : Head} (hn : h.notes = []) (k : String) (is : List (Scan × List Col)) (m p : String) :
    Say.scan R (readSetOp { h with notes := if (m, p) = ("BY_POSITION", "STRICT") then [] else [m, p] } k is) = any "AnyResolvedScanProto" "resolved_set_operation_scan_node"
      (node "ResolvedSetOperationScanProto" (one "parent" (headOf h) ++ name "op_type" k ++ many "input_item_list" (Say.items R is) ++ name "column_match_mode" m ++
        name "column_propagation_mode" p)) := by
  have hk : ∀ h : Head, Say.scan R (readSetOp h k is) = Say.scan R (.setOp h k is) := fun h => by
    rcases readSetOp_eq h k is with e | ⟨b, e⟩
    · rw [e]
    · rw [e]; exact say_keyed hR _ _ _ (by intro _ _ _ _ h; cases h)
  obtain ⟨c, o, n⟩ := h
  cases (hn : n = [])
  rw [hk, Say.scan, Say.setOperation]
  by_cases h : (m, p) = ("BY_POSITION", "STRICT")
  · cases h; simp
  · rw [ite_eq_right h]; simp [undo_all hR]

theorem say_readArray (h : Head) (i : Option Scan) (as : List Expr) (es : List Col) (off : Option Col) (on : Option Expr) (out : Bool) :
    Say.scan R (readArray h i as es off on out) = any "AnyResolvedScanProto" "resolved_array_scan_node" (node "ResolvedArrayScanProto"
      (one "parent" (headOf h) ++ opt "input_scan" (Say.scan? R i) ++ many "array_expr_list" (Say.exprs R as) ++ many "element_column_list" (es.map col) ++
        opt "array_offset_column" (off.map fun c => node "ResolvedColumnHolderProto" (one "column" (col c))) ++ opt "join_expr" (Say.expr? R on) ++ flag "is_outer" out)) := by
  have : Say.scan R (readArray h i as es off on out) = Say.scan R (.array h i as es off on out) := by
    rcases readArray_eq h i as es off on out with e | ⟨b, e⟩
    · rw [e]
    · rw [e]; exact say_keyed hR _ _ _ (by intro _ _ _ _ h; cases h)
  rw [this, Say.scan]

theorem say_withs {h : Head} (hn : h.notes = []) (es : List (String × Scan)) (q : Scan) (r : Bool) :
    Say.scan R (.withs { h with notes := if r then ["recursive"] else [] } es q) = any "AnyResolvedScanProto" "resolved_with_scan_node" (node "ResolvedWithScanProto"
      (one "parent" (headOf h) ++ many "with_entry_list" (Say.entries R es) ++ one "query" (Say.scan R q) ++ flag "recursive" r)) := by
  obtain ⟨c, o, n⟩ := h
  cases (hn : n = [])
  cases r <;> simp [Say.scan, undo_all hR, hR]

theorem say_readPivot (h : Head) (i : Scan) (ks : List (Col × Expr)) (as : List Agg) (t : Expr) (vs : List Expr) (cs : List (Col × Int × Int)) :
    Say.scan R (readPivot h i ks as t vs cs) = any "AnyResolvedScanProto" "resolved_pivot_scan_node" (node "ResolvedPivotScanProto"
      (one "parent" (headOf h) ++ one "input_scan" (Say.scan R i) ++ many "group_by_list" (Say.computeds R ks) ++ many "pivot_expr_list" (Say.calls R as) ++ one "for_expr" (Say.expr R t) ++
        many "pivot_value_list" (Say.exprs R vs) ++ many "pivot_column_list" (cs.map pivotColumn))) := by
  have : Say.scan R (readPivot h i ks as t vs cs) = Say.scan R (.pivot h i ks as t vs cs) := by
    rcases readPivot_eq h i ks as t vs cs with e | ⟨b, e⟩
    · rw [e]
    · rw [e]; exact say_keyed hR _ _ _ (by intro _ _ _ _ h; cases h)
  rw [this, Say.scan]

omit hR in
theorem say_table (h : Head) (n a : String) (is : List Nat) : Say.scan R (.table h n a is) = Say.table h n a is none := by rw [Say.scan]

theorem say_version {h : Head} {n a : String} {is : List Nat} {e : Expr} (hn : current (versionName n e) = n) (b : Scan) :
    Say.scan R (.keyed h (writtenVersion h n a is e) b) = Say.table h n a is (some (Say.expr R e)) := by
  rw [say_keyed hR _ _ _ (by intro _ _ _ _ h; cases h), writtenVersion, Say.scan, undo_all hR, hn]

omit hR in
theorem tableRef_inj {n n' : String} (h : tableRef n = tableRef n') : n = n' := field h "name"

omit hR in
theorem table_only {h h' : Head} {n n' a a' : String} {is is' : List Nat} {t t' : Option Msg} (hh : h.Written) (hh' : h'.Written) (e : Say.table h n a is t = Say.table h' n' a' is' t') :
    h = h' ∧ n = n' ∧ a = a' ∧ is = is' ∧ t = t' := by
  have e := (any_inj.1 e).2
  exact ⟨headOf_inj hh hh' (field e "parent"), tableRef_inj (field e "table"), field e "alias", field e "column_index_list", field e "for_system_time_expr"⟩

omit hR in
theorem tag_readAggregate (h i ks as) : scanTag (readAggregate h i ks as) = "resolved_aggregate_scan_base_node" := by unfold readAggregate; split <;> rfl
omit hR in
theorem tag_readAnalytic (h i gs) : scanTag (readAnalytic h i gs) = "resolved_analytic_scan_node" := by unfold readAnalytic; split <;> rfl
omit hR in
theorem tag_readSetOp (h k is) : scanTag (readSetOp h k is) = "resolved_set_operation_scan_node" := by rcases readSetOp_eq h k is with e | ⟨_, e⟩ <;> rw [e] <;> rfl
omit hR in
theorem tag_readArray (h i as es off on out) : scanTag (readArray h i as es off on out) = "resolved_array_scan_node" := by
  rcases readArray_eq h i as es off on out with e | ⟨_, e⟩ <;> rw [e] <;> rfl
omit hR in
theorem tag_readPivot (h i ks as t vs cs) : scanTag (readPivot h i ks as t vs cs) = "resolved_pivot_scan_node" := by
  rcases readPivot_eq h i ks as t vs cs with e | ⟨_, e⟩ <;> rw [e] <;> rfl
/-- What a written scan says holds the name of its kind. -/
theorem say_kind {b : Scan} (hb : b.Written) : ∃ m, Say.scan R b = any "AnyResolvedScanProto" (scanTag b) m := by
  cases hb with
  | table _ _ => exact ⟨_, say_table _ _ _ _⟩
  | version _ hn _ => exact ⟨_, say_version hR hn _⟩
  | aggregate _ _ _ _ _ => rw [tag_readAggregate]; exact ⟨_, say_readAggregate hR _ _ _ _⟩
  | grouping _ _ _ _ _ _ => exact ⟨_, say_grouping hR _ _ _ _ _ _ _⟩
  | analytic _ _ _ _ => rw [tag_readAnalytic]; exact ⟨_, say_readAnalytic hR _ _ _⟩
  | setOp hn _ _ => rw [tag_readSetOp]; exact ⟨_, say_readSetOp hR hn _ _ _ _⟩
  | array _ _ _ _ => rw [tag_readArray]; exact ⟨_, say_readArray hR _ _ _ _ _ _ _⟩
  | withs hn _ _ => exact ⟨_, say_withs hR hn _ _ _⟩
  | pivot _ _ _ _ _ _ _ => rw [tag_readPivot]; exact ⟨_, say_readPivot hR _ _ _ _ _ _ _⟩
  | _ => rw [Say.scan]; exact ⟨_, rfl⟩

/-- Two written scans that say the same are of one kind. -/
theorem same_kind {a b : Scan} (ha : a.Written) (hb : b.Written) (e : Say.scan R a = Say.scan R b) : scanTag a = scanTag b := by
  obtain ⟨m, h⟩ := say_kind hR ha
  obtain ⟨m', h'⟩ := say_kind hR hb
  exact (any_inj.1 (h.symm.trans (e.trans h'))).1

/-- The cases of `hb` in which the kind is another one than `hk` says are closed. -/
macro "kinds " hb:ident hk:ident : tactic => `(tactic| (cases $hb:ident <;> first
  | (exfalso; simp only [scanTag, tag_readAggregate, tag_readAnalytic, tag_readSetOp, tag_readArray, tag_readPivot, writtenVersion, String.reduceEq] at $hk:ident; done)
  | skip))

/-! ### The kinds one by one -/

omit hR in
theorem pivotColumn_inj : Inj pivotColumn := fun a b h => by
  obtain ⟨c, i, j⟩ := a; obtain ⟨c', i', j'⟩ := b
  rw [show c = c' from col_inj _ _ (field h "column"), show i = i' from field h "pivot_expr_index", show j = j' from field h "pivot_value_index"]

omit hR in
theorem literal_of {l : Expr} (hl : l.Written) (ht : exprTag l = "resolved_literal_node") : ∃ t v x i, l = .lit t v x i ∧ v.Written := by
  cases hl with
  | lit h => exact ⟨_, _, _, _, rfl, h⟩
  | call h _ => rw [h] at ht; exact absurd ht (by decide)
  | cast h _ _ _ => unfold castExpr at h; split at h <;> cases h <;> simp [exprTag, writtenCall, castFormatName, typeLengthName, typeDigitsName] at ht
  | json _ => simp [exprTag, writtenCall, castFormatName, typeLengthName, typeDigitsName, jsonFieldName] at ht
  | _ => exact absurd ht (by simp [exprTag])

omit hR in
theorem labels_only : ∀ {as bs : List Expr}, (∀ l ∈ as, l.Written) → (∀ l ∈ as, exprTag l = "resolved_literal_node") → (∀ l ∈ bs, l.Written) → (∀ l ∈ bs, exprTag l = "resolved_literal_node") →
    as.map label = bs.map label → as = bs
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by simp at h
  | a :: as, b :: bs, h1, h2, h3, h4, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨t, v, x, i, rfl, hv⟩ := literal_of (h1 a (.head _)) (h2 a (.head _))
    obtain ⟨t', v', x', i', rfl, hv'⟩ := literal_of (h3 b (.head _)) (h4 b (.head _))
    obtain ⟨rfl, rfl, rfl, rfl⟩ := literal_inj hv hv' h.1
    rw [labels_only (fun l h => h1 l (.tail _ h)) (fun l h => h2 l (.tail _ h)) (fun l h => h3 l (.tail _ h)) (fun l h => h4 l (.tail _ h)) h.2]

theorem singleRow_only {h : Head} (ha : Scan.Written (.singleRow h)) (hh : h.Written) :
    OnlyS R (.singleRow h) := fun b hb e => by
  have hk := same_kind hR ha hb e
  kinds hb hk
  case singleRow h' hh' =>
    rw [Say.scan, Say.scan] at e
    rw [headOf_inj hh hh' (field (any_inj.1 e).2 "parent")]

theorem table_scan_only {h : Head} {n a : String} {is : List Nat} (ha : Scan.Written (.table h n a is)) (hh : h.Written) : OnlyS R (.table h n a is) := fun b hb e => by
  have hk := same_kind hR ha hb e
  rw [say_table] at e
  kinds hb hk
  case table h' n' a' is' hh' _ =>
    rw [say_table] at e
    obtain ⟨rfl, rfl, rfl, rfl, _⟩ := table_only hh hh' e
    rfl
  case version h' n' a' is' x hh' hn' _ =>
    rw [say_version hR hn'] at e
    exact absurd (table_only hh hh' e).2.2.2.2 (by simp)

theorem version_only {h : Head} {n a : String} {is : List Nat} {x : Expr} (ha : Scan.Written (.keyed h (writtenVersion h n a is x) (.table h (versionName n x) a is))) (hh : h.Written)
    (hn : current (versionName n x) = n) (hx : OnlyE R x) : OnlyS R (.keyed h (writtenVersion h n a is x) (.table h (versionName n x) a is)) := fun b hb e => by
  have hk := same_kind hR ha hb e
  rw [say_version hR hn] at e
  kinds hb hk
  case table h' n' a' is' hh' _ =>
    rw [say_table] at e
    exact absurd (table_only hh hh' e).2.2.2.2 (by simp)
  case version h' n' a' is' x' hh' hn' hx' =>
    rw [say_version hR hn'] at e
    obtain ⟨rfl, rfl, rfl, rfl, e'⟩ := table_only hh hh' e
    rw [hx x' hx' (Option.some.inj e')]

theorem filter_only {h : Head} {i : Scan} {p : Expr} (ha : Scan.Written (.filter h i p)) (hh : h.Written) (hi : OnlyS R i) (hp : OnlyE R p) :
    OnlyS R (.filter h i p) := fun b hb e => by
  have hk := same_kind hR ha hb e
  kinds hb hk
  case filter h' i' p' hh' hi' hp' =>
    rw [Say.scan, Say.scan] at e
    have e := (any_inj.1 e).2
    rw [headOf_inj hh hh' (field e "parent"), hi i' hi' (field e "input_scan"), hp p' hp' (field e "filter_expr")]

theorem project_only {h : Head} {cs : List (Col × Expr)} {i : Scan} (ha : Scan.Written (.project h cs i)) (hh : h.Written) (hc : ∀ c ∈ cs, OnlyE R c.2) (hi : OnlyS R i) :
    OnlyS R (.project h cs i) := fun b hb e => by
  have hk := same_kind hR ha hb e
  kinds hb hk
  case project h' cs' i' hh' hc' hi' =>
    rw [Say.scan, Say.scan] at e
    have e := (any_inj.1 e).2
    rw [headOf_inj hh hh' (field e "parent"), hi i' hi' (field e "input_scan"), computeds_only hc hc' (field e "expr_list")]

theorem join_only {h : Head} {k : String} {l r : Scan} {on : Option Expr} {u : Bool} (ha : Scan.Written (.join h k l r on u)) (hh : h.Written) (hl : OnlyS R l) (hr : OnlyS R r) (ho : ∀ x, on = some x → OnlyE R x) :
    OnlyS R (.join h k l r on u) := fun b hb e => by
  have hk := same_kind hR ha hb e
  kinds hb hk
  case join h' k' l' r' on' u' hh' hl' hr' ho' =>
    rw [Say.scan, Say.scan] at e
    have e := (any_inj.1 e).2
    rw [headOf_inj hh hh' (field e "parent"), show k = k' from field e "join_type", hl l' hl' (field e "left_scan"), hr r' hr' (field e "right_scan"), expr?_only ho ho' (field e "join_expr"), show u = u' from field e "has_using"]

omit hR in
theorem aggregated_only {h h' : Head} {i i' : Scan} {ks ks' : List (Col × Expr)} {as as' : List (Col × Agg)} {gs gs' : List GroupingSet} {cs cs' : List (Col × Col)} (hh : h.Written)
    (hh' : h'.Written) (hi : OnlyS R i) (hi' : i'.Written) (hk : ∀ k ∈ ks, OnlyE R k.2) (hk' : ∀ k ∈ ks', k.2.Written) (ha : ∀ a ∈ as, OnlyA R a.2) (ha' : ∀ a ∈ as', a.2.Written)
    (e : aggregated R h i ks as gs cs = aggregated R h' i' ks' as' gs' cs') : h = h' ∧ i = i' ∧ ks = ks' ∧ as = as' ∧ gs = gs' ∧ cs = cs' := by
  have e := field (any_inj.1 (any_inj.1 e).2).2 "parent"
  refine ⟨headOf_inj hh hh' (field e "parent"), hi i' hi' (field e "input_scan"), computeds_only hk hk' (field e "group_by_list"), aggs_only ha ha' (field e "aggregate_list"),
    groupings_inj gs gs' (field e "grouping_set_list"), (List.map_inj_right fun x y e => ?_).1 (field e "grouping_call_list")⟩
  obtain ⟨a, b⟩ := x; obtain ⟨a', b'⟩ := y
  rw [show a = a' from key_inj _ _ (field e "group_by_column"), show b = b' from col_inj _ _ (field e "output_column")]

theorem aggregate_only {h : Head} {i : Scan} {ks : List (Col × Expr)} {as : List (Col × Agg)} (ha : Scan.Written (readAggregate h i ks as)) (hh : h.Written) (hi : OnlyS R i) (hks : ∀ k ∈ ks, OnlyE R k.2) (has : ∀ a ∈ as, OnlyA R a.2) :
    OnlyS R (readAggregate h i ks as) := fun b hb e => by
  have hk := same_kind hR ha hb e
  rw [say_readAggregate hR] at e
  kinds hb hk
  case aggregate h' i' ks' as' hh' _ hi' hk' ha' =>
    rw [say_readAggregate hR] at e
    obtain ⟨rfl, rfl, rfl, rfl, _⟩ := aggregated_only hh hh' hi hi' hks hk' has ha' e
    rfl
  case grouping h' i' ks' as' gs' cs' hh' hn _ hi' hk' ha' =>
    rw [say_grouping hR] at e
    obtain ⟨_, _, _, _, rfl, rfl⟩ := aggregated_only hh hh' hi hi' hks hk' has ha' e
    exact absurd ⟨rfl, rfl⟩ hn

theorem grouping_only {h : Head} {i : Scan} {ks : List (Col × Expr)} {as : List (Col × Agg)} {gs : List GroupingSet} {cs : List (Col × Col)} (ha : Scan.Written (.grouping h i ks as gs cs (groupingBody h i ks as gs cs)))
    (hn : ¬(gs = [] ∧ cs = [])) (hh : h.Written) (hi : OnlyS R i) (hks : ∀ k ∈ ks, OnlyE R k.2) (has : ∀ a ∈ as, OnlyA R a.2) :
    OnlyS R (.grouping h i ks as gs cs (groupingBody h i ks as gs cs)) := fun b hb e => by
  have hk := same_kind hR ha hb e
  rw [say_grouping hR] at e
  kinds hb hk
  case aggregate h' i' ks' as' hh' _ hi' hk' ha' =>
    rw [say_readAggregate hR] at e
    obtain ⟨_, _, _, _, rfl, rfl⟩ := aggregated_only hh hh' hi hi' hks hk' has ha' e
    exact absurd ⟨rfl, rfl⟩ hn
  case grouping h' i' ks' as' gs' cs' hh' _ _ hi' hk' ha' =>
    rw [say_grouping hR] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := aggregated_only hh hh' hi hi' hks hk' has ha' e
    rfl

theorem analytic_only {h : Head} {i : Scan} {gs : List WinGroup} (ha : Scan.Written (readAnalytic h i gs)) (hh : h.Written) (hi : OnlyS R i) (hg : ∀ g ∈ gs, OnlyG R g) :
    OnlyS R (readAnalytic h i gs) := fun b hb e => by
  have hk := same_kind hR ha hb e
  kinds hb hk
  case analytic h' i' gs' hh' _ hi' hg' =>
    rw [say_readAnalytic hR, say_readAnalytic hR] at e
    have e := (any_inj.1 e).2
    have e1 := field e "function_group_list"
    rw [say_groups, say_groups] at e1
    rw [headOf_inj hh hh' (field e "parent"), hi i' hi' (field e "input_scan"), map_only hg hg' e1]

theorem setOp_only {h : Head} {k : String} {is : List (Scan × List Col)} {m p : String} (ha : Scan.Written (readSetOp { h with notes := if (m, p) = ("BY_POSITION", "STRICT") then [] else [m, p] } k is)) (hn : h.notes = []) (hi : ∀ i ∈ is, OnlyS R i.1) :
    OnlyS R (readSetOp { h with notes := if (m, p) = ("BY_POSITION", "STRICT") then [] else [m, p] } k is) := fun b hb e => by
  have hk := same_kind hR ha hb e
  kinds hb hk
  case setOp h' k' is' m' p' hn' _ hi' =>
    rw [say_readSetOp hR hn, say_readSetOp hR hn'] at e
    have e := (any_inj.1 e).2
    cases headOf_inj (.inl hn) (.inl hn') (field e "parent")
    rw [show k = k' from field e "op_type", items_only hi hi' (field e "input_item_list"), show m = m' from field e "column_match_mode", show p = p' from field e "column_propagation_mode"]

theorem array_only {h : Head} {i : Option Scan} {as : List Expr} {es : List Col} {off : Option Col} {on : Option Expr} {out : Bool} (ha : Scan.Written (readArray h i as es off on out)) (hh : h.Written) (hi : ∀ s, i = some s → OnlyS R s) (has : ∀ a ∈ as, OnlyE R a) (ho : ∀ x, on = some x → OnlyE R x) :
    OnlyS R (readArray h i as es off on out) := fun b hb e => by
  have hk := same_kind hR ha hb e
  kinds hb hk
  case array h' i' as' es' off' on' out' hh' hi' ha' ho' =>
    rw [say_readArray hR, say_readArray hR] at e
    have e := (any_inj.1 e).2
    have e1 := field e "input_scan"
    have e2 := field e "array_expr_list"
    have e3 := field e "array_offset_column"
    rw [say_scan?, say_scan?] at e1
    rw [say_exprs, say_exprs] at e2
    have hf : off = off' := opt_only (P := fun _ => True) (fun x _ y _ e => col_inj _ _ (field e "column")) (fun _ _ => trivial) e3
    rw [headOf_inj hh hh' (field e "parent"), opt_only hi hi' e1, exprs_only has ha' e2, map_inj col_inj (show es.map col = es'.map col from field e "element_column_list"), hf, expr?_only ho ho' (field e "join_expr"),
      show out = out' from field e "is_outer"]

theorem withs_only {h : Head} {es : List (String × Scan)} {q : Scan} {r : Bool} (ha : Scan.Written (.withs { h with notes := if r then ["recursive"] else [] } es q)) (hn : h.notes = []) (he : ∀ e ∈ es, OnlyS R e.2) (hq : OnlyS R q) :
    OnlyS R (.withs { h with notes := if r then ["recursive"] else [] } es q) := fun b hb e => by
  have hk := same_kind hR ha hb e
  kinds hb hk
  case withs h' es' q' r' hn' he' hq' =>
    rw [say_withs hR hn, say_withs hR hn'] at e
    have e := (any_inj.1 e).2
    cases headOf_inj (.inl hn) (.inl hn') (field e "parent")
    rw [entries_only he he' (field e "with_entry_list"), hq q' hq' (field e "query"), show r = r' from field e "recursive"]

theorem withRef_only {h : Head} {n : String} (ha : Scan.Written (.withRef h n)) (hh : h.Written) :
    OnlyS R (.withRef h n) := fun b hb e => by
  have hk := same_kind hR ha hb e
  kinds hb hk
  case withRef h' n' hh' =>
    rw [Say.scan, Say.scan] at e
    have e := (any_inj.1 e).2
    rw [headOf_inj hh hh' (field e "parent"), show n = n' from field e "with_query_name"]

theorem recursive_only {h : Head} {x s : Scan} {bs ss : List Col} (ha : Scan.Written (.recursive h [(x, bs)] [(s, ss)])) (hh : h.Written) (hx : OnlyS R x) (hs : OnlyS R s) :
    OnlyS R (.recursive h [(x, bs)] [(s, ss)]) := fun b hb e => by
  have hk := same_kind hR ha hb e
  kinds hb hk
  case recursive h' x' s' bs' ss' hh' hx' hs' =>
    rw [Say.scan, Say.scan] at e
    have e := (any_inj.1 e).2
    have e1 := field e "non_recursive_term"
    have e2 := field e "recursive_term"
    rw [headOf_inj hh hh' (field e "parent"), hx x' hx' (field e1 "scan"), map_inj col_inj (show bs.map col = bs'.map col from field e1 "output_column_list"), hs s' hs' (field e2 "scan"),
      map_inj col_inj (show ss.map col = ss'.map col from field e2 "output_column_list")]

theorem recursiveRef_only {h : Head} (ha : Scan.Written (.recursiveRef h)) (hh : h.Written) :
    OnlyS R (.recursiveRef h) := fun b hb e => by
  have hk := same_kind hR ha hb e
  kinds hb hk
  case recursiveRef h' hh' =>
    rw [Say.scan, Say.scan] at e
    have e := (any_inj.1 e).2
    rw [headOf_inj hh hh' (field e "parent")]

theorem pivot_only {h : Head} {i : Scan} {ks : List (Col × Expr)} {as : List Agg} {t : Expr} {vs : List Expr} {cs : List (Col × Int × Int)} (ha : Scan.Written (readPivot h i ks as t vs cs)) (hh : h.Written) (hi : OnlyS R i) (hks : ∀ k ∈ ks, OnlyE R k.2) (has : ∀ a ∈ as, OnlyA R a) (ht : OnlyE R t) (hv : ∀ v ∈ vs, OnlyE R v) :
    OnlyS R (readPivot h i ks as t vs cs) := fun b hb e => by
  have hk := same_kind hR ha hb e
  kinds hb hk
  case pivot h' i' ks' as' t' vs' cs' hh' _ hi' hk' ha' ht' hv' =>
    rw [say_readPivot hR, say_readPivot hR] at e
    have e := (any_inj.1 e).2
    have e1 := field e "pivot_expr_list"
    have e2 := field e "pivot_value_list"
    rw [say_calls, say_calls] at e1
    rw [say_exprs, say_exprs] at e2
    rw [headOf_inj hh hh' (field e "parent"), hi i' hi' (field e "input_scan"), computeds_only hks hk' (field e "group_by_list"), map_only has ha' e1, ht t' ht' (field e "for_expr"), exprs_only hv hv' e2,
      map_inj pivotColumn_inj (show cs.map pivotColumn = cs'.map pivotColumn from field e "pivot_column_list")]

theorem unpivot_only {h : Head} {i : Scan} {vs : List Col} {c : Col} {ls : List Expr} {as : List (List Col)} {ps : List (Col × Expr)} {n : Bool} (ha : Scan.Written (.unpivot h i vs c ls as ps n)) (hh : h.Written) (hi : OnlyS R i) (hl : ∀ l ∈ ls, Expr.Written l) (ht : ∀ l ∈ ls, exprTag l = "resolved_literal_node") (hp : ∀ p ∈ ps, OnlyE R p.2) :
    OnlyS R (.unpivot h i vs c ls as ps n) := fun b hb e => by
  have hk := same_kind hR ha hb e
  kinds hb hk
  case unpivot h' i' vs' c' ls' as' ps' n' hh' hi' hl' ht' hp' =>
    rw [Say.scan, Say.scan] at e
    have e := (any_inj.1 e).2
    have e1 := field e "unpivot_arg_list"
    have hs : as = as' := (List.map_inj_right fun x y e => map_inj key_inj (show x.map key = y.map key from field e "column_list")).1 e1
    rw [headOf_inj hh hh' (field e "parent"), hi i' hi' (field e "input_scan"), map_inj col_inj (show vs.map col = vs'.map col from field e "value_column_list"), col_inj c c' (field e "label_column"),
      labels_only hl ht hl' ht' (field e "label_list"), hs, computeds_only hp hp' (field e "projected_input_column_list"), show n = n' from field e "include_nulls"]

theorem sample_only {h : Head} {i : Scan} {m : String} {z : Expr} {u : String} (ha : Scan.Written (.sample h i m z u)) (hh : h.Written) (hi : OnlyS R i) (hz : OnlyE R z) :
    OnlyS R (.sample h i m z u) := fun b hb e => by
  have hk := same_kind hR ha hb e
  kinds hb hk
  case sample h' i' m' z' u' hh' hi' hz' =>
    rw [Say.scan, Say.scan] at e
    have e := (any_inj.1 e).2
    rw [headOf_inj hh hh' (field e "parent"), hi i' hi' (field e "input_scan"), show m = m' from field e "method", hz z' hz' (field e "size"), show u = u' from field e "unit"]

theorem orderBy_only {h : Head} {i : Scan} {is : List OrderItem} (ha : Scan.Written (.orderBy h i is)) (hh : h.Written) (hi : OnlyS R i) :
    OnlyS R (.orderBy h i is) := fun b hb e => by
  have hk := same_kind hR ha hb e
  kinds hb hk
  case orderBy h' i' is' hh' hi' =>
    rw [Say.scan, Say.scan] at e
    have e := (any_inj.1 e).2
    rw [headOf_inj hh hh' (field e "parent"), hi i' hi' (field e "input_scan"), map_inj order_inj (show is.map Say.order = is'.map Say.order from field e "order_by_item_list")]

theorem limit_only {h : Head} {i : Scan} {l o : Option Expr} (ha : Scan.Written (.limit h i l o)) (hh : h.Written) (hi : OnlyS R i) (hl : ∀ x, l = some x → OnlyE R x) (ho : ∀ x, o = some x → OnlyE R x) :
    OnlyS R (.limit h i l o) := fun b hb e => by
  have hk := same_kind hR ha hb e
  kinds hb hk
  case limit h' i' l' o' hh' hi' hl' ho' =>
    rw [Say.scan, Say.scan] at e
    have e := (any_inj.1 e).2
    rw [headOf_inj hh hh' (field e "parent"), hi i' hi' (field e "input_scan"), expr?_only hl hl' (field e "limit"), expr?_only ho ho' (field e "offset")]

/-- What an argument of a table function says. -/
def argumentSaid (R : List Rewrite) : TvfArg → Msg
  | .scalar e => argument (some (Say.expr R e)) none none []
  | .relation s cs => argument none (some (Say.scan R s)) none cs
  | .model n i => argument none none (some (n, i)) []

def OnlyT (R : List Rewrite) (a : TvfArg) : Prop := ∀ b, b.Written → argumentSaid R a = argumentSaid R b → a = b

omit hR in
theorem say_argumentsOf (as : List TvfArg) : Say.arguments R as = as.map (argumentSaid R) := by
  rw [say_arguments]; exact List.map_congr_left fun a _ => by cases a <;> rfl

theorem tvf_only {h : Head} {n a : String} {rs : List Kept} {o : List (String × Ty)} {as : List TvfArg} {is : List Nat} {g : Sig} (ha : Scan.Written (.tvf h n a rs o as is g)) (hh : h.Written)
    (hs : ∀ a ∈ as, OnlyT R a) : OnlyS R (.tvf h n a rs o as is g) := fun b hb e => by
  have hk := same_kind hR ha hb e
  kinds hb hk
  case tvf h' n' a' rs' o' as' is' g' hh' hs' =>
    rw [Say.scan, Say.scan] at e
    have e := (any_inj.1 e).2
    have e1 := field e "tvf"
    have e2 := field e "signature"
    have e3 := field e "argument_list"
    have e4 := field e2 "output_schema"
    rw [say_argumentsOf, say_argumentsOf] at e3
    rw [headOf_inj hh hh' (field e "parent"), show n = n' from field e1 "name", show a = a' from field e "alias",
      map_inj kept_inj (show rs.map (·.msg) = rs'.map (·.msg) from field e2 "argument"), map_inj outColumn_inj (show o.map outColumn = o'.map outColumn from field e4 "column"),
      map_only hs hs' e3, show is = is' from field e "column_index_list", sig_inj g g' (field e "function_call_signature")]

omit hR in
theorem argument_eq {e e' s s' : Option Msg} {m m' : Option (String × Int)} {c c' : List Col} (h : argument e s m c = argument e' s' m' c') : e = e' ∧ s = s' ∧ m = m' ∧ c = c' := by
  have h1 := field h "model"
  refine ⟨field h "expr", field h "scan", ?_, map_inj col_inj (show c.map col = c'.map col from field h "argument_column_list")⟩
  refine opt_only (P := fun _ => True) (fun x _ y _ e => ?_) (fun _ _ => trivial) h1
  obtain ⟨n, i⟩ := x; obtain ⟨n', i'⟩ := y
  have e := field e "model"
  rw [show n = n' from field e "name", show i = i' from field e "serialization_id"]

/-! ## Every depth -/

set_option linter.unusedSectionVars false in
mutual
/-- 題名: 読み取りが付け加えた部分が定義どおりの式は、公式の名前で言うことだけで決まる

変数:
* `R` — もとに戻す書き方。すべてを含む
* `a` — 式 -/
theorem expr_unique {a : Expr} : a.Written → OnlyE R a
  | .lit h => lit_only hR h
  | .col => col_only hR
  | .call h ha => call_only hR h fun a m => expr_unique (ha a m)
  | .cast h ha hf hz => castOf_only hR h (expr_unique ha) (fun x e => expr_unique (hf x e)) fun x e => expr_unique (hz x e)
  | .json h => json_only hR (expr_unique h)
  | .makeStruct h => makeStruct_only hR fun a m => expr_unique (h a m)
  | .getField h => getField_only hR (expr_unique h)
  | .withExpr hv h => withExpr_only hR (fun v m => expr_unique (hv v m)) (expr_unique h)
  | .subquery hi hs => subquery_only hR (fun x e => expr_unique (hi x e)) (scan_unique hs)
theorem agg_unique {a : Agg} : a.Written → OnlyA R a
  | .mk hk hf ha hh hl => agg_only hR hk hf (fun a m => expr_unique (ha a m)) (fun y e => expr_unique (hh y e)) fun x e => expr_unique (hl x e)
  | .extreme hf hs hk hx hy hl => by_only hR hf hs hk (expr_unique hx) (expr_unique hy) fun x e => expr_unique (hl x e)
theorem bound_unique {a : Bound} : a.Written → OnlyB R a
  | .mk h => bound_only fun x e => expr_unique (h x e)
theorem win_unique {a : Win} : a.Written → OnlyW R a
  | .mk ha h1 h2 => win_only hR (fun a m => expr_unique (ha a m)) (fun x e => bound_unique (h1 x e)) fun x e => bound_unique (h2 x e)
theorem group_unique {a : WinGroup} : a.Written → OnlyG R a
  | .mk h => group_only fun f m => win_unique (h f m)
theorem argument_unique {a : TvfArg} : a.Written → OnlyT R a
  | .scalar h => fun b hb e => by
    cases hb with
    | scalar hx => rw [expr_unique h _ hx (Option.some.inj (argument_eq e).1)]
    | _ => exact absurd (argument_eq e).1 nofun
  | .relation h => fun b hb e => by
    cases hb with
    | scalar _ => exact absurd (argument_eq e).1 nofun
    | relation hs => rw [scan_unique h _ hs (Option.some.inj (argument_eq e).2.1), (argument_eq e).2.2.2]
    | model => exact absurd (argument_eq e).2.1 nofun
  | .model => fun b hb e => by
    cases hb with
    | scalar _ => exact absurd (argument_eq e).1 nofun
    | relation _ => exact absurd (argument_eq e).2.1 nofun
    | model => cases (argument_eq e).2.2.1; rfl
/-- 題名: 読み取りが付け加えた部分が定義どおりの走査は、公式の名前で言うことだけで決まる

変数:
* `R` — もとに戻す書き方。すべてを含む
* `a` — 走査 -/
theorem scan_unique {a : Scan} : a.Written → OnlyS R a
  | .singleRow h => singleRow_only hR (.singleRow h) h
  | .table h hn => table_scan_only hR (.table h hn) h
  | .version h hn hx => version_only hR (.version h hn hx) h hn (expr_unique hx)
  | .filter h hi hp => filter_only hR (.filter h hi hp) h (scan_unique hi) (expr_unique hp)
  | .project h hc hi => project_only hR (.project h hc hi) h (fun c m => expr_unique (hc c m)) (scan_unique hi)
  | .join h hl hr ho => join_only hR (.join h hl hr ho) h (scan_unique hl) (scan_unique hr) fun x e => expr_unique (ho x e)
  | .aggregate h hg hi hk ha => aggregate_only hR (.aggregate h hg hi hk ha) h (scan_unique hi) (fun k m => expr_unique (hk k m)) fun a m => agg_unique (ha a m)
  | .grouping h hn hg hi hk ha => grouping_only hR (.grouping h hn hg hi hk ha) hn h (scan_unique hi) (fun k m => expr_unique (hk k m)) fun a m => agg_unique (ha a m)
  | .analytic h ha hi hg => analytic_only hR (.analytic h ha hi hg) h (scan_unique hi) fun g m => group_unique (hg g m)
  | .setOp hn ha hi => setOp_only hR (.setOp hn ha hi) hn fun i m => scan_unique (hi i m)
  | .array h hi ha ho => array_only hR (.array h hi ha ho) h (fun s e => scan_unique (hi s e)) (fun a m => expr_unique (ha a m)) fun x e => expr_unique (ho x e)
  | .withs hn he hq => withs_only hR (.withs hn he hq) hn (fun e m => scan_unique (he e m)) (scan_unique hq)
  | .withRef h => withRef_only hR (.withRef h) h
  | .recursive h hb hs => recursive_only hR (.recursive h hb hs) h (scan_unique hb) (scan_unique hs)
  | .recursiveRef h => recursiveRef_only hR (.recursiveRef h) h
  | .tvf h ha => tvf_only hR (.tvf h ha) h fun a m => argument_unique (ha a m)
  | .pivot h hp hi hk ha ht hv => pivot_only hR (.pivot h hp hi hk ha ht hv) h (scan_unique hi) (fun k m => expr_unique (hk k m)) (fun a m => agg_unique (ha a m)) (expr_unique ht)
      fun v m => expr_unique (hv v m)
  | .unpivot h hi hl ht hp => unpivot_only hR (.unpivot h hi hl ht hp) h (scan_unique hi) hl ht fun p m => expr_unique (hp p m)
  | .sample h hi hz => sample_only hR (.sample h hi hz) h (scan_unique hi) (expr_unique hz)
  | .orderBy h hi => orderBy_only hR (.orderBy h hi) h (scan_unique hi)
  | .limit h hi hl ho => limit_only hR (.limit h hi hl ho) h (scan_unique hi) (fun x e => expr_unique (hl x e)) fun x e => expr_unique (ho x e)
end

omit hR in
/-- 題名: 1 つの答えが言う問い合わせは、読み取りが付け加えた部分が定義どおりのものに限れば、1 つである

**答えが木を言うという関係は、この条件のもとで、問い合わせの意味を定める。** `ORDER BY` のキー、書式や桁の付いた `CAST` の内側の型、添えた本体のどれを取り違えた木も、同じ答えの言う
問い合わせではない。

変数:
* `vol` — 同じ引数に違う値を返しうる関数。そのような項目のある結合を書き直さないときは「なし」
* `m` — 答え
* `s`、`s'` — 問い合わせ -/
theorem says_unique {vol : Option (Fn → Bool)} {m : Msg} {s s' : Stmt} (h : Says leftOut m s) (h' : Says leftOut m s') (w : s.Written vol) (w' : s'.Written vol) : s = s' := by
  obtain ⟨o, q, r⟩ := s; obtain ⟨o', q', r'⟩ := s'
  obtain ⟨rfl, t, ht, e1⟩ := w
  obtain ⟨rfl, t', ht', e2⟩ := w'
  have key : ∀ t : Scan, Say.scan leftOut.rewrites (t.finished vol) = Say.scan leftOut.rewrites t := by
    intro t
    cases vol with
    | none => rfl
    | some v => exact Scan.say_again leftOut_rewrites t []
  cases (show q = _ from e1); cases (show q' = _ from e2)
  have h := (any_inj.1 (field (h.symm.trans h') "resolved_statement")).2
  have h1 := field h "query"
  rw [key t, key t'] at h1
  have h2 := field h "output_column_list"
  have ho : o = o' := by
    refine (List.map_inj_right fun x y e => ?_).1 h2
    obtain ⟨n, c⟩ := x; obtain ⟨n', c'⟩ := y
    rw [show n = n' from field e "name", show c = c' from col_inj _ _ (field e "column")]
  rw [ho, scan_unique leftOut_rewrites ht t' ht' h1]

end

end Flowtract.GoogleSql.Tree
