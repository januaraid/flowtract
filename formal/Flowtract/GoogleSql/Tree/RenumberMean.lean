import Flowtract.GoogleSql.Tree.Renumber

/-!
# Flowtract.GoogleSql.Tree.RenumberMean — other column numbers, the same outcomes

`Expr.ev_renumber` and `Scan.ev_renumber`: an expression and a query have the same outcomes when every number in them, in the rows and in what WITH names is replaced by another
(`Renumber`), nested queries included. One direction is a walk through all rules of the meaning; the other is the same walk with the numbers put back (`Expr.renumber_back`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err)

variable {π : Renumber}

/-! ## Rows -/

theorem renumber_at (r : Asn) (i : ColId) : r.renumber π (π.to i) = r i := by simp only [Asn.renumber, π.back_to]

theorem empty_renumber : Asn.empty.renumber π = Asn.empty := rfl

theorem with_renumber (a b : Asn) : (a.with b).renumber π = (a.renumber π).with (b.renumber π) := rfl

theorem of_renumber : ∀ (ids : List ColId) (vs : List Value), (Asn.of ids vs).renumber π = Asn.of (ids.map π.to) vs
  | [], vs => by cases vs <;> rfl
  | i :: ids, [] => rfl
  | i :: ids, v :: vs => by
    funext j
    have h := congrFun (of_renumber ids vs) j
    simp only [Asn.renumber] at h ⊢
    simp only [Asn.of, List.map_cons, h]
    have : π.back j = i ↔ j = π.to i := ⟨fun h => by rw [← h, π.to_back], fun h => by rw [h, π.back_to]⟩
    simp only [this]

theorem only_renumber (ids : List ColId) (a : Asn) : (a.only ids).renumber π = (a.renumber π).only (ids.map π.to) := by
  funext j
  have : j ∈ ids.map π.to ↔ π.back j ∈ ids :=
    ⟨fun h => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h; rwa [π.back_to], fun h => List.mem_map.2 ⟨_, h, π.to_back j⟩⟩
  simp only [Asn.renumber, Asn.only, this]

theorem vals_renumber (a : Asn) (ids : List ColId) : (a.renumber π).vals (ids.map π.to) = a.vals ids := by
  simp only [Asn.vals, List.mapM_map, Function.comp_def, renumber_at]

theorem allVals_renumber (l : List Asn) (ids : List ColId) : (l.map (Asn.renumber π)).mapM (Asn.vals · (ids.map π.to)) = l.mapM (Asn.vals · ids) := by
  simp only [List.mapM_map, Function.comp_def, vals_renumber]

theorem ids_renumber (cs : List Col) : (cs.map (Col.renumber π)).map (·.id) = (cs.map (·.id)).map π.to := by
  simp only [List.map_map, Function.comp_def, Col.renumber]

theorem kept_renumber (cs : List Col) : kept (cs.map (Col.renumber π)) = (kept cs).map (Col.renumber π) := by
  simp only [kept, List.filter_map, Function.comp_def, Col.renumber]

theorem head_ids (h : Head) : (h.renumber π).ids = h.ids.map π.to := by
  simp only [Head.ids, Head.cols, Head.renumber, kept_renumber, ids_renumber]

theorem head_at (h : Head) (is : List Nat) : (h.renumber π).at is = h.at is := by
  simp only [Head.at, Head.renumber, List.zip_map_left, List.filter_map, List.map_map, Function.comp_def, Col.renumber, Prod.map]
  rfl

theorem rowsOf_renumber (h : Head) (rows : List (List Value)) : (rows.map (Asn.of h.ids)).map (Asn.renumber π) = rows.map (Asn.of (h.renumber π).ids) := by
  simp only [List.map_map, Function.comp_def, of_renumber, head_ids]

theorem nullRow_renumber (h : Head) : (nullRow h).renumber π = nullRow (h.renumber π) := by
  simp only [nullRow, of_renumber, head_ids, List.map_map, Function.comp_def]

/-! ## Parts of an expression -/

theorem Expr.renumbers_eq : ∀ as : List Expr, Expr.renumbers π as = as.map (Expr.renumber π)
  | [] => by simp only [Expr.renumbers, List.map_nil]
  | a :: as => by simp only [Expr.renumbers, List.map_cons, Expr.renumbers_eq as]
theorem Agg.renumbers_eq : ∀ as : List Agg, Agg.renumbers π as = as.map (Agg.renumber π)
  | [] => by simp only [Agg.renumbers, List.map_nil]
  | a :: as => by simp only [Agg.renumbers, List.map_cons, Agg.renumbers_eq as]
theorem Expr.renumberColumns_eq : ∀ cs : List (Col × Expr), Expr.renumberColumns π cs = cs.map fun c => (c.1.renumber π, c.2.renumber π)
  | [] => by simp only [Expr.renumberColumns, List.map_nil]
  | (c, a) :: as => by simp only [Expr.renumberColumns, List.map_cons, Expr.renumberColumns_eq as]
theorem Agg.renumberColumns_eq : ∀ cs : List (Col × Agg), Agg.renumberColumns π cs = cs.map fun c => (c.1.renumber π, c.2.renumber π)
  | [] => by simp only [Agg.renumberColumns, List.map_nil]
  | (c, a) :: as => by simp only [Agg.renumberColumns, List.map_cons, Agg.renumberColumns_eq as]
theorem Scan.renumberSides_eq : ∀ is : List (Scan × List Col), Scan.renumberSides π is = is.map fun i => (i.1.renumber π, i.2.map (Col.renumber π))
  | [] => by simp only [Scan.renumberSides, List.map_nil]
  | (c, a) :: as => by simp only [Scan.renumberSides, List.map_cons, Scan.renumberSides_eq as]
theorem WinGroup.renumberWins_eq : ∀ ws : List (Col × Win), WinGroup.renumberWins π ws = ws.map fun c => (c.1.renumber π, c.2.renumber π)
  | [] => by simp only [WinGroup.renumberWins, List.map_nil]
  | (c, a) :: as => by simp only [WinGroup.renumberWins, List.map_cons, WinGroup.renumberWins_eq as]

theorem partOf_renumber (a : Expr) : partOf (a.renumber π) = partOf a := by
  cases a with
  | subquery t k ps i s => cases i <;> simp only [Expr.renumber, partOf]
  | _ => simp only [Expr.renumber, partOf]

theorem type_renumber (a : Expr) : (a.renumber π).type = a.type := by
  cases a with
  | subquery t k ps i s => cases i <;> simp only [Expr.renumber, Expr.type]
  | _ => simp only [Expr.renumber, Expr.type, Col.renumber]

theorem head_renumber (s : Scan) : (s.renumber π).head = s.head.renumber π := by
  cases s with
  | join h k l r on u => cases on <;> simp only [Scan.renumber, Scan.head]
  | array h i as es off on out => cases i <;> cases on <;> simp only [Scan.renumber, Scan.head]
  | _ => simp only [Scan.renumber, Scan.head]

theorem renumbers_length (as : List Expr) : (Expr.renumbers π as).length = as.length := by rw [Expr.renumbers_eq, List.length_map]

theorem valueArgs_renumbers (as : List Expr) : valueArgs (Expr.renumbers π as) = Expr.renumbers π (valueArgs as) := by
  simp only [valueArgs, Expr.renumbers_eq, List.filter_map, Function.comp_def, partOf_renumber]

theorem parts_renumbers (as : List Expr) : (Expr.renumbers π as).filterMap partOf = as.filterMap partOf := by
  simp only [Expr.renumbers_eq, List.filterMap_map, Function.comp_def, partOf_renumber]

theorem renumberColumns_ids (cs : List (Col × Expr)) : (Expr.renumberColumns π cs).map (·.1.id) = (cs.map (·.1.id)).map π.to := by
  simp only [Expr.renumberColumns_eq, List.map_map, Function.comp_def, Col.renumber]

theorem renumberColumns_exprs (cs : List (Col × Expr)) : (Expr.renumberColumns π cs).map (·.2) = Expr.renumbers π (cs.map (·.2)) := by
  simp only [Expr.renumberColumns_eq, Expr.renumbers_eq, List.map_map, Function.comp_def]

theorem renumberColumns_nil {cs : List (Col × Expr)} : Expr.renumberColumns π cs = [] ↔ cs = [] := by rw [Expr.renumberColumns_eq]; exact List.map_eq_nil_iff

theorem renumberAggs_ids (cs : List (Col × Agg)) : (Agg.renumberColumns π cs).map (·.1.id) = (cs.map (·.1.id)).map π.to := by
  simp only [Agg.renumberColumns_eq, List.map_map, Function.comp_def, Col.renumber]

/-- One window function with its partition and order. -/
def flatRenumber (π : Renumber) (w : List (Col × Bool) × List OrderItem × Col × Win) : List (Col × Bool) × List OrderItem × Col × Win :=
  (renumberMarked π w.1, w.2.1.map (OrderItem.renumber π), w.2.2.1.renumber π, w.2.2.2.renumber π)

theorem groups_renumber : ∀ gs : List WinGroup, (WinGroup.renumbers π gs).flatMap WinGroup.flat = (gs.flatMap WinGroup.flat).map (flatRenumber π)
  | [] => by simp only [WinGroup.renumbers, List.flatMap_nil, List.map_nil]
  | .mk p is fs :: gs => by
    simp only [WinGroup.renumbers, WinGroup.renumber, List.flatMap_cons, List.map_append, groups_renumber gs, WinGroup.flat, WinGroup.renumberWins_eq,
      List.map_map, Function.comp_def, flatRenumber]
    cases p <;> cases is <;> rfl

theorem whereSame_renumber (t v : Expr) : ∀ a : Agg, (a.renumber π).whereSame (t.renumber π) (v.renumber π) = (a.whereSame t v).map (Agg.renumber π)
  | .mk f ty as d n hv is l => by
    cases hv <;> simp only [Agg.renumber, Agg.whereSame, Option.map_none, Option.map_some, Expr.renumbers_eq, List.map_append, List.map_cons, List.length_map,
      List.map_take, List.map_drop, List.map_nil, Expr.renumber]

theorem pivotAggs_renumber (calls : List Agg) (t : Expr) (vs : List Expr) : ∀ cs : List (Col × Int × Int),
    pivotAggs (Agg.renumbers π calls) (t.renumber π) (Expr.renumbers π vs) (cs.map fun c => (c.1.renumber π, c.2)) = (pivotAggs calls t vs cs).map (Agg.renumberColumns π)
  | [] => by simp [pivotAggs, Agg.renumberColumns]
  | (c, i, j) :: cs => by
    have ih := pivotAggs_renumber calls t vs cs
    simp only [pivotAggs, Agg.renumbers_eq, Expr.renumbers_eq, List.getElem?_map] at ih ⊢
    rw [List.map_cons, List.mapM_cons, List.mapM_cons, ih]
    cases calls[i.toNat]? <;> cases vs[j.toNat]? <;> try rfl
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, whereSame_renumber]
    rename_i a v
    cases a.whereSame t v <;> try rfl
    simp only [Option.map_some, Option.bind_some]
    generalize List.mapM (m := Option) _ cs = m
    cases m <;> simp [Agg.renumberColumns]

theorem litOf_renumber : ∀ a : Expr, litOf? (a.renumber π) = litOf? a
  | .subquery _ _ _ none _ | .subquery _ _ _ (some _) _ => by simp only [Expr.renumber, litOf?]
  | .lit .. | .col .. | .call .. | .cast .. | .makeStruct .. | .getField .. | .withExpr .. => by simp only [Expr.renumber, litOf?]

theorem lits_renumber (ls : List Expr) : (Expr.renumbers π ls).mapM litOf? = ls.mapM litOf? := by
  simp only [Expr.renumbers_eq, List.mapM_map, Function.comp_def, litOf_renumber]

theorem passedOn_renumber (i : Scan) (ps : List (Col × Expr)) : (passedOn i ps).renumber π = passedOn (i.renumber π) (Expr.renumberColumns π ps) := by
  simp only [passedOn, Scan.renumber, head_renumber, Head.renumber, List.map_append, Expr.renumberColumns_eq, List.map_map, Function.comp_def]

theorem inputs_renumber {s i : Scan} (h : i ∈ s.inputs) : i.renumber π ∈ (s.renumber π).inputs := by
  cases s with
  | join hd k l r on u =>
    have e : ((Scan.join hd k l r on u).renumber π).inputs = (Scan.join hd k l r on u).inputs.map (Scan.renumber π) := by
      cases on <;> simp only [Scan.inputs, Scan.renumber, List.map_cons, List.map_nil]
    exact e ▸ List.mem_map_of_mem h
  | array hd j as es off on out =>
    cases j with
    | none => cases h
    | some j =>
      have e : ((Scan.array hd (some j) as es off on out).renumber π).inputs = (Scan.array hd (some j) as es off on out).inputs.map (Scan.renumber π) := by
        cases on <;> simp only [Scan.inputs, Scan.renumber, List.map_cons, List.map_nil]
      exact e ▸ List.mem_map_of_mem h
  | _ => simp only [Scan.inputs, List.mem_singleton, List.not_mem_nil] at h <;> simp only [Scan.renumber, Scan.inputs, List.mem_singleton, h]

theorem scalar_renumber {e : Expr} : ∀ {as : List TvfArg}, .scalar e ∈ as → .scalar (e.renumber π) ∈ TvfArg.renumbers π as
  | a :: as, h => by
    cases a <;> simp only [TvfArg.renumbers, List.mem_cons, TvfArg.scalar.injEq, reduceCtorEq, false_or] at h ⊢
    · exact h.imp (congrArg _) scalar_renumber
    all_goals exact scalar_renumber h

theorem relation_renumber {s : Scan} {cs : List Col} : ∀ {as : List TvfArg}, .relation s cs ∈ as →
    .relation (s.renumber π) (cs.map (Col.renumber π)) ∈ TvfArg.renumbers π as
  | a :: as, h => by
    cases a <;> simp only [TvfArg.renumbers, List.mem_cons, TvfArg.relation.injEq, reduceCtorEq, false_or] at h ⊢
    · exact relation_renumber h
    · exact h.imp (fun h => ⟨congrArg _ h.1, congrArg _ h.2⟩) relation_renumber
    · exact relation_renumber h

/-! ## Parts of the rules that evaluate nothing -/

theorem Params.renumber {o r p : Asn} {ps : List (Col × Bool)} : Params o r ps p → Params (o.renumber π) (r.renumber π) (renumberMarked π ps) (p.renumber π)
  | ⟨vs, h, e⟩ => by
    refine ⟨vs, ?_, ?_⟩
    · rw [← h]; simp only [renumberMarked, List.mapM_map, Function.comp_def, Col.renumber, renumber_at]
    · rw [e, of_renumber]; simp only [renumberMarked, List.map_map, Function.comp_def, Col.renumber]

theorem get_renumber (o r : Asn) (i : OrderItem) : Before.get (o.renumber π) (i.renumber π) (r.renumber π) = Before.get o i r := by
  simp only [Before.get, OrderItem.renumber, Col.renumber, renumber_at]

theorem item_before (i : OrderItem) (x y : Value) : (i.renumber π).before x y = i.before x y := rfl

theorem before_renumber {o a b : Asn} : ∀ {is : List OrderItem}, Before (o.renumber π) (is.map (OrderItem.renumber π)) (a.renumber π) (b.renumber π) ↔ Before o is a b
  | [] => Iff.rfl
  | i :: is => by simp only [List.map_cons, Before, get_renumber, item_before, before_renumber (is := is)]

theorem Arranged.renumber {o : Asn} {is : List OrderItem} {l l' : List Asn} (h : Arranged o is l l') :
    Arranged (o.renumber π) (is.map (OrderItem.renumber π)) (l.map (Asn.renumber π)) (l'.map (Asn.renumber π)) :=
  ⟨h.1.map _, List.pairwise_map.2 (h.2.imp fun hn hb => hn (before_renumber.1 hb))⟩

theorem Delivered.renumber {h : Head} {l l' : List Asn} (hd : Delivered h l l') : Delivered (h.renumber π) (l.map (Asn.renumber π)) (l'.map (Asn.renumber π)) := by
  have e : (l.map (Asn.renumber π)).map (Asn.only (h.renumber π).ids) = (l.map (Asn.only h.ids)).map (Asn.renumber π) := by
    simp only [List.map_map, Function.comp_def, only_renumber, head_ids]
  unfold Delivered at hd ⊢
  rw [e]
  split at hd
  · rename_i ho; rw [ite_eq_left (show (h.renumber π).ordered = true from ho), hd]
  · rename_i ho; rw [ite_eq_right (show ¬(h.renumber π).ordered = true from ho)]; exact hd.map _

/-- The order a scan passes on. -/
theorem order_renumber {h : Head} {l l' : List Asn} (hd : if h.ordered then l' = l else l'.Perm l) :
    if (h.renumber π).ordered then l'.map (Asn.renumber π) = l.map (Asn.renumber π) else (l'.map (Asn.renumber π)).Perm (l.map (Asn.renumber π)) := by
  show if h.ordered then _ else _
  split at hd <;> rename_i ho
  · rw [ite_eq_left ho, hd]
  · rw [ite_eq_right ho]; exact hd.map _

theorem keysBefore_renumber : ∀ {is : List OrderItem} {a b : List Value}, KeysBefore (is.map (OrderItem.renumber π)) a b ↔ KeysBefore is a b
  | [], _, _ => by simp only [List.map_nil, KeysBefore]
  | _ :: _, [], _ => by simp only [List.map_cons, KeysBefore]
  | _ :: _, _ :: _, [] => by simp only [List.map_cons, KeysBefore]
  | i :: is, _ :: _, _ :: _ => by simp only [List.map_cons, KeysBefore, item_before, keysBefore_renumber (is := is)]

theorem readOf_renumber {choose : List (List Value) → List (List Value)} {From : List (List Value) → Prop} {f : Fn} {w : Nat} {d : Bool} {n : String} {hv : Option String}
    {is : List OrderItem} {l : Option Expr} {used : List (List Value)} :
    ReadOf choose From f w d n hv (is.map (OrderItem.renumber π)) l used ↔ ReadOf choose From f w d n hv is l used := by
  simp only [ReadOf, List.length_map, keysBefore_renumber]

theorem called_renumber {M : Meaning} {f : Fn} {t : Ty} {w : Nat} {d : Bool} {n : String} {hv : Option String} {is : List OrderItem} {l : Option Expr} {rows : List (List Value)}
    {res : Except Err Value} : Called M f t w d n hv (is.map (OrderItem.renumber π)) l rows res ↔ Called M f t w d n hv is l rows res := by
  simp only [Called, ReadRows, ReadBefore, List.length_map, readOf_renumber]

theorem unpivoted_renumber {vs : List ColId} {c : ColId} {n : Bool} {args : List (List ColId × Value)} (r : Asn) :
    unpivoted (vs.map π.to) (π.to c) n (args.map fun a => (a.1.map π.to, a.2)) (r.renumber π) = (unpivoted vs c n args r).map (·.map (Asn.renumber π)) := by
  simp only [unpivoted, List.mapM_map, Function.comp_def, vals_renumber]
  generalize List.mapM (m := Option) _ args = m
  cases m with
  | none => rfl
  | some rows =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some, List.map_map, Function.comp_def, with_renumber, of_renumber, List.map_append, List.map_cons, List.map_nil]

theorem mapM_map_some {α β γ : Type} {f : α → Option β} {g : β → γ} : ∀ {l : List α} {m : List β}, l.mapM f = some m → l.mapM (fun a => (f a).map g) = some (m.map g)
  | [], m, h => by cases h; rfl
  | a :: l, m, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, h1, bs, h2, rfl⟩ := h
    simp [h1, mapM_map_some h2]

/-! ### Windows -/

theorem offsetOf_renumber (range : Bool) (is : List OrderItem) (e : Expr) : offsetOf range (is.map (OrderItem.renumber π)) e = offsetOf range is e := by
  have : offsetOf.keyType (is.map (OrderItem.renumber π)) = offsetOf.keyType is := by
    match is with
    | [] | [_] | _ :: _ :: _ => rfl
  unfold offsetOf
  rw [this]

theorem boundOf_renumber (start range : Bool) (is : List OrderItem) (b : Bound) : boundOf start range (is.map (OrderItem.renumber π)) b = boundOf start range is b := by
  unfold boundOf
  simp only [offsetOf_renumber]

theorem windowFrame_renumber (is : List OrderItem) (fr : String × Bound × Bound) : windowFrame (is.map (OrderItem.renumber π)) fr = windowFrame is fr := by
  unfold windowFrame
  simp only [windowFrame.both, boundOf_renumber]

theorem frameRead_renumber {is : List OrderItem} {fr : Option (String × Bound × Bound)} {g : Option Core.Frame} (h : FrameRead is fr g) :
    FrameRead (is.map (OrderItem.renumber π)) fr g := by
  cases fr with
  | none => exact h
  | some fr => simpa only [FrameRead, windowFrame_renumber] using h

theorem precedes_renumber {o : Asn} {is : List OrderItem} {part : List Asn} {i j : Nat} :
    Precedes (o.renumber π) (is.map (OrderItem.renumber π)) (part.map (Asn.renumber π)) i j ↔ Precedes o is part i j := by
  simp only [Precedes, List.getElem?_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, _, ⟨a, h1, rfl⟩, ⟨b, h2, rfl⟩, h⟩; exact ⟨a, b, h1, h2, before_renumber.1 h⟩
  · rintro ⟨a, b, h1, h2, h⟩; exact ⟨_, _, ⟨a, h1, rfl⟩, ⟨b, h2, rfl⟩, before_renumber.2 h⟩

theorem beyond_renumber {o : Asn} {is : List OrderItem} {part : List Asn} {start : Bool} {k : Int} {i j : Nat} :
    Beyond (o.renumber π) (is.map (OrderItem.renumber π)) (part.map (Asn.renumber π)) start k i j ↔ Beyond o is part start k i j := by
  simp only [Beyond, List.getElem?_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨it', _, _, x, y, h0, ⟨a, h1, rfl⟩, ⟨b, h2, rfl⟩, h3, h4, h5⟩
    obtain ⟨it, rfl, rfl⟩ := List.map_eq_singleton_iff.1 h0
    rw [get_renumber] at h3 h4
    exact ⟨it, a, b, x, y, rfl, h1, h2, h3, h4, h5⟩
  · rintro ⟨it, a, b, x, y, rfl, h1, h2, h3, h4, h5⟩
    exact ⟨it.renumber π, _, _, x, y, rfl, ⟨a, h1, rfl⟩, ⟨b, h2, rfl⟩, by rw [get_renumber]; exact h3, by rw [get_renumber]; exact h4, h5⟩

theorem inFrame_renumber {o : Asn} {is : List OrderItem} {part : List Asn} {f : Core.Frame} {i j : Nat} :
    InFrame (o.renumber π) (is.map (OrderItem.renumber π)) (part.map (Asn.renumber π)) f i j ↔ InFrame o is part f i j := by
  unfold InFrame InFrame.starts InFrame.ends
  simp only [List.length_map, precedes_renumber, beyond_renumber]

theorem spotAt_renumber {o : Asn} {is : List OrderItem} {part : List Asn} {vals : List (List Value)} {fr : Option Core.Frame} {i : Nat} {s : Core.Spot} :
    SpotAt (o.renumber π) (is.map (OrderItem.renumber π)) (part.map (Asn.renumber π)) vals fr i s ↔ SpotAt o is part vals fr i s := by
  have : InFrame (o.renumber π) (is.map (OrderItem.renumber π)) (part.map (Asn.renumber π)) = InFrame o is part := by
    funext f i j; exact propext inFrame_renumber
  unfold SpotAt
  simp only [List.length_map, precedes_renumber, this]

theorem Partitioned.renumber {o : Asn} {by_ : List (Col × Bool)} {is : List OrderItem} {l : List Asn} {parts : List (List Asn)} (h : Partitioned o by_ is l parts) :
    Partitioned (o.renumber π) (renumberMarked π by_) (is.map (OrderItem.renumber π)) (l.map (Asn.renumber π)) (parts.map (·.map (Asn.renumber π))) := by
  have hk : ∀ r : Asn, (renumberMarked π by_).map (fun c => if c.2 then o.renumber π c.1.id else r.renumber π c.1.id) = by_.map fun c => if c.2 then o c.1.id else r c.1.id := by
    intro r; simp only [renumberMarked, List.map_map, Function.comp_def, Col.renumber, renumber_at]
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← List.map_flatten]; exact h1.map _, ?_, ?_⟩
  · rintro _ hp'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
    obtain ⟨h4, h5, h6⟩ := h2 p hp
    refine ⟨fun e => h4 (List.map_eq_nil_iff.1 e), ?_, h6.renumber⟩
    rintro _ ha' _ hb'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    dsimp only
    rw [hk, hk]
    exact h5 a ha b hb
  · refine List.pairwise_map.2 (h3.imp fun h => ?_)
    rintro _ ha' _ hb'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    dsimp only
    rw [hk, hk]
    exact h a ha b hb

/-! ## Contexts -/

theorem tables_renumber (x : Ctx) : (x.renumber π).tables = x.tables := by cases x; simp only [Ctx.renumber, Ctx.tables]

theorem withs_renumber (x : Ctx) : (x.renumber π).withs = Ctx.renumberWiths π x.withs := by cases x; simp only [Ctx.renumber, Ctx.withs]

theorem lookup_renumber {n : String} : ∀ (w : List (String × Scan × Asn × Ctx)) {s o c}, w.lookup n = some (s, o, c) →
    (Ctx.renumberWiths π w).lookup n = some (s.renumber π, o.renumber π, c.renumber π)
  | (m, s', o', c') :: w, s, o, c, h => by
    simp only [Ctx.renumberWiths, List.lookup_cons] at h ⊢
    split at h
    · cases h; rfl
    · exact lookup_renumber w h

theorem add_renumber (x : Ctx) (n : String) (s : Scan) (o : Asn) : (x.add n s o).renumber π = (x.renumber π).add n (s.renumber π) (o.renumber π) := by
  cases x; simp only [Ctx.add, Ctx.renumber, Ctx.renumberWiths, Ctx.tables, Ctx.withs]

theorem addAll_renumber (o : Asn) : ∀ (es : List (String × Scan)) (x : Ctx),
    (x.addAll o es).renumber π = (x.renumber π).addAll (o.renumber π) (Scan.renumberEntries π es)
  | [], x => by simp only [Scan.renumberEntries, Ctx.addAll, List.foldl_nil]
  | (n, s) :: es, x => by
    have := addAll_renumber o es (x.add n s o)
    rw [add_renumber] at this
    simpa only [Scan.renumberEntries, Ctx.addAll, List.foldl_cons] using this

theorem bind_renumber (x : Ctx) (rows : List (List Value)) : (x.bind rows).renumber π = (x.renumber π).bind rows := by
  cases x; simp only [Ctx.bind, Ctx.renumber, Ctx.tables, Ctx.withs]

variable {M : Meaning}

theorem Apart.renumber {a p : Expr} (h : Apart M a p) : Apart M (a.renumber π) (p.renumber π) := by
  induction h with
  | @sub t k ps i s => cases i <;> simp only [Expr.renumber] <;> exact .sub
  | operand hk _ ih => simp only [Expr.renumber]; exact .operand hk ih
  | extern hf => simp only [Expr.renumber]; exact .extern hf
  | call hm _ ih =>
    simp only [Expr.renumber]
    exact .call (by rw [valueArgs_renumbers, Expr.renumbers_eq]; exact List.mem_map_of_mem hm) ih
  | cast _ ih => simp only [Expr.renumber]; exact .cast ih
  | makeStruct hm _ ih => simp only [Expr.renumber]; exact .makeStruct (by rw [Expr.renumbers_eq]; exact List.mem_map_of_mem hm) ih
  | getField _ ih => simp only [Expr.renumber]; exact .getField ih
  | withExpr _ ih => simp only [Expr.renumber]; exact .withExpr ih
  | @inside f t as is h =>
    have e : (insideCall f t is as).renumber π = insideCall f t is (Expr.renumbers π as) := by
      simp only [insideCall, insideArgs, Expr.renumber, valueArgs_renumbers]
      simp only [Expr.renumbers_eq, List.map_append, List.map_map, Function.comp_def, Expr.renumber, List.map_filterMap, List.getElem?_map]
    rw [e]; simp only [Expr.renumber]; exact .inside h

/-! ## The walk -/

private theorem mem_renumber {r : Asn} {l : List Asn} (h : r ∈ l) : r.renumber π ∈ l.map (Asn.renumber π) := List.mem_map_of_mem h

private theorem length_list {l : List Asn} : (l.map (Asn.renumber π)).length = l.length := List.length_map ..

private theorem isEmpty_renumber (l : List Asn) : (l.map (Asn.renumber π)).isEmpty = l.isEmpty := by cases l <;> rfl

private theorem oneCol {v : Value} {a : Asn} {s : Scan} (h : a.vals s.head.ids = some [v]) : (a.renumber π).vals (s.renumber π).head.ids = some [v] := by
  rw [head_renumber, head_ids, vals_renumber]; exact h

private theorem headVals (l : List Asn) (s : Scan) : (l.map (Asn.renumber π)).mapM (Asn.vals · (s.renumber π).head.ids) = l.mapM (Asn.vals · s.head.ids) := by
  rw [head_renumber, head_ids, allVals_renumber]

private theorem filterKeyed {l : List (Asn × List Value)} {k : List Value} :
    ((l.map fun r => (r.1.renumber π, r.2)).filter fun r => r.2 = k).map (·.1) = ((l.filter fun r => r.2 = k).map (·.1)).map (Asn.renumber π) := by
  simp only [List.filter_map, List.map_map, Function.comp_def]

private theorem zipKeyed (l : List Asn) (kv : List (List Value)) : (l.map (Asn.renumber π)).zip kv = (l.zip kv).map fun r => (r.1.renumber π, r.2) := by
  rw [List.zip_map_left]; rfl

private theorem unnested (r : Asn) (cs : List ColId) (v : Value) :
    (((elements v).zipIdx.map fun e => r.with (.of cs [e.1, Value.int e.2])).map (Asn.renumber π)) =
      (elements v).zipIdx.map fun e => (r.renumber π).with (.of (cs.map π.to) [e.1, Value.int e.2]) := by
  simp only [List.map_map, Function.comp_def, with_renumber, of_renumber]

private theorem offIds (c : Col) (off : Option Col) :
    (c.renumber π).id :: ((off.map (Col.renumber π)).map (·.id)).toList = (c.id :: (off.map (·.id)).toList).map π.to := by
  cases off <;> rfl

private theorem hitRows (a : Asn) (rs : List Asn) (bs : List Bool) :
    ((((rs.zip bs).filter (·.2)).map fun b => a.with b.1).map (Asn.renumber π)) =
      (((rs.map (Asn.renumber π)).zip bs).filter (·.2)).map fun b => (a.renumber π).with b.1 := by
  simp only [List.zip_map_left, List.filter_map, List.map_map, Function.comp_def, with_renumber, Prod.map, id]

private theorem lonelyRows (n : Asn) (rs : List Asn) (hits : List (List Bool)) :
    (((rs.zipIdx.filter fun b => hits.all fun bs => bs[b.2]? != some true).map fun b => n.with b.1).map (Asn.renumber π)) =
      ((rs.map (Asn.renumber π)).zipIdx.filter fun b => hits.all fun bs => bs[b.2]? != some true).map fun b => (n.renumber π).with b.1 := by
  simp only [List.zipIdx_map, List.filter_map, List.map_map, Function.comp_def, with_renumber, Prod.map, id]

private theorem partRows (c : Col) : ∀ (p : List Asn) (vs : List Value),
    (List.zipWith (fun r v => r.with (.of [c.id] [v])) p vs).map (Asn.renumber π) =
      List.zipWith (fun r v => r.with (.of [(c.renumber π).id] [v])) (p.map (Asn.renumber π)) vs
  | [], _ => by simp
  | _ :: _, [] => by simp
  | r :: p, v :: vs => by
    simp only [List.zipWith_cons_cons, List.map_cons, partRows c p vs, with_renumber, of_renumber, Col.renumber, List.map_nil]

private theorem ks_renumber {keys : List (Col × Expr)} {ks kv : List (List Value)} (h : if keys = [] then ks = [[]] else ks.Nodup ∧ ∀ k, k ∈ ks ↔ k ∈ kv) :
    if Expr.renumberColumns π keys = [] then ks = [[]] else ks.Nodup ∧ ∀ k, k ∈ ks ↔ k ∈ kv := by simpa only [renumberColumns_nil] using h

set_option maxHeartbeats 1000000 in
mutual
theorem Expr.Ev.renumber {x : Ctx} {o r a res} (h : Expr.Ev M x o r a res) :
    Expr.Ev M (x.renumber π) (o.renumber π) (r.renumber π) (a.renumber π) res := by
  match h with
  | .lit hv => simp only [Expr.renumber]; exact .lit hv
  | .col hv => simp only [Expr.renumber]; exact .col ((renumber_at ..).trans hv)
  | .outer hv => simp only [Expr.renumber]; exact .outer ((renumber_at ..).trans hv)
  | .call hz hs hm => simp only [Expr.renumber]; exact .call hz (by rw [valueArgs_renumbers]; exact hs.renumber) (by rw [parts_renumbers]; exact hm)
  | .callErr hz hs => simp only [Expr.renumber]; exact .callErr hz (by rw [valueArgs_renumbers]; exact hs.renumber)
  | .callForm hz hs hm => simp only [Expr.renumber]; exact .callForm hz (by rw [valueArgs_renumbers]; exact hs.renumber) (by rw [parts_renumbers]; exact hm)
  | .conn hf hs hr => simp only [Expr.renumber]; exact .conn hf hs.renumber hr
  | .connBad hf hs hm hv => simp only [Expr.renumber]; exact .connBad hf hs.renumber hm hv
  | .ifTrue hf h1 h2 => simp only [Expr.renumber, Expr.renumbers]; exact .ifTrue hf h1.renumber h2.renumber
  | .ifElse hf h1 hv h2 => simp only [Expr.renumber, Expr.renumbers]; exact .ifElse hf h1.renumber hv h2.renumber
  | .ifErr hf h1 => simp only [Expr.renumber, Expr.renumbers]; exact .ifErr hf h1.renumber
  | .ifBad hf h1 hv => simp only [Expr.renumber, Expr.renumbers]; exact .ifBad hf h1.renumber hv
  | .first hf h1 => simp only [Expr.renumber]; exact .first hf h1.renumber
  | .caseNo hf h1 => simp only [Expr.renumber]; exact .caseNo hf h1.renumber
  | .caseWith hf h1 h2 => simp only [Expr.renumber, Expr.renumbers]; exact .caseWith hf h1.renumber h2.renumber
  | .caseErr hf h1 => simp only [Expr.renumber, Expr.renumbers]; exact .caseErr hf h1.renumber
  | .early hf hm hp h1 =>
    simp only [Expr.renumber]
    exact .early hf (by rw [valueArgs_renumbers, Expr.renumbers_eq]; exact List.mem_map_of_mem hm) hp.renumber h1.renumber
  | .cast h1 hm => simp only [Expr.renumber]; exact .cast h1.renumber (by rw [type_renumber]; exact hm)
  | .castErr h1 => simp only [Expr.renumber]; exact .castErr h1.renumber
  | .makeStruct h1 => simp only [Expr.renumber]; exact .makeStruct h1.renumber
  | .makeErr h1 => simp only [Expr.renumber]; exact .makeErr h1.renumber
  | .getField h1 hi => simp only [Expr.renumber]; exact .getField h1.renumber hi
  | .withExpr h1 => simp only [Expr.renumber]; exact .withExpr h1.renumber
  | .getNull h1 => simp only [Expr.renumber]; exact .getNull h1.renumber
  | .getBad h1 hi => simp only [Expr.renumber]; exact .getBad h1.renumber hi
  | .getErr h1 => simp only [Expr.renumber]; exact .getErr h1.renumber
  | .exists (l := l) hp h1 => simp only [Expr.renumber]; have h2 := h1.renumber; rw [← isEmpty_renumber (π := π) l]; exact .exists hp.renumber h2
  | .scalarNone hp h1 => simp only [Expr.renumber]; exact .scalarNone hp.renumber h1.renumber
  | .scalarOne hp h1 hv => simp only [Expr.renumber]; exact .scalarOne hp.renumber h1.renumber (oneCol hv)
  | .scalarMany hp h1 => simp only [Expr.renumber]; exact .scalarMany hp.renumber h1.renumber
  | .array hp h1 hv => simp only [Expr.renumber]; exact .array hp.renumber h1.renumber ((headVals ..).trans hv)
  | .arrayMany hp h1 hv =>
    simp only [Expr.renumber]; have h2 := h1.renumber; rw [← length_list (π := π)] at hv; exact .arrayMany hp.renumber h2 hv
  | .in hk h1 hp h2 hv => simp only [Expr.renumber]; exact .in hk h1.renumber hp.renumber h2.renumber ((headVals ..).trans hv)
  | .inNone hk h1 hp h2 => simp only [Expr.renumber]; exact .inNone hk h1.renumber hp.renumber h2.renumber
  | .inErr hk h1 => simp only [Expr.renumber]; exact .inErr hk h1.renumber
  | .subErr (i := none) hp h1 => simp only [Expr.renumber]; exact .subErr hp.renumber h1.renumber
  | .subErr (i := some _) hp h1 => simp only [Expr.renumber]; exact .subErr hp.renumber h1.renumber

theorem Exprs.Ev.renumber {x : Ctx} {o r as res} (h : Exprs.Ev M x o r as res) :
    Exprs.Ev M (x.renumber π) (o.renumber π) (r.renumber π) (Expr.renumbers π as) res := by
  match h with
  | .nil => simp only [Expr.renumbers]; exact .nil
  | .cons h1 h2 => simp only [Expr.renumbers]; exact .cons h1.renumber h2.renumber
  | .err hm h1 => exact .err (by rw [Expr.renumbers_eq]; exact List.mem_map_of_mem hm) h1.renumber

theorem Operands.Ev.renumber {x : Ctx} {o r as res} (h : Operands.Ev M x o r as res) :
    Operands.Ev M (x.renumber π) (o.renumber π) (r.renumber π) (Expr.renumbers π as) res := by
  match h with
  | .nil => simp only [Expr.renumbers]; exact .nil
  | .cons h1 h2 => simp only [Expr.renumbers]; exact .cons h1.renumber h2.renumber

theorem FirstNonNull.Ev.renumber {x : Ctx} {o r as res} (h : FirstNonNull.Ev M x o r as res) :
    FirstNonNull.Ev M (x.renumber π) (o.renumber π) (r.renumber π) (Expr.renumbers π as) res := by
  match h with
  | .nil => simp only [Expr.renumbers]; exact .nil
  | .found h1 => simp only [Expr.renumbers]; exact .found h1.renumber
  | .next h1 h2 => simp only [Expr.renumbers]; exact .next h1.renumber h2.renumber
  | .err h1 => simp only [Expr.renumbers]; exact .err h1.renumber

theorem Case.Ev.renumber {x : Ctx} {o r v as res} (h : Case.Ev M x o r v as res) :
    Case.Ev M (x.renumber π) (o.renumber π) (r.renumber π) v (Expr.renumbers π as) res := by
  match h with
  | .else h1 => simp only [Expr.renumbers]; exact .else h1.renumber
  | .hit h1 hv h2 => simp only [Expr.renumbers]; exact .hit h1.renumber hv h2.renumber
  | .miss h1 hv h2 => simp only [Expr.renumbers]; exact .miss h1.renumber hv h2.renumber
  | .err h1 => simp only [Expr.renumbers]; exact .err h1.renumber
  | .bad h1 hv => simp only [Expr.renumbers]; exact .bad h1.renumber hv

theorem Computed.Ev.renumber {x : Ctx} {o cs l res} (h : Computed.Ev M x o cs l res) :
    Computed.Ev M (x.renumber π) (o.renumber π) (Expr.renumberColumns π cs) (l.map (Asn.renumber π)) (renumberRows π res) := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 =>
    have h3 := Computed.Ev.cons (by rw [renumberColumns_exprs]; exact h1.renumber) h2.renumber
    rw [renumberColumns_ids, ← of_renumber, ← with_renumber] at h3
    exact h3
  | .err hm h1 => exact .err (mem_renumber hm) (by rw [renumberColumns_exprs]; exact h1.renumber)

theorem Keep.Ev.renumber {x : Ctx} {o q l res} (h : Keep.Ev M x o q l res) :
    Keep.Ev M (x.renumber π) (o.renumber π) (q.map (Expr.renumber π)) (l.map (Asn.renumber π)) (renumberRows π res) := by
  match h with
  | .all => exact .all
  | .nil => exact .nil
  | .yes h1 h2 => exact .yes h1.renumber h2.renumber
  | .no h1 hv h2 => exact .no h1.renumber hv h2.renumber
  | .err hm h1 => exact .err (mem_renumber hm) h1.renumber

theorem ArgRows.Ev.renumber {x : Ctx} {o as l res} (h : ArgRows.Ev M x o as l res) :
    ArgRows.Ev M (x.renumber π) (o.renumber π) (Expr.renumbers π as) (l.map (Asn.renumber π)) res := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 => exact .cons h1.renumber h2.renumber
  | .err hm h1 => exact .err (mem_renumber hm) h1.renumber

theorem Agg.Ev.renumber {x : Ctx} {o a l res} (h : Agg.Ev M x o a l res) :
    Agg.Ev M (x.renumber π) (o.renumber π) (a.renumber π) (l.map (Asn.renumber π)) res := by
  match h with
  | .mk h1 h2 => simp only [Agg.renumber]; exact .mk h1.renumber (by rw [renumbers_length]; exact called_renumber.2 h2)
  | .err h1 => simp only [Agg.renumber]; exact .err h1.renumber

theorem Aggs.Ev.renumber {x : Ctx} {o as l res} (h : Aggs.Ev M x o as l res) :
    Aggs.Ev M (x.renumber π) (o.renumber π) (Agg.renumberColumns π as) (l.map (Asn.renumber π)) res := by
  match h with
  | .nil => simp only [Agg.renumberColumns]; exact .nil
  | .cons h1 h2 => simp only [Agg.renumberColumns]; exact .cons h1.renumber h2.renumber
  | .err (c := c) hm h1 =>
    exact .err (c := c.renumber π) (by rw [Agg.renumberColumns_eq]; exact List.mem_map_of_mem (f := fun c : Col × Agg => (c.1.renumber π, c.2.renumber π)) hm) h1.renumber

theorem Groups.Ev.renumber {x : Ctx} {o ids as l ks res} (h : Groups.Ev M x o ids as l ks res) :
    Groups.Ev M (x.renumber π) (o.renumber π) (ids.map π.to) (Agg.renumberColumns π as) (l.map fun r => (r.1.renumber π, r.2)) ks (renumberRows π res) := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 =>
    have h3 := Groups.Ev.cons (by rw [filterKeyed]; exact h1.renumber) h2.renumber
    rw [renumberAggs_ids, ← of_renumber, ← of_renumber, ← with_renumber] at h3
    exact h3
  | .err hm h1 => exact .err hm (by rw [filterKeyed]; exact h1.renumber)

theorem Win.Ev.renumber {x : Ctx} {o is w l res} (h : Win.Ev M x o is w l res) :
    Win.Ev M (x.renumber π) (o.renumber π) (is.map (OrderItem.renumber π)) (w.renumber π) (l.map (Asn.renumber π)) res := by
  match h with
  | .whole h1 h2 => simp only [Win.renumber]; exact .whole h1.renumber h2
  | .place h1 h2 h3 h4 =>
    simp only [Win.renumber]
    exact .place h1.renumber (frameRead_renumber h2) (h3.trans length_list.symm) fun i v hv => by
      obtain ⟨s, h5, h6⟩ := h4 i v hv; exact ⟨s, spotAt_renumber.2 h5, h6⟩
  | .placeErr h1 h2 h3 h4 h5 =>
    simp only [Win.renumber]; exact .placeErr h1.renumber (frameRead_renumber h2) (by rw [length_list]; exact h3) (spotAt_renumber.2 h4) h5
  | .frame h1 h2 h3 h4 =>
    simp only [Win.renumber]
    exact .frame h1.renumber ((windowFrame_renumber ..).trans h2) (h3.trans length_list.symm) fun i v hv => by
      obtain ⟨idx, used, h5, h6⟩ := h4 i v hv
      exact ⟨idx, used, ⟨h5.1, fun j => (h5.2 j).trans inFrame_renumber.symm⟩, h6⟩
  | .frameErr h1 h2 h3 h4 h5 h6 =>
    simp only [Win.renumber]
    exact .frameErr h1.renumber ((windowFrame_renumber ..).trans h2) (by rw [length_list]; exact h3) ⟨h4.1, fun j => (h4.2 j).trans inFrame_renumber.symm⟩ h5 h6
  | .err h1 => simp only [Win.renumber]; exact .err h1.renumber

theorem Parts.Ev.renumber {x : Ctx} {o is w l res} (h : Parts.Ev M x o is w l res) :
    Parts.Ev M (x.renumber π) (o.renumber π) (is.map (OrderItem.renumber π)) (w.1.renumber π, w.2.renumber π) (l.map (·.map (Asn.renumber π))) (renumberRows π res) := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 =>
    have h3 := Parts.Ev.cons h1.renumber h2.renumber
    rw [← partRows, ← List.map_append] at h3
    exact h3
  | .err hm h1 => exact .err (List.mem_map_of_mem hm) h1.renumber

theorem Wins.Ev.renumber {x : Ctx} {o ws l res} (h : Wins.Ev M x o ws l res) :
    Wins.Ev M (x.renumber π) (o.renumber π) (ws.map (flatRenumber π)) (l.map (Asn.renumber π)) (renumberRows π res) := by
  match h with
  | .nil => exact .nil
  | .cons h1 h2 h3 => exact .cons h1.renumber h2.renumber h3.renumber
  | .err h1 h2 => exact .err h1.renumber h2.renumber

theorem Unnest.Ev.renumber {x : Ctx} {o a cs on out l res} (h : Unnest.Ev M x o a cs on out l res) :
    Unnest.Ev M (x.renumber π) (o.renumber π) (a.renumber π) (cs.map π.to) (on.map (Expr.renumber π)) out (l.map (Asn.renumber π)) (renumberRows π res) := by
  match h with
  | .nil => exact .nil
  | .cons (r := r) (kept := kept) (l := l') h1 h2 h3 =>
    have h4 := Unnest.Ev.cons (out := out) h1.renumber (by rw [← unnested]; exact h2.renumber) h3.renumber
    rw [isEmpty_renumber] at h4
    have e : ((if kept.isEmpty && out then [r.with (.of cs [none, none])] else kept) ++ l').map (Asn.renumber π) =
        (if kept.isEmpty && out then [(r.renumber π).with (.of (cs.map π.to) [none, none])] else kept.map (Asn.renumber π)) ++ l'.map (Asn.renumber π) := by
      rw [List.map_append]; split <;> simp only [List.map_cons, List.map_nil, with_renumber, of_renumber]
    show Unnest.Ev M _ _ _ _ _ _ _ (.ok (List.map _ _))
    rw [e]
    exact h4
  | .err hm h1 => exact .err (mem_renumber hm) h1.renumber
  | .onErr hm h1 h2 => exact .onErr (mem_renumber hm) h1.renumber (by rw [← unnested]; exact h2.renumber)

theorem Pairs.Ev.renumber {x : Ctx} {o on k n l rs res} (h : Pairs.Ev M x o on k n l rs res) :
    Pairs.Ev M (x.renumber π) (o.renumber π) (on.map (Expr.renumber π)) k (n.renumber π) (l.map (Asn.renumber π)) (rs.map (Asn.renumber π))
      (res.map fun p => (p.1.map (Asn.renumber π), p.2)) := by
  match h with
  | .nil => exact .nil
  | .cons (a := a) (bs := bs) (l := l') (hits := hits) h1 h2 =>
    have h3 := Pairs.Ev.cons h1.renumber h2.renumber
    have e : ((if bs.any id then ((rs.zip bs).filter (·.2)).map fun b => a.with b.1 else if k then [a.with n] else []) ++ l').map (Asn.renumber π) =
        (if bs.any id then (((rs.map (Asn.renumber π)).zip bs).filter (·.2)).map fun b => (a.renumber π).with b.1
          else if k then [(a.renumber π).with (n.renumber π)] else []) ++ l'.map (Asn.renumber π) := by
      rw [List.map_append]
      split
      · rw [hitRows]
      · split <;> rfl
    show Pairs.Ev M _ _ _ _ _ _ _ (.ok (List.map _ _, bs :: hits))
    rw [e]
    exact h3
  | .err hm h1 => exact .err (mem_renumber hm) h1.renumber

theorem OnEach.Ev.renumber {x : Ctx} {o on a rs res} (h : OnEach.Ev M x o on a rs res) :
    OnEach.Ev M (x.renumber π) (o.renumber π) (on.map (Expr.renumber π)) (a.renumber π) (rs.map (Asn.renumber π)) res := by
  match h with
  | .cross => have h1 := OnEach.Ev.cross (M := M) (x := x.renumber π) (o := o.renumber π) (a := a.renumber π) (rs := rs.map (Asn.renumber π)); rwa [List.map_map] at h1
  | .nil => exact .nil
  | .cons h1 h2 => exact .cons h1.renumber h2.renumber
  | .err hm h1 => exact .err (mem_renumber hm) h1.renumber

theorem Inputs.Ev.renumber {x : Ctx} {o is res} (h : Inputs.Ev M x o is res) :
    Inputs.Ev M (x.renumber π) (o.renumber π) (Scan.renumberSides π is) res := by
  match h with
  | .nil => simp only [Scan.renumberSides]; exact .nil
  | .cons h1 h2 h3 =>
    simp only [Scan.renumberSides]; exact .cons h1.renumber (by rw [kept_renumber, ids_renumber, allVals_renumber]; exact h2) h3.renumber
  | .err (cs := cs) hm h1 =>
    exact .err (cs := cs.map (Col.renumber π)) (by rw [Scan.renumberSides_eq]; exact List.mem_map_of_mem (f := fun i : Scan × List Col => (i.1.renumber π, i.2.map (Col.renumber π))) hm) h1.renumber

theorem TvfArgs.Ev.renumber {x : Ctx} {o as res} (h : TvfArgs.Ev M x o as res) :
    TvfArgs.Ev M (x.renumber π) (o.renumber π) (TvfArg.renumbers π as) res := by
  match h with
  | .nil => simp only [TvfArg.renumbers]; exact .nil
  | .scalar h1 h2 => simp only [TvfArg.renumbers]; exact .scalar h1.renumber h2.renumber
  | .relation h1 h2 h3 h4 => simp only [TvfArg.renumbers]; exact .relation h1.renumber (by rw [ids_renumber, allVals_renumber]; exact h2) h3 h4.renumber
  | .model h1 => simp only [TvfArg.renumbers]; exact .model h1.renumber
  | .scalarErr hm h1 => exact .scalarErr (scalar_renumber hm) h1.renumber
  | .relationErr hm h1 => exact .relationErr (relation_renumber hm) h1.renumber

theorem Scan.Ev.renumber {x : Ctx} {o s res} (h : Scan.Ev M x o s res) :
    Scan.Ev M (x.renumber π) (o.renumber π) (s.renumber π) (renumberRows π res) := by
  match h with
  | .singleRow => simp only [Scan.renumber]; exact .singleRow
  | .table h1 h2 h3 =>
    simp only [Scan.renumber]
    exact .table (by rw [tables_renumber]; exact h1) (by rw [head_at]; exact h2) (by rw [← rowsOf_renumber]; exact h3.map _)
  | .tableErr h1 => simp only [Scan.renumber]; exact .tableErr (by rw [tables_renumber]; exact h1)
  | .filter h1 h2 h3 => simp only [Scan.renumber]; exact .filter h1.renumber h2.renumber h3.renumber
  | .filterErr h1 h2 => simp only [Scan.renumber]; exact .filterErr h1.renumber h2.renumber
  | .project h1 h2 h3 => simp only [Scan.renumber]; exact .project h1.renumber h2.renumber h3.renumber
  | .projectErr h1 h2 => simp only [Scan.renumber]; exact .projectErr h1.renumber h2.renumber
  | .join (h := hd) (k := k) (l := l) (r := r) (on := on) (u := u) (rs := rs) (ps := ps) (hits := hits) hk h1 h2 h3 h4 =>
    have e : (Scan.join hd k l r on u).renumber π = .join (hd.renumber π) k (l.renumber π) (r.renumber π) (on.map (Expr.renumber π)) u := by
      cases on <;> simp only [Scan.renumber, Option.map_none, Option.map_some]
    rw [e]
    refine .join hk h1.renumber h2.renumber (by rw [head_renumber, ← nullRow_renumber]; exact h3.renumber) ?_
    have h5 := h4.renumber (π := π)
    rw [List.map_append] at h5
    have e2 : (if k = "RIGHT" ∨ k = "FULL" then
          (rs.zipIdx.filter fun b => hits.all fun bs => bs[b.2]? != some true).map fun b => (nullRow l.head).with b.1 else []).map (Asn.renumber π) =
        if k = "RIGHT" ∨ k = "FULL" then
          ((rs.map (Asn.renumber π)).zipIdx.filter fun b => hits.all fun bs => bs[b.2]? != some true).map fun b => (nullRow (l.renumber π).head).with b.1 else [] := by
      split
      · rw [lonelyRows, head_renumber, nullRow_renumber]
      · rfl
    rw [e2] at h5
    exact h5
  | .joinErr (h := hd) (k := k) (l := l) (r := r) (on := on) (u := u) h1 h2 h3 =>
    have e : (Scan.join hd k l r on u).renumber π = .join (hd.renumber π) k (l.renumber π) (r.renumber π) (on.map (Expr.renumber π)) u := by
      cases on <;> simp only [Scan.renumber, Option.map_none, Option.map_some]
    rw [e]
    exact .joinErr h1.renumber h2.renumber (by rw [head_renumber, ← nullRow_renumber]; exact h3.renumber)
  | .aggregate h1 h2 h3 h4 h5 =>
    simp only [Scan.renumber]
    exact .aggregate h1.renumber (by rw [renumberColumns_exprs]; exact h2.renumber) (ks_renumber h3) (by rw [renumberColumns_ids, zipKeyed]; exact h4.renumber) h5.renumber
  | .keyErr h1 h2 => simp only [Scan.renumber]; exact .keyErr h1.renumber (by rw [renumberColumns_exprs]; exact h2.renumber)
  | .aggErr h1 h2 h3 h4 =>
    simp only [Scan.renumber]
    exact .aggErr h1.renumber (by rw [renumberColumns_exprs]; exact h2.renumber) (ks_renumber h3) (by rw [renumberColumns_ids, zipKeyed]; exact h4.renumber)
  | .analytic h1 h2 h3 => simp only [Scan.renumber]; exact .analytic h1.renumber (by rw [groups_renumber]; exact h2.renumber) h3.renumber
  | .analyticErr h1 h2 => simp only [Scan.renumber]; exact .analyticErr h1.renumber (by rw [groups_renumber]; exact h2.renumber)
  | .unionAll h1 h2 => simp only [Scan.renumber]; exact .unionAll h1.renumber (by rw [← rowsOf_renumber]; exact h2.map _)
  | .unionDistinct (ds := ds) h1 h2 h3 =>
    simp only [Scan.renumber]
    show Scan.Ev M _ _ _ (.ok (List.map _ _))
    rw [rowsOf_renumber]
    exact .unionDistinct h1.renumber h2 h3
  | .setRows h1 h2 h3 =>
    simp only [Scan.renumber]
    show Scan.Ev M _ _ _ (.ok (List.map _ _))
    rw [rowsOf_renumber]
    refine .setRows (by rw [h1, Scan.renumberSides_eq, List.length_map]) (fun j i vs hi hv => ?_) h3
    rw [Scan.renumberSides_eq, List.getElem?_map] at hi
    obtain ⟨i', hi', rfl⟩ := Option.map_eq_some_iff.1 hi
    simpa only [Scan.renumberSides] using (h2 j i' vs hi' hv).renumber
  | .unionErr h1 => simp only [Scan.renumber]; exact .unionErr h1.renumber
  | .array (h := hd) (i := i) (a := a) (c := c) (off := off) (on := on) (out := out) h1 h2 h3 =>
    have e : (Scan.array hd i [a] [c] off on out).renumber π =
        .array (hd.renumber π) (i.map (Scan.renumber π)) [a.renumber π] [c.renumber π] (off.map (Col.renumber π)) (on.map (Expr.renumber π)) out := by
      cases i <;> cases on <;> simp only [Scan.renumber, Expr.renumbers, List.map_cons, List.map_nil, Option.map_none, Option.map_some]
    rw [e]
    exact .array h1.renumber (by rw [offIds]; exact h2.renumber) h3.renumber
  | .arrayErr (h := hd) (i := i) (a := a) (c := c) (off := off) (on := on) (out := out) h1 h2 =>
    have e : (Scan.array hd i [a] [c] off on out).renumber π =
        .array (hd.renumber π) (i.map (Scan.renumber π)) [a.renumber π] [c.renumber π] (off.map (Col.renumber π)) (on.map (Expr.renumber π)) out := by
      cases i <;> cases on <;> simp only [Scan.renumber, Expr.renumbers, List.map_cons, List.map_nil, Option.map_none, Option.map_some]
    rw [e]
    exact .arrayErr h1.renumber (by rw [offIds]; exact h2.renumber)
  | .withs h1 h2 => simp only [Scan.renumber]; exact .withs (by rw [← addAll_renumber]; exact h1.renumber) (order_renumber h2)
  | .withsErr h1 => simp only [Scan.renumber]; exact .withsErr (by rw [← addAll_renumber]; exact h1.renumber)
  | .grouping h1 h2 => simp only [Scan.renumber]; exact .grouping h1.renumber (order_renumber h2)
  | .groupingErr h1 => simp only [Scan.renumber]; exact .groupingErr h1.renumber
  | .keyed h1 h2 => simp only [Scan.renumber]; exact .keyed h1.renumber (order_renumber h2)
  | .keyedErr h1 => simp only [Scan.renumber]; exact .keyedErr h1.renumber
  | .withRef h1 h2 h3 h4 =>
    simp only [Scan.renumber]
    exact .withRef (by rw [withs_renumber]; exact lookup_renumber _ h1) h2.renumber ((headVals ..).trans h3) (by rw [← rowsOf_renumber]; exact h4.map _)
  | .withErr h1 h2 => simp only [Scan.renumber]; exact .withErr (by rw [withs_renumber]; exact lookup_renumber _ h1) h2.renumber
  | .recursive h1 h2 h3 => simp only [Scan.renumber]; exact .recursive h1.renumber h2.renumber (by rw [← rowsOf_renumber]; exact h3.map _)
  | .recursiveBaseErr h1 => simp only [Scan.renumber]; exact .recursiveBaseErr h1.renumber
  | .recursiveErr h1 h2 => simp only [Scan.renumber]; exact .recursiveErr h1.renumber h2.renumber
  | .recursiveRef (h := hd) h1 =>
    simp only [Scan.renumber]
    have h2 := h1.renumber
    simp only [Scan.renumber] at h2
    rw [← show (hd.renumber π).all.length = hd.all.length from List.length_map ..] at h2
    exact .recursiveRef h2
  | .tvf h1 h2 h3 h4 h5 => simp only [Scan.renumber]; exact .tvf h1.renumber h2 h3 h4 (by rw [← rowsOf_renumber]; exact h5.map _)
  | .tvfErr h1 h2 => simp only [Scan.renumber]; exact .tvfErr h1.renumber h2
  | .tvfArgErr h1 => simp only [Scan.renumber]; exact .tvfArgErr h1.renumber
  | .orderBy h1 h2 h3 => simp only [Scan.renumber]; exact .orderBy h1.renumber h2.renumber h3.renumber
  | .limit (l := l) (n := n) (m := m) h1 h2 h3 h4 =>
    simp only [Scan.renumber]
    refine .limit h1.renumber h2 h3 ?_
    have h5 := h4.renumber (π := π)
    cases n <;> simpa only [List.map_drop, List.map_take] using h5
  | .pivot h1 h2 =>
    have h3 := h2.renumber
    simp only [Scan.renumber] at h3 ⊢
    exact .pivot (by rw [pivotAggs_renumber, h1]; rfl) h3
  | .unpivot (vs := vs) (c := c) (as := as) (n := n) (l := l) (k := k) (rows := rows) h1 h2 h3 h4 h5 h6 =>
    have h7 := h4.renumber
    rw [passedOn_renumber] at h7
    simp only [Scan.renumber]
    refine .unpivot (rows := rows.map (·.map (Asn.renumber π))) (by rw [lits_renumber]; exact h1) (by rw [renumbers_length, List.length_map]; exact h2) ?_ h7 ?_ ?_
    · rintro _ ha'
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
      rw [List.length_map, List.length_map]; exact h3 a ha
    · have e : ((as.map (·.map (Col.renumber π))).map fun a => a.map (·.id)).zip l = ((as.map fun a => a.map (·.id)).zip l).map fun a => (a.1.map π.to, a.2) := by
        simp only [List.map_map, Function.comp_def, Col.renumber, List.zip_map_left, Prod.map]; rfl
      rw [e, ids_renumber, show (c.renumber π).id = π.to c.id from rfl, List.mapM_map, show unpivoted ((vs.map (·.id)).map π.to) (π.to c.id) n
        (((as.map fun a => a.map (·.id)).zip l).map fun a => (a.1.map π.to, a.2)) ∘ Asn.renumber π =
          fun r => (unpivoted (vs.map (·.id)) c.id n ((as.map fun a => a.map (·.id)).zip l) r).map (·.map (Asn.renumber π)) from funext unpivoted_renumber]
      exact mapM_map_some h5
    · rw [← List.map_flatten]; exact h6.renumber
  | .unpivotErr h4 =>
    have h7 := h4.renumber
    rw [passedOn_renumber] at h7
    simp only [Scan.renumber]
    exact .unpivotErr h7
  | .sample h1 h2 h3 => simp only [Scan.renumber]; exact .sample h1.renumber (h2.map _) h3.renumber
  | .sampleErr h1 => simp only [Scan.renumber]; exact .sampleErr h1.renumber
  | .input hm h1 => exact .input (inputs_renumber hm) h1.renumber

theorem Rounds.Ev.renumber {x : Ctx} {o st f seen new res} (h : Rounds.Ev M x o st f seen new res) :
    Rounds.Ev M (x.renumber π) (o.renumber π) (Scan.renumberSides π st) f seen new res := by
  match h with
  | .done => exact .done
  | .next h0 h1 h2 => exact .next h0 (by rw [← bind_renumber]; exact h1.renumber) h2.renumber
  | .err h0 h1 => exact .err h0 (by rw [← bind_renumber]; exact h1.renumber)
  | .limit h0 h1 => exact .limit h0 h1

theorem InputOf.Ev.renumber {x : Ctx} {o i res} (h : InputOf.Ev M x o i res) :
    InputOf.Ev M (x.renumber π) (o.renumber π) (i.map (Scan.renumber π)) (renumberRows π res) := by
  match h with
  | .none => exact .none
  | .some h1 => exact .some h1.renumber
end

/-- **Other column numbers change nothing.** `π` is a bijection of the numbers, so nothing is captured.

題名: 式の中の列の番号を、違う番号は違う番号になるように付け替えても、同じ値を付け替えた番号の列に持つ行の上で、許される結果は変わらない

変数:
* `π` — 番号の付け替え
* `M` — 関数の意味
* `x` — テーブルの内容と、`WITH` で名付けた問い合わせ
* `o` — 外側の行
* `r` — 行
* `a` — 式
* `res` — 結果 -/
theorem Expr.ev_renumber (π : Renumber) (M : Meaning) (x : Ctx) (o r : Asn) (a : Expr) (res : Except Err Value) :
    Expr.Ev M (x.renumber π) (o.renumber π) (r.renumber π) (a.renumber π) res ↔ Expr.Ev M x o r a res :=
  ⟨fun h => by have := h.renumber (π := π.symm); rwa [x.renumber_back, o.renumber_back, r.renumber_back, a.renumber_back] at this, .renumber⟩

/-- 題名: 問い合わせの中の列の番号を、中の問い合わせも含めて、違う番号は違う番号になるように付け替えても、許される結果の行は、番号のほかは変わらない

変数:
* `π` — 番号の付け替え
* `M` — 関数の意味
* `x` — テーブルの内容と、`WITH` で名付けた問い合わせ
* `o` — 外側の行
* `s` — 問い合わせ
* `res` — 結果 -/
theorem Scan.ev_renumber (π : Renumber) (M : Meaning) (x : Ctx) (o : Asn) (s : Scan) (res : Except Err (List Asn)) :
    Scan.Ev M (x.renumber π) (o.renumber π) (s.renumber π) (renumberRows π res) ↔ Scan.Ev M x o s res :=
  ⟨fun h => by have := h.renumber (π := π.symm); rwa [x.renumber_back, o.renumber_back, s.renumber_back, renumberRows_back] at this, .renumber⟩

end Flowtract.GoogleSql.Tree
