import Flowtract.GoogleSql.Tree.SimNode
import Flowtract.GoogleSql.Tree.Over
import Flowtract.GoogleSql.Tree.Sorted

/-!
# Flowtract.GoogleSql.Tree.Preserve — the conversion preserves the meaning of the tree
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Source Err Res Value Table Each Rel Contract)

variable {D : Decls} {w : World} {db : Source} {node : String}

theorem pick_cols {cur : Slots} {cols : List Col} {q : Rel} {P : Plan} (h : pick cur cols q = .ok P) : P.cols = cols := (pick_ok h).1

theorem checked_pick {O : Outer} {cur : Slots} {cols : List Col} {q : Rel} {P0 P : Plan} (h : pick cur cols q = .ok P0) (h' : checked D O P0 = .ok P) :
    P.cols = cols := by cases checked_ok h'; exact pick_cols h

theorem checked_cols {O : Outer} {cols : List Col} {q : Rel} {P : Plan} (h' : checked D O ⟨q, cols⟩ = .ok P) : P.cols = cols := by cases checked_ok h'; rfl

/-- A converted scan has the columns the tree states.

意味: 変換が作る計画の列は、木の走査が上に渡す列そのものであること。 -/
theorem conv_cols {W : Withs} {O : Outer} {s : Scan} {P : Plan} (h : s.conv D W O = .ok P) : P.cols = s.head.cols := by
  cases s with
  | singleRow hd =>
    simp only [Scan.conv] at h
    split at h
    · cases h; symm; assumption
    · simp at h
  | table hd n a is =>
    simp only [Scan.conv, bind_ok, bad_else] at h
    obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h; exact checked_cols h
  | filter hd i p =>
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨_, _, _, _, _, h1, h⟩ := h; exact checked_pick h1 h
  | project hd cs i =>
    cases cs with
    | nil =>
      simp only [Scan.conv, bind_ok] at h
      obtain ⟨_, _, _, h1, h⟩ := h; exact checked_pick h1 h
    | cons c cs =>
      simp only [Scan.conv, bind_ok, refuse_else, bad_else] at h
      obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h; exact checked_cols h
  | join hd k l r on u =>
    simp only [Scan.conv, bind_ok, bad_else] at h
    obtain ⟨_, _, _, _, _, _, _, _, h1, h⟩ := h; exact checked_pick h1 h
  | aggregate hd i keys as =>
    simp only [Scan.conv, bind_ok, bad_else] at h
    obtain ⟨_, _, _, _, _, _, _, _, h1, h⟩ := h; exact checked_pick h1 h
  | analytic hd i gs =>
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨_, _, _, _, _, _, _, h1, h⟩ := h; exact checked_pick h1 h
  | setOp hd k is =>
    simp only [Scan.conv, bind_ok, bad_else, refuse_else] at h
    obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
    split at h
    · exact checked_cols h
    · split at h
      · exact checked_cols h
      · simp at h
  | array hd i as cs off on out =>
    match as, cs with
    | [a], [c] =>
      simp only [Scan.conv, bind_ok, bad_else] at h
      obtain ⟨_, _, _, _, _, _, _, _, h1, h⟩ := h; exact checked_pick h1 h
    | [], _ | _ :: _ :: _, _ | [_], [] | [_], _ :: _ :: _ => simp [Scan.conv, bind_ok] at h
  | grouping hd i ks as gs cs b =>
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨_, _, h⟩ := h
    split at h
    · cases h; assumption
    · simp at h
  | keyed hd s b =>
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨_, _, h⟩ := h
    split at h
    · cases h; assumption
    · simp at h
  | withs hd es q =>
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨_, _, _, _, h⟩ := h
    split at h
    · cases h; assumption
    · simp at h
  | withRef hd n =>
    simp only [Scan.conv, bind_ok, bad_else] at h
    obtain ⟨_, _, _, _, h⟩ := h; exact checked_cols h
  | tvf hd n a rs out args is sig =>
    simp only [Scan.conv, bind_ok, refuse_else, bad_else] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h; exact checked_cols h
  | orderBy hd i is =>
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨_, _, _, _, _, h1, h⟩ := h; exact checked_pick h1 h
  | limit hd i c off =>
    simp only [Scan.conv, bind_ok, refuse_else] at h
    obtain ⟨_, _, _, h⟩ := h
    split at h
    · simp only [bind_ok, bad_else] at h
      obtain ⟨_, _, _, _, _, _, _, _, h1, h⟩ := h; exact checked_pick h1 h
    · simp only [bind_ok, refuse_else] at h
      obtain ⟨_, _, _, _, h1, h⟩ := h; exact checked_pick h1 h

/-! ## Parts of expressions -/

theorem valueArgs_cons {a : Expr} {as : List Expr} : valueArgs (a :: as) = if (partOf a).isSome then valueArgs as else a :: valueArgs as := by
  unfold valueArgs
  rw [List.filter_cons]
  cases partOf a <;> rfl

theorem valueArgs_all {as : List Expr} (h : (valueArgs as).length = as.length) : valueArgs as = as :=
  (List.filter_sublist (l := as)).eq_of_length h

theorem noHoist_ok {n : Nat} {hs : List Hoist} {s : String} {u : Unit} (h : noHoist n hs s = .ok u) : hs = [] := by
  unfold noHoist at h
  split at h
  · rename_i h'; simpa using h'.2
  · simp at h

theorem subKind_ok {kind : String} {k : Core.SubKind} (h : subKind kind = .ok k) : (kind = "SCALAR" ∧ k = .scalar) ∨ (kind = "EXISTS" ∧ k = .exists) := by
  unfold subKind at h
  split at h
  · cases h; exact .inl ⟨by assumption, rfl⟩
  · split at h
    · cases h; exact .inr ⟨by assumption, rfl⟩
    · simp at h

theorem handed_ok {o : Asn} {ρo : Row} {O : Outer} {cur : Slots} {n : Nat} {ps : List (Col × Bool)} {x : List (Col × Nat) × List Hoist} (h : handed O cur n ps = .ok x) (hO : Sees O o ρo) :
    Handing o ρo cur n ps x.1 x.2 := by
  simp only [handed, bad_else] at h
  obtain ⟨h1, h⟩ := h
  obtain ⟨vs, h2, h3⟩ := handedFrom_ok hO h
  have hn : (ps.map (·.1.id)).Nodup := by simpa [distinctIds, Function.comp_def] using h1
  exact ⟨vs, h2, fun r ρ ext hr hl => ⟨hn, h3 r ρ ext hr hl⟩⟩

/-- What the conversion of a subquery without an operand is. -/
theorem subquery_ok {W : Withs} {O : Outer} {cur : Slots} {t : Ty} {kind : String} {ps : List (Col × Bool)} {s : Scan} {e : Core.Expr} {hs : List Hoist}
    (h : (Expr.subquery t kind ps none s).conv D W O cur = .ok (e, hs)) :
    (kind = "ARRAY" ∧ s.head.ordered = false ∧ ∃ r, handed O cur cur.length ps = .ok r ∧ ∃ types ty P, s.conv D W ⟨r.1, types⟩ = .ok P ∧ P.cols.length = 1 ∧
      e = .col (cur.length + r.2.length) ∧ hs = r.2 ++ [.sub .scalar (arraySub ty P.rel)]) ∨
    (kind = "ARRAY" ∧ ∃ r, handed O cur cur.length ps = .ok r ∧ ∃ types ty P c j, s.sorted D W ⟨r.1, types⟩ = .ok P ∧ s.head.cols = [c] ∧ place P.cur c = .ok j ∧
      e = .col (cur.length + r.2.length) ∧ hs = r.2 ++ [.sub .scalar (arrayBy ty P j)]) ∨
    ∃ k, ((kind = "SCALAR" ∧ k = .scalar) ∨ (kind = "EXISTS" ∧ k = .exists)) ∧ ∃ r, handed O cur cur.length ps = .ok r ∧ ∃ types P, s.conv D W ⟨r.1, types⟩ = .ok P ∧
      ¬(k = .scalar ∧ P.cols.length ≠ 1) ∧ e = .col (cur.length + r.2.length) ∧ hs = r.2 ++ [.sub k P.rel] := by
  by_cases hk : kind = "ARRAY"
  · subst hk
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨cols, h2, types, _, ty, _, h⟩ := h
    split at h
    · obtain ⟨P, h3, h⟩ := bind_ok.1 h
      split at h
      · rename_i c hc
        obtain ⟨j, h4, h⟩ := bind_ok.1 h
        cases h
        exact .inr (.inl ⟨rfl, cols, h2, types, ty, P, c, j, h3, hc, h4, rfl, rfl⟩)
      · simp at h
    · rename_i h1
      simp only [bind_ok, bad_else] at h
      obtain ⟨P, h3, h4, h⟩ := h
      cases h
      exact .inl ⟨rfl, by simpa using h1, cols, h2, types, ty, P, h3, by simpa using h4, rfl, rfl⟩
  · rw [Expr.conv] at h
    · simp only [bind_ok, bad_else] at h
      obtain ⟨k, h1, cols, h2, types, _, P, h3, h4, h⟩ := h
      cases h
      exact .inr (.inr ⟨k, subKind_ok h1, cols, h2, types, P, h3, h4, rfl, rfl⟩)
    · exact hk

/-! What the conversion of a scan with an order is. -/

theorem sorted_order_ok {W : Withs} {O : Outer} {hd : Head} {i : Scan} {is : List OrderItem} {P : OrderedPlan} (h : (Scan.orderBy hd i is).sorted D W O = .ok P) :
    hd.ordered = true ∧ ∃ q, i.conv D W O = .ok q ∧ ∃ os, orderExprs O (slots q.cols) is = .ok os ∧ P = ⟨shown hd.cols (slots q.cols), q.rel, os⟩ := by
  simp only [Scan.sorted, bind_ok, bad_else, Except.ok.injEq] at h
  obtain ⟨h1, q, h2, os, h3, rfl⟩ := h
  exact ⟨by simpa using h1, q, h2, os, h3, rfl⟩

theorem sorted_limit_ok {W : Withs} {O : Outer} {hd : Head} {i : Scan} {c off : Option Expr} {P : OrderedPlan} (h : (Scan.limit hd i c off).sorted D W O = .ok P) :
    hd.ordered = true ∧ off = none ∧ ∃ c' n r, c = some c' ∧ countOf c' = .ok n ∧ i.sorted D W O = .ok r ∧ P = ⟨shown hd.cols r.cur, .limit r.order n r.rel, r.order⟩ := by
  simp only [Scan.sorted, bind_ok, bad_else, refuse_else, orRefuse_ok, Except.ok.injEq] at h
  obtain ⟨h1, h2, n, ⟨c, rfl, h3⟩, r, h4, rfl⟩ := h
  exact ⟨by simpa using h1, by simpa using h2, c, n, r, rfl, h3, h4, rfl⟩

theorem sorted_project_ok {W : Withs} {O : Outer} {hd : Head} {i : Scan} {cs : List (Col × Expr)} {P : OrderedPlan} (h : (Scan.project hd cs i).sorted D W O = .ok P) :
    hd.ordered = true ∧ ∃ r es hs, i.sorted D W O = .ok r ∧ Computed.conv D W O r.cur cs = .ok (es, hs) ∧ distinctIds (cs.map (·.1)) = true ∧
      separateIds (r.cur.filterMap id) (cs.map (·.1)) = true ∧
      P = ⟨shown hd.cols (r.cur ++ slots (cs.map (·.1))), .project ((List.range r.cur.length).map .col ++ es) (hoist hs r.cur.length r.rel), r.order⟩ := by
  simp only [Scan.sorted, bind_ok, bad_else, Except.ok.injEq] at h
  obtain ⟨h1, r, h2, ⟨es, hs⟩, h3, h4, rfl⟩ := h
  simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_or, Bool.not_eq_false] at h4
  exact ⟨by simpa using h1, r, es, hs, h2, h3, h4.1, h4.2, rfl⟩

theorem joinOf_ok {kind : String} {p q : Plan} {j : Core.JoinKind × Plan × Plan} (h : joinOf kind p q = .ok j) :
    (∃ k, j = (k, p, q) ∧ ((kind = "INNER" ∧ k = .inner) ∨ (kind = "LEFT" ∧ k = .left) ∨ (kind = "FULL" ∧ k = .full))) ∨
      (kind = "RIGHT" ∧ j = (.left, q, p)) := by
  unfold joinOf at h
  split at h
  · cases h; exact .inl ⟨_, rfl, .inl ⟨by assumption, rfl⟩⟩
  · split at h
    · cases h; exact .inl ⟨_, rfl, .inr (.inl ⟨by assumption, rfl⟩)⟩
    · split at h
      · cases h; exact .inl ⟨_, rfl, .inr (.inr ⟨by assumption, rfl⟩)⟩
      · split at h
        · cases h; exact .inr ⟨by assumption, rfl⟩
        · simp at h

theorem winGroups_args {p : Option (List (Col × Bool))} {is : Option (List OrderItem)} {fs : List (Col × Win)} :
    (WinGroup.flat (.mk p is fs)).flatMap WinSpec.args = fs.flatMap fun f => f.2.args := by
  unfold WinGroup.flat; rw [List.flatMap_map]; rfl

theorem table_places {cs : List Col} {is ps : List Nat} {lay : Layout} {n : String} (hl : is.length ≤ cs.length)
    (h : Each (fun (x : Col × Nat) p => (match lay.pos[x.2]? with
      | some (some p) => .ok p
      | some none => refuse (.noValueRead n x.1.name x.1.type.show)
      | none => bad "ResolvedTableScan" s!"column {x.1.name} is not declared" : V Nat) = .ok p) (cs.zip is) ps) :
    Each (fun i p => lay.pos[i]? = some (some p)) is ps := by
  rw [← List.map_snd_zip hl]
  refine Each.map_left.1 (Each.mono (fun x p h => ?_) h)
  split at h
  · cases h; assumption
  · simp at h
  · simp at h

/-! ## The theorem -/

mutual

theorem Expr.sim {W : Withs} {x : Ctx} (hx : CtxOk D w db node W x) {O : Outer} {o : Asn} {ρo : Row} (hO : Sees O o ρo) {cur : Slots} :
    ∀ (a : Expr) {e : Core.Expr} {hs : List Hoist}, a.conv D W O cur = .ok (e, hs) →
      ESim (meaning D w node) x o w db node ρo cur a e hs ∧ Quiet (meaning D w node) x o w db node ρo cur a hs
  | .lit t l _ _, _, _, h => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨s, _, h⟩ := h
    split at h
    · split at h
      · cases h; exact ⟨esim_lit (by assumption), fun _ _ _ _ _ _ h => by cases h⟩
      · simp at h
    · simp at h
  | .col c k, _, _, h => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨_, h1, h⟩ := h
    cases h; exact ⟨esim_colExpr hO h1, fun _ _ _ _ _ _ h => by cases h⟩
  | .call f t as, _, _, h => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨⟨es, hs⟩, h1, s, h2, h⟩ := h
    obtain ⟨L, _, Q⟩ := Exprs.sim hx hO as h1
    split at h
    · simp only [refuse_else, bind_ok, orRefuse_ok] at h
      obtain ⟨h3, e, h4, h⟩ := h
      cases h
      have hp := lazy_parts fun e => h3 (.inr e)
      rw [hp] at L Q
      have S := esim_lazy (t := t) (by assumption) h4 L hp Q
      refine ⟨S, fun ρ hc r hr p e ha => ?_⟩
      cases ha with
      | extern h => exact absurd (by assumption) h.1
      | call ha h => exact Q ρ hc r hr _ (hp ▸ ha) p e h
    · split at h
      · simp only [refuse_else] at h
        obtain ⟨_, h⟩ := h
        cases h
        have S := esim_extern (t := t) (by assumption) (by assumption) L
        refine ⟨S, fun ρ hc r hr p e hp => ?_⟩
        cases hp with
        | extern _ => exact S.column (by simp) hc hr
        | call ha hp => exact Q ρ hc.left r hr _ ha p e hp
      · split at h
        · obtain ⟨rfl, rfl, rfl⟩ := fresh_ok h1 h
          have S := esim_fresh (D := D) (w := w) (db := db) (node := node) (x := x) (o := o) (ρo := ρo) (cur := cur) (t := t) (by assumption) (by assumption) (by assumption)
          refine ⟨S, fun ρ hc r hr p e hp => ?_⟩
          cases hp with
          | extern _ => exact S.column (by simp) hc hr
          | call ha _ => cases ha
        simp only [bind_ok, orRefuse_ok, Option.bind_eq_some_iff] at h
        obtain ⟨e, ⟨op, h4, h5⟩, h⟩ := h
        cases h
        have hn : f.name ∉ lazyNames := by assumption
        have hs' : scalarCallee D f = none := by assumption
        refine ⟨esim_call hn hs' (by assumption) (sqlType_ok h2) h4 h5 L, fun ρ hc r hr p e hp => ?_⟩
        cases hp with
        | extern h => have := h.2; rw [hs'] at this; cases this
        | call ha hp => exact Q ρ hc r hr _ ha p e hp
  | .cast t a s, _, _, h => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨⟨e, hs⟩, h1, h⟩ := h
    obtain ⟨ih, Q⟩ := Expr.sim hx hO a h1
    split at h
    · cases h; exact ⟨esim_cast_same (by assumption) ih, fun ρ hc r hr p e hp => by cases hp with | cast hp => exact Q ρ hc r hr p e hp⟩
    · split at h
      · cases h; exact ⟨esim_cast (by assumption) (by assumption) ih, fun ρ hc r hr p e hp => by cases hp with | cast hp => exact Q ρ hc r hr p e hp⟩
      · simp at h
  | .makeStruct t as, _, _, h => by
    simp only [Expr.conv, bind_ok, bad_else] at h
    obtain ⟨⟨es, hs⟩, h1, h2, names, _, _, h⟩ := h
    obtain ⟨L, hl, Q⟩ := Exprs.sim hx hO as h1
    rw [valueArgs_all (by simpa [hl] using h2)] at L Q
    cases h
    exact ⟨esim_struct L, fun ρ hc r hr p e hp => by cases hp with | makeStruct ha hp => exact Q ρ hc r hr _ ha p e hp⟩
  | .getField t a i, _, _, h => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨⟨e, hs⟩, h1, h⟩ := h
    obtain ⟨ih, Q⟩ := Expr.sim hx hO a h1
    cases h; exact ⟨esim_field ih, fun ρ hc r hr p e hp => by cases hp with | getField hp => exact Q ρ hc r hr p e hp⟩
  | .subquery t kind ps (some a) s, _, _, h => by
    simp only [Expr.conv, bind_ok, refuse_else, bad_else] at h
    obtain ⟨h1, ⟨e, hs⟩, h2, ⟨cols, outs⟩, h4, types, _, ty, _, more, _, P, h5, h6, h⟩ := h
    cases h
    obtain ⟨ih, Q⟩ := Expr.sim hx hO a h2
    have S := esim_in (t := t) (by simpa using h1) ih (by simpa using h6) (conv_cols h5) (handed_ok h4 hO) (Scan.sim hx s h5)
    refine ⟨S, fun ρ hc r hr p e hp => ?_⟩
    cases hp with
    | sub => exact S.column (by simp) hc hr
    | operand _ hp => exact Q ρ hc.left.left r hr p e hp
  | .subquery t kind ps none s, _, _, h => by
    rcases subquery_ok h with ⟨rfl, _, ⟨cols, outs⟩, h1, types, ty, P, h2, h3, rfl, rfl⟩ | ⟨rfl, ⟨cols, outs⟩, h1, types, ty, P, c, j, h2, h3, h4, rfl, rfl⟩ | ⟨k, hk, ⟨cols, outs⟩, h1, types, P, h2, h3, rfl, rfl⟩
    · have S : ESim (meaning D w node) x o w db node ρo cur (.subquery t "ARRAY" ps none s) (.col (cur.length + outs.length)) (outs ++ [.sub .scalar (arraySub ty P.rel)]) := esim_array rfl h3 (conv_cols h2) (handed_ok h1 hO) (Scan.sim hx s h2)
      exact ⟨S, fun ρ hc r hr p e hp => by cases hp; exact S.column (by simp) hc hr⟩
    · have S : ESim (meaning D w node) x o w db node ρo cur (.subquery t "ARRAY" ps none s) (.col (cur.length + outs.length)) (outs ++ [.sub .scalar (arrayBy ty P j)]) :=
        esim_array_by rfl h3 h4 (handed_ok h1 hO) (Scan.sorted_sim hx s h2)
      exact ⟨S, fun ρ hc r hr p e hp => by cases hp; exact S.column (by simp) hc hr⟩
    · refine (fun S => ⟨S, fun ρ hc r hr p e hp => by cases hp; exact S.column (by simp) hc hr⟩) (esim_subquery ?_ (conv_cols h2) (handed_ok h1 hO) (Scan.sim hx s h2))
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl, by simpa using h3⟩
      · exact .inr ⟨rfl, rfl⟩

theorem Exprs.sim {W : Withs} {x : Ctx} (hx : CtxOk D w db node W x) {O : Outer} {o : Asn} {ρo : Row} (hO : Sees O o ρo) {cur : Slots} :
    ∀ (as : List Expr) {es : List Core.Expr} {hs : List Hoist}, Exprs.conv D W O cur as = .ok (es, hs) →
      LSim (meaning D w node) x o w db node ρo cur (valueArgs as) es hs ∧ es.length = (valueArgs as).length ∧
        LQuiet (meaning D w node) x o w db node ρo cur (valueArgs as) hs
  | [], _, _, h => by cases h; exact ⟨LSim.nil, rfl, LQuiet.nil⟩
  | a :: as, _, _, h => by
    rw [valueArgs_cons]
    simp only [Exprs.conv] at h
    split at h
    · rename_i hp; rw [ite_eq_left hp]; exact Exprs.sim hx hO as h
    · rename_i hp; rw [ite_eq_right hp]
      simp only [bind_ok] at h
      obtain ⟨⟨e, hs⟩, h1, ⟨es, hs'⟩, h2, h⟩ := h
      cases h
      obtain ⟨L, hl, Q⟩ := Exprs.sim hx hO as h2
      obtain ⟨S, q⟩ := Expr.sim hx hO a h1
      exact ⟨LSim.cons S L, congrArg (· + 1) hl, LQuiet.cons q Q⟩

theorem Computed.sim {W : Withs} {x : Ctx} (hx : CtxOk D w db node W x) {O : Outer} {o : Asn} {ρo : Row} (hO : Sees O o ρo) {cur : Slots} :
    ∀ (cs : List (Col × Expr)) {es : List Core.Expr} {hs : List Hoist}, Computed.conv D W O cur cs = .ok (es, hs) →
      LSim (meaning D w node) x o w db node ρo cur (cs.map (·.2)) es hs ∧ es.length = cs.length
  | [], _, _, h => by cases h; exact ⟨LSim.nil, rfl⟩
  | (_, a) :: as, _, _, h => by
    simp only [Computed.conv, bind_ok] at h
    obtain ⟨⟨e, hs⟩, h1, ⟨es, hs'⟩, h2, h⟩ := h
    cases h
    obtain ⟨L, hl⟩ := Computed.sim hx hO as h2
    exact ⟨LSim.cons (Expr.sim hx hO a h1).1 L, congrArg (· + 1) hl⟩

theorem Aggs.sim {W : Withs} {x : Ctx} (hx : CtxOk D w db node W x) {O : Outer} {o : Asn} {ρo : Row} (hO : Sees O o ρo) {cur : Slots} :
    ∀ (as : List (Col × Agg)) {gs : List Core.AggCall} {hs : List Hoist}, Aggs.conv D W O cur as = .ok (gs, hs) →
      ∃ ys : List (List Core.Expr × Core.AggCall), gs = ys.map (·.2) ∧ AggsAs D as ys ∧
        LSim (meaning D w node) x o w db node ρo cur (as.flatMap aggArgs) (ys.flatMap (·.1)) hs
  | [], _, _, h => by cases h; exact ⟨[], rfl, trivial, LSim.nil⟩
  | (c, .mk f t as d n hv is l) :: rest, _, _, h => by
    simp only [Aggs.conv, bind_ok, refuse_else] at h
    obtain ⟨m, h1, ⟨es, hs⟩, h4, h5, g, h6, ⟨gs, hs'⟩, h7, h⟩ := h
    cases h
    obtain ⟨L, hl, _⟩ := Exprs.sim hx hO as h4
    rw [valueArgs_all (by simpa [hl] using h5)] at L
    obtain ⟨ys, rfl, h8, L'⟩ := Aggs.sim hx hO rest h7
    exact ⟨(es, g) :: ys, rfl, ⟨⟨c, f, t, as, d, n, hv, is, l, m, rfl, by simpa using h5, h1, h6⟩, h8⟩, L.append L'⟩

theorem Wins.sim {W : Withs} {x : Ctx} (hx : CtxOk D w db node W x) {O : Outer} {o : Asn} {ρo : Row} (hO : Sees O o ρo) {cur : Slots} :
    ∀ (fs : List (Col × Win)) {ess : List (List Core.Expr)} {hs : List Hoist}, Wins.conv D W O cur fs = .ok (ess, hs) →
      LSim (meaning D w node) x o w db node ρo cur (fs.flatMap fun f => f.2.args) ess.flatten hs ∧ Each (fun (f : Col × Win) es => es.length = f.2.args.length) fs ess
  | [], _, _, h => by cases h; exact ⟨LSim.nil, trivial⟩
  | (c, .mk f t as d n fr) :: rest, _, _, h => by
    simp only [Wins.conv, bind_ok, refuse_else] at h
    obtain ⟨⟨es, hs⟩, h4, h5, ⟨ess, hs'⟩, h7, h⟩ := h
    cases h
    obtain ⟨L, hl, _⟩ := Exprs.sim hx hO as h4
    rw [valueArgs_all (by simpa [hl] using h5)] at L
    obtain ⟨L', hl'⟩ := Wins.sim hx hO rest h7
    exact ⟨L.append L', show es.length = as.length by simpa using h5, hl'⟩

theorem Groups.sim {W : Withs} {x : Ctx} (hx : CtxOk D w db node W x) {O : Outer} {o : Asn} {ρo : Row} (hO : Sees O o ρo) {cur : Slots} :
    ∀ (gs : List WinGroup) {ess : List (List Core.Expr)} {hs : List Hoist}, Groups.conv D W O cur gs = .ok (ess, hs) →
      LSim (meaning D w node) x o w db node ρo cur ((gs.flatMap WinGroup.flat).flatMap WinSpec.args) ess.flatten hs ∧
        Each (fun (f : WinSpec) es => es.length = f.args.length) (gs.flatMap WinGroup.flat) ess
  | [], _, _, h => by cases h; exact ⟨LSim.nil, trivial⟩
  | .mk p is fs :: rest, _, _, h => by
    simp only [Groups.conv, bind_ok] at h
    obtain ⟨⟨ess, hs⟩, h1, ⟨ess', hs'⟩, h2, h⟩ := h
    cases h
    obtain ⟨L, hl⟩ := Wins.sim hx hO fs h1
    obtain ⟨L', hl'⟩ := Groups.sim hx hO rest h2
    rw [List.flatMap_cons, List.flatMap_append, winGroups_args, List.flatten_append]
    exact ⟨L.append L', Each.append (Each.map_left.1 hl) hl'⟩

theorem On.sim {W : Withs} {x : Ctx} (hx : CtxOk D w db node W x) {O : Outer} {o : Asn} {ρo : Row} (hO : Sees O o ρo) {cur : Slots} :
    ∀ (on : Option Expr) {e : Core.Expr}, On.conv D W O cur on = .ok e → OnSim (meaning D w node) x o w db node ρo cur on e
  | none, _, h => by cases h; exact .inl ⟨rfl, rfl⟩
  | some p, _, h => by
    simp only [On.conv, bind_ok] at h
    obtain ⟨⟨e, hs⟩, h1, _, h2, h⟩ := h
    cases h; cases noHoist_ok h2
    exact .inr ⟨p, rfl, (Expr.sim hx hO p h1).1⟩

theorem Cond.sim {W : Withs} {x : Ctx} (hx : CtxOk D w db node W x) {O : Outer} {o : Asn} {ρo : Row} (hO : Sees O o ρo) {cur : Slots} {outer : Bool} :
    ∀ (on : Option Expr) {p : Option Core.Expr}, Cond.conv D W O cur outer on = .ok p → (on = none ∧ p = none) ∨
      ∃ on' p', on = some on' ∧ p = some p' ∧ outer = false ∧ ESim (meaning D w node) x o w db node ρo cur on' p' []
  | none, _, h => by cases h; exact .inl ⟨rfl, rfl⟩
  | some p, _, h => by
    simp only [Cond.conv, bind_ok, refuse_else] at h
    obtain ⟨h0, ⟨e, hs⟩, h1, _, h2, h⟩ := h
    cases h; cases noHoist_ok h2
    exact .inr ⟨p, e, rfl, rfl, by simpa using h0, (Expr.sim hx hO p h1).1⟩

theorem Input.sim {W : Withs} {x : Ctx} (hx : CtxOk D w db node W x) {O : Outer} :
    ∀ (i : Option Scan) {q : Plan}, Input.conv D W O i = .ok q → InputSim D x w db node O i q
  | none, _, h => by cases h; rfl
  | some i, _, h => Scan.sim hx i h

theorem Entries.sim {W : Withs} {x : Ctx} (hx : CtxOk D w db node W x) (o : Asn) :
    ∀ (es : List (String × Scan)) {W' : Withs}, Entries.conv D W es = .ok W' → CtxOk D w db node W' (x.addAll o es)
  | [], _, h => by cases h; exact hx
  | (n, s) :: es, _, h => by
    simp only [Entries.conv, bind_ok] at h
    obtain ⟨p, h1, h⟩ := h
    exact Entries.sim (x := x.add n s o) ⟨hx.1, show Each _ ((n, p) :: _) ((n, s, o, x) :: x.withs) from ⟨⟨rfl, conv_cols h1, Scan.sim hx s h1⟩, hx.2⟩⟩ o es h

theorem Inputs.sim {W : Withs} {x : Ctx} (hx : CtxOk D w db node W x) {O : Outer} :
    ∀ (is : List (Scan × List Col)) {qs : List Rel}, Inputs.conv D W O is = .ok qs → ISim D x w db node O is qs
  | [], _, h => by cases h; exact isim_nil
  | (s, cs) :: is, _, h => by
    simp only [Inputs.conv, bind_ok, both_ok, pure_ok] at h
    obtain ⟨⟨r, qs⟩, ⟨⟨q, h1, ps, h2, h3⟩, h4⟩, h⟩ := h
    cases h; cases h3
    exact isim_cons (Scan.sim hx s h1) h2 (Inputs.sim hx is h4)

theorem TvfArgs.sim {W : Withs} {x : Ctx} (hx : CtxOk D w db node W x) {O : Outer} :
    ∀ (as : List TvfArg) {vs : Row} {m : Option String} {q : Option (Rel × Nat)}, TvfArgs.conv D W O as = .ok (vs, m, q) → TSim D x w db node O as vs m q
  | [], _, _, _, h => by cases h; exact tsim_nil
  | .scalar e :: as, _, _, _, h => by
    simp only [TvfArgs.conv, bind_ok, orRefuse_ok] at h
    obtain ⟨v, h1, ⟨vs, m, q⟩, h2, h⟩ := h
    cases h; exact tsim_scalar h1 (TvfArgs.sim hx as h2)
  | .model n k :: as, _, _, _, h => by
    simp only [TvfArgs.conv, bind_ok, refuse_else, orRefuse_ok] at h
    obtain ⟨⟨vs, m, q⟩, h2, h3, m', h4, h⟩ := h
    cases h
    obtain rfl : m = none := by simpa using h3
    exact tsim_model h4 (TvfArgs.sim hx as h2)
  | .relation s cs :: as, _, _, _, h => by
    simp only [TvfArgs.conv, bind_ok, refuse_else] at h
    obtain ⟨_, p, h1, ps, h2, ⟨vs, m, q⟩, h3, h4, h⟩ := h
    cases h
    obtain rfl : q = none := by simpa using h4
    exact tsim_relation (Scan.sim hx s h1) h2 (TvfArgs.sim hx as h3)

/-- **The rows a scan of the tree may give are rows its plan may give.** -/
theorem Scan.sim {W : Withs} {x : Ctx} (hx : CtxOk D w db node W x) {O : Outer} :
    ∀ (s : Scan) {P : Plan}, s.conv D W O = .ok P → SSim (meaning D w node) x w db node O s P
  | .singleRow hd, _, h => by
    simp only [Scan.conv] at h
    split at h
    · cases h
      refine ssim_intro rfl fun _ _ hv => ?_
      cases hv with
      | singleRow => exact ⟨_, rfl, [[]], .refl _, ⟨⟨rfl, fun i c h => by simp [slots] at h⟩, trivial⟩, fun r hr i _ => by obtain rfl := List.mem_singleton.1 hr; rfl⟩
      | input hm => cases hm
    · simp at h
  | .table hd n a is, _, h => by
    simp only [Scan.conv, bind_ok, orRefuse_ok, bad_else] at h
    obtain ⟨lay, h1, _, h2, h3, _, ps, h4, h⟩ := h
    refine plain_node h fun _ hc hv => ?_
    have hl : hd.cols.length = (hd.at is).length := by simpa using h2
    exact table_sim hx.1 h1 hl (by simpa using h3) (table_places (Nat.le_of_eq hl.symm) (mapM_ok h4)) rfl (by split at hc <;> first | exact hc | exact hc.1) hv
  | .filter hd i p, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨q, h1, ⟨e, hs⟩, h2, P0, h3, h⟩ := h
    exact filter_node (Scan.sim hx i h1) (fun hO => (Expr.sim hx hO p h2).1) h3 h
  | .project hd [] i, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨q, h1, P0, h3, h⟩ := h
    exact same_node (Scan.sim hx i h1) h3 h
  | .project hd (c :: cs) i, _, h => by
    simp only [Scan.conv, bind_ok, refuse_else, bad_else] at h
    obtain ⟨q, h1, ⟨es, hs⟩, h2, h4, h5, out, h6, h⟩ := h
    have h5 : ((c :: cs).map (·.1)).all (hd.cols.contains ·) = true := by revert h5; cases ((c :: cs).map (·.1)).all (hd.cols.contains ·) <;> simp
    exact project_node (Scan.sim hx i h1) (fun hO => (Computed.sim hx hO (c :: cs) h2).1) (by simpa using h4)
      (fun c hc => by simpa using List.all_eq_true.1 h5 c hc) h6 h
  | .join hd k l r on u, _, h => by
    simp only [Scan.conv, bind_ok, both_ok, bad_else] at h
    obtain ⟨⟨p, q⟩, ⟨h1, h2⟩, j, h3, h4, c, h5, P0, h6, h⟩ := h
    have il := Scan.sim hx l h1
    have ir := Scan.sim hx r h2
    rcases joinOf_ok h3 with ⟨jk, rfl, hk⟩ | ⟨rfl, rfl⟩
    · exact join_node il ir (conv_cols h1) (conv_cols h2) hk (by simpa using h4) (fun hO => On.sim hx hO on h5) h6 h
    · exact join_right_node il ir (conv_cols h1) (conv_cols h2) (by simpa using h4) (fun hO => On.sim hx hO on h5) h6 h
  | .aggregate hd i keys as, _, h => by
    simp only [Scan.conv, bind_ok, bad_else] at h
    obtain ⟨q, h1, ⟨ks, hs⟩, h2, ⟨gs, hs'⟩, h3, h4, P0, h5, h⟩ := h
    refine aggregate_node (Scan.sim hx i h1) (by simpa using h4) (fun hO => ?_) h5 h
    obtain ⟨L, hl⟩ := Computed.sim hx hO keys h2
    obtain ⟨ys, h6, h7, L'⟩ := Aggs.sim hx hO as h3
    exact ⟨hl, ys, h6, h7, L.append L'⟩
  | .analytic hd i gs, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨q, h1, ⟨ass, hs⟩, h2, ⟨cur, r⟩, h3, P0, h4, h⟩ := h
    exact analytic_node (Scan.sim hx i h1) (fun hO => (Groups.sim hx hO gs h2).1) (fun hO => (Groups.sim hx hO gs h2).2) h3 h4 h
  | .setOp hd k is, _, h => by
    simp only [Scan.conv, bind_ok, bad_else, refuse_else] at h
    obtain ⟨h1, _, _, h2, qs, h3, q, h4, h⟩ := h
    have hl : ∀ i ∈ is, (kept i.2).length = hd.cols.length := fun i hi => by
      have := h2; simp only [List.any_eq_true, not_exists, not_and] at this
      simpa using this i hi
    split at h
    · exact union_node (Inputs.sim hx is h3) h4 (.inl ⟨by assumption, rfl⟩) (by simpa using h1) hl h
    · split at h
      · exact union_node (Inputs.sim hx is h3) h4 (.inr ⟨by assumption, rfl⟩) (by simpa using h1) hl h
      · simp at h
  | .array hd i [a] [c] off on out, _, h => by
    simp only [Scan.conv, bind_ok, bad_else] at h
    obtain ⟨q, h1, ⟨e, hs⟩, h2, h3, p, h4, P0, h5, h⟩ := h
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at h3
    exact array_node (Input.sim hx i h1) (fun hO => (Expr.sim hx hO a h2).1) h3.1 h3.2 (fun hO => Cond.sim hx hO on h4) h5 h
  | .array hd i [] _ off on out, _, h | .array hd i (_ :: _ :: _) _ off on out, _, h | .array hd i [_] [] off on out, _, h
  | .array hd i [_] (_ :: _ :: _) off on out, _, h => by simp [Scan.conv, bind_ok] at h
  | .grouping hd i ks as gs cs b, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨p, h2, h⟩ := h
    split at h
    · cases h
      refine ssim_intro rfl fun {o _ _} hO hc hv => ?_
      cases hv with
      | grouping hv hp =>
        obtain ⟨_, e, t, h3, h4, h5⟩ := (Scan.sim hx b h2).ok hO hc hv
        cases e
        have hp := perm_of_ite hp
        obtain ⟨t', h6, h7⟩ := Each.perm hp.symm h4
        exact ⟨_, rfl, t', h3.perm _ _ _ h6, h7, fun r hr => h5 r (hp.mem_iff.1 hr)⟩
      | groupingErr hv => exact not_ok ((Scan.sim hx b h2).ok hO hc hv)
      | input hm => cases hm
    · simp at h
  | .keyed hd s b, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨p, h2, h⟩ := h
    split at h
    · cases h
      refine ssim_intro rfl fun {o _ _} hO hc hv => ?_
      cases hv with
      | keyed hv hp =>
        obtain ⟨_, e, t, h3, h4, h5⟩ := (Scan.sim hx b h2).ok hO hc hv
        cases e
        have hp := perm_of_ite hp
        obtain ⟨t', h6, h7⟩ := Each.perm hp.symm h4
        exact ⟨_, rfl, t', h3.perm _ _ _ h6, h7, fun r hr => h5 r (hp.mem_iff.1 hr)⟩
      | keyedErr hv => exact not_ok ((Scan.sim hx b h2).ok hO hc hv)
      | input hm => cases hm
    · simp at h
  | .withs hd es q, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨W', h1, p, h2, h⟩ := h
    split at h
    · cases h
      refine ssim_intro rfl fun {o _ _} hO hc hv => ?_
      cases hv with
      | withs hv hp =>
        obtain ⟨_, e, t, h3, h4, h5⟩ := (Scan.sim (Entries.sim hx o es h1) q h2).ok hO hc hv
        cases e
        have hp := perm_of_ite hp
        obtain ⟨t', h6, h7⟩ := Each.perm hp.symm h4
        exact ⟨_, rfl, t', h3.perm _ _ _ h6, h7, fun r hr => h5 r (hp.mem_iff.1 hr)⟩
      | withsErr hv => exact not_ok ((Scan.sim (Entries.sim hx o es h1) q h2).ok hO hc hv)
      | input hm => cases hm
    · simp at h
  | .withRef hd n, _, h => by
    simp only [Scan.conv, bind_ok, orRefuse_ok, bad_else] at h
    obtain ⟨p, h1, h2, h3, h⟩ := h
    exact with_node hx h1 (by simpa using h2) (by simpa using h3) h
  | .tvf hd n a rs out as is sig, _, h => by
    simp only [Scan.conv, bind_ok, orRefuse_ok, refuse_else, bad_else] at h
    obtain ⟨⟨vs, m, q0⟩, h2, c, h1, _, ⟨q, wd⟩, h3, _, h4, h5, h6, r, h7, h⟩ := h
    cases h3
    obtain rfl : c.callee.model = m := by simpa using h6
    exact tvf_node h1 (TvfArgs.sim hx as h2) (by simpa using h4) (by simpa using h5) h7 h
  | .orderBy hd i is, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨q, h1, os, h2, P0, h3, h⟩ := h
    exact order_node (Scan.sim hx i h1) h2 h3 h
  | .limit hd i c off, P, hi => by
    match i, hi with
    | .orderBy h' i is, h =>
      simp only [Scan.conv, bind_ok, refuse_else, orRefuse_ok, bad_else] at h
      obtain ⟨h1, n, ⟨c, h2, h3⟩, q, h4, os, h5, h6, p, h7, P0, h8, h⟩ := h
      cases h2
      obtain rfl : off = none := by simpa using h1
      exact first_node (Scan.sim hx i h4) h3 h5 (by simpa using h6) h7 h8 h
    | .singleRow .., h | .table .., h | .filter .., h | .project .., h | .join .., h | .aggregate .., h | .grouping .., h | .keyed .., h | .analytic .., h | .setOp .., h
    | .array .., h | .withs .., h | .withRef .., h | .tvf .., h | .limit .., h =>
      rw [Scan.conv.eq_def] at h
      simp only [bind_ok, refuse_else, orRefuse_ok] at h
      obtain ⟨h1, n, ⟨c, h2, h3⟩, _, q, h4, P0, h5, h⟩ := h
      cases h2
      obtain rfl : off = none := by simpa using h1
      exact limit_node (Scan.sim hx _ h4) h3 h5 h

theorem Scan.sorted_sim {W : Withs} {x : Ctx} (hx : CtxOk D w db node W x) {O : Outer} :
    ∀ (s : Scan) {P : OrderedPlan}, s.sorted D W O = .ok P → SortedSim (meaning D w node) x w db node O s P
  | .orderBy hd i is, _, h => by
    obtain ⟨hh, q, h1, os, h2, rfl⟩ := sorted_order_ok h
    exact sorted_order (Scan.sim hx i h1) h2 hh
  | .limit hd i c off, _, h => by
    obtain ⟨hh, rfl, c, n, r, rfl, h1, h2, rfl⟩ := sorted_limit_ok h
    exact sorted_limit (Scan.sorted_sim hx i h2) h1 hh
  | .project hd cs i, _, h => by
    obtain ⟨hh, r, es, hs, h1, h2, h3, h4, rfl⟩ := sorted_project_ok h
    exact sorted_project (Scan.sorted_sim hx i h1) (fun hO => (Computed.sim hx hO cs h2).1) h3 h4 hh
  | .singleRow .., _, h | .table .., _, h | .filter .., _, h | .join .., _, h | .aggregate .., _, h | .grouping .., _, h | .keyed .., _, h | .analytic .., _, h | .setOp .., _, h
  | .array .., _, h | .withs .., _, h | .withRef .., _, h | .tvf .., _, h => by simp [Scan.sorted] at h

end

end Flowtract.GoogleSql.Tree
