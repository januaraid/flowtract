import Flowtract.GoogleSql.Tree.RealWin
import Flowtract.GoogleSql.Tree.Progress
import Flowtract.GoogleSql.Tree.RealOver
import Flowtract.GoogleSql.Tree.RealSorted
import Flowtract.GoogleSql.Tree.RealRec
import Flowtract.GoogleSql.Tree.Preserve

/-!
# Flowtract.GoogleSql.Tree.RealTree — every success of the plan is a result the tree permits
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Err Res Value Table Each Rel Contract)

variable {D : Decls} {w : World} {G : Core.Reading} {node : String}

/-- An expression without hoisted operators, on the rows themselves. -/
theorem RSim.plain {M : Meaning} {x : Ctx} {o : Asn} {ρo : Row} {cur : Slots} {a : Expr} {e : Core.Expr} (h : RSim M x o w G node ρo cur a e []) :
    ValsAt M x o w ρo (Reads cur) [a] [e] := fun _ ρ hr => h.one.vals ⟨ρ, ρ, [], by simp, rfl, hr⟩

/-- The types of a call of a table function: the contract the call was matched with is the one it is typed by. -/
theorem tvf_type {n : String} {k : Sig} {c : Contract} {vs : Row} {ws : Row} {rs : List Kept} {nout m : Nat} {q r : Rel} {os us : List Core.SqlType}
    (hk : D.Known) (he : D.tvf? n k c.callee.model rs vs = some c) (hr : tvfRel c ws rs nout q m = some r) (ht : r.type? D.core os = some us)
    (hm : ∀ ts, q.type? D.core os = some ts → ts.length = m) :
    D.core.contract? c.callee = some c ∧ us.length = nout := by
  unfold tvfRel at hr
  split at hr
  · rename_i ti to hform
    split at hr
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hr
      obtain ⟨hn, hr⟩ := hr
      obtain ⟨tr, ht, hu⟩ := select_type (hr ▸ ht)
      simp only [Rel.type?] at ht
      split at ht; rotate_left; · cases ht
      rename_i hq hc
      cases hk.tvf he hc
      split at ht; rotate_left; · cases ht
      simp only [hform] at ht
      split at ht <;> cases ht
      exact ⟨hc, by rw [(hu (by simp [hm _ hq])).2, placing_length, hn]⟩
    · cases hr
  · split at hr
    · rename_i ti to hform
      split at hr
      · rename_i hn
        cases hr
        simp only [Rel.type?] at ht
        split at ht; rotate_left; · cases ht
        rename_i hq hc
        cases hk.tvf he hc
        split at ht; rotate_left; · cases ht
        simp only [hform] at ht
        split at ht <;> cases ht
        exact ⟨hc, by simp [hn]⟩
      · cases hr
    · cases hr

mutual

theorem Expr.real {D : Decls} {G : Core.Reading} {W : Withs} {x : Ctx} (hk : D.Known) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) {O : Outer} {o : Asn} {ρo : Row}
    (hO : Sees O o ρo) {cur : Slots} :
    ∀ (a : Expr) {e : Core.Expr} {hs : List Hoist}, a.conv D W O cur = .ok (e, hs) → RSim (meaning D w node) x o w G node ρo cur a e hs
  | .lit t l _ _, _, _, h => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨s, _, h⟩ := h
    split at h
    · split at h
      · cases h; exact rsim_lit (by assumption)
      · simp at h
    · simp at h
  | .col c k, _, _, h => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨_, h1, h⟩ := h
    cases h; exact rsim_colExpr hO h1
  | .call f t as, _, _, h => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨⟨es, hs⟩, h1, s, h2, h⟩ := h
    obtain ⟨L, _⟩ := Exprs.real hk hG hx hO as h1
    split at h
    · simp only [refuse_else, bind_ok, orRefuse_ok] at h
      obtain ⟨h3, e, h4, h⟩ := h
      cases h
      rw [lazy_parts h3] at L
      exact rsim_lazy h4 L
    · split at h
      · simp only [refuse_else] at h
        obtain ⟨_, h⟩ := h
        cases h; exact rsim_extern (by assumption) (by assumption) L
      · split at h
        · obtain ⟨rfl, rfl, rfl⟩ := fresh_ok h1 h
          exact rsim_fresh (by assumption) (by assumption) (by assumption)
        simp only [bind_ok, orRefuse_ok, Option.bind_eq_some_iff] at h
        obtain ⟨e, ⟨op, h4, h5⟩, h⟩ := h
        cases h
        exact rsim_call (by assumption) (by assumption) (by assumption) (sqlType_ok h2) h4 h5 L
  | .cast t a s, _, _, h => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨⟨e, hs⟩, h1, h⟩ := h
    have ih := Expr.real hk hG hx hO a h1
    split at h
    · cases h; exact rsim_cast_same (by assumption) ih
    · split at h
      · cases h; exact rsim_cast (by assumption) (by assumption) ih
      · simp at h
  | .makeStruct t as, _, _, h => by
    simp only [Expr.conv, bind_ok, bad_else] at h
    obtain ⟨⟨es, hs⟩, h1, h2, names, _, h3, h⟩ := h
    obtain ⟨L, hl⟩ := Exprs.real hk hG hx hO as h1
    rw [valueArgs_all (by simpa [hl] using h2)] at L
    cases h
    exact rsim_struct (by simpa using h3) L
  | .getField t a i, _, _, h => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨⟨e, hs⟩, h1, h⟩ := h
    cases h; exact rsim_field (Expr.real hk hG hx hO a h1)
  | .withExpr t vs a b, _, _, h => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨_, -, h⟩ := h
    intro ρ ρ1 r hh hr tail
    obtain ⟨res, h1, h2⟩ := Expr.real hk hG hx hO b h ρ ρ1 r hh hr tail
    exact ⟨res, h1, .withExpr h2⟩
  | .subquery t kind ps (some a) s, _, _, h => by
    simp only [Expr.conv, bind_ok, refuse_else, bad_else] at h
    obtain ⟨h1, ⟨e, hs⟩, h2, ⟨cols, outs⟩, h4, types, _, ty, _, more, _, P, h5, h6, h⟩ := h
    cases h
    have hc : Compares kind := Decidable.not_not.1 h1
    exact rsim_in hc (Expr.real hk hG hx hO a h2) (by simpa using h6) (conv_cols h5) (handed_ok h4 hO) (Scan.real hk hG hx s h5)
  | .subquery t kind ps none s, _, _, h => by
    rcases subquery_ok h with ⟨rfl, ho, ⟨cols, outs⟩, h1, types, ty, P, h2, h3, rfl, rfl⟩ | ⟨rfl, ⟨cols, outs⟩, h1, types, ty, P, c, j, h2, h3, h4, rfl, rfl⟩ | ⟨k, hk', ⟨cols, outs⟩, h1, types, P, h2, h3, rfl, rfl⟩
    · exact rsim_array ho h3 (conv_cols h2) (handed_ok h1 hO) (Scan.real hk hG hx s h2)
    · exact rsim_array_by h3 h4 (handed_ok h1 hO) (Scan.sorted_real hk hG hx s h2)
    · refine rsim_subquery ?_ (conv_cols h2) (handed_ok h1 hO) (Scan.real hk hG hx s h2)
      rcases hk' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl, by simpa using h3⟩
      · exact .inr ⟨rfl, rfl⟩

theorem Exprs.real {D : Decls} {G : Core.Reading} {W : Withs} {x : Ctx} (hk : D.Known) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) {O : Outer} {o : Asn} {ρo : Row}
    (hO : Sees O o ρo) {cur : Slots} :
    ∀ (as : List Expr) {es : List Core.Expr} {hs : List Hoist}, Exprs.conv D W O cur as = .ok (es, hs) →
      RLSim (meaning D w node) x o w G node ρo cur (valueArgs as) es hs ∧ es.length = (valueArgs as).length
  | [], _, _, h => by cases h; exact ⟨RLSim.nil, rfl⟩
  | a :: as, _, _, h => by
    rw [valueArgs_cons]
    simp only [Exprs.conv] at h
    split at h
    · rename_i hp; rw [ite_eq_left hp]; exact Exprs.real hk hG hx hO as h
    · rename_i hp; rw [ite_eq_right hp]
      simp only [bind_ok] at h
      obtain ⟨⟨e, hs⟩, h1, ⟨es, hs'⟩, h2, h⟩ := h
      cases h
      obtain ⟨L, hl⟩ := Exprs.real hk hG hx hO as h2
      exact ⟨RLSim.cons (Expr.real hk hG hx hO a h1) L, congrArg (· + 1) hl⟩

theorem Computed.real {D : Decls} {G : Core.Reading} {W : Withs} {x : Ctx} (hk : D.Known) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) {O : Outer} {o : Asn} {ρo : Row}
    (hO : Sees O o ρo) {cur : Slots} :
    ∀ (cs : List (Col × Expr)) {es : List Core.Expr} {hs : List Hoist}, Computed.conv D W O cur cs = .ok (es, hs) →
      RLSim (meaning D w node) x o w G node ρo cur (cs.map (·.2)) es hs ∧ es.length = cs.length
  | [], _, _, h => by cases h; exact ⟨RLSim.nil, rfl⟩
  | (_, a) :: as, _, _, h => by
    simp only [Computed.conv, bind_ok] at h
    obtain ⟨⟨e, hs⟩, h1, ⟨es, hs'⟩, h2, h⟩ := h
    cases h
    obtain ⟨L, hl⟩ := Computed.real hk hG hx hO as h2
    exact ⟨RLSim.cons (Expr.real hk hG hx hO a h1) L, congrArg (· + 1) hl⟩

theorem Aggs.real {D : Decls} {G : Core.Reading} {W : Withs} {x : Ctx} (hk : D.Known) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) {O : Outer} {o : Asn} {ρo : Row}
    (hO : Sees O o ρo) {cur : Slots} :
    ∀ (as : List (Col × Agg)) {gs : List Core.AggCall} {hs : List Hoist}, Aggs.conv D W O cur as = .ok (gs, hs) →
      ∃ ys : List (List Core.Expr × Core.AggCall), gs = ys.map (·.2) ∧ AggsAs D as ys ∧
        RLSim (meaning D w node) x o w G node ρo cur (as.flatMap aggArgs) (ys.flatMap (·.1)) hs
  | [], _, _, h => by cases h; exact ⟨[], rfl, trivial, RLSim.nil⟩
  | (c, .mk f t as d n hv is l) :: rest, _, _, h => by
    simp only [Aggs.conv, bind_ok, refuse_else] at h
    obtain ⟨m, h1, ⟨es, hs⟩, h4, h5, g, h6, ⟨gs, hs'⟩, h7, h⟩ := h
    cases h
    obtain ⟨L, hl⟩ := Exprs.real hk hG hx hO as h4
    rw [valueArgs_all (by simpa [hl] using h5)] at L
    obtain ⟨ys, rfl, h8, L'⟩ := Aggs.real hk hG hx hO rest h7
    exact ⟨(es, g) :: ys, rfl, ⟨⟨c, f, t, as, d, n, hv, is, l, m, rfl, by simpa using h5, h1, h6⟩, h8⟩, L.append L'⟩

theorem Wins.real {D : Decls} {G : Core.Reading} {W : Withs} {x : Ctx} (hk : D.Known) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) {O : Outer} {o : Asn} {ρo : Row}
    (hO : Sees O o ρo) {cur : Slots} :
    ∀ (fs : List (Col × Win)) {ess : List (List Core.Expr)} {hs : List Hoist}, Wins.conv D W O cur fs = .ok (ess, hs) →
      RLSim (meaning D w node) x o w G node ρo cur (fs.flatMap fun f => f.2.args) ess.flatten hs ∧ Each (fun (f : Col × Win) es => es.length = f.2.args.length) fs ess
  | [], _, _, h => by cases h; exact ⟨RLSim.nil, trivial⟩
  | (c, .mk f t as d n fr) :: rest, _, _, h => by
    simp only [Wins.conv, bind_ok, refuse_else] at h
    obtain ⟨⟨es, hs⟩, h4, h5, ⟨ess, hs'⟩, h7, h⟩ := h
    cases h
    obtain ⟨L, hl⟩ := Exprs.real hk hG hx hO as h4
    rw [valueArgs_all (by simpa [hl] using h5)] at L
    obtain ⟨L', hl'⟩ := Wins.real hk hG hx hO rest h7
    exact ⟨L.append L', show es.length = as.length by simpa using h5, hl'⟩

theorem Groups.real {D : Decls} {G : Core.Reading} {W : Withs} {x : Ctx} (hk : D.Known) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) {O : Outer} {o : Asn} {ρo : Row}
    (hO : Sees O o ρo) {cur : Slots} :
    ∀ (gs : List WinGroup) {ess : List (List Core.Expr)} {hs : List Hoist}, Groups.conv D W O cur gs = .ok (ess, hs) →
      RLSim (meaning D w node) x o w G node ρo cur ((gs.flatMap WinGroup.flat).flatMap WinSpec.args) ess.flatten hs ∧
        Each (fun (f : WinSpec) es => es.length = f.args.length) (gs.flatMap WinGroup.flat) ess
  | [], _, _, h => by cases h; exact ⟨RLSim.nil, trivial⟩
  | .mk p is fs :: rest, _, _, h => by
    simp only [Groups.conv, bind_ok] at h
    obtain ⟨⟨ess, hs⟩, h1, ⟨ess', hs'⟩, h2, h⟩ := h
    cases h
    obtain ⟨L, hl⟩ := Wins.real hk hG hx hO fs h1
    obtain ⟨L', hl'⟩ := Groups.real hk hG hx hO rest h2
    rw [List.flatMap_cons, List.flatMap_append, winGroups_args, List.flatten_append]
    exact ⟨L.append L', Each.append (Each.map_left.1 hl) hl'⟩

theorem On.real {D : Decls} {G : Core.Reading} {W : Withs} {x : Ctx} (hk : D.Known) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) {O : Outer} {o : Asn} {ρo : Row}
    (hO : Sees O o ρo) {cur : Slots} :
    ∀ (on : Option Expr) {e : Core.Expr}, On.conv D W O cur on = .ok (e, []) → OnReal (meaning D w node) x o w ρo cur on e
  | none, _, h => by cases h; exact .inl ⟨rfl, rfl⟩
  | some p, _, h => .inr ⟨p, rfl, (Expr.real hk hG hx hO p h).plain⟩

theorem Cond.real {D : Decls} {G : Core.Reading} {W : Withs} {x : Ctx} (hk : D.Known) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) {O : Outer} {o : Asn} {ρo : Row}
    (hO : Sees O o ρo) {cur : Slots} {outer : Bool} :
    ∀ (on : Option Expr) {p : Option Core.Expr}, Cond.conv D W O cur outer on = .ok p → (on = none ∧ p = none) ∨
      ∃ on' p', on = some on' ∧ p = some p' ∧ outer = false ∧ ValsAt (meaning D w node) x o w ρo (Reads cur) [on'] [p']
  | none, _, h => by cases h; exact .inl ⟨rfl, rfl⟩
  | some p, _, h => by
    simp only [Cond.conv, bind_ok, refuse_else] at h
    obtain ⟨h0, ⟨e, hs⟩, h1, _, h2, h⟩ := h
    cases h; cases noHoist_ok h2
    exact .inr ⟨p, e, rfl, rfl, by simpa using h0, (Expr.real hk hG hx hO p h1).plain⟩

theorem Input.real {D : Decls} {G : Core.Reading} {W : Withs} {x : Ctx} (hk : D.Known) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) {O : Outer} :
    ∀ (i : Option Scan) {q : Plan}, Input.conv D W O i = .ok q → InputReal (meaning D w node) x w G node O i q
  | none, _, h => by cases h; rfl
  | some i, _, h => Scan.real hk hG hx i h

theorem Entries.real {D : Decls} {G : Core.Reading} {W : Withs} {x : Ctx} (hk : D.Known) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) (o : Asn) :
    ∀ (es : List (String × Scan)) {W' : Withs}, Entries.conv D W es = .ok W' → CtxReal D w G node W' (x.addAll o es)
  | [], _, h => by cases h; exact hx
  | (n, s) :: es, _, h => by
    simp only [Entries.conv, bind_ok] at h
    obtain ⟨p, h1, h⟩ := h
    exact Entries.real (x := x.add n s o) hk hG ⟨hx.1, show Each _ ((n, p) :: _) ((n, s, o, x) :: x.withs) from
      ⟨⟨rfl, conv_cols h1, Scan.real hk hG hx s h1⟩, hx.2⟩⟩ o es h

theorem Inputs.real {D : Decls} {G : Core.Reading} {W : Withs} {x : Ctx} (hk : D.Known) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) {O : Outer} :
    ∀ (is : List (Scan × List Col)) {qs : List Rel}, Inputs.conv D W O is = .ok qs → IReal (meaning D w node) x w G node O is qs
  | [], _, h => by cases h; exact ireal_nil
  | (s, cs) :: is, _, h => by
    simp only [Inputs.conv, bind_ok, both_ok, pure_ok] at h
    obtain ⟨⟨r, qs⟩, ⟨⟨q, h1, ps, h2, h3⟩, h4⟩, h⟩ := h
    cases h; cases h3
    exact ireal_cons (Scan.real hk hG hx s h1) h2 (Inputs.real hk hG hx is h4)

/-- The second part: the rows handed over have a value for every column. -/
theorem TvfArgs.real {D : Decls} {G : Core.Reading} {W : Withs} {x : Ctx} (hk : D.Known) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) {O : Outer} :
    ∀ (as : List TvfArg) {vs : Row} {m : Option String} {q : List (Rel × Nat)}, TvfArgs.conv D W O as = .ok (vs, m, q) → TReal D x w G node O as vs m q ∧
      ∀ {o ρo}, Sees O o ρo → ∀ r ∈ q, ∀ {u}, r.1.Runs w G node ρo u → ∀ ρ ∈ u, ρ.length = r.2
  | [], _, _, _, h => by cases h; exact ⟨treal_nil, fun _ _ h => by cases h⟩
  | .scalar e :: as, _, _, _, h => by
    simp only [TvfArgs.conv, bind_ok, orRefuse_ok] at h
    obtain ⟨v, h1, ⟨vs, m, q⟩, h2, h⟩ := h
    cases h
    obtain ⟨h3, h4⟩ := TvfArgs.real hk hG hx as h2
    exact ⟨treal_scalar h1 h3, h4⟩
  | .model n k :: as, _, _, _, h => by
    simp only [TvfArgs.conv, bind_ok, refuse_else, orRefuse_ok] at h
    obtain ⟨⟨vs, m, q⟩, h2, h3, m', h4, h⟩ := h
    cases h
    obtain rfl : m = none := by simpa using h3
    obtain ⟨h5, h6⟩ := TvfArgs.real hk hG hx as h2
    exact ⟨treal_model h4 h5, h6⟩
  | .relation s cs :: as, _, _, _, h => by
    simp only [TvfArgs.conv, bind_ok, refuse_else] at h
    obtain ⟨_, p, h1, ps, h2, ⟨vs, m, q⟩, h3, h⟩ := h
    cases h
    obtain ⟨h4, h9⟩ := TvfArgs.real hk hG hx as h3
    have hp := Scan.real hk hG hx s h1
    refine ⟨treal_relation hp h2 h4, ?_⟩
    intro o ρo hO r hm t hr ρ hρ
    rcases List.mem_cons.1 hm with rfl | hm
    rotate_left; · exact h9 hO r hm hr ρ hρ
    obtain ⟨u, h5, h6⟩ := select_runs rfl hr
    obtain ⟨l, t', h7, -, h8, -⟩ := hp o ρo u hO h5
    have h7 := perm_of_order h7
    have h6 := h6 fun ρ hρ => by simpa [slots] using Rows.length_mem h8 ρ (h7.mem_iff.2 hρ)
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 (h6.mem_iff.2 hρ)
    exact at_length

/-- **Every table of a success of the plan is a result the tree permits.**

題名: 計画が成功して返すテーブルは、どれも、変換の前の走査に許される結果である

意味: 変換が受け付けた走査の計画が、エラーなしにテーブルを返すとき、解析木の意味でも、同じ行から成る結果が許される。だから、形式モデルでの成功は、
問い合わせに書かれていない結果を作り出さない。 -/
theorem Scan.real {D : Decls} {G : Core.Reading} {W : Withs} {x : Ctx} (hk : D.Known) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) {O : Outer} :
    ∀ (s : Scan) {P : Plan}, s.conv D W O = .ok P → RSSim (meaning D w node) x w G node O s P
  | .singleRow hd, _, h => by
    simp only [Scan.conv] at h
    split at h
    · cases h
      intro o ρo t _ hr
      have hr : ([[]] : Table).Perm t := hr
      cases List.singleton_perm.1 hr
      exact ⟨[.empty], [[]], by split <;> first | rfl | exact .refl _, .singleRow, ⟨⟨rfl, fun i c h => by simp [slots] at h⟩, trivial⟩,
        fun r hr i _ => by obtain rfl := List.mem_singleton.1 hr; rfl⟩
    · simp at h
  | .table hd n a is, _, h => by
    simp only [Scan.conv, bind_ok, orRefuse_ok, refuse_else, bad_else] at h
    obtain ⟨lay, h1, _, h2, h3, _, ps, h4, h⟩ := h
    have hl : hd.cols.length = (hd.at is).length := by simpa using h2
    exact table_real hx.1 h1 hl (by simpa using h3) (table_places (Nat.le_of_eq hl.symm) (mapM_ok h4)) rfl h
  | .filter hd i p, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨q, h1, ⟨e, hs⟩, h2, P0, h3, h⟩ := h
    exact filter_real (Scan.real hk hG hx i h1) (fun hO => Expr.real hk hG hx hO p h2) h3 h
  | .project hd [] i, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨q, h1, P0, h3, h⟩ := h
    exact same_real (Scan.real hk hG hx i h1) h3 h
  | .project hd (c :: cs) i, _, h => by
    simp only [Scan.conv, bind_ok, refuse_else, bad_else] at h
    obtain ⟨q, h1, ⟨es, hs⟩, h2, h4, h5, out, h6, h⟩ := h
    have h5 : ((c :: cs).map (·.1)).all (hd.cols.contains ·) = true := by revert h5; cases ((c :: cs).map (·.1)).all (hd.cols.contains ·) <;> simp
    exact project_real (Scan.real hk hG hx i h1) (fun hO => (Computed.real hk hG hx hO (c :: cs) h2).1) (fun hO => (Computed.real hk hG hx hO (c :: cs) h2).2) (by simpa using h4)
      (fun c hc => by simpa using List.all_eq_true.1 h5 c hc) h6 h
  | .join hd k l r on u, _, h => by
    simp only [Scan.conv, bind_ok, both_ok, bad_else] at h
    obtain ⟨⟨p, q⟩, ⟨h1, h2⟩, j, h3, h4, ⟨c, hs⟩, h5, hj⟩ := h
    have il := Scan.real hk hG hx l h1
    have ir := Scan.real hk hG hx r h2
    rcases joinPlan_ok hj with ⟨rfl, P0, h6, h⟩ | ⟨hne, rfl, P1, u', P0, h6, h7, h8, h⟩
    · rcases joinOf_ok h3 with ⟨jk, rfl, hi⟩ | ⟨rfl, rfl⟩
      · exact join_real il ir (conv_cols h1) (conv_cols h2) hi (by simpa using h4) (fun hO => On.real hk hG hx hO on h5) h6 h
      · exact join_right_real il ir (conv_cols h1) (conv_cols h2) (by simpa using h4) (fun hO => On.real hk hG hx hO on h5) h6 h
    · cases h3
      match on, h5 with
      | none, h5 => cases h5; exact absurd rfl hne
      | some a, h5 =>
        have e : (pairHead hd l r).cols = p.cols ++ q.cols := by rw [pairHead_cols, conv_cols h1, conv_cols h2]
        have cross := join_real (h := pairHead hd l r) (u := u) il ir (conv_cols h1) (conv_cols h2) (.inl ⟨rfl, rfl⟩) (by simpa using h4)
          (fun _ => .inl ⟨rfl, rfl⟩) (by rw [e]; exact h6) h7
        have := filter_real cross (fun hO => Expr.real hk hG hx hO a (by rw [checked_pick h6 h7]; exact h5)) h8 h
        exact fun o ρo t hO hr => by
          obtain ⟨l', t', h9, h10, h11⟩ := this o ρo t hO hr
          exact ⟨l', t', h9, (join_iff_filter (fun _ => Scan.rows_within l h1) (fun _ => Scan.rows_within r h2)).2 h10, h11⟩
  | .aggregate hd i keys as, _, h => by
    simp only [Scan.conv, bind_ok, bad_else] at h
    obtain ⟨q, h1, ⟨ks, hs⟩, h2, ⟨gs, hs'⟩, h3, h4, P0, h5, h⟩ := h
    refine aggregate_real (Scan.real hk hG hx i h1) (by simpa using h4) (fun hO => ?_) h5 h
    obtain ⟨L, hl⟩ := Computed.real hk hG hx hO keys h2
    obtain ⟨ys, h6, h7, L'⟩ := Aggs.real hk hG hx hO as h3
    exact ⟨hl, ys, h6, h7, L.append L'⟩
  | .analytic hd i gs, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨q, h1, ⟨ass, hs⟩, h2, ⟨cur, r⟩, h3, P0, h4, h⟩ := h
    exact analytic_real (Scan.real hk hG hx i h1) (fun hO => (Groups.real hk hG hx hO gs h2).1) (fun hO => (Groups.real hk hG hx hO gs h2).2) h3 h4 h
  | .setOp hd k is, _, h => by
    simp only [Scan.conv, bind_ok, bad_else, refuse_else] at h
    obtain ⟨h1, _, _, h2, qs, h3, q, h4, h⟩ := h
    have hl : ∀ i ∈ is, (kept i.2).length = hd.cols.length := fun i hi => by
      have := h2; simp only [List.any_eq_true, not_exists, not_and] at this
      simpa using this i hi
    split at h
    · exact union_real (Inputs.real hk hG hx is h3) h4 (.inl ⟨by assumption, rfl⟩) (by simpa using h1) hl h
    · split at h
      · exact union_real (Inputs.real hk hG hx is h3) h4 (.inr ⟨by assumption, rfl⟩) (by simpa using h1) hl h
      · simp at h
  | .array hd i [a] [c] off on out, _, h => by
    simp only [Scan.conv, bind_ok, bad_else] at h
    obtain ⟨q, h1, ⟨e, hs⟩, h2, h3, p, h4, P0, h5, h⟩ := h
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at h3
    exact array_real (Input.real hk hG hx i h1) (fun hO => Expr.real hk hG hx hO a h2) h3.1 h3.2 (fun hO => Cond.real hk hG hx hO on h4) h5 h
  | .array hd i [] _ off on out, _, h | .array hd i (_ :: _ :: _) _ off on out, _, h | .array hd i [_] [] off on out, _, h
  | .array hd i [_] (_ :: _ :: _) off on out, _, h => by simp [Scan.conv, bind_ok] at h
  | .pivot .., _, h | .unpivot .., _, h | .sample .., _, h => by simp [Scan.conv] at h
  | .grouping hd i ks as gs cs b, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨p, h2, h⟩ := h
    split at h
    · cases h
      intro o ρo t hO hr
      obtain ⟨l, t', h3, h4, h5, h6⟩ := Scan.real hk hG hx b h2 o ρo t hO hr
      have h3 := perm_of_order h3
      by_cases ho : hd.ordered = true
      · exact ⟨l, t', by simpa [Scan.head, ho] using h3, .grouping h4 (by simp [ho]), h5, h6⟩
      · obtain ⟨l', h7, h8⟩ := perm_back h5 h3
        exact ⟨l', t, by simp [Scan.head, ho], .grouping h4 (by simpa [ho] using h7), h8, fun r hr => h6 r (h7.mem_iff.1 hr)⟩
    · simp at h
  | .keyed hd s b, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨p, h2, h⟩ := h
    split at h
    · cases h
      intro o ρo t hO hr
      obtain ⟨l, t', h3, h4, h5, h6⟩ := Scan.real hk hG hx b h2 o ρo t hO hr
      have h3 := perm_of_order h3
      by_cases ho : hd.ordered = true
      · exact ⟨l, t', by simpa [Scan.head, ho] using h3, .keyed h4 (by simp [ho]), h5, h6⟩
      · obtain ⟨l', h7, h8⟩ := perm_back h5 h3
        exact ⟨l', t, by simp [Scan.head, ho], .keyed h4 (by simpa [ho] using h7), h8, fun r hr => h6 r (h7.mem_iff.1 hr)⟩
    · simp at h
  | .withs hd es q, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨W', h1, p, h2, h⟩ := h
    split at h
    · cases h
      intro o ρo t hO hr
      obtain ⟨l, t', h3, h4, h5, h6⟩ := Scan.real hk hG (Entries.real hk hG hx o es h1) q h2 o ρo t hO hr
      have h3 := perm_of_order h3
      by_cases ho : hd.ordered = true
      · exact ⟨l, t', by simpa [Scan.head, ho] using h3, .withs h4 (by simp [ho]), h5, h6⟩
      · obtain ⟨l', h7, h8⟩ := perm_back h5 h3
        exact ⟨l', t, by simp [Scan.head, ho], .withs h4 (by simpa [ho] using h7), h8, fun r hr => h6 r (h7.mem_iff.1 hr)⟩
    · simp at h
  | .withRef hd n, _, h => by
    simp only [Scan.conv, bind_ok, orRefuse_ok, bad_else] at h
    obtain ⟨p, h1, h2, h3, h⟩ := h
    exact with_real hx h1 (by simpa using h2) (by simpa using h3) h
  | .recursive hd b st, _, h => by
    obtain ⟨_, h1, h2, h3, ts, ps, p, qs, q, h4, h5, h6, h7, h8, h9⟩ := recursive_ok h
    exact recursive_real (ts := ts) h2 (Inputs.real hk hG hx b h5) (fun rows rows' hp hl => by
      rw [← meaning_bind (ts := ts)]; exact Inputs.real (D := D.bind ts) (G := G.bind rows) hk hG (hx.bind h1 hp hl) st h7) h6 h8 h3 h4 h9
  | .recursiveRef hd, _, h => by
    obtain ⟨_, _, h1, h2, h3, _, h4, h5⟩ := recursiveRef_ok h
    exact ref_real hx.1 h1 h2 h3 h4 h5
  | .tvf hd n a rs out as is sig, _, h => by
    simp only [Scan.conv, bind_ok, orRefuse_ok, refuse_else, bad_else] at h
    obtain ⟨⟨vs, m, q0⟩, h2, c, h1, _, ⟨q, wd⟩, h3, _, h4, h5, h6, r, h7, h⟩ := h
    obtain rfl : c.callee.model = m := by simpa using h6
    obtain ⟨us, h8, _⟩ := checked_type h
    obtain ⟨tr, h9, h10⟩ := select_type h8
    obtain ⟨h11, h12⟩ := tvf_type hk h1 h7 h9 (fun _ => handed_type h3 (TvfArgs.types as h2))
    obtain ⟨h15, h16⟩ := TvfArgs.real hk hG hx as h2
    exact tvf_real (by rw [hG]; simp [Core.Decls.width, h11]) h16 h3
      h1 h15 (by simpa using h4) (by simpa using h5) (h10 h12).1 h7 h
  | .orderBy hd i is, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨q, h1, os, h2, P0, h3, h⟩ := h
    exact order_real (Scan.real hk hG hx i h1) h2 h3 h
  | .limit hd i c off, P, hi => by
    match i, hi with
    | .orderBy h' i is, h =>
      simp only [Scan.conv, bind_ok, bad_else] at h
      obtain ⟨n, h3, q, h4, os, h5, h6, p, h7, P0, h8, h⟩ := h
      exact top_real (Scan.real hk hG hx i h4) h3 h5 (by simpa using h6) h7 h8 h
    | .singleRow .., h | .table .., h | .filter .., h | .project .., h | .join .., h | .aggregate .., h | .grouping .., h | .keyed .., h | .pivot .., h | .unpivot .., h | .sample .., h | .analytic .., h | .setOp .., h
    | .array .., h | .withs .., h | .withRef .., h | .recursive .., h | .recursiveRef .., h | .tvf .., h | .limit .., h =>
      rw [Scan.conv.eq_def] at h
      simp only [bind_ok] at h
      obtain ⟨n, h3, h⟩ := h
      split at h
      · simp only [bind_ok] at h
        obtain ⟨r, h4, P0, h5, h⟩ := h
        exact ordered_limit_real (Scan.sorted_real hk hG hx _ h4) h3 h5 h
      rename_i h0
      simp only [bind_ok] at h
      obtain ⟨q, h4, P0, h5, h⟩ := h
      exact limit_real (Scan.real hk hG hx _ h4) h3 (by simpa using h0) h5 h

theorem Scan.sorted_real {D : Decls} {G : Core.Reading} {W : Withs} {x : Ctx} (hk : D.Known) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) {O : Outer} :
    ∀ (s : Scan) {P : OrderedPlan}, s.sorted D W O = .ok P → SortedReal (meaning D w node) x w G node O s P
  | .orderBy hd i is, _, h => by
    obtain ⟨hh, q, h1, os, h2, rfl⟩ := sorted_order_ok h
    exact sorted_order_real (Scan.real hk hG hx i h1) h2 hh
  | .limit hd i c off, _, h => by
    obtain ⟨hh, n, r, h1, h2, rfl⟩ := sorted_limit_ok h
    exact sorted_limit_real (Scan.sorted_real hk hG hx i h2) h1 hh
  | .project hd cs i, _, h => by
    obtain ⟨hh, r, es, hs, h1, h2, h3, h4, rfl⟩ := sorted_project_ok h
    exact sorted_project_real (Scan.sorted_real hk hG hx i h1) (fun hO => (Computed.real hk hG hx hO cs h2).1) (fun hO => (Computed.real hk hG hx hO cs h2).2) h3 h4 hh
  | .singleRow .., _, h | .table .., _, h | .filter .., _, h | .join .., _, h | .aggregate .., _, h | .grouping .., _, h | .keyed .., _, h | .analytic .., _, h | .setOp .., _, h
  | .array .., _, h | .withs .., _, h | .withRef .., _, h | .recursive .., _, h | .recursiveRef .., _, h | .tvf .., _, h => by simp [Scan.sorted] at h

end

end Flowtract.GoogleSql.Tree
