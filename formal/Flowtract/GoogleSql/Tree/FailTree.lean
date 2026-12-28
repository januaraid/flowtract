import Flowtract.GoogleSql.Tree.FailWin
import Flowtract.GoogleSql.Tree.FailJoin
import Flowtract.GoogleSql.Tree.FailSorted
import Flowtract.GoogleSql.Tree.FailRec

/-!
# Flowtract.GoogleSql.Tree.FailTree — where the plan stops, the tree permits an error
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Err Res Value Table EDen Each Rel OkOn Breaks AggFn AggCall WinFn)

variable {D : Decls} {w : World} {G : Core.Reading} {F : String → Row → Prop} {node : String} {ρo : Row} {M : Meaning} {x : Ctx} {o : Asn} {cur : Slots}

/-! ## The forms of expressions -/

theorem RLFail.call {f : Fn} {t : Ty} {as : List Expr} {hs : List Hoist} (L : RLFail M x o w G F node ρo cur (valueArgs as) hs) :
    RFail M x o w G F node ρo cur (.call f t as) hs := fun ρ r hh hr => by
  obtain ⟨a, ha, H⟩ := L ρ hh
  obtain ⟨p, e, h1, h2⟩ := H r hr
  exact ⟨p, e, .call ha h1, h2⟩

theorem RFail.cast {t : Ty} {a : Expr} {s : Bool} {hs : List Hoist} (h : RFail M x o w G F node ρo cur a hs) : RFail M x o w G F node ρo cur (.cast t a s) hs :=
  fun ρ r hh hr => by obtain ⟨p, e, h1, h2⟩ := h ρ r hh hr; exact ⟨p, e, .cast h1, h2⟩

theorem RLFail.makeStruct {t : Ty} {as : List Expr} {hs : List Hoist} (L : RLFail M x o w G F node ρo cur as hs) :
    RFail M x o w G F node ρo cur (.makeStruct t as) hs := fun ρ r hh hr => by
  obtain ⟨a, ha, H⟩ := L ρ hh
  obtain ⟨p, e, h1, h2⟩ := H r hr
  exact ⟨p, e, .makeStruct ha h1, h2⟩

theorem RFail.getField {t : Ty} {a : Expr} {i : Nat} {hs : List Hoist} (h : RFail M x o w G F node ρo cur a hs) : RFail M x o w G F node ρo cur (.getField t a i) hs :=
  fun ρ r hh hr => by obtain ⟨p, e, h1, h2⟩ := h ρ r hh hr; exact ⟨p, e, .getField h1, h2⟩

theorem rfail_array {t : Ty} {ty : Core.SqlType} {ps : List (Col × Bool)} {s : Scan} {cols : List (Col × Nat)} {types : List Core.SqlType} {P : Plan}
    {outs : List Hoist} (hc : Handing o ρo cur cur.length ps cols outs)
    (h : RSSim M x w G node ⟨cols, types⟩ s P) (h' : RSFail M x w G F node ⟨cols, types⟩ s P) :
    RFail M x o w G F node ρo cur (.subquery t "ARRAY" ps none s) (outs ++ [.sub .scalar (arraySub ty P.rel)]) := by
  intro ρ r hh hr
  obtain ⟨ρ1, hands, (hh | ⟨t1, h1, h2⟩) | ⟨_, _, hh⟩⟩ := hc.fails (ext := []) hr (by simpa using hr.1) (by simpa using hh)
  · obtain ⟨p, hp⟩ := hands.exists
    rcases over_breaks ⟨rfl, rfl⟩ (by simp; exact ⟨rfl, rfl⟩) hh with hh | ⟨u, h1, a, ha, s', sh, _, h2⟩
    · obtain ⟨e, he⟩ := h' p ρ1 (hands.sees hp) hh
      exact ⟨_, e, .sub, .subErr hp he⟩
    · obtain rfl : a = ⟨.arrayAgg, [.col 0]⟩ := by simpa using ha
      obtain ⟨l, t', h4, h5, h6, -⟩ := h p ρ1 u (hands.sees hp) h1
      have h7 : l.length = u.length := (Each.length h6).trans (perm_of_order h4).length_eq
      refine ⟨_, _, .sub, Expr.Ev.arrayMany hp h5 fun hi => ?_⟩
      rw [h7] at hi
      have e : (Core.firstCol (sh.run (argRows w ρ1 ⟨.arrayAgg, [.col 0]⟩ u))).length = u.length := by simp [Core.firstCol, (sh.perm _).length_eq, argRows]
      rw [← e] at hi
      simp only [AggFn.run, hi, ↓reduceIte] at h2
      split at h2 <;> cases h2
  · rw [over_one h1] at h2; cases h2
  · exact hh.elim

/-! ## Everything together -/

theorem CtxFail.add {W : Withs} {x : Ctx} (h : CtxFail D w G F node W x) {n : String} {p : Plan} {s : Scan} {o : Asn} (hp : RSFail (meaning D w node) x w G F node {} s p) :
    CtxFail D w G F node ((n, p) :: W) (x.add n s o) := ⟨h.1, ⟨rfl, hp⟩, h.2⟩

theorem On.bad {W : Withs} {x : Ctx} (hk : D.Known) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) {O : Outer} {o : Asn} {ρo : Row}
    (hO : Sees O o ρo) {cur : Slots} : ∀ (on : Option Expr) {c : Core.Expr}, On.conv D W O cur on = .ok (c, []) → OnBad (meaning D w node) x o w ρo cur on c
  | none, _, h => by cases h; exact .inl ⟨rfl, rfl⟩
  | some a, _, h => .inr ⟨a, rfl, (Expr.real hk hG hx hO a h).bad⟩

mutual

theorem Expr.fails {D : Decls} {G : Core.Reading} {F : String → Row → Prop} {W : Withs} {x : Ctx} (hk : D.Known) (hw : Regular D w) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) (hr : CtxRun D w node W x)
    (hf : CtxFail D w G F node W x) {O : Outer} {o : Asn} {ρo : Row} (hO : Sees O o ρo) {cur : Slots} :
    ∀ (a : Expr) {e : Core.Expr} {hs : List Hoist}, a.conv D W O cur = .ok (e, hs) → RFail (meaning D w node) x o w G F node ρo cur a hs
  | .lit t l _ _, _, _, h => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨s, _, h⟩ := h
    split at h
    · split at h
      · cases h; exact .nil
      · simp at h
    · simp at h
  | .col c k, _, _, h => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨_, h1, h⟩ := h
    cases h; exact .nil
  | .call f t as, _, _, h => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨⟨es, hs⟩, h1, s, h2, h⟩ := h
    have L' := Exprs.fails hk hw hG hx hr hf hO as h1
    split at h
    · simp only [refuse_else, bind_ok, orRefuse_ok] at h
      obtain ⟨h3, e, h4, h⟩ := h
      cases h; exact L'.call
    · split at h
      · simp only [refuse_else] at h
        obtain ⟨_, h⟩ := h
        cases h; exact rfail_extern (by assumption) (by assumption) (Exprs.real hk hG hx hO as h1).1 L'
      · split at h
        · obtain ⟨rfl, rfl, rfl⟩ := fresh_ok h1 h
          exact rfail_fresh
        simp only [bind_ok, orRefuse_ok] at h
        obtain ⟨e, _, h⟩ := h
        cases h; exact L'.call
  | .cast t a s, _, _, h => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨⟨e, hs⟩, h1, h⟩ := h
    have ih := Expr.fails hk hw hG hx hr hf hO a h1
    split at h
    · cases h; exact ih.cast
    · split at h
      · cases h; exact ih.cast
      · simp at h
  | .makeStruct t as, _, _, h => by
    simp only [Expr.conv, bind_ok, bad_else] at h
    obtain ⟨⟨es, hs⟩, h1, h2, names, _, _, h⟩ := h
    have L := Exprs.fails hk hw hG hx hr hf hO as h1
    rw [valueArgs_all (by simpa [(Exprs.real hk hG hx hO as h1).2] using h2)] at L
    cases h
    exact L.makeStruct
  | .getField t a i, _, _, h => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨⟨e, hs⟩, h1, h⟩ := h
    cases h; exact (Expr.fails hk hw hG hx hr hf hO a h1).getField
  | .withExpr t vs a b, _, _, h => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨_, -, h⟩ := h
    exact fun ρ r hh h0 => by obtain ⟨p, e, h1, h2⟩ := Expr.fails hk hw hG hx hr hf hO b h ρ r hh h0; exact ⟨p, e, .withExpr h1, h2⟩
  | .subquery t kind ps (some a) s, _, _, h => by
    simp only [Expr.conv, bind_ok, refuse_else, bad_else] at h
    obtain ⟨h1, ⟨e, hs⟩, h2, ⟨cols, outs⟩, h4, types, _, ty, _, more, _, P, h5, h6, h⟩ := h
    cases h
    have hc : Compares kind := Decidable.not_not.1 h1
    exact rfail_in hc (Expr.real hk hG hx hO a h2) (Expr.fails hk hw hG hx hr hf hO a h2) (handed_ok h4 hO) (Scan.fails hk hw hG hx hr hf s h5)
  | .subquery t kind ps none s, _, _, h => by
    rcases subquery_ok h with ⟨rfl, ho, ⟨cols, outs⟩, h1, types, ty, P, h2, h3, rfl, rfl⟩ | ⟨rfl, ⟨cols, outs⟩, h1, types, ty, P, c, j, h2, h3, h4, rfl, rfl⟩ | ⟨k, hk', ⟨cols, outs⟩, h1, types, P, h2, h3, rfl, rfl⟩
    · exact rfail_array (handed_ok h1 hO) (Scan.real hk hG hx s h2) (Scan.fails hk hw hG hx hr hf s h2)
    · exact rfail_array_by (handed_ok h1 hO) (Scan.sorted_real hk hG hx s h2) (Scan.sorted_fails hk hw hG hx hr hf s h2)
    · exact rfail_subquery hk' (handed_ok h1 hO) (Scan.real hk hG hx s h2) (Scan.fails hk hw hG hx hr hf s h2)

theorem Exprs.fails {D : Decls} {G : Core.Reading} {F : String → Row → Prop} {W : Withs} {x : Ctx} (hk : D.Known) (hw : Regular D w) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) (hr : CtxRun D w node W x)
    (hf : CtxFail D w G F node W x) {O : Outer} {o : Asn} {ρo : Row} (hO : Sees O o ρo) {cur : Slots} :
    ∀ (as : List Expr) {es : List Core.Expr} {hs : List Hoist}, Exprs.conv D W O cur as = .ok (es, hs) →
      RLFail (meaning D w node) x o w G F node ρo cur (valueArgs as) hs
  | [], _, _, h => by cases h; exact RLFail.nil
  | a :: as, _, _, h => by
    rw [valueArgs_cons]
    simp only [Exprs.conv] at h
    split at h
    · rename_i hp; rw [ite_eq_left hp]; exact Exprs.fails hk hw hG hx hr hf hO as h
    · rename_i hp; rw [ite_eq_right hp]
      simp only [bind_ok] at h
      obtain ⟨⟨e, hs⟩, h1, ⟨es, hs'⟩, h2, h⟩ := h
      cases h
      exact RLFail.cons (Expr.fails hk hw hG hx hr hf hO a h1) (Exprs.fails hk hw hG hx hr hf hO as h2)

theorem Computed.fails {D : Decls} {G : Core.Reading} {F : String → Row → Prop} {W : Withs} {x : Ctx} (hk : D.Known) (hw : Regular D w) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) (hr : CtxRun D w node W x)
    (hf : CtxFail D w G F node W x) {O : Outer} {o : Asn} {ρo : Row} (hO : Sees O o ρo) {cur : Slots} :
    ∀ (cs : List (Col × Expr)) {es : List Core.Expr} {hs : List Hoist}, Computed.conv D W O cur cs = .ok (es, hs) →
      RLFail (meaning D w node) x o w G F node ρo cur (cs.map (·.2)) hs
  | [], _, _, h => by cases h; exact RLFail.nil
  | (_, a) :: as, _, _, h => by
    simp only [Computed.conv, bind_ok] at h
    obtain ⟨⟨e, hs⟩, h1, ⟨es, hs'⟩, h2, h⟩ := h
    cases h
    exact RLFail.cons (Expr.fails hk hw hG hx hr hf hO a h1) (Computed.fails hk hw hG hx hr hf hO as h2)

theorem Aggs.fails {D : Decls} {G : Core.Reading} {F : String → Row → Prop} {W : Withs} {x : Ctx} (hk : D.Known) (hw : Regular D w) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) (hr : CtxRun D w node W x)
    (hf : CtxFail D w G F node W x) {O : Outer} {o : Asn} {ρo : Row} (hO : Sees O o ρo) {cur : Slots} :
    ∀ (as : List (Col × Agg)) {gs : List Core.AggCall} {hs : List Hoist}, Aggs.conv D W O cur as = .ok (gs, hs) →
      RLFail (meaning D w node) x o w G F node ρo cur (as.flatMap aggArgs) hs
  | [], _, _, h => by cases h; exact RLFail.nil
  | (c, .mk f t as d n hv is l) :: rest, _, _, h => by
    simp only [Aggs.conv, bind_ok, refuse_else] at h
    obtain ⟨m, h1, ⟨es, hs⟩, h4, h5, g, h6, ⟨gs, hs'⟩, h7, h⟩ := h
    cases h
    obtain ⟨_, hl⟩ := Exprs.real hk hG hx hO as h4
    have L := Exprs.fails hk hw hG hx hr hf hO as h4
    rw [valueArgs_all (by simpa [hl] using h5)] at L
    exact L.append (Aggs.fails hk hw hG hx hr hf hO rest h7)

theorem Wins.fails {D : Decls} {G : Core.Reading} {F : String → Row → Prop} {W : Withs} {x : Ctx} (hk : D.Known) (hw : Regular D w) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) (hr : CtxRun D w node W x)
    (hf : CtxFail D w G F node W x) {O : Outer} {o : Asn} {ρo : Row} (hO : Sees O o ρo) {cur : Slots} :
    ∀ (fs : List (Col × Win)) {ess : List (List Core.Expr)} {hs : List Hoist}, Wins.conv D W O cur fs = .ok (ess, hs) →
      RLFail (meaning D w node) x o w G F node ρo cur (fs.flatMap fun f => f.2.args) hs
  | [], _, _, h => by cases h; exact RLFail.nil
  | (c, .mk f t as d n fr) :: rest, _, _, h => by
    simp only [Wins.conv, bind_ok, refuse_else] at h
    obtain ⟨⟨es, hs⟩, h4, h5, ⟨ess, hs'⟩, h7, h⟩ := h
    cases h
    obtain ⟨_, hl⟩ := Exprs.real hk hG hx hO as h4
    have L := Exprs.fails hk hw hG hx hr hf hO as h4
    rw [valueArgs_all (by simpa [hl] using h5)] at L
    exact L.append (Wins.fails hk hw hG hx hr hf hO rest h7)

theorem Groups.fails {D : Decls} {G : Core.Reading} {F : String → Row → Prop} {W : Withs} {x : Ctx} (hk : D.Known) (hw : Regular D w) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) (hr : CtxRun D w node W x)
    (hf : CtxFail D w G F node W x) {O : Outer} {o : Asn} {ρo : Row} (hO : Sees O o ρo) {cur : Slots} :
    ∀ (gs : List WinGroup) {ess : List (List Core.Expr)} {hs : List Hoist}, Groups.conv D W O cur gs = .ok (ess, hs) →
      RLFail (meaning D w node) x o w G F node ρo cur ((gs.flatMap WinGroup.flat).flatMap WinSpec.args) hs
  | [], _, _, h => by cases h; exact RLFail.nil
  | .mk p is fs :: rest, _, _, h => by
    simp only [Groups.conv, bind_ok] at h
    obtain ⟨⟨ess, hs⟩, h1, ⟨ess', hs'⟩, h2, h⟩ := h
    cases h
    rw [List.flatMap_cons, List.flatMap_append, winGroups_args]
    exact (Wins.fails hk hw hG hx hr hf hO fs h1).append (Groups.fails hk hw hG hx hr hf hO rest h2)

theorem Input.fails {D : Decls} {G : Core.Reading} {F : String → Row → Prop} {W : Withs} {x : Ctx} (hk : D.Known) (hw : Regular D w) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) (hr : CtxRun D w node W x)
    (hf : CtxFail D w G F node W x) {O : Outer} :
    ∀ (i : Option Scan) {q : Plan}, Input.conv D W O i = .ok q → InputFail (meaning D w node) x w G F node O i q
  | none, _, h => by cases h; rfl
  | some i, _, h => Scan.fails hk hw hG hx hr hf i h

theorem Entries.fails {D : Decls} {G : Core.Reading} {F : String → Row → Prop} {W : Withs} {x : Ctx} (hk : D.Known) (hw : Regular D w) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) (hr : CtxRun D w node W x)
    (hf : CtxFail D w G F node W x) (o : Asn) :
    ∀ (es : List (String × Scan)) {W' : Withs}, Entries.conv D W es = .ok W' → CtxFail D w G F node W' (x.addAll o es) ∧ CtxRun D w node W' (x.addAll o es)
  | [], _, h => by cases h; exact ⟨hf, hr⟩
  | (n, s) :: es, _, h => by
    simp only [Entries.conv, bind_ok] at h
    obtain ⟨p, h1, h⟩ := h
    exact Entries.fails (x := x.add n s o) hk hw hG ⟨hx.1, show Each _ ((n, p) :: _) ((n, s, o, x) :: x.withs) from
      ⟨⟨rfl, conv_cols h1, Scan.real hk hG hx s h1⟩, hx.2⟩⟩ (Entries.run hw hr o [(n, s)] (by simp only [Entries.conv, h1]; rfl))
      (hf.add (Scan.fails hk hw hG hx hr hf s h1)) o es h

theorem Inputs.fails {D : Decls} {G : Core.Reading} {F : String → Row → Prop} {W : Withs} {x : Ctx} (hk : D.Known) (hw : Regular D w) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) (hr : CtxRun D w node W x)
    (hf : CtxFail D w G F node W x) {O : Outer} :
    ∀ (is : List (Scan × List Col)) {qs : List Rel}, Inputs.conv D W O is = .ok qs → IFail (meaning D w node) x w G F node O is qs
  | [], _, h => by cases h; exact ifail_nil
  | (s, cs) :: is, _, h => by
    simp only [Inputs.conv, bind_ok, both_ok, pure_ok] at h
    obtain ⟨⟨r, qs⟩, ⟨⟨q, h1, ps, h2, h3⟩, h4⟩, h⟩ := h
    cases h; cases h3
    exact ifail_cons (Scan.fails hk hw hG hx hr hf s h1) (Inputs.fails hk hw hG hx hr hf is h4)

theorem TvfArgs.fails {D : Decls} {G : Core.Reading} {F : String → Row → Prop} {W : Withs} {x : Ctx} (hk : D.Known) (hw : Regular D w) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) (hr : CtxRun D w node W x)
    (hf : CtxFail D w G F node W x) {O : Outer} :
    ∀ (as : List TvfArg) {vs : Row} {m : Option String} {q : List (Rel × Nat)}, TvfArgs.conv D W O as = .ok (vs, m, q) → TFail (meaning D w node) x w G F node O as q
  | [], _, _, _, h => by cases h; exact tfail_none
  | .scalar e :: as, _, _, _, h => by
    simp only [TvfArgs.conv, bind_ok, orRefuse_ok] at h
    obtain ⟨v, h1, ⟨vs, m, q⟩, h2, h⟩ := h
    cases h; exact tfail_cons (TvfArgs.fails hk hw hG hx hr hf as h2)
  | .model n k :: as, _, _, _, h => by
    simp only [TvfArgs.conv, bind_ok, refuse_else, orRefuse_ok] at h
    obtain ⟨⟨vs, m, q⟩, h2, h3, m', h4, h⟩ := h
    cases h; exact tfail_cons (TvfArgs.fails hk hw hG hx hr hf as h2)
  | .relation s cs :: as, _, _, _, h => by
    simp only [TvfArgs.conv, bind_ok, refuse_else] at h
    obtain ⟨_, p, h1, ps, h2, ⟨vs, m, q⟩, h3, h⟩ := h
    cases h; exact tfail_relation (Scan.fails hk hw hG hx hr hf s h1) (TvfArgs.fails hk hw hG hx hr hf as h3)

/-- **Where the plan stops, the tree permits an error.**

題名: 計画が結果を返さずに止まる入力では、変換の前の走査にも、エラーが許される

意味: 変換が受け付けた走査の計画が、ある入力の上で、テーブルを返さずに止まるとき、解析木の意味でも、同じ入力の上で、何かのエラーが許される。
だから、形式モデルでの失敗は、問い合わせに書かれていない失敗を作り出さない。どのエラーかと、どこで起きるかは、ここでは述べない。 -/
theorem Scan.fails {D : Decls} {G : Core.Reading} {F : String → Row → Prop} {W : Withs} {x : Ctx} (hk : D.Known) (hw : Regular D w) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) (hr : CtxRun D w node W x)
    (hf : CtxFail D w G F node W x) {O : Outer} :
    ∀ (s : Scan) {P : Plan}, s.conv D W O = .ok P → RSFail (meaning D w node) x w G F node O s P
  | .singleRow hd, _, h => by
    simp only [Scan.conv] at h
    split at h
    · cases h; exact fun _ _ _ h => h.elim
    · simp at h
  | .table hd n a is, _, h => by
    simp only [Scan.conv, bind_ok, orRefuse_ok, refuse_else, bad_else] at h
    obtain ⟨lay, h1, _, h2, h3, _, ps, h4, h⟩ := h
    exact table_fail hf.1 h1 rfl h
  | .filter hd i p, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨q, h1, ⟨e, hs⟩, h2, P0, h3, h⟩ := h
    exact filter_fail (Scan.real hk hG hx i h1) (Scan.fails hk hw hG hx hr hf i h1) (fun hO => Expr.real hk hG hx hO p h2)
      (fun hO => Expr.fails hk hw hG hx hr hf hO p h2) h3 h
  | .project hd [] i, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨q, h1, P0, h3, h⟩ := h
    exact same_fail (Scan.fails hk hw hG hx hr hf i h1) h3 h
  | .project hd (c :: cs) i, _, h => by
    simp only [Scan.conv, bind_ok, refuse_else, bad_else] at h
    obtain ⟨q, h1, ⟨es, hs⟩, h2, h4, h5, out, h6, h⟩ := h
    exact project_fail (Scan.real hk hG hx i h1) (Scan.fails hk hw hG hx hr hf i h1) (fun hO => (Computed.real hk hG hx hO (c :: cs) h2).1)
      (fun hO => Computed.fails hk hw hG hx hr hf hO (c :: cs) h2) h6 h
  | .join hd k l r on u, _, h => by
    simp only [Scan.conv, bind_ok, both_ok, bad_else] at h
    obtain ⟨⟨p, q⟩, ⟨h1, h2⟩, j, h3, h4, ⟨c, hs⟩, h5, hj⟩ := h
    have il := Scan.real hk hG hx l h1
    have ir := Scan.real hk hG hx r h2
    have fl := Scan.fails hk hw hG hx hr hf l h1
    have fr := Scan.fails hk hw hG hx hr hf r h2
    rcases joinPlan_ok hj with ⟨rfl, P0, h6, h⟩ | ⟨hne, rfl, P1, u', P0, h6, h7, h8, h⟩
    · rcases joinOf_ok h3 with ⟨jk, rfl, hj⟩ | ⟨rfl, rfl⟩
      · exact join_fail il ir fl fr (conv_cols h1) (conv_cols h2) (by simpa using h4) (fun hO => On.bad hk hG hx hO on h5) h6 h
      · exact join_right_fail il ir fl fr (conv_cols h1) (conv_cols h2) (by simpa using h4) (fun hO => On.bad hk hG hx hO on h5) h6 h
    · cases h3
      match on, h5 with
      | none, h5 => cases h5; exact absurd rfl hne
      | some a, h5 =>
        have e : (pairHead hd l r).cols = p.cols ++ q.cols := by rw [pairHead_cols, conv_cols h1, conv_cols h2]
        have cross := join_real (h := pairHead hd l r) (u := u) il ir (conv_cols h1) (conv_cols h2) (.inl ⟨rfl, rfl⟩) (by simpa using h4)
          (fun _ => .inl ⟨rfl, rfl⟩) (by rw [e]; exact h6) h7
        have cross' := join_fail (h := pairHead hd l r) (k := "INNER") (u := u) il ir fl fr (conv_cols h1) (conv_cols h2) (by simpa using h4)
          (fun _ => .inl ⟨rfl, rfl⟩) (by rw [e]; exact h6) h7
        have h5 : a.conv D W O (slots u'.cols) = .ok (c, hs) := by rw [checked_pick h6 h7]; exact h5
        have := filter_fail cross cross' (fun hO => Expr.real hk hG hx hO a h5) (fun hO => Expr.fails hk hw hG hx hr hf hO a h5) h8 h
        exact fun o ρo hO hv => (this o ρo hO hv).imp fun _ h =>
          (join_iff_filter (fun _ => Scan.rows_within l h1) (fun _ => Scan.rows_within r h2)).2 h
  | .aggregate hd i keys as, _, h => by
    simp only [Scan.conv, bind_ok, bad_else] at h
    obtain ⟨q, h1, ⟨ks, hs⟩, h2, ⟨gs, hs'⟩, h3, h4, P0, h5, h⟩ := h
    refine aggregate_fail (Scan.real hk hG hx i h1) (Scan.fails hk hw hG hx hr hf i h1) (fun hO => Computed.run hw hr hO keys h2) (fun hO => ?_)
      (fun hO => (Computed.fails hk hw hG hx hr hf hO keys h2).append (Aggs.fails hk hw hG hx hr hf hO as h3)) h5 h
    obtain ⟨L, hl⟩ := Computed.real hk hG hx hO keys h2
    obtain ⟨ys, h6, h7, L'⟩ := Aggs.real hk hG hx hO as h3
    exact ⟨hl, ys, h6, h7, L.append L'⟩
  | .analytic hd i gs, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨q, h1, ⟨ass, hs⟩, h2, ⟨cur, r⟩, h3, P0, h4, h⟩ := h
    exact analytic_fail (Scan.real hk hG hx i h1) (Scan.fails hk hw hG hx hr hf i h1) (fun hO => Groups.run hw hr hO gs h2) (fun hO => (Groups.real hk hG hx hO gs h2).1)
      (fun hO => Groups.fails hk hw hG hx hr hf hO gs h2) (fun hO => (Groups.real hk hG hx hO gs h2).2) h3 h4 h
  | .setOp hd k is, _, h => by
    simp only [Scan.conv, bind_ok, bad_else, refuse_else] at h
    obtain ⟨h1, _, _, h2, qs, h3, q, h4, h⟩ := h
    split at h
    · exact union_fail (Inputs.fails hk hw hG hx hr hf is h3) h4 (.inl rfl) h
    · split at h
      · exact union_fail (Inputs.fails hk hw hG hx hr hf is h3) h4 (.inr rfl) h
      · simp at h
  | .array hd i [a] [c] off on out, _, h => by
    simp only [Scan.conv, bind_ok, bad_else] at h
    obtain ⟨q, h1, ⟨e, hs⟩, h2, h3, p, h4, P0, h5, h⟩ := h
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at h3
    refine array_fail (Input.real hk hG hx i h1) (Input.fails hk hw hG hx hr hf i h1) (fun hO => Expr.real hk hG hx hO a h2) (fun hO => Expr.fails hk hw hG hx hr hf hO a h2)
      h3.1 h3.2 (fun hO => ?_) h5 h
    cases on with
    | none => cases h4; exact .inl rfl
    | some a' =>
      simp only [Cond.conv, bind_ok, refuse_else] at h4
      obtain ⟨h0, ⟨e, hs⟩, h1, _, h2, h⟩ := h4
      cases h; cases noHoist_ok h2
      exact .inr ⟨a', e, rfl, rfl, by simpa using h0, (Expr.real hk hG hx hO a' h1).bad⟩
  | .array hd i [] _ off on out, _, h | .array hd i (_ :: _ :: _) _ off on out, _, h | .array hd i [_] [] off on out, _, h
  | .array hd i [_] (_ :: _ :: _) off on out, _, h => by simp [Scan.conv, bind_ok] at h
  | .pivot .., _, h | .unpivot .., _, h | .sample .., _, h => by simp [Scan.conv] at h
  | .grouping hd i ks as gs cs b, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨p, h2, h⟩ := h
    split at h
    · cases h
      intro o ρo hO hh
      obtain ⟨e, he⟩ := Scan.fails hk hw hG hx hr hf b h2 o ρo hO hh
      exact ⟨e, .groupingErr he⟩
    · simp at h
  | .keyed hd s b, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨p, h2, h⟩ := h
    split at h
    · cases h
      intro o ρo hO hh
      obtain ⟨e, he⟩ := Scan.fails hk hw hG hx hr hf b h2 o ρo hO hh
      exact ⟨e, .keyedErr he⟩
    · simp at h
  | .withs hd es q, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨W', h1, p, h2, h⟩ := h
    split at h
    · cases h
      intro o ρo hO hh
      obtain ⟨hf', hr'⟩ := Entries.fails hk hw hG hx hr hf o es h1
      obtain ⟨e, he⟩ := Scan.fails hk hw hG (Entries.real hk hG hx o es h1) hr' hf' q h2 o ρo hO hh
      exact ⟨e, .withsErr he⟩
    · simp at h
  | .withRef hd n, _, h => by
    simp only [Scan.conv, bind_ok, orRefuse_ok, bad_else] at h
    obtain ⟨p, h1, h2, h3, h⟩ := h
    exact with_fail hf h1 h
  | .recursive hd b st, _, h => by
    obtain ⟨_, h1, h2, h3, ts, ps, p, qs, q, h4, h5, h6, h7, h8, h9⟩ := recursive_ok h
    exact recursive_fail (ts := ts) (Inputs.real hk hG hx b h5) (Inputs.fails hk hw hG hx hr hf b h5)
      (fun rows rows' hp hl => by rw [← meaning_bind (ts := ts)]; exact Inputs.real (D := D.bind ts) (G := G.bind rows) hk hG (hx.bind h1 hp hl) st h7)
      (fun rows rows' hp hl => by
        rw [← meaning_bind (ts := ts)]; exact Inputs.fails (D := D.bind ts) (G := G.bind rows) hk (hw.bind ts) hG (hx.bind h1 hp hl) (hr.bind hl) (hf.bind h1) st h7) h6 h8 h3 h4 h9
  | .recursiveRef hd, _, h => by
    obtain ⟨_, _, h1, _, _, _, _, h5⟩ := recursiveRef_ok h
    exact ref_fail hf.1 h1 h5
  | .tvf hd n a rs out as is sig, _, h => by
    simp only [Scan.conv, bind_ok, orRefuse_ok, refuse_else, bad_else] at h
    obtain ⟨⟨vs, m, q0⟩, h2, c, h1, _, ⟨q, wd⟩, h3, _, h4, h5, h6, r, h7, h⟩ := h
    obtain rfl : c.callee.model = m := by simpa using h6
    exact tvf_fail h1 (TvfArgs.real hk hG hx as h2).1 (TvfArgs.real hk hG hx as h2).2 h3 (TvfArgs.fails hk hw hG hx hr hf as h2) h7 h
  | .orderBy hd i is, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨q, h1, os, h2, P0, h3, h⟩ := h
    exact order_fail (Scan.fails hk hw hG hx hr hf i h1) h3 h
  | .limit hd i c off, P, hi => by
    match i, hi with
    | .orderBy h' i is, h =>
      simp only [Scan.conv, bind_ok, bad_else] at h
      obtain ⟨n, h3, q, h4, os, h5, h6, p, h7, P0, h8, h⟩ := h
      exact top_fail (Scan.fails hk hw hG hx hr hf i h4) h5 h7 h8 h
    | .singleRow .., h | .table .., h | .filter .., h | .project .., h | .join .., h | .aggregate .., h | .grouping .., h | .keyed .., h | .pivot .., h | .unpivot .., h | .sample .., h | .analytic .., h | .setOp .., h
    | .array .., h | .withs .., h | .withRef .., h | .recursive .., h | .recursiveRef .., h | .tvf .., h | .limit .., h =>
      rw [Scan.conv.eq_def] at h
      simp only [bind_ok] at h
      obtain ⟨n, h3, h⟩ := h
      split at h
      · simp only [bind_ok] at h
        obtain ⟨r, h4, P0, h5, h⟩ := h
        exact ordered_limit_fail (Scan.sorted_real hk hG hx _ h4).1 (Scan.sorted_fails hk hw hG hx hr hf _ h4) h5 h
      simp only [bind_ok] at h
      obtain ⟨q, h4, P0, h5, h⟩ := h
      exact limit_fail (Scan.fails hk hw hG hx hr hf _ h4) h5 h

theorem Scan.sorted_fails {D : Decls} {G : Core.Reading} {F : String → Row → Prop} {W : Withs} {x : Ctx} (hk : D.Known) (hw : Regular D w) (hG : G.width = D.core.width) (hx : CtxReal D w G node W x) (hr : CtxRun D w node W x)
    (hf : CtxFail D w G F node W x) {O : Outer} : ∀ (s : Scan) {P : OrderedPlan}, s.sorted D W O = .ok P → SortedFail (meaning D w node) x w G F node O s P
  | .orderBy hd i is, _, h => by
    obtain ⟨hh, q, h1, os, h2, rfl⟩ := sorted_order_ok h
    exact sorted_order_fail (Scan.fails hk hw hG hx hr hf i h1)
  | .limit hd i c off, _, h => by
    obtain ⟨hh, n, r, h1, h2, rfl⟩ := sorted_limit_ok h
    exact sorted_limit_fail (Scan.sorted_real hk hG hx i h2).1 (Scan.sorted_fails hk hw hG hx hr hf i h2)
  | .project hd cs i, _, h => by
    obtain ⟨hh, r, es, hs, h1, h2, h3, h4, rfl⟩ := sorted_project_ok h
    exact sorted_project_fail (Scan.sorted_real hk hG hx i h1) (Scan.sorted_fails hk hw hG hx hr hf i h1) (fun hO => (Computed.real hk hG hx hO cs h2).1)
      (fun hO => Computed.fails hk hw hG hx hr hf hO cs h2)
  | .singleRow .., _, h | .table .., _, h | .filter .., _, h | .join .., _, h | .aggregate .., _, h | .grouping .., _, h | .keyed .., _, h | .analytic .., _, h | .setOp .., _, h
  | .array .., _, h | .withs .., _, h | .withRef .., _, h | .recursive .., _, h | .recursiveRef .., _, h | .tvf .., _, h => by simp [Scan.sorted] at h

end

end Flowtract.GoogleSql.Tree
