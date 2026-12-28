import Flowtract.GoogleSql.Tree.Script.ReferenceWhole
import Flowtract.GoogleSql.Tree.PlainEv
import Flowtract.GoogleSql.Tree.PipelineRun

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceConverted — what the conversion accepts has a meaning in every part

`Stmt.outcome` needs that every function of a statement has an outcome for all arguments (`Asks.answered`) and that every other part fits (`Stmt.Fits`). Here both are proved of **every** query the conversion
accepts, so nothing has to be checked or refused for it: `Stmt.whole`.

`Tree.Progress` shows that an accepted query has an outcome. This says more: every part of it has one, on every row, so no outcome beside others is missing.

The conversion reads `Stmt.plain`, in which PIVOT, UNPIVOT, TABLESAMPLE, INTERSECT and EXCEPT are written with other clauses. What is said of the parts is said of this form. It permits exactly the outcomes of the
statement as it was read (`Stmt.plain_ev`), so nothing is missing among these either.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Err Res Value Contract Each Rel Table)

variable {D : Decls} {w : World} {node : String} {T : Tables} {S : InSight} {W : Withs} {O : Outer} {Oi C : List ColId} {cur : Slots}

/-! ## What the conversion knows and what can be read -/

/-- 意味: 宣言 `D` にあるどのテーブルにも、`T` で内容かエラーがあり、`S` で読めて、値の意味を持つ列の値があること。WITH の問い合わせの名前と列の数が、変換したもの `W` と同じであること。 -/
structure InView (D : Decls) (T : Tables) (S : InSight) (W : Withs) : Prop where
  there : ∀ n l, D.tables n = some l → n = Core.workName ∨ ∃ r, T n r
  known : ∀ n l, D.tables n = some l → S.known n ∧ ∀ i p, l.pos[i]? = some (some p) → S.holds n i
  withs : Each (fun (e : String × Plan) (c : String × Nat) => e.1 = c.1 ∧ e.2.cols.length = c.2) W S.withs

/-- 意味: 外側の行の列が、どれも番号 `Oi` の中にあること。 -/
def Outer.Within (O : Outer) (Oi : List ColId) : Prop := ∀ x ∈ O.cols, x.1.id ∈ Oi

/-- 意味: いまの行の列が、どれも番号 `C` の中にあること。 -/
def SlotsIn (cur : Slots) (C : List ColId) : Prop := ∀ c, some c ∈ cur → c.id ∈ C

theorem SlotsIn.nones {α : Type} {hs : List α} (h : SlotsIn cur C) : SlotsIn (cur ++ hs.map fun _ => none) C := fun c hc => by
  rcases List.mem_append.1 hc with hc | hc
  · exact h c hc
  · simp at hc

theorem under_slots {cs : List Col} : SlotsIn (slots cs) (cs.map (·.id)) := fun c hc => by
  obtain ⟨d, hd, e⟩ := List.mem_map.1 hc
  cases e; exact List.mem_map.2 ⟨_, hd, rfl⟩

theorem place_in {c : Col} {i : Nat} (h : place cur c = .ok i) : some c ∈ cur := by
  unfold place at h
  split at h
  · split at h
    · exact List.mem_of_getElem? ‹_›
    · simp at h
  · simp at h

theorem colExpr_in {c : Col} {k : Bool} {e : Core.Expr} (h : colExpr O cur c k = .ok e) (hO : O.Within Oi) (hC : SlotsIn cur C) : if k then c.id ∈ Oi else c.id ∈ C := by
  unfold colExpr at h
  cases k with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at h ⊢
    obtain ⟨i, h, _⟩ := h
    exact hC c (place_in h)
  | true =>
    simp only [↓reduceIte] at h ⊢
    split at h
    · rename_i c' i hf
      split at h
      · rename_i e; subst e; exact hO _ (List.mem_of_find?_eq_some hf)
      · simp at h
    · simp at h

theorem places_in {cs : List Col} {is : List Nat} (h : cs.mapM (place cur) = .ok is) (hC : SlotsIn cur C) : ∀ c ∈ cs, c.id ∈ C := fun c hc => by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hc
  obtain ⟨_, _, h1⟩ := Each.get (mapM_ok h) hi
  exact hC c (place_in h1)

theorem pick_in {cs : List Col} {q : Rel} {P : Plan} (h : pick cur cs q = .ok P) (hC : SlotsIn cur C) : ∀ c ∈ cs, c.id ∈ C := by
  unfold pick at h
  simp only [bind_ok] at h
  obtain ⟨is, h, _⟩ := h
  exact places_in h hC

theorem ids_in {h : Head} (hc : ∀ c ∈ h.cols, c.id ∈ C) : h.ids ⊆ C := fun i hi => by
  obtain ⟨c, hm, rfl⟩ := List.mem_map.1 hi; exact hc c hm

theorem orders_in {is : List OrderItem} {os : List (Core.Expr × Core.Dir)} (h : orderExprs O cur is = .ok os) (hO : O.Within Oi) (hC : SlotsIn cur C) : ∀ i ∈ is, i.In Oi C := fun i hi => by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hi
  obtain ⟨_, _, h1, _⟩ := Each.get (orderExprs_ok h) hj
  have := colExpr_in h1 hO hC
  unfold OrderItem.In; simpa using this

theorem handedFrom_in : ∀ {ps : List (Col × Bool)} {n : Nat} {y : List (Col × Nat) × List Hoist}, handedFrom O cur n ps = .ok y → O.Within Oi → SlotsIn cur C →
    (∀ p ∈ ps, if p.2 then p.1.id ∈ Oi else p.1.id ∈ C) ∧ y.1.map (·.1) = ps.map (·.1)
  | [], _, _, h, _, _ => by cases h; exact ⟨nofun, rfl⟩
  | (c, false) :: ps, n, _, h, hO, hC => by
    simp only [handedFrom, bind_ok] at h
    obtain ⟨i, h1, r, h2, h⟩ := h
    cases h
    obtain ⟨h3, h4⟩ := handedFrom_in h2 hO hC
    exact ⟨List.forall_mem_cons.2 ⟨by simpa using hC c (place_in h1), h3⟩, by simp [h4]⟩
  | (c, true) :: ps, n, _, h, hO, hC => by
    simp only [handedFrom, bind_ok] at h
    obtain ⟨i, h1, r, h2, h⟩ := h
    cases h
    obtain ⟨h3, h4⟩ := handedFrom_in h2 hO hC
    exact ⟨List.forall_mem_cons.2 ⟨by simpa using colExpr_in h1 hO hC, h3⟩, by simp [h4]⟩

theorem handed_in {ps : List (Col × Bool)} {n : Nat} {y : List (Col × Nat) × List Hoist} {types : List Core.SqlType} (h : handed O cur n ps = .ok y) (hO : O.Within Oi) (hC : SlotsIn cur C) :
    (∀ p ∈ ps, if p.2 then p.1.id ∈ Oi else p.1.id ∈ C) ∧ Outer.Within ⟨y.1, types⟩ (ps.map (·.1.id)) := by
  simp only [handed, bad_else] at h
  obtain ⟨h1, h2⟩ := handedFrom_in h.2 hO hC
  refine ⟨h1, fun x hx => ?_⟩
  have : x.1 ∈ y.1.map (·.1) := List.mem_map.2 ⟨x, hx, rfl⟩
  rw [h2] at this
  obtain ⟨p, hp, e⟩ := List.mem_map.1 this
  exact List.mem_map.2 ⟨p, hp, by rw [e]⟩

/-! ## Functions -/

/-- 意味: 関数の意味が、変数を読むことを表す名前（`Fn.variable?`）に、何の結果も持たないこと。解析器の答えの読みは、そのような呼び出しを断る。 -/
def Silent (M : Meaning) : Prop := ∀ f ps t vs r, f.variable?.isSome = true → ¬ M.scalar f ps t vs r

theorem lazy_named {g : Fn} (h : g.inside.name ∈ lazyNames) : False := by
  have h1 : ∀ s ∈ lazyNames, variablePrefix.toList.isPrefixOf s.toList = false := by decide
  have h2 := h1 _ h
  have h3 : variablePrefix.toList.isPrefixOf g.inside.name.toList = true := by simp only [Fn.inside, variablePrefix, String.toList_append]; rfl
  rw [h3] at h2; cases h2

theorem caseExpr_odd {test : Core.Expr → Core.Expr} : ∀ {es : List Core.Expr} {e : Core.Expr}, caseExpr test es = some e → es.length % 2 = 1
  | [_], _, _ => rfl
  | w :: a :: rest, _, h => by
    simp only [caseExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨e, h, _⟩ := h
    have := caseExpr_odd h
    simp only [List.length_cons]; omega
  | [], _, h => by simp [caseExpr] at h

theorem lazy_fits {f : Fn} {es : List Core.Expr} {e : Core.Expr} (h : lazyExpr f.name es = some e) : lazyShape f es.length := by
  refine ⟨fun hn => ?_, fun hn => ?_, fun hn => ?_⟩ <;> rw [hn] at h <;> simp only [lazyExpr, String.reduceEq, ↓reduceIte, or_self] at h
  · split at h
    · rfl
    · cases h
  · exact caseExpr_odd h
  · split at h
    · have := caseExpr_odd h
      simp only [List.length_cons] at this ⊢; omega
    · cases h

/-- A window function that is written with the order `is` of its group and that the conversion accepts. -/
def Win.Called (D : Decls) (is : List OrderItem) : Win → Prop
  | .mk f t _ d n fr => ∃ es order g, winCall D f t d n is fr es order = .ok g

theorem win_whole {is : List OrderItem} {f : Fn} {t : Ty} {as : List Expr} {d : Bool} {n : String} {fr : Option (String × Bound × Bound)} (h : (Win.mk f t as d n fr).Called D is) :
    (Win.mk f t as d n fr).Shaped (meaning D w node) is ∧ (meaning D w node).Windowed f t n fr.isSome := by
  obtain ⟨es, order, g, h⟩ := h
  rcases winCall_ok h with ⟨k, hk, rfl, rfl, _⟩ | ⟨hk, p, g', hp, rfl, hg, _⟩ | ⟨hk, _, fr', g', m, a, rfl, hg, _, ha, _⟩
  · refine ⟨⟨nofun, nofun⟩, .inl ⟨rfl, fun rows => ?_⟩⟩
    obtain ⟨res, h⟩ := outcome_run w node (.ext k.callee []) rows
    exact ⟨res, _, _, _, rfl, ⟨k, hk, rfl⟩, h⟩
  · refine ⟨⟨fun x hx => ?_, nofun⟩, .inr (.inl fun s => ?_)⟩
    · subst hx; obtain ⟨g, hg, _⟩ := hg; rw [hg]; rfl
    · obtain ⟨res, h⟩ := out_run (p.run_good none s)
      exact ⟨res, hk, p, none, hp, h⟩
  · have total := fun rows => meaning_agg (w := w) (node := node) ha rows
    exact ⟨⟨fun x hx => by cases hx; rw [hg]; rfl, fun _ => ⟨rfl, total⟩⟩, .inr (.inr ⟨rfl, total⟩)⟩

theorem agg_whole {f : Fn} {t : Ty} {as : List Expr} {d : Bool} {n : String} {hv : Option String} {is : List OrderItem} {l : Option Expr} {m : Option Core.AggMods}
    (h : aggMods f as.length d n hv is l = .ok m) : (Agg.mk f t as d n hv is l).Shaped := by
  have hk := aggMods_args h
  unfold aggMods at h
  simp only [bad_else, bind_ok] at h
  obtain ⟨_, h1, max, h2, ds, _, lim, h4, _⟩ := h
  refine ⟨⟨lim, (limitOf_iff h4).2 rfl⟩, (ignoreOf_ok h1).2, ?_, hk⟩
  rintro k rfl
  unfold havingOf at h2
  dsimp only at h2
  split at h2
  · exact .inl ‹_›
  · split at h2
    · exact .inr (.inl ‹_›)
    · simp at h2

mutual
theorem const_whole {M : Meaning} : ∀ {e : Expr} {v : Value}, constOf e = some v → e.Fits M S Oi C ∧ e.Meets (.answered M T)
  | .lit .., _, h => by simp only [Expr.Fits, Expr.Meets, and_true]; exact Option.isSome_iff_exists.2 ⟨_, h⟩
  | .makeStruct _ as, _, h => by
    simp only [constOf, Option.map_eq_some_iff] at h
    obtain ⟨vs, h, _⟩ := h
    simp only [Expr.Fits, Expr.Meets]; exact consts_whole h
  | .col .., _, h | .call .., _, h | .cast .., _, h | .getField .., _, h | .subquery .., _, h | .withExpr .., _, h => by simp [constOf] at h
theorem consts_whole {M : Meaning} : ∀ {as : List Expr} {vs : List Value}, constsOf as = some vs → Exprs.Fits M True S Oi C as ∧ Exprs.Meets (.answered M T) as
  | [], _, _ => by simp only [Exprs.Fits, Exprs.Meets, and_self]
  | a :: as, _, h => by
    simp only [constsOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨v, h1, vs, h2, _⟩ := h
    simp only [Exprs.Fits, Exprs.Meets]
    exact ⟨⟨fun _ => (const_whole h1).1, (consts_whole h2).1⟩, (const_whole h1).2, (consts_whole h2).2⟩
end

/-- A table function gives no other rows than those of the columns the call names. -/
theorem tvf_width {n : String} {k : Sig} {c : Contract} {vs : Row} {rs : List Kept} {nout m : Nat} {q r : Rel} {ags : List ArgVal} {us' : List Table} {rows : Table} {os ts us : List Core.SqlType}
    (hw : Regular D w) (he : D.tvf? n k c.callee.model rs vs = some c) (hr : tvfRel c (givenOf vs) rs nout q m = some r)
    (h0 : c.form.handed us' = some rows)
    (hq : q.type? D.core os = some ts) (_ : ts.length = m) (hl : ∀ r ∈ rows, r.length = m) (ht : r.type? D.core os = some us)
    (ha : meaning.Given D ags = some (vs, c.callee.model, us')) {t : Table} (h : (meaning D w node).tvf n k rs ags (.ok t)) : ∀ r ∈ t, r.length = nout := by
  obtain ⟨s, c', consts, tables, rows', hs, hd, hg, ⟨united, hu, hp⟩, h⟩ := h
  rw [ha] at hg
  simp only [Option.some.injEq, Prod.mk.injEq] at hg
  obtain ⟨rfl, hc, rfl⟩ := hg
  rw [← hc, he] at hd
  cases hd
  rw [h0] at hu; cases hu
  have hl' : ∀ r ∈ rows', r.length = m := fun r hr => hl r (hp.mem_iff.1 hr)
  unfold tvfRel at hr
  split at hr
  · rename_i ti to hform
    split at hr
    · rename_i p is hp' his
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hr
      obtain ⟨hn, hr⟩ := hr
      obtain ⟨tr, ht, _⟩ := select_type (hr ▸ ht)
      have hk : D.core.contract? c.callee = some c := by
        cases h : D.core.contract? c.callee with
        | none => simp [Rel.type?, hq, h] at ht
        | some c' => rw [hw.known.tvf he h]
      have hwd := hw.width c hk
      simp only [hform] at h
      obtain ⟨p', is', h1, h2, out, hE, h⟩ := h
      rw [hp'] at h1; cases h1
      rw [his] at h2; cases h2
      rcases h with ⟨_, _, h⟩ | ⟨tts, rfl, h⟩
      · cases h
      cases h
      intro r hr
      obtain ⟨l, hl1, hr⟩ := List.mem_flatten.1 hr
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hl1
      rw [List.getElem?_zipWith] at hi
      split at hi
      · rename_i a t h4 h5
        cases hi
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
        obtain ⟨x, h6, s', _, h7⟩ := Each.get hE h4
        rw [List.getElem?_map, h5] at h6
        cases h6
        have h8 := hwd _ _ _ h7.symm b hb
        simp only [hform, Core.Form.output, List.length_map] at h8
        cases p <;> simp [placed, hl' a (List.mem_of_getElem? h4), h8, hn, Nat.add_comm]
      · cases hi
    · cases hr
  · split at hr
    · rename_i ti to hform
      split at hr
      · rename_i hn
        cases hr
        obtain ⟨-, e2, -⟩ := Core.Form.whole_spec hform
        have hk : D.core.contract? c.callee = some c := by
          cases h : D.core.contract? c.callee with
          | none => simp [Rel.type?, hq, h] at ht
          | some c' => rw [hw.known.tvf he h]
        have hwd := hw.width c hk
        split at h
        · rename_i e; rw [e] at hform; cases hform
        obtain ⟨_, h⟩ := h
        cases h1 : w.ext s c.callee ⟨givenOf vs, rows'⟩ with
        | error e => rw [h1] at h; cases h
        | ok t' =>
          rw [h1] at h; cases h
          intro r hr
          have := hwd _ _ _ h1 r hr
          simpa [e2, hn] using this
      · cases hr
    · cases hr

theorem lookup_width {n : String} : ∀ {l : Withs} {m : List (String × Nat)}, Each (fun (e : String × Plan) (c : String × Nat) => e.1 = c.1 ∧ e.2.cols.length = c.2) l m →
    ∀ {p}, l.lookup n = some p → m.lookup n = some p.cols.length
  | [], [], _, _, h => by cases h
  | (a, p') :: l, (b, c') :: m, h, p, h1 => by
    obtain ⟨⟨rfl, h3⟩, h4⟩ := h
    simp only [List.lookup_cons] at h1 ⊢
    split at h1
    · cases h1; simpa using h3.symm
    · exact lookup_width h4 h1

theorem InView.bind {ts : List Core.SqlType} (h : InView D T S W) : InView (D.bind ts) T (S.bind ts.length) W where
  there n l hn := by
    by_cases e : n = Core.workName
    · exact .inl e
    · rw [bind_tables e] at hn; exact h.there n l hn
  known n l hn := by
    by_cases e : n = Core.workName
    · subst e
      rw [bind_work] at hn; cases hn
      exact ⟨.inl rfl, fun i p hp => by simp only [InSight.bind, ↓reduceIte]; exact (work_pos hp).2⟩
    · rw [bind_tables e] at hn
      exact ⟨.inr (h.known n l hn).1, fun i p hp => by simp only [InSight.bind, ite_eq_right e]; exact (h.known n l hn).2 i p hp⟩
  withs := h.withs

theorem shown_under {cs : List Col} : SlotsIn (shown cs cur) (cs.map (·.id)) := fun c hc => by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hc
  exact List.mem_map.2 ⟨c, (shown_get hi).2, rfl⟩

theorem winsConv_whole : ∀ {ws : List WinSpec} {ass : List (List Core.Expr)} {cur cur' : Slots} {q q' : Rel} {A : List ColId}, winsConv D O ws ass cur q = .ok (cur', q') → O.Within Oi → SlotsIn cur A →
    OrdersIn Oi A ws ∧ SlotsIn cur' (A ++ ws.map (·.2.2.1.id)) ∧ ∀ f ∈ ws, f.2.2.2.Called D f.2.1
  | [], [], _, _, _, _, _, h, _, hA => by
    simp only [winsConv, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    exact ⟨trivial, by simpa using hA, nofun⟩
  | [], _ :: _, _, _, _, _, _, h, _, _ => by simp [winsConv, bad] at h
  | (_, _, _, .mk ..) :: _, [], _, _, _, _, _, h, _, _ => by simp [winsConv, bad] at h
  | (p, is, c, .mk f t as d n fr) :: ws, es :: ass, cur, _, _, _, A, h, hO, hA => by
    simp only [winsConv, bind_ok, bad_else] at h
    obtain ⟨_, _, os, h2, g, h4, _, h⟩ := h
    obtain ⟨h5, h6, h7⟩ := winsConv_whole (A := A ++ [c.id]) h hO fun c' hc => by
      rcases List.mem_append.1 hc with hc | hc
      · exact List.mem_append_left _ (hA c' hc)
      · obtain rfl : c' = c := by simpa using hc
        exact List.mem_append_right _ (.head _)
    exact ⟨⟨orders_in h2 hO hA, h5⟩, by simpa using h6, List.forall_mem_cons.2 ⟨⟨_, _, _, h4⟩, h7⟩⟩

/-! ## The theorem -/

mutual

theorem Expr.whole {D : Decls} (hw : Regular D w) (hN : Silent (meaning D w node)) {S : InSight} {W : Withs} (hx : InView D T S W) {O : Outer} {Oi C : List ColId} (hO : O.Within Oi) {cur : Slots} (hC : SlotsIn cur C) :
    ∀ (a : Expr) {e : Core.Expr} {hs : List Hoist}, a.conv D W O cur = .ok (e, hs) → a.Fits (meaning D w node) S Oi C ∧ a.Meets (.answered (meaning D w node) T)
  | .lit t l _ _, _, _, h => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨s, _, h⟩ := h
    simp only [Expr.Fits, Expr.Meets, and_true]
    cases hv : l.value? with
    | some _ => rfl
    | none => rw [hv] at h; simp at h
  | .col c k, _, _, h => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨_, h1, _⟩ := h
    simp only [Expr.Fits, Expr.Meets, and_true]
    exact colExpr_in h1 hO hC
  | .call f t as, _, _, h => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨⟨es, hs⟩, h1, s, h2, h⟩ := h
    simp only [Expr.Fits, Expr.Meets]
    by_cases hf : f.name ∈ lazyNames
    · simp only [hf, ↓reduceIte, refuse_else, bind_ok, orRefuse_ok] at h
      obtain ⟨h3, e, h4, _⟩ := h
      obtain ⟨F, M, hl⟩ := Exprs.whole hw hN hx hO hC as h1 (f.name ∈ lazyNames) fun _ => lazy_parts h3
      rw [lazy_parts h3] at hl
      exact ⟨⟨fun g e => lazy_named (g := g) (e ▸ hf), fun _ => hl ▸ lazy_fits h4, F⟩, .inl hf, M⟩
    · simp only [hf, ↓reduceIte] at h
      obtain ⟨F, M, hl⟩ := Exprs.whole hw hN hx hO hC as h1 (f.name ∈ lazyNames) fun h => absurd h hf
      have total : ∀ vs : List Value, vs.length = (valueArgs as).length → ∃ r, (meaning D w node).scalar f (as.filterMap partOf) t vs r := fun vs hv => by
        split at h
        · rename_i c hc
          exact ⟨_, by simp only [meaning, hc]; exact ⟨(.top node), rfl, rfl⟩⟩
        · rename_i hc
          split at h
          · rename_i g hg
            exact ⟨_, by simp only [meaning, hc, hg]; exact ⟨_, g.value_allowed none, rfl⟩⟩
          rename_i hg
          simp only [bind_ok, orRefuse_ok, Option.bind_eq_some_iff] at h
          obtain ⟨e, ⟨op, h3, _⟩, _⟩ := h
          exact ⟨_, by simp only [meaning, hc, hg]; exact ⟨op, by rw [hv, ← hl, sqlType_ok h2]; exact h3, rfl⟩⟩
      refine ⟨⟨fun g e => ?_, fun h => absurd h hf, F⟩, .inr (.inr total), M⟩
      obtain ⟨r, hr⟩ := total (List.replicate _ none) List.length_replicate
      obtain ⟨n, hn⟩ := Fn.inside_variable g
      exact hN f _ _ _ _ (by rw [e, hn]; rfl) hr
  | .cast t a s, _, _, h => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨⟨e, hs⟩, h1, h⟩ := h
    obtain ⟨F, M⟩ := Expr.whole hw hN hx hO hC a h1
    simp only [Expr.Fits, Expr.Meets]
    refine ⟨F, fun v => ?_, M⟩
    split at h
    · rename_i h3; exact ⟨_, by simp only [meaning, h3, ↓reduceIte]; rfl⟩
    · rename_i h3
      split at h
      · rename_i h4; exact ⟨_, by simp only [meaning, h3, ↓reduceIte]; exact ⟨_, h4, rfl⟩⟩
      · simp at h
  | .makeStruct t as, _, _, h => by
    simp only [Expr.conv, bind_ok, bad_else] at h
    obtain ⟨⟨es, hs⟩, h1, h2, _⟩ := h
    simp only [Expr.Fits, Expr.Meets]
    exact Exprs.full hw hN hx hO hC as h1 (by simpa using h2)
  | .getField t a i, _, _, h => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨⟨e, hs⟩, h1, h⟩ := h
    simp only [Expr.Fits, Expr.Meets]
    exact Expr.whole hw hN hx hO hC a h1
  | .withExpr t vs a b, _, _, h => by
    simp only [Expr.conv, bind_ok] at h
    obtain ⟨_, -, h⟩ := h
    simp only [Expr.Fits, Expr.Meets]
    exact Expr.whole hw hN hx hO hC b h
  | .subquery t kind ps (some a) s, _, _, h => by
    simp only [Expr.conv, bind_ok, refuse_else, bad_else] at h
    obtain ⟨h1, ⟨e, hs⟩, h2, ⟨cols, outs⟩, h4, types, _, ty, _, more, _, P, h5, h6, h⟩ := h
    obtain ⟨h7, h8⟩ := handed_in (types := types ++ ty :: more) h4 hO hC
    obtain ⟨F, M⟩ := Expr.whole hw hN hx hO hC a h2
    obtain ⟨F', M'⟩ := Scan.whole hw hN hx h8 s h5
    simp only [Expr.Fits, Expr.Meets, Expr.Fits?, Expr.Meets?]
    exact ⟨⟨h7, F, F', .inr ⟨.inr ⟨Decidable.not_not.1 h1, rfl⟩, by rw [← conv_cols h5]; simpa using h6⟩⟩, M, M'⟩
  | .subquery t kind ps none s, _, _, h => by
    simp only [Expr.Fits, Expr.Meets, Expr.Fits?, Expr.Meets?, true_and]
    rcases subquery_ok h with ⟨rfl, -, ⟨cols, outs⟩, h1, types, ty, P, h4, h5, -⟩ | ⟨rfl, ⟨cols, outs⟩, h1, types, ty, P, c, j, h4, h5, h5', -⟩ | ⟨k, hk, ⟨cols, outs⟩, h1, types, P, h4, h5, -⟩
    · obtain ⟨h7, h8⟩ := handed_in (types := types) h1 hO hC
      obtain ⟨F, M⟩ := Scan.whole hw hN hx h8 s h4
      exact ⟨⟨h7, F, .inr ⟨.inl ⟨.inr rfl, trivial⟩, by rw [← conv_cols h4]; exact h5⟩⟩, M⟩
    · obtain ⟨h7, h8⟩ := handed_in (types := types) h1 hO hC
      obtain ⟨F, M, _⟩ := Scan.sorted_whole hw hN hx h8 s h4
      exact ⟨⟨h7, F, .inr ⟨.inl ⟨.inr rfl, trivial⟩, by rw [h5]; rfl⟩⟩, M⟩
    · obtain ⟨h7, h8⟩ := handed_in (types := types) h1 hO hC
      obtain ⟨F, M⟩ := Scan.whole hw hN hx h8 s h4
      refine ⟨⟨h7, F, ?_⟩, M⟩
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr ⟨.inl ⟨.inl rfl, trivial⟩, by rw [← conv_cols h4]; simpa using h5⟩
      · exact .inl ⟨rfl, trivial⟩

theorem Exprs.whole {D : Decls} (hw : Regular D w) (hN : Silent (meaning D w node)) {S : InSight} {W : Withs} (hx : InView D T S W) {O : Outer} {Oi C : List ColId} (hO : O.Within Oi) {cur : Slots} (hC : SlotsIn cur C) :
    ∀ (as : List Expr) {es : List Core.Expr} {hs : List Hoist}, Exprs.conv D W O cur as = .ok (es, hs) → ∀ strict : Prop, (strict → valueArgs as = as) →
      Exprs.Fits (meaning D w node) strict S Oi C as ∧ Exprs.Meets (.answered (meaning D w node) T) as ∧ es.length = (valueArgs as).length
  | [], _, _, h, _, _ => by cases h; simp only [Exprs.Fits, Exprs.Meets]; exact ⟨trivial, trivial, rfl⟩
  | a :: as, _, _, h, strict, hst => by
    rw [valueArgs_cons] at hst ⊢
    simp only [Exprs.conv] at h
    simp only [Exprs.Fits, Exprs.Meets]
    split at h
    · rename_i hp; simp only [ite_eq_left hp] at hst ⊢
      have no : ¬ strict := fun h => by
        have := congrArg List.length (hst h)
        have h2 := List.length_filter_le (fun a => (partOf a).isNone) as
        simp only [valueArgs, List.length_cons] at this h2 ⊢
        omega
      obtain ⟨F, M, hl⟩ := Exprs.whole hw hN hx hO hC as h strict fun h => absurd h no
      refine ⟨⟨fun h => ?_, F⟩, ⟨?_, M⟩, hl⟩
      · rcases h with h | h
        · exact absurd h no
        · rw [h] at hp; cases hp
      · unfold partOf at hp
        split at hp
        · simp only [Expr.Meets]
        · cases hp
    · rename_i hp; simp only [ite_eq_right hp] at hst ⊢
      simp only [bind_ok] at h
      obtain ⟨⟨e, hs⟩, h1, ⟨es, hs'⟩, h2, h⟩ := h
      cases h
      obtain ⟨F, M⟩ := Expr.whole hw hN hx hO hC a h1
      obtain ⟨F', M', hl⟩ := Exprs.whole hw hN hx hO hC.nones as h2 strict fun h => (List.cons.inj (hst h)).2
      exact ⟨⟨fun _ => F, F'⟩, ⟨M, M'⟩, congrArg (· + 1) hl⟩

/-- Arguments of which none is a constant that is no value. -/
theorem Exprs.full {D : Decls} (hw : Regular D w) (hN : Silent (meaning D w node)) {S : InSight} {W : Withs} (hx : InView D T S W) {O : Outer} {Oi C : List ColId} (hO : O.Within Oi) {cur : Slots} (hC : SlotsIn cur C) :
    ∀ (as : List Expr) {es : List Core.Expr} {hs : List Hoist}, Exprs.conv D W O cur as = .ok (es, hs) → es.length = as.length →
      Exprs.Fits (meaning D w node) True S Oi C as ∧ Exprs.Meets (.answered (meaning D w node) T) as
  | [], _, _, _, _ => by simp only [Exprs.Fits, Exprs.Meets, and_self]
  | a :: as, _, _, h, hl => by
    simp only [Exprs.conv] at h
    simp only [Exprs.Fits, Exprs.Meets]
    split at h
    · rename_i hp
      have h1 := (Exprs.whole hw hN hx hO hC as h False nofun).2.2
      have h2 := List.length_filter_le (fun a => (partOf a).isNone) as
      simp only [valueArgs, List.length_cons] at h1 h2 hl
      omega
    · simp only [bind_ok] at h
      obtain ⟨⟨e, hs⟩, h1, ⟨es, hs'⟩, h2, h⟩ := h
      cases h
      obtain ⟨F, M⟩ := Expr.whole hw hN hx hO hC a h1
      obtain ⟨F', M'⟩ := Exprs.full hw hN hx hO hC.nones as h2 (by simpa using hl)
      exact ⟨⟨fun _ => F, F'⟩, M, M'⟩

theorem Computed.whole {D : Decls} (hw : Regular D w) (hN : Silent (meaning D w node)) {S : InSight} {W : Withs} (hx : InView D T S W) {O : Outer} {Oi C : List ColId} (hO : O.Within Oi) {cur : Slots} (hC : SlotsIn cur C) :
    ∀ (cs : List (Col × Expr)) {es : List Core.Expr} {hs : List Hoist}, Computed.conv D W O cur cs = .ok (es, hs) →
      Computed.Fits (meaning D w node) S Oi C cs ∧ Computed.Meets (.answered (meaning D w node) T) cs
  | [], _, _, _ => by simp only [Computed.Fits, Computed.Meets, and_self]
  | (_, a) :: as, _, _, h => by
    simp only [Computed.conv, bind_ok] at h
    obtain ⟨⟨e, hs⟩, h1, ⟨es, hs'⟩, h2, _⟩ := h
    obtain ⟨F, M⟩ := Expr.whole hw hN hx hO hC a h1
    obtain ⟨F', M'⟩ := Computed.whole hw hN hx hO hC.nones as h2
    simp only [Computed.Fits, Computed.Meets]
    exact ⟨⟨F, F'⟩, M, M'⟩

theorem Aggs.whole {D : Decls} (hw : Regular D w) (hN : Silent (meaning D w node)) {S : InSight} {W : Withs} (hx : InView D T S W) {O : Outer} {Oi C : List ColId} (hO : O.Within Oi) {cur : Slots} (hC : SlotsIn cur C) :
    ∀ (as : List (Col × Agg)) {gs : List Core.AggCall} {hs : List Hoist}, Aggs.conv D W O cur as = .ok (gs, hs) →
      Aggs.Fits (meaning D w node) S Oi C as ∧ Aggs.Meets (.answered (meaning D w node) T) as
  | [], _, _, _ => by simp only [Aggs.Fits, Aggs.Meets, and_self]
  | (c, .mk f t as d n hv is l) :: rest, _, _, h => by
    simp only [Aggs.conv, bind_ok, refuse_else] at h
    obtain ⟨m, h1, ⟨es, hs⟩, h4, h5, g, h6, ⟨gs, hs'⟩, h7, _⟩ := h
    obtain ⟨F, M⟩ := Exprs.full hw hN hx hO hC as h4 (by simpa using h5)
    obtain ⟨F', M'⟩ := Aggs.whole hw hN hx hO hC.nones rest h7
    simp only [Aggs.Fits, Aggs.Meets, Agg.Fits, Agg.Meets]
    exact ⟨⟨⟨agg_whole h1, F⟩, F'⟩, ⟨fun rows => meaning_agg h6 rows, M⟩, M'⟩

theorem Wins.whole {D : Decls} (hw : Regular D w) (hN : Silent (meaning D w node)) {S : InSight} {W : Withs} (hx : InView D T S W) {O : Outer} {Oi C : List ColId} (hO : O.Within Oi) {cur : Slots} (hC : SlotsIn cur C) {is : List OrderItem} :
    ∀ (fs : List (Col × Win)) {ess : List (List Core.Expr)} {hs : List Hoist}, Wins.conv D W O cur fs = .ok (ess, hs) → (∀ f ∈ fs, f.2.Called D is) →
      Wins.Fits (meaning D w node) is S Oi C fs ∧ Wins.Meets (.answered (meaning D w node) T) fs
  | [], _, _, _, _ => by simp only [Wins.Fits, Wins.Meets, and_self]
  | (c, .mk f t as d n fr) :: rest, _, _, h, hf => by
    simp only [Wins.conv, bind_ok, refuse_else] at h
    obtain ⟨⟨es, hs⟩, h4, h5, ⟨ess, hs'⟩, h7, _⟩ := h
    obtain ⟨F, M⟩ := Exprs.full hw hN hx hO hC as h4 (by simpa using h5)
    obtain ⟨F', M'⟩ := Wins.whole hw hN hx hO hC.nones rest h7 fun f h => hf f (.tail _ h)
    obtain ⟨h8, h9⟩ := win_whole (w := w) (node := node) (hf _ (.head _))
    simp only [Wins.Fits, Wins.Meets, Win.Meets]
    exact ⟨⟨⟨h8, F⟩, F'⟩, ⟨h9, M⟩, M'⟩

theorem Groups.whole {D : Decls} (hw : Regular D w) (hN : Silent (meaning D w node)) {S : InSight} {W : Withs} (hx : InView D T S W) {O : Outer} {Oi C : List ColId} (hO : O.Within Oi) {cur : Slots} (hC : SlotsIn cur C) :
    ∀ (gs : List WinGroup) {ess : List (List Core.Expr)} {hs : List Hoist}, Groups.conv D W O cur gs = .ok (ess, hs) → (∀ f ∈ gs.flatMap WinGroup.flat, f.2.2.2.Called D f.2.1) →
      Groups.Fits (meaning D w node) S Oi C gs ∧ Groups.Meets (.answered (meaning D w node) T) gs
  | [], _, _, _, _ => by simp only [Groups.Fits, Groups.Meets, and_self]
  | .mk p is fs :: rest, _, _, h, hf => by
    simp only [Groups.conv, bind_ok] at h
    obtain ⟨⟨ess, hs⟩, h1, ⟨ess', hs'⟩, h2, _⟩ := h
    rw [List.flatMap_cons] at hf
    obtain ⟨F, M⟩ := Wins.whole hw hN hx hO hC (is := is.getD []) fs h1 fun f h => hf _ (List.mem_append_left _ (List.mem_map.2 ⟨f, h, rfl⟩))
    obtain ⟨F', M'⟩ := Groups.whole hw hN hx hO hC.nones rest h2 fun f h => hf f (List.mem_append_right _ h)
    simp only [Groups.Fits, Groups.Meets]
    exact ⟨⟨F, F'⟩, M, M'⟩

theorem On.whole {D : Decls} (hw : Regular D w) (hN : Silent (meaning D w node)) {S : InSight} {W : Withs} (hx : InView D T S W) {O : Outer} {Oi C : List ColId} (hO : O.Within Oi) {cur : Slots} (hC : SlotsIn cur C) :
    ∀ (on : Option Expr) {e : Core.Expr} {hs : List Hoist}, On.conv D W O cur on = .ok (e, hs) → Expr.Fits? (meaning D w node) S Oi C on ∧ Expr.Meets? (.answered (meaning D w node) T) on
  | none, _, _, _ => by simp only [Expr.Fits?, Expr.Meets?, and_self]
  | some p, _, _, h => by simp only [Expr.Fits?, Expr.Meets?]; exact Expr.whole hw hN hx hO hC p h

theorem Cond.whole {D : Decls} (hw : Regular D w) (hN : Silent (meaning D w node)) {S : InSight} {W : Withs} (hx : InView D T S W) {O : Outer} {Oi C : List ColId} (hO : O.Within Oi) {cur : Slots} (hC : SlotsIn cur C) {outer : Bool} :
    ∀ (on : Option Expr) {p : Option Core.Expr}, Cond.conv D W O cur outer on = .ok p → Expr.Fits? (meaning D w node) S Oi C on ∧ Expr.Meets? (.answered (meaning D w node) T) on
  | none, _, _ => by simp only [Expr.Fits?, Expr.Meets?, and_self]
  | some p, _, h => by
    simp only [Cond.conv, bind_ok, refuse_else] at h
    obtain ⟨_, ⟨e, hs⟩, h1, _⟩ := h
    simp only [Expr.Fits?, Expr.Meets?]; exact Expr.whole hw hN hx hO hC p h1

theorem Input.whole {D : Decls} (hw : Regular D w) (hN : Silent (meaning D w node)) {S : InSight} {W : Withs} (hx : InView D T S W) {O : Outer} {Oi : List ColId} (hO : O.Within Oi) :
    ∀ (i : Option Scan) {q : Plan}, Input.conv D W O i = .ok q → (Scan.Fits? (meaning D w node) S Oi i ∧ Scan.Meets? (.answered (meaning D w node) T) i) ∧ SlotsIn (slots q.cols) (i.elim [] (·.head.ids))
  | none, _, h => by cases h; simp only [Scan.Fits?, Scan.Meets?, and_self, true_and]; exact fun c hc => by cases hc
  | some i, _, h => by
    simp only [Scan.Fits?, Scan.Meets?]
    exact ⟨Scan.whole hw hN hx hO i h, by rw [conv_cols h]; exact under_slots⟩

theorem Entries.whole {D : Decls} (hw : Regular D w) (hN : Silent (meaning D w node)) {Oi : List ColId} :
    ∀ (es : List (String × Scan)) {S : InSight} {W W' : Withs}, InView D T S W → Entries.conv D W es = .ok W' →
      Entries.Fits (meaning D w node) S Oi es ∧ Entries.Meets (.answered (meaning D w node) T) es ∧ InView D T (S.addAll es) W'
  | [], _, _, _, hx, h => by cases h; simp only [Entries.Fits, Entries.Meets, true_and]; exact hx
  | (n, s) :: es, S, W, _, hx, h => by
    simp only [Entries.conv, bind_ok] at h
    obtain ⟨p, h1, h⟩ := h
    obtain ⟨F, M⟩ := Scan.whole hw hN hx (Oi := Oi) (O := {}) nofun s h1
    have hy : InView D T { S with withs := (n, s.head.cols.length) :: S.withs } ((n, p) :: W) := ⟨hx.there, hx.known, ⟨rfl, by rw [conv_cols h1]⟩, hx.withs⟩
    obtain ⟨F', M', hx'⟩ := Entries.whole hw hN (Oi := Oi) es hy h
    simp only [Entries.Fits, Entries.Meets]
    exact ⟨⟨F, F'⟩, ⟨M, M'⟩, hx'⟩

theorem Inputs.whole {D : Decls} (hw : Regular D w) (hN : Silent (meaning D w node)) {S : InSight} {W : Withs} (hx : InView D T S W) {O : Outer} {Oi : List ColId} (hO : O.Within Oi) {n : Nat} :
    ∀ (is : List (Scan × List Col)) {qs : List Rel}, Inputs.conv D W O is = .ok qs → (∀ i ∈ is, (kept i.2).length = n) →
      Inputs.Fits (meaning D w node) n S Oi is ∧ Inputs.Meets (.answered (meaning D w node) T) is
  | [], _, _, _ => by simp only [Inputs.Fits, Inputs.Meets, and_self]
  | (s, cs) :: is, _, h, hl => by
    simp only [Inputs.conv, bind_ok, both_ok, pure_ok] at h
    obtain ⟨⟨r, qs⟩, ⟨⟨q, h1, ps, h2, h3⟩, h4⟩, h⟩ := h
    obtain ⟨F, M⟩ := Scan.whole hw hN hx hO s h1
    obtain ⟨F', M'⟩ := Inputs.whole hw hN hx hO is h4 fun i hi => hl i (.tail _ hi)
    rw [conv_cols h1] at h2
    simp only [Inputs.Fits, Inputs.Meets]
    exact ⟨⟨⟨F, places_in h2 under_slots, hl _ (.head _)⟩, F'⟩, M, M'⟩

theorem TvfArgs.whole {D : Decls} (hw : Regular D w) (hN : Silent (meaning D w node)) {S : InSight} {W : Withs} (hx : InView D T S W) {O : Outer} {Oi : List ColId} (hO : O.Within Oi) :
    ∀ (as : List TvfArg) {vs : Row} {m : Option String} {q : List (Rel × Nat)}, TvfArgs.conv D W O as = .ok (vs, m, q) →
      (Args.Fits (meaning D w node) S Oi as ∧ Args.Meets (.answered (meaning D w node) T) as) ∧ ∀ ags, Each ArgVal.Of as ags → ∃ us, meaning.Given D ags = some (vs, m, us) ∧
        Each (fun (r : Rel × Nat) (t : Table) => True ∧ ∀ ρ ∈ t, ρ.length = r.2) q us
  | [], _, _, _, h => by
    cases h; simp only [Args.Fits, Args.Meets, and_self, true_and]
    intro ags ha
    match ags, ha with
    | [], _ => exact ⟨[], rfl, trivial⟩
  | .scalar e :: as, _, _, _, h => by
    simp only [TvfArgs.conv, bind_ok, orRefuse_ok] at h
    obtain ⟨v, h1, ⟨vs, m, q⟩, h2, h⟩ := h
    cases h
    obtain ⟨⟨F, M⟩, H⟩ := TvfArgs.whole hw hN hx hO as h2
    obtain ⟨Fe, Me⟩ : e.Fits (meaning D w node) S Oi [] ∧ e.Meets (.answered (meaning D w node) T) := const_whole h1
    simp only [Args.Fits, Args.Meets]
    refine ⟨⟨⟨Fe, F⟩, Me, M⟩, fun ags ha => ?_⟩
    match ags, ha with
    | .scalar v' :: ags, ha =>
      obtain ⟨us, h3, h4⟩ := H ags ha.2
      obtain rfl : v' = v := ha.1 v h1
      exact ⟨us, by simp [meaning.Given, h3], h4⟩
    | .relation _ :: _, ha => exact ha.1.elim
    | .model .. :: _, ha => exact ha.1.elim
  | .model n k :: as, _, _, _, h => by
    simp only [TvfArgs.conv, bind_ok, refuse_else, orRefuse_ok] at h
    obtain ⟨⟨vs, m, q⟩, h2, h3, m', h4, h⟩ := h
    cases h
    obtain rfl : m = none := by simpa using h3
    obtain ⟨⟨F, M⟩, H⟩ := TvfArgs.whole hw hN hx hO as h2
    simp only [Args.Fits, Args.Meets]
    refine ⟨⟨F, M⟩, fun ags ha => ?_⟩
    match ags, ha with
    | .model n' k' :: ags, ha =>
      obtain ⟨us, h3, h5⟩ := H ags ha.2
      obtain ⟨rfl, rfl⟩ := ha.1
      exact ⟨us, by simp [meaning.Given, h3, h4], h5⟩
    | .relation _ :: _, ha => exact ha.1.elim
    | .scalar _ :: _, ha => exact ha.1.elim
  | .relation s cs :: as, _, _, _, h => by
    simp only [TvfArgs.conv, bind_ok, refuse_else] at h
    obtain ⟨_, p, h1, ps, h2, ⟨vs, m, q⟩, h3, h⟩ := h
    cases h
    obtain ⟨F, M⟩ := Scan.whole hw hN hx hO s h1
    obtain ⟨⟨F', M'⟩, H⟩ := TvfArgs.whole hw hN hx hO as h3
    have hps := Each.length (mapM_ok h2)
    rw [conv_cols h1] at h2
    simp only [Args.Fits, Args.Meets]
    refine ⟨⟨⟨⟨F, places_in h2 under_slots⟩, F'⟩, M, M'⟩, fun ags ha => ?_⟩
    match ags, ha with
    | .relation rows :: ags, ha =>
      obtain ⟨us, h4, h5⟩ := H ags ha.2
      exact ⟨rows :: us, by simp [meaning.Given, h4], ⟨trivial, fun r hr => (ha.1 r hr).trans hps⟩, h5⟩
    | .model .. :: _, ha => exact ha.1.elim
    | .scalar _ :: _, ha => exact ha.1.elim

/-- **Every part of a converted scan has a meaning.**

題名: 変換が受け付けた走査では、使うどの関数にも、どの引数の値でも結果があり、どの部分の書き方にも意味がある -/
theorem Scan.whole {D : Decls} (hw : Regular D w) (hN : Silent (meaning D w node)) {S : InSight} {W : Withs} (hx : InView D T S W) {O : Outer} {Oi : List ColId} (hO : O.Within Oi) :
    ∀ (s : Scan) {P : Plan}, s.conv D W O = .ok P → s.Fits (meaning D w node) S Oi ∧ s.Meets (.answered (meaning D w node) T)
  | .singleRow hd, _, h => by
    simp only [Scan.conv] at h
    simp only [Scan.Fits, Scan.Meets, and_true]
    split at h
    · rename_i e; simp [Head.ids, e]
    · simp at h
  | .table hd n a is, _, h => by
    simp only [Scan.conv, bind_ok, orRefuse_ok, refuse_else, bad_else] at h
    obtain ⟨lay, h1, _, h2, h3, _, ps, h4, h⟩ := h
    have hl : hd.cols.length = (hd.at is).length := by simpa using h2
    have hp := table_places (Nat.le_of_eq hl.symm) (mapM_ok h4)
    simp only [Scan.Fits, Scan.Meets]
    refine ⟨⟨(hx.known n lay h1).1, fun i hi => ?_, Nat.le_of_eq hl⟩, hx.there n lay h1⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hi
    obtain ⟨p, _, h7⟩ := Each.get hp hj
    exact (hx.known n lay h1).2 i p h7
  | .filter hd i p, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨q, h1, ⟨e, hs⟩, h2, P0, h3, _⟩ := h
    rw [conv_cols h1] at h2 h3
    obtain ⟨F, M⟩ := Scan.whole hw hN hx hO i h1
    obtain ⟨F', M'⟩ := Expr.whole hw hN hx hO under_slots p h2
    simp only [Scan.Fits, Scan.Meets]
    exact ⟨⟨⟨F, F'⟩, ids_in (pick_in h3 under_slots.nones)⟩, M, M'⟩
  | .project hd [] i, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨q, h1, P0, h3, _⟩ := h
    rw [conv_cols h1] at h3
    obtain ⟨F, M⟩ := Scan.whole hw hN hx hO i h1
    simp only [Scan.Fits, Scan.Meets, Computed.Fits, Computed.Meets]
    exact ⟨⟨⟨F, trivial⟩, by simpa [Head.ids] using ids_in (pick_in h3 under_slots)⟩, trivial, M⟩
  | .project hd (c :: cs) i, _, h => by
    simp only [Scan.conv, bind_ok, refuse_else, bad_else] at h
    obtain ⟨q, h1, ⟨es, hs⟩, h2, _, _, out, h6, _⟩ := h
    rw [conv_cols h1] at h2 h6
    obtain ⟨F, M⟩ := Scan.whole hw hN hx hO i h1
    obtain ⟨F', M'⟩ := Computed.whole hw hN hx hO under_slots (c :: cs) h2
    simp only [Scan.Fits, Scan.Meets]
    refine ⟨⟨⟨F, F'⟩, ids_in fun d hd' => ?_⟩, M', M⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hd'
    obtain ⟨e, _, he⟩ := Each.get (mapM_ok h6) hj
    unfold outExpr at he
    split at he
    · split at he
      · split at he
        · rename_i hc
          obtain ⟨a, ha, e⟩ := List.mem_map.1 (List.mem_of_getElem? hc)
          exact List.mem_append_right _ (List.mem_map.2 ⟨a, ha, by rw [e]⟩)
        · simp at he
      · simp at he
    · simp only [bind_ok] at he
      obtain ⟨i', hi, _⟩ := he
      exact List.mem_append_left _ (under_slots d (place_in hi))
  | .join hd k l r on u, _, h => by
    simp only [Scan.conv, bind_ok, both_ok, bad_else] at h
    obtain ⟨⟨p, q⟩, ⟨h1, h2⟩, j, h3, h4, ⟨c, hs⟩, h5, hj⟩ := h
    have hu : SlotsIn (slots (j.2.1.cols ++ j.2.2.cols)) (l.head.ids ++ r.head.ids) := fun c hc => by
      obtain ⟨d, hd, e⟩ := List.mem_map.1 hc
      cases e
      have e1 := conv_cols h1
      have e2 := conv_cols h2
      rcases joinOf_ok h3 with ⟨_, rfl, _⟩ | ⟨_, rfl⟩ <;> rcases List.mem_append.1 hd with hc | hc <;>
        first | exact List.mem_append_left _ (List.mem_map.2 ⟨c, e1 ▸ hc, rfl⟩) | exact List.mem_append_right _ (List.mem_map.2 ⟨c, e2 ▸ hc, rfl⟩)
    have hk : k ∈ ["INNER", "LEFT", "RIGHT", "FULL"] := by
      rcases joinOf_ok h3 with ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨h, _⟩ <;> simp [h]
    obtain ⟨F, M⟩ := Scan.whole hw hN hx hO l h1
    obtain ⟨F', M'⟩ := Scan.whole hw hN hx hO r h2
    obtain ⟨F'', M''⟩ := On.whole hw hN hx hO hu on h5
    simp only [Scan.Fits, Scan.Meets]
    refine ⟨⟨⟨F, F', F''⟩, hk, ids_in ?_⟩, M, M', M''⟩
    rcases joinPlan_ok hj with ⟨_, _, h6, _⟩ | ⟨_, _, _, _, _, h6, h7, h8, _⟩
    · exact pick_in h6 hu
    · rw [checked_pick h6 h7] at h8; exact pick_in h8 hu.nones
  | .aggregate hd i keys as, _, h => by
    simp only [Scan.conv, bind_ok, bad_else] at h
    obtain ⟨q, h1, ⟨ks, hs⟩, h2, ⟨gs, hs'⟩, h3, h4, P0, h5, _⟩ := h
    rw [conv_cols h1] at h2 h3
    obtain ⟨F, M⟩ := Scan.whole hw hN hx hO i h1
    obtain ⟨F', M'⟩ := Computed.whole hw hN hx hO under_slots keys h2
    obtain ⟨F'', M''⟩ := Aggs.whole hw hN hx hO under_slots.nones as h3
    simp only [Scan.Fits, Scan.Meets]
    exact ⟨⟨⟨F, F', F''⟩, by simpa [Function.comp_def] using ids_in (pick_in h5 under_slots)⟩, M, M', M''⟩
  | .analytic hd i gs, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨q, h1, ⟨ass, hs⟩, h2, ⟨cur, r⟩, h3, P0, h4, _⟩ := h
    rw [conv_cols h1] at h2 h3
    obtain ⟨F, M⟩ := Scan.whole hw hN hx hO i h1
    obtain ⟨h5, h6, h7⟩ := winsConv_whole h3 hO (A := i.head.ids) under_slots.nones
    obtain ⟨F', M'⟩ := Groups.whole hw hN hx hO under_slots gs h2 h7
    simp only [Scan.Fits, Scan.Meets]
    exact ⟨⟨⟨F, F', h5⟩, ids_in (pick_in h4 h6)⟩, M, M'⟩
  | .setOp hd k is, _, h => by
    simp only [Scan.conv, bind_ok, bad_else, refuse_else] at h
    obtain ⟨h1, _, _, h2, qs, h3, q, h4, h⟩ := h
    have hl : ∀ i ∈ is, (kept i.2).length = hd.cols.length := fun i hi => by
      have := h2; simp only [List.any_eq_true, not_exists, not_and] at this
      simpa using this i hi
    obtain ⟨F, M⟩ := Inputs.whole hw hN hx hO is h3 hl
    simp only [Scan.Fits, Scan.Meets]
    refine ⟨⟨F, ?_⟩, M⟩
    split at h
    · exact .inl ‹_›
    · split at h
      · exact .inr (.inl ‹_›)
      · simp at h
  | .array hd i [a] [c] off on out, _, h => by
    simp only [Scan.conv, bind_ok, bad_else] at h
    obtain ⟨q, h1, ⟨e, hs⟩, h2, h3, p, h4, P0, h5, _⟩ := h
    obtain ⟨⟨F, M⟩, hu⟩ := Input.whole hw hN hx hO i h1
    obtain ⟨F', M'⟩ := Expr.whole hw hN hx hO hu a h2
    have hu' : SlotsIn ((slots q.cols ++ hs.map fun _ => none) ++ [some c, off]) (i.elim [] (·.head.ids) ++ (List.map (·.id) [c] ++ (off.map (·.id)).toList)) := fun d hd => by
      rcases List.mem_append.1 hd with hd | hd
      · exact List.mem_append_left _ (hu.nones d hd)
      · refine List.mem_append_right _ ?_
        rcases List.mem_cons.1 hd with e | hd
        · cases e; exact .head _
        · cases List.mem_singleton.1 hd; exact .tail _ (.head _)
    obtain ⟨F'', M''⟩ := Cond.whole hw hN hx hO hu' on h4
    simp only [Scan.Fits, Scan.Meets, Exprs.Fits, Exprs.Meets, and_true]
    exact ⟨⟨⟨F, fun _ => F', F''⟩, rfl, rfl, ids_in (pick_in h5 hu')⟩, M, M', M''⟩
  | .array hd i [] _ off on out, _, h | .array hd i (_ :: _ :: _) _ off on out, _, h | .array hd i [_] [] off on out, _, h
  | .array hd i [_] (_ :: _ :: _) off on out, _, h => by simp [Scan.conv, bind_ok] at h
  | .pivot .., _, h | .unpivot .., _, h | .sample .., _, h => by simp [Scan.conv] at h
  | .grouping hd i ks as gs cs b, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨p, h2, h⟩ := h
    obtain ⟨F, M⟩ := Scan.whole hw hN hx hO b h2
    simp only [Scan.Fits, Scan.Meets]
    split at h
    · rename_i hc; exact ⟨⟨F, by rw [Head.ids, Head.ids, ← conv_cols h2, hc]; exact fun _ h => h⟩, M⟩
    · simp at h
  | .keyed hd s b, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨p, h2, h⟩ := h
    obtain ⟨F, M⟩ := Scan.whole hw hN hx hO b h2
    simp only [Scan.Fits, Scan.Meets]
    split at h
    · rename_i hc; exact ⟨⟨F, by rw [Head.ids, Head.ids, ← conv_cols h2, hc]; exact fun _ h => h⟩, M⟩
    · simp at h
  | .withs hd es q, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨W', h1, p, h2, h⟩ := h
    obtain ⟨F, M, hx'⟩ := Entries.whole hw hN (Oi := Oi) es hx h1
    obtain ⟨F', M'⟩ := Scan.whole hw hN hx' hO q h2
    simp only [Scan.Fits, Scan.Meets]
    split at h
    · rename_i hc; exact ⟨⟨⟨F, F'⟩, by rw [Head.ids, Head.ids, ← conv_cols h2, hc]; exact fun _ h => h⟩, M, M'⟩
    · simp at h
  | .withRef hd n, _, h => by
    simp only [Scan.conv, bind_ok, orRefuse_ok, bad_else] at h
    obtain ⟨p, h1, h2, h3, _⟩ := h
    simp only [Scan.Fits, Scan.Meets, and_true]
    exact ⟨_, lookup_width hx.withs h1, Nat.le_of_eq (by simpa using h3)⟩
  | .recursive hd b st, _, h => by
    obtain ⟨_, _, _, h3, ts, ps, p, qs, q, h4, h5, h6, h7, h8, _⟩ := recursive_ok h
    obtain ⟨F, M⟩ := Inputs.whole hw hN hx hO b h5 fun i hi => h3 i (List.mem_append_left _ hi)
    obtain ⟨F', M'⟩ := Inputs.whole (D := D.bind ts) (hw.bind ts) (show Silent (meaning (D.bind ts) w node) by rw [meaning_bind]; exact hN) hx.bind hO st h7 fun i hi => h3 i (List.mem_append_right _ hi)
    rw [meaning_bind] at F' M'
    simp only [Scan.Fits, Scan.Meets]
    exact ⟨⟨F, h4 ▸ F'⟩, M, M'⟩
  | .recursiveRef hd, _, h => by
    obtain ⟨lay, _, h1, _, h3, _, h4, _⟩ := recursiveRef_ok h
    simp only [Scan.Fits, Scan.Meets]
    refine ⟨⟨(hx.known _ lay h1).1, fun i hi => ?_, Nat.le_of_eq h3⟩, .inl rfl⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hi
    obtain ⟨p, _, h7⟩ := Each.get h4 hj
    exact (hx.known _ lay h1).2 i p h7
  | .tvf hd n a rs out as is sig, _, h => by
    simp only [Scan.conv, bind_ok, orRefuse_ok, refuse_else, bad_else] at h
    obtain ⟨⟨vs, m, q0⟩, h2, c, h1, _, ⟨q, wd⟩, h3, _, h4, h5, h6, r, h7, h⟩ := h
    obtain rfl : c.callee.model = m := by simpa using h6
    have hl : hd.cols.length = is.length := by simpa using h5
    obtain ⟨⟨F, M⟩, H⟩ := TvfArgs.whole hw hN hx hO as h2
    obtain ⟨us, h12, _⟩ := checked_type h
    obtain ⟨tr, h13, h14⟩ := select_type h12
    obtain ⟨tq, h15⟩ : ∃ tq, q.type? D.core O.types = some tq := by
      unfold tvfRel at h7
      split at h7
      · split at h7
        · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h7
          obtain ⟨_, h13, _⟩ := select_type (h7.2 ▸ h13)
          simp only [Rel.type?] at h13
          split at h13
          · exact ⟨_, by assumption⟩
          · cases h13
        · cases h7
      · split at h7
        · split at h7
          · cases h7; simp only [Rel.type?] at h13
            split at h13
            · exact ⟨_, by assumption⟩
            · cases h13
          · cases h7
        · cases h7
    have args : ∀ ags, Each ArgVal.Of as ags → ∃ us' rows, meaning.Given D ags = some (vs, c.callee.model, us') ∧ c.form.handed us' = some rows ∧ ∀ ρ ∈ rows, ρ.length = wd := fun ags ha => by
      obtain ⟨us', h10, h11⟩ := H ags ha
      obtain ⟨rows, h22, h21⟩ := handed_some h3 h11
      exact ⟨us', rows, h10, h22, h21⟩
    have ty := handed_type h3 (TvfArgs.types as h2) h15
    -- the call is one the contract answers, whatever the arguments that fit are
    have total : ∀ ags, Each ArgVal.Of as ags → us.length = us.length ∧ tr.length = out.length ∧ ∃ res, (meaning D w node).tvf n sig rs ags res := fun ags ha => by
      obtain ⟨us', rows, h10, h22, h21⟩ := args ags ha
      obtain ⟨h16, res, h17, _⟩ := tvf_run (node := node) hw h1 h7 h22 h15 ty h21 h13 h10
      exact ⟨rfl, h16, res, h17⟩
    have width : tr.length = out.length := by
      have : ∀ l : List TvfArg, ∃ ags, Each ArgVal.Of l ags := fun l => by
        induction l with
        | nil => exact ⟨[], trivial⟩
        | cons a l ih =>
          obtain ⟨ags, h⟩ := ih
          cases a with
          | scalar e =>
            cases hc : constOf e with
            | none => exact ⟨.scalar none :: ags, fun w h => (by rw [hc] at h; cases h), h⟩
            | some v => exact ⟨.scalar v :: ags, fun w h => by rw [hc] at h; exact Option.some.inj h, h⟩
          | relation s cs => exact ⟨.relation [] :: ags, nofun, h⟩
          | model n i => exact ⟨.model n i :: ags, ⟨rfl, rfl⟩, h⟩
      obtain ⟨ags, ha⟩ := this as
      exact (total ags ha).2.1
    simp only [Scan.Fits, Scan.Meets]
    refine ⟨⟨F, fun ags t ha ht => ?_, (h14 width).1, Nat.le_of_eq hl⟩, fun ags ha => (total ags ha).2.2, M⟩
    obtain ⟨us', rows, h10, h22, h21⟩ := args ags ha
    exact tvf_width hw h1 h7 h22 h15 ty h21 h13 h10 ht
  | .orderBy hd i is, _, h => by
    simp only [Scan.conv, bind_ok] at h
    obtain ⟨q, h1, os, h2, P0, h3, _⟩ := h
    rw [conv_cols h1] at h2 h3
    obtain ⟨F, M⟩ := Scan.whole hw hN hx hO i h1
    simp only [Scan.Fits, Scan.Meets]
    exact ⟨⟨F, orders_in h2 hO under_slots, ids_in (pick_in h3 under_slots)⟩, M⟩
  | .limit hd i c off, P, hi => by
    simp only [Scan.Fits, Scan.Meets]
    match i, hi with
    | .orderBy h' i is, h =>
      simp only [Scan.conv, bind_ok, bad_else] at h
      obtain ⟨n, h3, q, h4, os, h5, h6, p, h7, P0, h8, _⟩ := h
      rw [conv_cols h4] at h5 h7
      rw [pick_cols h7] at h8
      obtain ⟨F, M⟩ := Scan.whole hw hN hx hO i h4
      obtain ⟨h9, m, h10, -⟩ := limitSpan_run h3
      simp only [Scan.Fits, Scan.Meets]
      exact ⟨⟨⟨F, orders_in h5 hO under_slots, ids_in (pick_in h7 under_slots)⟩, ⟨_, h9⟩, ⟨m, h10⟩, ids_in (pick_in h8 under_slots)⟩, M⟩
    | .singleRow .., h | .table .., h | .filter .., h | .project .., h | .join .., h | .aggregate .., h | .grouping .., h | .keyed .., h | .pivot .., h | .unpivot .., h | .sample .., h | .analytic .., h | .setOp .., h
    | .array .., h | .withs .., h | .withRef .., h | .recursive .., h | .recursiveRef .., h | .tvf .., h | .limit .., h =>
      rw [Scan.conv.eq_def] at h
      simp only [bind_ok] at h
      obtain ⟨n, h3, h⟩ := h
      obtain ⟨h9, m, h10, -⟩ := limitSpan_run h3
      split at h
      · simp only [bind_ok] at h
        obtain ⟨r, h4, P0, h5, _⟩ := h
        obtain ⟨F, M, hu⟩ := Scan.sorted_whole hw hN hx hO _ h4
        exact ⟨⟨F, ⟨_, h9⟩, ⟨m, h10⟩, ids_in (pick_in h5 hu)⟩, M⟩
      simp only [bind_ok] at h
      obtain ⟨q, h4, P0, h5, _⟩ := h
      obtain ⟨F, M⟩ := Scan.whole hw hN hx hO _ h4
      rw [conv_cols h4] at h5
      exact ⟨⟨F, ⟨_, h9⟩, ⟨m, h10⟩, ids_in (pick_in h5 under_slots)⟩, M⟩

theorem Scan.sorted_whole {D : Decls} (hw : Regular D w) (hN : Silent (meaning D w node)) {S : InSight} {W : Withs} (hx : InView D T S W) {O : Outer} {Oi : List ColId} (hO : O.Within Oi) :
    ∀ (s : Scan) {P : OrderedPlan}, s.sorted D W O = .ok P → s.Fits (meaning D w node) S Oi ∧ s.Meets (.answered (meaning D w node) T) ∧ SlotsIn P.cur s.head.ids
  | .orderBy hd i is, _, h => by
    have hc := sorted_order_in h
    obtain ⟨hh, q, h1, os, h2, rfl⟩ := sorted_order_ok h
    rw [conv_cols h1] at h2
    obtain ⟨F, M⟩ := Scan.whole hw hN hx hO i h1
    simp only [Scan.Fits, Scan.Meets]
    exact ⟨⟨F, orders_in h2 hO under_slots, ids_in fun c h => under_slots c (hc c h)⟩, M, shown_under⟩
  | .limit hd i c off, _, h => by
    have hc := sorted_limit_in h
    obtain ⟨hh, n, r, h1, h2, rfl⟩ := sorted_limit_ok h
    obtain ⟨F, M, hu⟩ := Scan.sorted_whole hw hN hx hO i h2
    obtain ⟨h9, m, h10, -⟩ := limitSpan_run h1
    simp only [Scan.Fits, Scan.Meets]
    exact ⟨⟨F, ⟨_, h9⟩, ⟨m, h10⟩, ids_in fun c h => hu c (hc r h2 c h)⟩, M, shown_under⟩
  | .project hd cs i, _, h => by
    have hc := sorted_project_in h
    obtain ⟨hh, r, es, hs, h1, h2, h5, h6, rfl⟩ := sorted_project_ok h
    obtain ⟨F, M, hu⟩ := Scan.sorted_whole hw hN hx hO i h1
    obtain ⟨F', M'⟩ := Computed.whole hw hN hx hO hu cs h2
    simp only [Scan.Fits, Scan.Meets]
    refine ⟨⟨⟨F, F'⟩, ids_in fun c h => ?_⟩, ⟨M', M⟩, shown_under⟩
    rcases List.mem_append.1 (hc r h1 c h) with h | h
    · exact List.mem_append_left _ (hu c h)
    · exact List.mem_append_right _ (by simpa [Function.comp_def] using under_slots c h)
  | .singleRow .., _, h | .table .., _, h | .filter .., _, h | .join .., _, h | .aggregate .., _, h | .grouping .., _, h | .keyed .., _, h | .analytic .., _, h | .setOp .., _, h
  | .array .., _, h | .withs .., _, h | .withRef .., _, h | .recursive .., _, h | .recursiveRef .., _, h | .tvf .., _, h => by simp [Scan.sorted] at h

end

/-! ## Statements -/

/-- 意味: 宣言 `D` にあるどのテーブルにも内容かエラーがあり、**どの**内容でも、宣言が値の意味を持つとする列の値が、どの行にもあること。 -/
def TablesFull (D : Decls) (T : Tables) : Prop :=
  ∀ n l, D.tables n = some l → (∃ r, T n r) ∧ ∀ t, T n (.ok t) → ∀ r ∈ t, ∀ i p, l.pos[i]? = some (some p) → ∃ v, r i = some v

theorem InView.of (h : TablesFull D T) : InView D T (.of T) [] where
  there n l hn := .inr (h n l hn).1
  known n l hn := ⟨(h n l hn).1, fun i p hp t ht r hr => (h n l hn).2 t ht r hr i p hp⟩
  withs := trivial

/-- **Every part of a query the conversion accepts has a meaning**, so `Stmt.outcome` speaks of it and of each of its parts: no outcome is missing beside others. It is said of the statement as the conversion writes it before it reads it (`Stmt.plain`), which permits exactly the outcomes of the statement that was read
(`Stmt.plain_ev`).

題名: 変換が受け付けた問い合わせ文では、使うどの関数にも、どの引数の値でも結果があり、どの部分の書き方にも意味がある

変数:
* `D` — テーブルと外部の処理の宣言
* `w` — 契約に従う世界
* `node` — 文を実行するノード
* `T` — 読めるテーブルの内容
* `s` — 解析器の答えから読んだ問い合わせ文
* `r` — 変換の結果 -/
theorem Stmt.whole (hw : Regular D w) (hN : Silent (meaning D w node)) (hT : TablesFull D T) {s : Stmt} {r : List (String × Core.SqlType) × Rel} (h : s.conv D = .ok r) :
    (s.plain D.externs).scan.Meets (.answered (meaning D w node) T) ∧ (s.plain D.externs).Fits (meaning D w node) T ∧
      ∀ res, Stmt.Ev (meaning D w node) T s res ↔ Stmt.Ev (meaning D w node) T (s.plain D.externs) res := by
  replace h := Stmt.conv_ok h
  refine ⟨?_, ?_, fun res => Stmt.plain_ev⟩ <;> generalize s.plain D.externs = s at h ⊢ <;> simp only [Stmt.convPlain, bind_ok] at h <;> obtain ⟨P, h1, ts, h2, ps, h3, _⟩ := h
  · exact (Scan.whole hw hN (InView.of hT) (O := {}) (Oi := []) nofun s.scan h1).2
  · refine ⟨(Scan.whole hw hN (InView.of hT) (O := {}) nofun s.scan h1).1, fun c hc => ?_⟩
    rw [conv_cols h1] at h3
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
    obtain ⟨_, _, h4⟩ := Each.get (mapM_ok h3) hj
    exact under_slots _ (place_in h4)

end Flowtract.GoogleSql.Tree
