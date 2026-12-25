import Flowtract.GoogleSql.Tree.RealJoin
import Flowtract.GoogleSql.Tree.SimRec

/-!
# Flowtract.GoogleSql.Tree.RealRec — WITH RECURSIVE on the way back: what the plan gives, the tree gives

The two sides may hold the rows of an iteration in different orders.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Row Err Res Value Table Each Rel OkOn Contract)

variable {D : Decls} {w : World} {G : Core.Reading} {node : String} {M : Meaning} {x : Ctx} {O : Outer} {ts : List Core.SqlType}

theorem CtxReal.bind {W : Withs} (hx : CtxReal D w G node W x) (hW : ∀ e ∈ W, Core.workName ∉ e.2.rel.tables) {rows rows' : Table}
    (hp : rows'.Perm rows) (hl : ∀ v ∈ rows', v.length = ts.length) : CtxReal (D.bind ts) w (G.bind rows) node W (x.bind rows') := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨fun n l hn ρo u hr => ?_, ?_⟩
  · by_cases e : n = Core.workName
    · subst e
      rw [bind_work] at hn; cases hn
      simp only [Core.Reading.bind, ↓reduceIte] at hr
      exact ⟨_, rows', hp.trans hr, by simp only [Ctx.bind, Ctx.tables, ↓reduceIte], work_rows rfl hl⟩
    · rw [bind_tables e] at hn
      simp only [Core.Reading.bind, ite_eq_right e] at hr
      obtain ⟨t, u', h3, h4, h5⟩ := h1 n l hn ρo u hr
      exact ⟨t, u', h3, by simp only [Ctx.bind, Ctx.tables, ite_eq_right e]; exact h4, h5⟩
  · refine Each.mono_mem (l := W) (fun e he c h => ⟨h.1, h.2.1, fun o ρo t hO hr => ?_⟩) h2
    have ha : ∀ n ∈ e.2.rel.tables, (G.bind rows).GivesAt G n := fun n hn o t => by
      simp only [Core.Reading.bind, ite_eq_right fun h : n = Core.workName => hW e he (h ▸ hn)]
    rw [meaning_bind]
    exact h.2.2 o ρo t hO ((Core.Rel.runs_alike _ (G := G.bind rows) (G' := G) rfl ha ρo t).1 hr)

/-- What an iteration of the plan gives, an iteration of the tree gives, in some order. -/
def StepReal (M : Meaning) (x : Ctx) (w : World) (G : Core.Reading) (node : String) (o : Asn) (ρo : Row) (n : Nat) (st : List (Scan × List Col)) (q : Rel) : Prop :=
  ∀ new new' : Table, new'.Perm new → (∀ v ∈ new', v.length = n) → ∀ u, q.Runs w (G.bind new) node ρo u →
    ∃ vs : Table, vs.Perm u ∧ Inputs.Ev M (x.bind new') o st (.ok vs) ∧ ∀ v ∈ vs, v.length = n

theorem ne_nil_perm {α : Type} {l l' : List α} (h : l'.Perm l) (hn : l ≠ []) : l' ≠ [] := fun e => hn (by subst e; exact h.symm.eq_nil)

theorem rounds_real {q : Rel} {st : List (Scan × List Col)} {o : Asn} {ρo : Row} {n : Nat} (hs : StepReal M x w G node o ρo n st q) {f : Nat} {seen new r : Table}
    (h : Core.Den.Loop false (fun x y => q.Runs w (G.bind x) node ρo y) f seen new r) : ∀ {seen' new' : Table}, seen'.Perm seen → new'.Perm new →
      (∀ v ∈ seen', v.length = n) → (∀ v ∈ new', v.length = n) → ∃ r' : Table, r'.Perm r ∧ Rounds.Ev M x o st f seen' new' (.ok r') ∧ ∀ v ∈ r', v.length = n := by
  induction h with
  | done =>
    intro seen' new' h1 h2 h3 _
    cases h2.eq_nil
    exact ⟨_, h1, .done, h3⟩
  | next hn hu _ ih =>
    intro seen' new' h1 h2 h3 h4
    obtain ⟨vs, h5, h6, h7⟩ := hs _ _ h2 h4 _ hu
    obtain ⟨r', h8, h9, h10⟩ := ih (h1.append h5) h5 (fun v hv => (List.mem_append.1 hv).elim (h3 v) (h7 v)) h7
    exact ⟨r', h8, .next (ne_nil_perm h2 hn) h6 h9, h10⟩

/-- The terms of a recursion, read for their rows only. -/
theorem inputs_real {is : List (Scan × List Col)} {qs : List Rel} {q : Rel} {n : Nat} {o : Asn} {ρo : Row} {t : Table} (hi : IReal M x w G node O is qs)
    (hq : unionAll qs = .ok q) (hl : ∀ i ∈ is, (kept i.2).length = n) (hO : Sees O o ρo) (hr : q.Runs w G node ρo t) :
    ∃ vs : Table, vs.Perm t ∧ Inputs.Ev M x o is (.ok vs) ∧ ∀ v ∈ vs, v.length = n := by
  obtain ⟨us, h3, h4⟩ := unionAll_runs hq hr
  obtain ⟨vs, h5, h6, h7⟩ := hi hO h3
  exact ⟨vs, h5.trans h4, h6, fun v hv => by obtain ⟨i, hi, e⟩ := h7 v hv; rw [e, hl i hi]⟩

theorem recursive_real {h : Head} {b st : List (Scan × List Col)} {ps qs : List Rel} {p q : Rel} {P : Plan} (hd : distinctIds h.cols = true)
    (hb : IReal M x w G node O b ps)
    (hs : ∀ rows rows' : Table, rows'.Perm rows → (∀ v ∈ rows', v.length = ts.length) → IReal M (x.bind rows') w (G.bind rows) node O st qs)
    (hp : unionAll ps = .ok p) (hq : unionAll qs = .ok q) (hl : ∀ i ∈ b ++ st, (kept i.2).length = h.cols.length) (ht : ts.length = h.cols.length)
    (h2 : checked D O ⟨.recur false p q, h.cols⟩ = .ok P) : RSSim M x w G node O (.recursive h b st) P :=
  plain_real h2 hd fun {o ρo t} hO hr => by
    obtain ⟨u, h3, v, h4, h5⟩ := hr
    obtain ⟨vs, h6, h7, h8⟩ := inputs_real hb hp (fun i hi => hl i (List.mem_append_left _ hi)) hO h3
    have step : StepReal M x w G node o ρo h.cols.length st q := fun new new' hn hln u hu =>
      inputs_real (hs new new' hn (ht ▸ hln)) hq (fun i hi => hl i (List.mem_append_right _ hi)) hO hu
    obtain ⟨r, h9, h10, h11⟩ := rounds_real step h4 h6 h6 h8 h8
    exact ⟨fun v hv => h11 v ((h9.trans h5).mem_iff.2 hv), .recursive h7 h10 ((h9.trans h5).symm.map _)⟩

theorem ref_real {h : Head} {lay : Layout} {ps : List Nat} {P : Plan} (hT : TablesReal D x.tables G) (hl : D.tables Core.workName = some lay)
    (hn : distinctIds h.cols = true) (hlen : h.cols.length = (h.at (List.range h.all.length)).length)
    (hp : Each (fun i p => lay.pos[i]? = some (some p)) (h.at (List.range h.all.length)) ps)
    (h2 : checked D O ⟨if ps = List.range lay.types.length then .scan Core.workName else .project (ps.map .col) (.scan Core.workName), h.cols⟩ = .ok P) :
    RSSim M x w G node O (.recursiveRef h) P := fun o ρo t hO hr => by
  obtain ⟨l, t', h3, h4, h5⟩ := table_real (a := "") hT hl hlen hn hp rfl h2 o ρo t hO hr
  exact ⟨l, t', h3, .recursiveRef h4, h5⟩

end Flowtract.GoogleSql.Tree
