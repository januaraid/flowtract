import Flowtract.GoogleSql.Core.WrittenRun
import Flowtract.GoogleSql.Core.Cause

/-!
# Flowtract.GoogleSql.Core.Proper — a typed plan meets errors of the SQL only

The model has three kinds of error that no SQL raises: an unknown column, an unknown table, values of the wrong types
(`Err.ofPlan`). They exist because a plan is data and need not be well formed. `Closure.run_proper`: for a closure whose
queries have types, tables of the declared types and answers the contracts permit, **no run meets one of them**, whatever the
engine chooses. So no goal fails, and no search for a counterexample ends, because of a fault of the plan.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: どのエラーも、SQL の処理が起こす種類であること。実行計画の不備を表すものが無い。 -/
def Proper (errs : List Err) : Prop := ∀ e ∈ errs, e.ofPlan = false

theorem Proper.nil : Proper [] := nofun
theorem Proper.append {a b : List Err} (ha : Proper a) (hb : Proper b) : Proper (a ++ b) := fun e he =>
  (List.mem_append.1 he).elim (ha e) (hb e)
theorem Proper.flatMap {α : Type} {l : List α} {f : α → List Err} (h : ∀ x ∈ l, Proper (f x)) : Proper (l.flatMap f) :=
  fun e he => let ⟨x, hx, h'⟩ := List.mem_flatMap.1 he; h x hx e h'
theorem Proper.one {e : Err} (h : e.ofPlan = false) : Proper [e] := fun x hx => by rw [List.mem_singleton.1 hx]; exact h

theorem Proper.ofRes {errs : List Err} {ok : Bool} {r : Except Err Value} (h : Proper errs)
    (hr : ∀ e, r = .error e → e.ofPlan = false) : Proper (EDen.ofRes errs ok r).errs := by
  unfold EDen.ofRes
  split
  · split
    · exact h
    · exact h.append (.one (hr _ rfl))
  · exact h

/-! ## Functions and expressions -/

/-- A function fails on arguments of a signature only with an error of the SQL. -/
theorem Fn.app_proper (env : Env) (f : Fn) {vs : List Value} {ts : List SqlType} {u : SqlType} {e : Err}
    (hs : f.sig ts = some u) (ht : Row.Typed vs ts) (h : f.app env vs = .error e) : e.ofPlan = false := by
  by_cases hf : f.total = true
  · obtain ⟨v, hv⟩ := f.app_total env hs ht hf
    rw [hv] at h; cases h
  · unfold Fn.sig at hs
    split at hs
    all_goals first
      | exact Family.proper hs ht h
      | (have := (builtin_sound (env := env) hs ht).2
         simp only [Fn.app] at h
         rwa [h] at this)
      | (exact absurd rfl hf)
      | (cases hs; done)
      | skip
    all_goals first
      | (obtain ⟨a, b, rfl, ha, hb⟩ := typed_two ht
         rcases ha.cases with rfl | ⟨x, rfl, hx⟩ <;> rcases hb.cases with rfl | ⟨y, rfl, hy⟩
         · cases h
         · cases h
         · cases h
         · cases x <;> simp only [Datum.HasType] at hx <;> cases y <;> simp only [Datum.HasType] at hy <;>
             simp only [Fn.app, arith, intOp, strict2] at h <;> (repeat' split at h) <;>
             first
               | exact int64?_err h
               | exact float?_err h
               | exact date?_err h
               | (cases h; rfl)
               | cases h)
      | (obtain ⟨a, rfl, ha⟩ := typed_one ht
         rcases ha.cases with rfl | ⟨x, rfl, hx⟩
         · cases h
         · cases x <;> simp only [Datum.HasType] at hx <;>
             first
               | exact int64?_err h
               | exact size?_err h
               | cases h)

mutual
theorem Expr.eval_proper (env : Env) {os ts : List SqlType} {o c : Cells} (ho : CellsTyped o os) (hc : CellsTyped c ts) :
    ∀ (e : Expr) {t : SqlType}, e.type? os ts = some t → Proper (e.eval env o c).errs
  | .col i, t, h => by
    obtain ⟨x, hx, -⟩ := hc.get h
    unfold Expr.eval cellAt; rw [hx]
    cases x <;> exact .nil
  | .outer i, t, h => by
    obtain ⟨x, hx, -⟩ := ho.get h
    unfold Expr.eval cellAt; rw [hx]
    cases x <;> exact .nil
  | .lit u v, t, h => .nil
  | .call f as, t, h => by
    simp only [Expr.type?, Option.bind_eq_some_iff] at h
    obtain ⟨us, hu, hf⟩ := h
    unfold Expr.eval
    exact .ofRes (.flatMap (Expr.evalList_proper env ho hc as hu)) fun e he =>
      f.app_proper env hf (Expr.evalList_typed env ho hc as hu) he
  | .safe f as, t, h => by
    simp only [Expr.type?, Option.bind_eq_some_iff] at h
    obtain ⟨us, hu, hf⟩ := h
    unfold Expr.eval
    refine .ofRes (.flatMap (Expr.evalList_proper env ho hc as hu)) fun e he => ?_
    dsimp only at he
    split at he
    · cases he; rfl
    · cases he
  | .conn b es, t, h => by
    simp only [Expr.type?] at h
    split at h
    · rename_i us hu
      split at h <;> cases h
      rename_i hall
      unfold Expr.eval
      rw [EDen.conn_errs]
      refine .flatMap fun d hd => (Expr.evalList_proper env ho hc es hu d hd).append ?_
      rw [Expr.allBool env ho hc es hu (by simpa using hall) d hd]
      exact .nil
    · cases h
  | .ite q a b, t, h => by
    simp only [Expr.type?] at h
    split at h
    · rename_i hq ha hb
      split at h <;> cases h
      rename_i he; subst he
      have hq' := (q.eval_typed env ho hc hq).boolish
      have hq := q.eval_proper env ho hc hq
      have ha := a.eval_proper env ho hc ha
      have hb := b.eval_proper env ho hc hb
      unfold Expr.eval EDen.ite
      simp only [hq', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      repeat' split
      · exact hq
      · exact hq.append ha
      · exact hq.append hb
    · cases h
  | .ifNull a b, t, h => by
    simp only [Expr.type?] at h
    split at h
    · rename_i ha hb
      have ha := a.eval_proper env ho hc ha
      have hb := b.eval_proper env ho hc hb
      unfold Expr.eval EDen.ifNull
      repeat' split
      · exact ha
      · exact ha.append hb
      · exact ha
    · cases h
theorem Expr.evalList_proper (env : Env) {os ts : List SqlType} {o c : Cells} (ho : CellsTyped o os)
    (hc : CellsTyped c ts) : ∀ (es : List Expr) {us : List SqlType}, Expr.types? os ts es = some us →
    ∀ d ∈ Expr.evalList env o c es, Proper d.errs
  | [], us, h, d, hd => by simp [Expr.evalList] at hd
  | e :: es, us, h, d, hd => by
    simp only [Expr.types?] at h
    split at h
    · rename_i he hes
      simp only [Expr.evalList, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact e.eval_proper env ho hc he
      · exact Expr.evalList_proper env ho hc es hes d hd
    · cases h
end

section
variable {D : Decls} {w : World} {db : Database}

theorem exprs_proper {env : Env} {os ts us : List SqlType} {o : Cells} (ho : CellsTyped o os) {es : List Expr}
    (he : Expr.types? os ts es = some us) {cs : List Cells} (hc : ∀ c ∈ cs, CellsTyped c ts) :
    Proper (errsOn (exprsOf env o es) cs) := by
  refine .flatMap fun c hm => .flatMap fun f hf => ?_
  obtain ⟨e, hem, rfl⟩ := List.mem_map.1 hf
  refine Expr.evalList_proper env ho (hc c hm) es he _ ?_
  rw [Expr.evalList_eq]
  exact List.mem_map_of_mem hem

/-! ## Aggregates, window functions and external calls -/

theorem oneValue_proper {o : Except Err Table} (h : ∀ u, o = .ok u → ∃ v, u = [[v]]) : Proper (oneValue o).errs := by
  cases o with
  | error e => exact .one rfl
  | ok u => obtain ⟨v, rfl⟩ := h u rfl; exact .nil

theorem extErrs_proper (r : Except Err Table) : Proper (Den.extErrs r) := by
  cases r
  · exact .one rfl
  · exact .nil

/-- One row of one value. -/
theorem shape_one {u : Table} {t : SqlType} (h1 : ∀ r ∈ u, r.Typed [t]) (h2 : u.length = 1) : ∃ v, u = [[v]] := by
  match u, h1, h2 with
  | [x], h1, _ => obtain ⟨v, rfl, -⟩ := typed_one (h1 x List.mem_cons_self); exact ⟨v, rfl⟩

theorem size_proper (k : SizeKind) (n : Nat) : Proper (sizeDen k n).errs := by
  unfold sizeDen; split
  · exact .nil
  · exact .one rfl

theorem AggFn.run_proper (hw : w.Conforms D.contracts) {a : AggFn} {ts : List SqlType} {t : SqlType} (ha : a.type? D ts = some t)
    (s : Site) (ord : Shuffle Row) {rows : List Row} (h : ∀ r ∈ rows, r.Typed ts) : Proper (a.run w s ord rows).errs := by
  induction a generalizing ts ord rows
  case of m a ih =>
    simp only [AggFn.type?] at ha
    split at ha
    · rename_i hm
      simp only [AggFn.run, hm.2, Bool.false_eq_true, ↓reduceIte]
      have ht : ∀ r ∈ a.given m (ord.free []) (ord.run rows), r.Typed ts := fun r hr => h r ((ord.perm rows).mem_iff.1 (AggFn.given_mem hr))
      exact .append (ih ha _ (AggMods.apply_typed ht)) (.flatMap fun g hg => ih ha _ (AggMods.tried_typed ht hg))
    · cases ha
  case lib f =>
    simp only [AggFn.type?] at ha
    exact f.ok.proper ha fun r hr => h r ((ord.perm rows).mem_iff.1 hr)
  case ext f consts =>
    simp only [AggFn.type?] at ha
    split at ha
    · rename_i c hc
      split at ha
      · split at ha
        · rename_i ps r hform
          split at ha <;> cases ha
          rename_i hp; subst hp
          have := D.answer hw hc s ⟨consts, ord.run rows⟩ ⟨‹consts.Typed c.consts›, by rw [hform]; exact fun r hr => h r ((ord.perm rows).mem_iff.1 hr), by simp [hform, Form.oneRow]⟩
          refine oneValue_proper fun u hu => ?_
          rw [hu] at this
          have hs := this.1
          simp only [Contract.Shape, hform, Form.output] at hs
          exact shape_one hs.1 hs.2
        · cases ha
      · cases ha
    · cases ha
  case sum =>
    simp only [AggFn.type?] at ha
    split at ha <;> cases ha
    rename_i hts; subst hts
    have hint : ((nonNull (firstCol rows)).any (!·.isInt)) = false := by
      rw [List.any_eq_false]
      intro v hv
      obtain ⟨hv, hn⟩ := List.mem_filter.1 hv
      rcases (firstCol_typed h v hv).cases with rfl | ⟨d, rfl, hd⟩
      · cases hn
      · cases d <;> simp only [Datum.HasType] at hd <;> simp [Value.isInt]
    simp only [AggFn.run, sumDen, hint, Bool.false_eq_true, ↓reduceIte]
    split
    · exact .nil
    · dsimp only; split
      · exact .nil
      · exact .one rfl
  case arrayAgg | arrayAggBy =>
    simp only [AggFn.run]
    split
    · exact .nil
    · split
      · exact .nil
      · exact .one rfl
  all_goals first
    | exact size_proper _ _
    | exact .nil

theorem WinFn.run_proper (hw : w.Conforms D.contracts) {f : WinFn} {ts : List SqlType} {t : SqlType} (hf : f.type? D ts = some t)
    (s : Site) (ord : Shuffle Row) {rows : List Row} (h : ∀ r ∈ rows, r.Typed ts) {i : Nat}
    (hi : i < rows.length) : Proper (f.run w s ord rows i).errs := by
  cases f with
  | rowNumber => exact size_proper _ _
  | lag => exact .nil
  | lead => exact .nil
  | sumRows =>
    exact AggFn.run_proper hw (a := .sum) (ts := ts) (t := t) hf s ord (rows := rows.take (i + 1)) (fun r hr => h r (List.mem_of_mem_take hr))
  | whole a => exact AggFn.run_proper hw hf s _ h
  | frame a args fr dirs => exact AggFn.run_proper hw (WinFn.frame_type hf).2.2 s _ (frameOf_typed h)
  | pos f args fr dirs =>
    intro x hx
    rcases PosFn.run_errs hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  | ext f consts =>
    simp only [WinFn.type?] at hf
    split at hf
    · rename_i c hc
      split at hf
      · split at hf
        · rename_i ps r hform
          split at hf <;> cases hf
          rename_i hp; subst hp
          have := D.answer hw hc s ⟨consts, rows⟩ ⟨‹consts.Typed c.consts›, by rw [hform]; exact h, by simp [hform, Form.oneRow]⟩
          show Proper (EDen.errs (match w.ext s f ⟨consts, rows⟩ with
            | .ok t => match t[i]? with
              | some [v] => .pure v
              | _ => ⟨none, false, [.typeMismatch]⟩
            | .error _ => ⟨none, false, [.external]⟩))
          cases hu : w.ext s f ⟨consts, rows⟩ with
          | error e => exact .one rfl
          | ok u =>
            rw [hu] at this
            have hs := this.1
            simp only [Contract.Shape, hform, Form.output] at hs
            obtain ⟨h1, h2⟩ := hs
            have hlt : i < u.length := by rw [h2]; exact hi
            obtain ⟨v, hv, -⟩ := typed_one (h1 _ (List.getElem_mem hlt))
            simp only [List.getElem?_eq_getElem hlt, hv]
            exact .nil
        · cases hf
      · cases hf
    · cases hf

/-! ## Queries -/

theorem Den.append_proper {one : Nat → Cells → EDen} {more : Nat → Cells → List Cell} {part : Nat → Part}
    {place : Nat → Nat} {d : Den} (hd : Proper d.errs) (h1 : ∀ i, ∀ c ∈ d.reach, Proper (one i c).errs) :
    Proper (append one more part place d).errs := by
  simp only [append, settle_errs]
  exact (hd.append (.flatMap fun x hx => h1 _ _ (rows_reach (List.fst_mem_of_mem_zipIdx hx)))).append
    (.flatMap fun x hx => h1 _ _ (settle_reach_mem (List.fst_mem_of_mem_zipIdx hx)))

theorem Den.subVal_proper {k : SubKind} {d : Den} (h : Proper d.errs) : Proper (subVal k d).errs := by
  unfold subVal
  split
  · exact h
  · cases k
    · exact h
    · dsimp only; split
      · exact h
      · exact h
      · exact h.append (.one rfl)

/-- `Rel.den_proper` for tables of which the rows are typed only, such as the working table of a recursion. -/
theorem Rel.den_proper_given {D : Decls} {w : World} {db : Database} (hw : w.Conforms D.contracts) (hdb : D.Given db) : ∀ (q : Rel) {os ts : List SqlType},
    q.type? D os = some ts → ∀ (ch : Choice) (s : Site) {o : Cells}, CellsTyped o os → Proper (q.den w db ch s o).errs
  | .scan n, os, ts, h, ch, s, o, ho => by
    obtain ⟨t, ht, -⟩ := hdb n ts h
    unfold Rel.den; rw [ht]; exact .nil
  | .values us rows, os, ts, h, ch, s, o, ho => .nil
  | .filter p q, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h
    · rename_i us hq
      split at h <;> cases h
      rename_i hp
      simp only [Rel.den, Den.filter, Den.settle_errs]
      exact (q.den_proper_given hw hdb hq _ _ ho).append
        (exprs_proper ho (es := [p]) (us := [.bool]) (by simp [Expr.types?, hp]) (q.den_given hw hdb hq _ _ ho))
    · cases h
  | .project es q, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      simp only [Rel.den, Den.project, Den.settle_errs]
      exact (q.den_proper_given hw hdb hq _ _ ho).append (exprs_proper ho h (q.den_given hw hdb hq _ _ ho))
    · cases h
  | .join k wl wr on l r, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hl hr'
      split at h <;> cases h
      rename_i hc
      obtain ⟨rfl, rfl, hon⟩ := hc
      simp only [Rel.den, Den.join]
      exact ((l.den_proper_given hw hdb hl _ _ ho).append (r.den_proper_given hw hdb hr' _ _ ho)).append
        (exprs_proper ho (es := [on]) (us := [.bool]) (by simp [Expr.types?, hon])
          (Den.onCells_typed (l.den_given hw hdb hl _ _ ho) (r.den_given hw hdb hr' _ _ ho)))
    · cases h
  | .agg keys aggs q, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h
    · rename_i us hq
      split at h
      · rename_i ks as hk ha
        obtain ⟨⟨vs, hv⟩, hall⟩ := aggTypes?_args ha
        have ht := q.den_given hw hdb hq (ch.kid 0) (s.at 0) ho
        simp only [Rel.den, Den.agg, Den.settle_errs, aggSpec_args]
        refine (((q.den_proper_given hw hdb hq _ _ ho).append ?_).append (.flatMap fun x hx => .flatMap fun d hd => ?_)).append
          (.flatMap fun x hx => .flatMap fun d hd => ?_)
        · rw [← exprsOf_append]; exact exprs_proper ho (Expr.types?_append hk hv) ht
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          have hy := List.fst_mem_of_mem_zipIdx hy
          obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hd
          obtain ⟨a, ha', rfl⟩ := List.mem_map.1 hz'
          have hz := List.fst_mem_of_mem_zipIdx ha'
          obtain ⟨as', t, has, hat⟩ := hall _ hz
          split at hy
          · rename_i hok
            rw [Den.settle_ok, Bool.and_eq_true] at hok
            rw [hok.1, Den.settle_true] at hy
            have hsub : y.1.2.Sublist (q.den w db (ch.kid 0) (s.at 0) o).rows := by
              unfold Den.keptGroups at hy
              split at hy
              · rw [List.mem_singleton.1 hy]; exact List.Sublist.refl _
              · exact Den.groups_sublist hy
            refine AggFn.run_proper hw hat _ _ fun r hr => ?_
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
            exact rowOf_typed ho (ht.rows x (hsub.subset hx)) has
          · cases hy
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          have hy := List.fst_mem_of_mem_zipIdx hy
          obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hd
          obtain ⟨a, ha', rfl⟩ := List.mem_map.1 hz'
          have hz := List.fst_mem_of_mem_zipIdx ha'
          obtain ⟨as', t, has, hat⟩ := hall _ hz
          show Proper (Den.onCellRows _ _ _).errs
          unfold Den.onCellRows
          split
          · rename_i rows hrows
            refine AggFn.run_proper hw hat _ _ (fullRows_typed (fun c hc => ?_) hrows)
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
            exact cellsOf_typed ho (ht x (Den.settle_late_mem ((Den.groups_sublist hy).subset hx))) has
          · exact .nil
      · cases h
    · cases h
  | .window part order f args q, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h
      · rename_i ks us t hk hu hf
        obtain ⟨as, has, hat⟩ := Option.bind_eq_some_iff.1 hf
        have ht := q.den_given hw hdb hq (ch.kid 0) (s.at 0) ho
        simp only [Rel.den, Den.window, Den.settle_errs]
        refine (((q.den_proper_given hw hdb hq _ _ ho).append ?_).append (.flatMap fun x hx => ?_)).append (.flatMap fun x hx => ?_)
        · rw [← exprsOf_append, ← exprsOf_append]
          exact exprs_proper ho (Expr.types?_append (Expr.types?_append hk hu) has) ht
        · obtain ⟨j, k, g, i, hg, hi, hv⟩ := Den.mem_windowOf hx
          rw [hv]
          rw [Den.settle_rows] at hg
          split at hg
          · refine WinFn.run_proper hw hat _ _ (fun r hr => ?_) (by simpa using (List.getElem?_eq_some_iff.1 hi).1)
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
            exact rowOf_typed ho (ht.rows x (Den.sorted_group hg x hx)) has
          · cases hg
        · obtain ⟨j, k, g, i, hg, hi, hv⟩ := Den.mem_windowOf hx
          rw [hv]
          unfold Den.onCellRows
          split
          · rename_i rows hrows
            refine WinFn.run_proper hw hat _ _ (fullRows_typed (fun c hc => ?_) hrows)
              (by rw [fullRows_length hrows, List.length_map]; exact (List.getElem?_eq_some_iff.1 hi).1)
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
            exact cellsOf_typed ho (ht x (Den.settle_late_mem (Den.sorted_group hg x hx))) has
          · exact .nil
      · cases h
    · cases h
  | .unnest e outer q, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h <;> cases h
      rename_i he
      simp only [Rel.den, Den.unnest, Den.settle_errs]
      exact (q.den_proper_given hw hdb hq _ _ ho).append
        (exprs_proper ho (es := [e]) (us := [_]) (by simp [Expr.types?, he]; rfl) (q.den_given hw hdb hq _ _ ho))
    · cases h
  | .union l r, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hl hr'
      split at h <;> cases h
      rename_i he; subst he
      exact (l.den_proper_given hw hdb hl _ _ ho).append (r.den_proper_given hw hdb hr' _ _ ho)
    · cases h
  | .distinct q, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq; exact q.den_proper_given hw hdb hq _ _ ho
    · cases h
  | .limit order n q, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq
      split at h
      · rename_i hu
        simp only [Rel.den, Den.limit, Den.settle_errs]
        exact (q.den_proper_given hw hdb hq _ _ ho).append (exprs_proper ho hu (q.den_given hw hdb hq _ _ ho))
      · cases h
    · cases h
  | .apply k n sub q, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h
    · rename_i us hq
      split at h
      · rename_i hnl; subst hnl
        obtain ⟨vs, hs⟩ : ∃ vs, sub.type? D us = some vs := by
          split at h
          · exact ⟨_, ‹_›⟩
          · exact ⟨_, ‹_›⟩
          · cases h
        have ht := q.den_given hw hdb hq (ch.kid 0) (s.at 0) ho
        exact (Den.append_proper (q.den_proper_given hw hdb hq _ _ ho) fun i c hc => Den.subVal_proper (sub.den_proper_given hw hdb hs _ _ (ht c hc))).append
          (Den.subVal_proper (sub.den_proper_given hw hdb hs _ _ (cellsTyped_absent us)))
      · cases h
    · cases h
  | .call f consts args q, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq hc
      split at h
      · split at h
        · split at h <;> cases h
          rename_i hform ha
          have ht := q.den_given hw hdb hq (ch.kid 0) (s.at 0) ho
          refine (Den.append_proper (q.den_proper_given hw hdb hq _ _ ho) fun i c hm => ?_).append (exprs_proper ho ha ht)
          split
          · rename_i r hrow
            have hx : r.Typed _ := fullRow_typed (cellsOf_typed ho (ht c hm) ha) hrow
            have := D.answer hw hc ((s.at 1).at i) ⟨consts, [r]⟩ ⟨‹consts.Typed _›, by rw [hform]; simpa [Form.input] using hx, fun _ => rfl⟩
            refine oneValue_proper fun u hu => ?_
            unfold extRun at hu
            rw [hu] at this
            have hs := this.1
            simp only [Contract.Shape, hform, Form.output] at hs
            exact shape_one hs.1 hs.2
          · exact .nil
        · cases h
      · cases h
    · cases h
  | .rowwise f consts is n q, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq hc
      simp only [Rel.den, Den.rowwise]
      refine ((q.den_proper_given hw hdb hq _ _ ho).append (.flatMap fun x _ => extErrs_proper _)).append (.flatMap fun x _ => ?_)
      unfold Den.rowwiseErrs
      split
      · exact extErrs_proper _
      · exact .nil
    · cases h
  | .table f consts q, os, ts, h, ch, s, o, ho => by
    simp only [Rel.type?] at h
    split at h
    · rename_i hq hc
      simp only [Rel.den, Den.table]
      exact ((q.den_proper_given hw hdb hq _ _ ho).append (extErrs_proper _)).append (extErrs_proper _)
    · cases h
  | .recur d b st, os, ts, h, ch, s, o, ho => by
    obtain ⟨hb, hs, -⟩ := Rel.type?_recur h
    rw [Rel.den]
    intro e he
    rcases Den.recur_errs he with he | ⟨i, seen, new, ht, hne, ⟨-, he⟩ | ⟨rfl, -, -⟩⟩
    · exact b.den_proper_given hw hdb hb _ _ ho e he
    · have hnew := (Den.Turns.all (P := fun r => r.Typed ts) ht (b.den_given hw hdb hb (ch.kid 0) (s.at 0) ho).rows fun i t ht _ =>
        (st.den_given (D := D.set workName ts) hw (hdb.set ht) hs (ch.kid (i + 1)) ((s.at 1).at i) ho).rows).2
      exact st.den_proper_given (D := D.set workName ts) hw (hdb.set hnew) hs (ch.kid (i + 1)) ((s.at 1).at i) ho e he
    · rfl

/-- 題名: 型の付いた問い合わせで起こりうるエラーは、どれも SQL の処理が起こす種類である

**A typed plan meets errors of the SQL only**, for tables of the declared types and answers the contracts permit. -/
theorem Rel.den_proper (hw : w.Conforms D.contracts) (hdb : D.Fits db) : ∀ (q : Rel) {os ts : List SqlType},
    q.type? D os = some ts → ∀ (ch : Choice) (s : Site) {o : Cells}, CellsTyped o os → Proper (q.den w db ch s o).errs := by
  intro q os ts h ch s o ho; exact q.den_proper_given hw hdb.given h ch s ho

theorem Rel.answer_proper {q : Rel} {cols : Delivery} {ch : Choice} {node : String} (hw : w.Conforms D.contracts) (hdb : D.Fits db)
    (hq : q.type? D [] = some cols.types) : Proper (q.answer cols w db ch node).errs := by
  refine ((q.push []).den_proper hw hdb (q.push_type hq nofun) ch _ (o := []) trivial).append ?_
  split
  · exact .one rfl
  · exact .nil

end

/-! ## Pipelines -/

namespace Closure

variable {E : RunWorld}

theorem runNodes_proper : ∀ (nodes : Closure) {D : Decls} {vs : Views} {db : Database}, E.Conforms D.contracts → D.Fits db →
    typed D vs nodes = true → ∀ st, Proper (runNodes E vs nodes st db).errs
  | [], _, _, _, _, _, _, _ => .nil
  | (n, .view q cols) :: rest, D, vs, db, hE, hf, ht, st => by
    simp only [typed, Bool.and_eq_true] at ht
    exact runNodes_proper rest hE hf ht.2 _
  | (n, .result q cols) :: rest, D, vs, db, hE, hf, ht, st => by
    simp only [typed, Bool.and_eq_true, decide_eq_true_eq] at ht
    have h1 := Rel.answer_proper (ch := (st 0).choice) (node := n) (hE n) hf (Delivery.pick_type ht.1.1 ht.1.2 db)
    unfold runNodes
    dsimp only
    split
    · refine h1.append (runNodes_proper rest (D := D.left n cols) (by rwa [Decls.left_contracts]) (fits_left hf fun hd r hr => ?_) ht.2 _)
      exact (Rel.answer_delivered (hE n) hf (Delivery.pick_type ht.1.1 ht.1.2 db) r (((st 0).stored.perm _).mem_iff.1 hr)).stored hd
    · exact h1

/-- 題名: 型の付いたパイプラインの実行で起こりうるエラーは、どれも SQL の処理が起こす種類である

**No run of a typed pipeline meets a fault of the plan**: an unknown column, an unknown table or values of the wrong types. The
conversion checks the types of what it delivers (`Translate.Delivered.Checked`), so this holds for every model of a goal.

意味: 列が無い、テーブルが無い、型が合わないという、実行計画の不備を表すエラーは、どの実行でも起こらない。だから、それが理由で正常実行を証明できない
ことも、反例が見つからないこともない。

変数:
* `D` — 宣言されたスキーマと契約。例: `raw.orders` の列の型
* `nodes` — 依存の順に並べた閉包。例: `mart.valid_orders` だけの閉包
* `st` — エンジンの選択。例: 並べ替えをしない選択 -/
theorem run_proper {D : Decls} {nodes : Closure} {target : String} (hw : WellTyped D nodes) (ht : HasTarget nodes target)
    (hE : E.Conforms D.contracts) {db : Database} (hf : D.Fits db) (st : Nat → Step) :
    ∀ e ∈ (run E nodes target st db).errs, e.ofPlan = false := by
  unfold HasTarget at ht
  unfold run
  split at ht
  · rename_i h1
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 ht
    simp only [h1, ↓reduceIte, hq]
    rcases views_typed nodes h1 hw.types hw.names hq with h | h
    · exact Rel.answer_proper (hE target) hf (h.2.trans (congrArg some deliveryOf_types.symm))
    · cases h.2
  · rename_i h1
    simp only [h1, ht, Bool.false_eq_true, ↓reduceIte]
    have hp := runNodes_proper nodes hE hf hw.types st
    split
    · exact hp
    · rename_i hn
      unfold noTable
      split
      · rename_i h2
        exact absurd hn (runNodes_target nodes [] st db (runNodes_good _ _ _ _ (List.isEmpty_iff.1 h2)) (.inl ht))
      · exact hp

end Closure

end Flowtract.GoogleSql.Core
