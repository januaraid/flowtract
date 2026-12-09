import Flowtract.Sql.Source
import Flowtract.Sql.IR

/-!
# Flowtract.Sql.Lowering — translation obligation and its proof for the fragment

`LoweringSound` is the generic translation obligation (REQ-07, REQ-22): whenever lowering
succeeds, the *independently defined* source and target semantics permit exactly the
same outcomes for every input. `lowerQ_sound` proves it for the current fragment, for
every interpretation of opaque functions (lowering never accepts them).

Lowering is partial: `none` means "unsupported" and must yield verdict UNSUPPORTED,
never an approximation (REQ-31, D01).
-/

namespace Flowtract

/-- Generic translation obligation: source and target semantics agree on all inputs and
all outcomes whenever lowering succeeds. -/
def LoweringSound {A B I S : Type} (lower : A → Option B)
    (source : A → Semantics I S) (target : B → Semantics I S) : Prop :=
  ∀ a b, lower a = some b → ∀ i o, source a i o ↔ target b i o

/-- Translation validation variant (concept.md §文献): a per-instance checker whose
acceptance implies agreement. -/
def ValidatorSound {A B I S : Type} (validate : A → B → Bool)
    (source : A → Semantics I S) (target : B → Semantics I S) : Prop :=
  ∀ a b, validate a b = true → ∀ i o, source a i o ↔ target b i o

end Flowtract

namespace Flowtract.Sql

open Flowtract.Sql.IR

def toOpt {ε α : Type} : Except ε α → Option α
  | .ok a => some a
  | .error _ => none

theorem toOpt_eq_some {ε α : Type} (x : Except ε α) (a : α) :
    toOpt x = some a ↔ x = .ok a := by
  cases x <;> simp [toOpt]

def truthToOB : Truth → Option Bool
  | .T => some true
  | .F => some false
  | .U => none

def lowerE : Expr → Option IExpr
  | .col i => some (.ref i)
  | .lit v => some (.const v)
  | .add a b =>
    match lowerE a, lowerE b with
    | some x, some y => some (.plus x y)
    | _, _ => none
  | .fn _ _ => none

def lowerC : Cond → Option IPred
  | .const t => some (.const (truthToOB t))
  | .eq a b =>
    match lowerE a, lowerE b with
    | some x, some y => some (.cmp .eq x y)
    | _, _ => none
  | .lt a b =>
    match lowerE a, lowerE b with
    | some x, some y => some (.cmp .lt x y)
    | _, _ => none
  | .isNull a => (lowerE a).map .nullTest
  | .and p q =>
    match lowerC p, lowerC q with
    | some x, some y => some (.conj x y)
    | _, _ => none
  | .or p q =>
    match lowerC p, lowerC q with
    | some x, some y => some (.disj x y)
    | _, _ => none
  | .not p => (lowerC p).map .neg

def lowerL : List Expr → Option (List IExpr)
  | [] => some []
  | e :: es =>
    match lowerE e, lowerL es with
    | some x, some xs => some (x :: xs)
    | _, _ => none

def lowerCore (q : Query) : Option Plan :=
  match lowerC q.filter, lowerL q.select with
  | some p, some es => some { table := q.source, pred := p, proj := es }
  | _, _ => none

/-- Order-dependent queries are rejected (I-04: UNSUPPORTED until their semantics exists). -/
def lowerQ (q : Query) : Option Plan :=
  if q.OrderFree then lowerCore q else none

section
variable (fnSem : FnSem)

theorem lowerE_eval : ∀ (e : Expr) (ie : IExpr), lowerE e = some ie →
    ∀ r, ie.eval r = toOpt (e.eval fnSem r)
  | .col i, ie, h, r => by
    simp only [lowerE, Option.some.injEq] at h
    subst h
    simp only [IExpr.eval, Expr.eval]
    cases r[i]? <;> rfl
  | .lit v, ie, h, r => by
    simp only [lowerE, Option.some.injEq] at h
    subst h
    rfl
  | .add a b, ie, h, r => by
    cases ha : lowerE a with
    | none => simp [lowerE, ha] at h
    | some x =>
      cases hb : lowerE b with
      | none => simp [lowerE, ha, hb] at h
      | some y =>
        simp only [lowerE, ha, hb, Option.some.injEq] at h
        subst h
        have iha := lowerE_eval a x ha r
        have ihb := lowerE_eval b y hb r
        simp only [IExpr.eval, iha, ihb, Expr.eval]
        cases a.eval fnSem r with
        | error _ => rfl
        | ok va =>
          cases b.eval fnSem r with
          | error _ => cases va <;> rfl
          | ok vb =>
            cases va <;> cases vb <;> simp [toOpt, addValue, bind, Except.bind] <;>
              split <;> rfl
  | .fn _ _, ie, h, _ => by simp [lowerE] at h

theorem lowerE_errs (e : Expr) (ie : IExpr) (h : lowerE e = some ie) (r : Row) :
    ie.errs r = e.fails fnSem r := by
  simp only [IExpr.errs, Expr.fails, lowerE_eval fnSem e ie h r]
  cases e.eval fnSem r <;> rfl

theorem truthToOB_and (x y : Truth) :
    truthToOB (Truth.and x y) = obAnd (truthToOB x) (truthToOB y) := by
  cases x <;> cases y <;> rfl

theorem truthToOB_or (x y : Truth) :
    truthToOB (Truth.or x y) = obOr (truthToOB x) (truthToOB y) := by
  cases x <;> cases y <;> rfl

theorem truthToOB_not (x : Truth) :
    truthToOB (Truth.not x) = (truthToOB x).map (!·) := by
  cases x <;> rfl

/-- Leaf comparison: the IR `cmp` agrees with the source comparison. -/
theorem cmp_leaf (op : CmpOp) (f : Int → Int → Bool) (hf : ∀ x y, op.test x y = f x y)
    (a b : Expr) (x y : IExpr) (ha : lowerE a = some x) (hb : lowerE b = some y) (r : Row) :
    (IPred.cmp op x y).evalStrict r =
      (toOpt (do
        let u ← a.eval fnSem r
        let v ← b.eval fnSem r
        pure (cmpValue f u v) : Except SqlError Truth)).map truthToOB := by
  simp only [IPred.evalStrict, lowerE_eval fnSem a x ha r, lowerE_eval fnSem b y hb r]
  cases a.eval fnSem r with
  | error _ => rfl
  | ok va =>
    cases b.eval fnSem r with
    | error _ => cases va <;> rfl
    | ok vb =>
      cases va with
      | none => rfl
      | some u =>
        cases vb with
        | none => rfl
        | some v =>
          show some (some (op.test u v)) = some (truthToOB (cmpValue f (some u) (some v)))
          rw [hf]
          simp only [cmpValue]
          cases f u v <;> rfl

theorem lowerC_strict : ∀ (c : Cond) (p : IPred), lowerC c = some p →
    ∀ r, p.evalStrict r = (toOpt (c.evalStrict fnSem r)).map truthToOB
  | .const t, p, h, r => by
    simp only [lowerC, Option.some.injEq] at h
    subst h
    rfl
  | .eq a b, p, h, r => by
    cases ha : lowerE a with
    | none => simp [lowerC, ha] at h
    | some x =>
      cases hb : lowerE b with
      | none => simp [lowerC, ha, hb] at h
      | some y =>
        simp only [lowerC, ha, hb, Option.some.injEq] at h
        subst h
        exact cmp_leaf fnSem .eq _ (fun _ _ => rfl) a b x y ha hb r
  | .lt a b, p, h, r => by
    cases ha : lowerE a with
    | none => simp [lowerC, ha] at h
    | some x =>
      cases hb : lowerE b with
      | none => simp [lowerC, ha, hb] at h
      | some y =>
        simp only [lowerC, ha, hb, Option.some.injEq] at h
        subst h
        exact cmp_leaf fnSem .lt _ (fun _ _ => rfl) a b x y ha hb r
  | .isNull a, p, h, r => by
    cases ha : lowerE a with
    | none => simp [lowerC, ha] at h
    | some x =>
      simp only [lowerC, ha, Option.map_some, Option.some.injEq] at h
      subst h
      simp only [IPred.evalStrict, lowerE_eval fnSem a x ha r, Cond.evalStrict]
      cases a.eval fnSem r with
      | error _ => rfl
      | ok va => cases va <;> rfl
  | .and c d, p, h, r => by
    cases hc : lowerC c with
    | none => simp [lowerC, hc] at h
    | some x =>
      cases hd : lowerC d with
      | none => simp [lowerC, hc, hd] at h
      | some y =>
        simp only [lowerC, hc, hd, Option.some.injEq] at h
        subst h
        simp only [IPred.evalStrict, lowerC_strict c x hc r, lowerC_strict d y hd r,
          Cond.evalStrict]
        cases c.evalStrict fnSem r with
        | error _ => rfl
        | ok u =>
          cases d.evalStrict fnSem r with
          | error _ => rfl
          | ok v => simp [toOpt, bind, Except.bind, pure, Except.pure, truthToOB_and]
  | .or c d, p, h, r => by
    cases hc : lowerC c with
    | none => simp [lowerC, hc] at h
    | some x =>
      cases hd : lowerC d with
      | none => simp [lowerC, hc, hd] at h
      | some y =>
        simp only [lowerC, hc, hd, Option.some.injEq] at h
        subst h
        simp only [IPred.evalStrict, lowerC_strict c x hc r, lowerC_strict d y hd r,
          Cond.evalStrict]
        cases c.evalStrict fnSem r with
        | error _ => rfl
        | ok u =>
          cases d.evalStrict fnSem r with
          | error _ => rfl
          | ok v => simp [toOpt, bind, Except.bind, pure, Except.pure, truthToOB_or]
  | .not c, p, h, r => by
    cases hc : lowerC c with
    | none => simp [lowerC, hc] at h
    | some x =>
      simp only [lowerC, hc, Option.map_some, Option.some.injEq] at h
      subst h
      simp only [IPred.evalStrict, lowerC_strict c x hc r, Cond.evalStrict]
      cases c.evalStrict fnSem r with
      | error _ => rfl
      | ok u => simp [toOpt, bind, Except.bind, pure, Except.pure, truthToOB_not]

theorem lowerC_lenient : ∀ (c : Cond) (p : IPred), lowerC c = some p →
    ∀ r, p.evalLenient r = (toOpt (c.evalLenient fnSem r)).map truthToOB
  | .const t, p, h, r => by
    simp only [lowerC, Option.some.injEq] at h
    subst h
    rfl
  | .eq a b, p, h, r => by
    have hs := lowerC_strict fnSem (.eq a b) p h r
    cases ha : lowerE a <;> cases hb : lowerE b <;> simp [lowerC, ha, hb] at h
    subst h
    simpa only [IPred.evalLenient, Cond.evalLenient] using hs
  | .lt a b, p, h, r => by
    have hs := lowerC_strict fnSem (.lt a b) p h r
    cases ha : lowerE a <;> cases hb : lowerE b <;> simp [lowerC, ha, hb] at h
    subst h
    simpa only [IPred.evalLenient, Cond.evalLenient] using hs
  | .isNull a, p, h, r => by
    have hs := lowerC_strict fnSem (.isNull a) p h r
    cases ha : lowerE a <;> simp [lowerC, ha] at h
    subst h
    simpa only [IPred.evalLenient, Cond.evalLenient] using hs
  | .and c d, p, h, r => by
    cases hc : lowerC c with
    | none => simp [lowerC, hc] at h
    | some x =>
      cases hd : lowerC d with
      | none => simp [lowerC, hc, hd] at h
      | some y =>
        simp only [lowerC, hc, hd, Option.some.injEq] at h
        subst h
        simp only [IPred.evalLenient, lowerC_lenient c x hc r, lowerC_lenient d y hd r,
          Cond.evalLenient]
        cases c.evalLenient fnSem r with
        | error _ =>
          cases d.evalLenient fnSem r with
          | error _ => rfl
          | ok v => cases v <;> rfl
        | ok u =>
          cases d.evalLenient fnSem r with
          | error _ => cases u <;> rfl
          | ok v => cases u <;> cases v <;> rfl
  | .or c d, p, h, r => by
    cases hc : lowerC c with
    | none => simp [lowerC, hc] at h
    | some x =>
      cases hd : lowerC d with
      | none => simp [lowerC, hc, hd] at h
      | some y =>
        simp only [lowerC, hc, hd, Option.some.injEq] at h
        subst h
        simp only [IPred.evalLenient, lowerC_lenient c x hc r, lowerC_lenient d y hd r,
          Cond.evalLenient]
        cases c.evalLenient fnSem r with
        | error _ =>
          cases d.evalLenient fnSem r with
          | error _ => rfl
          | ok v => cases v <;> rfl
        | ok u =>
          cases d.evalLenient fnSem r with
          | error _ => cases u <;> rfl
          | ok v => cases u <;> cases v <;> rfl
  | .not c, p, h, r => by
    cases hc : lowerC c with
    | none => simp [lowerC, hc] at h
    | some x =>
      simp only [lowerC, hc, Option.map_some, Option.some.injEq] at h
      subst h
      simp only [IPred.evalLenient, lowerC_lenient c x hc r, Cond.evalLenient]
      cases c.evalLenient fnSem r with
      | error _ => rfl
      | ok u => simp [toOpt, bind, Except.bind, pure, Except.pure, truthToOB_not]

theorem lowerC_anyErr : ∀ (c : Cond) (p : IPred), lowerC c = some p →
    ∀ r, p.anyErr r = c.anyErr fnSem r
  | .const t, p, h, r => by
    simp only [lowerC, Option.some.injEq] at h
    subst h
    rfl
  | .eq a b, p, h, r | .lt a b, p, h, r => by
    cases ha : lowerE a with
    | none => simp [lowerC, ha] at h
    | some x =>
      cases hb : lowerE b with
      | none => simp [lowerC, ha, hb] at h
      | some y =>
        simp only [lowerC, ha, hb, Option.some.injEq] at h
        subst h
        simp only [IPred.anyErr, Cond.anyErr, lowerE_errs fnSem a x ha r,
          lowerE_errs fnSem b y hb r]
  | .isNull a, p, h, r => by
    cases ha : lowerE a with
    | none => simp [lowerC, ha] at h
    | some x =>
      simp only [lowerC, ha, Option.map_some, Option.some.injEq] at h
      subst h
      simp only [IPred.anyErr, Cond.anyErr, lowerE_errs fnSem a x ha r]
  | .and c d, p, h, r | .or c d, p, h, r => by
    cases hc : lowerC c with
    | none => simp [lowerC, hc] at h
    | some x =>
      cases hd : lowerC d with
      | none => simp [lowerC, hc, hd] at h
      | some y =>
        simp only [lowerC, hc, hd, Option.some.injEq] at h
        subst h
        simp only [IPred.anyErr, Cond.anyErr, lowerC_anyErr c x hc r, lowerC_anyErr d y hd r]
  | .not c, p, h, r => by
    cases hc : lowerC c with
    | none => simp [lowerC, hc] at h
    | some x =>
      simp only [lowerC, hc, Option.map_some, Option.some.injEq] at h
      subst h
      simp only [IPred.anyErr, Cond.anyErr, lowerC_anyErr c x hc r]

theorem lowerL_project : ∀ (es : List Expr) (ies : List IExpr), lowerL es = some ies →
    ∀ r, project r ies = toOpt (evalSelect fnSem r es)
  | [], ies, h, r => by
    simp only [lowerL, Option.some.injEq] at h
    subst h
    rfl
  | e :: es, ies, h, r => by
    cases he : lowerE e with
    | none => simp [lowerL, he] at h
    | some x =>
      cases hs : lowerL es with
      | none => simp [lowerL, he, hs] at h
      | some xs =>
        simp only [lowerL, he, hs, Option.some.injEq] at h
        subst h
        simp only [project, lowerE_eval fnSem e x he r, lowerL_project es xs hs r, evalSelect]
        cases e.eval fnSem r with
        | error _ => rfl
        | ok v =>
          cases evalSelect fnSem r es with
          | error _ => rfl
          | ok vs => rfl

theorem lowerL_errs : ∀ (es : List Expr) (ies : List IExpr), lowerL es = some ies →
    ∀ r, (∃ e ∈ ies, e.errs r = true) ↔ (∃ e ∈ es, e.fails fnSem r = true)
  | [], ies, h, r => by
    simp only [lowerL, Option.some.injEq] at h
    subst h
    simp
  | e :: es, ies, h, r => by
    cases he : lowerE e with
    | none => simp [lowerL, he] at h
    | some x =>
      cases hs : lowerL es with
      | none => simp [lowerL, he, hs] at h
      | some xs =>
        simp only [lowerL, he, hs, Option.some.injEq] at h
        subst h
        have ih := lowerL_errs es xs hs r
        simp only [List.mem_cons, exists_eq_or_imp, lowerE_errs fnSem e x he r, ih]

end

theorem rows_eq (ce : Row → Except SqlError Truth) (se : Row → Except SqlError Row)
    (pe : Row → Option (Option Bool)) (pr : Row → Option Row)
    (hc : ∀ r, pe r = (toOpt (ce r)).map truthToOB) (hs : ∀ r, pr r = toOpt (se r)) :
    ∀ rs, IR.rows pe pr rs = toOpt (runRows ce se rs)
  | [] => rfl
  | r :: rs => by
    have ih := rows_eq ce se pe pr hc hs rs
    simp only [IR.rows, runRows, hc r, ih]
    cases ce r with
    | error _ => rfl
    | ok t =>
      cases runRows ce se rs with
      | error _ => cases t <;> rfl
      | ok rest =>
        cases t with
        | T =>
          simp only [toOpt, Option.map_some, truthToOB, hs r, bind, Except.bind, ↓reduceIte]
          cases se r <;> rfl
        | F => rfl
        | U => rfl

theorem lowerCore_sound (fnSem : FnSem) : LoweringSound lowerCore (srcCore fnSem) irSem := by
  intro q p h db o
  cases hc : lowerC q.filter with
  | none => simp [lowerCore, hc] at h
  | some pred =>
    cases hl : lowerL q.select with
    | none => simp [lowerCore, hc, hl] at h
    | some es =>
      simp only [lowerCore, hc, hl, Option.some.injEq] at h
      subst h
      have hstrict : ∀ rs, IR.rows pred.evalStrict (fun r => project r es) rs =
          toOpt (runRows (q.filter.evalStrict fnSem) (fun r => evalSelect fnSem r q.select) rs) :=
        rows_eq _ _ _ _ (lowerC_strict fnSem q.filter pred hc)
          (lowerL_project fnSem q.select es hl)
      have hlen : ∀ rs, IR.rows pred.evalLenient (fun r => project r es) rs =
          toOpt (runRows (q.filter.evalLenient fnSem) (fun r => evalSelect fnSem r q.select) rs) :=
        rows_eq _ _ _ _ (lowerC_lenient fnSem q.filter pred hc)
          (lowerL_project fnSem q.select es hl)
      simp only [srcCore, irSem, Plan.runStrict, Plan.runLenient, Plan.mayError,
        Query.runStrict, Query.runLenient, Query.mayError]
      cases db q.source with
      | none => simp
      | some rs =>
        simp only [Option.bind_some, hstrict, hlen, toOpt_eq_some,
          lowerC_anyErr fnSem q.filter pred hc, lowerL_errs fnSem q.select es hl]

/-- Main translation theorem for the fragment (proved, not assumed). -/
theorem lowerQ_sound (fnSem : FnSem) : LoweringSound lowerQ (srcSem fnSem) irSem := by
  intro q p h db o
  by_cases hq : q.OrderFree
  · simp only [lowerQ, hq, ↓reduceIte] at h
    simp only [srcSem, hq, ↓reduceIte]
    exact lowerCore_sound fnSem q p h db o
  · simp [lowerQ, hq] at h

end Flowtract.Sql
