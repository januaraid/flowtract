import Flowtract.Sql.Source
import Flowtract.Sql.IR

/-!
# Flowtract.Sql.Lowering — translation obligation and its proof

`LoweringSound` is the generic translation obligation (REQ-07, REQ-22): whenever lowering
succeeds, the *independently defined* source and target semantics permit exactly the
same outcomes for every input. `lowerQ_sound` proves it for the whole expression language,
for every registry and execution context — so also for every function added to the
registry later, without a new proof.

Lowering is partial: `none` means "unsupported" and must yield verdict UNSUPPORTED,
never an approximation (REQ-31, D01). It rejects order-dependent queries and every call
without a usable registry entry (unknown function, semantics not `full`, `SAFE.` call of
a function without a `SAFE.` variant).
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

def Conn.toOp : Conn → LogicOp
  | .and => .conj
  | .or => .disj

mutual
def lowerE (g : Registry) : Expr → Option IExpr
  | .col i => some (.ref i)
  | .lit _ v => some (.const v)
  | .call f args =>
    match g.find f.id, lowerL g args with
    | some sp, some ies => if sp.usable f then some (.app f.id f.safe ies) else none
    | _, _ => none
  | .conn c a b =>
    match lowerE g a, lowerE g b with
    | some x, some y => some (.logic c.toOp x y)
    | _, _ => none
def lowerL (g : Registry) : List Expr → Option (List IExpr)
  | [] => some []
  | e :: es =>
    match lowerE g e, lowerL g es with
    | some x, some xs => some (x :: xs)
    | _, _ => none
end

def lowerCore (g : Registry) (q : Query) : Option Plan :=
  match lowerE g q.filter, lowerL g q.select with
  | some p, some es => some ⟨q.source, p, es⟩
  | _, _ => none

/-- Fail-closed lowering: order-dependent queries (I-04) are unsupported. -/
def lowerQ (g : Registry) (q : Query) : Option Plan :=
  if q.OrderFree then lowerCore g q else none

theorem Conn.toOp_table (c : Conn) (p q : Option Bool) : c.toOp.table p q = c.op p q := by
  cases c <;> cases p <;> cases q <;> (try rename_i a; cases a) <;> (try rename_i b; cases b) <;> rfl

theorem Conn.toOp_decisive (c : Conn) : c.toOp.decisive = Value.bool c.absorbing := by
  cases c <;> rfl

theorem lowerE_call {g : Registry} {f : FnRef} {args : List Expr} {ie : IExpr}
    (h : lowerE g (.call f args) = some ie) :
    ∃ ies, lowerL g args = some ies ∧ ie = .app f.id f.safe ies := by
  simp only [lowerE] at h
  split at h
  · rename_i hl
    split at h
    · exact ⟨_, hl, (Option.some.inj h).symm⟩
    · cases h
  · cases h

theorem lowerE_conn {g : Registry} {c : Conn} {a b : Expr} {ie : IExpr}
    (h : lowerE g (.conn c a b) = some ie) :
    ∃ x y, lowerE g a = some x ∧ lowerE g b = some y ∧ ie = .logic c.toOp x y := by
  simp only [lowerE] at h
  split at h
  · rename_i ha hb
    exact ⟨_, _, ha, hb, (Option.some.inj h).symm⟩
  · cases h

theorem lowerL_cons {g : Registry} {e : Expr} {es : List Expr} {ies : List IExpr}
    (h : lowerL g (e :: es) = some ies) :
    ∃ x xs, lowerE g e = some x ∧ lowerL g es = some xs ∧ ies = x :: xs := by
  simp only [lowerL] at h
  split at h
  · rename_i he hes
    exact ⟨_, _, he, hes, (Option.some.inj h).symm⟩
  · cases h

section
variable {g : Registry} {env : Env} {r : Row}

mutual
/-- An expression and its lowering have the same permitted results. -/
theorem lowerE_iff : ∀ (e : Expr) (ie : IExpr), lowerE g e = some ie →
    ∀ res, e.Sem env r res ↔ IEval env r ie res
  | .col i, ie, h, res => by
    cases h
    simp only [Expr.Sem]
    cases hv : r[i]? with
    | none =>
      constructor
      · rintro rfl; exact .refMissing hv
      · intro h; cases h with
        | ref h' => rw [hv] at h'; cases h'
        | refMissing _ => rfl
    | some v =>
      constructor
      · rintro rfl; exact .ref hv
      · intro h; cases h with
        | ref h' => rw [hv] at h'; cases h'; rfl
        | refMissing h' => rw [hv] at h'; cases h'
  | .lit _ v, ie, h, res => by
    cases h
    simp only [Expr.Sem]
    constructor
    · rintro rfl; exact .const
    · intro h; cases h; rfl
  | .call f args, ie, h, res => by
    obtain ⟨ies, hl, rfl⟩ := lowerE_call h
    simp only [Expr.Sem]
    constructor
    · rintro (⟨vs, hvs, hap⟩ | ⟨e, rfl, he⟩)
      · exact .app ((lowerL_vals args ies hl vs).1 hvs) hap
      · exact .appArgError ((lowerL_errs args ies hl e).1 he)
    · intro h
      cases h with
      | app ha hap => exact Or.inl ⟨_, (lowerL_vals args ies hl _).2 ha, hap⟩
      | appArgError he => exact Or.inr ⟨_, rfl, (lowerL_errs args ies hl _).2 he⟩
  | .conn c a b, ie, h, res => by
    obtain ⟨x, y, ha, hb, rfl⟩ := lowerE_conn h
    have iha : ∀ res, a.Sem env r res ↔ IEval env r x res := fun res => lowerE_iff a x ha res
    have ihb : ∀ res, b.Sem env r res ↔ IEval env r y res := fun res => lowerE_iff b y hb res
    simp only [Expr.Sem]
    constructor
    · rintro ⟨ra, rb, hra, hrb, hout⟩
      rcases hout with ⟨e, he | he, rfl⟩ | ⟨habs, rfl⟩ | ⟨vx, vy, rfl, rfl, rfl⟩
      · subst he; exact .logicErrorLeft ((iha _).1 hra) ((ihb _).1 hrb)
      · subst he; exact .logicErrorRight ((iha _).1 hra) ((ihb _).1 hrb)
      · rw [← Conn.toOp_decisive]
        rcases habs with rfl | rfl
        · exact .logicShortLeft (by rw [Conn.toOp_decisive]; exact (iha _).1 hra) ((ihb _).1 hrb)
        · exact .logicShortRight ((iha _).1 hra) (by rw [Conn.toOp_decisive]; exact (ihb _).1 hrb)
      · cases hp : vx.asBool with
        | error e =>
          have : c.strict vx vy = .error e := by simp [Conn.strict, hp, bind, Except.bind]
          rw [this]
          exact .logicTypeLeft ((iha _).1 hra) ((ihb _).1 hrb) hp
        | ok p =>
          cases hq : vy.asBool with
          | error e =>
            have : c.strict vx vy = .error e := by simp [Conn.strict, hp, hq, bind, Except.bind]
            rw [this]
            exact .logicTypeRight ((iha _).1 hra) ((ihb _).1 hrb) hp hq
          | ok q =>
            have : c.strict vx vy = .ok (Value.ofBool (c.toOp.table p q)) := by
              simp [Conn.strict, hp, hq, bind, Except.bind, pure, Except.pure, Conn.toOp_table]
            rw [this]
            exact .logic ((iha _).1 hra) ((ihb _).1 hrb) hp hq
    · intro h
      cases h with
      | logic h1 h2 hp hq =>
        exact ⟨_, _, (iha _).2 h1, (ihb _).2 h2, Or.inr (Or.inr ⟨_, _, rfl, rfl, by
          simp [Conn.strict, hp, hq, bind, Except.bind, pure, Except.pure, Conn.toOp_table]⟩)⟩
      | logicTypeLeft h1 h2 hp =>
        exact ⟨_, _, (iha _).2 h1, (ihb _).2 h2, Or.inr (Or.inr ⟨_, _, rfl, rfl, by
          simp [Conn.strict, hp, bind, Except.bind]⟩)⟩
      | logicTypeRight h1 h2 hp hq =>
        exact ⟨_, _, (iha _).2 h1, (ihb _).2 h2, Or.inr (Or.inr ⟨_, _, rfl, rfl, by
          simp [Conn.strict, hp, hq, bind, Except.bind]⟩)⟩
      | logicShortLeft h1 h2 =>
        exact ⟨_, _, (iha _).2 h1, (ihb _).2 h2,
          Or.inr (Or.inl ⟨Or.inl (by rw [Conn.toOp_decisive]), by rw [Conn.toOp_decisive]⟩)⟩
      | logicShortRight h1 h2 =>
        exact ⟨_, _, (iha _).2 h1, (ihb _).2 h2,
          Or.inr (Or.inl ⟨Or.inr (by rw [Conn.toOp_decisive]), by rw [Conn.toOp_decisive]⟩)⟩
      | logicErrorLeft h1 h2 =>
        exact ⟨_, _, (iha _).2 h1, (ihb _).2 h2, Or.inl ⟨_, Or.inl rfl, rfl⟩⟩
      | logicErrorRight h1 h2 =>
        exact ⟨_, _, (iha _).2 h1, (ihb _).2 h2, Or.inl ⟨_, Or.inr rfl, rfl⟩⟩
theorem lowerL_vals : ∀ (es : List Expr) (ies : List IExpr), lowerL g es = some ies →
    ∀ vs, Expr.SemList env r es vs ↔ IArgs env r ies vs
  | [], ies, h, vs => by
    cases h
    simp only [Expr.SemList]
    constructor
    · rintro rfl; exact .nil
    · intro h; cases h; rfl
  | e :: es, ies, h, vs => by
    obtain ⟨x, xs, he, hes, rfl⟩ := lowerL_cons h
    simp only [Expr.SemList]
    constructor
    · rintro ⟨v, rest, hv, hrest, rfl⟩
      exact .cons ((lowerE_iff e x he _).1 hv) ((lowerL_vals es xs hes _).1 hrest)
    · intro h
      cases h with
      | cons hv hrest =>
        exact ⟨_, _, (lowerE_iff e x he _).2 hv, (lowerL_vals es xs hes _).2 hrest, rfl⟩
theorem lowerL_errs : ∀ (es : List Expr) (ies : List IExpr), lowerL g es = some ies →
    ∀ e, Expr.ErrList env r es e ↔ IArgError env r ies e
  | [], ies, h, e => by
    cases h
    simp only [Expr.ErrList]
    constructor
    · exact False.elim
    · intro h; cases h
  | a :: es, ies, h, e => by
    obtain ⟨x, xs, he, hes, rfl⟩ := lowerL_cons h
    simp only [Expr.ErrList]
    constructor
    · rintro (h | h)
      · exact .here ((lowerE_iff a x he _).1 h)
      · exact .there ((lowerL_errs es xs hes _).1 h)
    · intro h
      cases h with
      | here h => exact Or.inl ((lowerE_iff a x he _).2 h)
      | there h => exact Or.inr ((lowerL_errs es xs hes _).2 h)
end

end

theorem lowerCore_sound (env : Env) (g : Registry) :
    LoweringSound (lowerCore g) (srcCore env) (irSem env) := by
  intro q p h db o
  simp only [lowerCore] at h
  split at h
  · rename_i pred es hf hl
    cases h
    have hE := fun (r : Row) res => lowerE_iff (env := env) (r := r) q.filter pred hf res
    have hV := fun (r : Row) vs => lowerL_vals (env := env) (r := r) q.select es hl vs
    have hX := fun (r : Row) e => lowerL_errs (env := env) (r := r) q.select es hl e
    have hrow : ∀ r x, q.RowSem env r x ↔ RowOut env ⟨q.source, pred, es⟩ r x := by
      intro r x
      constructor
      · rintro ⟨v, hv, ⟨ht, out, hout, rfl⟩ | ⟨b, hb, hne, rfl⟩⟩
        · rcases v with _ | (b | i) <;> simp [Value.asBool] at ht
          subst ht
          exact .keep ((hE r _).1 hv) ((hV r _).1 hout)
        · rcases v with _ | (b' | i) <;> simp [Value.asBool] at hb
          · exact .dropNull ((hE r _).1 hv)
          · subst hb
            cases b' with
            | true => exact absurd rfl hne
            | false => exact .dropFalse ((hE r _).1 hv)
      · intro h
        cases h with
        | keep hp hout => exact ⟨_, (hE r _).2 hp, Or.inl ⟨rfl, _, (hV r _).2 hout, rfl⟩⟩
        | dropFalse hp => exact ⟨_, (hE r _).2 hp, Or.inr ⟨some false, rfl, by simp, rfl⟩⟩
        | dropNull hp => exact ⟨_, (hE r _).2 hp, Or.inr ⟨none, rfl, by simp, rfl⟩⟩
    have herr : ∀ r, q.RowErr env r ↔ RowFail env ⟨q.source, pred, es⟩ r := by
      intro r
      constructor
      · rintro (⟨e, he⟩ | ⟨v, e, hv, he⟩ | ⟨e, he⟩)
        · exact .pred ((hE r _).1 he)
        · rcases v with _ | (b | i) <;> simp [Value.asBool] at he
          exact .predNotBool ((hE r _).1 hv)
        · exact .proj ((hX r _).1 he)
      · intro h
        cases h with
        | pred he => exact Or.inl ⟨_, (hE r _).2 he⟩
        | predNotBool hv => exact Or.inr (Or.inl ⟨_, .typeMismatch, (hE r _).2 hv, rfl⟩)
        | proj he => exact Or.inr (Or.inr ⟨_, (hX r _).2 he⟩)
    simp only [srcCore, irSem]
    cases hdb : db q.source with
    | none => simp
    | some rows =>
      simp only [Option.some.injEq, reduceCtorEq, false_or, exists_eq_left']
      constructor
      · rintro (⟨rows', xs, t, rfl, hp, ho, hperm⟩ | ⟨ho, r, hr, he⟩)
        · exact Or.inl ⟨xs, t, hp.imp (fun a b => (hrow a b).1), ho, hperm⟩
        · exact Or.inr ⟨ho, r, hr, (herr r).1 he⟩
      · rintro (⟨xs, t, hp, ho, hperm⟩ | ⟨ho, r, hr, he⟩)
        · exact Or.inl ⟨rows, xs, t, rfl, hp.imp (fun a b => (hrow a b).2), ho, hperm⟩
        · exact Or.inr ⟨ho, r, hr, (herr r).2 he⟩
  · cases h

/-- Main translation theorem (proved, not assumed), for every registry and context. -/
theorem lowerQ_sound (env : Env) (g : Registry) :
    LoweringSound (lowerQ g) (srcSem env) (irSem env) := by
  intro q p h db o
  by_cases hq : q.OrderFree
  · simp only [lowerQ, hq, ↓reduceIte] at h
    simp only [srcSem, hq, ↓reduceIte]
    exact lowerCore_sound env g q p h db o
  · simp [lowerQ, hq] at h

mutual
/-- Fail closed: every call accepted by lowering has a usable registry entry. -/
theorem lowerE_usable {g : Registry} : ∀ (e : Expr) (ie : IExpr), lowerE g e = some ie →
    e.callsUsable g = true
  | .col _, _, _ => rfl
  | .lit _ _, _, _ => rfl
  | .call f args, ie, h => by
    obtain ⟨ies, hl, -⟩ := lowerE_call h
    simp only [lowerE, hl] at h
    simp only [Expr.callsUsable, Bool.and_eq_true]
    refine ⟨?_, lowerL_usable args ies hl⟩
    cases hf : g.find f.id with
    | none => simp [hf] at h
    | some sp =>
      simp only [hf] at h
      by_cases hu : sp.usable f = true
      · simpa using hu
      · simp [hu] at h
  | .conn c a b, ie, h => by
    obtain ⟨x, y, ha, hb, -⟩ := lowerE_conn h
    simp only [Expr.callsUsable, Bool.and_eq_true]
    exact ⟨lowerE_usable a x ha, lowerE_usable b y hb⟩
theorem lowerL_usable {g : Registry} : ∀ (es : List Expr) (ies : List IExpr),
    lowerL g es = some ies → Expr.callsUsableList g es = true
  | [], _, _ => rfl
  | e :: es, ies, h => by
    obtain ⟨x, xs, he, hes, -⟩ := lowerL_cons h
    simp only [Expr.callsUsableList, Bool.and_eq_true]
    exact ⟨lowerE_usable e x he, lowerL_usable es xs hes⟩
end

end Flowtract.Sql
