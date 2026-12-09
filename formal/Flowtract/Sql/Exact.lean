import Flowtract.Sql.Typing
import Flowtract.Delta

/-!
# Flowtract.Sql.Exact — exact fragment for equivalence (N-03, RV-05, RV-14, Q-04)

The source semantics has several permitted outcomes only through run-time errors
(evaluation order, overflow, missing columns, type errors), nondeterministic or
context-dependent functions, and ORDER BY / LIMIT (I-04). The **exact fragment** excludes
all of them, by conditions that are checked, not assumed:

* the query is order free and **well typed** over the schema of its source table;
* every call is a non-`SAFE.` call of an **exact entry** of the registry
  (`FnSpec.exactFn`): full semantics, a function of the arguments (`FnSem.fn`), and
  `FailureMode.never`;
* the input table exists and every row has the schema.

`Expr.exact_sem` (for every consistent registry): such an expression has exactly one
permitted result, a value of its type, and `Expr.evalX` computes it. Hence a query of the
fragment has exactly one outcome up to bag equality (`exact_sem`,
`exact_deterministic`): no failure, and the rows `rows.filterMap (rowResult g q)`.

Adding an exact function to the registry extends the fragment without any change here.
Functions that can fail (`$add`, `ABS`), nondeterministic and context-dependent functions
stay outside; extending the fragment by approved range assumptions is future work (N-03).
-/

namespace Flowtract.Sql

open Flowtract

/-- The function of an exact entry: full semantics, deterministic, never failing. -/
def FnSpec.exactFn (sp : FnSpec) : Option (List Value → Res) :=
  match sp.sem with
  | .fn f => if sp.status == .full && sp.failure == .never then some f else none
  | _ => none

theorem FnSpec.exactFn_some {sp : FnSpec} {fn : List Value → Res} (h : sp.exactFn = some fn) :
    sp.sem = .fn fn ∧ sp.status = .full ∧ sp.failure = .never := by
  unfold FnSpec.exactFn at h
  split at h
  · rename_i f hsem
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      cases h
      exact ⟨hsem, hc.1, hc.2⟩
    · cases h
  · cases h

mutual
/-- Every call is a non-`SAFE.` call of an exact entry. -/
def Expr.exact (g : Registry) : Expr → Bool
  | .col _ => true
  | .lit _ _ => true
  | .call f args =>
    !f.safe &&
      (match g.find f.id with
        | some sp => sp.exactFn.isSome
        | none => false) &&
      Expr.exactList g args
  | .conn _ a b => a.exact g && b.exact g
def Expr.exactList (g : Registry) : List Expr → Bool
  | [] => true
  | a :: as => a.exact g && Expr.exactList g as
end

mutual
/-- The value of an expression of the exact fragment (`none` outside the fragment). -/
def Expr.evalX (g : Registry) (r : Row) : Expr → Option Value
  | .col i => r[i]?
  | .lit _ v => some v
  | .call f args =>
    match g.find f.id, Expr.evalXs g r args with
    | some sp, some vs =>
      match sp.exactFn with
      | some fn =>
        match fn vs with
        | .ok v => some v
        | .error _ => none
      | none => none
    | _, _ => none
  | .conn c a b =>
    match a.evalX g r, b.evalX g r with
    | some x, some y =>
      match c.strict x y with
      | .ok v => some v
      | .error _ => none
    | _, _ => none
def Expr.evalXs (g : Registry) (r : Row) : List Expr → Option (List Value)
  | [] => some []
  | a :: as =>
    match a.evalX g r, Expr.evalXs g r as with
    | some v, some vs => some (v :: vs)
    | _, _ => none
end

theorem Conn.strict_absorb (c : Conn) (x y : Value) (p q : Option Bool)
    (hx : x.asBool = .ok p) (hy : y.asBool = .ok q)
    (h : x = Value.bool c.absorbing ∨ y = Value.bool c.absorbing) :
    c.strict x y = .ok (Value.bool c.absorbing) := by
  simp only [Conn.strict, hx, hy, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  rcases h with rfl | rfl
  · cases c <;> cases hx <;> cases q <;> rfl
  · cases c <;> cases hy <;> cases p <;> (try rename_i b; cases b) <;> rfl

section
variable {env : Env} {s : Schema} {r : Row}

mutual
/-- An expression of the exact fragment has exactly one permitted result: the value
computed by `evalX`, of the type computed by the checker. -/
theorem Expr.exact_sem (hg : env.reg.Consistent) (hr : r.HasSchema s) :
    ∀ (e : Expr) (t : SqlType), e.typeOf env.reg s = some t → e.exact env.reg = true →
      ∃ v, Value.HasType v t ∧ e.evalX env.reg r = some v ∧
        ∀ res, e.Sem env r res ↔ res = .ok v
  | .col i, t, ht, _ => by
    obtain ⟨w, hw, hwt⟩ := hr i t ht
    exact ⟨w, hwt, hw, fun res => by simp only [Expr.Sem, hw]⟩
  | .lit t' w, t, ht, _ => by
    simp only [Expr.typeOf] at ht
    split at ht
    · rename_i hw
      cases ht
      exact ⟨w, hw, rfl, fun res => by simp only [Expr.Sem]⟩
    · cases ht
  | .call f args, t, ht, hx => by
    obtain ⟨sp, ts, o, hf, hts, hu, ho, hp, hret⟩ := Expr.typeOf_call ht
    simp only [Expr.exact, hf, Bool.and_eq_true, Bool.not_eq_true'] at hx
    obtain ⟨⟨hsafe, hex⟩, hxl⟩ := hx
    obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.1 hex
    obtain ⟨hsem, _, hnever⟩ := FnSpec.exactFn_some hfn
    obtain ⟨vs, hvt, hev, hsl, hel⟩ := Expr.exact_list hg hr args ts hts hxl
    have hs := hg.of_usable hf hu
    have hacc : sp.Accepts vs := ⟨o, ho, hp ▸ hvt⟩
    have hap : ∀ res, env.reg.Apply env.ctx f vs res ↔ res = fn vs := by
      intro res
      rw [Registry.apply_usable hf hu]
      simp [hsafe, hsem, FnSem.Rel]
    cases hres : fn vs with
    | error e =>
      have : sp.sem.Rel env.ctx vs (.error e) := by rw [hsem]; exact hres.symm
      exact absurd hnever (hs.errors_sound env.ctx vs e hacc this).1
    | ok v =>
      have hrel : sp.sem.Rel env.ctx vs (.ok v) := by rw [hsem]; exact hres.symm
      refine ⟨v, hret ▸ hs.typed env.ctx o vs v ho (hp ▸ hvt) hrel, ?_, fun res => ?_⟩
      · simp only [Expr.evalX, hf, hev, hfn, hres]
      · simp only [Expr.Sem]
        constructor
        · rintro (⟨ws, hws, hapw⟩ | ⟨e, _, he⟩)
          · rw [(hsl ws).1 hws, hap, hres] at hapw
            exact hapw
          · exact absurd he (hel e)
        · rintro rfl
          exact Or.inl ⟨vs, (hsl vs).2 rfl, (hap _).2 hres.symm⟩
  | .conn c a b, t, ht, hx => by
    obtain ⟨hta, htb, rfl⟩ := Expr.typeOf_conn ht
    simp only [Expr.exact, Bool.and_eq_true] at hx
    obtain ⟨x, hxt, hxe, hxs⟩ := Expr.exact_sem hg hr a _ hta hx.1
    obtain ⟨y, hyt, hye, hys⟩ := Expr.exact_sem hg hr b _ htb hx.2
    obtain ⟨p, hp, -⟩ := Value.asBool_of_hasType hxt
    obtain ⟨q, hq, -⟩ := Value.asBool_of_hasType hyt
    have hstrict : c.strict x y = .ok (Value.ofBool (c.op p q)) := by
      simp [Conn.strict, hp, hq, bind, Except.bind, pure, Except.pure]
    refine ⟨Value.ofBool (c.op p q), Value.ofBool_hasType _, ?_, fun res => ?_⟩
    · simp only [Expr.evalX, hxe, hye, hstrict]
    · simp only [Expr.Sem]
      constructor
      · rintro ⟨ra, rb, hra, hrb, hout⟩
        rw [(hxs ra).1 hra, (hys rb).1 hrb] at hout
        rcases hout with ⟨e, he | he, _⟩ | ⟨habs, hres⟩ | ⟨x', y', hx', hy', hres⟩
        · cases he
        · cases he
        · rw [hres, ← hstrict]
          refine (Conn.strict_absorb c x y p q hp hq ?_).symm
          rcases habs with h | h
          · exact Or.inl (Except.ok.inj h)
          · exact Or.inr (Except.ok.inj h)
        · cases hx'; cases hy'
          rw [hres, hstrict]
      · rintro rfl
        exact ⟨.ok x, .ok y, (hxs _).2 rfl, (hys _).2 rfl,
          Or.inr (Or.inr ⟨x, y, rfl, rfl, hstrict.symm⟩)⟩
theorem Expr.exact_list (hg : env.reg.Consistent) (hr : r.HasSchema s) :
    ∀ (es : List Expr) (ts : List SqlType), Expr.typesOf env.reg s es = some ts →
      Expr.exactList env.reg es = true →
      ∃ vs, ArgsTyped vs ts ∧ Expr.evalXs env.reg r es = some vs ∧
        (∀ ws, Expr.SemList env r es ws ↔ ws = vs) ∧ ∀ e, ¬ Expr.ErrList env r es e
  | [], ts, ht, _ => by
    simp only [Expr.typesOf, Option.some.injEq] at ht
    subst ht
    exact ⟨[], trivial, rfl, fun ws => by simp only [Expr.SemList],
      fun e h => by simp only [Expr.ErrList] at h⟩
  | a :: as, ts, ht, hx => by
    obtain ⟨t, rest, hta, htas, rfl⟩ := Expr.typesOf_cons ht
    simp only [Expr.exactList, Bool.and_eq_true] at hx
    obtain ⟨v, hvt, hve, hvs⟩ := Expr.exact_sem hg hr a t hta hx.1
    obtain ⟨vs, hvst, hvse, hsl, hel⟩ := Expr.exact_list hg hr as rest htas hx.2
    refine ⟨v :: vs, ⟨hvt, hvst⟩, by simp only [Expr.evalXs, hve, hvse], fun ws => ?_, fun e he => ?_⟩
    · simp only [Expr.SemList]
      constructor
      · rintro ⟨v', rest', hv', hrest', rfl⟩
        rw [Except.ok.inj ((hvs _).1 hv'), (hsl _).1 hrest']
      · rintro rfl
        exact ⟨v, vs, (hvs _).2 rfl, (hsl _).2 rfl, rfl⟩
    · simp only [Expr.ErrList] at he
      rcases he with he | he
      · cases (hvs _).1 he
      · exact hel e he
end

end

/-! ## Queries -/

/-- A query of the exact fragment over a source table with schema `s`. -/
def Query.ExactIn (g : Registry) (q : Query) (s : Schema) : Prop :=
  q.OrderFree ∧ q.filter.typeOf g s = some .bool ∧ q.filter.exact g = true ∧
    (Expr.typesOf g s q.select).isSome = true ∧ Expr.exactList g q.select = true

def Query.exactB (g : Registry) (q : Query) (s : Schema) : Bool :=
  decide q.OrderFree && q.filter.typeOf g s == some .bool && q.filter.exact g &&
    (Expr.typesOf g s q.select).isSome && Expr.exactList g q.select

theorem Query.exactB_iff (g : Registry) (q : Query) (s : Schema) :
    q.exactB g s = true ↔ q.ExactIn g s := by
  simp [Query.exactB, Query.ExactIn, and_assoc]

/-- Schema of the result of a well-typed query. -/
def Query.outSchema (g : Registry) (q : Query) (s : Schema) : Option Schema :=
  Expr.typesOf g s q.select

/-- What an exact query does to one input row. -/
def rowResult (g : Registry) (q : Query) (r : Row) : Option Row :=
  match q.filter.evalX g r with
  | some (some (.bool true)) => Expr.evalXs g r q.select
  | _ => none

theorem argsTyped_hasSchema : ∀ {vs : List Value} {ts : List SqlType}, ArgsTyped vs ts →
    Row.HasSchema vs ts
  | [], [], _ => fun i t h => by simp at h
  | v :: vs, t :: ts, h => by
    intro i t' hi
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact ⟨v, rfl, h.1⟩
    | succ n =>
      simp only [List.getElem?_cons_succ] at hi
      simpa using argsTyped_hasSchema h.2 n t' hi

/-- One row of an exact query: exactly one result, no error, and the kept row has the
output schema. -/
theorem exact_row {env : Env} (hg : env.reg.Consistent) {q : Query} {s : Schema}
    (hq : q.ExactIn env.reg s) {r : Row} (hr : r.HasSchema s) :
    (∀ x, q.RowSem env r x ↔ x = rowResult env.reg q r) ∧ ¬ q.RowErr env r ∧
      ∀ out os, rowResult env.reg q r = some out → q.outSchema env.reg s = some os →
        Row.HasSchema out os := by
  obtain ⟨_, hft, hfx, hst, hsx⟩ := hq
  obtain ⟨ts, hts⟩ := Option.isSome_iff_exists.1 hst
  obtain ⟨v, hvt, hve, hvs⟩ := Expr.exact_sem hg hr q.filter _ hft hfx
  obtain ⟨out, hot, hoe, hsl, hel⟩ := Expr.exact_list hg hr q.select ts hts hsx
  obtain ⟨b, hb, hvb⟩ := Value.asBool_of_hasType hvt
  refine ⟨fun x => ?_, ?_, fun out' os hout hos => ?_⟩
  · simp only [Query.RowSem, rowResult, hve]
    constructor
    · rintro ⟨v', hv', hcase⟩
      cases (hvs _).1 hv'
      rcases hcase with ⟨htrue, out', hout', rfl⟩ | ⟨b', hb', hne, rfl⟩
      · rw [hb] at htrue
        cases htrue
        rw [(hsl _).1 hout', hvb]
        simp [Value.ofBool, hoe]
      · rw [hb] at hb'
        cases hb'
        subst hvb
        cases b with
        | none => rfl
        | some bb => cases bb <;> simp_all [Value.ofBool]
    · rintro rfl
      refine ⟨v, (hvs _).2 rfl, ?_⟩
      subst hvb
      cases b with
      | none => exact Or.inr ⟨none, hb, by simp, rfl⟩
      | some bb =>
        cases bb with
        | false => exact Or.inr ⟨some false, hb, by simp, rfl⟩
        | true => exact Or.inl ⟨hb, out, (hsl _).2 rfl, by simp [Value.ofBool, hoe]⟩
  · rintro (⟨e, he⟩ | ⟨v', e, hv', he⟩ | ⟨e, he⟩)
    · cases (hvs _).1 he
    · cases (hvs _).1 hv'
      rw [hb] at he
      cases he
    · exact hel e he
  · simp only [Query.outSchema, hts, Option.some.injEq] at hos
    subst hos
    simp only [rowResult] at hout
    split at hout
    · rw [hoe] at hout
      cases hout
      exact argsTyped_hasSchema hot
    · cases hout

theorem pointwise_fun {α β : Type} {R : α → β → Prop} {f : α → β} :
    ∀ {as : List α}, (∀ a ∈ as, ∀ b, R a b ↔ b = f a) →
      ∀ bs, Pointwise R as bs ↔ bs = as.map f
  | [], _, bs => by
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .nil
  | a :: as, h, bs => by
    have ih := pointwise_fun (R := R) (f := f) (as := as) (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
    constructor
    · intro hp
      cases hp with
      | cons hab hrest =>
        rw [(h a List.mem_cons_self _).1 hab, (ih _).1 hrest]
        rfl
    · rintro rfl
      exact .cons ((h a List.mem_cons_self _).2 rfl) ((ih _).2 rfl)

theorem pointwise_eq_map {α β : Type} {R : α → β → Prop} {f : α → β} :
    ∀ {as : List α} {bs : List β}, Pointwise R as bs → (∀ a ∈ as, ∀ b, R a b → b = f a) →
      bs = as.map f
  | _, _, .nil, _ => rfl
  | _, _, .cons hab hrest, h => by
    rw [h _ List.mem_cons_self _ hab,
      pointwise_eq_map hrest fun a ha => h a (List.mem_cons_of_mem _ ha)]
    rfl

/-- Successful results of a query whose rows each have one possible result. No typing and
no exactness of the functions is needed: this is the tool for proving a postcondition of
a concrete query (partial correctness) under approved assumptions. -/
theorem success_of_rowFun (env : Env) (q : Query) (hq : q.OrderFree) (db : Database)
    (rows : Table) (hrows : db q.source = some rows) (f : Row → Option Row)
    (hf : ∀ r ∈ rows, ∀ x, q.RowSem env r x → x = f r) (t : Table)
    (h : srcSem env q db (.success t)) : List.Perm (rows.filterMap f) t := by
  simp only [srcSem, hq, ↓reduceIte, srcCore, hrows, Option.some.injEq, reduceCtorEq,
    false_and, or_false] at h
  obtain ⟨rows', xs, t', rfl, hp, ho, hperm⟩ := h
  cases ho
  rw [pointwise_eq_map hp hf, List.filterMap_map] at hperm
  exact hperm

/-- Exact semantics with the canonical result `rows.filterMap (rowResult g q)`. -/
theorem exact_sem (env : Env) (hg : env.reg.Consistent) (q : Query) (s : Schema)
    (hq : q.ExactIn env.reg s) (db : Database) (rows : Table) (hrows : db q.source = some rows)
    (hsch : ∀ r ∈ rows, Row.HasSchema r s) :
    ∀ o, srcSem env q db o ↔
      ∃ t, o = .success t ∧ List.Perm (rows.filterMap (rowResult env.reg q)) t := by
  intro o
  have hpw := pointwise_fun (R := q.RowSem env) (f := rowResult env.reg q) (as := rows)
    (fun r hr => (exact_row hg hq (hsch r hr)).1)
  simp only [srcSem, hq.1, ↓reduceIte, srcCore, hrows, Option.some.injEq, reduceCtorEq, false_or]
  constructor
  · rintro (⟨rows', xs, t, rfl, hp, ho, hperm⟩ | ⟨_, rows', rfl, r, hr, herr⟩)
    · rw [(hpw xs).1 hp, List.filterMap_map] at hperm
      exact ⟨t, ho, hperm⟩
    · exact absurd herr (exact_row hg hq (hsch r hr)).2.1
  · rintro ⟨t, ho, hperm⟩
    refine Or.inl ⟨rows, rows.map (rowResult env.reg q), t, rfl, (hpw _).2 rfl, ho, ?_⟩
    rw [List.filterMap_map]
    exact hperm

/-- The table has the schema. -/
def Shaped (db : Database) (q : Query) (s : Schema) : Prop :=
  ∃ rows, db q.source = some rows ∧ ∀ r ∈ rows, Row.HasSchema r s

/-- N-03: on the exact fragment the model is deterministic up to bag equality and has
no failure outcome. -/
theorem exact_deterministic (env : Env) (hg : env.reg.Consistent) (q : Query) (s : Schema)
    (hq : q.ExactIn env.reg s) (db : Database) (hdb : Shaped db q s) :
    ∃ t₀, ∀ o, srcSem env q db o ↔ ∃ t, o = .success t ∧ List.Perm t₀ t := by
  obtain ⟨rows, hrows, hsch⟩ := hdb
  exact ⟨_, exact_sem env hg q s hq db rows hrows hsch⟩

/-- Bag observation: multiplicity of every row. -/
def bagObs (t : Table) : Row → Nat := fun r => t.count r

theorem exact_obs_deterministic (env : Env) (hg : env.reg.Consistent) (q : Query) (s : Schema)
    (hq : q.ExactIn env.reg s) (db : Database) (hdb : Shaped db q s) (o o' : Outcome Table)
    (h : srcSem env q db o) (h' : srcSem env q db o') : o.map bagObs = o'.map bagObs := by
  obtain ⟨t₀, ht₀⟩ := exact_deterministic env hg q s hq db hdb
  obtain ⟨t, rfl, hp⟩ := (ht₀ o).1 h
  obtain ⟨t', rfl, hp'⟩ := (ht₀ o').1 h'
  simp only [Outcome.map, Outcome.success.injEq]
  funext r
  simp only [bagObs]
  rw [← hp.count_eq, ← hp'.count_eq]

/-- N-03 / RV-05: for exact-fragment queries, model preservation under the bag
observation transfers to conforming, live engines — exactness is derived, not assumed. -/
theorem sql_preservation_transfer (env : Env) (hg : env.reg.Consistent) (qOld qNew : Query)
    (sOld sNew : Schema) (hOld : qOld.ExactIn env.reg sOld) (hNew : qNew.ExactIn env.reg sNew)
    (adm : Database → Prop)
    (hshape : ∀ db, adm db → Shaped db qOld sOld ∧ Shaped db qNew sNew)
    (rOld rNew : Semantics Database Table)
    (cOld : ∀ i o, rOld i o → srcSem env qOld i o) (cNew : ∀ i o, rNew i o → srcSem env qNew i o)
    (lOld : ∀ i, adm i → ∃ o, rOld i o) (lNew : ∀ i, adm i → ∃ o, rNew i o)
    (hpres : Preserves adm (srcSem env qOld) bagObs (srcSem env qNew) bagObs) :
    Preserves adm rOld bagObs rNew bagObs :=
  preserves_real_of_obsExact hpres
    (obsExact_of_conformance cOld lOld fun db ha o o' h h' =>
      exact_obs_deterministic env hg qOld sOld hOld db (hshape db ha).1 o o' h h')
    (obsExact_of_conformance cNew lNew fun db ha o o' h h' =>
      exact_obs_deterministic env hg qNew sNew hNew db (hshape db ha).2 o o' h h')

end Flowtract.Sql
