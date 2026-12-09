import Flowtract.Sql.Source

/-!
# Flowtract.Sql.Typing — type checking of expressions and its soundness

`Expr.typeOf g s e` is the type of `e` over a table with schema `s`, if `e` is well typed:
column references are in the schema, literals have their declared type, every call has a
usable registry entry and exactly one overload for the argument types, and the operands of
AND / OR are BOOL.

General theorems, for **every** consistent registry (so for every function added later):
* `Expr.type_sound` — a successful result of a well-typed expression on a row of the
  schema has the type computed by the checker;
* `Expr.type_progress` — a well-typed expression has a permitted result.
-/

namespace Flowtract.Sql

mutual
def Expr.typeOf (g : Registry) (s : Schema) : Expr → Option SqlType
  | .col i => s[i]?
  | .lit t v => if Value.HasType v t then some t else none
  | .call f args =>
    match g.find f.id, Expr.typesOf g s args with
    | some sp, some ts =>
      if sp.usable f then (sp.overloads.find? (·.params == ts)).map (·.ret) else none
    | _, _ => none
  | .conn _ a b =>
    match a.typeOf g s, b.typeOf g s with
    | some .bool, some .bool => some .bool
    | _, _ => none
def Expr.typesOf (g : Registry) (s : Schema) : List Expr → Option (List SqlType)
  | [] => some []
  | a :: as =>
    match a.typeOf g s, Expr.typesOf g s as with
    | some t, some ts => some (t :: ts)
    | _, _ => none
end

/-- What the checker establishes for a well-typed call. -/
theorem Expr.typeOf_call {g : Registry} {s : Schema} {f : FnRef} {args : List Expr}
    {t : SqlType} (h : (Expr.call f args).typeOf g s = some t) :
    ∃ sp ts o, g.find f.id = some sp ∧ Expr.typesOf g s args = some ts ∧ sp.usable f = true ∧
      o ∈ sp.overloads ∧ o.params = ts ∧ o.ret = t := by
  simp only [Expr.typeOf] at h
  cases hf : g.find f.id with
  | none => simp [hf] at h
  | some sp =>
    cases hts : Expr.typesOf g s args with
    | none => simp [hf, hts] at h
    | some ts =>
      simp only [hf, hts] at h
      by_cases hu : sp.usable f = true
      · simp only [hu, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨o, ho, hr⟩ := h
        exact ⟨sp, ts, o, rfl, rfl, hu, List.mem_of_find?_eq_some ho,
          by simpa using List.find?_some ho, hr⟩
      · simp [hu] at h

theorem Expr.typeOf_conn {g : Registry} {s : Schema} {c : Conn} {a b : Expr} {t : SqlType}
    (h : (Expr.conn c a b).typeOf g s = some t) :
    a.typeOf g s = some .bool ∧ b.typeOf g s = some .bool ∧ t = .bool := by
  simp only [Expr.typeOf] at h
  split at h
  · rename_i ha hb
    exact ⟨ha, hb, (Option.some.inj h).symm⟩
  · cases h

theorem Expr.typesOf_cons {g : Registry} {s : Schema} {a : Expr} {as : List Expr}
    {ts : List SqlType} (h : Expr.typesOf g s (a :: as) = some ts) :
    ∃ t rest, a.typeOf g s = some t ∧ Expr.typesOf g s as = some rest ∧ ts = t :: rest := by
  simp only [Expr.typesOf] at h
  split at h
  · rename_i ha has
    exact ⟨_, _, ha, has, (Option.some.inj h).symm⟩
  · cases h

/-- A successful result of a usable call has the type of the chosen overload. -/
theorem Registry.apply_typed {g : Registry} (hg : g.Consistent) {f : FnRef} {sp : FnSpec}
    (hf : g.find f.id = some sp) (hu : sp.usable f = true) {o : Overload} (ho : o ∈ sp.overloads)
    {c : Ctx} {vs : List Value} (ha : ArgsTyped vs o.params) {v : Value}
    (h : g.Apply c f vs (.ok v)) : Value.HasType v o.ret := by
  have hs := hg.of_usable hf hu
  rw [Registry.apply_usable hf hu] at h
  split at h
  · obtain ⟨spx, -, hsafe⟩ := h
    exact FnSpec.safe_typed hs spx c o vs v ho ha hsafe
  · exact hs.typed c o vs v ho ha h

/-- A usable, well-typed call has a permitted result. -/
theorem Registry.apply_total {g : Registry} (hg : g.Consistent) {f : FnRef} {sp : FnSpec}
    (hf : g.find f.id = some sp) (hu : sp.usable f = true) {o : Overload} (ho : o ∈ sp.overloads)
    (c : Ctx) {vs : List Value} (ha : ArgsTyped vs o.params) : ∃ res, g.Apply c f vs res := by
  have hs := hg.of_usable hf hu
  obtain ⟨r₀, hr₀⟩ := hs.total c vs ⟨o, ho, ha⟩
  cases hsafe : f.safe with
  | false => exact ⟨r₀, (Registry.apply_usable hf hu c vs r₀).2 (by simpa [hsafe] using hr₀)⟩
  | true =>
    have hu' := hu
    simp only [FnSpec.usable, hsafe, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hu'
    obtain ⟨spx, hspx⟩ := Option.isSome_iff_exists.1 hu'.2
    exact ⟨spx.apply r₀, (Registry.apply_usable hf hu c vs _).2
      (by simpa [hsafe] using ⟨spx, hspx, r₀, hr₀, rfl⟩)⟩

theorem Conn.strict_typed {c : Conn} {x y v : Value} (h : c.strict x y = .ok v) :
    Value.HasType v .bool := by
  unfold Conn.strict at h
  cases hx : x.asBool with
  | error e => simp [hx, bind, Except.bind] at h
  | ok p =>
    cases hy : y.asBool with
    | error e => simp [hx, hy, bind, Except.bind] at h
    | ok q =>
      simp only [hx, hy, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact Value.ofBool_hasType _

section
variable {env : Env} {s : Schema} {r : Row}

mutual
/-- Type soundness: a successful result of a well-typed expression has its type. -/
theorem Expr.type_sound (hg : env.reg.Consistent) (hr : r.HasSchema s) :
    ∀ (e : Expr) (t : SqlType), e.typeOf env.reg s = some t →
      ∀ v, e.Sem env r (.ok v) → Value.HasType v t
  | .col i, t, ht, v, h => by
    obtain ⟨w, hw, hwt⟩ := hr i t ht
    simp only [Expr.Sem, hw, Except.ok.injEq] at h
    subst h
    exact hwt
  | .lit t' w, t, ht, v, h => by
    simp only [Expr.typeOf] at ht
    split at ht
    · rename_i hw
      cases ht
      simp only [Expr.Sem, Except.ok.injEq] at h
      subst h
      exact hw
    · cases ht
  | .call f args, t, ht, v, h => by
    obtain ⟨sp, ts, o, hf, hts, hu, ho, hp, hret⟩ := Expr.typeOf_call ht
    simp only [Expr.Sem] at h
    rcases h with ⟨vs, hvs, hap⟩ | ⟨e, he, _⟩
    · subst hret
      exact Registry.apply_typed hg hf hu ho (hp ▸ Expr.types_sound hg hr args ts hts vs hvs) hap
    · cases he
  | .conn c a b, t, ht, v, h => by
    obtain ⟨_, _, rfl⟩ := Expr.typeOf_conn ht
    simp only [Expr.Sem] at h
    obtain ⟨ra, rb, _, _, hout⟩ := h
    rcases hout with ⟨e, _, he⟩ | ⟨_, hv⟩ | ⟨x, y, _, _, hv⟩
    · cases he
    · cases hv
      intro d hd; cases hd; trivial
    · exact Conn.strict_typed hv.symm
theorem Expr.types_sound (hg : env.reg.Consistent) (hr : r.HasSchema s) :
    ∀ (es : List Expr) (ts : List SqlType), Expr.typesOf env.reg s es = some ts →
      ∀ vs, Expr.SemList env r es vs → ArgsTyped vs ts
  | [], ts, ht, vs, h => by
    simp only [Expr.typesOf, Option.some.injEq] at ht
    simp only [Expr.SemList] at h
    subst ht; subst h
    trivial
  | a :: as, ts, ht, vs, h => by
    obtain ⟨t, rest, hta, htas, rfl⟩ := Expr.typesOf_cons ht
    simp only [Expr.SemList] at h
    obtain ⟨v, vrest, hv, hvs, rfl⟩ := h
    exact ⟨Expr.type_sound hg hr a t hta v hv, Expr.types_sound hg hr as rest htas vrest hvs⟩
end

mutual
/-- Progress: a well-typed expression has a permitted result. -/
theorem Expr.type_progress (hg : env.reg.Consistent) (hr : r.HasSchema s) :
    ∀ (e : Expr) (t : SqlType), e.typeOf env.reg s = some t → ∃ res, e.Sem env r res
  | .col i, t, ht => by
    obtain ⟨w, hw, -⟩ := hr i t ht
    exact ⟨.ok w, by simp only [Expr.Sem, hw]⟩
  | .lit _ w, _, _ => ⟨.ok w, by simp only [Expr.Sem]⟩
  | .call f args, t, ht => by
    obtain ⟨sp, ts, o, hf, hts, hu, ho, hp, -⟩ := Expr.typeOf_call ht
    rcases Expr.types_progress hg hr args ts hts with ⟨vs, hvs⟩ | ⟨e, he⟩
    · obtain ⟨res, hres⟩ := Registry.apply_total hg hf hu ho env.ctx
        (hp ▸ Expr.types_sound hg hr args ts hts vs hvs)
      exact ⟨res, by simp only [Expr.Sem]; exact Or.inl ⟨vs, hvs, hres⟩⟩
    · exact ⟨.error e, by simp only [Expr.Sem]; exact Or.inr ⟨e, rfl, he⟩⟩
  | .conn c a b, t, ht => by
    obtain ⟨hta, htb, -⟩ := Expr.typeOf_conn ht
    obtain ⟨ra, hra⟩ := Expr.type_progress hg hr a _ hta
    obtain ⟨rb, hrb⟩ := Expr.type_progress hg hr b _ htb
    cases ra with
    | error e =>
      exact ⟨.error e, by simp only [Expr.Sem]; exact ⟨_, _, hra, hrb, Or.inl ⟨e, Or.inl rfl, rfl⟩⟩⟩
    | ok x =>
      cases rb with
      | error e =>
        exact ⟨.error e, by
          simp only [Expr.Sem]; exact ⟨_, _, hra, hrb, Or.inl ⟨e, Or.inr rfl, rfl⟩⟩⟩
      | ok y =>
        exact ⟨c.strict x y, by
          simp only [Expr.Sem]; exact ⟨_, _, hra, hrb, Or.inr (Or.inr ⟨x, y, rfl, rfl, rfl⟩)⟩⟩
theorem Expr.types_progress (hg : env.reg.Consistent) (hr : r.HasSchema s) :
    ∀ (es : List Expr) (ts : List SqlType), Expr.typesOf env.reg s es = some ts →
      (∃ vs, Expr.SemList env r es vs) ∨ (∃ e, Expr.ErrList env r es e)
  | [], _, _ => Or.inl ⟨[], by simp only [Expr.SemList]⟩
  | a :: as, ts, ht => by
    obtain ⟨t, rest, hta, htas, rfl⟩ := Expr.typesOf_cons ht
    obtain ⟨ra, hra⟩ := Expr.type_progress hg hr a t hta
    cases ra with
    | error e => exact Or.inr ⟨e, by simp only [Expr.ErrList]; exact Or.inl hra⟩
    | ok v =>
      rcases Expr.types_progress hg hr as rest htas with ⟨vs, hvs⟩ | ⟨e, he⟩
      · exact Or.inl ⟨v :: vs, by simp only [Expr.SemList]; exact ⟨v, vs, hra, hvs, rfl⟩⟩
      · exact Or.inr ⟨e, by simp only [Expr.ErrList]; exact Or.inr he⟩
end

end

end Flowtract.Sql
