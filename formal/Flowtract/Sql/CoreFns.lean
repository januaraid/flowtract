import Flowtract.Sql.Registry

/-!
# Flowtract.Sql.CoreFns — builders for strict functions and the core registry

## Builders
Most scalar functions are **strict**: a NULL argument gives NULL, and otherwise the result
depends on the non-NULL arguments only. `FnSpec.ofStrict1` / `FnSpec.ofStrict2` build the
entry of such a function from a function on non-NULL values, and
`ofStrict1_consistent` / `ofStrict2_consistent` reduce the consistency of the entry to
three facts about that function on well-typed non-NULL arguments: the result type, where
it fails, and — for `FailureMode.exactly` — that it always fails there. NULL handling,
totality and determinism never have to be proved again.

## Core registry (`Registry.core`)
The operators of the first fragment and one function with a `SAFE.` variant:

| id | signature | meaning | failure |
|---|---|---|---|
| `$add` | (INT64, INT64) → INT64 | sum | overflow of INT64 is an error |
| `$equal` | (INT64, INT64) → BOOL, (BOOL, BOOL) → BOOL | equality | never |
| `$less` | (INT64, INT64) → BOOL, (BOOL, BOOL) → BOOL | order; FALSE < TRUE | never |
| `$not` | (BOOL) → BOOL | negation | never |
| `$is_null` | (INT64) → BOOL, (BOOL) → BOOL | TRUE for NULL, else FALSE (not strict) | never |
| `ABS` | (INT64) → INT64 | absolute value | the least INT64 is an error; `SAFE.ABS` gives NULL |

All but `$is_null` return NULL on a NULL argument. Operators have no `SAFE.` variant.
`core_consistent` proves the consistency of every entry.
-/

namespace Flowtract.Sql

/-! ## Strict functions -/

def strict1 (f : Datum → Res) : List Value → Res
  | [some a] => f a
  | [none] => .ok none
  | _ => .error .typeMismatch

def strict2 (f : Datum → Datum → Res) : List Value → Res
  | [some a, some b] => f a b
  | [_, _] => .ok none
  | _ => .error .typeMismatch

theorem argsTyped1 {vs : List Value} {t : SqlType} (h : ArgsTyped vs [t]) :
    ∃ a : Value, vs = [a] ∧ Value.HasType a t := by
  match vs, h with
  | [a], h => exact ⟨a, rfl, h.1⟩

theorem argsTyped2 {vs : List Value} {t₁ t₂ : SqlType} (h : ArgsTyped vs [t₁, t₂]) :
    ∃ a b : Value, vs = [a, b] ∧ Value.HasType a t₁ ∧ Value.HasType b t₂ := by
  match vs, h with
  | [a, b], h => exact ⟨a, b, rfl, h.1, h.2.1⟩

def FnSpec.ofStrict1 (id : FnId) (os : List Overload) (f : Datum → Res) (failure : FailureMode)
    (errs : Datum → Prop) (safe : Option SafeSpec) (basis : Basis) : FnSpec :=
  { id := id, overloads := os, sem := .fn (strict1 f), nulls := .strict, failure := failure,
    errors := fun _ vs => ∃ a, vs = [some a] ∧ errs a, safe := safe, status := .full,
    basis := basis }

def FnSpec.ofStrict2 (id : FnId) (os : List Overload) (f : Datum → Datum → Res)
    (failure : FailureMode) (errs : Datum → Datum → Prop) (safe : Option SafeSpec)
    (basis : Basis) : FnSpec :=
  { id := id, overloads := os, sem := .fn (strict2 f), nulls := .strict, failure := failure,
    errors := fun _ vs => ∃ a b, vs = [some a, some b] ∧ errs a b, safe := safe,
    status := .full, basis := basis }

/-- Consistency of a strict unary entry from facts about non-NULL arguments. -/
theorem FnSpec.ofStrict1_consistent (id : FnId) (os : List Overload) (f : Datum → Res)
    (failure : FailureMode) (errs : Datum → Prop) (safe : Option SafeSpec) (basis : Basis)
    (hne : os ≠ []) (hnd : (os.map (·.params)).Nodup) (hb : basis.Recorded)
    (h : ∀ o ∈ os, ∃ t, o.params = [t] ∧ ∀ a : Datum, a.HasType t →
      (∀ v, f a = .ok v → Value.HasType v o.ret) ∧
      (∀ e, f a = .error e → failure ≠ .never ∧ errs a) ∧
      (failure = .exactly → errs a → ∀ v, f a ≠ .ok v)) :
    (FnSpec.ofStrict1 id os f failure errs safe basis).Consistent where
  overloads_nonempty := hne
  overloads_unique := hnd
  basis := hb
  total := fun _ vs _ => ⟨_, rfl⟩
  typed := by
    intro c o vs v ho ha hr
    obtain ⟨t, hp, hf⟩ := h o ho
    rw [hp] at ha
    obtain ⟨a, rfl, hat⟩ := argsTyped1 ha
    cases a with
    | none => cases (show Except.ok v = Except.ok none from hr); exact Value.null_hasType _
    | some d => exact (hf d (hat d rfl)).1 v (show f d = .ok v from hr.symm)
  strict := by
    rintro - c vs res ⟨o, ho, ha⟩ hn hr
    obtain ⟨t, hp, -⟩ := h o ho
    rw [hp] at ha
    obtain ⟨a, rfl, -⟩ := argsTyped1 ha
    have : a = none := by simpa using (List.mem_singleton.1 hn).symm
    subst this
    exact hr
  errors_sound := by
    rintro c vs e ⟨o, ho, ha⟩ hr
    obtain ⟨t, hp, hf⟩ := h o ho
    rw [hp] at ha
    obtain ⟨a, rfl, hat⟩ := argsTyped1 ha
    cases a with
    | none => cases (show Except.error e = Except.ok none from hr)
    | some d =>
      obtain ⟨h1, h2⟩ := (hf d (hat d rfl)).2.1 e (show f d = .error e from hr.symm)
      exact ⟨h1, d, rfl, h2⟩
  errors_exact := by
    rintro hx c vs v ⟨o, ho, ha⟩ ⟨d, rfl, hd⟩ hr
    obtain ⟨t, hp, hf⟩ := h o ho
    rw [hp] at ha
    obtain ⟨a, ha', hat⟩ := argsTyped1 ha
    cases ha'
    exact (hf d (hat d rfl)).2.2 hx hd v (show f d = .ok v from hr.symm)

/-- Consistency of a strict binary entry from facts about non-NULL arguments. -/
theorem FnSpec.ofStrict2_consistent (id : FnId) (os : List Overload) (f : Datum → Datum → Res)
    (failure : FailureMode) (errs : Datum → Datum → Prop) (safe : Option SafeSpec)
    (basis : Basis) (hne : os ≠ []) (hnd : (os.map (·.params)).Nodup) (hb : basis.Recorded)
    (h : ∀ o ∈ os, ∃ t₁ t₂, o.params = [t₁, t₂] ∧ ∀ a b : Datum, a.HasType t₁ → b.HasType t₂ →
      (∀ v, f a b = .ok v → Value.HasType v o.ret) ∧
      (∀ e, f a b = .error e → failure ≠ .never ∧ errs a b) ∧
      (failure = .exactly → errs a b → ∀ v, f a b ≠ .ok v)) :
    (FnSpec.ofStrict2 id os f failure errs safe basis).Consistent where
  overloads_nonempty := hne
  overloads_unique := hnd
  basis := hb
  total := fun _ vs _ => ⟨_, rfl⟩
  typed := by
    intro c o vs v ho ha hr
    obtain ⟨t₁, t₂, hp, hf⟩ := h o ho
    rw [hp] at ha
    obtain ⟨a, b, rfl, hat, hbt⟩ := argsTyped2 ha
    cases a with
    | none => cases (show Except.ok v = Except.ok none from hr); exact Value.null_hasType _
    | some d =>
      cases b with
      | none => cases (show Except.ok v = Except.ok none from hr); exact Value.null_hasType _
      | some d' => exact (hf d d' (hat d rfl) (hbt d' rfl)).1 v (show f d d' = .ok v from hr.symm)
  strict := by
    rintro - c vs res ⟨o, ho, ha⟩ hn hr
    obtain ⟨t₁, t₂, hp, -⟩ := h o ho
    rw [hp] at ha
    obtain ⟨a, b, rfl, -, -⟩ := argsTyped2 ha
    cases a with
    | none => exact hr
    | some d =>
      cases b with
      | none => exact hr
      | some d' => simp at hn
  errors_sound := by
    rintro c vs e ⟨o, ho, ha⟩ hr
    obtain ⟨t₁, t₂, hp, hf⟩ := h o ho
    rw [hp] at ha
    obtain ⟨a, b, rfl, hat, hbt⟩ := argsTyped2 ha
    cases a with
    | none => cases (show Except.error e = Except.ok none from hr)
    | some d =>
      cases b with
      | none => cases (show Except.error e = Except.ok none from hr)
      | some d' =>
        obtain ⟨h1, h2⟩ := (hf d d' (hat d rfl) (hbt d' rfl)).2.1 e
          (show f d d' = .error e from hr.symm)
        exact ⟨h1, d, d', rfl, h2⟩
  errors_exact := by
    rintro hx c vs v ⟨o, ho, ha⟩ ⟨d, d', rfl, hd⟩ hr
    obtain ⟨t₁, t₂, hp, hf⟩ := h o ho
    rw [hp] at ha
    obtain ⟨a, b, hab, hat, hbt⟩ := argsTyped2 ha
    cases hab
    exact (hf d d' (hat d rfl) (hbt d' rfl)).2.2 hx hd v (show f d d' = .ok v from hr.symm)

/-! ## Core entries -/

def operatorsBasis (anchor : String) : Basis :=
  { url := "https://cloud.google.com/bigquery/docs/reference/standard-sql/operators",
    anchor := anchor, retrieved := "2026-12-10",
    contentDigest := "sha256:11bc72095f4c60ba6a3abc001bbdcf3370ffa721cc7031ca70198460b2893e93",
    external := [] }

theorem operatorsBasis_recorded (anchor : String) : (operatorsBasis anchor).Recorded := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [operatorsBasis] <;> decide

def absBasis : Basis :=
  { url := "https://cloud.google.com/bigquery/docs/reference/standard-sql/mathematical_functions",
    anchor := "abs", retrieved := "2026-12-10",
    contentDigest := "sha256:38b36642f6cf18d4c5ff2ff7e9a5523d5b152ebba0a3b2b67d9d8e57537cddb4",
    external :=
      ["SAFE. prefix: https://cloud.google.com/bigquery/docs/reference/standard-sql/functions-reference#safe_prefix sha256:fa6a53da94567afaedbf74760cb910ce75f8884e02f0688fa299bc71f3ac0636"] }

def addD : Datum → Datum → Res
  | .int x, .int y => if InInt64 (x + y) then .ok (Value.int (x + y)) else .error .overflow
  | _, _ => .error .typeMismatch

def addErr : Datum → Datum → Prop
  | .int x, .int y => ¬ InInt64 (x + y)
  | _, _ => False

def equalD : Datum → Datum → Res
  | .int x, .int y => .ok (Value.bool (decide (x = y)))
  | .bool a, .bool b => .ok (Value.bool (a == b))
  | _, _ => .error .typeMismatch

def lessD : Datum → Datum → Res
  | .int x, .int y => .ok (Value.bool (decide (x < y)))
  | .bool a, .bool b => .ok (Value.bool (!a && b))
  | _, _ => .error .typeMismatch

def notD : Datum → Res
  | .bool b => .ok (Value.bool !b)
  | _ => .error .typeMismatch

def absD : Datum → Res
  | .int x => if InInt64 (Int.natAbs x) then .ok (Value.int (Int.natAbs x)) else .error .overflow
  | _ => .error .typeMismatch

def absErr : Datum → Prop
  | .int x => ¬ InInt64 (Int.natAbs x)
  | _ => False

def isNullFn : List Value → Res
  | [v] => .ok (Value.bool v.isNone)
  | _ => .error .typeMismatch

def intInt (ret : SqlType) : Overload := ⟨[.int64, .int64], ret⟩
def boolBool (ret : SqlType) : Overload := ⟨[.bool, .bool], ret⟩

def addSpec : FnSpec :=
  .ofStrict2 "$add" [intInt .int64] addD .exactly addErr none (operatorsBasis "arithmetic_operators")

def equalSpec : FnSpec :=
  .ofStrict2 "$equal" [intInt .bool, boolBool .bool] equalD .never (fun _ _ => False) none
    (operatorsBasis "comparison_operators")

def lessSpec : FnSpec :=
  .ofStrict2 "$less" [intInt .bool, boolBool .bool] lessD .never (fun _ _ => False) none
    (operatorsBasis "comparison_operators")

def notSpec : FnSpec :=
  .ofStrict1 "$not" [⟨[.bool], .bool⟩] notD .never (fun _ => False) none
    (operatorsBasis "logical_operators")

def isNullSpec : FnSpec :=
  { id := "$is_null", overloads := [⟨[.int64], .bool⟩, ⟨[.bool], .bool⟩], sem := .fn isNullFn,
    nulls := .custom, failure := .never, errors := fun _ _ => False, safe := none,
    status := .full, basis := operatorsBasis "is_operators" }

def absSpec : FnSpec :=
  .ofStrict1 "ABS" [⟨[.int64], .int64⟩] absD .exactly absErr (some ⟨[.overflow]⟩) absBasis

theorem boolValue_hasType (b : Bool) : Value.HasType (Value.bool b) .bool := by
  intro d h; cases h; trivial

theorem addSpec_consistent : addSpec.Consistent := by
  refine FnSpec.ofStrict2_consistent _ _ _ _ _ _ _ (by decide) (by decide) (by decide) ?_
  intro o ho
  have : o = intInt .int64 := by simpa using ho
  subst this
  refine ⟨.int64, .int64, rfl, fun a b ha hb => ?_⟩
  cases a <;> cases b <;> simp only [Datum.HasType] at ha hb
  rename_i x y
  by_cases hxy : InInt64 (x + y)
  · refine ⟨fun v hv => ?_, fun e he => ?_, fun _ herr => absurd hxy herr⟩
    · simp only [addD, hxy, ↓reduceIte, Except.ok.injEq] at hv
      subst hv
      intro d hd; cases hd; exact hxy
    · simp [addD, hxy] at he
  · exact ⟨fun v hv => by simp [addD, hxy] at hv, fun e _ => ⟨by decide, hxy⟩,
      fun _ _ v hv => by simp [addD, hxy] at hv⟩

theorem cmp_consistent (id : FnId) (f : Datum → Datum → Res) (anchor : String)
    (hi : ∀ x y, ∃ b, f (.int x) (.int y) = .ok (Value.bool b))
    (hb : ∀ x y, ∃ b, f (.bool x) (.bool y) = .ok (Value.bool b)) :
    (FnSpec.ofStrict2 id [intInt .bool, boolBool .bool] f .never (fun _ _ => False) none
      (operatorsBasis anchor)).Consistent := by
  refine FnSpec.ofStrict2_consistent _ _ _ _ _ _ _ (by decide) (by decide)
    (operatorsBasis_recorded anchor) ?_
  intro o ho
  have : o = intInt .bool ∨ o = boolBool .bool := by simpa using ho
  rcases this with rfl | rfl
  · refine ⟨.int64, .int64, rfl, fun a b ha hb' => ?_⟩
    cases a <;> cases b <;> simp only [Datum.HasType] at ha hb'
    rename_i x y
    obtain ⟨bv, hbv⟩ := hi x y
    refine ⟨fun v hv => ?_, fun e he => ?_, fun h => nomatch h⟩
    · rw [hbv] at hv; cases hv; exact boolValue_hasType _
    · rw [hbv] at he; cases he
  · refine ⟨.bool, .bool, rfl, fun a b ha hb' => ?_⟩
    cases a <;> cases b <;> simp only [Datum.HasType] at ha hb'
    rename_i x y
    obtain ⟨bv, hbv⟩ := hb x y
    refine ⟨fun v hv => ?_, fun e he => ?_, fun h => nomatch h⟩
    · rw [hbv] at hv; cases hv; exact boolValue_hasType _
    · rw [hbv] at he; cases he

theorem equalSpec_consistent : equalSpec.Consistent :=
  cmp_consistent _ _ _ (fun _ _ => ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩)

theorem lessSpec_consistent : lessSpec.Consistent :=
  cmp_consistent _ _ _ (fun _ _ => ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩)

theorem notSpec_consistent : notSpec.Consistent := by
  refine FnSpec.ofStrict1_consistent _ _ _ _ _ _ _ (by decide) (by decide) (by decide) ?_
  intro o ho
  have : o = ⟨[.bool], .bool⟩ := by simpa using ho
  subst this
  refine ⟨.bool, rfl, fun a ha => ?_⟩
  cases a <;> simp only [Datum.HasType] at ha
  refine ⟨fun v hv => ?_, fun e he => ?_, fun h => nomatch h⟩
  · cases hv
    exact boolValue_hasType _
  · cases he

theorem absSpec_consistent : absSpec.Consistent := by
  refine FnSpec.ofStrict1_consistent _ _ _ _ _ _ _ (by decide) (by decide) (by decide) ?_
  intro o ho
  have : o = ⟨[.int64], .int64⟩ := by simpa using ho
  subst this
  refine ⟨.int64, rfl, fun a ha => ?_⟩
  cases a <;> simp only [Datum.HasType] at ha
  rename_i x
  by_cases hx : InInt64 (Int.natAbs x)
  · refine ⟨fun v hv => ?_, fun e he => ?_, fun _ herr => absurd hx herr⟩
    · simp only [absD, hx, ↓reduceIte, Except.ok.injEq] at hv
      subst hv
      intro d hd; cases hd; exact hx
    · simp [absD, hx] at he
  · exact ⟨fun v hv => by simp [absD, hx] at hv, fun e _ => ⟨by decide, hx⟩,
      fun _ _ v hv => by simp [absD, hx] at hv⟩

theorem isNullSpec_consistent : isNullSpec.Consistent where
  overloads_nonempty := by decide
  overloads_unique := by decide
  basis := by decide
  total := fun _ vs _ => ⟨_, rfl⟩
  strict := fun h => nomatch h
  typed := by
    rintro c o vs v ho ha hr
    have : o = ⟨[.int64], .bool⟩ ∨ o = ⟨[.bool], .bool⟩ := by simpa [isNullSpec] using ho
    rcases this with rfl | rfl <;>
    · obtain ⟨a, rfl, -⟩ := argsTyped1 ha
      cases (show Except.ok v = Except.ok (Value.bool a.isNone) from hr)
      exact boolValue_hasType _
  errors_sound := by
    rintro c vs e ⟨o, ho, ha⟩ hr
    have : o = ⟨[.int64], .bool⟩ ∨ o = ⟨[.bool], .bool⟩ := by simpa [isNullSpec] using ho
    rcases this with rfl | rfl <;>
    · obtain ⟨a, rfl, -⟩ := argsTyped1 ha
      cases (show Except.error e = Except.ok (Value.bool a.isNone) from hr)
  errors_exact := fun h => nomatch h

/-- The core registry. -/
def Registry.core : Registry :=
  ⟨[addSpec, equalSpec, lessSpec, notSpec, isNullSpec, absSpec]⟩

theorem core_consistent : Registry.core.Consistent where
  ids_unique := by decide
  specs := by
    intro s hs _
    simp only [Registry.core, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact addSpec_consistent
    · exact equalSpec_consistent
    · exact lessSpec_consistent
    · exact notSpec_consistent
    · exact isNullSpec_consistent
    · exact absSpec_consistent

/-- The registry contains the core entries unchanged (it may contain more). -/
def Registry.IncludesCore (g : Registry) : Prop :=
  ∀ s ∈ Registry.core.specs, g.find s.id = some s

theorem core_includesCore : Registry.core.IncludesCore := by
  intro s hs
  simp only [Registry.core, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## `SAFE.ABS` (the `SAFE.` variant of a core entry, derived by the registry) -/

/-- `SAFE.ABS` of the least INT64 is NULL, where `ABS` fails. -/
theorem safe_abs_min (c : Ctx) :
    Registry.core.Apply c ⟨"ABS", false⟩ [Value.int int64Min] (.error .overflow) ∧
    ∀ res, Registry.core.Apply c ⟨"ABS", true⟩ [Value.int int64Min] res ↔ res = .ok none := by
  refine ⟨rfl, fun res => ?_⟩
  show (∃ r₀, r₀ = Except.error SqlError.overflow ∧ res = _) ↔ _
  constructor
  · rintro ⟨_, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨_, rfl, rfl⟩

end Flowtract.Sql
