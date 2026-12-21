import Flowtract.GoogleSql.Registry

/-!
# Flowtract.GoogleSql.CoreFns — builders for strict functions and the core registry

## Builders
Most scalar functions are eager and **NULL-strict**: a NULL argument gives NULL, and
otherwise the result depends on the non-NULL arguments only. `SigSpec.ofStrict1` /
`SigSpec.ofStrict2` build the signature entry of such a function from a function on
non-NULL values, and `ofStrict1_consistent` / `ofStrict2_consistent` reduce its consistency
to three facts about that function on well-typed non-NULL arguments: the result type,
where it fails, and — for `FailureMode.exactly` — that it always fails there. NULL
handling, argument errors, totality and determinism never have to be proved again.
`SigSpec.eager_consistent` is the same reduction for any eager entry.

## Core registry (`Registry.core`)

| id | signature entries | meaning | failure | all official signatures? |
|---|---|---|---|---|
| `$add` | INT64, INT64 → INT64 | sum | overflow of INT64 is an error | no |
| `$equal` | INT64, INT64 → BOOL; BOOL, BOOL → BOOL | equality | never | no |
| `$less` | INT64, INT64 → BOOL; BOOL, BOOL → BOOL | order; FALSE < TRUE | never | no |
| `$not` | BOOL → BOOL | negation | never | yes |
| `$is_null` | T → BOOL for every type T | TRUE for NULL, else FALSE (not NULL-strict) | never | yes |
| `ABS` | INT64 → INT64 | absolute value | the least INT64 is an error; `SAFE.ABS` gives NULL | no |
| `$and`, `$or` | BOOL, BOOL → BOOL | three-valued connective; **form** | never | yes |

`$and` / `$or` are forms: the evaluation order of the operands is not fixed and
evaluation can be skipped (`Conn.Out`). So `FALSE AND <error>` may give FALSE or the error,
and `NULL AND <error>` may give NULL or the error.

## AND, OR and run-time errors: the policy (owner decision of the ninth directive, 1.5)

**No evaluation order is assumed.** The model contains every outcome the engine may
produce under its specification, and a property that is verified has to hold for every
permitted outcome. So where the documentation leaves it open whether an operand is
evaluated, both results are permitted: the error of the operand, and the result without
it.

**What the documentation guarantees, and what it does not** (read on 2026-12-14; the
survey with the sources is `research/googlesql-analyzer/bigquery-e3/README.md`). It
guarantees the three-valued truth table of AND, OR and NOT. About evaluation it says only
that the order of the operands of AND and OR may change and that an evaluation may be
skipped when it is unnecessary. It does not say in which order operands are evaluated,
when an evaluation is "unnecessary" (for the value of the expression, or for whether a
row of a WHERE is kept), or that an error of an operand that need not be evaluated is
suppressed. There is no guarantee of left-to-right short-circuit evaluation and none that
an evaluation is skipped. The guarantee "behaves as if evaluated left to right up to the
chosen result" exists for the conditional expressions (CASE, IF, COALESCE, …) only, not
for AND and OR.

**The rule** (`Conn.Out`), for results `ra`, `rb` of the operands:

1. an error of an operand may be the result (it may always surface);
2. a deciding operand (FALSE for AND, TRUE for OR) may decide alone, whatever the other
   operand does;
3. next to a NULL operand the error of the other operand may be left out, the result
   being NULL;
4. two values are combined by the truth table, and nothing else is permitted.

So `TRUE AND <error>` and `FALSE OR <error>` have the error as their only result: the
value of the expression depends on the failing operand.

**Where a WHERE and a select list differ.** In a WHERE only "is the result TRUE" matters,
so an evaluation whose value cannot make the result TRUE is unnecessary for the rows that
are kept: `NULL AND e` is never TRUE whatever `e` is. In a select list the value itself is
needed, and `NULL AND e` is NULL or FALSE depending on `e`. The rule is one rule for both
places (it does not depend on the context): it permits NULL next to an error everywhere,
which is more than a select list was observed to do, and never less.

**AND and OR were examined separately; what was observed** (finite, one development
environment, small tables; never a proof — the cases and results are in
`research/googlesql-analyzer/bigquery-e3`, 232 statements run twice, none outside this
rule):

* AND, rule 3: `WHERE keep AND ABS(x) = 1` with `keep` NULL on the row where the other
  operand fails succeeded with the row dropped (first seen in E2, seen again with other
  tables, another failing expression, CREATE TABLE AS and literals). In a select list the
  same expression always failed. The order as written and the content of the table both
  changed the result: no order can be assumed.
* OR, rule 3: `NULL OR <error>` written directly always failed (in a WHERE the row is
  kept if the other operand is TRUE, so its evaluation is necessary — the two connectives
  are **not** symmetric there). But `WHERE NOT (p OR ABS(x) = 1)` with `p` NULL on the
  failing row **succeeded**, the row dropped: `NOT (NULL OR e)` is never TRUE whatever `e`
  is. Negation is eager in this model (an error of its operand is its error), so this
  successful run is permitted only because `NULL OR <error>` may be NULL. The freedom of
  rule 3 for OR is therefore no longer a judgement by symmetry: without it the model
  would exclude a run that was observed (one case, in both runs).
* Rules 1, 2 and 4: `TRUE AND <error>`, `FALSE OR <error>` and two failing operands
  always failed; a deciding operand next to an error was seen both to decide and to fail.

A model that permits only the failure where a run can succeed would say "cannot succeed"
of a run that succeeds, and a statement about successful runs would hold of it vacuously:
this is why a rule that is too narrow is a matter of soundness, and why the rule is wider
than what was observed directly (for example NULL for `NULL OR <error>` outside a NOT),
never narrower.

**What remains trusted** (`TrustBoundary`). That BigQuery produces no outcome outside
this rule is not proved and cannot be read from the documentation: the documentation does
not bound what "unnecessary" means, so it does not exclude an engine that skips an
evaluation by reasoning about a whole expression (for example dropping a row for
`e AND NOT e`, which is never TRUE, without the error of `e`). Such a run was not
observed (those statements failed) and the rule does not permit it; if an engine does it,
the rule is too narrow there. The enumeration the comparison was made with is a
hand-written copy of this rule, not the Lean definition.

Operators have no `SAFE.` variant. `core_consistent` proves the consistency of every entry.
-/

namespace Flowtract.GoogleSql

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

theorem resTyped2 {rs : List Res} {t₁ t₂ : SqlType} (h : ResTyped rs [t₁, t₂]) :
    ∃ a b : Res, rs = [a, b] ∧ (∀ v, a = .ok v → Value.HasType v t₁) ∧
      (∀ v, b = .ok v → Value.HasType v t₂) := by
  match rs, h with
  | [a, b], h => exact ⟨a, b, rfl, h.1, h.2.1⟩

theorem SigSpec.consistent_of_scalar {s : SigSpec} (hs : s.body.isScalar = true)
    (h : s.ScalarConsistent) : s.Consistent := by
  unfold SigSpec.Consistent
  cases hb : s.body with
  | eager _ => simpa [hb] using h
  | form _ _ => simpa [hb] using h
  | aggregate _ => simp [hb, FnBody.isScalar] at hs

/-- Consistency of an eager entry from facts about argument **values**: argument errors
and the calling convention are handled once, here. -/
theorem SigSpec.eager_consistent (s : SigSpec) (sem : Signature → FnSem) (hb : s.body = .eager sem)
    (typed : ∀ o c vs v, s.covers o = true → ArgsTyped vs o.params → (sem o).Rel c vs (.ok v) →
      Value.HasType v o.ret)
    (total : ∀ o c vs, s.covers o = true → ArgsTyped vs o.params → ∃ res, (sem o).Rel c vs res)
    (strict : s.nulls = .strict → ∀ o c vs res, s.covers o = true → ArgsTyped vs o.params →
      none ∈ vs → (sem o).Rel c vs res → res = .ok none)
    (errors_sound : ∀ o c vs e, s.covers o = true → ArgsTyped vs o.params →
      (sem o).Rel c vs (.error e) → s.failure ≠ .never ∧ s.errors o c vs)
    (errors_exact : s.failure = .exactly → ∀ o c vs v, s.covers o = true →
      ArgsTyped vs o.params → s.errors o c vs → ¬ (sem o).Rel c vs (.ok v)) :
    s.ScalarConsistent where
  typed := by
    intro o c rs v hc ha hr
    rw [hb] at hr
    rcases hr with ⟨vs, rfl, hr⟩ | ⟨e, _, he⟩
    · exact typed o c vs v hc (resTyped_okAll.1 ha) hr
    · cases he
  total := by
    intro o c rs hc ha
    rw [hb]
    rcases res_cases rs with ⟨vs, rfl⟩ | ⟨e, he⟩
    · obtain ⟨res, hres⟩ := total o c vs hc (resTyped_okAll.1 ha)
      exact ⟨res, Or.inl ⟨vs, rfl, hres⟩⟩
    · exact ⟨.error e, Or.inr ⟨e, he, rfl⟩⟩
  strict := by
    intro hn o c vs res hc ha hnull hr
    rw [hb] at hr
    exact strict hn o c vs res hc ha hnull ((eagerLift_okAll _ vs res).1 hr)
  errors_sound := by
    intro o c vs e hc ha hr
    rw [hb] at hr
    exact errors_sound o c vs e hc ha ((eagerLift_okAll _ vs _).1 hr)
  errors_exact := by
    intro hx o c vs v hc ha he hr
    rw [hb] at hr
    exact errors_exact hx o c vs v hc ha he ((eagerLift_okAll _ vs _).1 hr)
  form_values := by
    intro rule f hf
    rw [hb] at hf
    cases hf

def SigSpec.ofStrict1 (label : String) (o : Signature) (f : Datum → Res) (failure : FailureMode)
    (errs : Datum → Prop) (safe : Option SafeSpec) : SigSpec :=
  { label := label, covers := (· == o), body := .eager (fun _ => .fn (strict1 f)),
    nulls := .strict, failure := failure, errors := fun _ _ vs => ∃ a, vs = [some a] ∧ errs a,
    safe := safe, status := .full }

def SigSpec.ofStrict2 (label : String) (o : Signature) (f : Datum → Datum → Res)
    (failure : FailureMode) (errs : Datum → Datum → Prop) (safe : Option SafeSpec) : SigSpec :=
  { label := label, covers := (· == o), body := .eager (fun _ => .fn (strict2 f)),
    nulls := .strict, failure := failure,
    errors := fun _ _ vs => ∃ a b, vs = [some a, some b] ∧ errs a b, safe := safe,
    status := .full }

/-- Consistency of a strict unary entry from facts about non-NULL arguments. -/
theorem SigSpec.ofStrict1_consistent (label : String) (o : Signature) (f : Datum → Res)
    (failure : FailureMode) (errs : Datum → Prop) (safe : Option SafeSpec)
    (h : ∃ t, o.params = [t] ∧ ∀ a : Datum, a.HasType t →
      (∀ v, f a = .ok v → Value.HasType v o.ret) ∧
      (∀ e, f a = .error e → failure ≠ .never ∧ errs a) ∧
      (failure = .exactly → errs a → ∀ v, f a ≠ .ok v)) :
    (SigSpec.ofStrict1 label o f failure errs safe).ScalarConsistent := by
  obtain ⟨t, hp, hf⟩ := h
  refine SigSpec.eager_consistent _ _ rfl ?_ (fun _ _ _ _ _ => ⟨_, rfl⟩) ?_ ?_ ?_
  · intro o' c vs v hc ha hr
    cases (beq_iff_eq.1 hc : o' = o)
    rw [hp] at ha
    obtain ⟨a, rfl, hat⟩ := argsTyped1 ha
    cases a with
    | none => cases (show Except.ok v = Except.ok none from hr); exact Value.null_hasType _
    | some d => exact (hf d (hat d rfl)).1 v (show f d = .ok v from hr.symm)
  · intro _ o' c vs res hc ha hn hr
    cases (beq_iff_eq.1 hc : o' = o)
    rw [hp] at ha
    obtain ⟨a, rfl, -⟩ := argsTyped1 ha
    have : a = none := by simpa using (List.mem_singleton.1 hn).symm
    subst this
    exact hr
  · intro o' c vs e hc ha hr
    cases (beq_iff_eq.1 hc : o' = o)
    rw [hp] at ha
    obtain ⟨a, rfl, hat⟩ := argsTyped1 ha
    cases a with
    | none => cases (show Except.error e = Except.ok none from hr)
    | some d =>
      obtain ⟨h1, h2⟩ := (hf d (hat d rfl)).2.1 e (show f d = .error e from hr.symm)
      exact ⟨h1, d, rfl, h2⟩
  · rintro hx o' c vs v hc ha ⟨d, rfl, hd⟩ hr
    cases (beq_iff_eq.1 hc : o' = o)
    rw [hp] at ha
    obtain ⟨a, ha', hat⟩ := argsTyped1 ha
    cases ha'
    exact (hf d (hat d rfl)).2.2 hx hd v (show f d = .ok v from hr.symm)

/-- Consistency of a strict binary entry from facts about non-NULL arguments. -/
theorem SigSpec.ofStrict2_consistent (label : String) (o : Signature) (f : Datum → Datum → Res)
    (failure : FailureMode) (errs : Datum → Datum → Prop) (safe : Option SafeSpec)
    (h : ∃ t₁ t₂, o.params = [t₁, t₂] ∧ ∀ a b : Datum, a.HasType t₁ → b.HasType t₂ →
      (∀ v, f a b = .ok v → Value.HasType v o.ret) ∧
      (∀ e, f a b = .error e → failure ≠ .never ∧ errs a b) ∧
      (failure = .exactly → errs a b → ∀ v, f a b ≠ .ok v)) :
    (SigSpec.ofStrict2 label o f failure errs safe).ScalarConsistent := by
  obtain ⟨t₁, t₂, hp, hf⟩ := h
  refine SigSpec.eager_consistent _ _ rfl ?_ (fun _ _ _ _ _ => ⟨_, rfl⟩) ?_ ?_ ?_
  · intro o' c vs v hc ha hr
    cases (beq_iff_eq.1 hc : o' = o)
    rw [hp] at ha
    obtain ⟨a, b, rfl, hat, hbt⟩ := argsTyped2 ha
    cases a with
    | none => cases (show Except.ok v = Except.ok none from hr); exact Value.null_hasType _
    | some d =>
      cases b with
      | none => cases (show Except.ok v = Except.ok none from hr); exact Value.null_hasType _
      | some d' => exact (hf d d' (hat d rfl) (hbt d' rfl)).1 v (show f d d' = .ok v from hr.symm)
  · intro _ o' c vs res hc ha hn hr
    cases (beq_iff_eq.1 hc : o' = o)
    rw [hp] at ha
    obtain ⟨a, b, rfl, -, -⟩ := argsTyped2 ha
    cases a with
    | none => exact hr
    | some d =>
      cases b with
      | none => exact hr
      | some d' => simp at hn
  · intro o' c vs e hc ha hr
    cases (beq_iff_eq.1 hc : o' = o)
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
  · rintro hx o' c vs v hc ha ⟨d, d', rfl, hd⟩ hr
    cases (beq_iff_eq.1 hc : o' = o)
    rw [hp] at ha
    obtain ⟨a, b, hab, hat, hbt⟩ := argsTyped2 ha
    cases hab
    exact (hf d d' (hat d rfl) (hbt d' rfl)).2.2 hx hd v (show f d d' = .ok v from hr.symm)

/-- The meaning of a non-`SAFE.` call of an eager, deterministic entry on argument values. -/
theorem Registry.apply_fn {g : Registry} {f : FnRef} {o : Signature} {s : SigSpec}
    (h : g.entry f o = some s) (hsafe : f.safe = false) {sem : Signature → FnSem}
    (hb : s.body = .eager sem) {fn : List Value → Res} (hfn : sem o = .fn fn) (c : Ctx)
    (vs : List Value) (res : Res) : g.Apply c f o (okAll vs) res ↔ res = fn vs := by
  rw [Registry.apply_entry h]
  simp only [SigSpec.RuleFor, hsafe, Bool.false_eq_true, ↓reduceIte, hb, FnBody.Rule]
  rw [eagerLift_okAll, hfn]
  rfl

/-- 題名: SAFE. でない即時評価の関数の呼び出しに許される結果は、引数がすべて値なら規則の結果、エラーの引数があればそのエラーに限る

The meaning of a non-`SAFE.` call of an eager entry: the eager convention. -/
theorem Registry.apply_eager {g : Registry} {f : FnRef} {o : Signature} {s : SigSpec}
    (h : g.entry f o = some s) (hsafe : f.safe = false) {sem : Signature → FnSem}
    (hb : s.body = .eager sem) (c : Ctx) (rs : List Res) (res : Res) :
    g.Apply c f o rs res ↔ eagerLift ((sem o).Rel c) rs res := by
  rw [Registry.apply_entry h]
  simp only [SigSpec.RuleFor, hsafe, Bool.false_eq_true, ↓reduceIte, hb, FnBody.Rule]

/-- 題名: SAFE. でない、評価規則を持つ関数の呼び出しに許される結果は、その評価規則が許す結果と同じ

The meaning of a call of a form: its evaluation rule. -/
theorem Registry.apply_form {g : Registry} {f : FnRef} {o : Signature} {s : SigSpec}
    (h : g.entry f o = some s) (hsafe : f.safe = false)
    {rule : Signature → Ctx → List Res → Res → Prop} {fv : Signature → List Value → Res}
    (hb : s.body = .form rule fv) (c : Ctx) (rs : List Res) (res : Res) :
    g.Apply c f o rs res ↔ rule o c rs res := by
  rw [Registry.apply_entry h]
  simp only [SigSpec.RuleFor, hsafe, Bool.false_eq_true, ↓reduceIte, hb, FnBody.Rule]

/-- An eager call whose only argument fails, fails with that error. -/
theorem eagerLift_error (R : List Value → Res → Prop) (e : SqlError) (res : Res) :
    eagerLift R [.error e] res ↔ res = .error e := by
  constructor
  · rintro (⟨vs, hvs, _⟩ | ⟨e', he', rfl⟩)
    · exact absurd (hvs ▸ List.mem_cons_self) (error_not_mem_okAll e vs)
    · cases List.mem_singleton.1 he'
      rfl
  · rintro rfl
    exact Or.inr ⟨e, List.mem_cons_self, rfl⟩

/-! ## AND / OR: forms with their own evaluation rule -/

inductive Conn where
  | and
  | or
  deriving DecidableEq, Repr

def Conn.op : Conn → Option Bool → Option Bool → Option Bool
  | .and => and3
  | .or => or3

/-- The operand value that decides the result alone: FALSE for AND, TRUE for OR. -/
def Conn.absorbing : Conn → Bool
  | .and => false
  | .or => true

/-- Both operands evaluated to values. -/
def Conn.strict (c : Conn) (x y : Value) : Res := do
  let p ← x.asBool
  let q ← y.asBool
  pure (Value.ofBool (c.op p q))

/-- Permitted results of `a AND b` / `a OR b`, given a result of each operand: an error
of an operand may surface; a deciding operand may decide alone (whatever the other operand
does); next to a NULL operand the error of the other operand may be left out, the result
being NULL; or both values are combined.

意味: `a AND b`／`a OR b` に許される結果。オペランドのエラーはそのまま表に出てよい。結果を単独で
決める値（AND では FALSE、OR では TRUE）のオペランドがあれば、もう一方が何であっても、その値に
なってよい。一方が NULL で他方がエラーのときは、エラーにならずに NULL になってもよい（実際の
BigQuery で、AND については WHERE の `NULL AND <エラー>` が行を落として成功すること、OR については
WHERE の `NOT (NULL OR <エラー>)` が行を落として成功することを観測した。どちらも、この自由が無ければ
モデルが禁じてしまう実行である。有限回の観測であり、証明ではない）。どちらも値なら、3 値論理で
組み合わせた値だけ。評価の順序は仮定しない: 仕様が許しうる結果をすべて含め、検証する性質は、許される
どの結果についても成り立たなければならない。

例: `keep AND ABS(x) = 1` で、`keep` が NULL、`ABS(x)` がエラーの行では、結果は NULL でもエラーでも
よい（WHERE では、NULL ならその行を落として成功する）。`FALSE AND <エラー>` は FALSE でもエラーでも
よい。`TRUE AND <エラー>` はエラーだけ。 -/
def Conn.Out (c : Conn) (ra rb res : Res) : Prop :=
  (∃ e, (ra = .error e ∨ rb = .error e) ∧ res = .error e) ∨
  ((ra = .ok (Value.bool c.absorbing) ∨ rb = .ok (Value.bool c.absorbing)) ∧
    res = .ok (Value.bool c.absorbing)) ∨
  ((∃ e, (ra = .error e ∧ rb = .ok none) ∨ (ra = .ok none ∧ rb = .error e)) ∧
    res = .ok none) ∨
  (∃ x y, ra = .ok x ∧ rb = .ok y ∧ res = c.strict x y)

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

theorem Conn.strict_absorb (c : Conn) (x y : Value) (p q : Option Bool)
    (hx : x.asBool = .ok p) (hy : y.asBool = .ok q)
    (h : x = Value.bool c.absorbing ∨ y = Value.bool c.absorbing) :
    c.strict x y = .ok (Value.bool c.absorbing) := by
  simp only [Conn.strict, hx, hy, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  rcases h with rfl | rfl
  · cases c <;> cases hx <;> cases q <;> rfl
  · cases c <;> cases hy <;> cases p <;> (try rename_i b; cases b) <;> rfl

/-- Two BOOL values combine without error. -/
theorem Conn.strict_ok (c : Conn) {x y : Value} (hx : Value.HasType x .bool)
    (hy : Value.HasType y .bool) :
    ∃ p q, x.asBool = .ok p ∧ y.asBool = .ok q ∧ c.strict x y = .ok (Value.ofBool (c.op p q)) := by
  obtain ⟨p, hp, -⟩ := Value.asBool_of_hasType hx
  obtain ⟨q, hq, -⟩ := Value.asBool_of_hasType hy
  exact ⟨p, q, hp, hq, by simp [Conn.strict, hp, hq, bind, Except.bind, pure, Except.pure]⟩

def connSig : Signature := ⟨[.bool, .bool], .bool⟩

def connRule (c : Conn) : Signature → Ctx → List Res → Res → Prop := fun _ _ rs res =>
  match rs with
  | [ra, rb] => c.Out ra rb res
  | _ => res = .error .typeMismatch

def connValues (c : Conn) : Signature → List Value → Res := fun _ vs =>
  match vs with
  | [x, y] => c.strict x y
  | _ => .error .typeMismatch

def connSig' (c : Conn) : SigSpec :=
  { label := "BOOL, BOOL -> BOOL", covers := (· == connSig),
    body := .form (connRule c) (connValues c), nulls := .custom, failure := .never,
    errors := fun _ _ _ => False, safe := none, status := .full }

theorem connSig'_consistent (c : Conn) : (connSig' c).ScalarConsistent where
  typed := by
    intro o cx rs v hc ha hr
    cases (beq_iff_eq.1 hc : o = connSig)
    obtain ⟨ra, rb, rfl, -, -⟩ := resTyped2 ha
    rcases (show c.Out ra rb (.ok v) from hr) with
      ⟨e, _, he⟩ | ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨x, y, _, _, hv⟩
    · cases he
    · cases hv
      intro d hd; cases hd; trivial
    · cases hv
      intro d hd; cases hd
    · exact Conn.strict_typed hv.symm
  total := by
    intro o cx rs hc ha
    cases (beq_iff_eq.1 hc : o = connSig)
    obtain ⟨ra, rb, rfl, -, -⟩ := resTyped2 ha
    cases ra with
    | error e => exact ⟨.error e, Or.inl ⟨e, Or.inl rfl, rfl⟩⟩
    | ok x =>
      cases rb with
      | error e => exact ⟨.error e, Or.inl ⟨e, Or.inr rfl, rfl⟩⟩
      | ok y => exact ⟨c.strict x y, Or.inr (Or.inr (Or.inr ⟨x, y, rfl, rfl, rfl⟩))⟩
  strict := fun h => nomatch h
  errors_sound := by
    intro o cx vs e hc ha hr
    cases (beq_iff_eq.1 hc : o = connSig)
    obtain ⟨x, y, rfl, hx, hy⟩ := argsTyped2 ha
    obtain ⟨p, q, _, _, hs⟩ := c.strict_ok hx hy
    rcases (show c.Out (.ok x) (.ok y) (.error e) from hr) with
      ⟨e', he | he, _⟩ | ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨x', y', hx', hy', hv⟩
    · cases he
    · cases he
    · cases hv
    · cases hv
    · cases hx'; cases hy'
      rw [hs] at hv
      cases hv
  errors_exact := fun h => nomatch h
  form_values := by
    intro rule f hb o cx vs res hc ha
    cases hb
    cases (beq_iff_eq.1 hc : o = connSig)
    obtain ⟨x, y, rfl, hx, hy⟩ := argsTyped2 ha
    obtain ⟨p, q, hp, hq, hs⟩ := c.strict_ok hx hy
    show c.Out (.ok x) (.ok y) res ↔ res = c.strict x y
    constructor
    · rintro (⟨e, he | he, _⟩ | ⟨habs, hres⟩ | ⟨⟨e, ⟨he, _⟩ | ⟨_, he⟩⟩, _⟩ |
        ⟨x', y', hx', hy', hres⟩)
      · cases he
      · cases he
      · rw [hres]
        refine (Conn.strict_absorb c x y p q hp hq ?_).symm
        rcases habs with h | h
        · exact Or.inl (Except.ok.inj h)
        · exact Or.inr (Except.ok.inj h)
      · cases he
      · cases he
      · cases hx'; cases hy'
        exact hres
    · rintro rfl
      exact Or.inr (Or.inr (Or.inr ⟨x, y, rfl, rfl, rfl⟩))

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

def intInt (ret : SqlType) : Signature := ⟨[.int64, .int64], ret⟩
def boolBool (ret : SqlType) : Signature := ⟨[.bool, .bool], ret⟩
def absSig : Signature := ⟨[.int64], .int64⟩
def notSig : Signature := ⟨[.bool], .bool⟩

def addInt : SigSpec := .ofStrict2 "INT64, INT64 -> INT64" (intInt .int64) addD .exactly addErr none
def cmpInt (f : Datum → Datum → Res) : SigSpec :=
  .ofStrict2 "INT64, INT64 -> BOOL" (intInt .bool) f .never (fun _ _ => False) none
def cmpBool (f : Datum → Datum → Res) : SigSpec :=
  .ofStrict2 "BOOL, BOOL -> BOOL" (boolBool .bool) f .never (fun _ _ => False) none
def notBool : SigSpec := .ofStrict1 "BOOL -> BOOL" notSig notD .never (fun _ => False) none
def absInt : SigSpec :=
  .ofStrict1 "INT64 -> INT64" absSig absD .exactly absErr (some ⟨[.overflow]⟩)

/-- `X IS NULL` for every type of `X`: one entry for a family of signatures. -/
def isNullAny : SigSpec :=
  { label := "T -> BOOL (any type T)", covers := fun o => o.params.length == 1 && o.ret == .bool,
    body := .eager (fun _ => .fn isNullFn), nulls := .custom, failure := .never,
    errors := fun _ _ _ => False, safe := none, status := .full }

def addSpec : FnSpec := ⟨"$add", [addInt], false, operatorsBasis "arithmetic_operators", none⟩
def equalSpec : FnSpec :=
  ⟨"$equal", [cmpInt equalD, cmpBool equalD], false, operatorsBasis "comparison_operators", none⟩
def lessSpec : FnSpec :=
  ⟨"$less", [cmpInt lessD, cmpBool lessD], false, operatorsBasis "comparison_operators", none⟩
def notSpec : FnSpec := ⟨"$not", [notBool], true, operatorsBasis "logical_operators", none⟩
def isNullSpec : FnSpec := ⟨"$is_null", [isNullAny], true, operatorsBasis "is_operators", none⟩
def absSpec : FnSpec := ⟨"ABS", [absInt], false, absBasis, none⟩
def andSpec : FnSpec := ⟨"$and", [connSig' .and], true, operatorsBasis "logical_operators", none⟩
def orSpec : FnSpec := ⟨"$or", [connSig' .or], true, operatorsBasis "logical_operators", none⟩

theorem boolValue_hasType (b : Bool) : Value.HasType (Value.bool b) .bool := by
  intro d h; cases h; trivial

theorem addInt_consistent : addInt.ScalarConsistent := by
  refine SigSpec.ofStrict2_consistent _ _ _ _ _ _ ⟨.int64, .int64, rfl, fun a b ha hb => ?_⟩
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

theorem cmpInt_consistent (f : Datum → Datum → Res)
    (hi : ∀ x y, ∃ b, f (.int x) (.int y) = .ok (Value.bool b)) : (cmpInt f).ScalarConsistent := by
  refine SigSpec.ofStrict2_consistent _ _ _ _ _ _ ⟨.int64, .int64, rfl, fun a b ha hb' => ?_⟩
  cases a <;> cases b <;> simp only [Datum.HasType] at ha hb'
  rename_i x y
  obtain ⟨bv, hbv⟩ := hi x y
  refine ⟨fun v hv => ?_, fun e he => ?_, fun h => nomatch h⟩
  · rw [hbv] at hv; cases hv; exact boolValue_hasType _
  · rw [hbv] at he; cases he

theorem cmpBool_consistent (f : Datum → Datum → Res)
    (hb : ∀ x y, ∃ b, f (.bool x) (.bool y) = .ok (Value.bool b)) : (cmpBool f).ScalarConsistent := by
  refine SigSpec.ofStrict2_consistent _ _ _ _ _ _ ⟨.bool, .bool, rfl, fun a b ha hb' => ?_⟩
  cases a <;> cases b <;> simp only [Datum.HasType] at ha hb'
  rename_i x y
  obtain ⟨bv, hbv⟩ := hb x y
  refine ⟨fun v hv => ?_, fun e he => ?_, fun h => nomatch h⟩
  · rw [hbv] at hv; cases hv; exact boolValue_hasType _
  · rw [hbv] at he; cases he

theorem notBool_consistent : notBool.ScalarConsistent := by
  refine SigSpec.ofStrict1_consistent _ _ _ _ _ _ ⟨.bool, rfl, fun a ha => ?_⟩
  cases a <;> simp only [Datum.HasType] at ha
  refine ⟨fun v hv => ?_, fun e he => ?_, fun h => nomatch h⟩
  · cases hv
    exact boolValue_hasType _
  · cases he

theorem absInt_consistent : absInt.ScalarConsistent := by
  refine SigSpec.ofStrict1_consistent _ _ _ _ _ _ ⟨.int64, rfl, fun a ha => ?_⟩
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

theorem isNullAny_args {o : Signature} (hc : isNullAny.covers o = true) {vs : List Value}
    (ha : ArgsTyped vs o.params) : ∃ a, vs = [a] := by
  simp only [isNullAny, Bool.and_eq_true, beq_iff_eq] at hc
  match hp : o.params, hc.1 with
  | [t], _ =>
    rw [hp] at ha
    obtain ⟨a, rfl, -⟩ := argsTyped1 ha
    exact ⟨a, rfl⟩

theorem isNullAny_consistent : isNullAny.ScalarConsistent := by
  refine SigSpec.eager_consistent _ _ rfl ?_ (fun _ _ _ _ _ => ⟨_, rfl⟩) (fun h => nomatch h) ?_
    (fun h => nomatch h)
  · intro o c vs v hc ha hr
    obtain ⟨a, rfl⟩ := isNullAny_args hc ha
    cases (show Except.ok v = Except.ok (Value.bool a.isNone) from hr)
    have hret : o.ret = .bool := by
      simp only [isNullAny, Bool.and_eq_true, beq_iff_eq] at hc
      exact hc.2
    rw [hret]
    exact boolValue_hasType _
  · intro o c vs e hc ha hr
    obtain ⟨a, rfl⟩ := isNullAny_args hc ha
    cases (show Except.error e = Except.ok (Value.bool a.isNone) from hr)

theorem FnSpec.consistent_one (id : FnId) (s : SigSpec) (complete : Bool) (b : Basis)
    {rev : Option String}
    (hs : s.body.isScalar = true) (h : s.ScalarConsistent) (hb : b.Recorded) :
    (FnSpec.mk id [s] complete b rev).Consistent where
  sigs_nonempty := by simp
  sigs := by
    intro g hg _
    cases List.mem_singleton.1 hg
    exact SigSpec.consistent_of_scalar hs h
  basis := hb

theorem FnSpec.consistent_two (id : FnId) (s₁ s₂ : SigSpec) (complete : Bool) (b : Basis)
    {rev : Option String}
    (hs₁ : s₁.body.isScalar = true) (h₁ : s₁.ScalarConsistent)
    (hs₂ : s₂.body.isScalar = true) (h₂ : s₂.ScalarConsistent) (hb : b.Recorded) :
    (FnSpec.mk id [s₁, s₂] complete b rev).Consistent where
  sigs_nonempty := by simp
  sigs := by
    intro g hg _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact SigSpec.consistent_of_scalar hs₁ h₁
    · exact SigSpec.consistent_of_scalar hs₂ h₂
  basis := hb

/-- The core registry. -/
def Registry.core : Registry :=
  ⟨[addSpec, equalSpec, lessSpec, notSpec, isNullSpec, absSpec, andSpec, orSpec]⟩

/-- 題名: 中核の関数の登録簿は整合している（関数の名前が重複せず、どの関数の定義も整合する） -/
theorem core_consistent : Registry.core.Consistent where
  ids_unique := by decide
  specs := by
    intro s hs
    simp only [Registry.core, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact FnSpec.consistent_one _ _ _ _ rfl addInt_consistent (operatorsBasis_recorded _)
    · exact FnSpec.consistent_two _ _ _ _ _ rfl (cmpInt_consistent _ fun _ _ => ⟨_, rfl⟩) rfl
        (cmpBool_consistent _ fun _ _ => ⟨_, rfl⟩) (operatorsBasis_recorded _)
    · exact FnSpec.consistent_two _ _ _ _ _ rfl (cmpInt_consistent _ fun _ _ => ⟨_, rfl⟩) rfl
        (cmpBool_consistent _ fun _ _ => ⟨_, rfl⟩) (operatorsBasis_recorded _)
    · exact FnSpec.consistent_one _ _ _ _ rfl notBool_consistent (operatorsBasis_recorded _)
    · exact FnSpec.consistent_one _ _ _ _ rfl isNullAny_consistent (operatorsBasis_recorded _)
    · exact FnSpec.consistent_one _ _ _ _ rfl absInt_consistent (by decide)
    · exact FnSpec.consistent_one _ _ _ _ rfl (connSig'_consistent _) (operatorsBasis_recorded _)
    · exact FnSpec.consistent_one _ _ _ _ rfl (connSig'_consistent _) (operatorsBasis_recorded _)

/-- The registry contains the core entries unchanged (it may contain more).

意味: 関数レジストリが中核の関数（製品が標準で持つ演算子・関数）の定義をそのまま含んでいること。それ以外の関数を追加で含んでいてもよい。

例: 中核の関数に、利用者が独自の関数を1つ追加登録したレジストリ。 -/
def Registry.IncludesCore (g : Registry) : Prop :=
  ∀ s ∈ Registry.core.specs, g.find s.id = some s

/-- 題名: 中核の関数の登録簿は、中核の関数の定義をそのまま含む -/
theorem core_includesCore : Registry.core.IncludesCore := by
  intro s hs
  simp only [Registry.core, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- In a registry that includes the core, a core function resolves as in the core. -/
theorem Registry.IncludesCore.entry {g : Registry} (h : g.IncludesCore) {f : FnRef}
    (o : Signature) {sp : FnSpec} (hsp : sp ∈ Registry.core.specs) (hid : sp.id = f.id) :
    g.entry f o = Registry.core.entry f o := by
  unfold Registry.entry
  rw [← hid, h sp hsp, core_includesCore sp hsp]

/-! ## `SAFE.ABS` (the `SAFE.` variant of a core entry, derived by the registry) -/

/-- 題名: 例: INT64 の最小値の ABS は桁あふれの失敗が許され、SAFE.ABS の結果は NULL に限る

`SAFE.ABS` of the least INT64 is NULL, where `ABS` fails. -/
theorem safe_abs_min (c : Ctx) :
    Registry.core.Apply c ⟨"ABS", false⟩ absSig [.ok (Value.int int64Min)] (.error .overflow) ∧
    ∀ res, Registry.core.Apply c ⟨"ABS", true⟩ absSig [.ok (Value.int int64Min)] res ↔
      res = .ok none := by
  constructor
  · exact (Registry.apply_fn (s := absInt) (vs := [Value.int int64Min]) rfl rfl rfl rfl c _).2 rfl
  · intro res
    rw [Registry.apply_entry (s := absInt) rfl]
    show eagerLift (SafeRel _ _) (okAll [Value.int int64Min]) res ↔ _
    rw [eagerLift_okAll]
    constructor
    · rintro ⟨_, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨_, rfl, rfl⟩

end Flowtract.GoogleSql
