import Flowtract.Sql.Value

/-!
# Flowtract.Sql.Registry — execution context and function registry (core)

Standard functions and operators are not special cases of the expression semantics. Each
is an entry (`FnSpec`) of a **registry**; the expression semantics (`Flowtract.Sql.Source`),
the type checker, lowering and the exact fragment all go through the registry only. Adding
a function is adding an entry and proving its consistency (`FnSpec.Consistent`); the
general theorems (type soundness, lowering, exactness, SAFE) then apply to it unchanged.

## What an entry states
* `overloads` — argument types and result type of each signature.
* `sem` — the meaning. Its **form** is the determinism class, so determinism cannot be
  declared inconsistently with the meaning:
  `fn` (a function of the arguments), `ctxFn` (a function of the execution context and
  the arguments, e.g. CURRENT_TIMESTAMP), `rel` (a relation of permitted results, e.g.
  RAND, ANY_VALUE).
* `nulls` — `strict`: a NULL argument gives NULL.
* `failure` and `errors` — whether and when a call fails.
* `safe` — whether a `SAFE.` variant exists and which error kinds it turns into NULL.
* `status` — full semantics, contract-based, partial domain, or unsupported.
* `basis` — the official specification the entry is based on.

## Consistency (`FnSpec.Consistent`), proved per entry
overloads are not empty and no two have the same argument types (resolution is unique);
results have the declared type; every well-typed call has a permitted result; a strict
function returns NULL on a NULL argument; errors occur only where documented, and — if the
entry says so — always there; the basis is recorded.

Scalar results cannot diverge (`Res` has no such outcome). Aggregate, window and
table-valued functions get their own calling conventions with the relational layer.

Not covered yet: implicit coercion and supertypes in overload resolution (arguments must
have exactly the declared types), named / optional / repeated parameters, polymorphic
signatures.
-/

namespace Flowtract.Sql

/-- Execution context (layer L5): values a query can observe besides its input tables. -/
structure Ctx where
  /-- CURRENT_TIMESTAMP, microseconds since the Unix epoch. -/
  currentTimestamp : Int
  /-- Default time zone. -/
  timeZone : String
  sessionUser : String
  /-- Query parameters. -/
  params : String → Option Value

abbrev FnId := String

structure Overload where
  params : List SqlType
  ret : SqlType
  deriving DecidableEq, Repr

/-- Meaning of a scalar function. The form is the determinism class. -/
inductive FnSem where
  /-- Deterministic: a function of the arguments. -/
  | fn (f : List Value → Res)
  /-- Deterministic for a fixed execution context. -/
  | ctxFn (f : Ctx → List Value → Res)
  /-- Nondeterministic: the permitted results. -/
  | rel (r : Ctx → List Value → Res → Prop)

/-- The permitted results of a call. -/
def FnSem.Rel : FnSem → Ctx → List Value → Res → Prop
  | .fn f, _, vs, res => res = f vs
  | .ctxFn f, c, vs, res => res = f c vs
  | .rel r, c, vs, res => r c vs res

inductive Determinism where
  | deterministic
  | contextual
  | nondeterministic
  deriving DecidableEq, Repr

def FnSem.determinism : FnSem → Determinism
  | .fn _ => .deterministic
  | .ctxFn _ => .contextual
  | .rel _ => .nondeterministic

inductive NullPolicy where
  /-- Any NULL argument gives NULL. -/
  | strict
  /-- NULL handling is part of the meaning (e.g. IS NULL, COALESCE). -/
  | custom
  deriving DecidableEq, Repr

inductive FailureMode where
  /-- A well-typed call never fails. -/
  | never
  /-- A well-typed call fails exactly on the inputs satisfying `errors`. -/
  | exactly
  /-- A well-typed call may fail on the inputs satisfying `errors` (it may also succeed
  there), and never elsewhere. -/
  | possibly
  deriving DecidableEq, Repr

/-- A `SAFE.` variant: the listed error kinds become NULL, others stay errors. -/
structure SafeSpec where
  catches : List SqlError
  deriving DecidableEq, Repr

inductive SemanticsKind where
  /-- Complete semantics from the public specification. -/
  | full
  /-- Semantics given by an approved external contract. -/
  | contract (id : String)
  /-- Only part of the domain is formalized. -/
  | partialDomain
  | unsupported
  deriving DecidableEq, Repr

/-- The official specification an entry is based on. -/
structure Basis where
  url : String
  anchor : String
  /-- Date of retrieval. -/
  retrieved : String
  /-- Digest of the retrieved page. -/
  contentDigest : String
  /-- External standards referred to (with version). -/
  external : List String
  deriving DecidableEq, Repr

def Basis.Recorded (b : Basis) : Prop := b.url ≠ "" ∧ b.retrieved ≠ "" ∧ b.contentDigest ≠ ""

instance (b : Basis) : Decidable b.Recorded := by unfold Basis.Recorded; infer_instance

structure FnSpec where
  id : FnId
  overloads : List Overload
  sem : FnSem
  nulls : NullPolicy
  failure : FailureMode
  /-- Inputs on which the call fails (`exactly`) or may fail (`possibly`). -/
  errors : Ctx → List Value → Prop
  safe : Option SafeSpec
  status : SemanticsKind
  basis : Basis

/-- The values have the given types, position by position. -/
def ArgsTyped : List Value → List SqlType → Prop
  | [], [] => True
  | v :: vs, t :: ts => Value.HasType v t ∧ ArgsTyped vs ts
  | _, _ => False

/-- The values are well-typed arguments of some overload. -/
def FnSpec.Accepts (s : FnSpec) (vs : List Value) : Prop :=
  ∃ o ∈ s.overloads, ArgsTyped vs o.params

structure FnSpec.Consistent (s : FnSpec) : Prop where
  overloads_nonempty : s.overloads ≠ []
  /-- Overload resolution is unique: no two overloads have the same argument types. -/
  overloads_unique : (s.overloads.map (·.params)).Nodup
  /-- Results have the declared type. -/
  typed : ∀ c o vs v, o ∈ s.overloads → ArgsTyped vs o.params → s.sem.Rel c vs (.ok v) →
    v.HasType o.ret
  /-- Every well-typed call has a permitted result. -/
  total : ∀ c vs, s.Accepts vs → ∃ res, s.sem.Rel c vs res
  strict : s.nulls = .strict → ∀ c vs res, s.Accepts vs → none ∈ vs → s.sem.Rel c vs res →
    res = .ok none
  /-- Errors only where documented, and never for `FailureMode.never`. -/
  errors_sound : ∀ c vs e, s.Accepts vs → s.sem.Rel c vs (.error e) →
    s.failure ≠ .never ∧ s.errors c vs
  /-- For `FailureMode.exactly`, a documented error input never succeeds. -/
  errors_exact : s.failure = .exactly → ∀ c vs v, s.Accepts vs → s.errors c vs →
    ¬ s.sem.Rel c vs (.ok v)
  basis : s.basis.Recorded

/-! ## Determinism follows from the form of the meaning -/

/-- A `fn` entry has exactly one result, the same in every execution context. -/
theorem FnSem.fn_deterministic (f : List Value → Res) (c c' : Ctx) (vs : List Value)
    (r r' : Res) (h : (FnSem.fn f).Rel c vs r) (h' : (FnSem.fn f).Rel c' vs r') : r = r' :=
  h.trans h'.symm

/-- A `ctxFn` entry has exactly one result in a fixed execution context. -/
theorem FnSem.ctxFn_deterministic (f : Ctx → List Value → Res) (c : Ctx) (vs : List Value)
    (r r' : Res) (h : (FnSem.ctxFn f).Rel c vs r) (h' : (FnSem.ctxFn f).Rel c vs r') : r = r' :=
  h.trans h'.symm

theorem FnSem.deterministic_unique {s : FnSem} (hd : s.determinism = .deterministic)
    (c c' : Ctx) (vs : List Value) (r r' : Res) (h : s.Rel c vs r) (h' : s.Rel c' vs r') :
    r = r' := by
  cases s with
  | fn f => exact h.trans h'.symm
  | ctxFn _ => cases hd
  | rel _ => cases hd

/-! ## SAFE variant, derived uniformly -/

def SafeSpec.apply (sp : SafeSpec) : Res → Res
  | .error e => if e ∈ sp.catches then .ok none else .error e
  | .ok v => .ok v

/-- Permitted results of `SAFE.f`: those of `f`, with the caught errors turned into NULL. -/
def FnSpec.SafeRel (s : FnSpec) (sp : SafeSpec) (c : Ctx) (vs : List Value) (res : Res) : Prop :=
  ∃ r₀, s.sem.Rel c vs r₀ ∧ res = sp.apply r₀

/-- `SAFE.f` never fails with a caught error kind. -/
theorem FnSpec.safe_no_caught_error (s : FnSpec) (sp : SafeSpec) (c : Ctx) (vs : List Value)
    (e : SqlError) (he : e ∈ sp.catches) : ¬ s.SafeRel sp c vs (.error e) := by
  rintro ⟨r₀, _, hr⟩
  cases r₀ with
  | ok v => cases hr
  | error e' =>
    simp only [SafeSpec.apply] at hr
    split at hr
    · cases hr
    · cases hr
      contradiction

/-- An error kind that is not caught stays an error of `SAFE.f`. -/
theorem FnSpec.safe_uncaught_remains (s : FnSpec) (sp : SafeSpec) (c : Ctx) (vs : List Value)
    (e : SqlError) (he : e ∉ sp.catches) (h : s.sem.Rel c vs (.error e)) :
    s.SafeRel sp c vs (.error e) :=
  ⟨_, h, by simp [SafeSpec.apply, he]⟩

/-- Where `f` succeeds, `SAFE.f` permits the same value. -/
theorem FnSpec.safe_of_success (s : FnSpec) (sp : SafeSpec) (c : Ctx) (vs : List Value)
    (v : Value) (h : s.sem.Rel c vs (.ok v)) : s.SafeRel sp c vs (.ok v) :=
  ⟨_, h, rfl⟩

/-- A successful result of `SAFE.f` is a successful result of `f` or NULL. -/
theorem FnSpec.safe_success (s : FnSpec) (sp : SafeSpec) (c : Ctx) (vs : List Value)
    (v : Value) (h : s.SafeRel sp c vs (.ok v)) : s.sem.Rel c vs (.ok v) ∨ v = none := by
  obtain ⟨r₀, hr₀, hr⟩ := h
  cases r₀ with
  | ok w => cases hr; exact Or.inl hr₀
  | error e =>
    simp only [SafeSpec.apply] at hr
    split at hr
    · cases hr; exact Or.inr rfl
    · cases hr

/-- `SAFE.f` has the declared result type. -/
theorem FnSpec.safe_typed {s : FnSpec} (hs : s.Consistent) (sp : SafeSpec) (c : Ctx)
    (o : Overload) (vs : List Value) (v : Value) (ho : o ∈ s.overloads)
    (ha : ArgsTyped vs o.params) (h : s.SafeRel sp c vs (.ok v)) : v.HasType o.ret := by
  rcases s.safe_success sp c vs v h with h | h
  · exact hs.typed c o vs v ho ha h
  · subst h; exact Value.null_hasType _

/-! ## Registry -/

structure Registry where
  specs : List FnSpec

def Registry.find (g : Registry) (f : FnId) : Option FnSpec := g.specs.find? (·.id == f)

/-- A function reference in an expression: the function and whether the call is `SAFE.`. -/
structure FnRef where
  id : FnId
  safe : Bool := false
  deriving DecidableEq, Repr

/-- The entry gives the call a formal meaning that verification may rely on: the status
is `full`, and a `SAFE.` call has a `SAFE.` variant. Contract-based and partial entries
are not accepted until contracts and domains are connected to approval. -/
def FnSpec.usable (s : FnSpec) (f : FnRef) : Bool :=
  s.status == .full && (!f.safe || s.safe.isSome)

/-- Permitted results of a call. A call without a usable entry has **no formal meaning**:
every result is permitted, so nothing can be proved about it, and lowering rejects it. -/
def Registry.Apply (g : Registry) (c : Ctx) (f : FnRef) (vs : List Value) (res : Res) : Prop :=
  match g.find f.id with
  | none => True
  | some s =>
    if s.usable f then
      if f.safe then
        match s.safe with
        | some sp => s.SafeRel sp c vs res
        | none => True
      else s.sem.Rel c vs res
    else True

/-- The meaning of a call with a usable entry. -/
theorem Registry.apply_usable {g : Registry} {f : FnRef} {s : FnSpec}
    (hf : g.find f.id = some s) (hu : s.usable f = true) (c : Ctx) (vs : List Value) (res : Res) :
    g.Apply c f vs res ↔
      if f.safe then ∃ sp, s.safe = some sp ∧ s.SafeRel sp c vs res else s.sem.Rel c vs res := by
  simp only [Registry.Apply, hf, hu, ↓reduceIte]
  cases hsafe : f.safe with
  | false => simp
  | true =>
    simp only [FnSpec.usable, hsafe, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hu
    obtain ⟨sp, hsp⟩ := Option.isSome_iff_exists.1 hu.2
    simp [hsp]

/-- Every entry with full semantics is consistent, and identifiers are unique. -/
structure Registry.Consistent (g : Registry) : Prop where
  ids_unique : (g.specs.map (·.id)).Nodup
  specs : ∀ s ∈ g.specs, s.status = .full → s.Consistent

theorem Registry.find_mem {g : Registry} {f : FnId} {s : FnSpec} (h : g.find f = some s) :
    s ∈ g.specs ∧ s.id = f := by
  unfold Registry.find at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- A usable entry of a consistent registry is consistent. -/
theorem Registry.Consistent.of_usable {g : Registry} (hg : g.Consistent) {f : FnRef}
    {s : FnSpec} (hf : g.find f.id = some s) (hu : s.usable f = true) : s.Consistent := by
  simp only [FnSpec.usable, Bool.and_eq_true, beq_iff_eq] at hu
  exact hg.specs s (Registry.find_mem hf).1 hu.1

/-- Execution environment of the semantics: registry and execution context. -/
structure Env where
  reg : Registry
  ctx : Ctx

/-! ## Support record (derived from the registry; never stored)

The support table shown to users (REQ-33) is computed from the registry entries. Product
implementation and its assurance are not part of the formal specification yet; the fields
are present so that a report can never show more than is established. -/

inductive SupportLevel where
  | full
  | contractBased
  | partialDomain
  | unsupported
  deriving DecidableEq, Repr

/-- How the correctness of an implementation is established. Only `formalProof` counts as
"implementation proved". -/
inductive Assurance where
  | formalProof
  | differentialTest
  | manualReview
  deriving DecidableEq, Repr

structure SupportRecord where
  item : String
  level : SupportLevel
  hasFormalSpec : Bool
  /-- Calls of the item are accepted by lowering, whose soundness is a general theorem. -/
  loweringProved : Bool
  implemented : Bool
  implAssurance : Option Assurance
  deriving DecidableEq, Repr

def SemanticsKind.level : SemanticsKind → SupportLevel
  | .full => .full
  | .contract _ => .contractBased
  | .partialDomain => .partialDomain
  | .unsupported => .unsupported

/-- The record of an entry. No implementation exists yet. -/
def FnSpec.support (s : FnSpec) : SupportRecord :=
  { item := s.id, level := s.status.level, hasFormalSpec := s.status != .unsupported,
    loweringProved := s.status == .full, implemented := false, implAssurance := none }

def Registry.supportTable (g : Registry) : List SupportRecord := g.specs.map FnSpec.support

/-- What a report may show as "supported": full level with a formal specification, a
proved lowering and a formally proved implementation. -/
def SupportRecord.shownSupported (r : SupportRecord) : Bool :=
  r.level == .full && r.hasFormalSpec && r.loweringProved && r.implemented &&
    r.implAssurance == some .formalProof

/-- Full level implies a formal specification and a proved lowering. -/
theorem FnSpec.support_full (s : FnSpec) (h : s.support.level = .full) :
    s.support.hasFormalSpec = true ∧ s.support.loweringProved = true := by
  cases hs : s.status <;> simp_all [FnSpec.support, SemanticsKind.level]

/-- An implementation that is tested or reviewed but not proved is never shown as
supported. -/
theorem SupportRecord.not_shown_without_proof (r : SupportRecord)
    (h : r.implAssurance ≠ some .formalProof) : r.shownSupported = false := by
  cases hr : r.shownSupported
  · rfl
  · simp only [SupportRecord.shownSupported, Bool.and_eq_true, beq_iff_eq] at hr
    exact absurd hr.2 h

/-- Every entry appears in the support table. -/
theorem Registry.supportTable_complete (g : Registry) (s : FnSpec) (h : s ∈ g.specs) :
    s.support ∈ g.supportTable := List.mem_map_of_mem h

end Flowtract.Sql
