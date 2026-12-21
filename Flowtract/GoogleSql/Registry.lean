import Flowtract.GoogleSql.Value

/-!
# Flowtract.GoogleSql.Registry — execution context and function registry (core)

Functions, operators and conditional forms are not special cases of the expression
semantics. Each is an entry of a **registry**; the expression semantics
(`Flowtract.GoogleSql.Source`), the type checker, the IR, lowering and the exact fragment all go
through the registry only. Adding a function is adding an entry and proving its
consistency; the general theorems (type soundness, progress, lowering, exactness, SAFE)
then apply to it unchanged.

## Type information is never lost (resolved signatures)
A call in an expression carries its **resolved signature** (`Signature`: the argument types
and the result type chosen by GoogleSQL's resolution). The meaning of the call is a
function of that signature, so a function whose result depends on the static types — also
on the type of a NULL argument — is expressible. The value NULL itself needs no type tag:
every expression has a static type (column: schema; literal: its declared type; call: the
result type of its signature). Implicit coercion is not a rule of the semantics: the
resolver makes it explicit as a call of a conversion entry with its own signature.

## Structure
* `FnSpec` — one function name: its signature entries (`sigs`), whether these are all the
  signatures of the official reference (`signaturesComplete`), and the basis.
* `SigSpec` — one signature, or one family of signatures (`covers`; e.g. `T → BOOL` for
  every type `T`). It has its own meaning, declared properties, `SAFE.` variant and
  **support status**. Support is stated per signature, never per function name.
* `FnBody` — the calling convention and meaning:
  * `eager`: all arguments are evaluated first and an argument error is an error of the
    call; the meaning is a relation on argument *values* (`FnSem`), whose form is the
    determinism class (`fn`: a function of the arguments; `ctxFn`: of the execution
    context too, e.g. CURRENT_TIMESTAMP; `rel`: a relation of permitted results, e.g.
    RAND, approximate functions);
  * `form`: the entry has its own evaluation rule on the argument *results* (values or
    errors). AND, OR, and later IF, CASE, COALESCE, IFERROR are forms: they may ignore an
    argument, also one that fails;
  * `aggregate`: a relation from the bag of argument tuples of a group to a result. It is
    not callable in a scalar expression; the relational layer connects it (GROUP BY,
    windows). No aggregate entry exists yet.

## Consistency, proved per signature entry (`SigSpec.ScalarConsistent`)
For every covered signature: results have the result type; every well-typed call has a
permitted result; a NULL-strict entry returns NULL on a NULL argument; errors occur only
where declared, and — if the entry says so — always there; a form agrees with its value
function when no argument fails.

Resolution is unique: a function is found only if it is the only one with its
identifier, and a signature resolves only to the only entry that covers it. Competing
entries give no meaning (the call is rejected), and no result depends on the order of
registration (`Registry.entry_perm`, `Registry.entry_reorder_sigs`).

Scalar results cannot diverge (`Res` has no such outcome).
-/

namespace Flowtract.GoogleSql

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

/-- A resolved signature: the argument types and the result type of one call.

意味: 解決済みのシグネチャ。1つの関数呼び出しについて決まった、引数の型の並びと結果の型。

例: INT64 どうしの足し算なら、引数が（INT64、INT64）、結果が INT64。 -/
structure Signature where
  params : List SqlType
  ret : SqlType
  deriving DecidableEq, Repr

/-- Meaning of an eager scalar function on argument values. The form is the determinism
class. -/
inductive FnSem where
  /-- Deterministic: a function of the arguments. -/
  | fn (f : List Value → Res)
  /-- Deterministic for a fixed execution context. -/
  | ctxFn (f : Ctx → List Value → Res)
  /-- Nondeterministic: the permitted results. -/
  | rel (r : Ctx → List Value → Res → Prop)

/-- The permitted results of a call on argument values. -/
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

/-- Successful results of all arguments. -/
def okAll (vs : List Value) : List Res := vs.map .ok

/-- Eager calling convention: if every argument has a value, the results are those of the
relation on the values; an error of an argument is an error of the call. -/
def eagerLift (R : List Value → Res → Prop) (rs : List Res) (res : Res) : Prop :=
  (∃ vs, rs = okAll vs ∧ R vs res) ∨ (∃ e, .error e ∈ rs ∧ res = .error e)

/-- Calling convention and meaning of a signature entry. Every meaning is a function of
the resolved signature. -/
inductive FnBody where
  | eager (sem : Signature → FnSem)
  /-- Own evaluation rule on argument results, and the function it computes when no
  argument fails. -/
  | form (rule : Signature → Ctx → List Res → Res → Prop) (onValues : Signature → List Value → Res)
  /-- Aggregate: from the argument tuples of the rows of a group to a result. -/
  | aggregate (sem : Signature → Ctx → List (List Value) → Res → Prop)

def FnBody.isScalar : FnBody → Bool
  | .aggregate _ => false
  | _ => true

def FnBody.isEager : FnBody → Bool
  | .eager _ => true
  | _ => false

/-- Permitted results of a scalar call, given a result of every argument. An aggregate has
no meaning as a scalar call. -/
def FnBody.Rule : FnBody → Signature → Ctx → List Res → Res → Prop
  | .eager sem, o, c, rs, res => eagerLift ((sem o).Rel c) rs res
  | .form rule _, o, c, rs, res => rule o c rs res
  | .aggregate _, _, _, _, _ => True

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
  /-- Complete semantics from the public specification.

  意味: 公開されている仕様にもとづいて、意味が完全に形式化されている状態。 -/
  | full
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

/-- One signature (or family of signatures) of a function.

意味: 関数の1つのシグネチャ（または同じ形のシグネチャのまとまり）の定義。どの型の組み合わせを受け持つか、意味、NULL の扱い、エラーの起こり方、`SAFE.` 版、対応状況を持つ。対応状況は関数名ごとではなくシグネチャごとに持つ。

例: 関数 `ABS` の「INT64 を受け取り INT64 を返す」シグネチャの定義。 -/
structure SigSpec where
  /-- The signature as written in the official reference, including the execution option
  it is specific to, if any. -/
  label : String
  /-- The resolved signatures this entry gives a meaning to. -/
  covers : Signature → Bool
  body : FnBody
  nulls : NullPolicy
  failure : FailureMode
  /-- Argument values on which the call fails (`exactly`) or may fail (`possibly`). -/
  errors : Signature → Ctx → List Value → Prop
  /-- `SAFE.` variant (eager entries only). -/
  safe : Option SafeSpec
  /-- 意味: このシグネチャの意味がどこまで形式化されているか（完全、一部の範囲だけ、未対応）。 -/
  status : SemanticsKind

/-- 意味: 関数レジストリに登録された1つの関数名の定義。関数の名前、シグネチャの定義の一覧、その一覧が公式リファレンスの全部であるという申告、根拠にした公式仕様、申告のレビュー記録から成る。

例: 関数 `ABS` の定義。INT64 用のシグネチャ1件を登録し、「一覧は全部ではない」と申告している。 -/
structure FnSpec where
  /-- 意味: 関数の名前（識別子）。例: `ABS` -/
  id : FnId
  /-- 意味: この関数について登録されているシグネチャの定義の一覧。 -/
  sigs : List SigSpec
  /-- `sigs` are **all** signatures of the function in the official reference. A claim
  about the reference, reviewed by a human; `false` means "more signatures exist".

  意味: 登録したシグネチャの一覧が公式リファレンスにあるものの全部である、という申告。人がレビューする主張であり、証明されるものではない。 -/
  signaturesComplete : Bool
  basis : Basis
  /-- Record of the independent review that compared the claim `signaturesComplete` with
  the official reference (`basis`). `none`: the claim has not been reviewed. A claim about
  an external document cannot be proved; the support table shows whether it was reviewed
  (`FnSpec.completeness`).

  意味: 上の申告を公式リファレンスと照らし合わせた独立レビューの記録。無ければ「未レビュー」。例: レビュー記録の名前 `review-2026-11-abs` -/
  completenessReview : Option String

/-- The values have the given types, position by position. -/
def ArgsTyped : List Value → List SqlType → Prop
  | [], [] => True
  | v :: vs, t :: ts => Value.HasType v t ∧ ArgsTyped vs ts
  | _, _ => False

/-- The results have the given types where they are values, position by position. -/
def ResTyped : List Res → List SqlType → Prop
  | [], [] => True
  | r :: rs, t :: ts => (∀ v, r = .ok v → Value.HasType v t) ∧ ResTyped rs ts
  | _, _ => False

theorem resTyped_okAll : ∀ {vs : List Value} {ts : List SqlType},
    ResTyped (okAll vs) ts ↔ ArgsTyped vs ts
  | [], [] => Iff.rfl
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl
  | v :: vs, t :: ts => by
    simp only [okAll, List.map_cons, ResTyped, ArgsTyped, Except.ok.injEq, forall_eq']
    exact and_congr Iff.rfl (resTyped_okAll (vs := vs) (ts := ts))

/-- Every argument has a value, or some argument fails. -/
theorem res_cases : ∀ rs : List Res, (∃ vs, rs = okAll vs) ∨ (∃ e, .error e ∈ rs)
  | [] => Or.inl ⟨[], rfl⟩
  | .error e :: _ => Or.inr ⟨e, List.mem_cons_self⟩
  | .ok v :: rs => by
    rcases res_cases rs with ⟨vs, rfl⟩ | ⟨e, he⟩
    · exact Or.inl ⟨v :: vs, rfl⟩
    · exact Or.inr ⟨e, List.mem_cons_of_mem _ he⟩

theorem okAll_inj : ∀ {vs ws : List Value}, okAll vs = okAll ws → vs = ws
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | v :: vs, w :: ws, h => by
    simp only [okAll, List.map_cons, List.cons.injEq, Except.ok.injEq] at h
    rw [h.1, okAll_inj (vs := vs) (ws := ws) h.2]

theorem error_not_mem_okAll (e : SqlError) (vs : List Value) : (.error e : Res) ∉ okAll vs := by
  simp [okAll]

/-- With values for all arguments, the eager convention is the relation on the values. -/
theorem eagerLift_okAll (R : List Value → Res → Prop) (vs : List Value) (res : Res) :
    eagerLift R (okAll vs) res ↔ R vs res := by
  constructor
  · rintro (⟨ws, hw, hr⟩ | ⟨e, he, _⟩)
    · rwa [okAll_inj hw]
    · exact absurd he (error_not_mem_okAll e vs)
  · exact fun h => Or.inl ⟨vs, rfl, h⟩

/-- Consistency obligations of a scalar signature entry. -/
structure SigSpec.ScalarConsistent (s : SigSpec) : Prop where
  /-- Results have the result type of the signature. -/
  typed : ∀ o c rs v, s.covers o = true → ResTyped rs o.params → s.body.Rule o c rs (.ok v) →
    Value.HasType v o.ret
  /-- Every well-typed call has a permitted result. -/
  total : ∀ o c rs, s.covers o = true → ResTyped rs o.params → ∃ res, s.body.Rule o c rs res
  strict : s.nulls = .strict → ∀ o c vs res, s.covers o = true → ArgsTyped vs o.params →
    none ∈ vs → s.body.Rule o c (okAll vs) res → res = .ok none
  /-- Errors only where declared, and never for `FailureMode.never`. -/
  errors_sound : ∀ o c vs e, s.covers o = true → ArgsTyped vs o.params →
    s.body.Rule o c (okAll vs) (.error e) → s.failure ≠ .never ∧ s.errors o c vs
  /-- For `FailureMode.exactly`, a declared error input never succeeds. -/
  errors_exact : s.failure = .exactly → ∀ o c vs v, s.covers o = true →
    ArgsTyped vs o.params → s.errors o c vs → ¬ s.body.Rule o c (okAll vs) (.ok v)
  /-- A form computes its value function when no argument fails. -/
  form_values : ∀ rule f, s.body = .form rule f → ∀ o c vs res, s.covers o = true →
    ArgsTyped vs o.params → (rule o c (okAll vs) res ↔ res = f o vs)

/-- Consistency obligations of an aggregate signature entry. -/
structure SigSpec.AggConsistent (s : SigSpec)
    (sem : Signature → Ctx → List (List Value) → Res → Prop) : Prop where
  typed : ∀ o c rows v, s.covers o = true → (∀ r ∈ rows, ArgsTyped r o.params) →
    sem o c rows (.ok v) → Value.HasType v o.ret
  total : ∀ o c rows, s.covers o = true → (∀ r ∈ rows, ArgsTyped r o.params) →
    ∃ res, sem o c rows res

def SigSpec.Consistent (s : SigSpec) : Prop :=
  match s.body with
  | .aggregate sem => s.AggConsistent sem
  | _ => s.ScalarConsistent

theorem SigSpec.Consistent.scalar {s : SigSpec} (h : s.Consistent) (hs : s.body.isScalar = true) :
    s.ScalarConsistent := by
  unfold SigSpec.Consistent at h
  cases hb : s.body with
  | eager _ => simpa [hb] using h
  | form _ _ => simpa [hb] using h
  | aggregate _ => simp [hb, FnBody.isScalar] at hs

/-- Consistency of a function: it has a signature entry, every entry with full semantics
is consistent, and the basis is recorded. -/
structure FnSpec.Consistent (s : FnSpec) : Prop where
  sigs_nonempty : s.sigs ≠ []
  sigs : ∀ g ∈ s.sigs, g.status = .full → g.Consistent
  basis : s.basis.Recorded

/-! ## Unique resolution

Resolution never depends on the order of registration: an element is selected only if it
is the **only** one that matches. No match and more than one match both give `none`, and
a call that does not resolve has no usable entry, so it is rejected. -/

/-- The only element of the list that satisfies `p`, if there is exactly one. -/
def only? {α : Type} (p : α → Bool) (l : List α) : Option α :=
  match l.filter p with
  | [x] => some x
  | _ => none
/-- 題名: 条件を満たす唯一の要素が x であるのは、条件で絞り込んだ一覧がちょうど [x] であるとき、かつそのときに限る -/

theorem only?_eq_some {α : Type} {p : α → Bool} {l : List α} {x : α} :
    only? p l = some x ↔ l.filter p = [x] := by
  unfold only?
  split
  · rename_i y h
    rw [h]
    simp
  · rename_i h
    constructor
    · intro h'; cases h'
    · intro h'; exact absurd h' (h x)

theorem only?_some {α : Type} {p : α → Bool} {l : List α} {x : α} (h : only? p l = some x) :
    x ∈ l ∧ p x = true := by
  have hm : x ∈ l.filter p := by rw [only?_eq_some.1 h]; exact List.mem_cons_self
  exact List.mem_filter.1 hm

/-- Two different matching elements: nothing is selected. -/
theorem only?_conflict {α : Type} {p : α → Bool} {l : List α} {a b : α} (ha : a ∈ l)
    (hb : b ∈ l) (hab : a ≠ b) (hpa : p a = true) (hpb : p b = true) : only? p l = none := by
  cases h : only? p l with
  | none => rfl
  | some x =>
    have hf := only?_eq_some.1 h
    have ha' : a ∈ l.filter p := List.mem_filter.2 ⟨ha, hpa⟩
    have hb' : b ∈ l.filter p := List.mem_filter.2 ⟨hb, hpb⟩
    rw [hf] at ha' hb'
    exact absurd ((List.mem_singleton.1 ha').trans (List.mem_singleton.1 hb').symm) hab

/-- 題名: 一覧の並び順を変えても、条件を満たす唯一の要素の選び方は変わらない

The selection does not depend on the order of the list. -/
theorem only?_perm {α : Type} (p : α → Bool) {l l' : List α} (h : l.Perm l') :
    only? p l = only? p l' := by
  have hp := h.filter p
  unfold only?
  generalize l.filter p = a at hp
  generalize l'.filter p = b at hp
  match a, b, hp with
  | [], b, hp => rw [List.nil_perm.1 hp]
  | [x], b, hp => rw [List.singleton_perm.1 hp]
  | x :: y :: r, [], hp => exact absurd hp.length_eq (by simp)
  | x :: y :: r, [z], hp => exact absurd hp.length_eq (by simp)
  | x :: y :: r, _ :: _ :: _, _ => rfl

/-- The signature entry that gives a resolved signature its meaning: the **only** one
that covers it. A signature covered by several entries does not resolve. -/
def FnSpec.resolve (s : FnSpec) (o : Signature) : Option SigSpec := only? (·.covers o) s.sigs

/-- 題名: 関数のシグネチャの定義の並び順を変えても、解決の結果は変わらない

Resolution does not depend on the order in which the signatures were registered. -/
theorem FnSpec.resolve_perm {s s' : FnSpec} (h : s.sigs.Perm s'.sigs) (o : Signature) :
    s.resolve o = s'.resolve o := only?_perm _ h

/-- 題名: 1 つのシグネチャを、関数の 2 つの異なる定義が覆えば、そのシグネチャは解決できない

Two different entries covering the same resolved signature: the signature does not
resolve (and the call is rejected). -/
theorem FnSpec.resolve_conflict {s : FnSpec} {o : Signature} {a b : SigSpec} (ha : a ∈ s.sigs)
    (hb : b ∈ s.sigs) (hab : a ≠ b) (hca : a.covers o = true) (hcb : b.covers o = true) :
    s.resolve o = none := only?_conflict ha hb hab hca hcb

/-- 題名: 関数のシグネチャの解決に成功したなら、そのシグネチャを覆う定義は、解決した 1 つだけである

A resolved signature has exactly one covering entry. -/
theorem FnSpec.resolve_unique {s : FnSpec} {o : Signature} {x : SigSpec}
    (h : s.resolve o = some x) : s.sigs.filter (·.covers o) = [x] := only?_eq_some.1 h

/-! ## Determinism follows from the form of the meaning -/

/-- A `fn` entry has exactly one result, the same in every execution context. -/
theorem FnSem.fn_deterministic (f : List Value → Res) (c c' : Ctx) (vs : List Value)
    (r r' : Res) (h : (FnSem.fn f).Rel c vs r) (h' : (FnSem.fn f).Rel c' vs r') : r = r' :=
  h.trans h'.symm

/-- A `ctxFn` entry has exactly one result in a fixed execution context. -/
theorem FnSem.ctxFn_deterministic (f : Ctx → List Value → Res) (c : Ctx) (vs : List Value)
    (r r' : Res) (h : (FnSem.ctxFn f).Rel c vs r) (h' : (FnSem.ctxFn f).Rel c vs r') : r = r' :=
  h.trans h'.symm
/-- 題名: 決定的と宣言された関数の意味では、同じ引数に対する結果は、実行環境に依らず 1 つである -/

theorem FnSem.deterministic_unique {s : FnSem} (hd : s.determinism = .deterministic)
    (c c' : Ctx) (vs : List Value) (r r' : Res) (h : s.Rel c vs r) (h' : s.Rel c' vs r') :
    r = r' := by
  cases s with
  | fn f => exact h.trans h'.symm
  | ctxFn _ => cases hd
  | rel _ => cases hd

/-! ## SAFE variant, derived uniformly

`SAFE.f` turns the listed error kinds **of the function itself** into NULL. Errors of the
arguments are not caught: they are errors of the call, by the eager convention. -/

def SafeSpec.apply (sp : SafeSpec) : Res → Res
  | .error e => if e ∈ sp.catches then .ok none else .error e
  | .ok v => .ok v

/-- Permitted results of `SAFE.f` on argument values. -/
def SafeRel (R : List Value → Res → Prop) (sp : SafeSpec) (vs : List Value) (res : Res) : Prop :=
  ∃ r₀, R vs r₀ ∧ res = sp.apply r₀

/-- 題名: SAFE. 付きの関数は、受け止める種類のエラーでは失敗しない

`SAFE.f` never fails with a caught error kind. -/
theorem safe_no_caught_error (R : List Value → Res → Prop) (sp : SafeSpec) (vs : List Value)
    (e : SqlError) (he : e ∈ sp.catches) : ¬ SafeRel R sp vs (.error e) := by
  rintro ⟨r₀, _, hr⟩
  cases r₀ with
  | ok v => cases hr
  | error e' =>
    simp only [SafeSpec.apply] at hr
    split at hr
    · cases hr
    · cases hr
      contradiction

/-- 題名: 関数が受け止めない種類のエラーで失敗し得るなら、SAFE. 付きでもそのエラーで失敗し得る

An error kind that is not caught stays an error of `SAFE.f`. -/
theorem safe_uncaught_remains (R : List Value → Res → Prop) (sp : SafeSpec) (vs : List Value)
    (e : SqlError) (he : e ∉ sp.catches) (h : R vs (.error e)) : SafeRel R sp vs (.error e) :=
  ⟨_, h, by simp [SafeSpec.apply, he]⟩

/-- Where `f` succeeds, `SAFE.f` permits the same value. -/
theorem safe_of_success (R : List Value → Res → Prop) (sp : SafeSpec) (vs : List Value)
    (v : Value) (h : R vs (.ok v)) : SafeRel R sp vs (.ok v) :=
  ⟨_, h, rfl⟩

/-- 題名: SAFE. 付きの関数が成功して返す値は、元の関数が成功して返し得る値か NULL である

A successful result of `SAFE.f` is a successful result of `f` or NULL. -/
theorem safe_success (R : List Value → Res → Prop) (sp : SafeSpec) (vs : List Value)
    (v : Value) (h : SafeRel R sp vs (.ok v)) : R vs (.ok v) ∨ v = none := by
  obtain ⟨r₀, hr₀, hr⟩ := h
  cases r₀ with
  | ok w => cases hr; exact Or.inl hr₀
  | error e =>
    simp only [SafeSpec.apply] at hr
    split at hr
    · cases hr; exact Or.inr rfl
    · cases hr

/-- 題名: SAFE. 付きの関数は引数のエラーを受け止めず、そのエラーでの失敗が許される

`SAFE.f` does not catch an error of an argument. -/
theorem safe_arg_error (R : List Value → Res → Prop) (sp : SafeSpec) (rs : List Res)
    (e : SqlError) (he : .error e ∈ rs) : eagerLift (SafeRel R sp) rs (.error e) :=
  Or.inr ⟨e, he, rfl⟩

/-! ## Registry -/

/-- 意味: 関数レジストリ。製品が意味を知っている関数・演算子の定義を集めた一覧。式の意味、型検査、変換はすべてここを参照する。

例: `+`、`=`、`AND`、`ABS` などの定義を登録したレジストリ。 -/
structure Registry where
  /-- 意味: 登録されている関数の定義の一覧。 -/
  specs : List FnSpec

/-- The function with the identifier: the **only** one. Two functions registered under
one identifier do not resolve. -/
def Registry.find (g : Registry) (f : FnId) : Option FnSpec := only? (·.id == f) g.specs

/-- 題名: 登録簿の関数の並び順を変えても、関数を引いた結果は変わらない

Lookup does not depend on the order in which the functions were registered. -/
theorem Registry.find_perm {g g' : Registry} (h : g.specs.Perm g'.specs) (f : FnId) :
    g.find f = g'.find f := only?_perm _ h

/-- A function reference in an expression: the function and whether the call is `SAFE.`.

意味: 式の中での関数の参照。どの関数か（名前）と、`SAFE.` 付きの呼び出しかどうか。

例: `SAFE.ABS` の参照（名前は `ABS`、`SAFE.` 付き）。 -/
structure FnRef where
  id : FnId
  safe : Bool := false
  deriving DecidableEq, Repr

/-- The entry gives a scalar call a formal meaning that verification may rely on: the
status is `full`, the entry is scalar, and a `SAFE.` call has an eager entry with a
`SAFE.` variant. An entry with partial semantics is not accepted: writing an assumption
does not make it usable. -/
def SigSpec.usable (s : SigSpec) (f : FnRef) : Bool :=
  s.status == .full && s.body.isScalar && (!f.safe || (s.safe.isSome && s.body.isEager))

/-- The usable signature entry of a call, if there is one.

意味: ある関数呼び出しに対して検証で使ってよいシグネチャの定義を、レジストリから探す。関数名がただ1つに決まり、シグネチャを受け持つ定義がただ1つで、それが使用可能（意味が完全など）なときだけ見つかる。

例: INT64 どうしの `+` の呼び出しには `+` の INT64 用の定義が見つかる。未登録の関数の呼び出しには何も見つからない。 -/
def Registry.entry (g : Registry) (f : FnRef) (o : Signature) : Option SigSpec :=
  match g.find f.id with
  | none => none
  | some sp =>
    match sp.resolve o with
    | none => none
    | some s => if s.usable f then some s else none

/-- Permitted results of a call through a usable entry, given a result of every
argument. -/
def SigSpec.RuleFor (s : SigSpec) (f : FnRef) (o : Signature) (c : Ctx) (rs : List Res)
    (res : Res) : Prop :=
  if f.safe then
    match s.body, s.safe with
    | .eager sem, some sp => eagerLift (SafeRel ((sem o).Rel c) sp) rs res
    | _, _ => True
  else s.body.Rule o c rs res

/-- Permitted results of a call. A call without a usable entry has **no formal meaning**:
every result is permitted, so nothing can be proved about it; lowering rejects it and the
verification rejects the pipeline. -/
def Registry.Apply (g : Registry) (c : Ctx) (f : FnRef) (o : Signature) (rs : List Res)
    (res : Res) : Prop :=
  match g.entry f o with
  | none => True
  | some s => s.RuleFor f o c rs res

theorem Registry.apply_entry {g : Registry} {f : FnRef} {o : Signature} {s : SigSpec}
    (h : g.entry f o = some s) (c : Ctx) (rs : List Res) (res : Res) :
    g.Apply c f o rs res ↔ s.RuleFor f o c rs res := by
  simp only [Registry.Apply, h]

/-- Every function is consistent, and identifiers are unique.

意味: レジストリが整合していること。関数の名前に重複が無く、登録されたどの関数の定義も整合性の条件（結果の型、結果の存在、NULL やエラーの扱いの宣言どおりであること、根拠の記録）を満たす。

例: 中核の関数だけを登録したレジストリは整合している（証明済み）。 -/
structure Registry.Consistent (g : Registry) : Prop where
  ids_unique : (g.specs.map (·.id)).Nodup
  specs : ∀ s ∈ g.specs, s.Consistent

theorem Registry.find_mem {g : Registry} {f : FnId} {s : FnSpec} (h : g.find f = some s) :
    s ∈ g.specs ∧ s.id = f := by
  unfold Registry.find at h
  exact ⟨(only?_some h).1, by simpa using (only?_some h).2⟩

/-- What having a usable entry means. -/
theorem Registry.entry_spec {g : Registry} {f : FnRef} {o : Signature} {s : SigSpec}
    (h : g.entry f o = some s) :
    ∃ sp, g.find f.id = some sp ∧ s ∈ sp.sigs ∧ s.covers o = true ∧ s.usable f = true := by
  unfold Registry.entry at h
  cases hf : g.find f.id with
  | none => simp [hf] at h
  | some sp =>
    cases hr : sp.resolve o with
    | none => simp [hf, hr] at h
    | some s' =>
      simp only [hf, hr] at h
      by_cases hu : s'.usable f = true
      · simp only [hu, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨sp, rfl, (only?_some hr).1, (only?_some hr).2, hu⟩
      · simp [hu] at h

/-! ### The meaning of a call does not depend on the order of registration -/

/-- 題名: 登録簿の関数の並び順を変えても、呼び出しに対応する定義は変わらない

Reordering the functions of the registry changes no entry. -/
theorem Registry.entry_perm {g g' : Registry} (h : g.specs.Perm g'.specs) (f : FnRef)
    (o : Signature) : g.entry f o = g'.entry f o := by
  simp only [Registry.entry, Registry.find_perm h]

/-- 題名: 登録簿のある関数のシグネチャの並び順を変えても、呼び出しに対応する定義は変わらない

Reordering the signatures of one function changes no entry. -/
theorem Registry.entry_reorder_sigs (pre post : List FnSpec) (sp sp' : FnSpec)
    (hid : sp'.id = sp.id) (hs : sp.sigs.Perm sp'.sigs) (f : FnRef) (o : Signature) :
    (⟨pre ++ sp' :: post⟩ : Registry).entry f o = (⟨pre ++ sp :: post⟩ : Registry).entry f o := by
  have hres : sp'.resolve o = sp.resolve o := (FnSpec.resolve_perm hs o).symm
  simp only [Registry.entry, Registry.find, only?, List.filter_append, List.filter_cons, hid]
  generalize pre.filter (fun x => x.id == f.id) = A
  generalize post.filter (fun x => x.id == f.id) = B
  by_cases hf : (sp.id == f.id) = true
  · simp only [hf, ↓reduceIte]
    match A, B with
    | [], [] => simp only [List.nil_append, hres]
    | [], _ :: _ => rfl
    | [_], _ => rfl
    | _ :: _ :: _, _ => rfl
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]

/-- 題名: 登録簿の関数の並び順を変えても、関数を適用した結果として許されるものは変わらない

Hence the permitted results of every call are the same. -/
theorem Registry.apply_perm {g g' : Registry} (h : g.specs.Perm g'.specs) (c : Ctx) (f : FnRef)
    (o : Signature) (rs : List Res) (res : Res) : g.Apply c f o rs res ↔ g'.Apply c f o rs res := by
  simp only [Registry.Apply, Registry.entry_perm h]
/-- 題名: 登録簿のある関数のシグネチャの並び順を変えても、関数を適用した結果として許されるものは変わらない -/

theorem Registry.apply_reorder_sigs (pre post : List FnSpec) (sp sp' : FnSpec)
    (hid : sp'.id = sp.id) (hs : sp.sigs.Perm sp'.sigs) (c : Ctx) (f : FnRef) (o : Signature)
    (rs : List Res) (res : Res) :
    (⟨pre ++ sp' :: post⟩ : Registry).Apply c f o rs res ↔
      (⟨pre ++ sp :: post⟩ : Registry).Apply c f o rs res := by
  simp only [Registry.Apply, Registry.entry_reorder_sigs pre post sp sp' hid hs]

/-- A usable entry of a consistent registry satisfies the scalar obligations. -/
theorem Registry.Consistent.of_entry {g : Registry} (hg : g.Consistent) {f : FnRef}
    {o : Signature} {s : SigSpec} (h : g.entry f o = some s) :
    s.ScalarConsistent ∧ s.covers o = true := by
  obtain ⟨sp, hf, hs, hc, hu⟩ := Registry.entry_spec h
  simp only [SigSpec.usable, Bool.and_eq_true, beq_iff_eq] at hu
  exact ⟨((hg.specs sp (Registry.find_mem hf).1).sigs s hs hu.1.1).scalar hu.1.2, hc⟩

/-- 題名: 整合した登録簿で使える呼び出しが型の合う引数で成功したなら、その値はシグネチャの戻り値の型を持つ

A successful result of a usable call has the result type of its signature. -/
theorem Registry.apply_typed {g : Registry} (hg : g.Consistent) {f : FnRef} {o : Signature}
    {s : SigSpec} (h : g.entry f o = some s) {c : Ctx} {rs : List Res}
    (ha : ResTyped rs o.params) {v : Value} (hap : g.Apply c f o rs (.ok v)) :
    Value.HasType v o.ret := by
  obtain ⟨hs, hc⟩ := hg.of_entry h
  rw [Registry.apply_entry h] at hap
  unfold SigSpec.RuleFor at hap
  cases hsafe : f.safe with
  | false =>
    simp only [hsafe, Bool.false_eq_true, ↓reduceIte] at hap
    exact hs.typed o c rs v hc ha hap
  | true =>
    obtain ⟨_, _, _, _, hu⟩ := Registry.entry_spec h
    simp only [SigSpec.usable, hsafe, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hu
    obtain ⟨spx, hspx⟩ := Option.isSome_iff_exists.1 hu.2.1
    cases hb : s.body with
    | form _ _ => simp [hb, FnBody.isEager] at hu
    | aggregate _ => simp [hb, FnBody.isEager] at hu
    | eager sem =>
      simp only [hsafe, ↓reduceIte, hb, hspx] at hap
      rcases hap with ⟨vs, rfl, hr⟩ | ⟨e, _, he⟩
      · rcases safe_success _ spx vs v hr with hr | rfl
        · exact hs.typed o c (okAll vs) v hc ha
            (by rw [hb]; exact (eagerLift_okAll _ vs _).2 hr)
        · exact Value.null_hasType _
      · cases he

/-- 題名: 整合した登録簿で使える呼び出しには、型の合う引数に対して許される結果が少なくとも1つある

A usable, well-typed call has a permitted result. -/
theorem Registry.apply_total {g : Registry} (hg : g.Consistent) {f : FnRef} {o : Signature}
    {s : SigSpec} (h : g.entry f o = some s) (c : Ctx) {rs : List Res}
    (ha : ResTyped rs o.params) : ∃ res, g.Apply c f o rs res := by
  obtain ⟨hs, hc⟩ := hg.of_entry h
  obtain ⟨r₀, hr₀⟩ := hs.total o c rs hc ha
  cases hsafe : f.safe with
  | false =>
    exact ⟨r₀, (Registry.apply_entry h c rs r₀).2 (by simpa [SigSpec.RuleFor, hsafe] using hr₀)⟩
  | true =>
    obtain ⟨_, _, _, _, hu⟩ := Registry.entry_spec h
    simp only [SigSpec.usable, hsafe, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hu
    obtain ⟨spx, hspx⟩ := Option.isSome_iff_exists.1 hu.2.1
    cases hb : s.body with
    | form _ _ => simp [hb, FnBody.isEager] at hu
    | aggregate _ => simp [hb, FnBody.isEager] at hu
    | eager sem =>
      rw [hb] at hr₀
      rcases hr₀ with ⟨vs, rfl, hr⟩ | ⟨e, he, rfl⟩
      · exact ⟨spx.apply r₀, (Registry.apply_entry h c _ _).2 (by
          simp only [SigSpec.RuleFor, hsafe, ↓reduceIte, hb, hspx]
          exact Or.inl ⟨vs, rfl, r₀, hr, rfl⟩)⟩
      · exact ⟨.error e, (Registry.apply_entry h c _ _).2 (by
          simp only [SigSpec.RuleFor, hsafe, ↓reduceIte, hb, hspx]
          exact Or.inr ⟨e, he, rfl⟩)⟩

/-- Execution environment of the semantics: registry and execution context.

意味: 式やクエリの意味を決めるときの実行環境。関数レジストリと、実行時の文脈（現在時刻、タイムゾーン、ユーザー、パラメータ）の組。

例: 中核の関数のレジストリと、現在時刻 2026-12-11 09:00 (UTC) の文脈。 -/
structure Env where
  /-- 意味: この実行環境で使う関数レジストリ。 -/
  reg : Registry
  ctx : Ctx

/-! ## Support records (derived from the registry; never stored)

The support table shown to users is computed from the registry: **one record per
signature entry**, and a summary per function that is "full" only if the function's
signatures are declared to be all listed, that declaration has been reviewed against the
official reference, and all have full semantics. Semantics, lowering, product
implementation and the assurance of the implementation are separate fields, so that a
report can never show more than is established. -/

/-- 意味: 対応状況の表に示す対応の度合い。完全、一部の範囲だけ、未対応、のいずれか。

例: 関数 `ABS` の INT64 用シグネチャは「完全」。 -/
inductive SupportLevel where
  /-- 意味: 意味が完全に形式化されているという対応の度合い。 -/
  | full
  | partialDomain
  | unsupported
  deriving DecidableEq, Repr

/-- How the correctness of an implementation is established. Only `formalProof` counts as
"implementation proved".

意味: 製品の実装が正しいことを、何によって確かめたか。形式的な証明、突き合わせテスト、人のレビュー、のいずれか。「実装が証明済み」と数えるのは形式的な証明だけ。

例: ある関数の実装を BigQuery の実行結果との突き合わせテストで確かめた。 -/
inductive Assurance where
  /-- 意味: 実装の正しさを形式的な証明で確かめたこと。 -/
  | formalProof
  | differentialTest
  | manualReview
  deriving DecidableEq, Repr

/-- 意味: 対応状況の表の1行（シグネチャ1件ごと）。関数名、シグネチャ、対応の度合い、形式仕様の有無、変換が証明済みか、製品が実装しているか、実装の確かめ方、を別々の項目として持つ。

例: `ABS` の INT64 用シグネチャについて、度合いは完全、形式仕様あり、変換は証明済み、実装は未記録、という行。 -/
structure SupportRecord where
  fn : FnId
  /-- The signature (and execution option) the record is about. -/
  signature : String
  level : SupportLevel
  hasFormalSpec : Bool
  /-- Calls of the signature are accepted by lowering, whose soundness is a general theorem. -/
  loweringProved : Bool
  /-- 意味: 製品がこのシグネチャを実装しているかどうか。 -/
  implemented : Bool
  /-- 意味: 実装の正しさを何で確かめたか。確かめていなければ「なし」。 -/
  implAssurance : Option Assurance
  deriving DecidableEq, Repr

def SemanticsKind.level : SemanticsKind → SupportLevel
  | .full => .full
  | .partialDomain => .partialDomain
  | .unsupported => .unsupported

/-- The record of a signature entry. No implementation exists yet.

意味: シグネチャの定義1件から、対応状況の表の1行を作る。製品の実装はまだ記録されていないので、実装の項目は常に「未実装・確認なし」になる。

例: `ABS` の INT64 用の定義から作った、度合いが完全で実装は未記録の行。 -/
def SigSpec.support (fn : FnId) (s : SigSpec) : SupportRecord :=
  { fn := fn, signature := s.label, level := s.status.level,
    hasFormalSpec := s.status != .unsupported,
    loweringProved := s.status == .full && s.body.isScalar, implemented := false,
    implAssurance := none }

def FnSpec.supportRecords (s : FnSpec) : List SupportRecord := s.sigs.map (SigSpec.support s.id)

/-- 意味: 利用者に示す対応状況の表（シグネチャごと）。レジストリに登録されたすべての関数のすべてのシグネチャの定義から計算され、別に保存されることはない。

例: `+`、`=`、`ABS` などの各シグネチャについて1行ずつ並んだ表。 -/
def Registry.supportTable (g : Registry) : List SupportRecord :=
  g.specs.flatMap FnSpec.supportRecords

/-- Scope of the formal semantics over the **registered** signatures: `full` if every
registered signature has full semantics. It says nothing about signatures of the official
reference that are not registered. -/
def FnSpec.registeredLevel (s : FnSpec) : SupportLevel :=
  if s.sigs.all (·.status == .full) then .full
  else if s.sigs.any (·.status != .unsupported) then .partialDomain
  else .unsupported

/-- Summary for a function name, as shown to users: `full` only if the signature list is
declared complete, **the declaration has been reviewed against the official reference**,
and every signature has full semantics; otherwise the function is partially supported at
best.

意味: 関数名ごとに利用者へ示す対応の度合い。シグネチャの一覧が全部だと申告され、その申告がレビュー済みで、すべてのシグネチャの意味が完全なときだけ「完全」。そうでなければ良くても「一部」。

例: 一覧が全部だという申告が未レビューの関数は、登録した分がすべて完全でも「一部」と示される。 -/
def FnSpec.level (s : FnSpec) : SupportLevel :=
  if s.signaturesComplete && s.completenessReview.isSome && s.sigs.all (·.status == .full)
  then .full
  else if s.sigs.any (·.status != .unsupported) then .partialDomain
  else .unsupported

/-- Whether the signature list of a function is known to be the whole list of the official
reference.

意味: 関数のシグネチャの一覧が公式リファレンスの全部かどうかについての状態。全部ではない、全部だと申告されたが未レビュー、申告されレビュー済み、のいずれか。

例: `ABS` は INT64 用しか登録していないので「全部ではない」。 -/
inductive Completeness where
  /-- More signatures exist in the official reference than are registered. -/
  | incomplete
  /-- Declared complete, but the declaration has not been reviewed against the reference. -/
  | declaredUnreviewed
  /-- Declared complete and reviewed; the review record is named.

  意味: 全部だと申告され、公式リファレンスと照らし合わせたレビューも済んでいる状態。レビュー記録の名前を持つ。 -/
  | reviewed (record : String)
  deriving DecidableEq, Repr

/-- 意味: 関数の定義から、シグネチャの一覧の網羅性の状態（全部ではない・申告のみ未レビュー・レビュー済み）を求める。

例: 全部だと申告し、レビュー記録 `review-2026-11-abs` がある関数は「レビュー済み」。 -/
def FnSpec.completeness (s : FnSpec) : Completeness :=
  if s.signaturesComplete then
    match s.completenessReview with
    | some rec => .reviewed rec
    | none => .declaredUnreviewed
  else .incomplete

/-- 題名: 関数がレビュー済みとされるのは、シグネチャの一覧が完全と宣言され、その宣言のレビューの記録があるとき、かつそのときに限る

A function is shown as reviewed only if completeness is declared **and** a review
record exists.

変数:
* `s` — レジストリに登録された1つの関数の定義。例: 関数 `ABS` の定義
* `rec` — レビュー記録の名前。例: `review-2026-11-abs` -/
theorem FnSpec.completeness_reviewed_iff (s : FnSpec) (rec : String) :
    s.completeness = .reviewed rec ↔
      s.signaturesComplete = true ∧ s.completenessReview = some rec := by
  unfold FnSpec.completeness
  cases s.signaturesComplete <;> cases s.completenessReview <;> simp

/-- One row per function of the support table. Five things are kept apart:
* `registered` — the scope of the formal semantics over the registered signatures;
* `completeness` — whether the signature list is declared complete, and whether that
  declaration was reviewed against the official reference;
* `level` — the summary shown to users, `full` only for a reviewed complete list of fully
  defined signatures;
* `implemented` — the product implements every signature of the function;
* `implProved` — every such implementation is formally proved correct.

意味: 関数名ごとの対応状況の表の1行。利用者に示す度合い、登録分についての度合い、一覧の網羅性、製品が実装しているか、実装が証明済みか、根拠にした公式仕様を、別々の項目として持つ。

例: `ABS` について、示す度合いは一部、登録分は完全、網羅性は「全部ではない」、実装は未記録、という行。 -/
structure FnSupport where
  fn : FnId
  /-- 意味: 利用者に示す対応の度合い（一覧がレビュー済みで全部、かつすべて完全なときだけ「完全」）。 -/
  level : SupportLevel
  registered : SupportLevel
  /-- 意味: シグネチャの一覧が公式リファレンスの全部かどうかの状態。 -/
  completeness : Completeness
  /-- 意味: 製品がこの関数のすべてのシグネチャを実装しているかどうか。 -/
  implemented : Bool
  /-- 意味: その実装がすべて形式的な証明で正しいと確かめられているかどうか。 -/
  implProved : Bool
  basis : Basis
  deriving DecidableEq, Repr

def FnSpec.summary (s : FnSpec) : FnSupport :=
  { fn := s.id, level := s.level, registered := s.registeredLevel,
    completeness := s.completeness,
    implemented := !s.supportRecords.isEmpty && s.supportRecords.all (·.implemented),
    implProved := !s.supportRecords.isEmpty &&
      s.supportRecords.all (·.implAssurance == some .formalProof),
    basis := s.basis }

/-- 意味: 利用者に示す対応状況の表（関数名ごと）。レジストリに登録された関数ごとに1行を計算したもの。

例: `+`、`=`、`ABS` などの関数名ごとに1行ずつ並んだ表。 -/
def Registry.functionTable (g : Registry) : List FnSupport := g.specs.map FnSpec.summary

/-- What a report may show as "supported": full level with a formal specification, a
proved lowering and a formally proved implementation.

意味: レポートがそのシグネチャを「対応済み」と示してよいかの判定。度合いが完全で、形式仕様があり、変換が証明済みで、製品が実装し、その実装が形式的に証明されているときだけ「よい」とする。

例: 実装をテストでしか確かめていないシグネチャは「対応済み」と示せない。 -/
def SupportRecord.shownSupported (r : SupportRecord) : Bool :=
  r.level == .full && r.hasFormalSpec && r.loweringProved && r.implemented &&
    r.implAssurance == some .formalProof

/-- 題名: 登録簿から作った対応表の行は、どれも、実装も実装の確かめ方も記録せず、製品が対応済みとは示さない

The formal specification exists; no product implementation is recorded. A support
record derived from the registry never shows an implementation, and therefore never shows
a signature as supported by the product: the maturity of the specification is not the
maturity of the implementation.

変数:
* `g` — 関数レジストリ。例: 中核の関数だけを登録したレジストリ
* `r` — そのレジストリから計算した対応状況の表の1行。例: `ABS` の INT64 用シグネチャの行 -/
theorem Registry.supportTable_not_implemented (g : Registry) (r : SupportRecord)
    (h : r ∈ g.supportTable) :
    r.implemented = false ∧ r.implAssurance = none ∧ r.shownSupported = false := by
  simp only [Registry.supportTable, List.mem_flatMap, FnSpec.supportRecords, List.mem_map] at h
  obtain ⟨s, -, sg, -, rfl⟩ := h
  simp [SigSpec.support, SupportRecord.shownSupported]

/-- 題名: スカラー関数のシグネチャが完全対応の段階なら、形式的な仕様があり、変換が証明されている

Full level of a scalar signature implies a formal specification and a proved lowering. -/
theorem SigSpec.support_full (fn : FnId) (s : SigSpec) (hs : s.body.isScalar = true)
    (h : (s.support fn).level = .full) :
    (s.support fn).hasFormalSpec = true ∧ (s.support fn).loweringProved = true := by
  cases hst : s.status <;> simp_all [SigSpec.support, SemanticsKind.level]

/-- 題名: 実装の確かめ方が形式的な証明でない行は、製品が対応済みとは示さない

An implementation that is tested or reviewed but not proved is never shown as
supported.

変数:
* `r` — 対応状況の表の1行（実装の確かめ方が形式的な証明でないもの）。例: 突き合わせテストだけで確かめた `ABS` の行 -/
theorem SupportRecord.not_shown_without_proof (r : SupportRecord)
    (h : r.implAssurance ≠ some .formalProof) : r.shownSupported = false := by
  cases hr : r.shownSupported
  · rfl
  · simp only [SupportRecord.shownSupported, Bool.and_eq_true, beq_iff_eq] at hr
    exact absurd hr.2 h

/-- 題名: 登録簿に登録されたどの関数のどのシグネチャの項目も、対応表に載る

Every signature entry of every function appears in the support table.

変数:
* `g` — 関数レジストリ。例: 中核の関数だけを登録したレジストリ
* `s` — そのレジストリに登録された関数の定義。例: 関数 `ABS` の定義
* `sg` — その関数のシグネチャの定義の1つ。例: `ABS` の INT64 用の定義 -/
theorem Registry.supportTable_complete (g : Registry) (s : FnSpec) (h : s ∈ g.specs)
    (sg : SigSpec) (hsg : sg ∈ s.sigs) : sg.support s.id ∈ g.supportTable :=
  List.mem_flatMap.2 ⟨s, h, List.mem_map_of_mem hsg⟩

/-- 題名: 関数が完全対応とされるのは、シグネチャの一覧が完全と宣言され、その宣言のレビューの記録があり、すべてのシグネチャの意味が完全なとき、かつそのときに限る

A function is shown as fully supported only if its signature list is declared complete,
the declaration is reviewed, and every signature has full semantics.

変数:
* `s` — レジストリに登録された1つの関数の定義。例: 関数 `ABS` の定義
* `rec` — レビュー記録の名前。例: `review-2026-11-abs`
* `g` — その関数のシグネチャの定義の1つ。例: `ABS` の INT64 用の定義 -/
theorem FnSpec.level_full_iff (s : FnSpec) :
    s.level = .full ↔ s.signaturesComplete = true ∧ (∃ rec, s.completenessReview = some rec) ∧
      ∀ g ∈ s.sigs, g.status = .full := by
  unfold FnSpec.level
  by_cases h : (s.signaturesComplete && s.completenessReview.isSome &&
      s.sigs.all (·.status == .full)) = true
  · simp only [h, ↓reduceIte, true_iff]
    simpa [List.all_eq_true, Option.isSome_iff_exists, and_assoc] using h
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hl
      split at hl <;> cases hl
    · intro hc
      exact absurd (by simpa [List.all_eq_true, Option.isSome_iff_exists, and_assoc] using hc) h

/-- 題名: シグネチャの一覧が完全と宣言されていない関数は、完全対応にならない

A fully supported signature of a partially covered function does not make the function
fully supported. -/
theorem FnSpec.incomplete_not_full (s : FnSpec) (h : s.signaturesComplete = false) :
    s.level ≠ .full := fun hl => by
  have := ((FnSpec.level_full_iff s).1 hl).1
  rw [h] at this
  cases this

/-- 題名: 完全さの宣言のレビューの記録が無い関数は、完全対応にならない

**A declaration of completeness that has not been reviewed against the official
reference does not make the function fully supported**, whatever the registered
signatures are. -/
theorem FnSpec.unreviewed_not_full (s : FnSpec) (h : s.completenessReview = none) :
    s.level ≠ .full := fun hl => by
  obtain ⟨_, ⟨rec, hrec⟩, _⟩ := (FnSpec.level_full_iff s).1 hl
  rw [h] at hrec
  cases hrec

/-- 題名: 関数の対応表で完全対応を示す行は、レビュー済みで、登録された意味が完全である

A row of the function table that shows `full` is reviewed and has full registered
semantics. -/
theorem Registry.functionTable_full (g : Registry) (x : FnSupport) (hx : x ∈ g.functionTable)
    (hl : x.level = .full) : (∃ rec, x.completeness = .reviewed rec) ∧ x.registered = .full := by
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨hc, ⟨rec, hrec⟩, hall⟩ := (FnSpec.level_full_iff s).1 hl
  refine ⟨⟨rec, (FnSpec.completeness_reviewed_iff s rec).2 ⟨hc, hrec⟩⟩, ?_⟩
  have : s.sigs.all (·.status == .full) = true := by simpa [List.all_eq_true] using hall
  simp [FnSpec.summary, FnSpec.registeredLevel, this]

/-- 題名: 関数の対応表のどの行も、製品の実装も、証明された実装も示さない

No row of the function table shows a product implementation or a proved one: none is
recorded. The maturity of the specification is not the maturity of the implementation. -/
theorem Registry.functionTable_not_implemented (g : Registry) (x : FnSupport)
    (hx : x ∈ g.functionTable) : x.implemented = false ∧ x.implProved = false := by
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
  cases hs : s.sigs <;>
    simp [FnSpec.summary, FnSpec.supportRecords, SigSpec.support, hs]

end Flowtract.GoogleSql
