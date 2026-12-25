import Flowtract.GoogleSql.Core.Scalar

/-!
# Flowtract.GoogleSql.Core.Lib.Family — what a family of functions has to show

The functions of GoogleSQL are many, and each has a meaning of its own. They are written in families, one file each
(`Core.Lib.*`). A family is a type with one constructor per function and the data of `Family`: the types, the value or
error for argument values, and the proofs the rest of the model rests on. Nothing outside the file of a family looks at
its constructors, so a function is added in one place.

Two kinds of function:

* `Family` — the meaning is defined here for all arguments (`Core.LibFn`);
* `Builtin` (`Core.Builtin`) — a function of the official documentation whose value is defined here for some arguments
  only, or for none; for the others the documented facts are known and nothing else.
-/

namespace Flowtract.GoogleSql.Core

/-- How Lean writes a function: a constructor with its arguments, which are again constructors, numbers, names, types or lists of types.

意味: 関数の、Lean での書き方。構成子の名前と、その引数。引数は、また構成子か、自然数か、名前か、型か、型の並びである。 -/
inductive Ctor where
  | mk (name : String) (args : List Ctor)
  | nat (n : Nat)
  | str (s : String)
  | type (t : SqlType)
  | types (ts : List SqlType)

/-- **A family of functions with a rigorous meaning.** The fields before `code_inj` are the functions, the rest are
proofs about them.

意味: 厳密な意味を定めた関数の仲間。関数ごとに、引数の型から決まる結果の型（`sig`）、引数の値から決まる値かエラー（`app`）、
失敗しないこと（`total`）、測る大きさの種類（`measures`）、大きさのほかには失敗しないこと（`static`）、一覧に載せる引数の型（`forms`）、SQL での書き方（`text`）を持つ。
`code` と `ctor` は、関数を見分ける数の並びと、Lean での書き方。残りの欄は、それらについての証明。 -/
class Family (F : Type) where
  sig : F → List SqlType → Option SqlType
  /-- The types of the arguments the function takes, as far as they are among `listedTypes` and at most four: what the
  table of supported functions goes through. -/
  forms : F → List (List SqlType)
  app : F → List Value → Except Err Value
  total : F → Bool
  measures : F → Option SizeKind := fun _ => none
  static : F → Bool := total
  text : F → String
  code : F → List Nat
  ctor : F → Ctor
  forms_all : ∀ {f : F} {ts : List SqlType} {u : SqlType} {_few : ts.length ≤ 4}, sig f ts = some u → (∀ t ∈ ts, t ∈ listedTypes) →
    ts ∈ forms f
  code_inj : ∀ {f g : F}, code f = code g → f = g
  typed : ∀ {f : F} {ts : List SqlType} {u : SqlType} {vs : List Value} {v : Value},
    sig f ts = some u → Row.Typed vs ts → app f vs = .ok v → v.HasType u
  totals : ∀ {f : F} {ts : List SqlType} {u : SqlType} {vs : List Value},
    sig f ts = some u → Row.Typed vs ts → total f = true → ∃ v, app f vs = .ok v
  proper : ∀ {f : F} {ts : List SqlType} {u : SqlType} {vs : List Value} {e : Err},
    sig f ts = some u → Row.Typed vs ts → app f vs = .error e → e.ofPlan = false
  size : ∀ {f : F} {vs : List Value} {k : SizeKind}, app f vs = .error (.size k) → measures f = some k
  statics : ∀ {f : F} {ts : List SqlType} {u : SqlType} {vs : List Value} {e : Err},
    sig f ts = some u → Row.Typed vs ts → static f = true → app f vs = .error e → ∃ k, e = .size k

/-- NULL in, NULL out, for any number of arguments.

意味: 引数の 1 つでも NULL なら NULL、そうでなければ、NULL でない値の並びに `f` を適用した結果。 -/
def strictN (f : List Datum → Except Err Value) (vs : List Value) : Except Err Value :=
  match vs.mapM id with
  | some ds => f ds
  | none => .ok none

theorem mapM_id_typed : ∀ {vs : List Value} {ts : List SqlType} {ds : List Datum}, Row.Typed vs ts → vs.mapM id = some ds →
    vs = ds.map some
  | [], _, ds, _, h => by simp at h; subst h; rfl
  | none :: _, _, _, _, h => by simp [List.mapM_cons] at h
  | some d :: vs, [], _, h, _ => h.elim
  | some d :: vs, t :: ts, ds, ht, h => by
    simp only [List.mapM_cons, id_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
    obtain ⟨es, h, e⟩ := h
    cases e
    rw [mapM_id_typed ht.2 h]; rfl

/-- What a strict function of typed arguments does: it gives NULL, or it is applied to values of the types. -/
theorem strictN_cases {f : List Datum → Except Err Value} {vs : List Value} {ts : List SqlType} (ht : Row.Typed vs ts) :
    strictN f vs = .ok none ∨ ∃ ds : List Datum, vs = ds.map some ∧ strictN f vs = f ds := by
  unfold strictN
  split
  · exact .inr ⟨_, mapM_id_typed ht ‹_›, rfl⟩
  · exact .inl rfl

theorem strictN_size {f : List Datum → Except Err Value} {vs : List Value} {e : Err} (h : strictN f vs = .error e) :
    ∃ ds, f ds = .error e := by
  unfold strictN at h; split at h
  · exact ⟨_, h⟩
  · cases h

theorem allHaveType_iff : ∀ {xs : List Value} {t : SqlType}, Datum.AllHaveType xs t ↔ ∀ v ∈ xs, v.HasType t
  | [], _ => by simp [Datum.AllHaveType]
  | x :: xs, t => by simp [Datum.AllHaveType, allHaveType_iff (xs := xs), Datum.optHasType_iff]

/-- The single datum, or two or three, of a row of values that are not NULL. -/
theorem typed_some_one {ds : List Datum} {a : SqlType} (h : Row.Typed (ds.map some) [a]) : ∃ x, ds = [x] ∧ x.HasType a := by
  match ds, h with
  | [x], h => exact ⟨x, rfl, h.1⟩
  | _ :: _ :: _, h => exact h.2.elim

theorem typed_some_two {ds : List Datum} {a b : SqlType} (h : Row.Typed (ds.map some) [a, b]) :
    ∃ x y, ds = [x, y] ∧ x.HasType a ∧ y.HasType b := by
  match ds, h with
  | [x, y], h => exact ⟨x, y, rfl, h.1, h.2.1⟩
  | [_], h => exact h.2.elim
  | _ :: _ :: _ :: _, h => exact h.2.2.elim

theorem typed_some_three {ds : List Datum} {a b c : SqlType} (h : Row.Typed (ds.map some) [a, b, c]) :
    ∃ x y z, ds = [x, y, z] ∧ x.HasType a ∧ y.HasType b ∧ z.HasType c := by
  match ds, h with
  | [x, y, z], h => exact ⟨x, y, z, rfl, h.1, h.2.1, h.2.2.1⟩
  | [_], h => exact h.2.elim
  | [_, _], h => exact h.2.2.elim
  | _ :: _ :: _ :: _ :: _, h => exact h.2.2.2.elim

/-- **A strict function without an error**: the result has the type and nothing fails. For a family whose functions
are all like this the proofs of `Family` follow from this one statement.

意味: 引数の型が合うなら、値を必ず返し、その値が結果の型を持つこと。 -/
def Fine (r : Except Err Value) (u : SqlType) : Prop := ∃ v, r = .ok v ∧ v.HasType u

/-- 意味: 引数の型が合うなら、型の合う値か、SQL のエラーになること。 -/
def Judged (r : Except Err Value) (u : SqlType) : Prop :=
  match r with
  | .ok v => v.HasType u
  | .error e => e.ofPlan = false

theorem Fine.sound {r : Except Err Value} {u : SqlType} (h : Fine r u) : Judged r u := by
  obtain ⟨v, rfl, h⟩ := h; exact h

end Flowtract.GoogleSql.Core
