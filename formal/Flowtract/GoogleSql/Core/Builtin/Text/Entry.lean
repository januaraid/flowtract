import Flowtract.GoogleSql.Core.Builtin
import Flowtract.GoogleSql.Core.Lib.Text

/-!
# Flowtract.GoogleSql.Core.Builtin.Text.Entry — how an entry for a function on STRING and BYTES is written

`Entry.ofForms` makes an entry from the forms of the arguments and from the type of the result, which can depend on whether the first
argument is BYTES. `Entry.valued` adds the values that are defined.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 最初の引数が BYTES であること。 -/
def isBytes : List Value → Bool
  | some (.bytes _) :: _ => true
  | _ => false

/-- What is known about a function, but for its values. `result true` is the type of the result for BYTES. -/
def Entry.ofForms (text : String) (forms : List (List SqlType)) (result : Bool → SqlType) : Entry where
  text := text
  sig ts := if ts ∈ forms then some (result (ts.head? = some .bytes)) else none
  forms := forms
  ret vs := result (isBytes vs)

/-- 意味: 値を定めている引数での値を加えたもの。ほかに述べたことと食い違う値は、定めていないものとする（`Entry.keeps`）。 -/
def Entry.valued (e : Entry) (value : List Value → Option (Except Err Value)) : Entry :=
  { e with known := fun vs => (value vs).filter (e.keeps vs) }

theorem isBytes_typed {vs : List Value} {ts : List SqlType} (ht : Row.Typed vs ts) (hn : none ∉ vs) :
    isBytes vs = decide (ts.head? = some .bytes) := by
  match vs, ts, ht with
  | [], [], _ => rfl
  | none :: _, _ :: _, _ => exact absurd (.head _) hn
  | some d :: _, t :: _, h =>
    have h := Datum.optHasType_iff.1 h.1 d rfl
    cases d <;> cases t <;> simp only [Datum.HasType] at h <;> rfl

/-- **An entry made this way says nothing impossible**, if the sample is one of the permitted results. -/
theorem Entry.valued_ok {e : Entry} (result : Bool → SqlType) {value : List Value → Option (Except Err Value)}
    (hs : e.sig = fun ts => if ts ∈ e.forms then some (result (ts.head? = some .bytes)) else none)
    (hr : ∀ vs, e.ret vs = result (isBytes vs)) (hb : e.strict = true ∨ result true = result false)
    (sample : ∀ vs, (e.sample vs).HasType (e.ret vs) ∧ e.fact vs (e.sample vs) = true) : (e.valued value).Ok where
  forms h _ := by
    simp only [valued, hs, Option.ite_none_right_eq_some] at h
    exact h.1
  ret {ts u vs} h ht hn := by
    simp only [valued, hs, Option.ite_none_right_eq_some, Option.some.injEq] at h
    simp only [valued, hr]
    rw [← h.2]
    rcases hb with hb | hb
    · rw [isBytes_typed ht (hn hb)]
    · cases isBytes vs <;> cases decide (ts.head? = some SqlType.bytes) <;> simp [hb]
  known _ _ h := (Entry.keeps_iff (Option.filter_eq_some_iff.1 h).2).1
  knownError h := (Entry.keeps_iff (Option.filter_eq_some_iff.1 h).2).1.error
  settled h := (Entry.keeps_iff (Option.filter_eq_some_iff.1 h).2).2 _ rfl
  sample _ _ _ _ := sample _

end Flowtract.GoogleSql.Core
