import Flowtract.GoogleSql.Core.Builtin

/-!
# Flowtract.GoogleSql.Core.Builtin.Shape — entries with one type of result

Most functions of which only facts are known give one type, whatever their arguments are. For them an entry is written
with `Entry.giving`, and what is left to show is that the known values fit the facts.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 受け付ける引数の型の並び（`takes`）と、いつも同じ結果の型から作る、関数について分かっていること。ほかの欄は、初めは何も述べない。 -/
def Entry.giving (text : String) (takes : List SqlType → Bool) (forms : List (List SqlType)) (u : SqlType) : Entry where
  text := text
  sig ts := if takes ts then some u else none
  forms := forms
  ret _ := u

/-- 意味: 引数の型の並びを、すべて挙げたもの。 -/
def Entry.of (text : String) (forms : List (List SqlType)) (u : SqlType) : Entry := .giving text (decide <| · ∈ forms) forms u

/-- **What is to be shown for an entry with one type of result.** -/
theorem Entry.ok_of {e : Entry} {takes : List SqlType → Bool} {u : SqlType} (hs : e.sig = fun ts => if takes ts then some u else none)
    (hr : e.ret = fun _ => u) (hf : ∀ {ts}, takes ts = true → (∀ t ∈ ts, t ∈ listedTypes) → ts ∈ e.forms)
    (hk : ∀ {ts vs r}, takes ts = true → Row.Typed vs ts → e.known vs = some r → e.Allows vs r ∧ ∀ x, r = .error x → x = .argument)
    (he : ∀ {vs x}, e.known vs = some (.error x) → x = .argument)
    (hx : ∀ vs, (e.sample vs).HasType u ∧ e.fact vs (e.sample vs) = true) : e.Ok where
  forms h := by
    simp only [hs, Option.ite_none_right_eq_some] at h; exact hf h.1
  ret h _ _ := by
    simp only [hs, Option.ite_none_right_eq_some, Option.some.injEq] at h; rw [hr]; exact h.2
  known h ht hv := by
    simp only [hs, Option.ite_none_right_eq_some] at h; exact (hk h.1 ht hv).1
  knownError := he
  sample _ _ _ := by rw [hr]; exact hx _

/-- The same without known values. -/
theorem Entry.ok_open {e : Entry} {takes : List SqlType → Bool} {u : SqlType} (hs : e.sig = fun ts => if takes ts then some u else none)
    (hr : e.ret = fun _ => u) (hf : ∀ {ts}, takes ts = true → (∀ t ∈ ts, t ∈ listedTypes) → ts ∈ e.forms)
    (hk : e.known = fun _ => none) (hx : ∀ vs, (e.sample vs).HasType u ∧ e.fact vs (e.sample vs) = true) : e.Ok :=
  Entry.ok_of hs hr hf (fun _ _ h => by simp [hk] at h) (fun h => by simp [hk] at h) hx

/-- An entry that lists the types of its arguments and knows no value and no fact beyond its flags. -/
theorem Entry.of_ok {text : String} {forms : List (List SqlType)} {u : SqlType} {strict total nonNull : Bool} {fails : List Value → Bool} :
    { Entry.of text forms u with strict := strict, total := total, nonNull := nonNull, fails := fails : Entry }.Ok :=
  Entry.ok_open (takes := (decide <| · ∈ forms)) (u := u) rfl rfl (fun h _ => by simpa [Entry.of, Entry.giving] using h) rfl
    fun _ => ⟨SqlType.someValue_hasType u, rfl⟩

end Flowtract.GoogleSql.Core
