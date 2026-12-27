import Flowtract.GoogleSql.Core.Builtin

/-!
# Flowtract.GoogleSql.Core.Builtin.Shape — entries with one type of result

Most functions of which only facts are known give one type, whatever their arguments are. For them an entry is written
with `Entry.giving`, and what is left to show is that the known values fit the facts. `Entry.table` is an entry with a list of argument types, and
`Entry.sure` adds known values and keeps those that fit, so that nothing is left to show for them: a value beside a possible failure is dropped.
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
    (hv : ∀ {vs v}, e.known vs = some (.ok v) → ¬ e.Allows vs (.error .argument))
    (hx : ∀ vs, (e.sample vs).HasType u ∧ e.fact vs (e.sample vs) = true) : e.Ok where
  forms h := by
    simp only [hs, Option.ite_none_right_eq_some] at h; exact hf h.1
  ret h _ _ := by
    simp only [hs, Option.ite_none_right_eq_some, Option.some.injEq] at h; rw [hr]; exact h.2
  known h ht hv := by
    simp only [hs, Option.ite_none_right_eq_some] at h; exact (hk h.1 ht hv).1
  knownError := he
  settled := hv
  sample _ _ _ _ := by rw [hr]; exact hx _

/-- The same without known values. -/
theorem Entry.ok_open {e : Entry} {takes : List SqlType → Bool} {u : SqlType} (hs : e.sig = fun ts => if takes ts then some u else none)
    (hr : e.ret = fun _ => u) (hf : ∀ {ts}, takes ts = true → (∀ t ∈ ts, t ∈ listedTypes) → ts ∈ e.forms)
    (hk : e.known = fun _ => none) (hx : ∀ vs, (e.sample vs).HasType u ∧ e.fact vs (e.sample vs) = true) : e.Ok :=
  Entry.ok_of hs hr hf (fun _ _ h => by simp [hk] at h) (fun h => by simp [hk] at h) (fun h => by simp [hk] at h) hx

/-- An entry that lists the types of its arguments and knows no value and no fact beyond its flags. -/
theorem Entry.of_ok {text : String} {forms : List (List SqlType)} {u : SqlType} {strict total nonNull : Bool} {fails : List Value → Bool} :
    { Entry.of text forms u with strict := strict, total := total, nonNull := nonNull, fails := fails : Entry }.Ok :=
  Entry.ok_open (takes := (decide <| · ∈ forms)) (u := u) rfl rfl (fun h _ => by simpa [Entry.of, Entry.giving] using h) rfl
    fun _ => ⟨SqlType.someValue_hasType u, rfl⟩

/-- 意味: 最初の引数が JSON なら `a`、そうでなければ `b`。 -/
def byFirst {α : Type} (a b : α) : List Value → α
  | some (.json _) :: _ => a
  | _ => b

theorem byFirst_some {a b : SqlType} (vs : List Value) : (byFirst a b vs).someValue.HasType (byFirst a b vs) := SqlType.someValue_hasType _

/-- 意味: 受け付ける引数の型の並びを挙げ（`forms`。引数が 5 つ以上のものは `many` で決める）、結果の型を、最初の引数が JSON なら `a`、そうでなければ `b` とした、関数について分かっていること。 -/
def Entry.table (text : String) (forms : List (List SqlType)) (a b : SqlType) (many : List SqlType → Bool := fun _ => false) : Entry where
  text := text
  sig ts := if ts ∈ forms ∨ (4 < ts.length ∧ many ts = true) then some (if ts.head? = some .json then a else b) else none
  forms := forms
  ret := byFirst a b

/-- 意味: 値を定めている引数を足したもの。`known` の値のうち、ほかに述べたことと食い違わないものだけを使う（`Entry.keeps`）。 -/
def Entry.sure (e : Entry) (known : List Value → Option (Except Err Value)) : Entry :=
  { e with known := fun vs => match known vs with
      | some r => if e.keeps vs r then some r else none
      | none => none }

/-- **An entry made by `table` and `sure` says nothing impossible**, if its sample fits its facts. -/
theorem Entry.table_ok_of {text : String} {forms : List (List SqlType)} {a b : SqlType} {many : List SqlType → Bool}
    {strict total nonNull : Bool}
    {fails : List Value → Bool} {fact : List Value → Datum → Bool} {sample : List Value → Datum}
    {known : List Value → Option (Except Err Value)} (h : a = b ∨ strict = true)
    (hx : nonNull = true → ∀ vs, (sample vs).HasType (byFirst a b vs) ∧ fact vs (sample vs) = true) :
    (Entry.sure { Entry.table text forms a b many with
      strict := strict, total := total, nonNull := nonNull, fails := fails, fact := fact, sample := sample } known).Ok where
  forms {ts u few} hs _ := by
    simp only [Entry.sure, Entry.table, Option.ite_none_right_eq_some] at hs
    exact hs.1.resolve_right fun h => absurd h.1 (by omega)
  ret {ts u vs} hs ht hn := by
    simp only [Entry.sure, Entry.table, Option.ite_none_right_eq_some, Option.some.injEq] at hs hn ⊢
    obtain ⟨_, rfl⟩ := hs
    rcases h with rfl | h
    · rw [ite_self]; unfold byFirst; split <;> rfl
    · match vs, ts, ht with
      | [], [], _ => rfl
      | none :: _, _ :: _, _ => exact absurd (.head _) (hn h)
      | some d :: _, t :: _, ht =>
        have hd : d.HasType t := ht.1
        cases d <;> cases t <;> simp only [Datum.HasType] at hd <;> rfl
  known _ _ h := by
    simp only [Entry.sure] at h
    split at h
    · split at h <;> cases h; exact (Entry.keeps_iff ‹_›).1
    · cases h
  knownError h := by
    simp only [Entry.sure] at h
    split at h
    · split at h <;> cases h; exact (Entry.keeps_iff ‹_›).1.error
    · cases h
  settled h := by
    simp only [Entry.sure] at h
    split at h
    · split at h <;> cases h; exact (Entry.keeps_iff ‹_›).2 _ rfl
    · cases h
  sample _ _ _ hn := hx hn _

theorem Entry.table_ok {text : String} {forms : List (List SqlType)} {a b : SqlType} {many : List SqlType → Bool}
    {strict total nonNull : Bool}
    {fails : List Value → Bool} {fact : List Value → Datum → Bool} {sample : List Value → Datum}
    {known : List Value → Option (Except Err Value)} (h : a = b ∨ strict = true)
    (hx : ∀ vs, (sample vs).HasType (byFirst a b vs) ∧ fact vs (sample vs) = true) :
    (Entry.sure { Entry.table text forms a b many with
      strict := strict, total := total, nonNull := nonNull, fails := fails, fact := fact, sample := sample } known).Ok :=
  Entry.table_ok_of h fun _ => hx

end Flowtract.GoogleSql.Core
