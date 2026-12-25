import Flowtract.GoogleSql.Core.Lib

/-!
# Flowtract.GoogleSql.Core.Builtin — functions of which only some facts are known

For many functions of GoogleSQL a complete meaning is not written here: `UPPER` needs the tables of Unicode,
and `REGEXP_CONTAINS` the matching of RE2. They are used all the same. What Flowtract knows about
such a function is an `Entry`:

* its types;
* for some arguments the value (`known`), for example `UPPER` on ASCII;
* the documented facts: whether NULL gives NULL, whether it can fail, whether the result can be NULL, and more (`fact`).

**It is one function, as far as its result rests on its arguments alone.** Within one node the same arguments give one value
(`Env.fns`). Between nodes this holds only where the documentation presents the result as one of the arguments
(`Partly.lasting`). The user who runs a query, a list or a set of rules that is changed from time to time (public suffixes, the rules of
the time zones), and the permission to use a key can be others when another node runs, or when a view is read later:
there the nodes have values of their own (`RunWorld.own`). A function that may answer differently each time (`RAND`,
`GENERATE_UUID`) is not of this kind. The same arguments are the same **values**: two values that `=` calls equal can be
different (`1 MONTH` and `30 DAY`), and nothing is said about them.

A goal speaks about **every** function with the facts (`Fns`), so a proof can use nothing else: no value, no order, not
that different arguments give different results. There always is such a function (`Fns.plain`), so no goal is true for
want of one. That the real function has the facts is trusted from the official documentation (`TrustBoundary`).
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: それぞれの型の、NULL でない値の 1 つ。 -/
def SqlType.someValue : SqlType → Datum
  | .bool => .bool false
  | .int64 => .int 0
  | .float64 => .float (.ofInt 0)
  | .string => .str ""
  | .date => .date 0
  | .timestamp => .timestamp 0
  | .json => .json "null"
  | .numeric => .numeric 0
  | .bignumeric => .bignumeric 0
  | .bytes => .bytes []
  | .time => .time 0
  | .datetime => .datetime 0
  | .interval => .interval 0 0 0
  | .geography => .geography ""
  | .range _ => .range none none
  | .array _ => .arr []
  | .struct fs => .struct (nulls fs.length)

theorem SqlType.someValue_hasType (t : SqlType) : t.someValue.HasType t := by
  cases t <;> simp only [SqlType.someValue, Datum.HasType] <;> try decide
  case range r => exact ⟨nofun, nofun, nofun⟩
  case array t => exact ⟨by decide, trivial⟩
  case struct fs => simpa using nulls_typed (fs.map (·.2))

/-- What is said about one function.

意味: 値を定めきっていない組み込み関数について、分かっていること。
* `sig` — 引数の型の並びから決まる結果の型。受け付けない並びでは「なし」。`forms` — そのうち、関数の一覧に載せる引数の型の並びで、引数が 4 つまでのもの。
* `ret` — 引数の値から見た結果の型。NULL でない引数については `sig` と同じ。
* `known` — 値を定めている引数では、その値かエラー。ほかでは「なし」。
* `strict` — 引数の 1 つでも NULL なら、結果も NULL。
* `total` — 引数の型が合えば、失敗しない。
* `fails` — 失敗しうる引数。偽なら、その引数では失敗しない（たとえば、正しいと分かっている正規表現）。
* `nonNull` — どの引数も NULL でなければ、結果も NULL でない。
* `fact` — 引数と、NULL でない結果との間に、いつも成り立つこと。
* `sample` — `fact` に合う結果の 1 つ。述べたことに無理が無いことを示すためだけに使う。

例: `UPPER` は、引数が NULL でなければ失敗せず、STRING には STRING の値を返す。 -/
structure Entry where
  text : String
  sig : List SqlType → Option SqlType
  forms : List (List SqlType)
  ret : List Value → SqlType
  known : List Value → Option (Except Err Value) := fun _ => none
  strict : Bool := true
  total : Bool := false
  fails : List Value → Bool := fun _ => true
  nonNull : Bool := true
  fact : List Value → Datum → Bool := fun _ _ => true
  sample : List Value → Datum := fun vs => (ret vs).someValue

/-- 意味: 引数 `vs` に対する結果 `r` が、分かっていることに合うこと。 -/
def Entry.Allows (e : Entry) (vs : List Value) (r : Except Err Value) : Prop :=
  match r with
  | .ok none => e.nonNull = false ∨ none ∈ vs
  | .ok (some d) => (e.strict = true → none ∉ vs) ∧ d.HasType (e.ret vs) ∧ e.fact vs d = true
  | .error x => (e.strict = true → none ∉ vs) ∧ e.total = false ∧ e.fails vs = true ∧ x = .argument

instance {e : Entry} {vs : List Value} {r : Except Err Value} : Decidable (e.Allows vs r) := by
  unfold Entry.Allows; split <;> infer_instance

/-- **An entry says nothing impossible**: the known values are of the kind described, and where the function must give a
value there is one.

意味: 分かっていることに無理が無いこと。値を定めている引数では、その値が、ほかに述べたことに合う。値を定めていない引数でも、述べた
ことに合う結果が少なくとも 1 つある。 -/
structure Entry.Ok (e : Entry) : Prop where
  forms : ∀ {ts u} {_few : ts.length ≤ 4}, e.sig ts = some u → (∀ t ∈ ts, t ∈ listedTypes) → ts ∈ e.forms
  ret : ∀ {ts u vs}, e.sig ts = some u → Row.Typed vs ts → (e.strict = true → none ∉ vs) → e.ret vs = u
  known : ∀ {ts u vs r}, e.sig ts = some u → Row.Typed vs ts → e.known vs = some r → e.Allows vs r
  knownError : ∀ {vs x}, e.known vs = some (.error x) → x = .argument
  sample : ∀ {ts u vs}, e.sig ts = some u → Row.Typed vs ts → none ∉ vs → (e.sample vs).HasType (e.ret vs) ∧ e.fact vs (e.sample vs) = true

/-- 意味: 分かっていることに合う結果の 1 つ。NULL の引数には NULL、失敗しうる関数では失敗。 -/
def Entry.plain (e : Entry) (vs : List Value) : Except Err Value :=
  if none ∈ vs ∨ e.nonNull = false then .ok none else if e.total || !e.fails vs then .ok (some (e.sample vs)) else .error .argument

section
variable {e : Entry} {vs : List Value} {r : Except Err Value}

theorem Entry.Ok.plain (h : e.Ok) {ts : List SqlType} {u : SqlType} (hs : e.sig ts = some u) (ht : Row.Typed vs ts) : e.Allows vs (e.plain vs) := by
  unfold Entry.plain
  split
  · rename_i hn; exact hn.symm
  · rename_i hn
    simp only [not_or, Bool.not_eq_false] at hn
    split
    · exact ⟨fun _ => hn.1, h.sample hs ht hn.1⟩
    · rename_i hf
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true, Bool.not_eq_false] at hf
      exact ⟨fun _ => hn.1, hf.1, hf.2, rfl⟩

theorem Entry.plain_error {x : Err} (h : e.plain vs = .error x) : x = .argument := by
  unfold Entry.plain at h; (repeat' split at h) <;> cases h; rfl

/-- What a permitted result is, seen from the rest of the model. -/
theorem Entry.Ok.sound (ok : e.Ok) (h : e.Allows vs r) {ts : List SqlType} {u : SqlType} (hs : e.sig ts = some u)
    (ht : Row.Typed vs ts) : Judged r u := by
  match r, h with
  | .ok none, _ => exact Value.null_hasType _
  | .ok (some d), h => exact hasType_some.2 (ok.ret hs ht h.1 ▸ h.2.1)
  | .error x, h => rw [h.2.2.2]; rfl

theorem Entry.Allows.value (h : e.Allows vs r) (ht : e.total = true) : ∃ v, r = .ok v := by
  match r, h with
  | .ok v, _ => exact ⟨v, rfl⟩
  | .error x, h => exact absurd (ht.symm.trans h.2.1) (by decide)

theorem Entry.Allows.error {x : Err} (h : e.Allows vs (.error x)) : x = .argument := h.2.2.2

/-- 題名: 失敗しないと文書から分かっている引数では、関数は値を返す -/
theorem Entry.Allows.succeeds (h : e.Allows vs r) (hf : e.fails vs = false) : ∃ v, r = .ok v := by
  match r, h with
  | .ok v, _ => exact ⟨v, rfl⟩
  | .error x, h => exact absurd (hf.symm.trans h.2.2.1) (by decide)

/-- 題名: NULL を渡せば NULL を返すと文書にある関数は、NULL の引数に NULL を返す -/
theorem Entry.Allows.null (h : e.Allows vs r) (hs : e.strict = true) (hn : none ∈ vs) : r = .ok none := by
  match r, h with
  | .ok none, _ => rfl
  | .ok (some d), h => exact absurd hn (h.1 hs)
  | .error x, h => exact absurd hn (h.1 hs)

/-- What a proof about a function learns from arguments that are not NULL. -/
theorem Entry.Allows.some (h : e.Allows vs r) (hn : none ∉ vs) (hnn : e.nonNull = true) (ht : e.total = true) :
    ∃ d : Datum, r = .ok (some d) ∧ d.HasType (e.ret vs) ∧ e.fact vs d = true := by
  match r, h with
  | .ok none, h => rcases h with h | h
                   · rw [hnn] at h; cases h
                   · exact absurd h hn
  | .ok (Option.some d), h => exact ⟨d, rfl, h.2⟩
  | .error x, h => exact absurd (ht.symm.trans h.2.1) (by decide)
end

/-- **A family of functions of which only some facts are known.**

意味: 値を定めきっていない関数の仲間。関数ごとに、分かっていること（`entry`）と、それに無理が無いことの証明を持つ。`all` は、その仲間のすべての関数。`code` と
`ctor` は、関数を見分ける数の並びと、Lean での書き方。`lasting` は、その引数での結果が、文書によれば引数だけで決まり、誰がいつ実行しても
同じであること。確かでなければ偽とする。値を定めている引数では、使わない。 -/
class Partly (F : Type) where
  entry : F → Entry
  lasting : F → List Value → Bool
  code : F → List Nat
  ctor : F → Ctor
  all : List F
  code_inj : ∀ {f g : F}, code f = code g → f = g
  ok : ∀ f : F, (entry f).Ok

end Flowtract.GoogleSql.Core
