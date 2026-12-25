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
(`Env.fns`). What else a result rests on is declared per function and arguments (`Partly.rests`), from a closed list (`Rest`): the moment, the
default time zone, the rules of a named one, the user, keys, the engine; and `unknown`, which stands where nobody declared anything. Two nodes
share a result only if it rests on nothing of this, or on the default time zone alone, which an outside premise fixes (`BuiltinFn.lasting`).
Elsewhere the nodes have values of their own (`RunWorld.own`), and so has a view that is read later. That a declaration is complete is trusted
from the documentation. A function that may answer differently each time (`RAND`,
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

mutual
/-- 意味: `p` の成り立つ値であるか、その中の欄や要素に、どの深さでも、そのような値があること。 -/
def Datum.holds (p : Datum → Bool) : Datum → Bool
  | .arr vs => p (.arr vs) || Datum.anyHolds p vs
  | .struct vs => p (.struct vs) || Datum.anyHolds p vs
  | d => p d
def Datum.anyHolds (p : Datum → Bool) : List Value → Bool
  | [] => false
  | none :: vs => Datum.anyHolds p vs
  | some d :: vs => d.holds p || Datum.anyHolds p vs
end

def Datum.isFloat : Datum → Bool
  | .float _ => true
  | _ => false
def Datum.isTimestamp : Datum → Bool
  | .timestamp _ => true
  | _ => false

/-- Whether the text can hold a number that is not a short whole one: a point, a digit before `e`, a minus before 0, or more than 18 digits in a row (`n` digits
stand before). A text inside quotation marks is looked at like the rest, which is on the safe side.

意味: JSON を書いた文字列に、18 桁までの整数でない数がありうること。`n` は、直前に並ぶ数字の個数。引用符の中の文字も見る。 -/
def wideNumber (n : Nat) : List Char → Bool
  | [] => false
  | '-' :: '0' :: _ => true
  | c :: cs => if c.isDigit then decide (18 ≤ n) || wideNumber (n + 1) cs else c = '.' || (decide (0 < n) && (c = 'e' || c = 'E')) || wideNumber 0 cs

/-- What is written with digits that no page gives: a FLOAT64, a GEOGRAPHY, a number in a JSON that is not a short whole one.

意味: 文字列や JSON に書いたときの桁を、文書が定めていない値。FLOAT64、GEOGRAPHY、短い整数でない数を含みうる JSON。 -/
def Datum.isApprox : Datum → Bool
  | .float _ | .geography _ => true
  | .json s => wideNumber 0 s.toList
  | _ => false

/-- 意味: `isApprox` の値と、NUMERIC、BIGNUMERIC の値。JSON の中では、これらも、丸めた数として書かれうる。 -/
def Datum.isWide : Datum → Bool
  | .numeric _ | .bignumeric _ => true
  | d => d.isApprox

/-- What is said about one function.

意味: 値を定めきっていない組み込み関数について、分かっていること。
* `sig` — 引数の型の並びから決まる結果の型。受け付けない並びでは「なし」。`forms` — そのうち、関数の一覧に載せる引数の型の並びで、引数が 4 つまでのもの。
* `ret` — 引数の値から見た結果の型。NULL でない引数については `sig` と同じ。
* `known` — 値を定めている引数では、その値かエラー。ほかでは「なし」。
* `strict` — 引数の 1 つでも NULL なら、結果も NULL。
* `total` — 引数の型が合えば、失敗しない。
* `fails` — 失敗しうる引数。偽なら、その引数では失敗しない（たとえば、正しいと分かっている正規表現）。値と両方を述べた引数では、値を定めたことにならない
  （`Entry.keeps`）。
* `nonNull` — どの引数も NULL でなければ、結果も NULL でない。
* `fact` — 引数と、NULL でない結果との間に、いつも成り立つこと。
* `sample` — `fact` に合う結果の 1 つ。述べたことに無理が無いことを示すためだけに使う。

`strict`、`total`、`fails`、`nonNull`、`fact` は、書かなければ何も述べない（どの引数でも、失敗、NULL、型の合うどの値も許す）。述べることは、関数ごとに書く。

例: `UPPER` は、引数が NULL でなければ失敗せず、STRING には STRING の値を返す。 -/
structure Entry where
  text : String
  sig : List SqlType → Option SqlType
  forms : List (List SqlType)
  ret : List Value → SqlType
  known : List Value → Option (Except Err Value) := fun _ => none
  strict : Bool := false
  total : Bool := false
  fails : List Value → Bool := fun _ => true
  nonNull : Bool := false
  fact : List Value → Datum → Bool := fun _ _ => true
  sample : List Value → Datum := fun vs => (ret vs).someValue

/-- 意味: 分かっている結果が、値であること。 -/
def Entry.gives (known : List Value → Option (Except Err Value)) (vs : List Value) : Bool :=
  match known vs with
  | some (.ok _) => true
  | _ => false

/-- For a function of which the documentation gives the value of these arguments, and says nothing else of failures.

意味: 値の分かっている引数のほかでは、どこでも失敗しうること。`fails` に使う。 -/
def Entry.outside (known : List Value → Option (Except Err Value)) (vs : List Value) : Bool := !Entry.gives known vs

/-- 意味: 引数 `vs` に対する結果 `r` が、分かっていることに合うこと。 -/
def Entry.Allows (e : Entry) (vs : List Value) (r : Except Err Value) : Prop :=
  match r with
  | .ok none => e.nonNull = false ∨ none ∈ vs
  | .ok (some d) => (e.strict = true → none ∉ vs) ∧ d.HasType (e.ret vs) ∧ e.fact vs d = true
  | .error x => (e.strict = true → none ∉ vs) ∧ e.total = false ∧ e.fails vs = true ∧ x = .argument

instance {e : Entry} {vs : List Value} {r : Except Err Value} : Decidable (e.Allows vs r) := by
  unfold Entry.Allows; split <;> infer_instance

/-- 意味: 分かっている結果のうち、使うもの。ほかに述べたことに合い、値なら、その引数で失敗しうるとは述べていないもの。食い違うところでは、値を定めない。 -/
def Entry.keeps (e : Entry) (vs : List Value) (r : Except Err Value) : Bool :=
  decide (e.Allows vs r) && match r with
    | .ok _ => !decide (e.Allows vs (.error .argument))
    | .error _ => true

theorem Entry.keeps_iff {e : Entry} {vs : List Value} {r : Except Err Value} (h : e.keeps vs r = true) :
    e.Allows vs r ∧ ∀ v, r = .ok v → ¬ e.Allows vs (.error .argument) := by
  unfold Entry.keeps at h
  cases r with
  | error => exact ⟨by simpa using h, nofun⟩
  | ok => simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h; exact ⟨h.1, fun _ _ => h.2⟩

/-- **An entry says nothing impossible**: the known values are of the kind described, and where the function must give a
value there is one.

意味: 分かっていることに無理が無いこと。値を定めている引数では、その値が、ほかに述べたことに合う。値を定めていない引数でも、述べた
ことに合う結果が少なくとも 1 つある。値を定めている引数について、失敗しうるとも述べることはない（`settled`）。 -/
structure Entry.Ok (e : Entry) : Prop where
  forms : ∀ {ts u} {_few : ts.length ≤ 4}, e.sig ts = some u → (∀ t ∈ ts, t ∈ listedTypes) → ts ∈ e.forms
  ret : ∀ {ts u vs}, e.sig ts = some u → Row.Typed vs ts → (e.strict = true → none ∉ vs) → e.ret vs = u
  known : ∀ {ts u vs r}, e.sig ts = some u → Row.Typed vs ts → e.known vs = some r → e.Allows vs r
  knownError : ∀ {vs x}, e.known vs = some (.error x) → x = .argument
  settled : ∀ {vs v}, e.known vs = some (.ok v) → ¬ e.Allows vs (.error .argument)
  sample : ∀ {ts u vs}, e.sig ts = some u → Row.Typed vs ts → none ∉ vs → e.nonNull = true → (e.sample vs).HasType (e.ret vs) ∧ e.fact vs (e.sample vs) = true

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
    · exact ⟨fun _ => hn.1, h.sample hs ht hn.1 hn.2⟩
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

/-- **What a result can rest on beside the arguments.** The name of a function does not settle it: `CAST(s AS DATE FORMAT f)` takes the month from the
clock for one format and not for another.

意味: 関数の結果を決めるもののうち、引数のほかのもの。
* `moment` — 実行した時点。
* `defaultZone` — SQL がタイムゾーンを書いていないときに使われるタイムゾーン。
* `zoneRules` — 名前で指定したタイムゾーンの規則。過去の時刻についても、後から変わることがある。
* `session` — 実行した利用者。
* `keys` — Cloud KMS の鍵と、それを使う権限。
* `engine` — BigQuery の版。近似の値の下の桁、近似の値を書いた文字列、文書に無いバイト列、BigQuery が持つ一覧（公開サフィックスなど）。
* `unknown` — 何に依るかを、文書から決められないもの。 -/
inductive Rest where
  | moment | defaultZone | zoneRules | session | keys | engine | unknown
  deriving DecidableEq, Repr

namespace Rest

/-- An outside premise says that the default time zone is UTC (`Tree.zonePremise`), and the meaning of the functions uses it. Where a script sets another one, the zone
is written into the calls (`Tree.inZone`, `Tree.read_settled`), so it is an argument there and equal arguments still have equal values. Nothing says so of the others.

意味: どのノードでも、後の読み取りでも、同じだと言えるもの。既定のタイムゾーンだけである。 -/
def settled (r : Rest) : Bool := r = .defaultZone

/-- 意味: 報告での書き方。 -/
def text : Rest → String
  | .moment => "the moment of the run (the year, its upper digits and the month that a cast with FORMAT fills in where the text lacks them)"
  | .defaultZone => "the default time zone"
  | .zoneRules => "the rules of a named time zone"
  | .session => "the user (SESSION_USER)"
  | .keys => "a key in Cloud KMS"
  | .engine => "the version of the engine (the last digits of a computed FLOAT64, the text of a FLOAT64, of a GEOGRAPHY and of a number in a JSON, computed shapes and measures of GEOGRAPHY, estimates from sketches, compressed bytes, the list of public suffixes)"
  | .unknown => "something the documentation leaves open"

/-- 意味: `text` の日本語。 -/
def ja : Rest → String
  | .moment => "実行の時点（書式を指定した CAST が、文字列に無い年、年の上の桁、月を補うとき）"
  | .defaultZone => "既定のタイムゾーン"
  | .zoneRules => "名前で指定したタイムゾーンの規則"
  | .session => "実行する人（SESSION_USER）"
  | .keys => "Cloud KMS の鍵"
  | .engine => "BigQuery の版（計算した FLOAT64 の最後の桁、FLOAT64、GEOGRAPHY、JSON の中の数を書いた文字列、計算した GEOGRAPHY の形と計測値、スケッチからの推定値、圧縮したバイト列、公開サフィックスの一覧）"
  | .unknown => "文書が定めていないこと"

def all : List Rest := [.moment, .defaultZone, .zoneRules, .session, .keys, .engine, .unknown]

theorem mem_all (r : Rest) : r ∈ all := by cases r <;> decide

/-- 意味: ノードごとに違いうる結果が何に依るかを述べる、報告の文。`ofJa` はその日本語。 -/
def differs : String :=
  "a result that rests on anything else may differ from node to node: on " ++ ", on ".intercalate ((all.filter (!·.settled)).map text) ++
    ". Where one of them rests on the default time zone, an outside premise says that it is UTC"
def differsJa : String :=
  "ほかのもの、すなわち" ++ "、".intercalate ((all.filter (!·.settled)).map ja) ++
    "に依る結果は、ノードごとに違ってもよいものとして扱う。既定のタイムゾーンに依るものについては、それが UTC であることを外部の前提とする"

end Rest

/-- 意味: 関数の結果が引数のほかに依りうるものの一覧。それぞれに、そうなる引数を添える。 -/
abbrev RestsOn := List (Rest × (List Value → Bool))

/-- 意味: どの引数でも、並べたものに依ること。 -/
def RestsOn.always (rs : List Rest) : RestsOn := rs.map (·, fun _ => true)

/-- 意味: 条件 `p` の成り立つ引数でだけ、並べたものに依ること。 -/
def RestsOn.when (p : List Value → Bool) (rs : List Rest) : RestsOn := rs.map (·, p)

/-- **A family of functions of which only some facts are known.**

意味: 値を定めきっていない関数の仲間。関数ごとに、分かっていること（`entry`）と、それに無理が無いことの証明を持つ。`all` は、その仲間のすべての関数。`code` と
`ctor` は、関数を見分ける数の並びと、Lean での書き方。`rests` は、結果が引数のほかに何に依るかを、そうなる引数とともに並べたもの。文書が結果を引数だけで定めているときに限り、空とする。
書かなければ、どの引数でも `unknown` である。値を定めている引数では、使わない。 -/
class Partly (F : Type) where
  entry : F → Entry
  rests : F → RestsOn := fun _ => .always [.unknown]
  code : F → List Nat
  ctor : F → Ctor
  all : List F
  code_inj : ∀ {f g : F}, code f = code g → f = g
  ok : ∀ f : F, (entry f).Ok

end Flowtract.GoogleSql.Core
