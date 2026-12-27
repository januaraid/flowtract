import Flowtract.GoogleSql.Core.Builtin.Text
import Flowtract.GoogleSql.Core.Builtin.Text.Examples
import Flowtract.GoogleSql.Core.Builtin.Number
import Flowtract.GoogleSql.Core.Builtin.Arr
import Flowtract.GoogleSql.Core.Builtin.Time
import Flowtract.GoogleSql.Core.Builtin.Cast
import Flowtract.GoogleSql.Core.Builtin.Json
import Flowtract.GoogleSql.Core.Builtin.Other
import Flowtract.GoogleSql.Core.Builtin.Typed
import Flowtract.GoogleSql.Core.Builtin.Geo
import Flowtract.GoogleSql.Core.Builtin.Crypt
import Flowtract.GoogleSql.Core.Builtin.Sketch
import Flowtract.GoogleSql.Core.Builtin.Twofold

/-!
# Flowtract.GoogleSql.Core.Builtins — all functions of which only some facts are known, and what a run fixes for them
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 値を定めきっていない組み込み関数。仲間ごとのファイルに、分かっていることを書いてある。 -/
inductive BuiltinFn where
  | text (f : TextFact)
  | number (f : NumberFact)
  | arr (f : ArrFact)
  | time (f : TimeFact)
  | cast (f : CastFact)
  | json (f : JsonFact)
  | other (f : OtherFact)
  | typed (f : TypedFact)
  | geo (f : GeoFact)
  | crypt (f : CryptFact)
  | sketch (f : SketchFact)
  | twofold (f : TwofoldFact)
  deriving DecidableEq, Repr

namespace BuiltinFn

def entry : BuiltinFn → Entry
  | .text f => Partly.entry f
  | .number f => Partly.entry f
  | .arr f => Partly.entry f
  | .time f => Partly.entry f
  | .cast f => Partly.entry f
  | .json f => Partly.entry f
  | .other f => Partly.entry f
  | .typed f => Partly.entry f
  | .geo f => Partly.entry f
  | .crypt f => Partly.entry f
  | .sketch f => Partly.entry f
  | .twofold f => Partly.entry f

/-- 意味: 結果が引数のほかに依りうるものと、そうなる引数（`Partly.rests`）。 -/
def restsOn : BuiltinFn → RestsOn
  | .text f => Partly.rests f
  | .number f => Partly.rests f
  | .arr f => Partly.rests f
  | .time f => Partly.rests f
  | .cast f => Partly.rests f
  | .json f => Partly.rests f
  | .other f => Partly.rests f
  | .typed f => Partly.rests f
  | .geo f => Partly.rests f
  | .crypt f => Partly.rests f
  | .sketch f => Partly.rests f
  | .twofold f => Partly.rests f

/-- 意味: その引数での結果が、引数のほかに依るもの。 -/
def rests (f : BuiltinFn) (vs : List Value) : List Rest := (f.restsOn.filter (·.2 vs)).map (·.1)

/-- 意味: どれかの引数で、引数のほかに依りうるもののうち、どのノードでも同じだとは言えないもの。 -/
def varies (f : BuiltinFn) : List Rest := (f.restsOn.map (·.1)).filter (!·.settled)

/-- 意味: その引数での結果が、誰がいつ実行しても同じであること。引数のほかに依るものが無いか、どのノードでも同じだと言えるもの（既定のタイムゾーン）だけであるとき。 -/
def lasting (f : BuiltinFn) (vs : List Value) : Bool := (f.rests vs).all Rest.settled

/-- 題名: 2 つのノードで同じだと言えるのは、依るものが、既定のタイムゾーンのほかに無い結果だけである

変数:
* `f`、`vs` — 値を定めきっていない関数と、その引数 -/
theorem lasting_iff {f : BuiltinFn} {vs : List Value} : f.lasting vs = true ↔ ∀ r ∈ f.rests vs, r = .defaultZone := by
  simp [lasting, List.all_eq_true, Rest.settled]

/-- 題名: ノードごとに違いうる結果の、依るものは、引数を見ずに作る一覧に、必ずある

変数:
* `f`、`vs` — 値を定めきっていない関数と、その引数 -/
theorem varies_of_not_lasting {f : BuiltinFn} {vs : List Value} (h : f.lasting vs = false) : ∃ r ∈ f.rests vs, r ∈ f.varies := by
  simp only [lasting, List.all_eq_false, Bool.not_eq_true] at h
  obtain ⟨r, hr, hs⟩ := h
  refine ⟨r, hr, List.mem_filter.2 ⟨?_, by rw [hs]; rfl⟩⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
  exact List.mem_map.2 ⟨x, (List.mem_filter.1 hx).1, rfl⟩

def code : BuiltinFn → List Nat
  | .text f => 0 :: Partly.code f
  | .number f => 1 :: Partly.code f
  | .arr f => 2 :: Partly.code f
  | .time f => 3 :: Partly.code f
  | .cast f => 4 :: Partly.code f
  | .json f => 5 :: Partly.code f
  | .other f => 6 :: Partly.code f
  | .typed f => 7 :: Partly.code f
  | .geo f => 8 :: Partly.code f
  | .crypt f => 9 :: Partly.code f
  | .sketch f => 10 :: Partly.code f
  | .twofold f => 11 :: Partly.code f

/-- 意味: 関数の、Lean での書き方。 -/
def ctor : BuiltinFn → Ctor
  | .text f => .mk "text" [Partly.ctor f]
  | .number f => .mk "number" [Partly.ctor f]
  | .arr f => .mk "arr" [Partly.ctor f]
  | .time f => .mk "time" [Partly.ctor f]
  | .cast f => .mk "cast" [Partly.ctor f]
  | .json f => .mk "json" [Partly.ctor f]
  | .other f => .mk "other" [Partly.ctor f]
  | .typed f => .mk "typed" [Partly.ctor f]
  | .geo f => .mk "geo" [Partly.ctor f]
  | .crypt f => .mk "crypt" [Partly.ctor f]
  | .sketch f => .mk "sketch" [Partly.ctor f]
  | .twofold f => .mk "twofold" [Partly.ctor f]

theorem code_inj {f g : BuiltinFn} (h : code f = code g) : f = g := by
  cases f <;> cases g <;> simp only [code, List.cons.injEq, true_and, reduceCtorEq, false_and, Nat.reduceEqDiff] at h
  all_goals first | rw [Partly.code_inj h] | (revert h; simp)

theorem ok (f : BuiltinFn) : f.entry.Ok := by cases f <;> exact Partly.ok _

def sig (f : BuiltinFn) : List SqlType → Option SqlType := f.entry.sig

end BuiltinFn

/-- **What is fixed for the functions of `BuiltinFn`**: one function for each, with the facts of its entry.

意味: 値を定めきっていない組み込み関数の値。関数ごとに、引数の値から結果が 1 つ決まり、どの結果も、その関数について
分かっていること（`Entry.Allows`）に合う。ほかのことは何も分からない。 -/
structure Fns where
  app : BuiltinFn → List Value → Except Err Value
  allowed : ∀ (f : BuiltinFn) (ts : List SqlType) (u : SqlType) (vs : List Value), f.sig ts = some u → Row.Typed vs ts →
    f.entry.Allows vs (app f vs)
  error : ∀ (f : BuiltinFn) (vs : List Value) (x : Err), app f vs = .error x → x = .argument

/-- 題名: 分かっていることだけに合う関数が、必ずある

**There always are such functions**, so nothing is proved merely because none exists. -/
def Fns.plain : Fns := ⟨fun f => f.entry.plain, fun f _ _ _ hs ht => f.ok.plain hs ht, fun _ _ _ h => Entry.plain_error h⟩

instance : Inhabited Fns := ⟨Fns.plain⟩

/-- The value of such a function: the known one, or what the run fixes.

意味: 値を定めきっていない関数の値。値を定めている引数ではその値、ほかの引数では、実行が定める値。 -/
def Fns.value (F : Fns) (f : BuiltinFn) (vs : List Value) : Except Err Value :=
  match f.entry.known vs with
  | some r => r
  | none => F.app f vs

/-- 題名: 値を定めきっていない関数の値は、いつも、分かっていることに合う -/
theorem Fns.value_allowed (F : Fns) {f : BuiltinFn} {ts : List SqlType} {u : SqlType} {vs : List Value} (hs : f.sig ts = some u)
    (ht : Row.Typed vs ts) : f.entry.Allows vs (F.value f vs) := by
  unfold Fns.value
  split
  · exact f.ok.known hs ht ‹_›
  · exact F.allowed f ts _ vs hs ht

theorem Fns.value_error (F : Fns) {f : BuiltinFn} {vs : List Value} {x : Err} (h : F.value f vs = .error x) : x = .argument := by
  unfold Fns.value at h
  split at h
  · subst h; exact f.ok.knownError ‹_›
  · exact F.error _ _ _ h

/-- 題名: 値を定めきっていない関数も、失敗しえない引数では、必ず値を返す -/
theorem Fns.value_succeeds (F : Fns) {f : BuiltinFn} {ts : List SqlType} {u : SqlType} {vs : List Value} (hs : f.sig ts = some u)
    (ht : Row.Typed vs ts) (h : f.entry.total = true ∨ f.entry.fails vs = false) : ∃ v, F.value f vs = .ok v :=
  h.elim (F.value_allowed hs ht).value (F.value_allowed hs ht).succeeds

/-- 題名: 文書が結果を 1 つに決めていない引数での関数の値は、文書の 2 通りの読み方が与える結果のどちらかである -/
theorem Fns.value_twofold (F : Fns) {f : TwofoldFact} (hf : f.strict = true) {u : SqlType} {vs : List Value}
    (hs : (BuiltinFn.twofold f).sig f.types = some u) (ht : Row.Typed vs f.types) (hn : none ∉ vs) :
    F.value (.twofold f) vs = f.first vs ∨ some (F.value (.twofold f) vs) = f.other vs := by
  have ha := F.value_allowed (f := .twofold f) hs ht
  cases hk : f.entry.known vs with
  | none => exact f.two hf ht hn hk ha
  | some r =>
    have hv : F.value (.twofold f) vs = r := by
      unfold Fns.value
      rw [show (BuiltinFn.twofold f).entry.known vs = some r from hk]
    rw [hv]
    simp only [TwofoldFact.entry, TwofoldFact.known, hn, and_false, ↓reduceIte] at hk
    split at hk <;> cases hk
    exact .inl rfl

/-- **The functions a node of a run has**: those of the run where the result rests on the arguments alone, those of the node elsewhere.

意味: 1 つのノードでの関数の値。結果が引数だけで決まるところ（`BuiltinFn.lasting`）では、実行の全体で共通の `F` の値、ほかでは、そのノードの `own` の値。 -/
def Fns.mix (F own : Fns) : Fns where
  app f vs := if f.lasting vs then F.app f vs else own.app f vs
  allowed f ts u vs hs ht := by
    split
    · exact F.allowed f ts u vs hs ht
    · exact own.allowed f ts u vs hs ht
  error f vs x h := by
    split at h
    · exact F.error _ _ _ h
    · exact own.error _ _ _ h

theorem Fns.mix_value {F own : Fns} {f : BuiltinFn} {vs : List Value} :
    (F.mix own).value f vs = if f.lasting vs then F.value f vs else own.value f vs := by
  unfold Fns.value Fns.mix
  cases f.entry.known vs <;> simp

theorem Fns.mix_self (F : Fns) : F.mix F = F := by
  cases F
  simp only [Fns.mix, ite_self]

theorem Fns.mix_mix (F own G : Fns) : F.mix (own.mix G) = F.mix G := by
  simp only [Fns.mix, Fns.mk.injEq]
  funext f vs
  split <;> rfl

/-- 意味: 反例が仮定する、値を定めきっていない関数の値 1 つ。関数、引数の値、結果。結果が引数だけで決まらない関数（`BuiltinFn.lasting` が偽）では、
値はノードごとに違いうるので、どのノードでの値かを `node` に書く。ほかの関数では書かない。 -/
structure BuiltinValue where
  fn : BuiltinFn
  args : List Value
  result : Except Err Value
  node : Option String := none
  deriving DecidableEq

/-- **A finite list of values**, as a counterexample states it, put in the place of the values of `F`. A value that does not
fit the facts is not put there. -/
def Fns.with (F : Fns) (l : List BuiltinValue) : Fns where
  app f vs := match l.find? fun x => decide (x.fn = f ∧ x.args = vs ∧ f.entry.Allows vs x.result) with
    | some x => x.result
    | none => F.app f vs
  allowed f ts u vs hs ht := by
    split
    · rename_i x hx
      have := List.find?_some hx
      simp only [decide_eq_true_eq] at this
      exact this.2.2
    · exact F.allowed f ts _ vs hs ht
  error f vs x h := by
    split at h
    · rename_i y hy
      have := List.find?_some hy
      simp only [decide_eq_true_eq] at this
      exact (h ▸ this.2.2).error
    · exact F.error _ _ _ h

end Flowtract.GoogleSql.Core
