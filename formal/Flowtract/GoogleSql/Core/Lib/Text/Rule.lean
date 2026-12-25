import Flowtract.GoogleSql.Core.Lib.Family
import Flowtract.GoogleSql.Core.Lib.Text.Seq

/-!
# Flowtract.GoogleSql.Core.Lib.Text.Rule — how a function on STRING and BYTES is written

A `TextRule` is all the data of one function, and `TextRule.Ok` the one statement to prove about it; the proofs `Family`
asks for follow. The tactic `text_rule` proves it for a function that is written by the cases of its arguments.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 文字列とバイト列の関数 1 つ。
* `sig` — 引数の型の並びから決まる、結果の型。`forms` — 一覧に載せる引数の型の並び。
* `app` — 引数の値から決まる、値かエラー。
* `refuses` — 受け付けない値（負の長さなど）があり、エラーになりうること。
* `measured` — 長さか要素の数を結果に含み、それが INT64 に収まる必要があること。 -/
structure TextRule where
  text : String
  sig : List SqlType → Option SqlType
  forms : List (List SqlType)
  app : List Value → Except Err Value
  refuses : Bool := false
  measured : Bool := false

/-- What a function of the family gives for arguments of its types. -/
def TextRule.Gives (refuses : Bool) (r : Except Err Value) (u : SqlType) : Prop :=
  match r with
  | .ok v => v.HasType u
  | .error e => e = .size .length ∨ refuses = true ∧ e = .argument

structure TextRule.Ok (r : TextRule) : Prop where
  forms : ∀ {ts u}, r.sig ts = some u → ts.length ≤ 4 → ts ∈ r.forms
  typed : ∀ {ts u vs}, r.sig ts = some u → Row.Typed vs ts → TextRule.Gives r.refuses (r.app vs) u
  size : ∀ {vs k}, r.app vs = .error (.size k) → r.measured = true ∧ k = .length

/-- A function that is NULL when an argument is NULL, with the types it takes and the type of the result for each.

意味: 引数の 1 つでも NULL なら NULL になる関数。`forms` は、引数の型の並びと、そのときの結果の型。`run` は、NULL でない引数の値から決まる、値かエラー。 -/
def TextRule.strict (text : String) (forms : List (List SqlType × SqlType)) (run : List Datum → Except Err Value)
    (refuses : Bool := false) (measured : Bool := false) : TextRule where
  text := text
  sig ts := forms.lookup ts
  forms := forms.map (·.1)
  app := strictN run
  refuses := refuses
  measured := measured

theorem mem_of_lookup : ∀ {l : List (List SqlType × SqlType)} {ts : List SqlType} {u : SqlType}, l.lookup ts = some u → (ts, u) ∈ l
  | [], _, _, h => by cases h
  | (a, b) :: l, ts, u, h => by
    simp only [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; exact .head _
    · exact .tail _ (mem_of_lookup h)

theorem TextRule.strict_ok {text : String} {forms : List (List SqlType × SqlType)} {run : List Datum → Except Err Value} {refuses measured : Bool}
    (ht : ∀ p ∈ forms, ∀ ds, Row.Typed (ds.map some) p.1 → Gives refuses (run ds) p.2)
    (hs : ∀ ds k, run ds = .error (.size k) → measured = true ∧ k = .length) : (strict text forms run refuses measured).Ok where
  forms h _ := List.mem_map.2 ⟨_, mem_of_lookup h, rfl⟩
  typed h hv := by
    simp only [strict] at h ⊢
    rcases strictN_cases (f := run) hv with e | ⟨ds, rfl, e⟩ <;> rw [e]
    · exact Value.null_hasType _
    · exact ht _ (mem_of_lookup h) _ hv
  size h := by obtain ⟨ds, h⟩ := strictN_size h; exact hs ds _ h

/-! ## Going through the arguments of a form -/

section
variable {P : List Datum → Prop} {ts : List SqlType}

theorem all_nil : (∀ ds : List Datum, Row.Typed (ds.map some) [] → P ds) ↔ P [] :=
  ⟨fun h => h [] trivial, fun h ds hd => by cases ds with | nil => exact h | cons => exact hd.elim⟩

theorem all_cons {t : SqlType} : (∀ ds : List Datum, Row.Typed (ds.map some) (t :: ts) → P ds) ↔
    ∀ d : Datum, d.HasType t → ∀ ds : List Datum, Row.Typed (ds.map some) ts → P (d :: ds) :=
  ⟨fun h d hd ds hs => h (d :: ds) ⟨hd, hs⟩, fun h ds hd => by cases ds with
    | nil => exact hd.elim
    | cons d ds => exact h d hd.1 ds hd.2⟩

theorem all_str {Q : Datum → Prop} : (∀ d : Datum, d.HasType .string → Q d) ↔ ∀ s, Q (.str s) :=
  ⟨fun h s => h _ trivial, fun h d hd => by cases d <;> simp only [Datum.HasType] at hd; exact h _⟩
theorem all_bytes {Q : Datum → Prop} : (∀ d : Datum, d.HasType .bytes → Q d) ↔ ∀ s, Q (.bytes s) :=
  ⟨fun h s => h _ trivial, fun h d hd => by cases d <;> simp only [Datum.HasType] at hd; exact h _⟩
theorem all_int {Q : Datum → Prop} : (∀ d : Datum, d.HasType .int64 → Q d) ↔ ∀ i, InInt64 i → Q (.int i) :=
  ⟨fun h s hs => h _ hs, fun h d hd => by cases d <;> simp only [Datum.HasType] at hd; exact h _ hd⟩
theorem all_arr {Q : Datum → Prop} {t : SqlType} :
    (∀ d : Datum, d.HasType (.array t) → Q d) ↔ ∀ xs, InInt64 xs.length ∧ Datum.AllHaveType xs t → Q (.arr xs) :=
  ⟨fun h s hs => h _ hs, fun h d hd => by cases d <;> simp only [Datum.HasType] at hd; exact h _ hd⟩
end

/-! ## Results -/

/-- 意味: 文字の並びを STRING の値にしたもの。 -/
abbrev strV (s : List Char) : Value := some (.str (String.ofList s))
/-- 意味: バイトの並びを BYTES の値にしたもの。 -/
abbrev bytesV (s : List UInt8) : Value := some (.bytes s)

/-- 意味: 値の並びを配列にしたもの。要素の数が INT64 に収まらなければ、大きさのエラー。 -/
def arr? (xs : List Value) : Except Err Value := if InInt64 xs.length then .ok (some (.arr xs)) else .error (.size .length)

theorem arr?_gives {b : Bool} {xs : List Value} {t : SqlType} (h : ∀ v ∈ xs, v.HasType t) : TextRule.Gives b (arr? xs) (.array t) := by
  unfold arr?; split
  · exact hasType_some.2 ⟨‹_›, allHaveType_iff.2 h⟩
  · exact .inl rfl

theorem arr?_map {α : Type} {b : Bool} {l : List α} {f : α → Value} {t : SqlType} (h : ∀ x, (f x).HasType t) :
    TextRule.Gives b (arr? (l.map f)) (.array t) :=
  arr?_gives fun v hv => by obtain ⟨x, _, rfl⟩ := List.mem_map.1 hv; exact h x

theorem size?_gives {b : Bool} {n : Nat} : TextRule.Gives b (size? .length n) .int64 := by
  unfold size?; split
  · exact hasType_some.2 ‹_›
  · exact .inl rfl

theorem arr?_size {xs : List Value} {k : SizeKind} (h : arr? xs = .error (.size k)) : k = .length := by
  unfold arr? at h; split at h <;> cases h; rfl
theorem size?_size {n : Nat} {k : SizeKind} (h : size? .length n = .error (.size k)) : k = .length := by
  unfold size? at h; split at h <;> cases h; rfl

/-- The largest result, in bytes, of the functions the published source of GoogleSQL limits (`kMaxOutputSize`) and for which BigQuery
was seen to have the same limit.

意味: `REPEAT`、`LPAD`、`RPAD`、`TRANSLATE` の結果の大きさの上限。1048576 バイト（1 MB）。 -/
def maxTextBytes : Nat := 1048576

/-- 意味: 文字の並びを STRING の値にしたもの。UTF-8 で表して `maxTextBytes` バイトを超えるなら、エラー。 -/
def shortStr? (s : List Char) : Except Err Value := if maxTextBytes < (Txt.utf8 s).length then .error .argument else .ok (strV s)

theorem shortStr?_gives {s : List Char} : TextRule.Gives true (shortStr? s) .string := by
  unfold shortStr?; split
  · exact .inr ⟨rfl, rfl⟩
  · exact hasType_some.2 trivial

theorem shortStr?_size {s : List Char} {k : SizeKind} : shortStr? s ≠ .error (.size k) := by
  intro h; unfold shortStr? at h; split at h <;> cases h

/-- 題名: 文字の数の 4 倍が上限を超えない文字列は、大きさのためにエラーになることがない -/
theorem shortStr?_ok {s : List Char} (h : 4 * s.length ≤ maxTextBytes) : shortStr? s = .ok (strV s) := by
  unfold shortStr?
  exact ite_eq_right (by have := Txt.utf8_length_le s; omega)

/-- Proves `TextRule.Ok` for `TextRule.strict text forms run`, where `run` is defined by the cases of its arguments; what needs
a reason of its own is left to the tactics after `with`. -/
macro "text_rule" f:ident " with " t:tacticSeq : tactic => `(tactic| (
  refine TextRule.strict_ok ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, all_cons, all_nil, all_str, all_bytes, all_int, all_arr]
    (repeat' apply And.intro) <;> intros <;> simp only [$f:ident] <;> (repeat' split) <;>
      first
        | exact shortStr?_gives
        | exact size?_gives
        | exact hasType_some.2 trivial
        | exact Value.null_hasType _
        | exact .inr ⟨rfl, rfl⟩
        | exact arr?_map fun _ => hasType_some.2 trivial
        | ($t)
  · intro ds k h
    unfold $f at h
    (repeat' split at h) <;>
      first
        | exact absurd h shortStr?_size
        | (cases h; done)
        | exact ⟨rfl, size?_size h⟩
        | exact ⟨rfl, arr?_size h⟩
        | ($t)))

macro "text_rule" f:ident : tactic => `(tactic| text_rule $f with fail "text_rule: a case is open")

end Flowtract.GoogleSql.Core
