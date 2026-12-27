import Flowtract.GoogleSql.Core.Lib.Family

/-!
# Flowtract.GoogleSql.Core.Lib.Time.Checked — functions given by a table of types and a calculation

The functions on dates and times take several types, and most of them fail exactly where the result leaves the range of
its type. They are written as a table (types of the arguments, type of the result) and a calculation that does not look at
the range. `Checked.family` adds the rest, once for all: NULL in, NULL out, and the check of the range.
-/

namespace Flowtract.GoogleSql.Core

/-- What a calculation has no result for. A result outside the range of its type is found afterwards.

意味: 計算の結果が無いわけ。`range` は表せる範囲の外、`argument` は受け付けない値、`zero` は 0 による割り算、`shape` は引数の型の間違い。 -/
inductive Fault where
  | range | argument | zero | shape
  deriving DecidableEq, Repr

def Fault.err : Fault → Err
  | .range => .overflow
  | .argument => .argument
  | .zero => .divByZero
  | .shape => .typeMismatch

/-- The type of a value without parts, seen from the value. A RANGE does not tell what it is a range of. -/
def Datum.kind : Datum → Option SqlType
  | .bool _ => some .bool | .int _ => some .int64 | .float _ => some .float64 | .str _ => some .string | .date _ => some .date
  | .timestamp _ => some .timestamp | .time _ => some .time | .datetime _ => some .datetime | .interval .. => some .interval
  | _ => none

/-- 意味: 値を見れば型が分かる型。 -/
def SqlType.seen : SqlType → Bool
  | .bool | .int64 | .float64 | .string | .date | .timestamp | .time | .datetime | .interval => true
  | _ => false

theorem Datum.kind_eq {d : Datum} {t : SqlType} (h : d.HasType t) (ht : t.seen = true) : d.kind = some t := by
  cases d <;> cases t <;> simp only [Datum.HasType, SqlType.seen, Bool.false_eq_true] at h ht <;> rfl

theorem kinds_eq : ∀ {ds : List Datum} {ts : List SqlType}, Row.Typed (ds.map some) ts → (∀ t ∈ ts, t.seen = true) →
    ds.map Datum.kind = ts.map some
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim
  | d :: ds, t :: ts, h, ht => by
    rw [List.map_cons, List.map_cons, Datum.kind_eq (Datum.optHasType_iff.1 h.1 d rfl) (ht t (.head _)),
      kinds_eq (ds := ds) h.2 fun t h => ht t (.tail _ h)]

theorem map_some_inj {α : Type} : ∀ {a b : List α}, a.map some = b.map some → a = b
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by
    simp only [List.map_cons, List.cons.injEq, Option.some.injEq] at h
    rw [h.1, map_some_inj h.2]

/-- 意味: 計算の結果が、失敗しないと言う関数では型を持つ値であり、ほかの関数でも、引数の型の間違いではないこと。 -/
def Calculated (total : Bool) (u : SqlType) : Except Fault Datum → Prop
  | .ok d => total = true → d.HasType u
  | .error e => total = false ∧ e ≠ .shape

/-- 意味: 引数の型の組と結果の型の表と、計算とで与える関数の仲間。`table` は取る型のすべて。`raw` は、範囲を見ない計算。 -/
class Checked (F : Type) where
  table : F → List (List SqlType × SqlType)
  raw : F → List Datum → Except Fault Datum
  total : F → Bool
  text : F → String
  code : F → List Nat
  ctor : F → Ctor
  code_inj : ∀ {f g : F}, code f = code g → f = g
  seen : ∀ {f : F} {x : List SqlType × SqlType}, x ∈ table f → ∀ t ∈ x.1, t.seen = true
  good : ∀ {f : F} {ts : List SqlType} {u : SqlType} {ds : List Datum}, (ts, u) ∈ table f → Row.Typed (ds.map some) ts →
    Calculated (total f) u (raw f ds)

namespace Checked
variable {F : Type} [Checked F]

def sig (f : F) (ts : List SqlType) : Option SqlType := (table f).lookup ts

/-- 意味: NULL でない引数での値。計算した値が結果の型の範囲に無ければ、桁あふれ。 -/
def on (f : F) (ds : List Datum) : Except Err Value :=
  match (table f).find? fun x => x.1.map some == ds.map Datum.kind with
  | none => .error .typeMismatch
  | some x => match raw f ds with
    | .ok d => if d.HasType x.2 then .ok (some d) else .error .overflow
    | .error e => .error e.err

theorem lookup_find {β : Type} {ts : List SqlType} : ∀ {l : List (List SqlType × β)} {u : β}, l.lookup ts = some u →
    (ts, u) ∈ l ∧ l.find? (fun x => x.1.map some == ts.map some) = some (ts, u)
  | [], _, h => by simp at h
  | (a, b) :: l, u, h => by
    rw [List.lookup_cons] at h
    by_cases e : ts = a
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h
      simp
    · rw [beq_eq_false_iff_ne.2 e] at h
      obtain ⟨h1, h2⟩ := lookup_find h
      refine ⟨.tail _ h1, ?_⟩
      rw [List.find?_cons_of_neg, h2]
      intro h3
      exact e (map_some_inj (eq_of_beq h3)).symm

/-- 題名: 型の合う引数での値は、計算した値が結果の型を持てばそれ、持たなければ桁あふれ -/
theorem on_eq {f : F} {ts : List SqlType} {u : SqlType} {ds : List Datum} (hs : sig f ts = some u) (ht : Row.Typed (ds.map some) ts) :
    on f ds = match raw f ds with
      | .ok d => if d.HasType u then .ok (some d) else .error .overflow
      | .error e => .error e.err := by
  obtain ⟨h1, h2⟩ := lookup_find hs
  unfold on
  rw [kinds_eq ht (seen h1), h2]

theorem judged {f : F} {ts : List SqlType} {u : SqlType} {ds : List Datum} (hs : sig f ts = some u) (ht : Row.Typed (ds.map some) ts) :
    Judged (on f ds) u ∧ (total f = true → ∃ d, raw f ds = .ok d ∧ on f ds = .ok (some d) ∧ d.HasType u) := by
  have g := good (lookup_find hs).1 ht
  rw [on_eq hs ht]
  revert g
  cases raw f ds with
  | error e =>
    intro g
    refine ⟨?_, fun h => absurd (h.symm.trans g.1) (by decide)⟩
    have := g.2
    cases e <;> first | rfl | exact absurd rfl this
  | ok d =>
    intro g
    dsimp only
    split
    · rename_i h; exact ⟨hasType_some.2 h, fun _ => ⟨d, rfl, rfl, h⟩⟩
    · rename_i h; exact ⟨rfl, fun ht => absurd (g ht) h⟩

/-- 題名: 失敗しない関数の、型の合う引数での値は、計算した値である -/
theorem app_total {f : F} {ts : List SqlType} {u : SqlType} {ds : List Datum} (hs : sig f ts = some u) (ht : Row.Typed (ds.map some) ts)
    (hf : total f = true) : ∃ d, raw f ds = .ok d ∧ strictN (on f) (ds.map some) = .ok (some d) := by
  obtain ⟨d, h1, h2, -⟩ := (judged hs ht).2 hf
  refine ⟨d, h1, ?_⟩
  rcases strictN_cases (f := on f) ht with h | ⟨es, h, h3⟩
  · have : (ds.map some).mapM id = some ds := by
      clear h hs ht h1 h2
      induction ds with
      | nil => rfl
      | cons a l ih => simp [List.mapM_cons, ih]
    simp only [strictN, this] at h ⊢; exact h2
  · rw [h3, ← map_some_inj h]; exact h2

/-- A calculation without a result gives no value, whatever the types. -/
theorem app_error {f : F} {ds : List Datum} {e : Fault} (h : raw f ds = .error e) (v : Value) : strictN (on f) (ds.map some) ≠ .ok v := by
  have : (ds.map some).mapM id = some ds := by
    clear h
    induction ds with
    | nil => rfl
    | cons a l ih => simp [List.mapM_cons, ih]
  simp only [strictN, this]
  unfold on
  split
  · exact nofun
  · rw [h]; exact nofun

/-- 意味: 表と計算とで与えた関数の仲間を、厳密な意味を定めた関数の仲間とみなす。 -/
@[reducible] def family : Family F where
  sig := sig
  forms f := (table f).map (·.1)
  app f := strictN (on f)
  total := total
  text := text
  code := code
  ctor := ctor
  forms_all hs _ := List.mem_map_of_mem (f := (·.1)) (lookup_find hs).1
  code_inj := code_inj
  typed hs ht h := by
    rcases strictN_cases ht with h1 | ⟨ds, rfl, h1⟩
    · rw [h1] at h; cases h; exact Value.null_hasType _
    · rw [h1] at h; have := (judged hs ht).1; rwa [h] at this
  totals hs ht hf := by
    rcases strictN_cases ht with h1 | ⟨ds, rfl, h1⟩
    · exact ⟨_, h1⟩
    · obtain ⟨d, -, h, -⟩ := (judged hs ht).2 hf; exact ⟨_, h1.trans h⟩
  proper hs ht h := by
    rcases strictN_cases ht with h1 | ⟨ds, rfl, h1⟩
    · rw [h1] at h; cases h
    · rw [h1] at h; have := (judged hs ht).1; rwa [h] at this
  size h := by
    obtain ⟨ds, h⟩ := strictN_size h
    unfold on at h
    split at h
    · cases h
    · split at h
      · split at h <;> cases h
      · rename_i e _
        cases e <;> cases h
  statics hs ht hf h := by
    rcases strictN_cases ht with h1 | ⟨ds, rfl, h1⟩
    · rw [h1] at h; cases h
    · obtain ⟨d, -, h2, -⟩ := (judged hs ht).2 hf; rw [h1, h2] at h; cases h

end Checked

end Flowtract.GoogleSql.Core
