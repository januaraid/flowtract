/-!
# Flowtract.Sql.Value — typed values, schemas, errors (layer L0)

* `SqlType` — the value types formalized so far: BOOL and INT64. Further types (NUMERIC,
  STRING, DATE, ARRAY, STRUCT, ...) are added as constructors of `SqlType` and `Datum`.
* `Value := Option Datum`; `none` is SQL NULL. NULL belongs to every type
  (`Value.HasType`). A value of type INT64 lies in the INT64 range.
* BOOL values are the three-valued truth of SQL: `Option Bool`, with Kleene connectives
  `and3`, `or3`, `not3`.
* `Schema` — the column types of a table. `Row.HasSchema` — a row has the declared
  columns with values of the declared types (further columns are not constrained).
* `Table := List Row` is a *bag*: duplicates are significant, order is not observable
  (`BagEq`; the semantics permits every permutation).
* `SqlError` — kinds of error. `Res` — the result of evaluating a scalar expression: a
  value or an error of a given kind. The kind is observable inside expressions (a `SAFE.`
  call catches some kinds); at the level of a pipeline run only "failure" is observable
  (`Flowtract.Outcome`).

Not covered (explicit gaps): FLOAT64, NUMERIC / BIGNUMERIC, STRING, BYTES, DATE / TIME,
ARRAY, STRUCT, JSON, GEOGRAPHY, collation, column names and modes in schemas, type
coercion rules, and a typed NULL (the value NULL does not record its static type).
-/

namespace Flowtract.Sql

def int64Min : Int := -9223372036854775808
def int64Max : Int := 9223372036854775807

def InInt64 (x : Int) : Prop := int64Min ≤ x ∧ x ≤ int64Max

instance (x : Int) : Decidable (InInt64 x) := by unfold InInt64; infer_instance

inductive SqlType where
  | bool
  | int64
  deriving DecidableEq, Repr

/-- A non-NULL value. -/
inductive Datum where
  | bool (b : Bool)
  | int (i : Int)
  deriving DecidableEq, Repr

/-- `none` = NULL. -/
abbrev Value := Option Datum

def Value.null : Value := none
def Value.int (i : Int) : Value := some (.int i)
def Value.bool (b : Bool) : Value := some (.bool b)

def Datum.HasType : Datum → SqlType → Prop
  | .bool _, .bool => True
  | .int i, .int64 => InInt64 i
  | _, _ => False

instance (d : Datum) (t : SqlType) : Decidable (d.HasType t) := by
  cases d <;> cases t <;> simp only [Datum.HasType] <;> infer_instance

/-- NULL has every type; a non-NULL value has the type of its datum. -/
def Value.HasType (v : Value) (t : SqlType) : Prop := ∀ d, v = some d → d.HasType t

instance (v : Value) (t : SqlType) : Decidable (v.HasType t) := by
  cases v with
  | none => exact isTrue (fun _ h => nomatch h)
  | some d =>
    exact decidable_of_iff (d.HasType t)
      ⟨fun h _ hd => Option.some.inj hd ▸ h, fun h => h d rfl⟩

theorem Value.null_hasType (t : SqlType) : Value.HasType none t := fun _ h => nomatch h

abbrev Row := List Value

/-- A bag of rows. -/
abbrev Table := List Row

/-- Bag equality: same rows with the same multiplicities. -/
def BagEq (a b : Table) : Prop := List.Perm a b

/-- Column types of a table, by position. -/
abbrev Schema := List SqlType

/-- The row has every column of the schema, with a value of the declared type. -/
def Row.HasSchema (r : Row) (s : Schema) : Prop :=
  ∀ (i : Nat) (t : SqlType), s[i]? = some t → ∃ v : Value, r[i]? = some v ∧ Value.HasType v t

/-- Pointwise relation of two lists. -/
inductive Pointwise {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Pointwise R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → Pointwise R as bs → Pointwise R (a :: as) (b :: bs)

theorem Pointwise.imp {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {as : List α} {bs : List β}, Pointwise R as bs → Pointwise S as bs
  | _, _, .nil => .nil
  | _, _, .cons hab hrest => .cons (h _ _ hab) (Pointwise.imp h hrest)

theorem Pointwise.left {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, Pointwise R as bs → ∀ a ∈ as, ∃ b ∈ bs, R a b
  | _, _, .cons hab hrest, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hr⟩ := hrest.left a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem Pointwise.right {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, Pointwise R as bs → ∀ b ∈ bs, ∃ a ∈ as, R a b
  | _, _, .cons hab hrest, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hr⟩ := hrest.right b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

theorem Pointwise.of_map {α β : Type} {R : α → β → Prop} (f : α → β) :
    ∀ (as : List α), (∀ a ∈ as, R a (f a)) → Pointwise R as (as.map f)
  | [], _ => .nil
  | a :: as, h =>
    .cons (h a List.mem_cons_self) (Pointwise.of_map f as fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Kinds of error. -/
inductive SqlError where
  | overflow
  | unknownColumn
  | unknownTable
  | typeMismatch
  | unformalized
  deriving DecidableEq, Repr

/-- Result of a scalar evaluation. -/
abbrev Res := Except SqlError Value

/-! ## Three-valued logic (BOOL) -/

def and3 : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def or3 : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

def not3 : Option Bool → Option Bool
  | some b => some (!b)
  | none => none

/-- A value read as BOOL; a non-BOOL datum is a type error. -/
def Value.asBool : Value → Except SqlError (Option Bool)
  | none => .ok none
  | some (.bool b) => .ok (some b)
  | some (.int _) => .error .typeMismatch

def Value.ofBool (b : Option Bool) : Value := b.map Datum.bool

theorem Value.ofBool_hasType (b : Option Bool) : (Value.ofBool b).HasType .bool := by
  intro d h
  cases b with
  | none => cases h
  | some x => cases h; trivial

theorem Value.asBool_ofBool (b : Option Bool) : (Value.ofBool b).asBool = .ok b := by
  cases b <;> rfl

/-- A value of type BOOL reads as BOOL without error. -/
theorem Value.asBool_of_hasType {v : Value} (h : v.HasType .bool) :
    ∃ b, v.asBool = .ok b ∧ v = Value.ofBool b := by
  cases v with
  | none => exact ⟨none, rfl, rfl⟩
  | some d =>
    cases d with
    | bool b => exact ⟨some b, rfl, rfl⟩
    | int i => exact absurd (h _ rfl) (by simp [Datum.HasType])

end Flowtract.Sql
