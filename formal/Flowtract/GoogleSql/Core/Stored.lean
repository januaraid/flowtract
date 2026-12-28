import Flowtract.GoogleSql.Core.Value

/-!
# Flowtract.GoogleSql.Core.Stored — what happens to a row when a statement delivers it

Inside a statement an array may be NULL and may have NULL elements. The result of a statement
is written to a table or returned, and there three rules of BigQuery apply, at every depth:

* an array with a NULL element is a **run-time error**;
* a NULL array becomes an **empty array**;
* a FLOAT64 -0.0 becomes **0.0** (`plusZero`).

Ground of the third: the page "Data types" says that -0.0 cannot be stored in a table, not what happens instead. BigQuery was seen to store 0.0, also
inside an array and a STRUCT, and not to fail (CREATE TABLE AS SELECT, INSERT, UPDATE, MERGE; a finite number of observations). Within a statement a zero keeps its sign, and
no value that depends on the sign of a zero argument by more than the sign of a zero is settled: `NumberFact.ieeeAt`, `NumberFact.atan2At`, `writeFloat`,
`scalarJsonString`, FORMAT. **Rule for a new function**: its known values and its facts must hold for a zero of either sign.

`Row.write` is this one rule: the row that arrives, or `none` for the error. It needs the types,
because a NULL does not say that it is an array.

**A logical view stores nothing.** Another query that reads it gets the values as they are: a NULL array stays NULL, a zero keeps its sign.
Only a query whose result leaves the statement — a table is written, a client gets the rows — meets the rules above. So the rows of a target that
is a view are those of its query, unchanged (`Row.give` with `Delivery.asRead`). An array with a NULL element is an error there too: a direct
`SELECT * FROM view` fails with it, although a query that uses the array inside does not. This is the careful side.
-/

namespace Flowtract.GoogleSql.Core

/-- The comparison is that of IEEE 754, for which the two zeros are equal and NaN equals nothing.

意味: FLOAT64 の値を保存した結果。`-0` は `0` になり、ほかの値は変わらない。 -/
def plusZero (x : Float.Model) : Float.Model := if x.beq (.ofInt 0) = true then .ofInt 0 else x

theorem plusZero_again (x : Float.Model) : plusZero (plusZero x) = plusZero x := by
  have z : plusZero (.ofInt 0) = .ofInt 0 := by unfold plusZero; exact ite_self _
  by_cases h : x.beq (.ofInt 0) = true
  · have e : plusZero x = .ofInt 0 := ite_eq_left h
    exact (congrArg plusZero e).trans (z.trans e.symm)
  · have e : plusZero x = x := ite_eq_right h
    exact congrArg plusZero e

/-- What a NULL of the type is after it was written. -/
def SqlType.writtenNull : SqlType → Value
  | .array _ => some (.arr [])
  | _ => none

mutual
/-- 意味: 値を書き込んだ結果。NULL の要素を持つ配列があれば、書き込めない（`none`）。FLOAT64 の `-0` は `0` になる。 -/
def Datum.write : Datum → SqlType → Option Datum
  | .float x, .float64 => some (.float (plusZero x))
  | .arr xs, .array t => (Datum.writeElems xs t).map .arr
  | .struct xs, .struct fs => (Datum.writeFields xs (fs.map (·.2))).map .struct
  | d, _ => some d
def Datum.writeElems : List (Option Datum) → SqlType → Option (List (Option Datum))
  | [], _ => some []
  | none :: _, _ => none
  | some d :: xs, t => match d.write t, Datum.writeElems xs t with
    | some d', some xs' => some (some d' :: xs')
    | _, _ => none
def Datum.writeFields : List (Option Datum) → List SqlType → Option (List (Option Datum))
  | [], _ => some []
  | x :: xs, [] => some (x :: xs)
  | none :: xs, t :: ts => (Datum.writeFields xs ts).map (t.writtenNull :: ·)
  | some d :: xs, t :: ts => match d.write t, Datum.writeFields xs ts with
    | some d', some xs' => some (some d' :: xs')
    | _, _ => none
end

/-- **The row that arrives**, or `none` for a run-time error.

意味: 問い合わせの結果の 1 行を、列の型が `ts` のテーブルに書き込んだ（または返した）ときの行。NULL の配列は空の配列に
なる。NULL の要素を持つ配列があれば、実行時エラーである（`none`）。FLOAT64 の `-0` は `0` になる。STRUCT や配列の中の値にも、同じように当てはまる。 -/
def Row.write (r : Row) (ts : List SqlType) : Option Row := Datum.writeFields r ts

mutual
/-- 意味: 書き込んでも値が変わらず、書き込みで失敗しない型。配列も FLOAT64 も含まない型である。 -/
def SqlType.storedAsIs : SqlType → Bool
  | .array _ | .float64 => false
  | .struct fs => SqlType.allStoredAsIs fs
  | _ => true
def SqlType.allStoredAsIs : List (String × SqlType) → Bool
  | [] => true
  | (_, t) :: fs => t.storedAsIs && SqlType.allStoredAsIs fs
end

mutual
/-- 意味: BigQuery にある型であること。`ARRAY` の要素に `ARRAY` を直接置くことはできない（`STRUCT` をはさめば置ける）。

例: `ARRAY<INT64>` と `ARRAY<STRUCT<xs ARRAY<INT64>>>` は在り、`ARRAY<ARRAY<INT64>>` は無い。 -/
def SqlType.exists : SqlType → Bool
  | .array (.array _) => false
  | .array t => t.exists
  | .struct fs => SqlType.allExist fs
  | _ => true
def SqlType.allExist : List (String × SqlType) → Bool
  | [] => true
  | (_, t) :: fs => t.exists && SqlType.allExist fs
end

theorem SqlType.allStoredAsIs_all : ∀ fs : List (String × SqlType),
    SqlType.allStoredAsIs fs = (fs.map (·.2)).all SqlType.storedAsIs
  | [] => rfl
  | (_, t) :: fs => by unfold SqlType.allStoredAsIs; rw [SqlType.allStoredAsIs_all fs]; rfl

mutual
theorem Datum.write_asIs : ∀ (d : Datum) (t : SqlType), t.storedAsIs = true → d.write t = some d
  | .arr xs, t, h => by cases t <;> first | rfl | cases h
  | .struct xs, t, h => by
    cases t <;> try rfl
    rename_i fs
    unfold SqlType.storedAsIs at h
    rw [SqlType.allStoredAsIs_all] at h
    unfold Datum.write
    rw [Datum.writeFields_asIs xs _ h]; rfl
  | .float _, t, h => by
    cases t
    case float64 => cases h
    all_goals rfl
  | .bool _, t, _ | .int _, t, _ | .str _, t, _ | .date _, t, _ | .timestamp _, t, _ | .json _, t, _
  | .numeric _, t, _ | .bignumeric _, t, _ | .bytes _, t, _ | .time _, t, _ | .datetime _, t, _ | .interval .., t, _ | .geography _, t, _ | .range .., t, _ => by
    cases t <;> rfl
theorem Datum.writeFields_asIs : ∀ (xs : List (Option Datum)) (ts : List SqlType), ts.all SqlType.storedAsIs = true →
    Datum.writeFields xs ts = some xs
  | [], _, _ => by unfold Datum.writeFields; rfl
  | none :: xs, [], _ => by unfold Datum.writeFields; rfl
  | some _ :: xs, [], _ => by unfold Datum.writeFields; rfl
  | none :: xs, t :: ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    unfold Datum.writeFields
    rw [Datum.writeFields_asIs xs ts h.2]
    cases t <;> first | rfl | exact absurd h.1 (by simp [SqlType.storedAsIs])
  | some d :: xs, t :: ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    unfold Datum.writeFields
    rw [Datum.write_asIs d t h.1, Datum.writeFields_asIs xs ts h.2]
end

/-- An array without a NULL element is stored as it is, if its elements are. -/
theorem Datum.write_array {t : SqlType} (ht : t.storedAsIs = true) {xs : List (Option Datum)} (h : none ∉ xs) :
    (Datum.arr xs).write (.array t) = some (.arr xs) := by
  have : ∀ xs : List (Option Datum), none ∉ xs → Datum.writeElems xs t = some xs := by
    intro xs
    induction xs with
    | nil => intro _; unfold Datum.writeElems; rfl
    | cons x xs ih =>
      intro h
      simp only [List.mem_cons, not_or] at h
      match x with
      | none => exact absurd rfl h.1
      | some d => unfold Datum.writeElems; rw [Datum.write_asIs d t ht, ih h.2]
  unfold Datum.write
  rw [this xs h]; rfl

/-- Without an array and without a FLOAT64 in the types nothing changes and nothing fails. -/
theorem Row.write_asIs {ts : List SqlType} (h : ts.all SqlType.storedAsIs = true) (r : Row) : r.write ts = some r :=
  Datum.writeFields_asIs r ts h

/-- A FLOAT64 can always be stored. -/
theorem Datum.write_float64 (d : Datum) : ∃ d', d.write .float64 = some d' := by
  cases d <;> exact ⟨_, rfl⟩

/-- **An array of FLOAT64 without a NULL element can be stored.** Its elements may change (-0.0 becomes 0.0). -/
theorem Datum.write_floats {xs : List (Option Datum)} (h : none ∉ xs) : ∃ ys, (Datum.arr xs).write (.array .float64) = some (.arr ys) := by
  have : ∀ xs : List (Option Datum), none ∉ xs → ∃ ys, Datum.writeElems xs .float64 = some ys := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨[], by unfold Datum.writeElems; rfl⟩
    | cons x xs ih =>
      intro h
      simp only [List.mem_cons, not_or] at h
      match x with
      | none => exact absurd rfl h.1
      | some d =>
        obtain ⟨d', hd⟩ := Datum.write_float64 d
        obtain ⟨ys, hy⟩ := ih h.2
        exact ⟨some d' :: ys, by unfold Datum.writeElems; rw [hd, hy]⟩
  obtain ⟨ys, hy⟩ := this xs h
  exact ⟨ys, by unfold Datum.write; rw [hy]; rfl⟩

/-- A first column that is stored as it is keeps its value. -/
theorem Row.write_cons_asIs {v : Value} {t : SqlType} {r r' : Row} {ts : List SqlType} (ht : t.storedAsIs = true) (h : Row.write r ts = some r') :
    Row.write (v :: r) (t :: ts) = some (v :: r') := by
  unfold Row.write at h ⊢
  cases v with
  | none => unfold Datum.writeFields; rw [h]; cases t <;> first | rfl | cases ht
  | some d => unfold Datum.writeFields; rw [Datum.write_asIs d t ht, h]

/-- A first column of type FLOAT64 can be stored, whatever its value is. -/
theorem Row.write_cons_float {v : Value} {r r' : Row} {ts : List SqlType} (h : Row.write r ts = some r') :
    ∃ v', Row.write (v :: r) (.float64 :: ts) = some (v' :: r') := by
  unfold Row.write at h ⊢
  cases v with
  | none => exact ⟨none, by unfold Datum.writeFields; rw [h]; rfl⟩
  | some d =>
    obtain ⟨d', hd⟩ := Datum.write_float64 d
    exact ⟨some d', by unfold Datum.writeFields; rw [hd, h]⟩

/-- 意味: どの値も書き込める型の列であること。書き込みに失敗しうるのは、NULL の要素を持つ配列だけである。 -/
def SqlType.alwaysStored (t : SqlType) : Bool := t.storedAsIs || match t with | .float64 => true | _ => false

/-- **A first column of a type that can always be stored does not decide whether the row can be stored**: the other columns do. FLOAT64 is such a type; an array,
or a STRUCT with an array or a FLOAT64 in it, is not. -/
theorem Row.write_cons_iff {v : Value} {t : SqlType} {r : Row} {ts : List SqlType} (ht : t.alwaysStored = true) :
    Row.write (v :: r) (t :: ts) ≠ none ↔ Row.write r ts ≠ none := by
  constructor
  · intro h e
    refine h ?_
    unfold Row.write at e ⊢
    cases v with
    | none => unfold Datum.writeFields; rw [e]; rfl
    | some d => unfold Datum.writeFields; rw [e]; cases d.write t <;> rfl
  · intro h
    obtain ⟨r', e⟩ := Option.ne_none_iff_exists'.1 h
    unfold SqlType.alwaysStored at ht
    rcases Bool.or_eq_true_iff.1 ht with ht | ht
    · rw [Row.write_cons_asIs ht e]; exact Option.some_ne_none _
    · split at ht
      · obtain ⟨v', e⟩ := Row.write_cons_float (v := v) e
        rw [e]; exact Option.some_ne_none _
      · cases ht

/-- **What storing does not change can be read from the rows before it.** `f` is what is read, for example a column. -/
theorem Row.written_map {β : Type} {ts : List SqlType} {f : Row → β} : ∀ {l : List Row},
    (∀ r ∈ l, ∃ r', Row.write r ts = some r' ∧ f r' = f r) → (l.filterMap (·.write ts)).map f = l.map f
  | [], _ => rfl
  | r :: l, h => by
    obtain ⟨r', h1, h2⟩ := h r List.mem_cons_self
    simp only [List.filterMap_cons, List.map_cons, h1, h2, Row.written_map (l := l) (f := f) fun x hx => h x (List.mem_cons_of_mem _ hx)]

mutual
theorem Datum.write_again : ∀ (d d' : Datum) (t : SqlType), d.write t = some d' → d'.write t = some d'
  | .arr xs, d', t, h => by
    cases t <;> try (cases h; rfl)
    rename_i t
    unfold Datum.write at h
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    unfold Datum.write
    rw [Datum.writeElems_again xs ys t hy]; rfl
  | .struct xs, d', t, h => by
    cases t <;> try (cases h; rfl)
    rename_i fs
    unfold Datum.write at h
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    unfold Datum.write
    rw [Datum.writeFields_again xs ys _ hy]; rfl
  | .float x, d', t, h => by
    cases t
    case float64 => cases h; exact congrArg (fun y => some (Datum.float y)) (plusZero_again x)
    all_goals cases h; rfl
  | .bool _, d', t, h | .int _, d', t, h | .str _, d', t, h | .date _, d', t, h
  | .timestamp _, d', t, h | .json _, d', t, h
  | .numeric _, d', t, h | .bignumeric _, d', t, h | .bytes _, d', t, h | .time _, d', t, h | .datetime _, d', t, h | .interval .., d', t, h | .geography _, d', t, h | .range .., d', t, h => by cases t <;> cases h <;> rfl
theorem Datum.writeElems_again : ∀ (xs ys : List (Option Datum)) (t : SqlType), Datum.writeElems xs t = some ys →
    Datum.writeElems ys t = some ys
  | [], ys, t, h => by unfold Datum.writeElems at h; cases h; unfold Datum.writeElems; rfl
  | none :: _, ys, t, h => by unfold Datum.writeElems at h; cases h
  | some d :: xs, ys, t, h => by
    unfold Datum.writeElems at h
    split at h
    · rename_i d' xs' h1 h2
      cases h
      unfold Datum.writeElems
      rw [Datum.write_again d d' t h1, Datum.writeElems_again xs xs' t h2]
    · cases h
theorem Datum.writeFields_again : ∀ (xs ys : List (Option Datum)) (ts : List SqlType), Datum.writeFields xs ts = some ys →
    Datum.writeFields ys ts = some ys
  | [], ys, ts, h => by unfold Datum.writeFields at h; cases h; unfold Datum.writeFields; rfl
  | none :: xs, ys, [], h => by unfold Datum.writeFields at h; cases h; unfold Datum.writeFields; rfl
  | some _ :: xs, ys, [], h => by unfold Datum.writeFields at h; cases h; unfold Datum.writeFields; rfl
  | none :: xs, ys, t :: ts, h => by
    unfold Datum.writeFields at h
    obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    have := Datum.writeFields_again xs zs ts hz
    cases t <;> simp [Datum.writeFields, SqlType.writtenNull, this, Datum.write, Datum.writeElems]
  | some d :: xs, ys, t :: ts, h => by
    unfold Datum.writeFields at h
    split at h
    · rename_i d' xs' h1 h2
      cases h
      unfold Datum.writeFields
      rw [Datum.write_again d d' t h1, Datum.writeFields_again xs xs' ts h2]
    · cases h
end

/-- **A row that was written once stays as it is**: it has no NULL array, no NULL element and no -0.0.

**書き込まれた行には、NULL の配列も、NULL の要素を持つ配列も、FLOAT64 の `-0` も無い。** もう一度書き込んでも変わらない。 -/
theorem Row.write_again {r r' : Row} {ts : List SqlType} (h : r.write ts = some r') : r'.write ts = some r' :=
  Datum.writeFields_again r r' ts h

mutual
theorem Datum.write_typed : ∀ (d d' : Datum) (t : SqlType), d.HasType t → d.write t = some d' → d'.HasType t
  | .arr xs, d', t, ht, h => by
    cases t <;> try (cases h; exact ht)
    rename_i t
    unfold Datum.write at h
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    unfold Datum.HasType at ht ⊢
    obtain ⟨h1, h2⟩ := Datum.writeElems_typed xs ys t ht.2 hy
    exact ⟨h1 ▸ ht.1, h2⟩
  | .struct xs, d', t, ht, h => by
    cases t <;> try (cases h; exact ht)
    rename_i fs
    unfold Datum.write at h
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    unfold Datum.HasType at ht ⊢
    exact Datum.writeFields_typed xs ys _ ht hy
  | .bool _, d', t, ht, h | .int _, d', t, ht, h | .float _, d', t, ht, h | .str _, d', t, ht, h | .date _, d', t, ht, h
  | .timestamp _, d', t, ht, h | .json _, d', t, ht, h
  | .numeric _, d', t, ht, h | .bignumeric _, d', t, ht, h | .bytes _, d', t, ht, h | .time _, d', t, ht, h | .datetime _, d', t, ht, h | .interval .., d', t, ht, h | .geography _, d', t, ht, h | .range .., d', t, ht, h => by cases t <;> cases h <;> exact ht
theorem Datum.writeElems_typed : ∀ (xs ys : List (Option Datum)) (t : SqlType), Datum.AllHaveType xs t →
    Datum.writeElems xs t = some ys → ys.length = xs.length ∧ Datum.AllHaveType ys t
  | [], ys, t, _, h => by unfold Datum.writeElems at h; cases h; exact ⟨rfl, trivial⟩
  | none :: _, ys, t, _, h => by unfold Datum.writeElems at h; cases h
  | some d :: xs, ys, t, ht, h => by
    unfold Datum.writeElems at h
    split at h
    · rename_i d' xs' h1 h2
      cases h
      obtain ⟨h3, h4⟩ := Datum.writeElems_typed xs xs' t ht.2 h2
      exact ⟨by simp [h3], Datum.write_typed d d' t ht.1 h1, h4⟩
    · cases h
theorem Datum.writeFields_typed : ∀ (xs ys : List (Option Datum)) (ts : List SqlType), Datum.FieldsHaveType xs ts →
    Datum.writeFields xs ts = some ys → Datum.FieldsHaveType ys ts
  | [], ys, ts, ht, h => by unfold Datum.writeFields at h; cases h; exact ht
  | none :: xs, ys, [], ht, _ => ht.elim
  | some _ :: xs, ys, [], ht, _ => ht.elim
  | none :: xs, ys, t :: ts, ht, h => by
    unfold Datum.writeFields at h
    obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨?_, Datum.writeFields_typed xs zs ts ht.2 hz⟩
    cases t <;> first | trivial | exact ⟨by constructor <;> decide, trivial⟩
  | some d :: xs, ys, t :: ts, ht, h => by
    unfold Datum.writeFields at h
    split at h
    · rename_i d' xs' h1 h2
      cases h
      exact ⟨Datum.write_typed d d' t ht.1 h1, Datum.writeFields_typed xs xs' ts ht.2 h2⟩
    · cases h
end

theorem Row.write_typed {r r' : Row} {ts : List SqlType} (ht : r.Typed ts) (h : r.write ts = some r') : r'.Typed ts :=
  Datum.writeFields_typed r r' ts ht h

/-- **The condition of a statement that a script runs on some paths only.**

意味: 文を実行するかどうかを決める条件。
* `flag` — 条件の値を持つ、1 行 1 列のテーブルの名前。スクリプトの中で、文より前に計算してある。
* `before` — 文が書くテーブルの、その文の直前の版の名前。文を実行しなければ、テーブルの内容はこの版のままである。文の計算の途中の結果には、直前の版が無い。

例: `IF n > 0 THEN INSERT …` の INSERT では、`flag` は `n > 0` の値を持つテーブル、`before` は INSERT の前の対象のテーブル。 -/
structure Gate where
  flag : String
  before : Option String
  deriving DecidableEq

/-- 意味: 文の結果の行を、どう渡すか。`types` は、列の型。`asRead` が偽なら、テーブルに書き込む（`Row.write`）。真なら、論理ビューを読む別の問い合わせに
見えるとおりに、値を変えずに渡す。`gate` があれば、その条件が成り立つときだけ、
文を実行する。列の型の並びだけを書けば、いつも実行して書き込むことを表す。 -/
structure Delivery where
  types : List SqlType
  asRead : Bool := false
  gate : Option Gate
  deriving DecidableEq

instance : Coe (List SqlType) Delivery := ⟨fun ts => ⟨ts, false, none⟩⟩

/-- 意味: 行を渡した結果。NULL の要素を持つ配列があれば、書き込むときも、読まれるだけのときも、渡せない（`none`）。 -/
def Row.give (r : Row) : Delivery → Option Row
  | ⟨ts, false, _⟩ => r.write ts
  | ⟨ts, true, _⟩ => (r.write ts).map fun _ => r

@[simp] theorem Row.give_stored (r : Row) (ts : List SqlType) (g : Option Gate) : r.give ⟨ts, false, g⟩ = r.write ts := rfl

/-- 題名: 論理ビューの行は、読む問い合わせに、値を変えずに渡る

**What a view gives is what its query gave.** No NULL array becomes an empty one, and no zero loses its sign.

変数:
* `r` — ビューの問い合わせの結果の行。例: 注文 ID と、NULL の配列
* `r'` — 渡された行
* `ts` — 列の型
* `g` — 文を実行する条件。例: なし -/
theorem Row.give_asRead {r r' : Row} {ts : List SqlType} {g : Option Gate} (h : r.give ⟨ts, true, g⟩ = some r') : r' = r := by
  obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h; exact h.symm

theorem Row.give_none {r : Row} {d : Delivery} : r.give d = none ↔ r.write d.types = none := by
  obtain ⟨ts, _ | _⟩ := d <;> simp [Row.give]

theorem Row.give_asIs {d : Delivery} (h : d.types.all SqlType.storedAsIs = true) (r : Row) : r.give d = some r := by
  obtain ⟨ts, _ | _⟩ := d <;> simp [Row.give, Row.write_asIs h]

theorem Row.give_again {r r' : Row} {d : Delivery} (h : r.give d = some r') : r'.give d = some r' := by
  obtain ⟨ts, _ | _⟩ := d
  · exact Row.write_again h
  · cases Row.give_asRead h; exact h

theorem Row.give_typed {r r' : Row} {d : Delivery} (ht : r.Typed d.types) (h : r.give d = some r') : r'.Typed d.types := by
  obtain ⟨ts, _ | _⟩ := d
  · exact Row.write_typed ht h
  · cases Row.give_asRead h; exact ht

/-- **A row a table can hold.** BigQuery stores no NULL array, no array with a NULL element and no FLOAT64 -0.0,
at any depth: such a row is one that writing (`Row.write`) leaves as it is.

意味: 列の型が `ts` のテーブルに入っていることのできる行。どの値も列の型を持ち、NULL の配列も、NULL の要素を持つ配列も、FLOAT64 の `-0` も、
どの深さにも無い（書き込んでも変わらない行である）。 -/
structure Row.Stored (r : Row) (ts : List SqlType) : Prop where
  typed : r.Typed ts
  asIs : r.write ts = some r

instance {r : Row} {ts : List SqlType} : Decidable (r.Stored ts) :=
  decidable_of_iff (r.Typed ts ∧ r.write ts = some r) ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Without an array and a FLOAT64 in the types, the types are all there is to say. -/
theorem Row.stored_asIs {ts : List SqlType} (h : ts.all SqlType.storedAsIs = true) {r : Row} : r.Stored ts ↔ r.Typed ts :=
  ⟨(·.typed), fun ht => ⟨ht, r.write_asIs h⟩⟩

/-- 題名: テーブルに書き込まれた行は、テーブルに入っていることのできる行である -/
theorem Row.Stored.of_write {r r' : Row} {ts : List SqlType} (ht : r.Typed ts) (h : r.write ts = some r') : r'.Stored ts :=
  ⟨r.write_typed ht h, r.write_again h⟩

/-- 意味: `d` のとおりに渡された行。書き込んだ行なら、テーブルが持てる行（`Row.Stored`）。読まれるだけの行なら、列の型を持ち、NULL の要素を持つ配列が無い行。
NULL の配列はありうる。 -/
def Row.Delivered (r : Row) : Delivery → Prop
  | ⟨ts, false, _⟩ => r.Stored ts
  | ⟨ts, true, _⟩ => r.Typed ts ∧ r.write ts ≠ none

/-- Whether a statement has a condition says nothing about the rows it delivers. -/
theorem Row.Delivered.ungated {r : Row} {d : Delivery} {g : Option Gate} (h : r.Delivered { d with gate := g }) : r.Delivered d := by
  obtain ⟨ts, _ | _⟩ := d <;> exact h

theorem Row.Delivered.of_give {r r' : Row} {d : Delivery} (ht : r.Typed d.types) (h : r.give d = some r') : r'.Delivered d := by
  obtain ⟨ts, _ | _⟩ := d
  · exact Row.Stored.of_write ht h
  · cases Row.give_asRead h
    exact ⟨ht, fun e => by rw [Row.give_none.2 e] at h; cases h⟩

theorem Row.Delivered.typed {r : Row} {d : Delivery} (h : r.Delivered d) : r.Typed d.types := by
  obtain ⟨ts, _ | _⟩ := d
  · exact Row.Stored.typed h
  · exact h.1

theorem Row.Delivered.stored {r : Row} {d : Delivery} (h : r.Delivered d) (hd : d.asRead = false) : r.Stored d.types := by
  obtain ⟨ts, _ | _⟩ := d
  · exact h
  · cases hd

theorem Datum.writeElems_some : ∀ {xs ys : List (Option Datum)} {t : SqlType}, Datum.writeElems xs t = some ys → none ∉ xs
  | [], _, _, _ => nofun
  | none :: _, _, _, h => by unfold Datum.writeElems at h; cases h
  | some d :: xs, ys, t, h => by
    unfold Datum.writeElems at h
    split at h
    · rename_i h2
      simpa using Datum.writeElems_some h2
    · cases h

theorem Datum.writeFields_at : ∀ {xs ys : List (Option Datum)} {ts : List SqlType} {i : Nat} {t : SqlType} {v : Value},
    Datum.writeFields xs ts = some ys → ts[i]? = some t → xs[i]? = some v →
    ys[i]? = some (match v with | none => t.writtenNull | some d => d.write t) ∧ ∀ d, v = some d → d.write t ≠ none
  | [], _, _, _, _, _, _, _, hv => by simp at hv
  | _ :: _, _, [], _, _, _, _, ht, _ => by simp at ht
  | none :: xs, ys, u :: ts, i, t, v, h, ht, hv => by
    unfold Datum.writeFields at h
    obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at ht hv ⊢; subst ht hv; exact ⟨rfl, nofun⟩
    | succ i => exact Datum.writeFields_at (i := i) hz (by simpa using ht) (by simpa using hv)
  | some d :: xs, ys, u :: ts, i, t, v, h, ht, hv => by
    unfold Datum.writeFields at h
    split at h
    · rename_i d' xs' h1 h2
      cases h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ht hv ⊢; subst ht hv
        exact ⟨h1.symm, fun e he => by cases he; simp [h1]⟩
      | succ i => exact Datum.writeFields_at (i := i) h2 (by simpa using ht) (by simpa using hv)
    · cases h

/-! ## Rows that no table stores -/

/-- 意味: 文字の並びのどこかに、`@@files` があること。 -/
def marksFiles : List Char → Bool
  | '@' :: '@' :: 'f' :: 'i' :: 'l' :: 'e' :: 's' :: _ => true
  | _ :: cs => marksFiles cs
  | [] => false

/-- **The rows of an external table are read from files, and no table stores them.** What BigQuery ensures when it writes a row says nothing about them.

意味: 入力テーブルの名前 `n` が、外部テーブルのファイルの行を表すこと（名前に `@@files` がある）。BigQuery のテーブルの名前には `@` を使えない。 -/
def fromFiles (n : String) : Bool := marksFiles n.toList

/-- 題名: ファイルの行を表す名前は、後ろに何を付けても、ファイルの行を表す -/
theorem fromFiles_longer {n : String} (s : String) (h : fromFiles n = true) : fromFiles (n ++ s) = true := by
  unfold fromFiles at *
  rw [String.toList_append]
  generalize n.toList = l at h
  induction l with
  | nil => cases h
  | cons c cs ih =>
    unfold marksFiles at h
    split at h
    · rename_i e; rw [e]; rfl
    · rename_i hc e
      cases e
      simp only [List.cons_append]
      unfold marksFiles
      split
      · rfl
      · rename_i e; cases e; exact ih h
      · rename_i e; cases e
    · cases h

theorem fromFiles_append (n : String) : fromFiles (n ++ "@@files") = true := by
  unfold fromFiles
  rw [String.toList_append]
  induction n.toList with
  | nil => rfl
  | cons c cs ih => simp only [List.cons_append]; unfold marksFiles; split <;> simp_all

/-- 意味: 入力テーブル `n` の行について前提にすること。列の型を持つ。ファイルから読む行でなければ、テーブルに入っていることのできる行（`Row.Stored`）でもある。
ファイルから読む行では、配列が NULL であることも、NULL の要素を持つことも、FLOAT64 の値が `-0` であることもある。 -/
structure Row.Held (n : String) (r : Row) (ts : List SqlType) : Prop where
  typed : r.Typed ts
  lasting : fromFiles n = false → r.Stored ts

instance {n : String} {r : Row} {ts : List SqlType} : Decidable (r.Held n ts) :=
  decidable_of_iff (r.Typed ts ∧ (fromFiles n = false → r.Stored ts)) ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem Row.Stored.held {n : String} {r : Row} {ts : List SqlType} (h : r.Stored ts) : r.Held n ts := ⟨h.typed, fun _ => h⟩

/-- 題名: 入力テーブルの配列の列には、NULL でなく、NULL の要素も無い配列がある

**An array column of a row of a table is an array, and has no NULL element.** For proofs that
read a repeated column of an input table.

変数:
* `i` — 列の位置。例: 2
* `t` — 要素の型。例: INT64 -/
theorem Row.Stored.array {r : Row} {ts : List SqlType} (h : r.Stored ts) {i : Nat} {t : SqlType}
    (ht : ts[i]? = some (.array t)) : ∃ xs, r[i]? = some (some (.arr xs)) ∧ none ∉ xs := by
  obtain ⟨v, hv, hty⟩ := h.typed.get ht
  obtain ⟨h1, h2⟩ := Datum.writeFields_at h.asIs ht hv
  rw [hv] at h1 ⊢
  cases v with
  | none => simp [SqlType.writtenNull] at h1
  | some d =>
    have hd := hty d rfl
    cases d with
    | arr xs =>
      refine ⟨xs, rfl, ?_⟩
      have := h2 _ rfl
      unfold Datum.write at this
      cases hw : Datum.writeElems xs t with
      | none => simp [hw] at this
      | some ys => exact Datum.writeElems_some hw
    | _ => exact hd.elim

end Flowtract.GoogleSql.Core
