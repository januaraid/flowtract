import Flowtract.Schema

/-!
# Flowtract.Schema.Nested — the mode REQUIRED inside a STRUCT

**Specification and plan only.** Values of type STRUCT and ARRAY have no value semantics yet:
a column of such a type is left out of the value model, and a statement that reads it is
refused (`Schema.Table.kept`). Today REQUIRED is a premise of the proof goals for the
top-level columns of the value model only (`Verify.InputRow`). This module fixes, before
STRUCT is supported, what the mode REQUIRED of a field inside a STRUCT means, so that the
premise can be extended without a decision being taken on the way (owner decision of the
thirteenth directive):

* a REQUIRED field constrains a STRUCT value **that is present**: when the parent STRUCT is
  NULL, its REQUIRED fields are not violated (`parent_null_admitted`) — BigQuery applies the
  mode of a field to the fields of a STRUCT that exists;
* a STRUCT that is present and has NULL in a REQUIRED field is not an admissible value
  (`required_field_null_not_admitted`);
* the cases are told apart (`NullCause`: a NULLABLE parent is NULL, which is no violation; a
  parent declared REQUIRED is NULL; a field declared REQUIRED of a present parent is NULL),
  so that a report can say which, and each cause agrees with `admits`
  (`nullCause_requiredField_not_admitted`, `nullCause_parent`);
* the elements of a REPEATED column are never NULL, and a REPEATED column is an array, never
  NULL (BigQuery has no NULL array in a table; it reads as an empty array).

Like the top-level REQUIRED, what BigQuery enforces from the declared schema is to become part
of the premise of the proof goals and of the domain of counterexamples automatically: the
user does not write it again as an assumption. That the real table agrees with the
declaration stays an outside confirmation. The values are written here by their shape only
(`Shape`: NULL, a non-NULL value of a type that is not a STRUCT, a STRUCT with its field
values, an array): what a value of each type is belongs to the value semantics that does not
exist yet. Whether the reading of the official documentation here is right is the
implementer's judgement, not reviewed; it is to be compared with real BigQuery when STRUCT is
supported (plan).
-/

namespace Flowtract.Schema

/-- **The shape of a value**, as far as the mode needs it.

意味: 値の形。NULL、STRUCT 以外の型の NULL でない値、項目の値を並べた STRUCT、要素を並べた配列。 -/
inductive Shape where
  | null
  | leaf
  | struct (fields : List Shape)
  | array (elems : List Shape)

mutual
/-- **Whether a value is admitted by a declared mode and type.**

意味: 宣言されたモードと型が、その形の値を許すか。REQUIRED は NULL を許さない。NULLABLE は NULL を許す
（その STRUCT の REQUIRED の項目は問わない）。REPEATED は配列だけを許し、要素は NULL でない。STRUCT の値は
項目の数が宣言と同じで、項目ごとに、その項目のモードと型が値を許すこと。 -/
def admits : Mode → ColType → Shape → Bool
  | .required, _, .null => false
  | .repeated, t, .array es => admitsElems t es
  | .repeated, _, _ => false
  | _, _, .null => true
  | _, .struct fs, .struct vs => admitsFields fs vs
  | _, .struct _, _ => false
  | _, _, .leaf => true
  | _, _, _ => false

/-- 意味: 配列の要素がすべて、NULL でない、その型の値であるか。 -/
def admitsElems (t : ColType) : List Shape → Bool
  | [] => true
  | e :: es => admits .required t e && admitsElems t es

/-- 意味: STRUCT の項目の値の並びが、宣言された項目の並びにちょうど合うか。 -/
def admitsFields : List Field → List Shape → Bool
  | [], [] => true
  | .mk _ t m :: fs, v :: vs => admits m t v && admitsFields fs vs
  | _, _ => false
end

/-- 題名: NULLABLE の STRUCT は NULL の値を許し、その中の REQUIRED の項目は違反にならない

**A NULL parent declared NULLABLE does not violate its REQUIRED fields.**

**親の STRUCT が NULL なら（親が NULLABLE のとき）、その REQUIRED の項目は違反にならない。**

変数:
* `fs` — STRUCT の項目の宣言。例: `city STRING REQUIRED` を含む項目 -/
theorem parent_null_admitted (fs : List Field) : admits .nullable (.struct fs) .null = true := rfl

private theorem admitsFields_get : ∀ (fs : List Field) (vs : List Shape),
    admitsFields fs vs = true → ∀ (i : Nat) (n : String) (t : ColType) (m : Mode) (v : Shape),
      fs[i]? = some (.mk n t m) → vs[i]? = some v → admits m t v = true
  | [], _, _, i, _, _, _, _, hf, _ => by simp at hf
  | _ :: _, [], h, _, _, _, _, _, _, _ => by cases ‹Field›; simp [admitsFields] at h
  | .mk n' t' m' :: fs, v' :: vs, h, i, n, t, m, v, hf, hv => by
    simp only [admitsFields, Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Field.mk.injEq] at hf hv
      obtain ⟨-, rfl, rfl⟩ := hf
      subst hv
      exact h.1
    | succ i =>
      simp only [List.getElem?_cons_succ] at hf hv
      exact admitsFields_get fs vs h.2 i n t m v hf hv

private theorem admitsElems_mem (t : ColType) : ∀ (es : List Shape), admitsElems t es = true →
    ∀ e ∈ es, admits .required t e = true
  | [], _, _, he => nomatch he
  | x :: es, h, e, he => by
    simp only [admitsElems, Bool.and_eq_true] at h
    rcases List.mem_cons.1 he with rfl | he
    · exact h.1
    · exact admitsElems_mem t es h.2 e he

/-- 題名: 存在する STRUCT の REQUIRED の項目のどれかが NULL なら、その STRUCT も、それを要素に持つ配列も許されない

**A present STRUCT with NULL in any field declared REQUIRED is not admitted**, neither as the
value of a column nor as an element of a REPEATED column.

**存在する STRUCT の、REQUIRED と宣言された項目（どの位置でも）が NULL なら、その STRUCT の値は、
NULLABLE・REQUIRED の列の値として許されず、その STRUCT を要素に持つ配列も、REPEATED の列の値として
許されない。**

変数:
* `fs` — STRUCT の項目の宣言。例: `zip STRING`、`city STRING REQUIRED`
* `vs` — STRUCT の項目の値。例: 値、NULL
* `i` — REQUIRED の項目の位置。例: 1
* `n` — 項目の名前。例: `city`
* `t` — 項目の型。例: STRING
* `m` — 列のモード。例: NULLABLE
* `es` — 配列の要素。例: その STRUCT だけの配列 -/
theorem required_field_null_not_admitted (fs : List Field) (vs : List Shape) (i : Nat)
    (n : String) (t : ColType) (hf : fs[i]? = some (.mk n t .required))
    (hv : vs[i]? = some .null) :
    (∀ m, m ≠ .repeated → admits m (.struct fs) (.struct vs) = false) ∧
      ∀ es, Shape.struct vs ∈ es → admits .repeated (.struct fs) (.array es) = false := by
  have hfs : admitsFields fs vs = false := by
    cases h : admitsFields fs vs with
    | false => rfl
    | true =>
      have := admitsFields_get fs vs h i n t .required .null hf hv
      simp [admits] at this
  refine ⟨fun m hm => ?_, fun es hes => ?_⟩
  · cases m <;> simp_all [admits]
  · cases h : admits .repeated (.struct fs) (.array es) with
    | false => rfl
    | true =>
      have := admitsElems_mem _ es (by simpa [admits] using h) _ hes
      simp [admits, hfs] at this

/-- 題名: REQUIRED と宣言された列は、STRUCT を含むどの型でも NULL の値を許さない

**A column declared REQUIRED is never NULL**, also when it is a STRUCT.

**REQUIRED と宣言された列は、STRUCT であっても NULL にならない。**

変数:
* `t` — 列の型。例: STRUCT -/
theorem required_not_null (t : ColType) : admits .required t .null = false := rfl

/-- **Why a value is NULL where a REQUIRED field is declared**, told apart for a report.

意味: REQUIRED の項目の位置に値が無い理由。NULLABLE の親の STRUCT そのものが NULL である（違反ではない）か、
REQUIRED と宣言された親の STRUCT が NULL である（親の違反）か、存在する親の、REQUIRED の項目が NULL である
（違反）か。 -/
inductive NullCause where
  /-- 意味: NULLABLE の親の STRUCT が NULL（その項目は問わない。違反ではない）。 -/
  | parentNull
  /-- 意味: REQUIRED と宣言された親の STRUCT が NULL（親そのものの違反）。 -/
  | parentRequiredNull
  /-- 意味: 存在する親の、REQUIRED と宣言された項目が NULL（違反）。 -/
  | requiredFieldNull
  deriving DecidableEq, Repr

/-- 意味: 親のモード、親の STRUCT の項目の宣言、親の値、項目の位置 `i` から、項目の位置に値が無い理由を
求める。親が NULL なら、親が REQUIRED のとき `parentRequiredNull`、そうでなければ `parentNull`。親が在って、
`i` 番目の項目が REQUIRED と宣言され、その値が NULL なら `requiredFieldNull`。それ以外は「なし」
（REQUIRED でない項目の NULL、NULL でない値、REPEATED の親は、ここでは扱わない）。 -/
def nullCause (parentMode : Mode) (fs : List Field) (parent : Shape) (i : Nat) : Option NullCause :=
  match parentMode, parent with
  | .repeated, _ => none
  | .required, .null => some .parentRequiredNull
  | _, .null => some .parentNull
  | _, .struct vs => match fs[i]?, vs[i]? with
    | some (.mk _ _ .required), some .null => some .requiredFieldNull
    | _, _ => none
  | _, _ => none

/-- 題名: 「存在する親の REQUIRED の項目が NULL」という理由を与えるのは、宣言が許さない親の値に対してだけである

**The cause "a REQUIRED field of a present parent is NULL" is given only for a value the
declaration refuses.** With the declared fields `fs`, a parent value for which
`nullCause` answers `requiredFieldNull` is not admitted, whatever the parent's mode.

**「存在する親の REQUIRED の項目が NULL」という理由を与えるのは、宣言が許さない値に対してだけである。**

変数:
* `m` — 親のモード。例: NULLABLE
* `fs` — 親の STRUCT の項目の宣言。例: `city STRING REQUIRED` を含む項目
* `v` — 親の値
* `i` — 項目の位置 -/
theorem nullCause_requiredField_not_admitted (m : Mode) (fs : List Field) (v : Shape) (i : Nat)
    (h : nullCause m fs v i = some .requiredFieldNull) : admits m (.struct fs) v = false := by
  cases m <;> cases v <;> simp [nullCause] at h
  all_goals
    rename_i vs
    split at h
    · rename_i n t hfs hvs
      cases hadm : admitsFields fs vs
      · simp [admits, hadm]
      · have := admitsFields_get fs vs hadm i n t .required .null hfs hvs
        simp [admits] at this
    · cases h

/-- 題名: 「親が NULL」という理由は宣言が許す値に対してだけ、「REQUIRED の親が NULL」という理由は宣言が許さない値に対してだけ与える

**The cause "the parent is NULL" is given only for a value the declaration admits**, and the
cause "a REQUIRED parent is NULL" only for one it does not.

**「親が NULL」という理由（違反ではない）は、宣言が許す値に対してだけ与え、「REQUIRED の親が NULL」という
理由は、宣言が許さない値に対してだけ与える。**

変数:
* `m` — 親のモード
* `fs` — 親の STRUCT の項目の宣言
* `v` — 親の値
* `i` — 項目の位置 -/
theorem nullCause_parent (m : Mode) (fs : List Field) (v : Shape) (i : Nat) :
    (nullCause m fs v i = some .parentNull → admits m (.struct fs) v = true) ∧
    (nullCause m fs v i = some .parentRequiredNull → admits m (.struct fs) v = false) := by
  constructor <;> intro h <;> cases m <;> cases v <;> simp [nullCause] at h ⊢ <;>
    (try split at h) <;> simp_all [admits]

end Flowtract.Schema
