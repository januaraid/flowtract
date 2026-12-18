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
* the two cases are told apart (`NullCause`: the parent is NULL, or a REQUIRED field of a
  present parent is NULL), so that a report can say which;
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

/-- **A NULL parent does not violate its REQUIRED fields.**

**親の STRUCT が NULL なら（親が NULLABLE のとき）、その REQUIRED の項目は違反にならない。**

変数:
* `fs` — STRUCT の項目の宣言。例: `city STRING REQUIRED` を含む項目 -/
theorem parent_null_admitted (fs : List Field) : admits .nullable (.struct fs) .null = true := rfl

/-- **A present STRUCT with NULL in a REQUIRED field is not admitted.**

**存在する STRUCT の、REQUIRED の項目が NULL なら、その値は許されない。**

変数:
* `m` — 親のモード（NULLABLE または REQUIRED）。例: NULLABLE
* `n` — 項目の名前。例: `city`
* `t` — 項目の型。例: STRING
* `fs` — ほかの項目の宣言
* `vs` — ほかの項目の値 -/
theorem required_field_null_not_admitted (m : Mode) (hm : m ≠ .repeated) (n : String)
    (t : ColType) (fs : List Field) (vs : List Shape) :
    admits m (.struct (.mk n t .required :: fs)) (.struct (.null :: vs)) = false := by
  cases m <;> simp_all [admits, admitsFields]

/-- **A column declared REQUIRED is never NULL**, also when it is a STRUCT.

**REQUIRED と宣言された列は、STRUCT であっても NULL にならない。**

変数:
* `t` — 列の型。例: STRUCT -/
theorem required_not_null (t : ColType) : admits .required t .null = false := rfl

/-- **Why a value is NULL where a REQUIRED field is declared**, told apart for a report.

意味: REQUIRED の項目の位置に値が無い理由。親の STRUCT そのものが NULL である（違反ではない）か、存在する
親の、REQUIRED の項目が NULL である（違反）か。 -/
inductive NullCause where
  /-- 意味: 親の STRUCT が NULL（その項目は問わない）。 -/
  | parentNull
  /-- 意味: 存在する親の、REQUIRED の項目が NULL（違反）。 -/
  | requiredFieldNull
  deriving DecidableEq, Repr

/-- 意味: NULLABLE の親の値と、REQUIRED の項目の位置から、項目が NULL である理由を求める。親が NULL なら
`parentNull`、親が在って項目が NULL なら `requiredFieldNull`、項目が NULL でなければ「なし」。 -/
def nullCause (parent : Shape) (i : Nat) : Option NullCause :=
  match parent with
  | .null => some .parentNull
  | .struct vs => match vs[i]? with
    | some .null => some .requiredFieldNull
    | _ => none
  | _ => none

end Flowtract.Schema
