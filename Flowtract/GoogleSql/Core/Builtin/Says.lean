import Flowtract.GoogleSql.Core.Builtin.Shape

/-!
# Flowtract.GoogleSql.Core.Builtin.Says — functions of which the documentation says little

For geography, encryption and sketches only the types, the treatment of NULL and a range of the result are known. `Says` holds exactly that, and
`Says.entry` is the `Entry` of it. A failure is permitted unless the documentation excludes it.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 関数について文書が述べていること。
* `text` — SQL での名前。`forms` — 引数の型の並び。`long` — 引数が 5 つ以上の並び。`ret` — 結果の型。
* `strict` — 引数の 1 つでも NULL なら、結果も NULL。`nonNull` — どの引数も NULL でなければ、結果も NULL でない。
* `fails` — 失敗しうる引数。`fact` — NULL でない結果について、いつも言えること。`sample` — それに合う値の 1 つ。`known` — 分かっている値。
書かなかった欄は、何も述べない（どの引数でも、失敗も NULL も許す）。 -/
structure Says where
  text : String
  forms : List (List SqlType)
  long : List SqlType := []
  ret : SqlType
  strict : Bool := false
  nonNull : Bool := false
  fails : List Value → Bool := fun _ => true
  fact : Datum → Bool := fun _ => true
  sample : Datum := ret.someValue
  known : List Value → Option (Except Err Value) := fun _ => none

namespace Says

def of (text : String) (forms : List (List SqlType)) (ret : SqlType) : Says := { text, forms, ret }

/-- 意味: 文書が述べていることを、値を定めきっていない関数の書き方にしたもの。 -/
def entry (s : Says) : Entry :=
  .sure { Entry.table s.text s.forms s.ret s.ret (fun ts => decide (ts = s.long)) with
    strict := s.strict, nonNull := s.nonNull, fails := s.fails, fact := fun _ => s.fact, sample := fun _ => s.sample } s.known

/-- What is to be shown: some value has the facts. -/
structure Ok (s : Says) : Prop where
  sample : s.sample.HasType s.ret ∧ s.fact s.sample = true

theorem Ok.of {s : Says} (h : s.sample.HasType s.ret ∧ s.fact s.sample = true) : s.Ok := ⟨h⟩

theorem Ok.entry {s : Says} (h : s.Ok) : s.entry.Ok :=
  Entry.table_ok (.inl rfl) fun vs => by
    refine ⟨?_, h.sample.2⟩
    unfold byFirst; split <;> exact h.sample.1

/-! ## Facts used by several functions -/

/-- 意味: 0 以上の数であること。NaN は当たらない。 -/
def notNeg : Datum → Bool
  | .float x => (Float.Model.ofInt 0).le x
  | .int n => decide (0 ≤ n)
  | _ => false

/-- 意味: 0 以上 1 以下の FLOAT64 であること。 -/
def upToOne : Datum → Bool
  | .float x => (Float.Model.ofInt 0).le x && x.le (.ofInt 1)
  | _ => false

def intIn (lo hi : Int) : Datum → Bool
  | .int n => decide (lo ≤ n ∧ n ≤ hi)
  | _ => false

def charsUpTo (n : Nat) : Datum → Bool
  | .str s => decide (s.length ≤ n)
  | _ => false

/-- 意味: 配列の要素、または STRUCT の欄に、NULL が無いこと。 -/
def full : Datum → Bool
  | .arr xs | .struct xs => xs.all (·.isSome)
  | _ => false

end Says

end Flowtract.GoogleSql.Core
