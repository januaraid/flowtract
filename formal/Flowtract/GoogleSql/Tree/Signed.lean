import Flowtract.GoogleSql.Tree.Keys
import Flowtract.GoogleSql.Core.Signed

/-!
# Flowtract.GoogleSql.Tree.Signed — the argument of TO_JSON_STRING

BigQuery writes a FLOAT64 -0.0 as `-0` or as `0` in TO_JSON_STRING, also inside an ARRAY or a STRUCT, depending on how the call is evaluated: `-0` for most
constant expressions and variables, `0` for most values of rows, but `-0` too for values of rows in an ARRAY_AGG or with `pretty_print` (observed; no page says so). A function of the model has one value for one argument, so two calls would be equal that BigQuery answers differently. The reader
therefore writes `TO_JSON_STRING(x)` as `TO_JSON_STRING($signed(x, $zero()))`: `$zero` is `0` or `-0`, a new one at every evaluation, and for `0` the value loses the signs of its zeros.
What this permits: `Tree.jsonArgument_ev` (`Tree.SignedMean`). That no call of a pipeline is left out: `Pipeline.zeros_both` (`Tree.SignedAll`). One call shows all its zeros in one way (observed).

Nothing is written where the type holds no FLOAT64, or where the value cannot be -0.0 (`Expr.signless`). That a column of a table is never -0.0 (`Core.Stored`) is not used here.
-/

namespace Flowtract.GoogleSql.Tree

/-- The name of ABS and of `+`. -/
def absName : String := "GoogleSQL:abs"
def plusName : String := "GoogleSQL:$add"

/-- 意味: 式の形だけから、値が FLOAT64 の `-0` を含まないと分かること。`-0` でない定数、INT64・NUMERIC・BIGNUMERIC から FLOAT64 への型変換、`ABS`、`0.0` を足す式。 -/
def Expr.signless : Expr → Bool
  | .lit _ l _ _ => l.value?.all fun v => decide (v.unsigned = v)
  | .cast t a _ => decide (t.sql? = some .float64) && (match a.type.sql? with
    | some .int64 | some .numeric | some .bignumeric => true
    | _ => false)
  | .call f t [_] => decide (f.name = absName) && decide (t.sql? = some .float64)
  | .call f t [_, .lit _ (.double 0) _ _] | .call f t [.lit _ (.double 0) _ _, _] => decide (f.name = plusName) && decide (t.sql? = some .float64)
  | _ => false

/-- 意味: `x` か、`x` の中の FLOAT64 の `-0` をどれも `0` にした値かの、どちらかになる式。評価のたびに、どちらになるかは分からない。 -/
def signed (x : Expr) : Expr := .call (addedFn signedName) x.type [x, .call (addedFn zeroName) (.simple "DOUBLE") []]

/-- An expression `signed` made. -/
def Expr.isSigned : Expr → Bool
  | .call f _ [_, _] => decide (f = addedFn signedName)
  | _ => false

/-- 意味: TO_JSON_STRING の 1 つ目の引数を、`signed` で包んだもの。型に FLOAT64 が無いか、値が `-0` にならないと分かる式は、そのまま。 -/
def jsonArgument (x : Expr) : Expr :=
  if x.isSigned = true ∨ (x.type.sql?.any (·.holdsFloat)) = true ∧ x.signless = false then signed x else x

/-- `jsonArgument` the other way round. -/
def jsonWritten : Expr → Expr
  | .call f t [x, z] => if f = addedFn signedName then x else .call f t [x, z]
  | x => x

theorem jsonWritten_argument (x : Expr) : jsonWritten (jsonArgument x) = x := by
  unfold jsonArgument
  split
  · exact ite_eq_left rfl
  · rename_i h
    unfold jsonWritten
    split
    · exact ite_eq_right fun e => h (.inl (decide_eq_true e))
    · rfl

/-- The analyzer's name of TO_JSON_STRING. -/
def jsonStringName : String := "GoogleSQL:to_json_string"

end Flowtract.GoogleSql.Tree
