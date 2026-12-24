import Generator.Schemas
import Flowtract.GoogleSql.Core.Value

/-!
# Generator.Types — a type of the value model, read from a term written as literals

The columns a requirement states and the forms of the contracts are data of the project: they are
read as constructors of `Flowtract.GoogleSql.Core.SqlType`, never evaluated.
-/

open Lean

namespace Generator.Types

open Flowtract.GoogleSql.Core (SqlType RangeOf)
open Generator.Schemas

mutual
partial def type (what : String) (e : Expr) : Except String SqlType :=
  match ctorApp e with
  | some (``SqlType.bool, #[]) => .ok .bool
  | some (``SqlType.int64, #[]) => .ok .int64
  | some (``SqlType.float64, #[]) => .ok .float64
  | some (``SqlType.string, #[]) => .ok .string
  | some (``SqlType.date, #[]) => .ok .date
  | some (``SqlType.timestamp, #[]) => .ok .timestamp
  | some (``SqlType.json, #[]) => .ok .json
  | some (``SqlType.numeric, #[]) => .ok .numeric
  | some (``SqlType.bignumeric, #[]) => .ok .bignumeric
  | some (``SqlType.bytes, #[]) => .ok .bytes
  | some (``SqlType.time, #[]) => .ok .time
  | some (``SqlType.datetime, #[]) => .ok .datetime
  | some (``SqlType.interval, #[]) => .ok .interval
  | some (``SqlType.geography, #[]) => .ok .geography
  | some (``SqlType.range, #[r]) => match ctorApp r with
    | some (``RangeOf.date, #[]) => .ok (.range .date)
    | some (``RangeOf.datetime, #[]) => .ok (.range .datetime)
    | some (``RangeOf.timestamp, #[]) => .ok (.range .timestamp)
    | _ => notLiteral (what ++ ": the type of the ends of a range") r
  | some (``SqlType.array, #[t]) => (type what t).map .array
  | some (``SqlType.struct, #[fs]) => (named what fs).map .struct
  | _ => notLiteral (what ++ ": a type") e
/-- A list of pairs of a name and a type. -/
partial def named (what : String) (e : Expr) : Except String (List (String × SqlType)) := do
  (← list what e).mapM fun p =>
    match ctorApp p with
    | some (``Prod.mk, #[_, _, n, t]) => do
      let n ← text what n
      return (n, ← type (what ++ "." ++ n) t)
    | _ => notLiteral (what ++ ": a pair of a name and a type") p
end

end Generator.Types
