import Flowtract.Verify

/-!
# Contracts.Examples — one contract for each form of a call

Examples to copy from. No SQL of this project calls these functions, so they do not stand in the list `Contracts.contracts`;
a project adds the ones its SQL calls. Each says only what the documentation of the function gives a ground for.
Functions of the user, tables and models are fictional.
-/

namespace Contracts.Examples

open Flowtract.GoogleSql.Core

/-! ## Functions in an expression -/

/-- 題名: 部分文字列の検索は、同じ引数に同じ結果を返す

意味: `CONTAINS_SUBSTR(expression, 'text')` の契約。結果は引数だけで決まる。結果の値と、失敗しないことは、約束しない。 -/
def containsSubstr : Contract where
  callee := { fn := "CONTAINS_SUBSTR" }
  form := .scalar [.string, .string] .bool
  same := some ⟨.run, none⟩

/-- 題名: 生成 AI の回答については、型のほかに何も約束されない

意味: `AI.GENERATE(prompt => …, connection_id => …)` の契約。同じ問いに同じ回答を返すこと、回答が NULL でないこと、失敗しないことを、
どれも約束しない。 -/
def answer : Contract where
  callee := { fn := "AI.GENERATE" }
  form := .scalar [.string, .string] (.struct [("result", .string), ("full_response", .json), ("status", .string)])
  inputs := ["prompt", "connection_id"]

/-- 題名: 利用者が定義した正規化の関数は、同じ引数に同じ結果を返し、失敗しない

意味: 永続的な SQL の関数 `tools.normalize_email(STRING)` の契約。関数の定義を読んだ持ち主が確かめる。 -/
def normalizeEmail : Contract where
  callee := { fn := "flowtract-fixture.tools.normalize_email" }
  form := .scalar [.string] .string
  same := some ⟨.run, none⟩
  fails := Clause.never

/-! ## An aggregate -/

/-- 題名: HyperLogLog++ のスケッチについては、型のほかに何も約束されない

意味: `HLL_COUNT.INIT(STRING)` の契約。 -/
def sketch : Contract where
  callee := { fn := "HLL_COUNT.INIT" }
  form := .aggregate [.string] .bytes

/-! ## Table functions -/

/-- 題名: 時系列の予測については、列のほかに何も約束されない

意味: `ML.FORECAST(MODEL …, STRUCT(30 AS horizon))` の契約。表を受け取らない。行の数も約束しない。 -/
def forecast : Contract where
  callee := { fn := "ML.FORECAST", model := some "flowtract-fixture.ml.demand" }
  form := .tables [] [("forecast_timestamp", .timestamp), ("forecast_value", .float64)]
  consts := [.struct [("horizon", .int64)]]

/-- 意味: ベクトル検索の、探される表の列。 -/
def base : List (String × SqlType) := [("product_id", .int64), ("embedding", .array .float64)]

/-- 意味: ベクトル検索の、検索の表の列。 -/
def queries : List (String × SqlType) := [("review_id", .int64), ("embedding", .array .float64)]

/-- 題名: ベクトル検索の結果の行は、検索の表の行と探される表の行の組で、検索の行 1 つにつき多くても 5 行である

意味: `VECTOR_SEARCH(…, 'embedding', …, top_k => 5)` の契約。最も近い行が返ること、ちょうど 5 行が返ること、失敗しないことは、約束しない。
索引を使う検索は近似である。 -/
def nearest : Contract where
  callee := { fn := "VECTOR_SEARCH" }
  form := .tables [base.map (·.2), queries.map (·.2)] [("query", .struct queries), ("base", .struct base), ("distance", .float64)]
  inputs := base.map (·.1) ++ queries.map (·.1)
  consts := [.string, .int64]
  options := ["column_to_search", "top_k"]
  allows := Clause.both (Clause.rowsPaired [2, 2] 1 0) (Clause.atMostPerRow [2, 2] 1 5)

/-- 題名: ベクトル検索の契約は、満たすことができる -/
theorem nearest_realizable : nearest.Realizable :=
  nearest.realizable_of_fails fun _ _ => trivial

/-- 意味: ここに挙げた契約の一覧。 -/
def all : List Contract := [containsSubstr, answer, normalizeEmail, sketch, forecast, nearest]

end Contracts.Examples
