import Flowtract.Verify

/-!
# Contracts.Inputs — the external input tables and the contracts of external processing

Three functions of BigQuery ML whose inside Flowtract does not know, each with what this project
declares about it. Everything else about them is unavailable to a proof: that the same input gives the
same result, that a result is not NULL, that a call does not fail, unless it stands here. Whether the
real functions and models satisfy the contracts has to be confirmed outside, and with it what the
reference documentation leaves open: where the new columns stand (`placement`; the SQL reads the result
by column names, so a wrong order would not change it), that the columns of the input are copied
unchanged, that no column comes back which the contract does not list (the documentation of the function
lists them; the tables here read by name what they need), and, except for `ML.PREDICT`, that one input row gives one row. Shop, tables and models
are fictional.
-/

namespace Contracts

open Flowtract Flowtract.GoogleSql.Core

/-- 意味: 架空のショップのパイプラインが読む外部入力テーブルの宣言。 -/
def inputs : List Flowtract.Schema.Table :=
  [ { table := "flowtract-fixture.raw.customers"
      columns :=
        [ { name := "customer_id", type := .int64, mode := .required },
          { name := "country", type := .string } ] },
    { table := "flowtract-fixture.raw.reviews"
      columns :=
        [ { name := "review_id", type := .int64, mode := .required },
          { name := "body", type := .string } ] } ]

/-- 題名: 解約予測は、入力の 1 行に 1 行を返し、失敗しない

意味: `ML.PREDICT` でモデル `ml.churn` を呼ぶときの契約。スコアの値については何も約束しない（NULL でもありうる）。この架空のモデルが足す列は `score` だけとする。実際のモデルの列は、
モデルの種類と、予測する列の名前で決まる。
同じ入力に同じスコアを返すことも約束しない。 -/
def churnPrediction : Contract where
  callee := { fn := "ML.PREDICT", model := some "flowtract-fixture.ml.churn" }
  form := .rowwise [.int64] [("score", .float64)]
  inputs := ["customer_id"]
  placement := some .before
  rows := { min := 1, max := some 1 }
  fails := Clause.never

/-- 題名: 埋め込みは、入力の 1 行に 1 行を返し、本文が NULL のときだけ失敗しうる。埋め込みに NULL の要素は無い

意味: `ML.GENERATE_EMBEDDING` でモデル `ml.text_embedding` を呼ぶときの契約。NULL の要素が無いことは、結果をテーブルに保存する
ために要る。NULL の要素を持つ配列の保存は失敗するからである。埋め込みが NULL でないこと、その長さと値、統計と処理の状態を示す列の内容に
ついては、何も約束しない。関数が足す列は、SQL が読まないものも含めて、すべて挙げる。`flatten_json_output` が TRUE のときの、参照文書の 3 つの列である。 -/
def textEmbedding : Contract where
  callee := { fn := "ML.GENERATE_EMBEDDING", model := some "flowtract-fixture.ml.text_embedding" }
  form := .rowwise [.string] [("ml_generate_embedding_result", .array .float64), ("ml_generate_embedding_statistics", .json),
    ("ml_generate_embedding_status", .string)]
  consts := [.struct [("flatten_json_output", .bool)]]
  fixed := [⟨0, "flatten_json_output", .bool true⟩]
  inputs := ["content"]
  placement := some .before
  rows := { min := 1, max := some 1 }
  allows := Clause.eachRow (Clause.noNullElement 0)
  fails := Clause.anyNull [0]

/-- 題名: 返信の下書きは、入力の 1 行に 1 行を返す。どの呼び出しも失敗しうる

意味: `ML.GENERATE_TEXT` でモデル `ml.writer` を呼ぶときの契約。失敗しないことを約束しない（`fails` を書いていない）。
返信の文についても、NULL でないことを含めて、何も約束しない。挙げた 2 つの列は、参照文書で、`flatten_json_output` が TRUE で、
`safety_settings` も `ground_with_google_search` も渡さないときに足される列のすべてである。 -/
def replyWriter : Contract where
  callee := { fn := "ML.GENERATE_TEXT", model := some "flowtract-fixture.ml.writer" }
  form := .rowwise [.string] [("ml_generate_text_llm_result", .string), ("ml_generate_text_status", .string)]
  consts := [.struct [("flatten_json_output", .bool)]]
  fixed := [⟨0, "flatten_json_output", .bool true⟩]
  inputs := ["prompt"]
  placement := some .before
  rows := { min := 1, max := some 1 }

/-- 意味: このプロジェクトが宣言する、外部処理の契約の一覧。 -/
def contracts : List Contract := [churnPrediction, textEmbedding, replyWriter]

end Contracts
