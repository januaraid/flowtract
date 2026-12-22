{{ config(materialized='table') }}

SELECT
  review_id,
  ml_generate_embedding_result AS embedding
FROM ML.GENERATE_EMBEDDING(
  MODEL `flowtract-fixture.ml.text_embedding`,
  (SELECT review_id, IFNULL(body, '') AS content FROM {{ source('raw', 'reviews') }}),
  STRUCT(TRUE AS flatten_json_output))
