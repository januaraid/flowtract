{{ config(materialized='table') }}

SELECT
  review_id,
  ml_generate_text_llm_result AS reply
FROM ML.GENERATE_TEXT(
  MODEL `flowtract-fixture.ml.writer`,
  (SELECT review_id, CONCAT('Draft a short reply to this review: ', IFNULL(body, '')) AS prompt FROM {{ source('raw', 'reviews') }}),
  STRUCT(TRUE AS flatten_json_output))
