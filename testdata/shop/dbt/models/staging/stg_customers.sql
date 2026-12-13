{{ config(materialized='view') }}

SELECT
  customer_id,
  country
FROM {{ source('raw', 'customers') }}
WHERE NOT is_test
