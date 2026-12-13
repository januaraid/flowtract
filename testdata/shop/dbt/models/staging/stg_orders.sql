{{ config(materialized='view') }}

SELECT
  order_id,
  customer_id,
  amount_cents,
  DATE(ordered_at) AS order_date,
  updated_at
FROM {{ source('raw', 'orders') }}
WHERE NOT is_cancelled
