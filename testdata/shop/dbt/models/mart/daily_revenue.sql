{{ config(materialized='table') }}

SELECT
  order_date,
  SUM(amount_cents) AS revenue_cents,
  COUNT(*) AS order_count
FROM {{ ref('stg_orders') }}
GROUP BY order_date
