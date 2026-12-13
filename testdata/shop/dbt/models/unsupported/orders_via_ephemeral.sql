{{ config(materialized='table') }}

SELECT
  customer_id,
  SUM(amount_cents) AS revenue_cents
FROM {{ ref('eph_recent_orders') }}
GROUP BY customer_id
