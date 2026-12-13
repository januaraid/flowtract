{{ config(materialized='table') }}

SELECT
  c.customer_id,
  c.country,
  SUM(o.amount_cents) AS revenue_cents
FROM {{ ref('stg_customers') }} AS c
INNER JOIN {{ ref('valid_orders') }} AS o
  ON o.customer_id = c.customer_id
GROUP BY c.customer_id, c.country
