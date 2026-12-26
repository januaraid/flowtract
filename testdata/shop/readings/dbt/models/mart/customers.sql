-- The customers who have a valid order. The first statement that reads raw.orders.
{{ config(materialized='table') }}

SELECT DISTINCT customer_id
FROM {{ source("raw", "orders") }}
WHERE NOT is_cancelled AND 0 < amount_cents
