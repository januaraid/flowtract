{{ config(
    materialized='incremental',
    unique_key="CONCAT(CAST(order_id AS STRING), '-', CAST(customer_id AS STRING))"
) }}

SELECT
  order_id,
  customer_id,
  amount_cents
FROM {{ source('raw', 'orders') }}
