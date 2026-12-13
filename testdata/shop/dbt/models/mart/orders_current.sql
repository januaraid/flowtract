{{ config(materialized='incremental', unique_key=['order_id']) }}

SELECT
  order_id,
  customer_id,
  amount_cents,
  is_cancelled,
  updated_at
FROM {{ source('raw', 'orders') }}
{% if is_incremental() %}
WHERE updated_at > (SELECT MAX(updated_at) FROM {{ this }})
{% endif %}
