{{ config(materialized='table') }}

SELECT
  order_id,
  customer_id
FROM {{ source('raw', 'orders') }}
{% if flags.FULL_REFRESH %}
WHERE NOT is_cancelled
{% endif %}
