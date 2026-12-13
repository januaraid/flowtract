{{ config(
    materialized='incremental',
    unique_key='order_id',
    merge_update_columns=['amount_cents', 'updated_at'],
    on_schema_change='append_new_columns'
) }}

SELECT
  order_id,
  customer_id,
  amount_cents,
  updated_at
FROM {{ source('raw', 'orders') }}
{% if is_incremental() %}
WHERE updated_at > (SELECT MAX(updated_at) FROM {{ this }})
{% endif %}
