{{ config(materialized='incremental') }}

SELECT
  event_id,
  order_id,
  event_type,
  occurred_at
FROM {{ source('raw', 'order_events') }}
{% if is_incremental() %}
WHERE occurred_at > (SELECT MAX(occurred_at) FROM {{ this }})
{% endif %}
