{{ config(materialized='incremental', full_refresh=false) }}

SELECT
  event_id,
  order_id,
  occurred_at
FROM {{ source('raw', 'order_events') }}
{% if is_incremental() %}
WHERE occurred_at > (SELECT MAX(occurred_at) FROM {{ this }})
{% endif %}
