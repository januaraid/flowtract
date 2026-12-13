{{ config(materialized='incremental', full_refresh=false) }}

SELECT
  event_id,
  order_id,
  occurred_at
FROM {{ source('raw', 'order_events') }}
{% if flags.FULL_REFRESH %}
WHERE occurred_at >= TIMESTAMP '2020-01-01 00:00:00+00'
{% elif is_incremental() %}
WHERE occurred_at > (SELECT MAX(occurred_at) FROM {{ this }})
{% endif %}
