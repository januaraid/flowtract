{{ config(
    materialized='incremental',
    incremental_strategy='insert_overwrite',
    partition_by={'field': 'occurred_at', 'data_type': 'timestamp', 'granularity': 'day'}
) }}

SELECT
  event_id,
  order_id,
  occurred_at
FROM {{ source('raw', 'order_events') }}
{% if is_incremental() %}
WHERE occurred_at >= TIMESTAMP_SUB(CURRENT_TIMESTAMP(), INTERVAL 2 DAY)
{% endif %}
