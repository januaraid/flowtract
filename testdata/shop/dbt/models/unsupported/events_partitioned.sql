{{ config(
    materialized='incremental',
    unique_key=['event_id'],
    partition_by={'field': 'occurred_at', 'data_type': 'timestamp', 'granularity': 'day'},
    cluster_by=['order_id'],
    require_partition_filter=true,
    incremental_predicates=["DBT_INTERNAL_DEST.occurred_at >= TIMESTAMP_SUB(CURRENT_TIMESTAMP(), INTERVAL 7 DAY)"]
) }}

SELECT
  event_id,
  order_id,
  event_type,
  occurred_at
FROM {{ source('raw', 'order_events') }}
{% if is_incremental() %}
WHERE occurred_at >= TIMESTAMP_SUB(CURRENT_TIMESTAMP(), INTERVAL 7 DAY)
{% endif %}
