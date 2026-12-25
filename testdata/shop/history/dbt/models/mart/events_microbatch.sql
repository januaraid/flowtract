{{ config(
    materialized='incremental',
    incremental_strategy='microbatch',
    event_time='occurred_at',
    batch_size='day',
    begin='2024-01-01',
    partition_by={'field': 'occurred_at', 'data_type': 'timestamp', 'granularity': 'day'}
) }}

SELECT
  event_id,
  order_id,
  occurred_at
FROM {{ source('raw', 'order_events') }}
