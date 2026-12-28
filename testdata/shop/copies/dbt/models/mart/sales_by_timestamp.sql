{{ config(
    materialized='incremental',
    incremental_strategy='insert_overwrite',
    partition_by={'field': 'sold_at', 'data_type': 'timestamp', 'granularity': 'day', 'copy_partitions': true}
) }}

-- A TIMESTAMP column, one partition per day.
SELECT
  sale_id,
  sold_at,
  amount_cents
FROM {{ source('raw', 'sales') }}
WHERE sold_at IS NOT NULL
  AND NOT is_cancelled
