{{ config(
    materialized='incremental',
    incremental_strategy='insert_overwrite',
    partition_by={'field': 'sold_local', 'data_type': 'datetime', 'granularity': 'day', 'copy_partitions': true}
) }}

-- A DATETIME column, one partition per day.
SELECT
  sale_id,
  sold_local,
  amount_cents
FROM {{ source('raw', 'sales') }}
WHERE sold_local IS NOT NULL
  AND NOT is_cancelled
