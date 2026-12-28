{{ config(
    materialized='incremental',
    incremental_strategy='insert_overwrite',
    partition_by={'field': 'sold_on', 'data_type': 'date', 'granularity': 'day', 'copy_partitions': true}
) }}

-- A DATE column, one partition per day.
SELECT
  sale_id,
  sold_on,
  amount_cents
FROM {{ source('raw', 'sales') }}
WHERE sold_on IS NOT NULL
  AND NOT is_cancelled
