{{ config(
    materialized='incremental',
    incremental_strategy='insert_overwrite',
    partition_by={'field': 'sold_on', 'data_type': 'date', 'granularity': 'month', 'copy_partitions': true}
) }}

-- A DATE column, one partition per month.
SELECT
  sale_id,
  sold_on,
  amount_cents
FROM {{ source('raw', 'sales') }}
WHERE sold_on IS NOT NULL
  AND NOT is_cancelled
