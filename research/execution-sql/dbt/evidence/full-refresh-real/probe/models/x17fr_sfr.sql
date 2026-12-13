{{ config(materialized='incremental', unique_key=['k']) }}
SELECT k, v,
{% if should_full_refresh() %} 'should_full_refresh' {% elif is_incremental() %} 'incremental' {% else %} 'creation' {% endif %} AS branch
FROM {{ source('src', 'x17fr_src') }}
