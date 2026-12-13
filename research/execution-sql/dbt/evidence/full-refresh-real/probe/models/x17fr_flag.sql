{{ config(materialized='incremental', unique_key=['k']) }}
SELECT k, v,
{% if flags.FULL_REFRESH %} 'full_refresh_flag' {% elif is_incremental() %} 'incremental' {% else %} 'creation' {% endif %} AS branch
FROM {{ source('src', 'x17fr_src') }}
