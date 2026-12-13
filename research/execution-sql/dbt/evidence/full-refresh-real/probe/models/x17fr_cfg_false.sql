{{ config(materialized='incremental', unique_key=['k'], full_refresh=false) }}
SELECT k, v,
  '{{ flags.FULL_REFRESH }}' AS flag_full_refresh,
  '{{ should_full_refresh() }}' AS should_full_refresh,
  '{{ is_incremental() }}' AS is_incremental,
{% if flags.FULL_REFRESH %} 'full_refresh_flag' {% elif is_incremental() %} 'incremental' {% else %} 'creation' {% endif %} AS branch
FROM {{ source('src', 'x17fr_src') }}
