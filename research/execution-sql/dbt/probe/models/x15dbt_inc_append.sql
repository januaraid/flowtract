{{ config(materialized='incremental') }}
select k, v, w from {{ source('src', 'x15dbt_src') }}
{% if is_incremental() %}where coalesce(k, -1) >= (select coalesce(max(k), -1) from {{ this }}){% endif %}
