{{ config(materialized='incremental', full_refresh=false) }}
select k, v, w from {{ source('src', 'x15dbt_src') }}
