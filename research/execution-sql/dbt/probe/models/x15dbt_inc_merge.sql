{{ config(materialized='incremental', unique_key=['k']) }}
select k, v, w from {{ source('src', 'x15dbt_src') }}
