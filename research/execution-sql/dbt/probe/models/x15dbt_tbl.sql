{{ config(materialized='table') }}
select k, v, w from {{ source('src', 'x15dbt_src') }}
