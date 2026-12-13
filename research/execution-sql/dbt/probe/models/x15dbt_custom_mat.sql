{{ config(materialized='probe_mat') }}
select k, v from {{ source('src', 'x15dbt_src') }}
