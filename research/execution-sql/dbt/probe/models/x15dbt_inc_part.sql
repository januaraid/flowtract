{{ config(materialized='incremental', unique_key=['k'],
          partition_by={'field': 'd', 'data_type': 'date', 'granularity': var('part')}) }}
select k, v, w, d from {{ source('src', 'x15dbt_src') }}
