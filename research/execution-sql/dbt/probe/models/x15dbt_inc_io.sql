{{ config(materialized='incremental', incremental_strategy='insert_overwrite',
          partition_by={'field': 'd', 'data_type': 'date'}, require_partition_filter=true) }}
select k, v, w, d from {{ source('src', 'x15dbt_src') }} where d is not null
