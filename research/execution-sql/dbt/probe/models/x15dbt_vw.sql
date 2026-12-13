{{ config(materialized='view') }}
select k, v from {{ ref('x15dbt_tbl') }} where k is not null
