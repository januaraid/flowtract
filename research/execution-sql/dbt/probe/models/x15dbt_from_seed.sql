{{ config(materialized='table') }}
select s.code, s.label, count(t.k) as n from {{ ref('x15dbt_seed') }} s
left join {{ source('src', 'x15dbt_src') }} t on t.v = s.code group by 1, 2
