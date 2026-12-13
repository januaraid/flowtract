{{ config(materialized='table') }}
{# the SQL text depends on DATA: one output column per distinct value found in x15dbt_cat #}
{% set q %}select distinct c from {{ source('src', 'x15dbt_cat') }} order by c{% endset %}
{% set cats = run_query(q).columns[0].values() if execute else [] %}
select k{% for c in cats %}, countif(v = '{{ c }}') as n_{{ c }}{% endfor %}
from {{ source('src', 'x15dbt_src') }} group by k
