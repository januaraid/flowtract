{{ config(materialized='table') }}
{# the SQL text depends on warehouse METADATA: all columns of the source except w #}
{% set cols = adapter.get_columns_in_relation(source('src', 'x15dbt_src')) if execute else [] %}
select {{ cols | map(attribute='name') | reject('equalto', 'w') | join(', ') or '*' }}
from {{ source('src', 'x15dbt_src') }}
