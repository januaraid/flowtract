{% macro probe_shape_select() %}
{%- set shape = var('shape') -%}
{%- if shape == 'added' -%} select k, v, w, w * 2 as w2 from {{ source('src', 'x15dbt_src') }}
{%- elif shape == 'removed' -%} select k, v from {{ source('src', 'x15dbt_src') }}
{%- elif shape == 'typechange' -%} select k, v, cast(w as string) as w from {{ source('src', 'x15dbt_src') }}
{%- else -%} select k, v, w from {{ source('src', 'x15dbt_src') }}
{%- endif -%}
{% endmacro %}
