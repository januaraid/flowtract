{% snapshot x15dbt_snap %}
{{ config(target_schema=target.schema, unique_key='k', strategy='check', check_cols=['v', 'w']) }}
select k, v, w from {{ source('src', 'x15dbt_src') }} where k is not null
{% endsnapshot %}
