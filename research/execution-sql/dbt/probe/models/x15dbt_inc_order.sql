{{ config(materialized='incremental', unique_key=['k']) }}
{% if is_incremental() %}select w, v, k from {{ source('src', 'x15dbt_src') }}
{% else %}select k, v, w from {{ source('src', 'x15dbt_src') }}{% endif %}
