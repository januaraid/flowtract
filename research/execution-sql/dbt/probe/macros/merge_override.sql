{# A project macro that shadows dbt's merge template (dispatch searches the root project first).
   With --vars '{override_merge: true}' the MERGE gets an extra clause; otherwise dbt's own text. #}
{% macro default__get_merge_sql(target, source, unique_key, dest_columns, incremental_predicates=none) %}
  {% if var('override_merge') %}
    /* probe: project override of get_merge_sql */
    merge into {{ target }} as DBT_INTERNAL_DEST
    using {{ source }} as DBT_INTERNAL_SOURCE
    on DBT_INTERNAL_SOURCE.k = DBT_INTERNAL_DEST.k
    when matched and DBT_INTERNAL_SOURCE.w > DBT_INTERNAL_DEST.w then update set v = DBT_INTERNAL_SOURCE.v, w = DBT_INTERNAL_SOURCE.w
    when not matched then insert ({{ dest_columns | map(attribute='quoted') | join(', ') }})
      values ({{ dest_columns | map(attribute='quoted') | join(', ') }})
    when not matched by source then delete
  {% else %}
    {{ return(dbt.default__get_merge_sql(target, source, unique_key, dest_columns, incremental_predicates)) }}
  {% endif %}
{% endmacro %}
