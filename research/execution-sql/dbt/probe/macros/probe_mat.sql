{# A custom materialization: truncate-and-insert when the table exists, create otherwise.
   Nothing in the config fields says what it does; only this macro text does. #}
{% materialization probe_mat, adapter='bigquery' %}
  {% set target_relation = this.incorporate(type='table') %}
  {% set existing = adapter.get_relation(database=this.database, schema=this.schema, identifier=this.identifier) %}
  {% if existing is none %}
    {% call statement('main') %}
      create table {{ target_relation }} as ({{ sql }})
    {% endcall %}
  {% else %}
    {% call statement('wipe') %}
      truncate table {{ target_relation }}
    {% endcall %}
    {% call statement('main') %}
      insert into {{ target_relation }} ({{ adapter.get_columns_in_relation(existing) | map(attribute='name') | join(', ') }}) {{ sql }}
    {% endcall %}
  {% endif %}
  {{ return({'relations': [target_relation]}) }}
{% endmaterialization %}
