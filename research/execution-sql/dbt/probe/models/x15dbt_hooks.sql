{{ config(materialized='table',
   pre_hook="insert into {{ target.schema }}.x15dbt_audit (ts, what) values (current_timestamp(), 'pre {{ this.name }}')",
   post_hook=["insert into {{ target.schema }}.x15dbt_audit (ts, what) values (current_timestamp(), 'post {{ this.name }}')",
              "{{ 'select error(\"x15 post-hook failure\")' if var('fail_post') else 'select 1' }}"]) }}
select k, v from {{ source('src', 'x15dbt_src') }}
