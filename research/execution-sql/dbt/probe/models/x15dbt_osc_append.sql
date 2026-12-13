{{ config(materialized='incremental', unique_key=['k'], on_schema_change='append_new_columns') }}
{{ probe_shape_select() }}
