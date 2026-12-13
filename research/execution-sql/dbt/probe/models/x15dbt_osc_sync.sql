{{ config(materialized='incremental', unique_key=['k'], on_schema_change='sync_all_columns') }}
{{ probe_shape_select() }}
