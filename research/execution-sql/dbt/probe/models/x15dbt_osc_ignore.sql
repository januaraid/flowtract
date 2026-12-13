{{ config(materialized='incremental', unique_key=['k'], on_schema_change='ignore') }}
{{ probe_shape_select() }}
