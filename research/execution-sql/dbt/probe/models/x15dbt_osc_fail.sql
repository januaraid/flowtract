{{ config(materialized='incremental', unique_key=['k'], on_schema_change='fail') }}
{{ probe_shape_select() }}
