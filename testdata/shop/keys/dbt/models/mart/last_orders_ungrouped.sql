-- Wrong on purpose: the GROUP BY is missing, so that two new orders of one customer give the source of the MERGE the same key twice.
{{ config(materialized='incremental', unique_key='customer_id', on_schema_change='append_new_columns') }}

SELECT customer_id, order_id AS last_order_id
FROM {{ source("raw", "orders") }}
{% if is_incremental() %}
WHERE order_id > (SELECT MAX(last_order_id) FROM {{ this }})
{% endif %}
