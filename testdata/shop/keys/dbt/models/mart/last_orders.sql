-- The last order of every customer, kept up to date. dbt matches the rows by unique_key; the contract declares the same column as the primary key.
{{ config(materialized='incremental', unique_key='customer_id', on_schema_change='append_new_columns') }}

SELECT customer_id, MAX(order_id) AS last_order_id
FROM {{ source("raw", "orders") }}
{% if is_incremental() %}
WHERE order_id > (SELECT MAX(last_order_id) FROM {{ this }})
{% endif %}
GROUP BY customer_id
