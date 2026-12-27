{{ config(materialized='incremental', unique_key='order_id', on_schema_change='fail') }}
select order_id, customer_id, status, amount, updated_at from {{ ref('stg_orders') }}
{% if is_incremental() %}
where updated_at > (select max(updated_at) from {{ this }})
{% endif %}
qualify row_number() over (partition by order_id order by updated_at desc) = 1
