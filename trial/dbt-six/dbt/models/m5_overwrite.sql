{{ config(materialized='incremental', incremental_strategy='insert_overwrite', partition_by={'field':'order_date','data_type':'date'}) }}
select order_id, order_date, status, amount from {{ ref('stg_orders') }}
where amount >= 0 and order_date is not null
{% if is_incremental() %}
and order_date >= date_sub(current_date(), interval 3 day)
{% endif %}
