{{ config(materialized='incremental', unique_key=['customer_id','order_date'], on_schema_change='fail') }}
select customer_id, order_date, count(*) as orders, max(amount) as largest
from {{ ref('stg_orders') }}
where customer_id is not null and order_date is not null
{% if is_incremental() %}
and order_date >= (select date_sub(max(order_date), interval 3 day) from {{ this }})
{% endif %}
group by customer_id, order_date
