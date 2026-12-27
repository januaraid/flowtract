
select customer_id, order_date, count(*) as orders, max(amount) as largest
from `flowtract-fixture`.`staging_staging`.`stg_orders`
where customer_id is not null and order_date is not null

and order_date >= (select date_sub(max(order_date), interval 3 day) from `flowtract-fixture`.`staging_mart`.`m2_customer_days`)

group by customer_id, order_date