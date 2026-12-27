
select customer_id, order_date, count(*) as orders, max(amount) as largest
from `flowtract-fixture`.`staging_staging`.`stg_orders`
where customer_id is not null and order_date is not null

group by customer_id, order_date