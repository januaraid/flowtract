
select order_id, customer_id, status, amount, updated_at from `flowtract-fixture`.`staging_staging`.`stg_orders`

qualify row_number() over (partition by order_id order by updated_at desc) = 1