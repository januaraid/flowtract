
select order_id, customer_id, status, amount, updated_at from `flowtract-fixture`.`staging_staging`.`stg_orders`

where updated_at > (select max(updated_at) from `flowtract-fixture`.`staging_mart`.`m3_orders_contract`)

qualify row_number() over (partition by order_id order by updated_at desc) = 1