with source as (select * from `flowtract-fixture`.`raw`.`orders`),
renamed as (select order_id, customer_id, lower(status) as status, amount, updated_at, date(ordered_at) as order_date from source)
select * from renamed