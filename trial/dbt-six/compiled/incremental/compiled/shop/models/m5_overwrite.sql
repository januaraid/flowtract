
select order_id, order_date, status, amount from `flowtract-fixture`.`staging_staging`.`stg_orders`
where amount >= 0 and order_date is not null

and order_date >= date_sub(current_date(), interval 3 day)
