SELECT order_id FROM `flowtract-fixture.raw.orders` EXCEPT DISTINCT SELECT order_id FROM `flowtract-fixture.raw.order_events` UNION DISTINCT SELECT order_id FROM `flowtract-fixture.mart.valid_orders`
