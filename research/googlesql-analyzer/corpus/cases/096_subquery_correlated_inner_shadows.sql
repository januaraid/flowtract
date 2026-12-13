SELECT o.order_id FROM `flowtract-fixture.raw.orders` AS o WHERE EXISTS (SELECT 1 FROM `flowtract-fixture.raw.order_events` WHERE order_id = o.order_id)
