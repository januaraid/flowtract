SELECT order_id FROM `flowtract-fixture.raw.orders` AS o JOIN `flowtract-fixture.raw.order_events` AS e ON o.order_id = e.order_id
