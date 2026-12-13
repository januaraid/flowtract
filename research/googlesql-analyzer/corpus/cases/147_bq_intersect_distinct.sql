SELECT order_id FROM `flowtract-fixture.raw.orders` INTERSECT DISTINCT SELECT order_id FROM `flowtract-fixture.raw.order_events`
