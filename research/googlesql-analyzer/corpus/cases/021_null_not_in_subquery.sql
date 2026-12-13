SELECT event_id FROM `flowtract-fixture.raw.order_events` WHERE order_id NOT IN (SELECT customer_id FROM `flowtract-fixture.raw.orders`)
