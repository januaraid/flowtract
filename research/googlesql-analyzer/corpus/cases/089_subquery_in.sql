SELECT event_id FROM `flowtract-fixture.raw.order_events` WHERE order_id IN (SELECT order_id FROM `flowtract-fixture.mart.valid_orders`)
