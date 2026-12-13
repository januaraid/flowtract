INSERT INTO `flowtract-fixture.mart.shipped_events` (event_id, order_id, occurred_at) SELECT event_id, order_id, occurred_at FROM `flowtract-fixture.raw.order_events` WHERE event_type = 'shipped'
