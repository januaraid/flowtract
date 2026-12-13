SELECT order_id, o.amount_cents, e.event_type FROM `flowtract-fixture.raw.orders` AS o FULL JOIN `flowtract-fixture.raw.order_events` AS e USING (order_id)
