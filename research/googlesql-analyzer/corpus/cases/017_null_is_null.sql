SELECT order_id, amount_cents IS NULL AS a, amount_cents IS NOT NULL AS b FROM `flowtract-fixture.raw.orders`
