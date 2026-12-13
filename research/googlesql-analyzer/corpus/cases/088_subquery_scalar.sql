SELECT order_id, (SELECT MAX(amount_cents) FROM `flowtract-fixture.raw.orders`) AS mx FROM `flowtract-fixture.raw.orders`
