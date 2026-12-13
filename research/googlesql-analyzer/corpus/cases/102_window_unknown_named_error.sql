SELECT SUM(amount_cents) OVER w AS s FROM `flowtract-fixture.raw.orders`
