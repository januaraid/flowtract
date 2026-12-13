SELECT * EXCEPT (is_cancelled, updated_at) REPLACE (amount_cents * 2 AS amount_cents) FROM `flowtract-fixture.raw.orders`
