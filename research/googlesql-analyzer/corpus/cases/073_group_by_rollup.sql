SELECT customer_id, SUM(amount_cents) AS total FROM `flowtract-fixture.raw.orders` GROUP BY ROLLUP (customer_id)
