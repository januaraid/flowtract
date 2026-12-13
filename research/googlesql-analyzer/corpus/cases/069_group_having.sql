SELECT customer_id, SUM(amount_cents) AS total FROM `flowtract-fixture.raw.orders` GROUP BY customer_id HAVING SUM(amount_cents) > 100
