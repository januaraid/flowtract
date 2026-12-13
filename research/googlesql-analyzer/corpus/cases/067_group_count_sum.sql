SELECT customer_id, COUNT(*) AS n, SUM(amount_cents) AS total FROM `flowtract-fixture.raw.orders` GROUP BY customer_id
