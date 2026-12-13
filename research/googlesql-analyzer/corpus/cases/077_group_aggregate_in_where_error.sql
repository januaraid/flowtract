SELECT customer_id FROM `flowtract-fixture.raw.orders` WHERE SUM(amount_cents) > 0 GROUP BY customer_id
