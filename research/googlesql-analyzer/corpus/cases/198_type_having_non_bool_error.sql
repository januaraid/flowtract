SELECT customer_id FROM `flowtract-fixture.raw.orders` GROUP BY customer_id HAVING COUNT(*)
