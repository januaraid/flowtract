SELECT customer_id, order_id, COUNT(*) AS n FROM `flowtract-fixture.raw.orders` GROUP BY customer_id
