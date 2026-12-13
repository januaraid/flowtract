SELECT customer_id, is_cancelled, COUNT(*) AS n FROM `flowtract-fixture.raw.orders` GROUP BY ALL
