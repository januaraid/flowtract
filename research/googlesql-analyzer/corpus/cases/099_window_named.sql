SELECT order_id, RANK() OVER w AS r, SUM(amount_cents) OVER w AS s FROM `flowtract-fixture.raw.orders` WINDOW w AS (PARTITION BY customer_id ORDER BY amount_cents)
