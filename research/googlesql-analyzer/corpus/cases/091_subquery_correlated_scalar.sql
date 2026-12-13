SELECT c.customer_id, (SELECT COUNT(*) FROM `flowtract-fixture.raw.orders` AS o WHERE o.customer_id = c.customer_id) AS n FROM `flowtract-fixture.raw.customers` AS c
