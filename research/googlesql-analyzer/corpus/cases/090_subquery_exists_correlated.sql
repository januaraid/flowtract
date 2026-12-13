SELECT c.customer_id FROM `flowtract-fixture.raw.customers` AS c WHERE EXISTS (SELECT 1 FROM `flowtract-fixture.raw.orders` AS o WHERE o.customer_id = c.customer_id)
