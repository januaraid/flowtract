SELECT c.customer_id, o.order_id FROM `flowtract-fixture.raw.customers` AS c, `flowtract-fixture.raw.orders` AS o WHERE o.customer_id = c.customer_id
