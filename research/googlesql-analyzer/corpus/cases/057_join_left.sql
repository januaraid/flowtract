SELECT c.customer_id, o.order_id FROM `flowtract-fixture.raw.customers` AS c LEFT JOIN `flowtract-fixture.raw.orders` AS o ON o.customer_id = c.customer_id
