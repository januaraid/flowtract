SELECT o.order_id, c.country FROM `flowtract-fixture.raw.orders` AS o INNER JOIN `flowtract-fixture.raw.customers` AS c ON o.customer_id = c.customer_id
