SELECT c.customer_id, ARRAY(SELECT o.order_id FROM `flowtract-fixture.raw.orders` AS o WHERE o.customer_id = c.customer_id ORDER BY o.order_id) AS ids FROM `flowtract-fixture.raw.customers` AS c
