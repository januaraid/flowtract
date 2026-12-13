SELECT orders.order_id, customers.country FROM `flowtract-fixture.raw.orders` JOIN `flowtract-fixture.raw.customers` ON orders.customer_id = customers.customer_id
