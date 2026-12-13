SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE order_id IN (SELECT country FROM `flowtract-fixture.raw.customers`)
