INSERT INTO `flowtract-fixture.raw.order_items` (order_id, product_id, quantity, unit_price) SELECT order_id, 1, 1, amount_cents FROM `flowtract-fixture.raw.orders`
