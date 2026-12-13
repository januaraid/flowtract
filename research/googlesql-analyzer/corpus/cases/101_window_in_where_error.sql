SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE ROW_NUMBER() OVER (ORDER BY order_id) = 1
