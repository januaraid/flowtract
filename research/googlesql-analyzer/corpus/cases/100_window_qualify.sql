SELECT order_id, customer_id FROM `flowtract-fixture.raw.orders` WHERE TRUE QUALIFY ROW_NUMBER() OVER (PARTITION BY customer_id ORDER BY updated_at DESC) = 1
