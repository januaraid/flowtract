SELECT order_id, ROW_NUMBER() OVER (PARTITION BY customer_id ORDER BY ordered_at DESC) AS rn FROM `flowtract-fixture.raw.orders`
