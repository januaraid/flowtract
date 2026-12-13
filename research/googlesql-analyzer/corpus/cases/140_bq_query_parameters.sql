SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE customer_id = @cid AND ordered_at >= @since
