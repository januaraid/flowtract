SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE ordered_at > SAFE_CAST('2026-01-01 00:00:00 Asia/Tokyo' AS TIMESTAMP)
