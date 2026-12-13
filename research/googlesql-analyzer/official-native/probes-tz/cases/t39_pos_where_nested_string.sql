SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE CAST(SAFE_CAST('2026-01-01 00:00:00 Asia/Tokyo' AS TIMESTAMP) AS STRING) IS NULL
