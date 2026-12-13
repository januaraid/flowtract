SELECT CAST(SAFE_CAST('2026-01-01 00:00:00 Asia/Tokyo' AS TIMESTAMP) AS DATE) AS d, COUNT(*) AS n FROM `flowtract-fixture.raw.orders` GROUP BY d
