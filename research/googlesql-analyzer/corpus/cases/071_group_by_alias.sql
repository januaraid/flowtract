SELECT DATE(ordered_at) AS d, COUNT(*) AS n FROM `flowtract-fixture.raw.orders` GROUP BY d
