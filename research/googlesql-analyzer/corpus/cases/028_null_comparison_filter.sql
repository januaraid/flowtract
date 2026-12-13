SELECT (SELECT COUNT(*) FROM `flowtract-fixture.raw.orders` WHERE amount_cents > 100) AS gt, (SELECT COUNT(*) FROM `flowtract-fixture.raw.orders` WHERE NOT (amount_cents > 100)) AS not_gt
