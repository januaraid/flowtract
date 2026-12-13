SELECT CASE WHEN amount_cents > 1000 THEN 'big' WHEN amount_cents > 0 THEN 'small' END AS size FROM `flowtract-fixture.raw.orders`
