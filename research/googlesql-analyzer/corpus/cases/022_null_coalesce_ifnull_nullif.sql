SELECT COALESCE(amount_cents, 0) AS a, IFNULL(amount_cents, 0) AS b, NULLIF(amount_cents, 0) AS c, COALESCE(NULL, NULL) AS d FROM `flowtract-fixture.raw.orders`
