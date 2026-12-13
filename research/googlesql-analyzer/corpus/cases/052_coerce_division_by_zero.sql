SELECT SAFE_DIVIDE(1, 0) AS a, IEEE_DIVIDE(1, 0) AS b, SAFE_DIVIDE(amount_cents, 0) AS c FROM `flowtract-fixture.raw.orders`
