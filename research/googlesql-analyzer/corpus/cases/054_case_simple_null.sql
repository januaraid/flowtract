SELECT customer_id, CASE country WHEN 'JP' THEN 1 WHEN NULL THEN 2 ELSE 0 END AS x FROM `flowtract-fixture.raw.customers`
