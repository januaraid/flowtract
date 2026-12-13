SELECT CASE WHEN quantity > 1 THEN quantity ELSE unit_price END AS a, CASE WHEN quantity > 1 THEN 1 ELSE 2.5 END AS b, IF(quantity > 1, quantity, NULL) AS c FROM `flowtract-fixture.raw.order_items`
