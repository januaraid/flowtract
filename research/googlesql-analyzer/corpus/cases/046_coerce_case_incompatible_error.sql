SELECT CASE WHEN quantity > 1 THEN quantity ELSE 'many' END AS x FROM `flowtract-fixture.raw.order_items`
