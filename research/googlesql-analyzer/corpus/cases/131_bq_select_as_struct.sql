SELECT ARRAY(SELECT AS STRUCT order_id, amount_cents FROM `flowtract-fixture.raw.orders`) AS items, ARRAY(SELECT AS VALUE STRUCT(order_id AS id) FROM `flowtract-fixture.raw.orders`) AS ids
