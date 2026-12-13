SELECT * FROM (SELECT order_id, amount_cents, customer_id FROM `flowtract-fixture.raw.orders`) UNPIVOT (v FOR k IN (amount_cents, customer_id))
