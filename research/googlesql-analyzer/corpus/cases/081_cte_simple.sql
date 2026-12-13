WITH v AS (SELECT order_id, amount_cents FROM `flowtract-fixture.raw.orders` WHERE NOT is_cancelled) SELECT order_id FROM v WHERE amount_cents > 0
