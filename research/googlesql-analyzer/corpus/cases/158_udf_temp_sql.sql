CREATE TEMP FUNCTION add_one(x INT64) RETURNS INT64 AS (x + 1);
SELECT add_one(amount_cents) AS y FROM `flowtract-fixture.raw.orders`
