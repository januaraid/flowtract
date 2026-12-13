CREATE TEMP FUNCTION half(x INT64) AS (x / 2);
SELECT half(amount_cents) AS y FROM `flowtract-fixture.raw.orders`
