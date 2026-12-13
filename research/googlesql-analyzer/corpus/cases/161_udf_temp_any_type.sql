CREATE TEMP FUNCTION twice(x ANY TYPE) AS (x + x);
SELECT twice(amount_cents) AS a, twice(1.5) AS b FROM `flowtract-fixture.raw.orders`
