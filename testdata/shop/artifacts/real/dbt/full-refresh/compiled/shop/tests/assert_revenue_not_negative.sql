-- Unsupported: a singular data test.
SELECT order_date
FROM `flowtract-fixture`.`mart`.`daily_revenue`
WHERE revenue_cents < 0