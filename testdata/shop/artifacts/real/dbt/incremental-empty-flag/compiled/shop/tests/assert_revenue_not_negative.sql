-- Unsupported: a singular data test.
SELECT order_date
FROM (select * from `flowtract-fixture`.`mart`.`daily_revenue` where false limit 0)
WHERE revenue_cents < 0