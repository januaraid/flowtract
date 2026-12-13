

SELECT
  order_id,
  customer_id,
  amount_cents
FROM (select * from `flowtract-fixture`.`raw`.`orders` where false limit 0)
WHERE ordered_at >= TIMESTAMP '2024-01-01 00:00:00+00'