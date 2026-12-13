

SELECT
  order_id,
  customer_id,
  amount_cents,
  DATE(ordered_at) AS order_date,
  updated_at
FROM (select * from `flowtract-fixture`.`raw`.`orders` where false limit 0)
WHERE NOT is_cancelled