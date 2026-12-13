

SELECT
  order_id,
  customer_id,
  amount_cents
FROM `flowtract-fixture`.`raw`.`orders`
WHERE NOT is_cancelled AND 0 < amount_cents