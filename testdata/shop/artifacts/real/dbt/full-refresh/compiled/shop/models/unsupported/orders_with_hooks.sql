

SELECT
  order_id,
  customer_id,
  amount_cents
FROM `flowtract-fixture`.`raw`.`orders`
WHERE 0 < amount_cents