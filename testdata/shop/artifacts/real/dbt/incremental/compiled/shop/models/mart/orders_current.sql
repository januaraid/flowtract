

SELECT
  order_id,
  customer_id,
  amount_cents,
  is_cancelled,
  updated_at
FROM `flowtract-fixture`.`raw`.`orders`

WHERE updated_at > (SELECT MAX(updated_at) FROM `flowtract-fixture`.`mart`.`orders_current`)
