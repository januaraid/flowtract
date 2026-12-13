

SELECT
  order_id,
  customer_id,
  amount_cents
FROM `flowtract-fixture`.`raw`.`orders`
WHERE ordered_at >= TIMESTAMP '2024-01-01 00:00:00+00'