

SELECT
  order_id,
  customer_id
FROM `flowtract-fixture`.`raw`.`orders`

WHERE NOT is_cancelled
