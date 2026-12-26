-- The valid orders, each with whether its customer is in mart.customers. The second statement that reads raw.orders.


SELECT
  order_id,
  amount_cents,
  customer_id IN (SELECT customer_id FROM `flowtract-fixture`.`mart`.`customers`) AS is_listed
FROM `flowtract-fixture`.`raw`.`orders`
WHERE NOT is_cancelled AND 0 < amount_cents