-- The customers who have a valid order. The first statement that reads raw.orders.


SELECT DISTINCT customer_id
FROM `flowtract-fixture`.`raw`.`orders`
WHERE NOT is_cancelled AND 0 < amount_cents