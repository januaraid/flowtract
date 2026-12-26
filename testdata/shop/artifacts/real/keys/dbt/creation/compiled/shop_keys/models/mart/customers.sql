-- One row per customer, with the largest amount of an order. The primary key of the contract holds.


SELECT customer_id, MAX(amount_cents) AS largest_cents
FROM `flowtract-fixture`.`raw`.`orders`
GROUP BY customer_id