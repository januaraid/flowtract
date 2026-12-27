-- The last order of every customer, kept up to date. dbt matches the rows by unique_key; the contract declares the same column as the primary key.


SELECT customer_id, MAX(order_id) AS last_order_id
FROM `flowtract-fixture`.`raw`.`orders`

WHERE order_id > (SELECT MAX(last_order_id) FROM `flowtract-fixture`.`mart`.`last_orders`)

GROUP BY customer_id