-- Wrong on purpose: the GROUP BY is missing, so that two new orders of one customer give the source of the MERGE the same key twice.


SELECT customer_id, order_id AS last_order_id
FROM `flowtract-fixture`.`raw`.`orders`

WHERE order_id > (SELECT MAX(last_order_id) FROM `flowtract-fixture`.`mart`.`last_orders_ungrouped`)
