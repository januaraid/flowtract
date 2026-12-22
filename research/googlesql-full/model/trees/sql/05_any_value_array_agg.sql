SELECT customer_id, ANY_VALUE(status) AS st, ARRAY_AGG(order_id ORDER BY amount DESC LIMIT 1) AS ids FROM `p.raw.orders` GROUP BY customer_id
