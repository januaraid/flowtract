SELECT customer_id, status, SUM(amount) AS s FROM `p.raw.orders` GROUP BY ROLLUP(customer_id, status)
