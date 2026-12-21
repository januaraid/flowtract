SELECT order_id, SUM(amount) OVER (PARTITION BY customer_id ORDER BY ordered_on) AS running, LAG(amount) OVER (PARTITION BY customer_id ORDER BY ordered_on) AS prev FROM `p.raw.orders`
