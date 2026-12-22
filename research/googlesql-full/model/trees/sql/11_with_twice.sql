WITH x AS (SELECT customer_id, amount FROM `p.raw.orders`) SELECT a.customer_id FROM x a JOIN x b ON a.amount = b.amount
