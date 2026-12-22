SELECT customer_id, SUM(amount) AS total, COUNT(*) AS n, COUNT(DISTINCT status) AS s FROM `p.raw.orders` GROUP BY customer_id HAVING SUM(amount) > 0
