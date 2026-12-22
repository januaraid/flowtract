FROM `p.raw.orders` |> WHERE amount > 0 |> AGGREGATE SUM(amount) AS total GROUP BY customer_id |> EXTEND total * 2 AS t2
