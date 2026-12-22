SELECT amount + 0.5 AS a, amount = 1.0 AS b, ordered_on = '2026-01-01' AS c, IF(TRUE, amount, 1.5) AS d, amount IN (1, NULL) AS e, amount BETWEEN 1 AND 2 AS f FROM `p.raw.orders`
