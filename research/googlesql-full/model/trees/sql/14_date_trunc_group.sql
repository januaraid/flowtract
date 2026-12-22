SELECT DATE_TRUNC(ordered_on, MONTH) AS m, SUM(amount) AS total FROM `p.raw.orders` WHERE ordered_on >= DATE '2026-01-01' AND ordered_on < DATE_ADD(CURRENT_DATE(), INTERVAL 1 DAY) GROUP BY m
