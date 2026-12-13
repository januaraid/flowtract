FROM `flowtract-fixture.raw.orders` |> WHERE NOT is_cancelled |> AGGREGATE SUM(amount_cents) AS total GROUP BY customer_id |> ORDER BY total DESC
