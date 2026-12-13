SELECT SUM(amount_cents) AS s, COUNT(amount_cents) AS c, COUNT(*) AS n, AVG(amount_cents) AS a, MIN(ordered_at) AS m FROM `flowtract-fixture.raw.orders` WHERE FALSE
