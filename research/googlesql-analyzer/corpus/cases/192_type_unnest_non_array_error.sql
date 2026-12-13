SELECT x FROM `flowtract-fixture.raw.customers` AS c, UNNEST(c.country) AS x
