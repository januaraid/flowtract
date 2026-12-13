SELECT SAFE.SUBSTR(name, 0, -1) AS a, SAFE.PARSE_DATE('%Y-%m-%d', name) AS b, SAFE.LOG(-1.0) AS c FROM `flowtract-fixture.raw.products`
