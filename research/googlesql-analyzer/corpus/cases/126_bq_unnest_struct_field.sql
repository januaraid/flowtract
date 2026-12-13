SELECT p.product_id, tag, off, p.dims.w AS w FROM `flowtract-fixture.raw.products` AS p, UNNEST(p.tags) AS tag WITH OFFSET AS off
