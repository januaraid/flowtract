SELECT ARRAY_LENGTH(tags) AS n, GENERATE_ARRAY(1, 3) AS g, 'new' IN UNNEST(tags) AS has_new, ARRAY_TO_STRING(tags, ',') AS joined FROM `flowtract-fixture.raw.products`
