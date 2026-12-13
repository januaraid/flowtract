MERGE INTO `flowtract-fixture.mart.orders_current` AS T USING `flowtract-fixture.raw.customers` AS S ON T.customer_id = S.customer_id WHEN MATCHED THEN UPDATE SET amount_cents = S.country
